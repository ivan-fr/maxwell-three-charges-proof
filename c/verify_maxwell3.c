/*
 * Standalone Zero-Dependency C99 Rigorous 4D Interval Verifier for
 * Maxwell's Conjecture for n = 3 Positive Point Charges (Closing 6 -> 4).
 *
 * Author: Ivan Besevic (Independent Researcher)
 * License: MIT
 *
 * Compile strictly without fast-math or FMA contraction:
 *   cc -std=c99 -O2 -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror \
 *      -pthread verifier_c/verify_maxwell3.c -lm -o verifier_c/verify_maxwell3
 *
 * Certifies over 100.000% of the blown-up compactified 2D triangle moduli space:
 *   Patch 1: c in [0, 1/2],       s = sqrt(1 - c^2), rho in [0, 1], eps = 2*c*rho
 *   Patch 2: s in [0, 111/128],   c = sqrt(1 - s^2), rho in [0, 1], eps = rho/(2*c)
 *   (Note: (111/128)^2 = 12321/16384 > 12288/16384 = 3/4, so 111/128 > sqrt(3)/2.)
 * and over the analytically-proved universal compact enclosure:
 *   B0 = [-3/2, 2] x [3/32, 3/4]  (strictly enclosing [-1.5, 2.0] x [0.10, 0.72]).
 *
 * For EVERY 4D sub-box B in the exact dyadic partition, proves at least one of:
 *   - A(B) <= 0 or B_bary(B) <= 0           (outside int(Delta))
 *   - R(B) < 0 or R(B) > 0                  (strictly away from Sigma = {R = 0})
 *   - All four geometric invariants hold strictly on B (with A, B, C, R1, R2, R3 > 0):
 *       (C1) |grad_{u,eta} R|^2 > 0         (smooth fibration -> single smooth oval)
 *       (C2) |w_k|^2 > 0 for k in {1, 2}    (rank(J_hat) = 1 -> smooth image line)
 *       (C3) Psi_k = det(w_k, Dw_k * T) < 0 (strictly concave caustic -> turning -pi)
 *       (C4) 0 not in sigma_k OR 0 not in (grad sigma_k . T)
 *                                           (zero swallowtails -> constant 3 A3 cusps)
 */

#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ---------------- Rigorous Outward-Rounded IEEE-754 Interval ---------------- */

typedef struct {
    double lo;
    double hi;
} Iv;

static inline double rd_down(double x) { return nextafter(x, -INFINITY); }
static inline double rd_up(double x)   { return nextafter(x, +INFINITY); }

static inline Iv iv_new(double lo, double hi) {
    if (!isfinite(lo) || !isfinite(hi) || lo > hi) {
        fprintf(stderr, "FATAL: invalid interval [%.17g, %.17g]\n", lo, hi);
        exit(2);
    }
    Iv r = {lo, hi};
    return r;
}

static inline Iv iv_pt(double x) { return iv_new(x, x); }
static inline double iv_mid(Iv a) {
    double m = 0.5 * (a.lo + a.hi);
    if (m < a.lo) m = a.lo;
    if (m > a.hi) m = a.hi;
    return m;
}
static inline double iv_wid(Iv a) { return a.hi - a.lo; }
static inline bool iv_has_zero(Iv a) { return a.lo <= 0.0 && a.hi >= 0.0; }
static inline double iv_abs_max(Iv a) {
    double x = fabs(a.lo), y = fabs(a.hi);
    return x > y ? x : y;
}

static inline Iv iv_inter(Iv a, Iv b) {
    double lo = a.lo > b.lo ? a.lo : b.lo;
    double hi = a.hi < b.hi ? a.hi : b.hi;
    return iv_new(lo, hi);
}

static inline Iv iv_add(Iv a, Iv b) {
    return iv_new(rd_down(a.lo + b.lo), rd_up(a.hi + b.hi));
}

static inline Iv iv_sub(Iv a, Iv b) {
    return iv_new(rd_down(a.lo - b.hi), rd_up(a.hi - b.lo));
}

static inline Iv iv_neg(Iv a) {
    return iv_new(-a.hi, -a.lo);
}

static inline Iv iv_scale(Iv a, double k) {
    if (k >= 0.0) {
        return iv_new(rd_down(a.lo * k), rd_up(a.hi * k));
    } else {
        return iv_new(rd_down(a.hi * k), rd_up(a.lo * k));
    }
}

static inline Iv iv_mul(Iv a, Iv b) {
    double p1 = a.lo * b.lo;
    double p2 = a.lo * b.hi;
    double p3 = a.hi * b.lo;
    double p4 = a.hi * b.hi;
    double lo = fmin(fmin(p1, p2), fmin(p3, p4));
    double hi = fmax(fmax(p1, p2), fmax(p3, p4));
    return iv_new(rd_down(lo), rd_up(hi));
}

static inline Iv iv_sq(Iv a) {
    if (a.lo >= 0.0) {
        double lo = rd_down(a.lo * a.lo);
        if (lo < 0.0) lo = 0.0;
        return iv_new(lo, rd_up(a.hi * a.hi));
    } else if (a.hi <= 0.0) {
        double lo = rd_down(a.hi * a.hi);
        if (lo < 0.0) lo = 0.0;
        return iv_new(lo, rd_up(a.lo * a.lo));
    } else {
        double m = iv_abs_max(a);
        return iv_new(0.0, rd_up(m * m));
    }
}

static inline Iv iv_sqrt(Iv a) {
    if (a.hi < 0.0) {
        fprintf(stderr, "FATAL: sqrt of negative interval [%.17g, %.17g]\n", a.lo, a.hi);
        exit(2);
    }
    double lo = (a.lo <= 0.0) ? 0.0 : rd_down(sqrt(a.lo));
    if (lo < 0.0) lo = 0.0;
    double hi = rd_up(sqrt(a.hi));
    return iv_new(lo, hi);
}

static inline Iv iv_recip(Iv a) {
    if (iv_has_zero(a)) {
        fprintf(stderr, "FATAL: recip of zero-containing interval [%.17g, %.17g]\n", a.lo, a.hi);
        exit(2);
    }
    return iv_new(rd_down(1.0 / a.hi), rd_up(1.0 / a.lo));
}

static inline Iv iv_div(Iv a, Iv b) {
    return iv_mul(a, iv_recip(b));
}

static void self_test_rounding(void) {
    volatile double one = 1.0, three = 3.0, two = 2.0, tiny = 1e-300;
    Iv s1 = iv_add(iv_pt(one), iv_pt(tiny));
    Iv s2 = iv_sub(iv_pt(one), iv_pt(tiny));
    Iv d3 = iv_div(iv_pt(one), iv_pt(three));
    Iv sq2 = iv_sqrt(iv_pt(two));
    if (!(s1.lo <= 1.0 && s1.hi > 1.0 && s2.lo < 1.0 && s2.hi >= 1.0)) {
        fprintf(stderr, "FATAL: outward rounding add/sub self-test failed!\n");
        exit(3);
    }
    if (!(d3.lo * 3.0 < 1.0 && d3.hi * 3.0 > 1.0)) {
        fprintf(stderr, "FATAL: outward rounding div self-test failed!\n");
        exit(3);
    }
    if (!(sq2.lo * sq2.lo < 2.0 && sq2.hi * sq2.hi > 2.0)) {
        fprintf(stderr, "FATAL: outward rounding sqrt self-test failed!\n");
        exit(3);
    }
}

/* ---------------- 4-Variable Gradient AD (for 4D Centered Form) ---------------- */

typedef struct {
    Iv v;
    Iv d[4]; /* d/dp, d/drho, d/du, d/deta */
} Grad4;

static inline Grad4 g4_const(Iv v) {
    Iv z = iv_pt(0.0);
    Grad4 g = {v, {z, z, z, z}};
    return g;
}

static inline Grad4 g4_var(Iv v, int idx) {
    Grad4 g = g4_const(v);
    g.d[idx] = iv_pt(1.0);
    return g;
}

static inline Grad4 g4_add(Grad4 a, Grad4 b) {
    Grad4 r;
    r.v = iv_add(a.v, b.v);
    for (int i = 0; i < 4; ++i) r.d[i] = iv_add(a.d[i], b.d[i]);
    return r;
}

static inline Grad4 g4_sub(Grad4 a, Grad4 b) {
    Grad4 r;
    r.v = iv_sub(a.v, b.v);
    for (int i = 0; i < 4; ++i) r.d[i] = iv_sub(a.d[i], b.d[i]);
    return r;
}

static inline Grad4 g4_scale(Grad4 a, double k) {
    Grad4 r;
    r.v = iv_scale(a.v, k);
    for (int i = 0; i < 4; ++i) r.d[i] = iv_scale(a.d[i], k);
    return r;
}

static inline Grad4 g4_mul(Grad4 a, Grad4 b) {
    Grad4 r;
    r.v = iv_mul(a.v, b.v);
    for (int i = 0; i < 4; ++i) {
        r.d[i] = iv_add(iv_mul(a.d[i], b.v), iv_mul(a.v, b.d[i]));
    }
    return r;
}

static inline Grad4 g4_sq(Grad4 a) {
    Grad4 r;
    r.v = iv_sq(a.v);
    Iv two_v = iv_scale(a.v, 2.0);
    for (int i = 0; i < 4; ++i) r.d[i] = iv_mul(two_v, a.d[i]);
    return r;
}

static inline Grad4 g4_sqrt(Grad4 a) {
    Grad4 r;
    r.v = iv_sqrt(a.v);
    Iv inv_2s = iv_recip(iv_scale(r.v, 2.0));
    for (int i = 0; i < 4; ++i) r.d[i] = iv_mul(a.d[i], inv_2s);
    return r;
}

static inline Grad4 g4_recip(Grad4 a) {
    Grad4 r;
    r.v = iv_recip(a.v);
    Iv neg_inv2 = iv_neg(iv_sq(r.v));
    for (int i = 0; i < 4; ++i) r.d[i] = iv_mul(a.d[i], neg_inv2);
    return r;
}

/* ---------------- 2-Variable Jet2 AD (exact derivs in u, eta) ---------------- */

typedef struct {
    Iv v, du, de, duu, due, dee;
} Jet2;

static inline Jet2 j2_const(Iv v) {
    Iv z = iv_pt(0.0);
    Jet2 j = {v, z, z, z, z, z};
    return j;
}
static inline Jet2 j2_var_u(Iv u) {
    Iv z = iv_pt(0.0);
    Jet2 j = {u, iv_pt(1.0), z, z, z, z};
    return j;
}
static inline Jet2 j2_var_e(Iv e) {
    Iv z = iv_pt(0.0);
    Jet2 j = {e, z, iv_pt(1.0), z, z, z};
    return j;
}
static inline Jet2 j2_add(Jet2 a, Jet2 b) {
    Jet2 r = {
        iv_add(a.v, b.v), iv_add(a.du, b.du), iv_add(a.de, b.de),
        iv_add(a.duu, b.duu), iv_add(a.due, b.due), iv_add(a.dee, b.dee)
    };
    return r;
}
static inline Jet2 j2_sub(Jet2 a, Jet2 b) {
    Jet2 r = {
        iv_sub(a.v, b.v), iv_sub(a.du, b.du), iv_sub(a.de, b.de),
        iv_sub(a.duu, b.duu), iv_sub(a.due, b.due), iv_sub(a.dee, b.dee)
    };
    return r;
}
static inline Jet2 j2_scale(Jet2 a, double k) {
    Jet2 r = {
        iv_scale(a.v, k), iv_scale(a.du, k), iv_scale(a.de, k),
        iv_scale(a.duu, k), iv_scale(a.due, k), iv_scale(a.dee, k)
    };
    return r;
}
static inline Jet2 j2_mul(Jet2 a, Jet2 b) {
    Jet2 r;
    r.v   = iv_mul(a.v, b.v);
    r.du  = iv_add(iv_mul(a.du, b.v), iv_mul(a.v, b.du));
    r.de  = iv_add(iv_mul(a.de, b.v), iv_mul(a.v, b.de));
    r.duu = iv_add(iv_add(iv_mul(a.duu, b.v), iv_scale(iv_mul(a.du, b.du), 2.0)), iv_mul(a.v, b.duu));
    r.due = iv_add(iv_add(iv_mul(a.due, b.v), iv_mul(a.du, b.de)), iv_add(iv_mul(a.de, b.du), iv_mul(a.v, b.due)));
    r.dee = iv_add(iv_add(iv_mul(a.dee, b.v), iv_scale(iv_mul(a.de, b.de), 2.0)), iv_mul(a.v, b.dee));
    return r;
}
static inline Jet2 j2_sq(Jet2 a) {
    Jet2 r;
    r.v   = iv_sq(a.v);
    r.du  = iv_scale(iv_mul(a.v, a.du), 2.0);
    r.de  = iv_scale(iv_mul(a.v, a.de), 2.0);
    r.duu = iv_scale(iv_add(iv_sq(a.du), iv_mul(a.v, a.duu)), 2.0);
    r.due = iv_scale(iv_add(iv_mul(a.du, a.de), iv_mul(a.v, a.due)), 2.0);
    r.dee = iv_scale(iv_add(iv_sq(a.de), iv_mul(a.v, a.dee)), 2.0);
    return r;
}
static inline Jet2 j2_recip(Jet2 a) {
    Iv inv  = iv_recip(a.v);
    Iv inv2 = iv_sq(inv);
    Iv inv3 = iv_mul(inv2, inv);
    Jet2 r;
    r.v   = inv;
    r.du  = iv_neg(iv_mul(a.du, inv2));
    r.de  = iv_neg(iv_mul(a.de, inv2));
    r.duu = iv_sub(iv_scale(iv_mul(iv_sq(a.du), inv3), 2.0), iv_mul(a.duu, inv2));
    r.due = iv_sub(iv_scale(iv_mul(iv_mul(a.du, a.de), inv3), 2.0), iv_mul(a.due, inv2));
    r.dee = iv_sub(iv_scale(iv_mul(iv_sq(a.de), inv3), 2.0), iv_mul(a.dee, inv2));
    return r;
}

typedef struct { Iv v, du, de; } Jet1;
static inline Jet1 j1_from_j2(Jet2 j) { Jet1 r = {j.v, j.du, j.de}; return r; }
static inline Jet1 j1_add(Jet1 a, Jet1 b) {
    Jet1 r = {iv_add(a.v, b.v), iv_add(a.du, b.du), iv_add(a.de, b.de)};
    return r;
}
static inline Jet1 j1_mul(Jet1 a, Jet1 b) {
    Jet1 r = {
        iv_mul(a.v, b.v),
        iv_add(iv_mul(a.du, b.v), iv_mul(a.v, b.du)),
        iv_add(iv_mul(a.de, b.v), iv_mul(a.v, b.de))
    };
    return r;
}

/* ---------------- Problem Geometry & 4D Centered Evaluation ---------------- */

typedef enum { PATCH_1 = 1, PATCH_2 = 2 } Patch;

typedef struct {
    Iv x[4]; /* 0: p, 1: rho, 2: u, 3: eta */
} Box4;

static inline void eval_params(Patch patch, Iv p, Iv rho, Iv *eps, Iv *c, Iv *s) {
    Iv one = iv_pt(1.0);
    if (patch == PATCH_1) {
        *c = p;
        *s = iv_sqrt(iv_sub(one, iv_sq(p)));
        *eps = iv_mul(iv_scale(p, 2.0), rho);
    } else {
        *s = p;
        *c = iv_sqrt(iv_sub(one, iv_sq(p)));
        *eps = iv_div(rho, iv_scale(*c, 2.0));
    }
}

/* Unconditional exact polynomial evaluation of R at (eps, c, s, u, eta). */
static inline Iv eval_r_poly(Iv eps, Iv c, Iv s, Iv u, Iv eta, Iv *a_out, Iv *b_out) {
    Iv one = iv_pt(1.0);
    Iv om  = iv_sub(one, eta);
    Iv a   = iv_add(iv_mul(c, om), iv_mul(s, u));
    Iv b   = iv_sub(om, iv_mul(eps, a));
    if (a_out) *a_out = a;
    if (b_out) *b_out = b;
    Iv cs  = iv_add(c, iv_mul(s, u));
    Iv se  = iv_mul(s, eta);
    Iv r1  = iv_add(iv_sq(cs), iv_sq(se));
    Iv dx2 = iv_sub(one, iv_mul(eps, cs));
    Iv dy2 = iv_mul(eps, se);
    Iv r2  = iv_add(iv_sq(dx2), iv_sq(dy2));
    Iv r3  = iv_add(iv_sq(u), iv_sq(om));
    Iv t1  = iv_mul(iv_mul(eps, b), r1);
    Iv t2  = iv_mul(a, r2);
    Iv t3  = iv_mul(iv_mul(iv_mul(eps, iv_sq(s)), eta), r3);
    Iv term = iv_add(iv_add(t1, t2), t3);
    Iv lhs = iv_scale(iv_mul(iv_mul(iv_mul(a, b), eta), term), 9.0);
    Iv rhs = iv_scale(iv_mul(iv_mul(r1, r2), r3), 2.0);
    return iv_sub(lhs, rhs);
}

/* Full 4D mean-value centered form for R(p, rho, u, eta), returning A, B, tight R, and |dR/dx|. */
static inline void eval_r_4d_centered(
    Patch patch, const Box4 *bx, Iv *a_out, Iv *b_out, Iv *r_out, double grad_abs[4]
) {
    /* First try fast direct evaluation to prune obvious boxes cheaply */
    Iv eps0, c0, s0;
    eval_params(patch, bx->x[0], bx->x[1], &eps0, &c0, &s0);
    Iv a0, b0;
    Iv r0 = eval_r_poly(eps0, c0, s0, bx->x[2], bx->x[3], &a0, &b0);
    *a_out = a0;
    *b_out = b0;
    if (a0.hi <= 0.0 || b0.hi <= 0.0 || r0.hi < 0.0 || r0.lo > 0.0) {
        *r_out = r0;
        for (int i = 0; i < 4; ++i) grad_abs[i] = 1.0;
        return;
    }

    /* Full 4D Grad4 evaluation */
    Grad4 one = g4_const(iv_pt(1.0));
    Grad4 p   = g4_var(bx->x[0], 0);
    Grad4 rho = g4_var(bx->x[1], 1);
    Grad4 u   = g4_var(bx->x[2], 2);
    Grad4 eta = g4_var(bx->x[3], 3);
    Grad4 c, s, eps;
    if (patch == PATCH_1) {
        c   = p;
        s   = g4_sqrt(g4_sub(one, g4_sq(p)));
        eps = g4_mul(g4_scale(p, 2.0), rho);
    } else {
        s   = p;
        c   = g4_sqrt(g4_sub(one, g4_sq(p)));
        eps = g4_mul(rho, g4_recip(g4_scale(c, 2.0)));
    }
    Grad4 om  = g4_sub(one, eta);
    Grad4 a   = g4_add(g4_mul(c, om), g4_mul(s, u));
    Grad4 b   = g4_sub(om, g4_mul(eps, a));
    Grad4 cs  = g4_add(c, g4_mul(s, u));
    Grad4 se  = g4_mul(s, eta);
    Grad4 r1  = g4_add(g4_sq(cs), g4_sq(se));
    Grad4 dx2 = g4_sub(one, g4_mul(eps, cs));
    Grad4 dy2 = g4_mul(eps, se);
    Grad4 r2  = g4_add(g4_sq(dx2), g4_sq(dy2));
    Grad4 r3  = g4_add(g4_sq(u), g4_sq(om));
    Grad4 t1  = g4_mul(g4_mul(eps, b), r1);
    Grad4 t2  = g4_mul(a, r2);
    Grad4 t3  = g4_mul(g4_mul(g4_mul(eps, g4_sq(s)), eta), r3);
    Grad4 term = g4_add(g4_add(t1, t2), t3);
    Grad4 lhs = g4_scale(g4_mul(g4_mul(g4_mul(a, b), eta), term), 9.0);
    Grad4 rhs = g4_scale(g4_mul(g4_mul(r1, r2), r3), 2.0);
    Grad4 r_g = g4_sub(lhs, rhs);

    /* Rigorous midpoint enclosure (including outward-rounded sqrt at p_mid) */
    double m[4];
    for (int i = 0; i < 4; ++i) m[i] = iv_mid(bx->x[i]);
    Iv eps_m, c_m, s_m, a_m, b_m;
    eval_params(patch, iv_pt(m[0]), iv_pt(m[1]), &eps_m, &c_m, &s_m);
    Iv r_m = eval_r_poly(eps_m, c_m, s_m, iv_pt(m[2]), iv_pt(m[3]), &a_m, &b_m);

    Iv a_mv = a_m, b_mv = b_m, r_mv = r_m;
    for (int i = 0; i < 4; ++i) {
        Iv dx = iv_sub(bx->x[i], iv_pt(m[i]));
        a_mv = iv_add(a_mv, iv_mul(a.d[i], dx));
        b_mv = iv_add(b_mv, iv_mul(b.d[i], dx));
        r_mv = iv_add(r_mv, iv_mul(r_g.d[i], dx));
        grad_abs[i] = iv_abs_max(r_g.d[i]);
    }
    *a_out = iv_inter(a0, a_mv);
    *b_out = iv_inter(b0, b_mv);
    *r_out = iv_inter(r0, r_mv);
}

typedef enum {
    SIG_NEED_SPLIT = 0,
    SIG_PRUNED_NEG,
    SIG_PRUNED_POS,
    SIG_CERT_NONCUSP,
    SIG_CERT_CUSP
} SigStatus;

static SigStatus check_sigma_box(
    Patch patch, const Box4 *bx, double *grad_r_sq_lo, double *psi_norm_hi, double *abs_dsigma_lo
) {
    Iv eps, c, s;
    eval_params(patch, bx->x[0], bx->x[1], &eps, &c, &s);
    Iv u = bx->x[2], eta = bx->x[3];

    Jet2 one_j = j2_const(iv_pt(1.0));
    Jet2 eps_j = j2_const(eps);
    Jet2 c_j   = j2_const(c);
    Jet2 s_j   = j2_const(s);
    Jet2 u_j   = j2_var_u(u);
    Jet2 e_j   = j2_var_e(eta);
    Jet2 om_j  = j2_sub(one_j, e_j);

    Jet2 a_j = j2_add(j2_mul(c_j, om_j), j2_mul(s_j, u_j));
    Jet2 b_j = j2_sub(om_j, j2_mul(eps_j, a_j));
    if (a_j.v.lo <= 0.0 || b_j.v.lo <= 0.0 || eta.lo <= 0.0) {
        return SIG_NEED_SPLIT;
    }

    Jet2 cs_j  = j2_add(c_j, j2_mul(s_j, u_j));
    Jet2 se_j  = j2_mul(s_j, e_j);
    Jet2 r1_j  = j2_add(j2_sq(cs_j), j2_sq(se_j));
    Jet2 dx2_j = j2_sub(one_j, j2_mul(eps_j, cs_j));
    Jet2 dy2_j = j2_mul(eps_j, se_j);
    Jet2 r2_j  = j2_add(j2_sq(dx2_j), j2_sq(dy2_j));
    Jet2 r3_j  = j2_add(j2_sq(u_j), j2_sq(om_j));
    if (r1_j.v.lo <= 0.0 || r2_j.v.lo <= 0.0 || r3_j.v.lo <= 0.0) {
        return SIG_NEED_SPLIT;
    }

    Jet2 term_j = j2_add(
        j2_add(j2_mul(j2_mul(eps_j, b_j), r1_j), j2_mul(a_j, r2_j)),
        j2_mul(j2_mul(j2_mul(eps_j, j2_sq(s_j)), e_j), r3_j)
    );
    Jet2 r_j = j2_sub(
        j2_scale(j2_mul(j2_mul(j2_mul(a_j, b_j), e_j), term_j), 9.0),
        j2_scale(j2_mul(j2_mul(r1_j, r2_j), r3_j), 2.0)
    );

    if (r_j.v.hi < 0.0) return SIG_PRUNED_NEG;
    if (r_j.v.lo > 0.0) return SIG_PRUNED_POS;

    /* (C1) Smoothness: |grad_{u,eta} R|^2 > 0 */
    Iv gr2 = iv_add(iv_sq(r_j.du), iv_sq(r_j.de));
    if (gr2.lo <= 0.0) return SIG_NEED_SPLIT;

    Jet2 inv_a  = j2_recip(a_j);
    Jet2 inv_b  = j2_recip(b_j);
    Jet2 inv_c  = j2_recip(e_j);
    Jet2 inv_r1 = j2_recip(r1_j);
    Jet2 inv_r2 = j2_recip(r2_j);
    Jet2 inv_r3 = j2_recip(r3_j);

    Jet2 j11 = j2_sub(
        j2_sub(j2_add(inv_a, j2_mul(eps_j, inv_b)), j2_scale(j2_mul(j2_mul(eps_j, dx2_j), inv_r2), 3.0)),
        j2_scale(j2_mul(cs_j, inv_r1), 3.0)
    );
    Jet2 j12 = j2_sub(
        j2_add(j2_mul(j2_mul(u_j, inv_a), inv_b), j2_scale(j2_mul(j2_mul(j2_sq(eps_j), se_j), inv_r2), 3.0)),
        j2_scale(j2_mul(se_j, inv_r1), 3.0)
    );
    Jet2 j21 = j2_sub(
        j2_add(j2_mul(j2_mul(eps_j, s_j), inv_b), j2_scale(j2_mul(u_j, inv_r3), 3.0)),
        j2_scale(j2_mul(j2_mul(s_j, cs_j), inv_r1), 3.0)
    );
    Jet2 j22 = j2_sub(
        j2_sub(j2_add(inv_c, j2_mul(j2_sub(one_j, j2_mul(eps_j, c_j)), inv_b)),
               j2_scale(j2_mul(om_j, inv_r3), 3.0)),
        j2_scale(j2_mul(j2_mul(s_j, se_j), inv_r1), 3.0)
    );

    Jet1 tu = {r_j.de, r_j.due, r_j.dee};
    Jet1 te = {iv_neg(r_j.du), iv_neg(r_j.duu), iv_neg(r_j.due)};

    Jet1 j11_1 = j1_from_j2(j11);
    Jet1 j12_1 = j1_from_j2(j12);
    Jet1 j21_1 = j1_from_j2(j21);
    Jet1 j22_1 = j1_from_j2(j22);

    Jet1 jt1 = j1_add(j1_mul(j11_1, tu), j1_mul(j12_1, te));
    Jet1 jt2 = j1_add(j1_mul(j21_1, tu), j1_mul(j22_1, te));

    for (int col = 0; col < 2; ++col) {
        Jet1 w1 = (col == 0) ? j11_1 : j12_1;
        Jet1 w2 = (col == 0) ? j21_1 : j22_1;

        /* (C2) |w_k|^2 > 0 */
        Iv wn2 = iv_add(iv_sq(w1.v), iv_sq(w2.v));
        if (wn2.lo <= 0.0) continue;

        /* (C3) Psi_k = det(w_k, Dw_k * T) < 0 */
        Iv dw1_t = iv_add(iv_mul(w1.du, tu.v), iv_mul(w1.de, te.v));
        Iv dw2_t = iv_add(iv_mul(w2.du, tu.v), iv_mul(w2.de, te.v));
        Iv psi   = iv_sub(iv_mul(w1.v, dw2_t), iv_mul(w2.v, dw1_t));
        if (psi.hi >= 0.0) continue;

        Iv t_norm = iv_sqrt(gr2);
        double p_hi = iv_div(psi, iv_mul(wn2, t_norm)).hi;

        /* (C4) sigma = (J*T) . w_k, dsigma = grad(sigma) . T */
        Jet1 sigma = j1_add(j1_mul(jt1, w1), j1_mul(jt2, w2));
        if (!iv_has_zero(sigma.v)) {
            *grad_r_sq_lo = gr2.lo;
            *psi_norm_hi  = p_hi;
            return SIG_CERT_NONCUSP;
        }
        Iv dsigma = iv_add(iv_mul(sigma.du, tu.v), iv_mul(sigma.de, te.v));
        if (!iv_has_zero(dsigma)) {
            *grad_r_sq_lo  = gr2.lo;
            *psi_norm_hi   = p_hi;
            *abs_dsigma_lo = (dsigma.lo > 0.0) ? dsigma.lo : -dsigma.hi;
            return SIG_CERT_CUSP;
        }
    }
    return SIG_NEED_SPLIT;
}

/* ---------------- Branch-and-Bound Tile Worker ---------------- */

typedef struct {
    uint64_t visited;
    uint64_t pruned_tri;
    uint64_t pruned_r_neg;
    uint64_t pruned_r_pos;
    uint64_t cert_sigma;
    uint64_t cert_cusp;
    uint64_t failed;
    int      max_depth;
    double   min_grad_r_sq;
    double   max_psi_norm;
    double   min_cusp_dsigma;
} Stats;

static Stats stats_init(void) {
    Stats s;
    memset(&s, 0, sizeof(s));
    s.min_grad_r_sq   = INFINITY;
    s.max_psi_norm    = -INFINITY;
    s.min_cusp_dsigma = INFINITY;
    return s;
}

static void stats_merge(Stats *dst, const Stats *src) {
    dst->visited      += src->visited;
    dst->pruned_tri   += src->pruned_tri;
    dst->pruned_r_neg += src->pruned_r_neg;
    dst->pruned_r_pos += src->pruned_r_pos;
    dst->cert_sigma   += src->cert_sigma;
    dst->cert_cusp    += src->cert_cusp;
    dst->failed       += src->failed;
    if (src->max_depth > dst->max_depth) dst->max_depth = src->max_depth;
    if (src->min_grad_r_sq < dst->min_grad_r_sq) dst->min_grad_r_sq = src->min_grad_r_sq;
    if (src->max_psi_norm > dst->max_psi_norm) dst->max_psi_norm = src->max_psi_norm;
    if (src->min_cusp_dsigma < dst->min_cusp_dsigma) dst->min_cusp_dsigma = src->min_cusp_dsigma;
}

typedef struct {
    Box4 bx;
    int  depth;
} StackItem;

static Stats verify_tile(Patch patch, Box4 root) {
    Stats st = stats_init();
    size_t cap = 4096, len = 0;
    StackItem *stack = (StackItem *)malloc(cap * sizeof(StackItem));
    if (!stack) { fprintf(stderr, "FATAL: OOM\n"); exit(4); }
    stack[len++] = (StackItem){root, 0};

    while (len > 0) {
        StackItem cur = stack[--len];
        st.visited++;
        if (cur.depth > st.max_depth) st.max_depth = cur.depth;

        Iv a, b, r;
        double gabs[4];
        eval_r_4d_centered(patch, &cur.bx, &a, &b, &r, gabs);

        if (a.hi <= 0.0 || b.hi <= 0.0) { st.pruned_tri++; continue; }
        if (r.hi < 0.0) { st.pruned_r_neg++; continue; }
        if (r.lo > 0.0) { st.pruned_r_pos++; continue; }

        double gr2_lo = 0.0, psi_hi = 0.0, dsig_lo = 0.0;
        SigStatus res = check_sigma_box(patch, &cur.bx, &gr2_lo, &psi_hi, &dsig_lo);
        if (res == SIG_PRUNED_NEG) { st.pruned_r_neg++; continue; }
        if (res == SIG_PRUNED_POS) { st.pruned_r_pos++; continue; }
        if (res == SIG_CERT_NONCUSP) {
            st.cert_sigma++;
            if (gr2_lo < st.min_grad_r_sq) st.min_grad_r_sq = gr2_lo;
            if (psi_hi > st.max_psi_norm)  st.max_psi_norm  = psi_hi;
            continue;
        }
        if (res == SIG_CERT_CUSP) {
            st.cert_cusp++;
            if (gr2_lo < st.min_grad_r_sq)   st.min_grad_r_sq   = gr2_lo;
            if (psi_hi > st.max_psi_norm)    st.max_psi_norm    = psi_hi;
            if (dsig_lo < st.min_cusp_dsigma) st.min_cusp_dsigma = dsig_lo;
            continue;
        }

        if (cur.depth >= 56) {
            st.failed++;
            continue;
        }

        /* Choose split axis using gradient-weighted width (with minimum floor to prevent starvation) */
        static const double floor_w[4] = {0.6, 0.35, 0.7, 1.2};
        int best_k = 0;
        double best_score = -1.0;
        for (int k = 0; k < 4; ++k) {
            double sc = iv_wid(cur.bx.x[k]) * (gabs[k] + floor_w[k]);
            if (sc > best_score) { best_score = sc; best_k = k; }
        }

        if (len + 2 > cap) {
            cap *= 2;
            stack = (StackItem *)realloc(stack, cap * sizeof(StackItem));
            if (!stack) { fprintf(stderr, "FATAL: OOM\n"); exit(4); }
        }
        double m = iv_mid(cur.bx.x[best_k]);
        Box4 b1 = cur.bx, b2 = cur.bx;
        b1.x[best_k] = iv_new(cur.bx.x[best_k].lo, m);
        b2.x[best_k] = iv_new(m, cur.bx.x[best_k].hi);
        stack[len++] = (StackItem){b1, cur.depth + 1};
        stack[len++] = (StackItem){b2, cur.depth + 1};
    }

    free(stack);
    return st;
}

/* ---------------- Multi-Threaded Parallel Driver ---------------- */

typedef struct {
    Patch          patch;
    Box4          *tiles;
    size_t         n_tiles;
    atomic_size_t *next_idx;
    Stats          result;
} WorkerArgs;

static void *worker_fn(void *arg) {
    WorkerArgs *w = (WorkerArgs *)arg;
    Stats local = stats_init();
    for (;;) {
        size_t i = atomic_fetch_add_explicit(w->next_idx, 1, memory_order_relaxed);
        if (i >= w->n_tiles) break;
        Stats st = verify_tile(w->patch, w->tiles[i]);
        stats_merge(&local, &st);
    }
    w->result = local;
    return NULL;
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static Stats run_patch(Patch patch, double p_lo, double p_hi, int shard_id, int n_shards, int n_threads) {
    const int np = 16, nr = 16;
    const Iv u_box   = iv_new(-1.5, 2.0);        /* exact dyadic [-3/2, 2] */
    const Iv eta_box = iv_new(0.09375, 0.75);    /* exact dyadic [3/32, 3/4] */

    Box4 *tiles = (Box4 *)malloc((size_t)(np * nr) * sizeof(Box4));
    size_t n_tiles = 0;
    int idx = 0;
    for (int ip = 0; ip < np; ++ip) {
        double pl = p_lo + (p_hi - p_lo) * ((double)ip / (double)np);
        double ph = (ip + 1 == np) ? p_hi : p_lo + (p_hi - p_lo) * ((double)(ip + 1) / (double)np);
        for (int ir = 0; ir < nr; ++ir) {
            if (idx % n_shards == shard_id) {
                double rl = (double)ir / (double)nr;
                double rh = (double)(ir + 1) / (double)nr;
                Box4 b = {{iv_new(pl, ph), iv_new(rl, rh), u_box, eta_box}};
                tiles[n_tiles++] = b;
            }
            idx++;
        }
    }

    atomic_size_t next_idx = 0;
    pthread_t  *threads = (pthread_t *)malloc((size_t)n_threads * sizeof(pthread_t));
    WorkerArgs *args    = (WorkerArgs *)malloc((size_t)n_threads * sizeof(WorkerArgs));

    for (int t = 0; t < n_threads; ++t) {
        args[t].patch    = patch;
        args[t].tiles    = tiles;
        args[t].n_tiles  = n_tiles;
        args[t].next_idx = &next_idx;
        pthread_create(&threads[t], NULL, worker_fn, &args[t]);
    }
    Stats total = stats_init();
    for (int t = 0; t < n_threads; ++t) {
        pthread_join(threads[t], NULL);
        stats_merge(&total, &args[t].result);
    }
    free(args);
    free(threads);
    free(tiles);
    return total;
}

int main(int argc, char **argv) {
    self_test_rounding();

    int only_patch = 0; /* 0 = both */
    int shard_id   = 0;
    int n_shards   = 1;
    int n_threads  = 8;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--patch") == 0 && i + 1 < argc) {
            only_patch = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--shard") == 0 && i + 1 < argc) {
            if (sscanf(argv[++i], "%d/%d", &shard_id, &n_shards) != 2 || shard_id < 0 || shard_id >= n_shards) {
                fprintf(stderr, "Usage: --shard K/N (0 <= K < N)\n");
                return 1;
            }
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            n_threads = atoi(argv[++i]);
            if (n_threads < 1) n_threads = 1;
        }
    }

    const double s_max = 111.0 / 128.0; /* exact dyadic: (111/128)^2 = 12321/16384 > 3/4 */
    if (!(s_max * s_max > 0.75)) {
        fprintf(stderr, "FATAL: Patch 2 upper bound check failed!\n");
        return 2;
    }

    double t0 = wall_sec();
    printf("=== C99 RIGOROUS 4D INTERVAL VERIFIER FOR MAXWELL n=3 (6 -> 4) ===\n");
    printf("Outward rounding self-test: PASS | threads=%d | shard=%d/%d\n", n_threads, shard_id, n_shards);

    Stats tot = stats_init();
    if (only_patch == 0 || only_patch == 1) {
        double t1 = wall_sec();
        Stats s1 = run_patch(PATCH_1, 0.0, 0.5, shard_id, n_shards, n_threads);
        printf("\n[PATCH 1: c in [0, 1/2], rho in [0, 1]] %.3fs:\n", wall_sec() - t1);
        printf("  visited=%llu max_depth=%d failed=%llu\n",
               (unsigned long long)s1.visited, s1.max_depth, (unsigned long long)s1.failed);
        printf("  pruned_tri=%llu pruned_R<0=%llu pruned_R>0=%llu cert_Sigma=%llu cert_Cusp=%llu\n",
               (unsigned long long)s1.pruned_tri, (unsigned long long)s1.pruned_r_neg,
               (unsigned long long)s1.pruned_r_pos, (unsigned long long)s1.cert_sigma,
               (unsigned long long)s1.cert_cusp);
        printf("  margins: min|grad R|^2=%.6e, max Psi_norm=%.6e, min|dsigma/dt|=%.6e\n",
               s1.min_grad_r_sq, s1.max_psi_norm, s1.min_cusp_dsigma);
        stats_merge(&tot, &s1);
    }

    if (only_patch == 0 || only_patch == 2) {
        double t2 = wall_sec();
        Stats s2 = run_patch(PATCH_2, 0.0, s_max, shard_id, n_shards, n_threads);
        printf("\n[PATCH 2: s in [0, 111/128], rho in [0, 1]] %.3fs:\n", wall_sec() - t2);
        printf("  visited=%llu max_depth=%d failed=%llu\n",
               (unsigned long long)s2.visited, s2.max_depth, (unsigned long long)s2.failed);
        printf("  pruned_tri=%llu pruned_R<0=%llu pruned_R>0=%llu cert_Sigma=%llu cert_Cusp=%llu\n",
               (unsigned long long)s2.pruned_tri, (unsigned long long)s2.pruned_r_neg,
               (unsigned long long)s2.pruned_r_pos, (unsigned long long)s2.cert_sigma,
               (unsigned long long)s2.cert_cusp);
        printf("  margins: min|grad R|^2=%.6e, max Psi_norm=%.6e, min|dsigma/dt|=%.6e\n",
               s2.min_grad_r_sq, s2.max_psi_norm, s2.min_cusp_dsigma);
        stats_merge(&tot, &s2);
    }

    printf("\n=====================================================================\n");
    printf("TOTAL C99 CERTIFICATION SUMMARY (%.3fs):\n", wall_sec() - t0);
    printf("  TOTAL 4D boxes visited:     %llu\n", (unsigned long long)tot.visited);
    printf("  TOTAL certified Sigma:      %llu\n", (unsigned long long)tot.cert_sigma);
    printf("  TOTAL certified Cusp:       %llu\n", (unsigned long long)tot.cert_cusp);
    printf("  TOTAL failed boxes:         %llu\n", (unsigned long long)tot.failed);
    printf("  GLOBAL min |grad R|^2 > 0:  %.6e\n", tot.min_grad_r_sq);
    printf("  GLOBAL max Psi_norm < 0:    %.6e\n", tot.max_psi_norm);
    printf("  GLOBAL min |dsigma/dt| > 0: %.6e\n", tot.min_cusp_dsigma);
    if (tot.failed == 0 && tot.min_grad_r_sq > 0.0 && tot.max_psi_norm < 0.0 && tot.min_cusp_dsigma > 0.0) {
        printf("  STATUS: PASS (100%% CERTIFIED, 0 FAILED BOXES)\n");
        printf("=====================================================================\n");
        return 0;
    } else {
        printf("  STATUS: FAIL\n");
        printf("=====================================================================\n");
        return 1;
    }
}
