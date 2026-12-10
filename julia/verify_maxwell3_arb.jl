#!/usr/bin/env julia
#=
Independent FLINT-Arb Arbitrary-Precision Ball Arithmetic Verifier (Julia 1.11 + Arblib.jl)
for Maxwell's Conjecture for n = 3 Positive Point Charges (Closing 6 -> 4).

Author: Ivan Besevic (Independent Researcher)
License: MIT

Completely independent of IEEE-754 hardware rounding modes: every real operation
uses FLINT-Arb rigorous midpoint-radius ball arithmetic (Arblib.jl, prec = 64 bits).

Certifies over 100.000% of the blown-up compactified 2D triangle moduli space:
  Patch 1: c in [0, 1/2],     s = sqrt(1 - c^2), rho in [0, 1], eps = 2*c*rho
  Patch 2: s in [0, 111/128], c = sqrt(1 - s^2), rho in [0, 1], eps = rho/(2*c)
and over the analytically-proved universal compact enclosure:
  B0 = [-3/2, 2] x [3/32, 3/4].

Usage:
  julia --threads=auto julia/verify_maxwell3_arb.jl --patch 1 --shard 0/8
  julia --threads=auto julia/verify_maxwell3_arb.jl --patch 0 --shard 0/1
=#

using Arblib
using Base.Threads

const PREC = 64
const ARB_ZERO = Arb(0; prec=PREC)
const ARB_ONE  = Arb(1; prec=PREC)
const ARB_TWO  = Arb(2; prec=PREC)
const ARB_THREE = Arb(3; prec=PREC)
const ARB_NINE = Arb(9; prec=PREC)

@inline function arb_iv(lo::Float64, hi::Float64)::Arb
    Arb((Arf(lo; prec=PREC), Arf(hi; prec=PREC)); prec=PREC)
end

@inline function arb_pt(x::Float64)::Arb
    Arb(Arf(x; prec=PREC); prec=PREC)
end

@inline function arb_inter(a::Arb, b::Arb)::Arb
    alo, ahi = getinterval(Arf, a)
    blo, bhi = getinterval(Arf, b)
    lo = alo > blo ? alo : blo
    hi = ahi < bhi ? ahi : bhi
    lo <= hi || error("FATAL: empty Arb intersection!")
    Arb((lo, hi); prec=PREC)
end

@inline function arb_lo_f64(a::Arb)::Float64
    Float64(getinterval(Arf, a)[1])
end

@inline function arb_hi_f64(a::Arb)::Float64
    Float64(getinterval(Arf, a)[2])
end

@inline function arb_abs_max(a::Arb)::Float64
    lo, hi = getinterval(Arf, a)
    max(abs(Float64(lo)), abs(Float64(hi)))
end

# ---------------- 4-Variable Gradient AD over Arb (4D Centered Form) ----------------

struct Grad4
    v::Arb
    d1::Arb
    d2::Arb
    d3::Arb
    d4::Arb
end

@inline g4_const(v::Arb) = Grad4(v, ARB_ZERO, ARB_ZERO, ARB_ZERO, ARB_ZERO)
@inline g4_var1(v::Arb)  = Grad4(v, ARB_ONE,  ARB_ZERO, ARB_ZERO, ARB_ZERO)
@inline g4_var2(v::Arb)  = Grad4(v, ARB_ZERO, ARB_ONE,  ARB_ZERO, ARB_ZERO)
@inline g4_var3(v::Arb)  = Grad4(v, ARB_ZERO, ARB_ZERO, ARB_ONE,  ARB_ZERO)
@inline g4_var4(v::Arb)  = Grad4(v, ARB_ZERO, ARB_ZERO, ARB_ZERO, ARB_ONE)

@inline Base.:+(a::Grad4, b::Grad4) = Grad4(a.v + b.v, a.d1 + b.d1, a.d2 + b.d2, a.d3 + b.d3, a.d4 + b.d4)
@inline Base.:-(a::Grad4, b::Grad4) = Grad4(a.v - b.v, a.d1 - b.d1, a.d2 - b.d2, a.d3 - b.d3, a.d4 - b.d4)
@inline g4_scale(a::Grad4, k::Arb)  = Grad4(a.v * k, a.d1 * k, a.d2 * k, a.d3 * k, a.d4 * k)

@inline function Base.:*(a::Grad4, b::Grad4)
    Grad4(
        a.v * b.v,
        a.d1 * b.v + a.v * b.d1,
        a.d2 * b.v + a.v * b.d2,
        a.d3 * b.v + a.v * b.d3,
        a.d4 * b.v + a.v * b.d4,
    )
end

@inline function g4_sq(a::Grad4)
    two_v = ARB_TWO * a.v
    Grad4(a.v * a.v, two_v * a.d1, two_v * a.d2, two_v * a.d3, two_v * a.d4)
end

@inline function g4_sqrt(a::Grad4)
    sv = sqrt(a.v)
    inv2s = ARB_ONE / (ARB_TWO * sv)
    Grad4(sv, a.d1 * inv2s, a.d2 * inv2s, a.d3 * inv2s, a.d4 * inv2s)
end

@inline function g4_recip(a::Grad4)
    iv = ARB_ONE / a.v
    neg_iv2 = -(iv * iv)
    Grad4(iv, a.d1 * neg_iv2, a.d2 * neg_iv2, a.d3 * neg_iv2, a.d4 * neg_iv2)
end

# ---------------- 2-Variable Jet2 & Jet1 AD over Arb ----------------

struct Jet2
    v::Arb
    du::Arb
    de::Arb
    duu::Arb
    due::Arb
    dee::Arb
end

@inline j2_const(v::Arb) = Jet2(v, ARB_ZERO, ARB_ZERO, ARB_ZERO, ARB_ZERO, ARB_ZERO)
@inline j2_var_u(u::Arb) = Jet2(u, ARB_ONE,  ARB_ZERO, ARB_ZERO, ARB_ZERO, ARB_ZERO)
@inline j2_var_e(e::Arb) = Jet2(e, ARB_ZERO, ARB_ONE,  ARB_ZERO, ARB_ZERO, ARB_ZERO)

@inline Base.:+(a::Jet2, b::Jet2) = Jet2(a.v + b.v, a.du + b.du, a.de + b.de, a.duu + b.duu, a.due + b.due, a.dee + b.dee)
@inline Base.:-(a::Jet2, b::Jet2) = Jet2(a.v - b.v, a.du - b.du, a.de - b.de, a.duu - b.duu, a.due - b.due, a.dee - b.dee)
@inline j2_scale(a::Jet2, k::Arb) = Jet2(a.v * k, a.du * k, a.de * k, a.duu * k, a.due * k, a.dee * k)

@inline function Base.:*(a::Jet2, b::Jet2)
    Jet2(
        a.v * b.v,
        a.du * b.v + a.v * b.du,
        a.de * b.v + a.v * b.de,
        a.duu * b.v + ARB_TWO * (a.du * b.du) + a.v * b.duu,
        a.due * b.v + a.du * b.de + a.de * b.du + a.v * b.due,
        a.dee * b.v + ARB_TWO * (a.de * b.de) + a.v * b.dee,
    )
end

@inline function j2_sq(a::Jet2)
    Jet2(
        a.v * a.v,
        ARB_TWO * a.v * a.du,
        ARB_TWO * a.v * a.de,
        ARB_TWO * (a.du * a.du + a.v * a.duu),
        ARB_TWO * (a.du * a.de + a.v * a.due),
        ARB_TWO * (a.de * a.de + a.v * a.dee),
    )
end

@inline function j2_recip(a::Jet2)
    inv  = ARB_ONE / a.v
    inv2 = inv * inv
    inv3 = inv2 * inv
    Jet2(
        inv,
        -(a.du * inv2),
        -(a.de * inv2),
        ARB_TWO * (a.du * a.du) * inv3 - a.duu * inv2,
        ARB_TWO * (a.du * a.de) * inv3 - a.due * inv2,
        ARB_TWO * (a.de * a.de) * inv3 - a.dee * inv2,
    )
end

struct Jet1
    v::Arb
    du::Arb
    de::Arb
end

@inline j1_from_j2(j::Jet2) = Jet1(j.v, j.du, j.de)
@inline Base.:+(a::Jet1, b::Jet1) = Jet1(a.v + b.v, a.du + b.du, a.de + b.de)
@inline Base.:*(a::Jet1, b::Jet1) = Jet1(a.v * b.v, a.du * b.v + a.v * b.du, a.de * b.v + a.v * b.de)

# ---------------- Exact Dyadic 4D Box & Blow-Up Evaluators ----------------

struct Box4
    p_lo::Float64;   p_hi::Float64
    rho_lo::Float64; rho_hi::Float64
    u_lo::Float64;   u_hi::Float64
    eta_lo::Float64; eta_hi::Float64
end

@inline function eval_params(patch::Int, p::Arb, rho::Arb)
    if patch == 1
        c = p
        s = sqrt(ARB_ONE - p * p)
        eps = ARB_TWO * p * rho
        return (eps, c, s)
    else
        s = p
        c = sqrt(ARB_ONE - p * p)
        eps = rho / (ARB_TWO * c)
        return (eps, c, s)
    end
end

@inline function eval_r_poly(eps::Arb, c::Arb, s::Arb, u::Arb, eta::Arb)
    om  = ARB_ONE - eta
    a   = c * om + s * u
    b   = om - eps * a
    cs  = c + s * u
    se  = s * eta
    r1  = cs * cs + se * se
    dx2 = ARB_ONE - eps * cs
    dy2 = eps * se
    r2  = dx2 * dx2 + dy2 * dy2
    r3  = u * u + om * om
    term = eps * b * r1 + a * r2 + eps * (s * s) * eta * r3
    r   = ARB_NINE * a * b * eta * term - ARB_TWO * r1 * r2 * r3
    return (a, b, r)
end

@inline function eval_r_4d_centered(patch::Int, bx::Box4)
    p_iv   = arb_iv(bx.p_lo, bx.p_hi)
    rho_iv = arb_iv(bx.rho_lo, bx.rho_hi)
    u_iv   = arb_iv(bx.u_lo, bx.u_hi)
    eta_iv = arb_iv(bx.eta_lo, bx.eta_hi)

    eps0, c0, s0 = eval_params(patch, p_iv, rho_iv)
    a0, b0, r0 = eval_r_poly(eps0, c0, s0, u_iv, eta_iv)
    if Arblib.isnonpositive(a0) || Arblib.isnonpositive(b0) || Arblib.isnegative(r0) || Arblib.ispositive(r0)
        return (a0, b0, r0, (1.0, 1.0, 1.0, 1.0))
    end

    one_g = g4_const(ARB_ONE)
    pg   = g4_var1(p_iv)
    rhog = g4_var2(rho_iv)
    ug   = g4_var3(u_iv)
    eg   = g4_var4(eta_iv)

    if patch == 1
        cg   = pg
        sg   = g4_sqrt(one_g - g4_sq(pg))
        epsg = g4_scale(pg, ARB_TWO) * rhog
    else
        sg   = pg
        cg   = g4_sqrt(one_g - g4_sq(pg))
        epsg = rhog * g4_recip(g4_scale(cg, ARB_TWO))
    end

    omg  = one_g - eg
    ag   = cg * omg + sg * ug
    bg   = omg - epsg * ag
    csg  = cg + sg * ug
    seg  = sg * eg
    r1g  = g4_sq(csg) + g4_sq(seg)
    dx2g = one_g - epsg * csg
    dy2g = epsg * seg
    r2g  = g4_sq(dx2g) + g4_sq(dy2g)
    r3g  = g4_sq(ug) + g4_sq(omg)
    termg = epsg * bg * r1g + ag * r2g + epsg * g4_sq(sg) * eg * r3g
    rg   = g4_scale(ag * bg * eg * termg, ARB_NINE) - g4_scale(r1g * r2g * r3g, ARB_TWO)

    pm = 0.5 * (bx.p_lo + bx.p_hi)
    rm = 0.5 * (bx.rho_lo + bx.rho_hi)
    um = 0.5 * (bx.u_lo + bx.u_hi)
    em = 0.5 * (bx.eta_lo + bx.eta_hi)

    eps_m, c_m, s_m = eval_params(patch, arb_pt(pm), arb_pt(rm))
    a_m, b_m, r_m = eval_r_poly(eps_m, c_m, s_m, arb_pt(um), arb_pt(em))

    dp = p_iv   - arb_pt(pm)
    dr = rho_iv - arb_pt(rm)
    du = u_iv   - arb_pt(um)
    de = eta_iv - arb_pt(em)

    a_mv = a_m + ag.d1 * dp + ag.d2 * dr + ag.d3 * du + ag.d4 * de
    b_mv = b_m + bg.d1 * dp + bg.d2 * dr + bg.d3 * du + bg.d4 * de
    r_mv = r_m + rg.d1 * dp + rg.d2 * dr + rg.d3 * du + rg.d4 * de

    gabs = (arb_abs_max(rg.d1), arb_abs_max(rg.d2), arb_abs_max(rg.d3), arb_abs_max(rg.d4))
    return (arb_inter(a0, a_mv), arb_inter(b0, b_mv), arb_inter(r0, r_mv), gabs)
end

# Return codes: 0 = split, 1 = pruned_neg, 2 = pruned_pos, 3 = cert_noncusp, 4 = cert_cusp
function check_sigma_box(patch::Int, bx::Box4)
    p_iv   = arb_iv(bx.p_lo, bx.p_hi)
    rho_iv = arb_iv(bx.rho_lo, bx.rho_hi)
    u_iv   = arb_iv(bx.u_lo, bx.u_hi)
    eta_iv = arb_iv(bx.eta_lo, bx.eta_hi)

    eps, c, s = eval_params(patch, p_iv, rho_iv)

    one_j = j2_const(ARB_ONE)
    eps_j = j2_const(eps)
    c_j   = j2_const(c)
    s_j   = j2_const(s)
    u_j   = j2_var_u(u_iv)
    e_j   = j2_var_e(eta_iv)
    om_j  = one_j - e_j

    a_j = c_j * om_j + s_j * u_j
    b_j = om_j - eps_j * a_j
    if !Arblib.ispositive(a_j.v) || !Arblib.ispositive(b_j.v) || !Arblib.ispositive(eta_iv)
        return (0, 0.0, 0.0, 0.0)
    end

    cs_j  = c_j + s_j * u_j
    se_j  = s_j * e_j
    r1_j  = j2_sq(cs_j) + j2_sq(se_j)
    dx2_j = one_j - eps_j * cs_j
    dy2_j = eps_j * se_j
    r2_j  = j2_sq(dx2_j) + j2_sq(dy2_j)
    r3_j  = j2_sq(u_j) + j2_sq(om_j)
    if !Arblib.ispositive(r1_j.v) || !Arblib.ispositive(r2_j.v) || !Arblib.ispositive(r3_j.v)
        return (0, 0.0, 0.0, 0.0)
    end

    term_j = eps_j * b_j * r1_j + a_j * r2_j + eps_j * j2_sq(s_j) * e_j * r3_j
    r_j    = j2_scale(a_j * b_j * e_j * term_j, ARB_NINE) - j2_scale(r1_j * r2_j * r3_j, ARB_TWO)

    if Arblib.isnegative(r_j.v)
        return (1, 0.0, 0.0, 0.0)
    end
    if Arblib.ispositive(r_j.v)
        return (2, 0.0, 0.0, 0.0)
    end

    # (C1) Smoothness: |grad_{u,eta} R|^2 > 0
    gr2 = r_j.du * r_j.du + r_j.de * r_j.de
    if !Arblib.ispositive(gr2)
        return (0, 0.0, 0.0, 0.0)
    end

    inv_a  = j2_recip(a_j)
    inv_b  = j2_recip(b_j)
    inv_c  = j2_recip(e_j)
    inv_r1 = j2_recip(r1_j)
    inv_r2 = j2_recip(r2_j)
    inv_r3 = j2_recip(r3_j)

    j11 = inv_a + eps_j * inv_b - j2_scale(eps_j * dx2_j * inv_r2, ARB_THREE) - j2_scale(cs_j * inv_r1, ARB_THREE)
    j12 = u_j * inv_a * inv_b + j2_scale(j2_sq(eps_j) * se_j * inv_r2, ARB_THREE) - j2_scale(se_j * inv_r1, ARB_THREE)
    j21 = eps_j * s_j * inv_b + j2_scale(u_j * inv_r3, ARB_THREE) - j2_scale(s_j * cs_j * inv_r1, ARB_THREE)
    j22 = inv_c + (one_j - eps_j * c_j) * inv_b - j2_scale(om_j * inv_r3, ARB_THREE) - j2_scale(s_j * se_j * inv_r1, ARB_THREE)

    tu = Jet1(r_j.de, r_j.due, r_j.dee)
    te = Jet1(-r_j.du, -r_j.duu, -r_j.due)

    j11_1 = j1_from_j2(j11)
    j12_1 = j1_from_j2(j12)
    j21_1 = j1_from_j2(j21)
    j22_1 = j1_from_j2(j22)

    jt1 = j11_1 * tu + j12_1 * te
    jt2 = j21_1 * tu + j22_1 * te

    for col in 1:2
        w1 = col == 1 ? j11_1 : j12_1
        w2 = col == 1 ? j21_1 : j22_1

        # (C2) |w_k|^2 > 0
        wn2 = w1.v * w1.v + w2.v * w2.v
        if !Arblib.ispositive(wn2)
            continue
        end

        # (C3) Psi_k = det(w_k, Dw_k * T) < 0
        dw1_t = w1.du * tu.v + w1.de * te.v
        dw2_t = w2.du * tu.v + w2.de * te.v
        psi   = w1.v * dw2_t - w2.v * dw1_t
        if !Arblib.isnegative(psi)
            continue
        end

        # Since Arblib.isnegative(psi), Arblib.ispositive(wn2), and Arblib.ispositive(gr2)
        # all hold rigorously, psi_hi < 0 and denom_hi >= |w_k|^2 * |T| > 0, giving the exact
        # rigorous negative upper bound psi / (|w_k|^2 * |T|) <= psi_hi / denom_hi < 0.
        psi_norm_hi = arb_hi_f64(psi) / (arb_hi_f64(wn2) * sqrt(arb_hi_f64(gr2)))
        gr2_lo = arb_lo_f64(gr2)

        # (C4) sigma = (J*T) . w_k, dsigma = grad(sigma) . T
        sigma = jt1 * w1 + jt2 * w2
        if !Arblib.contains_zero(sigma.v)
            return (3, gr2_lo, psi_norm_hi, 0.0)
        end
        dsigma = sigma.du * tu.v + sigma.de * te.v
        if !Arblib.contains_zero(dsigma)
            dlo = Arblib.ispositive(dsigma) ? arb_lo_f64(dsigma) : -arb_hi_f64(dsigma)
            return (4, gr2_lo, psi_norm_hi, dlo)
        end
    end
    return (0, 0.0, 0.0, 0.0)
end

mutable struct Stats
    visited::Int64
    pruned_tri::Int64
    pruned_r_neg::Int64
    pruned_r_pos::Int64
    cert_sigma::Int64
    cert_cusp::Int64
    failed::Int64
    max_depth::Int
    min_grad_r_sq::Float64
    max_psi_norm::Float64
    min_cusp_dsigma::Float64
end

Stats() = Stats(0, 0, 0, 0, 0, 0, 0, 0, Inf, -Inf, Inf)

function merge_stats!(dst::Stats, src::Stats)
    dst.visited         += src.visited
    dst.pruned_tri      += src.pruned_tri
    dst.pruned_r_neg    += src.pruned_r_neg
    dst.pruned_r_pos    += src.pruned_r_pos
    dst.cert_sigma      += src.cert_sigma
    dst.cert_cusp       += src.cert_cusp
    dst.failed          += src.failed
    dst.max_depth        = max(dst.max_depth, src.max_depth)
    dst.min_grad_r_sq    = min(dst.min_grad_r_sq, src.min_grad_r_sq)
    dst.max_psi_norm     = max(dst.max_psi_norm, src.max_psi_norm)
    dst.min_cusp_dsigma  = min(dst.min_cusp_dsigma, src.min_cusp_dsigma)
end

function verify_tile(patch::Int, root::Box4)::Stats
    st = Stats()
    stack = Vector{Tuple{Box4, Int}}()
    sizehint!(stack, 4096)
    push!(stack, (root, 0))

    floor_w = (0.6, 0.35, 0.7, 1.2)

    while !isempty(stack)
        bx, depth = pop!(stack)
        st.visited += 1
        if depth > st.max_depth
            st.max_depth = depth
        end

        a, b, r, gabs = eval_r_4d_centered(patch, bx)
        if Arblib.isnonpositive(a) || Arblib.isnonpositive(b)
            st.pruned_tri += 1
            continue
        end
        if Arblib.isnegative(r)
            st.pruned_r_neg += 1
            continue
        end
        if Arblib.ispositive(r)
            st.pruned_r_pos += 1
            continue
        end

        code, gr2_lo, psi_hi, dsig_lo = check_sigma_box(patch, bx)
        if code == 1
            st.pruned_r_neg += 1; continue
        elseif code == 2
            st.pruned_r_pos += 1; continue
        elseif code == 3
            st.cert_sigma += 1
            st.min_grad_r_sq = min(st.min_grad_r_sq, gr2_lo)
            st.max_psi_norm  = max(st.max_psi_norm, psi_hi)
            continue
        elseif code == 4
            st.cert_cusp += 1
            st.min_grad_r_sq   = min(st.min_grad_r_sq, gr2_lo)
            st.max_psi_norm    = max(st.max_psi_norm, psi_hi)
            st.min_cusp_dsigma = min(st.min_cusp_dsigma, dsig_lo)
            continue
        end

        if depth >= 56
            st.failed += 1
            continue
        end

        w1 = (bx.p_hi   - bx.p_lo)   * (gabs[1] + floor_w[1])
        w2 = (bx.rho_hi - bx.rho_lo) * (gabs[2] + floor_w[2])
        w3 = (bx.u_hi   - bx.u_lo)   * (gabs[3] + floor_w[3])
        w4 = (bx.eta_hi - bx.eta_lo) * (gabs[4] + floor_w[4])

        if w1 >= w2 && w1 >= w3 && w1 >= w4
            m = 0.5 * (bx.p_lo + bx.p_hi)
            push!(stack, (Box4(bx.p_lo, m, bx.rho_lo, bx.rho_hi, bx.u_lo, bx.u_hi, bx.eta_lo, bx.eta_hi), depth + 1))
            push!(stack, (Box4(m, bx.p_hi, bx.rho_lo, bx.rho_hi, bx.u_lo, bx.u_hi, bx.eta_lo, bx.eta_hi), depth + 1))
        elseif w2 >= w3 && w2 >= w4
            m = 0.5 * (bx.rho_lo + bx.rho_hi)
            push!(stack, (Box4(bx.p_lo, bx.p_hi, bx.rho_lo, m, bx.u_lo, bx.u_hi, bx.eta_lo, bx.eta_hi), depth + 1))
            push!(stack, (Box4(bx.p_lo, bx.p_hi, m, bx.rho_hi, bx.u_lo, bx.u_hi, bx.eta_lo, bx.eta_hi), depth + 1))
        elseif w3 >= w4
            m = 0.5 * (bx.u_lo + bx.u_hi)
            push!(stack, (Box4(bx.p_lo, bx.p_hi, bx.rho_lo, bx.rho_hi, bx.u_lo, m, bx.eta_lo, bx.eta_hi), depth + 1))
            push!(stack, (Box4(bx.p_lo, bx.p_hi, bx.rho_lo, bx.rho_hi, m, bx.u_hi, bx.eta_lo, bx.eta_hi), depth + 1))
        else
            m = 0.5 * (bx.eta_lo + bx.eta_hi)
            push!(stack, (Box4(bx.p_lo, bx.p_hi, bx.rho_lo, bx.rho_hi, bx.u_lo, bx.u_hi, bx.eta_lo, m), depth + 1))
            push!(stack, (Box4(bx.p_lo, bx.p_hi, bx.rho_lo, bx.rho_hi, bx.u_lo, bx.u_hi, m, bx.eta_hi), depth + 1))
        end
    end
    return st
end

function run_patch(patch::Int, p_lo::Float64, p_hi::Float64, shard_id::Int, n_shards::Int)::Stats
    np, nr = 16, 16
    tiles = Box4[]
    idx = 0
    for ip in 0:(np - 1)
        pl = p_lo + (p_hi - p_lo) * (ip / np)
        ph = (ip + 1 == np) ? p_hi : p_lo + (p_hi - p_lo) * ((ip + 1) / np)
        for ir in 0:(nr - 1)
            if idx % n_shards == shard_id
                rl = ir / nr
                rh = (ir + 1) / nr
                push!(tiles, Box4(pl, ph, rl, rh, -1.5, 2.0, 0.09375, 0.75))
            end
            idx += 1
        end
    end

    results = Vector{Stats}(undef, length(tiles))
    Threads.@threads for i in eachindex(tiles)
        results[i] = verify_tile(patch, tiles[i])
    end

    tot = Stats()
    for r in results
        merge_stats!(tot, r)
    end
    return tot
end

function main()
    only_patch = 0
    shard_id   = 0
    n_shards   = 1

    i = 1
    while i <= length(ARGS)
        if ARGS[i] == "--patch" && i < length(ARGS)
            only_patch = parse(Int, ARGS[i + 1]); i += 2
        elseif ARGS[i] == "--shard" && i < length(ARGS)
            parts = split(ARGS[i + 1], "/")
            shard_id = parse(Int, parts[1])
            n_shards = parse(Int, parts[2])
            i += 2
        else
            i += 1
        end
    end

    s_max = 111.0 / 128.0
    @assert s_max * s_max > 0.75

    t0 = time()
    println("=== JULIA FLINT-ARB (Arblib.jl) RIGOROUS 4D VERIFIER FOR MAXWELL n=3 ===")
    println("Arb precision=$(PREC) bits | threads=$(Threads.nthreads()) | patch=$(only_patch) | shard=$(shard_id)/$(n_shards)")

    tot = Stats()
    if only_patch == 0 || only_patch == 1
        t1 = time()
        s1 = run_patch(1, 0.0, 0.5, shard_id, n_shards)
        println("[PATCH 1] $(round(time() - t1; digits=3))s: visited=$(s1.visited) cert_Sigma=$(s1.cert_sigma) cert_Cusp=$(s1.cert_cusp) max_depth=$(s1.max_depth) failed=$(s1.failed)")
        println("  margins: min|grad R|^2=$(s1.min_grad_r_sq), max Psi_norm=$(s1.max_psi_norm), min|dsigma/dt|=$(s1.min_cusp_dsigma)")
        merge_stats!(tot, s1)
    end
    if only_patch == 0 || only_patch == 2
        t2 = time()
        s2 = run_patch(2, 0.0, s_max, shard_id, n_shards)
        println("[PATCH 2] $(round(time() - t2; digits=3))s: visited=$(s2.visited) cert_Sigma=$(s2.cert_sigma) cert_Cusp=$(s2.cert_cusp) max_depth=$(s2.max_depth) failed=$(s2.failed)")
        println("  margins: min|grad R|^2=$(s2.min_grad_r_sq), max Psi_norm=$(s2.max_psi_norm), min|dsigma/dt|=$(s2.min_cusp_dsigma)")
        merge_stats!(tot, s2)
    end

    println("=====================================================================")
    println("TOTAL FLINT-ARB SUMMARY ($(round(time() - t0; digits=3))s): visited=$(tot.visited) cert_Sigma=$(tot.cert_sigma) cert_Cusp=$(tot.cert_cusp) failed=$(tot.failed)")
    println("  min|grad R|^2=$(tot.min_grad_r_sq), max Psi_norm=$(tot.max_psi_norm), min|dsigma/dt|=$(tot.min_cusp_dsigma)")
    if tot.failed == 0 && tot.min_grad_r_sq > 0.0 && tot.max_psi_norm < 0.0 && tot.min_cusp_dsigma > 0.0
        println("  STATUS: PASS (FLINT-ARB 100% CERTIFIED, 0 FAILED BOXES)")
        exit(0)
    else
        println("  STATUS: FAIL")
        exit(1)
    end
end

main()
