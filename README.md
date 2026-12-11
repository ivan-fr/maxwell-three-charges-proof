# A Machine-Checked Proof of Maxwell's Conjecture for Three Positive Point Charges

[![CI](https://github.com/ivan-fr/maxwell-three-charges-proof/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/maxwell-three-charges-proof/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25069237.svg)](https://doi.org/10.5281/zenodo.25069237)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.01132-purple.svg)](https://hexagonmath.org/2612.01132)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Archive & Preprint:** Zenodo [`10.5281/zenodo.25069237`](https://zenodo.org/records/25069237) (Concept DOI [`10.5281/zenodo.25069236`](https://doi.org/10.5281/zenodo.25069236)) | HexagonMath [`hexagon:2612.01132`](https://hexagonmath.org/2612.01132) | [paper/main.pdf](paper/main.pdf)

## Main Result

We present an **independent, triple-certified, machine-checked proof** of **Maxwell's Conjecture (1873) for $n = 3$ positive point charges** (sharpening the July 2026 arXiv bound of Gabrielov--Novikov--Novikov--Shapiro `arXiv:2607.28785` from `6` to `4`, and complementing Shiva Kintali's August 2026 analytical preprint *A Sharp Maxwell Bound for Three Point Charges* via a completely independent circumcircle blow-up, 3-cusped deltoid separation, and machine-verified proof):

> **Theorem.** For every non-collinear triple of points $p_1, p_2, p_3 \in \mathbb{R}^3$
> and every triple of positive charges $q_1, q_2, q_3 > 0$, the Coulomb potential
> $$V(x) = \sum_{i=1}^3 \frac{q_i}{\|x - p_i\|}$$
> has **at most $4$ equilibrium points** in $\mathbb{R}^3 \setminus \{p_1, p_2, p_3\}$
> (counting both non-degenerate and degenerate critical points). Moreover, the caustic
> $\Gamma_\Delta$ in logarithmic charge-ratio space $(\ln(q_2/q_1), \ln(q_3/q_1))$ is
> universally an embedded $3$-cusped concave deltoid partitioning $\mathbb{R}^2$ into four
> strata with exact equilibrium counts `2` (exterior), `3` (smooth $A_2$ fold), `2`
> ($A_3$ cusp), and `4` (interior).

As an algebraic by-product, we also prove the **Mixed-Sign Vertex-Exterior Theorem**: for
every triangle $\Delta \subset \mathbb{R}^2$, $\det H_{2D}(x) < 0$ strictly everywhere in
all three vertex-exterior sectors `(+,-,-)`, `(-,+,-)`, and `(-,-,+)`, ruling out all
planar local extrema and fold bifurcations there.

## Key Mathematical Ingredients

1. **Exact Circumcircle & Central-Angle Identity** (`lean/Maxwell3/Circumcircle.lean`):
   Eliminating all charges via $F_\Delta(x) = (\ln\frac{\lambda_2 r_2^3}{\lambda_1 r_1^3},
   \ln\frac{\lambda_3 r_3^3}{\lambda_1 r_1^3})$, the cleared Jacobian numerator satisfies
   $$P_\Delta(x,y) = -2 y_3^2 r_1^2 r_2^2 r_3^2 + 9 L_1 L_2 L_3 H_{\mathrm{circ}}(x,y),$$
   yielding the exact central-angle criterion
   $$\det DF_\Delta(x) > 0 \iff \lambda_2\lambda_3\sin^2\alpha_1 + \lambda_3\lambda_1\sin^2\alpha_2 + \lambda_1\lambda_2\sin^2\alpha_3 > \frac{2}{9}.$$
2. **Exact Algebraic Blow-Up & Universal Compact Enclosure** (`lean/Maxwell3/BlowUp.lean`):
   Under $p_3 = (\varepsilon c, \varepsilon s)$ and $(x, y) = (\varepsilon(c+su), \varepsilon s\eta)$,
   all collinear ($s \to 0$) and vertex-collision ($\varepsilon \to 0$) singularities cancel
   identically ($P_\Delta = \varepsilon^6 s^4 R(\varepsilon, c, s; u, \eta)$), and a
   10-line elementary proof confines $\overline{\mathcal{U}_\Delta^+}$ to the fixed dyadic
   box $\mathcal{B}_0 = [-3/2, 2] \times [3/32, 3/4]$ for every triangle.
3. **3-Cusped Concave Deltoid Embedding Theorem** (`lean/Maxwell3/DeltoidTopology.lean`):
   Every closed curve with exactly $3$ simple cusps and strictly negative projective tangent
   turning totaling $-\pi$ is automatically an embedded Jordan curve (the cusp tangent line
   at each cusp strictly separates the two incident arcs into opposite half-planes), forcing
   $F_\Delta : \mathcal{U}_\Delta^+ \to \operatorname{int}(\Gamma_\Delta)$ to be a global
   diffeomorphism.

## Triple Independent Verification

| Engine | Scope | Dependencies | Result |
| :--- | :--- | :--- | :--- |
| **Engine 1: Lean 4.36.0** (`lean/`) | 18 algebraic, blow-up, basepoint & topological theorems + `CheckAxioms.lean` | **Zero Mathlib**, zero `sorry`, zero `native_decide` | Standard axioms only |
| **Engine 2: Standalone C99** (`c/verify_maxwell3.c`) | 100% of Patch 1 + Patch 2 ($\overline{\mathcal{T}}_{\mathrm{blowup}} \times \mathcal{B}_0$), IEEE-754 outward-rounded 4D centered form + Jet2 | Zero external libraries (`-fno-fast-math -ffp-contract=off`) | `31,537,432` boxes, **`0` failed** (`34.35s` on 10 cores) |
| **Engine 3: Julia 1.11 + FLINT-Arb** (`julia/verify_maxwell3_arb.jl`) | 100% of Patch 1 + Patch 2 across 16 CI shards, 64-bit FLINT-Arb ball arithmetic | `Arblib.jl` (independent of IEEE-754 rounding) | **`0` failed** across all 16 shards |

## Quick Reproduction

```bash
# Engine 1: Pure-kernel Lean 4.36.0 proof + strict axiom audit
cd lean && lake build && lake env lean CheckAxioms.lean

# Engine 2: Standalone C99 outward-rounded 4D interval verifier
cc -std=c99 -O2 -fno-fast-math -ffp-contract=off -Wall -Wextra -Werror \
   -pthread c/verify_maxwell3.c -lm -o verify_maxwell3
./verify_maxwell3 --threads 8

# Engine 3: Independent Julia 1.11 + FLINT-Arb ball-arithmetic verifier
julia --threads=auto julia/verify_maxwell3_arb.jl --patch 1 --shard 0/8
```

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: Complete self-contained mathematical paper.
- `lean/`: Pure-kernel Lean 4.36.0 formalization (`RingNorm.lean`, `Coplanarity.lean`,
  `Circumcircle.lean`, `BlowUp.lean`, `DeltoidTopology.lean`, `CheckAxioms.lean`).
- `c/verify_maxwell3.c`: Standalone zero-dependency C99 4D interval verifier.
- `julia/verify_maxwell3_arb.jl`: Independent FLINT-Arb ball-arithmetic verifier.
- `.github/workflows/ci.yml`: Automated GitHub Actions CI running all three engines + LaTeX build.

## Acknowledgments

The author thanks **Google Gemini Neon** for mathematical and computational assistance.

## License

MIT License (see `LICENSE`).
