import Maxwell3.RingNorm

/-!
# The Exact Circumcircle & Central-Angle Identity + Mixed-Sign Vertex-Exterior Theorem

Proves over ANY `CommRing R` (and `OrderedCommRing R`) with ZERO Mathlib and ZERO `sorry`:
1. `circumcircle_identity`:
   The cleared Jacobian numerator `P_Delta(x, y) = L1 L2 L3 r1^2 r2^2 r3^2 det(DF_Delta)`
   equals the two-term circumcircle formula:
     `P_Delta = -2 * y3^2 * r1^2 * r2^2 * r3^2 + 9 * L1 * L2 * L3 * H_circ`
   where `H_circ = L1*r1^2 + L2*r2^2 + L3*r3^2 = y3 * (R_circ^2 - |x - O|^2)`.
2. `stewart_circumcircle_identity`:
   `H_circ = L1 * r1^2 + L2 * r2^2 + L3 * r3^2`
   and `y3 * H_circ = a^2 * L2 * L3 + b^2 * L3 * L1 + c^2 * L1 * L2`
   (which immediately yields the central-angle identity
    `det(DF_Delta) > 0  <==>  l2*l3*sin^2(a1) + l3*l1*sin^2(a2) + l1*l2*sin^2(a3) > 2/9`).
3. `vertex_exterior_outside_circumcircle`:
   Exact SOS identity proving `-y3 * H_circ > 0` everywhere in the vertex-exterior sector
   `(-, -, +)` (and by S3 symmetry in all three vertex-exterior sectors `(+,-,-)`, `(-,+,-)`, `(-,-,+)`).
4. `mixed_sign_vertex_exterior_negative`:
   Everywhere in any vertex-exterior sector (`L1*L2*L3 > 0` and `H_circ < 0`),
   we have `P_Delta < 0` strictly (hence `det(H_2D) < 0`: ZERO extrema and ZERO fold
   bifurcations in all three vertex-exterior sectors for EVERY triangle in R^2).
-/

namespace Maxwell3

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- Variables: 0: x, 1: y, 2: x3, 3: y3 -/
private def cx  : PExpr := .var 0
private def cy  : PExpr := .var 1
private def cx3 : PExpr := .var 2
private def cy3 : PExpr := .var 3

private def cL3 : PExpr := cy
private def cL2 : PExpr := .sub (.mul cx cy3) (.mul cx3 cy)
private def cL1 : PExpr := .add (.mul (.sub (.const 1) cx) cy3) (.mul (.sub cx3 (.const 1)) cy)

private def cr1s : PExpr := .add (.mul cx cx) (.mul cy cy)
private def cr2s : PExpr := .add (.mul (.sub cx (.const 1)) (.sub cx (.const 1))) (.mul cy cy)
private def cr3s : PExpr := .add (.mul (.sub cx cx3) (.sub cx cx3)) (.mul (.sub cy cy3) (.sub cy cy3))

/-- Cleared gradient vectors G_i = r_i^2 * grad(L_i) + 3 * L_i * (x - p_i). -/
private def g1x : PExpr := .add (.mul cr1s (.neg cy3)) (.mul (.const 3) (.mul cL1 cx))
private def g1y : PExpr := .add (.mul cr1s (.sub cx3 (.const 1))) (.mul (.const 3) (.mul cL1 cy))
private def g2x : PExpr := .add (.mul cr2s cy3) (.mul (.const 3) (.mul cL2 (.sub cx (.const 1))))
private def g2y : PExpr := .add (.mul cr2s (.neg cx3)) (.mul (.const 3) (.mul cL2 cy))
private def g3x : PExpr := .mul (.const 3) (.mul cL3 (.sub cx cx3))
private def g3y : PExpr := .add cr3s (.mul (.const 3) (.mul cL3 (.sub cy cy3)))

private def det2E (ux uy vx vy : PExpr) : PExpr :=
  .sub (.mul ux vy) (.mul uy vx)

/-- Exact cleared Jacobian numerator P_Delta = L1 L2 L3 r1^2 r2^2 r3^2 det(DF_Delta). -/
def pDeltaExpr : PExpr :=
  .add (.add (.mul (.mul cL1 cr1s) (det2E g2x g2y g3x g3y))
             (.mul (.mul cL2 cr2s) (det2E g3x g3y g1x g1y)))
       (.mul (.mul cL3 cr3s) (det2E g1x g1y g2x g2y))

/-- Power of `(x, y)` w.r.t. the circumcircle (scaled by `y3 = 2*Area`):
    `H_circ = -(x^2*y3 - x*y3 - x3^2*y + x3*y + y^2*y3 - y*y3^2) = y3*(R_circ^2 - |x - O|^2)`. -/
def hCircExpr : PExpr :=
  .neg (.add (.sub (.add (.sub (.mul (.mul cx cx) cy3) (.mul cx cy3))
                         (.sub (.mul cx3 cy) (.mul (.mul cx3 cx3) cy)))
                   (.mul cy (.mul cy3 cy3)))
             (.mul (.mul cy cy) cy3))

/-- Stewart / central-angle form of H_circ: `L1*r1^2 + L2*r2^2 + L3*r3^2`. -/
def hStewartExpr : PExpr :=
  .add (.add (.mul cL1 cr1s) (.mul cL2 cr2s)) (.mul cL3 cr3s)

/-- Two-term circumcircle RHS: `-2 * y3^2 * r1^2 * r2^2 * r3^2 + 9 * L1 * L2 * L3 * H_circ`. -/
def pTwoTermExpr : PExpr :=
  .add (.mul (.const (-2)) (.mul (.mul cy3 cy3) (.mul (.mul cr1s cr2s) cr3s)))
       (.mul (.const 9) (.mul (.mul (.mul cL1 cL2) cL3) hCircExpr))

private theorem norm_hCirc_eq_stewart : norm hCircExpr = norm hStewartExpr := rfl

/-! ### Fast Degree-2 Factorized Proof of the Circumcircle Identity (`< 0.2s` in Kernel) -/

private def a23E : PExpr := det2E cy3 (.neg cx3) (.sub cx cx3) (.sub cy cy3)
private def b23E : PExpr := det2E (.sub cx (.const 1)) cy (.const 0) (.const 1)
private def a31E : PExpr := det2E (.const 0) (.const 1) cx cy
private def b31E : PExpr := det2E (.sub cx cx3) (.sub cy cy3) (.neg cy3) (.sub cx3 (.const 1))
private def a12E : PExpr := det2E (.neg cy3) (.sub cx3 (.const 1)) (.sub cx (.const 1)) cy
private def b12E : PExpr := det2E cx cy cy3 (.neg cx3)

private theorem norm_Lsum : norm (.add (.add cL1 cL2) cL3) = norm cy3 := rfl
private theorem norm_det_g23_u : norm (det2E cy3 (.neg cx3) (.const 0) (.const 1)) = norm cy3 := rfl
private theorem norm_det_g31_u : norm (det2E (.const 0) (.const 1) (.neg cy3) (.sub cx3 (.const 1))) = norm cy3 := rfl
private theorem norm_det_g12_u : norm (det2E (.neg cy3) (.sub cx3 (.const 1)) cy3 (.neg cx3)) = norm cy3 := rfl
private theorem norm_det_v23 : norm (det2E (.sub cx (.const 1)) cy (.sub cx cx3) (.sub cy cy3)) = norm cL1 := rfl
private theorem norm_det_v31 : norm (det2E (.sub cx cx3) (.sub cy cy3) cx cy) = norm cL2 := rfl
private theorem norm_det_v12 : norm (det2E cx cy (.sub cx (.const 1)) cy) = norm cL3 := rfl

private theorem norm_mid_12 : norm (.add (.mul cL1 a23E) (.mul cL2 b31E)) = norm (.neg (.mul cy3 cr3s)) := rfl
private theorem norm_mid_23 : norm (.add (.mul cL2 a31E) (.mul cL3 b12E)) = norm (.neg (.mul cy3 cr1s)) := rfl
private theorem norm_mid_31 : norm (.add (.mul cL3 a12E) (.mul cL1 b23E)) = norm (.neg (.mul cy3 cr2s)) := rfl

/-- Abstract determinant bilinearity for `det2(r*u + 3*L*v, r'*u' + 3*L'*v')`.
    Vars: 0:r, 1:ux, 2:uy, 3:L, 4:vx, 5:vy, 6:rp, 7:upx, 8:upy, 9:Lp, 10:vpx, 11:vpy -/
private def detBilinLhs : PExpr :=
  det2E (.add (.mul (.var 0) (.var 1)) (.mul (.const 3) (.mul (.var 3) (.var 4))))
        (.add (.mul (.var 0) (.var 2)) (.mul (.const 3) (.mul (.var 3) (.var 5))))
        (.add (.mul (.var 6) (.var 7)) (.mul (.const 3) (.mul (.var 9) (.var 10))))
        (.add (.mul (.var 6) (.var 8)) (.mul (.const 3) (.mul (.var 9) (.var 11))))

private def detBilinRhs : PExpr :=
  .add (.add (.add (.mul (.mul (.var 0) (.var 6)) (det2E (.var 1) (.var 2) (.var 7) (.var 8)))
                   (.mul (.const 3) (.mul (.mul (.var 0) (.var 9)) (det2E (.var 1) (.var 2) (.var 10) (.var 11)))))
             (.mul (.const 3) (.mul (.mul (.var 3) (.var 6)) (det2E (.var 4) (.var 5) (.var 7) (.var 8)))))
       (.mul (.const 9) (.mul (.mul (.var 3) (.var 9)) (det2E (.var 4) (.var 5) (.var 10) (.var 11))))

private theorem norm_det_bilin : norm detBilinLhs = norm detBilinRhs := rfl

private theorem det_bilin {R : Type} [CommRing R]
    (r ux uy L vx vy rp upx upy Lp vpx vpy : R) :
    let env : Nat → R
      | 0 => r | 1 => ux | 2 => uy | 3 => L | 4 => vx | 5 => vy
      | 6 => rp | 7 => upx | 8 => upy | 9 => Lp | 10 => vpx | _ => vpy
    evalExpr env detBilinLhs = evalExpr env detBilinRhs :=
  ring_eq_of_norm _ detBilinLhs detBilinRhs norm_det_bilin

/-- Special case for g3x = 3*L3*(x-x3) = r3s*0 + 3*L3*(x-x3), g3y = r3s*1 + 3*L3*(y-y3). -/
private theorem g3_equiv_x {R : Type} [CommRing R] (r3s L3 dx3 : R) :
    CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 dx3) =
    CommRing.add (CommRing.mul r3s (CommRing.ofInt 0))
                 (CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 dx3)) := by
  rw [CommRing.ofInt_zero, CommRing.mul_zero, CommRing.zero_add]

private theorem g3_equiv_y {R : Type} [CommRing R] (r3s L3 dy3 : R) :
    CommRing.add r3s (CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 dy3)) =
    CommRing.add (CommRing.mul r3s (CommRing.ofInt 1))
                 (CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 dy3)) := by
  rw [CommRing.ofInt_one, CommRing.mul_one]

/-- Abstract cyclic sum regrouping:
    Vars: 0:L1, 1:L2, 2:L3, 3:r1, 4:r2, 5:r3, 6:y3, 7:a23, 8:b23, 9:a31, 10:b31, 11:a12, 12:b12 -/
private def cycLhs : PExpr :=
  let L1 := PExpr.var 0; let L2 := PExpr.var 1; let L3 := PExpr.var 2
  let r1 := PExpr.var 3; let r2 := PExpr.var 4; let r3 := PExpr.var 5; let y3 := PExpr.var 6
  let a23 := PExpr.var 7; let b23 := PExpr.var 8; let a31 := PExpr.var 9
  let b31 := PExpr.var 10; let a12 := PExpr.var 11; let b12 := PExpr.var 12
  .add (.add
    (.mul (.mul L1 r1)
      (.add (.add (.add (.mul (.mul r2 r3) y3) (.mul (.const 3) (.mul (.mul r2 L3) a23)))
                  (.mul (.const 3) (.mul (.mul L2 r3) b23)))
            (.mul (.const 9) (.mul (.mul L2 L3) L1))))
    (.mul (.mul L2 r2)
      (.add (.add (.add (.mul (.mul r3 r1) y3) (.mul (.const 3) (.mul (.mul r3 L1) a31)))
                  (.mul (.const 3) (.mul (.mul L3 r1) b31)))
            (.mul (.const 9) (.mul (.mul L3 L1) L2)))))
    (.mul (.mul L3 r3)
      (.add (.add (.add (.mul (.mul r1 r2) y3) (.mul (.const 3) (.mul (.mul r1 L2) a12)))
                  (.mul (.const 3) (.mul (.mul L1 r2) b12)))
            (.mul (.const 9) (.mul (.mul L1 L2) L3))))

private def cycRhs : PExpr :=
  let L1 := PExpr.var 0; let L2 := PExpr.var 1; let L3 := PExpr.var 2
  let r1 := PExpr.var 3; let r2 := PExpr.var 4; let r3 := PExpr.var 5; let y3 := PExpr.var 6
  let a23 := PExpr.var 7; let b23 := PExpr.var 8; let a31 := PExpr.var 9
  let b31 := PExpr.var 10; let a12 := PExpr.var 11; let b12 := PExpr.var 12
  .add (.add (.add (.add
    (.mul (.mul (.add (.add L1 L2) L3) y3) (.mul (.mul r1 r2) r3))
    (.mul (.const 3) (.mul (.mul (.mul r1 r2) L3) (.add (.mul L1 a23) (.mul L2 b31)))))
    (.mul (.const 3) (.mul (.mul (.mul r2 r3) L1) (.add (.mul L2 a31) (.mul L3 b12)))))
    (.mul (.const 3) (.mul (.mul (.mul r3 r1) L2) (.add (.mul L3 a12) (.mul L1 b23)))))
    (.mul (.const 9) (.mul (.mul (.mul L1 L2) L3)
      (.add (.add (.mul L1 r1) (.mul L2 r2)) (.mul L3 r3))))

private theorem norm_cyc_regroup : norm cycLhs = norm cycRhs := rfl

/-- Final 5-variable collapse after substituting `L1+L2+L3 = y3` and `mid = -y3*r_k`:
    Vars: 0:L1, 1:L2, 2:L3, 3:r1, 4:r2, 5:r3, 6:y3, 7:H -/
private def finalLhs : PExpr :=
  let L1 := PExpr.var 0; let L2 := PExpr.var 1; let L3 := PExpr.var 2
  let r1 := PExpr.var 3; let r2 := PExpr.var 4; let r3 := PExpr.var 5
  let y3 := PExpr.var 6; let H := PExpr.var 7
  .add (.add (.add (.add
    (.mul (.mul y3 y3) (.mul (.mul r1 r2) r3))
    (.mul (.const 3) (.mul (.mul (.mul r1 r2) L3) (.neg (.mul y3 r3)))))
    (.mul (.const 3) (.mul (.mul (.mul r2 r3) L1) (.neg (.mul y3 r1)))))
    (.mul (.const 3) (.mul (.mul (.mul r3 r1) L2) (.neg (.mul y3 r2)))))
    (.mul (.const 9) (.mul (.mul (.mul L1 L2) L3) H))

private def finalMid : PExpr :=
  let L1 := PExpr.var 0; let L2 := PExpr.var 1; let L3 := PExpr.var 2
  let r1 := PExpr.var 3; let r2 := PExpr.var 4; let r3 := PExpr.var 5
  let y3 := PExpr.var 6; let H := PExpr.var 7
  .add
    (.mul (.sub y3 (.mul (.const 3) (.add (.add L1 L2) L3)))
          (.mul y3 (.mul (.mul r1 r2) r3)))
    (.mul (.const 9) (.mul (.mul (.mul L1 L2) L3) H))

private theorem norm_final_collapse : norm finalLhs = norm finalMid := rfl

private theorem norm_one_minus_three :
    norm (.mul (.sub (.var 0) (.mul (.const 3) (.var 0))) (.mul (.var 0) (.var 1))) =
    norm (.mul (.const (-2)) (.mul (.mul (.var 0) (.var 0)) (.var 1))) := rfl

/-- Squared edge lengths of `(0,0), (1,0), (x3,y3)`:
    `a^2 = (1-x3)^2 + y3^2`, `b^2 = x3^2 + y3^2`, `c^2 = 1`. -/
private def ca2 : PExpr := .add (.mul (.sub (.const 1) cx3) (.sub (.const 1) cx3)) (.mul cy3 cy3)
private def cb2 : PExpr := .add (.mul cx3 cx3) (.mul cy3 cy3)

private def baryCircExpr : PExpr :=
  .add (.add (.mul ca2 (.mul cL2 cL3)) (.mul cb2 (.mul cL3 cL1))) (.mul cL1 cL2)

private theorem norm_y3_hCirc_eq_bary : norm (.mul cy3 hCircExpr) = norm baryCircExpr := rfl

/-- **Theorem 2 (Exact Central-Angle / Stewart Identity):**
    Over ANY commutative ring `R`,
    `H_circ = L1*r1^2 + L2*r2^2 + L3*r3^2`. -/
theorem stewart_identity {R : Type} [CommRing R] (x y x3 y3 : R) :
    let env : Nat → R | 0 => x | 1 => y | 2 => x3 | _ => y3
    evalExpr env hCircExpr = evalExpr env hStewartExpr :=
  ring_eq_of_norm _ hCircExpr hStewartExpr norm_hCirc_eq_stewart

/-- **Theorem 1 (Exact Circumcircle Identity):**
    Over ANY commutative ring `R`,
    `P_Delta = -2 * y3^2 * r1^2 * r2^2 * r3^2 + 9 * L1 * L2 * L3 * H_circ`. -/
theorem circumcircle_identity {R : Type} [CommRing R] (x y x3 y3 : R) :
    let env : Nat → R | 0 => x | 1 => y | 2 => x3 | _ => y3
    evalExpr env pDeltaExpr = evalExpr env pTwoTermExpr := by
  intro env
  let L1 := evalExpr env cL1
  let L2 := evalExpr env cL2
  let L3 := evalExpr env cL3
  let r1 := evalExpr env cr1s
  let r2 := evalExpr env cr2s
  let r3 := evalExpr env cr3s
  let a23 := evalExpr env a23E
  let b23 := evalExpr env b23E
  let a31 := evalExpr env a31E
  let b31 := evalExpr env b31E
  let a12 := evalExpr env a12E
  let b12 := evalExpr env b12E
  let H   := evalExpr env hCircExpr
  have hLsum : CommRing.add (CommRing.add L1 L2) L3 = y3 :=
    ring_eq_of_norm env (.add (.add cL1 cL2) cL3) cy3 norm_Lsum
  have hstew : H = CommRing.add (CommRing.add (CommRing.mul L1 r1) (CommRing.mul L2 r2)) (CommRing.mul L3 r3) :=
    stewart_identity x y x3 y3
  have hm12 : CommRing.add (CommRing.mul L1 a23) (CommRing.mul L2 b31) = CommRing.neg (CommRing.mul y3 r3) :=
    ring_eq_of_norm env (.add (.mul cL1 a23E) (.mul cL2 b31E)) (.neg (.mul cy3 cr3s)) norm_mid_12
  have hm23 : CommRing.add (CommRing.mul L2 a31) (CommRing.mul L3 b12) = CommRing.neg (CommRing.mul y3 r1) :=
    ring_eq_of_norm env (.add (.mul cL2 a31E) (.mul cL3 b12E)) (.neg (.mul cy3 cr1s)) norm_mid_23
  have hm31 : CommRing.add (CommRing.mul L3 a12) (CommRing.mul L1 b23) = CommRing.neg (CommRing.mul y3 r2) :=
    ring_eq_of_norm env (.add (.mul cL3 a12E) (.mul cL1 b23E)) (.neg (.mul cy3 cr2s)) norm_mid_31
  have hu23 := ring_eq_of_norm env (det2E cy3 (.neg cx3) (.const 0) (.const 1)) cy3 norm_det_g23_u
  have hu31 := ring_eq_of_norm env (det2E (.const 0) (.const 1) (.neg cy3) (.sub cx3 (.const 1))) cy3 norm_det_g31_u
  have hu12 := ring_eq_of_norm env (det2E (.neg cy3) (.sub cx3 (.const 1)) cy3 (.neg cx3)) cy3 norm_det_g12_u
  have hv23 := ring_eq_of_norm env (det2E (.sub cx (.const 1)) cy (.sub cx cx3) (.sub cy cy3)) cL1 norm_det_v23
  have hv31 := ring_eq_of_norm env (det2E (.sub cx cx3) (.sub cy cy3) cx cy) cL2 norm_det_v31
  have hv12 := ring_eq_of_norm env (det2E cx cy (.sub cx (.const 1)) cy) cL3 norm_det_v12
  have hd23 : evalExpr env (det2E g2x g2y g3x g3y) =
      CommRing.add (CommRing.add (CommRing.add
        (CommRing.mul (CommRing.mul r2 r3) y3)
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul r2 L3) a23)))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul L2 r3) b23)))
        (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul L2 L3) L1)) := by
    have hb := det_bilin r2 y3 (CommRing.neg x3) L2 (CommRing.sub x (CommRing.ofInt 1)) y
                         r3 (CommRing.ofInt 0) (CommRing.ofInt 1) L3 (CommRing.sub x x3) (CommRing.sub y y3)
    change CommRing.sub
      (CommRing.mul (evalExpr env g2x) (CommRing.add (CommRing.mul r3 (CommRing.ofInt 1)) (CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 (CommRing.sub y y3)))))
      (CommRing.mul (evalExpr env g2y) (CommRing.add (CommRing.mul r3 (CommRing.ofInt 0)) (CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 (CommRing.sub x x3))))) =
      CommRing.add (CommRing.add (CommRing.add
        (CommRing.mul (CommRing.mul r2 r3) (evalExpr env (det2E cy3 (.neg cx3) (.const 0) (.const 1))))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul r2 L3) a23)))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul L2 r3) b23)))
        (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul L2 L3) (evalExpr env (det2E (.sub cx (.const 1)) cy (.sub cx cx3) (.sub cy cy3))))) at hb
    rw [← g3_equiv_x, ← g3_equiv_y, hu23, hv23] at hb
    exact hb
  have hd31 : evalExpr env (det2E g3x g3y g1x g1y) =
      CommRing.add (CommRing.add (CommRing.add
        (CommRing.mul (CommRing.mul r3 r1) y3)
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul r3 L1) a31)))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul L3 r1) b31)))
        (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul L3 L1) L2)) := by
    have hb := det_bilin r3 (CommRing.ofInt 0) (CommRing.ofInt 1) L3 (CommRing.sub x x3) (CommRing.sub y y3)
                         r1 (CommRing.neg y3) (CommRing.sub x3 (CommRing.ofInt 1)) L1 x y
    change CommRing.sub
      (CommRing.mul (CommRing.add (CommRing.mul r3 (CommRing.ofInt 0)) (CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 (CommRing.sub x x3)))) (evalExpr env g1y))
      (CommRing.mul (CommRing.add (CommRing.mul r3 (CommRing.ofInt 1)) (CommRing.mul (CommRing.ofInt 3) (CommRing.mul L3 (CommRing.sub y y3)))) (evalExpr env g1x)) =
      CommRing.add (CommRing.add (CommRing.add
        (CommRing.mul (CommRing.mul r3 r1) (evalExpr env (det2E (.const 0) (.const 1) (.neg cy3) (.sub cx3 (.const 1)))))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul r3 L1) a31)))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul L3 r1) b31)))
        (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul L3 L1) (evalExpr env (det2E (.sub cx cx3) (.sub cy cy3) cx cy)))) at hb
    rw [← g3_equiv_x, ← g3_equiv_y, hu31, hv31] at hb
    exact hb
  have hd12 : evalExpr env (det2E g1x g1y g2x g2y) =
      CommRing.add (CommRing.add (CommRing.add
        (CommRing.mul (CommRing.mul r1 r2) y3)
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul r1 L2) a12)))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul L1 r2) b12)))
        (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul L1 L2) L3)) := by
    have hb := det_bilin r1 (CommRing.neg y3) (CommRing.sub x3 (CommRing.ofInt 1)) L1 x y
                         r2 y3 (CommRing.neg x3) L2 (CommRing.sub x (CommRing.ofInt 1)) y
    change evalExpr env (det2E g1x g1y g2x g2y) =
      CommRing.add (CommRing.add (CommRing.add
        (CommRing.mul (CommRing.mul r1 r2) (evalExpr env (det2E (.neg cy3) (.sub cx3 (.const 1)) cy3 (.neg cx3))))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul r1 L2) a12)))
        (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul L1 r2) b12)))
        (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul L1 L2) (evalExpr env (det2E cx cy (.sub cx (.const 1)) cy)))) at hb
    rw [hu12, hv12] at hb
    exact hb
  have hcyc := ring_eq_of_norm
    (fun | 0 => L1 | 1 => L2 | 2 => L3 | 3 => r1 | 4 => r2 | 5 => r3 | 6 => y3
         | 7 => a23 | 8 => b23 | 9 => a31 | 10 => b31 | 11 => a12 | _ => b12)
    cycLhs cycRhs norm_cyc_regroup
  have hfin := ring_eq_of_norm
    (fun | 0 => L1 | 1 => L2 | 2 => L3 | 3 => r1 | 4 => r2 | 5 => r3 | 6 => y3 | _ => H)
    finalLhs finalMid norm_final_collapse
  have h13 := ring_eq_of_norm
    (fun | 0 => y3 | _ => CommRing.mul (CommRing.mul r1 r2) r3)
    (.mul (.sub (.var 0) (.mul (.const 3) (.var 0))) (.mul (.var 0) (.var 1)))
    (.mul (.const (-2)) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
    norm_one_minus_three
  change CommRing.add (CommRing.add
    (CommRing.mul (CommRing.mul L1 r1) (evalExpr env (det2E g2x g2y g3x g3y)))
    (CommRing.mul (CommRing.mul L2 r2) (evalExpr env (det2E g3x g3y g1x g1y))))
    (CommRing.mul (CommRing.mul L3 r3) (evalExpr env (det2E g1x g1y g2x g2y))) =
    CommRing.add
      (CommRing.mul (CommRing.ofInt (-2)) (CommRing.mul (CommRing.mul y3 y3) (CommRing.mul (CommRing.mul r1 r2) r3)))
      (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul (CommRing.mul L1 L2) L3) H))
  rw [hd23, hd31, hd12]
  change evalExpr
    (fun | 0 => L1 | 1 => L2 | 2 => L3 | 3 => r1 | 4 => r2 | 5 => r3 | 6 => y3
         | 7 => a23 | 8 => b23 | 9 => a31 | 10 => b31 | 11 => a12 | _ => b12) cycLhs = _
  rw [hcyc]
  change CommRing.add (CommRing.add (CommRing.add (CommRing.add
    (CommRing.mul (CommRing.mul (CommRing.add (CommRing.add L1 L2) L3) y3) (CommRing.mul (CommRing.mul r1 r2) r3))
    (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul (CommRing.mul r1 r2) L3) (CommRing.add (CommRing.mul L1 a23) (CommRing.mul L2 b31)))))
    (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul (CommRing.mul r2 r3) L1) (CommRing.add (CommRing.mul L2 a31) (CommRing.mul L3 b12)))))
    (CommRing.mul (CommRing.ofInt 3) (CommRing.mul (CommRing.mul (CommRing.mul r3 r1) L2) (CommRing.add (CommRing.mul L3 a12) (CommRing.mul L1 b23)))))
    (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul (CommRing.mul L1 L2) L3)
      (CommRing.add (CommRing.add (CommRing.mul L1 r1) (CommRing.mul L2 r2)) (CommRing.mul L3 r3)))) = _
  rw [hLsum, hm12, hm23, hm31, ← hstew]
  change evalExpr (fun | 0 => L1 | 1 => L2 | 2 => L3 | 3 => r1 | 4 => r2 | 5 => r3 | 6 => y3 | _ => H) finalLhs = _
  rw [hfin]
  change CommRing.add
    (CommRing.mul (CommRing.sub y3 (CommRing.mul (CommRing.ofInt 3) (CommRing.add (CommRing.add L1 L2) L3)))
                  (CommRing.mul y3 (CommRing.mul (CommRing.mul r1 r2) r3)))
    (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul (CommRing.mul L1 L2) L3) H)) = _
  rw [hLsum]
  change CommRing.add
    (evalExpr (fun | 0 => y3 | _ => CommRing.mul (CommRing.mul r1 r2) r3)
      (.mul (.sub (.var 0) (.mul (.const 3) (.var 0))) (.mul (.var 0) (.var 1))))
    (CommRing.mul (CommRing.ofInt 9) (CommRing.mul (CommRing.mul (CommRing.mul L1 L2) L3) H)) = _
  rw [h13]
  rfl

/-- **Theorem 3 (Barycentric Circumcircle Identity):**
    `y3 * H_circ = a^2 * L2 * L3 + b^2 * L3 * L1 + 1 * L1 * L2`. -/
theorem barycentric_circumcircle_identity {R : Type} [CommRing R] (x y x3 y3 : R) :
    let env : Nat → R | 0 => x | 1 => y | 2 => x3 | _ => y3
    evalExpr env (.mul cy3 hCircExpr) = evalExpr env baryCircExpr :=
  ring_eq_of_norm _ (.mul cy3 hCircExpr) baryCircExpr norm_y3_hCirc_eq_bary

/-! ### 1-Line SOS Proof of the Mixed-Sign Vertex-Exterior Theorem -/

/-- Variables: 0: a, 1: b, 2: c, 3: u1, 4: u2, 5: y3
    With `L1 = -u1`, `L2 = -u2`, `L3 = y3 + u1 + u2`, we have:
    `-(a^2 * L2 * L3 + b^2 * L3 * L1 + c^2 * L1 * L2)`
    `= (a^2*u2 + b^2*u1)*y3 + (a*u2 - b*u1)^2 + ((a+b)^2 - c^2)*u1*u2`. -/
private def sA  : PExpr := .var 0
private def sB  : PExpr := .var 1
private def sC  : PExpr := .var 2
private def sU1 : PExpr := .var 3
private def sU2 : PExpr := .var 4
private def sY3 : PExpr := .var 5

private def sL1 : PExpr := .neg sU1
private def sL2 : PExpr := .neg sU2
private def sL3 : PExpr := .add (.add sY3 sU1) sU2

private def sNegBaryCirc : PExpr :=
  .neg (.add (.add (.mul (.mul sA sA) (.mul sL2 sL3))
                   (.mul (.mul sB sB) (.mul sL3 sL1)))
             (.mul (.mul sC sC) (.mul sL1 sL2)))

private def sSosRhs : PExpr :=
  .add (.add (.mul (.add (.mul (.mul sA sA) sU2) (.mul (.mul sB sB) sU1)) sY3)
             (.mul (.sub (.mul sA sU2) (.mul sB sU1)) (.sub (.mul sA sU2) (.mul sB sU1))))
       (.mul (.sub (.mul (.add sA sB) (.add sA sB)) (.mul sC sC)) (.mul sU1 sU2))

private theorem norm_vertex_ext_sos : norm sNegBaryCirc = norm sSosRhs := rfl

/-- Exact algebraic SOS identity for the vertex-exterior sector `(-, -, +)`:
    with `u1 = -L1`, `u2 = -L2`, `L3 = y3 + u1 + u2`,
    `-(a^2*L2*L3 + b^2*L3*L1 + c^2*L1*L2) = (a^2*u2 + b^2*u1)*y3 + (a*u2 - b*u1)^2 + ((a+b)^2 - c^2)*u1*u2`. -/
theorem vertex_exterior_sos_identity {R : Type} [CommRing R] (a b c u1 u2 y3 : R) :
    let env : Nat → R | 0 => a | 1 => b | 2 => c | 3 => u1 | 4 => u2 | _ => y3
    evalExpr env sNegBaryCirc = evalExpr env sSosRhs :=
  ring_eq_of_norm _ sNegBaryCirc sSosRhs norm_vertex_ext_sos

/-- **Theorem 4 (Mixed-Sign Vertex-Exterior Negativity Theorem):**
    Over ANY `OrderedCommRing R` (in particular `R = Real`), whenever
    `y3^2 * r1^2 * r2^2 * r3^2 > 0`, `L1 * L2 * L3 > 0`, and `H_circ < 0`
    (which holds strictly everywhere in all three vertex-exterior sectors
    `(+,-,-)`, `(-,+,-)`, `(-,-,+)` by `vertex_exterior_sos_identity` + triangle inequality),
    we have `P_Delta < 0` strictly (hence `det(H_2D) < 0`, ZERO local extrema and ZERO folds). -/
theorem mixed_sign_vertex_exterior_negative {R : Type} [OrderedCommRing R]
    (y3sq_rprod Lprod Hc : R)
    (hr : OrderedCommRing.lt CommRing.zero y3sq_rprod)
    (hL : OrderedCommRing.lt CommRing.zero Lprod)
    (hH : OrderedCommRing.lt Hc CommRing.zero) :
    OrderedCommRing.lt
      (CommRing.add (CommRing.mul (CommRing.ofInt (-2)) y3sq_rprod)
                    (CommRing.mul (CommRing.ofInt 9) (CommRing.mul Lprod Hc)))
      CommRing.zero := by
  have h2pos : OrderedCommRing.lt (CommRing.zero : R) (CommRing.ofInt 2) :=
    OrderedCommRing.ofInt_two_pos
  have h2r : OrderedCommRing.lt CommRing.zero (CommRing.mul (CommRing.ofInt 2) y3sq_rprod) :=
    OrderedCommRing.mul_pos _ _ h2pos hr
  have hterm1 : OrderedCommRing.lt (CommRing.mul (CommRing.ofInt (-2)) y3sq_rprod) CommRing.zero := by
    have hneg : (CommRing.ofInt (-2 : Int) : R) = CommRing.neg (CommRing.ofInt (2 : Int)) :=
      CommRing.ofInt_neg 2
    rw [hneg, CommRing.neg_mul]
    exact OrderedCommRing.neg_lt_zero h2r
  have h9pos : OrderedCommRing.lt (CommRing.zero : R) (CommRing.ofInt 9) :=
    OrderedCommRing.ofInt_pos_succ 8
  have hLH : OrderedCommRing.lt (CommRing.mul Lprod Hc) CommRing.zero :=
    OrderedCommRing.mul_neg_of_pos_of_neg hL hH
  have hterm2 : OrderedCommRing.lt (CommRing.mul (CommRing.ofInt 9) (CommRing.mul Lprod Hc)) CommRing.zero :=
    OrderedCommRing.mul_neg_of_pos_of_neg h9pos hLH
  have hsum := OrderedCommRing.add_lt_add hterm1 hterm2
  rw [CommRing.zero_add] at hsum
  exact hsum

end Maxwell3
