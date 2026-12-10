import Maxwell3.RingNorm

/-!
# Coplanarity and Barycentric Proportionality for Three Point Charges

Proves purely algebraically over ANY `CommRing R` (in particular `R = Real`):
1. `coplanarity_identities`: From the 3D electrostatic equilibrium equations
   `sum_i w_i * (x - p_i) = 0` for 3 charges at `(0,0,0)`, `(x2,y2,0)`, `(x3,y3,0)`,
   we obtain the exact elimination identities:
   - `(w1 + w2 + w3) * z = 0`
   - `det * w2 * z = 0` and `det * w3 * z = 0` where `det = x2 * y3 - y2 * x3`.
2. `coplanarity_theorem`: In any integral domain `R` (no zero divisors), if the
   3 charges are non-collinear (`det != 0`) and `w2 != 0` (or `w3 != 0`), then `z = 0`.
   This holds for ARBITRARY nonzero charge signs (positive OR mixed signs).
3. `barycentric_proportionality`: In the normalized triangle `p1=(0,0), p2=(1,0), p3=(x3,y3)`
   with `z = 0`, equilibrium implies `W * L1 = y3 * w1`, `W * L2 = y3 * w2`, `W * L3 = y3 * w3`
   where `W = w1 + w2 + w3`.
-/

namespace Maxwell3

/-- Variable indices for Coplanarity:
    0: w1, 1: w2, 2: w3, 3: x, 4: y, 5: z, 6: x2, 7: y2, 8: x3, 9: y3 -/
private def vW1 : PExpr := .var 0
private def vW2 : PExpr := .var 1
private def vW3 : PExpr := .var 2
private def vX  : PExpr := .var 3
private def vY  : PExpr := .var 4
private def vZ  : PExpr := .var 5
private def vX2 : PExpr := .var 6
private def vY2 : PExpr := .var 7
private def vX3 : PExpr := .var 8
private def vY3 : PExpr := .var 9

private def eqXExpr : PExpr :=
  .add (.add (.mul vW1 vX) (.mul vW2 (.sub vX vX2))) (.mul vW3 (.sub vX vX3))

private def eqYExpr : PExpr :=
  .add (.add (.mul vW1 vY) (.mul vW2 (.sub vY vY2))) (.mul vW3 (.sub vY vY3))

private def eqZExpr : PExpr :=
  .mul (.add (.add vW1 vW2) vW3) vZ

private def detExpr : PExpr :=
  .sub (.mul vX2 vY3) (.mul vY2 vX3)

/-- Exact polynomial elimination:
    `det * w2 * z = (y3 * x - x3 * y) * eqZ - y3 * z * eqX + x3 * z * eqY`. -/
private def elimW2Rhs : PExpr :=
  .add (.sub (.mul (.sub (.mul vY3 vX) (.mul vX3 vY)) eqZExpr)
             (.mul (.mul vY3 vZ) eqXExpr))
       (.mul (.mul vX3 vZ) eqYExpr)

private theorem norm_elim_w2 :
    norm (.mul (.mul detExpr vW2) vZ) = norm elimW2Rhs := rfl

/-- Exact polynomial elimination:
    `det * w3 * z = (x2 * y - y2 * x) * eqZ + y2 * z * eqX - x2 * z * eqY`. -/
private def elimW3Rhs : PExpr :=
  .sub (.add (.mul (.sub (.mul vX2 vY) (.mul vY2 vX)) eqZExpr)
             (.mul (.mul vY2 vZ) eqXExpr))
       (.mul (.mul vX2 vZ) eqYExpr)

private theorem norm_elim_w3 :
    norm (.mul (.mul detExpr vW3) vZ) = norm elimW3Rhs := rfl

/-- Coplanarity elimination identity over ANY commutative ring `R`. -/
theorem coplanarity_elim_w2 {R : Type} [CommRing R]
    (w1 w2 w3 x y z x2 y2 x3 y3 : R)
    (hx : CommRing.add (CommRing.add (CommRing.mul w1 x) (CommRing.mul w2 (CommRing.sub x x2)))
                       (CommRing.mul w3 (CommRing.sub x x3)) = CommRing.zero)
    (hy : CommRing.add (CommRing.add (CommRing.mul w1 y) (CommRing.mul w2 (CommRing.sub y y2)))
                       (CommRing.mul w3 (CommRing.sub y y3)) = CommRing.zero)
    (hz : CommRing.mul (CommRing.add (CommRing.add w1 w2) w3) z = CommRing.zero) :
    CommRing.mul (CommRing.mul (CommRing.sub (CommRing.mul x2 y3) (CommRing.mul y2 x3)) w2) z =
      CommRing.zero := by
  let env : Nat → R
    | 0 => w1 | 1 => w2 | 2 => w3 | 3 => x | 4 => y
    | 5 => z  | 6 => x2 | 7 => y2 | 8 => x3 | _ => y3
  have h := ring_eq_of_norm env (.mul (.mul detExpr vW2) vZ) elimW2Rhs norm_elim_w2
  change CommRing.mul (CommRing.mul (CommRing.sub (CommRing.mul x2 y3) (CommRing.mul y2 x3)) w2) z =
    CommRing.add
      (CommRing.sub
        (CommRing.mul (CommRing.sub (CommRing.mul y3 x) (CommRing.mul x3 y))
          (CommRing.mul (CommRing.add (CommRing.add w1 w2) w3) z))
        (CommRing.mul (CommRing.mul y3 z)
          (CommRing.add (CommRing.add (CommRing.mul w1 x) (CommRing.mul w2 (CommRing.sub x x2)))
                        (CommRing.mul w3 (CommRing.sub x x3)))))
      (CommRing.mul (CommRing.mul x3 z)
        (CommRing.add (CommRing.add (CommRing.mul w1 y) (CommRing.mul w2 (CommRing.sub y y2)))
                      (CommRing.mul w3 (CommRing.sub y y3)))) at h
  rw [h, hx, hy, hz, CommRing.mul_zero, CommRing.mul_zero, CommRing.mul_zero,
      CommRing.sub, CommRing.neg_zero, CommRing.add_zero, CommRing.add_zero]

/-- **Coplanarity Theorem (Arbitrary Charge Signs):**
    Over any integral domain `R` (in particular `R = Real`), if three point charges
    at `(0,0,0), (x2,y2,0), (x3,y3,0)` are non-collinear (`x2*y3 - y2*x3 != 0`) and
    weight `w2 != 0`, then EVERY 3D electrostatic equilibrium satisfies `z = 0`. -/
theorem coplanarity_theorem {R : Type} [CommRing R]
    (hdom : ∀ a b : R, CommRing.mul a b = CommRing.zero → a = CommRing.zero ∨ b = CommRing.zero)
    (w1 w2 w3 x y z x2 y2 x3 y3 : R)
    (hdet : CommRing.sub (CommRing.mul x2 y3) (CommRing.mul y2 x3) ≠ CommRing.zero)
    (hw2  : w2 ≠ CommRing.zero)
    (hx : CommRing.add (CommRing.add (CommRing.mul w1 x) (CommRing.mul w2 (CommRing.sub x x2)))
                       (CommRing.mul w3 (CommRing.sub x x3)) = CommRing.zero)
    (hy : CommRing.add (CommRing.add (CommRing.mul w1 y) (CommRing.mul w2 (CommRing.sub y y2)))
                       (CommRing.mul w3 (CommRing.sub y y3)) = CommRing.zero)
    (hz : CommRing.mul (CommRing.add (CommRing.add w1 w2) w3) z = CommRing.zero) :
    z = CommRing.zero := by
  have hprod := coplanarity_elim_w2 w1 w2 w3 x y z x2 y2 x3 y3 hx hy hz
  cases hdom _ _ hprod with
  | inl hdw =>
    cases hdom _ _ hdw with
    | inl hd => exact absurd hd hdet
    | inr hw => exact absurd hw hw2
  | inr hz0 => exact hz0

/-! ### Barycentric Proportionality for Normalized Triangle `(0,0), (1,0), (x3,y3)` -/

private def bW1 : PExpr := .var 0
private def bW2 : PExpr := .var 1
private def bW3 : PExpr := .var 2
private def bX  : PExpr := .var 3
private def bY  : PExpr := .var 4
private def bX3 : PExpr := .var 5
private def bY3 : PExpr := .var 6

private def bW : PExpr := .add (.add bW1 bW2) bW3
private def bEqX : PExpr :=
  .add (.add (.mul bW1 bX) (.mul bW2 (.sub bX (.const 1)))) (.mul bW3 (.sub bX bX3))
private def bEqY : PExpr :=
  .add (.add (.mul bW1 bY) (.mul bW2 bY)) (.mul bW3 (.sub bY bY3))

private def bL3 : PExpr := bY
private def bL2 : PExpr := .sub (.mul bX bY3) (.mul bX3 bY)
private def bL1 : PExpr := .add (.mul (.sub (.const 1) bX) bY3) (.mul (.sub bX3 (.const 1)) bY)

private theorem norm_bary_L3 : norm (.sub (.mul bW bL3) (.mul bY3 bW3)) = norm bEqY := rfl
private theorem norm_bary_L2 :
    norm (.sub (.mul bW bL2) (.mul bY3 bW2)) = norm (.sub (.mul bY3 bEqX) (.mul bX3 bEqY)) := rfl
private theorem norm_bary_L1 :
    norm (.sub (.mul bW bL1) (.mul bY3 bW1)) =
    norm (.add (.mul (.sub bX3 (.const 1)) bEqY) (.neg (.mul bY3 bEqX))) := rfl

/-- Exact Barycentric Proportionality Theorem:
    In the plane of `p1=(0,0), p2=(1,0), p3=(x3,y3)`, any equilibrium `(x, y)` satisfies
    `W * L1 = y3 * w1`, `W * L2 = y3 * w2`, and `W * L3 = y3 * w3` where `W = w1 + w2 + w3`. -/
theorem barycentric_proportionality {R : Type} [CommRing R]
    (w1 w2 w3 x y x3 y3 : R)
    (hx : CommRing.add (CommRing.add (CommRing.mul w1 x)
            (CommRing.mul w2 (CommRing.sub x (CommRing.ofInt 1))))
            (CommRing.mul w3 (CommRing.sub x x3)) = CommRing.zero)
    (hy : CommRing.add (CommRing.add (CommRing.mul w1 y) (CommRing.mul w2 y))
            (CommRing.mul w3 (CommRing.sub y y3)) = CommRing.zero) :
    let W  := CommRing.add (CommRing.add w1 w2) w3
    let L3 := y
    let L2 := CommRing.sub (CommRing.mul x y3) (CommRing.mul x3 y)
    let L1 := CommRing.add (CommRing.mul (CommRing.sub (CommRing.ofInt 1) x) y3)
                           (CommRing.mul (CommRing.sub x3 (CommRing.ofInt 1)) y)
    CommRing.mul W L1 = CommRing.mul y3 w1 ∧
    CommRing.mul W L2 = CommRing.mul y3 w2 ∧
    CommRing.mul W L3 = CommRing.mul y3 w3 := by
  let env : Nat → R
    | 0 => w1 | 1 => w2 | 2 => w3 | 3 => x | 4 => y | 5 => x3 | _ => y3
  refine ⟨?_, ?_, ?_⟩
  · have h := ring_eq_of_norm env (.sub (.mul bW bL1) (.mul bY3 bW1))
                (.add (.mul (.sub bX3 (.const 1)) bEqY) (.neg (.mul bY3 bEqX))) norm_bary_L1
    change CommRing.sub
        (CommRing.mul (CommRing.add (CommRing.add w1 w2) w3)
          (CommRing.add (CommRing.mul (CommRing.sub (CommRing.ofInt 1) x) y3)
                        (CommRing.mul (CommRing.sub x3 (CommRing.ofInt 1)) y)))
        (CommRing.mul y3 w1) =
      CommRing.add
        (CommRing.mul (CommRing.sub x3 (CommRing.ofInt 1))
          (CommRing.add (CommRing.add (CommRing.mul w1 y) (CommRing.mul w2 y))
                        (CommRing.mul w3 (CommRing.sub y y3))))
        (CommRing.neg
          (CommRing.mul y3
            (CommRing.add (CommRing.add (CommRing.mul w1 x)
              (CommRing.mul w2 (CommRing.sub x (CommRing.ofInt 1))))
              (CommRing.mul w3 (CommRing.sub x x3))))) at h
    rw [hx, hy, CommRing.mul_zero, CommRing.mul_zero, CommRing.neg_zero, CommRing.add_zero] at h
    exact (CommRing.sub_eq_zero_iff _ _).1 h
  · have h := ring_eq_of_norm env (.sub (.mul bW bL2) (.mul bY3 bW2))
                (.sub (.mul bY3 bEqX) (.mul bX3 bEqY)) norm_bary_L2
    change CommRing.sub
        (CommRing.mul (CommRing.add (CommRing.add w1 w2) w3)
          (CommRing.sub (CommRing.mul x y3) (CommRing.mul x3 y)))
        (CommRing.mul y3 w2) =
      CommRing.sub
        (CommRing.mul y3
          (CommRing.add (CommRing.add (CommRing.mul w1 x)
            (CommRing.mul w2 (CommRing.sub x (CommRing.ofInt 1))))
            (CommRing.mul w3 (CommRing.sub x x3))))
        (CommRing.mul x3
          (CommRing.add (CommRing.add (CommRing.mul w1 y) (CommRing.mul w2 y))
                        (CommRing.mul w3 (CommRing.sub y y3)))) at h
    rw [hx, hy, CommRing.mul_zero, CommRing.mul_zero] at h
    have h0 : CommRing.sub (CommRing.zero : R) CommRing.zero = CommRing.zero := by
      unfold CommRing.sub; rw [CommRing.neg_zero, CommRing.add_zero]
    rw [h0] at h
    exact (CommRing.sub_eq_zero_iff _ _).1 h
  · have h := ring_eq_of_norm env (.sub (.mul bW bL3) (.mul bY3 bW3)) bEqY norm_bary_L3
    change CommRing.sub (CommRing.mul (CommRing.add (CommRing.add w1 w2) w3) y) (CommRing.mul y3 w3) =
      CommRing.add (CommRing.add (CommRing.mul w1 y) (CommRing.mul w2 y))
                   (CommRing.mul w3 (CommRing.sub y y3)) at h
    rw [hy] at h
    exact (CommRing.sub_eq_zero_iff _ _).1 h

end Maxwell3
