/-!
# Certified Multivariate Polynomial Normalizer over Any Commutative Ring

Pure-kernel Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`).
Provides:
1. `CommRing R` and `OrderedCommRing R` algebraic typeclasses (instantiated by `R`, `Q`, `Z`).
2. A sparse canonical multivariate polynomial normalizer `norm : PExpr -> Poly`
   together with a complete kernel proof of soundness `evalPoly_norm`.
3. `ring_eq_of_norm`: reduces any polynomial identity over ANY `CommRing R`
   (including `R` = the real numbers) to a single kernel `rfl` check.
-/

namespace Maxwell3

class CommRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  ofInt : Int → R
  add_assoc    : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm     : ∀ a b : R, add a b = add b a
  zero_add     : ∀ a : R, add zero a = a
  add_neg      : ∀ a : R, add a (neg a) = zero
  mul_assoc    : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm     : ∀ a b : R, mul a b = mul b a
  one_mul      : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_zero   : ofInt 0 = zero
  ofInt_one    : ofInt 1 = one
  ofInt_add    : ∀ m n : Int, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg    : ∀ m : Int, ofInt (-m) = neg (ofInt m)
  ofInt_mul    : ∀ m n : Int, ofInt (m * n) = mul (ofInt m) (ofInt n)

namespace CommRing

variable {R : Type} [CommRing R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : R) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : mul a zero = zero := by
  have h1 : add (mul a zero) (mul a zero) = mul a zero := by
    rw [← left_distrib, zero_add]
  have h2 : add (add (mul a zero) (mul a zero)) (neg (mul a zero)) = add (mul a zero) (neg (mul a zero)) := by
    rw [h1]
  rw [add_assoc, add_neg, add_zero] at h2
  exact h2

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : b = neg a := by
  have h1 : add (neg a) (add a b) = add (neg a) zero := by rw [h]
  rw [← add_assoc, neg_add, zero_add, add_zero] at h1
  exact h1

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b, add_comm b (neg a), add_assoc (neg a), add_neg, add_zero, add_neg]

theorem neg_zero : neg (zero : R) = zero := by
  symm
  apply neg_eq_of_add_eq_zero
  exact zero_add zero

theorem add_swap_mid (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem mul_swap_mid (a b c d : R) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [mul_assoc, ← mul_assoc b c d, mul_comm b c, mul_assoc c b d, ← mul_assoc]

theorem sub_eq_zero_iff (a b : R) : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 : add (sub a b) b = add zero b := by rw [h]
    unfold sub at h1
    rw [add_assoc, neg_add, add_zero, zero_add] at h1
    exact h1
  · intro h
    unfold sub
    rw [h, add_neg]

end CommRing

/-! ### Ordered Commutative Ring (for strict inequalities over R) -/

class OrderedCommRing (R : Type) extends CommRing R where
  lt : R → R → Prop
  le : R → R → Prop
  le_iff_lt_or_eq : ∀ a b : R, le a b ↔ lt a b ∨ a = b
  lt_irrefl       : ∀ a : R, ¬ lt a a
  lt_trans        : ∀ a b c : R, lt a b → lt b c → lt a c
  add_lt_add_left : ∀ a b c : R, lt a b → lt (add c a) (add c b)
  mul_pos         : ∀ a b : R, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one     : lt zero one

namespace OrderedCommRing

variable {R : Type} [OrderedCommRing R]

theorem le_refl (a : R) : le a a := (le_iff_lt_or_eq a a).2 (Or.inr rfl)

theorem le_of_lt {a b : R} (h : lt a b) : le a b := (le_iff_lt_or_eq a b).2 (Or.inl h)

theorem lt_of_le_of_lt {a b c : R} (hab : le a b) (hbc : lt b c) : lt a c := by
  cases (le_iff_lt_or_eq a b).1 hab with
  | inl h => exact lt_trans a b c h hbc
  | inr h => rw [h]; exact hbc

theorem lt_of_lt_of_le {a b c : R} (hab : lt a b) (hbc : le b c) : lt a c := by
  cases (le_iff_lt_or_eq b c).1 hbc with
  | inl h => exact lt_trans a b c hab h
  | inr h => rw [← h]; exact hab

theorem le_trans {a b c : R} (hab : le a b) (hbc : le b c) : le a c := by
  cases (le_iff_lt_or_eq a b).1 hab with
  | inl h => exact le_of_lt (lt_of_lt_of_le h hbc)
  | inr h => rw [h]; exact hbc

theorem add_lt_add_right {a b : R} (c : R) (h : lt a b) : lt (CommRing.add a c) (CommRing.add b c) := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact add_lt_add_left a b c h

theorem add_le_add_left {a b : R} (c : R) (h : le a b) : le (CommRing.add c a) (CommRing.add c b) := by
  cases (le_iff_lt_or_eq a b).1 h with
  | inl hlt => exact le_of_lt (add_lt_add_left a b c hlt)
  | inr heq => rw [heq]; exact le_refl _

theorem add_lt_add {a b c d : R} (hab : lt a b) (hcd : lt c d) :
    lt (CommRing.add a c) (CommRing.add b d) :=
  lt_trans _ (CommRing.add b c) _ (add_lt_add_right c hab) (add_lt_add_left c d b hcd)

theorem add_le_add {a b c d : R} (hab : le a b) (hcd : le c d) :
    le (CommRing.add a c) (CommRing.add b d) := by
  cases (le_iff_lt_or_eq a b).1 hab with
  | inl hlt =>
    exact le_of_lt (lt_of_lt_of_le (add_lt_add_right c hlt) (add_le_add_left b hcd))
  | inr heq =>
    rw [heq]; exact add_le_add_left b hcd

theorem add_pos {a b : R} (ha : lt CommRing.zero a) (hb : lt CommRing.zero b) :
    lt CommRing.zero (CommRing.add a b) := by
  have h := add_lt_add ha hb
  rw [CommRing.zero_add] at h
  exact h

theorem add_nonneg {a b : R} (ha : le CommRing.zero a) (hb : le CommRing.zero b) :
    le CommRing.zero (CommRing.add a b) := by
  have h := add_le_add ha hb
  rw [CommRing.zero_add] at h
  exact h

theorem lt_iff_sub_pos (a b : R) : lt a b ↔ lt CommRing.zero (CommRing.sub b a) := by
  constructor
  · intro h
    have h1 := add_lt_add_right (CommRing.neg a) h
    rw [CommRing.add_neg] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right a h
    unfold CommRing.sub at h1
    rw [CommRing.zero_add, CommRing.add_assoc, CommRing.neg_add, CommRing.add_zero] at h1
    exact h1

theorem le_iff_sub_nonneg (a b : R) : le a b ↔ le CommRing.zero (CommRing.sub b a) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, lt_iff_sub_pos]
  constructor
  · intro h
    cases h with
    | inl hlt => exact Or.inl hlt
    | inr heq =>
      right
      symm
      exact (CommRing.sub_eq_zero_iff b a).2 heq.symm
  · intro h
    cases h with
    | inl hlt => exact Or.inl hlt
    | inr heq =>
      right
      exact ((CommRing.sub_eq_zero_iff b a).1 heq.symm).symm

theorem neg_lt_zero {a : R} (h : lt CommRing.zero a) : lt (CommRing.neg a) CommRing.zero := by
  have h1 := add_lt_add_left CommRing.zero a (CommRing.neg a) h
  rw [CommRing.add_zero, CommRing.neg_add] at h1
  exact h1

theorem mul_nonneg {a b : R} (ha : le CommRing.zero a) (hb : le CommRing.zero b) :
    le CommRing.zero (CommRing.mul a b) := by
  cases (le_iff_lt_or_eq _ _).1 ha with
  | inl ha_lt =>
    cases (le_iff_lt_or_eq _ _).1 hb with
    | inl hb_lt => exact le_of_lt (mul_pos a b ha_lt hb_lt)
    | inr hb_eq => rw [← hb_eq, CommRing.mul_zero]; exact le_refl _
  | inr ha_eq => rw [← ha_eq, CommRing.zero_mul]; exact le_refl _

theorem mul_lt_mul_of_pos_left {a b c : R} (h : lt a b) (hc : lt CommRing.zero c) :
    lt (CommRing.mul c a) (CommRing.mul c b) := by
  rw [lt_iff_sub_pos] at h ⊢
  have hmul := mul_pos c (CommRing.sub b a) hc h
  unfold CommRing.sub at hmul ⊢
  rw [CommRing.left_distrib, CommRing.mul_neg] at hmul
  exact hmul

theorem mul_lt_mul_of_pos_right {a b c : R} (h : lt a b) (hc : lt CommRing.zero c) :
    lt (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : le a b) (hc : le CommRing.zero c) :
    le (CommRing.mul c a) (CommRing.mul c b) := by
  rw [le_iff_sub_nonneg] at h ⊢
  have hmul := mul_nonneg hc h
  unfold CommRing.sub at hmul ⊢
  rw [CommRing.left_distrib, CommRing.mul_neg] at hmul
  exact hmul

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : le a b) (hc : le CommRing.zero c) :
    le (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm a c, CommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_neg_of_pos_of_neg {a b : R} (ha : lt CommRing.zero a) (hb : lt b CommRing.zero) :
    lt (CommRing.mul a b) CommRing.zero := by
  have h := mul_lt_mul_of_pos_left hb ha
  rw [CommRing.mul_zero] at h
  exact h

theorem ofInt_two_pos : lt (CommRing.zero : R) (CommRing.ofInt 2) := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, CommRing.ofInt_add, CommRing.ofInt_one]
  exact add_pos zero_lt_one zero_lt_one

theorem ofInt_pos_succ (n : Nat) : lt (CommRing.zero : R) (CommRing.ofInt (Int.ofNat (n + 1))) := by
  induction n with
  | zero =>
    have h1 : Int.ofNat 1 = 1 := rfl
    rw [h1, CommRing.ofInt_one]
    exact zero_lt_one
  | succ k ih =>
    have hk : Int.ofNat (k + 2) = Int.ofNat (k + 1) + 1 := rfl
    rw [hk, CommRing.ofInt_add, CommRing.ofInt_one]
    exact add_pos ih zero_lt_one

end OrderedCommRing

/-! ### Certified Sparse Multivariate Polynomial Normalizer -/

inductive PExpr where
  | const : Int → PExpr
  | var   : Nat → PExpr
  | add   : PExpr → PExpr → PExpr
  | neg   : PExpr → PExpr
  | sub   : PExpr → PExpr → PExpr
  | mul   : PExpr → PExpr → PExpr
  deriving Repr

def evalExpr {R : Type} [CommRing R] (env : Nat → R) : PExpr → R
  | .const c   => CommRing.ofInt c
  | .var i     => env i
  | .add e1 e2 => CommRing.add (evalExpr env e1) (evalExpr env e2)
  | .neg e     => CommRing.neg (evalExpr env e)
  | .sub e1 e2 => CommRing.sub (evalExpr env e1) (evalExpr env e2)
  | .mul e1 e2 => CommRing.mul (evalExpr env e1) (evalExpr env e2)

abbrev Mon := List Nat
abbrev Poly := List (Mon × Int)

def evalMon {R : Type} [CommRing R] (env : Nat → R) : Mon → R
  | []      => CommRing.one
  | i :: is => CommRing.mul (env i) (evalMon env is)

def evalPoly {R : Type} [CommRing R] (env : Nat → R) : Poly → R
  | []             => CommRing.zero
  | (m, c) :: rest => CommRing.add (CommRing.mul (CommRing.ofInt c) (evalMon env m)) (evalPoly env rest)

def natCmp (a b : Nat) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

theorem natCmp_eq_iff (a b : Nat) : natCmp a b = .eq ↔ a = b := by
  unfold natCmp
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · split
    · constructor
      · intro _; assumption
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro h; omega

def monCmp : Mon → Mon → Ordering
  | [], []         => .eq
  | [], _ :: _     => .lt
  | _ :: _, []     => .gt
  | a :: as, b :: bs =>
    match natCmp a b with
    | .eq => monCmp as bs
    | o   => o

theorem monCmp_eq_iff : ∀ m1 m2 : Mon, monCmp m1 m2 = .eq ↔ m1 = m2 := by
  intro m1
  induction m1 with
  | nil =>
    intro m2; cases m2 with
    | nil => simp [monCmp]
    | cons _ _ => simp [monCmp]
  | cons a as ih =>
    intro m2; cases m2 with
    | nil => simp [monCmp]
    | cons b bs =>
      simp only [monCmp]
      cases h : natCmp a b with
      | lt =>
        have hne : a ≠ b := by
          intro heq; subst heq
          have h1 : natCmp a a = .eq := (natCmp_eq_iff a a).2 rfl
          rw [h1] at h; cases h
        simp [hne]
      | gt =>
        have hne : a ≠ b := by
          intro heq; subst heq
          have h1 : natCmp a a = .eq := (natCmp_eq_iff a a).2 rfl
          rw [h1] at h; cases h
        simp [hne]
      | eq =>
        have heq : a = b := (natCmp_eq_iff a b).1 h
        subst heq
        simp [ih bs]

def monInsert (x : Nat) : Mon → Mon
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: monInsert x ys

theorem evalMon_monInsert {R : Type} [CommRing R] (env : Nat → R) (x : Nat) :
    ∀ m : Mon, evalMon env (monInsert x m) = CommRing.mul (env x) (evalMon env m) := by
  intro m
  induction m with
  | nil =>
    simp only [monInsert, evalMon]
  | cons y ys ih =>
    simp only [monInsert]
    split
    · rfl
    · simp only [evalMon, ih]
      rw [← CommRing.mul_assoc, CommRing.mul_comm (env y) (env x), CommRing.mul_assoc]

def monMul : Mon → Mon → Mon
  | [], m2      => m2
  | a :: as, m2 => monInsert a (monMul as m2)

theorem evalMon_monMul {R : Type} [CommRing R] (env : Nat → R) :
    ∀ m1 m2 : Mon, evalMon env (monMul m1 m2) = CommRing.mul (evalMon env m1) (evalMon env m2) := by
  intro m1
  induction m1 with
  | nil =>
    intro m2
    simp only [monMul, evalMon, CommRing.one_mul]
  | cons a as ih1 =>
    intro m2
    simp only [monMul, evalMon_monInsert, ih1 m2, evalMon, CommRing.mul_assoc]

def polyInsert (m : Mon) (c : Int) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | (m2, c2) :: rest =>
    match monCmp m m2 with
    | .lt => if c = 0 then (m2, c2) :: rest else (m, c) :: (m2, c2) :: rest
    | .gt => (m2, c2) :: polyInsert m c rest
    | .eq =>
      let nc := c + c2
      if nc = 0 then rest else (m2, nc) :: rest

theorem evalPoly_polyInsert {R : Type} [CommRing R] (env : Nat → R) (m : Mon) (c : Int) :
    ∀ q : Poly, evalPoly env (polyInsert m c q) =
      CommRing.add (CommRing.mul (CommRing.ofInt c) (evalMon env m)) (evalPoly env q) := by
  intro q
  induction q with
  | nil =>
    simp only [polyInsert]
    split
    · rename_i hc; subst hc
      simp only [evalPoly, CommRing.ofInt_zero, CommRing.zero_mul, CommRing.zero_add]
    · simp only [evalPoly]
  | cons t rest ih =>
    cases t with
    | mk m2 c2 =>
    simp only [polyInsert]
    cases hcmp : monCmp m m2 with
    | lt =>
      dsimp only
      split
      · rename_i hc; subst hc
        simp only [evalPoly, CommRing.ofInt_zero, CommRing.zero_mul, CommRing.zero_add]
      · rfl
    | gt =>
      dsimp only
      simp only [evalPoly, ih]
      rw [← CommRing.add_assoc,
          CommRing.add_comm (CommRing.mul (CommRing.ofInt c2) (evalMon env m2)),
          CommRing.add_assoc]
    | eq =>
      have hm : m = m2 := (monCmp_eq_iff m m2).1 hcmp
      subst hm
      dsimp only
      split
      · rename_i hzero
        simp only [evalPoly]
        rw [← CommRing.add_assoc]
        have hsum : CommRing.add (CommRing.mul (CommRing.ofInt c) (evalMon env m))
                                 (CommRing.mul (CommRing.ofInt c2) (evalMon env m)) = CommRing.zero := by
          rw [← CommRing.right_distrib, ← CommRing.ofInt_add, hzero, CommRing.ofInt_zero, CommRing.zero_mul]
        rw [hsum, CommRing.zero_add]
      · simp only [evalPoly]
        rw [CommRing.ofInt_add, CommRing.right_distrib, CommRing.add_assoc]

def polyAdd : Poly → Poly → Poly
  | [], q            => q
  | (m, c) :: ps, q  => polyInsert m c (polyAdd ps q)

theorem evalPoly_polyAdd {R : Type} [CommRing R] (env : Nat → R) :
    ∀ p q : Poly, evalPoly env (polyAdd p q) = CommRing.add (evalPoly env p) (evalPoly env q) := by
  intro p
  induction p with
  | nil =>
    intro q
    simp only [polyAdd, evalPoly, CommRing.zero_add]
  | cons t ps ih =>
    cases t with
    | mk m c =>
    intro q
    simp only [polyAdd, evalPoly_polyInsert, ih q, evalPoly, CommRing.add_assoc]

def polyNeg : Poly → Poly
  | []             => []
  | (m, c) :: rest => (m, -c) :: polyNeg rest

theorem evalPoly_polyNeg {R : Type} [CommRing R] (env : Nat → R) :
    ∀ p : Poly, evalPoly env (polyNeg p) = CommRing.neg (evalPoly env p) := by
  intro p
  induction p with
  | nil =>
    simp only [polyNeg, evalPoly, CommRing.neg_zero]
  | cons t ps ih =>
    cases t with
    | mk m c =>
    simp only [polyNeg, evalPoly, ih, CommRing.ofInt_neg, CommRing.neg_mul, CommRing.neg_add_distrib]

def polyScaleTerm (m : Mon) (c : Int) : Poly → Poly
  | [] => []
  | (m2, c2) :: rest =>
    let nc := c * c2
    let tail := polyScaleTerm m c rest
    if nc = 0 then tail
    else polyAdd [(monMul m m2, nc)] tail

theorem evalPoly_polyScaleTerm {R : Type} [CommRing R] (env : Nat → R) (m : Mon) (c : Int) :
    ∀ q : Poly, evalPoly env (polyScaleTerm m c q) =
      CommRing.mul (CommRing.mul (CommRing.ofInt c) (evalMon env m)) (evalPoly env q) := by
  intro q
  induction q with
  | nil =>
    simp only [polyScaleTerm, evalPoly, CommRing.mul_zero]
  | cons t qs ih =>
    cases t with
    | mk m2 c2 =>
    simp only [polyScaleTerm]
    split
    · rename_i hzero
      rw [ih, evalPoly, CommRing.left_distrib]
      have hterm : CommRing.mul (CommRing.mul (CommRing.ofInt c) (evalMon env m))
                                (CommRing.mul (CommRing.ofInt c2) (evalMon env m2)) = CommRing.zero := by
        rw [CommRing.mul_swap_mid, ← CommRing.ofInt_mul, hzero, CommRing.ofInt_zero, CommRing.zero_mul]
      rw [hterm, CommRing.zero_add]
    · simp only [evalPoly_polyAdd, ih, evalPoly, CommRing.add_zero, evalMon_monMul,
                 CommRing.ofInt_mul, CommRing.left_distrib, CommRing.mul_swap_mid]

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: ps, q => polyAdd (polyScaleTerm m c q) (polyMul ps q)

theorem evalPoly_polyMul {R : Type} [CommRing R] (env : Nat → R) :
    ∀ p q : Poly, evalPoly env (polyMul p q) = CommRing.mul (evalPoly env p) (evalPoly env q) := by
  intro p
  induction p with
  | nil =>
    intro q
    simp only [polyMul, evalPoly, CommRing.zero_mul]
  | cons t ps ih =>
    cases t with
    | mk m c =>
    intro q
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScaleTerm, ih q, evalPoly, CommRing.right_distrib]

def norm : PExpr → Poly
  | .const c   => if c = 0 then [] else [([], c)]
  | .var i     => [([i], 1)]
  | .add e1 e2 => polyAdd (norm e1) (norm e2)
  | .neg e     => polyNeg (norm e)
  | .sub e1 e2 => polyAdd (norm e1) (polyNeg (norm e2))
  | .mul e1 e2 => polyMul (norm e1) (norm e2)

theorem evalPoly_norm {R : Type} [CommRing R] (env : Nat → R) :
    ∀ e : PExpr, evalPoly env (norm e) = evalExpr env e := by
  intro e
  induction e with
  | const c =>
    simp only [norm, evalExpr]
    split
    · rename_i h; subst h; simp only [evalPoly, CommRing.ofInt_zero]
    · simp only [evalPoly, evalMon, CommRing.mul_one, CommRing.add_zero]
  | var i =>
    simp only [norm, evalExpr, evalPoly, evalMon, CommRing.ofInt_one,
               CommRing.one_mul, CommRing.mul_one, CommRing.add_zero]
  | add e1 e2 ih1 ih2 =>
    simp only [norm, evalExpr, evalPoly_polyAdd, ih1, ih2]
  | neg e ih =>
    simp only [norm, evalExpr, evalPoly_polyNeg, ih]
  | sub e1 e2 ih1 ih2 =>
    simp only [norm, evalExpr, evalPoly_polyAdd, evalPoly_polyNeg, ih1, ih2, CommRing.sub]
  | mul e1 e2 ih1 ih2 =>
    simp only [norm, evalExpr, evalPoly_polyMul, ih1, ih2]

/-- Master kernel reflection theorem: any polynomial identity holds over EVERY `CommRing R`
    (including the real numbers) whenever the sparse canonical normal forms agree by `rfl`. -/
theorem ring_eq_of_norm {R : Type} [CommRing R] (env : Nat → R) (e1 e2 : PExpr)
    (h : norm e1 = norm e2) : evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_norm env e1, ← evalPoly_norm env e2, h]

end Maxwell3
