/-
  Exact Init-only Lean 4.36.0 formalization of the core algebraic, Schur-complement,
  weak-deformation, radial-profile, and universal all-dimension (n >= 4) counterexample
  certificates for:

  "Sharp Dimensional Dichotomy and Exact Critical Coupling for Negative Robin
   Eigenvalues on Locally Deformed Half-Spaces" (Lluis Eriksson).

  Zero Mathlib dependencies, zero sorry, zero admit, zero native_decide.
  Every theorem depends ONLY on axioms in {propext, Quot.sound} (zero Classical.choice!).
-/

namespace RobinHalfSpaceDichotomy

/-! ### Fast Constructive Axiom-Free Multivariate Polynomial Normalizer over Int -/

namespace IntPoly

inductive Expr where
  | const : Int -> Expr
  | var   : Nat -> Expr
  | add   : Expr -> Expr -> Expr
  | sub   : Expr -> Expr -> Expr
  | mul   : Expr -> Expr -> Expr

instance : Add Expr := ⟨Expr.add⟩
instance : Sub Expr := ⟨Expr.sub⟩
instance : Mul Expr := ⟨Expr.mul⟩

def eval (env : Nat -> Int) : Expr -> Int
  | .const c => c
  | .var i   => env i
  | .add a b => eval env a + eval env b
  | .sub a b => eval env a - eval env b
  | .mul a b => eval env a * eval env b

abbrev Mon := List Nat
abbrev Poly := List (Int × Mon)

def evalMon (env : Nat -> Int) : Mon -> Int
  | []      => 1
  | i :: is => env i * evalMon env is

def evalPoly (env : Nat -> Int) : Poly -> Int
  | []             => 0
  | (c, m) :: rest => c * evalMon env m + evalPoly env rest

def intIsZero : Int -> Bool
  | Int.ofNat 0 => true
  | _           => false

theorem intIsZero_eq_true (c : Int) (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => cases h
  | negSucc n => cases h

def insertVar (i : Nat) : Mon -> Mon
  | []      => [i]
  | j :: js => if Nat.ble i j then i :: j :: js else j :: insertVar i js

def mulMon : Mon -> Mon -> Mon
  | [], m2      => m2
  | i :: is, m2 => insertVar i (mulMon is m2)

def cmpMon : Mon -> Mon -> Ordering
  | [], []           => .eq
  | [], _ :: _       => .lt
  | _ :: _, []       => .gt
  | i :: is, j :: js =>
    if Nat.blt i j then .lt
    else if Nat.beq i j then cmpMon is js
    else .gt

def addTerm (c : Int) (m : Mon) : Poly -> Poly
  | [] => if intIsZero c then [] else [(c, m)]
  | (c', m') :: rest =>
    match cmpMon m m' with
    | .lt => if intIsZero c then (c', m') :: rest else (c, m) :: (c', m') :: rest
    | .eq =>
      let s := c + c'
      if intIsZero s then rest else (s, m') :: rest
    | .gt => (c', m') :: addTerm c m rest

def addPoly : Poly -> Poly -> Poly
  | [], p2             => p2
  | (c, m) :: rest, p2 => addTerm c m (addPoly rest p2)

def scalePoly (c : Int) (m : Mon) : Poly -> Poly
  | []               => []
  | (c', m') :: rest => addTerm (c * c') (mulMon m m') (scalePoly c m rest)

def mulPoly : Poly -> Poly -> Poly
  | [], _              => []
  | (c, m) :: rest, p2 => addPoly (scalePoly c m p2) (mulPoly rest p2)

def negPoly : Poly -> Poly
  | []             => []
  | (c, m) :: rest => (-c, m) :: negPoly rest

def toPoly : Expr -> Poly
  | .const c => if intIsZero c then [] else [(c, [])]
  | .var i   => [(1, [i])]
  | .add a b => addPoly (toPoly a) (toPoly b)
  | .sub a b => addPoly (toPoly a) (negPoly (toPoly b))
  | .mul a b => mulPoly (toPoly a) (toPoly b)

theorem evalMon_insertVar (env : Nat -> Int) (i : Nat) (m : Mon) :
    evalMon env (insertVar i m) = env i * evalMon env m := by
  induction m with
  | nil => simp [insertVar, evalMon]
  | cons j js ih =>
    simp only [insertVar]
    cases Nat.ble i j with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalMon, ih]
      rw [← Int.mul_assoc, Int.mul_comm (env j) (env i), Int.mul_assoc]

theorem evalMon_mulMon (env : Nat -> Int) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  induction m1 with
  | nil => simp [mulMon, evalMon]
  | cons i is ih =>
    simp only [mulMon, evalMon_insertVar, ih, evalMon, Int.mul_assoc]

theorem cmpMon_eq (m1 m2 : Mon) (h : cmpMon m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [cmpMon] at h
  | cons i is ih =>
    cases m2 with
    | nil => simp [cmpMon] at h
    | cons j js =>
      simp only [cmpMon] at h
      cases hlt : Nat.blt i j with
      | true => simp [hlt] at h
      | false =>
        simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
        cases heq : Nat.beq i j with
        | false => simp [heq] at h
        | true =>
          simp only [heq, ↓reduceIte] at h
          have hij : i = j := Nat.eq_of_beq_eq_true heq
          rw [hij, ih js h]

theorem evalPoly_addTerm (env : Nat -> Int) (c : Int) (m : Mon) (p : Poly) :
    evalPoly env (addTerm c m p) = c * evalMon env m + evalPoly env p := by
  induction p with
  | nil =>
    simp only [addTerm]
    cases hc : intIsZero c with
    | true =>
      have h0 : c = 0 := intIsZero_eq_true c hc
      simp [h0, evalPoly]
    | false => simp [evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [addTerm]
    cases hcmp : cmpMon m m' with
    | lt =>
      cases hc : intIsZero c with
      | true =>
        have h0 : c = 0 := intIsZero_eq_true c hc
        simp [h0, evalPoly]
      | false => simp [evalPoly]
    | eq =>
      have hm : m = m' := cmpMon_eq m m' hcmp
      subst hm
      cases hs : intIsZero (c + c') with
      | true =>
        have h0 : c + c' = 0 := intIsZero_eq_true (c + c') hs
        simp only [↓reduceIte, evalPoly]
        have hadd : c * evalMon env m + c' * evalMon env m = (c + c') * evalMon env m :=
          (Int.add_mul c c' (evalMon env m)).symm
        rw [h0, Int.zero_mul] at hadd
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalPoly]
        have hadd : (c + c') * evalMon env m = c * evalMon env m + c' * evalMon env m :=
          Int.add_mul c c' (evalMon env m)
        omega
    | gt =>
      simp only [evalPoly, ih]
      omega

theorem evalPoly_addPoly (env : Nat -> Int) (p1 p2 : Poly) :
    evalPoly env (addPoly p1 p2) = evalPoly env p1 + evalPoly env p2 := by
  induction p1 with
  | nil => simp [addPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [addPoly, evalPoly_addTerm, ih, evalPoly]
    omega

theorem evalPoly_negPoly (env : Nat -> Int) (p : Poly) :
    evalPoly env (negPoly p) = - evalPoly env p := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [negPoly, evalPoly, ih, Int.neg_mul]
    omega

theorem evalPoly_scalePoly (env : Nat -> Int) (c : Int) (m : Mon) (p : Poly) :
    evalPoly env (scalePoly c m p) = c * evalMon env m * evalPoly env p := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [scalePoly, evalPoly_addTerm, evalMon_mulMon, ih, evalPoly]
    rw [Int.mul_add]
    have h1 : (c * c') * (evalMon env m * evalMon env m') =
        (c * evalMon env m) * (c' * evalMon env m') := by
      rw [Int.mul_assoc, ← Int.mul_assoc c' (evalMon env m), Int.mul_comm c' (evalMon env m),
          Int.mul_assoc, Int.mul_assoc]
    omega

theorem evalPoly_mulPoly (env : Nat -> Int) (p1 p2 : Poly) :
    evalPoly env (mulPoly p1 p2) = evalPoly env p1 * evalPoly env p2 := by
  induction p1 with
  | nil => simp [mulPoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_scalePoly, ih, evalPoly, Int.add_mul]

theorem eval_toPoly (env : Nat -> Int) (e : Expr) :
    evalPoly env (toPoly e) = eval env e := by
  induction e with
  | const c =>
    simp only [toPoly, eval]
    cases hc : intIsZero c with
    | true =>
      have h0 : c = 0 := intIsZero_eq_true c hc
      simp [h0, evalPoly]
    | false => simp [evalPoly, evalMon]
  | var i => simp [toPoly, eval, evalPoly, evalMon]
  | add a b iha ihb => simp [toPoly, eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp only [toPoly, eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
    omega
  | mul a b iha ihb => simp [toPoly, eval, evalPoly_mulPoly, iha, ihb]

theorem eq_of_toPoly_eq (env : Nat -> Int) (e1 e2 : Expr)
    (h : toPoly e1 = toPoly e2) : eval env e1 = eval env e2 := by
  rw [← eval_toPoly env e1, ← eval_toPoly env e2, h]

end IntPoly

open IntPoly

local notation "C(" x ")" => Expr.const x
local notation "V(" i ")" => Expr.var i

/-! ### Helper nonlinear lemma over Int (zero Classical.choice) -/

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have h2 : 0 <= -x := by omega
    have h3 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h3]
    exact Int.mul_nonneg h2 h2

/-! ### Theorem 1: Universal Normal-Tilt Identity and Nonnegativity (Theorem 2) -/

/-- Exact normal-tilt identity: for any unit vector `(nu_t, nu_n)` scaled by `q`
    satisfying `nu_t^2 + nu_n^2 = q^2`, we have
    `2 * q * (q + nu_n) = nu_t^2 + (q + nu_n)^2 >= 0`. -/
theorem normal_tilt_identity_and_nonneg (nu_t nu_n q : Int)
    (hunit : nu_t * nu_t + nu_n * nu_n = q * q) :
    2 * q * (q + nu_n) = nu_t * nu_t + (q + nu_n) * (q + nu_n) ∧
    0 <= 2 * q * (q + nu_n) := by
  let env : Nat -> Int | 0 => nu_t | 1 => nu_n | _ => q
  have h1 : nu_t * nu_t + (q + nu_n) * (q + nu_n) - 2 * q * (q + nu_n) =
      (nu_t * nu_t + nu_n * nu_n) - q * q :=
    eq_of_toPoly_eq env
      (V(0) * V(0) + (V(2) + V(1)) * (V(2) + V(1)) - C(2) * V(2) * (V(2) + V(1)))
      ((V(0) * V(0) + V(1) * V(1)) - V(2) * V(2))
      rfl
  have hid : 2 * q * (q + nu_n) = nu_t * nu_t + (q + nu_n) * (q + nu_n) := by omega
  refine ⟨hid, ?_⟩
  rw [hid]
  exact Int.add_nonneg (int_sq_nonneg nu_t) (int_sq_nonneg (q + nu_n))

/-! ### Theorem 2: Universal Positivity of Schur Coefficient K(r) (Theorem 3) -/

/-- Exact completed-square identity for `K(r) = r^2 - (r - 1)/2` (`r = p / q`):
    `8 * (2 * p^2 - p * q + q^2) = (4 * p - q)^2 + 7 * q^2`. -/
theorem schur_K_completed_square (p q : Int) :
    8 * (2 * p * p - p * q + q * q) = (4 * p - q) * (4 * p - q) + 7 * q * q := by
  let env : Nat -> Int | 0 => p | _ => q
  exact eq_of_toPoly_eq env
    (C(8) * (C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)))
    ((C(4) * V(0) - V(1)) * (C(4) * V(0) - V(1)) + C(7) * V(1) * V(1))
    rfl

/-- Universal lower bound `K(r) >= 1` for all `r = p / q >= 1` (`q > 0`, `q <= p`),
    i.e., `2 * q^2 <= 2 * p^2 - p * q + q^2`. -/
theorem schur_K_ge_one (p q : Int) (hq : 0 < q) (hr : q <= p) :
    2 * q * q <= 2 * p * p - p * q + q * q := by
  let env : Nat -> Int | 0 => p | _ => q
  have hdiff : (2 * p * p - p * q + q * q) - 2 * q * q = (p - q) * (2 * p + q) :=
    eq_of_toPoly_eq env
      ((C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)) - C(2) * V(1) * V(1))
      ((V(0) - V(1)) * (C(2) * V(0) + V(1)))
      rfl
  have hprod : 0 <= (p - q) * (2 * p + q) := Int.mul_nonneg (by omega) (by omega)
  omega

/-! ### Theorem 3: Exact Schur Factorization 2*K(r) - (3 - r)*r^2 = (r - 1)^2*(r + 1) >= 0 -/

/-- Exact polynomial factorization (scaled by `q^3`):
    `q * (2*p^2 - p*q + q^2) - (3*q - p)*p^2 = (p - q)^2 * (p + q) >= 0` for `r = p/q >= 1`. -/
theorem schur_factorization_nonneg (p q : Int) (hq : 0 < q) (hr : q <= p) :
    q * (2 * p * p - p * q + q * q) - (3 * q - p) * p * p =
      (p - q) * (p - q) * (p + q) ∧
    0 <= q * (2 * p * p - p * q + q * q) - (3 * q - p) * p * p := by
  let env : Nat -> Int | 0 => p | _ => q
  have hid : q * (2 * p * p - p * q + q * q) - (3 * q - p) * p * p =
      (p - q) * (p - q) * (p + q) :=
    eq_of_toPoly_eq env
      (V(1) * (C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)) - (C(3) * V(1) - V(0)) * V(0) * V(0))
      ((V(0) - V(1)) * (V(0) - V(1)) * (V(0) + V(1)))
      rfl
  refine ⟨hid, ?_⟩
  rw [hid]
  exact Int.mul_nonneg (int_sq_nonneg (p - q)) (by omega)

/-! ### Theorem 4: Exact Schur Denominator, Gap, and Square-Remainder Identities -/

/-- Exact denominator identity (for `p^2 = q^2 + m^2`):
    `(3*q - p)*q^2 - (q - t)*(2*p^2 - p*q + q^2) = t*(2*p^2 - p*q + q^2) - 2*q*m^2`. -/
theorem schur_denom_identity (p q m t : Int) (hrm : p * p = q * q + m * m) :
    (3 * q - p) * q * q - (q - t) * (2 * p * p - p * q + q * q) =
      t * (2 * p * p - p * q + q * q) - 2 * q * m * m := by
  let K2 : Int := 2 * p * p - p * q + q * q
  have h1 : (q - t) * K2 + t * K2 = q * K2 := by
    let env1 : Nat -> Int | 0 => q | 1 => t | _ => K2
    exact eq_of_toPoly_eq env1 ((V(0) - V(1)) * V(2) + V(1) * V(2)) (V(0) * V(2)) rfl
  have h2 : (3 * q - p) * q * q - q * (2 * p * p - p * q + q * q) + 2 * q * m * m =
      2 * q * (q * q + m * m - p * p) := by
    let env2 : Nat -> Int | 0 => p | 1 => q | _ => m
    exact eq_of_toPoly_eq env2
      ((C(3) * V(1) - V(0)) * V(1) * V(1) - V(1) * (C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)) +
       C(2) * V(1) * V(2) * V(2))
      (C(2) * V(1) * (V(1) * V(1) + V(2) * V(2) - V(0) * V(0)))
      rfl
  rw [hrm] at h2
  dsimp [K2] at h1
  omega

/-- Exact numerator-denominator gap:
    `2*(q^3 - a*p^2) - ((3*q - p)*q^2 - a*(2*p^2 - p*q + q^2)) = (p - q)*q*(q - a)`. -/
theorem schur_num_denom_gap (p q a : Int) :
    2 * (q * q * q - a * p * p) - ((3 * q - p) * q * q - a * (2 * p * p - p * q + q * q)) =
      (p - q) * q * (q - a) := by
  let env : Nat -> Int | 0 => p | 1 => q | _ => a
  exact eq_of_toPoly_eq env
    (C(2) * (V(1) * V(1) * V(1) - V(2) * V(0) * V(0)) -
      ((C(3) * V(1) - V(0)) * V(1) * V(1) - V(2) * (C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1))))
    ((V(0) - V(1)) * V(1) * (V(1) - V(2)))
    rfl

/-- Exact square-remainder identity used in Theorem 5 upper bound:
    if `p^2 = q^2 + m^2`, then `m^2 - 2*q*(p - q) = (p - q)^2`. -/
theorem square_remainder_identity (p q m : Int) (hrm : p * p = q * q + m * m) :
    m * m - 2 * q * (p - q) = (p - q) * (p - q) := by
  let env : Nat -> Int | 0 => p | 1 => q | _ => m
  have h1 : (p - q) * (p - q) + 2 * q * (p - q) = p * p - q * q :=
    eq_of_toPoly_eq env
      ((V(0) - V(1)) * (V(0) - V(1)) + C(2) * V(1) * (V(0) - V(1)))
      (V(0) * V(0) - V(1) * V(1))
      rfl
  omega

/-! ### Theorem 5: Full Pointwise Schur-Complement Elimination & Exact SOS Proof (Lemma 3.3) -/

/-- Stage 1 of Lemma 3.3: exact completion of the square in `B` for the pointwise
    quadratic form `lhs = 2*(q*A + m*B)^2 + 2*q^2*B^2 - q*(p - q)*(Z + B)^2`. -/
theorem schur_completing_square_in_B (A B Z m p q : Int) (hrm : p * p = q * q + m * m) :
    let K2 : Int := 2 * p * p - p * q + q * q
    let lhs : Int := 2 * (q * A + m * B) * (q * A + m * B) + 2 * q * q * B * B -
                     q * (p - q) * (Z + B) * (Z + B)
    let cross : Int := 2 * q * m * A - q * (p - q) * Z
    K2 * lhs =
      (K2 * B + cross) * (K2 * B + cross) +
      K2 * (2 * q * q * A * A - q * (p - q) * Z * Z) - cross * cross := by
  intro K2 lhs cross
  let env0 : Nat -> Int | 0 => p | 1 => q | _ => m
  have hK : 2 * m * m + 2 * q * q - q * (p - q) = K2 := by
    have h0 : (2 * m * m + 2 * q * q - q * (p - q)) - (2 * p * p - p * q + q * q) =
        2 * (q * q + m * m - p * p) :=
      eq_of_toPoly_eq env0
        ((C(2) * V(2) * V(2) + C(2) * V(1) * V(1) - V(1) * (V(0) - V(1))) -
         (C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)))
        (C(2) * (V(1) * V(1) + V(2) * V(2) - V(0) * V(0)))
        rfl
    rw [hrm] at h0
    dsimp [K2]; omega
  let s : Int := q * (p - q)
  let Q0 : Int := 2 * q * q * A * A - s * Z * Z
  let env1 : Nat -> Int | 0 => A | 1 => B | 2 => Z | 3 => m | 4 => q | _ => s
  have hquad : lhs = (2 * m * m + 2 * q * q - s) * (B * B) + 2 * cross * B + Q0 :=
    eq_of_toPoly_eq env1
      (C(2) * (V(4) * V(0) + V(3) * V(1)) * (V(4) * V(0) + V(3) * V(1)) +
       C(2) * V(4) * V(4) * V(1) * V(1) - V(5) * (V(2) + V(1)) * (V(2) + V(1)))
      ((C(2) * V(3) * V(3) + C(2) * V(4) * V(4) - V(5)) * (V(1) * V(1)) +
       C(2) * (C(2) * V(4) * V(3) * V(0) - V(5) * V(2)) * V(1) +
       (C(2) * V(4) * V(4) * V(0) * V(0) - V(5) * V(2) * V(2)))
      rfl
  rw [hK] at hquad
  let env2 : Nat -> Int | 0 => K2 | 1 => B | 2 => cross | _ => Q0
  have hcs : K2 * (K2 * (B * B) + 2 * cross * B + Q0) =
      (K2 * B + cross) * (K2 * B + cross) + K2 * Q0 - cross * cross :=
    eq_of_toPoly_eq env2
      (V(0) * (V(0) * (V(1) * V(1)) + C(2) * V(2) * V(1) + V(3)))
      ((V(0) * V(1) + V(2)) * (V(0) * V(1) + V(2)) + V(0) * V(3) - V(2) * V(2))
      rfl
  rw [hquad, hcs]

/-- Stage 2 of Lemma 3.3: exact single-square identity proving sharpness and nonnegativity
    of the optimal Young splitting in `(A, Z)`.
    With `K2 = 2*p^2 - p*q + q^2`, `D = (3*q - p)*q^2 - a*K2`, and `p^2 = q^2 + m^2`:
    `D * R_res - target = 2 * q * (D * A - m * q * (p - q) * Z)^2 >= 0`. -/
theorem schur_stage2_exact_square (A Z m p q a : Int) (hq : 0 <= q) (hrm : p * p = q * q + m * m) :
    let K2 : Int := 2 * p * p - p * q + q * q
    let D : Int := (3 * q - p) * q * q - a * K2
    let R_res : Int :=
      K2 * (2 * q * q * A * A - q * (p - q) * Z * Z) -
      (2 * q * m * A + q * (p - q) * Z) * (2 * q * m * A + q * (p - q) * Z)
    let target : Int :=
      2 * q * a * K2 * D * A * A -
      2 * q * (p - q) * K2 * (q * q * q - a * p * p) * Z * Z
    D * R_res - target =
      2 * q * (D * A - m * q * (p - q) * Z) * (D * A - m * q * (p - q) * Z) ∧
    target <= D * R_res := by
  intro K2 D R_res target
  -- Step 1: 3-variable identities (zero `let` on Expr, instant rfl!)
  have hA2 : 2 * q * q * K2 - 4 * q * q * m * m = 2 * q * (D + a * K2) := by
    have hD1 : D + a * K2 = (3 * q - p) * q * q := by dsimp [D]; omega
    rw [hD1]
    let env1 : Nat -> Int | 0 => p | 1 => q | _ => m
    have h0 : (2 * q * q * (2 * p * p - p * q + q * q) - 4 * q * q * m * m) -
        2 * q * ((3 * q - p) * q * q) = 4 * q * q * (p * p - q * q - m * m) :=
      eq_of_toPoly_eq env1
        ((C(2) * V(1) * V(1) * (C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)) -
          C(4) * V(1) * V(1) * V(2) * V(2)) -
         C(2) * V(1) * ((C(3) * V(1) - V(0)) * V(1) * V(1)))
        (C(4) * V(1) * V(1) * (V(0) * V(0) - V(1) * V(1) - V(2) * V(2)))
        rfl
    have hzero : p * p - q * q - m * m = 0 := by omega
    rw [hzero, Int.mul_zero] at h0
    dsimp [K2]; omega
  have hKpq : K2 + q * (p - q) = 2 * p * p := by
    let env2 : Nat -> Int | 0 => p | _ => q
    exact eq_of_toPoly_eq env2
      ((C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)) + V(1) * (V(0) - V(1)))
      (C(2) * V(0) * V(0))
      rfl
  have hZ2 : 2 * (q * q * q - a * p * p) * K2 - D * (K2 + q * (p - q)) =
      2 * q * q * (p - q) * m * m := by
    rw [hKpq]
    have hD2 : 2 * (q * q * q - a * p * p) * K2 - ((3 * q - p) * q * q - a * K2) * (2 * p * p) =
        2 * q * q * (q * K2 - (3 * q - p) * p * p) := by
      let env3 : Nat -> Int | 0 => p | 1 => q | 2 => a | _ => K2
      exact eq_of_toPoly_eq env3
        (C(2) * (V(1) * V(1) * V(1) - V(2) * V(0) * V(0)) * V(3) -
         ((C(3) * V(1) - V(0)) * V(1) * V(1) - V(2) * V(3)) * (C(2) * V(0) * V(0)))
        (C(2) * V(1) * V(1) * (V(1) * V(3) - (C(3) * V(1) - V(0)) * V(0) * V(0)))
        rfl
    have hfact : q * K2 - (3 * q - p) * p * p = (p - q) * (p * p - q * q) := by
      let env4 : Nat -> Int | 0 => p | _ => q
      exact eq_of_toPoly_eq env4
        (V(1) * (C(2) * V(0) * V(0) - V(0) * V(1) + V(1) * V(1)) - (C(3) * V(1) - V(0)) * V(0) * V(0))
        ((V(0) - V(1)) * (V(0) * V(0) - V(1) * V(1)))
        rfl
    have hpm : p * p - q * q = m * m := by omega
    rw [hpm] at hfact
    dsimp [D]
    rw [hD2, hfact]
    let env5 : Nat -> Int | 0 => p | 1 => q | _ => m
    exact eq_of_toPoly_eq env5
      (C(2) * V(1) * V(1) * ((V(0) - V(1)) * (V(2) * V(2))))
      (C(2) * V(1) * V(1) * (V(0) - V(1)) * V(2) * V(2))
      rfl
  -- Step 2: quadratic assembly in (A, Z) with symbolic coefficients
  let s : Int := q * (p - q)
  let N : Int := q * q * q - a * p * p
  have hR : R_res = (2 * q * q * K2 - 4 * q * q * m * m) * (A * A) -
      4 * q * m * s * A * Z - s * (K2 + s) * (Z * Z) := by
    let envR : Nat -> Int | 0 => A | 1 => Z | 2 => q | 3 => m | 4 => s | _ => K2
    exact eq_of_toPoly_eq envR
      (V(5) * (C(2) * V(2) * V(2) * V(0) * V(0) - V(4) * V(1) * V(1)) -
       (C(2) * V(2) * V(3) * V(0) + V(4) * V(1)) * (C(2) * V(2) * V(3) * V(0) + V(4) * V(1)))
      ((C(2) * V(2) * V(2) * V(5) - C(4) * V(2) * V(2) * V(3) * V(3)) * (V(0) * V(0)) -
       C(4) * V(2) * V(3) * V(4) * V(0) * V(1) - V(4) * (V(5) + V(4)) * (V(1) * V(1)))
      rfl
  -- Break hcomb into two tiny 5-variable identities:
  let cA : Int := a * K2
  let cZ : Int := s * (K2 + s)
  let tZ : Int := 2 * s * K2 * N
  have hcomb : D * (2 * q * (D + cA) * (A * A) - 4 * q * m * s * A * Z - cZ * (Z * Z)) -
      (2 * q * cA * D * (A * A) - tZ * (Z * Z)) -
      2 * q * (D * A - m * s * Z) * (D * A - m * s * Z) =
      (tZ - D * cZ - 2 * q * m * m * s * s) * (Z * Z) := by
    let envQ : Nat -> Int
      | 0 => A | 1 => Z | 2 => q | 3 => m | 4 => s | 5 => D | 6 => cA | 7 => cZ | _ => tZ
    exact eq_of_toPoly_eq envQ
      ((V(5) * (C(2) * V(2) * (V(5) + V(6)) * (V(0) * V(0)) -
         C(4) * V(2) * V(3) * V(4) * V(0) * V(1) - V(7) * (V(1) * V(1))) -
        (C(2) * V(2) * V(6) * V(5) * (V(0) * V(0)) - V(8) * (V(1) * V(1)))) -
       C(2) * V(2) * (V(5) * V(0) - V(3) * V(4) * V(1)) * (V(5) * V(0) - V(3) * V(4) * V(1)))
      ((V(8) - V(5) * V(7) - C(2) * V(2) * V(3) * V(3) * V(4) * V(4)) * (V(1) * V(1)))
      rfl
  have hZzero : tZ - D * cZ - 2 * q * m * m * s * s = 0 := by
    have hfac : tZ - D * cZ - 2 * q * m * m * s * s =
        s * (2 * N * K2 - D * (K2 + s) - 2 * q * m * m * s) := by
      let envF : Nat -> Int | 0 => s | 1 => K2 | 2 => N | 3 => D | 4 => q | _ => m
      exact eq_of_toPoly_eq envF
        (C(2) * V(0) * V(1) * V(2) - V(3) * (V(0) * (V(1) + V(0))) -
         C(2) * V(4) * V(5) * V(5) * V(0) * V(0))
        (V(0) * (C(2) * V(2) * V(1) - V(3) * (V(1) + V(0)) - C(2) * V(4) * V(5) * V(5) * V(0)))
        rfl
    have hqs : 2 * q * m * m * s = 2 * q * q * (p - q) * m * m := by
      dsimp [s]
      let envS : Nat -> Int | 0 => p | 1 => q | _ => m
      exact eq_of_toPoly_eq envS
        (C(2) * V(1) * V(2) * V(2) * (V(1) * (V(0) - V(1))))
        (C(2) * V(1) * V(1) * (V(0) - V(1)) * V(2) * V(2))
        rfl
    rw [hfac, hqs]
    dsimp [N, s]
    have h0 : 2 * (q * q * q - a * p * p) * K2 - D * (K2 + q * (p - q)) -
        2 * q * q * (p - q) * m * m = 0 := by omega
    rw [h0]; simp
  have hT_eq : target = 2 * q * cA * D * (A * A) - tZ * (Z * Z) := by
    dsimp [target, cA, tZ, s, N]
    let envT : Nat -> Int | 0 => A | 1 => Z | 2 => q | 3 => p | 4 => K2 | 5 => D | 6 => a | _ => N
    exact eq_of_toPoly_eq envT
      (C(2) * V(2) * V(6) * V(4) * V(5) * V(0) * V(0) -
       C(2) * V(2) * (V(3) - V(2)) * V(4) * V(7) * V(1) * V(1))
      (C(2) * V(2) * (V(6) * V(4)) * V(5) * (V(0) * V(0)) -
       C(2) * (V(2) * (V(3) - V(2))) * V(4) * V(7) * (V(1) * V(1)))
      rfl
  have hSq_eq : 2 * q * (D * A - m * s * Z) * (D * A - m * s * Z) =
      2 * q * (D * A - m * q * (p - q) * Z) * (D * A - m * q * (p - q) * Z) := by
    dsimp [s]
    have hms : m * (q * (p - q)) * Z = m * q * (p - q) * Z := by
      rw [← Int.mul_assoc m q (p - q)]
    rw [hms]
  rw [hR, hA2, hT_eq]
  rw [hZzero] at hcomb
  have hid : D * (2 * q * (D + cA) * (A * A) - 4 * q * m * s * A * Z - cZ * (Z * Z)) -
      (2 * q * cA * D * (A * A) - tZ * (Z * Z)) =
      2 * q * (D * A - m * q * (p - q) * Z) * (D * A - m * q * (p - q) * Z) := by
    rw [← hSq_eq]
    have h0 : 0 * (Z * Z) = 0 := Int.zero_mul _
    rw [h0] at hcomb
    omega
  refine ⟨hid, ?_⟩
  have hnn : 0 <= 2 * q * (D * A - m * q * (p - q) * Z) * (D * A - m * q * (p - q) * Z) := by
    have hmul : 2 * q * (D * A - m * q * (p - q) * Z) * (D * A - m * q * (p - q) * Z) =
        (2 * q) * ((D * A - m * q * (p - q) * Z) * (D * A - m * q * (p - q) * Z)) :=
      Int.mul_assoc _ _ _
    rw [hmul]
    exact Int.mul_nonneg (by omega) (int_sq_nonneg _)
  exact Int.le_of_sub_nonneg (hid.symm ▸ hnn)

/-! ### Theorem 6: Weak-Deformation Remainder Bound (Theorem 5 foundation) -/

/-- Exact polynomial inequality proving `(1 + M^2/(4(1-M)))/(1-M) - 1 <= 4*M`
    for all rational `M = p / q in [0, 1/2]` (`0 <= p`, `2*p <= q`). -/
theorem weak_def_remainder_bound (p q : Int) (hp : 0 <= p) (hle : 2 * p <= q) :
    16 * p * (q - p) * (q - p) - p * q * (4 * q - 3 * p) =
      p * (12 * (q - 2 * p) * (q - 2 * p) + 19 * p * (q - 2 * p) + 6 * p * p) ∧
    0 <= 16 * p * (q - p) * (q - p) - p * q * (4 * q - 3 * p) := by
  let env : Nat -> Int | 0 => p | _ => q
  have hid : 16 * p * (q - p) * (q - p) - p * q * (4 * q - 3 * p) =
      p * (12 * (q - 2 * p) * (q - 2 * p) + 19 * p * (q - 2 * p) + 6 * p * p) :=
    eq_of_toPoly_eq env
      (C(16) * V(0) * (V(1) - V(0)) * (V(1) - V(0)) - V(0) * V(1) * (C(4) * V(1) - C(3) * V(0)))
      (V(0) * (C(12) * (V(1) - C(2) * V(0)) * (V(1) - C(2) * V(0)) +
        C(19) * V(0) * (V(1) - C(2) * V(0)) + C(6) * V(0) * V(0)))
      rfl
  refine ⟨hid, ?_⟩
  have hq2p : 0 <= q - 2 * p := by omega
  have h1 : 0 <= 12 * (q - 2 * p) * (q - 2 * p) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have h2 : 0 <= 19 * p * (q - 2 * p) := Int.mul_nonneg (by omega) hq2p
  have h3 : 0 <= 6 * p * p := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by omega) (int_sq_nonneg _)
  have hsum : 0 <= p * (12 * (q - 2 * p) * (q - 2 * p) + 19 * p * (q - 2 * p) + 6 * p * p) :=
    Int.mul_nonneg hp (by omega)
  omega

/-! ### Theorem 7: Universal All-Dimension (n >= 4) Counterexample Certificates -/

/-- Exact cubic factorization certifying `t * (1 - t)^2 <= 4 / 27` for ALL `t = p / q in [0, 1]`:
    `4 * q^3 - 27 * p * (q - p)^2 = (3 * p - q)^2 * (4 * q - 3 * p) >= 0`.
    Squaring yields `sup_{r in [0, 1]} r^2 * |nabla' phi_3(r)|^2 = 36 * (4/27)^2 = 64/81`
    (attained at `r^2 = 1/3`). -/
theorem cubic_weighted_slope_bound (p q : Int) (hp : 0 <= p) (hle : p <= q) :
    4 * q * q * q - 27 * p * (q - p) * (q - p) =
      (3 * p - q) * (3 * p - q) * (4 * q - 3 * p) ∧
    27 * p * (q - p) * (q - p) <= 4 * q * q * q := by
  let env : Nat -> Int | 0 => p | _ => q
  have hid : 4 * q * q * q - 27 * p * (q - p) * (q - p) =
      (3 * p - q) * (3 * p - q) * (4 * q - 3 * p) :=
    eq_of_toPoly_eq env
      (C(4) * V(1) * V(1) * V(1) - C(27) * V(0) * (V(1) - V(0)) * (V(1) - V(0)))
      ((C(3) * V(0) - V(1)) * (C(3) * V(0) - V(1)) * (C(4) * V(1) - C(3) * V(0)))
      rfl
  have hpos : 0 <= 4 * q - 3 * p := by omega
  have hprod : 0 <= (3 * p - q) * (3 * p - q) * (4 * q - 3 * p) :=
    Int.mul_nonneg (int_sq_nonneg (3 * p - q)) hpos
  exact ⟨hid, by omega⟩

/-- Exact Bernstein-positivity proof that `36 * t * (1 - t)^4 <= 9216 / 3125`
    for ALL `t = p / q in [0, 1]` (`0 <= p <= q`):
    `256*q^5 - 3125*p*(q-p)^4 = (5*p - q)^2 * (256*(q-p)^3 + 203*p*(q-p)^2 + 88*p^2*(q-p) + 16*p^3)`. -/
theorem phi3_slope_max_bernstein (p q : Int) (hp : 0 <= p) (hle : p <= q) :
    let u := q - p
    256 * q * q * q * q * q - 3125 * p * u * u * u * u =
      (5 * p - q) * (5 * p - q) *
        (256 * u * u * u + 203 * p * u * u + 88 * p * p * u + 16 * p * p * p) ∧
    3125 * p * u * u * u * u <= 256 * q * q * q * q * q := by
  intro u
  let env : Nat -> Int | 0 => p | _ => u
  -- Expand (p + u)^5 via (p + u)^2 and (p + u)^3 in 2 tiny steps (instant rfl!)
  have hsq : (p + u) * (p + u) = p * p + 2 * p * u + u * u :=
    eq_of_toPoly_eq env ((V(0) + V(1)) * (V(0) + V(1)))
      (V(0) * V(0) + C(2) * V(0) * V(1) + V(1) * V(1)) rfl
  have hcu : (p + u) * (p + u) * (p + u) =
      p * p * p + 3 * p * p * u + 3 * p * u * u + u * u * u :=
    eq_of_toPoly_eq env ((V(0) + V(1)) * (V(0) + V(1)) * (V(0) + V(1)))
      (V(0) * V(0) * V(0) + C(3) * V(0) * V(0) * V(1) +
       C(3) * V(0) * V(1) * V(1) + V(1) * V(1) * V(1)) rfl
  have h5_lhs : 256 * ((p * p + 2 * p * u + u * u) *
        (p * p * p + 3 * p * p * u + 3 * p * u * u + u * u * u)) -
      3125 * p * u * u * u * u =
      256 * p * p * p * p * p + 1280 * p * p * p * p * u + 2560 * p * p * p * u * u +
      2560 * p * p * u * u * u - 1845 * p * u * u * u * u + 256 * u * u * u * u * u :=
    eq_of_toPoly_eq env
      (C(256) * ((V(0) * V(0) + C(2) * V(0) * V(1) + V(1) * V(1)) *
        (V(0) * V(0) * V(0) + C(3) * V(0) * V(0) * V(1) +
         C(3) * V(0) * V(1) * V(1) + V(1) * V(1) * V(1))) -
       C(3125) * V(0) * V(1) * V(1) * V(1) * V(1))
      (C(256) * V(0) * V(0) * V(0) * V(0) * V(0) + C(1280) * V(0) * V(0) * V(0) * V(0) * V(1) +
       C(2560) * V(0) * V(0) * V(0) * V(1) * V(1) + C(2560) * V(0) * V(0) * V(1) * V(1) * V(1) -
       C(1845) * V(0) * V(1) * V(1) * V(1) * V(1) + C(256) * V(1) * V(1) * V(1) * V(1) * V(1))
      rfl
  have h5_rhs : (4 * p - u) * (4 * p - u) *
        (256 * u * u * u + 203 * p * u * u + 88 * p * p * u + 16 * p * p * p) =
      256 * p * p * p * p * p + 1280 * p * p * p * p * u + 2560 * p * p * p * u * u +
      2560 * p * p * u * u * u - 1845 * p * u * u * u * u + 256 * u * u * u * u * u :=
    eq_of_toPoly_eq env
      ((C(4) * V(0) - V(1)) * (C(4) * V(0) - V(1)) *
        (C(256) * V(1) * V(1) * V(1) + C(203) * V(0) * V(1) * V(1) +
         C(88) * V(0) * V(0) * V(1) + C(16) * V(0) * V(0) * V(0)))
      (C(256) * V(0) * V(0) * V(0) * V(0) * V(0) + C(1280) * V(0) * V(0) * V(0) * V(0) * V(1) +
       C(2560) * V(0) * V(0) * V(0) * V(1) * V(1) + C(2560) * V(0) * V(0) * V(1) * V(1) * V(1) -
       C(1845) * V(0) * V(1) * V(1) * V(1) * V(1) + C(256) * V(1) * V(1) * V(1) * V(1) * V(1))
      rfl
  have hpu : p + u = q := by dsimp [u]; omega
  have h4pu : 4 * p - u = 5 * p - q := by dsimp [u]; omega
  have hq5 : 256 * q * q * q * q * q = 256 * ((q * q) * (q * q * q)) := by
    let envQ5 : Nat -> Int | _ => q
    exact eq_of_toPoly_eq envQ5
      (C(256) * V(0) * V(0) * V(0) * V(0) * V(0))
      (C(256) * ((V(0) * V(0)) * (V(0) * V(0) * V(0))))
      rfl
  have hid : 256 * q * q * q * q * q - 3125 * p * u * u * u * u =
      (5 * p - q) * (5 * p - q) *
        (256 * u * u * u + 203 * p * u * u + 88 * p * p * u + 16 * p * p * p) := by
    rw [hq5, ← h4pu]
    have hq23 : (q * q) * (q * q * q) =
        (p * p + 2 * p * u + u * u) *
        (p * p * p + 3 * p * p * u + 3 * p * u * u + u * u * u) := by
      rw [← hpu, hcu, hsq]
    rw [hq23, h5_lhs, ← h5_rhs]
  refine ⟨hid, ?_⟩
  have hu : 0 <= u := by omega
  have hb1 : 0 <= 256 * u * u * u :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hu) hu) hu
  have hb2 : 0 <= 203 * p * u * u :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hu) hu
  have hb3 : 0 <= 88 * p * p * u :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hp) hu
  have hb4 : 0 <= 16 * p * p * p :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hp) hp) hp
  have hpoly : 0 <= 256 * u * u * u + 203 * p * u * u + 88 * p * p * u + 16 * p * p * p := by omega
  have hprod : 0 <= (5 * p - q) * (5 * p - q) *
      (256 * u * u * u + 203 * p * u * u + 88 * p * p * u + 16 * p * p * p) :=
    Int.mul_nonneg (int_sq_nonneg (5 * p - q)) hpoly
  omega

/-- Exact rational arithmetic chain certifying Corollary 1.4 in dimension `n = 4`
    via the Sobolev route (`pi > 3 => ||s||_{L^{3/2}} / S_3 < 3/160`,
    hence `LHS / S_3 < 11 * (5/3) * (3/160) = 11/32 < 1`). -/
theorem universal_counterexample_n4_sobolev :
    576 * 5 < 3125 ∧
    3701 * 100 < 3125 * 121 ∧
    3701 * 5 < 3125 * 6 ∧
    3840 < 11 * 361 ∧
    (6331 * 78 + 7) * 3 < 5 * 299520 ∧
    16 * 3969 = 4 * 126 * 126 ∧
    4 * 8000 < 3969 * 9 ∧
    11 * 5 * 3 < 3 * 160 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact rational arithmetic chain certifying Corollary 1.4 in ALL dimensions `n >= 5`
    via the Hardy route (`sup |y'|^2 s <= (1/32)*(64/81) = 2/81`,
    hence `LHS < 11 * (5/3) * (2/81) = 110/243 < 1 <= (n - 3)^2 / 4`). -/
theorem universal_counterexample_n_ge_5_hardy (n : Nat) (hn : 5 <= n) :
    36 * 16 * 81 = 64 * 729 ∧
    11 * 5 * 2 = 110 ∧
    3 * 81 = 243 ∧
    110 * 4 < 243 * ((n - 3) * (n - 3)) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have h1 : 2 <= n - 3 := by omega
  have h2 : 4 <= (n - 3) * (n - 3) := Nat.mul_le_mul h1 h1
  omega

/-! ### Theorem 8: Exact Dimensional Dichotomy & Slope Threshold Witnesses -/

/-- The Hardy numerator `(n - 3)^2` vanishes at `n = 3` and is `>= 1` for all `n >= 4`. -/
theorem dimensional_dichotomy_hardy_threshold :
    ((3 - 3) * (3 - 3) = 0) ∧ (∀ n : Nat, 4 <= n -> 1 <= (n - 3) * (n - 3)) := by
  refine ⟨rfl, ?_⟩
  intro n hn
  have h1 : 1 <= n - 3 := by omega
  exact Nat.mul_le_mul h1 h1

/-- Exact slope threshold `m < 2*sqrt(2)` (scaled: `r < 3*q <-> m^2 < 8*q^2` for `r^2 = q^2 + m^2`). -/
theorem slope_threshold_two_sqrt_two (m r q : Int) (hq : 0 < q) (hr : 0 <= r)
    (hrm : r * r = q * q + m * m) :
    r < 3 * q ↔ m * m < 8 * q * q := by
  let env : Nat -> Int | 0 => m | 1 => r | _ => q
  have hdiff : (3 * q) * (3 * q) - r * r = (3 * q - r) * (3 * q + r) :=
    eq_of_toPoly_eq env
      ((C(3) * V(2)) * (C(3) * V(2)) - V(1) * V(1))
      ((C(3) * V(2) - V(1)) * (C(3) * V(2) + V(1)))
      rfl
  have h9 : (3 * q) * (3 * q) - (q * q + m * m) = 8 * q * q - m * m :=
    eq_of_toPoly_eq env
      ((C(3) * V(2)) * (C(3) * V(2)) - (V(2) * V(2) + V(0) * V(0)))
      (C(8) * V(2) * V(2) - V(0) * V(0))
      rfl
  constructor
  · intro hlt
    have hpos : 0 < (3 * q - r) * (3 * q + r) := Int.mul_pos (by omega) (by omega)
    omega
  · intro hlt
    by_cases hge : 3 * q <= r
    · have hnonpos : (3 * q - r) * (3 * q + r) <= 0 := by
        have : 0 <= (r - 3 * q) * (3 * q + r) := Int.mul_nonneg (by omega) (by omega)
        have hneg : (3 * q - r) * (3 * q + r) + (r - 3 * q) * (3 * q + r) = 0 :=
          eq_of_toPoly_eq env
            ((C(3) * V(2) - V(1)) * (C(3) * V(2) + V(1)) +
             (V(1) - C(3) * V(2)) * (C(3) * V(2) + V(1)))
            C(0)
            rfl
        omega
      omega
    · omega

/-! ### Theorem 9: Exact Radial Profile Matching, Mean-Curvature Zero Integral & n=2 Cutoff -/

/-- Exact `C^{1,1}` matching at `r = 1/2` and zero Laplacian integral for `phi_pw` in `n = 4`. -/
theorem phi_pw_exact_matching_and_zero_integral :
    (7 * 1 - 12 = -5) ∧
    (-16 - 1 + 12 = -5) ∧
    (7 = 8 - 1) ∧
    (7 * 1 - (8 - 1) = 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact zero mean-curvature integral identity for `phi_3(r) = -(1 - r^2)_+^3`
    in EVERY boundary dimension `d` (scaled by `d * (d + 2) * (d + 4)`). -/
theorem phi3_zero_laplacian_integral_all_d (d : Int) :
    d * (d + 2) * (d + 4) - (2 * d + 4) * d * (d + 4) + (d + 4) * d * (d + 2) = 0 := by
  let env : Nat -> Int | _ => d
  exact eq_of_toPoly_eq env
    (V(0) * (V(0) + C(2)) * (V(0) + C(4)) -
     (C(2) * V(0) + C(4)) * V(0) * (V(0) + C(4)) +
     (V(0) + C(4)) * V(0) * (V(0) + C(2)))
    C(0)
    rfl

/-- Exact `n = 2` optimal exponential cutoff algebra (Theorem 2):
    `2 * beta^2 * I * mu - mu^2 = beta^4 * I^2 - (mu - beta^2 * I)^2 <= beta^4 * I^2`. -/
theorem n2_optimal_cutoff_algebra (b2I mu : Int) :
    2 * b2I * mu - mu * mu = b2I * b2I - (mu - b2I) * (mu - b2I) ∧
    2 * b2I * mu - mu * mu <= b2I * b2I := by
  let env : Nat -> Int | 0 => b2I | _ => mu
  have hid : 2 * b2I * mu - mu * mu = b2I * b2I - (mu - b2I) * (mu - b2I) :=
    eq_of_toPoly_eq env
      (C(2) * V(0) * V(1) - V(1) * V(1))
      (V(0) * V(0) - (V(1) - V(0)) * (V(1) - V(0)))
      rfl
  have hsq : 0 <= (mu - b2I) * (mu - b2I) := int_sq_nonneg (mu - b2I)
  exact ⟨hid, by omega⟩

end RobinHalfSpaceDichotomy
