import Std
import EqvProof.Core
import EqvProof.W
import EqvProof.Complete

/-!
# Affine commutation and finite-state repetition

Points are optional pairs of natural numbers representing affine
coordinates modulo a natural number `p`. The point-level results use an
abstract inverse oracle and an integral-domain hypothesis. They cover
curve preservation by the affine operations and commutation of addition
with the order-three map on normalized points of a common curve.

The module also checks concrete arithmetic identities for a small curve,
proves repetition among the first `M+1` states of a map on `Fin M`, and
verifies the inverse-oracle counterexample at modulus seven. See the
README for the scope of these statements.
-/

namespace EqvProof.Point

open EqvProof.Eqv
open EqvProof.Rho
open EqvProof.Complete

/-! ## 1. Affine points over `Nat` mod `p` with an inverse oracle -/

/-- Affine point: `some (x, y)` on `y² = x³ + b (mod p)`, `none` = ∞.
    Coordinates are `Nat` representatives; all laws are `[MOD p]`. -/
abbrev Pt := Option (Nat × Nat)

def onCurve (p b : Nat) (P : Pt) : Prop :=
  match P with
  | none => True
  | some (x, y) => (y * y) ≡ (x^3 + b) [MOD p]

/-- Field inverse oracle: `invF p x` is meant to be `x⁻¹ mod p`. -/
def FieldInvAxiom (p : Nat) (invF : Nat → Nat) : Prop :=
  ∀ x : Nat, x % p ≠ 0 → (x * invF x) ≡ 1 [MOD p]

/-- Affine addition with inverse oracle `invF`.
    Doubling slope `3x²/(2y)`; chord slope `(y₂−y₁)/(x₂−x₁)`. -/
def addPt (p : Nat) (invF : Nat → Nat) : Pt → Pt → Pt
  | none, Q => Q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    if x1 % p = x2 % p ∧ (y1 + y2) % p = 0 then none
    else if x1 % p = x2 % p ∧ y1 % p = y2 % p then
      let l := (3 * x1 * x1 % p * invF (2 * y1 % p)) % p
      let x3 := (l * l + p * p - x1 - x2) % p
      some (x3, (l * (x1 + p * p - x3) + p * p - y1) % p)
    else
      let l := (((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p
      let x3 := (l * l + p * p - x1 - x2) % p
      some (x3, (l * (x1 + p * p - x3) + p * p - y1) % p)


/-! ## 2. Generic field-interface theorems -/

/-- Negation on points. -/
def negPt (p : Nat) : Pt → Pt
  | none => none
  | some (x, y) => some (x, (p - y % p) % p)

/-- The `j=0` automorphism `φ(x,y) = (βx, y)`. -/
def phiPt (p beta : Nat) : Pt → Pt
  | none => none
  | some (x, y) => some ((beta * x) % p, y)

/-! ModEq congruence closure: polynomial identities over `[MOD p]`
    follow from the hypotheses by `simp only [Nat.add_mod, Nat.mul_mod,
    Nat.mod_mod]`-normalization plus rewriting with the hypotheses.
    Helper: if `a ≡ a'`, `b ≡ b'` then `a + b ≡ a' + b'` etc. are in
    `EqvProof.Core` (`modeq_add`, `modeq_mul`). -/

/-- `φ` preserves the curve when `β³ ≡ 1 [MOD p]`. -/
theorem phiPt_onCurve (p b beta : Nat) (hβ : (beta^3) ≡ 1 [MOD p])
    (P : Pt) (hP : onCurve p b P) : onCurve p b (phiPt p beta P) := by
  cases P with
  | none => trivial
  | some q =>
    obtain ⟨x, y⟩ := q
    unfold onCurve at hP ⊢
    simp only [phiPt]
    -- goal: y*y ≡ ((beta*x)%p)^3 + b ; hP : y*y ≡ x^3 + b
    have e1 : ((beta * x) % p)^3 ≡ x^3 [MOD p] := by
      have hβ' : (beta^3) % p = 1 % p := hβ
      unfold ModEq at *
      have h2 : ((beta * x) % p)^3 % p = (beta^3 * x^3) % p := by
        rw [← Nat.pow_mod, Nat.mul_pow]
      rw [h2]
      have h4 : (beta^3 * x^3) % p = ((beta^3 % p) * (x^3 % p)) % p := by
        rw [Nat.mul_mod]
      rw [h4, hβ']
      simp
    unfold ModEq at e1 ⊢
    have e5 : (((beta * x) % p)^3 + b) % p = (x^3 + b) % p := by
      have h6 : (((beta * x) % p)^3 + b) % p
          = ((((beta * x) % p)^3) % p + b % p) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have h7 : (x^3 + b) % p = ((x^3) % p + b % p) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h6, h7, e1]
    rw [e5]
    exact hP

/-- `negPt` preserves the curve (`y ↦ −y`, `y²` unchanged). -/
theorem negPt_onCurve (p b : Nat) (hn : 0 < p) (P : Pt) (hP : onCurve p b P) :
    onCurve p b (negPt p P) := by
  cases P with
  | none => trivial
  | some q =>
    obtain ⟨x, y⟩ := q
    unfold onCurve at hP ⊢
    simp only [negPt]
    have hneg : (p - y % p) % p = negVal p (y % p) := rfl
    rw [hneg]
    have hv : y % p < p := Nat.mod_lt _ hn
    have hinv : negVal p (negVal p ((y % p) * (y % p) % p)) = ((y % p) * (y % p)) % p := by
      by_cases h0 : ((y % p) * (y % p)) % p = 0
      · rw [h0]
        simp [negVal]
      · exact negVal_involutive p _ hn (by omega) (Nat.mod_lt _ hn)
    have step := negVal_mul_lt p (y % p) (y % p) hn hv
    have step2 := negVal_mul_lt p (negVal p (y % p)) (y % p) hn hv
    have hcomm : (negVal p (y % p) * (y % p)) % p = ((y % p) * negVal p (y % p)) % p := by
      rw [Nat.mul_comm]
    rw [hcomm] at step2
    have e1 : (negVal p (y % p) * negVal p (y % p)) % p = ((y % p) * (y % p)) % p := by
      rw [← step2, ← step]
      exact hinv
    have e2 : (y * y) % p = ((y % p) * (y % p)) % p := by
      rw [Nat.mul_mod]
    unfold ModEq at *
    rw [e1, ← e2]
    exact hP


/-! ## 3. Polynomial certificates over `Int` (for `addPt_onCurve`) -/

/-- Doubling certificate: `3·expr = 3·hy1 + (3l²−9x1)·hd`. -/
theorem dbl_cert (x1 y1 l b : Int) :
    3 * ((l * (x1 - (l^2 - 2*x1)) - y1)^2 - ((l^2 - 2*x1)^3 + b))
    = 3 * (y1^2 - x1^3 - b) + (3*l^2 - 9*x1) * (2*y1*l - 3*x1^2) := by
  grind

/-- Chord certificate: `(x2−x1)·expr = A·hy1 + B·hy2 + C·hl` with
    `A = −l²+x1+2x2`, `B = l²−2x1−x2`,
    `C = −l³x1+l³x2+l²y1+l²y2+2lx1²−lx1x2−lx2²−2x1y1−2x1y2−x2y1−x2y2`. -/
theorem chord_cert (x1 x2 y1 y2 l b : Int) :
    (x2 - x1) * ((l * (x1 - (l^2 - x1 - x2)) - y1)^2 - ((l^2 - x1 - x2)^3 + b))
    = (-l^2 + x1 + 2*x2) * (y1^2 - x1^3 - b)
      + (l^2 - 2*x1 - x2) * (y2^2 - x2^3 - b)
      + (-l^3*x1 + l^3*x2 + l^2*y1 + l^2*y2 + 2*l*x1^2 - l*x1*x2 - l*x2^2
          - 2*x1*y1 - 2*x1*y2 - x2*y1 - x2*y2) * (l*(x2-x1) - (y2-y1)) := by
  grind


/-! ## 4. Bridge: Int certificates ⇒ Nat `addPt` on-curve preservation -/

/-- Int congruence from certificate: if an integer polynomial identity
    gives `E = A·0 + B·0 + C·0` when the three hypotheses vanish mod `p`… -/
theorem int_modEq_zero (p : Int) (a b : Int) (h : a % p = b % p) (c : Int) :
    (a * c) % p = (b * c) % p := by
  simp only [Int.mul_emod, Int.emod_emod, h]

theorem int_modEq_add (p : Int) (a b c d : Int) (h1 : a % p = b % p) (h2 : c % p = d % p) :
    (a + c) % p = (b + d) % p := by
  simp only [Int.add_emod, Int.emod_emod, h1, h2]


/-! ## 5. `addPt` on-curve preservation (via certificates) -/

/-- Cast helper: Nat `% p` equality to Int `% (p:Int)` equality. -/
theorem natModEq_int (p a b : Nat) (h : a % p = b % p) :
    ((a : Int) % (p : Int)) = ((b : Int) % (p : Int)) := by
  have e1 : ((a : Int) % (p : Int)) = ((a % p : Nat) : Int) := by
    rw [Int.natCast_emod]
  have e2 : ((b : Int) % (p : Int)) = ((b % p : Nat) : Int) := by
    rw [Int.natCast_emod]
  rw [e1, e2, h]

/-- From `(X2-X1)*E ≡ 0` and `X2 ≢ X1` derive `E ≡ 0` over Int when
    `p` is prime — here we avoid primality by the stronger route:
    in the chord branch `l` is DEFINED via the inverse, and the
    certificate is applied with the factor `(x2-x1)` cancelled using
    `invF`: multiply the identity by `invF (x2-x1)`.  Stated as:
    if `(d * E) % p = 0` and `(d * invF d) % p = 1` (Int casts) then
    `E % p = 0`.  Int cast form: -/
theorem cancel_mul_int (p d E invd : Int) (hp : 0 < p)
    (h1 : (d * E) % p = 0) (h2 : (d * invd) % p = 1 % p) :
    E % p = 0 := by
  have step : (invd * (d * E)) % p = 0 := by
    rw [Int.mul_emod, h1]; simp
  have step2 : (invd * (d * E)) % p = ((invd * d) * E) % p := by
    rw [Int.mul_assoc]
  have step3 : ((invd * d) * E) % p = E % p := by
    have hcomm : invd * d = d * invd := Int.mul_comm _ _
    by_cases hp1 : p = 1
    · subst hp1
      simp [Int.emod_one]
    · have h1p : (1:Int) % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hcomm, Int.mul_emod, h2, h1p]
      simp only [Int.emod_emod, Int.one_mul]
  exact step3.symm.trans (step2.symm.trans step)

theorem slope_dbl (p x1 y1 : Nat) (invF : Nat → Nat) (hinv : FieldInvAxiom p invF)
    (h2y : (2 * y1) % p ≠ 0) :
    (((3 * x1 * x1 % p * invF (2 * y1 % p)) % p) * (2 * y1)) % p = (3 * x1 * x1) % p := by
  have hinv' := hinv ((2 * y1) % p) (by simpa using h2y)
  unfold ModEq at hinv'
  have key : ∀ a b c : Nat, ((a * b) % p * c) % p = (a * (b * c)) % p := by
    intro a b c
    have h1 : ((a * b) % p * c) % p = ((a * b) * c) % p := by
      rw [Nat.mul_mod]
      simp only [Nat.mod_mod, Nat.mul_mod]
    have h2 : ((a * b) * c) % p = (a * (b * c)) % p := by rw [Nat.mul_assoc]
    exact h1.trans h2
  have e1 : (((3 * x1 * x1 % p * invF (2 * y1 % p)) % p) * (2 * y1)) % p
      = ((3 * x1 * x1 % p) * (invF (2 * y1 % p) * (2 * y1))) % p := key _ _ _
  have e2 : (invF (2 * y1 % p) * (2 * y1)) % p = 1 % p := by
    have hcomm : (invF (2 * y1 % p) * (2 * y1)) % p
        = ((2 * y1) * invF (2 * y1 % p)) % p := by rw [Nat.mul_comm]
    rw [hcomm]
    have hmod : ((2 * y1) * invF (2 * y1 % p)) % p
        = (((2 * y1) % p) * invF (2 * y1 % p)) % p := by
      simp only [Nat.mul_mod, Nat.mod_mod]
    rw [hmod]
    exact hinv'
  rw [e1, Nat.mul_mod, e2]
  simp

theorem slope_chord (p x1 x2 y1 y2 : Nat) (invF : Nat → Nat) (hinv : FieldInvAxiom p invF)
    (hd : ((x2 + p * p - x1) % p) ≠ 0) :
    ((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p * ((x2 + p * p - x1) % p))
      % p = ((y2 + p * p - y1) % p) % p := by
  have hinv' := hinv ((x2 + p * p - x1) % p) (by simpa using hd)
  unfold ModEq at hinv'
  have key : ∀ a b c : Nat, ((a * b) % p * c) % p = (a * (b * c)) % p := by
    intro a b c
    have h1 : ((a * b) % p * c) % p = ((a * b) * c) % p := by
      rw [Nat.mul_mod]
      simp only [Nat.mod_mod, Nat.mul_mod]
    have h2 : ((a * b) * c) % p = (a * (b * c)) % p := by rw [Nat.mul_assoc]
    exact h1.trans h2
  have e1 := key ((y2 + p * p - y1) % p) (invF ((x2 + p * p - x1) % p)) ((x2 + p * p - x1) % p)
  rw [e1]
  have e2 : (invF ((x2 + p * p - x1) % p) * ((x2 + p * p - x1) % p)) % p = 1 % p := by
    have hcomm : (invF ((x2 + p * p - x1) % p) * ((x2 + p * p - x1) % p)) % p
        = (((x2 + p * p - x1) % p) * invF ((x2 + p * p - x1) % p)) % p := by
      rw [Nat.mul_comm]
    rw [hcomm]
    exact hinv'
  rw [Nat.mul_mod, e2]
  simp

theorem int_sub_emod_eq (p a b : Int) (hp : 0 < p) (h : (a - b) % p = 0) :
    a % p = b % p := by
  have hge1 : 0 ≤ a % p := Int.emod_nonneg a (by omega)
  have hlt1 : a % p < p := Int.emod_lt_of_pos a hp
  have hge2 : 0 ≤ b % p := Int.emod_nonneg b (by omega)
  have hlt2 : b % p < p := Int.emod_lt_of_pos b hp
  have hdvd : p ∣ (a % p - b % p) := by
    apply Int.dvd_of_emod_eq_zero
    have e1 : (a % p - b % p) % p = (a - b) % p := by
      simp only [Int.sub_emod, Int.emod_emod]
    rw [e1, h]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_cases hq' : q = 0
    · exact hq'
    · have hpos : 0 < q ∨ q < 0 := by omega
      rcases hpos with hpos | hpos
      · have hge : p * 1 ≤ p * q := (Int.mul_le_mul_left hp).2 (by omega)
        omega
      · have hle : p * q ≤ p * (-1) := (Int.mul_le_mul_left hp).2 (by omega)
        omega
  rw [hq0] at hq
  simp at hq
  omega

theorem int_sub_emod_zero (p a b : Int) (hp : 0 < p) (h : a % p = b % p) :
    (a - b) % p = 0 := by
  rw [Int.sub_emod, h]
  simp

/-- Cast of the doubling x-coordinate: `x3 ≡ l² − 2x1 [MOD p]` (Int form),
    for normalized reps `x1,x2,l < p`, `x1 ≡ x2`. -/
theorem cast_x3_dbl (p x1 x2 l : Nat) (hn : 0 < p) (hx : x1 % p = x2 % p)
    (hx1 : x1 < p) (hx2 : x2 < p) (hl : l < p) :
    ((((l * l + p * p - x1 - x2) % p : Nat) : Int) % (p : Int))
      = (((l : Int)^2 - 2 * (x1 : Int)) % (p : Int)) := by
  have hle : x1 + x2 ≤ l * l + p * p := by
    have hpp : p ≤ p * p := by
      calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p hn
    by_cases hp1 : p = 1
    · subst hp1
      simp at hx1 hx2 hl ⊢
      omega
    · have h2p : 2 * p ≤ p * p := by
        have h1 : p * 2 ≤ p * p := Nat.mul_le_mul_left p (by omega)
        omega
      have hll : 0 ≤ l * l := Nat.zero_le _
      omega
  have e2 : ((((l * l + p * p - x1 - x2) % p : Nat) : Int) % (p : Int))
      = (((l * l + p * p - x1 - x2 : Nat)) : Int) % (p : Int) := by
    rw [Int.natCast_emod, Int.emod_emod]
  rw [e2]
  have e1 : ((l * l + p * p - x1 - x2 : Nat) : Int)
      = ((l * l + p * p : Nat) : Int) - ((x1 + x2 : Nat) : Int) := by
    have hnn : x1 + x2 ≤ l * l + p * p := hle
    have hcast : ((l * l + p * p - (x1 + x2) : Nat) : Int)
        = ((l * l + p * p : Nat) : Int) - ((x1 + x2 : Nat) : Int) :=
      Int.natCast_sub hnn
    have hsub_eq : (l * l + p * p - x1 - x2 : Nat) = (l * l + p * p) - (x1 + x2) := by omega
    rw [hsub_eq]
    exact hcast
  rw [e1]
  have e3 : (((l * l + p * p : Nat) : Int) - ((x1 + x2 : Nat) : Int)) % (p : Int)
      = (((l : Int) * (l : Int) + (p : Int) * (p : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul]
  rw [e3]
  have e4 : ((l : Int) * (l : Int) + (p : Int) * (p : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)
      = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)) := by
    have hpp : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
    calc ((l : Int) * (l : Int) + (p : Int) * (p : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)
        = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) + (p : Int) * (p : Int)) % (p : Int) := by
          congr 1; omega
    _ = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int) + 0) % (p : Int) := by
          rw [Int.add_emod, hpp]
    _ = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)) := by simp
  rw [e4]
  have hxint : ((x2 : Int) % (p : Int)) = ((x1 : Int) % (p : Int)) :=
    natModEq_int p x2 x1 hx.symm
  have hdiff : (((x1 : Int) + (x2 : Int)) - 2 * (x1 : Int)) % (p : Int) = 0 := by
    have e : ((x1 : Int) + (x2 : Int)) - 2 * (x1 : Int) = (x2 : Int) - (x1 : Int) := by omega
    rw [e]
    exact int_sub_emod_zero _ _ _ (by exact_mod_cast hn) hxint
  apply int_sub_emod_eq (p : Int) _ _ (by exact_mod_cast hn)
  have hneg : ∀ a : Int, a % (p:Int) = 0 → (-a) % (p:Int) = 0 := by
    intro a ha
    by_cases hp0 : (p:Int) = 0
    · omega
    · have hdvd : (p:Int) ∣ a := Int.dvd_of_emod_eq_zero ha
      obtain ⟨q, hq⟩ := hdvd
      have : -a = (p:Int) * (-q) := by rw [hq, Int.mul_neg]
      rw [this]
      exact Int.mul_emod_right _ _
  have hsq : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h1 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h1] at hh
    exact hh
  have e : (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) - ((l : Int)^2 - 2 * (x1 : Int)))
      = -(((x1 : Int) + (x2 : Int)) - 2 * (x1 : Int)) + (((l : Int) * (l : Int) - (l : Int)^2)) := by
    rw [hsq]
    omega
  rw [e]
  have hsum0 : (-(((x1 : Int) + (x2 : Int)) - 2 * (x1 : Int)) + (((l : Int) * (l : Int) - (l : Int)^2))) % (p : Int) = 0 := by
    rw [Int.add_emod, hneg _ hdiff]
    simp [hsq]
  exact hsum0


theorem dbl_onCurve_aux (p b x1 x2 y1 l : Nat) (hn : 0 < p)
    (hx : x1 % p = x2 % p) (hx1 : x1 < p) (hx2 : x2 < p) (hl : l < p)
    (hy1 : y1 < p)
    (hP : (y1 * y1) ≡ (x1^3 + b) [MOD p])
    (hslope : (l * (2 * y1)) % p = (3 * x1 * x1) % p)
    (hp_ne3 : p % 3 ≠ 0) (hp1 : p ≠ 1) (invF : Nat → Nat) (hinv : FieldInvAxiom p invF) :
    onCurve p b (some (((l * l + p * p - x1 - x2) % p),
      ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p))) := by
  have hsq : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h1 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h1] at hh
    exact hh
  have hpInt : (0:Int) < (p : Int) := by exact_mod_cast hn
  have hslopeInt : (((l : Int) * (2 * (y1 : Int))) % (p : Int))
      = ((3 * (x1 : Int) * (x1 : Int)) % (p : Int)) := by
    have e1 : (((l : Int) * (2 * (y1 : Int))) % (p : Int))
        = (((l * (2 * y1) : Nat)) : Int) % (p : Int) := by
      congr 1
    have e2 : ((3 * (x1 : Int) * (x1 : Int)) % (p : Int))
        = (((3 * x1 * x1 : Nat)) : Int) % (p : Int) := by
      congr 1
    rw [e1, e2, ← Int.natCast_emod, ← Int.natCast_emod]
    exact congrArg (fun t : Nat => (t : Int)) hslope
  have hy1int : (((y1 : Int)^2 - (x1 : Int)^3 - (b : Int)) % (p : Int)) = 0 := by
    have hh : ((y1 * y1 : Nat) : Int) % (p : Int) = (((x1^3 + b) : Nat) : Int) % (p : Int) :=
      natModEq_int p _ _ hP
    have e1 : ((y1 : Int)^2 - (x1 : Int)^3 - (b : Int))
        = ((y1 * y1 : Nat) : Int) - (((x1^3 + b) : Nat) : Int) := by
      rw [hsq]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      omega
    rw [e1]
    exact int_sub_emod_zero _ _ _ hpInt hh
  -- hd_int: (2*Y1*L - 3*X1^2) %p = 0
  have hd_int : (((2 * (y1 : Int)) * (l : Int) - 3 * (x1 : Int)^2) % (p : Int)) = 0 := by
    have hs2 : ((2 * (y1 : Int)) * (l : Int)) % (p : Int) = ((3 * (x1 : Int)^2) % (p : Int)) := by
      have hcomm : ((2 * (y1 : Int)) * (l : Int)) = ((l : Int) * (2 * (y1 : Int))) := by
        rw [Int.mul_comm]
      rw [hcomm, hslopeInt, hsq, Int.mul_assoc]
    exact int_sub_emod_zero _ _ _ hpInt hs2
  -- certificate: 3*E %p = 0
  have hcertInt : (((3 : Int) * ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2 - (((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int)))) % (p : Int)) = 0 := by
    have hid := dbl_cert (x1 : Int) (y1 : Int) (l : Int) (b : Int)
    have hidmod : (((3 : Int) * (((l : Int) * ((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int))) - (y1 : Int))^2 - (((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int)))) % (p : Int))
        = ((3 * (((y1 : Int)^2 - (x1 : Int)^3 - (b : Int))) + (3 * (l : Int)^2 - 9 * (x1 : Int)) * (2 * (y1 : Int) * (l : Int) - 3 * (x1 : Int)^2)) % (p : Int)) := by
      congr 1
    rw [hidmod]
    have t1 : ((3 * (((y1:Int)^2 - (x1:Int)^3 - (b:Int)))) % (p:Int)) = 0 := by
      rw [Int.mul_emod, hy1int]; simp
    have t2 : (((3*(l:Int)^2 - 9*(x1:Int)) * (2*(y1:Int)*(l:Int) - 3*(x1:Int)^2)) % (p:Int)) = 0 := by
      rw [Int.mul_emod]
      have hcomm : (2*(y1:Int)*(l:Int) - 3*(x1:Int)^2) = ((2*(y1:Int))*(l:Int) - 3*(x1:Int)^2) := by
        congr 1
      rw [hcomm, hd_int]; simp
    rw [Int.add_emod, t1, t2]; simp
  -- cancel 3
  have h3ne : (3 : Nat) % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := Nat.dvd_of_mod_eq_zero h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    have hcases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hp1 rfl
    · simp at h0
    · exact hp_ne3 (by simp)
  have hEint : (((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2 - (((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int))) % (p : Int)) = 0 := by
    have hinv3 := hinv 3 (by simpa using h3ne)
    unfold ModEq at hinv3
    have hinv3int : (((3 : Int) * ((invF 3 : Nat) : Int)) % (p : Int)) = 1 % p := by
      have e1 : (((3 * invF 3 : Nat) : Int) % (p : Int)) = (((3 * invF 3) % p : Nat) : Int) := by
        rw [Int.natCast_emod]
      have e2 : (3:Int) * ((invF 3 : Nat) : Int) = ((3 * invF 3 : Nat) : Int) := by
        simp only [Int.natCast_mul]
        congr 1
      rw [e2, e1, hinv3]
      simp [Int.natCast_emod]
    exact cancel_mul_int (p : Int) 3 _ ((invF 3 : Nat) : Int) hpInt hcertInt hinv3int
  -- cast back to Nat goal
  have hx3cast := cast_x3_dbl p x1 x2 l hn hx hx1 hx2 hl
  have hX3lt : ((l * l + p * p - x1 - x2) % p) < p := Nat.mod_lt _ hn
  have hpp : p ≤ p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
    _ ≤ p * p := Nat.mul_le_mul_left p hn
  have hX3le : ((l * l + p * p - x1 - x2) % p) ≤ x1 + p * p := by omega
  have hy3cast : ((((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) % (p : Int))
      = (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)) % (p : Int)) := by
    have e1 : ((((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) % (p : Int))
        = (((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1 : Nat)) : Int) % (p : Int) := by
      rw [Int.natCast_emod, Int.emod_emod]
    rw [e1]
    have hcast : ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1 : Nat) : Int)
        = (l : Int) * ((x1 : Int) + (p : Int) * (p : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int))
          + (p : Int) * (p : Int) - (y1 : Int) := by
      have h1 : ((x1 + p * p - ((l * l + p * p - x1 - x2) % p) : Nat) : Int)
          = ((x1 + p * p : Nat) : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int) :=
        Int.natCast_sub hX3le
      have h2 : ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1 : Nat) : Int)
          = ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p : Nat) : Int) - ((y1 : Nat) : Int) := by
        apply Int.natCast_sub
        have hpp2 : p ≤ p * p := by
          calc p = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * p := Nat.mul_le_mul_left p hn
        omega
      rw [h2]
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [h1]
      simp only [Int.natCast_add, Int.natCast_mul]
    rw [hcast]
    -- difference identity over Int
    have hdiff_id : ((l : Int) * ((x1 : Int) + (p : Int) * (p : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int)) + (p : Int) * (p : Int) - (y1 : Int))
        - ((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))
        = -((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - 2 * (x1 : Int))))
          + ((p : Int) * (p : Int)) * ((l : Int)) + (p : Int) * (p : Int) := by
      grind
    have hdiff0 : (((l : Int) * ((x1 : Int) + (p : Int) * (p : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int)) + (p : Int) * (p : Int) - (y1 : Int))
        - ((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))) % (p : Int) = 0 := by
      rw [hdiff_id]
      have hterm1 : (-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - 2 * (x1 : Int))))) % (p : Int) = 0 := by
        have hinner : ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - 2 * (x1 : Int))) % (p : Int) = 0 :=
          int_sub_emod_zero _ _ _ hpInt hx3cast
        have hdvd : (p:Int) ∣ ((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.mul_emod, hinner]
          simp only [Int.mul_zero, Int.zero_emod]
        have hdvdneg : (p:Int) ∣ (-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - 2 * (x1 : Int))))) := by
          obtain ⟨q, hq⟩ := hdvd
          exact ⟨-q, by rw [hq, Int.mul_neg]⟩
        exact Int.emod_eq_zero_of_dvd hdvdneg
      have hterm2 : (((p : Int) * (p : Int)) * ((l : Int))) % (p : Int) = 0 := by
        have e : ((p : Int) * (p : Int)) * ((l : Int)) = (p : Int) * ((p : Int) * (l : Int)) := by
          rw [Int.mul_assoc]
        rw [e]
        exact Int.mul_emod_right _ _
      have hterm3 : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
      have hsplit : (-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) + ((p : Int) * (p : Int)) * ((l : Int)) + (p : Int) * (p : Int)) % (p : Int)
          = (((-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - 2 * (x1 : Int))))) % (p : Int)
            + (((p : Int) * (p : Int)) * ((l : Int))) % (p : Int) + ((p : Int) * (p : Int)) % (p : Int)) % (p : Int)) := by
        rw [Int.add_emod, Int.add_emod]
        simp only [Int.emod_emod, Int.add_emod]
      rw [hsplit, hterm1, hterm2, hterm3]
      simp only [Int.emod_emod, Int.add_zero, Int.zero_emod]
    exact int_sub_emod_eq _ _ _ hpInt hdiff0
  -- Assemble Nat goal from hEint
  have hgoalIntGen : ∀ Y3c X3c : Int,
      Y3c % (p : Int) = (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)) % (p : Int)) →
      X3c % (p : Int) = (((l : Int)^2 - 2 * (x1 : Int)) % (p : Int)) →
      ((Y3c^2 - X3c^3 - (b : Int)) % (p : Int)) = 0 := by
    intro Y3c X3c hY hX
    have hcu : ∀ a : Int, a^3 = a * a * a := fun a => by
      have hh : a^(2+1) = a^2 * a := Int.pow_succ a 2
      rw [hsq] at hh
      exact hh
    have step1 : (Y3c^2) % (p : Int)
        = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2) % (p : Int) := by
      rw [hsq Y3c, Int.mul_emod, hY, hsq (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))), ← Int.mul_emod]
    have step2 : (X3c^3) % (p : Int)
        = ((((l : Int)^2 - 2 * (x1 : Int))^3) % (p : Int)) := by
      have s1 : ((X3c * X3c) % (p : Int)) = ((((l : Int)^2 - 2 * (x1 : Int)) * X3c) % (p : Int)) := by
        calc ((X3c * X3c) % (p : Int))
            = ((X3c % (p : Int)) * (X3c % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
        _ = (((((l : Int)^2 - 2 * (x1 : Int)) % (p : Int))) * (X3c % (p : Int))) % (p : Int) := by rw [hX]
        _ = ((((l : Int)^2 - 2 * (x1 : Int)) * X3c) % (p : Int)) := (Int.mul_emod _ _ _).symm
      calc (X3c^3) % (p : Int)
          = ((X3c * X3c) * X3c) % (p : Int) := by rw [hcu X3c]
      _ = (((((l : Int)^2 - 2 * (x1 : Int)) * X3c)) * X3c) % (p : Int) := by
            exact int_modEq_zero _ _ _ s1 X3c
      _ = ((((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) * X3c) % (p : Int) := by
            have hc : (((l : Int)^2 - 2 * (x1 : Int)) * X3c) % (p : Int)
                = (((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) % (p : Int) := by
              calc (((l : Int)^2 - 2 * (x1 : Int)) * X3c) % (p : Int)
                  = ((((l : Int)^2 - 2 * (x1 : Int)) % (p : Int)) * (X3c % (p : Int))) % (p : Int) :=
                    Int.mul_emod _ _ _
              _ = ((((l : Int)^2 - 2 * (x1 : Int)) % (p : Int)) * (((l : Int)^2 - 2 * (x1 : Int)) % (p : Int))) % (p : Int) := by
                    rw [hX]
              _ = (((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) % (p : Int) :=
                    (Int.mul_emod _ _ _).symm
            exact int_modEq_zero _ _ _ hc X3c
      _ = ((((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) * ((l : Int)^2 - 2 * (x1 : Int))) % (p : Int) := by
            rw [Int.mul_emod, hX, ← Int.mul_emod]
      _ = ((((l : Int)^2 - 2 * (x1 : Int))^3) % (p : Int)) := by
            rw [hcu (((l : Int)^2 - 2 * (x1 : Int)))]
    have hsum : ((Y3c^2 - X3c^3 - (b : Int)) % (p:Int))
        = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))^2
        - (((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int))) % (p:Int)) := by
      have hdiff : ((Y3c^2 - X3c^3 - (b : Int))
          - (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))^2
          - (((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int)))) % (p:Int) = 0 := by
        have e1 : ((Y3c^2 - ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2)) % (p:Int)) = 0 :=
          int_sub_emod_zero _ _ _ hpInt step1
        have e2 : ((X3c^3 - (((l : Int)^2 - 2 * (x1 : Int))^3)) % (p:Int)) = 0 :=
          int_sub_emod_zero _ _ _ hpInt step2
        have e3 : ((Y3c^2 - X3c^3 - (b : Int))
            - (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))^2
            - (((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int))))
            = (Y3c^2 - ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2))
            - (X3c^3 - (((l : Int)^2 - 2 * (x1 : Int))^3)) := by grind
        rw [e3, Int.sub_emod, e1, e2]
        simp
      exact int_sub_emod_eq _ _ _ hpInt hdiff
    rw [hsum]
    exact hEint
  have hgoalInt : (((((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int)^2
      - (((l * l + p * p - x1 - x2) % p : Nat) : Int)^3 - (b : Int)) % (p : Int)) = 0 := by
    exact hgoalIntGen _ _ hy3cast hx3cast
  -- Convert Int goal to Nat onCurve goal via a generalized lemma.
  have hnatGen : ∀ Y3n X3n : Nat,
      (((Y3n : Nat) : Int) % (p : Int)) = (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)) % (p : Int)) →
      (((X3n : Nat) : Int) % (p : Int)) = (((l : Int)^2 - 2 * (x1 : Int)) % (p : Int)) →
      (Y3n * Y3n) % p = (X3n^3 + b) % p := by
    intro Y3n X3n hY hX
    have hsq2 : ∀ a : Int, a^2 = a * a := fun a => by
      have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
      have h11 : a^1 = a := by
        have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
        simpa using hh1
      rw [h11] at hh
      exact hh
    have hcu2 : ∀ a : Int, a^3 = a * a * a := fun a => by
      have hh : a^(2+1) = a^2 * a := Int.pow_succ a 2
      rw [hsq2] at hh
      exact hh
    have stepY : (((Y3n * Y3n : Nat)) : Int) % (p : Int)
        = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2) % (p : Int) := by
      have e1 : ((Y3n * Y3n : Nat) : Int) = (Y3n : Int) * (Y3n : Int) := by
        simp only [Int.natCast_mul]
      calc (((Y3n * Y3n : Nat)) : Int) % (p : Int)
          = ((Y3n : Int) * (Y3n : Int)) % (p : Int) := by rw [e1]
      _ = (((Y3n : Int) % (p : Int)) * ((Y3n : Int) % (p : Int))) % (p : Int) := by
            rw [Int.mul_emod]
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)) % (p : Int))
          * (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)) % (p : Int))) % (p : Int) := by
            rw [hY]
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))
          * (((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int))) % (p : Int))) := by
            rw [← Int.mul_emod]
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2) % (p : Int) := by
            have hA : ∀ a : Int, (a * a) % (p : Int) = (a^2) % (p : Int) := fun a => by
              rw [hsq2 a]
            exact hA _
    have stepX : (((X3n^3 + b : Nat)) : Int) % (p : Int)
        = ((((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int)) % (p : Int)) := by
      have e1 : ((X3n^3 + b : Nat) : Int) = (X3n : Int)^3 + (b : Int) := by
        simp only [Int.natCast_add, Int.natCast_pow]
      rw [e1, Int.add_emod, hcu2 X3n, hcu2 (((l : Int)^2 - 2 * (x1 : Int)))]
      have e2 : (((X3n : Int) * (X3n : Int) * (X3n : Int)) % (p : Int))
          = ((((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) % (p : Int)) := by
        have s1 : (((X3n : Int) * (X3n : Int)) % (p : Int))
            = ((((l : Int)^2 - 2 * (x1 : Int)) * (X3n : Int)) % (p : Int)) := by
          calc (((X3n : Int) * (X3n : Int)) % (p : Int))
              = (((X3n : Int) % (p : Int)) * ((X3n : Int) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
          _ = ((((l : Int)^2 - 2 * (x1 : Int)) % (p : Int)) * ((X3n : Int) % (p : Int))) % (p : Int) := by rw [hX]
          _ = ((((l : Int)^2 - 2 * (x1 : Int)) * (X3n : Int)) % (p : Int)) := (Int.mul_emod _ _ _).symm
        calc (((X3n : Int) * (X3n : Int) * (X3n : Int)) % (p : Int))
            = ((((X3n : Int) * (X3n : Int)) * (X3n : Int)) % (p : Int)) := rfl
        _ = ((((l : Int)^2 - 2 * (x1 : Int)) * (X3n : Int)) * (X3n : Int)) % (p : Int) := by
              rw [Int.mul_emod, s1, ← Int.mul_emod]
        _ = ((((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) * (X3n : Int)) % (p : Int) := by
              have hc : (((l : Int)^2 - 2 * (x1 : Int)) * (X3n : Int)) % (p : Int)
                  = (((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) % (p : Int) := by
                rw [Int.mul_emod, hX]
                rw [← Int.mul_emod]
              rw [Int.mul_emod, hc]
              rw [← Int.mul_emod]
        _ = ((((l : Int)^2 - 2 * (x1 : Int)) * ((l : Int)^2 - 2 * (x1 : Int))) * ((l : Int)^2 - 2 * (x1 : Int))) % (p : Int) := by
              rw [Int.mul_emod, hX]
              rw [← Int.mul_emod]
      rw [e2]
      simp only [hcu2, Int.mul_emod, Int.add_emod, Int.emod_emod]
    have hIntEq : (((Y3n * Y3n : Nat)) : Int) % (p : Int)
        = (((X3n^3 + b : Nat)) : Int) % (p : Int) := by
      rw [stepY, stepX]
      have hsub : ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - 2 * (x1 : Int)))) - (y1 : Int)))^2 - (((l : Int)^2 - 2 * (x1 : Int))^3 + (b : Int))) % (p : Int) = 0 := hEint
      exact int_sub_emod_eq _ _ _ hpInt hsub
    have eL : (((Y3n * Y3n : Nat)) : Int) % (p : Int) = (((Y3n * Y3n) % p : Nat) : Int) := by
      rw [Int.natCast_emod]
    have eR : (((X3n^3 + b : Nat)) : Int) % (p : Int) = ((((X3n^3 + b) % p : Nat)) : Int) := by
      rw [Int.natCast_emod]
    rw [eL, eR] at hIntEq
    exact_mod_cast hIntEq
  have hnat := hnatGen _ _ hy3cast hx3cast
  exact hnat


/-! ## 6. Chord auxiliary and `addPt_onCurve` -/

theorem int_modEq_mul3 (p a b c : Int) (h : a % p = b % p) :
    ((a * c) % p) = ((b * c) % p) := int_modEq_zero p a b h c

theorem cast_x3_chord (p x1 x2 l : Nat) (hn : 0 < p)
    (hx1 : x1 < p) (hx2 : x2 < p) (hl : l < p) :
    ((((l * l + p * p - x1 - x2) % p : Nat) : Int) % (p : Int))
      = (((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) := by
  have hle : x1 + x2 ≤ l * l + p * p := by
    have hpp : p ≤ p * p := by
      calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * p := Nat.mul_le_mul_left p hn
    by_cases hp1 : p = 1
    · subst hp1
      simp at hx1 hx2 hl ⊢
      omega
    · have h2p : 2 * p ≤ p * p := by
        have h1 : p * 2 ≤ p * p := Nat.mul_le_mul_left p (by omega)
        omega
      have hll : 0 ≤ l * l := Nat.zero_le _
      omega
  have e2 : ((((l * l + p * p - x1 - x2) % p : Nat) : Int) % (p : Int))
      = (((l * l + p * p - x1 - x2 : Nat)) : Int) % (p : Int) := by
    rw [Int.natCast_emod, Int.emod_emod]
  rw [e2]
  have e1 : ((l * l + p * p - x1 - x2 : Nat) : Int)
      = ((l * l + p * p : Nat) : Int) - ((x1 + x2 : Nat) : Int) := by
    have hnn : x1 + x2 ≤ l * l + p * p := hle
    have hcast : ((l * l + p * p - (x1 + x2) : Nat) : Int)
        = ((l * l + p * p : Nat) : Int) - ((x1 + x2 : Nat) : Int) :=
      Int.natCast_sub hnn
    have hsub_eq : (l * l + p * p - x1 - x2 : Nat) = (l * l + p * p) - (x1 + x2) := by omega
    rw [hsub_eq]
    exact hcast
  rw [e1]
  have e3 : (((l * l + p * p : Nat) : Int) - ((x1 + x2 : Nat) : Int)) % (p : Int)
      = (((l : Int) * (l : Int) + (p : Int) * (p : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul]
  rw [e3]
  have e4 : ((l : Int) * (l : Int) + (p : Int) * (p : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)
      = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)) := by
    have hpp : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
    calc ((l : Int) * (l : Int) + (p : Int) * (p : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)
        = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) + (p : Int) * (p : Int)) % (p : Int) := by
          congr 1; omega
    _ = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int) + 0) % (p : Int) := by
          rw [Int.add_emod, hpp]
    _ = (((l : Int) * (l : Int) - ((x1 : Int) + (x2 : Int))) % (p : Int)) := by simp
  rw [e4]
  have hsq : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h1 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h1] at hh
    exact hh
  congr 1
  rw [hsq]
  omega

theorem chord_onCurve_aux (p b x1 x2 y1 y2 l : Nat) (hn : 0 < p)
    (hx1 : x1 < p) (hx2 : x2 < p) (hy1 : y1 < p) (hy2 : y2 < p) (hl : l < p)
    (hP : (y1 * y1) ≡ (x1^3 + b) [MOD p]) (hQ : (y2 * y2) ≡ (x2^3 + b) [MOD p])
    (hslope : (l * ((x2 + p * p - x1) % p)) % p = ((y2 + p * p - y1) % p) % p)
    (hdne : ((x2 + p * p - x1) % p) ≠ 0)
    (invF : Nat → Nat) (hinv : FieldInvAxiom p invF) :
    onCurve p b (some (((l * l + p * p - x1 - x2) % p),
      ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p))) := by
  have hsq : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h1 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h1] at hh
    exact hh
  have hpInt : (0:Int) < (p : Int) := by exact_mod_cast hn
  have hpp : p ≤ p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
    _ ≤ p * p := Nat.mul_le_mul_left p hn
  -- cast of (x2+p*p-x1)%p ≡ X2-X1 and (y2+p*p-y1)%p ≡ Y2-Y1 (Int)
  have hcast_d : ((((x2 + p * p - x1) % p : Nat) : Int) % (p : Int))
      = (((x2 : Int) - (x1 : Int)) % (p : Int)) := by
    have e1 : ((((x2 + p * p - x1) % p : Nat) : Int) % (p : Int))
        = (((x2 + p * p - x1 : Nat)) : Int) % (p : Int) := by
      rw [Int.natCast_emod, Int.emod_emod]
    rw [e1]
    have hcast : ((x2 + p * p - x1 : Nat) : Int)
        = ((x2 + p * p : Nat) : Int) - ((x1 : Nat) : Int) :=
      Int.natCast_sub (by omega)
    rw [hcast]
    have e3 : (((x2 + p * p : Nat) : Int) - ((x1 : Nat) : Int)) % (p : Int)
        = (((x2 : Int) + (p : Int) * (p : Int) - ((x1 : Int))) % (p : Int)) := by
      congr 1
    rw [e3]
    have hpp0 : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
    have step : ∀ a b : Int, (a + (p:Int)*(p:Int) - b) % (p:Int) = (a - b) % (p:Int) := by
      intro a b
      have e : a + (p:Int)*(p:Int) - b = (a - b) + (p:Int)*(p:Int) := by omega
      rw [e, Int.add_emod, hpp0]
      simp only [Int.add_zero]
      rw [Int.emod_emod]
    exact step _ _
  have hcast_e : ((((y2 + p * p - y1) % p : Nat) : Int) % (p : Int))
      = (((y2 : Int) - (y1 : Int)) % (p : Int)) := by
    have e1 : ((((y2 + p * p - y1) % p : Nat) : Int) % (p : Int))
        = (((y2 + p * p - y1 : Nat)) : Int) % (p : Int) := by
      rw [Int.natCast_emod, Int.emod_emod]
    rw [e1]
    have hcast : ((y2 + p * p - y1 : Nat) : Int)
        = ((y2 + p * p : Nat) : Int) - ((y1 : Nat) : Int) :=
      Int.natCast_sub (by omega)
    rw [hcast]
    have e3 : (((y2 + p * p : Nat) : Int) - ((y1 : Nat) : Int)) % (p : Int)
        = (((y2 : Int) + (p : Int) * (p : Int) - ((y1 : Int))) % (p : Int)) := by
      congr 1
    rw [e3]
    have hpp0 : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
    have step : ∀ a b : Int, (a + (p:Int)*(p:Int) - b) % (p:Int) = (a - b) % (p:Int) := by
      intro a b
      have e : a + (p:Int)*(p:Int) - b = (a - b) + (p:Int)*(p:Int) := by omega
      rw [e, Int.add_emod, hpp0]
      simp only [Int.add_zero]
      rw [Int.emod_emod]
    exact step _ _
  have hslopeInt : (((l : Int) * ((x2 : Int) - (x1 : Int))) % (p : Int))
      = (((y2 : Int) - (y1 : Int)) % (p : Int)) := by
    have e1 : (((l : Int) * ((x2 : Int) - (x1 : Int))) % (p : Int))
        = (((l * ((x2 + p * p - x1) % p) : Nat)) : Int) % (p : Int) := by
      have stepA : (((x2 : Int) - (x1 : Int)) % (p : Int))
          = ((((x2 + p * p - x1) % p : Nat) : Int) % (p : Int)) := hcast_d.symm
      have stepB : (((x2 : Int) - (x1 : Int)) * (l : Int)) % (p : Int)
          = ((((x2 + p * p - x1) % p : Nat) : Int) * (l : Int)) % (p : Int) :=
        int_modEq_zero _ _ _ stepA (l : Int)
      have hcomm1 : ((l : Int) * ((x2 : Int) - (x1 : Int))) = (((x2 : Int) - (x1 : Int)) * (l : Int)) := by
        rw [Int.mul_comm]
      have hcomm2 : ((l : Int) * (((x2 + p * p - x1) % p : Nat) : Int))
          = ((((x2 + p * p - x1) % p : Nat) : Int) * (l : Int)) := by
        rw [Int.mul_comm]
      rw [hcomm1, stepB, ← hcomm2, Int.natCast_mul]
    have e2 : (((y2 : Int) - (y1 : Int)) % (p : Int))
        = ((((y2 + p * p - y1) % p : Nat)) : Int) % (p : Int) := by
      rw [← hcast_e]
    rw [e1, e2, ← Int.natCast_emod, ← Int.natCast_emod]
    exact congrArg (fun t : Nat => (t : Int)) hslope
  have hy1int : (((y1 : Int)^2 - (x1 : Int)^3 - (b : Int)) % (p : Int)) = 0 := by
    have hh : ((y1 * y1 : Nat) : Int) % (p : Int) = (((x1^3 + b) : Nat) : Int) % (p : Int) :=
      natModEq_int p _ _ hP
    have e1 : ((y1 : Int)^2 - (x1 : Int)^3 - (b : Int))
        = ((y1 * y1 : Nat) : Int) - (((x1^3 + b) : Nat) : Int) := by
      rw [hsq]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      omega
    rw [e1]
    exact int_sub_emod_zero _ _ _ hpInt hh
  have hy2int : (((y2 : Int)^2 - (x2 : Int)^3 - (b : Int)) % (p : Int)) = 0 := by
    have hh : ((y2 * y2 : Nat) : Int) % (p : Int) = (((x2^3 + b) : Nat) : Int) % (p : Int) :=
      natModEq_int p _ _ hQ
    have e1 : ((y2 : Int)^2 - (x2 : Int)^3 - (b : Int))
        = ((y2 * y2 : Nat) : Int) - (((x2^3 + b) : Nat) : Int) := by
      rw [hsq]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      omega
    rw [e1]
    exact int_sub_emod_zero _ _ _ hpInt hh
  have hl_int : (((l : Int) * ((x2 : Int) - (x1 : Int)) - ((y2 : Int) - (y1 : Int))) % (p : Int)) = 0 :=
    int_sub_emod_zero _ _ _ hpInt hslopeInt
  -- certificate times (X2-X1)
  have hcertInt : ((((x2 : Int) - (x1 : Int)) * ((((l : Int) * ((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))) - (y1 : Int))^2 - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int))))) % (p : Int)) = 0 := by
    have hid := chord_cert (x1 : Int) (x2 : Int) (y1 : Int) (y2 : Int) (l : Int) (b : Int)
    have hidmod : ((((x2 : Int) - (x1 : Int)) * (((l : Int) * ((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))) - (y1 : Int))^2 - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int)))) % (p : Int))
        = (((-((l : Int)^2) + (x1 : Int) + 2 * (x2 : Int)) * (((y1 : Int)^2) - ((x1 : Int)^3) - (b : Int)) + (((l : Int)^2) - 2 * (x1 : Int) - (x2 : Int)) * (((y2 : Int)^2) - ((x2 : Int)^3) - (b : Int)) + (-((l : Int)^3) * (x1 : Int) + (((l : Int)^3) * (x2 : Int)) + (((l : Int)^2) * (y1 : Int)) + (((l : Int)^2) * (y2 : Int)) + 2 * (l : Int) * ((x1 : Int)^2) - (l : Int) * (x1 : Int) * (x2 : Int) - (l : Int) * ((x2 : Int)^2) - 2 * (x1 : Int) * (y1 : Int) - 2 * (x1 : Int) * (y2 : Int) - (x2 : Int) * (y1 : Int) - (x2 : Int) * (y2 : Int)) * (((l : Int) * ((x2 : Int) - (x1 : Int))) - ((y2 : Int) - (y1 : Int)))) % (p : Int)) := by
      rw [hid]
    rw [hidmod]
    have t1 : (((-((l : Int)^2) + (x1 : Int) + 2 * (x2 : Int)) * (((y1 : Int)^2 - (x1 : Int)^3 - (b : Int)))) % (p:Int)) = 0 := by
      rw [Int.mul_emod, hy1int]; simp
    have t2 : ((((l : Int)^2 - 2 * (x1 : Int) - (x2 : Int)) * (((y2 : Int)^2 - (x2 : Int)^3 - (b : Int)))) % (p:Int)) = 0 := by
      rw [Int.mul_emod, hy2int]; simp
    have t3 : (((-((l : Int)^3) * (x1 : Int) + ((l : Int)^3) * (x2 : Int) + ((l : Int)^2) * (y1 : Int) + ((l : Int)^2) * (y2 : Int) + 2 * (l : Int) * (x1 : Int)^2 - (l : Int) * (x1 : Int) * (x2 : Int) - (l : Int) * (x2 : Int)^2 - 2 * (x1 : Int) * (y1 : Int) - 2 * (x1 : Int) * (y2 : Int) - (x2 : Int) * (y1 : Int) - (x2 : Int) * (y2 : Int)) * (((l : Int) * ((x2 : Int) - (x1 : Int))) - ((y2 : Int) - (y1 : Int))))) % (p:Int) = 0 := by
      have hcomm : (((l : Int) * ((x2 : Int) - (x1 : Int))) - ((y2 : Int) - (y1 : Int))) = (((l : Int) * ((x2 : Int) - (x1 : Int))) - ((y2 : Int) - (y1 : Int))) := rfl
      rw [Int.mul_emod, hl_int]; simp
    simp only [Int.add_emod, Int.emod_emod]
    rw [t1, t2, t3]
    simp only [Int.add_zero, Int.zero_emod, Int.emod_emod]
  -- cancel (X2-X1) via invF d cast
  have hEint : (((((l : Int) * ((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))) - (y1 : Int))^2 - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int)))) % (p : Int)) = 0 := by
    have hinvd := hinv ((x2 + p * p - x1) % p) (by simpa using hdne)
    unfold ModEq at hinvd
    have hinvdint : ((((x2 : Int) - (x1 : Int)) * ((invF ((x2 + p * p - x1) % p) : Nat) : Int)) % (p : Int)) = 1 % p := by
      have e1 : ((((x2 + p * p - x1) % p : Nat) : Int) * ((invF ((x2 + p * p - x1) % p) : Nat) : Int)) % (p : Int) = 1 % p := by
        have e2 : ((((x2 + p * p - x1) % p : Nat) : Int) * ((invF ((x2 + p * p - x1) % p) : Nat) : Int))
            = (((((x2 + p * p - x1) % p) * invF ((x2 + p * p - x1) % p) : Nat)) : Int) := by
          simp only [Int.natCast_mul]
        rw [e2, ← Int.natCast_emod]
        exact congrArg (fun t : Nat => (t : Int)) hinvd
      have step1 : ((((x2 : Int) - (x1 : Int)) * ((invF ((x2 + p * p - x1) % p) : Nat) : Int)) % (p : Int))
          = ((((x2 + p * p - x1) % p : Nat) : Int) * ((invF ((x2 + p * p - x1) % p) : Nat) : Int)) % (p : Int) := by
        rw [Int.mul_emod, ← hcast_d]
        rw [← Int.mul_emod]
      rw [step1]
      exact e1
    exact cancel_mul_int (p : Int) ((x2 : Int) - (x1 : Int)) _ ((invF ((x2 + p * p - x1) % p) : Nat) : Int) hpInt hcertInt hinvdint
  -- cast back (same pattern as doubling, with X3int = L^2-X1-X2)
  have hx3cast := cast_x3_chord p x1 x2 l hn hx1 hx2 hl
  have hX3lt : ((l * l + p * p - x1 - x2) % p) < p := Nat.mod_lt _ hn
  have hX3le : ((l * l + p * p - x1 - x2) % p) ≤ x1 + p * p := by omega
  have hy3cast : ((((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) % (p : Int))
      = (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)) % (p : Int)) := by
    have e1 : ((((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) % (p : Int))
        = (((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1 : Nat)) : Int) % (p : Int) := by
      rw [Int.natCast_emod, Int.emod_emod]
    rw [e1]
    have hcast : ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1 : Nat) : Int)
        = (l : Int) * ((x1 : Int) + (p : Int) * (p : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int))
          + (p : Int) * (p : Int) - (y1 : Int) := by
      have h1 : ((x1 + p * p - ((l * l + p * p - x1 - x2) % p) : Nat) : Int)
          = ((x1 + p * p : Nat) : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int) :=
        Int.natCast_sub hX3le
      have h2 : ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1 : Nat) : Int)
          = ((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p : Nat) : Int) - ((y1 : Nat) : Int) := by
        apply Int.natCast_sub
        omega
      rw [h2]
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [h1]
      simp only [Int.natCast_add, Int.natCast_mul]
    rw [hcast]
    have hdiff_id : ((l : Int) * ((x1 : Int) + (p : Int) * (p : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int)) + (p : Int) * (p : Int) - (y1 : Int))
        - ((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int))
        = -((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))))
          + ((p : Int) * (p : Int)) * ((l : Int)) + (p : Int) * (p : Int) := by
      grind
    have hdiff0 : (((l : Int) * ((x1 : Int) + (p : Int) * (p : Int) - (((l * l + p * p - x1 - x2) % p : Nat) : Int)) + (p : Int) * (p : Int) - (y1 : Int))
        - ((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int))) % (p : Int) = 0 := by
      rw [hdiff_id]
      have hterm1 : (-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))))) % (p : Int) = 0 := by
        have hinner : ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int) = 0 :=
          int_sub_emod_zero _ _ _ hpInt hx3cast
        have hdvd : (p:Int) ∣ ((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.mul_emod, hinner]
          simp only [Int.mul_zero, Int.zero_emod]
        have hdvdneg : (p:Int) ∣ (-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))))) := by
          obtain ⟨q, hq⟩ := hdvd
          exact ⟨-q, by rw [hq, Int.mul_neg]⟩
        exact Int.emod_eq_zero_of_dvd hdvdneg
      have hterm2 : (((p : Int) * (p : Int)) * ((l : Int))) % (p : Int) = 0 := by
        have e : ((p : Int) * (p : Int)) * ((l : Int)) = (p : Int) * ((p : Int) * (l : Int)) := by
          rw [Int.mul_assoc]
        rw [e]
        exact Int.mul_emod_right _ _
      have hterm3 : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
      have hsplit : (-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) + ((p : Int) * (p : Int)) * ((l : Int)) + (p : Int) * (p : Int)) % (p : Int)
          = (((-((l : Int) * ((((l * l + p * p - x1 - x2) % p : Nat) : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int))))) % (p : Int)
            + (((p : Int) * (p : Int)) * ((l : Int))) % (p : Int) + ((p : Int) * (p : Int)) % (p : Int)) % (p : Int)) := by
        rw [Int.add_emod, Int.add_emod]
        simp only [Int.emod_emod, Int.add_emod]
      rw [hsplit, hterm1, hterm2, hterm3]
      simp only [Int.emod_emod, Int.add_zero, Int.zero_emod]
    exact int_sub_emod_eq _ _ _ hpInt hdiff0
  have hgoalIntGen : ∀ Y3c X3c : Int,
      Y3c % (p : Int) = (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)) % (p : Int)) →
      X3c % (p : Int) = (((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) →
      ((Y3c^2 - X3c^3 - (b : Int)) % (p : Int)) = 0 := by
    intro Y3c X3c hY hX
    have hcu : ∀ a : Int, a^3 = a * a * a := fun a => by
      have hh : a^(2+1) = a^2 * a := Int.pow_succ a 2
      rw [hsq] at hh
      exact hh
    have step1 : (Y3c^2) % (p : Int)
        = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))^2) % (p : Int) := by
      calc (Y3c^2) % (p : Int)
          = ((Y3c * Y3c)) % (p : Int) := by rw [hsq Y3c]
      _ = (((Y3c % (p : Int)) * (Y3c % (p : Int)))) % (p : Int) := Int.mul_emod _ _ _
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)) % (p : Int))
          * (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)) % (p : Int))) % (p : Int) := by
            rw [hY]
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int))
          * (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))) % (p : Int)) :=
            (Int.mul_emod _ _ _).symm
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))^2) % (p : Int) :=
            congrArg (· % (p : Int)) (hsq (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))).symm
    have step2 : (X3c^3) % (p : Int)
        = ((((l : Int)^2 - (x1 : Int) - (x2 : Int))^3) % (p : Int)) := by
      have s1 : ((X3c * X3c) % (p : Int)) = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * X3c) % (p : Int)) := by
        calc ((X3c * X3c) % (p : Int))
            = ((X3c % (p : Int)) * (X3c % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
        _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) * (X3c % (p : Int))) % (p : Int) := by rw [hX]
        _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * X3c) % (p : Int)) := (Int.mul_emod _ _ _).symm
      calc (X3c^3) % (p : Int)
          = ((X3c * X3c) * X3c) % (p : Int) := by rw [hcu X3c]
      _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * X3c) * X3c) % (p : Int) := by
            exact int_modEq_zero _ _ _ s1 X3c
      _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) * X3c) % (p : Int) := by
            have hc : (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * X3c) % (p : Int)
                = (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int) := by
              calc (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * X3c) % (p : Int)
                  = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) * (X3c % (p : Int))) % (p : Int) :=
                    Int.mul_emod _ _ _
              _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) * (((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int))) % (p : Int) := by
                    rw [hX]
              _ = (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int) :=
                    (Int.mul_emod _ _ _).symm
            exact int_modEq_zero _ _ _ hc X3c
      _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int) := by
            rw [Int.mul_emod, hX, ← Int.mul_emod]
      _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int))^3) % (p : Int)) := by
            rw [hcu (((l : Int)^2 - (x1 : Int) - (x2 : Int)))]
    have hsum : ((Y3c^2 - X3c^3 - (b : Int)) % (p:Int))
        = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int))^2
        - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int))) % (p:Int)) := by
      have hdiff : ((Y3c^2 - X3c^3 - (b : Int))
          - (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int))^2
          - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int)))) % (p:Int) = 0 := by
        have e1 : ((Y3c^2 - ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))^2)) % (p:Int)) = 0 :=
          int_sub_emod_zero _ _ _ hpInt step1
        have e2 : ((X3c^3 - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3)) % (p:Int)) = 0 :=
          int_sub_emod_zero _ _ _ hpInt step2
        have e3 : ((Y3c^2 - X3c^3 - (b : Int))
            - (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int))^2
            - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int))))
            = (Y3c^2 - ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))^2))
            - (X3c^3 - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3)) := by grind
        rw [e3, Int.sub_emod, e1, e2]
        simp only [Int.zero_emod, Int.sub_zero]
      exact int_sub_emod_eq _ _ _ hpInt hdiff
    rw [hsum]
    exact hEint
  have hnatGen : ∀ Y3n X3n : Nat,
      (((Y3n : Nat) : Int) % (p : Int)) = (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)) % (p : Int)) →
      (((X3n : Nat) : Int) % (p : Int)) = (((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) →
      (Y3n * Y3n) % p = (X3n^3 + b) % p := by
    intro Y3n X3n hY hX
    have hsq2 : ∀ a : Int, a^2 = a * a := fun a => by
      have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
      have h11 : a^1 = a := by
        have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
        simpa using hh1
      rw [h11] at hh
      exact hh
    have hcu2 : ∀ a : Int, a^3 = a * a * a := fun a => by
      have hh : a^(2+1) = a^2 * a := Int.pow_succ a 2
      rw [hsq2] at hh
      exact hh
    have stepY : (((Y3n * Y3n : Nat)) : Int) % (p : Int)
        = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))^2) % (p : Int) := by
      calc (((Y3n * Y3n : Nat)) : Int) % (p : Int)
          = ((Y3n : Int) * (Y3n : Int)) % (p : Int) := by
            congr 1
      _ = (((Y3n : Int) % (p : Int)) * ((Y3n : Int) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)) % (p : Int))
          * (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)) % (p : Int))) % (p : Int) := by
            rw [hY]
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int))
          * (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))) % (p : Int)) :=
            (Int.mul_emod _ _ _).symm
      _ = ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))^2) % (p : Int) :=
            congrArg (· % (p : Int)) (hsq2 (((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))).symm
    have stepX : (((X3n^3 + b : Nat)) : Int) % (p : Int)
        = ((((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int)) % (p : Int)) := by
      have e1 : ((X3n^3 + b : Nat) : Int) = (X3n : Int)^3 + (b : Int) := by
        simp only [Int.natCast_add, Int.natCast_pow]
      have e2 : (((X3n : Int) * (X3n : Int) * (X3n : Int)) % (p : Int))
          = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int)) := by
        have s1 : (((X3n : Int) * (X3n : Int)) % (p : Int))
            = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * (X3n : Int)) % (p : Int)) := by
          calc (((X3n : Int) * (X3n : Int)) % (p : Int))
              = (((X3n : Int) % (p : Int)) * ((X3n : Int) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
          _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) * ((X3n : Int) % (p : Int))) % (p : Int) := by
                rw [hX]
          _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * (X3n : Int)) % (p : Int)) := (Int.mul_emod _ _ _).symm
        calc (((X3n : Int) * (X3n : Int) * (X3n : Int)) % (p : Int))
            = ((((X3n : Int) * (X3n : Int)) * (X3n : Int)) % (p : Int)) := rfl
        _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * (X3n : Int)) * (X3n : Int)) % (p : Int) := by
              exact int_modEq_zero _ _ _ s1 (X3n : Int)
        _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) * (X3n : Int)) % (p : Int) := by
              have hc : (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * (X3n : Int)) % (p : Int)
                  = (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int) := by
                calc (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * (X3n : Int)) % (p : Int)
                    = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) * ((X3n : Int) % (p : Int))) % (p : Int) :=
                      Int.mul_emod _ _ _
                _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int)) * (((l : Int)^2 - (x1 : Int) - (x2 : Int)) % (p : Int))) % (p : Int) := by
                      rw [hX]
                _ = (((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int) :=
                      (Int.mul_emod _ _ _).symm
              exact int_modEq_zero _ _ _ hc (X3n : Int)
        _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int) := by
              rw [Int.mul_emod, hX, ← Int.mul_emod]
      calc (((X3n^3 + b : Nat)) : Int) % (p : Int)
          = (((X3n : Int)^3 + (b : Int)) % (p : Int)) := by rw [e1]
      _ = (((X3n : Int)^3) % (p : Int) + ((b : Int) % (p : Int))) % (p : Int) := Int.add_emod _ _ _
      _ = ((((X3n : Int) * (X3n : Int) * (X3n : Int)) % (p : Int)) + ((b : Int) % (p : Int))) % (p : Int) := by
            rw [hcu2 (X3n : Int)]
      _ = (((((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int)) * ((l : Int)^2 - (x1 : Int) - (x2 : Int))) % (p : Int)) + ((b : Int) % (p : Int))) % (p : Int) := by
            rw [e2]
      _ = ((((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int)) % (p : Int)) := by
            rw [← Int.add_emod, ← hcu2 (((l : Int)^2 - (x1 : Int) - (x2 : Int)))]
    have hIntEq : (((Y3n * Y3n : Nat)) : Int) % (p : Int)
        = (((X3n^3 + b : Nat)) : Int) % (p : Int) := by
      rw [stepY, stepX]
      have hsub : ((((l : Int) * (((x1 : Int) - ((l : Int)^2 - (x1 : Int) - (x2 : Int)))) - (y1 : Int)))^2 - (((l : Int)^2 - (x1 : Int) - (x2 : Int))^3 + (b : Int))) % (p : Int) = 0 := hEint
      exact int_sub_emod_eq _ _ _ hpInt hsub
    have eL : (((Y3n * Y3n : Nat)) : Int) % (p : Int) = (((Y3n * Y3n) % p : Nat) : Int) := by
      rw [Int.natCast_emod]
    have eR : (((X3n^3 + b : Nat)) : Int) % (p : Int) = ((((X3n^3 + b) % p : Nat)) : Int) := by
      rw [Int.natCast_emod]
    rw [eL, eR] at hIntEq
    exact_mod_cast hIntEq
  have hnat := hnatGen _ _ hy3cast hx3cast
  exact hnat

/-- From `(x2 + p² − x1) % p = 0` with `x1,x2 < p` derive `x1 % p = x2 % p`.
    Uses the Int cast: `x2 + p² − x1 ≡ x2 − x1 [MOD p]`. -/
theorem mod_zero_imp_xeq (p x1 x2 : Nat) (hn : 0 < p) (hx1 : x1 < p) (hx2 : x2 < p)
    (h0 : (x2 + p*p - x1) % p = 0) : x1 % p = x2 % p := by
  have hle : x1 ≤ x2 + p*p := by
    have hpp : p ≤ p*p := by
      calc p = p*1 := (Nat.mul_one p).symm
           _ ≤ p*p := Nat.mul_le_mul_left p hn
    omega
  have hcast : (((x2 + p*p - x1 : Nat) : Int) % (p : Int)) = 0 := by
    have e : (((x2 + p*p - x1 : Nat) : Int) % (p : Int)) = ((x2 + p*p - x1) % p : Nat) :=
      Int.natCast_emod (x2 + p*p - x1) p
    rw [e, h0]; simp
  have hsub : ((x2 + p*p - x1 : Nat) : Int) = (x2:Int) + (p:Int)*(p:Int) - (x1:Int) := by
    rw [Int.natCast_sub hle]
    simp only [Int.natCast_add, Int.natCast_mul]
  rw [hsub] at hcast
  have hpp0 : ((p:Int)*(p:Int)) % (p:Int) = 0 := by rw [Int.mul_emod]; simp
  have hmod : ((x2:Int) + (p:Int)*(p:Int) - (x1:Int)) % (p:Int)
      = ((x2:Int) - (x1:Int)) % (p:Int) := by
    rw [Int.sub_emod, Int.add_emod, hpp0]; simp
  rw [hmod] at hcast
  have hi := int_sub_emod_eq (p : Int) (x2 : Int) (x1 : Int) (by exact_mod_cast hn) hcast
  have hn1 : ((x1 : Int) % (p : Int)) = ((x1 % p : Nat) : Int) := Int.natCast_emod x1 p
  have hn2 : ((x2 : Int) % (p : Int)) = ((x2 % p : Nat) : Int) := Int.natCast_emod x2 p
  rw [hn1, hn2] at hi
  exact_mod_cast hi.symm

/-- From `(y1 + p² − y2) % p = 0` with `y1,y2 < p` derive `y1 = y2`.
    Replaces a long quotient-bound case split whose `omega` goals were
    unprovable from the available constraints. -/
theorem mod_zero_imp_yeq (p y1 y2 : Nat) (hn : 0 < p) (hy1 : y1 < p) (hy2 : y2 < p)
    (hcase : (y1 + p*p - y2) % p = 0) : y1 = y2 := by
  have hle : y2 ≤ y1 + p*p := by
    have hpp : p ≤ p*p := by
      calc p = p*1 := (Nat.mul_one p).symm
           _ ≤ p*p := Nat.mul_le_mul_left p hn
    omega
  have hcast : (((y1 + p*p - y2 : Nat) : Int) % (p : Int)) = 0 := by
    have e : (((y1 + p*p - y2 : Nat) : Int) % (p : Int)) = ((y1 + p*p - y2) % p : Nat) :=
      Int.natCast_emod (y1 + p*p - y2) p
    rw [e, hcase]; simp
  have hsub : ((y1 + p*p - y2 : Nat) : Int) = (y1:Int) + (p:Int)*(p:Int) - (y2:Int) := by
    rw [Int.natCast_sub hle]
    simp only [Int.natCast_add, Int.natCast_mul]
  rw [hsub] at hcast
  have hpp0 : ((p:Int)*(p:Int)) % (p:Int) = 0 := by rw [Int.mul_emod]; simp
  have hmod : ((y1:Int) + (p:Int)*(p:Int) - (y2:Int)) % (p:Int)
      = ((y1:Int) - (y2:Int)) % (p:Int) := by
    rw [Int.sub_emod, Int.add_emod, hpp0]; simp
  rw [hmod] at hcast
  have hdiff : (y1:Int) - (y2:Int) = 0 := by
    have hge : -((p:Int)) < (y1:Int) - (y2:Int) := by
      have hy2i : (y2:Int) < (p:Int) := by exact_mod_cast hy2
      have hy1i : (y1:Int) ≥ 0 := by exact_mod_cast (Nat.zero_le y1)
      omega
    have hlt : (y1:Int) - (y2:Int) < (p:Int) := by
      have hy1i : (y1:Int) < (p:Int) := by exact_mod_cast hy1
      have hy2i : (y2:Int) ≥ 0 := by exact_mod_cast (Nat.zero_le y2)
      omega
    have hdvd : (p:Int) ∣ ((y1:Int) - (y2:Int)) := Int.dvd_of_emod_eq_zero hcast
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_cases hqz : q = 0
      · exact hqz
      · rcases (show 0 < q ∨ q < 0 by omega) with hqpos | hqneg
        · have hge' : p*1 ≤ p*q :=
            (Int.mul_le_mul_left (by exact_mod_cast hn : (0:Int) < p)).2 (by omega)
          omega
        · have hle' : p*q ≤ p*(-1) :=
            (Int.mul_le_mul_left (by exact_mod_cast hn : (0:Int) < p)).2 (by omega)
          omega
    rw [hq0] at hq
    omega
  omega

theorem addPt_onCurve (p b : Nat) (invF : Nat → Nat) (hn : 0 < p)
    (hinv : FieldInvAxiom p invF) (hp_ne3 : p % 3 ≠ 0) (hp1 : p ≠ 1)
    (hdom : ∀ a b : Nat, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0)
    (P Q : Pt) (hP : onCurve p b P) (hQ : onCurve p b Q)
    (hPnorm : ∀ x y : Nat, P = some (x, y) → x < p ∧ y < p)
    (hQnorm : ∀ x y : Nat, Q = some (x, y) → x < p ∧ y < p) :
    onCurve p b (addPt p invF P Q) := by
  cases P with
  | none =>
    simp only [addPt]
    exact hQ
  | some q1 =>
    obtain ⟨x1, y1⟩ := q1
    cases Q with
    | none =>
      simp only [addPt]
      exact hP
    | some q2 =>
      obtain ⟨x2, y2⟩ := q2
      have hP' : (y1 * y1) ≡ (x1^3 + b) [MOD p] := hP
      have hQ' : (y2 * y2) ≡ (x2^3 + b) [MOD p] := hQ
      obtain ⟨hx1, hy1⟩ := hPnorm x1 y1 rfl
      obtain ⟨hx2, hy2⟩ := hQnorm x2 y2 rfl
      simp only [addPt]
      by_cases hneg : x1 % p = x2 % p ∧ (y1 + y2) % p = 0
      · rw [if_pos hneg]
        trivial
      · rw [if_neg hneg]
        by_cases hdbl : x1 % p = x2 % p ∧ y1 % p = y2 % p
        · rw [if_pos hdbl]
          obtain ⟨hx, hy⟩ := hdbl
          have h2y : (2 * y1) % p ≠ 0 := by
            intro h0
            apply hneg
            refine ⟨hx, ?_⟩
            have e1 : (y1 + y2) % p = (2 * y1) % p := by
              have ea : (y1 + y2) % p = (y1 % p + y2 % p) % p := by
                simp only [Nat.add_mod, Nat.mod_mod]
              have eb : (2 * y1) % p = (2 * (y1 % p)) % p := by
                simp only [Nat.mul_mod, Nat.mod_mod]
              rw [ea, eb, hy]
              congr 1
              omega
            rw [e1, h0]
          have hslopeNat := slope_dbl p x1 y1 invF hinv h2y
          have hl_lt : (3 * x1 * x1 % p * invF (2 * y1 % p)) % p < p := Nat.mod_lt _ hn
          -- goal point is some (x3, y3) with l := slope expr; apply dbl aux (its statement uses l as variable: unify l := slope expr; goal defeq after let-unfold? addPt let l := ...; goal shows let-expanded form as in dbl aux statement? dbl aux conclusion: some (((l*l+p*p-x1-x2)%p), ((l*(x1+p*p-((l*l+p*p-x1-x2)%p))+p*p-y1)%p)) with l:=slope expr matches goal's let-expanded coordinates syntactically (let x3 in goal is that %p expr; y3 uses x3 let-bound: goal may display let x3 := ...; some (x3, ...) -- `show` change to aux conclusion form:
          exact dbl_onCurve_aux p b x1 x2 y1 _ hn hx hx1 hx2 hl_lt hy1 hP' hslopeNat hp_ne3 hp1 invF hinv
        · rw [if_neg hdbl]
          have hx12_of : ∀ {a b : Nat}, a < p → b < p → a % p = b % p → a = b := by
            intro a b ha hb hab
            rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
            exact hab
          have hxne : x1 % p ≠ x2 % p := by
            intro hxeq
            have hx12 : x1 = x2 := hx12_of hx1 hx2 hxeq
            have hysq : (y1 * y1) % p = (y2 * y2) % p := by
              unfold ModEq at hP' hQ'
              rw [hP', hQ', hx12]
            have hfact : ((y1 + p * p - y2) * (y1 + y2)) % p = 0 := by
              have hid : ((y1 + p * p - y2) * (y1 + y2) : Nat)
                  = (y1 * y1 + p * p * (y1 + y2)) - (y2 * y2) := by
                have hy2le : y2 ≤ y1 + p * p := by
                  have hpp : p ≤ p * p := by
                    calc p = p * 1 := (Nat.mul_one p).symm
                    _ ≤ p * p := Nat.mul_le_mul_left p hn
                  omega
                have hcast : (((y1 + p * p - y2) * (y1 + y2) : Nat) : Int)
                    = (((y1 * y1 + p * p * (y1 + y2) : Nat) : Int) - (((y2 * y2) : Nat) : Int)) := by
                  have h1 : ((y1 + p * p - y2 : Nat) : Int)
                      = ((y1 + p * p : Nat) : Int) - ((y2 : Nat) : Int) :=
                    Int.natCast_sub hy2le
                  simp only [Int.natCast_mul, h1]
                  simp only [Int.natCast_add, Int.natCast_mul]
                  grind
                have hle : y2 * y2 ≤ y1 * y1 + p * p * (y1 + y2) := by
                  by_cases hsum0 : y1 + y2 = 0
                  · have hboth : y1 = 0 ∧ y2 = 0 := by omega
                    simp [hboth.1, hboth.2]
                  · have h1 : y2 * y2 ≤ p * p := Nat.mul_le_mul (by omega : y2 ≤ p) (by omega : y2 ≤ p)
                    have h2 : p * p ≤ p * p * (y1 + y2) :=
                      Nat.le_mul_of_pos_right _ (by omega)
                    omega
                have h3 : (((y1 * y1 + p * p * (y1 + y2) : Nat) : Int) - (((y2 * y2) : Nat) : Int))
                    = (((y1 * y1 + p * p * (y1 + y2) - y2 * y2 : Nat)) : Int) := by
                  rw [Int.natCast_sub hle]
                rw [h3] at hcast
                exact_mod_cast hcast
              rw [hid]
              have hle2 : y2 * y2 ≤ y1 * y1 + p * p * (y1 + y2) := by
                by_cases hsum0 : y1 + y2 = 0
                · have hboth : y1 = 0 ∧ y2 = 0 := by omega
                  simp [hboth.1, hboth.2]
                · have h1 : y2 * y2 ≤ p * p := Nat.mul_le_mul (by omega : y2 ≤ p) (by omega : y2 ≤ p)
                  have h2 : p * p ≤ p * p * (y1 + y2) :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  omega
              have heq : (y1 * y1 + p * p * (y1 + y2)) % p = (y2 * y2) % p := by
                have hpp0 : (p * p * (y1 + y2)) % p = 0 := by
                  have e : p * p * (y1 + y2) = p * (p * (y1 + y2)) := by
                    rw [Nat.mul_assoc]
                  rw [e]
                  exact Nat.mul_mod_right _ _
                have e2 : ((y1 * y1 + p * p * (y1 + y2)) % p) = ((y1 * y1) % p) := by
                  rw [Nat.add_mod, hpp0]
                  simp
                rw [e2, hysq]
              have hA := Nat.div_add_mod (y1 * y1 + p * p * (y1 + y2)) p
              have hB := Nat.div_add_mod (y2 * y2) p
              have hltA : (y1 * y1 + p * p * (y1 + y2)) % p < p := Nat.mod_lt _ hn
              have hltB : (y2 * y2) % p < p := Nat.mod_lt _ hn
              have hAB : (y1 * y1 + p * p * (y1 + y2)) - (y2 * y2)
                  = p * ((y1 * y1 + p * p * (y1 + y2)) / p - (y2 * y2) / p)
                    + ((y1 * y1 + p * p * (y1 + y2)) % p - (y2 * y2) % p) := by
                have hmulsub : p * ((y1 * y1 + p * p * (y1 + y2)) / p - (y2 * y2) / p)
                    = p * ((y1 * y1 + p * p * (y1 + y2)) / p) - p * ((y2 * y2) / p) :=
                  Nat.mul_sub _ _ _
                omega
              rw [hAB, heq]
              simp
            have hdom_res := hdom (y1 + p * p - y2) (y1 + y2) hfact
            rcases hdom_res with hcase | hcase
            · have hy12 : y1 = y2 :=
                mod_zero_imp_yeq p y1 y2 hn hy1 hy2 hcase
              have hyEq : y1 % p = y2 % p := by rw [hy12]
              exact absurd hyEq (fun h => hdbl ⟨hxeq, h⟩)
            · exact absurd hcase (fun hz => hneg ⟨hxeq, hz⟩)
          have hdne : ((x2 + p * p - x1) % p) ≠ 0 := by
            intro h0
            apply hxne
            exact mod_zero_imp_xeq p x1 x2 hn hx1 hx2 h0
          have hslopeNat := slope_chord p x1 x2 y1 y2 invF hinv hdne
          have hl_lt : (((y2 + p * p - y1) % p * invF ((x2 + p * p - x1) % p)) % p) < p :=
            Nat.mod_lt _ hn
          exact chord_onCurve_aux p b x1 x2 y1 y2 _ hn hx1 hx2 hy1 hy2 hl_lt hP' hQ' hslopeNat hdne invF hinv

/-! ## Open hypothesis for point-level φ-equivariance of `addPt`

To prove `phiPt p beta (addPt p invF P Q) =
          addPt p invF (phiPt p beta P) (phiPt p beta Q)`
one needs the inverse oracle to respect φ, in addition to
`FieldInvAxiom`.  We STATE the required hypothesis here (it is a
definition, not a theorem), so the remaining work is explicit.  It holds
for the concrete Fermat inverse when `β³ ≡ 1 [MOD p]`, since
`1/(βd) ≡ β²/d`. -/

/-- `invF (β·d) ≡ β² · invF d [MOD p]`.  Needed to show the chord/doubling
    slopes scale correctly under φ.  NOT yet discharged for the concrete
    secp16k1 inverse; see the README's "Not proved" section. -/
def PhiInvCompat (p beta : Nat) (invF : Nat → Nat) : Prop :=
  ∀ d : Nat, invF ((beta * d) % p) ≡ (beta^2 * invF d) [MOD p]

/-! ## discharging `PhiInvCompat` on nonzero residues -/

/-- `(1 % p) * (v % p) ≡ v [MOD p]` in `%`-form. -/
theorem one_mul_mod (p v : Nat) (hn : 0 < p) : ((1 % p) * (v % p)) % p = v % p := by
  by_cases hp : p = 1
  · subst hp
    simp only [Nat.mod_one]
  · have h1p : (1 : Nat) % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1p]
    simp

theorem inv_unique_mod (p a x y : Nat) (hn : 0 < p)
    (hx : (a * x) % p = (1 : Nat) % p) (hy : (a * y) % p = (1 : Nat) % p) : x % p = y % p := by
  have key : ∀ u v : Nat, (a * u) % p = (1 : Nat) % p → ((a * u) * v) % p = v % p := by
    intro u v hu
    have e1 : ((a * u) * v) % p = (((a * u) % p) * (v % p)) % p := by
      rw [Nat.mul_mod]
    rw [e1, hu]
    exact one_mul_mod p v hn
  have h1 : ((a * x) * y) % p = y % p := key x y hx
  have h2 : ((a * y) * x) % p = x % p := key y x hy
  have hcomm : (a * x) * y = (a * y) * x := by
    rw [Nat.mul_assoc, Nat.mul_comm x y, ← Nat.mul_assoc]
  have e : ((a * x) * y) % p = ((a * y) * x) % p := by rw [hcomm]
  rw [h1, h2] at e
  exact e.symm

theorem phiInvCompat_of_inv (p beta : Nat) (invF : Nat → Nat) (hn : 0 < p)
    (hinv : FieldInvAxiom p invF)
    (hdom : ∀ u v : Nat, (u * v) % p = 0 → u % p = 0 ∨ v % p = 0)
    (hβ : (beta^3) ≡ 1 [MOD p]) (hβ0 : beta % p ≠ 0)
    (d : Nat) (hd : d % p ≠ 0) :
    invF ((beta * d) % p) ≡ (beta^2 * invF d) [MOD p] := by
  have hβd : ((beta * d) % p) % p ≠ 0 := by
    intro h0
    have hprod : (((beta % p) * (d % p)) % p) = 0 := by
      have e1 : ((beta * d) % p) % p = ((beta % p) * (d % p)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod]
      rw [e1] at h0
      exact h0
    rcases hdom (beta % p) (d % p) hprod with h | h
    · exact hβ0 (by rwa [Nat.mod_mod] at h)
    · exact hd (by rwa [Nat.mod_mod] at h)
  have hinv_bd : (((beta * d) % p) * invF ((beta * d) % p)) % p = (1 : Nat) % p :=
    hinv ((beta * d) % p) hβd
  have hinv_d : (d * invF d) % p = (1 : Nat) % p := hinv d hd
  have hmul : (((beta * d) % p) * (beta^2 * invF d)) % p = (1 : Nat) % p := by
    have hcu : ∀ a : Nat, a^3 = a * a * a := fun a => by
      rw [show (3:Nat) = 2+1 from rfl, Nat.pow_succ]
      have hsq : ∀ x : Nat, x^2 = x * x := fun x => by
        rw [Nat.pow_succ, Nat.pow_one]
      rw [hsq]
    have hsq : ∀ a : Nat, a^2 = a * a := fun a => by
      rw [Nat.pow_succ, Nat.pow_one]
    have e1 : (((beta * d) % p) * (beta^2 * invF d)) % p
        = ((beta^3) * (d * invF d)) % p := by
      have step1 : (((beta * d) % p) * (beta^2 * invF d)) % p
          = ((beta * d) * (beta^2 * invF d)) % p := by
        calc (((beta * d) % p) * (beta^2 * invF d)) % p
            = ((((beta * d) % p) % p) * ((beta^2 * invF d) % p)) % p := Nat.mul_mod _ _ _
        _ = (((beta * d) % p) * ((beta^2 * invF d) % p)) % p := by rw [Nat.mod_mod]
        _ = ((beta * d) * (beta^2 * invF d)) % p := (Nat.mul_mod _ _ _).symm
      have step2 : ((beta * d) * (beta^2 * invF d)) % p
          = ((beta * beta * beta) * (d * invF d)) % p := by
        congr 1
        have hsqb : beta^2 = beta * beta := hsq beta
        rw [hsqb]
        calc (beta * d) * (beta * beta * invF d)
            = beta * (d * (beta * beta * invF d)) := Nat.mul_assoc beta d _
        _ = beta * (beta * (d * (beta * invF d))) := by
              congr 1
              calc d * (beta * beta * invF d)
                  = d * (beta * (beta * invF d)) := by rw [Nat.mul_assoc]
              _ = beta * (d * (beta * invF d)) := Nat.mul_left_comm d beta _
        _ = (beta * beta) * (beta * (d * invF d)) := by
              calc beta * (beta * (d * (beta * invF d)))
                  = (beta * beta) * (d * (beta * invF d)) := (Nat.mul_assoc beta beta _).symm
              _ = (beta * beta) * (beta * (d * invF d)) := by
                    congr 1
                    calc d * (beta * invF d)
                        = beta * (d * invF d) := Nat.mul_left_comm d beta _
                    _ = beta * (d * invF d) := rfl
        _ = (beta * beta * beta) * (d * invF d) := by
              simp only [Nat.mul_assoc]
      rw [step1, step2, ← hcu beta]
    rw [e1]
    have e2 : ((beta^3) * (d * invF d)) % p = (((beta^3) % p) * ((d * invF d) % p)) % p := by
      rw [Nat.mul_mod]
    rw [e2, hβ, hinv_d]
    exact one_mul_mod p 1 hn
  unfold ModEq at *
  exact inv_unique_mod p ((beta * d) % p) (invF ((beta * d) % p)) (beta^2 * invF d) hn hinv_bd hmul



theorem phiPt_addPt_none_left (p beta : Nat) (invF : Nat → Nat) (Q : Pt) :
    phiPt p beta (addPt p invF none Q) =
      addPt p invF (phiPt p beta none) (phiPt p beta Q) := by
  simp [addPt, phiPt]

theorem phiPt_addPt_none_right (p beta : Nat) (invF : Nat → Nat) (P : Pt) :
    phiPt p beta (addPt p invF P none) =
      addPt p invF (phiPt p beta P) (phiPt p beta none) := by
  cases P <;> rfl


/-! ## 3. Concrete secp16k1 constants (kernel-decided)

The constants are p = 65419, b = 7, G = (3, 48428), β = 3015,
λ = 30958, and n = 64921. The concrete checks below are discharged
by kernel decide. The general theorems retain explicit inverse-oracle
and integral-domain hypotheses. -/

def secp16_p : Nat := 65419
def secp16_b : Nat := 7
def secp16_G : Pt := some (3, 48428)
def secp16_beta : Nat := 3015
def secp16_lam : Nat := 30958
def secp16_n : Nat := 64921

/-- β³ ≡ 1 [MOD p] on secp16k1. -/
theorem secp16_beta3 : (secp16_beta^3) ≡ 1 [MOD secp16_p] := by decide

/-- The generator is on the curve: y² ≡ x³ + b [MOD p]. -/
theorem secp16_G_onCurve : onCurve secp16_p secp16_b secp16_G := by
  unfold onCurve secp16_p secp16_b secp16_G
  decide

/-- p ≠ 0 mod 3 and p ≠ 1, the two hypotheses `addPt_onCurve` needs. -/
theorem secp16_p_ne3 : secp16_p % 3 ≠ 0 := by decide
theorem secp16_p_ne1 : secp16_p ≠ 1 := by decide
theorem secp16_p_pos : 0 < secp16_p := by decide

/-- β is a primitive cube root (β ≢ 1), so the φ-orbit has size 3. -/
theorem secp16_beta_ne1 : secp16_beta % secp16_p ≠ 1 % secp16_p := by decide

/-- λ³ ≡ 1 [MOD n] on the scalar side. -/
theorem secp16_lam3 : (secp16_lam^3) ≡ 1 [MOD secp16_n] := by decide

/-- The secp16k1 scalar `λ` differs from the negation multiplier `−1`. -/
theorem secp16_lam_not_neg_one :
    secp16_lam % secp16_n ≠ (secp16_n - 1) % secp16_n := by decide

/-- The inverse image of the generator under φ: φ(G) has x = β·3 mod p. -/
theorem secp16_phiG_x :
    (phiPt secp16_p secp16_beta secp16_G) =
      some ((secp16_beta * 3) % secp16_p, 48428) := by decide

/-- `G` is not the point at infinity (needed by the walk). -/
theorem secp16_G_ne_inf : secp16_G ≠ none := by decide


/-! ## 4. Deterministic termination (pigeonhole on `Fin M`)

Induction on M proves that the first M+1 states of an iteration on
Fin M contain a repeat. -/

/-- Any `M+1` values in `Fin M` contain a repeat. -/
theorem pigeonhole_fin (M : Nat) (f : Fin (M+1) → Fin M) :
    ∃ i j : Fin (M+1), i ≠ j ∧ f i = f j := by
  induction M with
  | zero =>
      have h0 : (f ⟨0, by omega⟩).val < 0 := (f ⟨0, by omega⟩).isLt
      omega
  | succ M ih =>
      let last : Fin (M+1+1) := ⟨M+1, by omega⟩
      let embed : Fin (M+1) → Fin (M+1+1) := fun i => ⟨i.val, by omega⟩
      by_cases h : ∃ i : Fin (M+1), f (embed i) = f last
      · obtain ⟨i, hi⟩ := h
        refine ⟨embed i, last, ?_, hi⟩
        intro heq
        have := congrArg Fin.val heq
        simp [embed, last] at this
        omega
      · let top := (f last).val
        have htop : top < M+1 := (f last).isLt
        let g : Fin (M+1) → Fin M := fun i =>
          let v := (f (embed i)).val
          ⟨if v < top then v else v - 1, by
            have hv : v < M+1 := (f (embed i)).isLt
            have hne : v ≠ top := by
              intro heq
              apply h
              refine ⟨i, ?_⟩
              apply Fin.ext
              exact heq
            split <;> omega⟩
        obtain ⟨i, j, hij, hg⟩ := ih g
        refine ⟨embed i, embed j, ?_, ?_⟩
        · intro heq
          apply hij
          apply Fin.ext
          have := congrArg Fin.val heq
          simpa [embed] using this
        · apply Fin.ext
          have hi_ne : (f (embed i)).val ≠ top := by
            intro he; apply h; refine ⟨i, ?_⟩; apply Fin.ext; exact he
          have hj_ne : (f (embed j)).val ≠ top := by
            intro he; apply h; refine ⟨j, ?_⟩; apply Fin.ext; exact he
          have hgv := congrArg Fin.val hg
          dsimp [g] at hgv
          split at hgv <;> split at hgv <;> omega

/-- A functional iteration on `M` quotient classes repeats within `M+1`
    steps.  This is the deterministic termination bound. -/
def iterateKeys (M : Nat) (step : Fin M → Fin M) (start : Fin M) :
    Fin (M+1) → Fin M
  | ⟨0, _⟩ => start
  | ⟨k+1, hk⟩ => step (iterateKeys M step start ⟨k, by omega⟩)

theorem quotient_walk_repeats (M : Nat) (step : Fin M → Fin M) (start : Fin M) :
    ∃ i j : Fin (M+1), i ≠ j ∧
      iterateKeys M step start i = iterateKeys M step start j :=
  pigeonhole_fin M (iterateKeys M step start)

/-- Concrete instance: `M = n/6 = 64921/6 = 10820` for secp16k1. -/
theorem secp16_M : secp16_n / 6 = 10820 := by decide



/-! ## 5. Slope scaling under φ and `phiPt_addPt` commutation -/

theorem mul_mod_cancel_left (p a b : Nat) : (((a % p) * b) % p) = ((a * b) % p) := by
  calc (((a % p) * b) % p)
      = ((((a % p) % p) * (b % p)) % p) := Nat.mul_mod _ _ _
  _ = (((a % p) * (b % p)) % p) := by rw [Nat.mod_mod]
  _ = ((a * b) % p) := (Nat.mul_mod a b p).symm

theorem mul_mod_cancel_right (p a b : Nat) : ((a * (b % p)) % p) = ((a * b) % p) := by
  calc ((a * (b % p)) % p)
      = (((a % p) * ((b % p) % p)) % p) := Nat.mul_mod _ _ _
  _ = (((a % p) * (b % p)) % p) := by rw [Nat.mod_mod]
  _ = ((a * b) % p) := (Nat.mul_mod a b p).symm

theorem beta_mul_cancel (p beta x1 x2 : Nat) (invF : Nat → Nat) (hn : 0 < p)
    (hinv : FieldInvAxiom p invF) (hβ0 : beta % p ≠ 0)
    (h : ((beta * x1) % p) % p = ((beta * x2) % p) % p) : x1 % p = x2 % p := by
  have hinvβ : (beta * invF beta) % p = (1 : Nat) % p := hinv beta hβ0
  have key : ∀ u v : Nat, ((beta * u) * v) % p = u % p → (((beta * u) % p) * v) % p = u % p := by
    intro u v hu
    calc (((beta * u) % p) * v) % p
        = ((beta * u) * v) % p := mul_mod_cancel_left p (beta * u) v
    _ = u % p := hu
  have e1 : ((beta * x1) * invF beta) % p = x1 % p := by
    have step1 : ((beta * x1) * invF beta) % p = (x1 * (beta * invF beta)) % p := by
      congr 1
      grind
    rw [step1]
    have e2 : ((x1 * (beta * invF beta)) % p) = (((x1 % p) * ((beta * invF beta) % p)) % p) := by
      rw [Nat.mul_mod]
    rw [e2, hinvβ]
    rw [Nat.mul_comm (x1 % p) (1 % p)]
    exact one_mul_mod p x1 hn
  have e2 : ((beta * x2) * invF beta) % p = x2 % p := by
    have step1 : ((beta * x2) * invF beta) % p = (x2 * (beta * invF beta)) % p := by
      congr 1
      grind
    rw [step1]
    have e3 : ((x2 * (beta * invF beta)) % p) = (((x2 % p) * ((beta * invF beta) % p)) % p) := by
      rw [Nat.mul_mod]
    rw [e3, hinvβ]
    rw [Nat.mul_comm (x2 % p) (1 % p)]
    exact one_mul_mod p x2 hn
  have h2 : (((beta * x1) % p) * invF beta) % p = (((beta * x2) % p) * invF beta) % p := by
    calc (((beta * x1) % p) * invF beta) % p
        = ((((beta * x1) % p) % p) * (invF beta % p)) % p := Nat.mul_mod _ _ _
    _ = ((((beta * x2) % p) % p) * (invF beta % p)) % p := by rw [h]
    _ = (((beta * x2) % p) * invF beta) % p := by
          calc ((((beta * x2) % p) % p) * (invF beta % p)) % p
              = (((beta * x2) % p) * (invF beta % p)) % p := by
                rw [Nat.mod_mod]
          _ = (((beta * x2) % p) * invF beta) % p := by
                have hh : (((beta * x2) % p) * (invF beta % p)) % p
                    = ((((beta * x2) % p) % p) * (invF beta % p)) % p :=
                  congrArg (fun t => (t * (invF beta % p)) % p) (Nat.mod_mod (beta * x2) p).symm
                calc (((beta * x2) % p) * (invF beta % p)) % p
                    = ((((beta * x2) % p) % p) * (invF beta % p)) % p := hh
                _ = (((beta * x2) % p) * invF beta) % p := (Nat.mul_mod ((beta * x2) % p) (invF beta) p).symm
  have e3 : (((beta * x1) % p) * invF beta) % p = ((beta * x1) * invF beta) % p := by
    calc (((beta * x1) % p) * invF beta) % p
        = ((((beta * x1) % p) % p) * (invF beta % p)) % p := Nat.mul_mod _ _ _
    _ = (((beta * x1) % p) * (invF beta % p)) % p := by rw [Nat.mod_mod]
    _ = ((beta * x1) * invF beta) % p := (Nat.mul_mod (beta * x1) (invF beta) p).symm
  have e4 : (((beta * x2) % p) * invF beta) % p = ((beta * x2) * invF beta) % p := by
    calc (((beta * x2) % p) * invF beta) % p
        = ((((beta * x2) % p) % p) * (invF beta % p)) % p := Nat.mul_mod _ _ _
    _ = (((beta * x2) % p) * (invF beta % p)) % p := by rw [Nat.mod_mod]
    _ = ((beta * x2) * invF beta) % p := (Nat.mul_mod (beta * x2) (invF beta) p).symm
  rw [e3, e4, e1, e2] at h2
  exact h2


theorem slope_dbl_phi (p beta x y : Nat) (invF : Nat → Nat) :
    ((3 * ((beta * x) % p) * ((beta * x) % p) % p * invF (2 * y % p)) % p)
      ≡ (beta^2 * ((3 * x * x % p * invF (2 * y % p)) % p)) [MOD p] := by
  have hsq : ∀ a : Nat, a^2 = a * a := fun a => by
    rw [Nat.pow_succ, Nat.pow_one]
  have hcu : ∀ a : Nat, a^3 = a * a * a := fun a => by
    rw [show (3:Nat) = 2+1 from rfl, Nat.pow_succ, hsq]
  unfold ModEq
  have stepSub : ((3 * ((beta * x) % p) * ((beta * x) % p)) % p)
      = ((3 * (beta * x) * (beta * x)) % p) := by
    calc ((3 * ((beta * x) % p) * ((beta * x) % p)) % p)
        = (((3 * ((beta * x) % p)) % p) * ((beta * x) % p)) % p := by
          rw [Nat.mul_mod]
          simp only [Nat.mod_mod]
    _ = ((3 * (beta * x) * ((beta * x) % p)) % p) := by
          rw [show ((3 * ((beta * x) % p)) % p) = ((3 * (beta * x)) % p) from mul_mod_cancel_right p 3 (beta * x)]
          rw [mul_mod_cancel_left]
    _ = ((3 * (beta * x) * (beta * x)) % p) := by
          rw [mul_mod_cancel_right]
  have stepL : ((3 * ((beta * x) % p) * ((beta * x) % p) % p * invF (2 * y % p)) % p)
      = ((3 * (beta * x) * (beta * x) * invF (2 * y % p)) % p) := by
    calc ((3 * ((beta * x) % p) * ((beta * x) % p) % p * invF (2 * y % p)) % p)
        = (((3 * ((beta * x) % p) * ((beta * x) % p)) % p) * invF (2 * y % p)) % p := rfl
    _ = ((3 * (beta * x) * (beta * x) * invF (2 * y % p)) % p) := by
          rw [stepSub, mul_mod_cancel_left]
  have stepR : ((beta^2 * ((3 * x * x % p * invF (2 * y % p)) % p)) % p)
      = ((beta^2 * (3 * x * x * invF (2 * y % p))) % p) := by
    calc ((beta^2 * ((3 * x * x % p * invF (2 * y % p)) % p)) % p)
        = ((beta^2 * ((3 * x * x * invF (2 * y % p)) % p)) % p) :=
          congrArg (fun t => (beta^2 * t) % p) (mul_mod_cancel_left p (3 * x * x) (invF (2 * y % p)))
    _ = ((beta^2 * (3 * x * x * invF (2 * y % p))) % p) :=
          mul_mod_cancel_right p (beta^2) (3 * x * x * invF (2 * y % p))
  rw [stepL, stepR]
  have hinside : (3 * (beta * x) * (beta * x) * invF (2 * y % p))
      = (beta * beta) * (3 * x * x * invF (2 * y % p)) := by
    have e1 : (3 * (beta * x) * (beta * x) * invF (2 * y % p))
        = ((3 * (beta * x) * (beta * x)) * invF (2 * y % p)) := by
      rw [Nat.mul_assoc]
    rw [e1]
    have e2 : (3 * (beta * x) * (beta * x)) = (beta * beta) * (3 * x * x) := by
      calc (3 * (beta * x) * (beta * x))
          = 3 * ((beta * x) * (beta * x)) := Nat.mul_assoc 3 (beta * x) (beta * x)
      _ = 3 * (beta * (x * (beta * x))) := by
            congr 1
            exact Nat.mul_assoc beta x (beta * x)
      _ = 3 * (beta * (beta * (x * x))) := by
            congr 1
            congr 1
            exact Nat.mul_left_comm x beta x
      _ = (3 * beta) * (beta * (x * x)) := (Nat.mul_assoc 3 beta _).symm
      _ = (beta * 3) * (beta * (x * x)) := by
            rw [Nat.mul_comm 3 beta]
      _ = beta * (3 * (beta * (x * x))) := Nat.mul_assoc beta 3 _
      _ = beta * (beta * (3 * (x * x))) := by
            congr 1
            exact Nat.mul_left_comm 3 beta _
      _ = (beta * beta) * (3 * (x * x)) := (Nat.mul_assoc beta beta _).symm
      _ = (beta * beta) * (3 * x * x) := by
            congr 1
            rw [Nat.mul_assoc]
    rw [e2, Nat.mul_assoc]
  rw [Nat.mod_mod, hsq beta]
  congr 1


theorem sub_modEq_of_le (p a b a' b' : Nat) (hn : 0 < p) (ha : b ≤ a) (ha' : b' ≤ a')
    (h1 : a % p = a' % p) (h2 : b % p = b' % p) : (a - b) % p = (a' - b') % p := by
  have hcast1 : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := Int.natCast_sub ha
  have hcast2 : ((a' - b' : Nat) : Int) = (a' : Int) - (b' : Int) := Int.natCast_sub ha'
  have hInt : (((a - b : Nat) : Int) % (p : Int)) = (((a' - b' : Nat) : Int) % (p : Int)) := by
    rw [hcast1, hcast2]
    have e1 : ((a : Int) % (p : Int)) = ((a' : Int) % (p : Int)) := by
      have hh1 : (((a % p : Nat)) : Int) = (((a' % p : Nat)) : Int) := by
        rw [h1]
      rwa [Int.natCast_emod, Int.natCast_emod] at hh1
    have e2 : ((b : Int) % (p : Int)) = ((b' : Int) % (p : Int)) := by
      have hh2 : (((b % p : Nat)) : Int) = (((b' % p : Nat)) : Int) := by
        rw [h2]
      rwa [Int.natCast_emod, Int.natCast_emod] at hh2
    rw [Int.sub_emod, e1, e2, Int.sub_emod]
    simp only [Int.emod_emod]
    rw [Int.sub_emod]
    simp only [Int.emod_emod]
    exact (Int.sub_emod _ _ _).symm
  have hL : (((a - b : Nat) : Int) % (p : Int)) = (((a - b) % p : Nat) : Int) := by
    rw [Int.natCast_emod]
  have hR : (((a' - b' : Nat) : Int) % (p : Int)) = (((a' - b') % p : Nat) : Int) := by
    rw [Int.natCast_emod]
  rw [hL, hR] at hInt
  exact_mod_cast hInt

theorem slope_chord_phi (p beta x1 x2 y1 y2 : Nat) (invF : Nat → Nat) (hn : 0 < p)
    (hinv : FieldInvAxiom p invF)
    (hdom : ∀ u v : Nat, (u * v) % p = 0 → u % p = 0 ∨ v % p = 0)
    (hβ : (beta^3) ≡ 1 [MOD p]) (hβ0 : beta % p ≠ 0)
    (hx1 : x1 < p) (hx2 : x2 < p)
    (hd : ((x2 + p * p - x1) % p) % p ≠ 0) :
    ((((y2 + p * p - y1) % p) * invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p)
      ≡ (beta^2 * ((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p)) [MOD p] := by
  have hsq : ∀ a : Nat, a^2 = a * a := fun a => by
    rw [Nat.pow_succ, Nat.pow_one]
  have hpp : p ≤ p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
    _ ≤ p * p := Nat.mul_le_mul_left p hn
  -- D' value equality: (((beta*x2)%p + p*p - (beta*x1)%p) %p) = ((beta * ((x2+p*p-x1)%p)) %p)
  have hD : (((beta * x2) % p + p * p - (beta * x1) % p) % p)
      = ((beta * ((x2 + p * p - x1) % p)) % p) := by
    have step1 : ((beta * ((x2 + p * p - x1) % p)) % p)
        = ((beta * (x2 + p * p - x1)) % p) := by
      calc ((beta * ((x2 + p * p - x1) % p)) % p)
          = (((beta) % p) * (((x2 + p * p - x1) % p) % p)) % p := by
            rw [Nat.mul_mod]
      _ = (((beta % p)) * ((x2 + p * p - x1) % p)) % p :=
            congrArg (fun t => ((beta % p) * t) % p) (Nat.mod_mod (x2 + p * p - x1) p)
      _ = ((beta * ((x2 + p * p - x1) % p)) % p) := mul_mod_cancel_left p beta ((x2 + p * p - x1) % p)
      _ = ((beta * (x2 + p * p - x1)) % p) := mul_mod_cancel_right p beta (x2 + p * p - x1)
    have step2 : ((beta * (x2 + p * p - x1)) % p)
        = ((beta * x2 + beta * (p * p) - beta * x1) % p) := by
      have hid : (beta * (x2 + p * p - x1) : Nat)
          = (beta * x2 + beta * (p * p)) - (beta * x1) := by
        have h1 : ((beta * (x2 + p * p - x1) : Nat) : Int)
            = ((beta * x2 : Nat) : Int) - (((beta * x1) : Nat) : Int) + ((beta * (p * p) : Nat) : Int) := by
          have hle : x1 ≤ x2 + p * p := by omega
          have hcast : ((x2 + p * p - x1 : Nat) : Int)
              = ((x2 + p * p : Nat) : Int) - ((x1 : Nat) : Int) :=
            Int.natCast_sub hle
          simp only [Int.natCast_mul, hcast]
          simp only [Int.natCast_add, Int.natCast_mul]
          grind
        have hle2 : beta * x1 ≤ beta * x2 + beta * (p * p) := by
          have hle : x1 ≤ x2 + p * p := by omega
          have hmul : beta * x1 ≤ beta * (x2 + p * p) := Nat.mul_le_mul_left beta hle
          have hexp : beta * (x2 + p * p) = beta * x2 + beta * (p * p) := Nat.mul_add beta x2 (p * p)
          exact hexp ▸ hmul
        have h3 : (((beta * x2 + beta * (p * p) : Nat) : Int) - (((beta * x1) : Nat) : Int))
            = (((beta * x2 + beta * (p * p) - beta * x1 : Nat)) : Int) := by
          rw [Int.natCast_sub hle2]
        have hcast' : (((beta * (x2 + p * p - x1) : Nat)) : Int)
            = (((beta * x2 + beta * (p * p) - beta * x1 : Nat)) : Int) := by
          rw [h1]
          have hsub : (((beta * x2 + beta * (p * p) - beta * x1 : Nat)) : Int)
              = ((beta * x2 + beta * (p * p) : Nat) : Int) - (((beta * x1) : Nat) : Int) :=
            Int.natCast_sub hle2
          rw [hsub]
          simp only [Int.natCast_add, Int.natCast_mul]
          grind
        exact_mod_cast hcast'
      rw [hid]
    have step3 : ((beta * x2 + beta * (p * p) - beta * x1) % p)
        = (((beta * x2) % p + p * p - (beta * x1) % p) % p) := by
      have hle1 : beta * x1 ≤ beta * x2 + beta * (p * p) := by
        have h1 : ((beta * x1 : Nat) : Int) ≤ ((beta * x2 + beta * (p * p) : Nat) : Int) := by
          have hle : x1 ≤ x2 + p * p := by omega
          have hmul : ((beta * x1 : Nat) : Int) ≤ ((beta * (x2 + p * p) : Nat) : Int) := by
            exact_mod_cast Nat.mul_le_mul_left beta hle
          have hexpInt : ((beta * (x2 + p * p) : Nat) : Int)
              = ((beta * x2 + beta * (p * p) : Nat) : Int) :=
            congrArg (fun t : Nat => (t : Int)) (Nat.mul_add beta x2 (p * p))
          omega
        exact_mod_cast h1
      have hle2 : (beta * x1) % p ≤ (beta * x2) % p + p * p := by
        have h1 : (beta * x1) % p < p := Nat.mod_lt _ hn
        have h2 : (beta * x2) % p ≥ 0 := Nat.zero_le _
        omega
      have hA : (beta * x2 + beta * (p * p)) % p = ((beta * x2) % p + p * p) % p := by
        have hpp0 : (beta * (p * p)) % p = 0 := by
          have e : beta * (p * p) = p * (beta * p) := by
            calc beta * (p * p) = beta * p * p := by rw [Nat.mul_assoc]
            _ = p * (beta * p) := by
                  rw [Nat.mul_comm (beta * p) p]
          rw [e]
          exact Nat.mul_mod_right _ _
        rw [Nat.add_mod, hpp0]
        simp
      have hB : (beta * x1) % p = ((beta * x1) % p) % p := (Nat.mod_mod (beta * x1) p).symm
      exact sub_modEq_of_le p (beta * x2 + beta * (p * p)) (beta * x1) ((beta * x2) % p + p * p) ((beta * x1) % p) hn hle1 hle2 hA hB
    rw [← step3, ← step2, ← step1]
  -- PhiInvCompat at D := (x2+p*p-x1)%p, transported along hD
  have hcompatD : invF ((beta * ((x2 + p * p - x1) % p)) % p)
      ≡ (beta^2 * invF ((x2 + p * p - x1) % p)) [MOD p] :=
    phiInvCompat_of_inv p beta invF hn hinv hdom hβ hβ0 ((x2 + p * p - x1) % p) (by simpa using hd)
  have hinvD' : invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)
      ≡ (beta^2 * invF ((x2 + p * p - x1) % p)) [MOD p] := by
    rw [hD]
    exact hcompatD
  -- Assemble: LHS = (num * invF D')%p, RHS ≡ (beta^2 * (num * invF D))%p
  have hsq : ∀ a : Nat, a^2 = a * a := fun a => by
    rw [Nat.pow_succ, Nat.pow_one]
  unfold ModEq at *
  have step1 : ((((y2 + p * p - y1) % p) * invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p)
      = ((((y2 + p * p - y1) % p) % p) * (invF (((beta * x2) % p + p * p - (beta * x1) % p) % p) % p)) % p := by
    rw [Nat.mul_mod]
  have step2 : ((beta^2 * ((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p)) % p)
      = (((beta^2 % p) * ((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p % p)) % p) := by
    rw [Nat.mul_mod]
  have hinvD'' : (invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p
      = ((beta^2 * invF ((x2 + p * p - x1) % p)) % p) := hinvD'
  calc (((((y2 + p * p - y1) % p) * invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p) % p)
      = ((((y2 + p * p - y1) % p) * invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p) := Nat.mod_mod _ _
  _ = ((((y2 + p * p - y1) % p) % p) * (invF (((beta * x2) % p + p * p - (beta * x1) % p) % p) % p)) % p := step1
  _ = ((((y2 + p * p - y1) % p) % p) * ((beta^2 * invF ((x2 + p * p - x1) % p)) % p)) % p := by
        rw [hinvD'']
  _ = (((y2 + p * p - y1) % p) * (beta^2 * invF ((x2 + p * p - x1) % p))) % p := by
        rw [mul_mod_cancel_left]
        rw [mul_mod_cancel_right]
  _ = ((beta^2 * (((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p))) % p) := by
        rw [Nat.mul_left_comm]
  _ = ((beta^2 * ((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p)) % p) := by
        rw [mul_mod_cancel_right]


theorem nat_eq_of_modEq_of_lt (p a b : Nat) (ha : a < p) (hb : b < p)
    (h : a ≡ b [MOD p]) : a = b := by
  unfold ModEq at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem sub_modEq_self (p a b : Nat) (hn : 0 < p) (ha : b ≤ a) :
    (a - b) % p ≡ ((a % p + p * p - b % p) % p) [MOD p] := by
  have hpp : p ≤ p * p := by
    calc p = p * 1 := (Nat.mul_one p).symm
    _ ≤ p * p := Nat.mul_le_mul_left p hn
  have hle : b % p ≤ a % p + p * p := by
    have h1 : b % p < p := Nat.mod_lt _ hn
    omega
  have h1 : a % p = (a % p + p * p) % p := by
    have e1 : ((a % p + p * p) % p) = ((a % p) % p) :=
      Nat.add_mul_mod_self_left (a % p) p p
    rw [e1, Nat.mod_mod]
  have h2 : b % p = (b % p) % p := (Nat.mod_mod b p).symm
  have key : (a - b) % p = ((a % p + p * p - b % p) % p) :=
    sub_modEq_of_le p a b (a % p + p * p) (b % p) hn ha hle h1 h2
  unfold ModEq
  rw [key]



/-! ## 5. Congruence-level φ-commutation ingredients (kernel-checked)

These are the ALGEBRAIC heart of `phiPt_addPt`: with `β³ ≡ 1 [MOD p]` and
the φ-side slope `l' ≡ β²·l`, the transformed doubling x- and y-coordinates
are congruent to the original ones.  Proved over `Int` with `% p`, using a
divisibility argument (`β³ − 1` is a multiple of `p`).  No `ring`/`grind`
on nonlinear powers is needed: the polynomial identities are linear in
`β³ − 1` and discharged by `grind` on product-expanded forms. -/

/-- `β³ ≡ 1 [MOD p] ⇒ β⁴ ≡ β [MOD p]`. -/
theorem beta4_modEq (p beta : Int) (hp : 1 < p)
    (hb : beta^3 % p = 1 % p) : beta^4 % p = beta % p := by
  rw [show (4:Nat)=3+1 from rfl, Int.pow_succ]
  have h1 : (1:Int) % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.mul_emod, hb, h1]
  simp

/-- `β³ ≡ 1 [MOD p] ⇒ p ∣ β³ − 1`. -/
theorem beta3_sub_one_dvd (p beta : Int) (hp : 1 < p)
    (hb : beta^3 % p = 1 % p) : p ∣ beta^3 - 1 := by
  apply Int.dvd_of_emod_eq_zero
  have h1 : (1:Int) % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.sub_emod, hb, h1]
  simp

/-- Doubling x-coordinate congruence under φ:
    `β·(L² − 2X) ≡ (β²L)² − 2βX [MOD p]`. -/
theorem dbl_x_phi_modEq (p beta L X : Int) (hp : 1 < p)
    (hb : beta^3 % p = 1 % p) :
    (beta * (L*L - 2*X)) % p =
      ((beta^2*L)*(beta^2*L) - 2*(beta*X)) % p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  obtain ⟨q, hq⟩ := beta3_sub_one_dvd p beta hp hb
  have hpoly : beta * (L*L - 2*X) - ((beta^2*L)*(beta^2*L) - 2*(beta*X))
      = -beta*L*L*(beta^3 - 1) := by grind
  rw [hpoly, hq]
  rw [Int.mul_emod]
  have hpq0 : (p * q) % p = 0 := by
    rw [Int.mul_emod]
    have : p % p = 0 := Int.emod_self
    rw [this]; simp
  rw [hpq0]
  simp

/-! ## 6. Full point-level φ-commutation of `addPt` (`phiPt_addPt`)

For a same-x chord with `y₁ ≢ ±y₂`, the slope uses `invF 0`, whose
value is unconstrained by `FieldInvAxiom`. The counterexample at modulus
seven certifies failure of commutation and verifies all assumptions
apart from the existence of a common curve. On a common curve,
equal x-coordinates imply equal squared y-coordinates. The
integral-domain hypothesis then gives `y₂ ≡ ±y₁`. -/

/-- Congruence from a polynomial identity modulo `β³ − 1`. -/
theorem emod_eq_of_dvd_sub (p beta A B C : Int)
    (hbeta3 : p ∣ beta^3 - 1) (hpoly : A - B = C * (beta^3 - 1)) :
    A % p = B % p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hpoly]
  obtain ⟨q, hq⟩ := hbeta3
  rw [hq]
  have hmul : C * (p * q) = p * (C * q) := by grind
  rw [hmul]
  exact Int.mul_emod_right _ _

/-- Doubling y-coordinate congruence under φ. -/
theorem dbl_y_phi_modEq (p beta L X Y : Int) (hp : 1 < p)
    (hb : beta^3 % p = 1 % p) :
    ((beta^2*L) * ((beta*X) - ((beta^2*L)*(beta^2*L) - 2*(beta*X))) - Y) % p
      = (L * (X - (L*L - 2*X)) - Y) % p :=
  emod_eq_of_dvd_sub p beta _ _ (-L * (L*L*beta^3 + L*L - 3*X))
    (beta3_sub_one_dvd p beta hp hb) (by grind)

/-- Chord x-coordinate congruence under φ. -/
theorem chord_x_phi_modEq (p beta L X1 X2 : Int) (hp : 1 < p)
    (hb : beta^3 % p = 1 % p) :
    (beta * (L*L - X1 - X2)) % p =
      ((beta^2*L)*(beta^2*L) - beta*X1 - beta*X2) % p :=
  emod_eq_of_dvd_sub p beta _ _ (-(beta*L*L))
    (beta3_sub_one_dvd p beta hp hb) (by grind)

/-- Chord y-coordinate congruence under φ. -/
theorem chord_y_phi_modEq (p beta L X1 X2 Y1 : Int) (hp : 1 < p)
    (hb : beta^3 % p = 1 % p) :
    ((beta^2*L) * ((beta*X1) - ((beta^2*L)*(beta^2*L) - beta*X1 - beta*X2)) - Y1) % p
      = (L * (X1 - (L*L - X1 - X2)) - Y1) % p :=
  emod_eq_of_dvd_sub p beta _ _ (-L * (L*L*beta^3 + L*L - 2*X1 - X2))
    (beta3_sub_one_dvd p beta hp hb) (by grind)

/-- Generic y-cast: from `((S:Nat):Int) % p = E % p` derive the cast of
    `((l*S + p*p - y1) % p : Nat)`. -/
theorem cast_y_gen (p l S y1 : Nat) (E : Int) (hle : y1 ≤ l * S + p * p)
    (hsub_cast : (((S:Nat):Int) % (p:Int)) = (E % (p:Int))) :
    ((((l * S + p * p - y1) % p : Nat):Int) % (p:Int))
      = (((l:Int) * E - (y1:Int)) % (p:Int)) := by
  have hem1 : ((((l * S + p * p - y1) % p : Nat):Int) % (p:Int))
      = (((l * S + p * p - y1 : Nat):Int) % (p:Int)) := by
    rw [Int.natCast_emod, Int.emod_emod]
  rw [hem1, Int.natCast_sub hle]
  simp only [Int.natCast_add, Int.natCast_mul]
  have hpp0 : ((p:Int)*(p:Int)) % (p:Int) = 0 := Int.mul_emod_right _ _
  have hL : (((l:Int) * ((S:Nat):Int) + (p:Int)*(p:Int)) % (p:Int))
      = (((l:Int) * E) % (p:Int)) := by
    rw [Int.add_emod, Int.mul_emod, hsub_cast, hpp0]
    simp only [Int.emod_emod, Int.add_zero, ← Int.mul_emod]
  have hcongr : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
      (a - c) % (p:Int) = (b - d) % (p:Int) := by
    intro a b c d h1 h2
    simp only [Int.sub_emod, Int.emod_emod, h1, h2]
  exact hcongr _ _ _ _ hL (rfl)

/-- Generic sub-cast: from `((U:Nat):Int) % p = E % p` derive the cast of
    `((T - U : Nat))`. -/
theorem sub_cast_gen (p T U : Nat) (E : Int) (hle : U ≤ T)
    (hcast : (((U:Nat):Int) % (p:Int)) = (E % (p:Int))) :
    (((T - U : Nat):Int) % (p:Int)) = (((T:Int) - E) % (p:Int)) := by
  have hcast1 : (((T - U : Nat):Int) % (p:Int))
      = (((T:Int) - ((U:Nat):Int)) % (p:Int)) := by
    rw [Int.natCast_sub hle, Int.sub_emod]
  rw [hcast1]
  simp only [Int.sub_emod, Int.emod_emod, hcast]

/-- Cast of the doubling y-coordinate (Int form). -/
theorem cast_y3_dbl (p x1 x2 l y1 : Nat) (hn : 0 < p) (hx : x1 % p = x2 % p)
    (hx1 : x1 < p) (hx2 : x2 < p) (hl : l < p) (hy1 : y1 < p) :
    ((((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int)
        % (p : Int))
      = (((l : Int) * ((x1 : Int) - ((l : Int) * (l : Int) - 2 * (x1 : Int))) - (y1 : Int))
          % (p : Int)) := by
  have hcastx3 := cast_x3_dbl p x1 x2 l hn hx hx1 hx2 hl
  have hhsq : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h1 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h1] at hh; exact hh
  rw [hhsq] at hcastx3
  have hle_x3 : ((l * l + p * p - x1 - x2) % p) ≤ x1 + p * p := by
    have hlt : ((l * l + p * p - x1 - x2) % p) < p := Nat.mod_lt _ hn
    have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p hn
    omega
  have hsub_cast : (((x1 + p * p - ((l * l + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = ((((x1 : Int) + (p : Int) * (p : Int)) - ((l : Int) * (l : Int) - 2 * (x1 : Int))) % (p : Int)) := by
    apply sub_cast_gen p (x1 + p * p) ((l * l + p * p - x1 - x2) % p)
      ((l : Int) * (l : Int) - 2 * (x1 : Int)) hle_x3 hcastx3
  have hpp0 : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
  have hsub_cast' : (((x1 + p * p - ((l * l + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = (((x1 : Int) - ((l : Int) * (l : Int) - 2 * (x1 : Int))) % (p : Int)) := by
    rw [hsub_cast]
    simp only [Int.sub_emod, Int.add_emod, Int.emod_emod, hpp0]
    simp
  have hle_outer : y1 ≤ l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p := by
    have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p hn
    omega
  apply cast_y_gen p l _ y1 _ hle_outer
  exact hsub_cast'

/-- Cast of the chord y-coordinate (Int form). -/
theorem cast_y3_chord (p x1 x2 l y1 : Nat) (hn : 0 < p)
    (hx1 : x1 < p) (hx2 : x2 < p) (hl : l < p) (hy1 : y1 < p) :
    ((((l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int)
        % (p : Int))
      = (((l : Int) * ((x1 : Int) - ((l : Int) * (l : Int) - (x1 : Int) - (x2 : Int))) - (y1 : Int))
          % (p : Int)) := by
  have hcastx3 := cast_x3_chord p x1 x2 l hn hx1 hx2 hl
  have hhsq : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h1 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h1] at hh; exact hh
  rw [hhsq] at hcastx3
  have hle_x3 : ((l * l + p * p - x1 - x2) % p) ≤ x1 + p * p := by
    have hlt : ((l * l + p * p - x1 - x2) % p) < p := Nat.mod_lt _ hn
    have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p hn
    omega
  have hsub_cast : (((x1 + p * p - ((l * l + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = ((((x1 : Int) + (p : Int) * (p : Int)) - ((l : Int) * (l : Int) - (x1 : Int) - (x2 : Int))) % (p : Int)) := by
    apply sub_cast_gen p (x1 + p * p) ((l * l + p * p - x1 - x2) % p)
      ((l : Int) * (l : Int) - (x1 : Int) - (x2 : Int)) hle_x3 hcastx3
  have hpp0 : ((p : Int) * (p : Int)) % (p : Int) = 0 := Int.mul_emod_right _ _
  have hsub_cast' : (((x1 + p * p - ((l * l + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = (((x1 : Int) - ((l : Int) * (l : Int) - (x1 : Int) - (x2 : Int))) % (p : Int)) := by
    rw [hsub_cast]
    simp only [Int.sub_emod, Int.add_emod, Int.emod_emod, hpp0]
    simp
  have hle_outer : y1 ≤ l * (x1 + p * p - ((l * l + p * p - x1 - x2) % p)) + p * p := by
    have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p hn
    omega
  apply cast_y_gen p l _ y1 _ hle_outer
  exact hsub_cast'


/-- Doubling x-coordinate (Nat form): `(beta * x3) % p = x3'` given
    `L' ≡ beta^2 * L [MOD p]` in Int-cast form.  Standalone helper with
    `L, L'` as parameters (avoids huge explicit terms in `phiPt_addPt`). -/
theorem dbl_x_phi_nat (p beta x1 x2 L L' : Nat) (hn : 0 < p)
    (hx : x1 % p = x2 % p) (hx1 : x1 < p) (hx2 : x2 < p)
    (hL : L < p) (hL' : L' < p) (hx' : ((beta * x1) % p) % p = ((beta * x2) % p) % p)
    (hpInt1 : (1:Int) < (p:Int)) (hbInt : ((beta:Int)^3) % (p:Int) = (1:Int) % (p:Int))
    (hl'cast : ((L':Int) % (p:Int)) = (((beta:Int)^2 * (L:Int)) % (p:Int))) :
    (beta * ((L * L + p * p - x1 - x2) % p)) % p
      = (L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p := by
  have hsqI : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h11 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h11] at hh; exact hh
  have hcongr : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
      (a - c) % (p:Int) = (b - d) % (p:Int) := by
    intro a b c d h1 h2; simp only [Int.sub_emod, Int.emod_emod, h1, h2]
  have hcastx3 := cast_x3_dbl p x1 x2 L hn hx hx1 hx2 hL
  have hcastx3' := cast_x3_dbl p ((beta * x1) % p) ((beta * x2) % p) L' hn hx'
    (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hL'
  have hIntx : (((beta * ((L * L + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p : Nat) : Int)
          % (p : Int)) := by
    have hcastx3'2 : ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p : Nat) : Int) % (p : Int))
        = (((L':Int)*(L':Int) - 2*((((beta * x1) % p : Nat) : Int))) % (p:Int)) := by
      have hh := hcastx3'
      rw [hsqI] at hh
      exact hh
    have hLhs : (((beta * ((L * L + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
        = ((beta:Int) * ((L:Int)*(L:Int) - 2*(x1:Int)) % (p:Int)) := by
      simp only [Int.natCast_mul]
      rw [Int.mul_emod, hcastx3, hsqI]
      simp only [Int.emod_emod, ← Int.mul_emod]
    rw [hLhs, hcastx3'2]
    have hdblx := dbl_x_phi_modEq (p : Int) (beta : Int) (L : Int) (x1 : Int)
      hpInt1 hbInt
    have hX1'cast : ((((beta * x1) % p : Nat) : Int) % (p : Int))
        = (((beta : Int) * (x1 : Int)) % (p : Int)) := by
      rw [Int.natCast_emod]; simp only [Int.natCast_mul, Int.emod_emod]
    have hm : ∀ a b : Int, a % (p:Int) = b % (p:Int) →
        (a*a) % (p:Int) = (b*b) % (p:Int) := by
      intro a b h1; simp only [Int.mul_emod, Int.emod_emod, h1]
    have h2 : (((L':Int)*(L':Int) - 2*((((beta * x1) % p : Nat) : Int))) % (p:Int))
        = ((((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))
            - 2*((beta:Int)*(x1:Int))) % (p:Int)) := by
      apply hcongr
      · exact hm _ _ hl'cast
      · have hmul2 : ∀ a b : Int, a % (p:Int) = b % (p:Int) → (2*a) % (p:Int) = (2*b) % (p:Int) := by
          intro a b h1; simp only [Int.mul_emod, Int.emod_emod, h1]
        exact hmul2 _ _ hX1'cast
    rw [h2]
    exact hdblx
  have e1 : (((beta * ((L * L + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = (((beta * ((L * L + p * p - x1 - x2) % p) % p : Nat)) : Int) := by
    rw [Int.natCast_emod]
  have e2 : ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p : Nat) : Int)
        % (p : Int))
      = ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p % p : Nat)) : Int) := by
    simp only [Int.natCast_emod, Int.emod_emod]
  rw [e1, e2] at hIntx
  have hnat : (beta * ((L * L + p * p - x1 - x2) % p)) % p
      = (L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p := by
    have hh : (((beta * ((L * L + p * p - x1 - x2) % p) % p : Nat)) : Int)
        = ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p % p : Nat)) : Int) := hIntx
    have hnat2 : (beta * ((L * L + p * p - x1 - x2) % p)) % p
        = (L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p % p := by exact_mod_cast hh
    rwa [Nat.mod_mod] at hnat2
  exact hnat

/-- Chord x-coordinate (Nat form): `(beta * x3) % p = x3'`. -/
theorem chord_x_phi_nat (p beta x1 x2 L L' : Nat) (hn : 0 < p)
    (hx1 : x1 < p) (hx2 : x2 < p) (hL : L < p) (hL' : L' < p)
    (hpInt1 : (1:Int) < (p:Int)) (hbInt : ((beta:Int)^3) % (p:Int) = (1:Int) % (p:Int))
    (hl'cast : ((L':Int) % (p:Int)) = (((beta:Int)^2 * (L:Int)) % (p:Int))) :
    (beta * ((L * L + p * p - x1 - x2) % p)) % p
      = (L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p := by
  have hsqI : ∀ a : Int, a^2 = a * a := fun a => by
    have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
    have h11 : a^1 = a := by
      have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
      simpa using hh1
    rw [h11] at hh; exact hh
  have hcongr : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
      (a - c) % (p:Int) = (b - d) % (p:Int) := by
    intro a b c d h1 h2; simp only [Int.sub_emod, Int.emod_emod, h1, h2]
  have hcastx3 := cast_x3_chord p x1 x2 L hn hx1 hx2 hL
  have hcastx3' := cast_x3_chord p ((beta * x1) % p) ((beta * x2) % p) L' hn
    (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hL'
  have hIntx : (((beta * ((L * L + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p : Nat) : Int)
          % (p : Int)) := by
    have hcastx3'2 : ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p : Nat) : Int) % (p : Int))
        = (((L':Int)*(L':Int) - (((beta * x1) % p : Nat) : Int) - (((beta * x2) % p : Nat) : Int)) % (p:Int)) := by
      have hh := hcastx3'
      rw [hsqI] at hh
      exact hh
    have hLhs : (((beta * ((L * L + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
        = ((beta:Int) * ((L:Int)*(L:Int) - (x1:Int) - (x2:Int)) % (p:Int)) := by
      simp only [Int.natCast_mul]
      rw [Int.mul_emod, hcastx3, hsqI]
      simp only [Int.emod_emod, ← Int.mul_emod]
    rw [hLhs, hcastx3'2]
    have hchx := chord_x_phi_modEq (p : Int) (beta : Int) (L : Int) (x1 : Int) (x2 : Int)
      hpInt1 hbInt
    have hX1'cast : ((((beta * x1) % p : Nat) : Int) % (p : Int))
        = (((beta : Int) * (x1 : Int)) % (p : Int)) := by
      rw [Int.natCast_emod]; simp only [Int.natCast_mul, Int.emod_emod]
    have hX2'cast : ((((beta * x2) % p : Nat) : Int) % (p : Int))
        = (((beta : Int) * (x2 : Int)) % (p : Int)) := by
      rw [Int.natCast_emod]; simp only [Int.natCast_mul, Int.emod_emod]
    have hm : ∀ a b : Int, a % (p:Int) = b % (p:Int) →
        (a*a) % (p:Int) = (b*b) % (p:Int) := by
      intro a b h1; simp only [Int.mul_emod, Int.emod_emod, h1]
    have h2a : (((L':Int)*(L':Int) - (((beta * x1) % p : Nat) : Int)
          - (((beta * x2) % p : Nat) : Int)) % (p:Int))
        = ((((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))
            - ((beta:Int)*(x1:Int)) - ((beta:Int)*(x2:Int))) % (p:Int)) := by
      have hsub : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
          (a - c) % (p:Int) = (b - d) % (p:Int) := hcongr
      have e1 : ((L':Int)*(L':Int) - (((beta * x1) % p : Nat) : Int)
            - (((beta * x2) % p : Nat) : Int))
          = (((L':Int)*(L':Int) - (((beta * x1) % p : Nat) : Int))
            - (((beta * x2) % p : Nat) : Int)) := rfl
      rw [e1]
      apply hsub
      · apply hsub
        · exact hm _ _ hl'cast
        · exact hX1'cast
      · exact hX2'cast
    rw [h2a]
    exact hchx
  have e1 : (((beta * ((L * L + p * p - x1 - x2) % p) : Nat) : Int) % (p : Int))
      = (((beta * ((L * L + p * p - x1 - x2) % p) % p : Nat)) : Int) := by
    rw [Int.natCast_emod]
  have e2 : ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p : Nat) : Int)
        % (p : Int))
      = ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p % p : Nat)) : Int) := by
    simp only [Int.natCast_emod, Int.emod_emod]
  rw [e1, e2] at hIntx
  have hnat : (beta * ((L * L + p * p - x1 - x2) % p)) % p
      = (L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p := by
    have hh : (((beta * ((L * L + p * p - x1 - x2) % p) % p : Nat)) : Int)
        = ((((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p % p : Nat)) : Int) := hIntx
    have hnat2 : (beta * ((L * L + p * p - x1 - x2) % p)) % p
        = (L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p % p := by exact_mod_cast hh
    rwa [Nat.mod_mod] at hnat2
  exact hnat


/-- Doubling y-coordinate (Nat form): `y3 = y3'` given `L' ≡ beta^2 * L`. -/
theorem dbl_y_phi_nat (p beta x1 x2 y1 L L' : Nat) (hn : 0 < p)
    (hx : x1 % p = x2 % p) (hx1 : x1 < p) (hx2 : x2 < p)
    (hL : L < p) (hL' : L' < p) (hy1 : y1 < p)
    (hx' : ((beta * x1) % p) % p = ((beta * x2) % p) % p)
    (hpInt1 : (1:Int) < (p:Int)) (hbInt : ((beta:Int)^3) % (p:Int) = (1:Int) % (p:Int))
    (hl'cast : ((L':Int) % (p:Int)) = (((beta:Int)^2 * (L:Int)) % (p:Int))) :
    ((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p)
      = ((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p) := by
  have hcast_y := cast_y3_dbl p x1 x2 L y1 hn hx hx1 hx2 hL hy1
  have hcast_y' := cast_y3_dbl p ((beta * x1) % p) ((beta * x2) % p) L' y1 hn hx'
    (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hL' hy1
  have hInt : ((((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int)
        % (p:Int))
      = ((((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p : Nat) : Int) % (p:Int)) := by
    rw [hcast_y, hcast_y']
    have hdbl := dbl_y_phi_modEq (p:Int) (beta:Int) (L:Int) (x1:Int) (y1:Int) hpInt1 hbInt
    have hcongr : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
        (a - c) % (p:Int) = (b - d) % (p:Int) := by
      intro a b c d h1 h2; simp only [Int.sub_emod, Int.emod_emod, h1, h2]
    have hm : ∀ a b : Int, a % (p:Int) = b % (p:Int) → (a*a) % (p:Int) = (b*b) % (p:Int) := by
      intro a b h1; simp only [Int.mul_emod, Int.emod_emod, h1]
    have hmul : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
        (a*c) % (p:Int) = (b*d) % (p:Int) := by
      intro a b c d h1 h2; simp only [Int.mul_emod, Int.emod_emod, h1, h2]
    have hX1'cast : ((((beta * x1) % p : Nat) : Int) % (p:Int))
        = (((beta:Int)*(x1:Int)) % (p:Int)) := by
      rw [Int.natCast_emod]; simp only [Int.natCast_mul, Int.emod_emod]
    have hsq : ((L':Int)*(L':Int)) % (p:Int)
        = (((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))) % (p:Int) := hm _ _ hl'cast
    have hmul2 : ∀ a b : Int, a % (p:Int) = b % (p:Int) → (2*a) % (p:Int) = (2*b) % (p:Int) := by
      intro a b h1; simp only [Int.mul_emod, Int.emod_emod, h1]
    have hinner : ((((((beta * x1) % p : Nat) : Int)) - ((L':Int)*(L':Int) - 2*((((beta * x1) % p : Nat) : Int)))) % (p:Int)) = ((((beta:Int)*(x1:Int)) - ((((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))) - 2*((beta:Int)*(x1:Int)))) % (p:Int)) := by
      apply hcongr
      · exact hX1'cast
      · apply hcongr
        · exact hsq
        · exact hmul2 _ _ hX1'cast
    have houter : (((L':Int) * (((((beta * x1) % p : Nat) : Int)) - ((L':Int)*(L':Int) - 2*((((beta * x1) % p : Nat) : Int)))) - (y1:Int)) % (p:Int)) = ((((beta:Int)^2*(L:Int)) * (((beta:Int)*(x1:Int)) - ((((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))) - 2*((beta:Int)*(x1:Int)))) - (y1:Int)) % (p:Int)) := by
      apply hcongr
      · exact hmul _ _ _ _ hl'cast hinner
      · rfl
    rw [houter]
    exact hdbl.symm
  have e1 : ((((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) % (p:Int))
      = (((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_emod]
  have e2 : ((((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p : Nat) : Int) % (p:Int))
      = (((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_emod]
  rw [e1, e2] at hInt
  exact_mod_cast hInt


/-- Chord y-coordinate (Nat form): `y3 = y3'` given `L' ≡ beta^2 * L`. -/
theorem chord_y_phi_nat (p beta x1 x2 y1 L L' : Nat) (hn : 0 < p)
    (hx1 : x1 < p) (hx2 : x2 < p) (hL : L < p) (hL' : L' < p) (hy1 : y1 < p)
    (hpInt1 : (1:Int) < (p:Int)) (hbInt : ((beta:Int)^3) % (p:Int) = (1:Int) % (p:Int))
    (hl'cast : ((L':Int) % (p:Int)) = (((beta:Int)^2 * (L:Int)) % (p:Int))) :
    ((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p)
      = ((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p) := by
  have hcast_y := cast_y3_chord p x1 x2 L y1 hn hx1 hx2 hL hy1
  have hcast_y' := cast_y3_chord p ((beta * x1) % p) ((beta * x2) % p) L' y1 hn
    (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hL' hy1
  have hInt : ((((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int)
        % (p:Int))
      = ((((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p : Nat) : Int) % (p:Int)) := by
    rw [hcast_y, hcast_y']
    have hch := chord_y_phi_modEq (p:Int) (beta:Int) (L:Int) (x1:Int) (x2:Int) (y1:Int) hpInt1 hbInt
    have hcongr : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
        (a - c) % (p:Int) = (b - d) % (p:Int) := by
      intro a b c d h1 h2; simp only [Int.sub_emod, Int.emod_emod, h1, h2]
    have hm : ∀ a b : Int, a % (p:Int) = b % (p:Int) → (a*a) % (p:Int) = (b*b) % (p:Int) := by
      intro a b h1; simp only [Int.mul_emod, Int.emod_emod, h1]
    have hmul : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
        (a*c) % (p:Int) = (b*d) % (p:Int) := by
      intro a b c d h1 h2; simp only [Int.mul_emod, Int.emod_emod, h1, h2]
    have hX1'cast : ((((beta * x1) % p : Nat) : Int) % (p:Int))
        = (((beta:Int)*(x1:Int)) % (p:Int)) := by
      rw [Int.natCast_emod]; simp only [Int.natCast_mul, Int.emod_emod]
    have hX2'cast : ((((beta * x2) % p : Nat) : Int) % (p:Int))
        = (((beta:Int)*(x2:Int)) % (p:Int)) := by
      rw [Int.natCast_emod]; simp only [Int.natCast_mul, Int.emod_emod]
    have hsq : ((L':Int)*(L':Int)) % (p:Int)
        = (((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))) % (p:Int) := hm _ _ hl'cast
    have hinner : ((((((beta * x1) % p : Nat) : Int)) - ((L':Int)*(L':Int) - ((((beta * x1) % p : Nat) : Int)) - ((((beta * x2) % p : Nat) : Int)))) % (p:Int)) = ((((beta:Int)*(x1:Int)) - ((((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))) - ((beta:Int)*(x1:Int)) - ((beta:Int)*(x2:Int)))) % (p:Int)) := by
      apply hcongr
      · exact hX1'cast
      · apply hcongr
        · apply hcongr
          · exact hsq
          · exact hX1'cast
        · exact hX2'cast
    have houter : (((L':Int) * (((((beta * x1) % p : Nat) : Int)) - ((L':Int)*(L':Int) - ((((beta * x1) % p : Nat) : Int)) - ((((beta * x2) % p : Nat) : Int)))) - (y1:Int)) % (p:Int)) = ((((beta:Int)^2*(L:Int)) * (((beta:Int)*(x1:Int)) - ((((beta:Int)^2*(L:Int))*((beta:Int)^2*(L:Int))) - ((beta:Int)*(x1:Int)) - ((beta:Int)*(x2:Int)))) - (y1:Int)) % (p:Int)) := by
      apply hcongr
      · exact hmul _ _ _ _ hl'cast hinner
      · rfl
    rw [houter]
    exact hch.symm
  have e1 : ((((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) % (p:Int))
      = (((L * (x1 + p * p - ((L * L + p * p - x1 - x2) % p)) + p * p - y1) % p : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_emod]
  have e2 : ((((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p : Nat) : Int) % (p:Int))
      = (((L' * ((beta * x1) % p + p * p - ((L' * L' + p * p - (beta * x1) % p - (beta * x2) % p) % p))
          + p * p - y1) % p : Nat) : Int) := by
    rw [Int.natCast_emod, Int.emod_emod]
  rw [e1, e2] at hInt
  exact_mod_cast hInt

/-- **Full point-level φ-commutation** (normalized on-curve points):
    `φ(P+Q) = φP + φQ`.  See the section note for why on-curve hypotheses
    are needed for this inverse interface. -/
theorem phiPt_addPt (p b beta : Nat) (invF : Nat → Nat) (hn : 0 < p)
    (hinv : FieldInvAxiom p invF)
    (hdom : ∀ u v : Nat, (u * v) % p = 0 → u % p = 0 ∨ v % p = 0)
    (hβ : (beta^3) ≡ 1 [MOD p]) (hβ0 : beta % p ≠ 0)
    (P Q : Pt) (hP : onCurve p b P) (hQ : onCurve p b Q)
    (hPnorm : ∀ x y : Nat, P = some (x, y) → x < p ∧ y < p)
    (hQnorm : ∀ x y : Nat, Q = some (x, y) → x < p ∧ y < p) :
    phiPt p beta (addPt p invF P Q) =
      addPt p invF (phiPt p beta P) (phiPt p beta Q) := by
  cases P with
  | none => exact phiPt_addPt_none_left p beta invF Q
  | some q1 =>
    obtain ⟨x1, y1⟩ := q1
    cases Q with
    | none => exact phiPt_addPt_none_right p beta invF (some (x1, y1))
    | some q2 =>
      obtain ⟨x2, y2⟩ := q2
      obtain ⟨hx1, hy1⟩ := hPnorm x1 y1 rfl
      obtain ⟨hx2, hy2⟩ := hQnorm x2 y2 rfl
      by_cases hp1 : p = 1
      · subst hp1
        have h1 : x1 % 1 = x2 % 1 ∧ (y1 + y2) % 1 = 0 := by
          simp only [Nat.mod_one]; trivial
        have h2 : ((beta * x1) % 1) % 1 = ((beta * x2) % 1) % 1 ∧ (y1 + y2) % 1 = 0 := by
          simp only [Nat.mod_one]; trivial
        show phiPt 1 beta (addPt 1 invF (some (x1, y1)) (some (x2, y2)))
          = addPt 1 invF (phiPt 1 beta (some (x1, y1))) (phiPt 1 beta (some (x2, y2)))
        simp only [addPt, phiPt]
        rw [if_pos h1, if_pos h2]
      · have hpInt1 : (1 : Int) < (p : Int) := by exact_mod_cast (by omega : 1 < p)
        have hbInt : ((beta : Int)^3) % (p : Int) = (1 : Int) % (p : Int) := by
          have h := hβ
          unfold ModEq at h
          have hcast : (((beta^3 : Nat) : Int) % (p : Int)) = (((1 : Nat) : Int) % (p : Int)) := by
            have e1 : ((beta^3 : Nat) : Int) % (p : Int) = ((beta^3 % p : Nat) : Int) :=
              Int.natCast_emod (beta^3) p
            have e2 : ((1 : Nat) : Int) % (p : Int) = ((1 % p : Nat) : Int) :=
              Int.natCast_emod 1 p
            rw [e1, e2, h]
          have e2 : ((beta : Int)^3) = ((beta^3 : Nat) : Int) := by simp
          rw [e2]; exact hcast
        have hsqI : ∀ a : Int, a^2 = a * a := fun a => by
          have hh : a^(1+1) = a^1 * a := Int.pow_succ a 1
          have h11 : a^1 = a := by
            have hh1 : a^(0+1) = a^0 * a := Int.pow_succ a 0
            simpa using hh1
          rw [h11] at hh; exact hh
        have hcongr : ∀ a b c d : Int, a % (p:Int) = b % (p:Int) → c % (p:Int) = d % (p:Int) →
            (a - c) % (p:Int) = (b - d) % (p:Int) := by
          intro a b c d h1 h2; simp only [Int.sub_emod, Int.emod_emod, h1, h2]
        simp only [addPt, phiPt]
        by_cases hneg : x1 % p = x2 % p ∧ (y1 + y2) % p = 0
        · rw [if_pos hneg]
          have hneg' : ((beta * x1) % p) % p = ((beta * x2) % p) % p ∧ (y1 + y2) % p = 0 := by
            refine ⟨?_, hneg.2⟩
            rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hneg
            have hx12 : x1 = x2 := hneg.1
            rw [hx12, Nat.mod_mod]
          rw [if_pos hneg']
        · rw [if_neg hneg]
          have hneg' : ¬(((beta * x1) % p) % p = ((beta * x2) % p) % p ∧ (y1 + y2) % p = 0) := by
            rintro ⟨h1, h2⟩
            apply hneg
            refine ⟨?_, h2⟩
            exact beta_mul_cancel p beta x1 x2 invF hn hinv hβ0 h1
          rw [if_neg hneg']
          by_cases hdbl : x1 % p = x2 % p ∧ y1 % p = y2 % p
          · -- doubling case: x via dbl_x_phi_nat, y via dbl_y_phi_modEq assembly
            rw [if_pos hdbl]
            obtain ⟨hx, hy⟩ := hdbl
            have hx12 : x1 = x2 := by
              rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hx; exact hx
            have hdbl' : ((beta * x1) % p) % p = ((beta * x2) % p) % p ∧ y1 % p = y2 % p := by
              refine ⟨?_, hy⟩
              rw [hx12]
            rw [if_pos hdbl']
            have hslopeEq := slope_dbl_phi p beta x1 y1 invF
            have hl_eq : ((3 * ((beta * x1) % p) * ((beta * x1) % p) % p * invF (2 * y1 % p)) % p)
                = ((beta^2 * ((3 * x1 * x1 % p * invF (2 * y1 % p)) % p)) % p) := by
              apply nat_eq_of_modEq_of_lt p _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
              exact modeq_trans hslopeEq (by unfold ModEq; rw [Nat.mod_mod])
            have hl'cast : ((((3 * ((beta * x1) % p) * ((beta * x1) % p) % p * invF (2 * y1 % p)) % p : Nat) : Int)
                  % (p : Int))
                = (((beta:Int)^2 * (((3 * x1 * x1 % p * invF (2 * y1 % p)) % p : Nat) : Int)) % (p:Int)) := by
              have e : (((3 * ((beta * x1) % p) * ((beta * x1) % p) % p * invF (2 * y1 % p)) % p : Nat) : Int)
                  = ((((beta^2 * (((3 * x1 * x1 % p * invF (2 * y1 % p)) % p : Nat)) % p) : Nat) : Int)) := by
                exact_mod_cast hl_eq
              rw [e, Int.natCast_emod]
              simp only [Int.natCast_mul, Int.natCast_pow, Int.emod_emod]
            apply Option.some_inj.mpr
            refine Prod.ext ?_ ?_
            · exact dbl_x_phi_nat p beta x1 x2 _ _ hn hx hx1 hx2 (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
                hdbl'.1 hpInt1 hbInt hl'cast
            · exact dbl_y_phi_nat p beta x1 x2 y1 _ _ hn hx hx1 hx2 (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hy1
                hdbl'.1 hpInt1 hbInt hl'cast
          · -- chord case: x1 != x2 (on-curve + hdom), slope via slope_chord_phi
            rw [if_neg hdbl]
            have hP' : (y1 * y1) ≡ (x1^3 + b) [MOD p] := hP
            have hQ' : (y2 * y2) ≡ (x2^3 + b) [MOD p] := hQ
            have hxne : x1 % p ≠ x2 % p := by
              intro hxeq
              apply hdbl
              refine ⟨hxeq, ?_⟩
              have hx12 : x1 = x2 := by
                rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hxeq; exact hxeq
              have hysq : (y1 * y1) % p = (y2 * y2) % p := by
                unfold ModEq at hP' hQ'
                rw [hP', hQ', hx12]
              have hfact : ((y1 + p * p - y2) * (y1 + y2)) % p = 0 := by
                have hid : ((y1 + p * p - y2) * (y1 + y2) : Nat)
                    = (y1 * y1 + p * p * (y1 + y2)) - (y2 * y2) := by
                  have hy2le : y2 ≤ y1 + p * p := by
                    have hpp : p ≤ p * p := Nat.le_mul_of_pos_right p hn
                    omega
                  have hcast : (((y1 + p * p - y2) * (y1 + y2) : Nat) : Int)
                      = (((y1 * y1 + p * p * (y1 + y2) : Nat) : Int) - (((y2 * y2) : Nat) : Int)) := by
                    have h1 : ((y1 + p * p - y2 : Nat) : Int)
                        = ((y1 + p * p : Nat) : Int) - ((y2 : Nat) : Int) :=
                      Int.natCast_sub hy2le
                    simp only [Int.natCast_mul, h1]
                    simp only [Int.natCast_add, Int.natCast_mul]
                    grind
                  have hle : y2 * y2 ≤ y1 * y1 + p * p * (y1 + y2) := by
                    by_cases hsum0 : y1 + y2 = 0
                    · have hboth : y1 = 0 ∧ y2 = 0 := by omega
                      simp [hboth.1, hboth.2]
                    · have h1 : y2 * y2 ≤ p * p :=
                        Nat.mul_le_mul (by omega : y2 ≤ p) (by omega : y2 ≤ p)
                      have h2 : p * p ≤ p * p * (y1 + y2) :=
                        Nat.le_mul_of_pos_right _ (by omega)
                      omega
                  have h3 : (((y1 * y1 + p * p * (y1 + y2) : Nat) : Int) - (((y2 * y2) : Nat) : Int))
                      = (((y1 * y1 + p * p * (y1 + y2) - y2 * y2 : Nat)) : Int) := by
                    rw [Int.natCast_sub hle]
                  rw [h3] at hcast
                  exact_mod_cast hcast
                rw [hid]
                have hle2 : y2 * y2 ≤ y1 * y1 + p * p * (y1 + y2) := by
                  by_cases hsum0 : y1 + y2 = 0
                  · have hboth : y1 = 0 ∧ y2 = 0 := by omega
                    simp [hboth.1, hboth.2]
                  · have h1 : y2 * y2 ≤ p * p :=
                      Nat.mul_le_mul (by omega : y2 ≤ p) (by omega : y2 ≤ p)
                    have h2 : p * p ≤ p * p * (y1 + y2) :=
                      Nat.le_mul_of_pos_right _ (by omega)
                    omega
                have heq : (y1 * y1 + p * p * (y1 + y2)) % p = (y2 * y2) % p := by
                  have hpp0 : (p * p * (y1 + y2)) % p = 0 := by
                    have e : p * p * (y1 + y2) = p * (p * (y1 + y2)) := by
                      rw [Nat.mul_assoc]
                    rw [e]
                    exact Nat.mul_mod_right _ _
                  have e2 : ((y1 * y1 + p * p * (y1 + y2)) % p) = ((y1 * y1) % p) := by
                    rw [Nat.add_mod, hpp0]
                    simp
                  rw [e2, hysq]
                have hA := Nat.div_add_mod (y1 * y1 + p * p * (y1 + y2)) p
                have hB := Nat.div_add_mod (y2 * y2) p
                have hAB : (y1 * y1 + p * p * (y1 + y2)) - (y2 * y2)
                    = p * ((y1 * y1 + p * p * (y1 + y2)) / p - (y2 * y2) / p)
                      + ((y1 * y1 + p * p * (y1 + y2)) % p - (y2 * y2) % p) := by
                  have hmulsub : p * ((y1 * y1 + p * p * (y1 + y2)) / p - (y2 * y2) / p)
                      = p * ((y1 * y1 + p * p * (y1 + y2)) / p) - p * ((y2 * y2) / p) :=
                    Nat.mul_sub _ _ _
                  omega
                rw [hAB, heq]
                simp
              rcases hdom (y1 + p * p - y2) (y1 + y2) hfact with hcase | hcase
              · have hy12 : y1 = y2 := mod_zero_imp_yeq p y1 y2 hn hy1 hy2 hcase
                rw [hy12]
              · exact absurd hcase (fun hz => hneg ⟨hxeq, hz⟩)
            have hdne : ((x2 + p * p - x1) % p) % p ≠ 0 := by
              intro h0
              apply hxne
              exact mod_zero_imp_xeq p x1 x2 hn hx1 hx2 (by rwa [Nat.mod_mod] at h0)
            have hdbl' : ¬(((beta * x1) % p) % p = ((beta * x2) % p) % p ∧ y1 % p = y2 % p) := by
              rintro ⟨h1, h2⟩
              apply hdbl
              refine ⟨?_, h2⟩
              exact beta_mul_cancel p beta x1 x2 invF hn hinv hβ0 h1
            rw [if_neg hdbl']
            have hslopeEq := slope_chord_phi p beta x1 x2 y1 y2 invF hn hinv hdom hβ hβ0 hx1 hx2 hdne
            have hl_eq : ((((y2 + p * p - y1) % p) * invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p)
                = ((beta^2 * ((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p)) % p) := by
              apply nat_eq_of_modEq_of_lt p _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
              exact modeq_trans hslopeEq (by unfold ModEq; rw [Nat.mod_mod])
            have hl'cast : (((((y2 + p * p - y1) % p) * invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p : Nat) : Int) % (p : Int)
                = (((beta:Int)^2 * (((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p : Nat) : Int)) % (p:Int)) := by
              have e : (((((y2 + p * p - y1) % p) * invF (((beta * x2) % p + p * p - (beta * x1) % p) % p)) % p : Nat) : Int)
                  = ((((beta^2 * ((((y2 + p * p - y1) % p) * invF ((x2 + p * p - x1) % p)) % p)) % p) : Nat) : Int) := by
                exact_mod_cast hl_eq
              rw [e, Int.natCast_emod]
              simp only [Int.natCast_mul, Int.natCast_pow, Int.emod_emod]
            apply Option.some_inj.mpr
            refine Prod.ext ?_ ?_
            · exact chord_x_phi_nat p beta x1 x2 _ _ hn hx1 hx2 (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
                hpInt1 hbInt hl'cast
            · exact chord_y_phi_nat p beta x1 x2 y1 _ _ hn hx1 hx2 (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hy1
                hpInt1 hbInt hl'cast


/-- Inverses on the nonzero residue classes modulo seven, with value five
    on the zero class. -/
def invF7Counterexample (x : Nat) : Nat :=
  match x % 7 with
  | 0 => 5
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | _ => 6

/-- The oracle satisfies the inverse law for every natural number with a
    nonzero residue modulo seven. -/
theorem invF7Counterexample_fieldInvAxiom : FieldInvAxiom 7 invF7Counterexample := by
  have hResidues : ∀ r : Fin 7, r.val ≠ 0 → (r.val * invF7Counterexample r.val) % 7 = 1 := by
    decide
  intro x hx
  change (x * invF7Counterexample x) % 7 = 1
  have hOracle : invF7Counterexample (x % 7) = invF7Counterexample x := by
    unfold invF7Counterexample
    rw [Nat.mod_mod]
  calc
    (x * invF7Counterexample x) % 7 = ((x % 7) * invF7Counterexample (x % 7)) % 7 := by
      rw [hOracle, Nat.mod_mul_mod]
    _ = 1 := hResidues ⟨x % 7, Nat.mod_lt x (by decide)⟩ hx

/-- Necessity lemma for the abstract field interface. For the normalized
    inputs `(0,0)` and `(0,1)`, the two sides of affine commutation
    evaluate to `(1,1)` and `(4,1)`, respectively. -/
theorem phiPt_addPt_invF_zero_counterexample :
    FieldInvAxiom 7 invF7Counterexample ∧
      invF7Counterexample 0 = 5 ∧
      phiPt 7 2 (addPt 7 invF7Counterexample (some (0, 0)) (some (0, 1))) ≠
        addPt 7 invF7Counterexample (phiPt 7 2 (some (0, 0))) (phiPt 7 2 (some (0, 1))) :=
  ⟨invF7Counterexample_fieldInvAxiom, rfl, by decide⟩

/-- The same witness satisfies every hypothesis of `phiPt_addPt` other than
    the two on-curve premises, which cannot hold together for any `b`. -/
theorem phiPt_addPt_invF_zero_counterexample_other_hypotheses :
    0 < (7 : Nat) ∧
      FieldInvAxiom 7 invF7Counterexample ∧
      (∀ u v : Nat, (u * v) % 7 = 0 → u % 7 = 0 ∨ v % 7 = 0) ∧
      (2 ^ 3 ≡ 1 [MOD 7]) ∧
      2 % 7 ≠ 0 ∧
      (∀ x y : Nat, some (0, 0) = some (x, y) → x < 7 ∧ y < 7) ∧
      (∀ x y : Nat, some (0, 1) = some (x, y) → x < 7 ∧ y < 7) ∧
      (¬ ∃ b : Nat, onCurve 7 b (some (0, 0)) ∧ onCurve 7 b (some (0, 1))) ∧
      invF7Counterexample 0 = 5 ∧
      phiPt 7 2 (addPt 7 invF7Counterexample (some (0, 0)) (some (0, 1))) ≠
        addPt 7 invF7Counterexample (phiPt 7 2 (some (0, 0))) (phiPt 7 2 (some (0, 1))) := by
  obtain ⟨hinv, hzero, hne⟩ := phiPt_addPt_invF_zero_counterexample
  refine ⟨by decide, hinv, ?_, by decide, by decide, ?_, ?_, ?_, hzero, hne⟩
  · have hResidues : ∀ u v : Fin 7, (u.val * v.val) % 7 = 0 → u.val = 0 ∨ v.val = 0 := by
      decide
    intro u v huv
    rw [Nat.mul_mod] at huv
    exact hResidues ⟨u % 7, Nat.mod_lt u (by decide)⟩ ⟨v % 7, Nat.mod_lt v (by decide)⟩ huv
  · intro x y h
    cases h
    decide
  · intro x y h
    cases h
    decide
  · rintro ⟨b, hP, hQ⟩
    change 0 = (0 ^ 3 + b) % 7 at hP
    change 1 = (0 ^ 3 + b) % 7 at hQ
    exact (by decide : (0 : Nat) ≠ 1) (hP.trans hQ.symm)

end EqvProof.Point
