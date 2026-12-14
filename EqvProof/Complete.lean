import Std
import EqvProof.Core
import EqvProof.W

/-!
# Branch laws and scalar update invariants

This module proves distinctness of the six representatives under explicit
hypotheses, the rotation and sign laws for the branch-dependent scalar,
and invariants for scalar updates. The desynchronization witness compares
the represented scalar after a coefficient update with the scalar after
the corresponding modeled point update.
-/

namespace EqvProof.Complete

open EqvProof.Eqv
open EqvProof.Rho

theorem mul_sub_mod (n w r : Nat) (hn : 0 < n) (hr : r ≤ n) :
    (w * (n - r)) % n = (n - (w * r) % n) % n := by
  have hsub : w * (n - r) = w * n - w * r := Nat.mul_sub w n r
  rw [hsub]
  have ht : w * r ≤ w * n := Nat.mul_le_mul_left w hr
  have hsum : (w * n - w * r) + w * r = w * n := Nat.sub_add_cancel ht
  have hw : (w * n) % n = 0 := by
    have hcomm : w * n = n * w := Nat.mul_comm w n
    rw [hcomm]; exact Nat.mul_mod_right n w
  have hmod : ((w * n - w * r) % n + (w * r) % n) % n = 0 := by
    have h := congrArg (fun t => t % n) hsum
    rw [Nat.add_mod, hw] at h
    exact h
  have hdvd : n ∣ (w * n - w * r) % n + (w * r) % n :=
    Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨q, hq⟩ := hdvd
  have hA : (w * n - w * r) % n < n := Nat.mod_lt _ hn
  have hB : (w * r) % n < n := Nat.mod_lt _ hn
  have hsumlt : (w * n - w * r) % n + (w * r) % n < n * 2 := by omega
  have hq2 : q < 2 := by
    by_cases hq' : q < 2
    · exact hq'
    · have h2le : 2 ≤ q := by omega
      have h3 : n * 2 ≤ n * q := Nat.mul_le_mul_left n h2le
      have heq : n * q = (w * n - w * r) % n + (w * r) % n := hq.symm
      omega
  have hq1 : q = 0 ∨ q = 1 := by omega
  rcases hq1 with hq1 | hq1
  · rw [hq1] at hq
    simp only [Nat.mul_zero] at hq
    have e1 : (w * n - w * r) % n = 0 := by omega
    have e2 : (w * r) % n = 0 := by omega
    rw [e1, e2]
    simp
  · rw [hq1] at hq
    have hsumAB : (w * n - w * r) % n + (w * r) % n = n := by
      have htmp : (w * n - w * r) % n + (w * r) % n = n * 1 := hq
      simpa using htmp
    have hBpos : 0 < (w * r) % n := by omega
    have hlt : n - (w * r) % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

theorem negVal_mul_lt (n w x : Nat) (hn : 0 < n) (hx : x < n) :
    negVal n ((w * x) % n) = (w * negVal n x) % n := by
  have h2 : (w * (n - x)) % n = (n - (w * x) % n) % n :=
    mul_sub_mod n w x hn (by omega)
  by_cases hx0 : x = 0
  · rw [hx0]
    simp [negVal]
  · have h1 : (n - x) % n = n - x := Nat.mod_eq_of_lt (by omega)
    have h3 : negVal n ((w * x) % n) = (n - (w * x) % n) % n := rfl
    have h4 : (w * negVal n x) % n = (w * (n - x)) % n := by
      unfold negVal
      rw [h1]
    rw [h3, h4, h2]

/-! ## W distinctness -/

theorem W_nodup (n lam : Nat)
    (h1 : (1 : Nat) % n ≠ lam % n)
    (h2 : (1 : Nat) % n ≠ (lam^2) % n)
    (h3 : (1 : Nat) % n ≠ (n - 1) % n)
    (h4 : (1 : Nat) % n ≠ (n - lam % n) % n)
    (h5 : (1 : Nat) % n ≠ (n - (lam^2) % n) % n)
    (h6 : lam % n ≠ (lam^2) % n)
    (h7 : lam % n ≠ (n - 1) % n)
    (h8 : lam % n ≠ (n - lam % n) % n)
    (h9 : lam % n ≠ (n - (lam^2) % n) % n)
    (h10 : (lam^2) % n ≠ (n - 1) % n)
    (h11 : (lam^2) % n ≠ (n - lam % n) % n)
    (h12 : (lam^2) % n ≠ (n - (lam^2) % n) % n)
    (h13 : ((n - 1) % n) ≠ (n - lam % n) % n)
    (h14 : ((n - 1) % n) ≠ (n - (lam^2) % n) % n)
    (h15 : ((n - lam % n) % n) ≠ (n - (lam^2) % n) % n) :
    (W n lam).Nodup := by
  unfold W
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩,
    ⟨h13, h14⟩, h15, ?_⟩
  simp

theorem neg_inj (n x y : Nat) (hx : x < n) (hy : y < n)
    (h : (n - x) % n = (n - y) % n) : x = y := by
  have hinv : ∀ t : Nat, t < n → (n - (n - t) % n) % n = t := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0]; simp
    · have h1 : (n - t) % n = n - t := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - (n - t) = t := by omega
      rw [h2]
      exact Nat.mod_eq_of_lt ht
  have h2 := congrArg (fun s => (n - s) % n) h
  rw [hinv x hx, hinv y hy] at h2
  exact h2

theorem neg_neg_rep (n t : Nat) (ht : t < n) : (n - (n - t) % n) % n = t := by
  by_cases hz : t = 0
  · rw [hz]; simp
  · have hh1 : (n - t) % n = n - t := Nat.mod_eq_of_lt (by omega)
    rw [hh1]
    have hh2 : n - (n - t) = t := by omega
    rw [hh2]
    exact Nat.mod_eq_of_lt ht

theorem self_neg_eq_zero (n x : Nat) (hnodd : n % 2 = 1) (hx : x < n)
    (h : x = (n - x) % n) : x = 0 := by
  by_cases hx0 : x = 0
  · exact hx0
  · have h1 : (n - x) % n = n - x := Nat.mod_eq_of_lt (by omega)
    rw [h1] at h
    omega

/-- From scalar hypotheses to `W_nodup`. The three hypotheses
    `hneg1, hneg2, hlam0` kill the negation collisions; remaining
    negation pairs transport via `neg_inj` and the scalar hypotheses. -/
theorem W_nodup_of (n lam : Nat) (hn : 0 < n) (hn1 : n ≠ 1)
    (hlam0 : lam % n ≠ 0)
    (hlam1 : lam % n ≠ 1 % n)
    (hlam21 : (lam^2) % n ≠ 1 % n)
    (hlamn1 : lam % n ≠ (n - 1) % n)
    (hlam2lam : (lam^2) % n ≠ lam % n)
    (hlam2n1 : (lam^2) % n ≠ (n - 1) % n)
    (hlam2n0 : (lam^2) % n ≠ 0)
    (hlam3 : (lam^3) % n = 1 % n)
    (hnodd : n % 2 = 1)
    (hneg1 : (n - lam % n) % n ≠ 1 % n)
    (hneg2 : (n - (lam^2) % n) % n ≠ 1 % n) :
    (W n lam).Nodup := by
  have hn2 : 2 ≤ n := by omega
  have h1lt : (1 : Nat) % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hnm1lt : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
  have hlt_lam : lam % n < n := Nat.mod_lt _ hn
  have hlt_lam2 : (lam^2) % n < n := Nat.mod_lt _ hn
  have hlt1 : (1 : Nat) % n < n := by rw [h1lt]; omega
  have hlt_n1 : (n - 1) % n < n := Nat.mod_lt _ hn
  have hneg_lam_lt : (n - lam % n) % n < n := Nat.mod_lt _ hn
  have hneg_lam2_lt : (n - (lam^2) % n) % n < n := Nat.mod_lt _ hn
  have e3 : (n - 1) % n = (n - 1 % n) % n := by
    have hh1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hh1, h1lt]
    exact (Nat.mod_eq_of_lt (by omega : n - 1 < n)).symm
  apply W_nodup
  · intro h; exact hlam1 h.symm
  · intro h; exact hlam21 h.symm
  · rw [h1lt, hnm1lt]; omega
  · intro h; exact hneg1 h.symm
  · intro h; exact hneg2 h.symm
  · intro h; exact hlam2lam h.symm
  · exact hlamn1
  · intro h
    exact hlam0 (self_neg_eq_zero n (lam % n) hnodd hlt_lam h)
  · intro h
    -- h : lam%n = (n - (lam^2)%n)%n
    have hlam2_eq : (n - lam % n) % n = (lam^2) % n := by
      have hcong := congrArg (fun s => (n - s) % n) h
      -- hcong : (n - lam%n)%n = (n - (n - (lam^2)%n)%n)%n ; RHS = (lam^2)%n by hinv (inside neg_inj proof, reprove):
      have hinv : (n - (n - (lam^2) % n) % n) % n = (lam^2) % n :=
        neg_neg_rep n ((lam^2) % n) hlt_lam2
      rw [hinv] at hcong
      exact hcong
    -- h : lam%n = (n - (lam^2)%n)%n. Multiply by lam: lam^2 ≡ lam*neg(lam^2) = neg(lam^3) ≡ neg(1), contra hlam2n1.
    have hkey : (lam^2) % n = (n - 1) % n := by
      have step1 : (lam^2) % n = (lam * lam) % n := by
        have hp2 : lam^2 = lam * lam := by
          rw [Nat.pow_succ]; simp
        rw [hp2]
      have step2 : (lam * lam) % n = (lam * ((n - (lam^2) % n) % n)) % n := by
        rw [← h]
        exact (mul_mod_right n lam lam).symm
      have step3 : (lam * ((n - (lam^2) % n) % n)) % n = (lam * (n - (lam^2) % n)) % n := by
        exact (mul_mod_right n lam (n - (lam^2) % n))
      have step4 : (lam * (n - (lam^2) % n)) % n = (n - (lam * ((lam^2) % n)) % n) % n :=
        mul_sub_mod n lam ((lam^2) % n) hn (by omega)
      have step5 : (lam * ((lam^2) % n)) % n = (lam^3) % n := by
        have hp : lam^3 = lam * lam^2 := by
          rw [Nat.pow_succ]
          exact Nat.mul_comm _ _
        rw [hp]
        exact mul_mod_right n lam (lam^2)
      have step6 : (n - (lam^3) % n) % n = (n - 1) % n := by
        rw [hlam3]
        exact e3.symm
      calc (lam^2) % n = (lam * lam) % n := step1
      _ = (lam * ((n - (lam^2) % n) % n)) % n := step2
      _ = (lam * (n - (lam^2) % n)) % n := step3
      _ = (n - (lam * ((lam^2) % n)) % n) % n := step4
      _ = (n - (lam^3) % n) % n := by rw [step5]
      _ = (n - 1) % n := step6
    exact hlam2n1 hkey
  · exact hlam2n1
  · intro h
    -- h : (lam^2)%n = (n - lam%n)%n. Multiply by lam: lam^3 ≡ lam * neg(lam) = neg(lam^2) ≡ lam, so lam ≡ 1, contra hlam1.
    have hkey : (lam^3) % n = lam % n := by
      have step1 : (lam^3) % n = ((lam^2) % n * lam) % n := by
        have hp : lam^3 = (lam^2) * lam := by
          rw [Nat.pow_succ]
        rw [hp]
        exact (mul_mod_left n (lam^2) lam).symm
      have step2 : ((lam^2) % n * lam) % n = ((n - lam % n) % n * lam) % n := by
        rw [h]
      have step3 : (((n - lam % n) % n) * lam) % n = (lam * (n - lam % n)) % n := by
        have e1 : (((n - lam % n) % n) * lam) % n = (lam * ((n - lam % n) % n)) % n := by
          rw [Nat.mul_comm]
        have e2 : (lam * ((n - lam % n) % n)) % n = (lam * (n - lam % n)) % n :=
          mul_mod_right n lam (n - lam % n)
        exact e1.trans e2
      have step4 : (lam * (n - lam % n)) % n = (n - (lam * (lam % n)) % n) % n :=
        mul_sub_mod n lam (lam % n) hn (by omega)
      have step5 : (lam * (lam % n)) % n = (lam^2) % n := by
        have hp2 : lam^2 = lam * lam := by
          rw [Nat.pow_succ]; simp
        rw [hp2]
        exact mul_mod_right n lam lam
      have step6 : (n - (lam^2) % n) % n = lam % n := by
        have hcong : (n - (lam^2) % n) % n = (n - (n - lam % n) % n) % n :=
          congrArg (fun s => (n - s) % n) h
        rw [hcong]
        exact neg_neg_rep n (lam % n) hlt_lam
      calc (lam^3) % n = ((lam^2) % n * lam) % n := step1
      _ = ((n - lam % n) % n * lam) % n := step2
      _ = (lam * (n - lam % n)) % n := step3
      _ = (n - (lam * (lam % n)) % n) % n := step4
      _ = (n - (lam^2) % n) % n := by rw [step5]
      _ = lam % n := step6
    rw [hlam3] at hkey
    exact hlam1 hkey.symm
  · intro h
    exact hlam2n0 (self_neg_eq_zero n ((lam^2) % n) hnodd hlt_lam2 h)
  · intro h
    have h2 : (n - lam % n) % n = (n - (1 % n)) % n := by
      rw [e3] at h
      exact h.symm
    have := neg_inj n (lam % n) (1 % n) hlt_lam hlt1 h2
    exact hlam1 this
  · intro h
    have h2 : (n - (lam^2) % n) % n = (n - (1 % n)) % n := by
      rw [e3] at h
      exact h.symm
    have := neg_inj n ((lam^2) % n) (1 % n) hlt_lam2 hlt1 h2
    exact hlam21 this
  · intro h
    have := neg_inj n (lam % n) ((lam^2) % n) hlt_lam hlt_lam2 h
    exact hlam2lam this.symm


/-! ## Step-scalar rotation (T2 for `stepScalar` itself) -/

/-- Unsigned step value after rotating `j` by `d3`: exponent increases
    by 1 (mod 3), and `lam^((e+1)%3) * base ≡ lam * (lam^e * base)`. -/
theorem lamPow_succ_mod (n lam e base : Nat) (hn : 0 < n) (he : e < 3)
    (hlam3 : (lam^3) % n = 1 % n) :
    (lam^((e+1) % 3) * base) % n = (lam * (lam^e * base)) % n := by
  have hmul : ∀ a b : Nat, ((a % n) * b) % n = (a * b) % n := fun a b => by
    rw [Nat.mul_mod]; simp
  by_cases he0 : e = 0
  · rw [he0]
    simp
  · by_cases he1 : e = 1
    · rw [he1]
      have hmod : ((1+1) % 3) = 2 := by decide
      rw [hmod]
      have hp : lam^2 = lam * lam := by
        rw [Nat.pow_succ]; simp
      rw [hp]
      have e1 : (lam * lam * base) % n = (lam * (lam * base)) % n := by
        rw [Nat.mul_assoc]
      have e2 : (lam * (lam^1 * base)) % n = (lam * (lam * base)) % n := by
        simp
      rw [e1, e2]
    · have he2 : e = 2 := by omega
      rw [he2]
      have hmod : ((2+1) % 3) = 0 := by decide
      rw [hmod]
      simp only [Nat.pow_zero, Nat.one_mul]
      have step4 : (lam * (lam^2 * base)) % n = base % n := by
        have hp : lam^3 = lam * lam^2 := by
          rw [Nat.pow_succ]; exact Nat.mul_comm _ _
        have e1 : (lam * (lam^2 * base)) % n = (lam^3 * base) % n := by
          rw [hp, Nat.mul_assoc]
        have e2 : (lam^3 * base) % n = ((lam^3) % n * base) % n :=
          (hmul (lam^3) base).symm
        rw [e1, e2, hlam3]
        simp
      exact step4.symm

/-- T2 (unsigned): rotating the branch multiplies the step value by `lam`. -/
theorem stepScalar_rot_unsigned (n lam c base : Nat) (d3 : Fin 3) (b : Branch)
    (hn : 0 < n) (hcd : (c * d3.val) % 3 = 1)
    (hlam3 : (lam^3) % n = 1 % n) :
    (lam^((lamExp c (rotJ d3 b))) * base) % n
      = (lam * (lam^(lamExp c b) * base)) % n := by
  have hrot := lamExp_rot c d3 b hcd
  have he : lamExp c b < 3 := by
    unfold lamExp
    exact Nat.mod_lt _ (by omega)
  rw [hrot]
  exact lamPow_succ_mod n lam (lamExp c b) base hn he hlam3

theorem stepScalar_negVal_form (n lam c base : Nat) (hn : 0 < n) (b : Branch) :
    stepScalar n lam c base b = (if b.sgn then negVal n ((lam^(lamExp c b) * base) % n)
      else (lam^(lamExp c b) * base) % n) := by
  unfold stepScalar negVal
  by_cases hs : b.sgn = true
  · simp [hs]
  · cases h : b.sgn with
    | false =>
      simp [h]
    | true => exact absurd h hs

/-- T2 (signed): full `stepScalar` rotation law. -/
theorem stepScalar_rot (n lam c base : Nat) (d3 : Fin 3) (b : Branch)
    (hn : 0 < n) (hcd : (c * d3.val) % 3 = 1)
    (hlam3 : (lam^3) % n = 1 % n) :
    stepScalar n lam c base (rotJ d3 b)
      ≡ (lam * stepScalar n lam c base b) [MOD n] := by
  have hrot := stepScalar_rot_unsigned n lam c base d3 b hn hcd hlam3
  have hsgn : (rotJ d3 b).sgn = b.sgn := rotJ_sgn d3 b
  have hv : (lam^(lamExp c b) * base) % n < n := Nat.mod_lt _ hn
  rw [stepScalar_negVal_form n lam c base hn (rotJ d3 b),
    stepScalar_negVal_form n lam c base hn b, hsgn]
  unfold ModEq
  by_cases hs : b.sgn = true
  · simp only [hs, ↓reduceIte]
    have hneg := negVal_mul_lt n lam ((lam^(lamExp c b) * base) % n) hn hv
    have hm : (lam * ((lam^(lamExp c b) * base) % n)) % n
        = (lam * (lam^(lamExp c b) * base)) % n := mul_mod_right n lam _
    have hv'eq : (lam^(lamExp c (rotJ d3 b)) * base) % n
        = (lam * ((lam^(lamExp c b) * base) % n)) % n := by
      rw [hrot, ← hm]
    rw [hv'eq]
    have hL : (negVal n ((lam * ((lam^(lamExp c b) * base) % n)) % n)) % n
        = negVal n ((lam * ((lam^(lamExp c b) * base) % n)) % n) := by
      unfold negVal
      rw [Nat.mod_mod]
    rw [hL]
    exact hneg
  · have hs2 : b.sgn = false := by
      cases h : b.sgn with
      | false => rfl
      | true => exact absurd h hs
    simp [hs2]
    have e2 : (lam * ((lam^(lamExp c b) * base) % n)) % n
        = (lam * (lam^(lamExp c b) * base)) % n := mul_mod_right n lam _
    exact hrot

/-- T2 (sign flip): negating `sgn` negates the step scalar. -/
theorem stepScalar_neg (n lam c base : Nat) (hn : 0 < n) (b : Branch) :
    stepScalar n lam c base (negSgn b) = negVal n (stepScalar n lam c base b) := by
  have e : lamExp c (negSgn b) = lamExp c b := by
    unfold lamExp negSgn
    simp
  have hv : (lam^(lamExp c b) * base) % n < n := Nat.mod_lt _ hn
  rw [stepScalar_negVal_form n lam c base hn (negSgn b),
    stepScalar_negVal_form n lam c base hn b, e]
  have hflip : (negSgn b).sgn = !b.sgn := rfl
  by_cases hs : b.sgn = true
  · have hs2 : (negSgn b).sgn = false := by rw [hflip]; simp [hs]
    simp [hs, hs2]
    -- goal: v = negVal n (negVal n v)
    by_cases hv0 : (lam^(lamExp c b) * base) % n = 0
    · rw [hv0]
      simp [negVal]
    · have hinv := negVal_involutive n ((lam^(lamExp c b) * base) % n) hn (by omega) hv
      exact hinv.symm
  · have hsf : b.sgn = false := by
      cases h : b.sgn with
      | false => rfl
      | true => exact absurd h hs
    have hs2 : (negSgn b).sgn = true := by rw [hflip]; simp [hsf]
    simp [hsf, hs2]

/-! ## Walk invariant (scalar form) -/

/-- One `(u,v)`-step adds `u + v*k` to the scalar. -/
theorem walk_step_scalar (n k u v : Nat) (c : Coeff) :
    scalarOf n k (step n u v c) = (scalarOf n k c + (u + v * k)) % n := by
  unfold scalarOf step
  have hexp : c.a + u + (c.b + v) * k = (c.a + c.b * k) + (u + v * k) := by
    rw [Nat.add_mul]; omega
  calc (((c.a + u) % n) + ((c.b + v) % n) * k) % n
      = (c.a + u + (c.b + v) * k) % n := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  _ = (c.a + c.b * k + (u + v * k)) % n := by rw [hexp]
  _ = ((c.a + c.b * k) % n + (u + v * k)) % n := by
        simp only [Nat.add_mod, Nat.mod_mod]

/-- Transported step scalar form. -/
theorem walk_transport_step_scalar (n k w u v : Nat) (c : Coeff) :
    scalarOf n k (step n (w * u % n) (w * v % n) (transport n w c))
      = (w * scalarOf n k (step n u v c)) % n := by
  have h := step_transport_equivariant n w u v c
  rw [← h]
  exact transport_scalar n k w (step n u v c)

/-! ## The `rho_quotient` desync bug, as a theorem -/

theorem rho_bad_step_desync :
    scalarOf 7 3 {a := 2, b := 2} ≠ (scalarOf 7 3 {a := 1, b := 1} + 1) % 7 := by
  decide

/-- Cancellation: `X + t ≡ X + u [MOD n]` with `X,t,u < n` gives `t = u`. -/
theorem add_mod_cancel (n X t u : Nat) (hn : 0 < n) (hX : X < n) (ht : t < n) (hu : u < n)
    (h : (X + t) % n = (X + u) % n) : t = u := by
  have hA : X + t < 2 * n := by omega
  have hB : X + u < 2 * n := by omega
  have hC : (X + t < n ∧ (X + t) % n = X + t) ∨ (n ≤ X + t ∧ (X + t) % n = X + t - n) := by
    by_cases hlt : X + t < n
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega : X + t ≥ n)]
      exact Nat.mod_eq_of_lt (by omega)
  have hD : (X + u < n ∧ (X + u) % n = X + u) ∨ (n ≤ X + u ∧ (X + u) % n = X + u - n) := by
    by_cases hlt : X + u < n
    · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega : X + u ≥ n)]
      exact Nat.mod_eq_of_lt (by omega)
  rcases hC with ⟨hCt, hC⟩ | ⟨hCt, hC⟩ <;> rcases hD with ⟨hDu, hD⟩ | ⟨hDu, hD⟩ <;> omega

/-- General criteria: buggy update preserves invariant iff `k ≡ 0`. -/
theorem rho_bad_step_iff (n k a b : Nat) (hn : 0 < n) :
    (((a + 1) % n) + ((b + 1) % n) * k) % n = ((a + b * k) % n + 1) % n
      ↔ (1 + k) % n = 1 % n := by
  have e1 : (((a + 1) % n) + ((b + 1) % n) * k) % n
      = ((a + b * k) % n + (1 + k)) % n := by
    have hexp : (a + 1) + (b + 1) * k = (a + b * k) + (1 + k) := by
      rw [Nat.add_mul]; omega
    calc (((a + 1) % n) + ((b + 1) % n) * k) % n
        = ((a + 1) + (b + 1) * k) % n := by
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    _ = ((a + b * k) + (1 + k)) % n := by rw [hexp]
    _ = ((a + b * k) % n + (1 + k)) % n := by
          simp only [Nat.add_mod, Nat.mod_mod]
  rw [e1]
  constructor
  · intro h
    have hX : (a + b * k) % n < n := Nat.mod_lt _ hn
    have hT : (1 + k) % n < n := Nat.mod_lt _ hn
    have h1lt : (1 : Nat) % n < n := Nat.mod_lt _ hn
    -- reduce h to (X + (1+k)%n)%n = (X + 1%n)%n then cancel
    have h2 : ((a + b * k) % n + (1 + k) % n) % n
        = ((a + b * k) % n + 1 % n) % n := by
      have e3 : ((a + b * k) % n + (1 + k)) % n
          = ((a + b * k) % n + (1 + k) % n) % n := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have e4 : ((a + b * k) % n + 1) % n
          = ((a + b * k) % n + 1 % n) % n := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [e3, e4] at h
      exact h
    exact add_mod_cancel n ((a + b * k) % n) ((1 + k) % n) (1 % n) hn hX hT h1lt h2
  · intro h
    have h2 : ((a + b * k) % n + (1 + k)) % n = ((a + b * k) % n + 1) % n := by
      have e1' : ((a + b * k) % n + (1 + k)) % n
          = ((a + b * k) % n + (1 + k) % n) % n := by
        simp only [Nat.add_mod, Nat.mod_mod]
      have e2' : ((a + b * k) % n + 1) % n
          = ((a + b * k) % n + 1 % n) % n := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [e1', e2', h]
    exact h2

/-! ## General obstruction -/

/-- Untransported coefficients satisfy the collision equation
    `s ≡ w*s [MOD n]` only if `w*s % n = s`. -/
theorem obstruction_general' (n w s : Nat) (h : (w * s) % n ≠ s % n) :
    ¬ (s ≡ (w * s) [MOD n]) := by
  unfold ModEq
  intro hh
  exact h hh.symm

end EqvProof.Complete
