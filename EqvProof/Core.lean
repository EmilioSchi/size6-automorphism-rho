import Std

/-!
# Modular congruence on natural numbers

The notation defines congruence by equality of remainders. This module
proves reflexivity, symmetry, transitivity, and compatibility with
addition and multiplication using Lean's bundled libraries.
-/

namespace EqvProof.Eqv

def ModEq (n a b : Nat) : Prop := a % n = b % n
notation:50 a " ≡ " b " [MOD " n "]" => ModEq n a b

/-- Decidable congruence: `a % n = b % n` is decidable Nat equality.
    This makes concrete finite instances kernel-provable by `decide`
    (no `native_decide`, no trusted axiom). -/
instance (n a b : Nat) : Decidable (a ≡ b [MOD n]) :=
  inferInstanceAs (Decidable (a % n = b % n))

theorem modeq_refl (n a : Nat) : a ≡ a [MOD n] := rfl

theorem modeq_symm {n a b : Nat} (h : a ≡ b [MOD n]) : b ≡ a [MOD n] := h.symm

theorem modeq_trans {n a b c : Nat} (h1 : a ≡ b [MOD n]) (h2 : b ≡ c [MOD n]) :
    a ≡ c [MOD n] := h1.trans h2

theorem modeq_add_right (n a b c : Nat) (h : a ≡ b [MOD n]) :
    (a + c) ≡ (b + c) [MOD n] := by
  unfold ModEq at *
  calc
    (a + c) % n = (a % n + c % n) % n := Nat.add_mod a c n
    _ = (b % n + c % n) % n := by rw [h]
    _ = (b + c) % n := (Nat.add_mod b c n).symm

theorem modeq_mul_right (n a b c : Nat) (h : a ≡ b [MOD n]) :
    (a * c) ≡ (b * c) [MOD n] := by
  unfold ModEq at *
  calc
    (a * c) % n = (a % n * (c % n)) % n := Nat.mul_mod a c n
    _ = (b % n * (c % n)) % n := by rw [h]
    _ = (b * c) % n := (Nat.mul_mod b c n).symm

theorem modeq_add (n a b c d : Nat) (h1 : a ≡ b [MOD n]) (h2 : c ≡ d [MOD n]) :
    (a + c) ≡ (b + d) [MOD n] := by
  unfold ModEq at *
  calc
    (a + c) % n = (a % n + c % n) % n := Nat.add_mod a c n
    _ = (b % n + d % n) % n := by rw [h1, h2]
    _ = (b + d) % n := (Nat.add_mod b d n).symm

theorem modeq_mul (n a b c d : Nat) (h1 : a ≡ b [MOD n]) (h2 : c ≡ d [MOD n]) :
    (a * c) ≡ (b * d) [MOD n] := by
  unfold ModEq at *
  calc
    (a * c) % n = (a % n * (c % n)) % n := Nat.mul_mod a c n
    _ = (b % n * (d % n)) % n := by rw [h1, h2]
    _ = (b * d) % n := (Nat.mul_mod b d n).symm

theorem mod_modeq (n a : Nat) : a % n ≡ a [MOD n] := by
  unfold ModEq
  exact Nat.mod_mod a n

end EqvProof.Eqv
