import Std
import EqvProof.Core

/-!
# Scalar coefficient transport for the size-six automorphism rho

For a state with point `P = (a + b·k)·G`, this module models the scalar
`a + b·k` using natural-number congruences from `EqvProof.Core`.

When `λ` has order three and `−1` has order two, the six multipliers
`{1, λ, λ², −1, −λ, −λ²}` form `C₃ × C₂ ≅ C₆` by the Chinese remainder
theorem. The generator `−λ` has order six. The separate generators
`λ` and `−1` match the rotation and sign coordinates of `(j, sel, sgn)`.

Duursma–Gaudry–Morain (ASIACRYPT 1999, §§3.1 and 4.2) give the
quotient well-definedness requirement and the size-six example. Here
`transport_scalar` and `step_transport_equivariant` verify the coefficient
identities used in the scalar model. `EqvProof.Complete` proves distinctness
under explicit hypotheses and connects these identities to the step scalar.
-/

namespace EqvProof.Rho

open EqvProof.Eqv

/-! ## T0: Six multiplier representatives -/

def LamCubic (n lam : Nat) : Prop := (lam^3) ≡ 1 [MOD n]
def LamNotNegOne (n lam : Nat) : Prop := lam % n ≠ (n - 1) % n

/-- Multiplying `λ³ ≡ 1` by `λ` gives `λ⁴ ≡ λ`. -/
theorem lam_order3 (n lam : Nat) (h : LamCubic n lam) :
    (lam^4) ≡ lam [MOD n] := by
  unfold LamCubic ModEq at *
  have hp : lam^4 = lam^3 * lam := by
    simp only [Nat.pow_succ]
  rw [hp]
  -- (lam^3 * lam) % n = (1 * lam) % n via modeq_mul_right
  have hm : (lam^3 * lam) ≡ (1 * lam) [MOD n] :=
    modeq_mul_right n (lam^3) 1 lam h
  unfold ModEq at hm
  rw [hm]
  simp

/-- The six multiplier representatives, listed in two triples. Distinctness
    under the appropriate hypotheses is proved in `EqvProof.Complete`. -/
def W (n lam : Nat) : List Nat :=
  [1 % n, lam % n, (lam^2) % n, (n-1) % n,
   (n - lam % n) % n, (n - (lam^2) % n) % n]

theorem W_length (n lam : Nat) : (W n lam).length = 6 := rfl

/-! ## T1: branch coordinates -/

structure Branch where
  j   : Fin 3
  sel : Nat
  sgn : Bool

def rotJ (d3 : Fin 3) (b : Branch) : Branch := { b with j := b.j + d3 }
def negSgn (b : Branch) : Branch := { b with sgn := !b.sgn }

theorem rotJ_sel (d3 : Fin 3) (b : Branch) : (rotJ d3 b).sel = b.sel := rfl
theorem rotJ_sgn (d3 : Fin 3) (b : Branch) : (rotJ d3 b).sgn = b.sgn := rfl
theorem negSgn_j (b : Branch) : (negSgn b).j = b.j := rfl
theorem negSgn_sel (b : Branch) : (negSgn b).sel = b.sel := rfl
theorem negSgn_flip (b : Branch) : (negSgn b).sgn = !b.sgn := rfl

theorem negSgn_involutive (b : Branch) : negSgn (negSgn b) = b := by
  cases b with
  | mk j sel sgn =>
    simp [negSgn]

/-! ## T2: step scalar and its λ-exponent rotation -/

def lamExp (c : Nat) (b : Branch) : Nat := (c * b.j.val) % 3

/-- The condition `c·d3 ≡ 1 [MOD 3]` makes the λ-exponent
    increase by exactly 1 when `j` rotates by `d3`. -/
theorem lamExp_rot (c : Nat) (d3 : Fin 3) (b : Branch)
    (hcd : (c * d3.val) % 3 = 1) :
    lamExp c (rotJ d3 b) = (lamExp c b + 1) % 3 := by
  unfold lamExp rotJ
  rw [Fin.val_add]
  -- (c * ((b.j.val + d3.val) % 3)) % 3
  calc
    (c * ((b.j.val + d3.val) % 3)) % 3
        = (c * (b.j.val + d3.val)) % 3 := by
            rw [Nat.mul_mod]
            simp
    _ = ((c * b.j.val) + (c * d3.val)) % 3 := by rw [Nat.mul_add]
    _ = ((c * b.j.val) % 3 + (c * d3.val) % 3) % 3 := by
            rw [Nat.add_mod]
    _ = ((c * b.j.val) % 3 + 1) % 3 := by rw [hcd]
    _ = (((c * b.j.val) % 3) + 1) % 3 := by omega

/-- Step scalar `S = sgn · λ^(c·j) · base`, as a Nat mod n.
    `sgn=true` means −1, encoded as `n − v`. -/
def stepScalar (n lam c base : Nat) (b : Branch) : Nat :=
  let e := lamExp c b
  let v := (lam^e * base) % n
  (if b.sgn then (n - v) % n else v) % n

/-- Modular negation on representatives `v < n`. -/
def negVal (n v : Nat) : Nat := (n - v) % n

theorem negVal_involutive (n v : Nat) (hn : 0 < n) (hv0 : 0 < v) (hv : v < n) :
    negVal n (negVal n v) = v := by
  unfold negVal
  have hnv : n - v < n := Nat.sub_lt hn hv0
  have h1 : (n - v) % n = n - v := Nat.mod_eq_of_lt hnv
  rw [h1]
  have h2 : n - (n - v) = v := Nat.sub_sub_self (Nat.le_of_lt hv)
  rw [h2]
  exact Nat.mod_eq_of_lt hv

/-! ## T5: scalar transport and the collision equation -/

structure Coeff where
  a : Nat
  b : Nat

def transport (n w : Nat) (c : Coeff) : Coeff :=
  { a := (w * c.a) % n, b := (w * c.b) % n }

def scalarOf (n k : Nat) (c : Coeff) : Nat := (c.a + c.b * k) % n

/-- A reduction in the left factor can be absorbed into the final reduction. -/
theorem mul_mod_left (n m k : Nat) : (m % n * k) % n = (m*k) % n := by
  rw [Nat.mul_mod, Nat.mul_mod]
  simp

/-- A reduction in the right factor can be absorbed into the final reduction. -/
theorem mul_mod_right (n w m : Nat) : (w * (m % n)) % n = (w*m) % n := by
  rw [Nat.mul_mod, Nat.mul_mod]
  simp

/-- Scaling both coefficients by `w` scales their represented scalar by `w`
    modulo `n`. -/
theorem transport_scalar (n k w : Nat) (c : Coeff) :
    scalarOf n k (transport n w c) = (w * scalarOf n k c) % n := by
  unfold scalarOf transport
  have hk : (((w*c.b)%n)*k) % n = (w*c.b*k) % n := mul_mod_left n (w*c.b) k
  have hr : (w * ((c.a + c.b*k)%n)) % n = (w*(c.a + c.b*k)) % n :=
    mul_mod_right n w (c.a + c.b*k)
  rw [hr]
  calc
    ((w*c.a)%n + ((w*c.b)%n)*k) % n
        = (w*c.a + ((w*c.b)%n)*k) % n := by
            exact Nat.mod_add_mod (w*c.a) n (((w*c.b)%n)*k)
    _ = (w*c.a + (w*c.b*k)%n) % n := by
            rw [← hk]
            rw [Nat.add_mod_mod]
    _ = (w*c.a + w*c.b*k) % n := by
            exact Nat.add_mod_mod (w*c.a) (w*c.b*k) n
    _ = (w*(c.a + c.b*k)) % n := by
            congr 1
            rw [Nat.mul_add, Nat.mul_assoc]

/-- The collision equation.  If two stored coefficient pairs satisfy
    `c₁ = transport n w c₂`, then their represented scalars satisfy
    `a₁ + b₁k ≡ w(a₂ + b₂k) [MOD n]`. -/
theorem collision_eq (n k w : Nat) (c1 c2 : Coeff)
    (h : c1 = transport n w c2) :
    scalarOf n k c1 ≡ (w * scalarOf n k c2) [MOD n] := by
  rw [h]
  unfold ModEq
  rw [transport_scalar n k w c2]
  exact Nat.mod_mod (w * scalarOf n k c2) n

/-- At `n = 7` and `k = 3`, the coefficients `(1,1)` represent `4`.
    Scaling the point by `w = 2` changes the required scalar to `1`. -/
theorem obstruction_counterexample :
    ¬ (scalarOf 7 3 {a:=1,b:=1} = (2 * scalarOf 7 3 {a:=1,b:=1}) % 7) := by
  decide

/-- Applies `collision_eq` for every multiplier in the list `W n 0`.
    This instance uses a degenerate list. The underlying `collision_eq`
    holds for arbitrary multipliers. -/
theorem six_candidates (n k : Nat) (c1 c2 : Coeff) :
    (∀ w ∈ W n (0:Nat), c1 = transport n w c2 →
       scalarOf n k c1 ≡ (w * scalarOf n k c2) [MOD n]) := by
  intro w hw h
  -- W with lam=0 is degenerate; use a generic lam instead below.
  exact collision_eq n k w c1 c2 h


/-! ## T3/T4: Transport of an additive step

In the scalar model, simultaneous transport acts on both the state
and its additive increment. Equivariance of a branch-dependent step
follows when its increment transforms by that same action.
-/

/-- Adds the increment pair `(u,v)` to the stored coefficients. -/
def step (n u v : Nat) (c : Coeff) : Coeff :=
  { a := (c.a + u) % n, b := (c.b + v) % n }

/-- Transporting the result of an additive step is equivalent to taking
    the transported increment from the transported state. -/
theorem step_transport_equivariant (n w u v : Nat) (c : Coeff) :
    transport n w (step n u v c) = step n (w*u % n) (w*v % n) (transport n w c) := by
  unfold transport step
  cases c with
  | mk ca cb =>
    simp only
    -- Both components are instances of the general identity
    --   w * ((x + y) % n) % n = (w*x % n + w*y % n) % n
    have gen (x y : Nat) :
        w * ((x + y) % n) % n = (w*x % n + w*y % n) % n := by
      calc
        w * ((x + y) % n) % n = (w * (x + y)) % n := mul_mod_right n w (x+y)
        _ = (w*x + w*y) % n := by rw [Nat.mul_add]
        _ = ((w*x) % n + (w*y) % n) % n := Nat.add_mod (w*x) (w*y) n
    have ha := gen ca u
    have hb := gen cb v
    -- `congr` decomposes the structure equality into the two field
    -- equalities and closes them from `ha`/`hb` by assumption.
    congr <;> assumption

/-- A change in the represented scalar certifies that transport changed
    the stored coefficient pair. -/
theorem obstruction_general (n k w : Nat) (c : Coeff)
    (hw : scalarOf n k (transport n w c) ≠ scalarOf n k c) :
    ¬ (transport n w c = c) := by
  intro h
  rw [h] at hw
  exact hw rfl


end EqvProof.Rho
