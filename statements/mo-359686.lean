import Mathlib

/-!
# Ekedahl–van der Geer conjecture on the Bruhat interval below `w_∅` in `W_g`

Source: https://mathoverflow.net/questions/359686
-- Credit: @max-otc

Claim (conjecture): for every positive integer `g`, the number of `w ∈ W_g` with
`w ≤ w_∅` (Bruhat order) equals `((x d/dx)^g (1/(1-x)))|_{x=1/2}`
(OEIS A000629).

Conventions:
* `W_g` is the subgroup of `S_{2g}` of permutations `σ` with
  `σ(i) + σ(2g+1-i) = 2g+1` for all `i` (the source text has typos; this is the
  Coxeter group of type `C_g`). We index `Fin (2*g)` from `0`, so the condition is
  `σ(i) + σ(2g-1-i) = 2g-1`, written with `Fin.rev`.
* Simple reflections of `W_g` (type `C_g`): for `i < g-1`, `s_i = (i i+1)(2g-1-i 2g-2-i)`,
  and `s_{g-1} = (g-1 g)`. The length `ℓ` is word length in these generators.
* Reflections are the `W_g`-conjugates of simple reflections. The Bruhat order is the
  reflexive-transitive closure of `a → a * t` with `t` a reflection and `ℓ(a) < ℓ(a * t)`.
* `w_∅` sends `1..g, g+1..2g` to `g+1..2g, 1..g`; in 0-indexed form `j ↦ j + g mod 2g`,
  i.e. `(finRotate (2*g)) ^ g`.
* `(x d/dx)^g (1/(1-x))` at `x = 1/2` is `(fun f x => x * deriv f x)^[g] (fun x => 1/(1-x)) (1/2)`.
-/

namespace OMA.S_mo_359686

/-- The transposition of positions `a` and `b` in `Fin (2*g)` (identity if out of range). -/
def sw (g a b : ℕ) : Equiv.Perm (Fin (2 * g)) :=
  if h : a < 2 * g ∧ b < 2 * g then Equiv.swap ⟨a, h.1⟩ ⟨b, h.2⟩ else 1

/-- The simple reflections of `W_g` (type `C_g`), indexed by `i < g` (0-indexed). -/
def simpleRefl (g i : ℕ) : Equiv.Perm (Fin (2 * g)) :=
  if i + 1 < g then sw g i (i + 1) * sw g (2 * g - 1 - i) (2 * g - 2 - i)
  else sw g (g - 1) g

/-- Membership in `W_g`: `σ(i) + σ(2g-1-i) = 2g-1` (0-indexed form of the source condition). -/
def InW (g : ℕ) (σ : Equiv.Perm (Fin (2 * g))) : Prop :=
  ∀ i : Fin (2 * g), (σ i : ℕ) + (σ (Fin.rev i) : ℕ) = 2 * g - 1

/-- Coxeter length: minimal number of simple reflections whose product is `w`. -/
noncomputable def wordLen (g : ℕ) (w : Equiv.Perm (Fin (2 * g))) : ℕ :=
  sInf {k : ℕ | ∃ l : List ℕ, l.length = k ∧ (∀ a ∈ l, a < g) ∧
    (l.map (simpleRefl g)).prod = w}

/-- Reflections of `W_g`: conjugates of simple reflections by elements of `W_g`. -/
def IsRefl (g : ℕ) (t : Equiv.Perm (Fin (2 * g))) : Prop :=
  ∃ u : Equiv.Perm (Fin (2 * g)), InW g u ∧ ∃ i < g, t = u * simpleRefl g i * u⁻¹

/-- The Bruhat order on `W_g`: `BruhatLE g w w'` means `w ≤ w'`. -/
def BruhatLE (g : ℕ) (w w' : Equiv.Perm (Fin (2 * g))) : Prop :=
  Relation.ReflTransGen
    (fun a b => ∃ t, IsRefl g t ∧ b = a * t ∧ wordLen g a < wordLen g b) w w'

theorem main : ∀ g : ℕ, 1 ≤ g →
    ((Set.ncard {w : Equiv.Perm (Fin (2 * g)) |
        InW g w ∧ BruhatLE g w (finRotate (2 * g) ^ g)} : ℕ) : ℝ) =
      ((fun f : ℝ → ℝ => fun x => x * deriv f x)^[g] (fun x : ℝ => 1 / (1 - x))) (1 / 2) := by
  sorry

end OMA.S_mo_359686
