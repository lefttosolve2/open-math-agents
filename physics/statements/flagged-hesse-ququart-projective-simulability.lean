import Mathlib

/-!
# Is the flagged Hesse POVM the most nonprojective ququart measurement?

Source: https://lefttosolve.com/physics/p/flagged-hesse-ququart-projective-simulability
Credit: @theopavlove

Setup, as in the problem statement (Cobucci, Brinster, Khandelwal, Kampermann, Bruß, Wyderka,
Tavakoli).  A `4 × 4` complex matrix is a linear map on `ℂ⁴`; a POVM with `N` outcomes is a family
`E : Fin N → Mat4` of positive semidefinite matrices with `∑ a, E a = 1`.

* `IsPOVM E` is that pair of conditions (`Matrix.PosSemidef`, and the effects summing to the
  identity matrix `1`).
* `basis i` is the standard basis vector `e_i`, and `outer u v` is the rank-one matrix
  `|u⟩⟨v| = (u i * conj (v j))_{ij}`.  Indices are `Fin 4`, so `|e_3⟩⟨e_3| = Matrix.single 3 3 1`.
* `omega` is `ω = (-1 + i√3)/2`, a primitive cube root of unity, and `cyc r = (r + 1) mod 3` on
  `Fin 3`; hence `hesseVec r k` is `z_{r,k} = e_{((r+1) mod 3)} - ω^k e_{((r+2) mod 3)}`
  (`cyc (cyc r) = (r + 2) mod 3`).
* `flaggedHesse` is the ten-outcome flagged Hesse POVM `F`, indexed by `Option (Fin 3 × Fin 3)`:
  the nine Hesse effects `z_{r,k} z_{r,k}^† / 6` and the tenth effect `e_3 e_3^†`.
* `depol v E` is the depolarized family `D_v(E)_a = v E_a + (1-v) (tr (E_a) / 4) 1`.  The trace is
  the complex trace; on the Hermitian effects of a POVM it is real, so this is the stated formula.
  `depol` keeps the index type, so no `Fintype` instance is needed for it.
* `IsProjection P` is `P = P^† = P^2`, i.e. `P.IsHermitian ∧ P * P = P`.
* `IsProjSimulable M` says: there are `L ≥ 1`, weights `p : Fin L → ℝ` with `p ≥ 0` and `∑ p = 1`,
  and for each `j` a projective measurement `a ↦ P j a` (orthogonal projections, pairwise
  orthogonal for `a ≠ b`, summing to `1`), such that `M a = ∑ j, p j • P j a` for every `a`.
  Zero projectors are allowed, as the statement requires.

The statement below is the implication asked for: if at visibility `v` the depolarized flagged
Hesse POVM is projective-simulable, then so is the depolarization of *every* finite-outcome ququart
POVM at that same `v`.  Its negation is exactly the counterexample form of the problem (a `v` and
an `E` with `D_v(F)` projective-simulable and `D_v(E)` not), which `HasCounterexample` records;
`main` and `¬ HasCounterexample` are classically equivalent, so a proof of either settles the
question posed.  The reported threshold of the flagged Hesse POVM (about `78.2%`, from the
numerical search of the paper) is numerical information and is not part of the formal statement.
-/

noncomputable section

open scoped ComplexOrder

namespace OMA.S_flagged_hesse_ququart_projective_simulability

/-- `4 × 4` complex matrices, i.e. linear maps on `ℂ⁴`. -/
abbrev Mat4 : Type := Matrix (Fin 4) (Fin 4) ℂ

/-- `ω = (-1 + i√3)/2`, a primitive cube root of unity. -/
def omega : ℂ := (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2

/-- The standard basis vector `e_i` of `ℂ⁴`, as a function `Fin 4 → ℂ`. -/
def basis (i : Fin 4) : Fin 4 → ℂ := fun j => if i = j then (1 : ℂ) else 0

/-- The rank-one matrix `|u⟩⟨v| = (u i * conj (v j))_{ij}`. -/
def outer (u v : Fin 4 → ℂ) : Mat4 := Matrix.of fun i j => u i * star (v j)

/-- `cyc r = (r + 1) mod 3`. -/
def cyc (r : Fin 3) : Fin 3 := ⟨(r.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The inclusion `Fin 3 → Fin 4`. -/
def threeToFour (i : Fin 3) : Fin 4 := ⟨i.val, by omega⟩

/-- The Hesse vector `z_{r,k} = e_{((r+1) mod 3)} - ω^k e_{((r+2) mod 3)}` in `ℂ⁴`. -/
def hesseVec (r k : Fin 3) : Fin 4 → ℂ :=
  fun i => basis (threeToFour (cyc r)) i - omega ^ (k : ℕ) * basis (threeToFour (cyc (cyc r))) i

/-- The nine Hesse effects `z_{r,k} z_{r,k}^† / 6`. -/
def hesseEffect (r k : Fin 3) : Mat4 :=
  ((1 : ℂ) / 6) • outer (hesseVec r k) (hesseVec r k)

/-- The ten-outcome flagged Hesse POVM `F`: nine Hesse effects and the effect `e_3 e_3^†`. -/
def flaggedHesse : Option (Fin 3 × Fin 3) → Mat4
  | none => Matrix.single (3 : Fin 4) (3 : Fin 4) (1 : ℂ)
  | some (r, k) => hesseEffect r k

/-- `E` is a POVM: positive semidefinite effects summing to the identity. -/
def IsPOVM {ι : Type*} [Fintype ι] (E : ι → Mat4) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- The depolarized effects `D_v(E)_a = v E_a + (1 - v) (tr (E_a) / 4) 1`. -/
def depol {ι : Type*} (v : ℝ) (E : ι → Mat4) : ι → Mat4 :=
  fun a => (v : ℂ) • E a + (((1 : ℂ) - (v : ℂ)) * ((E a).trace / 4)) • (1 : Mat4)

/-- `P` is an orthogonal projection: `P = P^† = P^2`. -/
def IsProjection (P : Mat4) : Prop := P.IsHermitian ∧ P * P = P

/-- `M` is projective-simulable: it is a convex combination of projective measurements. -/
def IsProjSimulable {ι : Type*} [Fintype ι] (M : ι → Mat4) : Prop :=
  ∃ (L : ℕ) (_ : 1 ≤ L) (p : Fin L → ℝ) (P : Fin L → ι → Mat4),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j a, IsProjection (P j a)) ∧
      (∀ j a b, a ≠ b → P j a * P j b = 0) ∧
      (∀ j, ∑ a, P j a = 1) ∧
      ∀ a, M a = ∑ j, (p j : ℂ) • P j a

/-- The counterexample form of the question: a visibility `v` together with a ququart POVM `E`
whose depolarization is not projective-simulable although the depolarized flagged Hesse POVM is. -/
def HasCounterexample : Prop :=
  ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ IsProjSimulable (depol v flaggedHesse) ∧
    ∃ (N : ℕ) (_ : 1 ≤ N) (E : Fin N → Mat4), IsPOVM E ∧ ¬ IsProjSimulable (depol v E)

/-- The question: if the depolarized flagged Hesse POVM is projective-simulable at visibility `v`,
then the same holds, at that `v`, for the depolarization of every finite-outcome ququart POVM.
Equivalently (classically), the flagged Hesse POVM has the smallest projective-simulability
visibility threshold among ququart POVMs. -/
theorem main :
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → IsProjSimulable (depol v flaggedHesse) →
      ∀ (N : ℕ) (_ : 1 ≤ N) (E : Fin N → Mat4), IsPOVM E → IsProjSimulable (depol v E) := by
  sorry

end OMA.S_flagged_hesse_ququart_projective_simulability
