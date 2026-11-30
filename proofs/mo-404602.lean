import OMAStatements.S_mo_404602
import Mathlib.Tactic

-- Problem: 4 × 4 Hadamard matrices with first column all ones (MathOverflow 404602)
-- Credit: @yhay81
-- Each row is one of the 8 vectors (1, ±1, ±1, ±1); check all 8^4 choices of rows.

namespace OMA.P404602

open OMA.S_mo_404602

/-- The eight vectors `(1, ±1, ±1, ±1)`. -/
def vec : Fin 8 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
    ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1]]

theorem row (r : Fin 4 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1) (h0 : r 0 = 1) : ∃ m, r = vec m := by
  have e : r = ![r 0, r 1, r 2, r 3] := by
    ext j; fin_cases j <;> rfl
  rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;> rcases h 3 with h3 | h3 <;>
    rw [e, h0, h1, h2, h3]
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩

/-- `vec m` and `vec m'` are orthogonal. -/
def D (m m' : Fin 8) : Bool := decide (∑ l, vec m l * vec m' l = 0)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem finite_check : ∀ a b c d : Fin 8, D a b = true → D a c = true → D a d = true → D b c = true → D b d = true →
    D c d = true →
    ({a, b, c, d} : Finset (Fin 8)) = {0, 3, 5, 6} ∨ ({a, b, c, d} : Finset (Fin 8)) = {1, 2, 4, 7} := by
  decide +kernel

theorem e₁ : rows₁ = Finset.image vec {0, 3, 5, 6} := by decide +kernel

theorem e₂ : rows₂ = Finset.image vec {1, 2, 4, 7} := by decide +kernel

end OMA.P404602

open OMA.S_mo_404602 OMA.P404602

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hX h0 horth
  choose k hk using fun i => row (X i) (hX i) (h0 i)
  have hXk : X = fun i => vec (k i) := funext hk
  subst hXk
  have himg : Finset.univ.image (fun i => vec (k i)) = Finset.image vec {k 0, k 1, k 2, k 3} := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro ⟨a, ha, rfl⟩
      rcases ha with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [himg, e₁, e₂]
  rcases finite_check (k 0) (k 1) (k 2) (k 3) (decide_eq_true (horth 0 1 (by decide))) (decide_eq_true (horth 0 2 (by decide)))
    (decide_eq_true (horth 0 3 (by decide))) (decide_eq_true (horth 1 2 (by decide))) (decide_eq_true (horth 1 3 (by decide)))
    (decide_eq_true (horth 2 3 (by decide))) with h | h <;> rw [h] <;> simp
