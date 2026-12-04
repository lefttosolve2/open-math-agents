import Mathlib
import OMAStatements.S_mo_198280



/-!

Source: https://mathoverflow.net/questions/198280
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Alex R. asks for a uniform sampling correspondence when a new first row is
attached and whether the larger tableau set always splits as the product of
the smaller set and a finite auxiliary set. A partition is listed in decreasing
order, with positive parts. A row has at least the width of its predecessor.
Tableau labels are zero indexed. A uniform correspondence is given as a
bijection with auxiliary uniform seeds on both sides. The relatively prime
seed sizes are the smallest ones allowed by the two tableau counts. The
second clause gives a negative answer to the proposed Cartesian factorization.
The question also mentions a specific classical sorting algorithm. Its use is
one way to construct a sampling correspondence.

For shape (2,1) and a new first row of width 2 the cardinalities are 2 and 5.
The classical tableau algorithms are due to Novelli, Pak and Stoyanovskii and
to Franzblau and Zeilberger. The numerical obstruction uses only the definitions.
-/
namespace OMA.S_mo_198280

instance {n : ℕ} (c : CellLayout n) (p : Equiv.Perm (Fin n)) : Decidable (standard c p) :=
  by unfold standard; infer_instance

instance (rows : List ℕ) : Fintype (tableaux rows) := inferInstanceAs (Fintype (↥(fillings _)))

theorem solution_proof :
    (∀ (rows : List ℕ) (width : ℕ), (∀ a ∈ rows, 0 < a) → 0 < width → rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      let m := Fintype.card (tableaux rows)
      let n := Fintype.card (tableaux (width :: rows))
      Nonempty ((tableaux rows × Fin (n / m.gcd n)) ≃
        (tableaux (width :: rows) × Fin (m / m.gcd n)))) ∧
    ¬ (∀ (rows : List ℕ) (width : ℕ), (∀ a ∈ rows, 0 < a) → 0 < width → rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      ∃ k : ℕ, Nonempty (tableaux (width :: rows) ≃ tableaux rows × Fin k)) := by
  constructor
  · intro rows width _ _ _ _
    dsimp only
    let m := Fintype.card (tableaux rows)
    let n := Fintype.card (tableaux (width :: rows))
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    change m * (n / m.gcd n) = n * (m / m.gcd n)
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right m n),
        ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left m n), Nat.mul_comm m n]
  · intro h
    have hrows : ∀ a ∈ ([2, 1] : List ℕ), 0 < a := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    have hwidth : ∀ a ∈ ([2, 1] : List ℕ), a ≤ 2 := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    have hpair : ([2, 1] : List ℕ).Pairwise (· ≥ ·) := by decide
    obtain ⟨k, ⟨e⟩⟩ := h [2, 1] 2 hrows (by decide) hpair hwidth
    have hcard := Fintype.card_congr e
    have hcardOld : Fintype.card (tableaux [2, 1]) = 2 := by decide +kernel
    have hcardNew : Fintype.card (tableaux [2, 2, 1]) = 5 := by decide +kernel
    change Fintype.card (tableaux [2, 2, 1]) = Fintype.card (tableaux [2, 1] × Fin k)
      at hcard
    rw [Fintype.card_prod, Fintype.card_fin, hcardOld, hcardNew] at hcard
    omega

end OMA.S_mo_198280

open OMA.S_mo_198280 in
theorem OMA.solution : type_of% @OMA.S_mo_198280.main := by
  exact solution_proof
