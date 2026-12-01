import OMAStatements.S_mo_350532
import Mathlib

namespace OMA.Aux_mo_350532
open Polynomial PowerSeries Cardinal

lemma exists_irr : ∃ g : PowerSeries ℚ, ∀ a b : Polynomial ℚ, b ≠ 0 → (b : PowerSeries ℚ) * g ≠ a := by
  by_contra hcon
  have hcon : ∀ g : PowerSeries ℚ, ∃ a b : Polynomial ℚ, b ≠ 0 ∧ (b : PowerSeries ℚ) * g = a := by
    intro g
    by_contra hg
    exact hcon ⟨g, fun a b hb h => hg ⟨a, b, hb, h⟩⟩
  have hP : Countable (Polynomial ℚ) := by
    have h := Polynomial.cardinalMk_le_max (R := ℚ)
    rw [Cardinal.mk_eq_aleph0 ℚ, max_self] at h
    exact Cardinal.mk_le_aleph0_iff.1 h
  have hc : (Set.univ : Set (PowerSeries ℚ)).Countable := by
    have : (Set.univ : Set (PowerSeries ℚ)) ⊆ ⋃ p : Polynomial ℚ × Polynomial ℚ,
        {g | p.2 ≠ 0 ∧ (p.2 : PowerSeries ℚ) * g = p.1} := by
      intro g _
      obtain ⟨a, b, hb, h⟩ := hcon g
      exact Set.mem_iUnion.2 ⟨(a, b), hb, h⟩
    refine Set.Countable.mono this (Set.countable_iUnion fun p => ?_)
    refine Set.Subsingleton.countable ?_
    intro x hx y hy
    have hne : (p.2 : PowerSeries ℚ) ≠ 0 := by
      simpa using hx.1
    exact mul_left_cancel₀ hne (hx.2.trans hy.2.symm)
  have e : PowerSeries ℚ ≃ (ℕ → ℚ) := ⟨fun f n => coeff n f, fun f => PowerSeries.mk f,
    fun f => by ext n; simp, fun f => by ext n; simp⟩
  have h3 : Countable (PowerSeries ℚ) := Set.countable_univ_iff.1 hc
  have h4 : Countable (ℕ → ℚ) := Function.Surjective.countable e.surjective
  have h1 := Cardinal.mk_le_aleph0_iff.2 h4
  have h2 : #(ℕ → ℚ) = 𝔠 := by
    rw [Cardinal.mk_pi]; simp
  rw [h2] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

end OMA.Aux_mo_350532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350532.main) := by
  intro h
  obtain ⟨g, hg⟩ := OMA.Aux_mo_350532.exists_irr
  have := h ℚ 2 !![1, -g; 0, 0] ?_ ![g, 1] ?_
  · have h1 := congrFun this 1
    simp at h1
  · intro v hv
    have h0 := congrFun hv 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have hv1 : v 1 = 0 := by
      by_contra hne
      refine hg (v 0) (v 1) hne ?_
      rw [mul_comm]
      linear_combination -h0
    have hv0 : v 0 = 0 := by
      rw [hv1] at h0
      simpa using h0
    funext i
    fin_cases i <;> simp [hv0, hv1]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
