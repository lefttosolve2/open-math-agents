import OMAStatements.S_mo_374137
import Mathlib

/-!
Dependence: c·w₁ + d·w₂ − a·w₃ − b·w₄ = 0 (and every wᵢ = 0 when a = b = c = d = 0), so the span has
dimension at most 3. If c ≠ 0 then w₂, w₃, w₄ are independent, and if d ≠ 0 then w₁, w₃, w₄ are
(using (a, b) ≠ 0), so the span has dimension at least 3.
-/

namespace OMA.P374137
open OMA.S_mo_374137

theorem dep (a b c d : ℂ) : ¬ LinearIndependent ℂ (w a b c d) := by
  by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
    intro h
    apply h.ne_zero 0
    funext j
    fin_cases j <;> simp [w]
  · rw [Fintype.not_linearIndependent_iff]
    refine ⟨![c, d, -a, -b], ?_, ?_⟩
    · funext j
      fin_cases j <;> simp [w, Fin.sum_univ_four] <;> ring
    · by_contra hc
      push Not at hc
      apply h0
      have h0' := hc 0
      have h1 := hc 1
      have h2 := hc 2
      have h3 := hc 3
      simp at h0' h1 h2 h3
      exact ⟨h2, h3, h0', h1⟩

theorem lower (a b c d : ℂ) (f : Fin 3 → Fin 4) (h : LinearIndependent ℂ (w a b c d ∘ f)) :
    3 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) := by
  have h1 := linearIndependent_iff_card_eq_finrank_span.1 h
  have h2 : Submodule.span ℂ (Set.range (w a b c d ∘ f)) ≤ Submodule.span ℂ (Set.range (w a b c d)) :=
    Submodule.span_mono (Set.range_comp_subset_range _ _)
  have := Submodule.finrank_mono h2
  unfold Set.finrank at h1
  simp only [Fintype.card_fin] at h1
  omega

theorem ind_c (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hc : c ≠ 0) :
    LinearIndependent ℂ (w a b c d ∘ ![1, 2, 3]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e2 := congrFun hg 2
  have e3 := congrFun hg 3
  simp [Fin.sum_univ_three, w] at e0 e1 e2 e3
  have g1 : g 1 = 0 := by tauto
  have g2 : g 2 = 0 := by tauto
  simp [g1, g2] at e2 e3
  have g0 : g 0 = 0 := by tauto
  intro i
  fin_cases i <;> simp [g0, g1, g2]

theorem ind_d (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hd : d ≠ 0) :
    LinearIndependent ℂ (w a b c d ∘ ![0, 2, 3]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e2 := congrFun hg 2
  have e3 := congrFun hg 3
  simp [Fin.sum_univ_three, w] at e0 e1 e2 e3
  have g1 : g 1 = 0 := by tauto
  have g2 : g 2 = 0 := by tauto
  simp [g1, g2] at e0 e1
  have g0 : g 0 = 0 := by tauto
  intro i
  fin_cases i <;> simp [g0, g1, g2]

theorem upper (a b c d : ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) ≤ 3 := by
  have h1 := finrank_range_le_card (R := ℂ) (w a b c d)
  have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) ≠ 4 := by
    intro h
    apply dep a b c d
    rw [linearIndependent_iff_card_eq_finrank_span]
    unfold Set.finrank
    rw [h]
    simp
  unfold Set.finrank at h1
  simp only [Fintype.card_fin] at h1
  omega

end OMA.P374137

open OMA.P374137 in
theorem OMA.solution : type_of% @OMA.S_mo_374137.main := by
  intro a b c d
  refine ⟨dep a b c d, fun hab hcd => le_antisymm (upper a b c d) ?_⟩
  by_cases hc : c = 0
  · have hd : d ≠ 0 := fun hd => hcd ⟨hc, hd⟩
    exact lower a b c d _ (ind_d a b c d hab hd)
  · exact lower a b c d _ (ind_c a b c d hab hc)
