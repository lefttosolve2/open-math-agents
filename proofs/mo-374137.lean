import OMAStatements.S_mo_374137
import Mathlib

open OMA.S_mo_374137

namespace HV18r

lemma fin3 {W : Fin 4 → Fin 4 → ℂ} (T : Fin 3 → Fin 4 → ℂ) (hT : LinearIndependent ℂ T)
    (hTW : ∀ j, ∃ i, T j = W i) (hWT : ∀ i, W i ∈ Submodule.span ℂ (Set.range T)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range W)) = 3 := by
  have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range T)) = 3 := by
    rw [finrank_span_eq_card hT, Fintype.card_fin]
  apply le_antisymm
  · rw [← h3]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hWT i
  · rw [← h3]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hTW j
    exact ⟨i, hi.symm⟩

lemma li3 {u v x : Fin 4 → ℂ}
    (h : ∀ p q r : ℂ, p • u + q • v + r • x = 0 → p = 0 ∧ q = 0 ∧ r = 0) :
    LinearIndependent ℂ ![u, v, x] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
  intro i; fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

lemma w0 (a b c d : ℂ) : w a b c d 0 = ![a, b, 0, 0] := rfl
lemma w1 (a b c d : ℂ) : w a b c d 1 = ![0, 0, a, b] := rfl
lemma w2 (a b c d : ℂ) : w a b c d 2 = ![c, 0, d, 0] := rfl
lemma w3 (a b c d : ℂ) : w a b c d 3 = ![0, c, 0, d] := rfl

lemma rel (a b c d : ℂ) :
    b • w a b c d 3 = c • w a b c d 0 + d • w a b c d 1 - a • w a b c d 2 := by
  rw [w0, w1, w2, w3]
  funext j; fin_cases j <;> simp <;> ring

end HV18r

open HV18r in
theorem OMA.solution : type_of% @OMA.S_mo_374137.main := by
  intro a b c d
  constructor
  · intro hli
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
      apply hli.ne_zero 0
      rw [w0]; funext j; fin_cases j <;> rfl
    · rw [Fintype.linearIndependent_iff] at hli
      have hsum : ∑ i, (![c, d, -a, -b] : Fin 4 → ℂ) i • w a b c d i = 0 := by
        rw [Fin.sum_univ_four, w0, w1, w2, w3]
        funext j; fin_cases j <;> simp <;> ring
      have hz := hli _ hsum
      apply h0
      have h1 := hz 0; have h2 := hz 1; have h3 := hz 2; have h4 := hz 3
      simp at h1 h2 h3 h4
      exact ⟨h3, h4, h1, h2⟩
  · intro hab hcd
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := fun ha => hab ⟨ha, rfl⟩
      refine fin3 ![w a 0 c d 0, w a 0 c d 1, w a 0 c d 3] (li3 ?_) ?_ ?_
      · intro p q r h
        rw [w0, w1, w3] at h
        have e1 := congrFun h 0; have e2 := congrFun h 1
        have e3 := congrFun h 2; have e4 := congrFun h 3
        simp at e1 e2 e3 e4
        have hp : p = 0 := e1.resolve_right ha
        subst hp
        have hq : q = 0 := e3.resolve_right ha
        subst hq
        refine ⟨rfl, rfl, ?_⟩
        by_contra hr
        exact hcd ⟨e2.resolve_left hr, e4.resolve_left hr⟩
      · intro j; fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
      · have hmem : ∀ j : Fin 3, (![w a 0 c d 0, w a 0 c d 1, w a 0 c d 3] : Fin 3 → _) j ∈
            Submodule.span ℂ (Set.range ![w a 0 c d 0, w a 0 c d 1, w a 0 c d 3]) :=
          fun j => Submodule.subset_span ⟨j, rfl⟩
        intro i; fin_cases i
        · exact hmem 0
        · exact hmem 1
        · have e : w a 0 c d 2 = a⁻¹ • (c • w a 0 c d 0 + d • w a 0 c d 1) := by
            have := rel a 0 c d
            rw [zero_smul, eq_comm, sub_eq_zero] at this
            rw [this, smul_smul, inv_mul_cancel₀ ha, one_smul]
          show w a 0 c d 2 ∈ _
          rw [e]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0))
            (Submodule.smul_mem _ _ (hmem 1)))
        · exact hmem 2
    · refine fin3 ![w a b c d 0, w a b c d 1, w a b c d 2] (li3 ?_) ?_ ?_
      · intro p q r h
        rw [w0, w1, w2] at h
        have e1 := congrFun h 0; have e2 := congrFun h 1
        have e3 := congrFun h 2; have e4 := congrFun h 3
        simp at e1 e2 e3 e4
        have hp : p = 0 := e2.resolve_right hb
        have hq : q = 0 := e4.resolve_right hb
        subst hp hq
        simp at e1 e3
        refine ⟨rfl, rfl, ?_⟩
        by_contra hr
        exact hcd ⟨e1.resolve_left hr, e3.resolve_left hr⟩
      · intro j; fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · have hmem : ∀ j : Fin 3, (![w a b c d 0, w a b c d 1, w a b c d 2] : Fin 3 → _) j ∈
            Submodule.span ℂ (Set.range ![w a b c d 0, w a b c d 1, w a b c d 2]) :=
          fun j => Submodule.subset_span ⟨j, rfl⟩
        intro i; fin_cases i
        · exact hmem 0
        · exact hmem 1
        · exact hmem 2
        · have e : w a b c d 3 = b⁻¹ • (c • w a b c d 0 + d • w a b c d 1 - a • w a b c d 2) := by
            rw [← rel, smul_smul, inv_mul_cancel₀ hb, one_smul]
          show w a b c d 3 ∈ _
          rw [e]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
            (Submodule.smul_mem _ _ (hmem 2)))
