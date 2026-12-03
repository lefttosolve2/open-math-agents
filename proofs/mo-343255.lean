import OMAStatements.S_mo_343255
import Mathlib

noncomputable def OMA_D343 (x : Fin 3 → ℝ) (m : Fin 3) : ℝ := max 0 (2 * x m - 1)

lemma OMA_D343_nonneg (x : Fin 3 → ℝ) (m : Fin 3) : 0 ≤ OMA_D343 x m := le_max_left _ _

lemma OMA_D343_sum_le (x : stdSimplex ℝ (Fin 3)) : ∑ k, OMA_D343 x.1 k ≤ 1 := by
  have h1 := x.2.2
  have h0 := x.2.1
  rw [Fin.sum_univ_three] at h1 ⊢
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  simp only [OMA_D343]
  rcases le_total 0 (2 * x.1 0 - 1) with c0 | c0 <;>
  rcases le_total 0 (2 * x.1 1 - 1) with c1 | c1 <;>
  rcases le_total 0 (2 * x.1 2 - 1) with c2 | c2 <;>
  simp only [max_eq_left, max_eq_right, c0, c1, c2] <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro h
  apply h 3
  let g : stdSimplex ℝ (Fin 3) → stdSimplex ℝ (Fin 3) := fun x =>
    ⟨fun m => OMA_D343 x.1 m + (1 - ∑ k, OMA_D343 x.1 k) / 3, by
      refine ⟨fun m => ?_, ?_⟩
      · have := OMA_D343_sum_le x
        have := OMA_D343_nonneg x.1 m
        linarith
      · rw [Finset.sum_add_distrib]
        simp
        ring⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro m
    have hc : ∀ k : Fin 3, Continuous (fun x : stdSimplex ℝ (Fin 3) => OMA_D343 x.1 k) := by
      intro k
      unfold OMA_D343
      exact continuous_const.max ((continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).sub continuous_const)
    exact (hc m).add ((continuous_const.sub (continuous_finsetSum _ (fun k _ => hc k))).div_const _)
  · intro i x hx
    apply Subtype.ext
    funext m
    simp only [g, hx]
    fin_cases i <;> fin_cases m <;> simp [OMA_D343, Fin.sum_univ_three, Pi.single_apply] <;> norm_num
  · intro hs
    obtain ⟨x, hx⟩ := hs ⟨![1/2, 1/2, 0], by
      refine ⟨fun m => ?_, ?_⟩
      · fin_cases m <;> simp <;> norm_num
      · simp [Fin.sum_univ_three]; norm_num⟩
    have e0 := congrArg (fun p => p.1 0) hx
    have e1 := congrArg (fun p => p.1 1) hx
    have e2 := congrArg (fun p => p.1 2) hx
    simp only [g, Fin.sum_univ_three] at e0 e1 e2
    simp at e0 e1 e2
    have h1 := x.2.2
    have h0 := x.2.1
    rw [Fin.sum_univ_three] at h1
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    simp only [OMA_D343] at e0 e1 e2
    rcases le_total 0 (2 * x.1 0 - 1) with c0 | c0 <;>
    rcases le_total 0 (2 * x.1 1 - 1) with c1 | c1 <;>
    rcases le_total 0 (2 * x.1 2 - 1) with c2 | c2 <;>
    simp only [max_eq_left, max_eq_right, c0, c1, c2] at e0 e1 e2 <;> linarith
  · intro i j x y _ hy
    funext m
    simp only [g, hy, Function.comp_apply]
    have hsum : ∑ k, OMA_D343 (x.1 ∘ Equiv.swap i j) k = ∑ k, OMA_D343 x.1 k :=
      Equiv.sum_comp (Equiv.swap i j) (fun k => OMA_D343 x.1 k)
    rw [hsum]
    rfl

