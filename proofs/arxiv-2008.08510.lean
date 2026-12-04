import OMAStatements.S_arxiv_2008_08510
import Mathlib
theorem hq2aux_2008_key (b : ℝ) (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ioo 0 b))
    (hneg : ∀ x ∈ Set.Ioo 0 b, f x = 0 → deriv f x < 0)
    (x1 x2 : ℝ) (h1 : x1 ∈ Set.Ioo 0 b) (h2 : x2 ∈ Set.Ioo 0 b) (h12 : x1 < x2)
    (hf1 : f x1 = 0) (hf2 : f x2 = 0) : False := by
  -- f is negative just to the right of x1
  have hs1 := eventually_nhdsWithin_sign_eq_of_deriv_neg (hneg x1 h1 hf1) hf1
  obtain ⟨ε1, hε1, hball1⟩ := Metric.eventually_nhds_iff.1 hs1
  set δ := min ε1 (x2 - x1) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; have := lt_min hε1 (sub_pos.2 h12); linarith
  have hδle : δ < x2 - x1 := by
    rw [hδ]; have := min_le_right ε1 (x2 - x1); linarith
  have hfa : f (x1 + δ) < 0 := by
    have hd : dist (x1 + δ) x1 < ε1 := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos, hδ]
      have := min_le_left ε1 (x2 - x1); linarith
    have := hball1 hd
    rw [show x1 - (x1 + δ) = -δ by ring, sign_neg (show -δ < 0 by linarith)] at this
    exact sign_eq_neg_one_iff.1 this
  set a := x1 + δ with ha
  have hab : a < x2 := by rw [ha]; linarith
  have hIcc : Set.Icc a x2 ⊆ Set.Ioo 0 b := by
    intro x hx; exact ⟨by linarith [h1.1, hx.1], by linarith [h2.2, hx.2]⟩
  let S := {x | x ∈ Set.Icc a x2 ∧ 0 ≤ f x}
  have hScl : IsClosed S := by
    have := (hc.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    show IsClosed (Set.Icc a x2 ∩ f ⁻¹' Set.Ici 0)
    exact this
  have hSne : S.Nonempty := ⟨x2, ⟨⟨hab.le, le_rfl⟩, hf2.ge⟩⟩
  have hSbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set c := sInf S with hcdef
  have hcS : c ∈ S := hScl.csInf_mem hSne hSbdd
  have hcle : ∀ x ∈ S, c ≤ x := fun x hx => csInf_le hSbdd hx
  have hac : a < c := by
    rcases eq_or_lt_of_le hcS.1.1 with h | h
    · exfalso; have := hcS.2; rw [← h] at this; linarith
    · exact h
  have hcb : c ∈ Set.Ioo 0 b := hIcc hcS.1
  -- f is positive just to the left of c
  obtain ⟨ε, hε, hpos⟩ : ∃ ε > 0, ∀ x, c - ε < x → x < c → 0 < f x := by
    rcases eq_or_lt_of_le hcS.2 with h0 | hp
    · have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (hneg c hcb h0.symm) h0.symm
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hs
      refine ⟨ε, hε, fun x hx1 hx2 => ?_⟩
      have hd : dist x c < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have := hball hd
      rw [sign_pos (show (0 : ℝ) < c - x by linarith)] at this
      exact sign_eq_one_iff.1 this
    · have hca : ContinuousAt f c := hc.continuousAt (Ioo_mem_nhds hcb.1 hcb.2)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hca.eventually (lt_mem_nhds hp))
      refine ⟨ε, hε, fun x hx1 hx2 => hball ?_⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  set x := max a (c - ε / 2) with hx
  have hxc : x < c := max_lt hac (by linarith)
  have hxS : x ∈ S := ⟨⟨le_max_left _ _, by linarith [hcS.1.2]⟩,
    (hpos x (by rw [hx]; have := le_max_right a (c - ε / 2); linarith) hxc).le⟩
  linarith [hcle x hxS]

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf _ _ hex hneg
  have hc : ContinuousOn f (Set.Ioo 0 b) := hf.continuousOn
  obtain ⟨x0, hx0, hfx0⟩ := hex
  refine ⟨x0, ⟨hx0, hfx0⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  rcases lt_trichotomy y x0 with h | h | h
  · exact (hq2aux_2008_key b f hc hneg y x0 hy hx0 h hfy hfx0).elim
  · exact h
  · exact (hq2aux_2008_key b f hc hneg x0 y hx0 hy h hfx0 hfy).elim
