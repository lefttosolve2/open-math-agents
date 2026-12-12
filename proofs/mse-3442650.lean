import OMAStatements.S_mse_3442650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3442650.main := by
  intro a ha
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  refine ⟨1 / (Real.sqrt a + Real.sqrt a), ?_⟩
  have hc : ContinuousAt (fun x : ℝ => 1 / (Real.sqrt x + Real.sqrt a)) a :=
    ContinuousAt.div continuousAt_const (Real.continuous_sqrt.continuousAt.add continuousAt_const) (add_pos hsa hsa).ne'
  refine Filter.Tendsto.congr' ?_ (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ x in nhdsWithin a {a}ᶜ, 0 < x ∧ x ≠ a :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha)).and self_mem_nhdsWithin
  filter_upwards [hev] with x hx
  obtain ⟨hx0, hxa⟩ := hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hpos : Real.sqrt x + Real.sqrt a ≠ 0 := (add_pos hsx hsa).ne'
  have hden : x - a = (Real.sqrt x - Real.sqrt a) * (Real.sqrt x + Real.sqrt a) := by
    have e1 := Real.sq_sqrt hx0.le
    have e2 := Real.sq_sqrt ha.le
    nlinarith
  have hne : Real.sqrt x - Real.sqrt a ≠ 0 := by
    intro h0
    apply hxa
    have : x - a = 0 := by rw [hden, h0, zero_mul]
    linarith
  show 1 / (Real.sqrt x + Real.sqrt a) = (Real.sqrt x - Real.sqrt a) / (x - a)
  rw [hden]
  first | (field_simp; done) | (field_simp; ring)
