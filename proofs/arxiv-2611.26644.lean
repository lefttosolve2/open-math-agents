import OMAStatements.S_arxiv_2611_26644

open HahnSeries OMA.S_arxiv_2611_26644

private theorem leadingCoeff_add_of_same_order {F : Subfield ℂ}
    {x y : HahnSeries ℚ F} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x.orderTop = y.orderTop) (hn : x.leadingCoeff + y.leadingCoeff ≠ 0) :
    (x + y).leadingCoeff = x.leadingCoeff + y.leadingCoeff := by
  have hord : x.order = y.order := by
    simpa only [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hy, WithTop.coe_inj] using he
  have hcoeff : (x + y).coeff x.order = x.leadingCoeff + y.leadingCoeff := by
    conv_lhs => rw [coeff_add]
    rw [← leadingCoeff_eq, hord, ← leadingCoeff_eq]
  have hle : (x + y).orderTop ≤ x.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero hx]
    exact orderTop_le_of_coeff_ne_zero (hcoeff ▸ hn)
  have hge : x.orderTop ≤ (x + y).orderTop := by
    simpa [← he] using (min_orderTop_le_orderTop_add (x := x) (y := y))
  have hn' : x + y ≠ 0 := ne_zero_of_coeff_ne_zero (hcoeff ▸ hn)
  have ho : (x + y).order = x.order := by
    simpa only [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hn', WithTop.coe_inj] using hle.antisymm hge
  rwa [leadingCoeff_eq, ho]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26644.main := by
  intro F e S hS hconst hlow
  let P : Set ℂ := {z | (e z).leadingCoeff ∈ S}
  change Cone P ∧ _
  obtain ⟨h₀, h₁, hadd, hmul, hpoint⟩ := hS
  have hP : Cone P := by
    refine ⟨by simpa [P] using h₀, by simpa [P, leadingCoeff_one] using h₁, ?_, ?_, ?_⟩
    · intro a b ha hb
      change (e a).leadingCoeff ∈ S at ha
      change (e b).leadingCoeff ∈ S at hb
      change (e (a + b)).leadingCoeff ∈ S
      by_cases ha0 : a = 0
      · simpa [ha0] using hb
      by_cases hb0 : b = 0
      · simpa [hb0] using ha
      rw [map_add]
      rcases lt_trichotomy (e a).orderTop (e b).orderTop with h | h | h
      · simpa [leadingCoeff_add_eq_left h] using ha
      · have hn : (e a).leadingCoeff + (e b).leadingCoeff ≠ 0 := by
          intro hzero
          have hneg : -(e a).leadingCoeff = (e b).leadingCoeff := neg_eq_of_add_eq_zero_right hzero
          have hz := hpoint ha (hneg ▸ hb)
          exact ha0 (e.injective (by simpa using leadingCoeff_eq_zero.mp hz))
        rw [leadingCoeff_add_of_same_order ((map_ne_zero e).2 ha0) ((map_ne_zero e).2 hb0) h hn]
        exact hadd ha hb
      · simpa [leadingCoeff_add_eq_right h] using hb
    · intro a b ha hb
      change (e (a * b)).leadingCoeff ∈ S
      rw [map_mul, leadingCoeff_mul]
      exact hmul ha hb
    · intro a ha hb
      change (e (-a)).leadingCoeff ∈ S at hb
      rw [map_neg, leadingCoeff_neg] at hb
      have hz := hpoint ha hb
      exact e.injective (by simpa using leadingCoeff_eq_zero.mp hz)
  refine ⟨hP, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · exact ⟨0, hP.1, 0, hP.1, by simp [hz]⟩
    obtain ⟨w, hw, hc⟩ := hlow (e z).order
    rw [order_eq_orderTop_of_ne_zero ((map_ne_zero e).2 hz)] at hw
    refine ⟨z + w, ?_, w, ?_, by simp⟩
    · change (e (z + w)).leadingCoeff ∈ S
      rw [map_add, leadingCoeff_add_eq_right hw, hc]
      exact h₁
    · change (e w).leadingCoeff ∈ S
      rwa [hc]
  · intro a
    change (e a).leadingCoeff ∈ S ↔ _
    rw [hconst, leadingCoeff_of_single]
  · have hnot : (-1 : ℂ) ∉ P := fun hh => one_ne_zero (hP.2.2.2.2 hP.2.1 hh)
    refine ⟨Complex.I, ?_, ?_⟩
    · intro h
      exact hnot (by simpa [Complex.I_mul_I] using hP.2.2.2.1 h h)
    · intro h
      exact hnot (by simpa [Complex.I_mul_I] using hP.2.2.2.1 h h)
