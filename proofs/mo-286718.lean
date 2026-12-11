import OMAStatements.S_mo_286718

open OMA.S_mo_286718 MeasureTheory
open scoped BigOperators

private lemma norm1_eq (a b : Bool) :
    (normalized a b).1 = (bit (a || b) + bit a - bit b) / 2 := by
  cases a <;> cases b <;> norm_num [normalized, bit]

private lemma norm2_eq (a b : Bool) :
    (normalized a b).2 = (bit (a || b) - bit a + bit b) / 2 := by
  cases a <;> cases b <;> norm_num [normalized, bit]

private lemma bit_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → Bool) (hf : Measurable f) :
    Integrable (fun y => bit (f y)) μ := by
  have hm : Measurable (fun y => bit (f y)) :=
    (measurable_of_countable bit).comp hf
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => ?_)
  cases f y <;> norm_num [bit]

theorem OMA.solution : type_of% @OMA.S_mo_286718.main := by
  constructor
  · intro X _ μ _ m x H ε hmeas hH hOR h hh k hk
    have hhk : (fun y => h y || k y) ∈ orClosure H := ⟨h, hh, k, hk, rfl⟩
    have hmh : Measurable h := hmeas h hh
    have hmk : Measurable k := hmeas k hk
    have hmhk : Measurable (fun y => h y || k y) := by
      have : (fun y => h y || k y) = (fun p : Bool × Bool => p.1 || p.2) ∘ (fun y => (h y, k y)) := rfl
      rw [this]
      exact (measurable_of_countable _).comp (hmh.prodMk hmk)
    have ih : Integrable (fun y => bit (h y)) μ := bit_integrable μ h hmh
    have ik : Integrable (fun y => bit (k y)) μ := bit_integrable μ k hmk
    have ihk : Integrable (fun y => bit (h y || k y)) μ := bit_integrable μ _ hmhk
    have ihk_add : Integrable (fun y => bit (h y || k y) + bit (h y)) μ := ihk.add ih
    have ihk_sub : Integrable (fun y => bit (h y || k y) - bit (h y)) μ := ihk.sub ih
    set S : ℝ := deviation μ x (fun y => bit (h y || k y))
    set dh : ℝ := deviation μ x (fun y => bit (h y))
    set dk : ℝ := deviation μ x (fun y => bit (k y))
    have hdev1 : deviation μ x (fun y => (normalized (h y) (k y)).1) = (S + (dh - dk)) / 2 := by
      have hfun : (fun y => (normalized (h y) (k y)).1) =
          fun y => (bit (h y || k y) + bit (h y) - bit (k y)) / 2 := by
        funext y; exact norm1_eq (h y) (k y)
      rw [hfun]
      dsimp only [deviation, S, dh, dk]
      rw [integral_div, integral_sub ihk_add ik, integral_add ihk ih,
        ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hdev2 : deviation μ x (fun y => (normalized (h y) (k y)).2) = (S - (dh - dk)) / 2 := by
      have hfun : (fun y => (normalized (h y) (k y)).2) =
          fun y => (bit (h y || k y) - bit (h y) + bit (k y)) / 2 := by
        funext y; exact norm2_eq (h y) (k y)
      rw [hfun]
      dsimp only [deviation, S, dh, dk]
      rw [integral_div, integral_add ihk_sub ik, integral_sub ihk ih,
        ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hdev1, hdev2]
    have hS : |S| < ε := hOR _ hhk
    have hdh : |dh| < ε / 2 := hH h hh
    have hdk : |dk| < ε / 2 := hH k hk
    rw [abs_lt] at hS hdh hdk
    rw [abs_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rcases abs_cases (S + (dh - dk)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (S - (dh - dk)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] <;> linarith
  · intro X m H x d hvc
    classical
    have hsub : traces (orClosure H) x ⊆ ((traces H x) ×ˢ (traces H x)).image (fun p => p.1 ∪ p.2) := by
      intro t ht
      rw [traces, Finset.mem_filter] at ht
      rcases ht.2 with ⟨w, ⟨f, hf, g, hg, rfl⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨(trace x f, trace x g), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, rfl⟩⟩
      · ext i
        simp [trace, Bool.or_eq_true]
    have hcard_or : (traces (orClosure H) x).card ≤ (traces H x).card ^ 2 := by
      calc (traces (orClosure H) x).card
          ≤ (((traces H x) ×ˢ (traces H x)).image (fun p => p.1 ∪ p.2)).card := Finset.card_le_card hsub
        _ ≤ ((traces H x) ×ˢ (traces H x)).card := Finset.card_image_le
        _ = (traces H x).card * (traces H x).card := Finset.card_product _ _
        _ = (traces H x).card ^ 2 := (sq _).symm
    have hshat : (traces H x).shatterer ⊆
        (Finset.Iic d).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin m))) := by
      intro s hs
      have hcard_le : s.card ≤ d := by
        have h1 : s.card ≤ (traces H x).vcDim :=
          Finset.le_sup (f := Finset.card) hs
        exact h1.trans hvc
      exact Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_Iic.mpr hcard_le,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, rfl⟩⟩
    have hbound : (traces H x).card ≤ ∑ k ∈ Finset.Iic d, m.choose k := by
      calc (traces H x).card
          ≤ (traces H x).shatterer.card := Finset.card_le_card_shatterer _
        _ ≤ ((Finset.Iic d).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin m)))).card :=
            Finset.card_le_card hshat
        _ ≤ ∑ k ∈ Finset.Iic d, (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card :=
            Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.Iic d, m.choose k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact hcard_or.trans (Nat.pow_le_pow_left hbound 2)
