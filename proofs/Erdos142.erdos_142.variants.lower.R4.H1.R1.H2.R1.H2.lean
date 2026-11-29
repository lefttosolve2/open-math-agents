import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R1.H2 := by
  intro k N hk
  classical
  set S := (Finset.Icc 1 N).powerset.filter
    (fun t : Finset ℕ => (t : Set ℕ).IsAPOfLengthFree k) with hS
  have hne : S.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.empty_mem_powerset _, ?_⟩
    intro t ht hap
    have : t = ∅ := by simpa using ht
    subst this
    exact absurd hap (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)))
  obtain ⟨A, hA, hAeq⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [hS, Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨hsub, hfree⟩ := hA
  refine ⟨A, hsub, ?_, ?_⟩
  · unfold Finset.maxAPFreeCard
    rw [hAeq]
  · have key : (A ×ˢ Finset.range (N+1)).filter
        (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A) = A.image (fun a => (a, 0)) := by
      ext ⟨a, d⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hd⟩, hall⟩
        refine ⟨a, ha, rfl, ?_⟩
        by_contra hd0
        have hdpos : 0 < d := Nat.pos_of_ne_zero (Ne.symm hd0)
        have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
          intro x y hxy
          have := Nat.eq_of_mul_eq_mul_right hdpos (Nat.add_left_cancel hxy)
          exact this
        let T : Finset ℕ := (Finset.range k).image (fun n : ℕ => a + n * d)
        have hT : (T : Set ℕ) ⊆ A := by
          intro x hx
          simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
          obtain ⟨n, hn, rfl⟩ := hx
          exact hall n hn
        have hap : (T : Set ℕ).IsAPOfLength k := by
          refine ⟨a, d, ?_, ?_⟩
          · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
            simp only [T]
            rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
          · ext x
            simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
              Set.mem_ofPred_eq, smul_eq_mul, Nat.cast_lt]
            constructor
            · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
            · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
        have := hfree _ hT hap
        have : k ≤ 1 := by exact_mod_cast this
        omega
      · rintro ⟨b, hb, rfl, rfl⟩
        refine ⟨⟨hb, by omega⟩, fun i _ => by simpa using hb⟩
    rw [key, Finset.card_image_of_injective]
    intro x y h
    simpa using h
