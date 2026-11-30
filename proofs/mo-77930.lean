import OMAStatements.S_mo_77930

open NumberField Polynomial

lemma OMA.exists_pi {K : Type} [Field K] [NumberField K] (p : Ideal (𝓞 K)) [p.IsPrime]
    (hp0 : p ≠ ⊥) : ∃ x ∈ p, x ∉ p ^ 2 := by
  have hlt : p ^ 2 < p := by
    have := Ideal.pow_succ_lt_pow hp0 1
    simpa using this
  obtain ⟨x, hx, hx2⟩ := SetLike.exists_of_lt hlt
  exact ⟨x, hx, hx2⟩

lemma OMA.irr {K : Type} [Field K] [NumberField K] (p : Ideal (𝓞 K)) (hp : p.IsPrime)
    (x : 𝓞 K) (hx : x ∈ p) (hx2 : x ∉ p ^ 2) : Irreducible (X ^ 2 - C (x : K) : K[X]) := by
  rw [X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
  intro b hb
  have hbi : IsIntegral ℤ b := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    rw [hb]
    exact RingOfIntegers.isIntegral_coe x
  obtain ⟨β, rfl⟩ : ∃ β : 𝓞 K, (β : K) = b := ⟨⟨b, hbi⟩, rfl⟩
  have h2 : β ^ 2 = x := by
    apply RingOfIntegers.ext
    simpa using hb
  apply hx2
  rw [← h2]
  exact Ideal.pow_mem_pow (hp.mem_of_pow_mem 2 (h2 ▸ hx)) 2

lemma OMA.sup_eq {R : Type} [CommRing R] [IsDedekindDomain R] (p : Ideal R) [p.IsPrime]
    (hp0 : p ≠ ⊥) (x : R) (hx : x ∈ p) (hx2 : x ∉ p ^ 2) : Ideal.span {x} ⊔ p ^ 2 = p := by
  have := Ideal.eq_prime_pow_of_succ_lt_of_le (P := p) (I := Ideal.span {x} ⊔ p ^ 2) (i := 1) hp0
  simp only [pow_one] at this
  apply this
  · refine lt_of_le_of_ne le_sup_right ?_
    intro h
    apply hx2
    rw [h]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  · exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx) (Ideal.pow_le_self (by norm_num))

theorem OMA.solution : type_of% @OMA.S_mo_77930.main := by
  intro K _ _ p hp hp0
  haveI := hp
  obtain ⟨x, hx, hx2⟩ := OMA.exists_pi p hp0
  haveI : Fact (Irreducible (X ^ 2 - C (x : K) : K[X])) := ⟨OMA.irr p hp x hx hx2⟩
  have hmonic : (X ^ 2 - C (x : K) : K[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  haveI : Module.Finite K (AdjoinRoot (X ^ 2 - C (x : K) : K[X])) := hmonic.finite_adjoinRoot
  haveI : NumberField (AdjoinRoot (X ^ 2 - C (x : K) : K[X])) :=
    NumberField.of_module_finite K _
  refine ⟨AdjoinRoot (X ^ 2 - C (x : K) : K[X]), inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [(AdjoinRoot.powerBasis' hmonic).finrank]
    simp
  · have hα : (AdjoinRoot.root (X ^ 2 - C (x : K) : K[X])) ^ 2
        = algebraMap K (AdjoinRoot (X ^ 2 - C (x : K) : K[X])) x := by
      have := AdjoinRoot.eval₂_root (X ^ 2 - C (x : K) : K[X])
      simp at this
      rw [AdjoinRoot.algebraMap_eq]
      linear_combination this
    have hαi : IsIntegral ℤ (AdjoinRoot.root (X ^ 2 - C (x : K) : K[X])) := by
      apply IsIntegral.of_pow (n := 2) (by norm_num)
      rw [hα]
      exact (RingOfIntegers.isIntegral_coe x).algebraMap
    obtain ⟨a, haL⟩ : ∃ a : 𝓞 (AdjoinRoot (X ^ 2 - C (x : K) : K[X])),
        (a : AdjoinRoot (X ^ 2 - C (x : K) : K[X])) = AdjoinRoot.root _ := ⟨⟨_, hαi⟩, rfl⟩
    have ha : a ^ 2 = algebraMap (𝓞 K) (𝓞 (AdjoinRoot (X ^ 2 - C (x : K) : K[X]))) x := by
      apply RingOfIntegers.ext
      rw [← haL] at hα
      exact hα
    obtain ⟨P, hPp, hPo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 (AdjoinRoot (X ^ 2 - C (x : K) : K[X]))) p (by
        intro y hy
        rw [RingHom.mem_ker] at hy
        have h0 := FaithfulSMul.algebraMap_injective (𝓞 K)
          (𝓞 (AdjoinRoot (X ^ 2 - C (x : K) : K[X]))) (hy.trans (map_zero _).symm)
        rw [h0]
        exact zero_mem _)
    refine ⟨P, hPp, hPo, ?_⟩
    have hle : p.map (algebraMap (𝓞 K) (𝓞 (AdjoinRoot (X ^ 2 - C (x : K) : K[X])))) ≤ P :=
      Ideal.map_le_iff_le_comap.mpr hPo.ge
    conv_lhs => rw [← OMA.sup_eq p hp0 x hx hx2]
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_pow]
    refine sup_le ?_ (Ideal.pow_right_mono hle 2)
    rw [Ideal.span_singleton_le_iff_mem, ← ha]
    apply Ideal.pow_mem_pow
    apply hPp.mem_of_pow_mem 2
    rw [ha]
    exact hle (Ideal.mem_map_of_mem _ hx)
