import OMAStatements.S_arxiv_2307_00416

namespace OMA.P_arxiv_2307_00416

open OMA.S_arxiv_2307_00416

private lemma localThickness_le_thickness {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (P : {P : Ideal R // P.IsMaximal}) :
    localThickness I P ≤ thickness I := by
  classical
  let _ : P.val.IsPrime := P.property.isPrime
  let f : R →+* Localization.AtPrime P.val := algebraMap R (Localization.AtPrime P.val)
  change Nat.find _ ≤ thickness I
  apply Nat.find_min'
  have hrad : (I.map f).radical = I.radical.map f := by
    apply le_antisymm
    · intro x hx
      obtain ⟨m, hm⟩ := hx
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.val.primeCompl x
      have hpow : IsLocalization.mk' (Localization.AtPrime P.val) (r ^ m) (s ^ m) ∈ I.map f := by
        simpa [IsLocalization.mk'_pow] using hm
      rw [IsLocalization.mem_map_algebraMap_iff P.val.primeCompl (Localization.AtPrime P.val)] at hpow
      obtain ⟨⟨⟨i, hiI⟩, t⟩, htr⟩ := hpow
      dsimp only at htr
      have hmul_eq : IsLocalization.mk' (Localization.AtPrime P.val) (r ^ m) (s ^ m) =
          IsLocalization.mk' (Localization.AtPrime P.val) i t := by
        rw [IsLocalization.eq_mk'_iff_mul_eq]
        exact htr
      rw [IsLocalization.mk'_eq_iff_eq] at hmul_eq
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists P.val.primeCompl (Localization.AtPrime P.val)).mp
        hmul_eq
      have hmemI : ((u : R) * (t : R)) * r ^ m ∈ I := by
        have h1 : (u : R) * ((t : R) * r ^ m) = (u : R) * ((s ^ m : P.val.primeCompl) * i) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hu
        rw [mul_assoc, h1]
        exact Ideal.mul_mem_left I _ (Ideal.mul_mem_left I _ hiI)
      have hrad_mem : ((u : R) * (t : R)) * r ∈ I.radical := by
        rcases m with _ | m
        · refine ⟨1, ?_⟩
          simp only [pow_zero, mul_one] at hmemI
          rw [pow_one]
          exact Ideal.mul_mem_right r I hmemI
        · refine ⟨m + 1, ?_⟩
          rw [mul_pow]
          have : ((u : R) * (t : R)) ^ (m + 1) * r ^ (m + 1) =
              ((u : R) * (t : R)) ^ m * (((u : R) * (t : R)) * r ^ (m + 1)) := by ring
          rw [this]
          exact Ideal.mul_mem_left I _ hmemI
      have heq : IsLocalization.mk' (Localization.AtPrime P.val) r s =
          IsLocalization.mk' (Localization.AtPrime P.val) (((u : R) * (t : R)) * r) (u * t * s) := by
        rw [IsLocalization.mk'_eq_iff_eq]
        simp only [Submonoid.coe_mul]
        congr 1
        ring
      dsimp only
      rw [heq, IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f hrad_mem)
    · rw [Ideal.map_le_iff_le_comap]
      intro r ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [← map_pow]
      exact Ideal.mem_map_of_mem f hm
  rw [hrad, ← Ideal.map_pow]
  exact Ideal.map_mono (Nat.find_spec (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing))

theorem solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  classical
  intro R _ _ I
  have hbdd : BddAbove (Set.range (localThickness I)) :=
    ⟨thickness I, by rintro _ ⟨P, rfl⟩; exact localThickness_le_thickness I P⟩
  apply le_antisymm
  · -- thickness I ≤ ⨆ P, localThickness I P
    change Nat.find _ ≤ _
    apply Nat.find_min'
    set N := ⨆ P : {P : Ideal R // P.IsMaximal}, localThickness I P
    intro x hx
    by_contra hxI
    let J : Ideal R := I.colon (Ideal.span {x})
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ J := by rw [htop]; trivial
      have h1x : (1 : R) • x ∈ I := (Submodule.mem_colon.mp h1) x (Ideal.subset_span rfl)
      rw [one_smul] at h1x
      exact hxI h1x
    obtain ⟨P, hP_max, hJP⟩ := Ideal.exists_le_maximal J hJ_ne_top
    let _ : P.IsPrime := hP_max.isPrime
    let f : R →+* Localization.AtPrime P := algebraMap R (Localization.AtPrime P)
    have hN_ge : localThickness I ⟨P, hP_max⟩ ≤ N := le_ciSup hbdd ⟨P, hP_max⟩
    have hloc_spec : (I.map f).radical ^ (localThickness I ⟨P, hP_max⟩) ≤ I.map f :=
      Nat.find_spec ((I.map f).exists_radical_pow_le_of_fg (I.map f).radical.fg_of_isNoetherianRing)
    have hN_pow : (I.map f).radical ^ N ≤ I.map f :=
      (Ideal.pow_le_pow_right hN_ge).trans hloc_spec
    have hrad_le : I.radical.map f ≤ (I.map f).radical := by
      rw [Ideal.map_le_iff_le_comap]
      intro r ⟨m, hm⟩
      exact ⟨m, by rw [← map_pow]; exact Ideal.mem_map_of_mem f hm⟩
    have hpow_mono : (I.radical.map f) ^ N ≤ (I.map f).radical ^ N := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact Ideal.mul_mono ih hrad_le
    have hfx : f x ∈ I.map f := by
      apply hN_pow
      apply hpow_mono
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem f hx
    rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P)] at hfx
    obtain ⟨⟨⟨r, hrI⟩, ⟨s, hs⟩⟩, hsr⟩ := hfx
    dsimp only at hsr
    have hsr' : algebraMap R (Localization.AtPrime P) (x * s) = algebraMap R (Localization.AtPrime P) r := by
      simpa [f, map_mul] using hsr
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hsr'
    have hts : (t : R) * s * x ∈ I := by
      have : (t : R) * s * x = (t : R) * r := by
        have h1 : (t : R) * (x * s) = (t : R) * r := ht
        linear_combination h1
      rw [this]
      exact Ideal.mul_mem_left I _ hrI
    have hts_mem : (t : R) * s ∈ J := by
      rw [Submodule.mem_colon]
      intro y hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      have : ((t : R) * s) • (x * c) = c * ((t : R) * s * x) := by
        rw [smul_eq_mul]; ring
      rw [this]
      exact Ideal.mul_mem_left I c hts
    have hts_P : (t : R) * s ∈ P := hJP hts_mem
    have hts_notP : (t : R) * s ∉ P := P.primeCompl.mul_mem t.property hs
    exact hts_notP hts_P
  · by_cases hne : Nonempty {P : Ideal R // P.IsMaximal}
    · exact ciSup_le fun P => localThickness_le_thickness I P
    · rw [not_nonempty_iff] at hne
      simp

end OMA.P_arxiv_2307_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main :=
  OMA.P_arxiv_2307_00416.solution
