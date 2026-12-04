import OMAStatements.S_mo_137580

open OMA.S_mo_137580
open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_137580.main := by
  intro k R _ _ _ X f U n hn b t s hs
  constructor
  · rintro ⟨a, ha, _⟩
    refine ⟨t ≫ a, ?_, ?_⟩
    · change (t ≫ a) ≫ U.ι = t ≫ s
      rw [Category.assoc, ha]
    · intro a' ha'
      exact (cancel_mono U.ι).mp (ha'.trans (by rw [Category.assoc, ha]))
  · rintro ⟨a, ha, _⟩
    have hRange : Set.range s ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      change PrimeSpectrum (PowerSeries R) at p
      obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
      let m : PrimeSpectrum (PowerSeries R) := ⟨M, hM.isPrime⟩
      have hXm : (PowerSeries.X : PowerSeries R) ∈ M := by
        have hX : (PowerSeries.X : PowerSeries R) ∈ (⊥ : Ideal (PowerSeries R)).jacobson := by
          apply Ideal.mem_jacobson_bot.mpr
          intro y
          apply PowerSeries.isUnit_iff_constantCoeff.mpr
          simp
        have hle : (⊥ : Ideal (PowerSeries R)).jacobson ≤ M := by
          first
          | exact sInf_le ⟨bot_le, hM⟩
          | exact sInf_le ⟨hM, bot_le⟩
          | exact?
        exact hle hX
      let I := Ideal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R))
      let g := Ideal.Quotient.mk I
      have hIM : I ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (M.pow_mem_of_mem hXm n hn))
      have hg : RingHom.ker g = I := Ideal.mk_ker
      have hq : (Ideal.map g M).IsPrime := by
        let _ : M.IsPrime := hM.isPrime
        exact Ideal.map_isPrime_of_surjective (f := g) Ideal.Quotient.mk_surjective
          (hg.symm ▸ hIM)
      let q : PrimeSpectrum (PowerSeries R ⧸ I) := ⟨Ideal.map g M, hq⟩
      have htm : t q = m := by
        change PrimeSpectrum.comap g q = m
        apply PrimeSpectrum.ext
        change Ideal.comap g (Ideal.map g M) = M
        rw [Ideal.comap_map_of_surjective g Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, hg,
          sup_eq_left.mpr hIM]
      have hmU : s m ∈ U := by
        have heq : s m = U.ι (a q) := calc
          s m = s (t q) := congrArg (fun z => s z) htm.symm
          _ = (t ≫ s) q := (Scheme.Hom.comp_apply t s q).symm
          _ = (a ≫ U.ι) q := congrArg (fun z => z q) ha.symm
          _ = U.ι (a q) := Scheme.Hom.comp_apply a U.ι q
        have hmem : U.ι (a q) ∈ Set.range U.ι := ⟨a q, rfl⟩
        rw [Scheme.Opens.range_ι] at hmem
        exact heq.symm ▸ hmem
      have hpm : p ⤳ m := (PrimeSpectrum.le_iff_specializes p m).mp hpM
      exact hpm.mem_open (U.isOpen.preimage s.continuous) hmU
    refine ⟨IsOpenImmersion.lift U.ι s hRange, IsOpenImmersion.lift_fac U.ι s hRange, ?_⟩
    intro a' ha'
    exact (cancel_mono U.ι).mp (ha'.trans (IsOpenImmersion.lift_fac U.ι s hRange).symm)
