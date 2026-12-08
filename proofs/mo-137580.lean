import OMAStatements.S_mo_137580
import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_137580.main := by
  intro k R _ _ _ X f U n hn b t s hs
  constructor
  · rintro ⟨a, ha, -⟩
    exact ⟨t ≫ a, by show (t ≫ a) ≫ U.ι = t ≫ s; rw [Category.assoc, ha],
      fun a' h => (cancel_mono U.ι).mp (by rw [h, Category.assoc, ha])⟩
  · rintro ⟨a', ha', -⟩
    have hrange : Set.range s ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      let p' : PrimeSpectrum (PowerSeries R) := p
      obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p'.asIdeal p'.isPrime.ne_top
      let mpt0 : PrimeSpectrum (PowerSeries R) := ⟨M, hM.isPrime⟩
      let mpt : Spec (CommRingCat.of (PowerSeries R)) := mpt0
      have hX : (PowerSeries.X : PowerSeries R) ∈ M := by
        by_contra hXM
        obtain ⟨y, c, hc, hyc⟩ := hM.exists_inv hXM
        exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hc
          (PowerSeries.isUnit_iff_constantCoeff.2 (by simp [eq_sub_of_add_eq' hyc])))
      obtain ⟨q, hq⟩ : mpt0 ∈ Set.range (PrimeSpectrum.comap
          (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R) ^ n}))) := by
        rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
          PrimeSpectrum.mem_zeroLocus, Ideal.mk_ker]
        exact (Ideal.span_singleton_le_iff_mem _).2 (M.pow_mem_of_mem hX n hn)
      refine (((PrimeSpectrum.le_iff_specializes p' mpt0).mp hpM).map
        s.continuous).mem_open U.isOpen ?_
      have h1 : (t ≫ s) q = s mpt := by
        show s (t q) = s mpt
        congr 1
      show s mpt ∈ (U : Set X)
      rw [← h1, ← ha']
      exact (a' q).2
    refine ⟨IsOpenImmersion.lift U.ι s hrange, IsOpenImmersion.lift_fac _ _ _,
      fun a h => (cancel_mono U.ι).mp (by rw [h, IsOpenImmersion.lift_fac])⟩
