import OMAStatements.S_mo_330176

open Ideal Topology

theorem mo330176_map_lt {A : Type} [CommRing A] {p I J : Ideal A} (hpI : p ≤ I) (h : I < J) :
    I.map (Ideal.Quotient.mk p) < J.map (Ideal.Quotient.mk p) := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun he => h.ne ?_
  have h2 := congrArg (Ideal.comap (Ideal.Quotient.mk p)) he
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h2
  have hk : Ideal.comap (Ideal.Quotient.mk p) ⊥ = p := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [hk, sup_eq_left.mpr hpI, sup_eq_left.mpr (hpI.trans h.le)] at h2
  exact h2

theorem mo330176_interval {A : Type} [CommRing A] [IsNoetherianRing A] (p q r : Ideal A)
    [hp : p.IsPrime] [hq : q.IsPrime] [hr : r.IsPrime] (hpq : p < q) (hqr : q < r) :
    {P : Ideal A | P.IsPrime ∧ p < P ∧ P < r}.Infinite := by
  classical
  intro hfin
  have hpr : p < r := hpq.trans hqr
  let s : Finset (Ideal A) := insert p hfin.toFinset
  have hnot : ¬ ((r : Set A) ⊆ ⋃ i ∈ (↑s : Set (Ideal A)), (fun I : Ideal A => I) i) := by
    rw [Ideal.subset_union_prime (s := s) (f := fun I : Ideal A => I) p p ?_]
    · rintro ⟨i, hi, hri⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact absurd (lt_of_lt_of_le hpr hri) (lt_irrefl _)
      · have := hfin.mem_toFinset.mp hi
        exact absurd (lt_of_le_of_lt hri this.2.2) (lt_irrefl _)
    · intro i hi _ _
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hp
      · exact (hfin.mem_toFinset.mp hi).1
  rw [Set.not_subset] at hnot
  obtain ⟨x, hxr, hx⟩ := hnot
  have hx' : ∀ i ∈ s, x ∉ i := fun i hi hxi => hx (Set.mem_biUnion hi hxi)
  have hIr : p ⊔ Ideal.span {x} ≤ r :=
    sup_le hpr.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxr))
  obtain ⟨Q, hQ, hQr⟩ := Ideal.exists_minimalPrimes_le hIr
  have hQp : Q.IsPrime := hQ.isPrime
  have hpQ : p ≤ Q := le_sup_left.trans hQ.le
  have hxQ : x ∈ Q := hQ.le (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hQeq : Q = r := by
    by_contra hne
    have hQlt : Q < r := lt_of_le_of_ne hQr hne
    have hpQ' : p < Q := lt_of_le_of_ne hpQ (fun h => hx' p (Finset.mem_insert_self _ _) (h ▸ hxQ))
    exact hx' Q (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ⟨hQp, hpQ', hQlt⟩)) hxQ
  subst hQeq
  have hh := Ideal.map_height_le_one_of_mem_minimalPrimes hQ
  have hker : RingHom.ker (Ideal.Quotient.mk p) ≤ p := by rw [Ideal.mk_ker]
  have hpp : (p.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hqp : (q.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker.trans hpq.le)
  have hrp : (Q.map (Ideal.Quotient.mk p)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker.trans hpr.le)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (mo330176_map_lt le_rfl hpq)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (mo330176_map_lt hpq.le hqr)
  have h3 : (2 : ℕ∞) ≤ (Q.map (Ideal.Quotient.mk p)).height := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (p.map (Ideal.Quotient.mk p)).height + 1 + 1 := by gcongr; exact zero_le
      _ ≤ _ := (add_le_add_left h1 1).trans h2
  exact absurd (h3.trans hh) (by norm_num)

theorem mo330176_partA (A : Type) [CommRing A] [IsNoetherianRing A] (x y z : PrimeSpectrum A)
    (hxy : x ⤳ y) (hyz : y ⤳ z) (hne1 : x ≠ y) (hne2 : y ≠ z) :
    {w : PrimeSpectrum A | x ⤳ w ∧ w ⤳ z ∧ w ≠ x ∧ w ≠ z}.Infinite := by
  have h1 : x.asIdeal < y.asIdeal :=
    lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes x y).mpr hxy)
      (fun h => hne1 (PrimeSpectrum.ext h))
  have h2 : y.asIdeal < z.asIdeal :=
    lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes y z).mpr hyz)
      (fun h => hne2 (PrimeSpectrum.ext h))
  have hT := mo330176_interval x.asIdeal y.asIdeal z.asIdeal h1 h2
  refine Set.Infinite.of_image PrimeSpectrum.asIdeal (hT.mono ?_)
  rintro P ⟨hP, hxP, hPz⟩
  refine ⟨⟨P, hP⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · exact (PrimeSpectrum.le_iff_specializes x ⟨P, hP⟩).mp hxP.le
  · exact (PrimeSpectrum.le_iff_specializes ⟨P, hP⟩ z).mp hPz.le
  · intro h
    have : P = x.asIdeal := congrArg PrimeSpectrum.asIdeal h
    exact hxP.ne this.symm
  · intro h
    have : P = z.asIdeal := congrArg PrimeSpectrum.asIdeal h
    exact hPz.ne this

theorem mo330176_partB : ∀ (A : Type) [CommRing A] [IsNoetherianRing A],
    IsEmpty (PrimeSpectrum A ≃ₜ WithUpperSet (Fin 3)) := by
  intro A _ _
  refine ⟨fun e => ?_⟩
  have hfin3 : Finite (WithUpperSet (Fin 3)) := inferInstanceAs (Finite (Fin 3))
  have h21 : WithUpperSet.toUpperSet (2 : Fin 3) ⤳ WithUpperSet.toUpperSet (1 : Fin 3) := by
    rw [WithUpperSet.toUpperSet_specializes_toUpperSet]; decide
  have h10 : WithUpperSet.toUpperSet (1 : Fin 3) ⤳ WithUpperSet.toUpperSet (0 : Fin 3) := by
    rw [WithUpperSet.toUpperSet_specializes_toUpperSet]; decide
  have hx := h21.map e.symm.continuous
  have hy := h10.map e.symm.continuous
  have hne1 : e.symm (WithUpperSet.toUpperSet (2 : Fin 3)) ≠ e.symm (WithUpperSet.toUpperSet (1 : Fin 3)) := by
    intro h
    have := e.symm.injective h
    exact absurd (WithUpperSet.toUpperSet_inj.mp this) (by decide)
  have hne2 : e.symm (WithUpperSet.toUpperSet (1 : Fin 3)) ≠ e.symm (WithUpperSet.toUpperSet (0 : Fin 3)) := by
    intro h
    have := e.symm.injective h
    exact absurd (WithUpperSet.toUpperSet_inj.mp this) (by decide)
  have hinf := mo330176_partA A _ _ _ hx hy hne1 hne2
  have hfin : Finite (PrimeSpectrum A) := Finite.of_equiv (WithUpperSet (Fin 3)) e.symm.toEquiv
  exact hinf (Set.toFinite _)

theorem OMA.solution : type_of% @OMA.S_mo_330176.main := by
  have hfin : Finite (WithUpperSet (Fin 3)) := inferInstanceAs (Finite (Fin 3))
  have hT0 : T0Space (WithUpperSet (Fin 3)) := by
    rw [t0Space_iff_inseparable]
    intro x y h
    cases x with | toUpperSet a => ?_
    cases y with | toUpperSet b => ?_
    rw [inseparable_iff_specializes_and, WithUpperSet.toUpperSet_specializes_toUpperSet,
      WithUpperSet.toUpperSet_specializes_toUpperSet] at h
    exact congrArg WithUpperSet.toUpperSet (le_antisymm h.2 h.1)
  have hsober : QuasiSober (WithUpperSet (Fin 3)) := by
    refine ⟨fun {S} hS hcl => ?_⟩
    obtain ⟨a, haS, hmax⟩ := Set.exists_max_image S
      (fun b : WithUpperSet (Fin 3) => WithUpperSet.ofUpperSet b) (Set.toFinite S) hS.nonempty
    refine ⟨a, ?_⟩
    rw [isGenericPoint_def, Topology.IsUpperSet.closure_singleton]
    ext b
    constructor
    · intro hb
      exact (Topology.IsUpperSet.isClosed_iff_isLower.mp hcl) hb haS
    · intro hb
      exact hmax b hb
  have hqs : QuasiSeparatedSpace (WithUpperSet (Fin 3)) :=
    ⟨fun _ _ _ _ _ _ => (Set.toFinite _).isCompact⟩
  have hns : TopologicalSpace.NoetherianSpace (WithUpperSet (Fin 3)) := inferInstance
  have hps : PrespectralSpace (WithUpperSet (Fin 3)) := inferInstance
  have hsp : SpectralSpace (WithUpperSet (Fin 3)) :=
    { toT0Space := hT0, toCompactSpace := inferInstance, toQuasiSober := hsober,
      toQuasiSeparatedSpace := hqs, toPrespectralSpace := hps }
  exact ⟨mo330176_partA, WithUpperSet (Fin 3), inferInstance, hfin, hT0, hsp, hns, mo330176_partB⟩
