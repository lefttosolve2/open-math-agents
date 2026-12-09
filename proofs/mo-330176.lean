import OMAStatements.S_mo_330176
import Mathlib

-- Problem: mo-330176
-- Upstream: https://mathoverflow.net/questions/330176
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux330176

theorem part1 (A : Type) [CommRing A] [IsNoetherianRing A] (x y z : PrimeSpectrum A)
    (hxy : x ⤳ y) (hyz : y ⤳ z) (nxy : x ≠ y) (nyz : y ≠ z) :
    {w : PrimeSpectrum A | x ⤳ w ∧ w ⤳ z ∧ w ≠ x ∧ w ≠ z}.Infinite := by
  intro hfin
  rw [← PrimeSpectrum.le_iff_specializes] at hxy hyz
  have hxy' : x.asIdeal ≤ y.asIdeal := hxy
  have hyz' : y.asIdeal ≤ z.asIdeal := hyz
  have hylt : y.asIdeal < z.asIdeal := lt_of_le_of_ne hyz' (fun h => nyz (PrimeSpectrum.ext h))
  have hxlt : x.asIdeal < y.asIdeal := lt_of_le_of_ne hxy' (fun h => nxy (PrimeSpectrum.ext h))
  have hmem : ∀ w : PrimeSpectrum A, w ∈ hfin.toFinset ↔
      (x ⤳ w ∧ w ⤳ z ∧ w ≠ x ∧ w ≠ z) := fun w => by simp
  have hnot : ¬ ((z.asIdeal : Set A) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (PrimeSpectrum A)),
      (i.asIdeal : Set A)) := by
    rw [Ideal.subset_union_prime (f := fun i : PrimeSpectrum A => i.asIdeal) y y
      (fun i _ _ _ => i.isPrime)]
    rintro ⟨w, hw, hzw⟩
    rw [hmem] at hw
    obtain ⟨-, hwz, -, hne⟩ := hw
    rw [← PrimeSpectrum.le_iff_specializes] at hwz
    exact hne (le_antisymm hwz hzw)
  rw [Set.not_subset] at hnot
  obtain ⟨a, haz, hau⟩ := hnot
  have hau' : ∀ w : PrimeSpectrum A, x ⤳ w → w ⤳ z → w ≠ x → w ≠ z → a ∉ w.asIdeal := by
    intro w h1 h2 h3 h4 ha
    apply hau
    simp only [Set.mem_iUnion]
    exact ⟨w, (hmem w).2 ⟨h1, h2, h3, h4⟩, ha⟩
  have hay : a ∉ y.asIdeal :=
    hau' y ((PrimeSpectrum.le_iff_specializes _ _).1 hxy)
      ((PrimeSpectrum.le_iff_specializes _ _).1 hyz) (Ne.symm nxy) nyz
  have hmin : z.asIdeal ∈ (x.asIdeal ⊔ Ideal.span {a}).minimalPrimes := by
    refine ⟨⟨z.isPrime, sup_le (hxy'.trans hyz') ?_⟩, ?_⟩
    · rw [Ideal.span_le]; simpa using haz
    · rintro w ⟨hwp, hwle⟩ hwz
      by_contra hcon
      let w' : PrimeSpectrum A := ⟨w, hwp⟩
      have haw : a ∈ w := hwle (Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hxw : x.asIdeal ≤ w := le_sup_left.trans hwle
      refine hau' w' ((PrimeSpectrum.le_iff_specializes _ _).1 hxw)
        ((PrimeSpectrum.le_iff_specializes _ _).1 hwz) ?_ ?_ haw
      · rintro rfl
        exact hay (hxy' haw)
      · rintro rfl
        exact hcon le_rfl
  have hle := Ideal.map_height_le_one_of_mem_minimalPrimes hmin
  set f := Ideal.Quotient.mk x.asIdeal with hf
  have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = x.asIdeal := Ideal.mk_ker
  have hcm : ∀ I : Ideal A, x.asIdeal ≤ I → Ideal.comap f (Ideal.map f I) = I := by
    intro I hI
    rw [Ideal.comap_map_of_surjective f hsurj, ← RingHom.ker_eq_comap_bot, hker]
    exact sup_eq_left.2 hI
  have hlt : ∀ I J : Ideal A, x.asIdeal ≤ I → x.asIdeal ≤ J → I < J →
      Ideal.map f I < Ideal.map f J := by
    intro I J hI hJ hIJ
    refine lt_of_le_of_ne (Ideal.map_mono hIJ.le) (fun h => ?_)
    have := congrArg (Ideal.comap f) h
    rw [hcm I hI, hcm J hJ] at this
    exact hIJ.ne this
  have px : (Ideal.map f x.asIdeal).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (hker.le)
  have py : (Ideal.map f y.asIdeal).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (hker.le.trans hxy')
  have h1 := Ideal.height_strict_mono_of_isPrime (hlt _ _ le_rfl hxy' hxlt)
  have h2 := Ideal.height_strict_mono_of_isPrime (hlt _ _ hxy' (hxy'.trans hyz') hylt)
  have h3 : (Ideal.map f y.asIdeal).height < 1 := lt_of_lt_of_le h2 hle
  rw [Order.lt_one_iff] at h3
  rw [h3] at h1
  exact not_lt_bot h1

theorem quasiSober_of_finite (X : Type) [TopologicalSpace X] [Finite X] : QuasiSober X := by
  constructor
  intro S hS hSc
  have := Fintype.ofFinite X
  classical
  have h := (isIrreducible_iff_sUnion_isClosed.1 hS)
    (Finset.univ.image (fun x : S => closure ({(x : X)} : Set X)))
    (by
      intro z hz
      simp only [Finset.mem_image] at hz
      obtain ⟨x, -, rfl⟩ := hz
      exact isClosed_closure)
    (by
      intro s hs
      simp only [Finset.coe_image, Set.sUnion_image, Set.mem_iUnion]
      exact ⟨⟨s, hs⟩, by simp, subset_closure rfl⟩)
  obtain ⟨z, hz, hSz⟩ := h
  simp only [Finset.mem_image] at hz
  obtain ⟨x, -, rfl⟩ := hz
  refine ⟨x, ?_⟩
  rw [isGenericPoint_def]
  exact le_antisymm (hSc.closure_subset_iff.2 (by simp)) hSz

end OMA.Aux330176

theorem OMA.solution : type_of% @OMA.S_mo_330176.main := by
  refine ⟨fun A _ _ x y z h1 h2 h3 h4 => OMA.Aux330176.part1 A x y z h1 h2 h3 h4, ?_⟩
  refine ⟨Fin 3, Topology.upperSet (Fin 3), inferInstance, ?_, ?_, ?_, ?_⟩
  · let _ : TopologicalSpace (Fin 3) := Topology.upperSet (Fin 3)
    refine ⟨fun a b hab => ?_⟩
    have h1 := specializes_iff_forall_open.1 hab.specializes (Set.Ici b) (isUpperSet_Ici b)
      (Set.mem_Ici.2 le_rfl)
    have h2 := specializes_iff_forall_open.1 hab.specializes' (Set.Ici a) (isUpperSet_Ici a)
      (Set.mem_Ici.2 le_rfl)
    exact le_antisymm (Set.mem_Ici.1 h2) (Set.mem_Ici.1 h1)
  · let _ : TopologicalSpace (Fin 3) := Topology.upperSet (Fin 3)
    have hT0 : T0Space (Fin 3) := by
      refine ⟨fun a b hab => ?_⟩
      have h1 := specializes_iff_forall_open.1 hab.specializes (Set.Ici b) (isUpperSet_Ici b)
        (Set.mem_Ici.2 le_rfl)
      have h2 := specializes_iff_forall_open.1 hab.specializes' (Set.Ici a) (isUpperSet_Ici a)
        (Set.mem_Ici.2 le_rfl)
      exact le_antisymm (Set.mem_Ici.1 h2) (Set.mem_Ici.1 h1)
    have hQS : QuasiSober (Fin 3) := OMA.Aux330176.quasiSober_of_finite _
    have hQ : QuasiSeparatedSpace (Fin 3) :=
      ⟨fun U V _ _ _ _ => (Set.toFinite _).isCompact⟩
    have hP : PrespectralSpace (Fin 3) :=
      PrespectralSpace.of_isTopologicalBasis (B := {U | IsOpen U})
        (TopologicalSpace.isTopologicalBasis_opens) (fun U _ => (Set.toFinite U).isCompact)
    exact { }
  · let _ : TopologicalSpace (Fin 3) := Topology.upperSet (Fin 3)
    infer_instance
  · intro A _ _
    let _ : TopologicalSpace (Fin 3) := Topology.upperSet (Fin 3)
    refine ⟨fun e => ?_⟩
    have hsp : ∀ a b : Fin 3, b ≤ a → a ⤳ b := by
      intro a b hba
      rw [specializes_iff_forall_open]
      intro s hs hb
      exact hs hba hb
    have h21 : e.symm 2 ⤳ e.symm 1 := (hsp 2 1 (by decide)).map e.symm.continuous
    have h10 : e.symm 1 ⤳ e.symm 0 := (hsp 1 0 (by decide)).map e.symm.continuous
    have hinf := OMA.Aux330176.part1 A _ _ _ h21 h10
      (fun h => by simpa using e.symm.injective h)
      (fun h => by simpa using e.symm.injective h)
    have : Finite (PrimeSpectrum A) := Finite.of_equiv _ e.symm.toEquiv
    exact hinf (Set.toFinite _)
