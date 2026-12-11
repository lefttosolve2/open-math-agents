import OMAStatements.S_mo_421790

-- Reduction mo-421790.R1 of For measure-preserving systems, is countable generatability of the invariant $\sigma$-algebra equivalent to almost all points being periodic?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_421790_R1

open Function Set MeasureTheory MeasurableSpace OMA.S_mo_421790

private theorem orbitMembership {X : Type*} {T : X → X} {A : Set X}
    (hA : T ⁻¹' A = A) (x : X) (n : ℕ) : T^[n] x ∈ A ↔ x ∈ A := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply']
      exact (show T (T^[n] x) ∈ A ↔ T^[n] x ∈ A from Set.ext_iff.mp hA _).trans ih

private theorem meetingClass {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : X → X} (hT : Measurable T) (x : X) :
    MeasurableSet[invariantSigmaAlgebra T] {y | ∃ n m : ℕ, T^[n] y = T^[m] x} := by
  have hrepr : {y | ∃ n m : ℕ, T^[n] y = T^[m] x} =
      ⋃ n : ℕ, ⋃ m : ℕ, (T^[n]) ⁻¹' {T^[m] x} := by
    ext y
    simp
  refine ⟨hrepr ▸ .iUnion (fun n => .iUnion (fun m =>
    (hT.iterate n) (measurableSet_singleton _))), ?_⟩
  ext y
  change (∃ n m : ℕ, T^[n] (T y) = T^[m] x) ↔ ∃ n m : ℕ, T^[n] y = T^[m] x
  constructor
  · rintro ⟨n, m, heq⟩
    exact ⟨n + 1, m, by simpa only [iterate_succ_apply] using heq⟩
  · rintro ⟨n, m, heq⟩
    exact ⟨n, m + 1, by simpa only [iterate_succ_apply', ← iterate_succ_apply] using congrArg T heq⟩

private theorem invariantCoding {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : X → X} (hT : Measurable T) (S : Set X)
    (hS : IsCountablyGenerated ((invariantSigmaAlgebra T).comap (Subtype.val : S → X))) :
    ∃ code : X → ℕ → Bool, Measurable code ∧ (∀ x, code (T x) = code x) ∧
      ∀ x ∈ S, ∀ y ∈ S, code x = code y → ∃ n m : ℕ, T^[n] x = T^[m] y := by
  classical
  let m : MeasurableSpace S := (invariantSigmaAlgebra T).comap (Subtype.val : S → X)
  let : MeasurableSpace S := m
  let : CountablyGenerated S := ⟨hS⟩
  have hlift (n : ℕ) : ∃ A : Set X, MeasurableSet[invariantSigmaAlgebra T] A ∧
      (Subtype.val : S → X) ⁻¹' A = natGeneratingSequence S n :=
    measurableSet_comap.mp (measurableSet_natGeneratingSequence n)
  choose A hA hpre using hlift
  let code : X → ℕ → Bool := fun x n => decide (x ∈ A n)
  refine ⟨code, measurable_pi_iff.mpr fun n => measurable_to_bool ?_, ?_, ?_⟩
  · simpa [code, Set.preimage, Bool.decide_iff] using (hA n).1
  · intro x
    funext n
    exact decide_eq_decide.mpr (Set.ext_iff.mp (hA n).2 x)
  · intro x hx y hy hxy
    have hgen : ∀ U ∈ range (natGeneratingSequence S), (⟨x, hx⟩ : S) ∈ U ↔ ⟨y, hy⟩ ∈ U := by
      rintro _ ⟨n, rfl⟩
      rw [← hpre n]
      exact decide_eq_decide.mp (congr_fun hxy n)
    have hall := (forall_generateFrom_mem_iff_mem_iff).2 hgen
    rw [generateFrom_natGeneratingSequence] at hall
    have hsep : MeasurableSet[m] (Subtype.val ⁻¹' {z : X | ∃ n m : ℕ, T^[n] z = T^[m] y}) :=
      measurableSet_comap.mpr ⟨_, meetingClass hT y, rfl⟩
    exact (hall _ hsep).mpr ⟨0, 0, rfl⟩

private theorem attainedPeriod {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : X → X} (x : X) (ν : Measure X) [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T ν ν) (hm : ν (range fun n : ℕ => T^[n] x) ≠ 0) :
    ∃ n : ℕ, T^[n] x ∈ periodicPts T := by
  rw [← iUnion_singleton_eq_range] at hm
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hm
  obtain ⟨y, hy, k, hk, hky⟩ := hT.exists_mem_iterate_mem
    (measurableSet_singleton (T^[n] x)).nullMeasurableSet hn.ne'
  rw [Set.mem_singleton_iff.mp hy] at hky
  exact ⟨n, k, Nat.pos_of_ne_zero hk, Set.mem_singleton_iff.mp hky⟩

private theorem measurablePeriodic {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {T : X → X} (hT : Measurable T) : MeasurableSet (periodicPts T) := by
  rw [← iUnion_pnat_ptsOfPeriod]
  exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (hT.iterate n) measurable_id

private theorem eventuallyPeriodicAe {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (h : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ periodicPts T) : ∀ᵐ x ∂μ, x ∈ periodicPts T := by
  have hr := hT.conservative.ae_mem_imp_frequently_image_mem
    (measurablePeriodic hT.measurable).compl.nullMeasurableSet
  filter_upwards [h, hr] with x hx hrecur
  by_contra hnot
  obtain ⟨n, hn⟩ := hx
  obtain ⟨k, hnk, hk⟩ := Filter.frequently_atTop.mp (hrecur hnot) n
  apply hk
  rw [← Nat.sub_add_cancel hnk, iterate_add_apply]
  exact ((Function.Commute.refl T).iterate_left (k - n)).mapsTo_periodicPts hn

private theorem selectorGenerates {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    [CountablyGenerated X] {T : X → X} (hT : Measurable T)
    (r : periodicPts T → X) (hr : Measurable r)
    (horbit : ∀ x, ∃ n : ℕ, r x = T^[n] x.val)
    (hshift : ∀ x y, y.val = T x.val → r y = r x) :
    IsCountablyGenerated ((invariantSigmaAlgebra T).comap (Subtype.val : periodicPts T → X)) := by
  have heq : (invariantSigmaAlgebra T).comap (Subtype.val : periodicPts T → X) =
      (inferInstance : MeasurableSpace X).comap r := by
    ext B
    simp only [measurableSet_comap]
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨A, hA.1, Set.ext fun x => ?_⟩
      obtain ⟨n, hn⟩ := horbit x
      change r x ∈ A ↔ x.val ∈ A
      rw [hn]
      exact orbitMembership hA.2 x n
    · rintro ⟨A, hA, rfl⟩
      let U : Set X := Subtype.val '' (r ⁻¹' A)
      have hU : MeasurableSet U := (MeasurableEmbedding.subtype_coe (measurablePeriodic hT)).measurableSet_image.mpr (hr hA)
      have hUmem (x : periodicPts T) : x.val ∈ U ↔ r x ∈ A := by simp [U]
      have hstep (x : periodicPts T) : T x.val ∈ U ↔ x.val ∈ U := by
        let y : periodicPts T := ⟨T x.val, (Function.Commute.refl T).mapsTo_periodicPts x.property⟩
        rw [show T x.val = y.val from rfl, hUmem y, hUmem x, hshift x y rfl]
      have hiter (x : periodicPts T) (n : ℕ) : T^[n] x.val ∈ U ↔ x.val ∈ U := by
        induction n with
        | zero => rfl
        | succ n ih =>
            let y : periodicPts T := ⟨T^[n] x.val,
              ((Function.Commute.refl T).iterate_left n).mapsTo_periodicPts x.property⟩
            rw [iterate_succ_apply']
            exact (hstep y).trans ih
      let V : Set X := ⋃ n : ℕ, (T^[n]) ⁻¹' U
      refine ⟨V, ⟨MeasurableSet.iUnion fun n => (hT.iterate n) hU, ?_⟩, ?_⟩
      · ext x
        simp only [V, mem_preimage, mem_iUnion]
        constructor
        · rintro ⟨n, hn⟩
          exact ⟨n + 1, by simpa only [iterate_succ_apply] using hn⟩
        · rintro ⟨n, hn⟩
          have hper : T^[n] x ∈ periodicPts T := by
            obtain ⟨y, _, he⟩ := hn
            exact he ▸ y.property
          have hnext := (hstep ⟨T^[n] x, hper⟩).2 hn
          refine ⟨n, ?_⟩
          simpa only [← iterate_succ_apply, iterate_succ_apply'] using hnext
      · ext x
        simp only [V, mem_preimage, mem_iUnion]
        exact ⟨fun ⟨n, hn⟩ => (hUmem x).mp ((hiter x n).1 hn),
          fun hx => ⟨0, (hUmem x).mpr hx⟩⟩
  rw [heq]
  exact (CountablyGenerated.comap r).isCountablyGenerated

/-- A measurable invariant code whose fibers agree with forward-orbit classes on a full
set yields stationary probabilities assigning positive mass to the corresponding orbits. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X) (μ : Measure X)
    [IsProbabilityMeasure μ], MeasurePreserving T μ μ →
    ∀ (S : Set X), MeasurableSet S → μ Sᶜ = 0 →
    ∀ (code : X → ℕ → Bool), Measurable code → (∀ x, code (T x) = code x) →
    (∀ x ∈ S, ∀ y ∈ S, code x = code y → ∃ n m : ℕ, T^[n] x = T^[m] y) →
    ∀ᵐ x ∂μ, ∃ ν : Measure X,
      IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν ∧
      ν (Set.range fun n : ℕ => T^[n] x) ≠ 0

/-- The finite orbits admit a Borel choice of a representative constant around the cycle. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X), Measurable T →
    ∃ r : periodicPts T → X, Measurable r ∧
      (∀ x, ∃ n : ℕ, r x = T^[n] x.val) ∧
      (∀ x y, y.val = T x.val → r y = r x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_421790.main := by
  intro hLaw hSelector X _ _ _ _ _ T μ _ hT hmp
  constructor
  · rintro ⟨S, _, hfull, hcount⟩
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null hfull
    let S' : Set X := Nᶜ
    have hsub : S' ⊆ S := Set.compl_subset_comm.mp hN
    have hcount' : IsCountablyGenerated ((invariantSigmaAlgebra T).comap (Subtype.val : S' → X)) := by
      obtain ⟨C, hc, he⟩ := hcount
      let i : S' → S := fun x => ⟨x.val, hsub x.property⟩
      refine ⟨(fun A : Set S => i ⁻¹' A) '' C, hc.image _, ?_⟩
      rw [← comap_generateFrom, ← he, comap_comp]
      rfl
    obtain ⟨c, hcm, hci, hcf⟩ := invariantCoding hT S' hcount'
    have hae := hLaw X T μ hmp S' hNm.compl (by simpa [S'] using hN0) c hcm hci hcf
    apply eventuallyPeriodicAe hmp
    filter_upwards [hae] with x hx
    obtain ⟨ν, hν, hνT, hνorb⟩ := hx
    exact attainedPeriod x ν hνT hνorb
  · intro hp
    obtain ⟨r, hr, horbit, hshift⟩ := hSelector X T hT
    exact ⟨periodicPts T, hp.exists, mem_ae_iff.mp hp, selectorGenerates hT r hr horbit hshift⟩

end OMA.R_mo_421790_R1
