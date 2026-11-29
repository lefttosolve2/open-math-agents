import OMAReductions.R_Erdos104_erdos_104_R2

-- Credit: @Oceanswave
/-! Unit-circle center extraction, pair-multiplicity-2 bound, and star cap (`Erdos104.erdos_104.R2.H1`). -/

open EuclideanGeometry
open scoped Classical EuclideanGeometry

private lemma two_centers_of_pair {a b : ℝ²} (hab : a ≠ b) :
    let S : Set ℝ² := {c : ℝ² | dist a c = 1 ∧ dist b c = 1}
    S.Finite ∧ S.ncard ≤ 2 := by
  intro S
  let A : Sphere ℝ² := ⟨a, 1⟩
  let B : Sphere ℝ² := ⟨b, 1⟩
  have hAB : A ≠ B := fun h => hab (congrArg Sphere.center h)
  have hmemA : ∀ c ∈ S, c ∈ A := fun c hc => mem_sphere.mpr (by rw [dist_comm]; exact hc.1)
  have hmemB : ∀ c ∈ S, c ∈ B := fun c hc => mem_sphere.mpr (by rw [dist_comm]; exact hc.2)
  by_cases hsub : S.Subsingleton
  · exact ⟨hsub.finite, ((Set.ncard_le_one_iff hsub.finite).mpr fun x y => hsub x y).trans (by decide)⟩
  obtain ⟨c1, hc1, c2, hc2, hne⟩ := Set.not_subsingleton_iff.mp hsub
  have hsubset : S ⊆ ({c1, c2} : Set ℝ²) := by
    intro u hu
    rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := ℝ²) (by simp) hAB hne (hmemA c1 hc1) (hmemA c2 hc2) (hmemA u hu)
      (hmemB c1 hc1) (hmemB c2 hc2) (hmemB u hu) with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hf : ({c1, c2} : Set ℝ²).Finite := Set.toFinite _
  exact ⟨hf.subset hsubset, (Set.ncard_le_ncard hsubset hf).trans (by rw [Set.ncard_pair hne])⟩

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2.H1 := by
  intro P
  let rich : Set (Sphere ℝ²) := {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
  have hcontacts : ∀ s : Sphere ℝ², s.radius = 1 →
      (P.filter (fun p => dist p s.center = 1)).card = {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := by
    intro s hs
    rw [← Set.ncard_coe_finset]
    congr 1; ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq, mem_sphere, hs]
  let block : ℝ² × ℝ² → Finset ℝ² := fun pq =>
    if h : pq.1 ≠ pq.2 then (two_centers_of_pair h).1.toFinset else ∅
  let allC : Finset ℝ² := P.offDiag.biUnion block
  let C : Finset ℝ² := allC.filter (fun c => 3 ≤ (P.filter (fun p => dist p c = 1)).card)
  have hrich_to_C : Set.MapsTo Sphere.center rich (C : Set ℝ²) := by
    rintro s ⟨hs, h3⟩
    rw [← hcontacts s hs] at h3
    obtain ⟨a, b, _, ha, hb, _, hab, _, _⟩ :=
      (Finset.two_lt_card_iff (s := P.filter (fun p => dist p s.center = 1))).mp (by omega)
    obtain ⟨haP, had⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbP, hbd⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, h3⟩)
    refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨haP, hbP, hab⟩, ?_⟩
    simp only [block, dif_pos hab, Set.Finite.mem_toFinset]
    exact ⟨had, hbd⟩
  have hcenter_inj : Set.InjOn Sphere.center rich := by
    rintro s ⟨hs, _⟩ t ⟨ht, _⟩ heq
    rw [← Sphere.mk_center_radius s, ← Sphere.mk_center_radius t, heq, hs, ht]
  have hunit_le : Erdos104.unitCircleCount P ≤ C.card := by
    unfold Erdos104.unitCircleCount
    have h1 := Set.ncard_le_ncard_of_injOn Sphere.center hrich_to_C hcenter_inj C.finite_toSet
    simpa [rich, Set.ncard_coe_finset] using h1
  have hC3 : ∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card :=
    fun c hc => (Finset.mem_filter.mp hc).2
  have hpair : ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
      (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2 := by
    intro p1 _ p2 _ hne
    have hsub : ((C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1) : Finset ℝ²) : Set ℝ²) ⊆
        {c : ℝ² | dist p1 c = 1 ∧ dist p2 c = 1} := fun c hc => (Finset.mem_filter.mp hc).2
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (two_centers_of_pair hne).1).trans (two_centers_of_pair hne).2
  have hpack : 3 * C.card ≤ P.card * (P.card - 1) := by
    have h6 : 6 * C.card ≤ 2 * P.offDiag.card := by
      calc 6 * C.card = ∑ _c ∈ C, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ C, (P.filter (fun p => dist p c = 1)).offDiag.card := by
            refine Finset.sum_le_sum fun c hc => ?_
            have h3 := hC3 c hc
            rw [Finset.offDiag_card]
            have : 3 * 2 ≤ (P.filter (fun p => dist p c = 1)).card *
                ((P.filter (fun p => dist p c = 1)).card - 1) := Nat.mul_le_mul h3 (by omega)
            rw [Nat.mul_sub_left_distrib, Nat.mul_one] at this
            omega
        _ = ∑ c ∈ C, ∑ pq ∈ P.offDiag, if dist pq.1 c = 1 ∧ dist pq.2 c = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext pq
            simp only [Finset.mem_offDiag, Finset.mem_filter]
            tauto
        _ = ∑ pq ∈ P.offDiag, ∑ c ∈ C, if dist pq.1 c = 1 ∧ dist pq.2 c = 1 then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ pq ∈ P.offDiag, (C.filter (fun c => dist pq.1 c = 1 ∧ dist pq.2 c = 1)).card :=
            Finset.sum_congr rfl fun pq _ => by rw [Finset.card_filter]
        _ ≤ ∑ _pq ∈ P.offDiag, 2 := Finset.sum_le_sum fun pq hpq => by
            obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hpq
            exact hpair pq.1 hp1 pq.2 hp2 hne
        _ = 2 * P.offDiag.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hoff : P.offDiag.card = P.card * (P.card - 1) := by
      rw [Finset.offDiag_card (s := P), Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have hstar : ∀ p ∈ P, (C.filter (fun c => dist p c = 1)).card ≤ P.card - 1 := by
    intro p hp
    let Cp := C.filter (fun c => dist p c = 1)
    have h2 : 2 * Cp.card ≤ 2 * (P.erase p).card := by
      calc 2 * Cp.card = ∑ _c ∈ Cp, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ Cp, ((P.filter (fun q => dist q c = 1)).erase p).card := by
            refine Finset.sum_le_sum fun c hc => ?_
            obtain ⟨hcC, hpc⟩ := Finset.mem_filter.mp hc
            have hmem : p ∈ P.filter (fun q => dist q c = 1) := Finset.mem_filter.mpr ⟨hp, hpc⟩
            rw [Finset.card_erase_of_mem hmem]
            have := hC3 c hcC; omega
        _ = ∑ c ∈ Cp, ∑ q ∈ P.erase p, if dist q c = 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext q
            simp only [Finset.mem_erase, Finset.mem_filter]
            tauto
        _ = ∑ q ∈ P.erase p, ∑ c ∈ Cp, if dist q c = 1 then 1 else 0 := Finset.sum_comm
        _ = ∑ q ∈ P.erase p, (Cp.filter (fun c => dist q c = 1)).card :=
            Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
        _ ≤ ∑ _q ∈ P.erase p, 2 := Finset.sum_le_sum fun q hq => by
            obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
            have hsub : Cp.filter (fun c => dist q c = 1) ⊆
                C.filter (fun c => dist p c = 1 ∧ dist q c = 1) := by
              intro c hc
              obtain ⟨hcCp, hqc⟩ := Finset.mem_filter.mp hc
              obtain ⟨hcC, hpc⟩ := Finset.mem_filter.mp hcCp
              exact Finset.mem_filter.mpr ⟨hcC, hpc, hqc⟩
            exact (Finset.card_le_card hsub).trans (hpair p hp q hqP hqp.symm)
        _ = 2 * (P.erase p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.card_erase_of_mem hp] at h2
    exact show Cp.card ≤ P.card - 1 by omega
  exact ⟨C, hunit_le, hC3, hpair, hpack, hstar⟩
