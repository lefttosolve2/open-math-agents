import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3

-- Step Erdos101.erdos_101.R37.H2.R3.H1
-- Credit: @zzzfu411

open EuclideanGeometry
open scoped Classical

private lemma exists_sorted_four_fin {K : ℕ} {I : Finset (Fin K)} (hI : I.card = 4) :
    ∃ i0 i1 i2 i3 : Fin K, i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ I = {i0, i1, i2, i3} := by
  have hne0 : I.Nonempty := Finset.card_pos.mp (by omega)
  let i0 := I.min' hne0
  have hi0 : i0 ∈ I := Finset.min'_mem I hne0
  let I1 := I.erase i0
  have hc1 : I1.card = 3 := by rw [Finset.card_erase_of_mem hi0, hI]
  have hne1 : I1.Nonempty := Finset.card_pos.mp (by omega)
  let i1 := I1.min' hne1
  have hi1 : i1 ∈ I1 := Finset.min'_mem I1 hne1
  have h01 : i0 < i1 := lt_of_le_of_ne (Finset.min'_le I i1 (Finset.mem_erase.mp hi1).2)
    (Finset.mem_erase.mp hi1).1.symm
  let I2 := I1.erase i1
  have hc2 : I2.card = 2 := by rw [Finset.card_erase_of_mem hi1, hc1]
  have hne2 : I2.Nonempty := Finset.card_pos.mp (by omega)
  let i2 := I2.min' hne2
  have hi2 : i2 ∈ I2 := Finset.min'_mem I2 hne2
  have h12 : i1 < i2 := lt_of_le_of_ne (Finset.min'_le I1 i2 (Finset.mem_erase.mp hi2).2)
    (Finset.mem_erase.mp hi2).1.symm
  let I3 := I2.erase i2
  have hc3 : I3.card = 1 := by rw [Finset.card_erase_of_mem hi2, hc2]
  obtain ⟨i3, hI3⟩ := Finset.card_eq_one.mp hc3
  have hi3 : i3 ∈ I3 := by rw [hI3]; simp
  have h23 : i2 < i3 := lt_of_le_of_ne (Finset.min'_le I2 i3 (Finset.mem_erase.mp hi3).2)
    (Finset.mem_erase.mp hi3).1.symm
  have heq : I = {i0, i1, i2, i3} := by
    have h2 : I2 = insert i2 {i3} := by rw [← hI3]; exact (Finset.insert_erase hi2).symm
    have h1 : I1 = insert i1 I2 := (Finset.insert_erase hi1).symm
    have h0 : I = insert i0 I1 := (Finset.insert_erase hi0).symm
    rw [h0, h1, h2]
  exact ⟨i0, i1, i2, i3, h01, h12, h23, heq⟩

private lemma collinear_of_linear_eq (t x y : ℝ) (U : Set ℝ²)
    (hU : ∀ r ∈ U, (r 0 + t * r 1) * x - r 1 = y) :
    Collinear ℝ U := by
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨r0, hr0⟩
  · exact collinear_empty ℝ ℝ²
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  let w : ℝ² := !₂[1 - t * x, x]
  refine ⟨r0, w, fun r hr => ?_⟩
  have hdiff : x * (r 0 - r0 0) - (1 - t * x) * (r 1 - r0 1) = 0 := by
    have h1 := hU r hr
    have h0 := hU r0 hr0
    linarith
  let d : ℝ := (1 - t * x) ^ 2 + x ^ 2
  have hd_pos : 0 < d := by
    by_cases hx : x = 0
    · simp [d, hx]
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have : 0 ≤ (1 - t * x) ^ 2 := sq_nonneg _
      linarith
  let s : ℝ := ((1 - t * x) * (r 0 - r0 0) + x * (r 1 - r0 1)) / d
  refine ⟨s, ?_⟩
  ext i
  fin_cases i
  · change r 0 = s * (1 - t * x) + r0 0
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    dsimp only [s]
    field_simp [hd_ne]
    dsimp only [d]
    linear_combination x * hdiff
  · change r 1 = s * x + r0 1
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    dsimp only [s]
    field_simp [hd_ne]
    dsimp only [d]
    linear_combination -(1 - t * x) * hdiff

private lemma mem_line_iff_shear_dual {t : ℝ} {p q r : ℝ²}
    (hxne : (q 0 + t * q 1) - (p 0 + t * p 1) ≠ 0) :
    let m : ℝ := (q 1 - p 1) / ((q 0 + t * q 1) - (p 0 + t * p 1))
    let c : ℝ := m * (p 0 + t * p 1) - p 1
    r ∈ line[ℝ, p, q] ↔ (r 0 + t * r 1) * m + (-r 1) = c := by
  intro m c
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    dsimp only [c, m]
    field_simp [hxne]
    ring
  · intro heq
    let s : ℝ := ((r 0 + t * r 1) - (p 0 + t * p 1)) / ((q 0 + t * q 1) - (p 0 + t * p 1))
    refine ⟨s, ?_⟩
    have hy : s * (q 1 - p 1) + p 1 = r 1 := by
      dsimp only [s]
      dsimp only [c, m] at heq
      field_simp [hxne] at heq ⊢
      linarith
    have hxsum : s * ((q 0 + t * q 1) - (p 0 + t * p 1)) = (r 0 + t * r 1) - (p 0 + t * p 1) := by
      dsimp only [s]
      exact div_mul_cancel₀ _ hxne
    ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      calc s * (q 0 - p 0) + p 0
        _ = s * ((q 0 + t * q 1) - (p 0 + t * p 1)) - t * (s * (q 1 - p 1) + p 1) + (p 0 + t * p 1) := by ring
        _ = ((r 0 + t * r 1) - (p 0 + t * p 1)) - t * r 1 + (p 0 + t * p 1) := by rw [hxsum, hy]
        _ = r 0 := by ring
    · simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      exact hy

private lemma line_eq_of_mem_pair_line {p q a b : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    refine affineSpan_le.mpr ?_
    intro x hx
    rcases hx with rfl | rfl <;> assumption
  have hdir_le : (line[ℝ, a, b]).direction ≤ (line[ℝ, p, q]).direction :=
    AffineSubspace.direction_le hle
  have hfin_ab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin_pq : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, a, b]).direction = (line[ℝ, p, q]).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin_ab, hfin_pq])
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
    ⟨a, left_mem_affineSpan_pair ℝ a b⟩ hle

private lemma fin4_mono {K : ℕ} {i0 i1 i2 i3 : Fin K}
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) :
    ∀ a b : Fin 4, a < b → (![i0, i1, i2, i3] : Fin 4 → Fin K) a < ![i0, i1, i2, i3] b := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact h12.trans h23

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3.H1 := by
  intro ρ hρ
  let K : ℕ := Nat.ceil (4 / ρ) + 4
  have hK4 : 4 ≤ K := by omega
  have hKpos : 0 < K := by omega
  have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let P4 : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard 4
  have hP4_ne : P4.Nonempty := by
    let I0 : Finset (Fin K) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have hI0_card : I0.card = 4 := by
      dsimp only [I0]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff])]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff])]
      rw [Finset.card_pair (by simp [Fin.ext_iff])]
    exact ⟨I0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI0_card⟩⟩
  have hP4_pos : (0 : ℝ) < (P4.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hP4_ne)
  let c : ℝ := (ρ / 2) / (P4.card : ℝ)
  refine ⟨c, div_pos (by positivity) hP4_pos, 4 * K, fun S hN h5 hρcard => ?_⟩
  let Bad : Finset ℝ := (S ×ˢ S).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, htBad⟩ := Infinite.exists_notMem_finset Bad
  have hshear_inj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
    intro p hp q hq hpq heq
    by_cases hy : p 1 = q 1
    · apply hpq
      ext i; fin_cases i
      · change p 0 = q 0; rw [hy] at heq; linarith
      · exact hy
    · have hyne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      have ht_eq : -(p 0 - q 0) / (p 1 - q 1) = t := by
        field_simp [hyne]
        linarith
      exact htBad (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ht_eq⟩)
  let φ (p : ℝ²) : ℝ × ℝ := (p 0 + t * p 1, -p 1)
  have hφ_inj : Set.InjOn φ (S : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hpq
    exact hshear_inj p hp q hq hpq (congrArg Prod.fst heq)
  let A : Finset (ℝ × ℝ) := S.image φ
  have hA_card : A.card = S.card := Finset.card_image_of_injOn hφ_inj
  have hA_fst_inj : Set.InjOn Prod.fst (A : Set (ℝ × ℝ)) := by
    intro u hu v hv heq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    by_cases hpq : p = q
    · rw [hpq]
    · exact (hshear_inj p hp q hq hpq heq).elim
  have hA_mult : ∀ x y : ℝ, (A.filter (fun p => p.1 * x + p.2 = y)).card ≤ 4 := by
    intro x y
    have hsub : A.filter (fun p => p.1 * x + p.2 = y) =
        (S.filter (fun r => (r 0 + t * r 1) * x - r 1 = y)).image φ := by
      ext u
      simp only [A, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, heq⟩
        exact ⟨r, ⟨hr, by simpa [φ, sub_eq_add_neg] using heq⟩, rfl⟩
      · rintro ⟨r, ⟨hr, heq⟩, rfl⟩
        exact ⟨⟨r, hr, rfl⟩, by simpa [φ, sub_eq_add_neg] using heq⟩
    rw [hsub, Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    by_contra hgt
    have hge5 : 5 ≤ (S.filter (fun r => (r 0 + t * r 1) * x - r 1 = y)).card := by omega
    obtain ⟨U, hUsub, hU5⟩ := Finset.exists_subset_card_eq hge5
    have hUS : (U : Set ℝ²) ⊆ (S : Set ℝ²) := fun r hr => (Finset.mem_filter.mp (hUsub hr)).1
    have hUcol : Collinear ℝ (U : Set ℝ²) :=
      collinear_of_linear_eq t x y (U : Set ℝ²) (fun r hr => (Finset.mem_filter.mp (hUsub hr)).2)
    exact h5 (U : Set ℝ²) hUS U.finite_toSet (by rw [Set.ncard_coe_finset, hU5]) hUcol
  let L4 := ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hL4_iff : ∀ L, L ∈ L4 ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      refine Finset.mem_filter.mpr ⟨?_, h⟩
      rcases h.1 with ⟨p, hp, q, hq, _, rfl⟩
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  have hL4_card : L4.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
    have hcoe : (L4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) := by
      ext L; exact hL4_iff L
    exact (Set.ncard_coe_finset L4).symm.trans (congrArg Set.ncard hcoe)
  have hL4_dual : ∀ L ∈ L4, ∃ v : ℝ × ℝ,
      ∀ r ∈ S, r ∈ L ↔ (φ r).1 * v.1 + (φ r).2 = v.2 := by
    intro L hL
    have hLm := (hL4_iff L).mp hL
    rcases hLm.1 with ⟨p, hp, q, hq, hpq, rfl⟩
    have hxne : (q 0 + t * q 1) - (p 0 + t * p 1) ≠ 0 :=
      sub_ne_zero.mpr (hshear_inj p hp q hq hpq).symm
    let m : ℝ := (q 1 - p 1) / ((q 0 + t * q 1) - (p 0 + t * p 1))
    let c0 : ℝ := m * (p 0 + t * p 1) - p 1
    refine ⟨(m, c0), fun r _ => ?_⟩
    exact mem_line_iff_shear_dual hxne
  let dualV (L : AffineSubspace ℝ ℝ²) : ℝ × ℝ :=
    if h : L ∈ L4 then (hL4_dual L h).choose else (0, 0)
  have hdualV_spec : ∀ L ∈ L4, ∀ r ∈ S, r ∈ L ↔ (φ r).1 * (dualV L).1 + (φ r).2 = (dualV L).2 := by
    intro L hL
    dsimp only [dualV]
    rw [dif_pos hL]
    exact (hL4_dual L hL).choose_spec
  have hcard_on_L4 : ∀ L ∈ L4, (S.filter (fun r => r ∈ L)).card = 4 := by
    intro L hL
    have hset : ((S.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x; simp [and_comm]
    have hnc := ((hL4_iff L).mp hL).2
    rw [← hset, Set.ncard_coe_finset] at hnc
    exact hnc
  have hdualV_inj : Set.InjOn dualV (L4 : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have hfilt : S.filter (fun r => r ∈ L1) = S.filter (fun r => r ∈ L2) := by
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr, hr1⟩
        exact ⟨hr, (hdualV_spec L2 hL2 r hr).mpr (heq ▸ (hdualV_spec L1 hL1 r hr).mp hr1)⟩
      · rintro ⟨hr, hr2⟩
        exact ⟨hr, (hdualV_spec L1 hL1 r hr).mpr (heq.symm ▸ (hdualV_spec L2 hL2 r hr).mp hr2)⟩
    have hgt1 : 1 < (S.filter (fun r => r ∈ L1)).card := by rw [hcard_on_L4 L1 hL1]; omega
    obtain ⟨u, hu1, w, hw1, huw⟩ := Finset.one_lt_card.mp hgt1
    have hu2 : u ∈ S.filter (fun r => r ∈ L2) := hfilt ▸ hu1
    have hw2 : w ∈ S.filter (fun r => r ∈ L2) := hfilt ▸ hw1
    rcases ((hL4_iff L1).mp hL1).1 with ⟨p1, _, q1, _, hp1q1, hL1eq⟩
    rcases ((hL4_iff L2).mp hL2).1 with ⟨p2, _, q2, _, hp2q2, hL2eq⟩
    have h1 : line[ℝ, u, w] = L1 := by
      rw [← hL1eq] at hu1 hw1 ⊢
      exact line_eq_of_mem_pair_line hp1q1 huw (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hw1).2
    have h2 : line[ℝ, u, w] = L2 := by
      rw [← hL2eq] at hu2 hw2 ⊢
      exact line_eq_of_mem_pair_line hp2q2 huw (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hw2).2
    exact h1.symm.trans h2
  let V0 : Finset (ℝ × ℝ) := L4.image dualV
  have hV0_card : V0.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
    rw [Finset.card_image_of_injOn hdualV_inj, hL4_card]
  have hV0_four : ∀ v ∈ V0, (A.filter (fun p => p.1 * v.1 + p.2 = v.2)).card = 4 := by
    intro v hv
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hv
    have hfilt : A.filter (fun p => p.1 * (dualV L).1 + p.2 = (dualV L).2) =
        (S.filter (fun r => r ∈ L)).image φ := by
      ext u
      simp only [A, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, heq⟩
        exact ⟨r, ⟨hr, (hdualV_spec L hL r hr).mpr heq⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hrL⟩, rfl⟩
        exact ⟨⟨r, hr, rfl⟩, (hdualV_spec L hL r hr).mp hrL⟩
    rw [hfilt, Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
      hcard_on_L4 L hL]
  let rank (p : ℝ × ℝ) : ℕ := (A.filter (fun q => q.1 < p.1)).card
  have hrank_lt : ∀ p ∈ A, rank p < A.card := by
    intro p hp
    refine Finset.card_lt_card ?_
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hmem : p ∈ A.filter (fun q => q.1 < p.1) := by rw [heq]; exact hp
    exact lt_irrefl p.1 (Finset.mem_filter.mp hmem).2
  have hrank_mono : ∀ p ∈ A, ∀ q ∈ A, p.1 < q.1 → rank p < rank q := by
    intro p hp q _ hpq
    refine Finset.card_lt_card ?_
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
    · obtain ⟨hxA, hxp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxA, hxp.trans hpq⟩
    · have hp_in : p ∈ A.filter (fun x => x.1 < q.1) := Finset.mem_filter.mpr ⟨hp, hpq⟩
      have hp_l : p ∈ A.filter (fun x => x.1 < p.1) := heq ▸ hp_in
      exact lt_irrefl p.1 (Finset.mem_filter.mp hp_l).2
  have hrank_lt_imp : ∀ p ∈ A, ∀ q ∈ A, rank p < rank q → p.1 < q.1 := by
    intro p hp q hq hlt
    rcases lt_trichotomy p.1 q.1 with h1 | h2 | h3
    · exact h1
    · have heq : p = q := hA_fst_inj hp hq h2
      rw [heq] at hlt
      exact (lt_irrefl _ hlt).elim
    · have := hrank_mono q hq p hp h3
      omega
  have hrank_inj : Set.InjOn rank (A : Set (ℝ × ℝ)) := by
    intro p hp q hq heq
    rcases lt_trichotomy p.1 q.1 with h1 | h2 | h3
    · have := hrank_mono p hp q hq h1; omega
    · exact hA_fst_inj hp hq h2
    · have := hrank_mono q hq p hp h3; omega
  let M : ℕ := A.card / K + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hA_lt_KM : A.card < K * M := by
    have hmod := Nat.div_add_mod A.card K
    have hmlt := Nat.mod_lt A.card hKpos
    dsimp only [M]
    nlinarith
  let B (k : Fin K) : Finset (ℝ × ℝ) := A.filter (fun p => rank p / M = (k : ℕ))
  have hB_card : ∀ k : Fin K, (B k).card ≤ M := by
    intro k
    have hsub : (B k).image rank ⊆ Finset.Ico ((k : ℕ) * M) (((k : ℕ) + 1) * M) := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      have hdiv : rank p / M = (k : ℕ) := (Finset.mem_filter.mp hp).2
      have hmod := Nat.div_add_mod (rank p) M
      rw [hdiv] at hmod
      have hmlt := Nat.mod_lt (rank p) hM_pos
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · calc (k : ℕ) * M = M * (k : ℕ) := mul_comm _ _
          _ ≤ M * (k : ℕ) + rank p % M := Nat.le_add_right _ _
          _ = rank p := hmod
      · calc rank p = M * (k : ℕ) + rank p % M := hmod.symm
          _ < M * (k : ℕ) + M := Nat.add_lt_add_left hmlt _
          _ = ((k : ℕ) + 1) * M := by ring
    calc (B k).card
      _ = ((B k).image rank).card :=
          (Finset.card_image_of_injOn (hrank_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
      _ ≤ (Finset.Ico ((k : ℕ) * M) (((k : ℕ) + 1) * M)).card := Finset.card_le_card hsub
      _ = ((k : ℕ) + 1) * M - (k : ℕ) * M := Nat.card_Ico _ _
      _ = M := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  have hB_slopes : ∀ i j : Fin K, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p.1 < q.1 := by
    intro i j hij p hp q hq
    have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
    have hqA : q ∈ A := (Finset.mem_filter.mp hq).1
    have hpi : rank p / M = (i : ℕ) := (Finset.mem_filter.mp hp).2
    have hqj : rank q / M = (j : ℕ) := (Finset.mem_filter.mp hq).2
    have hlt : rank p < rank q := by
      by_contra hge
      have hdiv : rank q / M ≤ rank p / M := Nat.div_le_div_right (not_lt.mp hge)
      have : (i : ℕ) < (j : ℕ) := hij
      omega
    exact hrank_lt_imp p hpA q hqA hlt
  let inter (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
    let x := (pq.2.2 - pq.1.2) / (pq.1.1 - pq.2.1)
    (x, pq.1.1 * x + pq.1.2)
  let Vbad : Finset (ℝ × ℝ) :=
    V0.filter (fun v => ∃ k : Fin K, 2 ≤ ((B k).filter (fun p => p.1 * v.1 + p.2 = v.2)).card)
  let Vgood : Finset (ℝ × ℝ) :=
    V0.filter (fun v => ¬ ∃ k : Fin K, 2 ≤ ((B k).filter (fun p => p.1 * v.1 + p.2 = v.2)).card)
  have hVbad_sub : Vbad ⊆ Finset.univ.biUnion (fun k : Fin K => ((B k).offDiag).image inter) := by
    intro v hv
    obtain ⟨_, k, hk2⟩ := Finset.mem_filter.mp hv
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < ((B k).filter (fun p => p.1 * v.1 + p.2 = v.2)).card)
    obtain ⟨hpB, hpv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqB, hqv⟩ := Finset.mem_filter.mp hq
    have hpA : p ∈ A := (Finset.mem_filter.mp hpB).1
    have hqA : q ∈ A := (Finset.mem_filter.mp hqB).1
    have hfst_ne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr (fun h => hpq (hA_fst_inj hpA hqA h))
    have hv_eq : inter (p, q) = v := by
      have hv1 : (q.2 - p.2) / (p.1 - q.1) = v.1 := by
        field_simp [hfst_ne]
        linarith
      ext
      · exact hv1
      · dsimp only [inter]
        rw [hv1]
        exact hpv
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hpB, hqB, hpq⟩, hv_eq⟩⟩
  have hVbad_le : (Vbad.card : ℝ) ≤ (K : ℝ) * (M : ℝ) ^ 2 := by
    have hnat : Vbad.card ≤ K * M ^ 2 := calc Vbad.card
      _ ≤ (Finset.univ.biUnion (fun k : Fin K => ((B k).offDiag).image inter)).card :=
          Finset.card_le_card hVbad_sub
      _ ≤ ∑ k : Fin K, (((B k).offDiag).image inter).card := Finset.card_biUnion_le
      _ ≤ ∑ k : Fin K, ((B k).offDiag).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _k : Fin K, M ^ 2 := Finset.sum_le_sum fun k _ => by
          rw [Finset.offDiag_card]
          have hbk := hB_card k
          calc (B k).card * (B k).card - (B k).card
            _ ≤ (B k).card * (B k).card := Nat.sub_le _ _
            _ ≤ M * M := Nat.mul_le_mul hbk hbk
            _ = M ^ 2 := by ring
      _ = K * M ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  have hKM2_lt : (K : ℝ) * (M : ℝ) ^ 2 ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by
    have hM_le : (M : ℝ) ≤ (S.card : ℝ) / (K : ℝ) + 1 := by
      have hdiv : ((A.card / K : ℕ) : ℝ) ≤ (A.card : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hKposR]
        exact_mod_cast Nat.div_mul_le_self A.card K
      have hMcast : (M : ℝ) = ((A.card / K : ℕ) : ℝ) + 1 := by simp [M]
      rw [hMcast, ← hA_card]
      linarith
    have h4K : (4 : ℝ) * (K : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN
    have h1le : (1 : ℝ) ≤ (1 / 4) * ((S.card : ℝ) / (K : ℝ)) := by
      have hk : (K : ℝ) ≠ 0 := ne_of_gt hKposR
      rw [show (1 / 4 : ℝ) * ((S.card : ℝ) / (K : ℝ)) = (S.card : ℝ) / (4 * (K : ℝ)) by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hM54 : (M : ℝ) ≤ (5 / 4) * ((S.card : ℝ) / (K : ℝ)) := by linarith
    have hMsq : (M : ℝ) ^ 2 ≤ (25 / 16) * ((S.card : ℝ) / (K : ℝ)) ^ 2 := by
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hK_gt : 4 / ρ < (K : ℝ) := by
      have hc : 4 / ρ ≤ (Nat.ceil (4 / ρ) : ℝ) := Nat.le_ceil _
      have hk : (K : ℝ) = (Nat.ceil (4 / ρ) : ℝ) + 4 := by simp [K]
      linarith
    have hρK : (4 : ℝ) < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK_gt
    have hmul : (K : ℝ) * ((S.card : ℝ) / (K : ℝ)) ^ 2 = (S.card : ℝ) ^ 2 / (K : ℝ) := by
      field_simp [ne_of_gt hKposR]
    have hstep1 : (K : ℝ) * (M : ℝ) ^ 2 ≤ (25 / 16) * ((S.card : ℝ) ^ 2 / (K : ℝ)) := by
      rw [← hmul]
      nlinarith
    have hstep2 : (25 / 16) * ((S.card : ℝ) ^ 2 / (K : ℝ)) ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by
      have h1 : (25 / 16 : ℝ) / (K : ℝ) ≤ ρ / 2 := by
        rw [div_le_iff₀ hKposR]
        linarith
      have h2 : (25 / 16) * ((S.card : ℝ) ^ 2 / (K : ℝ)) = ((25 / 16) / (K : ℝ)) * (S.card : ℝ) ^ 2 := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    exact hstep1.trans hstep2
  have hVgood_ge : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (Vgood.card : ℝ) := by
    have hpart : Vgood.card + Vbad.card = V0.card := by
      have h := Finset.sum_filter_add_sum_filter_not V0
        (fun v => ∃ k : Fin K, 2 ≤ ((B k).filter (fun p => p.1 * v.1 + p.2 = v.2)).card)
        (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      change Vbad.card + Vgood.card = V0.card at h
      omega
    have hpartR : (Vgood.card : ℝ) + (Vbad.card : ℝ) = (V0.card : ℝ) := by exact_mod_cast hpart
    have hV0ge : ρ * (S.card : ℝ) ^ 2 ≤ (V0.card : ℝ) := by rw [hV0_card]; exact hρcard
    linarith
  let blk (p : ℝ × ℝ) : Fin K :=
    if h : rank p / M < K then ⟨rank p / M, h⟩ else ⟨0, hKpos⟩
  have hblk_mem : ∀ p ∈ A, p ∈ B (blk p) := by
    intro p hp
    have hdiv : rank p / M < K := Nat.div_lt_of_lt_mul (lt_trans (hrank_lt p hp) (by rw [mul_comm]; exact hA_lt_KM))
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    simp [blk, dif_pos hdiv]
  let VI (I : Finset (Fin K)) : Finset (ℝ × ℝ) :=
    Vgood.filter (fun v => ∀ k ∈ I, ∃ p ∈ B k, p.1 * v.1 + p.2 = v.2)
  have hVgood_cover : Vgood ⊆ P4.biUnion VI := by
    intro v hv
    obtain ⟨hv0, hno2⟩ := Finset.mem_filter.mp hv
    push Not at hno2
    let Lv := A.filter (fun p => p.1 * v.1 + p.2 = v.2)
    have hLv4 : Lv.card = 4 := hV0_four v hv0
    have hblk_inj : Set.InjOn blk (Lv : Set (ℝ × ℝ)) := by
      intro p hp q hq heq
      by_contra hpq
      have hpA := (Finset.mem_filter.mp hp).1
      have hqA := (Finset.mem_filter.mp hq).1
      have hpB : p ∈ B (blk p) := hblk_mem p hpA
      have hqB : q ∈ B (blk p) := heq ▸ hblk_mem q hqA
      have hpair : ({p, q} : Finset (ℝ × ℝ)) ⊆ (B (blk p)).filter (fun r => r.1 * v.1 + r.2 = v.2) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hpB, (Finset.mem_filter.mp hp).2⟩
        · exact Finset.mem_filter.mpr ⟨hqB, (Finset.mem_filter.mp hq).2⟩
      have hge2 : 2 ≤ ((B (blk p)).filter (fun r => r.1 * v.1 + r.2 = v.2)).card := by
        calc 2 = ({p, q} : Finset (ℝ × ℝ)).card := (Finset.card_pair hpq).symm
          _ ≤ _ := Finset.card_le_card hpair
      exact (not_le.mpr (hno2 (blk p))) hge2
    have hI_mem : Lv.image blk ∈ P4 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injOn hblk_inj, hLv4]
    refine Finset.mem_biUnion.mpr ⟨Lv.image blk, hI_mem, Finset.mem_filter.mpr ⟨hv, ?_⟩⟩
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨p, hblk_mem p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hsum_VI : (Vgood.card : ℝ) ≤ ∑ I ∈ P4, ((VI I).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hVgood_cover).trans Finset.card_biUnion_le
  have hex_I : ∃ I ∈ P4, (Vgood.card : ℝ) / (P4.card : ℝ) ≤ ((VI I).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hP4_ne hall
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hP4_pos)] at hlt
    linarith
  obtain ⟨I, hIP4, hVI_ge⟩ := hex_I
  have hI4 : I.card = 4 := (Finset.mem_powersetCard.mp hIP4).2
  obtain ⟨i0, i1, i2, i3, h01, h12, h23, hIeq⟩ := exists_sorted_four_fin hI4
  let idx : Fin 4 → Fin K := ![i0, i1, i2, i3]
  have hidx_mono : ∀ a b : Fin 4, a < b → idx a < idx b := fin4_mono h01 h12 h23
  let F : Fin 4 → Finset (ℝ × ℝ) := fun j => B (idx j)
  have hF_sub_A : Finset.univ.biUnion F ⊆ A := by
    intro p hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpj).1
  refine ⟨F, VI I, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [← hA_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · exact hA_fst_inj.mono (Finset.coe_subset.mpr hF_sub_A)
  · intro a b hab p hp q hq
    exact hB_slopes (idx a) (idx b) (hidx_mono a b hab) p hp q hq
  · intro x y
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hF_sub_A)).trans (hA_mult x y)
  · intro v hv j
    have hmem : idx j ∈ I := by
      rw [hIeq]
      fin_cases j <;> simp [idx]
    exact (Finset.mem_filter.mp hv).2 (idx j) hmem
  · dsimp only [c]
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hVgood_ge hP4_pos.le).trans hVI_ge
