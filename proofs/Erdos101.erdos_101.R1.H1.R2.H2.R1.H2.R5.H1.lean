import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5

/-!
# High-degree `W0` pruning for 4-partite line families

Partitioning `B'` by the unique point of `W0` on each line and keeping only those
points `p ∈ W0` with at least `(η / 2) * S.card` incident lines removes at most
`W0.card * ((η / 2) * S.card) ≤ (η / 2) * S.card ^ 2` lines, leaving at least
`(η / 2) * S.card ^ 2` lines in `B''`. Each point `p ∈ W0'` lies on at most `W1.card ≤ S.card`
lines of `B''` because distinct lines through `p` meet `W1` in distinct points, so
`(η / 2) * S.card ^ 2 ≤ B''.card ≤ W0'.card * S.card`, yielding `(η / 2) * S.card ≤ W0'.card`.
-/

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5
-- Credit: @tarnhold

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_mem_of_ne {a b p q : ℝ²} (hp : p ∈ line[ℝ, a, b])
    (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) : line[ℝ, a, b] = line[ℝ, p, q] := by
  obtain ⟨tp, htp⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨tq, htq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have hne : tq - tp ≠ 0 := by
    intro h0
    have hteq : tp = tq := by linarith
    exact hpq (by rw [← htp, ← htq, hteq])
  ext x
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - tp) / (tq - tp), ?_⟩
    rw [← htp, ← htq]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  · rintro ⟨s, rfl⟩
    refine ⟨tp + s * (tq - tp), ?_⟩
    rw [← htp, ← htq]
    ext i
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1 := by
  intro η hη S W0 W1 W2 W3 hW0 hW1 _ _ h01 _ _ _ _ _ B' hB' hlines
  let W0' := W0.filter fun p => (η / 2) * (S.card : ℝ) ≤ (B'.filter fun L => p ∈ L).card
  let B'' := B'.filter fun L => ∃ p ∈ W0', p ∈ L
  have hB''_filter : ∀ p ∈ W0', B''.filter (fun L => p ∈ L) = B'.filter (fun L => p ∈ L) := by
    intro p hp
    ext L
    simp only [B'', Finset.mem_filter]
    constructor
    · rintro ⟨⟨hLB, _⟩, hpL⟩
      exact ⟨hLB, hpL⟩
    · rintro ⟨hLB, hpL⟩
      exact ⟨⟨hLB, p, hp, hpL⟩, hpL⟩
  have hpart_B' : B'.card = ∑ p ∈ W0, (B'.filter fun L => p ∈ L).card := by
    have h1 : B'.card = ∑ L ∈ B', (W0.filter fun p => p ∈ L).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun L hL => ?_
      exact (hlines L hL).2.1.symm
    rw [h1]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hpart_B'' : B''.card = ∑ p ∈ W0', (B''.filter fun L => p ∈ L).card := by
    have h1 : B''.card = ∑ L ∈ B'', (W0'.filter fun p => p ∈ L).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun L hL => ?_
      obtain ⟨hLB, p, hpW0', hpL⟩ := Finset.mem_filter.mp hL
      have hcard1 := (hlines L hLB).2.1
      obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hcard1
      have hpW0 : p ∈ W0 := (Finset.mem_filter.mp hpW0').1
      have hp_in : p ∈ W0.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hpW0, hpL⟩
      rw [hqeq, Finset.mem_singleton] at hp_in
      subst hp_in
      have hsub : W0'.filter (fun x => x ∈ L) = {p} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxW0', hxL⟩
          have hx_in : x ∈ W0.filter (fun y => y ∈ L) :=
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxW0').1, hxL⟩
          rw [hqeq, Finset.mem_singleton] at hx_in
          exact hx_in
        · rintro rfl
          exact ⟨hpW0', hpL⟩
      rw [hsub, Finset.card_singleton]
    rw [h1]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hW0'_one : ∀ L ∈ B'', (W0'.filter fun p => p ∈ L).card = 1 := by
    intro L hL
    obtain ⟨hLB, p, hpW0', hpL⟩ := Finset.mem_filter.mp hL
    have hcard1 := (hlines L hLB).2.1
    obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hcard1
    have hpW0 : p ∈ W0 := (Finset.mem_filter.mp hpW0').1
    have hp_in : p ∈ W0.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hpW0, hpL⟩
    rw [hqeq, Finset.mem_singleton] at hp_in
    subst hp_in
    have hsub : W0'.filter (fun x => x ∈ L) = {p} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxW0', hxL⟩
        have hx_in : x ∈ W0.filter (fun y => y ∈ L) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxW0').1, hxL⟩
        rw [hqeq, Finset.mem_singleton] at hx_in
        exact hx_in
      · rintro rfl
        exact ⟨hpW0', hpL⟩
    rw [hsub, Finset.card_singleton]
  have hB''_card : (η / 2) * (S.card : ℝ) ^ 2 ≤ (B''.card : ℝ) := by
    let Wlow := W0.filter fun p => ¬ ((η / 2) * (S.card : ℝ) ≤ (B'.filter fun L => p ∈ L).card)
    have hdisj : Disjoint W0' Wlow := Finset.disjoint_filter.mpr fun _ _ h hn => hn h
    have hunion : W0' ∪ Wlow = W0 := by
      ext p; simp only [Finset.mem_union, W0', Wlow, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp; by_cases h : (η / 2) * (S.card : ℝ) ≤ (B'.filter fun L => p ∈ L).card
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
    have hsum_split : B'.card = B''.card + ∑ p ∈ Wlow, (B'.filter fun L => p ∈ L).card := by
      rw [hpart_B', ← hunion, Finset.sum_union hdisj, hpart_B'']
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hB''_filter p hp]
    have hlow_bound : ((∑ p ∈ Wlow, (B'.filter fun L => p ∈ L).card : ℕ) : ℝ) ≤
        (Wlow.card : ℝ) * ((η / 2) * (S.card : ℝ)) := by
      rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlt := (Finset.mem_filter.mp hp).2
      linarith
    have hWlow_le : (Wlow.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card ((Finset.filter_subset _ W0).trans hW0))
    have hsplitR : (B'.card : ℝ) = (B''.card : ℝ) +
        ((∑ p ∈ Wlow, (B'.filter fun L => p ∈ L).card : ℕ) : ℝ) := by
      exact_mod_cast hsum_split
    have hprod_le : (Wlow.card : ℝ) * ((η / 2) * (S.card : ℝ)) ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
      have hnn : 0 ≤ (η / 2) * (S.card : ℝ) := by positivity
      nlinarith
    linarith
  have hdeg_le : ∀ p ∈ W0', (B''.filter fun L => p ∈ L).card ≤ S.card := by
    intro p hpW0'
    have hpW0 : p ∈ W0 := (Finset.mem_filter.mp hpW0').1
    have hex : ∀ L : B''.filter (fun L => p ∈ L), ∃ q ∈ W1, q ∈ L.val := by
      intro L
      have hLB' : L.val ∈ B' := (Finset.mem_filter.mp (Finset.mem_filter.mp L.property).1).1
      have hcard1 := (hlines L.val hLB').2.2.1
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (W1.filter fun x => x ∈ L.val).card)
      exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
    choose f hfW1 hfL using hex
    let g : B''.filter (fun L => p ∈ L) → W1 := fun L => ⟨f L, hfW1 L⟩
    have hg_inj : Function.Injective g := by
      intro L1 L2 heq
      have hfq : f L1 = f L2 := congrArg Subtype.val heq
      have hpne : p ≠ f L1 := fun h =>
        Finset.disjoint_left.mp h01 hpW0 (h ▸ hfW1 L1)
      have hL1_eq : L1.val = line[ℝ, p, f L1] := by
        have hLB' := (Finset.mem_filter.mp (Finset.mem_filter.mp L1.property).1).1
        obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := (hlines L1.val hLB').1
        rw [← hab]
        exact line_eq_of_mem_of_ne (hab.symm ▸ (Finset.mem_filter.mp L1.property).2) (hab.symm ▸ hfL L1) hpne
      have hL2_eq : L2.val = line[ℝ, p, f L1] := by
        have hLB' := (Finset.mem_filter.mp (Finset.mem_filter.mp L2.property).1).1
        obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := (hlines L2.val hLB').1
        rw [← hab]
        exact line_eq_of_mem_of_ne (hab.symm ▸ (Finset.mem_filter.mp L2.property).2) (hab.symm ▸ hfq ▸ hfL L2) hpne
      exact Subtype.ext (hL1_eq.trans hL2_eq.symm)
    have hcard_le : (B''.filter fun L => p ∈ L).card ≤ W1.card := by
      have h := Fintype.card_le_of_injective g hg_inj
      simpa only [Fintype.card_coe] using h
    exact hcard_le.trans (Finset.card_le_card hW1)
  have hW0'_card : (η / 2) * (S.card : ℝ) ≤ (W0'.card : ℝ) := by
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := by positivity
      have hsum_le : B''.card ≤ W0'.card * S.card := by
        rw [hpart_B'']
        calc ∑ p ∈ W0', (B''.filter fun L => p ∈ L).card
            ≤ ∑ _p ∈ W0', S.card := Finset.sum_le_sum fun p hp => hdeg_le p hp
          _ = W0'.card * S.card := by simp
      have hsum_leR : (B''.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast hsum_le
      nlinarith
  refine ⟨W0', Finset.filter_subset _ W0, B'', Finset.filter_subset _ B', hW0'_card, hB''_card,
    hW0'_one, ?_⟩
  intro p hp
  rw [hB''_filter p hp]
  exact (Finset.mem_filter.mp hp).2
