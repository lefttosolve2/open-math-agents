import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3_H1_R2

-- Step Erdos101.erdos_101.R18.H2.R3.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R18.H2.R3.H1.R2
-- H2 := if a fraction e of the points b of S have at least t |S| points a with line[a, b] a
-- four-point line, there is a large subconfiguration T where every point has at least t e |T| / 8.
-- Proof: for b in T the points a != b with line[a, b] a four-point line of T are the disjoint union
-- over the four-point lines through b of their 3 other points, so this count is 3 times the number
-- of such lines. Prune points lying on fewer than c |T| four-point lines (c = t e / 24) by strong
-- induction: deleting a kills only the lines through a, so at most c |S|^2 lines are lost, while
-- double counting gives 4 lines(S) >= (t / 3) e |S|^2 = 8 c |S|^2. At least c |S|^2 lines survive,
-- and a set T determines at most |T| |S| lines, so |T| >= c |S| >= M once |S| >= 24 M / (t e).

open EuclideanGeometry
open scoped Classical

namespace OMA.E101EF5

lemma fin4 (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply ((T ×ˢ T).finite_toSet.image (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2])).subset
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
  exact ⟨(p, q), by simp [Finset.mem_coe.1 hp, Finset.mem_coe.1 hq], rfl⟩

lemma card_le (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ T.card * T.card := by
  have hsub : linesWithPointsFor 4 (T : Set ℝ²) ⊆
      (((T ×ˢ T).image (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) : Finset _) : Set _) := by
    rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
    rw [Finset.coe_image]
    exact ⟨(p, q), by simp [Finset.mem_coe.1 hp, Finset.mem_coe.1 hq], rfl⟩
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ (T ×ˢ T).card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

lemma lines_mono {U V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hVU : V ⊆ U)
    (h : ∀ p ∈ U, p ∈ L → p ∈ V) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, hpqL⟩, hcard⟩ := hL
  have hpL : p ∈ L := by rw [← hpqL]; exact left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ L := by rw [← hpqL]; exact right_mem_affineSpan_pair ℝ p q
  have heq : (L : Set ℝ²) ∩ (V : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, SetLike.mem_coe]
    constructor
    · rintro ⟨hx, hxV⟩; exact ⟨hx, hVU hxV⟩
    · rintro ⟨hx, hxU⟩; exact ⟨hx, h x hxU hx⟩
  refine ⟨⟨p, ?_, q, ?_, hpq, hpqL⟩, ?_⟩
  · exact Finset.mem_coe.2 (h p (Finset.mem_coe.1 hp) hpL)
  · exact Finset.mem_coe.2 (h q (Finset.mem_coe.1 hq) hqL)
  · rw [heq]; exact hcard

lemma erase_le (T : Finset ℝ²) (a : ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard +
        (linesWithPointsFor 4 ((T.erase a : Finset ℝ²) : Set ℝ²)).ncard := by
  refine (Set.ncard_le_ncard ?_
    (((fin4 T).subset (Set.sep_subset _ _)).union (fin4 _))).trans (Set.ncard_union_le _ _)
  intro L hL
  by_cases ha : a ∈ L
  · exact Or.inl ⟨hL, ha⟩
  · right
    refine lines_mono hL (Finset.erase_subset _ _) ?_
    intro p hp hpL
    exact Finset.mem_erase.2 ⟨by rintro rfl; exact ha hpL, hp⟩

lemma sum_deg (S : Finset ℝ²) :
    ∑ a ∈ S, {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard =
      4 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  set F := (fin4 S).toFinset with hF
  have h1 : ∀ a, {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard =
      (F.filter (fun L => a ∈ L)).card := by
    intro a
    rw [← Set.ncard_coe_finset]
    congr 1
    ext L
    simp [F]
  have h2 : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = F.card := by
    rw [← Set.ncard_coe_finset]
    simp [F]
  have h3 : ∀ L ∈ F, (S.filter (fun a => a ∈ L)).card = 4 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).1 hL
    rw [← hL'.2, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [h1, h2]
  calc ∑ a ∈ S, (F.filter (fun L => a ∈ L)).card
        = ∑ a ∈ S, ∑ L ∈ F, if a ∈ L then 1 else 0 :=
          Finset.sum_congr rfl (fun a _ => Finset.card_filter _ _)
    _ = ∑ L ∈ F, ∑ a ∈ S, if a ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ F, (S.filter (fun a => a ∈ L)).card :=
          Finset.sum_congr rfl (fun L _ => (Finset.card_filter _ _).symm)
    _ = ∑ L ∈ F, 4 := Finset.sum_congr rfl h3
    _ = 4 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma prune (S : Finset ℝ²) (c : ℝ) (hc : 0 ≤ c) :
    ∀ (k : ℕ) (T : Finset ℝ²), T.card = k → T ⊆ S → ∃ T' ⊆ T,
      ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤
        (linesWithPointsFor 4 (T' : Set ℝ²)).ncard + c * S.card * ((T.card : ℝ) - T'.card) ∧
      ∀ a ∈ T', c * T'.card ≤
        ({L ∈ linesWithPointsFor 4 (T' : Set ℝ²) | a ∈ L}.ncard : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk hTS
    by_cases hall : ∀ a ∈ T, c * T.card ≤
        ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard : ℝ)
    · exact ⟨T, subset_rfl, by simp, hall⟩
    · push_neg at hall
      obtain ⟨a, ha, hlow⟩ := hall
      have hcard : (T.erase a).card + 1 = T.card := Finset.card_erase_add_one ha
      obtain ⟨T', hT', hineq, hdeg⟩ := ih (T.erase a).card (by omega) (T.erase a) rfl
        ((Finset.erase_subset _ _).trans hTS)
      refine ⟨T', hT'.trans (Finset.erase_subset _ _), ?_, hdeg⟩
      have he : ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤
          ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard : ℝ) +
            (linesWithPointsFor 4 ((T.erase a : Finset ℝ²) : Set ℝ²)).ncard := by
        exact_mod_cast erase_le T a
      have hTS' : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
      have hcard' : ((T.erase a).card : ℝ) = T.card - 1 := by
        rw [← hcard]; push_cast; ring
      have hm : c * T.card ≤ c * S.card := mul_le_mul_of_nonneg_left hTS' hc
      have hx : c * S.card * (((T.erase a).card : ℝ) - T'.card) =
          c * S.card * ((T.card : ℝ) - T'.card) - c * S.card := by
        rw [hcard']; ring
      linarith


lemma four_pts {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) : (T.filter (fun p => p ∈ L)).card = 4 := by
  rw [← hL.2, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

lemma line_of {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

lemma pd_eq (T : Finset ℝ²) (b : ℝ²) (hb : b ∈ T) :
    (T.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card =
      3 * {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | b ∈ L}.ncard := by
  set F := (fin4 T).toFinset.filter (fun L => b ∈ L) with hFdef
  have hF : {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | b ∈ L}.ncard = F.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext L
    simp [F]
  have h3 : ∀ L ∈ F, ((T.filter (fun p => p ∈ L)).erase b).card = 3 := by
    intro L hL
    obtain ⟨hL1, hbL⟩ := Finset.mem_filter.1 hL
    have hL' := (Set.Finite.mem_toFinset _).1 hL1
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hb, hbL⟩), four_pts hL']
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (T.filter (fun p => p ∈ L)).erase b) := by
    intro L hL M hM hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a haL haM
    obtain ⟨hab, haL'⟩ := Finset.mem_erase.1 haL
    obtain ⟨-, haM'⟩ := Finset.mem_erase.1 haM
    obtain ⟨hL1, hbL⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hL)
    obtain ⟨hM1, hbM⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hM)
    apply hne
    rw [← line_of ((Set.Finite.mem_toFinset _).1 hL1) (Finset.mem_filter.1 haL').2 hbL hab,
      line_of ((Set.Finite.mem_toFinset _).1 hM1) (Finset.mem_filter.1 haM').2 hbM hab]
  have hset : T.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²)) =
      F.biUnion (fun L => (T.filter (fun p => p ∈ L)).erase b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, F,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨haT, hab, hl⟩
      exact ⟨line[ℝ, a, b], ⟨hl, right_mem_affineSpan_pair ℝ a b⟩, hab, haT,
        left_mem_affineSpan_pair ℝ a b⟩
    · rintro ⟨L, ⟨hL, hbL⟩, hab, haT, haL⟩
      exact ⟨haT, hab, by rw [line_of hL haL hbL hab]; exact hL⟩
  rw [hset, Finset.card_biUnion hdisj, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul,
    hF, mul_comm]

lemma prune_main (S : Finset ℝ²) (u d : ℝ) (hu : 0 < u) (hd : 0 < d)
    (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hrich : d * S.card ≤ ((S.filter (fun a => u * (S.card : ℝ) ≤
      {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)).card : ℝ)) :
    ∃ T : Finset ℝ², T ⊆ S ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      u * d / 8 * S.card ≤ T.card ∧
      ∀ a ∈ T, u * d / 8 * T.card ≤
        {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard := by
  set c := u * d / 8 with hcdef
  have hc : 0 ≤ c := by positivity
  obtain ⟨T, hTS, hineq, hdeg⟩ := prune S c hc S.card S rfl subset_rfl
  refine ⟨T, hTS, NonCollinearFor.subset (Finset.coe_subset.2 hTS) hcap, ?_, hdeg⟩
  have hsum := sum_deg S
  have hsumR : ∑ a ∈ S, ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard : ℝ) =
      4 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    exact_mod_cast hsum
  have hR : ((S.filter (fun a => u * (S.card : ℝ) ≤
      {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)).card : ℝ) * (u * S.card) ≤
      ∑ a ∈ S, ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc _ ≤ ∑ a ∈ S.filter (fun a => u * (S.card : ℝ) ≤
          {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard),
            ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard : ℝ) :=
          Finset.sum_le_sum (fun a ha => (Finset.mem_filter.1 ha).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
  have hTle : ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤ T.card * S.card := by
    have h1 := card_le T
    have h2 : T.card * T.card ≤ T.card * S.card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card hTS)
    exact_mod_cast h1.trans h2
  have hTS' : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]; simp
  · have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hpos
    have h1 : d * S.card * (u * S.card) ≤
        ((S.filter (fun a => u * (S.card : ℝ) ≤
          {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)).card : ℝ) * (u * S.card) :=
      mul_le_mul_of_nonneg_right hrich (by positivity)
    have h2 : c * S.card * ((S.card : ℝ) - T.card) ≤ c * S.card * S.card :=
      mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)])
        (by positivity)
    have hc8 : c * S.card * S.card * 8 = d * S.card * (u * S.card) := by rw [hcdef]; ring
    have key : c * S.card * S.card ≤ T.card * S.card := by linarith
    exact le_of_mul_le_mul_right key hSpos

end OMA.E101EF5

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2.H2 := by
  intro t e ht he M
  obtain ⟨N, hN⟩ := exists_nat_ge (24 * M / (t * e))
  refine ⟨N, ?_⟩
  intro S hS hcap hrich
  have hset : S.filter (fun b => t * (S.card : ℝ) ≤ ((S.filter (fun a => a ≠ b ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)) =
      S.filter (fun b => t / 3 * (S.card : ℝ) ≤
        {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}.ncard) := by
    apply Finset.filter_congr
    intro b hb
    rw [OMA.E101EF5.pd_eq S b hb]
    push_cast
    constructor <;> intro h <;> linarith
  rw [hset] at hrich
  obtain ⟨T, hTS, hTc, hsize, hdeg⟩ :=
    OMA.E101EF5.prune_main S (t / 3) e (by positivity) he hcap hrich
  refine ⟨T, hTS, ?_, hTc, ?_⟩
  · have hte : 0 < t * e := by positivity
    have h1 : (24 * M / (t * e) : ℝ) ≤ S.card := hN.trans (by exact_mod_cast hS)
    rw [div_le_iff₀ hte] at h1
    have h2 : (M : ℝ) ≤ t / 3 * e / 8 * S.card := by nlinarith
    exact_mod_cast h2.trans hsize
  · intro b hb
    rw [OMA.E101EF5.pd_eq T b hb]
    push_cast
    have := hdeg b hb
    nlinarith
