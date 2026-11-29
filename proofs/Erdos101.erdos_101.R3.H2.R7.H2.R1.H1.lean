import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R7.H2.R1.H1`

Four-point lines of `T` that meet the anchor set `B` are spanned by a pair in `B × T`, so
there are at most `|B| |T|` of them. Since `|B|^2 ≤ 3 |T|` and `|T| ≥ 12 s^2`, we get
`2 s |B| ≤ |T|`. So the anchor-free four-point lines `A0` satisfy `4 s |A0| ≥ 2 |T|^2`.
Each line of `A0` has all four of its `T`-points in `U = T \ B`. We maximize
`|A(X)| - (|T| / (4 s)) |X|` over `X ⊆ U`, where `A(X)` is the set of lines of `A0` whose
`U`-points all lie in `X`. A maximizer has minimum degree at least `|T| / (4 s)` and loses
at most `|T|^2 / (4 s)` lines.
-/

namespace OMAProofR3H2R7H2R1H1

open EuclideanGeometry
open scoped Classical

lemma line_through {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma exists_two {X : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : ((L : Set ℝ²) ∩ X).ncard = 4) :
    ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  have hfin : ((L : Set ℝ²) ∩ X).Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega)
  exact ⟨a, ha.2, b, hb.2, hab, ha.1, hb.1⟩

theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1.H1 := by
  intro s hs
  refine ⟨12 * s ^ 2, ?_⟩
  intro T B hN _hnc hBT hBsq hL4
  set U : Finset ℝ² := T \ B with hU
  have hUT : U ⊆ T := Finset.sdiff_subset
  let F : Finset (AffineSubspace ℝ ℝ²) :=
    ((T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => line[ℝ, pq.1, pq.2])
  have hFsub : ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), L ∈ F := by
    rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩, rfl⟩
  let L4 : Finset (AffineSubspace ℝ ℝ²) :=
    F.filter (fun L => L ∈ linesWithPointsFor 4 (T : Set ℝ²))
  have hL4card : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = L4.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext L
    simp only [L4, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨hFsub L h, h⟩, fun h => h.2⟩
  let A0 : Finset (AffineSubspace ℝ ℝ²) := L4.filter (fun L => ∀ b ∈ B, b ∉ L)
  let M : Finset (AffineSubspace ℝ ℝ²) := L4.filter (fun L => ¬ ∀ b ∈ B, b ∉ L)
  have hsplit : A0.card + M.card = L4.card := Finset.card_filter_add_card_filter_not _
  have hM : M.card ≤ B.card * T.card := by
    have hsub : M ⊆ (B ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2]) := by
      intro L hL
      obtain ⟨hL', hb⟩ := Finset.mem_filter.mp hL
      have hL4' : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (Finset.mem_filter.mp hL').2
      push Not at hb
      obtain ⟨b, hbB, hbL⟩ := hb
      obtain ⟨p, hpT, q, hqT, hpq, hpL, hqL⟩ := exists_two hL4'.2
      by_cases hpb : p = b
      · subst hpb
        exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hbB, hqT⟩,
          line_through hL4' hpL hqL hpq⟩
      · exact Finset.mem_image.mpr ⟨(b, p), Finset.mem_product.mpr ⟨hbB, hpT⟩,
          line_through hL4' hbL hpL (Ne.symm hpb)⟩
    calc M.card ≤ ((B ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2])).card :=
          Finset.card_le_card hsub
      _ ≤ (B ×ˢ T).card := Finset.card_image_le
      _ = B.card * T.card := Finset.card_product _ _
  -- 2 s |B| ≤ |T|
  have hB2 : 2 * s * B.card ≤ T.card := by
    by_contra h
    push Not at h
    have h1 : T.card * T.card < (2 * s * B.card) * (2 * s * B.card) :=
      Nat.mul_self_lt_mul_self h
    have h2 : (2 * s * B.card) * (2 * s * B.card) = 4 * s ^ 2 * B.card ^ 2 := by ring
    have h3 : 4 * s ^ 2 * B.card ^ 2 ≤ 4 * s ^ 2 * (3 * T.card) :=
      Nat.mul_le_mul_left _ hBsq
    have h4 : 4 * s ^ 2 * (3 * T.card) = (12 * s ^ 2) * T.card := by ring
    have h5 : (12 * s ^ 2) * T.card ≤ T.card * T.card := Nat.mul_le_mul_right _ hN
    omega
  -- pruning
  let Aof : Finset ℝ² → Finset (AffineSubspace ℝ ℝ²) :=
    fun X => A0.filter (fun L => ∀ p ∈ U, p ∈ L → p ∈ X)
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  set c : ℝ := (T.card : ℝ) / (4 * s) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc4 : (4 * s : ℝ) * c = T.card := by rw [hc]; field_simp
  let g : Finset ℝ² → ℝ := fun X => ((Aof X).card : ℝ) - c * X.card
  obtain ⟨X, hXmem, hmax⟩ := U.powerset.exists_max_image g ⟨U, Finset.mem_powerset_self U⟩
  have hXU : X ⊆ U := Finset.mem_powerset.mp hXmem
  refine ⟨X, hXU, Aof X, ?_, ?_, ?_⟩
  · -- lines are 4-lines of X
    intro L hL
    obtain ⟨hA0, hcov⟩ := Finset.mem_filter.mp hL
    obtain ⟨hL4m, hnoB⟩ := Finset.mem_filter.mp hA0
    have hLT : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (Finset.mem_filter.mp hL4m).2
    have heq : (L : Set ℝ²) ∩ (X : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨hxL, hxX⟩; exact ⟨hxL, hUT (hXU hxX)⟩
      · rintro ⟨hxL, hxT⟩
        have hxB : x ∉ B := fun hxB => hnoB x hxB hxL
        have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hxT, hxB⟩
        exact ⟨hxL, hcov x hxU hxL⟩
    have h4 : ((L : Set ℝ²) ∩ (X : Set ℝ²)).ncard = 4 := by rw [heq]; exact hLT.2
    obtain ⟨p, hpX, q, hqX, hpq, hpL, hqL⟩ := exists_two h4
    exact ⟨⟨p, hpX, q, hqX, hpq, line_through hLT hpL hqL hpq⟩, h4⟩
  · -- size
    have hAU : Aof U = A0 := by
      apply Finset.filter_true_of_mem
      intro L _ p hp _; exact hp
    have h1 : g U ≤ g X := hmax U (Finset.mem_powerset_self U)
    simp only [g, hAU] at h1
    have hUc : (U.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hUT
    have hXc : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    have hL4R : ((T.card ^ 2 : ℕ) : ℝ) ≤ ((s * L4.card : ℕ) : ℝ) := by
      rw [← hL4card]; exact_mod_cast hL4
    have hsplitR : (A0.card : ℝ) + M.card = L4.card := by exact_mod_cast hsplit
    have hMR : (M.card : ℝ) ≤ B.card * T.card := by exact_mod_cast hM
    have hB2R : 2 * (s : ℝ) * B.card ≤ T.card := by exact_mod_cast hB2
    push_cast at hL4R
    have hTnn : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    -- 4s |Aof X| ≥ 4s|A0| - 4s c |U| ≥ 4s|A0| - |T|^2
    have k1 : (4 * s : ℝ) * (A0.card - c * U.card) ≤ (4 * s : ℝ) * (Aof X).card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hc0 hXc]
    have k2 : (4 * s : ℝ) * (c * U.card) ≤ (T.card : ℝ) * T.card := by
      rw [← mul_assoc, hc4]; exact mul_le_mul_of_nonneg_left hUc hTnn
    have k3 : (s : ℝ) * (B.card * T.card) * 2 ≤ (T.card : ℝ) * T.card := by
      nlinarith [mul_le_mul_of_nonneg_right hB2R hTnn]
    have k4 : (s : ℝ) * M.card ≤ (s : ℝ) * (B.card * T.card) :=
      mul_le_mul_of_nonneg_left hMR hspos.le
    have goalR : ((T.card : ℝ)) ^ 2 ≤ (4 * s : ℝ) * (Aof X).card := by nlinarith
    exact_mod_cast goalR
  · -- min degree
    intro p hp
    have hpU : p ∈ U := hXU hp
    have herase : Aof (X.erase p) = (Aof X).filter (fun L => p ∉ L) := by
      ext L
      simp only [Aof, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hA0, h⟩
        exact ⟨⟨hA0, fun q hq hqL => (h q hq hqL).2⟩, fun hpL => (h p hpU hpL).1 rfl⟩
      · rintro ⟨⟨hA0, h⟩, hpL⟩
        exact ⟨hA0, fun q hq hqL => ⟨fun hqp => hpL (hqp ▸ hqL), h q hq hqL⟩⟩
    have hsp : ((Aof X).filter (fun L => p ∈ L)).card +
        ((Aof X).filter (fun L => ¬ p ∈ L)).card = (Aof X).card :=
      Finset.card_filter_add_card_filter_not _
    have hmem : X.erase p ∈ U.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hXU)
    have h1 : g (X.erase p) ≤ g X := hmax _ hmem
    simp only [g, herase] at h1
    have hcardE : ((X.erase p).card : ℝ) + 1 = X.card := by
      exact_mod_cast Finset.card_erase_add_one hp
    have hspR : (((Aof X).filter (fun L => p ∈ L)).card : ℝ) +
        (((Aof X).filter (fun L => ¬ p ∈ L)).card : ℝ) = (Aof X).card := by
      exact_mod_cast hsp
    have hdeg : c ≤ (((Aof X).filter (fun L => p ∈ L)).card : ℝ) := by nlinarith
    have : (T.card : ℝ) ≤ (4 * s : ℝ) * (((Aof X).filter (fun L => p ∈ L)).card : ℝ) := by
      rw [← hc4]; exact mul_le_mul_of_nonneg_left hdeg (by positivity)
    exact_mod_cast this

end OMAProofR3H2R7H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1.H1 := OMAProofR3H2R7H2R1H1.main
