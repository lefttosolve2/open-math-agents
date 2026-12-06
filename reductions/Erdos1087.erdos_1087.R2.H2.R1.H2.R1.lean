import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1
import Mathlib

/-!
# Isosceles triples and weighted perpendicular bisectors

Each ordered base pair has one bisector. Its weight is the number of ordered pairs sharing
that bisector, and its occupancy is the number of sample points on it. Counting pairs of
apices removes the lines where the weight is small relative to occupancy. Counting pairs of
lines through each apex shows that all lines with at least twice the square root of the
sample size contribute only quadratically. The two remaining estimates separate bisectors
reflecting at most the square root of the sample size in ordered pairs from those reflecting
more pairs.
-/

-- Credit: @magnusbjorklof. The three-point witness lemma below is adapted from @asieke.
namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R1_H2_R1
open Finset AffineSubspace
open scoped EuclideanGeometry Classical Affine



private theorem line_eq {x y : ℝ²} {L : (AffineSubspace ℝ ℝ²)} (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) (hproper : L ≠ ⊤) : line[ℝ,x,y] = L := by
  have hle : line[ℝ,x,y] ≤ L := affineSpan_pair_le_of_mem_of_mem hx hy
  have hdir := direction_le hle
  have hlt := Submodule.finrank_lt (fun h => hproper ((direction_eq_top_iff_of_nonempty ⟨x,hx⟩).mp h))
  have hone : Module.finrank ℝ (line[ℝ,x,y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hne)]
  have htwo : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  apply eq_of_direction_eq_of_nonempty_of_le _ ⟨x,left_mem_affineSpan_pair _ _ _⟩ hle
  apply Submodule.eq_of_le_of_finrank_eq hdir
  have := Submodule.finrank_mono hdir
  omega

private theorem sum_weights (P : Finset ℝ²) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let weight (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (Q.offDiag.filter (axis · = L)).card
    ∑ L ∈ axes P, weight P L ≤ P.card ^ 2 := by
  intro axis axes weight
  unfold weight
  rw [sum_card_fiberwise_eq_card_filter P.offDiag (axes P) axis]
  exact (card_filter_le _ _).trans (by rw [offDiag_card,pow_two]; omega)

/-- A bisector and one endpoint determine the other endpoint. -/
private theorem same_reflection {x y z : ℝ²} (h : perpBisector x y = perpBisector x z) : y = z := by
  have ha := mem_perpBisector_iff_inner_pointReflection_vsub_eq_zero.mp
    (h ▸ midpoint_mem_perpBisector x y : midpoint ℝ x y ∈ perpBisector x z)
  have hb := mem_perpBisector_iff_inner_pointReflection_vsub_eq_zero.mp
    (h.symm ▸ midpoint_mem_perpBisector x z : midpoint ℝ x z ∈ perpBisector x y)
  simp only [Equiv.pointReflection_midpoint_left, vsub_eq_sub] at ha hb
  have hb' : inner ℝ (y-z) (y-x) = 0 := by
    rwa [← neg_sub z y, inner_neg_left, neg_eq_zero]
  have hc : inner ℝ (y-z) (y-z) = 0 := by
    calc
      _ = inner ℝ (y-z) ((y-x)-(z-x)) := by rw [sub_sub_sub_cancel_right]
      _ = 0 := by rw [inner_sub_right, ha, hb',sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hc)

/-- An ordered base maps injectively to its first endpoint, and such endpoints lie off the axis. -/
private theorem weight_add_apices (P : Finset ℝ²) (L : (AffineSubspace ℝ ℝ²)) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let weight (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (Q.offDiag.filter (axis · = L)).card
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    weight P L + (apices P L).card ≤ P.card := by
  intro axis weight apices
  have h : weight P L ≤ (P.filter (· ∉ L)).card := by
    unfold weight
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro q hq
      obtain ⟨hb,he⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨(mem_offDiag.mp hb).1, ?_⟩
      rw [← he]
      exact fun ha => (mem_offDiag.mp hb).2.2 (left_mem_perpBisector.mp ha)
    · rintro ⟨x,y⟩ h₁ ⟨x',z⟩ h₂ hxx
      change x = x' at hxx
      subst x'
      have e := (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
      exact Prod.ext rfl (same_reflection e)
  have he := P.card_filter_add_card_filter_not (p := fun x => x ∈ L)
  unfold apices
  omega

/-- Two distinct sample points determine at most one common bisector line. -/
private theorem apex_pairs (P : Finset ℝ²) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    ∑ L ∈ axes P, (apices P L).offDiag.card ≤ P.card ^ 2 := by
  intro axis axes apices
  have disj : (axes P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => (apices P L).offDiag) := by
    intro L hL M hM hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hxy hxy'
    obtain ⟨hx,hy,hd⟩ := mem_offDiag.mp hxy
    obtain ⟨hx',hy',_⟩ := mem_offDiag.mp hxy'
    have hproper {L : (AffineSubspace ℝ ℝ²)} (h : L ∈ axes P) : L ≠ ⊤ := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact fun he => (mem_offDiag.mp hq).2.2 (perpBisector_eq_top.mp he)
    exact hne ((line_eq (mem_filter.mp hx).2 (mem_filter.mp hy).2 hd (hproper hL)).symm.trans
      (line_eq (mem_filter.mp hx').2 (mem_filter.mp hy').2 hd (hproper hM)))
  rw [← card_biUnion disj]
  apply (card_le_card (t := P.offDiag) ?_).trans
  · rw [offDiag_card,pow_two]; omega
  · intro q hq
    obtain ⟨L,_,h⟩ := mem_biUnion.mp hq
    obtain ⟨hx,hy,hd⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,hd⟩

/-- A low-occupancy line is charged to its bases. A low-weight line is charged to its apex pairs. -/
private theorem threshold (P : Finset ℝ²) (t : ℕ) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let weight (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (Q.offDiag.filter (axis · = L)).card
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    let a := fun L => (apices P L).card
    let w := weight P
    ∑ L ∈ axes P, w L * a L ≤ 2*t*P.card^2 +
      ∑ L ∈ axes P, if t < a L ∧ t*(a L-1) < w L then w L*a L else 0 := by
  intro axis axes weight apices a w
  let heavy (L : (AffineSubspace ℝ ℝ²)) := if t < a L ∧ t*(a L-1) < w L then w L*a L else 0
  have hlocal (L : (AffineSubspace ℝ ℝ²)) : w L*a L ≤ t*w L + t*(apices P L).offDiag.card + heavy L := by
    by_cases h : t < a L ∧ t*(a L-1) < w L
    · simp [heavy,h]
    · simp only [heavy,if_neg h,add_zero]
      by_cases ha : a L ≤ t
      · have := Nat.mul_le_mul_left (w L) ha
        rw [mul_comm t (w L)]
        omega
      · have hw : w L ≤ t*(a L-1) := by omega
        have hcard : (apices P L).offDiag.card = (a L-1)*a L := by
          rw [offDiag_card]; change a L*a L-a L = (a L-1)*a L
          rw [Nat.sub_mul,one_mul]
        rw [hcard, ← mul_assoc]
        exact (Nat.mul_le_mul_right (a L) hw).trans (Nat.le_add_left _ _)
  have hh := Finset.sum_le_sum (s := axes P) (fun L _ => hlocal L)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hw := Nat.mul_le_mul_left t (sum_weights P)
  have ha := Nat.mul_le_mul_left t (apex_pairs P)
  change t * (∑ L ∈ axes P, (apices P L).offDiag.card) ≤ t*P.card^2 at ha
  change t * (∑ L ∈ axes P, w L) ≤ _ at hw
  change (∑ L ∈ axes P, w L*a L) ≤ 2*t*P.card^2 + ∑ L ∈ axes P, heavy L
  rw [show 2*t*P.card^2 = t*P.card^2+t*P.card^2 by ring]
  omega

private theorem transpose (P : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)) :
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    let through (D : Finset (AffineSubspace ℝ ℝ²)) (x : ℝ²) := D.filter (x ∈ ·)
    ∑ L ∈ D, (apices P L).card = ∑ x ∈ P, (through D x).card := by
  intro apices through
  classical
  simp only [apices, through, Finset.card_filter]
  rw [Finset.sum_comm]

/-- Each pair of distinct axes can occur at only one sample point. -/
private theorem line_pairs (P : Finset ℝ²) {D : Finset (AffineSubspace ℝ ℝ²)} :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let through (D : Finset (AffineSubspace ℝ ℝ²)) (x : ℝ²) := D.filter (x ∈ ·)
    D ⊆ axes P → ∑ x ∈ P, (through D x).offDiag.card ≤ D.card^2 := by
  intro axis axes through hD
  have disj : (P : Set ℝ²).PairwiseDisjoint (fun x => (through D x).offDiag) := by
    intro x _ y _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨L,M⟩ h h'
    obtain ⟨hL,hM,hd⟩ := mem_offDiag.mp h
    obtain ⟨hL',hM',_⟩ := mem_offDiag.mp h'
    have hproper {L : (AffineSubspace ℝ ℝ²)} (h : L ∈ D) : L ≠ ⊤ := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (hD h)
      exact fun he => (mem_offDiag.mp hq).2.2 (perpBisector_eq_top.mp he)
    exact hd ((line_eq (mem_filter.mp hL).2 (mem_filter.mp hL').2 hne
      (hproper (mem_filter.mp hL).1)).symm.trans
      (line_eq (mem_filter.mp hM).2 (mem_filter.mp hM').2 hne (hproper (mem_filter.mp hM).1)))
  rw [← card_biUnion disj]
  apply (card_le_card (t := D.offDiag) ?_).trans
  · rw [offDiag_card,pow_two]; omega
  · intro pair hp
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hp
    obtain ⟨hl,hm,hd⟩ := mem_offDiag.mp hx
    exact mem_offDiag.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hm).1,hd⟩

/-- Cauchy–Schwarz bounds the incidences on lines of occupancy at least r when r² ≥ 4n. -/
private theorem rich_apices (P : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    D ⊆ axes P → ∀ r : ℕ, 4 * P.card ≤ r^2 → (∀ L ∈ D, r ≤ (apices P L).card) →
    3 * (∑ L ∈ D, (apices P L).card) ≤ 4 * P.card := by
  intro axis axes apices hD r hr hdense
  let through (D : Finset (AffineSubspace ℝ ℝ²)) (x : ℝ²) := D.filter (x ∈ ·)
  let I := ∑ x ∈ P, (through D x).card
  have hI : ∑ L ∈ D, (apices P L).card = I := transpose P D
  have hdeg (x : ℝ²) :
      (through D x).card^2 = (through D x).offDiag.card + (through D x).card := by
    rw [offDiag_card,pow_two]
    have h : (through D x).card ≤ (through D x).card*(through D x).card := Nat.le_mul_self _
    omega
  have hsecond : ∑ x ∈ P, (through D x).card^2 ≤ D.card^2 + I := by
    simp_rw [hdeg,Finset.sum_add_distrib]
    exact Nat.add_le_add_right (line_pairs P hD) _
  have hcs : I^2 ≤ P.card * ∑ x ∈ P, (through D x).card^2 := by
    simpa [I] using sum_mul_sq_le_sq_mul_sq (R := ℕ) P (fun _ => 1) (fun x => (through D x).card)
  have hlo : r * D.card ≤ I := by
    calc
      _ = ∑ _ ∈ D, r := by simp [Nat.mul_comm]
      _ ≤ _ := hI ▸ Finset.sum_le_sum hdense
  have hlarge : 4*P.card*D.card^2 ≤ I^2 := by
    calc
      _ ≤ r^2 * D.card^2 := Nat.mul_le_mul_right _ hr
      _ = (r*D.card)^2 := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left hlo _
  have hu := hcs.trans (Nat.mul_le_mul_left P.card hsecond)
  rw [hI]
  by_cases hz : I = 0
  · simp [hz]
  · have hpos : 0 < I := by omega
    by_contra! hfail
    have hh := Nat.mul_lt_mul_of_pos_right hfail hpos
    nlinarith

/-- Even when every rich axis reflects many base pairs, their combined weighted incidence is quadratic. -/
private theorem rich_weighted (P : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let weight (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (Q.offDiag.filter (axis · = L)).card
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    D ⊆ axes P → ∀ r : ℕ, 4 * P.card ≤ r^2 → (∀ L ∈ D, r ≤ (apices P L).card) →
    3 * (∑ L ∈ D, weight P L * (apices P L).card) ≤ 4 * P.card^2 := by
  intro axis axes weight apices hD r hr hdense
  have h : ∑ L ∈ D, weight P L * (apices P L).card ≤ P.card * ∑ L ∈ D, (apices P L).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun L _ => Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (weight_add_apices P L))
  calc
    _ ≤ 3 * (P.card * ∑ L ∈ D, (apices P L).card) := Nat.mul_le_mul_left 3 h
    _ = P.card * (3 * ∑ L ∈ D, (apices P L).card) := by ring
    _ ≤ P.card * (4*P.card) := Nat.mul_le_mul_left _ (rich_apices P D hD r hr hdense)
    _ = _ := by ring

-- Three-point witness proof by @asieke.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4830d8b53850b7b5446d069224e798192d22e115/proofs/Erdos1087.erdos_1087.R2.H2.R2.H1.lean (via LTS Wiki)

private theorem apex_exists (X : Type) [MetricSpace X] (S : Finset X) (hcard : S.card = 3)
    (hbound : distinctDistances S < S.card.choose 2) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c := by
  classical
  rw [hcard] at hbound
  change (distanceSet S).card < 3 at hbound
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := card_eq_three.mp hcard
  have ⟨ha, hb, hc⟩ : a ∈ S ∧ b ∈ S ∧ c ∈ S := by simp [hS]
  by_cases h₁ : dist a b = dist a c
  · exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h₁⟩
  by_cases h₂ : dist a b = dist b c
  · exact ⟨b, hb, a, ha, c, hc, hab.symm, hbc, hac, (dist_comm b a).trans h₂⟩
  by_cases h₃ : dist a c = dist b c
  · exact ⟨c, hc, a, ha, b, hb, hac.symm, hbc.symm, hab,
      (dist_comm c a).trans (h₃.trans (dist_comm b c))⟩
  have edge_mem (x y : X) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
      dist x y ∈ distanceSet S :=
    mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
  have hsub : {dist a b, dist a c, dist b c} ⊆ distanceSet S := by
    simp [insert_subset_iff, edge_mem a b ha hb hab, edge_mem a c ha hc hac,
      edge_mem b c hb hc hbc]
  have hcardle := card_le_card hsub
  simp [h₁, h₂, h₃] at hcardle
  omega

private theorem triangle_bound (P : Finset ℝ²) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let weight (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (Q.offDiag.filter (axis · = L)).card
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    ((P.powersetCard 3).filter Erdos1087.HasRepeatedDistance).card ≤
    ∑ L ∈ axes P, weight P L * (apices P L).card := by
  intro axis axes weight apices
  classical
  let faces (q : ℝ² × ℝ²) := (apices P (axis q)).image (fun x => ({x,q.1,q.2} : Finset ℝ²))
  have sub : (P.powersetCard 3).filter Erdos1087.HasRepeatedDistance ⊆ P.offDiag.biUnion faces := by
    intro S h
    obtain ⟨hS,hd⟩ := mem_filter.mp h
    obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hS
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,he⟩ := apex_exists _ S hcard hd
    refine mem_biUnion.mpr ⟨(b,c),mem_offDiag.mpr ⟨hs hb,hs hc,hbc⟩, ?_⟩
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨hs ha,mem_perpBisector_iff_dist_eq.mpr he⟩,?_⟩
    apply Finset.eq_of_subset_of_card_le
    · simp [insert_subset_iff, ha, hb, hc]
    · rw [hcard]; exact (card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩).ge
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ q ∈ P.offDiag, (faces q).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ P.offDiag, (apices P (axis q)).card := sum_le_sum fun q _ => card_image_le
    _ = _ := by
      have h := Finset.sum_fiberwise_of_maps_to' (g := axis)
        (s := P.offDiag) (t := axes P) (fun q hq => mem_image_of_mem axis hq)
        (fun L => (apices P L).card)
      simpa [weight] using h.symm

/-- Choose the least integer scale whose mth power covers the sample size. -/
private theorem scale_exists (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ t : ℕ, 1 ≤ t ∧ n ≤ t^m ∧ t^m ≤ 2^m*n := by
  have hex : ∃ t : ℕ, n ≤ t^m := ⟨n, Nat.le_self_pow (by omega) _⟩
  let t := Nat.find hex
  have H := Nat.find_spec hex
  change n ≤ t^m at H
  have ht : 1 ≤ t := by
    by_contra! h
    have hz : t = 0 := by omega
    simp [hz,show m ≠ 0 by omega] at H
    omega
  refine ⟨t,ht,H,?_⟩
  by_cases h : t = 1
  · rw [h,one_pow]
    exact Nat.mul_pos (by positivity) hn
  · have hs : t-1 < t := by omega
    have hprev : (t-1)^m < n := Nat.lt_of_not_ge (Nat.find_min hex hs)
    have hle : t ≤ 2*(t-1) := by omega
    calc
      _ ≤ (2*(t-1))^m := Nat.pow_le_pow_left hle _
      _ = 2^m*(t-1)^m := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ hprev.le

private theorem split_estimate (P : Finset ℝ²) (t r : ℕ) (hr : 4*P.card ≤ r^2) :
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let axes (Q : Finset ℝ²) := Q.offDiag.image axis
    let weight (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (Q.offDiag.filter (axis · = L)).card
    let apices (Q : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := Q.filter (· ∈ L)
    let a := fun L => (apices P L).card
    let w := weight P
    let mid := fun L => t < a L ∧ a L < r ∧ t*(a L-1) < w L
    ∑ L ∈ axes P, w L*a L ≤ (2*t+2)*P.card^2 +
      (∑ L ∈ axes P, if mid L ∧ w L^2 ≤ P.card then w L*a L else 0) +
      (∑ L ∈ axes P, if mid L ∧ P.card < w L^2 then w L*a L else 0) := by
  intro axis axes weight apices a w mid
  let D := (axes P).filter (fun L => r ≤ a L)
  have hh := rich_weighted P D (filter_subset _ _) r hr (fun L hL => (mem_filter.mp hL).2)
  change 3 * (∑ L ∈ D, w L*a L) ≤ 4*P.card^2 at hh
  have hd : (∑ L ∈ D, w L*a L) ≤ 2*P.card^2 := by omega
  have hm := threshold P t
  change (∑ L ∈ axes P, w L*a L) ≤ 2*t*P.card^2 + ∑ L ∈ axes P, if t < a L ∧ t*(a L-1) < w L then w L*a L else 0 at hm
  let u := fun L => if mid L ∧ w L^2 ≤ P.card then w L*a L else 0
  let v := fun L => if mid L ∧ P.card < w L^2 then w L*a L else 0
  have hpart : (∑ L ∈ axes P, if t < a L ∧ t*(a L-1) < w L then w L*a L else 0) ≤
      (∑ L ∈ D, w L*a L) + (∑ L ∈ axes P, u L) + (∑ L ∈ axes P, v L) := by
    simp only [D, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro L _
    by_cases h : t < a L ∧ t*(a L-1) < w L
    · by_cases hrL : r ≤ a L
      · simp [hrL,h]; omega
      · have hmL : mid L := ⟨h.1,Nat.lt_of_not_ge hrL,h.2⟩
        by_cases hw : w L^2 ≤ P.card
        · simp [h,hrL,u,v,hmL,hw,Nat.not_lt.mpr hw]
        · simp [h,hrL,u,v,hmL,hw,Nat.lt_of_not_ge hw]
    · simp [h]
  change (∑ L ∈ axes P, w L*a L) ≤ (2*t+2)*P.card^2 + (∑ L ∈ axes P, u L) + (∑ L ∈ axes P, v L)
  rw [Nat.add_mul]
  omega

/-- Moderately populated bisectors with at most square-root base multiplicity. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ (P : Finset ℝ²) (t : ℕ),
    3 ≤ P.card → 1 ≤ t → P.card ≤ t^m →
    let n := P.card
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let a (L : AffineSubspace ℝ ℝ²) := (P.filter (· ∈ L)).card
    let w (L : AffineSubspace ℝ ℝ²) := (P.offDiag.filter (axis · = L)).card
    (∑ L ∈ P.offDiag.image axis,
      if (t < a L ∧ a L < 2*(n.sqrt+1) ∧ t*(a L-1) < w L) ∧ w L ^ 2 ≤ n
      then w L*a L else 0) ≤ C*t*n^2


/-- Moderately populated bisectors reflecting more than a square-root number of base points. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ (P : Finset ℝ²) (t : ℕ),
    3 ≤ P.card → 1 ≤ t → P.card ≤ t^m →
    let n := P.card
    let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
    let a (L : AffineSubspace ℝ ℝ²) := (P.filter (· ∈ L)).card
    let w (L : AffineSubspace ℝ ℝ²) := (P.offDiag.filter (axis · = L)).card
    (∑ L ∈ P.offDiag.image axis,
      if (t < a L ∧ a L < 2*(n.sqrt+1) ∧ t*(a L-1) < w L) ∧ n < w L ^ 2
      then w L*a L else 0) ≤ C*t*n^2


theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H2 := by
  intro small large m hm
  obtain ⟨B,hB⟩ := small m hm
  obtain ⟨C,hC⟩ := large m hm
  let K := 4+B+C
  have hk : 0 < K := by dsimp [K]; omega
  refine ⟨(2*K)^m, show 0 < (2*K)^m by positivity, ?_⟩
  intro P hn
  obtain ⟨t,ht,htlo,hthi⟩ := scale_exists P.card m (by omega) hm
  let r := 2*(P.card.sqrt+1)
  have hr : 4*P.card ≤ r^2 := by
    have hh := Nat.lt_succ_sqrt' P.card
    dsimp [r]
    nlinarith
  have hb := hB P t hn ht htlo
  have hc := hC P t hn ht htlo
  have hs := split_estimate P t r hr
  let axis (q : ℝ² × ℝ²) := perpBisector q.1 q.2
  let a (L : AffineSubspace ℝ ℝ²) := (P.filter (· ∈ L)).card
  let w (L : AffineSubspace ℝ ℝ²) := (P.offDiag.filter (axis · = L)).card
  let mid (L : AffineSubspace ℝ ℝ²) := t < a L ∧ a L < r ∧ t*(a L-1) < w L
  let D := P.offDiag.image axis
  let U := ∑ L ∈ D, if mid L ∧ w L^2 ≤ P.card then w L*a L else 0
  let V := ∑ L ∈ D, if mid L ∧ P.card < w L^2 then w L*a L else 0
  change U ≤ B*t*P.card^2 at hb
  change V ≤ C*t*P.card^2 at hc
  change (∑ L ∈ D, w L*a L) ≤ (2*t+2)*P.card^2 + U + V at hs
  have hh := triangle_bound P
  change _ ≤ ∑ L ∈ D, w L*a L at hh
  have htotal : ((P.powersetCard 3).filter Erdos1087.HasRepeatedDistance).card ≤ K*t*P.card^2 := by
    have hbase : 2*t+2 ≤ 4*t := by omega
    calc
      _ ≤ _ := hh.trans hs
      _ ≤ 4*t*P.card^2 + B*t*P.card^2 + C*t*P.card^2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hbase) hb) hc
      _ = _ := by dsimp [K]; ring
  calc
    _ ≤ (K*t*P.card^2)^m := Nat.pow_le_pow_left htotal m
    _ = K^m*t^m*P.card^(2*m) := by rw [mul_pow,mul_pow,pow_mul]
    _ ≤ K^m*(2^m*P.card)*P.card^(2*m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hthi)
    _ = (2*K)^m*P.card^(2*m+1) := by rw [mul_pow,pow_succ]; ring

end OMA.R_Erdos1087_erdos_1087_R2_H2_R1_H2_R1
