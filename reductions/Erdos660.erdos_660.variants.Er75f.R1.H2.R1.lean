import OMAReductions.R_Erdos660_erdos_660_variants_Er75f_R1

/-!
# Erdős 660 via the multiplicities of rich perpendicular bisectors

Call a plane rich when it contains at least four vertices. Each ordered base b has
a bisector B(b). Its multiplicity is the number of ordered bases with that same plane.
For a vertex x, count only bases whose bisector contains x.

When there are few distinct rich planes, the intersection bound below controls their
contribution at most vertices. Otherwise the two proposed estimates separate low from
high multiplicity. Each permits a quarter of the apices to be completely exceptional.
Neither requires a bound on the total number of isosceles triangles.

The starting count follows Szemerédi's argument in P. Erdős, On some problems of
elementary and combinatorial geometry (1975), pp. 100–101.
-/

-- Credit: @ihor-sokoliuk

namespace OMA.R_Erdos660_erdos_660_variants_Er75f_R1_H2_R1

open Finset AffineSubspace Module
open scoped EuclideanGeometry Classical

private theorem pinned (P : Finset ℝ³) (x : ℝ³) (hx : x ∈ P) :
    (P.card - 1) ^ 2 ≤ distinctDistances P * ((P.card - 1) + (P.offDiag.filter fun b => dist x b.1 = dist x b.2).card) := by
  classical
  let S := P.erase x
  let T := (S ×ˢ S).filter fun b => dist x b.1 = dist x b.2
  have hm : (S : Set ℝ³).MapsTo (dist x) (distanceSet P) := by
    intro y hy
    obtain ⟨hne, hy'⟩ := mem_erase.mp hy
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy',hne.symm⟩,rfl⟩
  have hT : (T : Set (ℝ³ × ℝ³)).MapsTo (fun b => dist x b.1) (distanceSet P) :=
    fun _ hb => hm (mem_product.mp (mem_filter.mp hb).1).1
  have hsq : ∑ r ∈ distanceSet P, ((S.filter fun y => dist x y = r).card)^2 = T.card := by
    rw [card_eq_sum_card_fiberwise hT]
    refine sum_congr rfl fun r _ => ?_
    let A := S.filter fun y => dist x y = r
    have hprod : (T.filter fun b => dist x b.1 = r) = A ×ˢ A := by
      ext b
      simp only [T, A, mem_filter, mem_product]
      grind
    rw [hprod, card_product, sq]
  have hle : T.card ≤ S.card + (P.offDiag.filter fun b => dist x b.1 = dist x b.2).card := by
    let U := P.offDiag.filter fun b => dist x b.1 = dist x b.2
    have hsub : T ⊆ S.diag ∪ U := by
      intro b hb
      obtain ⟨hpair, heq⟩ := mem_filter.mp hb
      obtain ⟨h1,h2⟩ := mem_product.mp hpair
      by_cases hn : b.1 = b.2
      · exact mem_union.mpr (.inl (mem_diag.mpr ⟨h1,hn⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_offDiag.mpr
          ⟨(mem_erase.mp h1).2,(mem_erase.mp h2).2,hn⟩,heq⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [diag_card]))
  have hcs := sq_sum_le_card_mul_sum_sq (s := distanceSet P)
    (f := fun r => (S.filter fun y => dist x y = r).card)
  rw [← card_eq_sum_card_fiberwise hm, hsq, Nat.cast_id] at hcs
  have h := hcs.trans (Nat.mul_le_mul_left _ hle)
  rw [show S.card = P.card - 1 from card_erase_of_mem hx] at h
  exact h

private theorem collinear_le_two (P : Finset ℝ³)
    (hc : ConvexIndependent ℝ ((↑) : ↥(P : Set ℝ³) → ℝ³))
    (hd : finrank ℝ (vectorSpan ℝ (P : Set ℝ³)) ≤ 1) : P.card ≤ 2 := by
  have hn : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → ¬ Wbtw ℝ a b c := by
    intro a ha b hb c hc' hab hbc h
    have hs : ({a,c} : Set ℝ³) ⊆ (P : Set ℝ³) := Set.pair_subset ha hc'
    have hm : b ∈ convexHull ℝ ({a,c} : Set ℝ³) := by
      rw [convexHull_pair]
      exact h.mem_segment
    have hmem := convexIndependent_set_iff_inter_convexHull_subset.mp hc _ hs ⟨hb,hm⟩
    simp [hab.symm, hbc] at hmem
  by_contra! ht
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp ht
  have hall : Collinear ℝ (P : Set ℝ³) := collinear_iff_finrank_le_one.mpr hd
  have htr : Collinear ℝ ({a,b,c} : Set ℝ³) :=
    hall.subset (Set.insert_subset_iff.mpr ⟨ha,Set.pair_subset hb hc'⟩)
  rcases htr.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hn a ha b hb c hc' hab hbc h
  · exact hn b hb c hc' a ha hbc hac.symm h
  · exact hn c hc' a ha b hb hac.symm hab h

private theorem common_left {p q r : ℝ³} (h : perpBisector p q = perpBisector p r) : q = r := by
  have hq : midpoint ℝ p q ∈ perpBisector p r := h ▸ midpoint_mem_perpBisector p q
  have hr : midpoint ℝ p r ∈ perpBisector p q := h.symm ▸ midpoint_mem_perpBisector p r
  rw [mem_perpBisector_iff_inner_eq, midpoint_vsub_left, invOf_eq_inv,
      real_inner_smul_left, dist_eq_norm_vsub' ℝ³, ← real_inner_self_eq_norm_sq] at hq hr
  have he : (q -ᵥ p : ℝ³) - (r -ᵥ p : ℝ³) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  rw [vsub_sub_vsub_cancel_right, vsub_eq_zero_iff_eq] at he
  exact he

private theorem overlap (P : Finset ℝ³) (hc : ConvexIndependent ℝ ((↑) : ↥(P : Set ℝ³) → ℝ³))
    (A B : AffineSubspace ℝ ℝ³) (ha : A ≠ ⊤) (hb : B ≠ ⊤) (hne : A ≠ B)
    (Q : Finset ℝ³) (hq : Q ⊆ P) (hqa : ∀ x ∈ Q, x ∈ A) (hqb : ∀ x ∈ Q, x ∈ B) :
    Q.card ≤ 2 := by
  obtain h0 | h0 := Q.eq_empty_or_nonempty
  · simp [h0]
  apply collinear_le_two Q (hc.mono (show (Q : Set ℝ³) ⊆ (P : Set ℝ³) from hq))
  by_contra! hdim
  have hsame : ∀ C : AffineSubspace ℝ ℝ³, C ≠ ⊤ → (∀ x ∈ Q, x ∈ C) → affineSpan ℝ (Q : Set ℝ³) = C := by
    intro C hct hh
    have hle : affineSpan ℝ (Q : Set ℝ³) ≤ C := affineSpan_le.mpr (fun x hx => hh x hx)
    by_contra hne'
    have hs := direction_lt_of_nonempty (lt_of_le_of_ne hle hne') (h0.to_set.affineSpan ℝ)
    rw [direction_affineSpan] at hs
    have hcne : (C : Set ℝ³).Nonempty := by
      obtain ⟨x,hx⟩ := h0
      exact ⟨x,hh x hx⟩
    have ht := direction_lt_of_nonempty (lt_top_iff_ne_top.mpr hct) hcne
    rw [direction_top] at ht
    have h1 := Submodule.finrank_lt_finrank_of_lt hs
    have h2 := Submodule.finrank_lt_finrank_of_lt ht
    rw [finrank_top, finrank_euclideanSpace_fin] at h2
    omega
  exact hne ((hsame A ha hqa).symm.trans (hsame B hb hqb))

/-- Count ordered pairs of distinct incident planes, first by vertex and then by planes. -/
private theorem overlap_sum (P : Finset ℝ³) (hc : Erdos660.IsPolyhedronVertices P)
    (S : Finset (AffineSubspace ℝ ℝ³)) (hproper : ∀ A ∈ S, A ≠ ⊤) :
    ∑ x ∈ P, (S.filter fun A => x ∈ A).offDiag.card ≤ S.offDiag.card * 2 := by
  let L := fun x : ℝ³ => S.filter fun A => x ∈ A
  let Q := fun b : AffineSubspace ℝ ℝ³ × AffineSubspace ℝ ℝ³ =>
    P.filter fun x => b ∈ (L x).offDiag
  have hu : ∀ b ∈ S.offDiag, (Q b).card ≤ 2 := by
    intro b hb
    obtain ⟨ha,hc',hne⟩ := mem_offDiag.mp hb
    refine overlap P hc.1 b.1 b.2 (hproper _ ha) (hproper _ hc') hne (Q b)
      (filter_subset _ _) ?_ ?_
    · intro x hx
      exact (mem_filter.mp (mem_offDiag.mp (mem_filter.mp hx).2).1).2
    · intro x hx
      exact (mem_filter.mp (mem_offDiag.mp (mem_filter.mp hx).2).2.1).2
  have hsub : ∀ x, S.offDiag.filter (fun b => b ∈ (L x).offDiag) = (L x).offDiag := by
    intro x
    ext b
    refine mem_filter.trans ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    exact offDiag_mono (show L x ⊆ S from filter_subset _ _) h
  have he : ∑ x ∈ P, (L x).offDiag.card = ∑ b ∈ S.offDiag, (Q b).card := by
    calc
      _ = ∑ x ∈ P, (S.offDiag.filter fun b => b ∈ (L x).offDiag).card := by simp_rw [hsub]
      _ = _ := by
        simp only [Q, card_eq_sum_ones, sum_filter]
        rw [sum_comm]
  change ∑ x ∈ P, (L x).offDiag.card ≤ _
  rw [he]
  exact sum_le_card_nsmul _ _ _ hu

/-- The sparse branch. Outside at most half the vertices, at most two planes occur.
A plane contributes at most n bases by uniqueness of reflection. -/
private theorem few_rich_planes (P : Finset ℝ³) (hc : Erdos660.IsPolyhedronVertices P)
    (R : Finset (ℝ³ × ℝ³)) (hr : R ⊆ P.offDiag)
    (hs : (R.image fun b => perpBisector b.1 b.2).offDiag.card ≤ P.card) :
    ∃ F ⊆ P, 2 * F.card ≤ P.card ∧ ∀ x ∈ P, x ∉ F →
      (R.filter fun b => dist x b.1 = dist x b.2).card ≤ P.card * 2 := by
  let S := R.image fun b => perpBisector b.1 b.2
  let L := fun x : ℝ³ => S.filter fun A => x ∈ A
  let F := P.filter fun x => 2 < (L x).card
  have hproper : ∀ A ∈ S, A ≠ ⊤ := by
    intro A ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact fun he => (mem_offDiag.mp (hr hb)).2.2 (perpBisector_eq_top.mp he)
  have hf : F ⊆ P := filter_subset _ _
  refine ⟨F,hf,?_,?_⟩
  · have hsum : ∑ x ∈ F, (L x).offDiag.card ≤ P.card * 2 :=
      (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => Nat.zero_le _)).trans
        ((overlap_sum P hc S hproper).trans (Nat.mul_le_mul_right _ hs))
    have hlow : ∀ x ∈ F, 6 ≤ (L x).offDiag.card := by
      intro x hx
      have ht : 2 < (L x).card := (mem_filter.mp hx).2
      rw [offDiag_card, ← show (L x).card * ((L x).card - 1) =
          (L x).card * (L x).card - (L x).card by rw [Nat.mul_sub, mul_one]]
      exact Nat.mul_le_mul (show 3 ≤ (L x).card from ht) (show 2 ≤ (L x).card - 1 by omega)
    have h := (sum_le_sum hlow).trans hsum
    rw [sum_const, smul_eq_mul] at h
    omega
  · intro x hx hx'
    have hl : (L x).card ≤ 2 := le_of_not_gt (fun he => hx' (mem_filter.mpr ⟨hx,he⟩))
    refine le_trans ?_ (Nat.mul_le_mul_left P.card hl)
    rw [← card_product]
    refine card_le_card_of_injOn (fun b => (b.1, perpBisector b.1 b.2)) ?_ ?_
    · intro b hb
      obtain ⟨hm,he⟩ := mem_filter.mp hb
      exact mem_product.mpr ⟨(mem_offDiag.mp (hr hm)).1, mem_filter.mpr
        ⟨mem_image.mpr ⟨b,hm,rfl⟩, mem_perpBisector_iff_dist_eq.mpr he⟩⟩
    · rintro ⟨p,q⟩ _ ⟨r,s⟩ _ he
      obtain ⟨hpr,hb⟩ := Prod.mk.inj he
      change p = r at hpr
      subst r
      exact Prod.ext rfl (common_left hb)

/-- Non-rich planes cost at most three ties per ordered base over all vertices.
Half the vertices suffice for the Cauchy–Schwarz argument. -/
private theorem from_good_apices (P : Finset ℝ³) (hn : 2 ≤ P.card)
    (K : ℕ) (F : Finset ℝ³) (hf : F ⊆ P) (hsize : 2 * F.card ≤ P.card)
    (hgood : ∀ x ∈ P, x ∉ F →
      ((P.offDiag.filter fun b => 3 < (P.filter fun y => dist y b.1 = dist y b.2).card).filter
        fun b => dist x b.1 = dist x b.2).card ≤ P.card * K) :
    P.card ≤ 4 * (K + 7) * distinctDistances P := by
  let R := P.offDiag.filter fun b => 3 < (P.filter fun y => dist y b.1 = dist y b.2).card
  let U := P.offDiag.filter fun b => (P.filter fun y => dist y b.1 = dist y b.2).card ≤ 3
  let t := fun x : ℝ³ => (U.filter fun b => dist x b.1 = dist x b.2).card
  have he : ∑ x ∈ P, t x = ∑ b ∈ U, (P.filter fun y => dist y b.1 = dist y b.2).card := by
    simp only [t, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  have hs : U ⊆ P.offDiag := filter_subset _ _
  have ht : ∑ x ∈ P, t x ≤ P.card * P.card * 3 := by
    rw [he]
    have hu : ∑ b ∈ U, (P.filter fun y => dist y b.1 = dist y b.2).card ≤ U.card * 3 :=
      sum_le_card_nsmul _ _ _ (fun b hb => (mem_filter.mp hb).2)
    exact hu.trans (Nat.mul_le_mul_right _ ((card_le_card hs).trans
      (by rw [offDiag_card]; exact Nat.sub_le _ _)))
  let G := P \ F
  have hg : G.card = P.card - F.card := card_sdiff_of_subset hf
  have hsum : ∑ x ∈ G, t x ≤ ∑ _ ∈ G, P.card * 6 := by
    refine (sum_le_sum_of_subset_of_nonneg (show G ⊆ P from sdiff_subset)
      (fun _ _ _ => Nat.zero_le _)).trans (ht.trans ?_)
    rw [sum_const, smul_eq_mul]
    have h2 := Nat.mul_le_mul_right (P.card * 3) (show P.card ≤ 2 * G.card by omega)
    calc
      _ = P.card * (P.card * 3) := by ring
      _ ≤ 2 * G.card * (P.card * 3) := h2
      _ = _ := by ring
  obtain ⟨x,hx,htx⟩ := exists_le_of_sum_le (card_pos.mp (by omega : 0 < G.card)) hsum
  obtain ⟨hp,hout⟩ := mem_sdiff.mp hx
  have hbound : (P.offDiag.filter fun b => dist x b.1 = dist x b.2).card ≤
      P.card * 6 + P.card * K := by
    have hsub : (P.offDiag.filter fun b => dist x b.1 = dist x b.2) ⊆
        (U.filter fun b => dist x b.1 = dist x b.2) ∪
        (R.filter fun b => dist x b.1 = dist x b.2) := by
      intro b hb
      obtain ⟨hb',hb''⟩ := mem_filter.mp hb
      rcases le_or_gt (P.filter fun y => dist y b.1 = dist y b.2).card 3 with hu | hu
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hb',hu⟩,hb''⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hb',hu⟩,hb''⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add htx (hgood x hp hout)))
  have hi : (P.card - 1)^2 ≤ distinctDistances P * (P.card * (K+7)) := by
    refine (pinned P x hp).trans (Nat.mul_le_mul_left _ ?_)
    rw [mul_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card by omega)
  calc
    _ ≤ (2 * (P.card-1)) * (2 * (P.card-1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * (P.card-1)^2 := by ring
    _ ≤ 4 * (distinctDistances P * (P.card * (K + 7))) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

/-- Low multiplicity. Outside at most a quarter of the apices, the number of
ordered bases in this class whose bisector contains the apex is linear. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ P : Finset ℝ³, Erdos660.IsPolyhedronVertices P →
    let B := fun b : ℝ³ × ℝ³ => perpBisector b.1 b.2
    let R := P.offDiag.filter fun b => 3 < (P.filter fun y => dist y b.1 = dist y b.2).card
    let μ := fun b => (P.offDiag.filter fun a => B a = B b).card
    let T := R.filter fun b => μ b ^ 2 ≤ P.card
    P.card < (R.image B).offDiag.card →
      4 * (P.filter fun x =>
        P.card * C < (T.filter fun b => dist x b.1 = dist x b.2).card).card ≤ P.card

/-- High multiplicity. Outside at most a quarter of the apices, the number of
ordered bases in this class whose bisector contains the apex is linear. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ P : Finset ℝ³, Erdos660.IsPolyhedronVertices P →
    let B := fun b : ℝ³ × ℝ³ => perpBisector b.1 b.2
    let R := P.offDiag.filter fun b => 3 < (P.filter fun y => dist y b.1 = dist y b.2).card
    let μ := fun b => (P.offDiag.filter fun a => B a = B b).card
    let T := R.filter fun b => P.card < μ b ^ 2
    P.card < (R.image B).offDiag.card →
      4 * (P.filter fun x =>
        P.card * C < (T.filter fun b => dist x b.1 = dist x b.2).card).card ≤ P.card

theorem main : H1 → H2 → OMA.R_Erdos660_erdos_660_variants_Er75f_R1.H2 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨4 * (C+D+2+7), by omega, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn P hcard hc
  subst n
  let B := fun b : ℝ³ × ℝ³ => perpBisector b.1 b.2
  let R := P.offDiag.filter fun b => 3 < (P.filter fun y => dist y b.1 = dist y b.2).card
  let μ := fun b => (P.offDiag.filter fun a => B a = B b).card
  by_cases hs : (R.image B).offDiag.card ≤ P.card
  · obtain ⟨F,hf,hsize,hg⟩ := few_rich_planes P hc R (filter_subset _ _) hs
    refine from_good_apices P hn (C+D+2) F hf hsize ?_
    intro x hx hx'
    exact (hg x hx hx').trans (Nat.mul_le_mul_left _ (by omega))
  · let L := R.filter fun b => μ b ^ 2 ≤ P.card
    let U := R.filter fun b => P.card < μ b ^ 2
    let A := P.filter fun x =>
      P.card * C < (L.filter fun b => dist x b.1 = dist x b.2).card
    let Z := P.filter fun x =>
      P.card * D < (U.filter fun b => dist x b.1 = dist x b.2).card
    have ha : 4 * A.card ≤ P.card := hC P hc (lt_of_not_ge hs)
    have hz : 4 * Z.card ≤ P.card := hD P hc (lt_of_not_ge hs)
    have hf : A ∪ Z ⊆ P := union_subset (filter_subset _ _) (filter_subset _ _)
    have hsize : 2 * (A ∪ Z).card ≤ P.card := by
      have h := card_union_le A Z
      omega
    refine from_good_apices P hn (C+D+2) (A ∪ Z) hf hsize ?_
    intro x hx hout
    have hl : (L.filter fun b => dist x b.1 = dist x b.2).card ≤ P.card * C :=
      le_of_not_gt (fun h => hout (mem_union.mpr (.inl (mem_filter.mpr ⟨hx,h⟩))))
    have hu : (U.filter fun b => dist x b.1 = dist x b.2).card ≤ P.card * D :=
      le_of_not_gt (fun h => hout (mem_union.mpr (.inr (mem_filter.mpr ⟨hx,h⟩))))
    have hsub : (R.filter fun b => dist x b.1 = dist x b.2) ⊆
        (L.filter fun b => dist x b.1 = dist x b.2) ∪
        (U.filter fun b => dist x b.1 = dist x b.2) := by
      intro b hb
      obtain ⟨hb',hb''⟩ := mem_filter.mp hb
      rcases le_or_gt (μ b ^ 2) P.card with hm | hm
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hb',hm⟩,hb''⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hb',hm⟩,hb''⟩))
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add hl hu).trans ?_))
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

end OMA.R_Erdos660_erdos_660_variants_Er75f_R1_H2_R1

