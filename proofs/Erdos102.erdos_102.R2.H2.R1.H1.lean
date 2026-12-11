import OMAReductions.R_Erdos102_erdos_102_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! # Selecting triples on the four-rich lines of a finite planar point set -/

namespace RichTriangles

open EuclideanGeometry Erdos102

private theorem affineSpan_pair_eq_line {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : IsLine L) (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) :
    affineSpan ℝ ({p, q} : Set ℝ²) = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]
    exact hL.symm

/-- Two lines containing the same two distinct points are equal. -/
theorem line_unique {L M : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : IsLine L) (hM : IsLine M) (hpq : p ≠ q)
    (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M) : L = M :=
  (affineSpan_pair_eq_line hL hpq hpL hqL).symm.trans
    (affineSpan_pair_eq_line hM hpq hpM hqM)

private theorem exists_triple_on_line (P : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hrich : 3 < pointsOn P L) :
    ∃ t : Finset ↥P, t.card = 3 ∧ ∀ x ∈ t, (x : ℝ²) ∈ L := by
  classical
  have hcard : 3 ≤ (P.filter (· ∈ L)).card := Nat.le_of_lt hrich
  obtain ⟨s, hs, hsCard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨s.subtype (· ∈ P), ?_, ?_⟩
  · rw [Finset.card_subtype, Finset.filter_eq_self.mpr, hsCard]
    exact fun x hx => (Finset.mem_filter.mp (hs hx)).1
  · intro x hx
    exact (Finset.mem_filter.mp (hs (Finset.mem_subtype.mp hx))).2

private theorem line_unique_of_finset {P : Finset ℝ²} {t : Finset ↥P}
    {L M : AffineSubspace ℝ ℝ²} (hL : IsLine L) (hM : IsLine M) (ht : 1 < t.card)
    (htL : ∀ x ∈ t, (x : ℝ²) ∈ L) (htM : ∀ x ∈ t, (x : ℝ²) ∈ M) : L = M := by
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp ht
  exact line_unique hL hM (fun h => hpq (Subtype.ext h)) (htL p hp) (htL q hq)
    (htM p hp) (htM q hq)

/-- Choose one triple on each four-rich line. Distinct triples share at most one point,
and an affine line contains at most one chosen triple. -/
theorem selection (P : Finset ℝ²) :
    ∃ T : Finset (Finset ↥P),
      T.card = richLineCount P ∧
      (∀ t ∈ T, t.card = 3 ∧ ∃ L : AffineSubspace ℝ ℝ²,
        IsLine L ∧ 3 < pointsOn P L ∧ ∀ x ∈ t, (x : ℝ²) ∈ L) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (↑t ∩ ↑u : Set ↥P).Subsingleton) ∧
      (∀ t ∈ T, ∀ u ∈ T, ∀ L : AffineSubspace ℝ ℝ², IsLine L →
        (∀ x ∈ t, (x : ℝ²) ∈ L) → (∀ x ∈ u, (x : ℝ²) ∈ L) → t = u) := by
  classical
  let R : Set (AffineSubspace ℝ ℝ²) := {L | IsLine L ∧ 3 < pointsOn P L}
  choose triple triple_spec using fun L : R => exists_triple_on_line P L.1 L.2.2
  have hcard (L : R) : 1 < (triple L).card := by rw [(triple_spec L).1]; decide
  have hinj : Function.Injective triple := by
    intro L M h
    apply Subtype.ext
    exact line_unique_of_finset L.2.1 M.2.1 (hcard L) (triple_spec L).2
      (h.symm ▸ (triple_spec M).2)
  let : Finite R := Finite.of_injective triple hinj
  let : Fintype R := Fintype.ofFinite R
  let e : R ↪ Finset ↥P := ⟨triple, hinj⟩
  refine ⟨Finset.univ.map e, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ]
    exact Set.fintypeCard_eq_ncard R
  · intro t ht
    obtain ⟨L, -, rfl⟩ := Finset.mem_map.mp ht
    exact ⟨(triple_spec L).1, L.1, L.2.1, L.2.2, (triple_spec L).2⟩
  · intro t ht u hu htu p hp q hq
    obtain ⟨L, -, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨M, -, rfl⟩ := Finset.mem_map.mp hu
    by_contra hpq
    apply htu
    have hLM := line_unique L.2.1 M.2.1 (fun h => hpq (Subtype.ext h))
      ((triple_spec L).2 p hp.1) ((triple_spec L).2 q hq.1)
      ((triple_spec M).2 p hp.2) ((triple_spec M).2 q hq.2)
    exact congrArg e (Subtype.ext hLM)
  · intro t ht u hu L hL htL huL
    obtain ⟨M, -, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨N, -, rfl⟩ := Finset.mem_map.mp hu
    have hML := line_unique_of_finset M.2.1 hL (hcard M) (triple_spec M).2 htL
    have hNL := line_unique_of_finset N.2.1 hL (hcard N) (triple_spec N).2 huL
    exact congrArg e (Subtype.ext (hML.trans hNL.symm))

end RichTriangles

namespace RichTriangles

variable {α : Type*}

/-- The graph joining distinct vertices that belong to a common member of `T`. -/
def shadow (T : Finset (Finset α)) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ∃ t ∈ T, x ∈ t ∧ y ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hx, hy⟩ => ⟨hne.symm, t, ht, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem shadow_adj {T : Finset (Finset α)} {x y : α} :
    (shadow T).Adj x y ↔ x ≠ y ∧ ∃ t ∈ T, x ∈ t ∧ y ∈ t := Iff.rfl

instance shadowDecidableAdj [DecidableEq α] (T : Finset (Finset α)) :
    DecidableRel (shadow T).Adj := by
  intro x y
  change Decidable (x ≠ y ∧ ∃ t ∈ T, x ∈ t ∧ y ∈ t)
  infer_instance

variable [DecidableEq α] [Fintype α] {T : Finset (Finset α)}

theorem subset_shadow_cliqueFinset (hTriple : ∀ t ∈ T, t.card = 3) :
    T ⊆ (shadow T).cliqueFinset 3 := by
  intro t ht
  exact SimpleGraph.mem_cliqueFinset_iff.mpr
    ⟨fun _ hx _ hy hne => ⟨hne, t, ht, hx, hy⟩, hTriple t ht⟩

/-- Choosing an ordered pair of distinct vertices in each member gives an injection. -/
theorem card_le_sq_of_pairwise_subsingleton
    (hSize : ∀ t ∈ T, 1 < t.card)
    (hOverlap : (T : Set (Finset α)).Pairwise fun s t => (s ∩ t : Set α).Subsingleton) :
    T.card ≤ Fintype.card α ^ 2 := by
  have hPair (t : {t // t ∈ T}) :
      ∃ p : α × α, p.1 ∈ t.val ∧ p.2 ∈ t.val ∧ p.1 ≠ p.2 := by
    obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp (hSize t.val t.property)
    exact ⟨(x, y), hx, hy, hne⟩
  choose f hf using hPair
  have hInj : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    by_contra hne
    have htx : (f s).1 ∈ t.val := hst.symm ▸ (hf t).1
    have hty : (f s).2 ∈ t.val := hst.symm ▸ (hf t).2.1
    exact (hf s).2.2 (hOverlap s.property t.property hne ⟨(hf s).1, htx⟩ ⟨(hf s).2.1, hty⟩)
  simpa [pow_two] using Fintype.card_le_of_injective f hInj

/-- A quadratic family of edge-disjoint triples forces a cubic number of shadow triangles. -/
theorem triangleRemovalBound_le_shadow_excess_add_card {c : ℝ}
    (hTriple : ∀ t ∈ T, t.card = 3)
    (hOverlap : (T : Set (Finset α)).Pairwise fun s t => (s ∩ t : Set α).Subsingleton)
    (hDensity : c * (Fintype.card α : ℝ) ^ 2 ≤ (T.card : ℝ)) :
    SimpleGraph.triangleRemovalBound c * (Fintype.card α : ℝ) ^ 3 ≤
      (((shadow T).cliqueFinset 3 \ T).card : ℝ) + (T.card : ℝ) := by
  have hSubset := subset_shadow_cliqueFinset hTriple
  have hFar : (shadow T).FarFromTriangleFree c :=
    SimpleGraph.farFromTriangleFree_of_disjoint_triangles T hSubset hOverlap (by
      simpa only [Nat.cast_pow] using hDensity)
  calc
    _ ≤ (((shadow T).cliqueFinset 3).card : ℝ) := hFar.le_card_cliqueFinset
    _ = _ := by exact_mod_cast (Finset.card_sdiff_add_card_eq_card hSubset).symm

/-- The shadow triangles outside the original family satisfy the cubic-minus-quadratic bound. -/
theorem triangleRemovalBound_sub_sq_le_shadow_excess {c : ℝ}
    (hTriple : ∀ t ∈ T, t.card = 3)
    (hOverlap : (T : Set (Finset α)).Pairwise fun s t => (s ∩ t : Set α).Subsingleton)
    (hDensity : c * (Fintype.card α : ℝ) ^ 2 ≤ (T.card : ℝ)) :
    SimpleGraph.triangleRemovalBound c * (Fintype.card α : ℝ) ^ 3 -
      (Fintype.card α : ℝ) ^ 2 ≤ (((shadow T).cliqueFinset 3 \ T).card : ℝ) := by
  have hCard : (T.card : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 := by
    exact_mod_cast card_le_sq_of_pairwise_subsingleton (fun t ht => by simp [hTriple t ht]) hOverlap
  exact sub_le_iff_le_add.mpr ((triangleRemovalBound_le_shadow_excess_add_card
    hTriple hOverlap hDensity).trans (add_le_add_right hCard _))

end RichTriangles

namespace RichTriangles
open EuclideanGeometry Erdos102 Filter Finset SimpleGraph
open scoped Classical

private theorem span_eq {L : AffineSubspace ℝ ℝ²} {x y : ℝ²} (hl : IsLine L)
    (hne : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) : line[ℝ,x,y] = L := by
  have hs : IsLine (line[ℝ,x,y]) := by
    unfold IsLine
    rw [direction_affineSpan,vectorSpan_pair,finrank_span_singleton (vsub_ne_zero.mpr hne)]
  exact line_unique hs hl hne (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hx hy

end RichTriangles

open EuclideanGeometry Erdos102 Filter Finset SimpleGraph RichTriangles
open scoped Classical

theorem OMA.solution : OMA.R_Erdos102_erdos_102_R2_H2_R1.H1 := by
  intro c hc
  let b := triangleRemovalBound c
  have hb : 0 < b := triangleRemovalBound_pos hc
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / b)
  refine ⟨b / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro P hp
  have hsize : Fintype.card ↥P = n := (Fintype.card_coe _).trans hp.1
  obtain ⟨T,hT,ht,hov,huniq⟩ := selection P
  have he := triangleRemovalBound_sub_sq_le_shadow_excess (c:=c) (fun t h => (ht t h).1)
    (fun _ hs _ hu hne => hov _ hs _ hu hne) (by rw [hsize,hT]; exact hp.2)
  rw [hsize] at he
  have hn' : 2 ≤ (n:ℝ)*b := by
    exact ((div_le_iff₀ hb).mp (hN.le.trans (by exact_mod_cast hn)))
  have hbound : b/2*(n:ℝ)^3 ≤ b*(n:ℝ)^3-(n:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg (n:ℝ))]
  apply (hbound.trans he).trans
  exact_mod_cast Finset.card_le_card (by
    intro t h
    obtain ⟨hcl,hnT⟩ := mem_sdiff.mp h
    obtain ⟨hcl,hcard⟩ := mem_cliqueFinset_iff.mp hcl
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩, ?_, ?_⟩
    · rintro ⟨L,hL,hon⟩
      obtain ⟨x,y,z,hxy,hxz,_,rfl⟩ := card_eq_three.mp hcard
      have edge {a b : ↥P} (ha : a ∈ ({x,y,z} : Finset ↥P)) (hb : b ∈ ({x,y,z} : Finset ↥P))
          (hne : a ≠ b) : ∃ u ∈ T, a ∈ u ∧ b ∈ u ∧ ∀ v : ↥P, v ∈ u → v.val ∈ L := by
        obtain ⟨_,u,hu,ha',hb'⟩ := hcl ha hb hne
        obtain ⟨S,hS,_,hus⟩ := (ht u hu).2
        have eq := line_unique hS hL (fun e => hne (Subtype.ext e)) (hus a ha') (hus b hb') (hon a ha) (hon b hb)
        exact ⟨u,hu,ha',hb',eq ▸ hus⟩
      obtain ⟨u,hu,hx,hy,huL⟩ := edge (by simp) (by simp) hxy
      obtain ⟨v,hv,_,hz,hvL⟩ := edge (by simp) (by simp) hxz
      obtain rfl := huniq _ hu _ hv L hL huL hvL
      have heq : ({x,y,z} : Finset ↥P) = u := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [(ht u hu).1,hcard])
        intro w hw
        simp only [mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      exact hnT (heq ▸ hu)
    · intro x hx y hy hne
      obtain ⟨_,u,hu,hxu,hyu⟩ := hcl hx hy hne
      obtain ⟨L,hL,hr,huL⟩ := (ht u hu).2
      rwa [RichTriangles.span_eq hL (fun e => hne (Subtype.ext e)) (huL x hxu) (huL y hyu)] )

