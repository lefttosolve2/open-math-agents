import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1
-- Credit: @MisterElmo
--
-- Proof. The 42 ordered pairs of distinct points split by distance; the two distances other than `c`
-- take at least 16 each, so at most 10 ordered pairs (5 edges) are at distance `c`. Call those the
-- edges. It suffices to find three points meeting every edge (the other four points then avoid `c`),
-- or a triangle of edges with a fourth edge disjoint from it. Removing a point `p` removes exactly
-- `2 deg p` ordered edges, and a graph with at most `2k+1` ordered edges is met by `k` points. Let `x`
-- have the largest degree. Degree ≥ 3: the rest has ≤ 4 ordered edges, met by 2 points. Degree ≤ 1:
-- at most 7 ordered edges, met by 3 points. Degree 2 with neighbours `y₁, y₂`: if the rest `B` has
-- ≤ 5 ordered edges, 2 points meet them; otherwise `B` (6 points, 6 ordered edges) has a point of
-- degree ≥ 2, whose removal leaves ≤ 2 ordered edges, or every point of `B` has degree exactly 1.
-- Then either `y₁y₂` is an edge (a triangle with `x`, and `B \ {y₁, y₂}` still has an edge) or
-- `y₁, y₂` and one point of the remaining edge meet everything.

open Finset
open scoped Classical

namespace Erdos132N7Graph

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Ordered pairs of points of `B` at distance `c`. -/
noncomputable def E (c : ℝ) (B : Finset Pt) : ℕ :=
  ((B ×ˢ B).filter (fun st => dist st.1 st.2 = c)).card

/-- Points of `B` at distance `c` from `p`. -/
noncomputable def deg (c : ℝ) (B : Finset Pt) (p : Pt) : ℕ :=
  (B.filter (fun q => dist p q = c)).card

/-- `C` meets every pair of points of `B` at distance `c`. -/
abbrev Covers (c : ℝ) (B C : Finset Pt) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B, dist s t = c → s ∈ C ∨ t ∈ C

lemma E_eq_sum (c : ℝ) (B : Finset Pt) : E c B = ∑ s ∈ B, deg c B s := by
  unfold E deg
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

lemma deg_erase (c : ℝ) (B : Finset Pt) (p q : Pt) :
    deg c B q = deg c (B.erase p) q + (if p ∈ B ∧ dist q p = c then 1 else 0) := by
  unfold deg
  rw [Finset.filter_erase]
  by_cases h : p ∈ B ∧ dist q p = c
  · have hm : p ∈ B.filter (fun x => dist q x = c) := Finset.mem_filter.mpr h
    rw [if_pos h, Finset.card_erase_of_mem hm]
    have : 0 < (B.filter (fun x => dist q x = c)).card := Finset.card_pos.mpr ⟨p, hm⟩
    omega
  · have hm : p ∉ B.filter (fun x => dist q x = c) := fun hm => h (Finset.mem_filter.mp hm)
    simp only [if_neg h, Finset.erase_eq_self.mpr hm, add_zero]

lemma E_erase (c : ℝ) (hc : 0 < c) (B : Finset Pt) (p : Pt) (hp : p ∈ B) :
    E c (B.erase p) + 2 * deg c B p = E c B := by
  rw [E_eq_sum, E_eq_sum, ← Finset.add_sum_erase B _ hp]
  have h1 : ∀ s ∈ B.erase p,
      deg c B s = deg c (B.erase p) s + (if dist s p = c then 1 else 0) := by
    intro s _
    rw [deg_erase c B p s]
    simp [hp]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ s ∈ B.erase p, (if dist s p = c then 1 else 0) = deg c B p := by
    rw [← Finset.card_filter]
    unfold deg
    have hnot : p ∉ B.filter (fun a => dist a p = c) := by simp [hc.ne]
    rw [Finset.filter_erase, Finset.erase_eq_self.mpr hnot]
    congr 1
    exact Finset.filter_congr (fun x _ => by rw [dist_comm])
  omega

lemma edge_of_pos (c : ℝ) (B : Finset Pt) (h : 0 < E c B) :
    ∃ s ∈ B, ∃ t ∈ B, dist s t = c := by
  obtain ⟨⟨s, t⟩, hst⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_product] at hst
  exact ⟨s, hst.1.1, t, hst.1.2, hst.2⟩

lemma two_le_E (c : ℝ) (hc : 0 < c) (B : Finset Pt) {s t : Pt} (hs : s ∈ B) (ht : t ∈ B)
    (h : dist s t = c) : 2 ≤ E c B := by
  unfold E
  have hne : s ≠ t := by
    rintro rfl
    rw [dist_self] at h
    exact hc.ne h
  have h' : dist t s = c := by rw [dist_comm]; exact h
  have hsub : ({(s, t), (t, s)} : Finset (Pt × Pt)) ⊆
      (B ×ˢ B).filter (fun st => dist st.1 st.2 = c) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hs⟩, h'⟩
  have h2 : ({(s, t), (t, s)} : Finset (Pt × Pt)).card = 2 :=
    Finset.card_pair (fun e => hne (Prod.ext_iff.mp e).1)
  have := Finset.card_le_card hsub
  omega

lemma E_le (c : ℝ) (B : Finset Pt) (m : ℕ) (h : ∀ s ∈ B, deg c B s ≤ m) : E c B ≤ B.card * m := by
  rw [E_eq_sum]
  have := Finset.sum_le_card_nsmul B (deg c B) m h
  simpa using this

lemma cover_insert (c : ℝ) (B C : Finset Pt) (y : Pt) (h : Covers c (B.erase y) C) :
    Covers c B (insert y C) := by
  intro a ha b hb hab
  by_cases has : a = y
  · left; rw [has]; exact Finset.mem_insert_self _ _
  by_cases hbs : b = y
  · right; rw [hbs]; exact Finset.mem_insert_self _ _
  rcases h a (Finset.mem_erase.mpr ⟨has, ha⟩) b (Finset.mem_erase.mpr ⟨hbs, hb⟩) hab with h' | h'
  · exact Or.inl (Finset.mem_insert_of_mem h')
  · exact Or.inr (Finset.mem_insert_of_mem h')

/-- At most `2k+1` ordered pairs at distance `c` are met by `k` points. -/
lemma cover (c : ℝ) (hc : 0 < c) : ∀ (k : ℕ) (B : Finset Pt), E c B ≤ 2 * k + 1 →
    ∃ C : Finset Pt, C.card ≤ k ∧ Covers c B C := by
  intro k
  induction k with
  | zero =>
    intro B hB
    refine ⟨∅, by simp, fun s hs t ht h => ?_⟩
    have := two_le_E c hc B hs ht h
    omega
  | succ k ih =>
    intro B hB
    by_cases hed : ∃ s ∈ B, ∃ t ∈ B, dist s t = c
    · obtain ⟨s, hs, t, ht, hst⟩ := hed
      have hdeg : 0 < deg c B s := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hst⟩⟩
      have hE := E_erase c hc B s hs
      obtain ⟨C, hC, hcov⟩ := ih (B.erase s) (by omega)
      have := Finset.card_insert_le s C
      exact ⟨insert s C, by omega, cover_insert c B C s hcov⟩
    · push_neg at hed
      exact ⟨∅, by simp, fun s hs t ht h => absurd h (hed s hs t ht)⟩

lemma indep_of_cover (c : ℝ) (A C : Finset Pt) (hA : A.card = 7) (hC : C.card ≤ 3)
    (hcov : Covers c A C) : ∃ Q ⊆ A, Q.card = 4 ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q ≠ c := by
  have h4 : 4 ≤ (A \ C).card := by
    have := Finset.le_card_sdiff C A
    omega
  obtain ⟨Q, hQ, hQ4⟩ := Finset.exists_subset_card_eq h4
  refine ⟨Q, fun x hx => (Finset.mem_sdiff.mp (hQ hx)).1, hQ4, fun p hp q hq hpq => ?_⟩
  have hp' := Finset.mem_sdiff.mp (hQ hp)
  have hq' := Finset.mem_sdiff.mp (hQ hq)
  rcases hcov p hp'.1 q hq'.1 hpq with h | h
  · exact hp'.2 h
  · exact hq'.2 h

/-- Seven points with at most ten ordered pairs at distance `c`: three points meet all of them, or
there is a triangle of side `c` and a further pair at distance `c` disjoint from it. -/
theorem graph (c : ℝ) (hc : 0 < c) (A : Finset Pt) (hA : A.card = 7) (hE : E c A ≤ 10) :
    (∃ C : Finset Pt, C.card ≤ 3 ∧ Covers c A C) ∨
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, ∃ u ∈ A, ∃ v ∈ A,
      u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧
      dist x y = c ∧ dist y z = c ∧ dist z x = c ∧ dist u v = c := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image A (deg c A) hne
  have hEx := E_erase c hc A x hx
  by_cases h3 : 3 ≤ deg c A x
  · left
    obtain ⟨C, hC, hcov⟩ := cover c hc 2 (A.erase x) (by omega)
    have := Finset.card_insert_le x C
    exact ⟨insert x C, by omega, cover_insert c A C x hcov⟩
  by_cases h1 : deg c A x ≤ 1
  · left
    have := E_le c A 1 (fun s hs => (hmax s hs).trans h1)
    exact cover c hc 3 A (by omega)
  by_cases hB5 : E c (A.erase x) ≤ 5
  · left
    obtain ⟨C, hC, hcov⟩ := cover c hc 2 (A.erase x) hB5
    have := Finset.card_insert_le x C
    exact ⟨insert x C, by omega, cover_insert c A C x hcov⟩
  have hEB6 : E c (A.erase x) = 6 := by omega
  have hBc : (A.erase x).card = 6 := by rw [Finset.card_erase_of_mem hx]; omega
  -- the two neighbours of `x`
  have hx2 : (A.filter (fun q => dist x q = c)).card = 2 := by
    have : deg c A x = 2 := by omega
    exact this
  obtain ⟨y1, y2, h12, hN⟩ := Finset.card_eq_two.mp hx2
  have hy1 : y1 ∈ A.filter (fun q => dist x q = c) := by rw [hN]; simp
  have hy2 : y2 ∈ A.filter (fun q => dist x q = c) := by rw [hN]; simp
  obtain ⟨hy1A, hxy1⟩ := Finset.mem_filter.mp hy1
  obtain ⟨hy2A, hxy2⟩ := Finset.mem_filter.mp hy2
  have hNx : ∀ z ∈ A, dist x z = c → z = y1 ∨ z = y2 := by
    intro z hz h
    have hm : z ∈ A.filter (fun q => dist x q = c) := Finset.mem_filter.mpr ⟨hz, h⟩
    rw [hN] at hm
    simpa using hm
  have hy1x : y1 ≠ x := by
    rintro rfl
    rw [dist_self] at hxy1
    exact hc.ne hxy1
  have hy2x : y2 ≠ x := by
    rintro rfl
    rw [dist_self] at hxy2
    exact hc.ne hxy2
  have hy1B : y1 ∈ A.erase x := Finset.mem_erase.mpr ⟨hy1x, hy1A⟩
  have hy2B : y2 ∈ A.erase x := Finset.mem_erase.mpr ⟨hy2x, hy2A⟩
  -- a point of degree ≥ 2 inside `A \ {x}`
  by_cases hy : ∃ y ∈ A.erase x, 2 ≤ deg c (A.erase x) y
  · left
    obtain ⟨y, hyB, hdy⟩ := hy
    have := E_erase c hc (A.erase x) y hyB
    obtain ⟨C, hC, hcov⟩ := cover c hc 1 ((A.erase x).erase y) (by omega)
    have := Finset.card_insert_le x (insert y C)
    have := Finset.card_insert_le y C
    exact ⟨insert x (insert y C), by omega,
      cover_insert c A _ x (cover_insert c (A.erase x) C y hcov)⟩
  push_neg at hy
  -- every point of `A \ {x}` has degree exactly 1 there
  have hdeg1 : ∀ y ∈ A.erase x, deg c (A.erase x) y = 1 := by
    intro y hyB
    have hle := hy y hyB
    by_contra h0
    have h0' : deg c (A.erase x) y = 0 := by omega
    have hE' := E_erase c hc (A.erase x) y hyB
    have hcard : ((A.erase x).erase y).card = 5 := by
      rw [Finset.card_erase_of_mem hyB]; omega
    have := E_le c ((A.erase x).erase y) 1 (fun s hs => by
      have := deg_erase c (A.erase x) y s
      have := hy s (Finset.mem_of_mem_erase hs)
      omega)
    omega
  have hd1 := hdeg1 y1 hy1B
  have hd2 := hdeg1 y2 hy2B
  have hEy1 := E_erase c hc (A.erase x) y1 hy1B
  have hy2B' : y2 ∈ (A.erase x).erase y1 := Finset.mem_erase.mpr ⟨h12.symm, hy2B⟩
  have hEy2 := E_erase c hc ((A.erase x).erase y1) y2 hy2B'
  have hdd := deg_erase c (A.erase x) y1 y2
  by_cases h12c : dist y1 y2 = c
  · -- a triangle `x y1 y2` and an edge away from it
    right
    have hite : (if y1 ∈ A.erase x ∧ dist y2 y1 = c then 1 else 0) = 1 :=
      if_pos ⟨hy1B, by rw [dist_comm]; exact h12c⟩
    obtain ⟨u, hu, v, hv, huv⟩ := edge_of_pos c (((A.erase x).erase y1).erase y2) (by omega)
    simp only [Finset.mem_erase] at hu hv
    exact ⟨x, hx, y1, hy1A, y2, hy2A, u, hu.2.2.2, v, hv.2.2.2,
      hu.2.2.1, hu.2.1, hu.1, hv.2.2.1, hv.2.1, hv.1,
      hxy1, h12c, by rw [dist_comm]; exact hxy2, huv⟩
  · -- `y1`, `y2` and one more point meet every edge
    left
    have hite : (if y1 ∈ A.erase x ∧ dist y2 y1 = c then 1 else 0) = 0 :=
      if_neg (fun h => h12c (by rw [dist_comm]; exact h.2))
    obtain ⟨C, hC, hcov⟩ := cover c hc 1 (((A.erase x).erase y1).erase y2) (by omega)
    have hcovB : Covers c (A.erase x) (insert y1 (insert y2 C)) :=
      cover_insert c (A.erase x) _ y1 (cover_insert c ((A.erase x).erase y1) C y2 hcov)
    refine ⟨insert y1 (insert y2 C), ?_, ?_⟩
    · have := Finset.card_insert_le y1 (insert y2 C)
      have := Finset.card_insert_le y2 C
      omega
    · intro a ha b hb hab
      by_cases hax : a = x
      · rw [hax] at hab
        rcases hNx b hb hab with h | h
        · right; rw [h]; exact Finset.mem_insert_self _ _
        · right; rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      by_cases hbx : b = x
      · rw [hbx, dist_comm] at hab
        rcases hNx a ha hab with h | h
        · left; rw [h]; exact Finset.mem_insert_self _ _
        · left; rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      exact hcovB a (Finset.mem_erase.mpr ⟨hax, ha⟩) b (Finset.mem_erase.mpr ⟨hbx, hb⟩) hab

lemma E_eq_offDiag (c : ℝ) (hc : 0 < c) (A : Finset Pt) :
    E c A = (A.offDiag.filter (fun p => dist p.1 p.2 = c)).card := by
  unfold E
  congr 1
  ext ⟨s, t⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨hs, ht⟩, h⟩
    refine ⟨⟨hs, ht, ?_⟩, h⟩
    rintro rfl
    rw [dist_self] at h
    exact hc.ne h
  · rintro ⟨⟨hs, ht, _⟩, h⟩
    exact ⟨⟨hs, ht⟩, h⟩

end Erdos132N7Graph

open Erdos132N7Graph in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro A h7 hD3 c hc hmax hbig
  have hcpos : 0 < c := by
    obtain ⟨⟨s, t⟩, hst, hr⟩ := Finset.mem_image.mp hc
    rw [← hr]
    exact dist_pos.mpr (Finset.mem_offDiag.mp hst).2.2
  -- at most ten ordered pairs at distance `c`
  have hE : E c A ≤ 10 := by
    rw [E_eq_offDiag c hcpos A]
    have hsum : A.offDiag.card = ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2),
        (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
      Finset.card_eq_sum_card_image _ _
    have hsplit : (A.offDiag.filter (fun p => dist p.1 p.2 = c)).card +
        ∑ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c,
          (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card =
        ∑ d ∈ A.offDiag.image (fun p => dist p.1 p.2),
          (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
      Finset.add_sum_erase _ (fun d => (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card) hc
    have hlow : ((A.offDiag.image (fun p => dist p.1 p.2)).erase c).card • 16 ≤
        ∑ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c,
          (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card :=
      Finset.card_nsmul_le_sum _ _ _ (fun d hd => by
        have h8 : 8 ≤ OMA.S_erdos_132.pairMultiplicity A d :=
          hbig d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
        have h8' : 8 ≤ (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2 := h8
        omega)
    have herase := Finset.card_erase_of_mem hc
    have hoff : A.offDiag.card = 42 := by rw [Finset.offDiag_card, h7]
    rw [smul_eq_mul] at hlow
    have hb : (A.offDiag.filter (fun p => dist p.1 p.2 = c)).card ≤ 10 := by omega
    exact hb
  rcases graph c hcpos A h7 hE with ⟨C, hC, hcov⟩ | h
  · exact Or.inl (indep_of_cover c A C h7 hC hcov)
  · exact Or.inr h
