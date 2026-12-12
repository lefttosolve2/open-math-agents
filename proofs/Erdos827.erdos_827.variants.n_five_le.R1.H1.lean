import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1
import Mathlib

/-
The fixed-chord bound for Erdős 827

Use the same circle intersection bound twice. First it forces a unique center
for a triple. Then, with points and centers exchanged, it bounds the number of
possible centers for a chord. No four concyclic points makes the map from
completions to these centers injective.
The previous proof by @ivillar and the geometry lemmas by @Genbox motivated this argument.
-/

open Finset EuclideanGeometry Erdos827

private lemma two_circles {S : Finset ℝ²} {a b : ℝ²} {r s : ℝ} (ne : a ≠ b)
    (ha : ∀ p ∈ S, dist p a = r) (hb : ∀ p ∈ S, dist p b = s) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp h
  exact (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) ne xy
    (ha x hx) (ha y hy) (ha z hz) (hb x hx) (hb y hy) (hb z hz)).elim xz.symm yz.symm

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1.H1 := by
  classical
  intro X gp
  have circles : ∀ T ⊆ X, T.card = 3 → ∃ o : ℝ², ∃ r : ℝ, ∀ p ∈ T, dist p o = r := by
    intro T sub card
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp card
    have ind : AffineIndependent ℝ ![a, b, c] :=
      affineIndependent_iff_not_collinear_set.mpr
        (gp.1 (sub (by simp)) (sub (by simp)) (sub (by simp)) ab bc ac)
    obtain ⟨C, ⟨_, h⟩, _⟩ := ind.existsUnique_dist_eq
    refine ⟨C.center, C.radius, fun p hp => mem_sphere.mp (h ?_)⟩
    simpa [Matrix.range_cons, Matrix.range_empty, or_comm, or_left_comm, or_assoc] using hp
  choose! o R onCircle using circles
  refine ⟨R, ?_, ?_⟩
  · intro T sub card r
    have h := onCircle T sub card
    constructor
    · rintro rfl
      exact ⟨o T, h⟩
    · rintro ⟨u, hu⟩
      have eq : o T = u := by
        by_contra ne
        have := two_circles ne h hu
        omega
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < T.card by omega)
      rw [← h p hp, eq, hu p hp]
  · intro B sub card r
    let S := (X \ B).filter fun z => R (insert z B) = r
    let f (z : ℝ²) := o (insert z B)
    have data {z} (hz : z ∈ S) : z ∈ X ∧ z ∉ B ∧ ∀ p ∈ insert z B, dist p (f z) = r := by
      obtain ⟨hz, hr⟩ := mem_filter.mp hz
      obtain ⟨zx, zb⟩ := mem_sdiff.mp hz
      exact ⟨zx, zb, hr ▸ onCircle _ (insert_subset zx sub) (by simp [zb, card])⟩
    have inj : Set.InjOn f S := by
      intro x hx y hy eq
      obtain ⟨xx, xb, dx⟩ := data hx
      obtain ⟨yx, yb, dy⟩ := data hy
      by_contra ne
      apply gp.2 (↑(insert x (insert y B)) : Set ℝ²)
      · exact coe_subset.mpr (insert_subset xx (insert_subset yx sub))
      · simp [ne, xb, yb, card]
      · refine ⟨f y, r, fun p hp => ?_⟩
        rcases mem_insert.mp (mem_coe.mp hp) with rfl | h
        · rw [← eq]
          exact dx _ (mem_insert_self ..)
        · exact dy _ h
    have chord (p) (hp : p ∈ B) : ∀ q ∈ S.image f, dist q p = r := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
      rw [dist_comm]
      exact (data hz).2.2 _ (mem_insert_of_mem hp)
    change S.card ≤ 2
    rw [← card_image_of_injOn inj]
    obtain ⟨a, b, ab, hB⟩ := card_eq_two.mp card
    exact two_circles ab (chord a (by simp [hB])) (chord b (by simp [hB]))
