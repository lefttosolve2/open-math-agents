import OMAStatements.S_arxiv_2506_22672
import Mathlib

/-!
Key fact: for positive x, y with x + y a root of nonzero central weight, x - y is a root;
otherwise the curvature formula makes R(x,x,y,y) negative, against Griffiths semipositivity
tested on indicator vectors. If a + b were not positive, p = -(a + b) is positive, and the key
fact forces a - b, 2a + b, a + 2b to be roots; the length bounds then pin |a|^2 = |b|^2 = L and
<a,b> = -L/2, and one more application of the key fact yields a root of squared length 7L > 3L.
-/

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  classical
  intro V _ _ F hQK hG
  have keyF : ∀ x ∈ F.positive, ∀ y ∈ F.positive, x + y ∈ F.roots →
      F.centralWeight (x + y) ≠ 0 → x - y ∈ F.roots := by
    intro x hx y hy hxy hcw
    by_contra hnot
    have hc := F.curvature_eq x hx y hy hxy hcw hnot
    have hbr := F.bracket_pos x hx y hy hxy hcw
    have hmx := F.metric_pos x (F.positive_roots x hx).1 (F.positive_roots x hx).2
    have hmy := F.metric_pos y (F.positive_roots y hy).1 (F.positive_roots y hy).2
    have hfac : OMA.S_arxiv_2506_22672.diagonalFactor F.positive F.metric x y - 1 < 0 := by
      unfold OMA.S_arxiv_2506_22672.diagonalFactor
      split_ifs with h
      · rw [hQK x hx y hy h]
        have : F.metric y / (F.metric x + F.metric y) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        linarith
      · norm_num
    have hneg : (F.curvature x x y y).re < 0 := by
      rw [hc]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac hbr) hmy
    have hpos := hG (fun a => if a = x then 1 else 0) (fun a => if a = y then 1 else 0)
    simp [hx, hy] at hpos
    linarith
  unfold OMA.S_arxiv_2506_22672.Integrable
  intro a ha b hb hab hcw
  by_contra hnP
  have hp : -(a + b) ∈ F.positive := (F.orientation (a + b) hab hcw).resolve_left hnP
  obtain ⟨haR, hca⟩ := F.positive_roots a ha
  obtain ⟨hbR, hcb⟩ := F.positive_roots b hb
  obtain ⟨hpR, hcp⟩ := F.positive_roots _ hp
  have h1 : a - b ∈ F.roots := keyF a ha b hb hab hcw
  have h2 : a + a + b ∈ F.roots := by
    have := keyF a ha _ hp
      (by rw [show a + -(a + b) = -b by abel]; exact F.roots_neg b hbR)
      (by rw [show a + -(a + b) = -b by abel, map_neg]; exact neg_ne_zero.mpr hcb)
    rwa [show a - -(a + b) = a + a + b by abel] at this
  have hlen : ∀ s t : ℝ, OMA.S_arxiv_2506_22672.lengthSquared (s • a + t • b) =
      s ^ 2 * ⟪a, a⟫_ℝ + 2 * s * t * ⟪a, b⟫_ℝ + t ^ 2 * ⟪b, b⟫_ℝ := by
    intro s t
    unfold OMA.S_arxiv_2506_22672.lengthSquared
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    ring
  have bnd : ∀ v ∈ F.roots, ∀ s t : ℝ, v = s • a + t • b →
      F.shortLengthSquared ≤ s ^ 2 * ⟪a, a⟫_ℝ + 2 * s * t * ⟪a, b⟫_ℝ + t ^ 2 * ⟪b, b⟫_ℝ ∧
      s ^ 2 * ⟪a, a⟫_ℝ + 2 * s * t * ⟪a, b⟫_ℝ + t ^ 2 * ⟪b, b⟫_ℝ
        ≤ 3 * F.shortLengthSquared := by
    intro v hv s t e
    rw [← hlen, ← e]
    exact F.root_bounds v hv
  have hL := F.short_pos
  obtain ⟨hA1, -⟩ := bnd a haR 1 0 (by module)
  obtain ⟨hB1, -⟩ := bnd b hbR 0 1 (by module)
  obtain ⟨-, hD2⟩ := bnd (a - b) h1 1 (-1) (by module)
  obtain ⟨-, hE2⟩ := bnd (a + a + b) h2 2 1 (by module)
  by_cases hd : F.centralWeight (a - b) = 0
  · have hcw2 : F.centralWeight (a + a + b) ≠ 0 := by
      simp only [map_add, map_sub] at hd ⊢
      intro h
      apply hca
      linarith
    rcases F.orientation _ h2 hcw2 with hq | hq
    · have := keyF _ hp _ hq
        (by rw [show -(a + b) + (a + a + b) = a by abel]; exact haR)
        (by rw [show -(a + b) + (a + a + b) = a by abel]; exact hca)
      obtain ⟨-, h⟩ := bnd _ this (-3) (-2) (by module)
      linarith
    · have := keyF a ha _ hq
        (by rw [show a + -(a + a + b) = -(a + b) by abel]; exact hpR)
        (by rw [show a + -(a + a + b) = -(a + b) by abel]; exact hcp)
      obtain ⟨-, h⟩ := bnd _ this 3 1 (by module)
      linarith
  · rcases F.orientation _ h1 hd with hq | hq
    · have := keyF b hb _ hq
        (by rw [show b + (a - b) = a by abel]; exact haR)
        (by rw [show b + (a - b) = a by abel]; exact hca)
      obtain ⟨-, h⟩ := bnd _ this (-1) 2 (by module)
      linarith
    · have := keyF a ha _ hq
        (by rw [show a + -(a - b) = b by abel]; exact hbR)
        (by rw [show a + -(a - b) = b by abel]; exact hcb)
      obtain ⟨-, h⟩ := bnd _ this 2 (-1) (by module)
      linarith
