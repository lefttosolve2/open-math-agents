import OMAStatements.S_arxiv_2506_22672
import Mathlib

open OMA.S_arxiv_2506_22672
open scoped InnerProductSpace

namespace OMA.X_arxiv_2506_22672

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gp (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F)
    (x y : V) (hx : x ∈ F.positive) (hy : y ∈ F.positive) (hs : x + y ∈ F.roots)
    (hc : F.centralWeight (x + y) ≠ 0) : x - y ∈ F.roots := by
  classical
  by_contra hd
  have heq := F.curvature_eq x hx y hy hs hc hd
  have hb := F.bracket_pos x hx y hy hs hc
  have hmy : 0 < F.metric y := F.metric_pos y (F.positive_roots y hy).1 (F.positive_roots y hy).2
  have hmx : 0 < F.metric x := F.metric_pos x (F.positive_roots x hx).1 (F.positive_roots x hx).2
  have hdiag : diagonalFactor F.positive F.metric x y < 1 := by
    unfold diagonalFactor
    split_ifs with h
    · rw [hQ x hx y hy h, div_lt_one (by linarith)]; linarith
    · norm_num
  have hneg : (F.curvature x x y y).re < 0 := by
    rw [heq]
    have h1 := mul_pos hb hmy
    have h2 : diagonalFactor F.positive F.metric x y - 1 < 0 := by linarith
    have := mul_neg_of_neg_of_pos h2 h1
    linarith [mul_assoc (diagonalFactor F.positive F.metric x y - 1) (F.bracketSquare x y) (F.metric y)]
  have hG' := hG (fun z => if z = x then 1 else 0) (fun z => if z = y then 1 else 0)
  have hsum : (∑ a ∈ F.positive, ∑ b ∈ F.positive, ∑ c ∈ F.positive, ∑ d ∈ F.positive,
      F.curvature a b c d * (fun z => if z = x then (1 : ℂ) else 0) a *
        star ((fun z => if z = x then (1 : ℂ) else 0) b) *
        (fun z => if z = y then (1 : ℂ) else 0) c *
        star ((fun z => if z = y then (1 : ℂ) else 0) d)) = F.curvature x x y y := by
    simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp [Finset.sum_ite_eq', hx, hy]
  rw [hsum] at hG'
  linarith


theorem len_expand (u v : V) (p r : ℝ) :
    lengthSquared (p • u + r • v) =
      p * p * ⟪u, u⟫_ℝ + 2 * p * r * ⟪u, v⟫_ℝ + r * r * ⟪v, v⟫_ℝ := by
  unfold lengthSquared
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u v]; ring

theorem main_proof (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F) :
    Integrable F := by
  intro a ha b hb hab hcw
  by_contra hnot
  have hd : -(a + b) ∈ F.positive := (F.orientation (a + b) hab hcw).resolve_left hnot
  have hra := (F.positive_roots a ha)
  have hrb := (F.positive_roots b hb)
  have hrd := (F.positive_roots _ hd)
  have hs := F.short_pos
  set s := F.shortLengthSquared
  set cw := F.centralWeight
  set A := ⟪a, a⟫_ℝ
  set B := ⟪b, b⟫_ℝ
  set C := ⟪a, b⟫_ℝ
  -- length bounds for an explicit combination
  have lb : ∀ p r : ℝ, p • a + r • b ∈ F.roots →
      s ≤ p * p * A + 2 * p * r * C + r * r * B ∧ p * p * A + 2 * p * r * C + r * r * B ≤ 3 * s := by
    intro p r h
    rw [← len_expand]; exact F.root_bounds _ h
  have e1 : a - b = (1:ℝ) • a + (-1:ℝ) • b := by simp [sub_eq_add_neg]
  have e2 : a - -(a + b) = (2:ℝ) • a + (1:ℝ) • b := by rw [two_smul]; simp; abel
  have e3 : b - -(a + b) = (1:ℝ) • a + (2:ℝ) • b := by rw [two_smul]; simp; abel
  have eA : a = (1:ℝ) • a + (0:ℝ) • b := by simp
  have eB : b = (0:ℝ) • a + (1:ℝ) • b := by simp
  have eD : -(a + b) = (-1:ℝ) • a + (-1:ℝ) • b := by simp; abel
  have r1 := gp F hQ hG a b ha hb hab hcw
  have r2 := gp F hQ hG a _ ha hd (by rw [show a + -(a + b) = -b by abel]; exact F.roots_neg b hrb.1)
    (by rw [show a + -(a + b) = -b by abel, map_neg]; exact neg_ne_zero.mpr hrb.2)
  have r3 := gp F hQ hG b _ hb hd (by rw [show b + -(a + b) = -a by abel]; exact F.roots_neg a hra.1)
    (by rw [show b + -(a + b) = -a by abel, map_neg]; exact neg_ne_zero.mpr hra.2)
  have L1 := lb 1 (-1) (e1 ▸ r1)
  have L2 := lb 2 1 (e2 ▸ r2)
  have L3 := lb 1 2 (e3 ▸ r3)
  have LA := lb 1 0 (eA ▸ hra.1)
  have LB := lb 0 1 (eB ▸ hrb.1)
  have LD := lb (-1) (-1) (eD ▸ hrd.1)
  have hA : A = s := by linarith [L1.2, L2.2, L3.2, LA.1, LB.1, LD.1]
  have hB : B = s := by linarith [L1.2, L2.2, L3.2, LA.1, LB.1, LD.1]
  have hC : 2 * C = -s := by linarith [L1.2, L2.2, L3.2, LA.1, LB.1, LD.1]
  -- the two long roots must be central-weight null
  have bad : ∀ p r : ℝ, p • a + r • b ∈ F.roots → p * p * A + 2 * p * r * C + r * r * B = 7 * s →
      False := by
    intro p r h h7
    have := (lb p r h).2
    linarith
  have z1 : cw (a - -(a + b)) = 0 := by
    by_contra hz
    rcases F.orientation _ r2 hz with hx | hx
    · have := gp F hQ hG _ _ hx hd
        (by rw [show a - -(a + b) + -(a + b) = a by abel]; exact hra.1)
        (by rw [show a - -(a + b) + -(a + b) = a by abel]; exact hra.2)
      have e : a - -(a + b) - -(a + b) = (3:ℝ) • a + (2:ℝ) • b := by
        simp only [sub_neg_eq_add]; module
      exact bad 3 2 (e ▸ this) (by rw [hA, hB]; linarith)
    · have := gp F hQ hG _ _ hx ha
        (by rw [show -(a - -(a + b)) + a = -(a + b) by abel]; exact hrd.1)
        (by rw [show -(a - -(a + b)) + a = -(a + b) by abel]; exact hrd.2)
      have e : -(a - -(a + b)) - a = (-3:ℝ) • a + (-1:ℝ) • b := by
        simp only [sub_neg_eq_add]; module
      exact bad (-3) (-1) (e ▸ this) (by rw [hA, hB]; linarith)
  have z2 : cw (b - -(a + b)) = 0 := by
    by_contra hz
    rcases F.orientation _ r3 hz with hx | hx
    · have := gp F hQ hG _ _ hx hd
        (by rw [show b - -(a + b) + -(a + b) = b by abel]; exact hrb.1)
        (by rw [show b - -(a + b) + -(a + b) = b by abel]; exact hrb.2)
      have e : b - -(a + b) - -(a + b) = (2:ℝ) • a + (3:ℝ) • b := by
        simp only [sub_neg_eq_add]; module
      exact bad 2 3 (e ▸ this) (by rw [hA, hB]; linarith)
    · have := gp F hQ hG _ _ hx hb
        (by rw [show -(b - -(a + b)) + b = -(a + b) by abel]; exact hrd.1)
        (by rw [show -(b - -(a + b)) + b = -(a + b) by abel]; exact hrd.2)
      have e : -(b - -(a + b)) - b = (-1:ℝ) • a + (-3:ℝ) • b := by
        simp only [sub_neg_eq_add]; module
      exact bad (-1) (-3) (e ▸ this) (by rw [hA, hB]; linarith)
  simp only [map_sub, map_neg, map_add] at z1 z2
  exact hra.2 (by linarith)

end OMA.X_arxiv_2506_22672

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hQ hG
  exact OMA.X_arxiv_2506_22672.main_proof F hQ hG
