import OMAStatements.S_arxiv_2507_16484
import Mathlib

open OMA.S_arxiv_2507_16484

namespace Proof_arxiv_2507_16484

private lemma diagonalOffset_4 : diagonalOffset 4 = 3 := by
  simp [diagonalOffset, roundEven]
  norm_num

private lemma diagonalOffset_3 : diagonalOffset 3 = 2 := by
  simp [diagonalOffset, roundEven]
  norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ec33fa095066a575ed14d320eb9e77b4e89e93e/proofs/mo-428252.lean#L728-L733 (via LTS Wiki)
private lemma dotProduct_eigenvectorBasis {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsHermitian) (j k : Fin r) :
    dotProduct (hA.eigenvectorBasis j).ofLp (hA.eigenvectorBasis k).ofLp =
      if j = k then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j k
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

private lemma dot_eq_dotProduct (x y : Vec) : dot x y = dotProduct x y := rfl

private lemma eig_analysis (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1 / 16384)
    (x : Vec) (μ : ℝ) (hx_eig : eig t x μ) (hx_norm : dot x x = 1)
    (hx_lift : dot (tail t) (lift x) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 * dot (lift x) (lift x)) :
    |x 1| ≤ 1 / 1000 ∧ |x 2| ≤ 1 / 3000 ∧ (3 / 4 : ℝ) < x 3 ^ 2 := by
  have hnorm4 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    simpa [dot, Fin.sum_univ_four, pow_two] using hx_norm
  have hlift_norm : dot (lift x) (lift x) ≤ 2 := by
    have h1 : dot (lift x) (lift x) = x 0 ^ 2 + (x 1 + x 3) ^ 2 + x 2 ^ 2 := by
      simp [dot, lift, Fin.sum_univ_four, pow_two]
    nlinarith [sq_nonneg (x 1 - x 3)]
  have htail_val : dot (tail t) (lift x) = 2 * x 0 + t * (x 1 + x 3) := by
    simp only [dot, tail, lift, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [diagonalOffset_4, diagonalOffset_3]
    push_cast
    ring
  have hsq : (2 * x 0 + t * (x 1 + x 3)) ^ 2 ≤ 2 * (1 / 10000 : ℝ) ^ 2 := by
    rw [← htail_val]
    nlinarith [sq_nonneg (1 / 10000 : ℝ)]
  have hx1_bd : |x 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hx3_bd : |x 3| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hx13_bd : |t * (x 1 + x 3)| ≤ 1 / 8192 := by
    have h13 : -2 ≤ x 1 + x 3 ∧ x 1 + x 3 ≤ 2 := by
      have := abs_le.mp hx1_bd
      have := abs_le.mp hx3_bd
      constructor <;> linarith
    rw [abs_le]
    constructor <;> nlinarith
  have h2x0_t : |2 * x 0 + t * (x 1 + x 3)| ≤ 1 / 5000 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hx0_bd : |x 0| ≤ 1 / 4000 := by
    have h1 := abs_le.mp h2x0_t
    have h2 := abs_le.mp hx13_bd
    rw [abs_le]
    constructor <;> linarith
  have he0 : 2 * (x 1 + x 2) = μ * x 0 := hx_eig.1
  have he1 : 2 * x 0 + (1 + 3 * t) * x 1 + t * x 3 = μ * x 1 := by
    have h := hx_eig.2.1
    simp only [diagonalOffset_4] at h
    push_cast at h
    linarith
  have he2 : 2 * x 0 - x 2 = μ * x 2 := hx_eig.2.2.1
  have he3 : t * x 1 + (1 + 2 * t) * x 3 = μ * x 3 := by
    have h := hx_eig.2.2.2
    simp only [diagonalOffset_4, diagonalOffset_3] at h
    push_cast at h
    linarith
  have hmu_sq : μ ^ 2 ≤ 49 := by
    have hx0_b := abs_le.mp hx0_bd
    have hx1_b := abs_le.mp hx1_bd
    have hx3_b := abs_le.mp hx3_bd
    have hx2_b : -1 ≤ x 2 ∧ x 2 ≤ 1 := by
      constructor <;> nlinarith only [hnorm4, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
    have hc0 : (2 * (x 1 + x 2)) ^ 2 ≤ 16 := by
      have h : -4 ≤ 2 * (x 1 + x 2) ∧ 2 * (x 1 + x 2) ≤ 4 := by
        constructor <;> linarith only [hx1_b.1, hx1_b.2, hx2_b.1, hx2_b.2]
      nlinarith only [h.1, h.2]
    have hc1 : (2 * x 0 + (1 + 3 * t) * x 1 + t * x 3) ^ 2 ≤ 16 := by
      have ht_x1 : -(1 + 3 * t) ≤ (1 + 3 * t) * x 1 ∧ (1 + 3 * t) * x 1 ≤ 1 + 3 * t := by
        constructor <;> nlinarith only [ht0, hx1_b.1, hx1_b.2]
      have ht_x3 : -t ≤ t * x 3 ∧ t * x 3 ≤ t := by
        constructor <;> nlinarith only [ht0, hx3_b.1, hx3_b.2]
      have h : -4 ≤ 2 * x 0 + (1 + 3 * t) * x 1 + t * x 3 ∧
          2 * x 0 + (1 + 3 * t) * x 1 + t * x 3 ≤ 4 := by
        constructor <;> linarith only [ht1, hx0_b.1, hx0_b.2, ht_x1.1, ht_x1.2, ht_x3.1, ht_x3.2]
      nlinarith only [h.1, h.2]
    have hc2 : (2 * x 0 - x 2) ^ 2 ≤ 9 := by
      have h : -3 ≤ 2 * x 0 - x 2 ∧ 2 * x 0 - x 2 ≤ 3 := by
        constructor <;> linarith only [hx0_b.1, hx0_b.2, hx2_b.1, hx2_b.2]
      nlinarith only [h.1, h.2]
    have hc3 : (t * x 1 + (1 + 2 * t) * x 3) ^ 2 ≤ 4 := by
      have ht_x1 : -t ≤ t * x 1 ∧ t * x 1 ≤ t := by
        constructor <;> nlinarith only [ht0, hx1_b.1, hx1_b.2]
      have ht_x3 : -(1 + 2 * t) ≤ (1 + 2 * t) * x 3 ∧ (1 + 2 * t) * x 3 ≤ 1 + 2 * t := by
        constructor <;> nlinarith only [ht0, hx3_b.1, hx3_b.2]
      have h : -2 ≤ t * x 1 + (1 + 2 * t) * x 3 ∧ t * x 1 + (1 + 2 * t) * x 3 ≤ 2 := by
        constructor <;> linarith only [ht1, ht_x1.1, ht_x1.2, ht_x3.1, ht_x3.2]
      nlinarith only [h.1, h.2]
    have hsum : μ ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) =
        (2 * (x 1 + x 2)) ^ 2 + (2 * x 0 + (1 + 3 * t) * x 1 + t * x 3) ^ 2 +
        (2 * x 0 - x 2) ^ 2 + (t * x 1 + (1 + 2 * t) * x 3) ^ 2 := by
      rw [he0, he1, he2, he3]
      ring
    rw [hnorm4, mul_one] at hsum
    linarith only [hsum, hc0, hc1, hc2, hc3]
  have hmu_bd : -7 ≤ μ ∧ μ ≤ 7 := by
    constructor <;> nlinarith only [hmu_sq]
  have hmu_near : 1 / 2 < μ ∧ μ < 3 / 2 := by
    by_contra hnot
    have hge : (1 / 2 : ℝ) ≤ |μ - 1| := by
      rw [not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h | h
      · rw [abs_of_nonpos (by linarith only [h])]; linarith only [h]
      · rw [abs_of_nonneg (by linarith only [h])]; linarith only [h]
    have h2t : (1 / 4 : ℝ) ≤ |μ - 1 - 2 * t| := by
      have htri := abs_sub_abs_le_abs_sub (μ - 1) (2 * t)
      have hab : |2 * t| ≤ 1 / 8192 := by
        rw [abs_of_pos (by linarith only [ht0])]; linarith only [ht1]
      have hsub : (μ - 1) - (2 * t) = μ - 1 - 2 * t := by ring
      linarith only [hge, htri, hab, hsub]
    have h3t : (1 / 4 : ℝ) ≤ |μ - 1 - 3 * t| := by
      have htri := abs_sub_abs_le_abs_sub (μ - 1) (3 * t)
      have hab : |3 * t| ≤ 3 / 16384 := by
        rw [abs_of_pos (by linarith only [ht0])]; linarith only [ht1]
      have hsub : (μ - 1) - (3 * t) = μ - 1 - 3 * t := by ring
      linarith only [hge, htri, hab, hsub]
    have hx3_small : x 3 ^ 2 ≤ 1 / 1000 := by
      have he3' : (μ - 1 - 2 * t) * x 3 = t * x 1 := by linarith only [he3]
      have hs : (1 / 16 : ℝ) ≤ (μ - 1 - 2 * t) ^ 2 := by
        nlinarith only [h2t, sq_abs (μ - 1 - 2 * t)]
      have hsq_eq : (μ - 1 - 2 * t) ^ 2 * x 3 ^ 2 = t ^ 2 * x 1 ^ 2 := by
        linear_combination ((μ - 1 - 2 * t) * x 3 + t * x 1) * he3'
      have hx1_sq : x 1 ^ 2 ≤ 1 := by
        nlinarith only [hnorm4, sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
      have ht_sq : t ^ 2 ≤ (1 / 16384 : ℝ) ^ 2 := by nlinarith only [ht0, ht1]
      have h16 : (1 / 16 : ℝ) * x 3 ^ 2 ≤ (μ - 1 - 2 * t) ^ 2 * x 3 ^ 2 :=
        mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      have htx1 : t ^ 2 * x 1 ^ 2 ≤ (1 / 16384 : ℝ) ^ 2 := by
        nlinarith only [ht_sq, hx1_sq, sq_nonneg t]
      linarith only [h16, hsq_eq, htx1]
    have hx1_small : x 1 ^ 2 ≤ 1 / 1000 := by
      have he1' : (μ - 1 - 3 * t) * x 1 = 2 * x 0 + t * x 3 := by linarith only [he1]
      have hs : (1 / 16 : ℝ) ≤ (μ - 1 - 3 * t) ^ 2 := by
        nlinarith only [h3t, sq_abs (μ - 1 - 3 * t)]
      have hsq_eq : (μ - 1 - 3 * t) ^ 2 * x 1 ^ 2 = (2 * x 0 + t * x 3) ^ 2 := by
        linear_combination ((μ - 1 - 3 * t) * x 1 + (2 * x 0 + t * x 3)) * he1'
      have h0 := abs_le.mp hx0_bd
      have h3 := abs_le.mp hx3_bd
      have h03 : -1 / 1000 ≤ 2 * x 0 + t * x 3 ∧ 2 * x 0 + t * x 3 ≤ 1 / 1000 := by
        constructor <;> nlinarith only [ht0, ht1, h0.1, h0.2, h3.1, h3.2]
      have h03_sq : (2 * x 0 + t * x 3) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        nlinarith only [h03.1, h03.2]
      have h16 : (1 / 16 : ℝ) * x 1 ^ 2 ≤ (μ - 1 - 3 * t) ^ 2 * x 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      linarith only [h16, hsq_eq, h03_sq]
    have hx2_small : x 2 ^ 2 ≤ 1 / 25 := by
      have he0' : 2 * x 2 = μ * x 0 - 2 * x 1 := by linarith only [he0]
      have h0 := abs_le.mp hx0_bd
      have h1 : -1 / 10 ≤ x 1 ∧ x 1 ≤ 1 / 10 := by constructor <;> nlinarith only [hx1_small]
      have hmu_x0 : -7 / 4000 ≤ μ * x 0 ∧ μ * x 0 ≤ 7 / 4000 := by
        constructor <;> nlinarith only [hmu_bd.1, hmu_bd.2, h0.1, h0.2]
      have h2 : -1 / 5 ≤ x 2 ∧ x 2 ≤ 1 / 5 := by
        constructor <;> linarith only [he0', h1.1, h1.2, hmu_x0.1, hmu_x0.2]
      nlinarith only [h2.1, h2.2]
    have h0 := abs_le.mp hx0_bd
    have hx0_sq : x 0 ^ 2 ≤ (1 / 4000 : ℝ) ^ 2 := by nlinarith only [h0.1, h0.2]
    linarith only [hnorm4, hx0_sq, hx1_small, hx2_small, hx3_small]
  have hx2_bd : |x 2| ≤ 1 / 3000 := by
    have he2' : (μ + 1) * x 2 = 2 * x 0 := by linarith only [he2]
    have h0 := abs_le.mp hx0_bd
    rw [abs_le]
    constructor <;> nlinarith only [hmu_near.1, he2', h0.1, h0.2]
  have hx1_final : |x 1| ≤ 1 / 1000 := by
    have h0 := abs_le.mp hx0_bd
    have h2 := abs_le.mp hx2_bd
    rw [abs_le]
    constructor <;> nlinarith only [he0, hmu_near.1, hmu_near.2, h0.1, h0.2, h2.1, h2.2]
  have hx3_final : (3 / 4 : ℝ) < x 3 ^ 2 := by
    have h0 := abs_le.mp hx0_bd
    have h1 := abs_le.mp hx1_final
    have h2 := abs_le.mp hx2_bd
    nlinarith only [hnorm4, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  exact ⟨hx1_final, hx2_bd, hx3_final⟩

private lemma two_orth_vec_last_sq_le_one (u v : Vec)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    u 3 ^ 2 + v 3 ^ 2 ≤ 1 := by
  let w : Vec := ![-u 3 * u 0 - v 3 * v 0, -u 3 * u 1 - v 3 * v 1,
    -u 3 * u 2 - v 3 * v 2, 1 - u 3 * u 3 - v 3 * v 3]
  have hw : 0 ≤ dot w w := by
    simp only [dot]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg (w k)
  have hexp : dot w w = 1 - u 3 ^ 2 - v 3 ^ 2 := by
    have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 := by
      simpa [dot, Fin.sum_univ_four, pow_two] using hu
    have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
      simpa [dot, Fin.sum_univ_four, pow_two] using hv
    have huv' : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 := by
      simpa [dot, Fin.sum_univ_four] using huv
    simp only [dot, w, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination u 3 ^ 2 * hu' + v 3 ^ 2 * hv' + 2 * u 3 * v 3 * huv'
  linarith only [hw, hexp]

end Proof_arxiv_2507_16484

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  intro ⟨m₀, hm⟩
  set m : ℕ := max 14 m₀
  have hm_ge : m ≥ max 14 m₀ := le_rfl
  have hm14 : 14 ≤ m := le_max_left 14 m₀
  set t : ℝ := (1 / 2 : ℝ) ^ m
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 16384 := by
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 14 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm14
    norm_num at hpow
    exact hpow
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 2, 2, 0;
       2, 1 + 3 * t, 0, t;
       2, 0, -1, 0;
       0, t, 0, 1 + 2 * t]
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  let s : Fin 4 → Vec := fun i => (hA.eigenvectorBasis i).ofLp
  let l : Fin 4 → ℝ := hA.eigenvalues
  have hs_eig : ∀ i, eig t (s i) (l i) := by
    intro i
    have hmv := hA.mulVec_eigenvectorBasis i
    have h0 := congr_fun hmv 0
    have h1 := congr_fun hmv 1
    have h2 := congr_fun hmv 2
    have h3 := congr_fun hmv 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, A] at h0 h1 h2 h3
    simp only [eig, Proof_arxiv_2507_16484.diagonalOffset_4,
      Proof_arxiv_2507_16484.diagonalOffset_3]
    push_cast
    dsimp only [s, l]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
  have hs_orth : ∀ i j, dot (s i) (s j) = if i = j then 1 else 0 := by
    intro i j
    exact Proof_arxiv_2507_16484.dotProduct_eigenvectorBasis hA i j
  obtain ⟨I, h1, h2⟩ := hm m hm_ge s l hs_eig hs_orth
  have hI_mem : ∀ i ∈ I, |s i 1| ≤ 1 / 1000 ∧ |s i 2| ≤ 1 / 3000 ∧ (3 / 4 : ℝ) < s i 3 ^ 2 := by
    intro i hi
    have hmem : lift (s i) ∈ Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))) :=
      Submodule.subset_span (Set.mem_image_of_mem lift (Set.mem_image_of_mem s (Finset.mem_coe.mpr hi)))
    exact Proof_arxiv_2507_16484.eig_analysis t ht0 ht1 (s i) (l i) (hs_eig i)
      (by simpa using hs_orth i i) (h1 (lift (s i)) hmem)
  have hI_card : ∀ i ∈ I, ∀ j ∈ I, i = j := by
    intro i hi j hj
    by_contra hij
    have h3i := (hI_mem i hi).2.2
    have h3j := (hI_mem j hj).2.2
    have hle := Proof_arxiv_2507_16484.two_orth_vec_last_sq_le_one (s i) (s j)
      (by simpa using hs_orth i i) (by simpa using hs_orth j j)
      (by simpa [hij] using hs_orth i j)
    linarith
  obtain ⟨v, hvW, hv_dist⟩ := h2
  by_cases hI_empty : I = ∅
  · subst hI_empty
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at hvW
    subst hvW
    have hcur : dot (0 - current) (0 - current) = 1 := by
      simp [dot, current, Fin.sum_univ_four]
    linarith
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI_empty
    have hsub : lift '' (s '' (I : Set (Fin 4))) ⊆ {lift (s i)} := by
      rintro y ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      have hji : j = i := hI_card j hj i hi
      subst hji
      rfl
    have hv_span : v ∈ Submodule.span ℝ {lift (s i)} := Submodule.span_mono hsub hvW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    obtain ⟨hx1, hx2, hx3⟩ := hI_mem i hi
    have hdist_ge : dot (c • lift (s i) - current) (c • lift (s i) - current) =
        (c * s i 0) ^ 2 + (c * (s i 1 + s i 3)) ^ 2 + (c * s i 2 - 1) ^ 2 := by
      simp [dot, lift, current, Fin.sum_univ_four, pow_two]
    have h13_sq : (1 / 16 : ℝ) ≤ (s i 1 + s i 3) ^ 2 := by
      have h1 := abs_le.mp hx1
      have h3 : s i 3 < -1 / 2 ∨ 1 / 2 < s i 3 := by
        by_contra hnot
        rw [not_or, not_lt, not_lt] at hnot
        nlinarith
      rcases h3 with h3 | h3
      · nlinarith
      · nlinarith
    have hbad : (1 / 16 : ℝ) ≤ dot (c • lift (s i) - current) (c • lift (s i) - current) := by
      rw [hdist_ge]
      by_cases hc : 1 ≤ c ^ 2
      · have hterm : (1 / 16 : ℝ) ≤ (c * (s i 1 + s i 3)) ^ 2 := by
          have : (c * (s i 1 + s i 3)) ^ 2 = c ^ 2 * (s i 1 + s i 3) ^ 2 := by ring
          rw [this]
          nlinarith
        nlinarith [sq_nonneg (c * s i 0), sq_nonneg (c * s i 2 - 1)]
      · have hc' : -1 < c ∧ c < 1 := by
          constructor <;> nlinarith
        have h2 := abs_le.mp hx2
        have hterm : (1 / 16 : ℝ) ≤ (c * s i 2 - 1) ^ 2 := by
          have : c * s i 2 ≤ 1 / 3000 := by
            rcases le_or_gt 0 c with hc0 | hc0 <;> nlinarith
          nlinarith
        nlinarith [sq_nonneg (c * s i 0), sq_nonneg (c * (s i 1 + s i 3))]
    linarith
