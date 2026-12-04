import OMAStatements.S_mo_269642

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace OMA.X_mo_269642

section P2

open Matrix


variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem quad (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    ⟪x, toEuclideanLin A x⟫_ℝ =
      ∑ j, hA.eigenvalues j * (hA.eigenvectorBasis.repr x j) ^ 2 := by
  set b := hA.eigenvectorBasis
  have hx : x = ∑ j, b.repr x j • b j := (b.sum_repr x).symm
  have hAb : ∀ j, toEuclideanLin A (b j) = hA.eigenvalues j • b j := by
    intro j
    have := hA.mulVec_eigenvectorBasis j
    ext k
    simp only [toEuclideanLin_apply, PiLp.smul_apply]
    have h2 := congrFun this k
    simpa using h2
  have ho := orthonormal_iff_ite.mp b.orthonormal
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, hAb, inner_sum, sum_inner, inner_smul_left, inner_smul_right, ho]
  simp
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem normsq (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ j, (hA.eigenvectorBasis.repr x j) ^ 2 := by
  rw [← hA.eigenvectorBasis.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  simp


theorem repr_zero_of_mem (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (S : Finset ι)
    (x : EuclideanSpace ℝ ι)
    (hx : x ∈ Submodule.span ℝ (Set.range fun i : S => hA.eigenvectorBasis (i : ι))) :
    ∀ j, j ∉ S → hA.eigenvectorBasis.repr x j = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    intro j hj
    have hij : (i : ι) ≠ j := fun h => hj (h ▸ i.2)
    simp [hij]
  | zero => intro j _; simp
  | add y z _ _ hy hz => intro j hj; simp [hy j hj, hz j hj]
  | smul c y _ hy => intro j hj; simp [hy j hj]

theorem finrank_span_sub (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (S : Finset ι) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : S => hA.eigenvectorBasis (i : ι))) =
      S.card := by
  rw [finrank_span_eq_card]
  · simp
  · exact hA.eigenvectorBasis.orthonormal.linearIndependent.comp _ Subtype.val_injective

theorem count_le (A B : Matrix ι ι ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    (Finset.univ.filter fun i => hA.eigenvalues i ≤ t).card ≤
      (Finset.univ.filter fun i => hB.eigenvalues i ≤ t).card + (A - B).rank := by
  classical
  set SA := Finset.univ.filter fun i => hA.eigenvalues i ≤ t
  set TB := Finset.univ.filter fun i => ¬ hB.eigenvalues i ≤ t
  set V := Submodule.span ℝ (Set.range fun i : SA => hA.eigenvectorBasis (i : ι))
  set W := Submodule.span ℝ (Set.range fun i : TB => hB.eigenvectorBasis (i : ι))
  set K := LinearMap.ker (toEuclideanLin (A - B))
  have hV : Module.finrank ℝ V = SA.card := finrank_span_sub A hA SA
  have hW : Module.finrank ℝ W = TB.card := finrank_span_sub B hB TB
  have hrank : (A - B).rank + Module.finrank ℝ K = Fintype.card ι := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (toEuclideanLin (A - B))
    rw [finrank_euclideanSpace] at h1
    rw [rank_eq_finrank_range_toLin (A - B) (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis, ← toEuclideanLin_eq_toLin_orthonormal]
    exact h1
  have hTB : (Finset.univ.filter fun i => hB.eigenvalues i ≤ t).card + TB.card =
      Fintype.card ι := Finset.card_filter_add_card_filter_not _
  -- quadratic bounds
  have qV : ∀ x ∈ V, ⟪x, toEuclideanLin A x⟫_ℝ ≤ t * ‖x‖ ^ 2 := by
    intro x hx
    have h0 := repr_zero_of_mem A hA SA x hx
    rw [quad A hA x, normsq A hA x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ SA
    · have : hA.eigenvalues j ≤ t := (Finset.mem_filter.mp hj).2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · simp [h0 j hj]
  have qW : ∀ x ∈ W, x ≠ 0 → t * ‖x‖ ^ 2 < ⟪x, toEuclideanLin B x⟫_ℝ := by
    intro x hx hx0
    have h0 := repr_zero_of_mem B hB TB x hx
    rw [quad B hB x, normsq B hB x, Finset.mul_sum]
    have hne : hB.eigenvectorBasis.repr x ≠ 0 := by
      intro h; apply hx0
      simpa using congrArg hB.eigenvectorBasis.repr.symm h
    obtain ⟨j, hj⟩ : ∃ j, hB.eigenvectorBasis.repr x j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      ext j
      simp [hcon j]
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i ∈ TB
      · have : t < hB.eigenvalues i := lt_of_not_ge (Finset.mem_filter.mp hi).2
        exact mul_le_mul_of_nonneg_right this.le (sq_nonneg _)
      · simp [h0 i hi]
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      have hjT : j ∈ TB := by
        by_contra hjn
        exact hj (h0 j hjn)
      have : t < hB.eigenvalues j := lt_of_not_ge (Finset.mem_filter.mp hjT).2
      exact mul_lt_mul_of_pos_right this (by positivity)
  have hdisj : (V ⊓ K) ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    obtain ⟨⟨hxV, hxK⟩, hxW⟩ := hx
    have hAB : toEuclideanLin A x = toEuclideanLin B x := by
      have : toEuclideanLin (A - B) x = 0 := hxK
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      exact this
    have h1 := qV x hxV
    have h2 := qW x hxW hx0
    rw [hAB] at h1
    linarith
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ K) W
  have d2 := Submodule.finrank_sup_add_finrank_inf_eq V K
  rw [hdisj, finrank_bot] at d1
  have e1 := Submodule.finrank_le ((V ⊓ K) ⊔ W)
  have e2 := Submodule.finrank_le (V ⊔ K)
  rw [finrank_euclideanSpace] at e1 e2
  omega

open OMA.S_mo_269642

theorem dc_decomp {m n : ℕ} (X : Block m n) :
    X - doubleCenter X =
      (Matrix.of fun (i : Fin m) (a : Fin 2) =>
          if a = 0 then (∑ l, X i l) / (n : ℝ) else 1) *
        (Matrix.of fun (a : Fin 2) (j : Fin n) =>
          if a = 0 then 1 else (∑ k, X k j) / (m : ℝ) - (∑ k, ∑ l, X k l) / ((m : ℝ) * (n : ℝ))) := by
  ext i j
  simp [doubleCenter, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem blk_rank {m n : ℕ} (P : Matrix (Fin m) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin n) ℝ) :
    (Matrix.fromBlocks 0 (P * Q) (P * Q).transpose 0 :
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ).rank ≤ 4 := by
  have h : (Matrix.fromBlocks 0 (P * Q) (P * Q).transpose 0 :
      Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) =
      (Matrix.fromBlocks P 0 0 Q.transpose : Matrix (Fin m ⊕ Fin n) (Fin 2 ⊕ Fin 2) ℝ) *
        Matrix.fromBlocks 0 Q P.transpose 0 := by
    rw [Matrix.fromBlocks_multiply, Matrix.transpose_mul]
    simp
  rw [h]
  refine le_trans (rank_mul_le_left _ _) ?_
  refine le_trans (rank_le_card_width _) ?_
  simp

theorem adj_sub {m n : ℕ} (C : Block m m) (D : Block n n) (X Y : Block m n) :
    adjacency C D X - adjacency C D Y = Matrix.fromBlocks 0 (X - Y) (X - Y).transpose 0 := by
  ext (i | i) (j | j) <;> simp [adjacency]

theorem adj_herm {m n : ℕ} (C : Block m m) (D : Block n n) (X : Block m n)
    (hC : C.transpose = C) (hD : D.transpose = D) : (adjacency C D X).IsHermitian := by
  unfold Matrix.IsHermitian adjacency
  rw [Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, hC, hD]

theorem cdf_eq {m n : ℕ} (C : Block m m) (D : Block n n) (X : Block m n)
    (h : (adjacency C D X).IsHermitian) (t : ℝ) :
    spectralCDF C D X t =
      ((Finset.univ.filter fun i => h.eigenvalues i ≤ t).card : ℝ) / ((m : ℝ) + n) := by
  unfold spectralCDF
  rw [h.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map]
  congr 2

theorem part2 : ∀ (m n : ℕ) (X : Block m n), 2 ≤ m → 2 ≤ n →
      (X - doubleCenter X).rank ≤ 2 ∧
      ∀ (C : Block m m) (D : Block n n), C.transpose = C → D.transpose = D →
        ∀ t : ℝ, |spectralCDF C D X t - spectralCDF C D (doubleCenter X) t| ≤
          4 / ((m : ℝ) + n) := by
  intro m n X hm hn
  refine ⟨?_, ?_⟩
  · rw [dc_decomp X]
    refine le_trans (rank_mul_le_left _ _) ?_
    refine le_trans (rank_le_card_width _) ?_
    simp
  · intro C D hC hD t
    have h1 := adj_herm C D X hC hD
    have h2 := adj_herm C D (doubleCenter X) hC hD
    rw [cdf_eq C D X h1, cdf_eq C D (doubleCenter X) h2]
    have r1 : (adjacency C D X - adjacency C D (doubleCenter X)).rank ≤ 4 := by
      rw [adj_sub, dc_decomp X]
      exact blk_rank _ _
    have r2 : (adjacency C D (doubleCenter X) - adjacency C D X).rank ≤ 4 := by
      rw [adj_sub, show doubleCenter X - X = -(X - doubleCenter X) by abel, dc_decomp X,
        ← Matrix.neg_mul]
      exact blk_rank _ _
    have c1 := count_le _ _ h1 h2 t
    have c2 := count_le _ _ h2 h1 t
    have hpos : (0 : ℝ) < (m : ℝ) + n := by positivity
    rw [← sub_div, abs_div, abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [abs_sub_le_iff]
    constructor
    · have : ((Finset.univ.filter fun i => h1.eigenvalues i ≤ t).card : ℝ) ≤
          ((Finset.univ.filter fun i => h2.eigenvalues i ≤ t).card : ℝ) + 4 := by
        exact_mod_cast (by omega)
      linarith
    · have : ((Finset.univ.filter fun i => h2.eigenvalues i ≤ t).card : ℝ) ≤
          ((Finset.univ.filter fun i => h1.eigenvalues i ≤ t).card : ℝ) + 4 := by
        exact_mod_cast (by omega)
      linarith


end P2

section P1

open OMA.S_mo_269642



theorem helper {n : ℕ} (f : Fin n → ℝ) (hf : ∑ l, f l = 0) (j : Fin n) (a b : ℝ) :
    ∑ l, f l * (if j = l then a else b) = (a - b) * f j := by
  have h : ∀ l, f l * (if j = l then a else b) =
      b * f l + (a - b) * (if j = l then f l else 0) := by
    intro l; split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, Finset.sum_ite_eq]
  simp

theorem inner_row {m n : ℕ} (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0)
    (V R C D : ℝ) (i k : Fin m) (j : Fin n) :
    ∑ l, s k l * (if i = k then (if j = l then V else R) else (if j = l then C else D)) =
      s k j * (if i = k then V - R else C - D) := by
  by_cases h : i = k
  · simp only [h, if_true]
    rw [helper (fun l => s k l) (hrow k)]; ring
  · simp only [h, if_false]
    rw [helper (fun l => s k l) (hrow k)]; ring

theorem isum_lemma {m n : ℕ} (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0)
    (hcol : ∀ j, ∑ i, s i j = 0) (V R C D : ℝ) (i : Fin m) (j : Fin n) :
    ∑ k, ∑ l, s k l * (if i = k then (if j = l then V else R) else (if j = l then C else D)) =
      (V - R - C + D) * s i j := by
  simp_rw [inner_row s hrow V R C D i _ j]
  rw [helper (fun k => s k j) (hcol j)]
  ring

theorem total_sum {m n : ℕ} (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0)
    (hcol : ∀ j, ∑ i, s i j = 0) (V R C D : ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, s i j * s k l *
        (if i = k then (if j = l then V else R) else (if j = l then C else D)) =
      (V - R - C + D) * ∑ i, ∑ j, s i j ^ 2 := by
  have : ∀ i j, ∑ k, ∑ l, s i j * s k l *
        (if i = k then (if j = l then V else R) else (if j = l then C else D)) =
      s i j * ((V - R - C + D) * s i j) := by
    intro i j
    rw [← isum_lemma s hrow hcol V R C D i j, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    ring
  simp_rw [this, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

def Yf {m n : ℕ} (s X : Block m n) : ℝ := ∑ i, ∑ j, s i j * X i j

theorem dc_adj {m n : ℕ} (t X : Block m n) : Yf t (doubleCenter X) = Yf (doubleCenter t) X := by
  unfold Yf doubleCenter
  simp only [mul_sub, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_div_assoc', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_div]
  have e1 : ∑ i, ∑ j, ∑ l, t i j * X i l = ∑ i, ∑ j, ∑ l, t i l * X i j := by
    apply Finset.sum_congr rfl; intro i _
    exact Finset.sum_comm
  have e2 : ∑ i, ∑ j, ∑ k, t i j * X k j = ∑ i, ∑ j, ∑ k, t k j * X i j := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    exact Finset.sum_comm
  have e3 : ∑ i, ∑ j, ∑ k, ∑ l, t i j * X k l = ∑ i, ∑ j, ∑ k, ∑ l, t k l * X i j := by
    have l1 : ∑ i, ∑ j, ∑ k, ∑ l, t i j * X k l = (∑ i, ∑ j, t i j) * (∑ k, ∑ l, X k l) := by
      rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have l2 : ∑ i, ∑ j, ∑ k, ∑ l, t k l * X i j = (∑ i, ∑ j, X i j) * (∑ k, ∑ l, t k l) := by
      have : ∀ i j k l, t k l * X i j = X i j * t k l := fun _ _ _ _ => mul_comm _ _
      simp_rw [this]
      rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [l1, l2, mul_comm]
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [e1, e2, e3]

instance blockMeas (m n : ℕ) : MeasurableSpace (Block m n) := matrixMeasurable m n

theorem meas_coord {m n : ℕ} (i : Fin m) (j : Fin n) :
    Measurable fun X : Block m n => X i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem meas_vec {m n : ℕ} :
    Measurable (vectorize : Block m n → EuclideanSpace ℝ (Fin m × Fin n)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun ij => meas_coord ij.1 ij.2)

def unvec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin n)) : Block m n := fun i j => x (i, j)

theorem meas_unvec {m n : ℕ} : Measurable (unvec : EuclideanSpace ℝ (Fin m × Fin n) → Block m n) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 _)

theorem meas_Yf {m n : ℕ} (s : Block m n) : Measurable (Yf s) := by
  unfold Yf
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (meas_coord i j).const_mul _

theorem meas_dc {m n : ℕ} : Measurable (doubleCenter : Block m n → Block m n) := by
  apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
  unfold doubleCenter
  refine (((meas_coord i j).sub ?_).sub ?_).add ?_
  · exact (Finset.measurable_sum _ fun l _ => meas_coord i l).div_const _
  · exact (Finset.measurable_sum _ fun k _ => meas_coord k j).div_const _
  · exact (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
      meas_coord k l).div_const _

theorem inner_vec {m n : ℕ} (Y : Block m n) (t : EuclideanSpace ℝ (Fin m × Fin n)) :
    inner ℝ (vectorize Y) t = Yf (unvec t) Y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold Yf unvec vectorize
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp [mul_comm]

theorem cf_ind {m n : ℕ} (v : ℝ) (hv : 0 ≤ v) (s : Block m n) :
    ∫ X, Complex.exp ((Yf s X : ℂ) * Complex.I) ∂(independentLaw m n v) =
      Complex.exp (-((v * ∑ i, ∑ j, s i j ^ 2 / 2 : ℝ) : ℂ)) := by
  have h : ∀ X : Block m n, Complex.exp ((Yf s X : ℂ) * Complex.I) =
      ∏ i, ∏ j, Complex.exp (((s i j * X i j : ℝ) : ℂ) * Complex.I) := by
    intro X
    unfold Yf
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    apply Finset.prod_congr rfl; intro i _
    rw [Finset.sum_mul, Complex.exp_sum]
  simp_rw [h]
  unfold independentLaw
  have h1 := integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun (i : Fin m) (row : Fin n → ℝ) =>
      ∏ j, Complex.exp (((s i j * row j : ℝ) : ℂ) * Complex.I))
    (μ := fun _ : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal)
  refine h1.trans ?_
  have h2 : ∀ i : Fin m, ∫ row, (∏ j, Complex.exp (((s i j * row j : ℝ) : ℂ) * Complex.I))
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal) =
      ∏ j, Complex.exp (-((v * s i j ^ 2 / 2 : ℝ) : ℂ)) := by
    intro i
    have h3 := integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (fun (j : Fin n) (x : ℝ) => Complex.exp (((s i j * x : ℝ) : ℂ) * Complex.I))
      (μ := fun _ : Fin n => gaussianReal 0 v.toNNReal)
    refine h3.trans ?_
    apply Finset.prod_congr rfl; intro j _
    have h4 := charFun_gaussianReal (μ := 0) (v := v.toNNReal) (s i j)
    rw [charFun_apply_real] at h4
    simp only [Complex.ofReal_mul] at h4 ⊢
    rw [h4]
    congr 1
    simp [Real.coe_toNNReal _ hv]
  simp_rw [h2]
  rw [← Finset.prod_congr rfl (fun i _ => Complex.exp_sum _ _), ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem var_formula {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hL2 : ∀ i j, MemLp (fun X : Block m n => X i j) 2 μ) (V R C D : ℝ)
    (hcov : ∀ (i k : Fin m) (j l : Fin n),
      covariance (fun X : Block m n => X i j) (fun X => X k l) μ =
        if i = k then (if j = l then V else R) else (if j = l then C else D))
    (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0) (hcol : ∀ j, ∑ i, s i j = 0) :
    Var[Yf s; μ] = (V - R - C + D) * ∑ i, ∑ j, s i j ^ 2 := by
  rw [← covariance_self (meas_Yf s).aemeasurable]
  let F : Fin m × Fin n → Block m n → ℝ := fun p X => s p.1 p.2 * X p.1 p.2
  have hF : ∀ p, MemLp (F p) 2 μ := fun p => (hL2 p.1 p.2).const_mul (s p.1 p.2)
  have hsum := covariance_fun_sum_fun_sum (μ := μ) hF hF
  have hY : Yf s = fun X => ∑ p, F p X := by
    funext X; unfold Yf; rw [Fintype.sum_prod_type]
  have hc : ∀ p q : Fin m × Fin n, covariance (F p) (F q) μ =
      s p.1 p.2 * s q.1 q.2 * covariance (fun X : Block m n => X p.1 p.2)
        (fun X : Block m n => X q.1 q.2) μ := by
    intro p q
    simp only [F]
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hY, hsum]
  simp_rw [hc, hcov]
  rw [← total_sum s hrow hcol V R C D, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [Fintype.sum_prod_type]

theorem memL2 {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hG : IsGaussian (μ.map vectorize)) (i : Fin m) (j : Fin n) :
    MemLp (fun X : Block m n => X i j) 2 μ := by
  have := hG
  have h := IsGaussian.memLp_dual (μ.map vectorize) (EuclideanSpace.proj (𝕜 := ℝ) (i, j)) 2
    (by simp)
  rw [memLp_map_measure_iff (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous.aestronglyMeasurable
    meas_vec.aemeasurable] at h
  exact h

theorem cf_mu {m n : ℕ} (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hG : IsGaussian (μ.map vectorize)) (mean V R C D : ℝ)
    (hmean : ∀ i j, (∫ X, X i j ∂μ) = mean)
    (hcov : ∀ (i k : Fin m) (j l : Fin n),
      covariance (fun X : Block m n => X i j) (fun X => X k l) μ =
        if i = k then (if j = l then V else R) else (if j = l then C else D))
    (s : Block m n) (hrow : ∀ i, ∑ j, s i j = 0) (hcol : ∀ j, ∑ i, s i j = 0) :
    ∫ X, Complex.exp ((Yf s X : ℂ) * Complex.I) ∂μ =
      Complex.exp (-(((V - R - C + D) * ∑ i, ∑ j, s i j ^ 2 / 2 : ℝ) : ℂ)) := by
  have := hG
  have hL2 := memL2 μ hG
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin m × Fin n) => inner ℝ (vectorize s) x :=
    continuous_const.inner continuous_id
  have h1 : ∫ X, Complex.exp ((Yf s X : ℂ) * Complex.I) ∂μ =
      charFun (μ.map vectorize) (vectorize s) := by
    rw [charFun_apply, integral_map meas_vec.aemeasurable]
    · congr 1; funext X; rw [inner_vec]; rfl
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin m × Fin n) =>
        Complex.exp ((inner ℝ x (vectorize s) : ℝ) * Complex.I)).aestronglyMeasurable
  rw [h1, IsGaussian.charFun_eq]
  have hcomp : (fun x => inner ℝ (vectorize s) x) ∘ vectorize = Yf s := by
    funext X
    simp only [Function.comp_apply]
    rw [real_inner_comm, inner_vec]; rfl
  have hm : (μ.map vectorize)[fun x => inner ℝ (vectorize s) x] = 0 := by
    rw [integral_map meas_vec.aemeasurable hcont.aestronglyMeasurable]
    have : (fun X => inner ℝ (vectorize s) (vectorize X)) = Yf s := hcomp
    rw [this]
    unfold Yf
    have hint : ∀ i j, Integrable (fun X : Block m n => s i j * X i j) μ :=
      fun i j => ((hL2 i j).integrable one_le_two).const_mul _
    rw [integral_finset_sum]
    · have : ∀ i, ∫ X, ∑ j, s i j * X i j ∂μ = (∑ j, s i j) * mean := by
        intro i
        rw [integral_finset_sum, Finset.sum_mul]
        · apply Finset.sum_congr rfl; intro j _
          rw [integral_const_mul, hmean]
        · intro j _; exact hint i j
      simp_rw [this, hrow]
      simp
    · intro i _; exact integrable_finset_sum _ fun j _ => hint i j
  have hv : Var[fun x => inner ℝ (vectorize s) x; μ.map vectorize] =
      (V - R - C + D) * ∑ i, ∑ j, s i j ^ 2 := by
    rw [variance_map hcont.aemeasurable meas_vec.aemeasurable, hcomp,
      var_formula μ hL2 V R C D hcov s hrow hcol]
  rw [integral_complex_ofReal, hm, hv]
  have hsum : ∑ i, ∑ j, s i j ^ 2 / 2 = (∑ i, ∑ j, s i j ^ 2) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div]
  rw [hsum]
  congr 1
  push_cast
  ring

theorem dc_row {m n : ℕ} (hn : n ≠ 0) (t : Block m n) (i : Fin m) :
    ∑ j, doubleCenter t i j = 0 := by
  unfold doubleCenter
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun j k => t k j)]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  by_cases hm : m = 0
  · subst hm; exact i.elim0
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  field_simp
  ring

theorem dc_col {m n : ℕ} (hm : m ≠ 0) (t : Block m n) (j : Fin n) :
    ∑ i, doubleCenter t i j = 0 := by
  unfold doubleCenter
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  by_cases hn : n = 0
  · subst hn; exact j.elim0
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp
  ring

theorem part1_core (m n : ℕ) (μ : Measure (Block m n)) [IsProbabilityMeasure μ]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hG : IsGaussian (μ.map vectorize))
    (mean variance sameRow sameColumn disjoint : ℝ)
    (hmean : ∀ i j, (∫ X, X i j ∂μ) = mean)
    (hcov : ∀ (i k : Fin m) (j l : Fin n),
      covariance (fun X : Block m n => X i j) (fun X => X k l) μ =
        if i = k then (if j = l then variance else sameRow)
        else (if j = l then sameColumn else disjoint)) :
    0 ≤ variance - sameRow - sameColumn + disjoint ∧
      μ.map doubleCenter =
        (independentLaw m n (variance - sameRow - sameColumn + disjoint)).map doubleCenter := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  set τ := variance - sameRow - sameColumn + disjoint with hτdef
  have hL2 := memL2 μ hG
  -- nonnegativity
  have hτ : 0 ≤ τ := by
    let i0 : Fin m := ⟨0, by omega⟩
    let j0 : Fin n := ⟨0, by omega⟩
    let e : Block m n := fun i j => if i = i0 then (if j = j0 then 1 else 0) else 0
    let s0 := doubleCenter e
    have hv := var_formula μ hL2 variance sameRow sameColumn disjoint hcov s0
      (dc_row hn0 e) (dc_col hm0 e)
    have hnn := variance_nonneg (Yf s0) μ
    have hs00 : s0 i0 j0 = ((m : ℝ) - 1) * ((n : ℝ) - 1) / ((m : ℝ) * n) := by
      simp only [s0, doubleCenter, e]
      simp
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      field_simp
      ring
    have hpos : 0 < s0 i0 j0 := by
      rw [hs00]
      have h1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have h2 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      apply div_pos
      · exact mul_pos (by linarith) (by linarith)
      · positivity
    have hP : 0 < ∑ i, ∑ j, s0 i j ^ 2 := by
      have a1 : s0 i0 j0 ^ 2 ≤ ∑ j, s0 i0 j ^ 2 :=
        Finset.single_le_sum (f := fun j => s0 i0 j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ j0)
      have a2 : ∑ j, s0 i0 j ^ 2 ≤ ∑ i, ∑ j, s0 i j ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, s0 i j ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i0)
      have a3 : 0 < s0 i0 j0 ^ 2 := by positivity
      linarith
    by_contra hneg
    push Not at hneg
    have : τ * ∑ i, ∑ j, s0 i j ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hP
    rw [hv] at hnn
    linarith
  refine ⟨hτ, ?_⟩
  have hProb : IsProbabilityMeasure (independentLaw m n τ) := by
    unfold independentLaw
    exact Measure.pi.instIsProbabilityMeasure _
  have hf : Measurable (vectorize ∘ doubleCenter : Block m n → EuclideanSpace ℝ (Fin m × Fin n)) :=
    meas_vec.comp meas_dc
  have hext : μ.map (vectorize ∘ doubleCenter) =
      (independentLaw m n τ).map (vectorize ∘ doubleCenter) := by
    apply Measure.ext_of_charFun
    funext t
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin m × Fin n) =>
        Complex.exp ((inner ℝ x t : ℝ) * Complex.I) := by fun_prop
    rw [charFun_apply, charFun_apply, integral_map hf.aemeasurable hc.aestronglyMeasurable,
      integral_map hf.aemeasurable hc.aestronglyMeasurable]
    have hin : ∀ X : Block m n, inner ℝ ((vectorize ∘ doubleCenter) X) t =
        Yf (doubleCenter (unvec t)) X := by
      intro X
      simp only [Function.comp_apply]
      rw [inner_vec, dc_adj]
    simp_rw [hin]
    rw [cf_mu μ hG mean variance sameRow sameColumn disjoint hmean hcov _ (dc_row hn0 _)
      (dc_col hm0 _), cf_ind τ hτ]
  have e1 : ∀ ν : Measure (Block m n), ν.map doubleCenter =
      (ν.map (vectorize ∘ doubleCenter)).map unvec := by
    intro ν
    rw [Measure.map_map meas_unvec hf]
    rfl
  rw [e1 μ, e1 (independentLaw m n τ), hext]


end P1

end OMA.X_mo_269642

theorem OMA.solution : type_of% @OMA.S_mo_269642.main := by
  refine ⟨?_, OMA.X_mo_269642.part2⟩
  intro m n μ _ hm hn hG mean variance sameRow sameColumn disjoint hmean hcov
  exact OMA.X_mo_269642.part1_core m n μ hm hn hG mean variance sameRow sameColumn disjoint
    hmean hcov
