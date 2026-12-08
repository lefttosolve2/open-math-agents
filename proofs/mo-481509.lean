import OMAStatements.S_mo_481509

open Matrix MatrixOrder

lemma psd_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    (A + (∑ i, ∑ j, |A i j|) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    have h1 := congrFun (congrFun hA i) j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] at h1 ⊢
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h, h1]
  · intro x
    have key : star x ⬝ᵥ ((A + (∑ i, ∑ j, |A i j|) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x)
        = ∑ i, ∑ j, x i * A i j * x j + (∑ i, ∑ j, |A i j|) * ∑ i, x i ^ 2 := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul]
      congr 1
      · simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · simp [dotProduct, pow_two]
    rw [key]
    set S := ∑ i, x i ^ 2 with hS
    have hxi : ∀ i, x i ^ 2 ≤ S := fun i =>
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hxx : ∀ i j, |x i * x j| ≤ S := by
      intro i j
      rw [abs_mul]
      nlinarith [hxi i, hxi j, abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j),
        sq_nonneg (|x i| - |x j|)]
    have hterm : ∀ i j, -(|A i j| * S) ≤ x i * A i j * x j := by
      intro i j
      have h1 : |x i * A i j * x j| ≤ |A i j| * S := by
        have : x i * A i j * x j = A i j * (x i * x j) := by ring
        rw [this, abs_mul]
        exact mul_le_mul_of_nonneg_left (hxx i j) (abs_nonneg _)
      linarith [neg_abs_le (x i * A i j * x j)]
    have hsum : -((∑ i, ∑ j, |A i j|) * S) ≤ ∑ i, ∑ j, x i * A i j * x j := by
      have : -((∑ i, ∑ j, |A i j|) * S) = ∑ i, ∑ j, -(|A i j| * S) := by
        simp [Finset.sum_mul, Finset.sum_neg_distrib]
      rw [this]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    linarith

lemma gram_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    ∃ μ : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, i ≠ j → inner ℝ (μ i) (μ j) = A i j := by
  have hG := psd_shift A hA
  set G := A + (∑ i, ∑ j, |A i j|) • (1 : Matrix (Fin n) (Fin n) ℝ) with hGdef
  have hG0 : 0 ≤ G := hG.nonneg
  set B := CFC.sqrt G with hB
  have hBB : B * B = G := CFC.sqrt_mul_sqrt_self G hG0
  have hBs : star B = B := (CFC.sqrt_nonneg G).isSelfAdjoint.star_eq
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i), fun i j hij => ?_⟩
  have h1 : G i j = ∑ k, B i k * B k j := by
    rw [← hBB]; rfl
  have h2 : G i j = A i j := by
    rw [hGdef]; simp [hij]
  have hBsym : ∀ i k, B k i = B i k := by
    intro i k
    have := congrFun (congrFun hBs i) k
    simpa [Matrix.star_apply] using this
  rw [← h2, h1]
  simp [PiLp.inner_apply, hBsym, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_481509.main := by
  intro n W hW
  obtain ⟨μ, hμ⟩ := gram_exists (Matrix.of fun i j => if i = j then 0 else W i j * ((i : ℝ) - (j : ℝ)) ^ 2) (by
    ext i j
    have := congrFun (congrFun hW i) j
    simp only [Matrix.transpose_apply, Matrix.of_apply] at this ⊢
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h), this]
      ring)
  refine ⟨μ, fun i => WithLp.toLp 2 (fun _ => (i : ℝ)), ?_, ?_⟩
  · intro i j hij
    have := congrFun (congrArg WithLp.ofLp hij) 0
    simpa [Fin.val_inj] using this
  · intro i j hij
    have h := hμ i j hij
    simp only [Matrix.of_apply, hij, if_false] at h
    have hne : ((i : ℝ) - (j : ℝ)) ^ 2 ≠ 0 := by
      have : (i : ℝ) ≠ (j : ℝ) := by exact_mod_cast (fun h => hij (Fin.ext h))
      exact pow_ne_zero 2 (sub_ne_zero.mpr this)
    have hnorm : ‖(WithLp.toLp 2 (fun _ : Fin 1 => (i : ℝ)) : EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 (fun _ : Fin 1 => (j : ℝ))‖ ^ 2 = ((i : ℝ) - (j : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rw [hnorm, h, mul_div_cancel_right₀ _ hne]
