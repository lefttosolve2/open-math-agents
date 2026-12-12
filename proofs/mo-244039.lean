import OMAStatements.S_mo_244039
import Mathlib

open Matrix OMA.S_mo_244039

theorem OMA.of_leftOp {K : Type} [CommRing K] {m n : ℕ} (A : Fin m → Fin m → K) (X : Fin m → Fin n → K) :
    Matrix.of (leftOp A X) = Matrix.of A * Matrix.of X := by
  ext i j; simp [leftOp, Matrix.mul_apply]

theorem OMA.of_rightOp {K : Type} [CommRing K] {m n : ℕ} (B : Fin n → Fin n → K) (X : Fin m → Fin n → K) :
    Matrix.of (rightOp B X) = Matrix.of X * (Matrix.of B)ᵀ := by
  ext i j; simp [rightOp, Matrix.mul_apply, mul_comm]

theorem OMA.of_prodDirac {K : Type} [CommRing K] {m n : ℕ} (A G : Fin m → Fin m → K)
    (B : Fin n → Fin n → K) (X : Fin m → Fin n → K) :
    Matrix.of (prodDirac A G B X) = Matrix.of A * Matrix.of X + Matrix.of G * (Matrix.of X * (Matrix.of B)ᵀ) := by
  rw [← OMA.of_rightOp, ← OMA.of_leftOp, ← OMA.of_leftOp]
  rfl

theorem OMA.innerProd_eq {K : Type} [CommRing K] {m n : ℕ} (X Y : Fin m → Fin n → K) :
    innerProd X Y = Matrix.trace ((Matrix.of X)ᵀ * Matrix.of Y) := by
  unfold innerProd Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_comm

theorem OMA.innerProd_nonneg {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (X : Fin m → Fin n → K) : 0 ≤ innerProd X X :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))

theorem OMA.innerProd_zero {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (X : Fin m → Fin n → K) (h : innerProd X X = 0) : X = 0 := by
  unfold innerProd at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))] at h
  funext i j
  have := h i (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)] at this
  exact mul_self_eq_zero.mp (this j (Finset.mem_univ _))

theorem OMA.core {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
    (A G : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (hAsym : Aᵀ = A) (hBsym : Bᵀ = B) (hGsym : Gᵀ = G) (hGG : G * G = 1)
    (hanti : A * G + G * A = 0) (X : Matrix (Fin m) (Fin n) K) :
    A*(A*X + G*(X*Bᵀ)) + G*((A*X+G*(X*Bᵀ))*Bᵀ) = A*(A*X) + X*Bᵀ*Bᵀ ∧
    Matrix.trace ((A*X + G*(X*Bᵀ))ᵀ * (A*X + G*(X*Bᵀ))) =
      Matrix.trace ((A*X)ᵀ * (A*X)) + Matrix.trace ((X*Bᵀ)ᵀ * (X*Bᵀ)) := by
  have hGA : G * A = -(A * G) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hanti
  have hGA' : ∀ {p : ℕ} (M : Matrix (Fin m) (Fin p) K), G * (A * M) = -(A * (G * M)) := by
    intro p M; rw [← Matrix.mul_assoc, hGA, Matrix.neg_mul, Matrix.mul_assoc]
  constructor
  · simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hGA, hGG, Matrix.one_mul, Matrix.neg_mul]
    abel
  · have hcross : Matrix.trace ((A*X)ᵀ * (G*(X*Bᵀ))) = 0 := by
      have h1 : Matrix.trace ((A*X)ᵀ * (G*(X*Bᵀ))) = Matrix.trace (B * (Xᵀ * (A * G) * X)) := by
        rw [Matrix.trace_mul_comm B]
        simp only [Matrix.transpose_mul, hAsym, hBsym, Matrix.mul_assoc]
      have h2 : Matrix.trace (B * (Xᵀ * (A * G) * X)) = - Matrix.trace ((A*X)ᵀ * (G*(X*Bᵀ))) := by
        rw [← Matrix.trace_transpose]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAsym, hBsym, hGsym, Matrix.mul_assoc, hGA', Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
      linarith
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have h3 : Matrix.trace ((G*(X*Bᵀ))ᵀ * (A*X)) = Matrix.trace ((A*X)ᵀ * (G*(X*Bᵀ))) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h4 : (G*(X*Bᵀ))ᵀ * (G*(X*Bᵀ)) = (X*Bᵀ)ᵀ * (X*Bᵀ) := by
      rw [Matrix.transpose_mul G, hGsym, Matrix.mul_assoc, ← Matrix.mul_assoc G G, hGG, Matrix.one_mul]
    rw [h3, h4, hcross]
    abel

theorem OMA.part1 {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
      (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
      (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
      (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
      (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
      (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
      (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0) :
      (∀ X : Fin m → Fin n → K,
        prodDirac D₁ γ₁ D₂ (prodDirac D₁ γ₁ D₂ X) =
          fun i j => leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j) ∧
      (∀ X : Fin m → Fin n → K,
        innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
          innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X)) ∧
      (∀ X : Fin m → Fin n → K,
        prodDirac D₁ γ₁ D₂ X = 0 ↔ leftOp D₁ X = 0 ∧ rightOp D₂ X = 0) := by
  have hAsym : (Matrix.of D₁)ᵀ = Matrix.of D₁ := by
    ext i k; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact hD₁sym k i
  have hBsym : (Matrix.of D₂)ᵀ = Matrix.of D₂ := by
    ext i k; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact hD₂sym k i
  have hGsym : (Matrix.of γ₁)ᵀ = Matrix.of γ₁ := by
    ext i k; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact hγ₁sym k i
  have hGG : Matrix.of γ₁ * Matrix.of γ₁ = 1 := by
    ext i k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]; exact hγ₁inv i k
  have hanti' : Matrix.of D₁ * Matrix.of γ₁ + Matrix.of γ₁ * Matrix.of D₁ = 0 := by
    ext i k; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]; exact hanti i k
  have hc := fun X : Fin m → Fin n → K => OMA.core _ _ _ hAsym hBsym hGsym hGG hanti' (Matrix.of X)
  have hnorm : ∀ X : Fin m → Fin n → K,
        innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
          innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X) := by
    intro X
    rw [OMA.innerProd_eq, OMA.innerProd_eq, OMA.innerProd_eq, OMA.of_prodDirac, OMA.of_leftOp, OMA.of_rightOp]
    exact (hc X).2
  refine ⟨?_, hnorm, ?_⟩
  · intro X
    apply Matrix.of.injective
    have hR : Matrix.of (fun i j => leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j) =
        Matrix.of D₁ * (Matrix.of D₁ * Matrix.of X) + Matrix.of X * (Matrix.of D₂)ᵀ * (Matrix.of D₂)ᵀ := by
      rw [← OMA.of_leftOp, ← OMA.of_leftOp, ← OMA.of_rightOp, ← OMA.of_rightOp]
      rfl
    rw [hR, OMA.of_prodDirac, OMA.of_prodDirac]
    exact (hc X).1
  · intro X
    constructor
    · intro h
      have h0 := hnorm X
      rw [h] at h0
      have hz : innerProd (0 : Fin m → Fin n → K) 0 = 0 := by simp [innerProd]
      rw [hz] at h0
      have := (add_eq_zero_iff_of_nonneg (OMA.innerProd_nonneg _) (OMA.innerProd_nonneg _)).mp h0.symm
      exact ⟨OMA.innerProd_zero _ this.1, OMA.innerProd_zero _ this.2⟩
    · rintro ⟨h1, h2⟩
      have h1' : Matrix.of D₁ * Matrix.of X = 0 := by rw [← OMA.of_leftOp, h1]; rfl
      have h2' : Matrix.of X * (Matrix.of D₂)ᵀ = 0 := by rw [← OMA.of_rightOp, h2]; rfl
      apply Matrix.of.injective
      rw [OMA.of_prodDirac, h1', h2']
      simp

theorem OMA.tbm_eq {K : Type} [CommRing K] {m n r₁ r₂ : ℕ}
    (u : Fin r₁ → Fin m → K) (v : Fin r₂ → Fin n → K) (C : Fin r₁ → Fin r₂ → K) :
    Matrix.of (tensorBasisMap u v C) = (Matrix.of u)ᵀ * Matrix.of C * Matrix.of v := by
  ext i j
  simp only [tensorBasisMap, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem OMA.kerIso {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n r₁ r₂ : ℕ}
      (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
      (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
      (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
      (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
      (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
      (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0)
      (u : Fin r₁ → Fin m → K) (v : Fin r₂ → Fin n → K)
      (hu_ker : ∀ a, applyMat D₁ (u a) = 0)
      (hu_indep : ∀ c : Fin r₁ → K, (∀ i, (∑ a : Fin r₁, c a * u a i) = 0) → c = 0)
      (hu_span : ∀ w : Fin m → K, applyMat D₁ w = 0 →
        ∃ c : Fin r₁ → K, ∀ i, w i = ∑ a : Fin r₁, c a * u a i)
      (hv_ker : ∀ b, applyMat D₂ (v b) = 0)
      (hv_indep : ∀ d : Fin r₂ → K, (∀ j, (∑ b : Fin r₂, d b * v b j) = 0) → d = 0)
      (hv_span : ∀ z : Fin n → K, applyMat D₂ z = 0 →
        ∃ d : Fin r₂ → K, ∀ j, z j = ∑ b : Fin r₂, d b * v b j) :
      (∀ C : Fin r₁ → Fin r₂ → K, prodDirac D₁ γ₁ D₂ (tensorBasisMap u v C) = 0) ∧
      (∀ C₁ C₂ : Fin r₁ → Fin r₂ → K,
        tensorBasisMap u v C₁ = tensorBasisMap u v C₂ → C₁ = C₂) ∧
      (∀ X : Fin m → Fin n → K, prodDirac D₁ γ₁ D₂ X = 0 →
        ∃ C : Fin r₁ → Fin r₂ → K, tensorBasisMap u v C = X) := by
  have hAU : Matrix.of D₁ * (Matrix.of u)ᵀ = 0 := by
    ext i a
    have := congrFun (hu_ker a) i
    simp only [applyMat] at this
    simpa [Matrix.mul_apply] using this
  have hVB : Matrix.of v * (Matrix.of D₂)ᵀ = 0 := by
    ext b j
    have := congrFun (hv_ker b) j
    simp only [applyMat] at this
    simpa [Matrix.mul_apply, mul_comm] using this
  refine ⟨?_, ?_, ?_⟩
  · intro C
    apply Matrix.of.injective
    rw [OMA.of_prodDirac, OMA.tbm_eq]
    rw [show Matrix.of D₁ * ((Matrix.of u)ᵀ * Matrix.of C * Matrix.of v) =
        Matrix.of D₁ * (Matrix.of u)ᵀ * Matrix.of C * Matrix.of v by simp only [Matrix.mul_assoc],
      show (Matrix.of u)ᵀ * Matrix.of C * Matrix.of v * (Matrix.of D₂)ᵀ =
        (Matrix.of u)ᵀ * Matrix.of C * (Matrix.of v * (Matrix.of D₂)ᵀ) by simp only [Matrix.mul_assoc],
      hAU, hVB]
    simp
  · intro C₁ C₂ h
    funext a b
    have hj : ∀ j, (fun a => ∑ b, (C₁ a b - C₂ a b) * v b j) = 0 := by
      intro j
      apply hu_indep
      intro i
      have := congrFun (congrFun h i) j
      simp only [tensorBasisMap] at this
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    have := hv_indep (fun b => C₁ a b - C₂ a b) (fun j => congrFun (hj j) a)
    exact sub_eq_zero.mp (congrFun this b)
  · intro X hX
    obtain ⟨h1, h2⟩ := ((OMA.part1 D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti).2.2 X).mp hX
    have hcol : ∀ j, ∃ c : Fin r₁ → K, ∀ i, X i j = ∑ a, c a * u a i := by
      intro j
      apply hu_span
      funext i
      have := congrFun (congrFun h1 i) j
      simpa [applyMat, leftOp] using this
    choose c hc using hcol
    have hrow : ∀ a, ∃ d : Fin r₂ → K, ∀ l, c l a = ∑ b, d b * v b l := by
      intro a
      apply hv_span
      have hXB : (Matrix.of u)ᵀ * (Matrix.of (fun a l => c l a) * (Matrix.of D₂)ᵀ) = 0 := by
        have hX : Matrix.of X = (Matrix.of u)ᵀ * Matrix.of (fun a l => c l a) := by
          ext i j; rw [Matrix.of_apply, hc j i, Matrix.mul_apply]
          exact Finset.sum_congr rfl (fun a _ => by simp [mul_comm])
        rw [← Matrix.mul_assoc, ← hX, ← OMA.of_rightOp, h2]; rfl
      have hPB : Matrix.of (fun a l => c l a) * (Matrix.of D₂)ᵀ = 0 := by
        ext a' j
        have := hu_indep (fun a => (Matrix.of (fun a l => c l a) * (Matrix.of D₂)ᵀ) a j) (fun i => by
          have := congrFun (congrFun hXB i) j
          rw [Matrix.mul_apply] at this
          simpa [mul_comm] using this)
        exact congrFun this a'
      funext j
      have := congrFun (congrFun hPB a) j
      simpa [applyMat, Matrix.mul_apply, mul_comm] using this
    choose d hd using hrow
    refine ⟨d, ?_⟩
    funext i j
    rw [hc j i]
    simp only [tensorBasisMap]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hd a j, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun b _ => by ring)

theorem OMA.key4 {K : Type} [CommRing K] {m n : ℕ} (A : Fin m → Fin m → K) (B : Fin n → Fin n → K)
    (u : Fin m → K) (v : Fin n → K) (i : Fin m) (j : Fin n) :
    leftOp A (rightOp B (fun i j => u i * v j)) i j = applyMat A u i * applyMat B v j := by
  simp only [leftOp, rightOp, applyMat]
  rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))

theorem OMA.solution : type_of% @OMA.S_mo_244039.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m n D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
    exact OMA.part1 D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
  · intro K _ _ _ m n r₁ r₂ D₁ γ₁ D₂ γ₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v ε₁ ε₂ hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span hu_grad hv_grad
    obtain ⟨h1, h2, h3⟩ := OMA.kerIso D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span
    refine ⟨h1, h2, h3, ?_⟩
    intro C
    have hGU : Matrix.of γ₁ * (Matrix.of u)ᵀ = (Matrix.of u)ᵀ * Matrix.diagonal ε₁ := by
      ext i a
      have := hu_grad a i
      simp only [applyMat] at this
      rw [Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [this, mul_comm]
    have hVG : Matrix.of v * (Matrix.of γ₂)ᵀ = Matrix.diagonal ε₂ * Matrix.of v := by
      ext b j
      have := hv_grad b j
      simp only [applyMat] at this
      rw [Matrix.diagonal_mul]
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [← this]
      exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    apply Matrix.of.injective
    rw [OMA.of_leftOp, OMA.of_rightOp, OMA.tbm_eq, OMA.tbm_eq]
    calc Matrix.of γ₁ * ((Matrix.of u)ᵀ * Matrix.of C * Matrix.of v * (Matrix.of γ₂)ᵀ)
        = (Matrix.of γ₁ * (Matrix.of u)ᵀ) * Matrix.of C * (Matrix.of v * (Matrix.of γ₂)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.of u)ᵀ * (Matrix.diagonal ε₁ * Matrix.of C * Matrix.diagonal ε₂) * Matrix.of v := by
          rw [hGU, hVG]; simp only [Matrix.mul_assoc]
      _ = _ := by
          congr 2
          ext a b
          simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
          ring
  · intro p₁ q₁ p₂ q₂; ring
  · intro K _ _ _ m n D₁ γ₁ D₂ hγ₁inv u v hu hu_nz hv_nz
    constructor
    · funext i j
      rw [OMA.key4, hu]
      simp
    · intro h
      have hγu : applyMat γ₁ u ≠ 0 := by
        intro h0
        apply hu_nz
        funext k
        have hk : applyMat γ₁ (applyMat γ₁ u) k = u k := by
          simp only [applyMat, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, hγ₁inv]
          simp
        rw [h0] at hk
        simpa [applyMat] using hk.symm
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hγu
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_nz
      have := congrFun (congrFun h i) j
      simp only [prodDirac] at this
      rw [OMA.key4] at this
      have hl : leftOp D₁ (fun i j => u i * v j) i j = applyMat D₁ u i * v j := by
        simp only [leftOp, applyMat, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hl, hu] at this
      exact mul_ne_zero hi hj (by simpa using this)
  · intro K _ _ _ B₁ B₂ m n r₁ r₂ D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span b₁ b₂
    exact OMA.kerIso (D₁ b₁) (γ₁ b₁) (D₂ b₂) (hD₁sym b₁) (hD₂sym b₂) (hγ₁sym b₁) (hγ₁inv b₁)
      (hanti b₁) (u b₁) (v b₂) (hu_ker b₁) (hu_indep b₁) (hu_span b₁) (hv_ker b₂) (hv_indep b₂)
      (hv_span b₂)
