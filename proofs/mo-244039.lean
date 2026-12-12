import OMAStatements.S_mo_244039
import Mathlib
/-- Matrix form P X = D₁X + γ₁XD₂.transpose: P² = D₁² ⊕ D₂² by anticommutation, cross terms cancel in ‖PX‖² by trace cyclicity, so ker P = ker D₁ ∩ ker D₂ = span of u ⊗ v (independence/spanning applied twice). -/
theorem OMA.solution : type_of% @OMA.S_mo_244039.main := by
  open OMA.S_mo_244039 in
  -- part 1 as a reusable lemma
  have P1 : ∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}
      (D₁ γ₁ : Fin m → Fin m → K) (D₂ : Fin n → Fin n → K)
      (hD₁sym : ∀ i k, D₁ i k = D₁ k i)
      (hD₂sym : ∀ j l, D₂ j l = D₂ l j)
      (hγ₁sym : ∀ i k, γ₁ i k = γ₁ k i)
      (hγ₁inv : ∀ i k, (∑ r : Fin m, γ₁ i r * γ₁ r k) = if i = k then 1 else 0)
      (hanti : ∀ i k, (∑ r : Fin m, D₁ i r * γ₁ r k) + (∑ r : Fin m, γ₁ i r * D₁ r k) = 0),
      (∀ X : Fin m → Fin n → K,
        prodDirac D₁ γ₁ D₂ (prodDirac D₁ γ₁ D₂ X) =
          fun i j => leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j) ∧
      (∀ X : Fin m → Fin n → K,
        innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
          innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X)) ∧
      (∀ X : Fin m → Fin n → K,
        prodDirac D₁ γ₁ D₂ X = 0 ↔ leftOp D₁ X = 0 ∧ rightOp D₂ X = 0) := by
    intro K _ _ _ m n D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti
    let A : Matrix (Fin m) (Fin m) K := D₁
    let G : Matrix (Fin m) (Fin m) K := γ₁
    let E : Matrix (Fin n) (Fin n) K := D₂
    have hlo : ∀ (M : Fin m → Fin m → K) (X : Fin m → Fin n → K),
        leftOp M X = (Matrix.of M * Matrix.of X :
          Matrix (Fin m) (Fin n) K) := by
      intro M X; funext i j; simp [leftOp, Matrix.mul_apply, Matrix.of_apply]
    have hro : ∀ (M : Fin n → Fin n → K) (X : Fin m → Fin n → K),
        rightOp M X = (Matrix.of X * (Matrix.of M).transpose :
          Matrix (Fin m) (Fin n) K) := by
      intro M X; funext i j; simp [rightOp, Matrix.mul_apply, Matrix.of_apply, mul_comm]
    have hP : ∀ X : Fin m → Fin n → K, prodDirac D₁ γ₁ D₂ X =
        (A * Matrix.of X + G * (Matrix.of X * E.transpose) :
          Matrix (Fin m) (Fin n) K) := by
      intro X; funext i j; simp only [prodDirac, hlo, hro]; rfl
    have hGG : G * G = 1 := by
      ext i k; rw [Matrix.mul_apply, Matrix.one_apply]; exact hγ₁inv i k
    have hAG : A * G + G * A = 0 := by
      ext i k
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]; exact hanti i k
    have hAt : A.transpose = A := by ext i k; exact hD₁sym k i
    have hGt : G.transpose = G := by ext i k; exact hγ₁sym k i
    have hEt : E.transpose = E := by ext i k; exact hD₂sym k i
    have k1 : ∀ Y : Matrix (Fin m) (Fin n) K, A * (G * Y) + G * (A * Y) = 0 := by
      intro Y; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hAG, Matrix.zero_mul]
    have k2 : ∀ Y : Matrix (Fin m) (Fin n) K, G * (G * Y) = Y := by
      intro Y; rw [← Matrix.mul_assoc, hGG, Matrix.one_mul]
    have hip : ∀ Y Z : Fin m → Fin n → K,
        innerProd Y Z = ((Matrix.of Y).transpose * Matrix.of Z).trace := by
      intro Y Z
      simp only [innerProd, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    have hb : ∀ X : Fin m → Fin n → K,
        innerProd (prodDirac D₁ γ₁ D₂ X) (prodDirac D₁ γ₁ D₂ X) =
          innerProd (leftOp D₁ X) (leftOp D₁ X) + innerProd (rightOp D₂ X) (rightOp D₂ X) := by
      intro X
      let Xm : Matrix (Fin m) (Fin n) K := X
      rw [hip, hip, hip, hP, hlo, hro]
      change ((A * Xm + G * (Xm * E.transpose)).transpose * (A * Xm + G * (Xm * E.transpose))).trace =
        ((A * Xm).transpose * (A * Xm)).trace + ((Xm * E.transpose).transpose * (Xm * E.transpose)).trace
      rw [hEt]
      have c3 : ((G * (Xm * E)).transpose * (G * (Xm * E))).trace = ((Xm * E).transpose * (Xm * E)).trace := by
        rw [Matrix.transpose_mul, hGt, Matrix.mul_assoc, k2]
      have c12 : ((A * Xm).transpose * (G * (Xm * E))).trace + ((G * (Xm * E)).transpose * (A * Xm)).trace = 0 := by
        have e1 : ((A * Xm).transpose * (G * (Xm * E))).trace = (Xm.transpose * (A * (G * (Xm * E)))).trace := by
          rw [Matrix.transpose_mul, hAt]; simp only [Matrix.mul_assoc]
        have e2 : ((G * (Xm * E)).transpose * (A * Xm)).trace = (Xm.transpose * (G * (A * (Xm * E)))).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hGt, hEt]
          simp only [Matrix.mul_assoc]
          rw [Matrix.trace_mul_comm E]
          simp only [Matrix.mul_assoc]
        rw [e1, e2, ← Matrix.trace_add, ← Matrix.mul_add, k1,
          Matrix.mul_zero, Matrix.trace_zero]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_add, c3]
      linear_combination c12
    have hsq : ∀ Y : Fin m → Fin n → K, innerProd Y Y = 0 → Y = 0 := by
      intro Y h
      have hn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, Y i j * Y i j := fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg _
      have := (Finset.sum_eq_zero_iff_of_nonneg hn).1 h
      funext i j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (Y i j)).1
        (this i (Finset.mem_univ _)) j (Finset.mem_univ _)
      exact mul_self_eq_zero.mp this
    have hsq' : ∀ Y : Fin m → Fin n → K, 0 ≤ innerProd Y Y := fun Y =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    refine ⟨fun X => ?_, hb, fun X => ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
    · let Xm : Matrix (Fin m) (Fin n) K := X
      have hM : A * (A * Xm + G * (Xm * E.transpose)) + G * ((A * Xm + G * (Xm * E.transpose)) * E.transpose) =
          A * (A * Xm) + Xm * E.transpose * E.transpose := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc G (Xm * E.transpose),
          k2, Matrix.mul_assoc A Xm, show A * (A * Xm) + A * (G * (Xm * E.transpose)) +
            (G * (A * (Xm * E.transpose)) + Xm * E.transpose * E.transpose) = A * (A * Xm) +
            (A * (G * (Xm * E.transpose)) + G * (A * (Xm * E.transpose))) + Xm * E.transpose * E.transpose by abel, k1, add_zero]
      rw [hP, hP]
      funext i j
      change (A * (A * Xm + G * (Xm * E.transpose)) + G * ((A * Xm + G * (Xm * E.transpose)) *
        E.transpose)) i j = leftOp D₁ (leftOp D₁ X) i j + rightOp D₂ (rightOp D₂ X) i j
      rw [hM, Matrix.add_apply]
      congr 1
      rw [hro, hro]; rfl
    · have h0 := hb X
      rw [h, show innerProd (0 : Fin m → Fin n → K) 0 = 0 by simp [innerProd]] at h0
      have a1 := hsq' (leftOp D₁ X)
      have a2 := hsq' (rightOp D₂ X)
      exact ⟨hsq _ (by linarith), hsq _ (by linarith)⟩
    · funext i j
      have e1 := congrFun (congrFun h1 i) j
      simp only [prodDirac, e1, Pi.zero_apply, zero_add]
      simp [leftOp, h2]
  -- part 2 core: kernel = tensor products
  have P2 : ∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {m n r₁ r₂ : ℕ}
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
        ∃ d : Fin r₂ → K, ∀ j, z j = ∑ b : Fin r₂, d b * v b j),
      (∀ C : Fin r₁ → Fin r₂ → K, prodDirac D₁ γ₁ D₂ (tensorBasisMap u v C) = 0) ∧
      (∀ C₁ C₂ : Fin r₁ → Fin r₂ → K,
        tensorBasisMap u v C₁ = tensorBasisMap u v C₂ → C₁ = C₂) ∧
      (∀ X : Fin m → Fin n → K, prodDirac D₁ γ₁ D₂ X = 0 →
        ∃ C : Fin r₁ → Fin r₂ → K, tensorBasisMap u v C = X) := by
    intro K _ _ _ m n r₁ r₂ D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span
    have p1 := (P1 D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti).2.2
    have uk : ∀ a i, ∑ k, D₁ i k * u a k = 0 := fun a i => congrFun (hu_ker a) i
    have vk : ∀ b j, ∑ l, D₂ j l * v b l = 0 := fun b j => congrFun (hv_ker b) j
    refine ⟨fun C => (p1 _).2 ⟨?_, ?_⟩, fun C₁ C₂ h => ?_, fun X hX => ?_⟩
    · funext i j
      simp only [leftOp, tensorBasisMap, Finset.mul_sum, Pi.zero_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have := uk a i
      calc ∑ k, D₁ i k * (C a b * u a k * v b j) = (C a b * v b j) * ∑ k, D₁ i k * u a k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [this, mul_zero]
    · funext i j
      simp only [rightOp, tensorBasisMap, Finset.mul_sum, Pi.zero_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have := vk b j
      calc ∑ l, D₂ j l * (C a b * u a i * v b l) = (C a b * u a i) * ∑ l, D₂ j l * v b l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [this, mul_zero]
    · funext a b
      have hrow : ∀ j, (fun a => ∑ b, (C₁ a b - C₂ a b) * v b j) = 0 := by
        intro j
        apply hu_indep
        intro i
        have := congrFun (congrFun h i) j
        simp only [tensorBasisMap] at this
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        rw [← this]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      have := hv_indep (fun b => C₁ a b - C₂ a b) (fun j => congrFun (hrow j) a)
      exact sub_eq_zero.mp (congrFun this b)
    · obtain ⟨h1, h2⟩ := (p1 X).1 hX
      have hcol : ∀ j, ∃ c : Fin r₁ → K, ∀ i, X i j = ∑ a, c a * u a i := by
        intro j
        apply hu_span
        funext i
        exact congrFun (congrFun h1 i) j
      choose c hc using hcol
      have hrowk : ∀ a, applyMat D₂ (fun j => c j a) = 0 := by
        intro a
        funext j
        have := hu_indep (fun a => ∑ l, D₂ j l * c l a) (by
          intro i
          have := congrFun (congrFun h2 i) j
          simp only [rightOp, hc, Pi.zero_apply] at this
          rw [← this]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring)
        exact congrFun this a
      have hrow : ∀ a, ∃ d : Fin r₂ → K, ∀ j, c j a = ∑ b, d b * v b j :=
        fun a => hv_span _ (hrowk a)
      choose d hd using hrow
      refine ⟨d, ?_⟩
      funext i j
      simp only [tensorBasisMap]
      rw [hc j i]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd a j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun D₁ γ₁ D₂ h1 h2 h3 h4 h5 => P1 D₁ γ₁ D₂ h1 h2 h3 h4 h5, ?_, fun _ _ _ _ => by ring,
    ?_, ?_⟩
  · intro K _ _ _ m n r₁ r₂ D₁ γ₁ D₂ γ₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v ε₁ ε₂ hu_ker
      hu_indep hu_span hv_ker hv_indep hv_span hu_grad hv_grad
    obtain ⟨q1, q2, q3⟩ := P2 D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span
    refine ⟨q1, q2, q3, fun C => ?_⟩
    have ug : ∀ a i, ∑ k, γ₁ i k * u a k = ε₁ a * u a i := hu_grad
    have vg : ∀ b j, ∑ l, γ₂ j l * v b l = ε₂ b * v b j := hv_grad
    funext i j
    simp only [leftOp, rightOp, tensorBasisMap]
    calc ∑ k, γ₁ i k * ∑ l, γ₂ j l * ∑ a, ∑ b, C a b * u a k * v b l
        = ∑ a, ∑ b, C a b * (∑ k, γ₁ i k * u a k) * (∑ l, γ₂ j l * v b l) := by
          have sw : ∀ (f : Fin m → Fin n → Fin r₁ → Fin r₂ → K),
              ∑ k, ∑ l, ∑ a, ∑ b, f k l a b = ∑ a, ∑ b, ∑ k, ∑ l, f k l a b := by
            intro f
            calc ∑ k, ∑ l, ∑ a, ∑ b, f k l a b = ∑ k, ∑ a, ∑ l, ∑ b, f k l a b :=
                  Finset.sum_congr rfl fun k _ => Finset.sum_comm
              _ = ∑ k, ∑ a, ∑ b, ∑ l, f k l a b :=
                  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ a, ∑ k, ∑ b, ∑ l, f k l a b := Finset.sum_comm
              _ = ∑ a, ∑ b, ∑ k, ∑ l, f k l a b :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine (sw (fun k l a b => γ₁ i k * (γ₂ j l * (C a b * u a k * v b l)))).trans ?_
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
          simp only [ug, vg]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
  · intro K _ _ _ m n D₁ γ₁ D₂ hγ₁inv u v hu hu_nz hv_nz
    have uk : ∀ i, ∑ k, D₁ i k * u k = 0 := fun i => congrFun hu i
    have hr : ∀ i j, rightOp D₂ (fun i j => u i * v j) i j = u i * applyMat D₂ v j := by
      intro i j; simp only [rightOp, applyMat, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hl : ∀ (Y : Fin m → Fin n → K), (∀ j, ∀ i, Y i j = u i * applyMat D₂ v j) →
        leftOp D₁ Y = 0 := by
      intro Y hY; funext i j
      simp only [leftOp, hY, Pi.zero_apply]
      calc ∑ k, D₁ i k * (u k * applyMat D₂ v j) = (∑ k, D₁ i k * u k) * applyMat D₂ v j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [uk, zero_mul]
    refine ⟨hl _ (fun j i => hr i j), fun h => ?_⟩
    have hl0 : leftOp D₁ (fun i j => u i * v j) = 0 := by
      funext i j
      simp only [leftOp, Pi.zero_apply]
      calc ∑ k, D₁ i k * (u k * v j) = (∑ k, D₁ i k * u k) * v j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [uk, zero_mul]
    have hz : ∀ i j, u i * applyMat D₂ v j = 0 := by
      intro i j
      have e : ∀ i' j, ∑ k, γ₁ i' k * (u k * applyMat D₂ v j) = 0 := by
        intro i' j
        have := congrFun (congrFun h i') j
        rw [prodDirac, hl0] at this
        simp only [Pi.zero_apply, zero_add, leftOp, hr] at this
        exact this
      calc u i * applyMat D₂ v j
          = ∑ k, (if i = k then 1 else 0) * (u k * applyMat D₂ v j) := by simp
        _ = ∑ k, (∑ r, γ₁ i r * γ₁ r k) * (u k * applyMat D₂ v j) := by simp only [hγ₁inv]
        _ = ∑ r, γ₁ i r * ∑ k, γ₁ r k * (u k * applyMat D₂ v j) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := Finset.sum_eq_zero fun r _ => by rw [e r j, mul_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_nz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_nz
    exact (mul_ne_zero hi hj) (hz i j)
  · intro K _ _ _ B₁ B₂ m n r₁ r₂ D₁ γ₁ D₂ hD₁sym hD₂sym hγ₁sym hγ₁inv hanti u v hu_ker hu_indep
      hu_span hv_ker hv_indep hv_span b₁ b₂
    exact P2 (D₁ b₁) (γ₁ b₁) (D₂ b₂) (hD₁sym b₁) (hD₂sym b₂) (hγ₁sym b₁) (hγ₁inv b₁) (hanti b₁)
      (u b₁) (v b₂) (hu_ker b₁) (hu_indep b₁) (hu_span b₁) (hv_ker b₂) (hv_indep b₂) (hv_span b₂)
