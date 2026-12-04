import OMAStatements.S_arxiv_2303_02037

open Matrix MvPolynomial

namespace OMA.X_arxiv_2303_02037

variable {k : Type} [CommRing k] {n : ℕ}

def Aff (p : MvPolynomial (Fin n) k) : Prop :=
  ∃ (a : k) (b : Fin n → k), p = C a + ∑ l, C (b l) * X l

theorem aff_C (c : k) : Aff (C c : MvPolynomial (Fin n) k) := ⟨c, 0, by simp⟩

theorem aff_X (l : Fin n) (s : k) : Aff (C s * X l : MvPolynomial (Fin n) k) :=
  ⟨0, fun j => if j = l then s else 0, by
    simp only [map_zero, zero_add, apply_ite C, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]⟩

def Rep (P : MvPolynomial (Fin n) k) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : Matrix ι ι (MvPolynomial (Fin n) k))
    (u v : ι → k) (w : ι → MvPolynomial (Fin n) k),
    (∀ i j, Aff (D i j)) ∧ D.det = 1 ∧ D *ᵥ w = (fun i => C (v i)) ∧
      (fun i => C (u i)) ⬝ᵥ w = P

theorem rep_C (c : k) : Rep (C c : MvPolynomial (Fin n) k) := by
  refine ⟨Unit, inferInstance, inferInstance, 1, fun _ => c, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [one_apply_eq]; simpa using aff_C (n := n) (1 : k)
  · simp
  · funext i; simp
  · simp [dotProduct]

theorem rep_X (l : Fin n) : Rep (X l : MvPolynomial (Fin n) k) := by
  refine ⟨Fin 2, inferInstance, inferInstance, !![1, C (-1) * X l; 0, 1], ![1, 0], ![0, 1],
    ![X l, 1], ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa using aff_C (n := n) (1 : k)
    · exact aff_X l (-1)
    · simpa using aff_C (n := n) (0 : k)
    · simpa using aff_C (n := n) (1 : k)
  · simp [det_fin_two]
  · funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]

theorem rep_add {P Q : MvPolynomial (Fin n) k} (hP : Rep P) (hQ : Rep Q) : Rep (P + Q) := by
  obtain ⟨ι₁, _, _, D₁, u₁, v₁, w₁, a₁, d₁, e₁, p₁⟩ := hP
  obtain ⟨ι₂, _, _, D₂, u₂, v₂, w₂, a₂, d₂, e₂, p₂⟩ := hQ
  refine ⟨ι₁ ⊕ ι₂, inferInstance, inferInstance, fromBlocks D₁ 0 0 D₂, Sum.elim u₁ u₂,
    Sum.elim v₁ v₂, Sum.elim w₁ w₂, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact a₁ i j
    · simpa using aff_C (n := n) (0 : k)
    · simpa using aff_C (n := n) (0 : k)
    · exact a₂ i j
  · rw [det_fromBlocks_zero₂₁, d₁, d₂, mul_one]
  · rw [fromBlocks_mulVec]
    funext x
    cases x with
    | inl i => simp [e₁]
    | inr i => simp [e₂]
  · have hu : (fun i => (C (Sum.elim u₁ u₂ i) : MvPolynomial (Fin n) k)) =
        Sum.elim (fun i => C (u₁ i)) (fun i => C (u₂ i)) := by
      funext x; cases x <;> rfl
    rw [hu, sumElim_dotProduct_sumElim, p₁, p₂]

theorem rep_mul {P Q : MvPolynomial (Fin n) k} (hP : Rep P) (hQ : Rep Q) : Rep (P * Q) := by
  obtain ⟨ι₁, _, _, D₁, u₁, v₁, w₁, a₁, d₁, e₁, p₁⟩ := hP
  obtain ⟨ι₂, _, _, D₂, u₂, v₂, w₂, a₂, d₂, e₂, p₂⟩ := hQ
  refine ⟨ι₁ ⊕ ι₂, inferInstance, inferInstance,
    fromBlocks D₁ (Matrix.of fun i j => C (-(v₁ i * u₂ j))) 0 D₂, Sum.elim u₁ 0,
    Sum.elim 0 v₂, Sum.elim (fun i => w₁ i * Q) w₂, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact a₁ i j
    · exact aff_C _
    · simpa using aff_C (n := n) (0 : k)
    · exact a₂ i j
  · rw [det_fromBlocks_zero₂₁, d₁, d₂, mul_one]
  · rw [fromBlocks_mulVec]
    funext x
    cases x with
    | inl i =>
      have h1 : (D₁ *ᵥ (fun j => w₁ j * Q)) i = C (v₁ i) * Q := by
        rw [← congrFun e₁ i]
        simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      have h2 : ((Matrix.of fun i j => (C (-(v₁ i * u₂ j)) : MvPolynomial (Fin n) k)) *ᵥ w₂) i =
          -(C (v₁ i) * Q) := by
        rw [← p₂]
        simp only [mulVec, dotProduct, of_apply, map_neg, map_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib, neg_mul, mul_assoc]
      change (D₁ *ᵥ (fun j => w₁ j * Q)) i +
        ((Matrix.of fun i j => (C (-(v₁ i * u₂ j)) : MvPolynomial (Fin n) k)) *ᵥ w₂) i = C 0
      rw [h1, h2, map_zero]; ring
    | inr i => simp [e₂]
  · have hu : (fun i => (C (Sum.elim u₁ (0 : ι₂ → k) i) : MvPolynomial (Fin n) k)) =
        Sum.elim (fun i => C (u₁ i)) 0 := by
      funext x; cases x <;> simp
    rw [hu, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, ← p₁, ← p₂]
    simp only [dotProduct, Finset.sum_mul, mul_assoc]

theorem rep_all (P : MvPolynomial (Fin n) k) : Rep P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact rep_C a
  | add p q hp hq => exact rep_add hp hq
  | mul_X p l hp => exact rep_mul hp (rep_X l)

end OMA.X_arxiv_2303_02037

open OMA.X_arxiv_2303_02037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02037.main := by
  intro k _ n P
  obtain ⟨ι, _, _, D, u, v, w, hA, hd, he, hp⟩ := rep_all P
  let U : Matrix Unit ι (MvPolynomial (Fin n) k) := Matrix.of fun _ j => C (u j)
  let V : Matrix ι Unit (MvPolynomial (Fin n) k) := Matrix.of fun i _ => C (-(v i))
  let W : Matrix ι Unit (MvPolynomial (Fin n) k) := Matrix.of fun i _ => w i
  let M := fromBlocks (0 : Matrix Unit Unit (MvPolynomial (Fin n) k)) U V D
  let L := fromBlocks (1 : Matrix Unit Unit (MvPolynomial (Fin n) k)) 0 W (1 : Matrix ι ι _)
  have hML : M * L = fromBlocks (Matrix.of fun _ _ => P) U 0 D := by
    simp only [M, L, fromBlocks_multiply]
    congr 1
    · ext a b
      simp only [Matrix.zero_mul, zero_add, Matrix.mul_apply, U, W, of_apply]
      rw [← hp]; rfl
    · simp
    · ext i a
      simp only [Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, V, W, of_apply, map_neg,
        Matrix.zero_apply]
      have := congrFun he i
      simp only [mulVec, dotProduct] at this
      rw [this]; ring
    · simp
  have hL : L.det = 1 := by
    simp [L, det_fromBlocks_zero₁₂]
  have hM : M.det = P := by
    have h := congrArg Matrix.det hML
    rw [det_mul, hL, mul_one, det_fromBlocks_zero₂₁, hd, mul_one] at h
    rw [h, det_unique]
    rfl
  let e := Fintype.equivFin (Unit ⊕ ι)
  refine ⟨Fintype.card (Unit ⊕ ι), M.submatrix e.symm e.symm, ?_, ?_⟩
  · intro i j
    simp only [submatrix_apply]
    rcases e.symm i with a | a <;> rcases e.symm j with b | b
    · exact ⟨0, 0, by simp [M]⟩
    · exact ⟨u b, 0, by simp [M, U]⟩
    · exact ⟨-(v a), 0, by simp [M, V]⟩
    · exact hA a b
  · rw [det_submatrix_equiv_self, hM]
