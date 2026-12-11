import OMAStatements.S_mo_447180

open scoped Matrix

private lemma det_of_involutive {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (hf : Function.Involutive f) :
    f.det = (-1 : K) ^ (Module.finrank K V - Module.finrank K (Module.End.eigenspace f 1)) := by
  let E₁ : Submodule K V := Module.End.eigenspace f 1
  let E₂ : Submodule K V := Module.End.eigenspace f (-1)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hdisj : Disjoint E₁ E₂ := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv1
    rw [Module.End.mem_eigenspace_iff, neg_smul, one_smul] at hv2
    have hsum : (2 : K) • v = 0 := by
      rw [two_smul]
      calc v + v = f v + v := by rw [hv1]
        _ = -v + v := by rw [hv2]
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp hsum).resolve_left h2
  have hcodisj : Codisjoint E₁ E₂ := by
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    refine ⟨(2 : K)⁻¹ • (v + f v), (2 : K)⁻¹ • (v - f v), ?_, ?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, one_smul, map_smul, map_add, hf v, add_comm]
    · rw [Module.End.mem_eigenspace_iff, neg_smul, one_smul, map_smul, map_sub, hf v,
        ← smul_neg, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul K v, inv_smul_smul₀ h2]
  have hcompl : IsCompl E₁ E₂ := ⟨hdisj, hcodisj⟩
  have hfin : Module.finrank K E₁ + Module.finrank K E₂ = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have heq_sub : Module.finrank K V - Module.finrank K E₁ = Module.finrank K E₂ := by omega
  rw [heq_sub]
  let b₁ := Module.finBasis K E₁
  let b₂ := Module.finBasis K E₂
  let e : (E₁ × E₂) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl E₁ E₂ hcompl
  let B : Module.Basis (Fin (Module.finrank K E₁) ⊕ Fin (Module.finrank K E₂)) K V :=
    (b₁.prod b₂).map e
  rw [← LinearMap.det_toMatrix B f]
  have hB1 : ∀ j, B (Sum.inl j) = (b₁ j : V) := fun j => by
    simp [B, e]
  have hB2 : ∀ j, B (Sum.inr j) = (b₂ j : V) := fun j => by
    simp [B, e]
  have hmat : LinearMap.toMatrix B B f =
      Matrix.diagonal (Sum.elim (fun _ => (1 : K)) (fun _ => (-1 : K))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases j with
    | inl j =>
      have hfj : f (B (Sum.inl j)) = B (Sum.inl j) := by
        rw [hB1 j]
        have hmem : (b₁ j : V) ∈ E₁ := (b₁ j).2
        rw [Module.End.mem_eigenspace_iff, one_smul] at hmem
        exact hmem
      rw [hfj, B.repr_self]
      cases i with
      | inl i => by_cases hji : j = i <;> simp [hji, eq_comm]
      | inr i => simp
    | inr j =>
      have hfj : f (B (Sum.inr j)) = -B (Sum.inr j) := by
        rw [hB2 j]
        have hmem : (b₂ j : V) ∈ E₂ := (b₂ j).2
        rw [Module.End.mem_eigenspace_iff, neg_smul, one_smul] at hmem
        exact hmem
      rw [hfj, map_neg, B.repr_self]
      cases i with
      | inl i => simp
      | inr i => by_cases hji : j = i <;> simp [hji, eq_comm]
  rw [hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp

private lemma part1 {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (r : ℕ)
    (hf : Function.Involutive f)
    (hdim : Module.finrank K V = (2 * r) ^ 2)
    (heig : Module.finrank K (Module.End.eigenspace f 1) = r * (2 * r - 1) ∨
      Module.finrank K (Module.End.eigenspace f 1) = r * (2 * r + 1)) :
    f.det = (-1 : K) ^ r ∧ (Even r → f.det = 1) := by
  have hdet := det_of_involutive f hf
  have hpow : f.det = (-1 : K) ^ r := by
    rw [hdet, hdim]
    rcases heig with h | h
    · rw [h]
      have hsub : (2 * r) ^ 2 - r * (2 * r - 1) = 2 * r ^ 2 + r := by
        cases r with
        | zero => simp
        | succ k =>
          have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          rw [this]
          have : (2 * (k + 1)) ^ 2 = (2 * (k + 1) ^ 2 + (k + 1)) + (k + 1) * (2 * k + 1) := by ring
          omega
      rw [hsub, pow_add, pow_mul]
      simp
    · rw [h]
      have hsub : (2 * r) ^ 2 - r * (2 * r + 1) = 2 * r ^ 2 - r := by
        have : r * (2 * r + 1) = 2 * r ^ 2 + r := by ring
        have : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        omega
      rw [hsub]
      have hle : r ≤ 2 * r ^ 2 := by
        cases r with
        | zero => simp
        | succ k => nlinarith
      have hmul : (-1 : K) ^ (2 * r ^ 2 - r) * (-1 : K) ^ r = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hle, pow_mul]
        simp
      have hsq : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      calc (-1 : K) ^ (2 * r ^ 2 - r)
          = (-1 : K) ^ (2 * r ^ 2 - r) * ((-1 : K) ^ r * (-1 : K) ^ r) := by rw [hsq, mul_one]
        _ = ((-1 : K) ^ (2 * r ^ 2 - r) * (-1 : K) ^ r) * (-1 : K) ^ r := by ring
        _ = (-1 : K) ^ r := by rw [hmul, one_mul]
  exact ⟨hpow, fun hr => by rw [hpow, Even.neg_one_pow hr]⟩

theorem OMA.solution : type_of% @OMA.S_mo_447180.main := by
  refine ⟨fun f r hf hdim heig => part1 f r hf hdim heig, ?_⟩
  let t := (Matrix.transposeLinearEquiv (Fin 6) (Fin 6) ℚ ℚ).toLinearMap
  have hinv : Function.Involutive t := fun X => Matrix.transpose_transpose X
  have hanti : ∀ X Y, t (X * Y) = t Y * t X := fun X Y => Matrix.transpose_mul X Y
  refine ⟨hinv, hanti, ?_⟩
  have hdim : Module.finrank ℚ (Matrix (Fin 6) (Fin 6) ℚ) = (2 * 3) ^ 2 := by
    simp [Module.finrank_matrix]
  let idx := {p : Fin 6 × Fin 6 // p.1 ≤ p.2}
  let symEquiv : Module.End.eigenspace t 1 ≃ₗ[ℚ] (idx → ℚ) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      map_add' := fun A B => rfl
      map_smul' := fun c A => rfl
      invFun := fun g =>
        ⟨Matrix.of fun i j => if h : i ≤ j then g ⟨(i, j), h⟩ else g ⟨(j, i), le_of_not_ge h⟩, by
          rw [Module.End.mem_eigenspace_iff, one_smul]
          ext i j
          change (if h : j ≤ i then g ⟨(j, i), h⟩ else g ⟨(i, j), le_of_not_ge h⟩) =
            (if h : i ≤ j then g ⟨(i, j), h⟩ else g ⟨(j, i), le_of_not_ge h⟩)
          by_cases h1 : j ≤ i
          · by_cases h2 : i ≤ j
            · have hij : i = j := le_antisymm h2 h1
              subst hij
              simp
            · simp [h1, h2]
          · have h2 : i ≤ j := le_of_not_ge h1
            simp [h1, h2]⟩
      left_inv := fun A => by
        ext i j
        have hsym : A.1ᵀ = A.1 := by
          have := A.2
          rw [Module.End.mem_eigenspace_iff, one_smul] at this
          exact this
        change (if h : i ≤ j then A.1 i j else A.1 j i) = A.1 i j
        split_ifs with h
        · rfl
        · exact congrFun (congrFun hsym i) j
      right_inv := fun g => by
        ext ⟨⟨i, j⟩, hij⟩
        simp [hij] }
  have heig : Module.finrank ℚ (Module.End.eigenspace t 1) = 3 * (2 * 3 + 1) := by
    rw [symEquiv.finrank_eq, Module.finrank_pi]
    change Fintype.card idx = 21
    decide
  have hres := (part1 t 3 hinv hdim (Or.inr heig)).1
  norm_num at hres
  exact hres
