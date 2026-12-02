import OMAStatements.S_mo_419060
import Mathlib

open Matrix Polynomial

theorem OMA.first419060 (K : Type) [NontriviallyNormedField K] [CharZero K] (n : ℕ)
    (U : Set (Matrix (Fin n) (Fin n) K)) (hU : IsOpen U) (h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ U) :
    ∃ d : Fin n → K, diagonal d ∈ U ∧ (diagonal d).det ≠ 0 ∧ (diagonal d).charpoly.Separable := by
  obtain ⟨γ, hγ⟩ : ∃ γ : K → Matrix (Fin n) (Fin n) K,
      ∀ t, γ t = diagonal (fun i : Fin n => 1 + t * ((i : ℕ) : K)) := ⟨_, fun t => rfl⟩
  have hγc : Continuous γ := by
    have h2 : γ = fun t => diagonal (fun i : Fin n => 1 + t * ((i : ℕ) : K)) := funext hγ
    rw [h2]
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hγ0 : γ 0 = 1 := by
    rw [hγ]
    simp
  have hdetopen : IsOpen {M : Matrix (Fin n) (Fin n) K | M.det ≠ 0} :=
    isOpen_ne_fun (Continuous.matrix_det continuous_id) continuous_const
  have hV : IsOpen (γ ⁻¹' (U ∩ {M | M.det ≠ 0})) := (hU.inter hdetopen).preimage hγc
  have h0V : (0 : K) ∈ γ ⁻¹' (U ∩ {M | M.det ≠ 0}) := by
    show γ 0 ∈ U ∩ {M : Matrix (Fin n) (Fin n) K | M.det ≠ 0}
    rw [hγ0]
    exact ⟨h1, by simp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 h0V
  obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt K hε
  have hcV : γ c ∈ U ∩ {M | M.det ≠ 0} := hball (by simpa using hcε)
  rw [hγ] at hcV
  have hcne : c ≠ 0 := norm_pos_iff.1 hc0
  refine ⟨fun i => 1 + c * ((i : ℕ) : K), hcV.1, hcV.2, ?_⟩
  rw [Matrix.charpoly_diagonal, separable_prod_X_sub_C_iff]
  intro i j hij
  have h3 : c * ((i : ℕ) : K) = c * ((j : ℕ) : K) := add_left_cancel hij
  have h4 : ((i : ℕ) : K) = ((j : ℕ) : K) := mul_left_cancel₀ hcne h3
  exact Fin.ext (Nat.cast_injective h4)

theorem OMA.solution : type_of% @OMA.S_mo_419060.main := by
  refine ⟨fun K _ _ n U hU h1 => OMA.first419060 K n U hU h1, ?_⟩
  intro K _ n hn A hsep
  have hch : (fromBlocks A 0 0 A).charpoly = A.charpoly * A.charpoly := by
    unfold Matrix.charpoly
    have h1 : (fromBlocks A 0 0 A).charmatrix = fromBlocks A.charmatrix 0 0 A.charmatrix := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    rw [h1, Matrix.det_fromBlocks_zero₁₂]
  rw [hch] at hsep
  have hunit : IsUnit A.charpoly := hsep.squarefree A.charpoly (dvd_refl _)
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
  omega
