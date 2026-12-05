import OMAStatements.S_mo_458470

/-!
# Proof of OMA.S_mo_458470.main

We characterize matrices `M` commuting with coordinate permutations `v ↦ v ∘ σ` on `Fin n → k`
for `n ≥ 2` and `(n : k) ≠ 0`:
1. Testing `M` on indicator basis vectors under swaps shows all diagonal entries equal `d` and
   all off-diagonal entries equal `c`, so `M v = (d - c) • v + (c * ∑ j, v j) • 1`, giving
   eigenvalues `a = d + (n - 1) * c` on `1` and `b = d - c` on the zero-sum hyperplane.
2. Conversely, decomposing `v = ((∑ j, v j) / n) • 1 + w` with `∑ j, w j = 0` shows any `M`
   acting as `a` on `1` and `b` on `∑ w_j = 0` commutes with all permutations.
3. For any `(a, b)`, the matrix `M_{ij} = b δ_{ij} + (a - b) / n` satisfies all three conditions.
-/

namespace OMA.P_mo_458470

open scoped BigOperators

private lemma mulVec_basis {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) :
    M.mulVec (Pi.single j (1 : k)) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma comm_perm_basis_eq {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hcomm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    M i (σ⁻¹ j) = M (σ i) j := by
  have hv : (Pi.single j (1 : k) : Fin n → k) ∘ σ = Pi.single (σ⁻¹ j) (1 : k) := by
    ext x
    by_cases hx : x = Equiv.symm σ j
    · subst hx
      simp
    · have hne : j ≠ σ x := by
        intro h
        apply hx
        rw [h, Equiv.symm_apply_apply]
      simp [Pi.single_apply, hx, hne]
  have h := congrFun (hcomm σ (Pi.single j (1 : k))) i
  rw [hv, Function.comp_apply, mulVec_basis, mulVec_basis] at h
  exact h

private lemma comm_perm_diag_eq {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hcomm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    (i j : Fin n) : M i i = M j j := by
  have h := comm_perm_basis_eq M hcomm (Equiv.swap i j) i j
  simpa using h

private lemma comm_perm_offdiag_left {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hcomm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    {i₁ i₂ j : Fin n} (h₁ : i₁ ≠ j) (h₂ : i₂ ≠ j) : M i₁ j = M i₂ j := by
  have h := comm_perm_basis_eq M hcomm (Equiv.swap i₁ i₂) i₁ j
  rw [Equiv.swap_apply_left] at h
  have hfix : (Equiv.swap i₁ i₂)⁻¹ j = j := by
    rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne h₁.symm h₂.symm]
  rw [hfix] at h
  exact h

private lemma comm_perm_offdiag_right {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hcomm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    {i j₁ j₂ : Fin n} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂) : M i j₁ = M i j₂ := by
  have h := comm_perm_basis_eq M hcomm (Equiv.swap j₁ j₂) i j₂
  have hfix : Equiv.swap j₁ j₂ i = i := Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hinv : (Equiv.swap j₁ j₂)⁻¹ j₂ = j₁ := by
    rw [Equiv.swap_inv, Equiv.swap_apply_right]
  rw [hfix, hinv] at h
  exact h

private lemma comm_perm_offdiag_eq {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (hcomm : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) : M i₁ j₁ = M i₂ j₂ := by
  by_cases hij : i₁ = j₂
  · by_cases hji : j₁ = i₂
    · subst hij
      subst hji
      have hswap := comm_perm_basis_eq M hcomm (Equiv.swap i₁ j₁) j₁ j₁
      simpa [Equiv.swap_apply_right] using hswap.symm
    · have hA : M i₁ j₁ = M i₂ j₁ := comm_perm_offdiag_left M hcomm h₁ (Ne.symm hji)
      have hB : M i₂ j₁ = M i₂ j₂ := comm_perm_offdiag_right M hcomm (Ne.symm hji) h₂
      exact hA.trans hB
  · have hA : M i₁ j₁ = M i₁ j₂ := comm_perm_offdiag_right M hcomm h₁ hij
    have hB : M i₁ j₂ = M i₂ j₂ := comm_perm_offdiag_left M hcomm hij h₂
    exact hA.trans hB

private lemma mulVec_const_add_diag {k : Type} [Field k] {n : ℕ} (b c : k) (v : Fin n → k) :
    (Matrix.of (fun i j : Fin n => (if i = j then b else 0) + c)).mulVec v =
      fun i => b * v i + c * ∑ j, v j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]

end OMA.P_mo_458470

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn hn0
  have hnpos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hnpos⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  constructor
  · intro M
    constructor
    · intro hcomm
      let d : k := M i0 i0
      let c : k := M i0 i1
      have hM : M = Matrix.of (fun i j : Fin n => (if i = j then d - c else 0) + c) := by
        ext i j
        simp only [Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, OMA.P_mo_458470.comm_perm_diag_eq M hcomm i i0]
          ring
        · rw [if_neg hij, zero_add]
          exact OMA.P_mo_458470.comm_perm_offdiag_eq M hcomm hij h01
      refine ⟨(d - c) + c * (n : k), d - c, ?_, ?_⟩
      · ext i
        rw [hM, OMA.P_mo_458470.mulVec_const_add_diag]
        simp [mul_comm]
      · intro v hv
        ext i
        rw [hM, OMA.P_mo_458470.mulVec_const_add_diag]
        simp [hv]
    · rintro ⟨a, b, ha, hb⟩ σ v
      let α : k := (∑ j, v j) / (n : k)
      let w : Fin n → k := fun i => v i - α
      have hwsum : ∑ j, w j = 0 := by
        simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, α]
        field_simp [hn0]
        ring
      have hv_eq : v = α • (fun _ => (1 : k)) + w := by
        ext i
        simp [w]
      have hwσ_sum : ∑ j, (w ∘ σ) j = 0 := by
        rw [Function.comp_def, Equiv.sum_comp σ w, hwsum]
      have hvσ_eq : v ∘ σ = α • (fun _ => (1 : k)) + (w ∘ σ) := by
        ext i
        simp [w]
      have hMv : M.mulVec v = α • (a • (fun _ => (1 : k))) + b • w := by
        rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, ha, hb w hwsum]
      have hMvσ : M.mulVec (v ∘ σ) = α • (a • (fun _ => (1 : k))) + b • (w ∘ σ) := by
        rw [hvσ_eq, Matrix.mulVec_add, Matrix.mulVec_smul, ha, hb (w ∘ σ) hwσ_sum]
      rw [hMvσ, hMv]
      ext i
      simp
  · intro a b
    let c : k := (a - b) / (n : k)
    let M : Matrix (Fin n) (Fin n) k :=
      Matrix.of (fun i j : Fin n => (if i = j then b else 0) + c)
    refine ⟨M, ?_, ?_, ?_⟩
    · intro σ v
      ext i
      simp only [M, OMA.P_mo_458470.mulVec_const_add_diag, Function.comp_apply]
      rw [Equiv.sum_comp σ v]
    · ext i
      simp only [M, OMA.P_mo_458470.mulVec_const_add_diag, Pi.smul_apply, smul_eq_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, c]
      field_simp [hn0]
      ring
    · intro v hv
      ext i
      simp only [M, OMA.P_mo_458470.mulVec_const_add_diag, Pi.smul_apply, smul_eq_mul]
      rw [hv, mul_zero, add_zero]
