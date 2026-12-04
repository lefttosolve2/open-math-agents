import OMAStatements.S_mo_458470
import Mathlib

namespace OMA.Aux458470

lemma hform {k : Type} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k)
    (a b : k) (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) (v : Fin n → k) (i : Fin n) :
    M.mulVec v i = (∑ j, v j) / n * a + b * (v i - (∑ j, v j) / n) := by
  have hw : ∑ j, (fun j : Fin n => v j - (∑ j, v j) / (n : k)) j = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hnk, sub_self]
  have key : M.mulVec v = M.mulVec (((∑ j, v j) / (n : k)) • (fun _ : Fin n => (1 : k)))
      + M.mulVec (fun j : Fin n => v j - (∑ j, v j) / (n : k)) := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext j
    simp
  rw [key, Matrix.mulVec_smul, h1, h2 _ hw]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]

lemma L1 {k : Type} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k)
    (a b : k) (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) :
    ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  intro σ v
  funext i
  rw [Function.comp_apply, hform hnk M a b h1 h2, hform hnk M a b h1 h2]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ v]

lemma L2 {k : Type} [Field k] {n : ℕ} (hnk : (n : k) ≠ 0) (a b : k) :
    ∃ M : Matrix (Fin n) (Fin n) k,
      (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ) ∧
        M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) ∧
        ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
  have hentry : ∀ (v : Fin n → k) (i : Fin n),
      (Matrix.of fun i j : Fin n => (if i = j then b else 0) + (a - b) / (n : k)).mulVec v i
        = b * v i + (a - b) / (n : k) * ∑ j, v j := by
    intro v i
    simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : (Matrix.of fun i j : Fin n => (if i = j then b else 0) + (a - b) / (n : k)).mulVec
      (fun _ => (1 : k)) = a • (fun _ => (1 : k)) := by
    funext i
    rw [hentry]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hnk]
    ring
  have h2 : ∀ v : Fin n → k, ∑ i, v i = 0 →
      (Matrix.of fun i j : Fin n => (if i = j then b else 0) + (a - b) / (n : k)).mulVec v
        = b • v := by
    intro v hv
    funext i
    rw [hentry, hv]
    simp
  exact ⟨_, L1 hnk _ a b h1 h2, h1, h2⟩

lemma L3 {k : Type} [Field k] {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) k)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ) :
    ∃ a b : k, M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) ∧
      ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
  have hinv : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), M (σ i) (σ j) = M i j := by
    intro σ i j
    have h0 := congrFun (h σ (Pi.single (σ j) 1)) i
    have he : (Pi.single (σ j) (1 : k)) ∘ σ = Pi.single j 1 := by
      funext x
      simp [Pi.single_apply]
    rw [he, Matrix.mulVec_single_one, Function.comp_apply, Matrix.mulVec_single_one] at h0
    simpa using h0.symm
  have hdiag : ∀ i i' : Fin n, M i' i' = M i i := by
    intro i i'
    have h0 := hinv (Equiv.swap i i') i i
    simpa using h0
  have hoff : ∀ i j i' j' : Fin n, i ≠ j → i' ≠ j' → M i' j' = M i j := by
    intro i j i' j' hij hij'
    have hne : i' ≠ Equiv.swap i i' j := by
      intro hc
      apply hij
      apply (Equiv.swap i i').injective
      rw [Equiv.swap_apply_left]
      exact hc
    have h0 := hinv (Equiv.swap (Equiv.swap i i' j) j' * Equiv.swap i i') i j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne hij', Equiv.swap_apply_left] at h0
    exact h0
  have hM : ∀ i j : Fin n, M i j
      = (if i = j then M ⟨0, by omega⟩ ⟨0, by omega⟩ - M ⟨0, by omega⟩ ⟨1, by omega⟩ else 0)
        + M ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [if_true, sub_add_cancel]
      exact hdiag _ _
    · simp only [if_neg hij, zero_add]
      refine hoff _ _ _ _ ?_ hij
      intro hc
      have := congrArg Fin.val hc
      simp at this
  have hentry : ∀ (v : Fin n → k) (i : Fin n), M.mulVec v i
      = (M ⟨0, by omega⟩ ⟨0, by omega⟩ - M ⟨0, by omega⟩ ⟨1, by omega⟩) * v i
        + M ⟨0, by omega⟩ ⟨1, by omega⟩ * ∑ j, v j := by
    intro v i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hM i j])]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨M ⟨0, by omega⟩ ⟨0, by omega⟩ - M ⟨0, by omega⟩ ⟨1, by omega⟩
      + M ⟨0, by omega⟩ ⟨1, by omega⟩ * (n : k),
    M ⟨0, by omega⟩ ⟨0, by omega⟩ - M ⟨0, by omega⟩ ⟨1, by omega⟩, ?_, ?_⟩
  · funext i
    rw [hentry]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Pi.smul_apply, smul_eq_mul]
  · intro v hv
    funext i
    rw [hentry, hv]
    simp

end OMA.Aux458470

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn hnk
  exact ⟨fun M => ⟨OMA.Aux458470.L3 hn M,
    fun ⟨a, b, h1, h2⟩ => OMA.Aux458470.L1 hnk M a b h1 h2⟩,
    fun a b => OMA.Aux458470.L2 hnk a b⟩
