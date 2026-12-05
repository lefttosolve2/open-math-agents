import OMAStatements.S_mo_458470
import Mathlib

theorem aux458470_equivariant {k : Type} [Field k] {n : ℕ} (hn : (n : k) ≠ 0)
    (M : Matrix (Fin n) (Fin n) k) (a b : k)
    (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → k) :
    M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  have key : ∀ v : Fin n → k,
      M.mulVec v = b • v + (((a - b) / n) * ∑ i, v i) • (fun _ => (1 : k)) := by
    intro v
    obtain ⟨c, hc⟩ : ∃ c : k, c = (∑ i, v i) / n := ⟨_, rfl⟩
    have hnc : (n : k) * c = ∑ i, v i := by
      rw [hc]; field_simp
    have hw : ∑ i, (v - c • (fun _ => (1 : k)) : Fin n → k) i = 0 := by
      simp [Finset.sum_sub_distrib]
      linear_combination -hnc
    have e : M.mulVec v = M.mulVec (v - c • (fun _ => (1 : k)))
        + c • M.mulVec (fun _ => (1 : k)) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]; simp
    rw [e, h1, h2 _ hw]
    ext i
    simp
    rw [← hnc]
    field_simp
    ring
  rw [key (v ∘ σ), key v]
  have hs : ∑ i, (v ∘ σ) i = ∑ i, v i := Equiv.sum_comp σ v
  rw [hs]
  ext i
  simp

theorem aux458470_entry {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : M (σ i) (σ j) = M i j := by
  have h3 := congrFun (h σ (Pi.single (σ j) 1)) i
  have e : (Pi.single (σ j) (1:k) : Fin n → k) ∘ σ = Pi.single j 1 := by
    ext x
    simp [Pi.single_apply]
  rw [e] at h3
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  exact h3.symm

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn2 hn
  refine ⟨fun M => ⟨fun h => ?_, fun ⟨a, b, h1, h2⟩ σ v =>
    aux458470_equivariant hn M a b h1 h2 σ v⟩, fun a b => ?_⟩
  · have hE := aux458470_entry M h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h01 : (0 : Fin (m+2)) ≠ 1 := by simp [Fin.ext_iff]
    have hd : ∀ i, M i i = M 0 0 := by
      intro i
      have h3 := hE (Equiv.swap 0 i) 0 0
      rw [Equiv.swap_apply_left] at h3
      exact h3
    have ho : ∀ i j, i ≠ j → M i j = M 0 1 := by
      intro i j hij
      obtain ⟨τ, hτ0⟩ : ∃ τ : Equiv.Perm (Fin (m+2)), τ 0 = i :=
        ⟨Equiv.swap 0 i, Equiv.swap_apply_left _ _⟩
      have hne : i ≠ τ 1 := by
        intro h4
        apply h01
        apply τ.injective
        rw [hτ0]
        exact h4
      have h3 := hE (Equiv.swap (τ 1) j * τ) 0 1
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ0, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne hij] at h3
      exact h3
    refine ⟨∑ j, M 0 j, M 0 0 - M 0 1, ?_, ?_⟩
    · ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
      calc ∑ j, M i j = ∑ j, M i (Equiv.swap 0 i j) :=
            (Equiv.sum_comp (Equiv.swap 0 i) (fun j => M i j)).symm
        _ = ∑ j, M 0 j := Finset.sum_congr rfl fun j _ => by
            have h3 := hE (Equiv.swap 0 i) 0 j
            rwa [Equiv.swap_apply_left] at h3
    · intro v hv
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have h5 : ∀ j, M i j * v j
          = M 0 1 * v j + (if j = i then (M 0 0 - M 0 1) * v i else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [hd j, if_pos rfl]
          ring
        · rw [ho i j (Ne.symm hji), if_neg hji, add_zero]
      rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_add_distrib, ← Finset.mul_sum, hv]
      simp
  · obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) k,
        ∀ i j, M i j = (if i = j then b else 0) + (a - b) / n :=
      ⟨Matrix.of fun i j => (if i = j then b else 0) + (a - b) / n, fun i j => rfl⟩
    have hnn : (n : k) * ((a - b) / n) = a - b := by field_simp
    have h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) := by
      ext i
      simp [Matrix.mulVec, dotProduct, hM, Finset.sum_add_distrib]
      linear_combination hnn
    have h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
      intro v hv
      ext i
      simp [Matrix.mulVec, dotProduct, hM, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv]
    exact ⟨M, fun σ v => aux458470_equivariant hn M a b h1 h2 σ v, h1, h2⟩
