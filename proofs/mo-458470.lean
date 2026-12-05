import OMAStatements.S_mo_458470

namespace OMA.P_mo_458470

open OMA.S_mo_458470

private lemma exists_perm_pair {n : ℕ} (i j i' j' : Fin n) (hij : i ≠ j) (hij' : i' ≠ j') :
    ∃ σ : Equiv.Perm (Fin n), σ i = i' ∧ σ j = j' := by
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i i'
  have hne : σ₁ j ≠ i' := by
    intro h
    have : σ₁ j = σ₁ i := by simp [σ₁, h]
    exact hij (σ₁.injective this).symm
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ j) j'
  refine ⟨σ₂ * σ₁, ?_, ?_⟩
  · change σ₂ (σ₁ i) = i'
    have h1 : σ₁ i = i' := Equiv.swap_apply_left i i'
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hij'
  · change σ₂ (σ₁ j) = j'
    exact Equiv.swap_apply_left (σ₁ j) j'

private lemma comm_of_scalars {k : Type} [Field k] {n : ℕ} (hn : (n : k) ≠ 0)
    (M : Matrix (Fin n) (Fin n) k) (a b : k)
    (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h0 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) :
    ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  intro σ v
  set u : Fin n → k := fun _ => 1
  set s : k := (∑ i, v i) / (n : k)
  set w : Fin n → k := v - s • u
  have hsum_u : ∑ _i : Fin n, (1 : k) = (n : k) := by simp
  have hsum_w : ∑ i, w i = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, u, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (n : k) * s = ∑ i, v i by
      dsimp only [s]; field_simp [hn]]
    ring
  have hv : v = s • u + w := by ext i; simp [w]
  have hsum_wσ : ∑ i, (w ∘ σ) i = 0 := by
    simpa [Function.comp] using (Equiv.sum_comp σ w).trans hsum_w
  have hvσ : v ∘ σ = s • u + w ∘ σ := by
    ext i
    simp [w, u]
  have hMv : M.mulVec v = (s * a) • u + b • w := by
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h0 w hsum_w, smul_smul]
  have hMvσ : M.mulVec (v ∘ σ) = (s * a) • u + b • (w ∘ σ) := by
    rw [hvσ, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h0 (w ∘ σ) hsum_wσ, smul_smul]
  rw [hMvσ, hMv]
  ext i
  simp [u]

private lemma special_matrix_props {k : Type} [Field k] {n : ℕ} (hn : (n : k) ≠ 0) (a b : k) :
    let c : k := (a - b) / (n : k)
    let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => if i = j then b + c else c
    M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) ∧
      ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
  intro c M
  have hmul : ∀ (v : Fin n → k) (i : Fin n),
      M.mulVec v i = b * v i + c * ∑ j, v j := by
    intro v i
    rw [Matrix.mulVec, dotProduct]
    have hsplit : ∀ j : Fin n, M i j * v j = (if i = j then b * v i else 0) + c * v j := by
      intro j
      simp only [M, Matrix.of_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum]
  constructor
  · ext i
    rw [hmul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [c]
    field_simp [hn]
    ring
  · intro v hv
    ext i
    rw [hmul, hv, mul_zero, add_zero]
    rfl

theorem solution :
    ∀ (k : Type) [Field k] (n : ℕ), 2 ≤ n → (n : k) ≠ 0 →
      (∀ M : Matrix (Fin n) (Fin n) k,
        (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ) ↔
          ∃ a b : k, M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) ∧
            ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) ∧
      ∀ a b : k, ∃ M : Matrix (Fin n) (Fin n) k,
        (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ) ∧
          M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) ∧
          ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v := by
  intro k _ n hn2 hnk
  constructor
  · intro M
    constructor
    · intro hcomm
      have hentry : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), M (σ i) (σ j) = M i j := by
        intro σ i j
        have h := congr_fun (hcomm σ (Pi.single (σ j) (1 : k))) i
        have hcomp : Pi.single (σ j) (1 : k) ∘ σ = Pi.single j (1 : k) := by
          ext r
          simp only [Function.comp_apply, Pi.single_apply, σ.injective.eq_iff]
        rw [hcomp] at h
        have h1 : M.mulVec (Pi.single j (1 : k)) i = M i j := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have h2 : M.mulVec (Pi.single (σ j) (1 : k)) (σ i) = M (σ i) (σ j) := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        simpa [h1, h2] using h.symm
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h
        have := congr_arg Fin.val h
        simp [i0, i1] at this
      let d : k := M i0 i0
      let c : k := M i0 i1
      have hdiag : ∀ i : Fin n, M i i = d := by
        intro i
        have := hentry (Equiv.swap i0 i) i0 i0
        simpa [d] using this
      have hoff : ∀ i j : Fin n, i ≠ j → M i j = c := by
        intro i j hij
        obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_pair i0 i1 i j hi01 hij
        have := hentry σ i0 i1
        rwa [hσ1, hσ2] at this
      have hM : M = Matrix.of fun i j => if i = j then (d - c) + c else c := by
        ext i j
        simp only [Matrix.of_apply]
        split_ifs with h
        · subst h; rw [hdiag i]; ring
        · exact hoff i j h
      refine ⟨(d - c) + c * (n : k), d - c, ?_⟩
      have hspec := special_matrix_props hnk ((d - c) + c * (n : k)) (d - c)
      have hc : ((d - c) + c * (n : k) - (d - c)) / (n : k) = c := by
        field_simp [hnk]
        ring
      have hMeq : M = Matrix.of fun i j =>
          if i = j then (d - c) + ((d - c) + c * (n : k) - (d - c)) / (n : k)
          else ((d - c) + c * (n : k) - (d - c)) / (n : k) := by
        rw [hc]
        exact hM
      rw [hMeq]
      exact hspec
    · rintro ⟨a, b, h1, h0⟩
      exact comm_of_scalars hnk M a b h1 h0
  · intro a b
    let c : k := (a - b) / (n : k)
    let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => if i = j then b + c else c
    have hspec := special_matrix_props hnk a b
    exact ⟨M, comm_of_scalars hnk M a b hspec.1 hspec.2, hspec.1, hspec.2⟩

end OMA.P_mo_458470

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := OMA.P_mo_458470.solution
