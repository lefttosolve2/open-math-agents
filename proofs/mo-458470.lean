import OMAStatements.S_mo_458470
import Mathlib

open Matrix

theorem equiv_of_formula_458470 {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (b c : k) (hM : ∀ v : Fin n → k, M.mulVec v = b • v + (c * ∑ i, v i) • (fun _ => (1 : k))) :
    ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  intro σ v
  rw [hM, hM]
  have hs : ∑ i, (v ∘ σ) i = ∑ i, v i := Equiv.sum_comp σ v
  rw [hs]
  funext i
  simp

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn hn0
  have hdecomp : ∀ (M : Matrix (Fin n) (Fin n) k) (a b : k),
      M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)) →
      (∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) →
      ∀ v : Fin n → k, M.mulVec v = b • v + ((a - b) / n * ∑ i, v i) • (fun _ => (1 : k)) := by
    intro M a b h1 h2 v
    set s := ∑ i, v i with hs
    set w : Fin n → k := v - (s / n) • (fun _ => (1 : k)) with hw
    have hsw : ∑ i, w i = 0 := by
      simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have hv : v = w + (s / n) • (fun _ => (1 : k)) := by rw [hw]; abel
    rw [hv, mulVec_add, mulVec_smul, h1, h2 w hsw]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.sub_apply]
    field_simp
    ring
  refine ⟨fun M => ⟨?_, ?_⟩, ?_⟩
  · intro hM
    have hent : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), M (σ i) (σ j) = M i j := by
      intro σ i j
      have h := congrFun (hM σ (Pi.single (σ j) 1)) i
      have e1 : (Pi.single (σ j) (1 : k) : Fin n → k) ∘ σ = Pi.single j 1 := by
        funext l
        simp only [Function.comp, Pi.single_apply, σ.injective.eq_iff]
      rw [e1, mulVec_single_one, mulVec_single_one] at h
      simp only [Function.comp, col_apply] at h
      exact h.symm
    have i0 : Fin n := ⟨0, by omega⟩
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
    have hdiag : ∀ i, M i i = M z z := by
      intro i
      have := hent (Equiv.swap z i) z z
      simpa using this
    have hoff : ∀ i j, i ≠ j → M i j = M z o := by
      intro i j hij
      let τ := Equiv.swap z i
      let ρ := Equiv.swap (τ o) j
      have hτo : τ o ≠ i := by
        intro h
        have : τ o = τ z := by simp [τ, h]
        exact hzo (τ.injective this).symm
      have h1 : (ρ * τ) z = i := by
        simp only [Equiv.Perm.mul_apply, τ, ρ, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτo) hij
      have h2 : (ρ * τ) o = j := by
        simp only [Equiv.Perm.mul_apply, ρ, Equiv.swap_apply_left]
      have := hent (ρ * τ) z o
      rw [h1, h2] at this
      exact this
    have hrow : ∀ v : Fin n → k, ∀ i, M.mulVec v i = (M z z - M z o) * v i + M z o * ∑ j, v j := by
      intro v i
      simp only [mulVec, dotProduct]
      have : ∀ j, M i j * v j = (if j = i then (M z z - M z o) * v j else 0) + M z o * v j := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [hdiag, if_pos rfl]
          ring
        · rw [hoff i j (Ne.symm hj), if_neg hj]
          ring
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), Finset.mul_sum]
    refine ⟨M z z + ((n : k) - 1) * M z o, M z z - M z o, ?_, ?_⟩
    · funext i
      rw [hrow]
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro v hv
      funext i
      rw [hrow, hv]
      simp
  · rintro ⟨a, b, h1, h2⟩
    exact equiv_of_formula_458470 M b ((a - b) / n) (hdecomp M a b h1 h2)
  · intro a b
    let M : Matrix (Fin n) (Fin n) k := b • (1 : Matrix (Fin n) (Fin n) k) +
      ((a - b) / n) • Matrix.of (fun _ _ => (1 : k))
    have hM : ∀ v : Fin n → k, M.mulVec v = b • v + ((a - b) / n * ∑ i, v i) • (fun _ => (1 : k)) := by
      intro v
      funext i
      simp [M, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Matrix.one_apply,
        Finset.mul_sum]
    refine ⟨M, equiv_of_formula_458470 M b _ hM, ?_, ?_⟩
    · funext i
      rw [hM]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · intro v hv
      rw [hM, hv]
      simp
