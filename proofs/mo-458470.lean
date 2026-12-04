import OMAStatements.S_mo_458470
import Mathlib

namespace OMA.S_mo_458470.Proof

open Matrix

variable {k : Type} [Field k] {n : ℕ}

theorem comm_of_formula (M : Matrix (Fin n) (Fin n) k) (b c : k)
    (h : ∀ v : Fin n → k, M.mulVec v = b • v + (c * ∑ i, v i) • (fun _ => (1 : k))) :
    ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  intro σ v
  rw [h, h]
  have hs : ∑ i, (v ∘ σ) i = ∑ i, v i := Equiv.sum_comp σ v
  rw [hs]
  funext i
  simp

theorem formula_of_ab (hn0 : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k) (a b : k)
    (ha : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (hb : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) :
    ∀ v : Fin n → k, M.mulVec v = b • v + ((a - b) / n * ∑ i, v i) • (fun _ => (1 : k)) := by
  intro v
  set s := ∑ i, v i with hs
  set w : Fin n → k := v - (s / n) • (fun _ => (1 : k)) with hw
  have hw0 : ∑ i, w i = 0 := by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hv : v = w + (s / n) • (fun _ => (1 : k)) := by rw [hw]; abel
  rw [hv, mulVec_add, mulVec_smul, hb w hw0, ha]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  ring

end OMA.S_mo_458470.Proof

open Matrix OMA.S_mo_458470.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn hn0
  refine ⟨fun M => ⟨fun hc => ?_, fun ⟨a, b, ha, hb⟩ => ?_⟩, fun a b => ?_⟩
  · -- the entries are invariant under simultaneous permutation
    have hinv : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), M (σ i) (σ j) = M i j := by
      intro σ i j
      have h := congrFun (hc σ (Pi.single (σ j) 1)) i
      have e : (Pi.single (σ j) (1 : k) : Fin n → k) ∘ σ = Pi.single j 1 := by
        funext x
        simp only [Function.comp_apply, Pi.single_apply, σ.injective.eq_iff]
      rw [e] at h
      simpa [mulVec_single_one] using h.symm
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    set α := M i0 i0
    set β := M i1 i0
    have hdiag : ∀ i, M i i = α := by
      intro i
      have := hinv (Equiv.swap i0 i) i0 i0
      simpa using this
    have hoff : ∀ i j, i ≠ j → M i j = β := by
      intro i j hij
      let τ := Equiv.swap i1 i
      have hτ : τ i0 ≠ i := by
        intro h
        have : τ i0 = τ i1 := by rw [h]; simp [τ]
        exact h01 (τ.injective this)
      let σ := Equiv.swap (τ i0) j * τ
      have hσ1 : σ i1 = i := by
        simp only [σ, Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ) hij
      have hσ0 : σ i0 = j := by
        simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      rw [← hσ1, ← hσ0, hinv]
    have hM : ∀ i j, M i j = (if i = j then α - β else 0) + β := by
      intro i j
      by_cases h : i = j
      · subst h; simp [hdiag]
      · simp [h, hoff i j h]
    have hform : ∀ v : Fin n → k, M.mulVec v = (α - β) • v + (β * ∑ i, v i) • (fun _ => (1 : k)) := by
      intro v
      funext i
      simp only [mulVec, dotProduct, hM, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, Finset.mul_sum]
    refine ⟨(α - β) + β * n, α - β, ?_, ?_⟩
    · rw [hform]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · intro v hv
      rw [hform, hv]
      simp
  · exact comm_of_formula M b _ (formula_of_ab hn0 M a b ha hb)
  · let J : Matrix (Fin n) (Fin n) k := Matrix.of fun _ _ => 1
    let M : Matrix (Fin n) (Fin n) k := b • (1 : Matrix (Fin n) (Fin n) k) + ((a - b) / n) • J
    have hform : ∀ v : Fin n → k, M.mulVec v = b • v + ((a - b) / n * ∑ i, v i) • (fun _ => (1 : k)) := by
      intro v
      funext i
      simp [M, J, mulVec, dotProduct, Finset.mul_sum, add_mul, Finset.sum_add_distrib,
        Matrix.one_apply]
    refine ⟨M, comm_of_formula M b _ hform, ?_, ?_⟩
    · rw [hform]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · intro v hv
      rw [hform, hv]
      simp
