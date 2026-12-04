import OMAStatements.S_arxiv_2207_03685

namespace OMA.P_arxiv_2207_03685

open OMA.S_arxiv_2207_03685

theorem solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hdiff
  have hrpos : 0 < r := by omega
  let i0 : Fin r := ⟨0, hrpos⟩
  choose a ha using fun i : Fin r => hdiff i i0
  -- r * μ i0 = - ∑ i, a i is an integer!
  have hsum_a : (r : ℚ) * μ i0 = - ∑ i : Fin r, (a i : ℚ) := by
    have h1 : ∑ i : Fin r, μ i = ∑ i : Fin r, (μ i0 + (a i : ℚ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      linarith [ha i]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    linarith
  let m0 : ℤ := - ∑ i : Fin r, a i
  have hm0 : (r : ℚ) * μ i0 = (m0 : ℚ) := by
    rw [hsum_a]
    simp [m0]
  -- Define m i : ℤ = m0 + r * a i so (r : ℚ) * μ i = (m i : ℚ)
  let m : Fin r → ℤ := fun i => m0 + (r : ℤ) * a i
  have hm : ∀ i : Fin r, (r : ℚ) * μ i = (m i : ℚ) := by
    intro i
    have hμi : μ i = μ i0 + (a i : ℚ) := by linarith [ha i]
    rw [hμi, mul_add, hm0]
    simp [m]
  have hm_sum : ∑ i : Fin r, m i = 0 := by
    have hq : ((∑ i : Fin r, m i : ℤ) : ℚ) = 0 := by
      push_cast
      have : ∑ i : Fin r, (m i : ℚ) = ∑ i : Fin r, (r : ℚ) * μ i :=
        Finset.sum_congr rfl fun i _ => (hm i).symm
      rw [this, ← Finset.mul_sum, hsum, mul_zero]
    exact_mod_cast hq
  -- Cyclic shift permutation: w.symm i = (i + m0) mod r!
  let k : ℕ := (m0 % (r : ℤ)).toNat
  have hk_lt : k < r := by
    have h1 : 0 ≤ m0 % (r : ℤ) := Int.emod_nonneg m0 (by positivity)
    have h2 : m0 % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos m0 (by positivity)
    omega
  have hk_cast : (k : ℤ) = m0 % (r : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m0 (by positivity))
  let w : Equiv.Perm (Fin r) :=
    { toFun := fun i => ⟨(i.val + (r - k)) % r, Nat.mod_lt _ hrpos⟩
      invFun := fun i => ⟨(i.val + k) % r, Nat.mod_lt _ hrpos⟩
      left_inv := fun i => by
        ext
        simp only [Nat.mod_add_mod]
        have : i.val + (r - k) + k = i.val + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        ext
        simp only [Nat.mod_add_mod]
        have : i.val + k + (r - k) = i.val + r := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  -- Note w.symm i = i + ⟨k, hk_lt⟩ in Fin r, so (w.symm i).val = (i.val + k) % r!
  have hw_symm : ∀ i : Fin r, ((w.symm i).val : ℤ) ≡ (i.val : ℤ) + m0 [ZMOD (r : ℤ)] := by
    intro i
    have hv : (w.symm i).val = (i.val + k) % r := rfl
    rw [hv]
    change (((i.val + k) % r : ℕ) : ℤ) % (r : ℤ) = ((i.val : ℤ) + m0) % (r : ℤ)
    rw [Int.natCast_emod, Int.emod_emod, Nat.cast_add, hk_cast, Int.add_emod, Int.emod_emod,
      ← Int.add_emod]
  have hdvd : ∀ i : Fin r, (r : ℤ) ∣ m i + (i.val : ℤ) - ((w.symm i).val : ℤ) := by
    intro i
    have hmod : (r : ℤ) ∣ (m i + (i.val : ℤ)) - ((w.symm i).val : ℤ) := by
      have h1 : m i ≡ m0 [ZMOD (r : ℤ)] := by
        dsimp only [m]
        rw [Int.ModEq, Int.add_mul_emod_self_left]
      have h2 : m i + (i.val : ℤ) ≡ (i.val : ℤ) + m0 [ZMOD (r : ℤ)] := by
        simpa [add_comm] using h1.add_right (i.val : ℤ)
      exact (h2.trans (hw_symm i).symm).symm.dvd
    exact hmod
  let v : Fin r → ℤ := fun i => (m i + (i.val : ℤ) - ((w.symm i).val : ℤ)) / (r : ℤ)
  have hv_eq : ∀ i : Fin r, (r : ℤ) * v i = m i + (i.val : ℤ) - ((w.symm i).val : ℤ) := fun i =>
    Int.mul_ediv_cancel' (hdvd i)
  refine ⟨w, v, ?_, ?_⟩
  · have hrmul : (r : ℤ) * ∑ i : Fin r, v i = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin r, (r : ℤ) * v i
          = ∑ i : Fin r, (m i + (i.val : ℤ) - ((w.symm i).val : ℤ)) :=
            Finset.sum_congr rfl fun i _ => hv_eq i
        _ = (∑ i : Fin r, m i) + (∑ i : Fin r, (i.val : ℤ)) -
            (∑ i : Fin r, ((w.symm i).val : ℤ)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = 0 := by
            have hperm : ∑ i : Fin r, ((w.symm i).val : ℤ) = ∑ i : Fin r, (i.val : ℤ) :=
              Equiv.sum_comp w.symm (fun j : Fin r => (j.val : ℤ))
            rw [hm_sum, hperm]
            ring
    exact (mul_eq_zero.mp hrmul).resolve_left (by positivity)
  · intro i
    have hq : ((r : ℤ) * v i : ℚ) = ((m i + (i.val : ℤ) - ((w.symm i).val : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast hv_eq i
    rw [hm i]
    unfold weylVector
    push_cast at hq ⊢
    linarith

end OMA.P_arxiv_2207_03685

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main :=
  OMA.P_arxiv_2207_03685.solution
