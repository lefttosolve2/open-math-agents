import OMAStatements.S_arxiv_2207_03685
import Mathlib

namespace OMA.S_arxiv_2207_03685

theorem mainP : ∀ (r : ℕ), 2 ≤ r → ∀ (μ : Fin r → ℚ), (∑ i, μ i = 0) →
    (∀ i j, ∃ a : ℤ, μ i - μ j = a) →
    ∃ (w : Equiv.Perm (Fin r)) (v : Fin r → ℤ),
      (∑ i, v i = 0) ∧
      ∀ i, (r : ℚ) * μ i - weylVector r i + weylVector r (w.symm i) = r * v i := by
  intro r hr μ hsum hμ
  haveI : NeZero r := ⟨by omega⟩
  let i0 : Fin r := ⟨0, by omega⟩
  choose a ha using fun i => hμ i i0
  set K : ℤ := -(∑ i, a i) with hKdef
  have hK : (r : ℚ) * μ i0 = K := by
    have h1 : ∀ i, μ i = μ i0 + a i := fun i => by linarith [ha i]
    have h2 : ∑ i, μ i = ∑ i, (μ i0 + (a i : ℚ)) := Finset.sum_congr rfl fun i _ => h1 i
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast [hKdef]
    linarith
  set k : ℕ := (K % r).toNat with hkdef
  set q : ℤ := K / r with hqdef
  have hkK : (k : ℤ) = K % r := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (show r ≠ 0 by omega)))
  have hKqk : K = r * q + k := by rw [hkK, hqdef]; linarith [Int.mul_ediv_add_emod K r]
  let s0 : Fin r := ⟨k % r, Nat.mod_lt _ (by omega)⟩
  let w : Equiv.Perm (Fin r) := (Equiv.addRight s0).symm
  have hw : ∀ i, ((w.symm i : Fin r) : ℕ) = (i.val + k) % r := by
    intro i
    show ((i + s0 : Fin r) : ℕ) = (i.val + k) % r
    rw [Fin.val_add]
    exact Nat.add_mod_mod _ _ _
  let v : Fin r → ℤ := fun i => q + a i + (((i.val + k) / r : ℕ) : ℤ)
  have heq : ∀ i, (r : ℚ) * μ i - weylVector r i + weylVector r (w.symm i) = r * v i := by
    intro i
    have h1 : μ i = μ i0 + a i := by linarith [ha i]
    have hdm : ((i.val : ℕ) : ℚ) + (k : ℚ) =
        r * (((i.val + k) / r : ℕ) : ℚ) + (((i.val + k) % r : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod (i.val + k) r).symm
    simp only [weylVector, hw, v, Int.cast_add, Int.cast_natCast]
    rw [h1, mul_add, hK, hKqk]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linarith
  refine ⟨w, v, ?_, heq⟩
  have hs : (r : ℚ) * ∑ i, (v i : ℚ) = 0 := by
    rw [Finset.mul_sum]
    simp only [← heq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_sub]
    have := Equiv.sum_comp w.symm (fun i => weylVector r i)
    rw [this]; ring
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have : ((∑ i, v i : ℤ) : ℚ) = 0 := by
    push_cast
    exact (mul_eq_zero.1 hs).resolve_left hr0
  exact_mod_cast this

end OMA.S_arxiv_2207_03685

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main :=
  @OMA.S_arxiv_2207_03685.mainP
