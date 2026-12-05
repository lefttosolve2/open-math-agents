import OMAStatements.S_arxiv_2207_03685
import Mathlib

/-!
Write r * μ i = n₀ + r * d i with integers n₀, d i (n₀ = r * μ 0 is an integer since the sum of μ is
zero). Let c be n₀ mod r and w the permutation with w.symm i = i + c. Then r * μ i + i - (i + c mod r)
is divisible by r, giving v; the sum of v vanishes because w.symm is a bijection.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hdiff
  have hr0 : NeZero r := ⟨by omega⟩
  choose d hd using fun i => hdiff i 0
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hN : (r : ℚ) * μ 0 = ((-(∑ j, d j) : ℤ) : ℚ) := by
    have h1 : ∑ j, (μ j - μ 0) = ∑ j, ((d j : ℤ) : ℚ) := Finset.sum_congr rfl (fun j _ => hd j)
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    push_cast
    linarith
  set n₀ : ℤ := -(∑ j, d j) with hn₀
  have hμ : ∀ i, (r : ℚ) * μ i = n₀ + r * d i := by
    intro i
    have := hd i
    rw [← hN]
    linear_combination (r : ℚ) * this
  have h1 : 0 ≤ n₀ % (r : ℤ) := Int.emod_nonneg n₀ (by omega)
  have h2 : n₀ % (r : ℤ) < r := Int.emod_lt_of_pos n₀ (by omega)
  let c : Fin r := ⟨(n₀ % (r : ℤ)).toNat, by omega⟩
  have hc : (c.val : ℚ) + r * ((n₀ / (r : ℤ) : ℤ) : ℚ) = n₀ := by
    have e1 : (c.val : ℤ) = n₀ % (r : ℤ) := by
      simp only [c]
      exact Int.toNat_of_nonneg h1
    have e2 : (c.val : ℤ) + r * (n₀ / (r : ℤ)) = n₀ := by
      have := Int.emod_def n₀ (r : ℤ)
      rw [e1]
      linarith
    exact_mod_cast e2
  let w : Equiv.Perm (Fin r) := (Equiv.addRight c).symm
  have hw : ∀ i, (((w.symm i).val : ℕ) : ℚ) + r * (((i.val + c.val) / r : ℕ) : ℚ)
      = (i.val : ℚ) + (c.val : ℚ) := by
    intro i
    have e : (w.symm i).val + r * ((i.val + c.val) / r) = i.val + c.val := by
      have : (w.symm i).val = (i.val + c.val) % r := by
        simp only [w, Equiv.symm_symm, Equiv.coe_addRight]
        exact Fin.val_add i c
      rw [this]
      exact Nat.mod_add_div _ _
    exact_mod_cast e
  let v : Fin r → ℤ := fun i => d i + n₀ / (r : ℤ) + (((i.val + c.val) / r : ℕ) : ℤ)
  have heq : ∀ i, (r : ℚ) * v i = r * μ i + i.val - (w.symm i).val := by
    intro i
    have a := hw i
    have b := hμ i
    simp only [v, Int.cast_add, Int.cast_natCast]
    linear_combination a - b + hc
  refine ⟨w, v, ?_, ?_⟩
  · have hS : (r : ℚ) * ∑ i, (v i : ℚ) = 0 := by
      rw [Finset.mul_sum]
      simp_rw [heq]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      have := Equiv.sum_comp w.symm (fun i : Fin r => ((i.val : ℕ) : ℚ))
      rw [this]
      ring
    have : ((∑ i, v i : ℤ) : ℚ) = 0 := by
      push_cast
      exact (mul_eq_zero.mp hS).resolve_left hrq
    exact_mod_cast this
  · intro i
    unfold OMA.S_arxiv_2207_03685.weylVector
    linear_combination -(heq i)
