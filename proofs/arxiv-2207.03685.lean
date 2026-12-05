import OMAStatements.S_arxiv_2207_03685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hint
  have hne : NeZero r := ⟨by omega⟩
  have hr0 : (r : ℚ) ≠ 0 := by
    have : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    exact ne_of_gt this
  choose a ha using hint
  let i0 : Fin r := ⟨0, by omega⟩
  -- r * μ i0 is an integer c0
  have hc0 : ((∑ j, a i0 j : ℤ) : ℚ) = r * μ i0 := by
    push_cast
    have h : ∑ j, (a i0 j : ℚ) = ∑ j, (μ i0 - μ j) :=
      Finset.sum_congr rfl (fun j _ => (ha i0 j).symm)
    rw [h, Finset.sum_sub_distrib, hsum]
    simp
  obtain ⟨c0, hc0'⟩ : ∃ c0 : ℤ, (c0 : ℚ) = r * μ i0 := ⟨_, hc0⟩
  -- write c0 = k + r * m with k a natural number
  have hkm : ((c0 % (r : ℤ)).toNat : ℤ) + (r : ℤ) * (c0 / (r : ℤ)) = c0 := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (by omega : r ≠ 0)))]
    exact Int.emod_add_mul_ediv c0 r
  obtain ⟨k, m, hkm'⟩ : ∃ (k : ℕ) (m : ℤ), (k : ℤ) + (r : ℤ) * m = c0 := ⟨_, _, hkm⟩
  -- the cyclic shift by k
  let σ : Equiv.Perm (Fin r) := Equiv.addRight (⟨k % r, Nat.mod_lt _ (by omega)⟩ : Fin r)
  have hσ : ∀ i : Fin r, (σ i).val + r * ((i.val + k) / r) = i.val + k := by
    intro i
    have h1 : (σ i).val = (i.val + k) % r := by
      show (i + (⟨k % r, Nat.mod_lt _ (by omega)⟩ : Fin r)).val = _
      rw [Fin.val_add, Nat.add_mod_mod]
    rw [h1]
    exact Nat.mod_add_div (i.val + k) r
  obtain ⟨q, hq⟩ : ∃ q : Fin r → ℕ, ∀ i : Fin r, (σ i).val + r * q i = i.val + k :=
    ⟨_, hσ⟩
  have key : ∀ i : Fin r, (r : ℚ) * μ i + (i.val : ℚ) - ((σ i).val : ℚ)
      = (r : ℚ) * ((a i i0 + m + (q i : ℤ) : ℤ) : ℚ) := by
    intro i
    have h1 := ha i i0
    have h2 : (k : ℚ) + (r : ℚ) * (m : ℚ) = (c0 : ℚ) := by exact_mod_cast hkm'
    have h3 : ((σ i).val : ℚ) + (r : ℚ) * (q i : ℚ) = (i.val : ℚ) + (k : ℚ) := by
      exact_mod_cast hq i
    push_cast
    linear_combination (r : ℚ) * h1 - hc0' - h2 - h3
  refine ⟨σ.symm, fun i => a i i0 + m + (q i : ℤ), ?_, ?_⟩
  · have h1 : (r : ℚ) * ((∑ i : Fin r, (a i i0 + m + (q i : ℤ)) : ℤ) : ℚ) = 0 := by
      rw [Int.cast_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun i _ => (key i).symm)]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
        Equiv.sum_comp σ (fun i => ((i.val : ℕ) : ℚ))]
      ring
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hr0
    · exact_mod_cast h
  · intro i
    rw [Equiv.symm_symm]
    have h := key i
    simp only [OMA.S_arxiv_2207_03685.weylVector]
    linear_combination h
