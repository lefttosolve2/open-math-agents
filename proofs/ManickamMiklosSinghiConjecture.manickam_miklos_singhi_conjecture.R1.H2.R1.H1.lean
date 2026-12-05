import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

/-!
Bridge: the sorted, unit-`ℓ₁` case implies the general open-core statement.
The count of nonnegative `k`-sets is unchanged by permuting coordinates (we sort with
`Tuple.sort`) and by scaling with a positive constant (we divide by `∑ |x v|`).
The zero vector is handled directly: every `k`-set counts and `C(n-1,k-1) ≤ C(n,k)`.
-/

namespace MMSBridgeH1

open Finset ManickamMiklosSinghiConjecture

lemma count_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    nonnegSubsetCount n k (x ∘ σ) = nonnegSubsetCount n k x := by
  classical
  unfold nonnegSubsetCount
  apply Finset.card_bij (fun s _ => s.map σ.toEmbedding)
  · intro s hs
    simp only [mem_filter, mem_powersetCard] at hs ⊢
    refine ⟨⟨subset_univ _, by simp [hs.1.2]⟩, ?_⟩
    simpa [sum_map] using hs.2
  · intro a _ b _ h
    exact Finset.map_injective _ h
  · intro t ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [mem_filter, mem_powersetCard] at ht ⊢
      refine ⟨⟨subset_univ _, by simp [ht.1.2]⟩, ?_⟩
      simpa [sum_map] using ht.2
    · rw [map_map]
      ext v
      simp

lemma count_smul (n k : ℕ) (x : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    nonnegSubsetCount n k (fun v => c * x v) = nonnegSubsetCount n k x := by
  classical
  unfold nonnegSubsetCount
  congr 1
  apply filter_congr
  intro s _
  rw [← mul_sum]
  exact mul_nonneg_iff_of_pos_left hc

lemma choose_le (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n - 1).choose (k - 1) ≤ n.choose k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [Nat.choose_succ_succ]

end MMSBridgeH1

open Finset ManickamMiklosSinghiConjecture MMSBridgeH1 in
theorem OMA.solution : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro h n k hk hn hn' hd x hx
  set S := ∑ v, |x v| with hS
  rcases (show 0 ≤ S from sum_nonneg (fun v _ => abs_nonneg _)).eq_or_lt with h0 | hpos
  · have hz : ∀ v, x v = 0 := by
      intro v
      have := (sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg (x v))).mp h0.symm v (mem_univ _)
      exact abs_eq_zero.mp this
    have hc : nonnegSubsetCount n k x = n.choose k := by
      unfold nonnegSubsetCount
      rw [filter_true_of_mem (fun s _ => by simp [hz])]
      simp
    rw [hc]
    exact choose_le n k (by omega) (by omega)
  · let y : Fin n → ℝ := fun v => S⁻¹ * x v
    let σ := Tuple.sort y
    have hy := count_smul n k x S⁻¹ (inv_pos.mpr hpos)
    have hp := count_perm n k y σ
    rw [← hy, ← hp]
    apply h n k hk hn hn' hd (y ∘ σ) (Tuple.monotone_sort y)
    · rw [show (∑ v, (y ∘ σ) v) = ∑ v, y v from Equiv.sum_comp σ y]
      simp [y, ← mul_sum, hx]
    · rw [show (∑ v, |(y ∘ σ) v|) = ∑ v, |y v| from Equiv.sum_comp σ (fun v => |y v|)]
      simp only [y, abs_mul, abs_inv, abs_of_pos hpos, ← mul_sum, ← hS]
      exact inv_mul_cancel₀ hpos.ne'
