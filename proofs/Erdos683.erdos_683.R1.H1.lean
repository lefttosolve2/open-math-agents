import OMAReductions.R_Erdos683_erdos_683_R1
import Mathlib

-- Step Erdos683.erdos_683.R1.H1: hypothesis H1 of reduction Erdos683.erdos_683.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R1.H1 := by
  rintro ⟨m, hm, H⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  rintro n k ⟨hk, hkn⟩
  have h2k : 2 * k ≤ n := by
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hkn
    omega
  have hle : ∀ p : ℕ, p.Prime → p ∣ n.choose k → (p : ℝ) ≤ (Erdos683.P n k : ℝ) := by
    intro p hp hd
    have hne : n.choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hmem : p ∈ (n.choose k).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hne⟩
    have : p ≤ Erdos683.P n k := by
      unfold Erdos683.P
      exact Finset.le_sup (f := id) hmem
    exact_mod_cast this
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1' : k = 1 := by omega
    subst hk1'
    have hn1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime hn1
    have hd : n.minFac ∣ n.choose 1 := by rw [Nat.choose_one_right]; exact Nat.minFac_dvd n
    have h1 := hle _ hp hd
    have h2 : (1 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hp.one_lt.le
    have h3 : min ((n - 1 + 1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) ^ (1 + 1 / (m : ℝ))) ≤ 1 := by
      apply min_le_of_right_le
      simp
    linarith
  · obtain ⟨p, hp, hd, hor⟩ := H n k hk2 h2k
    have h1 := hle p hp hd
    rcases hor with h | h
    · have : ((n - k + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      have := min_le_left ((n - k + 1 : ℕ) : ℝ) ((k : ℝ) ^ (1 + 1 / (m : ℝ)))
      linarith
    · have hx0 : (0 : ℝ) ≤ (k : ℝ) ^ (1 + 1 / (m : ℝ)) := by positivity
      have hpow : ((k : ℝ) ^ (1 + 1 / (m : ℝ))) ^ m = (k : ℝ) ^ (m + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have : (1 + 1 / (m : ℝ)) * (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by
          field_simp
          push_cast
          ring
        rw [this, Real.rpow_natCast]
      have hkp : ((k : ℝ)) ^ (m + 1) ≤ (p : ℝ) ^ m := by exact_mod_cast h
      have hxp : (k : ℝ) ^ (1 + 1 / (m : ℝ)) ≤ (p : ℝ) := by
        have : ((k : ℝ) ^ (1 + 1 / (m : ℝ))) ^ m ≤ (p : ℝ) ^ m := by rw [hpow]; exact hkp
        exact (pow_le_pow_iff_left₀ hx0 (by positivity) (by omega)).mp this
      have := min_le_right ((n - k + 1 : ℕ) : ℝ) ((k : ℝ) ^ (1 + 1 / (m : ℝ)))
      linarith
