import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1

-- Step Erdos425.erdos_425.parts.ii.R1.H1: hypothesis H1 of reduction Erdos425.erdos_425.parts.ii.R1
-- Take the (2r)-th root: d^(2r) <= K n^(r+1) gives d <= K^(1/(2r)) n^((r+1)/(2r)), with d = |A| - pi(n); C = K^(1/(2r)) + 1.

open Filter
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R1.H1 := by
  intro hH r hr
  obtain ⟨K, N, hK⟩ := hH r hr
  have hr0 : (2 * r : ℕ) ≠ 0 := by omega
  set e : ℝ := ((2 * r : ℕ) : ℝ)⁻¹ with he
  refine ⟨(K : ℝ) ^ e + 1, by positivity, Filter.eventually_atTop.mpr ⟨N, fun n hn A hA hAd => ?_⟩⟩
  have hb := hK n hn A hA hAd
  set d := A.card - Nat.primeCounting n with hd
  have hcast : (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + (d : ℝ) := by
    have : A.card ≤ Nat.primeCounting n + d := by omega
    exact_mod_cast this
  have hpow : (d : ℝ) ^ (2 * r) ≤ (K : ℝ) * (n : ℝ) ^ (r + 1) := by exact_mod_cast hb
  have hroot : (d : ℝ) ≤ ((K : ℝ) * (n : ℝ) ^ (r + 1)) ^ e := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by rw [he]; positivity : (0 : ℝ) ≤ e)
    rwa [he, Real.pow_rpow_inv_natCast (by positivity) hr0] at h1
  have hsplit : ((K : ℝ) * (n : ℝ) ^ (r + 1)) ^ e = (K : ℝ) ^ e * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), he]
    congr 1
    push_cast
    rw [div_eq_mul_inv]
  have hnn : 0 ≤ (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by positivity
  calc (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) + (d : ℝ) := hcast
    _ ≤ (Nat.primeCounting n : ℝ) + (K : ℝ) ^ e * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
        rw [← hsplit]; linarith
    _ ≤ (Nat.primeCounting n : ℝ) + ((K : ℝ) ^ e + 1) * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r)) := by
        nlinarith
