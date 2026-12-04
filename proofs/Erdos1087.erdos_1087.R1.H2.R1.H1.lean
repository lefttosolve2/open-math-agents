import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

-- Reduction Erdos1087.erdos_1087.R1.H2.R1 of step Erdos1087.erdos_1087.R1.H2
-- (credit: @Oceanswave)

/-!
# Step `Erdos1087.erdos_1087.R1.H2.R1.H1`: from integer power bounds to the real `ε` bound

For every `ε > 0`, choose an integer `m ≥ 3` with `1 / m ≤ ε`.  The integer hypothesis
at `m` gives `(f n)^m ≤ C * n^(3*m+1)` eventually.  Taking `m`-th roots over `ℝ` yields
`f n ≤ C^(1/m) * n^(3+1/m) ≤ C * n^(3+ε)` for `n ≥ 1`.  This discharges the
analytic bridge `H1` of the merged reduction `R1.H2.R1`, leaving exactly its integer-power
hypothesis `H2` as the remaining input needed to obtain the small-`ε` asymptotic bound.
-/

namespace OMA.Erdos1087BridgeA6

open Filter Asymptotics Erdos1087

/-- The step statement, copied verbatim from
`reductions/Erdos1087.erdos_1087.R1.H2.R1.lean`. -/
def H1 : Prop :=
  (∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    (f n) ^ m ≤ C * n ^ (3 * m + 1)) →
  (
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)
  )

/-- The bridge: eventual integer power bounds for every `m ≥ 3` imply the real `ε` bound. -/
theorem bridge
    (h : ∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →
      (f n) ^ m ≤ C * n ^ (3 * m + 1))
    (ε : ℝ) (hε : 0 < ε) (_hεhalf : ε < 1 / 2) :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε) := by
  classical
  -- Choose `k ≥ 1` with `1 / k ≤ ε`, and put `m = k + 3 ≥ 3`.
  set k : ℕ := ⌈ε⁻¹⌉₊ with hk
  have hkpos_real : (0 : ℝ) < (k : ℝ) := by
    dsimp [k]
    exact lt_of_lt_of_le (inv_pos.2 hε) (Nat.le_ceil _)
  have hkε : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkpos_real]
    have h2 : ε * ε⁻¹ ≤ ε * (k : ℝ) := by
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at h2
  set m : ℕ := k + 3 with hm
  have hm3 : 3 ≤ m := by omega
  have hkm : k ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hmε : (1 : ℝ) / (m : ℝ) ≤ ε := by
    exact (one_div_le_one_div_of_le hkpos_real (by exact_mod_cast hkm)).trans hkε
  -- Extract the integer bound at this `m`.
  obtain ⟨C, N, hC, hbound⟩ := h m hm3
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hm_inv_le_one : (1 : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hmpos]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    simpa using hm1
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  refine eventually_atTop.2 ⟨max N 1, ?_⟩
  intro n hn
  obtain ⟨hnN, hn1_nat⟩ : N ≤ n ∧ 1 ≤ n :=
    ⟨le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have hF0 : (0 : ℝ) ≤ (f n : ℝ) := by positivity
  -- Cast the integer inequality to `ℝ`.
  have hcast : (f n : ℝ) ^ m ≤ (C : ℝ) * (n : ℝ) ^ (3 * m + 1) := by
    exact_mod_cast hbound n hnN
  -- Take the `(1/m)`-th real power of both sides.
  have hroot :
      ((f n : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) ≤
        ((C : ℝ) * (n : ℝ) ^ (3 * m + 1)) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hcast (by positivity)
  have hleft : ((f n : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = (f n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF0]
    have hone : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
    rw [hone, Real.rpow_one]
  have hright :
      ((C : ℝ) * (n : ℝ) ^ (3 * m + 1)) ^ ((1 : ℝ) / (m : ℝ)) =
        (C : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (n : ℝ) ^ (3 + (1 : ℝ) / (m : ℝ)) := by
    rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    congr 2
    push_cast
    field_simp
  have hFroot : (f n : ℝ) ≤
      (C : ℝ) ^ ((1 : ℝ) / (m : ℝ)) * (n : ℝ) ^ (3 + (1 : ℝ) / (m : ℝ)) := by
    calc
      (f n : ℝ) = ((f n : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) := hleft.symm
      _ ≤ ((C : ℝ) * (n : ℝ) ^ (3 * m + 1)) ^ ((1 : ℝ) / (m : ℝ)) := hroot
      _ = _ := hright
  have hCroot : (C : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ (C : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hC1 hm_inv_le_one
  have hnpow : (n : ℝ) ^ (3 + (1 : ℝ) / (m : ℝ)) ≤ (n : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hfinal : (f n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (3 + ε) :=
    hFroot.trans (mul_le_mul hCroot hnpow (Real.rpow_nonneg hn0 _) hC0)
  simpa [Real.norm_eq_abs, abs_of_nonneg hF0,
    abs_of_nonneg (Real.rpow_nonneg hn0 (3 + ε))] using hfinal

end OMA.Erdos1087BridgeA6

open OMA.Erdos1087BridgeA6 in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h ε hε hεhalf
  exact OMA.Erdos1087BridgeA6.bridge h ε hε hεhalf