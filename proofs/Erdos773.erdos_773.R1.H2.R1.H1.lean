import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1

/-!
Bridge from the integer-power form to the real-exponent form of the dyadic Sidon bound.
Given `ε > 0`, pick an integer `m ≥ 2` with `1 / m ≤ ε`. The premise gives
`(2^k)^(m-1) ≤ |A|^m`; taking `m`-th roots yields `(2^k)^(1 - 1/m) ≤ |A|`, and since
`2^k ≥ 1` and `1 - ε ≤ 1 - 1/m`, also `(2^k)^(1 - ε) ≤ |A|`.
-/

namespace OMAErdos773H2R1H1

open Filter

lemma root_bound (x c m : ℕ) (hm : 2 ≤ m) (hx : 1 ≤ x) (h : x ^ (m - 1) ≤ c ^ m)
    (ε : ℝ) (hε : 1 / (m : ℝ) ≤ ε) : (x : ℝ) ^ (1 - ε) ≤ (c : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hstep1 : (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (1 - 1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hpow : ((x : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m = (x : ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring
  have hR : ((x : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m ≤ (c : ℝ) ^ m := by
    rw [hpow]; exact_mod_cast h
  have hstep2 : (x : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (c : ℝ) :=
    (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx0 _) (Nat.cast_nonneg c) (by omega)).mp hR
  exact hstep1.trans hstep2

end OMAErdos773H2R1H1

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  intro hnat ε hε
  set m : ℕ := max 2 ⌈1 / ε⌉₊ with hmdef
  have hm : 2 ≤ m := le_max_left _ _
  have hmε : 1 / (m : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈1 / ε⌉₊)
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [div_le_iff₀ hmpos]
    rw [div_le_iff₀ hε] at hceil
    linarith
  obtain ⟨K, hK⟩ := hnat m hm
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hAsub, hAcard, hAsid⟩ := hK k hk
  refine ⟨A, hAsub, ?_, hAsid⟩
  exact OMAErdos773H2R1H1.root_bound (2 ^ k) A.card m hm (Nat.one_le_two_pow) hAcard ε hmε
