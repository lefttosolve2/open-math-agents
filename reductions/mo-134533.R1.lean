import OMAStatements.S_mo_134533

/-!
# Harmonic rounding via exact threshold intervals

The midpoint comparison is proved by a logarithm series bound. The remaining condition
uses the rational harmonic number itself as the upper endpoint of the interval.
The interval perspective comes from the discussion at https://mathoverflow.net/questions/134533.
-/

namespace OMA.R_mo_134533_R1

open Filter Real Topology OMA.S_mo_134533

/-- The explicit lower interval above the logarithmic midpoint contains no natural number. -/
def H1 : Prop :=
  ∀ n k : ℕ, log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant ≤ (n : ℝ) →
    log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * ((k : ℝ) + 1) ^ 2) ≤ (n : ℝ)

/-- Above the explicit lower interval, the exact harmonic sum is already below the threshold. -/
def H2 : Prop :=
  ∀ n k : ℕ,
    log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * ((k : ℝ) + 1) ^ 2) ≤ (n : ℝ) →
    (harmonic k : ℝ) ≤ (n : ℝ)

private theorem log_midpoint_increment (x : ℝ) (hx : 1 ≤ x) :
    1 / x + 1 / (12 * x ^ 3) ≤ log (x + 1 / 2) - log (x - 1 / 2) := by
  let u : ℝ := 1 / (2 * x)
  have hx₀ : 0 < x := by linarith
  have hu₀ : 0 < u := by dsimp [u]; positivity
  have hu₁ : u < 1 := by
    dsimp [u]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hratio : (1 + u) / (1 - u) = (x + 1 / 2) / (x - 1 / 2) := by
    dsimp [u]
    field_simp [hx₀.ne', show x - 1 / 2 ≠ 0 by linarith,
      show 2 * x - 1 ≠ 0 by linarith]
  have hseries := sum_range_le_log_div hu₀.le hu₁ 2
  norm_num [Finset.sum_range_succ] at hseries
  rw [hratio, log_div (by positivity) (by linarith)] at hseries
  have hu₂ : 2 * u = 1 / x := by dsimp [u]; ring
  have hu₃ : 2 * (u ^ 3 / 3) = 1 / (12 * x ^ 3) := by dsimp [u]; ring
  linarith

/-- The harmonic number exceeds the midpoint logarithm by an explicit correction to γ. -/
theorem harmonic_midpoint_lower (k : ℕ) :
    log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * ((k : ℝ) + 1) ^ 2) <
      (harmonic k : ℝ) := by
  let f (j : ℕ) : ℝ := (harmonic j : ℝ) - log ((j : ℝ) + 1 / 2) - 1 / (24 * ((j : ℝ) + 1) ^ 2)
  have hshift : Tendsto (fun j : ℕ => log ((j : ℝ) + 1 / 2) - log (j : ℝ)) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log (1 / 2)).comp tendsto_natCast_atTop_atTop
  have hdecay : Tendsto (fun j : ℕ => 1 / (24 * ((j : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have hr : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [one_div, mul_inv_rev, inv_pow, div_eq_mul_inv, mul_comm] using (hr.pow 2).div_const 24
  have hlim : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    have h := (tendsto_harmonic_sub_log.sub hshift).sub hdecay
    simpa [f, sub_sub_sub_cancel_right] using h
  have hanti : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro j
    let x : ℝ := (j : ℝ) + 1
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx₀ : 0 < x := by linarith
    have hstep := log_midpoint_increment x hx
    have hdiff : 1 / (24 * x ^ 2) - 1 / (24 * (x + 1) ^ 2) < 1 / (12 * x ^ 3) := by
      have he : 1 / (12 * x ^ 3) - (1 / (24 * x ^ 2) - 1 / (24 * (x + 1) ^ 2)) =
          (3 * x + 2) / (24 * x ^ 3 * (x + 1) ^ 2) := by
        field_simp [hx₀.ne', show x + 1 ≠ 0 by linarith]
        ring
      have hp : 0 < (3 * x + 2) / (24 * x ^ 3 * (x + 1) ^ 2) := by positivity
      rwa [← he, sub_pos] at hp
    dsimp [x] at hstep hdiff
    rw [show (j : ℝ) + 1 - 1 / 2 = (j : ℝ) + 1 / 2 by ring] at hstep
    dsimp [f]
    rw [harmonic_succ]
    push_cast
    rw [← one_div]
    linarith
  have hk := (hanti.antitone.le_of_tendsto hlim (k + 1)).trans_lt (hanti (Nat.lt_succ_self k))
  dsimp [f] at hk
  linarith

private theorem harmonic_real_sum (k : ℕ) :
    (harmonic k : ℝ) = ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / i := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

private theorem threshold_le_iff (n k : ℕ) : a n ≤ k ↔ (n : ℝ) < (harmonic k : ℝ) := by
  let s := {j : ℕ | (n : ℝ) < (harmonic j : ℝ)}
  have hs : s.Nonempty := by
    let j := ⌊exp (n : ℝ)⌋₊ + 1
    have hj : exp (n : ℝ) < (j : ℝ) := by
      simpa [j] using Nat.lt_floor_add_one (exp (n : ℝ))
    have hlog := (lt_log_iff_exp_lt (by positivity : 0 < (j : ℝ))).2 hj
    have hbound := log_add_one_le_harmonic j
    have hmono := log_le_log (show 0 < (j : ℝ) by positivity)
      (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by push_cast; linarith)
    exact ⟨j, hlog.trans_le (hmono.trans hbound)⟩
  have ha : a n = sInf s := by
    unfold a s
    simp_rw [← harmonic_real_sum]
  have hmono : Monotone (fun j : ℕ => (harmonic j : ℝ)) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [harmonic_succ]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  rw [ha]
  exact ⟨fun hk => (show (n : ℝ) < (harmonic (sInf s) : ℝ) from csInf_mem hs).trans_le (hmono hk),
    fun hk => Nat.sInf_le (show k ∈ s from hk)⟩

private theorem rounded_le_iff (n k : ℕ) :
    round (exp ((n : ℝ) - eulerMascheroniConstant)) ≤ (k : ℤ) ↔
      (n : ℝ) < log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant := by
  rw [round_eq, ← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  have hmid : (n : ℝ) - eulerMascheroniConstant < log ((k : ℝ) + 1 / 2) ↔
      exp ((n : ℝ) - eulerMascheroniConstant) < (k : ℝ) + 1 / 2 :=
    lt_log_iff_exp_lt (by positivity)
  exact ⟨fun h => by linarith [hmid.mpr (by linarith : exp ((n : ℝ) - eulerMascheroniConstant) <
      (k : ℝ) + 1 / 2)], fun h => by linarith [hmid.mp (by linarith)]⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_134533.main := by
  intro interior fringe n
  let x := exp ((n : ℝ) - eulerMascheroniConstant)
  let m := ⌊x + 1 / 2⌋₊
  have hm : (m : ℤ) = round x :=
    (Int.natCast_floor_eq_floor (by positivity)).trans (round_eq x).symm
  have comparisons (k : ℕ) : a n ≤ k ↔ m ≤ k := by
    rw [threshold_le_iff, ← Nat.cast_le (α := ℤ) (m := m) (n := k), hm, rounded_le_iff]
    refine ⟨fun hk => lt_of_not_ge fun hmid => (not_le_of_gt hk) (fringe n k (interior n k hmid)), ?_⟩
    intro hmid
    exact hmid.trans ((lt_add_of_pos_right _ (by positivity)).trans (harmonic_midpoint_lower k))
  have h : a n = m := le_antisymm ((comparisons m).mpr le_rfl) ((comparisons (a n)).mp le_rfl)
  rw [h]
  exact hm

private theorem exact_condition_necessary (h : type_of% @OMA.S_mo_134533.main) :
    ∀ n k : ℕ, log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant ≤ (n : ℝ) →
      (harmonic k : ℝ) ≤ (n : ℝ) := by
  intro n k hmid
  apply le_of_not_gt
  intro hk
  have hle := (threshold_le_iff n k).mpr hk
  have hleZ : (a n : ℤ) ≤ (k : ℤ) := by exact_mod_cast hle
  rw [h n] at hleZ
  exact (not_lt_of_ge hmid) ((rounded_le_iff n k).mp hleZ)

/-- Both interval conditions are necessary for the rounding identity. -/
theorem conditions_necessary (h : type_of% @OMA.S_mo_134533.main) : H1 ∧ H2 := by
  constructor
  · intro n k hmid
    exact (harmonic_midpoint_lower k).le.trans (exact_condition_necessary h n k hmid)
  · intro n k hgap
    exact exact_condition_necessary h n k ((le_add_of_nonneg_right (by positivity)).trans hgap)

end OMA.R_mo_134533_R1
