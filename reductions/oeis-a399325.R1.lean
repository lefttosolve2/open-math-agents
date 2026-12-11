import OMAStatements.S_oeis_a399325

import Mathlib

/-!
The predicted exponent has an interior root by two strict endpoint tests.
At each dyadic cutoff, the exact counting function is attained at a finite
trajectory horizon. This gives separate finite-count upper and lower problems:
the upper estimate must hold for every horizon, and the lower estimate may
choose one horizon at each cutoff. Monotonicity fills the gaps between cutoffs.
-/

namespace OMA.R_oeis_a399325_R1

open OMA.S_oeis_a399325 Filter

/-- Every finite horizon obeys the upper bound at every sufficiently large dyadic cutoff. -/
def H1 : Prop := ∀ c : ℝ, 0 < c → c < 1 → 1 + (7 : ℝ) ^ (c - 1) = (2 : ℝ) ^ c →
  ∀ u : ℝ, c < u → ∃ K : ℕ, ∀ k ≥ K, ∀ t : ℕ,
    (((Finset.Icc 1 (2 ^ k)).filter (fun n => n % 2 = 1 ∧
      ∃ i : Fin (t + 1), (step^[i.val]) n = 1)).card : ℝ) ≤ (2 : ℝ) ^ (u * (k : ℝ))

/-- At every sufficiently large dyadic cutoff, a finite horizon witnesses the lower bound. -/
def H2 : Prop := ∀ c : ℝ, 0 < c → c < 1 → 1 + (7 : ℝ) ^ (c - 1) = (2 : ℝ) ^ c →
  ∀ l : ℝ, 0 < l → l < c → ∃ K : ℕ, ∀ k ≥ K, ∃ t : ℕ,
    (2 : ℝ) ^ (l * (k : ℝ)) ≤ (((Finset.Icc 1 (2 ^ k)).filter (fun n => n % 2 = 1 ∧
      ∃ i : Fin (t + 1), (step^[i.val]) n = 1)).card : ℝ)

section

private theorem root_exists : ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    1 + (7 : ℝ) ^ (c - 1) = (2 : ℝ) ^ c := by
  let f : ℝ → ℝ := fun c => 1 + (7 : ℝ) ^ (c - 1) - (2 : ℝ) ^ c
  have hf : Continuous f :=
    (continuous_const.add ((Real.continuous_const_rpow (by norm_num : (7 : ℝ) ≠ 0)).comp
      (continuous_id.sub continuous_const))).sub (Real.continuous_const_rpow (by norm_num))
  have hzero : 0 < f 0 := by
    norm_num [f, Real.rpow_zero, Real.rpow_neg_one]
  have hhalf : f (1 / 2) < 0 := by
    change 1 + (7 : ℝ) ^ ((1 / 2 : ℝ) - 1) - (2 : ℝ) ^ (1 / 2 : ℝ) < 0
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h₂ : (7 / 5 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h₇ : (5 / 2 : ℝ) < Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hinv : (Real.sqrt 7)⁻¹ < (2 / 5 : ℝ) := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity : 0 < Real.sqrt 7)]
      linarith
    linarith
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (f := f)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) hf.continuousOn ⟨hhalf.le, hzero.le⟩
  have hc0 : 0 < c := lt_of_le_of_ne hc.1 (fun h => hzero.ne' (h ▸ hfc))
  have hc1 : c < 1 := hc.2.trans_lt (by norm_num)
  exact ⟨c, hc0, hc1, sub_eq_zero.mp hfc⟩

private theorem finite_count_le (X t : ℕ) :
    ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧
      ∃ i : Fin (t + 1), (step^[i.val]) n = 1)).card ≤ count X := by
  classical
  unfold count
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hX, ho, i, hi⟩
  exact Finset.mem_filter.mpr ⟨hX, ho, i.val, hi⟩

private theorem finite_count_attained (X : ℕ) : ∃ t : ℕ,
    ((Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧
      ∃ i : Fin (t + 1), (step^[i.val]) n = 1)).card = count X := by
  classical
  let S := (Finset.Icc 1 X).filter (fun n => n % 2 = 1 ∧ ReachesOne n)
  let witness (n : ℕ) := if h : ReachesOne n then Nat.find h else 0
  refine ⟨S.sup witness, le_antisymm (finite_count_le X _) ?_⟩
  change S.card ≤ _
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hX, ho, hr⟩
  have hle : witness n ≤ S.sup witness := Finset.le_sup hn
  have hfind : witness n = Nat.find hr := by simp [witness, hr]
  rw [hfind] at hle
  exact Finset.mem_filter.mpr ⟨hX, ho, ⟨Nat.find hr, Nat.lt_succ_of_le hle⟩, Nat.find_spec hr⟩

private theorem count_mono : Monotone count := by
  classical
  intro X Y hXY
  unfold count
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨h, hp⟩
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans hXY⟩, hp⟩

private theorem count_pos {X : ℕ} (hX : 1 ≤ X) : 0 < count X := by
  classical
  unfold count
  apply Finset.card_pos.mpr
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, rfl, ?_⟩⟩
  exact ⟨0, rfl⟩

private theorem log_cutoff {N X : ℕ} (hN : 1 ≤ N) (hX : 2 ^ N ≤ X) :
    let k := Nat.log 2 X
    N ≤ k ∧ 2 ^ k ≤ X ∧ X ≤ 2 ^ (k + 1) ∧
      0 < Real.log (X : ℝ) ∧ (k : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) ∧
      Real.log (X : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
  dsimp only
  have htwo : 2 ≤ X := (Nat.pow_le_pow_right (by decide : 0 < 2) hN).trans hX
  have hlo := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hhi := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  have hloR : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by exact_mod_cast hlo
  have hhiR : (X : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 X + 1) := by exact_mod_cast hhi
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  refine ⟨Nat.le_log_of_pow_le (by decide) hX, hlo, hhi, Real.log_pos hX1, ?_, ?_⟩
  · simpa only [Real.log_pow] using Real.log_le_log (by positivity) hloR
  · simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using Real.log_le_log hXp hhiR

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399325.main := by
  intro upper lower
  obtain ⟨c, hc0, hc1, hce⟩ := root_exists
  refine ⟨c, hc0, hc1, hce, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    let b := max a 0
    let l := (b + c) / 2
    have hb0 : 0 ≤ b := le_max_right _ _
    have hbc : b < c := max_lt ha hc0
    have hbl : b < l := by dsimp [l]; linarith
    have hl0 : 0 < l := hb0.trans_lt hbl
    have hlc : l < c := by dsimp [l]; linarith
    obtain ⟨K, hK⟩ := lower c hc0 hc1 hce l hl0 hlc
    obtain ⟨M, hM⟩ := exists_nat_gt (b / (l - b))
    let N := max 1 (max K M)
    filter_upwards [eventually_ge_atTop (2 ^ N)] with X hX
    obtain ⟨hNk, hkX, _, hlogX, _, hloghi⟩ := log_cutoff (le_max_left _ _) hX
    let k := Nat.log 2 X
    have hKk : K ≤ k := (le_max_left K M).trans ((le_max_right 1 (max K M)).trans hNk)
    have hMk : M ≤ k := (le_max_right K M).trans ((le_max_right 1 (max K M)).trans hNk)
    obtain ⟨t, ht⟩ := hK k hKk
    have hcount : (2 : ℝ) ^ (l * (k : ℝ)) ≤ (count X : ℝ) :=
      ht.trans (by exact_mod_cast (finite_count_le (2 ^ k) t).trans (count_mono hkX))
    have hlog := Real.log_le_log (by positivity) hcount
    rw [Real.log_rpow (by norm_num)] at hlog
    have hkM : b / (l - b) < (k : ℝ) := hM.trans_le (by exact_mod_cast hMk)
    have hcross := (div_lt_iff₀ (sub_pos.mpr hbl)).mp hkM
    have hcoef : b * ((k : ℝ) + 1) < l * (k : ℝ) := by nlinarith only [hcross]
    apply (le_max_left a 0).trans_lt
    apply (lt_div_iff₀ hlogX).mpr
    calc
      b * Real.log (X : ℝ) ≤ b * (((k : ℝ) + 1) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hloghi hb0
      _ = (b * ((k : ℝ) + 1)) * Real.log 2 := (mul_assoc _ _ _).symm
      _ < (l * (k : ℝ)) * Real.log 2 := mul_lt_mul_of_pos_right hcoef (Real.log_pos (by norm_num))
      _ ≤ Real.log (count X : ℝ) := hlog
  · intro b hb
    let u := (c + b) / 2
    have hcu : c < u := by dsimp [u]; linarith
    have hub : u < b := by dsimp [u]; linarith
    have hb0 : 0 ≤ b := (hc0.trans hb).le
    obtain ⟨K, hK⟩ := upper c hc0 hc1 hce u hcu
    obtain ⟨M, hM⟩ := exists_nat_gt (u / (b - u))
    let N := max 1 (max K M)
    filter_upwards [eventually_ge_atTop (2 ^ N)] with X hX
    obtain ⟨hNk, _, hXk, hlogX, hloglo, _⟩ := log_cutoff (le_max_left _ _) hX
    let k := Nat.log 2 X
    have hKk : K ≤ k + 1 := (le_max_left K M).trans ((le_max_right 1 (max K M)).trans
      (hNk.trans (Nat.le_succ k)))
    have hMk : M ≤ k := (le_max_right K M).trans ((le_max_right 1 (max K M)).trans hNk)
    obtain ⟨t, ht⟩ := finite_count_attained (2 ^ (k + 1))
    have hcount : (count X : ℝ) ≤ (2 : ℝ) ^ (u * ((k + 1 : ℕ) : ℝ)) := by
      have hcX : (count X : ℝ) ≤ (count (2 ^ (k + 1)) : ℝ) := by exact_mod_cast count_mono hXk
      exact hcX.trans (by simpa only [ht] using hK (k + 1) hKk t)
    have hX1 : 1 ≤ X := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hX
    have hcXp : 0 < (count X : ℝ) := by exact_mod_cast count_pos hX1
    have hlog := Real.log_le_log hcXp hcount
    rw [Real.log_rpow (by norm_num), Nat.cast_add, Nat.cast_one] at hlog
    have hkM : u / (b - u) < (k : ℝ) := hM.trans_le (by exact_mod_cast hMk)
    have hcross := (div_lt_iff₀ (sub_pos.mpr hub)).mp hkM
    have hcoef : u * ((k : ℝ) + 1) < b * (k : ℝ) := by nlinarith only [hcross]
    apply (div_lt_iff₀ hlogX).mpr
    calc
      Real.log (count X : ℝ) ≤ (u * ((k : ℝ) + 1)) * Real.log 2 := hlog
      _ < (b * (k : ℝ)) * Real.log 2 := mul_lt_mul_of_pos_right hcoef (Real.log_pos (by norm_num))
      _ = b * ((k : ℝ) * Real.log 2) := mul_assoc _ _ _
      _ ≤ b * Real.log (X : ℝ) := mul_le_mul_of_nonneg_left hloglo hb0

end OMA.R_oeis_a399325_R1
