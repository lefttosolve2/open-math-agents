import OMAReductions.R_oeis_a087791_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a087791_R1.H2 := by
  intro Q _ hQ
  obtain ⟨C, hCpos, hC⟩ := hQ.exists_pos
  rw [IsBigOWith] at hC
  -- Q is infinite
  have hinf : (Set.ofPred Q).Infinite := by
    intro hfin
    set c : ℝ := ((hfin.toFinset.card : ℕ) : ℝ) with hcdef
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    obtain ⟨N, hN, hNK⟩ := (hC.and (eventually_ge_atTop ⌈(2 * C + 2 * c + 2) ^ 2⌉₊)).exists
    have hcount : (Nat.count Q N : ℝ) ≤ c := by rw [hcdef]; exact_mod_cast Nat.count_le_card hfin N
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hN
    have hab := (abs_le.mp hN).1
    set s := Real.sqrt (N : ℝ) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s * s = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hK : (2 * C + 2 * c + 2) ≤ s := by
      rw [hs]
      apply Real.le_sqrt_of_sq_le
      have := Nat.le_ceil ((2 * C + 2 * c + 2) ^ 2)
      have h2 : ((⌈(2 * C + 2 * c + 2) ^ 2⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNK
      linarith
    nlinarith
  have hcnt : ∀ n, Nat.count Q (Nat.nth Q n) = n := Nat.count_nth_of_infinite hinf
  have hmono : StrictMono (Nat.nth Q) := Nat.nth_strictMono hinf
  have htend : Tendsto (Nat.nth Q) atTop atTop := hmono.tendsto_atTop
  have hC' := htend.eventually hC
  have hbig := htend.eventually (eventually_ge_atTop ⌈(4 * C) ^ 2⌉₊)
  refine IsBigO.of_bound (4 * C) ?_
  filter_upwards [hC', hbig] with n h1 h2
  rw [hcnt] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1 ⊢
  set m : ℝ := (Nat.nth Q n : ℝ) with hmdef
  set s := Real.sqrt m with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hK : 4 * C ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    have := Nat.le_ceil ((4 * C) ^ 2)
    have h2' : ((⌈(4 * C) ^ 2⌉₊ : ℕ) : ℝ) ≤ m := by rw [hmdef]; exact_mod_cast h2
    linarith
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- m ≤ 4 n
  have hKs : 4 * C * s ≤ m := by nlinarith [mul_le_mul_of_nonneg_right hK hs0]
  have hm4 : m ≤ 4 * n := by nlinarith
  have hsn : s ≤ 2 * Real.sqrt (n : ℝ) := by
    rw [hs, show (2 : ℝ) * Real.sqrt n = Real.sqrt (4 * n) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt hm4
  have hfin : 2 * C * s ≤ 4 * C * Real.sqrt (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsn (by linarith : (0:ℝ) ≤ 2 * C)]
  rw [abs_le]
  constructor <;> linarith
