import OMAStatements.S_oeis_a011373

-- Reduction oeis-a011373.R1 of A011373: Number of 1's in binary expansion of Fibonacci(n).
-- Credit: @para1lel
-- The binary length is determined by Fibonacci growth. The two leaves bound the
-- upper frequencies of zeros and ones independently.

namespace OMA.R_oeis_a011373_R1

open Filter Topology

/-- The proportion of zeros is eventually at most `1/2 + ε`. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ((Nat.digits 2 (Nat.fib n)).count 0 : ℝ) / (Nat.digits 2 (Nat.fib n)).length ≤ 1 / 2 + ε

/-- The proportion of ones is eventually at most `1/2 + ε`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ((Nat.digits 2 (Nat.fib n)).count 1 : ℝ) / (Nat.digits 2 (Nat.fib n)).length ≤ 1 / 2 + ε

theorem fib_growth_bounds (n : ℕ) :
    Real.goldenRatio ^ n ≤ (Nat.fib (n + 2) : ℝ) ∧
      (Nat.fib (n + 2) : ℝ) ≤ Real.goldenRatio ^ (n + 2) := by
  let φ := Real.goldenRatio
  have hφ : 1 < φ := Real.one_lt_goldenRatio
  have hprev : (Nat.fib (n + 1) : ℝ) ≤ Nat.fib (n + 2) := by
    exact_mod_cast Nat.fib_mono (show n + 1 ≤ n + 2 by omega)
  have hrec : φ * (Nat.fib (n + 2) : ℝ) + Nat.fib (n + 1) = φ ^ (n + 2) :=
    Real.goldenRatio_mul_fib_succ_add_fib (n + 1)
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < φ ^ 2 by positivity)
    calc
      φ ^ 2 * φ ^ n = φ ^ (n + 2) := by rw [mul_comm, ← pow_add]
      _ ≤ φ ^ 2 * (Nat.fib (n + 2) : ℝ) := by
        rw [← hrec, Real.goldenRatio_sq]
        linarith
  · calc
      (Nat.fib (n + 2) : ℝ) ≤ φ * (Nat.fib (n + 2) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hφ.le
          (Nat.cast_nonneg (Nat.fib (n + 2)))
      _ ≤ φ ^ (n + 2) := by
        rw [← hrec]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem binary_length_log_bounds {m : ℕ} (hm : 0 < m) :
    Real.logb 2 (m : ℝ) ≤ ((Nat.digits 2 m).length : ℝ) ∧
      ((Nat.digits 2 m).length : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlen : 0 < (Nat.digits 2 m).length := by
    rw [Nat.length_digits 2 m (by decide) hm.ne']
    omega
  constructor
  · have h := Nat.lt_base_pow_length_digits (b := 2) (m := m) (by decide)
    have h' : (m : ℝ) < (2 : ℝ) ^ (Nat.digits 2 m).length := by exact_mod_cast h
    rw [← Real.rpow_natCast] at h'
    exact ((Real.logb_lt_iff_lt_rpow hbase hm').2 h').le
  · have h : 2 ^ ((Nat.digits 2 m).length - 1) ≤ m := by
      simpa [Nat.length_digits 2 m (by decide) hm.ne'] using Nat.pow_log_le_self 2 hm.ne'
    have h' : (2 : ℝ) ^ ((Nat.digits 2 m).length - 1) ≤ m := by exact_mod_cast h
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ (Nat.digits 2 m).length),
      Nat.cast_one] at h'
    linarith [(Real.le_logb_iff_rpow_le hbase hm').2 h']

/-- Fibonacci growth fixes the asymptotic total number of binary digits. -/
theorem tendsto_fib_binary_length :
    Tendsto (fun n : ℕ => ((Nat.digits 2 (Nat.fib n)).length : ℝ) / n)
      atTop (𝓝 (Real.logb 2 Real.goldenRatio)) := by
  let c := Real.logb 2 Real.goldenRatio
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hl : Tendsto (fun n : ℕ => c - (2 * c) / n) atTop (𝓝 c) := by
    simpa only [sub_zero] using hc.sub (tendsto_const_div_atTop_nhds_zero_nat (2 * c))
  have hu : Tendsto (fun n : ℕ => c + 1 / n) atTop (𝓝 c) := by
    simpa only [add_zero] using hc.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hbounds : ∀ᶠ n : ℕ in atTop,
      c - (2 * c) / n ≤ ((Nat.digits 2 (Nat.fib n)).length : ℝ) / n ∧
      ((Nat.digits 2 (Nat.fib n)).length : ℝ) / n ≤ c + 1 / n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfib : 0 < Nat.fib n := Nat.fib_pos.2 (by omega)
    have hfib' : (0 : ℝ) < Nat.fib n := by exact_mod_cast hfib
    have hnshift : n - 2 + 2 = n := by omega
    obtain ⟨hlo, hhi⟩ := fib_growth_bounds (n - 2)
    rw [hnshift] at hlo hhi
    have hbase : (1 : ℝ) < 2 := by norm_num
    have hloglo := Real.logb_le_logb_of_le hbase
      (pow_pos Real.goldenRatio_pos (n - 2)) hlo
    have hloghi := Real.logb_le_logb_of_le hbase hfib' hhi
    rw [Real.logb_pow, Nat.cast_sub hn, Nat.cast_ofNat] at hloglo
    rw [Real.logb_pow] at hloghi
    obtain ⟨hlenlo, hlenhi⟩ := binary_length_log_bounds hfib
    constructor
    · rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
      dsimp [c]
      linarith
    · rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
      dsimp [c]
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

theorem binary_count_sum (m : ℕ) :
    (Nat.digits 2 m).count 0 + (Nat.digits 2 m).count 1 = (Nat.digits 2 m).length := by
  suffices h : ∀ l : List ℕ, (∀ d ∈ l, d < 2) → l.count 0 + l.count 1 = l.length by
    exact h _ fun _ hd => Nat.digits_lt_base (by decide) hd
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    intro hd
    have hd' := hd d (List.mem_cons_self)
    have hcounts := ih fun j hj => hd j (List.mem_cons_of_mem _ hj)
    have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl <;> simp <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a011373.main := by
  intro hzero hone
  let digits (n : ℕ) := Nat.digits 2 (Nat.fib n)
  let ones (n : ℕ) : ℝ := ((digits n).count 1 : ℝ) / (digits n).length
  let zeros (n : ℕ) : ℝ := ((digits n).count 0 : ℝ) / (digits n).length
  have hlen : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (digits n).length := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hfib : Nat.fib n ≠ 0 := (Nat.fib_pos.2 (by omega)).ne'
    have hp : 0 < (digits n).length := by
      change 0 < (Nat.digits 2 (Nat.fib n)).length
      rw [Nat.length_digits 2 _ (by decide) hfib]
      omega
    exact_mod_cast hp
  have hsum : ∀ᶠ n : ℕ in atTop, zeros n + ones n = 1 := by
    filter_upwards [hlen] with n hn
    have hs : ((digits n).count 0 : ℝ) + (digits n).count 1 = (digits n).length := by
      exact_mod_cast binary_count_sum (Nat.fib n)
    dsimp [ones, zeros]
    rw [← add_div, hs, div_self hn.ne']
  have hfreq : Tendsto ones atTop (𝓝 (1 / 2)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      have hε : 0 < (1 / 2 - a) / 2 := by linarith
      have hz : ∀ᶠ n in atTop, zeros n ≤ 1 / 2 + (1 / 2 - a) / 2 := hzero _ hε
      filter_upwards [hsum, hz] with n hs hz
      linarith
    · intro b hb
      have hε : 0 < (b - 1 / 2) / 2 := by linarith
      have ho : ∀ᶠ n in atTop, ones n ≤ 1 / 2 + (b - 1 / 2) / 2 := hone _ hε
      filter_upwards [ho] with n ho
      linarith
  have hproduct := hfreq.mul tendsto_fib_binary_length
  rw [show (1 / 2 : ℝ) * Real.logb 2 Real.goldenRatio =
    Real.logb 2 Real.goldenRatio / 2 by ring] at hproduct
  refine hproduct.congr' ?_
  filter_upwards [hlen] with n hn
  change ((digits n).count 1 : ℝ) / (digits n).length *
    (((digits n).length : ℝ) / n) = ((digits n).count 1 : ℝ) / n
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn.ne']

end OMA.R_oeis_a011373_R1
