import OMAStatements.S_oeis_a066352

/-!
Proof for A066352 (conditional on Cramer's conjecture as stated).

Under the hypothesis q - p <= C (log p)^2 for consecutive primes, one greedy step sends any
n < 2^e to a number at most D e^2, where D is the ceiling of C. Two steps therefore send every
number below tower (i + 2) = 2^(2^S), S = tower i, below 2^S = tower (i + 1), as soon as
D (2 S + D)^2 < 2^S. Hence the number of primes required by m is at most k0 + 2 log* m for an
explicit constant k0, which gives the big-O bound, and the smallest number requiring n primes
is above a tower of height log* - 1 >= n / K - 1 with K = k0 + 2.
-/

open OMA.S_oeis_a066352

namespace OMA.A066352Proof

theorem step_le (n : ℕ) : step n ≤ n := Nat.sub_le _ _

theorem step_lt (n : ℕ) (hn : 1 ≤ n) : step n < n := by
  have h1 : 1 ∈ (Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Or.inl rfl⟩
  have h2 : 1 ≤ ((Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)).sup id :=
    Finset.le_sup (f := id) h1
  show n - ((Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)).sup id < n
  omega

theorem step_zero : step 0 = 0 := Nat.le_zero.mp (step_le 0)

theorem iter_zero (k : ℕ) : step^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, step_zero, ih]

theorem iter_of_le : ∀ k m : ℕ, m ≤ k → step^[k] m = 0 := by
  intro k
  induction k with
  | zero => intro m hm; rw [Nat.le_zero.mp hm]; rfl
  | succ k ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, step_zero]; exact iter_zero k
    · exact ih _ (by have := step_lt m h; omega)

theorem termCount_le {m k : ℕ} (h : step^[k] m = 0) : termCount m ≤ k := by
  show sInf {k : ℕ | (step^[k]) m = 0} ≤ k
  exact Nat.sInf_le h

theorem cramer_step (C : ℝ)
    (hC : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r) →
      (q : ℝ) - (p : ℝ) ≤ C * (Real.log (p : ℝ)) ^ 2) :
    ∀ e n : ℕ, n < 2 ^ e → step n ≤ ⌈C⌉₊ * e ^ 2 := by
  intro e n hne
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : step n = 0 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]; exact step_zero
      · have := step_lt n h0; omega
    rw [h0]; exact Nat.zero_le _
  set F := (Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p) with hF
  have hstep : step n = n - F.sup id := rfl
  have h2F : 2 ∈ F := by
    rw [hF, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Or.inr Nat.prime_two⟩
  obtain ⟨p, hpF, hpeq⟩ := Finset.exists_mem_eq_sup F ⟨2, h2F⟩ id
  have hle : ∀ r ∈ F, r ≤ p := fun r hr => by
    have := Finset.le_sup (f := id) hr
    rw [hpeq] at this
    exact this
  have hp2 : 2 ≤ p := hle 2 h2F
  rw [hF, Finset.mem_filter, Finset.mem_range] at hpF
  have hpn : p ≤ n := by omega
  have hpp : Nat.Prime p := by
    rcases hpF.2 with h | h
    · omega
    · exact h
  have hex : ∃ q, n < q ∧ Nat.Prime q := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨q, by omega, hq2⟩
  classical
  have hq : n < Nat.find hex ∧ Nat.Prime (Nat.find hex) := Nat.find_spec hex
  have hcons : ∀ r : ℕ, p < r → r < Nat.find hex → ¬ Nat.Prime r := by
    intro r hpr hrq hr
    by_cases hrn : r ≤ n
    · have hrF : r ∈ F := by
        rw [hF, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, Or.inr hr⟩
      have := hle r hrF
      omega
    · have := Nat.find_min' hex ⟨by omega, hr⟩
      omega
  have hcr := hC p (Nat.find hex) hpp hq.2 (by omega) hcons
  rw [hstep, hpeq]
  show n - p ≤ ⌈C⌉₊ * e ^ 2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlogp : Real.log p ≤ Real.log n := Real.log_le_log hp0 (by exact_mod_cast hpn)
  have hlogn : Real.log n < e * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hne)
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have he : Real.log p < e := by
    have h0e : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have : (e : ℝ) * Real.log 2 ≤ e := by nlinarith
    linarith
  have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hsq : Real.log p ^ 2 ≤ (e : ℝ) ^ 2 := by nlinarith
  have hCD : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hq' : (n : ℝ) < (Nat.find hex : ℝ) := by exact_mod_cast hq.1
  have key : ((n - p : ℕ) : ℝ) < (⌈C⌉₊ : ℝ) * (e : ℝ) ^ 2 := by
    rw [Nat.cast_sub hpn]
    have h1 : C * Real.log p ^ 2 ≤ (⌈C⌉₊ : ℝ) * Real.log p ^ 2 :=
      mul_le_mul_of_nonneg_right hCD (sq_nonneg _)
    have h2 : (⌈C⌉₊ : ℝ) * Real.log p ^ 2 ≤ (⌈C⌉₊ : ℝ) * (e : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    linarith
  have key' : ((n - p : ℕ) : ℝ) < ((⌈C⌉₊ * e ^ 2 : ℕ) : ℝ) := by push_cast; exact key
  exact (Nat.cast_lt.mp key').le

abbrev P (e k : ℕ) : Prop := ∀ m, m < 2 ^ e → step^[k] m = 0

theorem desc (D e e' k : ℕ) (hD : ∀ n, n < 2 ^ e → step n ≤ D * e ^ 2)
    (hlt : D * e ^ 2 < 2 ^ e') (h : P e' k) : P e (k + 1) := by
  intro m hm
  rw [Function.iterate_succ_apply]
  exact h _ (lt_of_le_of_lt (hD m hm) hlt)

theorem poly_lt (S : ℕ) (hS : 15 ≤ S) : 9 * S ^ 3 < 2 ^ S := by
  induction S, hS using Nat.le_induction with
  | base => norm_num
  | succ S hS ih =>
    have h1 : 9 * (S + 1) ^ 3 ≤ 2 * (9 * S ^ 3) := by
      obtain ⟨t, rfl⟩ : ∃ t, S = t + 15 := ⟨S - 15, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 2), Nat.zero_le t]
    rw [pow_succ 2 S]
    linarith

theorem big_ineq (D S : ℕ) (hS : max D 15 ≤ S) : D * (2 * S + D) ^ 2 < 2 ^ S := by
  have hDS : D ≤ S := le_trans (le_max_left _ _) hS
  have h15 : 15 ≤ S := le_trans (le_max_right _ _) hS
  calc D * (2 * S + D) ^ 2 ≤ S * (2 * S + S) ^ 2 := by gcongr
    _ = 9 * S ^ 3 := by ring
    _ < 2 ^ S := poly_lt S h15

theorem lt_tower : ∀ i, i < tower i := by
  intro i
  induction i with
  | zero => show 0 < 1; norm_num
  | succ i ih =>
    show i + 1 < 2 ^ tower i
    have := Nat.lt_two_pow_self (n := tower i)
    omega

theorem tower_succ (i : ℕ) : tower (i + 1) = 2 ^ tower i := rfl

theorem tower_mono : Monotone tower := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tower_succ]
  exact (Nat.lt_two_pow_self (n := tower n)).le

theorem tower_step (D : ℕ) (hD : ∀ e n : ℕ, n < 2 ^ e → step n ≤ D * e ^ 2)
    (S k : ℕ) (hS : max D 15 ≤ S) (h : P S k) : P (2 ^ S) (k + 2) := by
  have h1 : P (2 * S + D) (k + 1) := desc D (2 * S + D) S k (hD _) (big_ineq D S hS) h
  have hlt : D * (2 ^ S) ^ 2 < 2 ^ (2 * S + D) := by
    have e1 : (2 ^ S) ^ 2 = 2 ^ (2 * S) := by rw [← pow_mul, Nat.mul_comm S 2]
    have e2 : 2 ^ (2 * S + D) = 2 ^ D * 2 ^ (2 * S) := by rw [← pow_add, Nat.add_comm D]
    rw [e1, e2]
    have h3 := Nat.lt_two_pow_self (n := D)
    have h4 : 0 < 2 ^ (2 * S) := by positivity
    nlinarith
  exact desc D (2 ^ S) (2 * S + D) (k + 1) (hD _) hlt h1

theorem descent (D : ℕ) (hD : ∀ e n : ℕ, n < 2 ^ e → step n ≤ D * e ^ 2) :
    ∀ j, P (tower (max D 15 + j)) (2 ^ tower (max D 15) + 2 * j) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    exact iter_of_le _ m (by simpa using hm.le)
  | succ j ih =>
    have h := tower_step D hD _ _ (by have := lt_tower (max D 15 + j); omega) ih
    have e1 : tower (max D 15 + (j + 1)) = 2 ^ tower (max D 15 + j) := by
      rw [← Nat.add_assoc, tower_succ]
    have e2 : 2 ^ tower (max D 15) + 2 * (j + 1) = 2 ^ tower (max D 15) + 2 * j + 2 := by ring
    rw [e1, e2]
    exact h

theorem logStar_spec (m : ℕ) : m ≤ tower (logStar m) := by
  have hne : ({k | m ≤ tower k} : Set ℕ).Nonempty := ⟨m, (lt_tower m).le⟩
  exact Nat.sInf_mem hne

theorem logStar_pos (m : ℕ) (hm : 2 ≤ m) : 1 ≤ logStar m := by
  by_contra h
  have h0 : logStar m = 0 := by omega
  have hL := logStar_spec m
  rw [h0] at hL
  have : tower 0 = 1 := rfl
  omega

theorem tower_pred_lt (m : ℕ) (h : 1 ≤ logStar m) : tower (logStar m - 1) < m := by
  have := Nat.notMem_of_lt_sInf (s := {k | m ≤ tower k}) (m := logStar m - 1)
    (by show logStar m - 1 < logStar m; omega)
  exact Nat.lt_of_not_le this

theorem main_bound (D : ℕ) (hD : ∀ e n : ℕ, n < 2 ^ e → step n ≤ D * e ^ 2) (m : ℕ) :
    termCount m ≤ 2 ^ tower (max D 15) + 2 * logStar m := by
  have hL := logStar_spec m
  have h1 : m < 2 ^ tower (max D 15 + logStar m) := by
    have := tower_mono (show logStar m ≤ max D 15 + logStar m by omega)
    have := Nat.lt_two_pow_self (n := tower (max D 15 + logStar m))
    omega
  exact termCount_le (descent D hD (logStar m) m h1)

end OMA.A066352Proof

open OMA.A066352Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a066352.main := by
  intro hcr
  obtain ⟨C, hC⟩ := hcr
  have hD := cramer_step C hC
  refine ⟨?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound ((2 ^ tower (max ⌈C⌉₊ 15) + 2 : ℕ) : ℝ)
    rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    simp only [Real.norm_natCast]
    have h1 := main_bound _ hD n
    have h2 := logStar_pos n hn
    have h4 : 2 ^ tower (max ⌈C⌉₊ 15) * 1 ≤ 2 ^ tower (max ⌈C⌉₊ 15) * logStar n :=
      Nat.mul_le_mul_left _ h2
    have h3 : termCount n ≤ (2 ^ tower (max ⌈C⌉₊ 15) + 2) * logStar n := by nlinarith
    exact_mod_cast h3
  · refine ⟨2 ^ tower (max ⌈C⌉₊ 15) + 2, by positivity, fun n hn hex => ?_⟩
    have hA : termCount (a n) = n := Nat.sInf_mem (s := {m | termCount m = n}) hex
    have h1 := main_bound _ hD (a n)
    rw [hA] at h1
    have hL1 : 1 ≤ logStar (a n) := by
      by_contra h
      have h0 : logStar (a n) = 0 := by omega
      rw [h0] at h1
      omega
    have h2 := tower_pred_lt (a n) hL1
    have h3 : n / (2 ^ tower (max ⌈C⌉₊ 15) + 2) ≤ logStar (a n) := by
      apply Nat.div_le_of_le_mul
      have h4 : 2 ^ tower (max ⌈C⌉₊ 15) * 1 ≤ 2 ^ tower (max ⌈C⌉₊ 15) * logStar (a n) :=
        Nat.mul_le_mul_left _ hL1
      nlinarith
    calc tower (n / (2 ^ tower (max ⌈C⌉₊ 15) + 2) - 1) ≤ tower (logStar (a n) - 1) :=
          tower_mono (by omega)
      _ < a n := h2
