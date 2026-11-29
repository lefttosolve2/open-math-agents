import OMAStatements.S_oeis_a325237

/-!
STATUS: NEW

Michael De Vlieger's A325237 conjecture says every closest squarefree totient ratio below
one half, with prescribed greatest prime q≥7, has odd denominator k. The author's
even benchmark 2q is beaten by a constructive product of distinct odd primes. A tuned
threshold K increases by a factor between two and three at each intermediate step.

The prime in (x, 1.3x) used to tune K follows from Chebyshev estimates for large x
and a finite chain of Lucas-certified primes for smaller x. The Chebyshev weight
formalization below adapts and credits the PrimeNumberTheoremAnd project's IEANTN
Chebyshev.lean, commit 471f10c8164d59ed782680c5cd5d884e632e43c9, distributed under
Apache-2.0. Its presentation follows Diamond. Nagura's 1952 theorem gives an even
shorter written version of the prime-interval input. The complete proof here checks
this input as well as the minimizer argument. Exact-identifier, source, companion,
archive and descriptive searches found no earlier proof of the A325237 conjecture.

https://oeis.org/A325237
https://github.com/lefttosolve2/open-math-agents/pull/65466
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean
-/


/-! Adapted from PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean at commit 471f10c8164d59ed782680c5cd5d884e632e43c9, Apache-2.0. The argument uses the classical Chebyshev weight presented by Diamond. -/
namespace Chebyshev

open Real Finsupp Finset
open ArithmeticFunction hiding log
open scoped Chebyshev


noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, log n

theorem T.le (x : ℝ) (hx : 1 ≤ x) : T x ≤ x * log x - x + 1 + log x := by
  rw [T, ← Ico_insert_right <| Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne',
    sum_insert right_notMem_Ico]
  have : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) :=
    fun a ha _ _ hab ↦ log_le_log (lt_of_lt_of_le one_pos (by grind)) hab
  have : ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 :=
    calc ∑ n ∈ Finset.Ico 1 ⌊x⌋₊, log n
        ≤ ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t := this.sum_le_integral_Ico <|
          Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by simp_all
  have h3 : ∀ t ∈ interior (Set.Ici 1), DifferentiableWithinAt ℝ (_root_.id * log - _root_.id) (interior (Set.Ici 1)) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := positivity)
  have h4 : ∀ t ∈ interior (Set.Ici 1), 0 ≤ deriv (fun t ↦ t * log t - t) t := by
    intro t ht
    simp only [Set.nonempty_Iio, interior_Ici', Set.mem_Ioi] at ht
    have : DifferentiableAt ℝ (fun t ↦ t * log t) t := by fun_prop ( disch := positivity )
    have hderiv : deriv (fun t ↦ t * log t - t) t = log t := by
      simp [show (fun t ↦ t * log t - t) = (fun t ↦ t * log t) - _root_.id by rfl,
        deriv_sub this differentiableAt_id, deriv_mul_log (by linarith)]
    exact hderiv ▸ log_nonneg (le_of_lt ht)
  have h5 : ContinuousOn (fun t ↦ t * log t - t) (Set.Ici 1) := by fun_prop
  have h2 : MonotoneOn (fun t ↦ t * log t - t) (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) h5 h3 h4
  have : (⌊x⌋₊ : ℝ) * log ⌊x⌋₊ - ⌊x⌋₊ ≤ x * log x - x := by
    exact h2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr hx) <| Nat.floor_le (by grind)
  linarith [log_le_log (by positivity) <| Nat.floor_le (by linarith)]

theorem T.ge (x : ℝ) (hx : 1 ≤ x) : T x ≥ x * log x - x + 1 - log x := by
  have hone_le_floor : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  simp only [T, ← Ico_insert_right hone_le_floor, sum_insert right_notMem_Ico]
  have mono_log : MonotoneOn log (Set.Icc (1 : ℕ) ⌊x⌋₊) := fun a ha _ _ hab ↦
    log_le_log (lt_of_lt_of_le one_pos (by simpa using ha.1)) hab
  have h1 : ∀ n ≥ 1, ∑ i ∈ Ico 1 n, log (i + 1 : ℕ) = log n + ∑ i ∈ Ico 1 n, log i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => grind [Nat.Ico_succ_right_eq_insert_Ico]
  have sum_shift : ∑ i ∈ Ico 1 ⌊x⌋₊, log (i + 1 : ℕ) = log ⌊x⌋₊ + ∑ i ∈ Ico 1 ⌊x⌋₊, log i := by
    exact h1 ⌊x⌋₊ hone_le_floor
  have int_le_T : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t ≤ log ⌊x⌋₊ + ∑ n ∈ Ico 1 ⌊x⌋₊, log n := by
    linarith [mono_log.integral_le_sum_Ico hone_le_floor]
  have int_eq : ∫ t in (1 : ℕ)..(⌊x⌋₊ : ℕ), log t = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by simp
  have h2 : ∫ t in (⌊x⌋₊ : ℝ)..x, log t ≤ (x - ⌊x⌋₊) * log x := by
    calc ∫ t in (⌊x⌋₊ : ℝ)..x, log t
      ≤ ∫ _ in (⌊x⌋₊ : ℝ)..x, log x := (intervalIntegral.integral_mono_on (Nat.floor_le <| by linarith) intervalIntegral.intervalIntegrable_log'
            intervalIntegrable_const fun t ht ↦ log_le_log (lt_of_lt_of_le (by positivity) ht.1) ht.2)
      _ = (x - ⌊x⌋₊) * log x := by simp
  have target_le_int : x * log x - x + 1 - log x ≤ ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by
    calc x * log x - x + 1 - log x
        ≤ (x * log x - x + 1) - (x - ⌊x⌋₊) * log x := by nlinarith [log_nonneg hx, Nat.lt_floor_add_one x]
      _ ≤ (x * log x - x + 1) - ∫ t in (⌊x⌋₊ : ℝ)..x, log t := by grind
      _ = ⌊x⌋₊ * log ⌊x⌋₊ - ⌊x⌋₊ + 1 := by grind [integral_log]
  linarith

private theorem Ioc_eq_Icc {a b : ℕ} : Ioc a b = Icc (a+1) b := by
  ext i; simp

theorem T.eq_sum_Lambda (x : ℝ) : T x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * ⌊x / n⌋₊ := by
  unfold T
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta]
  rw [← Ioc_eq_Icc, sum_Ioc_mul_zeta_eq_sum]
  simp [Nat.floor_div_natCast]

noncomputable def E (ν : ℕ →₀ ℝ) (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * ⌊ x / m ⌋₊)

theorem T.weighted_eq_sum (ν : ℕ →₀ ℝ) (x : ℝ) : ν.sum (fun m w ↦ w * T (x/m)) = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * E ν (x/n) := by
  simp_rw [T.eq_sum_Lambda, E, Finsupp.mul_sum]
  rw [← sum_finsetSum_comm]
  apply Finsupp.sum_congr fun y hy ↦ ?_
  rw [Finset.mul_sum]
  by_cases hy : y = 0
  · simp [hy]
  have one_le_y : 1 ≤ (y : ℝ) := by grind [Nat.one_le_cast]
  by_cases hx : x < 1
  · simp [hx, show x / y < 1 from div_lt_one (by linarith)|>.mpr (by linarith)]
  apply sum_subset_zero_on_sdiff
  · apply Icc_subset_Icc_right
    gcongr
    exact div_le_self (by linarith) one_le_y
  · intro t ht
    simp only [mem_sdiff, mem_Icc, not_and, not_le] at ht
    simp only [mul_eq_zero, Nat.cast_eq_zero, Nat.floor_eq_zero]
    right
    right
    apply div_lt_one (by linarith)|>.mpr
    have := ht.2 ht.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith)|>.mp this
    rwa [mul_comm] at this
  · grind

open Finsupp in
noncomputable def ν : ℕ →₀ ℝ := single 1 1 - single 2 1 - single 3 1 - single 5 1 + single 30 1

/-- The support of `ν` is `{1, 2, 3, 5, 30}`. Used whenever we need to unfold `ν.sum`. -/
private lemma ν_support : ν.support = {1, 2, 3, 5, 30} := by
  norm_num [ν, Finset.ext_iff]; grind

/-- Unfold `ν.sum (fun m w ↦ w * f m)` into its five-term expansion.
This avoids repeating the `sum_add_index` / `sum_sub_index` chain every time
we need to compute a `ν`-weighted sum. -/
private lemma ν_sum_mul (f : ℕ → ℝ) :
    ν.sum (fun m w ↦ w * f m) = f 1 - f 2 - f 3 - f 5 + f 30 := by
  rw [ν, sum_add_index (by simp) (by intros; ring)]
  grind only [sum_single_index, sum_sub_index]

/-- Unfold `E ν y` into an explicit expression in terms of floors of `y / k`.
This is the key formula repeatedly used to analyse `E ν`. -/
private lemma E_nu_expand (y : ℝ) :
    E ν y = ⌊y⌋₊ - ⌊y / 2⌋₊ - ⌊y / 3⌋₊ - ⌊y / 5⌋₊ + ⌊y / 30⌋₊ := by
  rw [E, ν, sum_add_index' (by grind) (by grind)]
  grind [sum_single_index, sum_sub_index]

/-- The classical sandwich `k * ⌊y/k⌋₊ ≤ ⌊y⌋₊ < k * ⌊y/k⌋₊ + k` for `k ≥ 1` and `y ≥ 0`. -/
private lemma floor_div_bounds {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    k * ⌊y / k⌋₊ ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ < k * ⌊y / k⌋₊ + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdivnn : 0 ≤ y / k := div_nonneg hy hk'.le
  refine ⟨Nat.le_floor ?_, ?_⟩
  · push_cast
    have := Nat.floor_le hdivnn
    calc ((k : ℝ) * ⌊y / k⌋₊) = k * (y / k) - k * (y / k - ⌊y / k⌋₊) := by ring
      _ ≤ k * (y / k) := by nlinarith [Nat.floor_le hdivnn]
      _ = y := mul_div_cancel₀ _ hk'.ne'
  · have hlt : y / k < ⌊y / k⌋₊ + 1 := Nat.lt_floor_add_one (y / k)
    have hy_lt : y < (k : ℝ) * (⌊y / k⌋₊ + 1) := by linarith [(div_lt_iff₀ hk').mp hlt]
    have : (⌊y⌋₊ : ℝ) < (k : ℝ) * (⌊y / k⌋₊ + 1) := (Nat.floor_le hy).trans_lt hy_lt
    exact_mod_cast this

theorem nu_sum_div_eq_zero : ν.sum (fun n w ↦ w / n) = 0 := by
  norm_num [ν, add_div, sum_add_index', sub_div, sum_sub_index]

theorem E_nu_eq_one (x : ℝ) (hx : x ∈ Set.Ico 1 6) : E ν x = 1 := by
  obtain ⟨h1, h6⟩ := hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  simp only [E_nu_expand, Nat.floor_eq_zero.mpr (by linarith : x / 30 < 1)]
  have hflb : 1 ≤ ⌊x⌋₊ := by rwa [Nat.one_le_floor_iff]
  have hfub : ⌊x⌋₊ ≤ 5 := Nat.lt_succ_iff.mp (Nat.floor_lt' (by grind) |>.mpr h6)
  have h2 := floor_div_bounds hx0 (k := 2) (by norm_num)
  have h3 := floor_div_bounds hx0 (k := 3) (by norm_num)
  have h5 := floor_div_bounds hx0 (k := 5) (by norm_num)
  push_cast at h2 h3 h5
  rw [show ⌊x⌋₊ = ⌊x / 2⌋₊ + ⌊x / 3⌋₊ + ⌊x / 5⌋₊ + 1 by omega]
  grind

theorem E_nu_period (x : ℝ) (hx : x ≥ 0) : E ν (x + 30) = E ν x := by
  have h (k : ℝ) : (x + 30) / k = x / k + (30 / k) := by ring
  simp_rw [E_nu_expand, h 2, h 3, h 5, h 30]
  norm_num
  repeat rw [Nat.floor_add_ofNat (by positivity)]
  rw [Nat.floor_add_one (by positivity)]
  grind

theorem E_nu_bound (x : ℝ) (hx : x ≥ 0) : 0 ≤ E ν x ∧ E ν x ≤ 1 := by
  have : ∀ y, 0 ≤ y → y < 30 → 0 ≤ E ν y ∧ E ν y ≤ 1 := fun y hy0 hy30 ↦ by
    simp only [E_nu_expand, Nat.floor_eq_zero.mpr (by linarith : y / 30 < 1), Nat.cast_zero, add_zero]
    have h2 := floor_div_bounds hy0 (k := 2) (by norm_num)
    have h3 := floor_div_bounds hy0 (k := 3) (by norm_num)
    have h5 := floor_div_bounds hy0 (k := 5) (by norm_num)
    push_cast at h2 h3 h5
    have hfy : ⌊y⌋₊ < 30 := Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hy30)
    have hlb : ⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ ≤ ⌊y⌋₊ := by omega
    have hub : ⌊y⌋₊ ≤ ⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ + 1 := by omega
    have hlb' : ((⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hlb
    have hub' : ((⌊y⌋₊ : ℕ) : ℝ) ≤ ((⌊y/2⌋₊ + ⌊y/3⌋₊ + ⌊y/5⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hub
    push_cast at hlb' hub'
    refine ⟨by linarith, by linarith⟩
  let y := x - ⌊x / 30⌋₊ * 30
  have hy : 0 ≤ y ∧ y < 30 := ⟨by linarith [Nat.floor_le (by positivity : 0 ≤ x/30)], by
    linarith [Nat.lt_floor_add_one (x/30)]⟩
  have hxy : E ν x = E ν y := by
    have : x = y + ⌊x/30⌋₊ * 30 := by ring
    rw [this]; induction ⌊x/30⌋₊ with
    | zero => simp
    | succ n ih => simp [add_mul, ← add_assoc, E_nu_period _ (by linarith : y + n * 30 ≥ 0), ih]
  exact hxy ▸ this y hy.1 hy.2

noncomputable def U (x : ℝ) : ℝ := ν.sum (fun m w ↦ w * T (x/m))

theorem psi_ge_weighted (x : ℝ) (hx : x > 0) : ψ x ≥ U x := by
  unfold U psi
  rw [T.weighted_eq_sum, ← Ioc_eq_Icc]
  gcongr with i
  have := E_nu_bound (x / i) (div_nonneg hx.le (by simp))
  grw [this.2, mul_one]

theorem psi_diff_le_weighted (x : ℝ) (hx : x > 0) : ψ x - ψ (x / 6) ≤ U x := by
  unfold U psi
  rw [T.weighted_eq_sum, ← Ioc_eq_Icc]
  have subset : Ioc 0 ⌊x / 6⌋₊ ⊆ Ioc 0 ⌊x⌋₊ := by
    apply Ioc_subset_Ioc_right
    gcongr
    exact div_le_self hx.le (by norm_num)
  rw [← sum_sdiff_eq_sub subset, ← sum_sdiff subset]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_) (sum_nonneg fun n hn ↦ mul_nonneg vonMangoldt_nonneg ?_)
  · rw [E_nu_eq_one, mul_one]
    simp_all only [gt_iff_lt, Finset.mem_sdiff, Finset.mem_Ioc, not_and, not_le, Set.mem_Ico]
    refine ⟨one_le_div (by simp; grind)|>.mpr <| Nat.le_floor_iff hx.le |>.mp hn.1.2, ?_⟩
    have := hn.2 hn.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have := div_lt_iff₀ (by linarith)|>.mp this
    rwa [mul_comm] at this
  · exact E_nu_bound _ (div_nonneg hx.le (by simp))|>.1

noncomputable def a : ℝ := - ν.sum (fun m w ↦ w * log m / m)

lemma a_simpl : a = (7/15) * Real.log 2 + (3/10) * Real.log 3 + (1/6) * Real.log 5 := by
  norm_num [a, Finsupp.sum, single_apply, ν_support]
  norm_num [Finset.sum, ν]
  grind [show (30 : ℝ) = 2 * 3 * 5 by ring, log_mul, log_mul]

noncomputable def e (x : ℝ) : ℝ :=
  (T x - (x * log x - x + 1))

lemma U_bound.lemma_1 (x : ℝ) : T x = x * log x - x + 1 + (e x) := by
  unfold e
  ring

lemma U_bound.lemma_2 (x : ℝ) (hx : 1 ≤ x) : |e x| ≤ log x := by
  rw [abs_le]
  unfold e
  constructor <;> linarith [T.ge x hx, T.le x hx]

lemma U_bound.lemma_3 (x : ℝ) :
    U x = ν.sum (fun m w ↦ w * ((x / m) * (log (x / m))))
          - ν.sum (fun m w ↦ w * (x / m))
          + ν.sum (fun _m w ↦ w)
          + ν.sum (fun m w ↦ w * e (x / m)) := by
  simp [U, Finsupp.sum, U_bound.lemma_1, sub_eq_add_neg, add_mul, mul_comm, sum_add_distrib]

lemma U_bound.lemma_4 (x : ℝ) (hx : 0 < x) :
    ν.sum (fun m w ↦ w * ((x / m) * log (x / m))) = a * x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have ha : a = -(log 1 / 1 - log 2 / 2 - log 3 / 3 - log 5 / 5 + log 30 / 30) := by
    simp_rw [a, mul_div_assoc]; rw [ν_sum_mul (fun m ↦ log m / m)]; push_cast; rfl
  rw [ν_sum_mul (fun m ↦ (x / m) * log (x / m)), ha]
  simp [Real.log_div hx0]
  ring

lemma U_bound.lemma_5 (x : ℝ) : ν.sum (fun m w ↦ w * (x / m)) = 0 := by
  rw [ν_sum_mul (fun m ↦ x / m)]; push_cast; ring

lemma U_bound.lemma_6 : ν.sum (fun _ w ↦ w) = (-1 : ℝ) := by
  have := ν_sum_mul (fun _ ↦ (1 : ℝ)); simp at this; linarith

lemma Finsupp.abs_sum_le (A : Type*) (ν : A →₀ ℝ) (g : A → ℝ → ℝ) : |ν.sum g| ≤ ν.sum |g| := by
  simp_rw [Finsupp.sum.eq_1]
  exact abs_sum_le_sum_abs (fun i ↦ g i (ν i)) ν.support

theorem U_bound (x : ℝ) (hx : 30 ≤ x) : |U x - a * x| ≤ 5 * log x - 5 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  rw [U_bound.lemma_3, U_bound.lemma_4 x hxpos]
  ring_nf
  have hlin : ν.sum (fun m w ↦ x * w * (↑m)⁻¹) = 0 :=
    by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using U_bound.lemma_5 x
  rw [hlin]; ring_nf; rw [U_bound.lemma_6]
  grw [abs_add_le, Finsupp.abs_sum_le]
  norm_num
  have hsupp_eq : ν.support = {1, 2, 3, 5, 30} := ν_support
  have hmem_of_supp : ∀ i ∈ ν.support, 0 < i ∧ i ≤ 30 := fun i hi ↦ by
    have : i ∈ ({1, 2, 3, 5, 30} : Finset ℕ) := hsupp_eq ▸ hi
    simp only [mem_insert, mem_singleton] at this
    constructor <;> omega
  have h : ν.sum |fun m w ↦ w * e (x * (↑m)⁻¹)| ≤ ν.sum (fun m w ↦ |w| * log (x * (↑m)⁻¹)) := by
    apply Finsupp.sum_le_sum
    intro i hi
    simp only [Pi.abs_apply, abs_mul]
    obtain ⟨hi_pos, hi_le⟩ := hmem_of_supp i hi
    have hxi : 1 ≤ x * (↑i)⁻¹ := by
      rw [le_mul_inv_iff₀ (by exact_mod_cast hi_pos)]
      linarith [show (i : ℝ) ≤ 30 from by exact_mod_cast hi_le]
    gcongr; exact U_bound.lemma_2 _ hxi
  grw [h]
  have hlog_split : ν.sum (fun m w ↦ |w| * log (x * (m : ℝ)⁻¹)) =
      log x * ν.sum (fun m w ↦ |w|) - ν.sum (fun m w ↦ |w| * log (↑m : ℝ)) := by
    simp only [Finsupp.sum]
    conv_rhs => rw [Finset.mul_sum, ← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hmem_of_supp m hm).1
    rw [← div_eq_mul_inv, Real.log_div (ne_of_gt hxpos) (ne_of_gt hm_pos)]; ring
  rw [hlog_split]
  -- Once the support of `ν` is known explicitly, both `habs` and `hsum_eq`
  -- reduce to concrete arithmetic over a five-element finset.
  have expand_sum : ∀ f : ℕ → ℝ → ℝ, (∀ n, f n 0 = 0) →
      ν.sum f = f 1 1 + f 2 (-1) + f 3 (-1) + f 5 (-1) + f 30 1 := by
    intro f hf
    rw [Finsupp.sum_of_support_subset _ hsupp_eq.le _ (by intros; simp [hf])]
    simp only [sum_insert (by decide : (1:ℕ) ∉ ({2,3,5,30} : Finset ℕ)),
               sum_insert (by decide : (2:ℕ) ∉ ({3,5,30} : Finset ℕ)),
               sum_insert (by decide : (3:ℕ) ∉ ({5,30} : Finset ℕ)),
               sum_insert (by decide : (5:ℕ) ∉ ({30} : Finset ℕ)),
               sum_singleton, ν, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    norm_num
    ring
  have habs : ν.sum (fun m w ↦ |w|) = 5 := by
    rw [expand_sum _ (by intros; simp)]; norm_num
  have hgeq6 : ν.sum (fun m w ↦ |w| * log m) ≥ 6 := by
    have hsum_eq : ν.sum (fun m w ↦ |w| * log (m : ℝ)) = log 2 + log 3 + log 5 + log 30 := by
      rw [expand_sum _ (by intros; simp)]
      simp [log_one]
    have hr (v : ℝ) (hv : 16 ≤ v) : 4*log 2 ≤ log v := by
      have h := log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4≤v by norm_num; linarith)
      simpa [log_pow] using h
    have h3 := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
    have h5 := log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2≤5)
    rw [log_pow] at h5
    have h30 := hr 30 (by norm_num)
    have hcritical := log_le_log (by norm_num : (0:ℝ)<2^9) (by norm_num : (2:ℝ)^9≤2*3*5*30)
    rw [log_pow, log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)] at hcritical
    rw [hsum_eq]
    norm_num only [Nat.cast_ofNat] at hcritical
    linarith [Real.log_two_gt_d9]
  grw [hgeq6]; rw [habs]; linarith

theorem psi_lower (x : ℝ) (hx : 30 ≤ x) : ψ x ≥ a * x - 5 * log x + 5 := by
  have h2 := abs_sub_le_iff.mp (U_bound x hx)
  linarith [psi_ge_weighted x (by linarith), h2.1]

theorem psi_diff_upper (x : ℝ) (hx : 30 ≤ x) : ψ x - ψ (x / 6) ≤ a * x + 5 * log x - 5 := by
  have h2 := abs_sub_le_iff.mp (U_bound x hx)
  linarith [psi_diff_le_weighted x (by linarith), h2.2]

-- Proof splits into many cases

end Chebyshev

namespace DeVlieger
open Real Finset
open scoped Chebyshev

theorem small_errors {v : ℝ} (hv : 16^8 ≤ v) :
    Real.log v ≤ v/8192 ∧ 2*√v*Real.log v ≤ v/256 := by
  have hp : 0 < v := by linarith [show (0:ℝ)<16^8 by norm_num]
  let w := v^(1/8:ℝ)
  have hw : 16 ≤ w := by
    dsimp [w]
    have H := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤16^8) hv (by norm_num : (0:ℝ)≤1/8)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤16)] at H
    norm_num at H
    exact H
  have hw4 : w^4 = √v := by
    dsimp [w]; rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,Real.sqrt_eq_rpow]; norm_num
  have hlog : Real.log v ≤ 8*w := by
    have H := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/8)
    dsimp [w]; linarith
  have h3 : (16:ℝ)^3 ≤ w^3 := pow_le_pow_left₀ (by norm_num) hw 3
  have h4 : 4096*w ≤ √v := by rw [←hw4,pow_succ]; nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0≤w)]
  have hs : 16 ≤ √v := by linarith
  have sq := Real.sq_sqrt hp.le
  constructor
  · nlinarith [mul_nonneg (by linarith : 0≤√v-16) (Real.sqrt_nonneg v)]
  · nlinarith [mul_nonneg (by linarith : 0≤√v-512*Real.log v) (Real.sqrt_nonneg v)]

theorem a_lower : (17/20:ℝ) ≤ Chebyshev.a := by
  have h3 := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3≤3^2)
  have h5 := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2≤5)
  rw [Real.log_pow,Real.log_pow] at h3
  rw [Real.log_pow] at h5
  rw [Chebyshev.a_simpl]
  norm_num only [Nat.cast_ofNat] at h3 h5
  linarith [Real.log_two_gt_d9]

theorem large_prime {x : ℝ} (hx : 6*16^8 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p:ℝ) < 13*x/10 := by
  let y := 129*x/100
  have hx0 : 0<x := by norm_num at hx; linarith
  have hy : 16^8 ≤ y := by dsimp [y]; linarith
  have ⟨hly,hey⟩ := small_errors hy
  have ⟨hlx,_⟩ := small_errors (v:=x) (by linarith)
  have ⟨_,he6⟩ := small_errors (v:=x/6) (by linarith)
  have H1 := Chebyshev.psi_lower y (by linarith)
  have H2 := Chebyshev.psi_sub_theta_le (x:=y) (by linarith)
  have H3 := Chebyshev.psi_diff_upper x (by linarith)
  have H4 := Chebyshev.psi_le (x:=x/6) (by linarith)
  have H5 := Chebyshev.theta_le_psi x
  have H6 : Real.log 4 ≤ 7/5 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have gap : θ x < θ y := by
    dsimp [y] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr a_lower) hx0.le,
      mul_nonneg (sub_nonneg.mpr H6) hx0.le]
  by_contra! h
  have eq : (⌊y⌋₊).primesLE = (⌊x⌋₊).primesLE := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hy',hp⟩
      refine ⟨?_,hp⟩
      have hpy : (p:ℝ)≤y := (Nat.le_floor_iff (by linarith)).mp hy'
      apply Nat.le_floor
      by_contra! H
      have := h p hp H
      dsimp [y] at hpy; linarith
    · intro hp
      exact ⟨hp.1.trans (Nat.floor_mono (by dsimp [y]; linarith)), hp.2⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE] at gap
  change ⌊y⌋₊.primesLE = ⌊x⌋₊.primesLE at eq
  rw [eq] at gap
  exact (lt_irrefl _ gap)
end DeVlieger

namespace DeVlieger
private def modPower (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1,n =>
    let z := modPower p a t (n/2)
    (z*z*(a^(n%2)))%p

private theorem cast_modPower (p a t n : ℕ) (h : n<2^t) :
    (modPower p a t n : ZMod p) = (a:ZMod p)^n := by
  induction t generalizing n with
  | zero => have hn : n=0 := by simpa using h
            simp [modPower,hn]
  | succ t ih =>
    have hh : n/2 < 2^t := by rw [pow_succ] at h; omega
    simp only [modPower,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ hh]
    rw [← pow_add,← pow_add]
    congr 1
    omega

theorem certify (p a t : ℕ) (factors : List ℕ) (h : p<2^t)
    (hf : factors.prod=p-1) (pr : ∀ r ∈ factors, Nat.Prime r)
    (one : (modPower p a t (p-1):ZMod p)=1)
    (others : ∀ r ∈ factors, (modPower p a t ((p-1)/r):ZMod p)≠1) : Nat.Prime p := by
  apply lucas_primality p (a:ZMod p)
  · simpa only [cast_modPower _ _ _ _ ((Nat.sub_le p 1).trans_lt h)] using one
  · intro r hr hd
    have get {L : List ℕ} (hp : ∀ z∈L,Nat.Prime z) (hd : r∣L.prod) : r∈L := by
      induction L with
      | nil => simp at hd; exact (hr.ne_one hd).elim
      | cons z l ih =>
        rw [List.prod_cons] at hd
        rcases hr.dvd_mul.mp hd with hz|hl
        · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (hp z (by simp))).mp hz))
        · exact List.mem_cons_of_mem _ (ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) hl)
    have hh := others r (get pr (hf ▸ hd))
    simpa only [cast_modPower _ _ _ _ ((Nat.div_le_self ..).trans_lt ((Nat.sub_le p 1).trans_lt h))] using hh
end DeVlieger

namespace DeVlieger
private def Between (a b : ℕ) := ∀ x : ℝ, a ≤ x → x < b →
   ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p:ℝ)<13*x/10

private theorem extend {a b c : ℕ} (hab : Between a b) (hp : Nat.Prime c)
    (h : 10*c < 13*b) : Between a c := by
  intro x hx hc
  by_cases hb : x < b
  · exact hab x hx hb
  · refine ⟨c,hp,hc,?_⟩
    have h' : 10*(c:ℝ) < 13*(b:ℝ) := by exact_mod_cast h
    push Not at hb
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table : Between 25 31509817051 := by
  have h0 : Between 25 25 := by intro x hx h; exact (not_lt_of_ge hx h).elim
  have h1 : Between 25 31 := extend h0 (by norm_num1) (by decide)
  have h2 : Between 25 37 := extend h1 (by norm_num1) (by decide)
  have h3 : Between 25 47 := extend h2 (by norm_num1) (by decide)
  have h4 : Between 25 59 := extend h3 (by norm_num1) (by decide)
  have h5 : Between 25 73 := extend h4 (by norm_num1) (by decide)
  have h6 : Between 25 89 := extend h5 (by norm_num1) (by decide)
  have h7 : Between 25 113 := extend h6 (by norm_num1) (by decide)
  have h8 : Between 25 139 := extend h7 (by norm_num1) (by decide)
  have h9 : Between 25 179 := extend h8 (by norm_num1) (by decide)
  have h10 : Between 25 229 := extend h9 (by norm_num1) (by decide)
  have h11 : Between 25 293 := extend h10 (by norm_num1) (by decide)
  have h12 : Between 25 373 := extend h11 (by norm_num1) (by decide)
  have h13 : Between 25 463 := extend h12 (by norm_num1) (by decide)
  have h14 : Between 25 593 := extend h13 (by norm_num1) (by decide)
  have h15 : Between 25 761 := extend h14 (by norm_num1) (by decide)
  have h16 : Between 25 977 := extend h15 (by norm_num1) (by decide)
  have h17 : Between 25 1259 := extend h16 (by norm_num1) (by decide)
  have h18 : Between 25 1621 := extend h17 (by norm_num1) (by decide)
  have prime18 : Nat.Prime 2089 := certify 2089 7 12 [2, 2, 2, 3, 3, 29] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h19 : Between 25 2089 := extend h18 prime18 (by decide)
  have prime19 : Nat.Prime 2689 := certify 2689 19 12 [2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h20 : Between 25 2689 := extend h19 prime19 (by decide)
  have prime20 : Nat.Prime 3457 := certify 3457 7 12 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h21 : Between 25 3457 := extend h20 prime20 (by decide)
  have prime21 : Nat.Prime 4451 := certify 4451 2 13 [2, 5, 5, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h22 : Between 25 4451 := extend h21 prime21 (by decide)
  have prime22 : Nat.Prime 5741 := certify 5741 2 13 [2, 2, 5, 7, 41] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h23 : Between 25 5741 := extend h22 prime22 (by decide)
  have prime23 : Nat.Prime 7393 := certify 7393 5 13 [2, 2, 2, 2, 2, 3, 7, 11] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h24 : Between 25 7393 := extend h23 prime23 (by decide)
  have prime24 : Nat.Prime 9521 := certify 9521 3 14 [2, 2, 2, 2, 5, 7, 17] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h25 : Between 25 9521 := extend h24 prime24 (by decide)
  have prime25 : Nat.Prime 12277 := certify 12277 2 14 [2, 2, 3, 3, 11, 31] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h26 : Between 25 12277 := extend h25 prime25 (by decide)
  have prime26 : Nat.Prime 15809 := certify 15809 3 14 [2, 2, 2, 2, 2, 2, 13, 19] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h27 : Between 25 15809 := extend h26 prime26 (by decide)
  have prime27 : Nat.Prime 20369 := certify 20369 3 15 [2, 2, 2, 2, 19, 67] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h28 : Between 25 20369 := extend h27 prime27 (by decide)
  have prime28 : Nat.Prime 26261 := certify 26261 2 15 [2, 2, 5, 13, 101] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h29 : Between 25 26261 := extend h28 prime28 (by decide)
  have prime29 : Nat.Prime 33857 := certify 33857 3 16 [2, 2, 2, 2, 2, 2, 23, 23] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h30 : Between 25 33857 := extend h29 prime29 (by decide)
  have prime30 : Nat.Prime 43661 := certify 43661 2 16 [2, 2, 5, 37, 59] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h31 : Between 25 43661 := extend h30 prime30 (by decide)
  have prime31 : Nat.Prime 56249 := certify 56249 3 16 [2, 2, 2, 79, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h32 : Between 25 56249 := extend h31 prime31 (by decide)
  have prime32 : Nat.Prime 72469 := certify 72469 6 17 [2, 2, 3, 3, 3, 11, 61] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h33 : Between 25 72469 := extend h32 prime32 (by decide)
  have prime33 : Nat.Prime 93481 := certify 93481 35 17 [2, 2, 2, 3, 5, 19, 41] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h34 : Between 25 93481 := extend h33 prime33 (by decide)
  have prime34 : Nat.Prime 120473 := certify 120473 3 17 [2, 2, 2, 11, 37, 37] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h35 : Between 25 120473 := extend h34 prime34 (by decide)
  have prime35 : Nat.Prime 155383 := certify 155383 6 18 [2, 3, 19, 29, 47] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h36 : Between 25 155383 := extend h35 prime35 (by decide)
  have prime36 : Nat.Prime 200363 := certify 200363 2 18 [2, 17, 71, 83] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h37 : Between 25 200363 := extend h36 prime36 (by decide)
  have prime37 : Nat.Prime 258421 := certify 258421 2 18 [2, 2, 3, 5, 59, 73] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h38 : Between 25 258421 := extend h37 prime37 (by decide)
  have prime38 : Nat.Prime 333337 := certify 333337 5 19 [2, 2, 2, 3, 17, 19, 43] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h39 : Between 25 333337 := extend h38 prime38 (by decide)
  have prime39 : Nat.Prime 429971 := certify 429971 2 19 [2, 5, 19, 31, 73] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h40 : Between 25 429971 := extend h39 prime39 (by decide)
  have prime40 : Nat.Prime 554269 := certify 554269 6 20 [2, 2, 3, 11, 13, 17, 19] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h41 : Between 25 554269 := extend h40 prime40 (by decide)
  have prime41 : Nat.Prime 714971 := certify 714971 2 20 [2, 5, 19, 53, 71] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h42 : Between 25 714971 := extend h41 prime41 (by decide)
  have prime42 : Nat.Prime 921911 := certify 921911 14 20 [2, 5, 11, 17, 17, 29] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h43 : Between 25 921911 := extend h42 prime42 (by decide)
  have prime43 : Nat.Prime 1189189 := certify 1189189 2 21 [2, 2, 3, 3, 3, 7, 11, 11, 13] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h44 : Between 25 1189189 := extend h43 prime43 (by decide)
  have prime44 : Nat.Prime 1533871 := certify 1533871 6 21 [2, 3, 3, 3, 5, 13, 19, 23] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h45 : Between 25 1533871 := extend h44 prime44 (by decide)
  have prime45 : Nat.Prime 1978597 := certify 1978597 2 21 [2, 2, 3, 3, 17, 53, 61] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h46 : Between 25 1978597 := extend h45 prime45 (by decide)
  have prime46 : Nat.Prime 2551987 := certify 2551987 3 22 [2, 3, 3, 3, 3, 3, 59, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h47 : Between 25 2551987 := extend h46 prime46 (by decide)
  have prime47 : Nat.Prime 3291793 := certify 3291793 5 22 [2, 2, 2, 2, 3, 7, 97, 101] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h48 : Between 25 3291793 := extend h47 prime47 (by decide)
  have prime48 : Nat.Prime 4246273 := certify 4246273 5 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 97] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h49 : Between 25 4246273 := extend h48 prime48 (by decide)
  have prime49 : Nat.Prime 5477629 := certify 5477629 7 23 [2, 2, 3, 13, 13, 37, 73] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h50 : Between 25 5477629 := extend h49 prime49 (by decide)
  have prime50 : Nat.Prime 7065601 := certify 7065601 19 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 23] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h51 : Between 25 7065601 := extend h50 prime50 (by decide)
  have prime51 : Nat.Prime 9114491 := certify 9114491 6 24 [2, 5, 7, 7, 11, 19, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h52 : Between 25 9114491 := extend h51 prime51 (by decide)
  have prime52 : Nat.Prime 11757521 := certify 11757521 3 24 [2, 2, 2, 2, 5, 47, 53, 59] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h53 : Between 25 11757521 := extend h52 prime52 (by decide)
  have prime53 : Nat.Prime 15165697 := certify 15165697 5 24 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 13, 31] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h54 : Between 25 15165697 := extend h53 prime53 (by decide)
  have prime54 : Nat.Prime 19563433 := certify 19563433 5 25 [2, 2, 2, 3, 7, 23, 61, 83] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h55 : Between 25 19563433 := extend h54 prime54 (by decide)
  have prime55 : Nat.Prime 25236667 := certify 25236667 2 25 [2, 3, 3, 7, 7, 13, 31, 71] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h56 : Between 25 25236667 := extend h55 prime55 (by decide)
  have prime56 : Nat.Prime 32555251 := certify 32555251 2 25 [2, 3, 3, 3, 5, 5, 5, 7, 13, 53] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h57 : Between 25 32555251 := extend h56 prime56 (by decide)
  have prime57 : Nat.Prime 41994551 := certify 41994551 7 26 [2, 5, 5, 13, 23, 53, 53] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h58 : Between 25 41994551 := extend h57 prime57 (by decide)
  have prime58 : Nat.Prime 54172801 := certify 54172801 17 26 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 19] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h59 : Between 25 54172801 := extend h58 prime58 (by decide)
  have prime59 : Nat.Prime 69882913 := certify 69882913 5 27 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 11, 19, 43] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h60 : Between 25 69882913 := extend h59 prime59 (by decide)
  have prime60 : Nat.Prime 90148241 := certify 90148241 3 27 [2, 2, 2, 2, 5, 7, 7, 13, 29, 61] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h61 : Between 25 90148241 := extend h60 prime60 (by decide)
  have prime61 : Nat.Prime 116289181 := certify 116289181 10 27 [2, 2, 3, 3, 5, 7, 17, 61, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h62 : Between 25 116289181 := extend h61 prime61 (by decide)
  have prime62 : Nat.Prime 150012721 := certify 150012721 14 28 [2, 2, 2, 2, 3, 3, 5, 11, 13, 31, 47] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h63 : Between 25 150012721 := extend h62 prime62 (by decide)
  have prime63 : Nat.Prime 193511033 := certify 193511033 3 28 [2, 2, 2, 11, 13, 47, 59, 61] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h64 : Between 25 193511033 := extend h63 prime63 (by decide)
  have prime64 : Nat.Prime 249628501 := certify 249628501 2 28 [2, 2, 3, 3, 3, 5, 5, 5, 11, 41, 41] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h65 : Between 25 249628501 := extend h64 prime64 (by decide)
  have prime65 : Nat.Prime 322014001 := certify 322014001 31 29 [2, 2, 2, 2, 3, 5, 5, 5, 7, 11, 17, 41] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h66 : Between 25 322014001 := extend h65 prime65 (by decide)
  have prime66 : Nat.Prime 415387729 := certify 415387729 17 29 [2, 2, 2, 2, 3, 3, 7, 19, 23, 23, 41] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h67 : Between 25 415387729 := extend h66 prime66 (by decide)
  have prime67 : Nat.Prime 535847401 := certify 535847401 13 29 [2, 2, 2, 3, 3, 3, 3, 5, 5, 11, 31, 97] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h68 : Between 25 535847401 := extend h67 prime67 (by decide)
  have prime68 : Nat.Prime 691228081 := certify 691228081 17 30 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 31, 31, 37] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h69 : Between 25 691228081 := extend h68 prime68 (by decide)
  have prime69 : Nat.Prime 891673201 := certify 891673201 28 30 [2, 2, 2, 2, 3, 3, 5, 5, 11, 11, 23, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h70 : Between 25 891673201 := extend h69 prime69 (by decide)
  have prime70 : Nat.Prime 1150258429 := certify 1150258429 7 31 [2, 2, 3, 3, 3, 11, 11, 23, 43, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h71 : Between 25 1150258429 := extend h70 prime70 (by decide)
  have prime71 : Nat.Prime 1483826161 := certify 1483826161 17 31 [2, 2, 2, 2, 3, 5, 31, 53, 53, 71] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h72 : Between 25 1483826161 := extend h71 prime71 (by decide)
  have prime72 : Nat.Prime 1914112441 := certify 1914112441 13 31 [2, 2, 2, 3, 3, 5, 19, 23, 23, 23, 23] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h73 : Between 25 1914112441 := extend h72 prime72 (by decide)
  have prime73 : Nat.Prime 2469200329 := certify 2469200329 11 32 [2, 2, 2, 3, 3, 3, 7, 19, 23, 37, 101] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h74 : Between 25 2469200329 := extend h73 prime73 (by decide)
  have prime74 : Nat.Prime 3185252227 := certify 3185252227 2 32 [2, 3, 3, 13, 17, 17, 19, 37, 67] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h75 : Between 25 3185252227 := extend h74 prime74 (by decide)
  have prime75 : Nat.Prime 4108968631 := certify 4108968631 3 32 [2, 3, 3, 5, 13, 23, 43, 53, 67] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h76 : Between 25 4108968631 := extend h75 prime75 (by decide)
  have prime76 : Nat.Prime 5300561771 := certify 5300561771 7 33 [2, 5, 7, 7, 47, 47, 59, 83] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h77 : Between 25 5300561771 := extend h76 prime76 (by decide)
  have prime77 : Nat.Prime 6837679567 := certify 6837679567 3 33 [2, 3, 3, 29, 53, 59, 59, 71] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h78 : Between 25 6837679567 := extend h77 prime77 (by decide)
  have prime78 : Nat.Prime 8820603433 := certify 8820603433 10 34 [2, 2, 2, 3, 3, 3, 73, 73, 79, 97] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h79 : Between 25 8820603433 := extend h78 prime78 (by decide)
  have prime79 : Nat.Prime 11378572927 := certify 11378572927 12 34 [2, 3, 7, 7, 7, 23, 37, 73, 89] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h80 : Between 25 11378572927 := extend h79 prime79 (by decide)
  have prime80 : Nat.Prime 14678350849 := certify 14678350849 11 34 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 53, 53] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h81 : Between 25 14678350849 := extend h80 prime80 (by decide)
  have prime81 : Nat.Prime 18935055751 := certify 18935055751 12 35 [2, 3, 5, 5, 5, 13, 13, 31, 61, 79] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h82 : Between 25 18935055751 := extend h81 prime81 (by decide)
  have prime82 : Nat.Prime 24426220729 := certify 24426220729 19 35 [2, 2, 2, 3, 7, 13, 47, 47, 61, 83] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h83 : Between 25 24426220729 := extend h82 prime82 (by decide)
  have prime83 : Nat.Prime 31509817051 := certify 31509817051 2 35 [2, 3, 5, 5, 17, 53, 53, 53, 83] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h84 : Between 25 31509817051 := extend h83 prime83 (by decide)
  exact h84

theorem prime_interval {x : ℝ} (hx : 25≤x) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p:ℝ) < 13*x/10 := by
  by_cases h : 6*16^8≤x
  · exact large_prime h
  · exact table x hx (by norm_num at h ⊢; linarith)
end DeVlieger

namespace DeVlieger

structure State (d : ℕ) (K : ℝ) : Prop where
  pos : 0<d
  sqfree : Squarefree d
  weight : 2*(d.totient:ℝ)*(K-1)=(d:ℝ)*K
  factors : ∀ p : ℕ, p.Prime → p ∣ d → (p:ℝ)<K

private noncomputable def update (K : ℝ) (p : ℕ) := K*((p:ℝ)-1)/((p:ℝ)-K)

private theorem update_id {K : ℝ} {p : ℕ} (hp : K<(p:ℝ)) :
    update K p = K + K*(K-1)/((p:ℝ)-K) := by
  unfold update
  field_simp [sub_ne_zero.mpr hp.ne']; ring

private theorem extendState {K : ℝ} {p d : ℕ} (h : State d K) (hp : Nat.Prime p)
    (hadd : K < (p:ℝ)) (hnew : (p:ℝ)<update K p) : State (d*p) (update K p) := by
  have hcop := (hp.coprime_iff_not_dvd.mpr (fun hpd => (h.factors p hp hpd).asymm hadd)).symm
  refine ⟨Nat.mul_pos h.pos hp.pos,(Nat.squarefree_mul hcop).mpr ⟨h.sqfree,hp.prime.squarefree⟩,?_,?_⟩
  · rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_le,
        Nat.cast_one]
    unfold update
    field_simp [sub_ne_zero.mpr hadd.ne']
    nlinarith only [congrArg (fun z : ℝ => z*((p:ℝ)-1)*p) h.weight]
  · intro r hr hrd
    rcases hr.dvd_mul.mp hrd with hd | hh
    · exact (h.factors r hr hd).trans (hadd.trans hnew)
    · have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp hh
      simpa [he] using hnew

abbrev PrimeSupply := ∀ {x : ℝ}, 25≤x →
  ∃ p : ℕ, p.Prime ∧ x<p ∧ (p:ℝ)<13*x/10

theorem seek (supply : PrimeSupply) (q d : ℕ) (K : ℝ)
    (st : State d K) (hK : 25≤K) (hlim : K < 3*(q:ℝ)/4) :
    ∃ e : ℕ, ∃ z : ℝ, State e z ∧ (q:ℝ)<z ∧ ∀ p : ℕ, p.Prime → p ∣ e → p<q := by
  by_cases step : K < (q:ℝ)/4
  · obtain ⟨p,hp,hl,hu⟩ := supply (x:=3*K/2) (by linarith)
    have hkp : K<(p:ℝ) := by linarith
    have hu0 : update K p > 2*K := by
      suffices K < K*(K-1)/((p:ℝ)-K) by rw [update_id hkp]; linarith
      apply (lt_div_iff₀ (sub_pos.mpr hkp)).mpr
      nlinarith [mul_pos (by linarith : 0<K) (by linarith : 0<39*K/20-p)]
    have hu1 : update K p < 3*K := by
      suffices K*(K-1)/((p:ℝ)-K) < 2*K by rw [update_id hkp]; linarith
      apply (div_lt_iff₀ (sub_pos.mpr hkp)).mpr
      nlinarith [mul_pos (by linarith : 0<K) (by linarith : 0<(p:ℝ)-3*K/2)]
    exact seek supply q (d*p) (update K p) (extendState st hp hkp (by linarith)) (by linarith) (by linarith)
  · obtain ⟨p,hp,hkp,hpup⟩ := supply hK
    have hfin : (q:ℝ) < update K p := by
      suffices (q:ℝ)-K < K*(K-1)/((p:ℝ)-K) by rw [update_id hkp]; linarith
      apply (lt_div_iff₀ (sub_pos.mpr hkp)).mpr
      push Not at step
      nlinarith [mul_nonneg (show 0≤4*K-q by linarith) (sub_nonneg.mpr hkp.le),
        mul_nonneg (show 0≤13*K/10-p by linarith) (show 0≤3*K by linarith)]
    have hpq : (p:ℝ)<q := by linarith
    refine ⟨d*p,update K p,extendState st hp hkp (hpq.trans hfin), hfin,?_⟩
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h | h
    · exact_mod_cast (st.factors r hr h).trans (hkp.trans hpq)
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]; exact_mod_cast hpq
termination_by q-⌊K⌋₊
decreasing_by
  have hnew : ⌊K⌋₊ < ⌊update K p⌋₊ := by
    apply Nat.succ_le_iff.mp
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (show 0≤K by linarith)]
  have hold : ⌊K⌋₊ < q := (Nat.floor_lt (by linarith)).mpr (by linarith)
  omega

end DeVlieger

namespace DeVlieger
open OMA.S_oeis_a325237
set_option maxRecDepth 8192 in
private theorem seed15 : State 15 16 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · have h : Nat.totient 15 = 8 := by decide +kernel
    rw [h]; norm_num
  · intro p hp h
    have hh := Nat.mem_primeFactors.mpr ⟨hp,h,(by decide +kernel : 15≠0)⟩
    rw [show Nat.primeFactors 15 = {3,5} by decide +kernel] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> norm_num

set_option maxRecDepth 8192 in
private theorem seed231 : State 231 (80/3) := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · have h : Nat.totient 231 = 120 := by decide +kernel
    rw [h]; norm_num
  · intro p hp h
    have hh := Nat.mem_primeFactors.mpr ⟨hp,h,(by decide +kernel : 231≠0)⟩
    rw [show Nat.primeFactors 231 = {3,7,11} by decide +kernel] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 8192 in
private theorem seed255 : State 255 256 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · have h : Nat.totient 255 = 128 := by decide +kernel
    rw [h]; norm_num
  · intro p hp h
    have hh := Nat.mem_primeFactors.mpr ⟨hp,h,(by decide +kernel : 255≠0)⟩
    rw [show Nat.primeFactors 255 = {3,5,17} by decide +kernel] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 8192 in
theorem witnesses (supply : PrimeSupply) (q : ℕ) (hq : q.Prime) (hq7 : 7≤q) :
    ∃ d : ℕ, ∃ K : ℝ, State d K ∧ (q:ℝ)<K ∧ ∀ p : ℕ, p.Prime → p ∣ d → p<q := by
  by_cases h : 107≤q
  · exact seek supply q 231 (80/3) seed231 (by norm_num) (by linarith [show (107:ℝ)≤q by exact_mod_cast h])
  by_cases ha : q≤13
  · refine ⟨15,16,seed15,by exact_mod_cast (by omega : q<16),?_⟩
    intro p hp hd
    have h := Nat.mem_primeFactors.mpr ⟨hp,hd,(by decide +kernel : 15≠0)⟩
    rw [show Nat.primeFactors 15 = {3,5} by decide +kernel] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  by_cases hb : q≤17
  · have : q=17 := by interval_cases q <;> norm_num at *
    subst q
    refine ⟨231,80/3,seed231,by norm_num,?_⟩
    intro p hp hd
    have h := Nat.mem_primeFactors.mpr ⟨hp,hd,(by decide +kernel : 231≠0)⟩
    rw [show Nat.primeFactors 231 = {3,7,11} by decide +kernel] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  · refine ⟨255,256,seed255,by exact_mod_cast (by omega : q<256),?_⟩
    intro p hp hd
    have h := Nat.mem_primeFactors.mpr ⟨hp,hd,(by decide +kernel : 255≠0)⟩
    rw [show Nat.primeFactors 255 = {3,5,17} by decide +kernel] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega

theorem result (supply : PrimeSupply) : type_of% @OMA.S_oeis_a325237.main := by
  intro n k hn cand hmin
  let q := Nat.nth Nat.Prime (n-1)
  have hq : q.Prime := Nat.prime_nth_prime _
  have hq7 : 7≤q := by
    rw [← Nat.nth_prime_three_eq_seven]
    apply Nat.nth_monotone Nat.infinite_setOfPred_prime
    omega
  by_contra hnot
  have h2 : 2∣k := even_iff_two_dvd.mp ((Nat.not_odd_iff_even).mp hnot)
  obtain ⟨sk,hqk,hbound,hgap⟩ := cand
  have qd : q∣k := hqk
  have cop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h |> (by omega : 2≠q))
  obtain ⟨s,hs⟩ := cop.mul_dvd_of_dvd_of_dvd h2 qd
  have ks : 0 < k := Nat.pos_of_ne_zero sk.ne_zero
  have sc : Nat.Coprime (2*q) s := Nat.coprime_of_squarefree_mul (hs ▸ sk)
  have skformula : k.totient = (q-1)*s.totient := by
    rw [hs,Nat.totient_mul sc,Nat.totient_mul cop,Nat.totient_prime hq]; simp
  obtain ⟨d,K,st,hK,hprime⟩ := witnesses supply q hq hq7
  have hqd : ¬q∣d := fun h => (lt_irrefl _ (hprime q hq h))
  have dc := (hq.coprime_iff_not_dvd.mpr hqd).symm
  have td : (d*q).totient = d.totient*(q-1) := by rw [Nat.totient_mul dc,Nat.totient_prime hq]
  have qR : (7:ℝ)≤q := by exact_mod_cast hq7
  have dR : 0<(d:ℝ) := by exact_mod_cast st.pos
  have hdw := st.weight
  have gain : (d:ℝ)<2*d.totient := by
    by_contra! H
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (by linarith : 0≤K-1)]
  have small : 2*(d.totient:ℝ)*((q:ℝ)-1)<d*q := by
    nlinarith [mul_pos (sub_pos.mpr gain) (sub_pos.mpr hK)]
  have gainQ : (d:ℚ)<2*d.totient := by exact_mod_cast gain
  have smallN : 2*d.totient*(q-1)<d*q := by
    exact_mod_cast (show (2:ℝ)*d.totient*((q-1:ℕ):ℝ)<d*q by simpa only [Nat.cast_sub hq.one_le,Nat.cast_one] using small)
  have smallQ : 2*(d.totient:ℚ)*(↑(q-1:ℕ):ℚ)<d*q := by exact_mod_cast smallN
  have ds : (0:ℚ)<d := by exact_mod_cast st.pos
  have qs : (0:ℚ)<q := by exact_mod_cast hq.pos
  have qc : (0:ℚ)<((q-1:ℕ):ℚ) := by exact_mod_cast (show 0<q-1 by omega)
  have ss : 0<s := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hs; omega
  have sR : (0:ℚ)<s := by exact_mod_cast ss
  have sp : (s.totient:ℚ) ≤ s := by exact_mod_cast Nat.totient_le s
  have better : Cand n (d*q) := by
    refine ⟨(Nat.squarefree_mul dc).mpr ⟨st.sqfree,hq.prime.squarefree⟩,dvd_mul_left ..,?_,?_⟩
    · intro p hp h
      rcases hp.dvd_mul.mp h with h | h
      · exact (hprime p hp h).le
      · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h |>.le
    · unfold gap
      rw [td,Nat.cast_mul,Nat.cast_mul]
      apply sub_pos.mpr
      apply (div_lt_iff₀ (mul_pos ds qs)).mpr
      linarith
  have heven : (k.totient:ℚ)/k ≤ ((q-1:ℕ):ℚ)/(2*q) := by
    rw [skformula,hs]; push_cast only [Nat.cast_mul,Nat.cast_ofNat]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show 0≤(2:ℚ)*q*(↑(q-1:ℕ):ℚ) by positivity) (sub_nonneg.mpr sp)]
  have hwin : ((q-1:ℕ):ℚ)/(2*q) < ((d*q).totient:ℚ)/(d*q) := by
    rw [td,Nat.cast_mul]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_pos (show (0:ℚ)<q*(↑(q-1:ℕ):ℚ) by positivity) (sub_pos.mpr gainQ)]
  have h := hmin (d*q) better
  unfold gap at h
  rw [Nat.cast_mul] at h
  linarith
end DeVlieger

theorem OMA.solution : type_of% @OMA.S_oeis_a325237.main :=
  DeVlieger.result DeVlieger.prime_interval
