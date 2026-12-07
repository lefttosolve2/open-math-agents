import FormalConjectures.ErdosProblems.«890»

-- Problem: Erdős Problem 890 — omega limsup (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/890.lean:80 (declaration Erdos890.erdos_890.variants.omega_limsup)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @mucoucah)

/-!
# `limsup ω(n) log log n / log n = 1`

Upper bound (`OMA.up`): splitting the prime factors of `n` at `y`, `OMA.split` gives
`ω(n) log y ≤ y log y + log n`. Take `y = L^a` with `L = log n` and `a = 2/(c+1)`, and use
`log L = o(L^(1-a))`. The result is `ω(n) log L ≤ c L` eventually, for every `c > 1`.

Lower bound (`OMA.low`): for `n = lcmUpto N`, `ω(n) = π(N)` and `log n = ψ(N)`. Mathlib's
Chebyshev bounds give `ψ(N) ≤ π(N) log N` and `ψ(N) ≥ N log 2 - log (N+1) ≥ N^c` for large `N`.
So `ω(n) log log n / log n ≥ log ψ(N) / log N ≥ c`.
-/


open Filter Finset Real Chebyshev
open scoped ArithmeticFunction.omega

lemma OMA.om (n : ℕ) : ω n = #n.primeFactors :=
  n.toFinset_factors ▸ (List.card_toFinset _).symm

lemma OMA.split (n : ℕ) (hn : n ≠ 0) (y : ℝ) (hy : 1 < y) :
    (ω n : ℝ) * log y ≤ y * log y + log n := by
  rw [OMA.om, ← card_filter_add_card_filter_not (s := n.primeFactors) (fun p : ℕ => (p : ℝ) ≤ y)]
  have h1 : (#(n.primeFactors.filter fun p : ℕ => (p : ℝ) ≤ y) : ℝ) ≤ y :=
    (Nat.cast_le.2 ((card_le_card fun p hp => by
      simp only [mem_filter, Nat.mem_primeFactors] at hp
      exact mem_Ioc.2 ⟨hp.1.1.pos, Nat.le_floor hp.2⟩).trans (by simp))).trans (Nat.floor_le (by linarith))
  have h2 : y ^ #(n.primeFactors.filter fun p : ℕ => ¬ (p : ℝ) ≤ y) ≤ n := by
    rw [← prod_const]
    refine (prod_le_prod (fun _ _ => by linarith) fun p hp => (not_le.1 (mem_filter.1 hp).2).le).trans ?_
    rw [← Nat.cast_prod]; exact Nat.cast_le.2 <| Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ (filter_subset (fun p : ℕ => ¬ (p : ℝ) ≤ y) _)).trans (Nat.prod_primeFactors_dvd n))
  have := log_le_log (by positivity) h2
  rw [log_pow] at this
  push_cast
  nlinarith [log_pos hy]

lemma OMA.up (c : ℝ) (hc : 1 < c) : ∀ᶠ n : ℕ in atTop, (ω n : ℝ) * (log (log n) / log n) ≤ c := by
  have ha : 0 < 1 - 2 / (c + 1) := by rw [sub_pos, div_lt_one] <;> linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually
    (((isLittleO_log_rpow_atTop ha).bound (by linarith : 0 < (c - 1) / 2)).and (eventually_gt_atTop 1))),
    eventually_ne_atTop 0] with n ⟨h1, h2⟩ hn
  have := OMA.split n hn (log n ^ (2 / (c + 1))) (one_lt_rpow h2 (by positivity))
  rw [log_rpow (by linarith)] at this
  rw [norm_of_nonneg (log_nonneg h2.le), norm_of_nonneg (by positivity)] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg (by linarith : (0:ℝ) ≤ log n) (2 / (c + 1)))
  rw [mul_left_comm, ← rpow_add (by linarith), add_sub_cancel, rpow_one] at h3
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  have h4 : 0 < log (log n) := log_pos h2
  field_simp at this
  nlinarith

lemma OMA.low (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1) :
    ∃ᶠ n : ℕ in atTop, c ≤ (ω n : ℝ) * (log (log n) / log n) := by
  refine (tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono fun N h =>
    Nat.le_of_dvd (Nat.lcmUpto_pos N) (dvd_lcm (mem_Icc.2 ⟨h, le_rfl⟩))) tendsto_id).frequently
    (Eventually.frequently ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (((tendsto_rpow_atTop (sub_pos.2 hc)).eventually_ge_atTop 8).and (eventually_ge_atTop 6))] with N ⟨h1, h6⟩
  rw [OMA.om, Nat.primeFactors_lcmUpto, Nat.primesLE_card_eq_primeCounting, ← psi_eq_log_lcmUpto]
  have h4 := psi_ge N
  have h5 := psi_le_primeCounting_mul_log N
  have h7 := log_le_sub_one_of_pos (x := (N + 1) / 2) (by positivity)
  rw [log_div (by positivity) (by norm_num)] at h7
  have h8 := log_two_gt_d9
  have h9 : (N : ℝ) ^ c * 8 ≤ N := by
    calc _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ (1 - c) := by gcongr
      _ = N := by rw [← rpow_add (by linarith), add_sub_cancel, rpow_one]
  have h10 : c * log N ≤ log (ψ N) := by
    rw [← log_rpow (by linarith)]; exact log_le_log (by positivity) (by nlinarith [rpow_nonneg (by linarith : (0:ℝ) ≤ N) c])
  have h11 : 0 < ψ N := by nlinarith
  rw [mul_div_assoc', le_div_iff₀ h11]
  nlinarith [mul_le_mul_of_nonneg_left h5 hc0, mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg (Nat.primeCounting N))]

theorem OMA.solution : type_of% @Erdos890.erdos_890.variants.omega_limsup := by
  simp only [← EReal.coe_div, ← EReal.coe_natCast, ← EReal.coe_mul]
  exact le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun x hx => limsup_le_of_le (h :=
      (OMA.up x (by exact_mod_cast hx)).mono fun n h => by exact_mod_cast h))
    (EReal.ge_of_forall_gt_iff_ge.1 fun x hx => le_limsup_of_frequently_le'
      ((OMA.low _ (le_max_right x 0) (max_lt (by exact_mod_cast hx) one_pos)).mono
        fun n h => by exact_mod_cast (le_max_left x 0).trans h))
