import OMAStatements.S_oeis_a356459

-- Problem: A356459
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): with e = k/d, a(n)/n! = sum_{e<=n} T(floor(n/e))/e!, T(m) = m(m+1)/2
-- (swap the sums and reindex k = j*e). Then a(n)/(n! n^2) = sum_e F n e with
-- F n e -> 1/(2 e^2 e!) and 0 <= F n e <= 1/e!, so by dominated convergence (Tannery)
-- a(n)/(n! n^2) -> c = sum_{e>=1} 1/(2 e^2 e!) = 0.57325...; 8 terms plus a factorial tail
-- give 0.5732 <= c < 0.5733.

open Finset Filter Topology

namespace OMA.Oeis_a356459Proof
open OMA.S_oeis_a356459

noncomputable def Tr (m : ℕ) : ℝ := ∑ j ∈ Ioc 0 m, (j : ℝ)

lemma Tr_eq (m : ℕ) : Tr m = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp [Tr]
  | succ m ih =>
    rw [Tr, sum_Ioc_succ_top (Nat.zero_le m), ← Tr, ih]
    push_cast; ring

lemma reindex (n : ℕ) :
    ((a n : ℕ) : ℝ) / (n.factorial : ℝ) = ∑ e ∈ Icc 1 n, Tr (n / e) / (e.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have e1 : ((a n : ℕ) : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, (d : ℝ) / ((k / d).factorial : ℝ) := by
    rw [div_eq_iff hn, a, Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [mem_Icc] at hk
    have hdk : k / d ≤ n := (Nat.div_le_self k d).trans hk.2
    rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hdk) (by positivity)]
    field_simp
  rw [e1]
  have e2 : ∀ k ∈ Icc 1 n, ∑ d ∈ k.divisors, (d : ℝ) / ((k / d).factorial : ℝ) =
      ∑ e ∈ k.divisors, ((k / e : ℕ) : ℝ) / (e.factorial : ℝ) := by
    intro k hk
    rw [← Nat.sum_div_divisors k (fun e => ((k / e : ℕ) : ℝ) / (e.factorial : ℝ))]
    apply sum_congr rfl
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.mp hd).2]
  rw [sum_congr rfl e2]
  rw [sum_comm' (t' := Icc 1 n) (s' := fun e => (Icc 1 n).filter (fun k => e ∣ k))]
  · apply sum_congr rfl
    intro e he
    rw [← sum_div, Tr]
    congr 1
    rw [mem_Icc] at he
    apply sum_nbij' (fun k => k / e) (fun j => j * e)
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      simp only [mem_Ioc]
      obtain ⟨j, rfl⟩ := hk.2
      rw [Nat.mul_div_cancel_left _ (by omega)]
      constructor
      · rcases Nat.eq_zero_or_pos j with rfl | h
        · omega
        · exact h
      · rw [Nat.le_div_iff_mul_le (by omega)]; linarith
    · intro j hj
      simp only [mem_Ioc] at hj
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, Dvd.intro_left j rfl⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp hj.2
      exact this
    · intro k hk
      simp only [mem_filter] at hk
      exact Nat.div_mul_cancel hk.2
    · intro j _
      exact Nat.mul_div_cancel j (by omega)
    · intro k _; rfl
  · intro k e
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hk, h3, h4⟩
      have := Nat.le_of_dvd (by omega) h3
      have : 0 < e := Nat.pos_of_dvd_of_pos h3 (by omega)
      exact ⟨⟨hk, h3⟩, by omega, by omega⟩
    · rintro ⟨⟨hk, h3⟩, he⟩
      exact ⟨hk, h3, by omega⟩

noncomputable def F (n e : ℕ) : ℝ := Tr (n / e) / ((e.factorial : ℝ) * (n : ℝ) ^ 2)
noncomputable def G (e : ℕ) : ℝ := 1 / (2 * (e : ℝ) ^ 2 * (e.factorial : ℝ))

lemma A1 (n : ℕ) : ((a n : ℕ) : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2) = ∑' e, F n e := by
  rw [← div_div, reindex, sum_div]
  rw [tsum_eq_sum (s := Icc 1 n)]
  · apply sum_congr rfl; intro e _; unfold F; rw [div_div]
  · intro e he
    rw [mem_Icc] at he
    unfold F
    have : n / e = 0 := by
      rcases Nat.eq_zero_or_pos e with rfl | h
      · simp
      · exact Nat.div_eq_of_lt (by omega)
    rw [this, Tr_eq]; simp

lemma div_tendsto (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (1 / d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : Tendsto (fun n : ℕ => 1 / (d : ℝ) - 1 / n) atTop (𝓝 (1 / d)) := by
    simpa using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
    have h2 : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast h1
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', div_sub_div _ _ hd0.ne' hn0.ne', div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hn0 hd0, one_mul]
    have := Nat.div_mul_le_self n d
    have : ((n / d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast this
    linarith

lemma F_tendsto (e : ℕ) : Tendsto (fun n => F n e) atTop (𝓝 (G e)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [F, G, Tr_eq]
  · have h1 := div_tendsto e he
    have h2 : Tendsto (fun n : ℕ => (((n / e : ℕ) : ℝ) + 1) / n) atTop (𝓝 (1 / e)) := by
      have := h1.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards with n
      rw [add_div]
    have h3 := ((h1.mul h2).div_const (2 * (e.factorial : ℝ)))
    have hv : 1 / (e : ℝ) * (1 / e) / (2 * (e.factorial : ℝ)) = G e := by
      unfold G; field_simp
    rw [hv] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
    unfold F; rw [Tr_eq]; field_simp

lemma F_bound (n e : ℕ) : ‖F n e‖ ≤ 1 / (e.factorial : ℝ) := by
  have hF0 : 0 ≤ F n e := by unfold F; rw [Tr_eq]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hF0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [F]
  unfold F
  rw [Tr_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hB : n / e ≤ n := Nat.div_le_self n e
  have hB' : ((n / e : ℕ) : ℝ) ≤ n := by exact_mod_cast hB
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : (0 : ℝ) ≤ ((n / e : ℕ) : ℝ) := by positivity
  have hf : (0 : ℝ) < e.factorial := by positivity
  have : ((n / e : ℕ) : ℝ) * (((n / e : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  calc ((n / e : ℕ) : ℝ) * (((n / e : ℕ) : ℝ) + 1) / 2 * (e.factorial : ℝ)
      ≤ 2 * (n : ℝ) ^ 2 / 2 * (e.factorial : ℝ) := by gcongr
    _ = 1 * ((e.factorial : ℝ) * (n : ℝ) ^ 2) := by ring

lemma summable_inv_fact : Summable (fun m : ℕ => 1 / (m.factorial : ℝ)) := by
  simpa using Real.summable_pow_div_factorial 1

lemma G_nonneg (e : ℕ) : 0 ≤ G e := by unfold G; positivity

lemma G_le (e : ℕ) : G e ≤ 1 / (e.factorial : ℝ) := by
  unfold G
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · have h1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    apply one_div_le_one_div_of_le (by positivity)
    have hf : (0 : ℝ) < e.factorial := by positivity
    have h2 : (1 : ℝ) ≤ 2 * (e : ℝ) ^ 2 := by nlinarith
    nlinarith

lemma summable_G : Summable G :=
  Summable.of_nonneg_of_le G_nonneg G_le summable_inv_fact

lemma tail_le : ∑' i, G (i + 9) ≤ 1 / (Nat.factorial 9 : ℝ) * (1 - 1 / 10)⁻¹ := by
  have hb : ∀ i, G (i + 9) ≤ 1 / (Nat.factorial 9 : ℝ) * (1 / 10) ^ i := by
    intro i
    refine (G_le _).trans ?_
    have := Nat.factorial_mul_pow_le_factorial (m := 9) (n := i)
    rw [show 9 + i = i + 9 by ring] at this
    have h2 : (10 : ℝ) ^ i * (Nat.factorial 9 : ℝ) ≤ ((i + 9).factorial : ℝ) := by
      calc (10 : ℝ) ^ i * (Nat.factorial 9 : ℝ) = ((Nat.factorial 9 * (9 + 1) ^ i : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ _ := by exact_mod_cast this
    rw [div_pow, one_pow, div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) (by positivity)]
    linarith
  have hs : Summable (fun i : ℕ => 1 / (Nat.factorial 9 : ℝ) * (1 / 10) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' i, G (i + 9) ≤ ∑' i : ℕ, 1 / (Nat.factorial 9 : ℝ) * (1 / 10) ^ i :=
        Summable.tsum_le_tsum hb ((summable_nat_add_iff 9).mpr summable_G) hs
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]

theorem c_bounds : (0.5732 : ℝ) ≤ ∑' e, G e ∧ ∑' e, G e < 0.5733 := by
  have hsplit := (summable_G.sum_add_tsum_nat_add 9).symm
  have ht0 : 0 ≤ ∑' i, G (i + 9) := tsum_nonneg (fun i => G_nonneg _)
  have ht1 := tail_le
  rw [hsplit]
  generalize ∑' i, G (i + 9) = tail at ht0 ht1 ⊢
  simp only [sum_range_succ, sum_range_zero, G] at *
  norm_num [Nat.factorial] at *
  constructor <;> linarith

theorem limit : Tendsto (fun n : ℕ => ((a n : ℕ) : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ 2)) atTop
    (𝓝 (∑' e, G e)) := by
  simp only [A1]
  exact tendsto_tsum_of_dominated_convergence summable_inv_fact F_tendsto
    (Eventually.of_forall (fun n e => F_bound n e))


end OMA.Oeis_a356459Proof

open OMA.Oeis_a356459Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a356459.main := by
  refine ⟨∑' e, G e, c_bounds.1, c_bounds.2, ?_⟩
  have hc : (∑' e, G e) ≠ 0 := by have := c_bounds.1; intro h; rw [h] at this; norm_num at this
  apply Asymptotics.isEquivalent_of_tendsto_one
  have := (limit.div_const (∑' e, G e))
  rw [div_self hc] at this
  refine this.congr (fun n => ?_)
  simp only [Pi.div_apply]
  rw [div_div, mul_comm ((n.factorial : ℝ) * (n : ℝ) ^ 2), ← mul_assoc]
