import OMAStatements.S_oeis_a161622

-- Reduction oeis-a161622.R1 of A161622: consecutive square interval prime-count ratio.
-- Credit: @para1lel
-- Replace the logarithmic weights by a common weight at the left endpoint.

namespace OMA.R_oeis_a161622_R1

open Filter Topology
open OMA.S_oeis_a161622 (R Rq)

/-- The Chebyshev theta mass in two adjacent square intervals is at least a positive multiple of n. -/
def H1 : Prop :=
  let θ (x : ℕ) := ∑ p ∈ x.primesLE, Real.log (p : ℝ)
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (θ ((n + 2) ^ 2) - θ (n ^ 2)) / n

/-- The signed difference of the two Chebyshev theta masses is sublinear in n. -/
def H2 : Prop :=
  let θ (x : ℕ) := ∑ p ∈ x.primesLE, Real.log (p : ℝ)
  Tendsto (fun n : ℕ =>
    ((θ ((n + 1) ^ 2) - θ (n ^ 2)) - (θ ((n + 2) ^ 2) - θ ((n + 1) ^ 2))) / n)
    atTop (𝓝 0)

theorem theta_interval_weight_error {n l u : ℕ} (hn : 1 ≤ n)
    (hl : n ^ 2 ≤ l) (hlu : l ≤ u) (hu : u ≤ (n + 2) ^ 2) :
    let θ (x : ℕ) := ∑ p ∈ x.primesLE, Real.log (p : ℝ)
    let e := θ u - θ l - Real.log ((n : ℝ) ^ 2) * (Nat.primeCounting u - Nat.primeCounting l : ℕ)
    0 ≤ e ∧ e ≤ 64 := by
  let S := u.primesLE \ l.primesLE
  have hsubset := Nat.primesLE_mono hlu
  have hcard : S.card = Nat.primeCounting u - Nat.primeCounting l := by
    rw [show S = u.primesLE \ l.primesLE from rfl, Finset.card_sdiff_of_subset hsubset]
    simp only [Nat.primesLE_card_eq_primeCounting]
  have hs (p : ℕ) (hp : p ∈ S) : l < p ∧ p ≤ u := by
    obtain ⟨hpu, hpl⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨hup, hprime⟩ := Nat.mem_primesLE.1 hpu
    exact ⟨lt_of_not_ge fun h => hpl (Nat.mem_primesLE.2 ⟨h, hprime⟩), hup⟩
  have hlength : (u - l : ℕ) ≤ 8 * n := by
    have hd : (n + 2) ^ 2 ≤ n ^ 2 + 8 * n := by nlinarith
    omega
  have hsize : (S.card : ℝ) ≤ 8 * (n : ℝ) := by
    have hsub : S ⊆ Finset.Ioc l u := fun p hp => Finset.mem_Ioc.2 (hs p hp)
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at h
    exact_mod_cast h.trans hlength
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hpoint (p : ℕ) (hp : p ∈ S) :
      0 ≤ Real.log (p : ℝ) - Real.log ((n : ℝ) ^ 2) ∧
        Real.log (p : ℝ) - Real.log ((n : ℝ) ^ 2) ≤ 8 / (n : ℝ) := by
    obtain ⟨hpl, hpu⟩ := hs p hp
    have hx : (n : ℝ) ^ 2 ≤ p := by exact_mod_cast hl.trans hpl.le
    have hy : (p : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by exact_mod_cast hpu.trans hu
    have hbase : 0 < (n : ℝ) ^ 2 := by positivity
    have hp' : (0 : ℝ) < p := hbase.trans_le hx
    refine ⟨sub_nonneg.2 (Real.log_le_log hbase hx), ?_⟩
    rw [← Real.log_div hp'.ne' hbase.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hp' hbase)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hbase, add_mul]
    have hscale : 8 / (n : ℝ) * (n : ℝ) ^ 2 = 8 * (n : ℝ) := by
      field_simp <;> ring
    rw [hscale]
    nlinarith only [hy, hn']
  dsimp only
  have hsum : (∑ p ∈ S, Real.log (p : ℝ)) =
      (∑ p ∈ u.primesLE, Real.log (p : ℝ)) - (∑ p ∈ l.primesLE, Real.log (p : ℝ)) := by
    exact eq_sub_of_add_eq (Finset.sum_sdiff hsubset)
  rw [← hsum, ← hcard, mul_comm (Real.log _), ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_sub_distrib]
  · refine ⟨Finset.sum_nonneg fun p hp => (hpoint p hp).1, ?_⟩
    calc
      (∑ p ∈ S, (Real.log (p : ℝ) - Real.log ((n : ℝ) ^ 2))) ≤ ∑ _ ∈ S, 8 / (n : ℝ) :=
        Finset.sum_le_sum fun p hp => (hpoint p hp).2
      _ ≤ 64 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hpos]
        nlinarith only [hsize]

theorem bounded_nonnegative_div_tendsto_zero {e : ℕ → ℝ} (h : ∀ᶠ n in atTop, 0 ≤ e n ∧ e n ≤ 64) :
    Tendsto (fun n : ℕ => e n / n) atTop (𝓝 0) := by
  apply squeeze_zero' (h.mono fun n hn => div_nonneg hn.1 (Nat.cast_nonneg n)) _
    (tendsto_const_div_atTop_nhds_zero_nat 64)
  exact h.mono fun n hn => div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161622.main := by
  rintro ⟨c, hc, hm⟩ hd
  let θ (x : ℕ) := ∑ p ∈ x.primesLE, Real.log (p : ℝ)
  let C (n : ℕ) : ℕ := Nat.primeCounting ((n + 1) ^ 2) - Nat.primeCounting (n ^ 2)
  let w (n : ℕ) := Real.log ((n : ℝ) ^ 2) / n
  let A (n : ℕ) := w n * C n
  let B (n : ℕ) := w n * C (n + 1)
  let U (n : ℕ) := (θ ((n + 1) ^ 2) - θ (n ^ 2)) / n
  let V (n : ℕ) := (θ ((n + 2) ^ 2) - θ ((n + 1) ^ 2)) / n
  have hsq (n i j : ℕ) (h : i ≤ j) : (n + i) ^ 2 ≤ (n + j) ^ 2 := by
    gcongr
  have hE₀ : Tendsto (fun n => U n - A n) atTop (𝓝 0) := by
    have h := bounded_nonnegative_div_tendsto_zero (e := fun n =>
        θ ((n + 1) ^ 2) - θ (n ^ 2) - Real.log ((n : ℝ) ^ 2) * C n) (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact theta_interval_weight_error hn le_rfl (by simpa using hsq n 0 1 (by decide))
        (hsq n 1 2 (by decide)))
    apply h.congr
    intro n
    dsimp [A, U, w]
    ring
  have hE₁ : Tendsto (fun n => V n - B n) atTop (𝓝 0) := by
    have h := bounded_nonnegative_div_tendsto_zero (e := fun n =>
        θ ((n + 2) ^ 2) - θ ((n + 1) ^ 2) - Real.log ((n : ℝ) ^ 2) * C (n + 1)) (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact theta_interval_weight_error hn (by simpa using hsq n 0 1 (by decide))
        (hsq n 1 2 (by decide)) le_rfl)
    apply h.congr
    intro n
    dsimp [B, V, w]
    ring
  have hd' : Tendsto (fun n => U n - V n) atTop (𝓝 0) := by
    apply hd.congr
    intro n
    simp only [U, V, θ, sub_div]
  have hbalanced : Tendsto (fun n => A n - B n) atTop (𝓝 0) := by
    have h := hd'.sub (hE₀.sub hE₁)
    simp only [sub_zero] at h
    apply h.congr
    intro n
    ring
  have hm' : ∀ᶠ n in atTop, c ≤ U n + V n := by
    filter_upwards [hm] with n hn
    convert hn using 1
    dsimp [U, V]
    ring
  have herr : ∀ᶠ n in atTop, U n - A n + (V n - B n) < c / 2 := by
    have h := hE₀.add hE₁
    simp only [add_zero] at h
    exact h.eventually_lt_const (by positivity)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hm', herr, Metric.tendsto_nhds.1 hbalanced (ε * c) (by positivity)] with n hmₙ heₙ hbₙ
  have hden : c / 2 < A n + B n := by linarith only [hmₙ, heₙ]
  have hpos : 0 < A n + B n := by linarith
  have hw : w n ≠ 0 := by
    intro h
    simp only [A, B, h, zero_mul, add_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hsplit : Nat.primeCounting ((n + 2) ^ 2) - Nat.primeCounting (n ^ 2) = C n + C (n + 1) := by
    have h₀ : Nat.primeCounting (n ^ 2) ≤ Nat.primeCounting ((n + 1) ^ 2) :=
      Nat.monotone_primeCounting (by simpa using hsq n 0 1 (by decide))
    have h₁ := Nat.monotone_primeCounting (hsq n 1 2 (by decide))
    change _ = (Nat.primeCounting ((n + 1) ^ 2) - Nat.primeCounting (n ^ 2)) +
      (Nat.primeCounting ((n + 2) ^ 2) - Nat.primeCounting ((n + 1) ^ 2))
    omega
  have hr : R n = A n / (A n + B n) := by
    simp only [R, Rq, Rat.cast_div, Rat.cast_natCast, hsplit, Nat.cast_add, Rat.cast_add,
      A, B, ← mul_add, mul_div_mul_left _ _ hw, C]
  have heq : A n / (A n + B n) - 1 / 2 = (A n - B n) / (2 * (A n + B n)) := by
    field_simp [hpos.ne']
    ring
  have hpos' : 0 < 2 * (A n + B n) := by positivity
  rw [Real.dist_eq, hr, heq, abs_div, abs_of_pos hpos', div_lt_iff₀ hpos']
  simp only [Real.dist_eq, sub_zero] at hbₙ
  exact hbₙ.trans (mul_lt_mul_of_pos_left (by linarith only [hden]) hε)

end OMA.R_oeis_a161622_R1
