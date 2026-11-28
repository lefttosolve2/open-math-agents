import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3

/-! For k ≥ 5 the sharp bound in prime cyclic groups is equivalent to the same
bound for the interval extremal function. The finite comparison at modulus N
uses the entire interval of length N. The return implication uses the larger
Bertrand prime and the Freiman embedding of @pmcao's parent reduction.
Thomas Fredrickson with Codex. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ δ * (N : ℝ) / Real.log (N : ℝ)

def H2 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ r k p

theorem interval_of_prime
    (h : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H2) : H1 := by
  intro k hk δ hδ
  obtain ⟨P, hP⟩ := eventually_atTop.mp (h k hk (δ / 4) (by positivity))
  filter_upwards [eventually_ge_atTop (max P 2)] with N hN
  have hPN := (le_max_left P 2).trans hN
  have hN2 := (le_max_right P 2).trans hN
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (show 1 < k by omega) N
  obtain ⟨E, hEcard, hEfree⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.cyclic_freiman_embed
      (show 4 ≤ k by omega) hlt hS ((apFree_iff (by omega)).mp hf)
  have hraw := hP p (by omega) hp E hEfree
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (N : ℝ) ≤ p := by exact_mod_cast (show N ≤ p by omega)
  have hp4 : (p : ℝ) ≤ 4 * N := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlog := Real.log_le_log (zero_lt_one.trans hNreal) hNp
  rw [hcard, ← hEcard]
  apply hraw.trans
  calc
    _ ≤ (δ / 4) * (4 * N) / Real.log (N : ℝ) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp4 (by positivity))
        (Real.log_pos hNreal) hlog
    _ = _ := by ring

/-- The published super-loglog saving need only be supplied on natural intervals. -/
theorem interval_of_superlog_saving
    (bound : ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) : H1 := by
  intro k hk δ hδ
  obtain ⟨A, c, hA, hc, hb⟩ := bound k hk
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrpow : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hA)).comp ht
  filter_upwards [hb, ht.eventually_ge_atTop (max 1 (-Real.log δ)),
    hrpow.eventually_ge_atTop (2 / c), eventually_ge_atTop (2 : ℕ)] with N hn hlarge hpow hN
  let t := Real.log (Real.log (N : ℝ))
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hlarge
  have htδ : -Real.log δ ≤ t := (le_max_right _ _).trans hlarge
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hcpow : 2 ≤ c * t ^ (A - 1) := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hpow
  have hexp : c * t ^ A ≥ 2 * t := by
    have he : t ^ A = t ^ (A - 1) * t := by
      calc
        t ^ A = t ^ ((A - 1) + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [Real.rpow_add ht0, Real.rpow_one]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hcpow ht0.le]
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hweight : Real.exp (-c * t ^ A) ≤ δ / Real.log (N : ℝ) := by
    calc
      _ ≤ Real.exp (Real.log δ - t) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_log hδ, Real.exp_log hlog]
  have hmul := mul_le_mul_of_nonneg_left hweight (Nat.cast_nonneg N)
  exact hn.trans (hmul.trans_eq (by ring))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H2 := by
  intro interval compare k hk δ hδ
  filter_upwards [interval k hk δ hδ] with p hp hprime E hfree
  have hcard := compare k p (by omega) hprime.pos E hfree
  exact (Nat.cast_le.mpr hcard).trans hp

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1
