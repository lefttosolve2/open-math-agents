import OMAReductions.R_mo_460013_R1

/-!
Separate convergence of capped logarithmic losses, a bound on the discarded
upper tail, and the complexity of approximating the capped mean. The tail bound
recovers the original pressure and reserves one quarter of the dyadic error budget.

Credit: @para1lel. The signed-gas normalization is from @seionwon's parent reduction.
-/

open Filter OMA.S_mo_460013
open scoped Topology Classical

namespace OMA.R_mo_460013_R1_H2_R1

/-- The mean of the capped per-site logarithmic loss converges at every fixed cap. -/
def H1 : Prop :=
  let capped (p m : ℕ) : ℝ :=
    let M := side m
    (∑ b ∈ Finset.univ.filter (@evenSpin M),
      min (-Real.log (gas b)) ((M : ℝ) * 2 ^ (p + 1))) / (2 : ℝ) ^ (M + 1) / M
  ∀ p : ℕ, ∃ c : ℝ, Tendsto (capped p) atTop (𝓝 c)

/-- Configurations above the cap contribute at most one quarter of the dyadic error. -/
def H2 : Prop := ∀ p : ℕ, ∀ᶠ m : ℕ in atTop,
  let M := side m
  (∑ b ∈ Finset.univ.filter (@evenSpin M),
    max 0 (-Real.log (gas b) - (M : ℝ) * 2 ^ (p + 1))) / (2 : ℝ) ^ (M + 1) / M
      ≤ (1 / 4 : ℝ) * (1 / 2) ^ p

/-- A polynomial-time machine approximates the capped averages at the requested precision. -/
def H3 : Prop :=
  let capped (p m : ℕ) : ℝ :=
    let M := side m
    (∑ b ∈ Finset.univ.filter (@evenSpin M),
      min (-Real.log (gas b)) ((M : ℝ) * 2 ^ (p + 1))) / (2 : ℝ) ^ (M + 1) / M
  ∃ a : ℕ → ℤ, Nonempty (Turing.TM2ComputableInPolyTime unaryPrecision signedBinary a) ∧
    ∀ p : ℕ, ∀ᶠ m : ℕ in atTop,
      |(a p : ℝ) / (2 : ℝ) ^ p - capped p m| ≤ (3 / 4 : ℝ) * (1 / 2) ^ p

section

private noncomputable def capped (p m : ℕ) : ℝ :=
  let M := side m
  (∑ b ∈ Finset.univ.filter (@evenSpin M),
    min (-Real.log (gas b)) ((M : ℝ) * 2 ^ (p + 1))) / (2 : ℝ) ^ (M + 1) / M

private noncomputable def excess (p m : ℕ) : ℝ :=
  let M := side m
  (∑ b ∈ Finset.univ.filter (@evenSpin M),
    max 0 (-Real.log (gas b) - (M : ℝ) * 2 ^ (p + 1))) / (2 : ℝ) ^ (M + 1) / M

private noncomputable def budget (p : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2) ^ p

private theorem pressure_split (p m : ℕ) : pressure m = capped p m + excess p m := by
  unfold pressure capped excess
  dsimp only
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro b hb
  let x := -Real.log (gas b)
  let c := (side m : ℝ) * 2 ^ (p + 1)
  change x = min x c + max 0 (x - c)
  rcases le_total x c with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

private theorem excess_nonneg (p m : ℕ) : 0 ≤ excess p m := by
  unfold excess
  exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) (by positivity))
    (by positivity)

private theorem gap_bound (tail : H2) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, dist (pressure m) (capped p m) ≤ budget p := by
  have htail : ∀ᶠ m : ℕ in atTop, excess p m ≤ budget p := tail p
  filter_upwards [htail] with m hm
  rw [Real.dist_eq, pressure_split p m, add_sub_cancel_left, abs_of_nonneg (excess_nonneg p m)]
  exact hm

private theorem budget_tendsto : Tendsto budget atTop (𝓝 0) := by
  change Tendsto (fun p : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ p) atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (1 / 4 : ℝ)

private theorem pressure_cauchy (fixed : H1) (tail : H2) : CauchySeq pressure := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  obtain ⟨p, hp⟩ := (budget_tendsto.eventually_lt_const hquarter).exists
  obtain ⟨d, hd⟩ := fixed p
  have hcap : CauchySeq (capped p) := hd.cauchySeq
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hcap (ε / 2) (half_pos hε)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (gap_bound tail p)
  refine ⟨max K L, ?_⟩
  intro m hm n hn
  have hm' := hL m ((le_max_right K L).trans hm)
  have hn' := hL n ((le_max_right K L).trans hn)
  have hmn := hK m ((le_max_left K L).trans hm) n ((le_max_left K L).trans hn)
  rw [dist_comm (pressure n)] at hn'
  have htri := dist_triangle4 (pressure m) (capped p m) (capped p n) (pressure n)
  linarith

theorem main : H1 → H2 → H3 → OMA.R_mo_460013_R1.H2 := by
  intro fixed tail effective
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (pressure_cauchy fixed tail)
  obtain ⟨a, machine, approx⟩ := effective
  refine ⟨c, ⟨a, machine, fun p => ?_⟩, hc⟩
  have bound : ∀ᶠ m in atTop, |(a p : ℝ) / (2 : ℝ) ^ p - pressure m| ≤ 1 / (2 : ℝ) ^ p := by
    have ha : ∀ᶠ m in atTop,
        |(a p : ℝ) / (2 : ℝ) ^ p - capped p m| ≤ (3 / 4 : ℝ) * (1 / 2) ^ p := approx p
    filter_upwards [ha, gap_bound tail p] with m hm hg
    rw [Real.dist_eq, abs_sub_comm] at hg
    have htri := abs_sub_le ((a p : ℝ) / (2 : ℝ) ^ p) (capped p m) (pressure m)
    rw [budget] at hg
    have hpow : (1 / 2 : ℝ) ^ p = 1 / (2 : ℝ) ^ p := by rw [div_pow, one_pow]
    rw [hpow] at hm hg
    linarith
  exact le_of_tendsto ((tendsto_const_nhds.sub hc).abs) bound

end

end OMA.R_mo_460013_R1_H2_R1
