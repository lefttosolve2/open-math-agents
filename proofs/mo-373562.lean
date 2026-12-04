import OMAStatements.S_mo_373562

open ArithmeticFunction

namespace OMA.X_mo_373562
open OMA.S_mo_373562

noncomputable def term (s : ℝ) (n : ℕ) : ℝ := vonMangoldt n / ((n : ℝ) ^ s * Real.log n)

theorem term_nonneg (s : ℝ) (n : ℕ) : 0 ≤ term s n := by
  unfold term
  rcases Nat.lt_or_ge n 1 with h | h
  · interval_cases n; simp
  · have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h)
    exact div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) this)

theorem term_le (s : ℝ) (n : ℕ) : term s n ≤ 1 / (n : ℝ) ^ s := by
  unfold term
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp <;> positivity
  · have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast h)
    have hn : 0 < (n : ℝ) ^ s := by positivity
    rw [div_le_div_iff₀ (by positivity) hn]
    have := (vonMangoldt_le_log (n := n))
    nlinarith

theorem term_summable {s : ℝ} (hs : 1 < s) : Summable (term s) :=
  Summable.of_nonneg_of_le (term_nonneg s) (term_le s) (Real.summable_one_div_nat_rpow.2 hs)

def pp19 (x : Nat.Primes × ℕ) : ℕ := (x.1 : ℕ) ^ (x.2 + 1)

theorem pp19_inj : Function.Injective pp19 := by
  rintro ⟨p, a⟩ ⟨q, b⟩ h
  obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.2 q.2 h
  simp only [Prod.mk.injEq]
  exact ⟨Subtype.ext h1, h2⟩

theorem term_supp (s : ℝ) : Function.support (term s) ⊆ Set.range pp19 := by
  intro n hn
  have : vonMangoldt n ≠ 0 := by
    intro h0; apply hn; simp [term, h0]
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (vonMangoldt_ne_zero_iff.1 this)
  refine ⟨((⟨p, hp⟩ : Nat.Primes), k - 1), ?_⟩
  simp only [pp19]
  rw [Nat.sub_add_cancel hk]

theorem term_pp19 {s : ℝ} (x : Nat.Primes × ℕ) :
    term s (pp19 x) = (((x.1 : ℕ) : ℝ) ^ (-s)) ^ (x.2 + 1) / ((x.2 : ℝ) + 1) := by
  obtain ⟨P, k⟩ := x
  obtain ⟨p, hp⟩ := P
  simp only [term, pp19]
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hl : 0 < Real.log p := Real.log_pos hp1
  have hp0 : (0 : ℝ) ≤ p := by positivity
  push_cast
  rw [Real.log_pow, ← Real.rpow_natCast_mul hp0, mul_comm ((k + 1 : ℕ) : ℝ) s,
    Real.rpow_mul_natCast hp0, Real.rpow_neg hp0, inv_pow]
  push_cast
  have : 0 < ((p : ℝ) ^ s) ^ (k + 1) := by positivity
  field_simp

theorem tsum_term {s : ℝ} (hs : 1 < s) :
    ∑' n, term s n = ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
  rw [← pp19_inj.tsum_eq (term_supp s)]
  have hsum : Summable (fun x => term s (pp19 x)) := (term_summable hs).comp_injective pp19_inj
  have hx : ∀ p : Nat.Primes, |((p : ℕ) : ℝ) ^ (-s)| < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    rw [abs_of_pos (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hin : ∀ p : Nat.Primes, HasSum (fun k : ℕ => term s (pp19 (p, k)))
      (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) := by
    intro p
    simp_rw [term_pp19]
    exact Real.hasSum_pow_div_log_of_abs_lt_one (hx p)
  rw [hsum.tsum_prod' (fun p => (hin p).summable)]
  exact tsum_congr fun p => (hin p).tsum_eq

theorem exp_euler {s : ℝ} (hs : 1 < s) :
    Real.exp (∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) = (riemannZeta s).re := by
  have h := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)
  have e : ∀ p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
      ((-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    intro p
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := by positivity
    have hlt : ((p : ℕ) : ℝ) ^ (-s) < 1 := by
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_cpow hp0]
    push_cast; ring_nf
  simp_rw [e] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h
  rw [← h, Complex.ofReal_re]

open MeasureTheory Set


theorem coef_le_one (n : ℕ) (hn : n ≤ 1) : coefficient n = 0 := by
  interval_cases n <;> simp [coefficient]

theorem coef_nonneg (n : ℕ) : 0 ≤ coefficient n := by
  unfold coefficient
  rcases Nat.lt_or_ge n 1 with h | h
  · interval_cases n; simp
  · have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h)
    exact div_nonneg vonMangoldt_nonneg (mul_nonneg (by positivity) this)

theorem coef_term {δ : ℝ} (n : ℕ) : coefficient n * (n : ℝ) ^ (-δ) = term (1 + δ) n := by
  rcases Nat.lt_or_ge n 1 with h | h
  · interval_cases n; simp [coefficient, term]
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    unfold coefficient term
    rw [Real.rpow_add hn, Real.rpow_one, Real.rpow_neg hn.le]
    have : 0 < (n : ℝ) ^ δ := by positivity
    rcases eq_or_lt_of_le (Real.log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ n)) with hl | hl
    · rw [← hl]; simp
    · field_simp

theorem part1 (δ : ℝ) (hδ : 0 < δ) :
    δ * (∫ x in Set.Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coefficient n) * x ^ (-(δ + 1))) = ∑' n, term (1 + δ) n := by
  set r : ℝ := -(δ + 1) with hr
  let F : ℕ → ℝ → ℝ := fun n x => coefficient n * (Set.indicator (Ici (n : ℝ)) (fun x => x ^ r) x)
  have h1 : ∀ x ∈ Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coefficient n) * x ^ r = ∑' n, F n x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one (le_of_lt hx)
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).1 (Finset.mem_Icc.1 hn).2
      simp [F, Set.indicator_of_mem (show x ∈ Ici (n : ℝ) from this)]
    · intro n hn
      rw [Finset.mem_Icc, not_and_or] at hn
      rcases hn with hn | hn
      · simp [F, coef_le_one n (by omega)]
      · have : x < n := (Nat.floor_lt hx0).1 (by omega)
        simp [F, Set.indicator_of_notMem (show x ∉ Ici (n : ℝ) from fun h => by simp at h; linarith)]
  have hr1 : r < -1 := by rw [hr]; linarith
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi (1 : ℝ))) := by
    intro n
    exact ((integrableOn_Ioi_rpow_of_lt hr1 one_pos).indicator measurableSet_Ici).const_mul _
  have h4 : ∀ n, ∫ x in Ioi (1 : ℝ), F n x = term (1 + δ) n / δ := by
    intro n
    rw [← coef_term]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · simp [F, coef_le_one n (by omega)]
    · have hn' : (1 : ℝ) < n := by exact_mod_cast hn
      simp only [F]
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ici]
      have : Ioi (1 : ℝ) ∩ Ici (n : ℝ) = Ici (n : ℝ) := by
        ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
        · exact fun h => h.2
        · exact fun h => ⟨by linarith, h⟩
      rw [this, integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt hr1 (by linarith)]
      rw [hr]
      have e : -(δ + 1) + 1 = -δ := by ring
      rw [e]
      field_simp
  have hnorm : ∀ n, ∫ x in Ioi (1 : ℝ), ‖F n x‖ = term (1 + δ) n / δ := by
    intro n
    rw [← h4 n]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine Real.norm_of_nonneg (mul_nonneg (coef_nonneg n) ?_)
    by_cases hx : x ∈ Ici (n : ℝ)
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_nonneg (le_trans (Nat.cast_nonneg n) hx) _
    · rw [Set.indicator_of_notMem hx]
  have hsum : Summable fun n => ∫ x in Ioi (1 : ℝ), ‖F n x‖ := by
    simp_rw [hnorm]
    exact (term_summable (by linarith)).div_const δ
  rw [setIntegral_congr_fun measurableSet_Ioi h1, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [h4]
  rw [tsum_div_const]
  field_simp

end OMA.X_mo_373562

open OMA.S_mo_373562 OMA.X_mo_373562 in
theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro δ hδ
  refine ⟨part1 δ hδ, ?_⟩
  have := tsum_term (s := 1 + δ) (by linarith)
  change ∑' n, term (1 + δ) n = _
  rw [this, ← exp_euler (by linarith), Real.log_exp]
