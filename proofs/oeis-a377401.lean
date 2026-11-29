import OMAStatements.S_oeis_a377401
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Rat.Lemmas

/-!
# Proof of OEIS A377401 numerator conjecture

We prove that for every `n : ℕ`:
1. The constant term of the Laurent expansion of `Real.Gamma` at `-n` is
   `((-1)^n / n!) * (harmonic n - γ)`, so `r₀ = (-1)^n * harmonic n / n!` satisfies
   `IsNonEulerTerm n r₀` (proved by induction on `n`, with base case from
   `Real.hasDerivAt_Gamma_one` and induction step from `Real.Gamma_add_one`).
2. By uniqueness of limits in `ℝ` along `𝓝[≠] 0`, any `r : ℚ` satisfying `IsNonEulerTerm n r`
   equals `r₀`.
3. For `n ≥ 1`, `padicValRat 2 (harmonic n / n!) = -Nat.log 2 n - padicValNat 2 n! ≤ 0`, so
   the reduced numerator of `harmonic n / n!` is odd, hence dividing by `2` preserves the
   reduced numerator. Thus `(frac n).num = |r₀.num|` for all `n : ℕ`.
-/

namespace A377401Proof

open OMA.S_oeis_a377401 Filter Topology

lemma frac_eq (n : ℕ) : frac n = harmonic n / (2 * (n.factorial : ℚ)) := by
  rw [frac, harmonic_eq_sum_Icc]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (2 * (k : ℚ)) =
      (1 / 2 : ℚ) * ∑ k ∈ Finset.Icc 1 n, (k : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  ring

lemma harmonic_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℚ) < harmonic n := by
  rw [harmonic_eq_sum_Icc]
  refine Finset.sum_pos (fun k hk => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  positivity

lemma padicValRat_two_le_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    padicValRat 2 (harmonic n / (n.factorial : ℚ)) ≤ 0 := by
  have hH : harmonic n ≠ 0 := (harmonic_pos_of_pos hn).ne'
  have hF : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [padicValRat.div hH hF, padicValRat_two_harmonic]
  have hfac : (0 : ℤ) ≤ padicValRat 2 (n.factorial : ℚ) := by
    rw [padicValRat.of_nat]
    exact Nat.cast_nonneg _
  linarith [Nat.cast_nonneg (α := ℤ) (Nat.log 2 n)]

lemma odd_num_of_padicValRat_two_le_zero {x : ℚ} (hx : x ≠ 0) (hv : padicValRat 2 x ≤ 0) :
    Odd x.num := by
  rcases Int.even_or_odd x.num with heven | hodd
  swap
  · exact hodd
  exfalso
  have h2dvd : (2 : ℤ) ∣ x.num := even_iff_two_dvd.mp heven
  have hnum_ne : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have hden_ne : x.den ≠ 0 := x.den_nz
  have h2_ndvd_den : ¬ (2 : ℕ) ∣ x.den := by
    intro h2den
    have h2num : 2 ∣ x.num.natAbs := Int.natCast_dvd.mp h2dvd
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have h2dvd1 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2num h2den
    omega
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hval : padicValRat 2 x = padicValInt 2 x.num - padicValNat 2 x.den := by
    conv_lhs => rw [hx_eq]
    rw [padicValRat.div (Int.cast_ne_zero.mpr hnum_ne) (Nat.cast_ne_zero.mpr hden_ne),
      padicValRat.of_int, padicValRat.of_nat]
  have hden_val : padicValNat 2 x.den = 0 := padicValNat.eq_zero_of_not_dvd h2_ndvd_den
  have hnum_val : 1 ≤ padicValInt 2 x.num := by
    rw [padicValInt]
    have h2abs : 2 ∣ x.num.natAbs := Int.natCast_dvd.mp h2dvd
    have habs_ne : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_ne
    exact one_le_padicValNat_of_dvd habs_ne h2abs
  have : (1 : ℤ) ≤ padicValRat 2 x := by
    rw [hval, hden_val]
    omega
  omega

lemma num_odd (n : ℕ) (hn : 1 ≤ n) : Odd (harmonic n / (n.factorial : ℚ)).num := by
  have hx_pos : (0 : ℚ) < harmonic n / (n.factorial : ℚ) :=
    div_pos (harmonic_pos_of_pos hn) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  exact odd_num_of_padicValRat_two_le_zero hx_pos.ne' (padicValRat_two_le_zero_of_pos hn)

lemma num_half (x : ℚ) (hx : Odd x.num) : (x / 2).num = x.num := by
  have hx_eq : x / 2 = ((x.num : ℤ) : ℚ) / (((2 * x.den : ℕ) : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    ring
  rw [hx_eq]
  apply Rat.num_div_eq_of_coprime
  · exact_mod_cast Nat.mul_pos (by norm_num) x.den_pos
  · rw [Int.natAbs_natCast]
    have hcop2 : Nat.Coprime x.num.natAbs 2 := by
      rw [Nat.coprime_two_right]
      exact Int.natAbs_odd.mpr hx
    exact hcop2.mul_right x.reduced

lemma numerator_part (n : ℕ) :
    (frac n).num = |((-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ)).num| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [frac]
  · set x : ℚ := harmonic n / (n.factorial : ℚ)
    have hx_pos : 0 < x := div_pos (harmonic_pos_of_pos hn) (Nat.cast_pos.mpr (Nat.factorial_pos n))
    have hfrac : frac n = x / 2 := by
      rw [frac_eq]
      dsimp only [x]
      ring
    rw [hfrac, num_half x (num_odd n hn)]
    have hrhs : (-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ) = (-1 : ℚ) ^ n * x := by
      dsimp only [x]
      ring
    rw [hrhs]
    rcases Nat.even_or_odd n with hev | hodd
    · rw [hev.neg_one_pow, one_mul, abs_of_nonneg (Rat.num_nonneg.mpr hx_pos.le)]
    · rw [hodd.neg_one_pow, neg_one_mul, Rat.num_neg_eq_neg_num, abs_neg,
        abs_of_nonneg (Rat.num_nonneg.mpr hx_pos.le)]

noncomputable def A (n : ℕ) : ℝ := (-1 : ℝ) ^ n / (n.factorial : ℝ)

noncomputable def L (n : ℕ) (s : ℝ) : ℝ := Real.Gamma (s - (n : ℝ)) - A n / s

lemma laurent_zero :
    Tendsto (L 0) (𝓝[≠] 0) (𝓝 (A 0 * ((harmonic 0 : ℝ) - Real.eulerMascheroniConstant))) := by
  have hderiv : Tendsto (fun t : ℝ => t⁻¹ • (Real.Gamma (1 + t) - Real.Gamma 1))
      (𝓝[≠] 0) (𝓝 (-Real.eulerMascheroniConstant)) :=
    Real.hasDerivAt_Gamma_one.tendsto_slope_zero
  have heq : (fun t : ℝ => t⁻¹ • (Real.Gamma (1 + t) - Real.Gamma 1)) =ᶠ[𝓝[≠] 0] L 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [L, A, Nat.cast_zero, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, smul_eq_mul, Real.Gamma_one]
    rw [add_comm, Real.Gamma_add_one ht]
    field_simp [ht]
  have hlim : Tendsto (L 0) (𝓝[≠] 0) (𝓝 (-Real.eulerMascheroniConstant)) :=
    hderiv.congr' heq
  simpa [A, harmonic_zero] using hlim

lemma A_succ (n : ℕ) : A (n + 1) = -A n / ((n : ℝ) + 1) := by
  simp only [A, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]

lemma laurent (n : ℕ) :
    Tendsto (L n) (𝓝[≠] 0) (𝓝 (A n * ((harmonic n : ℝ) - Real.eulerMascheroniConstant))) := by
  induction n with
  | zero => exact laurent_zero
  | succ n ih =>
    have hne_succ : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ (n : ℝ) + 1 := by
      have h0 : (0 : ℝ) ≠ (n : ℝ) + 1 := by positivity
      exact (eventually_ne_nhds h0).filter_mono nhdsWithin_le_nhds
    have hcongr :
        (fun s : ℝ => L n s / (s - ((n : ℝ) + 1)) +
            A n / (((n : ℝ) + 1) * (s - ((n : ℝ) + 1)))) =ᶠ[𝓝[≠] 0] L (n + 1) := by
      filter_upwards [self_mem_nhdsWithin, hne_succ] with s (hs0 : s ≠ 0) (hs1 : s ≠ (n : ℝ) + 1)
      have ht : s - ((n : ℝ) + 1) ≠ 0 := sub_ne_zero.mpr hs1
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hgam : Real.Gamma (s - (n : ℝ)) =
          (s - ((n : ℝ) + 1)) * Real.Gamma (s - ((n : ℝ) + 1)) := by
        have harg : s - (n : ℝ) = (s - ((n : ℝ) + 1)) + 1 := by ring
        rw [harg, Real.Gamma_add_one ht]
      simp only [L, Nat.cast_add, Nat.cast_one, A_succ]
      rw [hgam]
      field_simp [hs0, ht, hn1]
      ring
    have hsub : Tendsto (fun s : ℝ => s - ((n : ℝ) + 1)) (𝓝[≠] 0) (𝓝 (-((n : ℝ) + 1))) := by
      have hc : Tendsto (fun s : ℝ => s - ((n : ℝ) + 1)) (𝓝 (0 : ℝ)) (𝓝 (0 - ((n : ℝ) + 1))) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hden_ne : (-((n : ℝ) + 1)) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith
    have hterm1 : Tendsto (fun s : ℝ => L n s / (s - ((n : ℝ) + 1))) (𝓝[≠] 0)
        (𝓝 ((A n * ((harmonic n : ℝ) - Real.eulerMascheroniConstant)) / (-((n : ℝ) + 1)))) :=
      ih.div hsub hden_ne
    have hden2 : Tendsto (fun s : ℝ => ((n : ℝ) + 1) * (s - ((n : ℝ) + 1))) (𝓝[≠] 0)
        (𝓝 (((n : ℝ) + 1) * (-((n : ℝ) + 1)))) :=
      tendsto_const_nhds.mul hsub
    have hden2_ne : ((n : ℝ) + 1) * (-((n : ℝ) + 1)) ≠ 0 :=
      mul_ne_zero (by positivity) hden_ne
    have hterm2 : Tendsto (fun s : ℝ => A n / (((n : ℝ) + 1) * (s - ((n : ℝ) + 1)))) (𝓝[≠] 0)
        (𝓝 (A n / (((n : ℝ) + 1) * (-((n : ℝ) + 1))))) :=
      tendsto_const_nhds.div hden2 hden2_ne
    have hsum := (hterm1.add hterm2).congr' hcongr
    have htarget :
        (A n * ((harmonic n : ℝ) - Real.eulerMascheroniConstant)) / (-((n : ℝ) + 1)) +
          A n / (((n : ℝ) + 1) * (-((n : ℝ) + 1))) =
        A (n + 1) * ((harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant) := by
      rw [A_succ, harmonic_succ]
      push_cast
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1]
      ring
    rwa [htarget] at hsum

lemma isNonEulerTerm_witness (n : ℕ) :
    IsNonEulerTerm n ((-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ)) := by
  have hL := laurent n
  have hfun : L n = fun s : ℝ =>
      Real.Gamma (s - (n : ℝ)) - (-1 : ℝ) ^ n / ((n.factorial : ℝ) * s) := by
    funext s
    simp only [L, A, div_div]
  have hval : A n * ((harmonic n : ℝ) - Real.eulerMascheroniConstant) =
      ((((-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ) : ℚ) : ℝ) -
        (-1 : ℝ) ^ n * Real.eulerMascheroniConstant / (n.factorial : ℝ)) := by
    simp only [A]
    push_cast
    ring
  rw [hfun, hval] at hL
  exact hL

lemma main_proof : ∀ n : ℕ,
    (∃ r : ℚ, IsNonEulerTerm n r) ∧
      ∀ r : ℚ, IsNonEulerTerm n r → (frac n).num = |r.num| := by
  intro n
  refine ⟨⟨(-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ), isNonEulerTerm_witness n⟩, ?_⟩
  intro r hr
  have hw := isNonEulerTerm_witness n
  have heqR :
      (r : ℝ) - (-1 : ℝ) ^ n * Real.eulerMascheroniConstant / (n.factorial : ℝ) =
      (((-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ) : ℚ) : ℝ) -
        (-1 : ℝ) ^ n * Real.eulerMascheroniConstant / (n.factorial : ℝ) :=
    tendsto_nhds_unique hr hw
  have heqQ : r = (-1 : ℚ) ^ n * harmonic n / (n.factorial : ℚ) :=
    Rat.cast_injective (sub_left_inj.mp heqR)
  rw [heqQ]
  exact numerator_part n

end A377401Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a377401.main := A377401Proof.main_proof
