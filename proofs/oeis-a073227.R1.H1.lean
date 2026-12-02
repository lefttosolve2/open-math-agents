import OMAReductions.R_oeis_a073227_R1
import Mathlib

/-!
Hermite's theorem: `e` is transcendental. We use Mathlib's analytic part of the
Lindemann-Weierstrass theorem (`LindemannWeierstrass.exp_polynomial_approx`) with the
polynomial `f = (X - 1)(X - 2)...(X - D)`, where `D` is the degree of an integer polynomial
`q` with `q(e) = 0` and `q(0) ≠ 0`. For a large prime `p` this produces a nonzero integer
of absolute value below one.
-/

namespace A073227W

open Polynomial

theorem e_transcendental : Transcendental ℚ (Real.exp 1) := by
  intro halg
  have hZ : IsAlgebraic ℤ (Real.exp 1) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg
  obtain ⟨q0, hq0, hq0e⟩ := hZ
  obtain ⟨q, hqeq, hqnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q0 hq0 0
  have hqz : q.eval 0 ≠ 0 := by
    intro h; apply hqnd; rw [dvd_iff_isRoot]; exact h
  have hqe : aeval (Real.exp 1) q = 0 := by
    rw [hqeq, map_mul, map_pow] at hq0e
    simpa [Real.exp_ne_zero] using hq0e
  set D := q.natDegree with hD
  -- the relation over `ℂ`
  have hsum : ∑ i ∈ Finset.range (D + 1), (q.coeff i : ℂ) * Complex.exp (i : ℂ) = 0 := by
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) hqe
    simp only [aeval_eq_sum_range, zsmul_eq_mul] at h1
    push_cast at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul, mul_one]
  -- the auxiliary polynomial
  set f : ℤ[X] := ∏ k ∈ Finset.range D, (X - C ((k : ℤ) + 1)) with hf
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hf, eval_prod, Finset.prod_ne_zero_iff]
    intro k _
    simp only [eval_sub, eval_X, eval_C]
    omega
  have hfne : f ≠ 0 := by rintro h; rw [h] at hf0; simp at hf0
  have hroot : ∀ k ∈ Finset.range D, ((k : ℂ) + 1) ∈ f.aroots ℂ := by
    intro k hk
    rw [mem_aroots]
    refine ⟨hfne, ?_⟩
    rw [hf, map_prod]
    exact Finset.prod_eq_zero hk (by simp)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set B : ℝ := ∑ i ∈ Finset.range D, |(q.coeff (i + 1) : ℝ)| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop c
  have hδ : (0 : ℝ) < 1 / ((|c| + 1) * (B + 1)) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht _ hδ
  obtain ⟨p, hpge, hp⟩ :=
    Nat.exists_infinite_primes (N + 1 + (f.eval 0).natAbs + (q.eval 0).natAbs + 1)
  have hpf : p > (f.eval 0).natAbs := by omega
  obtain ⟨n, hn, gp, -, hgp⟩ := hc p hpf hp
  obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hεlt : c ^ p / ((p - 1).factorial : ℝ) * B < 1 := by
    have h1 := hN r (by omega)
    rw [Real.dist_eq, sub_zero] at h1
    have he : c ^ p / ((p - 1).factorial : ℝ) = c * (c ^ r / (r.factorial : ℝ)) := by
      rw [hr, Nat.add_sub_cancel, pow_succ]; ring
    have h2 : c ^ p / ((p - 1).factorial : ℝ) ≤ |c| * |c ^ r / (r.factorial : ℝ)| := by
      rw [he, ← abs_mul]; exact le_abs_self _
    have h3 : |c| * |c ^ r / (r.factorial : ℝ)| ≤ (|c| + 1) * (1 / ((|c| + 1) * (B + 1))) :=
      mul_le_mul (by linarith) h1.le (abs_nonneg _) (by positivity)
    have h4 : (|c| + 1) * (1 / ((|c| + 1) * (B + 1))) = 1 / (B + 1) := by
      field_simp
    have h5 : c ^ p / ((p - 1).factorial : ℝ) ≤ 1 / (B + 1) := by linarith
    calc c ^ p / ((p - 1).factorial : ℝ) * B ≤ 1 / (B + 1) * B :=
          mul_le_mul_of_nonneg_right h5 hB0
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  -- the integer
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ i, g i = gp.eval ((i : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  set m : ℤ := n * q.coeff 0 + p * ∑ i ∈ Finset.range D, q.coeff (i + 1) * g i with hm
  have h' : ∑ i ∈ Finset.range D, (q.coeff (i + 1) : ℂ) * ((n : ℂ) * Complex.exp ((i : ℂ) + 1))
      = -((n : ℂ) * (q.coeff 0 : ℂ)) := by
    have := hsum
    rw [Finset.sum_range_succ'] at this
    simp only [Nat.cast_zero, Complex.exp_zero, mul_one, Nat.cast_add, Nat.cast_one] at this
    have e2 : ∑ i ∈ Finset.range D, (q.coeff (i + 1) : ℂ) * ((n : ℂ) * Complex.exp ((i : ℂ) + 1))
        = (n : ℂ) * ∑ i ∈ Finset.range D, (q.coeff (i + 1) : ℂ) * Complex.exp ((i : ℂ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2]; linear_combination (n : ℂ) * this
  have hmC : (m : ℂ) = -∑ i ∈ Finset.range D, (q.coeff (i + 1) : ℂ) *
      ((n : ℂ) * Complex.exp ((i : ℂ) + 1) - (p : ℂ) * (g i : ℂ)) := by
    have h2 : ∑ i ∈ Finset.range D, (q.coeff (i + 1) : ℂ) * ((p : ℂ) * (g i : ℂ))
        = (p : ℂ) * ∑ i ∈ Finset.range D, (q.coeff (i + 1) : ℂ) * (g i : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hm]; push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h', h2]; ring
  have hmbound : ‖(m : ℂ)‖ ≤ c ^ p / ((p - 1).factorial : ℝ) * B := by
    rw [hmC, norm_neg, hB, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, mul_comm (c ^ p / _)]
    refine mul_le_mul (by simp [Complex.norm_intCast]) ?_ (norm_nonneg _) (abs_nonneg _)
    have := hgp (hroot i hi)
    have hev : aeval ((i : ℂ) + 1) gp = (g i : ℂ) := by
      rw [hg]
      have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) ((i : ℤ) + 1) gp
      simpa using this
    rw [hev, zsmul_eq_mul, nsmul_eq_mul] at this
    exact this
  have hm0 : m ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ n * q.coeff 0 := by
      have : (p : ℤ) ∣ m := by rw [h0]; exact dvd_zero _
      rw [hm] at this
      exact (dvd_add_left (dvd_mul_right _ _)).mp this
    rcases Int.Prime.dvd_mul' hp hdvd with h | h
    · exact hn h
    · have hq00 : q.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hq00) (Int.natCast_dvd.mp h)
      rw [coeff_zero_eq_eval_zero] at this
      omega
  have h1 : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hm0
  linarith

end A073227W

theorem OMA.solution : OMA.R_oeis_a073227_R1.H1 := A073227W.e_transcendental
