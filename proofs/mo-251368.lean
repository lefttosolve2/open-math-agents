import OMAStatements.S_mo_251368
import Mathlib

/-!
# Proof of mo-251368

Proves `Summable (fun n => z ^ (harmonic (n + 1) : ℝ)) ↔ z < Real.exp (-1)` for `z > 0`
by establishing `Real.log (n + 2) ≤ harmonic (n + 1) ≤ 1 + Real.log (n + 1)` via
`Real.log_le_sub_one_of_pos` and comparing with `Real.summable_nat_rpow`.
-/

open OMA.S_mo_251368

private lemma log_le_harmonic_succ (n : ℕ) :
    Real.log (n + 2 : ℝ) ≤ (harmonic (n + 1) : ℝ) := by
  induction n with
  | zero =>
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num [harmonic] at h ⊢
      linarith
  | succ n ih =>
      have hdiv : (0 : ℝ) < ((n + 3 : ℝ) / (n + 2 : ℝ)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hdiv
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hharm : (harmonic (n + 2) : ℝ) = (harmonic (n + 1) : ℝ) + 1 / (n + 2 : ℝ) := by
        rw [harmonic_succ]
        push_cast
        ring
      have hstep : Real.log (n + 3 : ℝ) - Real.log (n + 2 : ℝ) ≤ 1 / (n + 2 : ℝ) := by
        calc
          Real.log (n + 3 : ℝ) - Real.log (n + 2 : ℝ) ≤ (n + 3 : ℝ) / (n + 2 : ℝ) - 1 := hlog
          _ = 1 / (n + 2 : ℝ) := by field_simp; ring
      rw [show n + 1 + 1 = n + 2 from rfl, hharm]
      push_cast
      rw [show ((n : ℝ) + 1 + 2) = (n : ℝ) + 3 by ring]
      linarith

private lemma harmonic_succ_le_one_add_log (n : ℕ) :
    (harmonic (n + 1) : ℝ) ≤ 1 + Real.log (n + 1 : ℝ) := by
  induction n with
  | zero =>
      simp [harmonic]
  | succ n ih =>
      have hdiv : (0 : ℝ) < ((n + 1 : ℝ) / (n + 2 : ℝ)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hdiv
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hharm : (harmonic (n + 2) : ℝ) = (harmonic (n + 1) : ℝ) + 1 / (n + 2 : ℝ) := by
        rw [harmonic_succ]
        push_cast
        ring
      have hstep : 1 / (n + 2 : ℝ) ≤ Real.log (n + 2 : ℝ) - Real.log (n + 1 : ℝ) := by
        have h1 : (n + 1 : ℝ) / (n + 2 : ℝ) - 1 = -(1 / (n + 2 : ℝ)) := by field_simp; ring
        linarith
      rw [show n + 1 + 1 = n + 2 from rfl, hharm]
      push_cast
      rw [show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring]
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  by_cases hz1 : 1 ≤ z
  · have hnsum : ¬ Summable (fun n : ℕ => z ^ ((harmonic (n + 1) : ℚ) : ℝ)) := by
      intro hs
      have hlim := hs.tendsto_atTop_zero
      have hge : ∀ n : ℕ, 1 ≤ z ^ ((harmonic (n + 1) : ℚ) : ℝ) := by
        intro n
        have h1 : (1 : ℝ) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
          clear hz hz1
          induction n with
          | zero => simp [harmonic]
          | succ n ihn =>
              rw [harmonic_succ]
              push_cast at ihn ⊢
              have hinv : (0 : ℝ) ≤ ((n : ℝ) + 1 + 1)⁻¹ := by positivity
              linarith
        exact Real.one_le_rpow hz1 (by linarith)
      have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hge
      linarith
    have hnot : ¬ z < Real.exp (-1) := by
      have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact iff_of_false hnsum hnot
  · have hz_lt : z < 1 := lt_of_not_ge hz1
    have hlog_neg : Real.log z < 0 := Real.log_neg hz hz_lt
    constructor
    · intro hs
      by_contra hge
      have hlog_ge : -1 ≤ Real.log z := by
        have hexp : Real.exp (-1) ≤ z := le_of_not_gt hge
        rw [← Real.exp_le_exp]
        simpa [Real.exp_log hz] using hexp
      have hcomp : ∀ n : ℕ,
          z * ((n + 1 : ℝ) ^ Real.log z) ≤ z ^ ((harmonic (n + 1) : ℚ) : ℝ) := by
        intro n
        have hh := harmonic_succ_le_one_add_log n
        have h1 : z ^ (1 + Real.log (n + 1 : ℝ)) ≤ z ^ ((harmonic (n + 1) : ℚ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hz (le_of_lt hz_lt) hh
        have h2 : z ^ (1 + Real.log (n + 1 : ℝ)) = z * ((n + 1 : ℝ) ^ Real.log z) := by
          rw [Real.rpow_add hz, Real.rpow_one, Real.rpow_def_of_pos hz,
              Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n + 1)]
          ring_nf
        linarith
      have hs_mul : Summable (fun n : ℕ => z * ((n + 1 : ℝ) ^ Real.log z)) :=
        Summable.of_nonneg_of_le (fun n => by positivity) hcomp hs
      have hs_pow : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ Real.log z)) := by
        have := hs_mul.mul_left z⁻¹
        simpa [inv_mul_cancel_left₀ (ne_of_gt hz)] using this
      have hs_nat : Summable (fun n : ℕ => (n : ℝ) ^ Real.log z) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.cast_add, Nat.cast_one] using hs_pow
      rw [Real.summable_nat_rpow] at hs_nat
      linarith
    · intro hz_exp
      have hlog_lt : Real.log z < -1 := by
        rw [← Real.exp_lt_exp, Real.exp_log hz]
        exact hz_exp
      have hs_nat : Summable (fun n : ℕ => (n : ℝ) ^ Real.log z) :=
        Real.summable_nat_rpow.mpr hlog_lt
      have hs_shift : Summable (fun n : ℕ => ((n + 2 : ℝ) ^ Real.log z)) := by
        rw [← summable_nat_add_iff 2] at hs_nat
        simpa [Nat.cast_add, Nat.cast_ofNat] using hs_nat
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs_shift
      have hh := log_le_harmonic_succ n
      have h1 : z ^ ((harmonic (n + 1) : ℚ) : ℝ) ≤ z ^ Real.log (n + 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hz (le_of_lt hz_lt) hh
      have h2 : z ^ Real.log (n + 2 : ℝ) = (n + 2 : ℝ) ^ Real.log z := by
        rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n + 2)]
        ring_nf
      linarith
