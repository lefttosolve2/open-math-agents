import OMAStatements.S_mo_332864
import Mathlib
import Mathlib

namespace OMA.H332864
open Polynomial

noncomputable def rb (k : ℕ) : ℝ[X] := (Polynomial.bernoulli k).map (algebraMap ℚ ℝ)

lemma int_rb (p : ℕ) : ∫ x in (0:ℝ)..1, (rb (p+1)).eval x = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (rb (p+2)).eval x) ((p+2:ℝ) * (rb (p+1)).eval x) x := by
    intro x
    have := (rb (p+2)).hasDerivAt x
    have h2 : Polynomial.derivative (rb (p+2)) = Polynomial.C (p+2:ℝ) * rb (p+1) := by
      unfold rb
      rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one]
      rw [Polynomial.map_mul]
      congr 1
      simp [Polynomial.C_add]
      rw [map_ofNat Polynomial.C 2]
      ring
    rw [h2] at this
    simpa using this
  have hp : (p+2:ℝ) ≠ 0 := by positivity
  have key : ∫ x in (0:ℝ)..1, (p+2:ℝ) * (rb (p+1)).eval x = (rb (p+2)).eval 1 - (rb (p+2)).eval 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h1 : (rb (p+2)).eval 1 = (rb (p+2)).eval 0 := by
    unfold rb
    rw [Polynomial.eval_map, Polynomial.eval_map, show (1:ℝ) = algebraMap ℚ ℝ 1 by simp,
      show (0:ℝ) = algebraMap ℚ ℝ 0 by simp, Polynomial.eval₂_at_apply, Polynomial.eval₂_at_apply,
      Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  rw [intervalIntegral.integral_const_mul, h1, sub_self] at key
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hp
  · exact h


lemma main_aux : ∀ (p : ℕ) (q : Polynomial ℝ),
      (∀ n : ℕ, 1 ≤ n → q.eval (n : ℝ) = ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ p) →
      ∫ x in (0 : ℝ)..1, q.eval x = -(bernoulli' (p + 1) : ℝ) / ((p : ℝ) + 1) := by
  intro p q hq
  have hp : ((p:ℝ) + 1) ≠ 0 := by positivity
  set r : ℝ[X] := C (1/((p:ℝ)+1)) * (rb (p+1) - C ((bernoulli (p+1) : ℚ) : ℝ)) - C ((0:ℝ)^p) with hr
  have hqr : q = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n+1 : ℕ) : ℝ))
    · intro a b h
      simpa using h
    · intro n
      show q.eval _ = r.eval _
      rw [hq _ (by omega), Finset.sum_Ico_eq_sub _ (by omega)]
      have h1 := Polynomial.sum_range_pow_eq_bernoulli_sub (n+1) p
      have h2 := congrArg (fun y : ℚ => (y : ℝ)) h1
      simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        Rat.cast_sum, Rat.cast_pow] at h2
      have h3 : (rb (p+1)).eval ((n+1:ℕ):ℝ) = (((Polynomial.bernoulli (p+1)).eval ((n+1:ℕ):ℚ) : ℚ) : ℝ) := by
        unfold rb
        rw [Polynomial.eval_map, show (((n+1:ℕ)):ℝ) = algebraMap ℚ ℝ ((n+1:ℕ):ℚ) by simp,
          Polynomial.eval₂_at_apply]
        rfl
      simp only [Nat.succ_eq_add_one] at h2
      simp only [hr, eval_sub, eval_mul, eval_C, h3, Finset.sum_range_one, Nat.cast_zero]
      field_simp
      linarith
  have ic : ∀ c : ℝ, IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume 0 1 := fun c => by simp
  have irb : IntervalIntegrable (fun x : ℝ => (rb (p+1)).eval x) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e : ∫ x in (0:ℝ)..1, r.eval x = 1/((p:ℝ)+1) * (0 - ((bernoulli (p+1) : ℚ) : ℝ)) - (0:ℝ)^p := by
    simp only [hr, eval_sub, eval_mul, eval_C]
    rw [intervalIntegral.integral_sub ((irb.sub (ic _)).const_mul _) (ic _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub irb (ic _), int_rb]
    simp
  rw [hqr, e]
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    simp [bernoulli'_one, _root_.bernoulli_one]
    norm_num
  · have : _root_.bernoulli (p+1) = bernoulli' (p+1) := bernoulli_eq_bernoulli'_of_ne_one (by omega)
    rw [this]
    simp [zero_pow h.ne']
    field_simp

end OMA.H332864

theorem OMA.solution : type_of% @OMA.S_mo_332864.main := OMA.H332864.main_aux
