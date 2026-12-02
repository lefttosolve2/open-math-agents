import OMAStatements.S_mo_488458
import Mathlib

-- Problem: Scherk's formula (x D)^n = ∑ S(n,k) x^k D^k (MathOverflow 488458)
-- Upstream: statements/mo-488458.lean (declaration OMA.S_mo_488458.main)
-- Proof: induction on n. Differentiating ∑ S(n,k) x^k f^(k) and multiplying by x gives
-- ∑ k S(n,k) x^k f^(k) + ∑ S(n,k) x^(k+1) f^(k+1), which regroups to ∑ S(n+1,k) x^k f^(k)
-- by the recurrence S(n+1,k+1) = (k+1) S(n,k+1) + S(n,k).

namespace OMA.P488458

open Finset

noncomputable def F (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t

theorem hD (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  have h1 : ContDiff ℝ (k + 1 : ℕ) f := hf.of_le (by exact_mod_cast le_top)
  exact ((h1.differentiable_iteratedDeriv' k) t).hasDerivAt

theorem x_mul (t : ℝ) (k : ℕ) : t * ((k : ℝ) * t ^ (k - 1)) = (k : ℝ) * t ^ k := by
  cases k with
  | zero => simp
  | succ m => simp [pow_succ]; ring

theorem step (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) (t : ℝ) :
    t * deriv (F f n) t = F f (n + 1) t := by
  have hder : HasDerivAt (F f n)
      (∑ k ∈ range (n + 1), ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * t ^ (k - 1)) *
        iteratedDeriv k f t + (Nat.stirlingSecond n k : ℝ) * t ^ k *
        iteratedDeriv (k + 1) f t)) t := by
    have := HasDerivAt.sum (u := range (n + 1))
      (A := fun k t => (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t)
      (fun k _ => ((hasDerivAt_pow k t).const_mul (Nat.stirlingSecond n k : ℝ)).mul (hD f hf k t))
    have eq : F f n = ∑ i ∈ range (n + 1),
        fun t => (Nat.stirlingSecond n i : ℝ) * t ^ i * iteratedDeriv i f t := by
      funext s
      simp [F, Finset.sum_apply]
    rw [eq]
    exact this
  rw [hder.deriv, mul_sum]
  have e : ∀ k ∈ range (n + 1), t * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * t ^ (k - 1)) *
        iteratedDeriv k f t + (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv (k + 1) f t)
      = (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t +
        (Nat.stirlingSecond n k : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
    intro k _
    have := x_mul t k
    calc _ = (Nat.stirlingSecond n k : ℝ) * (t * ((k : ℝ) * t ^ (k - 1))) *
          iteratedDeriv k f t + (Nat.stirlingSecond n k : ℝ) * t ^ (k + 1) *
          iteratedDeriv (k + 1) f t := by ring
      _ = _ := by rw [this]; ring
  rw [sum_congr rfl e, sum_add_distrib]
  have hA : ∑ k ∈ range (n + 1), (k : ℝ) * (Nat.stirlingSecond n k : ℝ) * t ^ k *
      iteratedDeriv k f t = ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) *
      (Nat.stirlingSecond n (k + 1) : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
    rw [sum_range_succ']
    simp
  have hC : ∑ k ∈ range (n + 1), ((k + 1 : ℕ) : ℝ) *
      (Nat.stirlingSecond n (k + 1) : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t =
      ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) *
      (Nat.stirlingSecond n (k + 1) : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t := by
    rw [sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  have hF : F f (n + 1) t = ∑ k ∈ range (n + 1), ((k + 1 : ℕ) : ℝ) *
      (Nat.stirlingSecond n (k + 1) : ℝ) * t ^ (k + 1) * iteratedDeriv (k + 1) f t +
      ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℝ) * t ^ (k + 1) *
      iteratedDeriv (k + 1) f t := by
    unfold F
    rw [sum_range_succ', Nat.stirlingSecond_succ_zero]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring
  rw [hA, hF, hC]

theorem iter_eq (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) :
    (fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f = F f n := by
  induction n with
  | zero =>
    funext t
    simp [F]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    exact step f hf n t

end OMA.P488458

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf n x
  rw [OMA.P488458.iter_eq f hf n]
  rfl
