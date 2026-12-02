import OMAStatements.S_mo_451789
import Mathlib

open OMA.S_mo_451789

theorem OMA.binom451789 (R : Type) [Ring R] (x y : R) (m : ℕ) :
    (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
      (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hA : ∀ i ∈ Finset.range (m + 1),
        x * ((-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i)
          = (-1) ^ i * (m.choose i : R) * x ^ (m + 1 - i) * y * x ^ i := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have e : m + 1 - i = (m - i) + 1 := by omega
      have h1 : Commute x ((-1 : R) ^ i * (m.choose i : R)) :=
        ((Commute.neg_one_right x).pow_right i).mul_right (Nat.commute_cast x _)
      rw [e, pow_succ']
      calc x * ((-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i)
          = (x * ((-1) ^ i * (m.choose i : R))) * (x ^ (m - i) * y * x ^ i) := by
            simp only [mul_assoc]
        _ = ((-1) ^ i * (m.choose i : R) * x) * (x ^ (m - i) * y * x ^ i) := by rw [h1.eq]
        _ = (-1) ^ i * (m.choose i : R) * (x * x ^ (m - i)) * y * x ^ i := by
            simp only [mul_assoc]
    have hB : ∀ i ∈ Finset.range (m + 1),
        ((-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i) * x
          = (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ (i + 1) := by
      intro i _
      rw [pow_succ]
      simp only [mul_assoc]
    have hT : ∀ j : ℕ, (-1 : R) ^ (j + 1) * ((m + 1).choose (j + 1) : R)
          * x ^ (m + 1 - (j + 1)) * y * x ^ (j + 1)
        = (-1) ^ (j + 1) * (m.choose (j + 1) : R) * x ^ (m + 1 - (j + 1)) * y * x ^ (j + 1)
          - (-1) ^ j * (m.choose j : R) * x ^ (m - j) * y * x ^ (j + 1) := by
      intro j
      rw [Nat.choose_succ_succ, Nat.add_sub_add_right, pow_succ (-1 : R) j]
      push_cast
      noncomm_ring
    have hlast : (-1 : R) ^ (m + 1) * (m.choose (m + 1) : R) * x ^ (m + 1 - (m + 1)) * y
        * x ^ (m + 1) = 0 := by
      rw [Nat.choose_succ_self]
      simp
    have hfirst : (-1 : R) ^ 0 * ((m + 1).choose 0 : R) * x ^ (m + 1 - 0) * y * x ^ 0
        = (-1 : R) ^ 0 * (m.choose 0 : R) * x ^ (m + 1 - 0) * y * x ^ 0 := by
      simp
    rw [Function.iterate_succ_apply', ih]
    show x * (∑ i ∈ Finset.range (m + 1), (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i)
        - (∑ i ∈ Finset.range (m + 1), (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i) * x
      = _
    have h1 := Finset.sum_range_succ (fun j => (-1 : R) ^ (j + 1) * (m.choose (j + 1) : R)
      * x ^ (m + 1 - (j + 1)) * y * x ^ (j + 1)) m
    have h2 := Finset.sum_range_succ' (fun i => (-1 : R) ^ i * (m.choose i : R)
      * x ^ (m + 1 - i) * y * x ^ i) m
    beta_reduce at h1 h2
    rw [hlast, add_zero] at h1
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl hA, Finset.sum_congr rfl hB,
      Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl (fun j _ => hT j),
      Finset.sum_sub_distrib, h1, hfirst, h2]
    abel

theorem OMA.char451789 (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) :
    (ad x)^[p] y = ad (x ^ p) y := by
  have hp : p.Prime := Fact.out
  rw [OMA.binom451789, Finset.sum_eq_add_of_mem 0 p (Finset.mem_range.2 (Nat.succ_pos p))
    (Finset.mem_range.2 (Nat.lt_succ_self p)) hp.pos.ne]
  · show _ = x ^ p * y - y * x ^ p
    rw [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      neg_one_pow_char R p]
    simp
    noncomm_ring
  · intro c hc hne
    have hc1 : c ≠ 0 := hne.1
    have hc2 : c < p := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)) hne.2
    have hz : ((p.choose c : ℕ) : R) = 0 :=
      (CharP.cast_eq_zero_iff R p _).2 (hp.dvd_choose_self hc1 hc2)
    rw [hz]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_451789.main := by
  refine ⟨OMA.binom451789, OMA.char451789, ?_⟩
  intro R _ p _ _ x y k
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have hfun : (ad x)^[p ^ k] = ad (x ^ (p ^ k)) := funext fun z => ih x z
    rw [pow_succ, Function.iterate_mul, hfun, OMA.char451789, ← pow_mul]
