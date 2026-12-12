import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Choose.Factorization

/- For h ≤ a, every base-p place strictly above a and at most a+h
contributes a carry: neither summand wraps there, but their sum does.
The multiplicity below that cutoff is retained without estimation. -/

namespace OMA.LowCarry
open Finset

lemma split_places {a h p : ℕ} (ha : 0 < a) (hh : h ≤ a) (hp : p.Prime) :
    ((a+h).choose h).factorization p + Nat.log p a =
      ((Icc 1 (Nat.log p a)).filter fun i => p^i ≤ h % p^i + a % p^i).card +
        Nat.log p (a+h) := by
  let C := fun i : ℕ => p^i ≤ h % p^i + a % p^i
  have hlog : Nat.log p a ≤ Nat.log p (a+h) := Nat.log_mono_right (by omega)
  have partition : (Ico 1 (Nat.log p (a+h)+1)).filter C =
      (Icc 1 (Nat.log p a)).filter C ∪ Ioc (Nat.log p a) (Nat.log p (a+h)) := by
    ext i
    simp only [mem_union, mem_filter, mem_Ico, mem_Icc, mem_Ioc]
    by_cases hi : i ≤ Nat.log p a
    · omega
    · have hpa : a < p^i := (Nat.log_lt_iff_lt_pow hp.one_lt ha.ne').mp (by omega)
      have carry (hu : i ≤ Nat.log p (a+h)) : C i := by
        unfold C
        rw [Nat.mod_eq_of_lt (hh.trans_lt hpa), Nat.mod_eq_of_lt hpa, add_comm]
        exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : a+h ≠ 0)).mp hu
      constructor
      · intro H; right; omega
      · intro H
        exact ⟨⟨by omega, by omega⟩, carry (by omega)⟩
  have disj : Disjoint ((Icc 1 (Nat.log p a)).filter C)
      (Ioc (Nat.log p a) (Nat.log p (a+h))) := by
    exact disjoint_left.mpr fun i hi hj =>
      (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp (mem_filter.mp hi).1).2
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _), partition,
    card_union_of_disjoint disj, Nat.card_Ioc]
  unfold C
  omega

lemma count_factor {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (e : ℕ → ℕ)
    (he : ∀ q, Nat.log q a = 0 → e q = 0) :
    (∏ q ∈ a.primesLE, q ^ e q).factorization p = e p := by
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.mem_primesLE.mp hq).2.ne_zero), sum_eq_single p]
  · rw [hp.factorization_pow, Finsupp.single_eq_same]
  · intro q hq hne
    rw [(Nat.mem_primesLE.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hne.symm]
  · intro hnot
    have hlt : a < p := lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr ⟨h, hp⟩)
    have hz : Nat.log p a < 1 :=
      (Nat.log_lt_iff_lt_pow hp.one_lt ha.ne').mpr (by simpa using hlt)
    rw [hp.factorization_pow, Finsupp.single_eq_same, he p (by omega)]

end OMA.LowCarry

open Finset OMA.LowCarry

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a h ha hh
  let e := fun p : ℕ => ((Icc 1 (Nat.log p a)).filter fun i =>
    p^i ≤ h % p^i + a % p^i).card
  let P := ∏ p ∈ a.primesLE, p ^ e p
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun q hq =>
    pow_ne_zero _ (Nat.mem_primesLE.mp hq).2.ne_zero
  have hc : (a+h).choose h ≠ 0 := Nat.choose_ne_zero (by omega)
  have eq (p : ℕ) (hp : p.Prime) :
      ((a+h).choose h * Nat.lcmUpto a).factorization p =
        (P * Nat.lcmUpto (a+h)).factorization p := by
    rw [Nat.factorization_mul hc (Nat.lcmUpto_ne_zero _),
      Nat.factorization_mul hP (Nat.lcmUpto_ne_zero _), Finsupp.add_apply,
      Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
    unfold P
    rw [count_factor ha hp e (by intro q hq; simp [e, hq])]
    exact split_places ha hh hp
  have left := mul_ne_zero hc (Nat.lcmUpto_ne_zero a)
  have right := mul_ne_zero hP (Nat.lcmUpto_ne_zero (a+h))
  exact Nat.dvd_antisymm
    ((Nat.factorization_prime_le_iff_dvd left right).mp fun p hp => (eq p hp).le)
    ((Nat.factorization_prime_le_iff_dvd right left).mp fun p hp => (eq p hp).ge)
