import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3
-- Credit: @k-sandhu
-- Proof sketch: comparing 2-adic valuations of both sides gives the sum over T of v2(1+t) = a+1-k.
-- For t in M, 1+t = 2^e(t) with e(t) at least 2 and e injective on M, so the sum of e over M
-- is at least 2+3+...+(|M|+1), i.e. |M|(|M|+3) is at most 2(a+1-k).

namespace OMAH1Aux

theorem card_mul_le_sum (S : Finset ℕ) (hS : ∀ x ∈ S, 2 ≤ x) :
    S.card * (S.card + 3) ≤ 2 * ∑ x ∈ S, x := by
  revert hS
  induction S using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hS
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs2 : ∀ x ∈ s, 2 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a s)
    have hsub : s ⊆ Finset.Ico 2 a := by
      intro x hx
      exact Finset.mem_Ico.mpr ⟨hs2 x hx, hlt x hx⟩
    have hc : s.card ≤ a - 2 := by
      have := Finset.card_le_card hsub
      simpa using this
    have ih' := ih hs2
    rw [Finset.card_insert_of_notMem has, Finset.sum_insert has]
    have hc' : s.card + 2 ≤ a := by omega
    nlinarith

theorem main_bound (D k a : ℕ) (T : Finset ℕ) (hD : Odd D) (ha : 1 ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (heq : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p)) :
    (T.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
      ((T.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1 - k) := by
  set M := T.filter (fun t => ordCompl[2] (1 + t) = 1) with hM
  have hval : ∑ t ∈ T, (1 + t).factorization 2 = a + 1 - k := by
    have hprod_ne : ∀ t ∈ T, (1 + t) ≠ 0 := fun t _ => by omega
    have hL : ((2 ^ a + 1) * ∏ p ∈ T, (1 + p)).factorization 2 =
        ∑ t ∈ T, (1 + t).factorization 2 := by
      rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hprod_ne)]
      rw [Finsupp.add_apply, Nat.factorization_prod hprod_ne, Finsupp.finsetSum_apply]
      have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
        intro h
        have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        have h3 := (Nat.dvd_add_right h2).mp h
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hodd, zero_add]
    have hR : (2 ^ (a + 1 - k) * D * ∏ p ∈ T, p).factorization 2 = a + 1 - k := by
      have hDodd : ¬ 2 ∣ D := by
        intro h
        have := Nat.odd_iff.mp hD
        omega
      have hD0 : D ≠ 0 := by
        rintro rfl
        exact hDodd (dvd_zero 2)
      have hP0 : ∏ p ∈ T, p ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p hp => (hT p hp).1.ne_zero)
      have hPodd : ¬ 2 ∣ ∏ p ∈ T, p := by
        intro h
        obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
        exact (hT p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT p hp).1).mp h2p).symm
      rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by positivity) hD0]
      rw [Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.prime_two.factorization_self, smul_eq_mul, mul_one]
      rw [Nat.factorization_eq_zero_of_not_dvd hDodd, Nat.factorization_eq_zero_of_not_dvd hPodd, add_zero, add_zero]
    rw [← hL, heq, hR]
  have hpow : ∀ t ∈ M, 2 ^ ((1 + t).factorization 2) = 1 + t := by
    intro t ht
    have h1 := (Finset.mem_filter.mp ht).2
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [h1, mul_one] at h2
    exact h2
  have he2 : ∀ t ∈ M, 2 ≤ (1 + t).factorization 2 := by
    intro t ht
    have h := hpow t ht
    have htT : t ∈ T := (Finset.mem_filter.mp ht).1
    have ht2 : 2 ≤ t := (hT t htT).1.two_le
    obtain ⟨e, he⟩ : ∃ e, e = (1 + t).factorization 2 := ⟨_, rfl⟩
    rw [← he] at h ⊢
    by_contra hlt0
    have hlt := Nat.lt_of_not_le hlt0
    interval_cases e
    all_goals (simp only [pow_zero, pow_one] at h; omega)
  have hinj : Set.InjOn (fun t => (1 + t).factorization 2) (M : Set ℕ) := by
    intro x hx y hy hxy
    have h := congrArg (fun e => 2 ^ e) hxy
    simp only at h
    rw [hpow x (Finset.mem_coe.mp hx), hpow y (Finset.mem_coe.mp hy)] at h
    omega
  have hcard : (M.image (fun t => (1 + t).factorization 2)).card = M.card :=
    Finset.card_image_of_injOn hinj
  have hsum : ∑ x ∈ M.image (fun t => (1 + t).factorization 2), x =
      ∑ t ∈ M, (1 + t).factorization 2 := by
    rw [Finset.sum_image hinj]
  have hS2 : ∀ x ∈ M.image (fun t => (1 + t).factorization 2), 2 ≤ x := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact he2 t ht
  have hMT : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ T, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have key := card_mul_le_sum _ hS2
  rw [hcard, hsum] at key
  exact key.trans (by omega)

end OMAH1Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H1 := by
  intro D k a T hD ha hT heq
  exact OMAH1Aux.main_bound D k a T hD ha hT heq
