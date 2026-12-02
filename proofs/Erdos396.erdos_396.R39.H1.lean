import OMAReductions.R_Erdos396_erdos_396_R39

-- Step Erdos396.erdos_396.R39.H1: hypothesis H1 of reduction Erdos396.erdos_396.R39
-- Credit: @ryanchard
-- The k-smooth part of m is a product of pairwise coprime prime powers dividing m; the
-- rough kernels share no prime (a common prime would divide a difference at most k); the
-- descending factorial splits as (product of smooth parts) * (product of rough kernels),
-- and the two products are coprime.

open Finset

namespace OMA.Sol_Erdos396_R39_H1

theorem prod_dvd_of_pw {ι : Type*} [DecidableEq ι] (t : Finset ι) (s : ι → ℕ) (z : ℕ)
    (hc : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Nat.Coprime (s a) (s b))
    (hd : ∀ a ∈ t, s a ∣ z) : (∏ a ∈ t, s a) ∣ z := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (s a) (∏ b ∈ t, s b) := by
      rw [Nat.coprime_prod_right_iff]
      intro b hb
      exact hc a (mem_insert_self a t) b (mem_insert_of_mem hb) (by rintro rfl; exact ha hb)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self a t))
      (ih (fun x hx y hy hxy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
        (fun x hx => hd x (mem_insert_of_mem hx)))

theorem smooth_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    (∏ p ∈ P, p ^ m.factorization p) ∣ m := by
  apply prod_dvd_of_pw
  · intro a ha b hb hab
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hP a ha) (hP b hb)).mpr hab)
  · intro a _
    exact Nat.ordProj_dvd m a

theorem prime_dvd_smooth (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m q : ℕ) (hq : q.Prime)
    (h : q ∣ ∏ p ∈ P, p ^ m.factorization p) : q ∈ P := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h
  have := (Nat.prime_dvd_prime_iff_eq hq (hP p hp)).mp (hq.dvd_of_dvd_pow hqp)
  rw [this]; exact hp

theorem rough (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) (hm : m ≠ 0) (q : ℕ)
    (hq : q.Prime) (hqP : q ∈ P) : ¬ q ∣ m / (∏ p ∈ P, p ^ m.factorization p) := by
  intro h
  have hS := smooth_dvd P hP m
  have h1 : q ^ m.factorization q ∣ ∏ p ∈ P, p ^ m.factorization p :=
    Finset.dvd_prod_of_mem _ hqP
  have h2 : q ^ (m.factorization q + 1) ∣ m := by
    have h3 := Nat.mul_dvd_mul h1 h
    rwa [Nat.mul_div_cancel' hS, ← pow_succ] at h3
  exact Nat.pow_succ_factorization_not_dvd hm hq h2

end OMA.Sol_Erdos396_R39_H1

open OMA.Sol_Erdos396_R39_H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R39.H1 := by
  intro k n hkn
  intro P_le
  have hP : ∀ p ∈ P_le, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hmemP : ∀ q : ℕ, q.Prime → q ≤ k → q ∈ P_le := fun q hq hqk =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi; have := Finset.mem_range.mp hi; omega
  -- rough kernels avoid small primes
  have hrough : ∀ i ∈ Finset.range (k + 1), ∀ q : ℕ, q.Prime → q ≤ k →
      ¬ q ∣ (n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p) := fun i hi q hq hqk =>
    rough P_le hP (n - i) (hne i hi) q hq (hmemP q hq hqk)
  have hcop : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      Nat.Coprime
        ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p))
        ((n - j) / (∏ p ∈ P_le, p ^ (n - j).factorization p)) := by
    intro i hi j hj hij
    apply Nat.coprime_of_dvd
    intro q hq hqi hqj
    have hqi' : q ∣ n - i := hqi.trans (Nat.div_dvd_of_dvd (smooth_dvd P_le hP _))
    have hqj' : q ∣ n - j := hqj.trans (Nat.div_dvd_of_dvd (smooth_dvd P_le hP _))
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hqk : q ≤ k := by
      rcases lt_or_gt_of_ne hij with h | h
      · have hd : q ∣ (n - i) - (n - j) := Nat.dvd_sub hqi' hqj'
        have hpos : 0 < (n - i) - (n - j) := by omega
        have := Nat.le_of_dvd hpos hd
        omega
      · have hd : q ∣ (n - j) - (n - i) := Nat.dvd_sub hqj' hqi'
        have hpos : 0 < (n - j) - (n - i) := by omega
        have := Nat.le_of_dvd hpos hd
        omega
    exact hrough i hi q hq hqk hqi
  refine ⟨fun i _ => ⟨smooth_dvd P_le hP _, hrough i ‹_›⟩, hcop, ?_⟩
  have hsplit : n.descFactorial (k + 1) =
      (∏ i ∈ Finset.range (k + 1), ∏ p ∈ P_le, p ^ (n - i).factorization p) *
      ∏ i ∈ Finset.range (k + 1), ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p)) := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (Nat.mul_div_cancel' (smooth_dvd P_le hP _)).symm
  constructor
  · intro h
    refine ⟨(Dvd.intro _ hsplit.symm).trans h, fun i hi => ?_⟩
    refine (Nat.div_dvd_of_dvd (smooth_dvd P_le hP _)).trans ?_
    refine Dvd.dvd.trans ?_ h
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ hi
  · rintro ⟨hs, hr⟩
    rw [hsplit]
    have hR := prod_dvd_of_pw _ _ _ hcop hr
    have hSR : Nat.Coprime
        (∏ i ∈ Finset.range (k + 1), ∏ p ∈ P_le, p ^ (n - i).factorization p)
        (∏ i ∈ Finset.range (k + 1), ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p))) := by
      rw [Nat.coprime_prod_left_iff]
      intro i _
      rw [Nat.coprime_prod_right_iff]
      intro j hj
      apply Nat.coprime_of_dvd
      intro q hq hqS hqR
      have hqP := prime_dvd_smooth P_le hP _ q hq hqS
      have hqk : q ≤ k := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hqP).1
        omega
      exact hrough j hj q hq hqk hqR
    exact hSR.mul_dvd_of_dvd_of_dvd hs hR
