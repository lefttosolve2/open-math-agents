import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H2.R3.H1.R1.H1
-- Credit: @soumynona-dev
--
-- Odd prime factors of the left-hand core are paid for by the odd part of c
-- or by a support prime whose successor is a power of two.

namespace Go2

def oddOmega (m : ℕ) : ℕ := (m.primeFactorsList.filter (fun p => p ≠ 2)).length

lemma oddOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddOmega (a * b) = oddOmega a + oddOmega b := by
  unfold oddOmega
  have h := (Nat.perm_primeFactorsList_mul ha hb).filter (fun p => decide (p ≠ 2))
  rw [h.length_eq, List.filter_append, List.length_append]

lemma oddOmega_one : oddOmega 1 = 0 := by
  simp [oddOmega]

lemma oddOmega_prod (S : Finset ℕ) (g : ℕ → ℕ) :
    (∀ q ∈ S, g q ≠ 0) → oddOmega (∏ q ∈ S, g q) = ∑ q ∈ S, oddOmega (g q) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro _
    simp [oddOmega_one]
  · intro x s hx ih hg
    have h1 : ∀ q ∈ s, g q ≠ 0 := fun q hq => hg q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      oddOmega_mul (hg x (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr h1), ih h1]

lemma oddOmega_two_pow (a : ℕ) : oddOmega (2 ^ a) = 0 := by
  unfold oddOmega
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hd := Nat.dvd_of_mem_primeFactorsList hp
  have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hd)
  simp [this]

lemma oddOmega_prime_le {q : ℕ} (hq : q.Prime) : oddOmega q ≤ 1 := by
  unfold oddOmega
  rw [Nat.primeFactorsList_prime hq]
  exact (List.length_filter_le _ _).trans (by simp)

lemma oddOmega_le (c : ℕ) : oddOmega c ≤ c.primeFactorsList.length :=
  List.length_filter_le _ _

lemma oddOmega_odd {n : ℕ} (hn : Odd n) : oddOmega n = n.primeFactorsList.length := by
  unfold oddOmega
  rw [List.filter_eq_self.mpr]
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactorsList hp
  have : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)
  simpa using this

lemma card_primeFactors_le (n : ℕ) : n.primeFactors.card ≤ n.primeFactorsList.length := by
  unfold Nat.primeFactors
  exact List.toFinset_card_le _

lemma oddOmega_of_odd_factor {m : ℕ} (hm : m ≠ 0)
    (h : ¬ m.primeFactors ⊆ {2}) : 1 ≤ oddOmega m := by
  by_contra hc
  have h0 : oddOmega m = 0 := by omega
  unfold oddOmega at h0
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
  apply h
  intro d hd
  have hdvd : d.Prime ∧ d ∣ m := by
    have hp := Nat.mem_primeFactors.mp hd
    exact ⟨hp.1, hp.2.1⟩
  have := h0 d ((Nat.mem_primeFactorsList hm).mpr ⟨hdvd.1, hdvd.2⟩)
  simpa using this

lemma main_count (n A c a : ℕ) (S : Finset ℕ) (hn : Odd n) (hA : 0 < A) (hc : 0 < c)
    (hS : ∀ p ∈ S, p.Prime)
    (heq : n * A * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    n.primeFactors.card ≤ c.primeFactorsList.length +
      (S.filter (fun p => (1 + p).primeFactors ⊆ {2})).card := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hA0 : A ≠ 0 := hA.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h2a : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hP1 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hP2 : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).ne_zero)
  have hL : oddOmega (n * A * (∏ q ∈ S, (1 + q)))
      = oddOmega n + oddOmega A + ∑ q ∈ S, oddOmega (1 + q) := by
    rw [oddOmega_mul (Nat.mul_ne_zero hn0 hA0) hP1, oddOmega_mul hn0 hA0,
      oddOmega_prod S (fun q => 1 + q) (fun q _ => by omega)]
  have hR : oddOmega (2 * (2 ^ a * c) * (∏ q ∈ S, q)) = oddOmega c + ∑ q ∈ S, oddOmega q := by
    rw [oddOmega_mul (Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero h2a hc0)) hP2,
      oddOmega_mul two_ne_zero (Nat.mul_ne_zero h2a hc0), oddOmega_mul h2a hc0,
      oddOmega_prod S (fun q => q) (fun q hq => (hS q hq).ne_zero)]
    have h1 := oddOmega_two_pow 1
    have h2 := oddOmega_two_pow a
    rw [pow_one] at h1
    omega
  have hs1 : (S.filter (fun q => ¬ (1 + q).primeFactors ⊆ {2})).card
      ≤ ∑ q ∈ S, oddOmega (1 + q) := by
    calc (S.filter (fun q => ¬ (1 + q).primeFactors ⊆ {2})).card
        = ∑ q ∈ S.filter (fun q => ¬ (1 + q).primeFactors ⊆ {2}), 1 := by simp
      _ ≤ ∑ q ∈ S.filter (fun q => ¬ (1 + q).primeFactors ⊆ {2}), oddOmega (1 + q) := by
          apply Finset.sum_le_sum
          intro q hq
          exact oddOmega_of_odd_factor (by omega) (Finset.mem_filter.mp hq).2
      _ ≤ ∑ q ∈ S, oddOmega (1 + q) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hs2 : ∑ q ∈ S, oddOmega q ≤ S.card := by
    have := Finset.sum_le_card_nsmul S (fun q => oddOmega q) 1
      (fun q hq => oddOmega_prime_le (hS q hq))
    simpa using this
  have hcard := Finset.card_filter_add_card_filter_not (s := S)
    (fun q => (1 + q).primeFactors ⊆ {2})
  have e := congrArg oddOmega heq
  rw [hL, hR] at e
  have h3 := oddOmega_odd hn
  have h4 := card_primeFactors_le n
  have h5 := oddOmega_le c
  omega

end Go2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1.H1 := by
  intro n A c a S hn hA hc hS heq
  exact Go2.main_count n A c a S hn hA hc hS heq
