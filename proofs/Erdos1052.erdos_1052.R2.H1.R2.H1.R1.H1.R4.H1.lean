import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv)

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R4.H1: an unshared odd prime power V p divides 2 n = prod (1 + V s) and is prime to every factor
-- but one, so it divides a single 1 + V y; then V y - 1 is at least 2 (V p - 1). Strong induction on n - V p.

namespace A8Asc

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

end A8Asc

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4.H1 := by
  intro n hn V shared edge
  obtain ⟨hpos, hsum⟩ := A8Asc.sum_udiv_of_isUnitaryPerfect hn
  rw [A8Asc.sum_udiv_eq_prod hpos.ne'] at hsum
  have hprod : ∏ s ∈ n.primeFactors, (1 + V s) = 2 * n := hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hVdvd : ∀ s, V s ∣ n := fun s => Nat.ordProj_dvd n s
  have hVle : ∀ s, V s ≤ n := fun s => Nat.le_of_dvd hpos (hVdvd s)
  have hVodd : ∀ s ∈ n.primeFactors.erase 2, Odd (V s) ∧ 3 ≤ V s := by
    intro s hs
    have hs2 := Finset.ne_of_mem_erase hs
    obtain ⟨hsp, hsd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hs)
    have he := hsp.factorization_pos_of_dvd hn0 hsd
    refine ⟨(hsp.odd_of_ne_two hs2).pow, ?_⟩
    have h1 : s ≤ V s := Nat.le_self_pow (by omega) s
    have h2 : 3 ≤ s := by
      have := hsp.two_le
      rcases hsp.eq_two_or_odd' with h | ⟨k, hk⟩
      · exact absurd h hs2
      · omega
    omega
  have step : ∀ p ∈ n.primeFactors.erase 2, ¬ shared p →
      ∃ y ∈ n.primeFactors, y ≠ p ∧ V p ∣ 1 + V y := by
    intro p hp hsh
    have hpf := Finset.mem_of_mem_erase hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hpf
    have he := hpp.factorization_pos_of_dvd hn0 hpd
    have h2n : p ∣ ∏ s ∈ n.primeFactors, (1 + V s) := by
      rw [hprod]; exact hpd.mul_left 2
    obtain ⟨y, hy, hpy⟩ := (hpp.prime.dvd_finsetProd_iff _).mp h2n
    have hyp : y ≠ p := by
      intro hyeq
      rw [hyeq] at hpy
      have h1 : p ∣ V p := dvd_pow_self p (by omega)
      have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa [add_comm] using hpy)
      exact hpp.one_lt.ne' (Nat.dvd_one.mp h3)
    refine ⟨y, hy, hyp, ?_⟩
    have hnd : ¬ p ∣ ∏ s ∈ n.primeFactors.erase y, (1 + V s) := by
      intro h
      obtain ⟨s, hs, hps⟩ := (hpp.prime.dvd_finsetProd_iff _).mp h
      exact hsh ⟨y, hy, s, Finset.mem_of_mem_erase hs, (Finset.ne_of_mem_erase hs).symm, hpy, hps⟩
    have hcop : Nat.Coprime (V p) (∏ s ∈ n.primeFactors.erase y, (1 + V s)) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnd)
    have hdv : V p ∣ (1 + V y) * ∏ s ∈ n.primeFactors.erase y, (1 + V s) := by
      have hme : (1 + V y) * ∏ s ∈ n.primeFactors.erase y, (1 + V s) =
          ∏ s ∈ n.primeFactors, (1 + V s) :=
        Finset.mul_prod_erase (s := n.primeFactors) (f := fun s => 1 + V s) hy
      rw [hme, hprod]
      exact (hVdvd p).mul_left 2
    exact hcop.dvd_of_dvd_mul_right hdv
  have main : ∀ m, ∀ p ∈ n.primeFactors.erase 2, n - V p = m → ∀ j : ℕ, ∃ k r : ℕ,
      r ∈ n.primeFactors.erase 2 ∧ Relation.ReflTransGen edge (p, j) (r, j + k) ∧
      2 ^ k * (V p - 1) ≤ V r - 1 ∧ ((¬ shared r ∧ V r ∣ 1 + V 2) ∨ shared r) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p hp hm j
      by_cases hsh : shared p
      · exact ⟨0, p, hp, Relation.ReflTransGen.refl, by simp, Or.inr hsh⟩
      obtain ⟨y, hy, hyp, hdvd⟩ := step p hp hsh
      by_cases hy2 : y = 2
      · rw [hy2] at hdvd
        exact ⟨0, p, hp, Relation.ReflTransGen.refl, by simp, Or.inl ⟨hsh, hdvd⟩⟩
      have hyo : y ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hy2, hy⟩
      obtain ⟨⟨a, ha⟩, hp3⟩ := hVodd p hp
      obtain ⟨⟨b, hb⟩, hy3⟩ := hVodd y hyo
      obtain ⟨c, hc⟩ := hdvd
      have hc2 : 2 ≤ c := by
        by_contra hlt
        interval_cases c
        · simp at hc
        · simp at hc; omega
      have hmul : V p * 2 ≤ V p * c := Nat.mul_le_mul_left _ hc2
      have hineq : 2 * (V p - 1) ≤ V y - 1 := by omega
      have hedge : edge (p, j) (y, j + 1) := ⟨rfl, hyo, hsh, ⟨c, hc⟩, hineq⟩
      have hyn := hVle y
      obtain ⟨k', r, hr, hrt, hin, hterm⟩ := ih (n - V y) (by omega) y hyo rfl (j + 1)
      refine ⟨k' + 1, r, hr, ?_, ?_, hterm⟩
      · have hjk : j + 1 + k' = j + (k' + 1) := by omega
        rw [← hjk]
        exact Relation.ReflTransGen.head hedge hrt
      · calc 2 ^ (k' + 1) * (V p - 1) = 2 ^ k' * (2 * (V p - 1)) := by ring
          _ ≤ 2 ^ k' * (V y - 1) := Nat.mul_le_mul_left _ hineq
          _ ≤ V r - 1 := hin
  intro p hp
  obtain ⟨k, r, hr, hrt, hin, hterm⟩ := main _ p hp rfl 0
  refine ⟨k, r, hr, ?_, hin, hterm⟩
  simpa using hrt
