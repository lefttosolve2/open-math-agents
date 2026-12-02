import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Take `u = (∏ T) / c`. Since `∏ T` is a product of distinct primes it is squarefree, so `c` and
`u` are coprime and their prime factors split `T`; cancelling `c` gives the equation.
For the ordering claim let `P` be the largest prime of `u`. It divides
`c (1 + d) ∏_{q ∈ T} (1 + q)` but not `c`. If `P ∣ 1 + d` then `P < d` (parity, `d ∉ T`).
If `P ∣ 1 + q` with `q ∈ T` then `q > P` (parity again), so `q` is not a prime of `u`:
it divides `c`.
-/

namespace OMA.E1052Step

open Finset

lemma squarefree_prod_primes (T : Finset ℕ) (h : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hT : ∀ q ∈ T, q.Prime := fun q hq => h q (mem_insert_of_mem hq)
    have hpp := h p (mem_insert_self p T)
    rw [prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨?_, hpp.prime.squarefree, ih hT⟩
    exact Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpp (hT q hq)).mpr (fun e => hp (e ▸ hq))

theorem main (d c A : ℕ) (T : Finset ℕ) (hd : d.Prime) (hd2 : d ≠ 2) (hdT : d ∉ T)
    (hc : 0 < c) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (hcd : c ∣ ∏ p ∈ T, p)
    (heq : c * (1 + d) * (∏ p ∈ T, (1 + p)) = A * ∏ p ∈ T, p) :
    ∃ u : ℕ, Squarefree u ∧ Nat.Coprime u (d * c) ∧
      (∀ p ∈ u.primeFactors, ∃ r ∈ (d * c).primeFactors, p < r) ∧
      c * u = ∏ p ∈ T, p ∧
      (1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) *
        (∏ p ∈ u.primeFactors, (1 + p)) = A * u := by
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => (hT p hp).1
  set N := ∏ p ∈ T, p with hN
  have hNsq : Squarefree N := squarefree_prod_primes T hTp
  have hNpf : N.primeFactors = T := Nat.primeFactors_prod hTp
  set u := N / c with hu
  have hcu : c * u = N := Nat.mul_div_cancel' hcd
  have hN0 : N ≠ 0 := hNsq.ne_zero
  have hu0 : u ≠ 0 := by rintro h0; rw [h0, mul_zero] at hcu; exact hN0 hcu.symm
  have hsplit := hcu ▸ hNsq
  rw [Nat.squarefree_mul_iff] at hsplit
  obtain ⟨hcop_cu, -, husq⟩ := hsplit
  have hpf : c.primeFactors ∪ u.primeFactors = T := by
    rw [← Nat.primeFactors_mul hc.ne' hu0, hcu, hNpf]
  have hdisj : Disjoint c.primeFactors u.primeFactors := hcop_cu.disjoint_primeFactors
  have hdu : Nat.Coprime d u := by
    rw [Nat.Prime.coprime_iff_not_dvd hd]
    intro hdvd
    have : d ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hd, hdvd.trans ⟨c, by rw [← hcu]; ring⟩, hN0⟩
    rw [hNpf] at this
    exact hdT this
  have hdc0 : d * c ≠ 0 := Nat.mul_ne_zero hd.ne_zero hc.ne'
  -- the equation after cancelling `c`
  have hprod : ∏ p ∈ T, (1 + p) =
      (∏ p ∈ c.primeFactors, (1 + p)) * ∏ p ∈ u.primeFactors, (1 + p) := by
    rw [← hpf, prod_union hdisj]
  have hfinal : (1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) *
      (∏ p ∈ u.primeFactors, (1 + p)) = A * u := by
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [← hcu, hprod] at heq
    rw [← mul_assoc, ← mul_assoc] at heq ⊢
    linarith [heq]
  refine ⟨u, husq, Nat.Coprime.mul_right hdu.symm hcop_cu.symm, ?_, hcu, hfinal⟩
  -- the ordering claim
  intro p hp
  set P := u.primeFactors.max' ⟨p, hp⟩ with hP
  have hPu : P ∈ u.primeFactors := max'_mem _ _
  have hpP : p ≤ P := le_max' _ p hp
  have hPT : P ∈ T := hpf ▸ mem_union_right _ hPu
  obtain ⟨hPp, hP2⟩ := hT P hPT
  have hPodd : P % 2 = 1 := (hPp.eq_two_or_odd).resolve_left hP2
  have hdodd : d % 2 = 1 := (hd.eq_two_or_odd).resolve_left hd2
  have hPdvdu : P ∣ u := Nat.dvd_of_mem_primeFactors hPu
  have hPnc : ¬ P ∣ c := by
    intro h
    have h1 : P ∣ 1 := by rw [← hcop_cu.gcd_eq_one]; exact Nat.dvd_gcd h hPdvdu
    exact hPp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hPbig : P ∣ c * (1 + d) * ∏ q ∈ T, (1 + q) := by
    rw [heq]; exact Dvd.dvd.mul_left (hPdvdu.trans ⟨c, by rw [← hcu]; ring⟩) A
  rcases (Nat.Prime.dvd_mul hPp).mp hPbig with h1 | h2
  · rcases (Nat.Prime.dvd_mul hPp).mp h1 with h3 | h4
    · exact absurd h3 hPnc
    · refine ⟨d, Nat.mem_primeFactors.mpr ⟨hd, dvd_mul_right d c, hdc0⟩, ?_⟩
      have hle : P ≤ 1 + d := Nat.le_of_dvd (by omega) h4
      have hne : P ≠ d := fun e => hdT (e ▸ hPT)
      have hne' : P ≠ 1 + d := by omega
      omega
  · obtain ⟨q, hqT, hPq⟩ := (Prime.dvd_finsetProd_iff hPp.prime _).mp h2
    obtain ⟨hqp, hq2⟩ := hT q hqT
    have hqodd : q % 2 = 1 := (hqp.eq_two_or_odd).resolve_left hq2
    have hle : P ≤ 1 + q := Nat.le_of_dvd (by omega) hPq
    have hlt : P < q := by
      by_contra hcon
      have hqP : q = P ∨ 1 + q = P := by omega
      rcases hqP with e | e
      · rw [e] at hPq
        have : P ∣ 1 := (Nat.dvd_add_left (dvd_refl P)).mp hPq
        exact hPp.one_lt.ne' (Nat.dvd_one.mp this)
      · omega
    have hqc : q ∈ c.primeFactors := by
      rcases mem_union.mp (hpf ▸ hqT : q ∈ c.primeFactors ∪ u.primeFactors) with h | h
      · exact h
      · exact absurd (le_max' _ q h) (by rw [← hP]; omega)
    refine ⟨q, ?_, by omega⟩
    exact Nat.primeFactors_mono (dvd_mul_left c d) hdc0 hqc

end OMA.E1052Step

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d c A T hd hd2 hdT hc hT hcd heq
  exact OMA.E1052Step.main d c A T hd hd2 hdT hc hT hcd heq
