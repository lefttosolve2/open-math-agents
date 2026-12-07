import OMAStatements.S_oeis_a025527
open Nat
open Finset

open OMA.S_oeis_a025527

private lemma totient_ratio (m : ℕ) :
    m.factorial / L m = m.factorial.totient / (L m).totient := by
  have hd : L m ∣ m.factorial := by
    apply Finset.lcm_dvd
    intro d hd
    exact dvd_factorial (mem_Icc.1 hd).1 (mem_Icc.1 hd).2
  have hL : 0 < L m := pos_of_dvd_of_pos hd (factorial_pos _)
  have hpf : m.factorial.primeFactors = (L m).primeFactors := by
    ext q
    rw [mem_primeFactors, mem_primeFactors]
    constructor
    · rintro ⟨hq, hdq, _⟩
      refine ⟨hq, ?_, hL.ne'⟩
      exact dvd_lcm (f := id) (mem_Icc.2 ⟨hq.pos, hq.dvd_factorial.1 hdq⟩)
    · rintro ⟨hq, hdq, _⟩
      exact ⟨hq, hdq.trans hd, factorial_ne_zero m⟩
  obtain ⟨k, hk⟩ := hd
  have hphi : m.factorial.totient = (L m).totient * k := by
    have h : (m.factorial.totient : ℚ) = ((L m).totient : ℚ) * k := by
      rw [totient_eq_mul_prod_factors, totient_eq_mul_prod_factors, hpf, hk]
      push_cast
      ring
    exact_mod_cast h
  rw [hphi, hk]
  simp [hL, totient_pos.2 hL]

theorem OMA.solution : type_of% @OMA.S_oeis_a025527.main := by
  intro p _
  exact totient_ratio (p - 1)

