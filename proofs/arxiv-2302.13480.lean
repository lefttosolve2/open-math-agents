import OMAStatements.S_arxiv_2302_13480
import Mathlib

namespace OMA.S_arxiv_2302_13480

open SkewPolynomial

private lemma coeff_C_mul_eq {R : Type*} [Semiring R]
    [MulSemiringAction (Multiplicative ℕ) R] (a : R) (P : SkewPolynomial R) (j : ℕ) :
    coeff (SkewPolynomial.C a * P) j = a * coeff P j := by
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha m b q _ _ ih =>
    rw [mul_add, coeff_add, coeff_add, SkewPolynomial.C_mul_monomial,
      SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial, ih, mul_add]
    split_ifs <;> simp

private lemma exists_degreeLE {K : Type} [Field K] (P : Twisted K) : ∃ d : ℕ, DegreeLE P d := by
  by_cases h : P.support.Nonempty
  · refine ⟨P.support.max' h, fun j hj => ?_⟩
    rw [← SkewPolynomial.notMem_support_iff]
    intro hmem
    exact absurd (Finset.le_max' _ _ hmem) (not_le.2 hj)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine ⟨0, fun j _ => ?_⟩
    rw [← SkewPolynomial.notMem_support_iff, h]
    simp

private theorem main_proof : ∀ (K : Type) [Field K]
    [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (J : Ideal (Twisted K)), J ≠ ⊥ →
    ∃ d P, IsLowestGenerator J d P ∧
      ∀ e Q, IsLowestGenerator J e Q →
        e = d ∧ ∃ u : Kˣ, Q = SkewPolynomial.C (Polynomial.C (u : K)) * P := by
  intro K _ _ J hJ
  have hex_nz : ∃ P ∈ J, P ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hJ
    rw [eq_bot_iff]
    intro P hP
    exact Ideal.mem_bot.2 (hall P hP)
  have hex_deg : ∃ d : ℕ, ∃ P ∈ J, P ≠ 0 ∧ DegreeLE P d := by
    rcases hex_nz with ⟨P, hP, hPne⟩
    rcases exists_degreeLE P with ⟨d, hd⟩
    exact ⟨d, P, hP, hPne, hd⟩
  classical
  let d := Nat.find hex_deg
  have hd_spec : ∃ P ∈ J, P ≠ 0 ∧ DegreeLE P d := Nat.find_spec hex_deg
  have hd_min : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQ hQe
    by_contra hQne
    exact Nat.find_min hex_deg he ⟨Q, hQ, hQne, hQe⟩
  let I : Ideal (Polynomial K) :=
    { carrier := {c | ∃ P ∈ J, DegreeLE P d ∧ coeff P d = c}
      add_mem' := by
        rintro c1 c2 ⟨P1, hP1, hd1, rfl⟩ ⟨P2, hP2, hd2, rfl⟩
        refine ⟨P1 + P2, J.add_mem hP1 hP2, fun j hj => ?_, ?_⟩
        · rw [coeff_add, hd1 j hj, hd2 j hj, add_zero]
        · rw [coeff_add]
      zero_mem' := ⟨0, J.zero_mem, fun _ _ => rfl, rfl⟩
      smul_mem' := by
        rintro a c ⟨P, hP, hdP, rfl⟩
        refine ⟨SkewPolynomial.C a * P, J.mul_mem_left _ hP, fun j hj => ?_, ?_⟩
        · rw [coeff_C_mul_eq, hdP j hj, mul_zero]
        · exact coeff_C_mul_eq a P d }
  have eq_zero_of_deg_and_coeff : ∀ P ∈ J, DegreeLE P d → coeff P d = 0 → P = 0 := by
    intro P hP hPdeg hPc
    cases hd_eq : d with
    | zero =>
      refine SkewPolynomial.ext fun j => ?_
      rw [coeff_zero]
      cases j with
      | zero => rw [← hd_eq]; exact hPc
      | succ k => exact hPdeg (k + 1) (by omega)
    | succ d' =>
      apply hd_min d' (by omega) P hP
      intro j hj
      have hj' : d' + 1 ≤ j := hj
      rcases eq_or_lt_of_le hj' with rfl | hgt
      · rw [← hd_eq]; exact hPc
      · exact hPdeg j (by omega)
  have hI_ne : I ≠ ⊥ := by
    rcases hd_spec with ⟨P, hP, hPne, hdP⟩
    have hcoeff_ne : coeff P d ≠ 0 := fun hc0 => hPne (eq_zero_of_deg_and_coeff P hP hdP hc0)
    intro hbot
    have hmem : coeff P d ∈ I := ⟨P, hP, hdP, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact hcoeff_ne hmem
  obtain ⟨c0, hc0_eq⟩ := IsPrincipalIdealRing.principal I
  have hc0_mem : c0 ∈ I := by
    rw [hc0_eq]; exact Ideal.subset_span rfl
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    apply hI_ne
    rw [hc0_eq, h0, Ideal.span_singleton_eq_bot]
  rcases hc0_mem with ⟨P0, hP0_mem, hP0_deg, hP0_coeff⟩
  have hP0_gen : IsLowestGenerator J d P0 := by
    refine ⟨hP0_mem, by rw [hP0_coeff]; exact hc0_ne, hP0_deg, hd_min, ?_⟩
    intro Q hQ hQdeg
    have hQmem : coeff Q d ∈ I := ⟨Q, hQ, hQdeg, rfl⟩
    rw [hc0_eq, Ideal.mem_span_singleton] at hQmem
    rcases hQmem with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have hR_mem : Q - SkewPolynomial.C a * P0 ∈ J :=
      J.sub_mem hQ (J.mul_mem_left _ hP0_mem)
    have hR_deg : DegreeLE (Q - SkewPolynomial.C a * P0) d := fun j hj => by
      rw [coeff_sub, coeff_C_mul_eq, hQdeg j hj, hP0_deg j hj, mul_zero, sub_zero]
    have hR_d : coeff (Q - SkewPolynomial.C a * P0) d = 0 := by
      rw [coeff_sub, coeff_C_mul_eq, hP0_coeff, ha, mul_comm, sub_self]
    have hR_zero : Q - SkewPolynomial.C a * P0 = 0 :=
      eq_zero_of_deg_and_coeff _ hR_mem hR_deg hR_d
    exact sub_eq_zero.1 hR_zero
  refine ⟨d, P0, hP0_gen, ?_⟩
  intro e Q hQgen
  have hed : e = d := by
    rcases lt_trichotomy e d with hlt | heq | hgt
    · exfalso
      have hQ0 := hd_min e hlt Q hQgen.1 hQgen.2.2.1
      have hQne := hQgen.2.1
      rw [hQ0, coeff_zero] at hQne
      exact hQne rfl
    · exact heq
    · exfalso
      have hP0 := hQgen.2.2.2.1 d hgt P0 hP0_mem hP0_deg
      have hP0ne := hP0_gen.2.1
      rw [hP0, coeff_zero] at hP0ne
      exact hP0ne rfl
  subst hed
  obtain ⟨a, ha⟩ := hP0_gen.2.2.2.2 Q hQgen.1 hQgen.2.2.1
  obtain ⟨b, hb⟩ := hQgen.2.2.2.2 P0 hP0_mem hP0_deg
  have hba_eq : coeff P0 d = b * a * coeff P0 d := by
    have h1 := congrArg (fun R => coeff R d) hb
    rw [ha, coeff_C_mul_eq, coeff_C_mul_eq] at h1
    simpa [mul_assoc] using h1
  have hba : b * a = 1 := by
    have hdiff : (b * a - 1) * coeff P0 d = 0 := by linear_combination -hba_eq
    have := (mul_eq_zero.1 hdiff).resolve_right hP0_gen.2.1
    exact sub_eq_zero.1 this
  have ha_unit : IsUnit a := ⟨⟨a, b, by rw [mul_comm, hba], hba⟩, rfl⟩
  obtain ⟨u, hu⟩ := Polynomial.isUnit_iff.1 ha_unit
  obtain ⟨u', hu'⟩ := IsUnit.exists_right_inv hu.1
  refine ⟨rfl, Units.mkOfMulEqOne u u' hu', ?_⟩
  rw [ha, ← hu.2]
  rfl

end OMA.S_arxiv_2302_13480

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := OMA.S_arxiv_2302_13480.main_proof
