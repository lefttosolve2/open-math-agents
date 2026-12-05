import OMAStatements.S_arxiv_2302_13480
import Mathlib

open SkewPolynomial OMA.S_arxiv_2302_13480

theorem OMA.aux_coeff_C_mul {K : Type} [Field K]
    [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (a : Polynomial K) (P : Twisted K) (n : ℕ) :
    SkewPolynomial.coeff (SkewPolynomial.C a * P) n = a * SkewPolynomial.coeff P n :=
  SkewMonoidAlgebra.coeff_single_one_mul P a (Multiplicative.ofAdd n)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := by
  intro K _ _ J hJ
  classical
  obtain ⟨Q0, hQ0J, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hex : ∃ d, ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q d := by
    refine ⟨(SkewPolynomial.support Q0).sup id, Q0, hQ0J, hQ0, ?_⟩
    intro j hj
    by_contra h
    have h1 : j ∈ SkewPolynomial.support Q0 := SkewPolynomial.mem_support_iff.mpr h
    have h2 := Finset.le_sup (f := id) h1
    simp only [id] at h2
    omega
  have hspec := Nat.find_spec hex
  have hmin' : ∀ e, e < Nat.find hex → ¬ ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q e :=
    fun e he => Nat.find_min hex he
  generalize Nat.find hex = d at hspec hmin'
  obtain ⟨Q1, hQ1J, hQ1, hQ1d⟩ := hspec
  have hmin : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQJ hQe
    by_contra hne
    exact hmin' e he ⟨Q, hQJ, hne, hQe⟩
  -- an element of J of degree at most d whose d-th coefficient vanishes is zero
  have hkey : ∀ Q ∈ J, DegreeLE Q d → SkewPolynomial.coeff Q d = 0 → Q = 0 := by
    intro Q hQJ hQd h0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      refine SkewPolynomial.ext fun n => ?_
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simpa using h0
      · simpa using hQd n hn
    · apply hmin (d - 1) (by omega) Q hQJ
      intro j hj
      rcases Nat.lt_or_ge d j with h | h
      · exact hQd j h
      · have hjd : j = d := by omega
        subst hjd
        exact h0
  -- the ideal of leading coefficients
  let I : Ideal (Polynomial K) :=
    { carrier := {c | ∃ Q ∈ J, DegreeLE Q d ∧ SkewPolynomial.coeff Q d = c}
      add_mem' := by
        rintro _ _ ⟨Q, hQJ, hQd, rfl⟩ ⟨Q', hQ'J, hQ'd, rfl⟩
        refine ⟨Q + Q', J.add_mem hQJ hQ'J, ?_, by simp⟩
        intro j hj
        simp [hQd j hj, hQ'd j hj]
      zero_mem' := ⟨0, J.zero_mem, fun j _ => by simp, by simp⟩
      smul_mem' := by
        rintro a _ ⟨Q, hQJ, hQd, rfl⟩
        refine ⟨SkewPolynomial.C a * Q, J.mul_mem_left _ hQJ, ?_, by simp [OMA.aux_coeff_C_mul]⟩
        intro j hj
        simp [OMA.aux_coeff_C_mul, hQd j hj] }
  have hImem : ∀ c, c ∈ I ↔ ∃ Q ∈ J, DegreeLE Q d ∧ SkewPolynomial.coeff Q d = c :=
    fun c => Iff.rfl
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  have hgI : g ∈ I := by
    rw [hg]
    exact Submodule.mem_span_singleton_self g
  obtain ⟨P, hPJ, hPd, hPg⟩ := (hImem g).mp hgI
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 : SkewPolynomial.coeff Q1 d ∈ I := (hImem _).mpr ⟨Q1, hQ1J, hQ1d, rfl⟩
    rw [hg, h0] at h1
    have h2 : SkewPolynomial.coeff Q1 d = 0 := by simpa using h1
    exact hQ1 (hkey Q1 hQ1J hQ1d h2)
  have hgen : ∀ Q ∈ J, DegreeLE Q d → ∃ a : Polynomial K, Q = SkewPolynomial.C a * P := by
    intro Q hQJ hQd
    have h1 : SkewPolynomial.coeff Q d ∈ I := (hImem _).mpr ⟨Q, hQJ, hQd, rfl⟩
    rw [hg, Submodule.mem_span_singleton] at h1
    obtain ⟨a, ha⟩ := h1
    refine ⟨a, ?_⟩
    have hz : Q - SkewPolynomial.C a * P = 0 := by
      apply hkey
      · exact J.sub_mem hQJ (J.mul_mem_left _ hPJ)
      · intro j hj
        simp [OMA.aux_coeff_C_mul, hQd j hj, hPd j hj]
      · simp [OMA.aux_coeff_C_mul, hPg, ← ha]
    exact sub_eq_zero.mp hz
  refine ⟨d, P, ⟨hPJ, by rw [hPg]; exact hg0, hPd, hmin, hgen⟩, ?_⟩
  rintro e Q ⟨hQJ, hQe0, hQe, hQmin, hQgen⟩
  have hed : e = d := by
    rcases lt_trichotomy e d with h | h | h
    · exact absurd (hmin e h Q hQJ hQe) (by rintro rfl; simp at hQe0)
    · exact h
    · have hP0 : P = 0 := hQmin d h P hPJ hPd
      rw [hP0] at hPg
      exact absurd hPg.symm (by simpa using hg0)
  subst hed
  refine ⟨rfl, ?_⟩
  obtain ⟨a, ha⟩ := hgen Q hQJ hQe
  obtain ⟨b, hb⟩ := hQgen P hPJ hPd
  have hab : b * a = 1 := by
    have h1 : SkewPolynomial.coeff P e = b * (a * SkewPolynomial.coeff P e) := by
      conv_lhs => rw [hb, ha]
      rw [OMA.aux_coeff_C_mul, OMA.aux_coeff_C_mul]
    rw [hPg] at h1
    have h2 : (b * a - 1) * g = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hg0
  have hu : IsUnit a := IsUnit.of_mul_eq_one b (by rw [mul_comm]; exact hab)
  obtain ⟨r, hr, hra⟩ := Polynomial.isUnit_iff.mp hu
  exact ⟨hr.unit, by rw [ha, ← hra]; simp⟩
