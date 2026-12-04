import OMAStatements.S_arxiv_2302_13480
namespace OMA.X_arxiv_2302_13480
open OMA.S_arxiv_2302_13480 SkewPolynomial

variable {K : Type} [Field K] [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]

theorem coeff_C_mul' (a : Polynomial K) (p : Twisted K) (n : ℕ) :
    coeff (SkewPolynomial.C a * p) n = a * coeff p n :=
  SkewMonoidAlgebra.coeff_single_one_mul p a (Multiplicative.ofAdd n)

theorem ext' {p q : Twisted K} (h : ∀ n, coeff p n = coeff q n) : p = q := by
  apply SkewMonoidAlgebra.ext
  intro a
  have := h (Multiplicative.toAdd a)
  exact this

theorem degLE_exists (p : Twisted K) : ∃ d, DegreeLE p d := by
  refine ⟨p.support.sup id, fun j hj => ?_⟩
  by_contra hne
  have hmem : j ∈ p.support := (mem_support_iff).mpr hne
  have := Finset.le_sup (f := id) hmem
  simp at this
  omega

theorem degLE_pred {p : Twisted K} {d : ℕ} (h : DegreeLE p d) (h0 : coeff p d = 0) :
    (d = 0 → p = 0) ∧ (0 < d → DegreeLE p (d - 1)) := by
  constructor
  · intro hd
    subst hd
    apply ext'
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h0
    · simpa using h n hn
  · intro hd j hj
    rcases eq_or_lt_of_le (Nat.le_of_pred_lt hj) with h1 | h1
    · rw [← h1]; exact h0
    · exact h j h1

theorem zero_of_low (J : Ideal (Twisted K)) (d : ℕ)
    (hlow : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0) {Q : Twisted K} (hQ : Q ∈ J)
    (hd : DegreeLE Q d) (h0 : coeff Q d = 0) : Q = 0 := by
  obtain ⟨h1, h2⟩ := degLE_pred hd h0
  rcases Nat.eq_zero_or_pos d with hz | hp
  · exact h1 hz
  · exact hlow (d - 1) (by omega) Q hQ (h2 hp)

theorem exists_lowest (J : Ideal (Twisted K)) (hJ : J ≠ ⊥) :
    ∃ d P, IsLowestGenerator J d P := by
  classical
  have hex : ∃ d, ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q d := by
    obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨d, hd⟩ := degLE_exists Q
    exact ⟨d, Q, hQ, hQ0, hd⟩
  let d := Nat.find hex
  have hdspec := Nat.find_spec hex
  have hlow : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQ hQe
    by_contra hne
    exact Nat.find_min hex he ⟨Q, hQ, hne, hQe⟩
  let I : Ideal (Polynomial K) :=
    { carrier := {c | ∃ Q ∈ J, DegreeLE Q d ∧ coeff Q d = c}
      add_mem' := by
        rintro _ _ ⟨Q1, h1, d1, rfl⟩ ⟨Q2, h2, d2, rfl⟩
        refine ⟨Q1 + Q2, J.add_mem h1 h2, fun j hj => ?_, coeff_add _ _ _⟩
        rw [coeff_add, d1 j hj, d2 j hj, add_zero]
      zero_mem' := ⟨0, J.zero_mem, fun j _ => coeff_zero j, coeff_zero d⟩
      smul_mem' := by
        rintro c _ ⟨Q, hQ, dQ, rfl⟩
        refine ⟨SkewPolynomial.C c * Q, ?_, fun j hj => ?_, ?_⟩
        · exact J.smul_mem (SkewPolynomial.C c) hQ
        · rw [coeff_C_mul', dQ j hj, mul_zero]
        · rw [coeff_C_mul', smul_eq_mul] }
  obtain ⟨g, hg⟩ := (inferInstance : Submodule.IsPrincipal I)
  have hgI : g ∈ I := by rw [hg]; exact Submodule.mem_span_singleton_self g
  obtain ⟨P, hP, dP, hPg⟩ := hgI
  obtain ⟨Q0, hQ0, hQ00, dQ0⟩ := hdspec
  have hg0 : g ≠ 0 := by
    intro hg0
    have hmem : coeff Q0 d ∈ I := ⟨Q0, hQ0, dQ0, rfl⟩
    rw [hg, hg0, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hmem
    exact hQ00 (zero_of_low J d hlow hQ0 dQ0 hmem)
  refine ⟨d, P, hP, by rw [hPg]; exact hg0, dP, hlow, fun Q hQ dQ => ?_⟩
  have hmem : coeff Q d ∈ I := ⟨Q, hQ, dQ, rfl⟩
  rw [hg] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨a, ?_⟩
  have hR : Q - SkewPolynomial.C a * P ∈ J := J.sub_mem hQ (J.smul_mem _ hP)
  have dR : DegreeLE (Q - SkewPolynomial.C a * P) d := by
    intro j hj; rw [coeff_sub, coeff_C_mul', dQ j hj, dP j hj, mul_zero, sub_zero]
  have cR : coeff (Q - SkewPolynomial.C a * P) d = 0 := by
    rw [coeff_sub, coeff_C_mul', hPg, ← ha, smul_eq_mul, sub_self]
  exact sub_eq_zero.mp (zero_of_low J d hlow hR dR cR)

theorem unique_lowest (J : Ideal (Twisted K)) {d e : ℕ} {P Q : Twisted K}
    (hP : IsLowestGenerator J d P) (hQ : IsLowestGenerator J e Q) :
    e = d ∧ ∃ u : Kˣ, Q = SkewPolynomial.C (Polynomial.C (u : K)) * P := by
  obtain ⟨hPJ, hPc, hPd, hPlow, hPgen⟩ := hP
  obtain ⟨hQJ, hQc, hQd, hQlow, hQgen⟩ := hQ
  have hed : e = d := by
    rcases lt_trichotomy e d with h | h | h
    · have := hPlow e h Q hQJ hQd
      rw [this, coeff_zero] at hQc; exact absurd rfl hQc
    · exact h
    · have := hQlow d h P hPJ hPd
      rw [this, coeff_zero] at hPc; exact absurd rfl hPc
  subst hed
  refine ⟨rfl, ?_⟩
  obtain ⟨a, ha⟩ := hPgen Q hQJ hQd
  obtain ⟨b, hb⟩ := hQgen P hPJ hPd
  have hab : b * a = 1 := by
    have h1 : coeff P e = b * (a * coeff P e) := by
      conv_lhs => rw [hb]
      rw [coeff_C_mul', ha, coeff_C_mul']
    have h2 : (b * a - 1) * coeff P e = 0 := by rw [sub_mul, mul_assoc, ← h1, one_mul, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hPc
  have hau : IsUnit a := ⟨⟨a, b, by rw [mul_comm]; exact hab, hab⟩, rfl⟩
  obtain ⟨r, hr, hra⟩ := Polynomial.isUnit_iff.mp hau
  refine ⟨hr.unit, ?_⟩
  rw [ha, IsUnit.unit_spec, hra]

end OMA.X_arxiv_2302_13480

open OMA.X_arxiv_2302_13480 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := by
  intro K _ _ J hJ
  obtain ⟨d, P, hP⟩ := exists_lowest J hJ
  exact ⟨d, P, hP, fun e Q hQ => unique_lowest J hP hQ⟩
