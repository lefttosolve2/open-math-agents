import OMAStatements.S_arxiv_2302_13480
import Mathlib

namespace Ax230213480

open OMA.S_arxiv_2302_13480

theorem coeff_C_mul' {K : Type} [Field K] [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (a : Polynomial K) (P : Twisted K) (n : ℕ) :
    SkewPolynomial.coeff (SkewPolynomial.C a * P) n = a * SkewPolynomial.coeff P n := by
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha m r q _ _ ih =>
    rw [mul_add, SkewPolynomial.coeff_add, SkewPolynomial.coeff_add, ih,
      SkewPolynomial.C_mul_monomial, SkewPolynomial.coeff_monomial,
      SkewPolynomial.coeff_monomial, mul_add]
    split_ifs <;> simp

def leadIdeal (K : Type) [Field K] [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (J : Ideal (Twisted K)) (d : ℕ) : Ideal (Polynomial K) where
  carrier := {c | ∃ Q ∈ J, DegreeLE Q d ∧ SkewPolynomial.coeff Q d = c}
  zero_mem' := ⟨0, J.zero_mem, fun j _ => SkewPolynomial.coeff_zero j, SkewPolynomial.coeff_zero d⟩
  add_mem' := by
    rintro a b ⟨Qa, hQa, hda, rfl⟩ ⟨Qb, hQb, hdb, rfl⟩
    refine ⟨Qa + Qb, J.add_mem hQa hQb, ?_, SkewPolynomial.coeff_add _ _ _⟩
    intro j hj
    rw [SkewPolynomial.coeff_add, hda j hj, hdb j hj, add_zero]
  smul_mem' := by
    rintro a c ⟨Q, hQ, hdQ, rfl⟩
    refine ⟨SkewPolynomial.C a * Q, J.mul_mem_left _ hQ, ?_, ?_⟩
    · intro j hj
      rw [coeff_C_mul', hdQ j hj, mul_zero]
    · rw [coeff_C_mul']
      rfl

theorem main' (K : Type) [Field K] [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (J : Ideal (Twisted K)) (hJ : J ≠ ⊥) :
    ∃ d P, IsLowestGenerator J d P ∧
      ∀ e Q, IsLowestGenerator J e Q →
        e = d ∧ ∃ u : Kˣ, Q = SkewPolynomial.C (Polynomial.C (u : K)) * P := by
  classical
  obtain ⟨Q₀, hQ₀J, hQ₀ne⟩ : ∃ Q ∈ J, Q ≠ (0 : Twisted K) := by
    by_contra h
    push_neg at h
    exact hJ ((Submodule.eq_bot_iff J).mpr h)
  have hex : ∃ d, ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q d := by
    refine ⟨Q₀.support.sup id, Q₀, hQ₀J, hQ₀ne, ?_⟩
    intro j hj
    by_contra hc
    have hmem : j ∈ Q₀.support := SkewPolynomial.mem_support_iff.mpr hc
    have h2 : id j ≤ Q₀.support.sup id := Finset.le_sup (f := id) hmem
    exact absurd hj (not_lt.mpr h2)
  obtain ⟨Q₁, hQ₁J, hQ₁ne, hQ₁d⟩ := Nat.find_spec hex
  have hmin : ∀ e < Nat.find hex, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQ hdeg
    by_contra hne
    exact Nat.find_min hex he ⟨Q, hQ, hne, hdeg⟩
  generalize Nat.find hex = d at hQ₁d hmin
  have low_zero : ∀ W ∈ J, DegreeLE W d → SkewPolynomial.coeff W d = 0 → W = 0 := by
    intro W hW hdeg h0
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · apply SkewPolynomial.ext
      intro n
      rw [SkewPolynomial.coeff_zero]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn]
        rw [hd0] at h0
        exact h0
      · exact hdeg n (by omega)
    · apply hmin (d - 1) (by omega) W hW
      intro j hj
      rcases Nat.lt_or_ge d j with h | h
      · exact hdeg j h
      · have hjd : j = d := by omega
        rw [hjd]
        exact h0
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (leadIdeal K J d)).principal
  have hgmem : g ∈ leadIdeal K J d := by
    rw [hg]
    exact Submodule.mem_span_singleton_self g
  obtain ⟨P, hPJ, hPd, hPg⟩ := hgmem
  have hQ₁c : SkewPolynomial.coeff Q₁ d ≠ 0 := fun h0 => hQ₁ne (low_zero Q₁ hQ₁J hQ₁d h0)
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 : SkewPolynomial.coeff Q₁ d ∈ leadIdeal K J d := ⟨Q₁, hQ₁J, hQ₁d, rfl⟩
    rw [hg] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
    rw [h0, smul_zero] at ha
    exact hQ₁c ha.symm
  have hgen : ∀ Q ∈ J, DegreeLE Q d → ∃ a : Polynomial K, Q = SkewPolynomial.C a * P := by
    intro Q hQ hdeg
    have h1 : SkewPolynomial.coeff Q d ∈ leadIdeal K J d := ⟨Q, hQ, hdeg, rfl⟩
    rw [hg] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
    refine ⟨a, ?_⟩
    have hW : Q - SkewPolynomial.C a * P = 0 := by
      apply low_zero _ (J.sub_mem hQ (J.mul_mem_left _ hPJ))
      · intro j hj
        rw [SkewPolynomial.coeff_sub, coeff_C_mul', hdeg j hj, hPd j hj, mul_zero, sub_zero]
      · rw [SkewPolynomial.coeff_sub, coeff_C_mul', hPg, ← ha]
        exact sub_self _
    exact sub_eq_zero.mp hW
  refine ⟨d, P, ⟨hPJ, by rw [hPg]; exact hg0, hPd, hmin, hgen⟩, ?_⟩
  rintro e Q ⟨hQJ, hQe, hQdeg, hQmin, hQgen⟩
  have hed : e = d := by
    rcases Nat.lt_trichotomy e d with h | h | h
    · exfalso
      apply hQe
      rw [hmin e h Q hQJ hQdeg]
      exact SkewPolynomial.coeff_zero e
    · exact h
    · exfalso
      have hP0 := hQmin d h P hPJ hPd
      rw [hP0, SkewPolynomial.coeff_zero] at hPg
      exact hg0 hPg.symm
  subst hed
  refine ⟨rfl, ?_⟩
  obtain ⟨a, ha⟩ := hgen Q hQJ hQdeg
  obtain ⟨b, hb⟩ := hQgen P hPJ hPd
  have h1 : SkewPolynomial.coeff Q e = a * g := by rw [ha, coeff_C_mul', hPg]
  have h2 : g = b * SkewPolynomial.coeff Q e := by
    have h3 := congrArg (fun W => SkewPolynomial.coeff W e) hb
    simp only [coeff_C_mul'] at h3
    rw [hPg] at h3
    exact h3
  have h3 : (b * a) * g = 1 * g := by
    rw [one_mul, mul_assoc, ← h1]
    exact h2.symm
  have hba : b * a = 1 := mul_right_cancel₀ hg0 h3
  have hunit : IsUnit a := IsUnit.of_mul_eq_one b (by rw [mul_comm]; exact hba)
  obtain ⟨r, hr, hra⟩ := Polynomial.isUnit_iff.mp hunit
  refine ⟨hr.unit, ?_⟩
  rw [ha, ← hra]
  rfl

end Ax230213480

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := fun K _ _ J hJ => Ax230213480.main' K J hJ
