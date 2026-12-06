import OMAStatements.S_arxiv_2206_05177
import Mathlib

open MvPolynomial

namespace P11j0H2206

theorem lin_ne {N : ℕ} (c : OMA.S_arxiv_2206_05177.Kqt) (a b : Fin N) (hab : a ≠ b) :
    (C c * X a - X b : MvPolynomial (Fin N) OMA.S_arxiv_2206_05177.Kqt) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single b 1)) h
  rw [coeff_sub, coeff_C_mul, coeff_X', coeff_X', coeff_zero] at this
  simp [Finsupp.single_left_inj, hab] at this

end P11j0H2206

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f h
  unfold OMA.S_arxiv_2206_05177.heckeT at h
  have hab : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
  have h2 := add_eq_left.mp h
  have inj := IsFractionRing.injective (MvPolynomial (Fin N) OMA.S_arxiv_2206_05177.Kqt)
    (FractionRing (MvPolynomial (Fin N) OMA.S_arxiv_2206_05177.Kqt))
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso
    rcases div_eq_zero_iff.mp h3 with h4 | h4
    · exact P11j0H2206.lin_ne OMA.S_arxiv_2206_05177.tpar _ _ hab ((map_eq_zero_iff _ inj).mp h4)
    · have : (X (⟨i, by omega⟩ : Fin N) - X ⟨i + 1, hi⟩ :
          MvPolynomial (Fin N) OMA.S_arxiv_2206_05177.Kqt) ≠ 0 := by
        have := P11j0H2206.lin_ne (1 : OMA.S_arxiv_2206_05177.Kqt) _ _ hab
        simpa using this
      exact this ((map_eq_zero_iff _ inj).mp h4)
  · exact inj (sub_eq_zero.mp h3)
