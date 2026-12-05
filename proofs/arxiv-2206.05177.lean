import OMAStatements.S_arxiv_2206_05177
import Mathlib

open OMA.S_arxiv_2206_05177

namespace OMA.P_arxiv_2206_05177

open MvPolynomial

lemma ne_zero_aux {N : ℕ} (c : Kqt) (a b : Fin N) (hab : a ≠ b) :
    C c * X a - X b ≠ (0 : MvPolynomial (Fin N) Kqt) := by
  intro h
  have := congrArg (coeff (Finsupp.single b 1)) h
  rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X, coeff_zero] at this
  have h1 : (Finsupp.single a 1 = Finsupp.single b 1) ↔ False := by
    constructor
    · intro h2
      exact hab (Finsupp.single_left_injective one_ne_zero h2)
    · intro h; exact h.elim
  simp only [h1, if_false, if_true, mul_zero, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.mp this)

end OMA.P_arxiv_2206_05177

open OMA.P_arxiv_2206_05177

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f h
  set a : Fin N := ⟨i, by omega⟩ with ha
  set b : Fin N := ⟨i + 1, hi⟩ with hb
  have hab : a ≠ b := by
    intro h'; rw [ha, hb, Fin.mk.injEq] at h'; omega
  unfold heckeT at h
  have h2 : emb N (MvPolynomial.C tpar * MvPolynomial.X a - MvPolynomial.X b) /
      emb N (MvPolynomial.X a - MvPolynomial.X b) *
      (emb N (MvPolynomial.rename (Equiv.swap a b) f) - emb N f) = 0 := by
    linear_combination h
  have inj : Function.Injective (emb N) :=
    IsFractionRing.injective (MvPolynomial (Fin N) Kqt) (FractionRing (MvPolynomial (Fin N) Kqt))
  have hnum : emb N (MvPolynomial.C tpar * MvPolynomial.X a - MvPolynomial.X b) ≠ 0 := by
    rw [ne_eq, ← map_zero (emb N)]
    intro h3
    exact ne_zero_aux tpar a b hab (inj h3)
  have hden : emb N (MvPolynomial.X a - MvPolynomial.X b) ≠ 0 := by
    rw [ne_eq, ← map_zero (emb N)]
    intro h3
    apply ne_zero_aux 1 a b hab
    rw [MvPolynomial.C_1, one_mul]
    exact inj h3
  rcases mul_eq_zero.mp h2 with h4 | h4
  · exact absurd h4 (div_ne_zero hnum hden)
  · exact inj (sub_eq_zero.mp h4)
