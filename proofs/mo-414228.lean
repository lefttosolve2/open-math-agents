import OMAStatements.S_mo_414228

/-!
Proof for mo-414228. Expanding the product of geometric sums over all choices
`a : PairIndex n → Fin (d+1)` gives `∑_a X^(∑_e edgeDegrees e (a e))`, so the coefficient of
`X^regularDegree` counts the choices whose degree vector is `d` at every vertex; the colourings
contribute the factor `c^n`.
-/

open OMA.S_mo_414228 Finset MvPolynomial

namespace OMA.P_mo_414228

theorem term {n : ℕ} (e : PairIndex n) (m : ℕ) :
    (X e.1.1 * X e.1.2 : MvPolynomial (Fin n) ℕ) ^ m = monomial (edgeDegrees e m) 1 := by
  rw [X, X, monomial_mul, monomial_pow, one_mul, one_pow, smul_add, Finsupp.smul_single,
    Finsupp.smul_single]
  simp [edgeDegrees]

theorem slots_eq (n d : ℕ) :
    slots n d = ∑ a : PairIndex n → Fin (d + 1),
      monomial (∑ e, edgeDegrees e (a e).val) 1 := by
  unfold slots
  simp_rw [term]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun a _ => ?_
  rw [monomial_sum_one]

theorem reg_iff {n d : ℕ} (F : Fin n →₀ ℕ) : (∀ v, F v = d) ↔ F = regularDegree n d := by
  have hr : ∀ v, regularDegree n d v = d := by
    intro v
    simp [regularDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]
  constructor
  · intro h; ext v; rw [h, hr]
  · rintro rfl v; exact hr v

end OMA.P_mo_414228

open OMA.P_mo_414228 in
theorem OMA.solution : type_of% @OMA.S_mo_414228.main := by
  intro n d c
  classical
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n → Fin c), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, mul_comm]
  congr 1
  rw [slots_eq, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and]
  rw [← reg_iff, Finsupp.coe_finset_sum]
