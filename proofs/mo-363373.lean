import OMAStatements.S_mo_363373
import Mathlib

open Matrix Polynomial

namespace OMA.X_mo_363373

private theorem rational_order_five (A : Matrix (Fin 3) (Fin 3) ℚ) (hA : A ^ 5 = 1) :
    A = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let q : ℚ[X] := minpoly ℚ A
  let c : ℚ[X] := cyclotomic 5 ℚ
  have hq : q.natDegree ≤ 3 := by
    have hd := natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero
    simpa [q] using hd
  have hc : c.natDegree = 4 := by
    rw [show c = cyclotomic 5 ℚ by rfl, natDegree_cyclotomic]
    decide
  have hirr : Irreducible c := cyclotomic.irreducible_rat (by decide)
  have hcop : IsCoprime q c := by
    rcases hirr.isCoprime_or_dvd q with h | h
    · exact h.symm
    · have hd := natDegree_le_of_dvd (h.trans A.minpoly_dvd_charpoly) A.charpoly_monic.ne_zero
      rw [hc, charpoly_natDegree_eq_dim] at hd
      norm_num at hd
  have hdvd : q ∣ (X - 1) * c := by
    rw [mul_comm, show c = cyclotomic 5 ℚ by rfl, cyclotomic_prime_mul_X_sub_one]
    apply minpoly.dvd
    simp [hA]
  have hx : q ∣ (X - 1 : ℚ[X]) := hcop.dvd_of_dvd_mul_right hdvd
  have hzero := (minpoly.dvd_iff (A := ℚ) (x := A)).mp hx
  exact sub_eq_zero.mp (by simpa using hzero)

end OMA.X_mo_363373

open OMA.X_mo_363373 in
theorem OMA.solution : type_of% @OMA.S_mo_363373.main := by
  intro ⟨f, hf⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : 5 ∣ Nat.card (alternatingGroup (Fin 5)) := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 5 hd
  have hx5 : x ^ 5 = 1 := by simpa only [hx] using pow_orderOf_eq_one x
  have hfx5 : f x ^ 5 = 1 := by rw [← map_pow, hx5, map_one]
  let A : Matrix (Fin 3) (Fin 3) ℤ := ↑(f x)
  have hA5 : A ^ 5 = 1 := by
    simpa [A] using congrArg (fun z : Matrix.GeneralLinearGroup (Fin 3) ℤ =>
      (z : Matrix (Fin 3) (Fin 3) ℤ)) hfx5
  let C : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hC : C A = 1 := rational_order_five _ (by rw [← map_pow, hA5, map_one])
  have hA : A = 1 := by
    apply Matrix.map_injective (Int.cast_injective (α := ℚ))
    change C A = C 1
    rw [hC, map_one]
  have hfx : f x = 1 := Units.ext hA
  have h1 : x = 1 := hf (hfx.trans f.map_one.symm)
  norm_num [h1] at hx
