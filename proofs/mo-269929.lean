import OMAStatements.S_mo_269929

-- Problem: independence of elements of a finite field over a subfield (MathOverflow 269929)
-- Disproof, following a comment on the MathOverflow question: exponents that agree modulo n.
-- Take q = 2, n = k = 3, h = (0, 1, 4) and a an F_2-basis of F_8. Since x ^ 8 = x in F_8,
-- the columns a_i ^ 2 and a_i ^ 16 coincide, so the determinant vanishes, while m = 1 and the
-- basis is linearly independent over F_2.

namespace OMA.P269929

abbrev L := GaloisField 2 3

noncomputable instance instFt : Fintype L := Fintype.ofFinite _

theorem finrankL : Module.finrank (ZMod 2) L = 3 := GaloisField.finrank 2 (by norm_num)

theorem cardL : Fintype.card L = 8 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)]; norm_num

noncomputable def bas : Module.Basis (Fin 3) (ZMod 2) L := Module.finBasisOfFinrankEq _ _ finrankL

theorem pow16 (x : L) : x ^ 16 = x ^ 2 := by
  have h8 : x ^ 8 = x := by rw [← cardL]; exact FiniteField.pow_card x
  calc x ^ 16 = (x ^ 8) ^ 2 := by ring
    _ = x ^ 2 := by rw [h8]

theorem idem (y : L) (hy : y ^ 2 = y) : ∃ d : ZMod 2, algebraMap (ZMod 2) L d = y := by
  have : y * (y - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, hy, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp; exact (sub_eq_zero.1 h).symm⟩

end OMA.P269929

open OMA.P269929 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269929.main) := by
  intro H
  have hgcd : Finset.univ.gcd (![0, 1, 4] : Fin 3 → ℕ) = 1 := by decide
  have := (H (ZMod 2) L 3 3 ![0, 1, 4] (fun i => bas i) finrankL le_rfl
    (by decide) (by decide)).1
  rw [ZMod.card, hgcd] at this
  obtain ⟨c, hc0, hcp, hcs⟩ := this (by
    apply Matrix.det_zero_of_column_eq (show (1 : Fin 3) ≠ 2 by decide)
    intro i
    have h4 : (![0, 1, 4] : Fin 3 → ℕ) 2 = 4 := rfl
    have h1 : (![0, 1, 4] : Fin 3 → ℕ) 1 = 1 := rfl
    simp only [Matrix.of_apply, h4, h1]
    norm_num [pow16])
  simp only [Nat.gcd_one_left, pow_one] at hcp
  choose d hd using fun i => idem (c i) (hcp i)
  have hsum : ∑ i, d i • bas i = 0 := by
    rw [← hcs]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hd]
  have hd0 := Fintype.linearIndependent_iff.1 bas.linearIndependent d hsum
  apply hc0; funext i; rw [← hd i]; simp [hd0]
