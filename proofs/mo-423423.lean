import OMAStatements.S_mo_423423
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_423423
open scoped BigOperators

namespace OMA.P_mo_423423

lemma sumFin_eq (n : Nat) (f : Fin n → Int) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_succ, ih]; rfl

lemma mul_zero_coeff (f g : Series) : Series.mul f g 0 = f 0 * g 0 := by
  simp [Series.mul, sumFin]

lemma shift_mul (f g : Series) (n : Nat) :
    Series.shift (Series.mul f g) n =
      g 0 * Series.shift f n + Series.mul f (Series.shift g) n := by
  simp only [Series.shift, Series.mul, sumFin_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self]
  rw [Int.mul_comm (f (n + 1)), Int.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have h : n + 1 - i.val = n - i.val + 1 := by omega
  rw [h]

lemma mul_neg_coeff (f g : Series) (n : Nat) :
    Series.mul f (Series.neg g) n = -Series.mul f g n := by
  simp [Series.mul, Series.neg, sumFin_eq, mul_neg, Finset.sum_neg_distrib]

lemma mul_zero_coeffs (f : Series) (n : Nat) :
    Series.mul f (fun _ => 0) n = 0 ∧ Series.mul (fun _ => 0) f n = 0 := by
  simp [Series.mul, sumFin_eq]

lemma nodal_eq {a b : NodalRing} (hp : a.p = b.p) (hq : a.q = b.q) : a = b := by
  cases a
  cases b
  cases hp
  cases hq
  rfl

lemma form_eq {a b : RosenlichtForm} (h1 : a.res1 = b.res1) (h2 : a.reg1 = b.reg1)
    (h3 : a.res2 = b.res2) (h4 : a.reg2 = b.reg2) : a = b := by
  cases a
  cases b
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

lemma add_res (a b : NodalRing) :
    poincareRes (NodalRing.add a b) = RosenlichtForm.add (poincareRes a) (poincareRes b) := by
  apply form_eq
  · rfl
  · rfl
  · exact Int.neg_add
  · funext n
    exact Int.neg_add

lemma mul_res (a b : NodalRing) :
    poincareRes (NodalRing.mul a b) = RosenlichtForm.smul a (poincareRes b) := by
  apply form_eq
  · exact mul_zero_coeff a.p b.p
  · funext n
    exact shift_mul a.p b.p n
  · change -Series.mul a.q b.q 0 = a.q 0 * -(b.q 0)
    rw [mul_zero_coeff, mul_neg]
  · funext n
    change -Series.shift (Series.mul a.q b.q) n =
      -(b.q 0) * Series.shift a.q n + Series.mul a.q (Series.neg (Series.shift b.q)) n
    rw [shift_mul, mul_neg_coeff, neg_mul, Int.neg_add]

lemma inv_res (a : NodalRing) : poincareResInv (poincareRes a) = a := by
  apply nodal_eq
  · funext n
    cases n <;> rfl
  · funext n
    cases n with
    | zero => exact neg_neg (a.q 0)
    | succ n => exact neg_neg (a.q (n + 1))

lemma res_inv (a : RosenlichtForm) : poincareRes (poincareResInv a) = a := by
  apply form_eq
  · rfl
  · rfl
  · exact neg_neg a.res2
  · funext n
    exact neg_neg (a.reg2 n)

lemma regular_iff (a : RosenlichtForm) :
    a.res1 = 0 ↔ ∃ α β : Series, a = regularForm α β := by
  constructor
  · intro h
    refine ⟨a.reg1, a.reg2, form_eq h rfl ?_ rfl⟩
    have hs := a.res_sum
    change a.res2 = 0
    omega
  · rintro ⟨α, β, rfl⟩
    rfl

end OMA.P_mo_423423

open OMA.P_mo_423423

theorem OMA.solution : type_of% @OMA.S_mo_423423.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨inv_res, res_inv⟩, ?_⟩
  · intro n
    exact (mul_zero_coeffs NodalRing.xGen.p n).1
  · intro n
    exact (mul_zero_coeffs NodalRing.yGen.q n).2
  · intro x y
    simp [wedge2]
  · exact fun a b => ⟨add_res a b, mul_res a b⟩
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨?_, regular_iff, ?_, fun a => regular_iff (poincareRes a)⟩
    · intro α1 β1 α2 β2 h
      exact ⟨congrArg RosenlichtForm.reg1 h, congrArg RosenlichtForm.reg2 h⟩
    · intro r
      exact ⟨⟨r, fun _ => 0, -r, fun _ => 0, by omega⟩, rfl⟩
