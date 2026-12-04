import OMAStatements.S_mo_231449
import Mathlib

open Equiv

private lemma regSwap {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) : Perm.sign (Equiv.mulLeft (swap i j)) = 1 := by
  classical
  let s := (Finset.univ : Finset (Fin n)).erase i |>.erase j
  have hs : 2 ≤ s.card := by
    simp [s, Finset.card_erase_of_mem, hij.symm, hn]; omega
  obtain ⟨k,hk,l,hl,hkl⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  simp [s] at hk hl
  let a := swap i j
  let b := swap k l
  let P := fun x : Perm (Fin n) => x.symm k < x.symm l
  have hb (x) : P (b * x) ↔ ¬ P x := by
    simp [P,b, Perm.mul_def, not_lt, le_iff_lt_or_eq, hkl.symm]
  have ha (x) : P (a * x) ↔ P x := by
    simp [P,a,Perm.mul_def,swap_apply_of_ne_of_ne,hk,hl]
  have comm : Commute b a := by
    apply Perm.Disjoint.commute
    apply Perm.disjoint_swap_swap
    simp_all
  let f := fun x => if P x then b * x else a * (b * x)
  have bb (x : Perm (Fin n)) : b * (b * x) = x := by simp [← mul_assoc,b]
  have hf (x) : f (f x) = a * x := by
    by_cases h : P x
    · simp only [f, if_pos h, hb, not_true_eq_false, h, if_false, bb]
    · simp only [f, if_neg h, ha, hb, not_false_eq_true, h, if_true]
      rw [← mul_assoc b a, comm.eq, mul_assoc, bb]
  have inj : Function.Injective f := fun x y e => mul_left_cancel ((hf x).symm.trans ((congrArg f e).trans (hf y)))
  let r := Equiv.ofBijective f ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  have he : Equiv.mulLeft a = r * r := by ext x : 1; exact (hf x).symm
  change Perm.sign (Equiv.mulLeft a) = _
  rw [he, Perm.sign_mul]
  exact Int.units_mul_self _

theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  constructor
  · intro n hn g
    induction g using Perm.swap_induction_on with
    | one =>
      have e : Equiv.mulLeft (1 : Perm (Fin n)) = 1 := by ext x : 1; exact one_mul x
      rw [e, map_one]
    | swap_mul g i j hij ih =>
      have e : Equiv.mulLeft (swap i j * g) = Equiv.mulLeft (swap i j) * Equiv.mulLeft g := by ext x : 1; exact mul_assoc _ _ _
      rw [e,Perm.sign_mul, regSwap hn i j hij, ih, one_mul]
  · constructor <;> decide
