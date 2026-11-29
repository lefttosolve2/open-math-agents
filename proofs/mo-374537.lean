import OMAStatements.S_mo_374537
import Mathlib.Tactic

open Matrix OMA.S_mo_374537

/-- Appending the Vandermonde duplicates the identity row at the zero node. -/
theorem OMA.solution : type_of% @OMA.S_mo_374537.main := by
  intro h
  let x : Fin 2 → ZMod 2 := fun i => (i.val : ZMod 2)
  have hV : (vandermonde x).det ≠ 0 := by
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    change (i.val : ZMod 2) = (j.val : ZMod 2) at hij
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
      using (ZMod.natCast_eq_natCast_iff' i.val j.val 2).mp hij
  let e : Fin 2 ↪ Fin 2 ⊕ Fin 2 :=
    ⟨fun i => if i = 0 then Sum.inl 0 else Sum.inr 0, by
      intro i j hij
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact hi.trans hj.symm
      · simp [hi, hj] at hij
      · simp [hi, hj] at hij
      · apply Fin.ext
        have hi1 : i.val ≠ 0 := fun v => hi (Fin.ext v)
        have hj1 : j.val ≠ 0 := fun v => hj (Fin.ext v)
        omega⟩
  apply h 2 x hV e
  apply det_zero_of_row_eq (i := 0) (j := 1) (by omega)
  funext j
  change (encoder 2 x) (e 0) j = (encoder 2 x) (e 1) j
  have h01 : (1 : Fin 2) ≠ 0 := by omega
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 j = (vandermonde x) 0 j
  by_cases hj : j = 0
  · subst j
    simp [vandermonde, x]
  · have hjpos : 0 < j.val := by
      have : j.val ≠ 0 := fun v => hj (Fin.ext v)
      omega
    simp [vandermonde, x, one_apply_ne (Ne.symm hj), zero_pow hjpos.ne']
