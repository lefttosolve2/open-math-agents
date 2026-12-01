import OMAStatements.S_mo_10889
import Mathlib
open OMA.S_mo_10889
theorem OMA.solution : type_of% @OMA.S_mo_10889.main := by
  intro L M a b hab hmax c d T hcd hrec
  obtain ⟨hla,hab,hbm⟩ := hab
  obtain ⟨hlc,hcd,hdm⟩ := hcd
  let k := M - 2
  have hk : k + 2 = M := by dsimp [k]; omega
  have ha : a ≤ k := by omega
  have hb : b ≤ k+1 := by omega
  have hm := hmax k (k+1) ⟨by omega, by omega, by omega⟩
  have cop : k.Coprime (k+1) := Nat.coprime_self_add_right.mpr (by simp)
  rw [cop.lcm_eq_mul] at hm
  have hm' := hm.trans (Nat.lcm_le_mul (by omega) (by omega))
  have ea : a = k := by
    by_contra hn
    have h := Nat.mul_lt_mul_of_pos_right (show a < k by omega) (show 0 < k+1 by omega)
    have hh := Nat.mul_le_mul_left a hb
    omega
  subst a
  have eb : b = k+1 := by
    by_contra hn
    have h := Nat.mul_lt_mul_of_pos_left (show b < k+1 by omega) (show 0 < k by omega)
    omega
  subst b
  have ht : T < d := by
    by_contra hn
    let x : Fin (T+1) × Fin (T+1) := (⟨d, by omega⟩, 0)
    let y : Fin (T+1) × Fin (T+1) := (0, ⟨c, by omega⟩)
    have he : x = y := hrec (by simp [x,y,Nat.mul_comm])
    have he' := congrArg (fun p : Fin (T+1) × Fin (T+1) => p.1.val) he
    change d = 0 at he'
    omega
  intro x y he
  change k * x.1.val + (k+1)*x.2.val = k*y.1.val + (k+1)*y.2.val at he
  have eq : (k+1)*(x.1.val+x.2.val)+y.1.val = (k+1)*(y.1.val+y.2.val)+x.1.val := by linarith only [he]
  have hmod := congrArg (fun n => n % (k+1)) eq
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show y.1.val < k+1 by have := y.1.isLt; omega), Nat.mod_eq_of_lt (show x.1.val < k+1 by have := x.1.isLt; omega)] at hmod
  rw [hmod] at he
  have h2 : x.2.val = y.2.val := by simpa using he
  exact Prod.ext (Fin.ext hmod.symm) (Fin.ext h2)