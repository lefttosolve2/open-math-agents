import OMAStatements.S_mo_62068
import Mathlib


namespace OMA.MO62068
open OMA.S_mo_62068

/-- the zero function on `[c, c + 1]` -/
def zeroOn (c : ℝ) : VarFun where
  a := c
  b := c + 1
  hab := by linarith
  f := fun _ => 0
  hf := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

end OMA.MO62068

open OMA.S_mo_62068 OMA.MO62068 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62068.main) := by
  rintro ⟨add, hdom, G, _, hadd⟩
  let _ := G
  set z : VarFun := 0
  have h1 := hadd (zeroOn (z.b + 1)) z
  rw [add_zero] at h1
  have h2 := (hdom (zeroOn (z.b + 1)) z).1
  rw [← h1] at h2
  have h3 : min (z.b + 1) z.a = z.b + 1 := h2.symm
  have h4 : z.b + 1 ≤ z.a := by
    have := min_le_right (z.b + 1) z.a
    linarith
  have := z.hab
  linarith
