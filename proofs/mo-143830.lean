import OMAStatements.S_mo_143830
import Mathlib

open Zsqrtd

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  classical
  constructor
  · let S : Subring (ℤ√2) :=
      { carrier := {z | (z.im : ZMod 2) = 0}
        zero_mem' := by change (0 : ZMod 2) = 0; rfl
        one_mem' := by change (0 : ZMod 2) = 0; rfl
        add_mem' := fun {a b} ha hb => by
          change ((a.im + b.im : ℤ) : ZMod 2) = 0
          push_cast
          rw [show (a.im : ZMod 2) = 0 from ha, show (b.im : ZMod 2) = 0 from hb, add_zero]
        neg_mem' := fun {a} ha => by
          change ((-a.im : ℤ) : ZMod 2) = 0
          push_cast
          rw [show (a.im : ZMod 2) = 0 from ha, neg_zero]
        mul_mem' := fun {a b} ha hb => by
          change ((a.re * b.im + a.im * b.re : ℤ) : ZMod 2) = 0
          push_cast
          rw [show (a.im : ZMod 2) = 0 from ha, show (b.im : ZMod 2) = 0 from hb,
            mul_zero, zero_mul, add_zero] }
    have hS : Subring.closure {z : ℤ√2 | z.norm = 1} ≤ S := by
      apply Subring.closure_le.mpr
      intro z hz
      have h4 := congrArg (fun x : ℤ => (x : ZMod 4)) (show z.norm = 1 from hz)
      rw [norm_def] at h4
      push_cast at h4
      have hc : ∀ a b : ZMod 4, a * a - 2 * (b * b) = 1 → b = 0 ∨ b = 2 := by decide
      have hz4 := hc z.re z.im (by linear_combination h4)
      let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
      change (z.im : ZMod 2) = 0
      rcases hz4 with h | h
      · simpa [φ] using congrArg φ h
      · have h₂ : φ (2 : ZMod 4) = 0 := by dsimp [φ]; decide
        have hh := congrArg φ h
        rw [h₂] at hh
        simpa [φ] using hh
    intro h
    have hm : (⟨0,1⟩ : ℤ√2) ∈ S := hS (h.symm ▸ Subring.mem_top _)
    change (1 : ZMod 2) = 0 at hm
    exact one_ne_zero hm
  · let S := Subring.closure {z : ℤ√3 | z.norm = 1}
    let a : ℤ√3 := ⟨2,1⟩
    let w : ℤ√3 := ⟨0,1⟩
    have ha : a ∈ S := Subring.subset_closure (by decide : a.norm = 1)
    have hw : w ∈ S := by
      have h := S.sub_mem ha (intCast_mem S 2)
      exact h
    apply top_unique
    intro z _
    have hz : (z.re : ℤ√3) + (z.im : ℤ√3) * w = z := by
      apply Zsqrtd.ext <;> simp [w]
    rw [← hz]
    exact S.add_mem (intCast_mem S _) (S.mul_mem (intCast_mem S _) hw)
