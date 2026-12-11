import OMAStatements.S_mo_444956
import Mathlib
open OMA.S_mo_444956
private theorem normalForm {G : Type*} [Group G] (F : MarkedMap G) (i j : Bool) (n : ℤ) : F.mon i j n = (cond i (F.mon false true 0) 1)⁻¹ * F.mon false false 1 ^ n * cond j (F.mon false true 0) 1 := by
  let f : Multiplicative ℤ →* G :=
    { toFun := fun x => F.mon false false x.toAdd
      map_one' := F.id_mon false
      map_mul' := fun x y => F.comp_mon false false false x.toAdd y.toAdd }
  have hp : F.mon false false n = F.mon false false 1 ^ n := by
    simpa [f] using f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  have h (t : Bool) : F.mon false t 0 = cond t (F.mon false true 0) 1 := by cases t <;> simp [F.id_mon]
  have h₁ := F.comp_mon false i j 0 n
  have h₂ := F.comp_mon false false j n 0
  rw [zero_add,h i] at h₁
  rw [add_zero,hp,h j] at h₂
  rw [mul_assoc, ← h₂, h₁, inv_mul_cancel_left]

theorem OMA.solution : type_of% @OMA.S_mo_444956.main := by
  intro G _ _
  constructor
  · constructor
    · intro F H eq
      have ha : F.mon false false 1 = H.mon false false 1 := congrArg Prod.fst eq
      have hb : F.mon false true 0 = H.mon false true 0 := congrArg Prod.snd eq
      have hm : F.mon = H.mon := by
        funext i j n
        rw [normalForm F, normalForm H, ha, hb]
      cases F; cases H; congr
    · rintro ⟨a,b⟩
      refine ⟨{ mon := fun i j n => (cond i b 1)⁻¹ * a ^ n * cond j b 1
                id_mon := by simp
                comp_mon := by simp [zpow_add,mul_assoc] }, ?_⟩
      simp
  · intro F
    simpa using normalForm F true true 1
