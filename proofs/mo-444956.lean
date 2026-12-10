import OMAStatements.S_mo_444956
open OMA.S_mo_444956
private theorem normalForm {G : Type*} [Group G] (F : MarkedMap G) (i j : Bool) (n : ℤ) :
    F.mon i j n = (F.mon false i 0)⁻¹ * F.mon false false 1 ^ n * F.mon false j 0 := by
  let f : Multiplicative ℤ →* G :=
    { toFun := fun x => F.mon false false x.toAdd
      map_one' := F.id_mon false
      map_mul' := fun x y => F.comp_mon false false false x.toAdd y.toAdd }
  have hp : F.mon false false n = F.mon false false 1 ^ n := by
    simpa [f] using f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← F.comp_mon, zero_add,
    ← hp, ← F.comp_mon, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_444956.main := by
  intro G _ _
  constructor
  · constructor
    · intro F H eq
      have ⟨ha, hb⟩ := Prod.mk.inj eq
      have hm : F.mon = H.mon := by
        funext i j n
        rw [normalForm F, normalForm H, ha]
        cases i <;> cases j <;> simp [F.id_mon, H.id_mon, hb]
      cases F; cases H; congr
    · rintro ⟨a,b⟩
      let c := fun i => cond i b 1
      refine ⟨{ mon := fun i j n => (c i)⁻¹ * a ^ n * c j
                id_mon := by simp
                comp_mon := by intros; simp [zpow_add,mul_assoc] }, ?_⟩
      simp [c]
  · intro F
    simpa using normalForm F true true 1
