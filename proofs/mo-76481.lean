import OMAStatements.S_mo_76481

open OMA.S_mo_76481

namespace OMA.S_mo_76481_Counterexample

private abbrev M := Fin 3 → Fin 2 → ZMod 2

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma m_add_self (A : M) : A + A = 0 := by
  funext i j
  exact zmod2_add_self (A i j)

private def Γ (A : M) : Sub 5 where
  carrier := {v |
    v 2 = A 0 0 * v 0 + A 0 1 * v 1 ∧
    v 3 = A 1 0 * v 0 + A 1 1 * v 1 ∧
    v 4 = A 2 0 * v 0 + A 2 1 * v 1}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rcases hu with ⟨h2, h3, h4⟩
    rcases hv with ⟨k2, k3, k4⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, h2, h3, h4, k2, k3, k4] <;> ring
  smul_mem' c {v} hv := by
    rcases hv with ⟨h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, h2, h3, h4] <;> ring

private lemma Γ_injective : Function.Injective Γ := by
  intro A B hAB
  have hv0 : (![1, 0, A 0 0, A 1 0, A 2 0] : Fin 5 → ZMod 2) ∈ Γ B := by
    rw [← hAB]
    simp [Γ]
  have hv1 : (![0, 1, A 0 1, A 1 1, A 2 1] : Fin 5 → ZMod 2) ∈ Γ B := by
    rw [← hAB]
    simp [Γ]
  simp only [Γ, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, mul_zero, add_zero, zero_add] at hv0 hv1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [hv0, hv1]

private def phiFun (B : M) (v : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  ![v 0, v 1,
    v 2 + B 0 0 * v 0 + B 0 1 * v 1,
    v 3 + B 1 0 * v 0 + B 1 1 * v 1,
    v 4 + B 2 0 * v 0 + B 2 1 * v 1]

private lemma zmod2_invol (a b c : ZMod 2) : a + b + c + b + c = a := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc a + b + c + b + c = a + (2 : ZMod 2) * (b + c) := by ring
    _ = a := by rw [h2]; ring

private lemma phiFun_invol (B : M) (v : Fin 5 → ZMod 2) : phiFun B (phiFun B v) = v := by
  funext i
  fin_cases i <;> simp [phiFun, zmod2_invol]

private def Φ (B : M) : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun := phiFun B
  invFun := phiFun B
  left_inv := phiFun_invol B
  right_inv := phiFun_invol B
  map_add' u v := by
    funext i
    fin_cases i <;> simp [phiFun] <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [phiFun] <;> ring

private lemma map_Φ_Γ (A B : M) : (Γ A).map (Φ B).toLinearMap = Γ (A + B) := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with ⟨h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [Φ, phiFun, h2, h3, h4] <;> ring
  · intro hw
    refine ⟨Φ B w, ?_, phiFun_invol B w⟩
    rcases hw with ⟨h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, phiFun,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2, Pi.add_apply]
      have h2' : (2 : ZMod 2) = 0 := rfl
      calc (A 0 0 + B 0 0) * w 0 + (A 0 1 + B 0 1) * w 1 + B 0 0 * w 0 + B 0 1 * w 1
          = A 0 0 * w 0 + A 0 1 * w 1 + (2 : ZMod 2) * (B 0 0 * w 0 + B 0 1 * w 1) := by ring
        _ = A 0 0 * w 0 + A 0 1 * w 1 := by rw [h2']; ring
    · simp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, phiFun,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3, Pi.add_apply]
      have h2' : (2 : ZMod 2) = 0 := rfl
      calc (A 1 0 + B 1 0) * w 0 + (A 1 1 + B 1 1) * w 1 + B 1 0 * w 0 + B 1 1 * w 1
          = A 1 0 * w 0 + A 1 1 * w 1 + (2 : ZMod 2) * (B 1 0 * w 0 + B 1 1 * w 1) := by ring
        _ = A 1 0 * w 0 + A 1 1 * w 1 := by rw [h2']; ring
    · simp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, phiFun,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h4, Pi.add_apply]
      have h2' : (2 : ZMod 2) = 0 := rfl
      calc (A 2 0 + B 2 0) * w 0 + (A 2 1 + B 2 1) * w 1 + B 2 0 * w 0 + B 2 1 * w 1
          = A 2 0 * w 0 + A 2 1 * w 1 + (2 : ZMod 2) * (B 2 0 * w 0 + B 2 1 * w 1) := by ring
        _ = A 2 0 * w 0 + A 2 1 * w 1 := by rw [h2']; ring

private lemma dS_map (f : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] (Fin 5 → ZMod 2)) (U V : Sub 5) :
    dS (U.map f.toLinearMap) (V.map f.toLinearMap) = dS U V := by
  unfold dS
  rw [← Submodule.map_sup, ← Submodule.map_inf _ f.injective]
  have hsup := (Submodule.equivMapOfInjective f.toLinearMap f.injective (U ⊔ V)).finrank_eq
  have hinf := (Submodule.equivMapOfInjective f.toLinearMap f.injective (U ⊓ V)).finrank_eq
  rw [← hsup, ← hinf]

end OMA.S_mo_76481_Counterexample

open OMA.S_mo_76481_Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76481.main) := by
  intro hmain
  let G : Set (Sub 5) := Set.range Γ
  let e : M ≃ G := Equiv.ofInjective Γ Γ_injective
  let inst : CommGroup G :=
    { mul := fun a b => e (e.symm a + e.symm b)
      one := e 0
      inv := id
      mul_assoc := fun a b c => by
        change e (e.symm (e (e.symm a + e.symm b)) + e.symm c) =
          e (e.symm a + e.symm (e (e.symm b + e.symm c)))
        simp [add_assoc]
      one_mul := fun a => by
        change e (e.symm (e 0) + e.symm a) = a
        simp
      mul_one := fun a => by
        change e (e.symm a + e.symm (e 0)) = a
        simp
      inv_mul_cancel := fun a => by
        change e (e.symm a + e.symm a) = e 0
        simp [m_add_self]
      mul_comm := fun a b => by
        change e (e.symm a + e.symm b) = e (e.symm b + e.symm a)
        simp [add_comm] }
  have hcompat : Compatible G inst := by
    intro a b
    let _ := inst
    have hmul : ((a * b : G) : Sub 5) = Γ (e.symm a + e.symm b) := rfl
    have hone : ((1 : G) : Sub 5) = Γ 0 := rfl
    have ha : (a : Sub 5) = Γ (e.symm a) := congrArg Subtype.val (e.apply_symm_apply a).symm
    have hb : (b : Sub 5) = Γ (e.symm b) := congrArg Subtype.val (e.apply_symm_apply b).symm
    rw [hmul, hone, ha, hb]
    have h1 : Γ (e.symm a + e.symm b) = (Γ (e.symm a)).map (Φ (e.symm b)).toLinearMap :=
      (map_Φ_Γ (e.symm a) (e.symm b)).symm
    have h2 : Γ 0 = (Γ (e.symm b)).map (Φ (e.symm b)).toLinearMap := by
      rw [map_Φ_Γ, m_add_self]
    rw [h1, h2]
    exact dS_map (Φ (e.symm b)) (Γ (e.symm a)) (Γ (e.symm b))
  have hcard_le : Nat.card G ≤ 2 ^ 5 := (hmain 5).1 G inst hcompat
  have hcard_eq : Nat.card G = 64 := by
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
    simp [M]
  omega
