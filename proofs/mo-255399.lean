import OMAStatements.S_mo_255399
import Mathlib

namespace OMA.S_mo_255399.Vol

abbrev G2 := Matrix.GeneralLinearGroup (Fin 2) ℤ_[2]

def Gs : Subgroup G2 where
  carrier := {g | g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, a3, b1, b2, b3]
  inv_mem' := by
    rintro g ⟨a1, a2, a3⟩
    have e1 : ∀ i j, (g.val * (g⁻¹).val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j :=
      fun i j => by rw [Units.mul_inv]
    have e2 : ∀ i j, ((g⁻¹).val * g.val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j :=
      fun i j => by rw [Units.inv_mul]
    show ((g⁻¹ : G2).val 0 1 = 0 ∧ (g⁻¹ : G2).val 1 0 = 0 ∧ (g⁻¹ : G2).val 1 1 = 1)
    generalize (g⁻¹ : G2).val = gi at e1 e2 ⊢
    have f1 := e1 1 0
    have f2 := e1 1 1
    have f3 := e2 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, a3] at f1 f2 f3
    exact ⟨f3, f1, f2⟩

def Hs : Subgroup G2 where
  carrier := {g | g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 0 0 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, a3, b1, b2, b3]
  inv_mem' := by
    rintro g ⟨a1, a2, a3⟩
    have e1 : ∀ i j, (g.val * (g⁻¹).val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j :=
      fun i j => by rw [Units.mul_inv]
    have e2 : ∀ i j, ((g⁻¹).val * g.val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j :=
      fun i j => by rw [Units.inv_mul]
    show ((g⁻¹ : G2).val 0 1 = 0 ∧ (g⁻¹ : G2).val 1 0 = 0 ∧ (g⁻¹ : G2).val 0 0 = 1)
    generalize (g⁻¹ : G2).val = gi at e1 e2 ⊢
    have f1 := e1 0 1
    have f2 := e1 0 0
    have f3 := e2 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, a2, a3] at f1 f2 f3
    exact ⟨f1, f3, f2⟩

lemma cont (i j : Fin 2) : Continuous (fun g : G2 => g.val i j) :=
  Continuous.matrix_elem Units.continuous_val i j

lemma Gs_closed : IsClosed (Gs : Set G2) := by
  have : (Gs : Set G2) = {g : G2 | g.val 0 1 = 0} ∩ ({g : G2 | g.val 1 0 = 0} ∩ {g : G2 | g.val 1 1 = 1}) := by
    ext g; simp [Gs]
  rw [this]
  exact (isClosed_eq (cont 0 1) continuous_const).inter
    ((isClosed_eq (cont 1 0) continuous_const).inter (isClosed_eq (cont 1 1) continuous_const))

lemma Hs_closed : IsClosed (Hs : Set G2) := by
  have : (Hs : Set G2) = {g : G2 | g.val 0 1 = 0} ∩ ({g : G2 | g.val 1 0 = 0} ∩ {g : G2 | g.val 0 0 = 1}) := by
    ext g; simp [Hs]
  rw [this]
  exact (isClosed_eq (cont 0 1) continuous_const).inter
    ((isClosed_eq (cont 1 0) continuous_const).inter (isClosed_eq (cont 0 0) continuous_const))

lemma unit_one_sub (k : ℕ) : IsUnit (1 - (2 : ℤ_[2]) ^ (k + 1)) := by
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  intro h
  have h2 : IsUnit (2 : ℤ_[2]) := (isUnit_pow_iff (Nat.succ_ne_zero k)).1 h
  have := PadicInt.p_nonunit (p := 2)
  exact this (by simpa using h2)

noncomputable def gk (k : ℕ) : G2 :=
  let u : ℤ_[2]ˣ := (unit_one_sub k).unit
  ⟨!![(u : ℤ_[2]), 0; 0, 1], !![((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]), 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

noncomputable def hk (k : ℕ) : G2 :=
  let u : ℤ_[2]ˣ := (unit_one_sub k).unit
  ⟨!![1, 0; 0, (u : ℤ_[2])], !![1, 0; 0, ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma pow_inj {k m : ℕ} (h : (2 : ℤ_[2]) ^ (k + 1) = (2 : ℤ_[2]) ^ (m + 1)) : k = m := by
  have h1 : ((2 ^ (k + 1) : ℕ) : ℤ_[2]) = ((2 ^ (m + 1) : ℕ) : ℤ_[2]) := by
    push_cast; exact_mod_cast h
  have h2 := Nat.cast_injective h1
  have := Nat.pow_right_injective (le_refl 2) h2
  omega

lemma Gs_inf : (Gs : Set G2).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := gk)
  · intro k m h
    have := congrArg (fun g : G2 => g.val 0 0) h
    simp [gk] at this
    exact pow_inj this
  · intro k
    simp [Gs, gk]

lemma Hs_inf : (Hs : Set G2).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := hk)
  · intro k m h
    have := congrArg (fun g : G2 => g.val 1 1) h
    simp [hk] at this
    exact pow_inj this
  · intro k
    simp [Hs, hk]

lemma zm (x : ZMod 2) (hx : IsUnit x) : x = 1 := by
  revert x; decide

lemma map_one_of (g : G2) (a : g.val 0 1 = 0) (b : g.val 1 0 = 0) :
    Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := 2)) g = 1 := by
  have e1 : ∀ i j, (g.val * (g⁻¹).val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j :=
    fun i j => by rw [Units.mul_inv]
  generalize (g⁻¹ : G2).val = gi at e1
  have f0 := e1 0 0
  have f1 := e1 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, a, b] at f0 f1
  have u0 : IsUnit (g.val 0 0) := IsUnit.of_mul_eq_one _ f0
  have u1 : IsUnit (g.val 1 1) := IsUnit.of_mul_eq_one _ f1
  have z0 := zm _ (u0.map (PadicInt.toZMod (p := 2)))
  have z1 := zm _ (u1.map (PadicInt.toZMod (p := 2)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.map, Matrix.map_apply, a, b, z0, z1]

lemma map_eq : Gs.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := 2))) =
    Hs.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := 2))) := by
  have h1 : Gs.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := 2))) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, ⟨a, b, _⟩, rfl⟩
    exact map_one_of g a b
  have h2 : Hs.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := 2))) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, ⟨a, b, _⟩, rfl⟩
    exact map_one_of g a b
  rw [h1, h2]

lemma inter_bot : Gs.subgroupOf Hs = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ : (x : G2) ∈ Gs ∧ (x : G2) ∈ Hs := ⟨hx, x.2⟩
  have : (x : G2) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, a2, a3, b3]
  simpa using this

end OMA.S_mo_255399.Vol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255399.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := (h 2 2 OMA.S_mo_255399.Vol.Gs OMA.S_mo_255399.Vol.Hs OMA.S_mo_255399.Vol.Gs_closed
    OMA.S_mo_255399.Vol.Hs_closed OMA.S_mo_255399.Vol.Gs_inf OMA.S_mo_255399.Vol.Hs_inf
    OMA.S_mo_255399.Vol.map_eq).1
  apply this
  haveI : Infinite OMA.S_mo_255399.Vol.Hs := Set.infinite_coe_iff.mpr OMA.S_mo_255399.Vol.Hs_inf
  rw [Subgroup.relIndex, OMA.S_mo_255399.Vol.inter_bot, Subgroup.index_bot]
  exact Nat.card_eq_zero_of_infinite
