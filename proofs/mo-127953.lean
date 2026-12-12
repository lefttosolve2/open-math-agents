import OMAStatements.S_mo_127953
import Mathlib

-- Problem: mo-127953
-- Upstream: https://mathoverflow.net/questions/127953
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_127953

open OMA.S_mo_127953

variable {A : Type*} [Group A]

def cocOfElement (g x : A) : Coc g :=
  ⟨fun n => x ^ n * (g ^ n)⁻¹, by
    intro m n
    dsimp only
    rw [zpow_add x, zpow_add g, mul_inv_rev]
    group⟩

theorem twist_cocOfElement (g x : A) (n : ℤ) :
    (cocOfElement g x).val n * g ^ n = x ^ n :=
  inv_mul_cancel_right _ _

def twistHom {g : A} (a : Coc g) : Multiplicative ℤ →* A :=
  MonoidHom.mk' (fun n => a.val n.toAdd * g ^ n.toAdd) (by
    intro m n
    change a.val (m.toAdd + n.toAdd) * g ^ (m.toAdd + n.toAdd) = _
    rw [a.property, zpow_add]
    group)

theorem twist_eq_zpow {g : A} (a : Coc g) (n : ℤ) :
    a.val n * g ^ n = (a.val 1 * g) ^ n := by
  have h := MonoidHom.apply_mint A (twistHom a) (Multiplicative.ofAdd n)
  change a.val n * g ^ n = (a.val 1 * g ^ (1 : ℤ)) ^ n at h
  simpa only [zpow_one] using h

variable {H : Type*} [Group H] {K : Subgroup H} {g : K}

theorem extend_twist (a : Coc g) (n : ℤ) :
    (extendCoc K g a).val n * (g : H) ^ n = ((a.val n * g ^ n : K) : H) := by
  change (a.val n : H) * (g : H) ^ n = _
  rw [Subgroup.coe_mul, Subgroup.coe_zpow]

theorem cocOfElement_mem (x : Integral K g) :
    comparison K g (Quotient.mk _ (cocOfElement g x.val)) = neutral (g : H) := by
  obtain ⟨t, ht⟩ := x.property
  have ht' : SemiconjBy t (x.val : H) (g : H) := ht
  apply Quotient.sound
  refine ⟨t, fun n => ?_⟩
  change t * ((extendCoc K g (cocOfElement g x.val)).val n * (g : H) ^ n) =
    (1 * (g : H) ^ n) * t
  rw [extend_twist, twist_cocOfElement, Subgroup.coe_zpow, one_mul]
  exact ht'.zpow_right n

def classMap : Classes K g → KernelSet K g :=
  Quotient.lift (fun x => ⟨Quotient.mk _ (cocOfElement g x.val), cocOfElement_mem x⟩)
    (by
      rintro x y ⟨k, hk⟩
      have hk' : SemiconjBy k x.val y.val := hk 0
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨k, fun n => ?_⟩
      change k * ((cocOfElement g x.val).val n * g ^ n) =
        ((cocOfElement g y.val).val n * g ^ n) * k
      rw [twist_cocOfElement, twist_cocOfElement]
      exact hk'.zpow_right n)

theorem classMap_injective : Function.Injective (classMap (K := K) (g := g)) := by
  intro q r h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨y, rfl⟩ := Quotient.exists_rep r
  have heq : Quotient.mk (cohom g) (cocOfElement g x.val) =
      Quotient.mk _ (cocOfElement g y.val) := congrArg Subtype.val h
  obtain ⟨k, hk⟩ := Quotient.exact heq
  apply Quotient.sound
  refine ⟨k, fun _ => ?_⟩
  have h1 := hk (1 : ℤ)
  change k * ((cocOfElement g x.val).val 1 * g ^ (1 : ℤ)) =
    ((cocOfElement g y.val).val 1 * g ^ (1 : ℤ)) * k at h1
  rw [twist_cocOfElement, twist_cocOfElement] at h1
  simpa only [zpow_one] using h1

theorem classMap_surjective : Function.Surjective (classMap (K := K) (g := g)) := by
  rintro ⟨q, hq⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep q
  have heq : Quotient.mk (cohom (g : H)) (extendCoc K g a) = neutral (g : H) := hq
  obtain ⟨t, ht⟩ := Quotient.exact heq
  have h1 := ht (1 : ℤ)
  change t * ((extendCoc K g a).val 1 * (g : H) ^ (1 : ℤ)) =
      (1 * (g : H) ^ (1 : ℤ)) * t at h1
  rw [extend_twist, one_mul, zpow_one, zpow_one] at h1
  let x : Integral K g := ⟨a.val 1 * g, ⟨t, h1⟩⟩
  refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
  change Quotient.mk (cohom g) (cocOfElement g x.val) = Quotient.mk _ a
  apply Quotient.sound
  refine ⟨1, fun n => ?_⟩
  change 1 * ((cocOfElement g x.val).val n * g ^ n) = (a.val n * g ^ n) * 1
  rw [one_mul, mul_one, twist_cocOfElement, twist_eq_zpow]

theorem transporter {x y k l : A} (hk : k * x = y * k) (hl : l * x = y * l) :
    ∃! c : A, c * x = x * c ∧ k * c = l := by
  have hk' : SemiconjBy k x y := hk
  have hki : k⁻¹ * y = x * k⁻¹ := hk'.inv_symm_left
  refine ⟨k⁻¹ * l, ⟨?_, by simp⟩, ?_⟩
  · rw [mul_assoc, hl, ← mul_assoc, hki, mul_assoc]
  · intro c hc
    exact (inv_mul_eq_iff_eq_mul.mpr hc.2.symm).symm

end OMA.Aux_mo_127953

theorem OMA.solution : type_of% @OMA.S_mo_127953.main := by
  intro H _ K g
  open OMA.S_mo_127953 OMA.Aux_mo_127953 in
  refine ⟨⟨Equiv.ofBijective classMap ⟨classMap_injective, classMap_surjective⟩, ?_⟩, ?_⟩
  · intro x
    exact ⟨cocOfElement g x.val, fun _ => rfl, rfl⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Quotient.exact h
      exact ⟨⟨k, hk 0⟩, fun _ _ => transporter⟩
    · rintro ⟨⟨k, hk⟩, _⟩
      exact Quotient.sound ⟨k, fun _ => hk⟩
