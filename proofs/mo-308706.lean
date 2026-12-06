import OMAStatements.S_mo_308706
import Mathlib

namespace OMA308706

open Equiv

abbrev x0 : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
abbrev g0 : Perm (Fin 4) := Equiv.swap 0 1
abbrev h0 : Perm (Fin 4) := Equiv.swap 1 2

def Dset : Finset (Perm (Fin 4)) :=
  {1, x0, h0, x0 * h0, h0 * x0, x0 * h0 * x0, h0 * x0 * h0, x0 * h0 * x0 * h0}

theorem Dmul : ∀ a ∈ Dset, ∀ b ∈ Dset, a * b ∈ Dset := by decide +kernel
theorem Dinv : ∀ a ∈ Dset, a⁻¹ ∈ Dset := by decide +kernel
theorem Dpow : ∀ a ∈ Dset, a ^ 8 = 1 := by decide +kernel
theorem Done : (1 : Perm (Fin 4)) ∈ Dset := by decide +kernel
theorem Dx : x0 ∈ Dset := by decide +kernel
theorem Dh : h0 ∈ Dset := by decide +kernel

def D : Subgroup (Perm (Fin 4)) where
  carrier := {a | a ∈ Dset}
  mul_mem' := fun ha hb => Dmul _ ha _ hb
  one_mem' := Done
  inv_mem' := fun ha => Dinv _ ha

theorem nil_h : Group.IsNilpotent (Subgroup.closure ({x0, h0} : Set (Perm (Fin 4)))) := by
  have hle : Subgroup.closure ({x0, h0} : Set (Perm (Fin 4))) ≤ D := by
    rw [Subgroup.closure_le]
    intro a ha
    rcases ha with rfl | ha
    · exact Dx
    · rw [Set.mem_singleton_iff] at ha; subst ha; exact Dh
  have hp : IsPGroup 2 (Subgroup.closure ({x0, h0} : Set (Perm (Fin 4)))) := by
    intro g
    refine ⟨3, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    exact Dpow _ (hle g.2)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact hp.isNilpotent

theorem comm_g : ∀ a ∈ ({x0, g0} : Set (Perm (Fin 4))), ∀ b ∈ ({x0, g0} : Set (Perm (Fin 4))),
    a * b = b * a := by
  intro a ha b hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · rw [Set.mem_singleton_iff] at hb; subst hb; decide +kernel
  · rw [Set.mem_singleton_iff] at ha; subst ha; decide +kernel
  · rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rfl

theorem nil_g : Group.IsNilpotent (Subgroup.closure ({x0, g0} : Set (Perm (Fin 4)))) := by
  letI := Subgroup.closureCommGroupOfComm comm_g
  exact CommGroup.isNilpotent

theorem cent : ∀ z : Perm (Fin 4), z * x0 = x0 * z → z * (g0 * h0) = (g0 * h0) * z → z = 1 := by
  decide +kernel

theorem not_nil : ¬ Group.IsNilpotent (Subgroup.closure ({x0, g0 * h0} : Set (Perm (Fin 4)))) := by
  intro hN
  set K := Subgroup.closure ({x0, g0 * h0} : Set (Perm (Fin 4)))
  have hx : x0 ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hc : g0 * h0 ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  haveI : Nontrivial K := ⟨⟨⟨x0, hx⟩, 1, fun h => by
    have := congrArg Subtype.val h
    simp only [Subgroup.coe_one] at this
    revert this; decide +kernel⟩⟩
  apply Group.IsNilpotent.center_ne_bot (G := K)
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_center_iff] at hz
  have h1 := congrArg Subtype.val (hz ⟨x0, hx⟩)
  have h2 := congrArg Subtype.val (hz ⟨g0 * h0, hc⟩)
  simp only [Subgroup.coe_mul] at h1 h2
  rw [Subgroup.mem_bot]
  exact Subtype.ext (cent z.1 h1.symm h2.symm)

end OMA308706

open OMA.S_mo_308706 OMA308706 in
theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  have hg : g0 ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact nil_g
  have hh : h0 ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact nil_h
  have := H.mul_mem hg hh
  rw [← SetLike.mem_coe, hH] at this
  exact not_nil this
