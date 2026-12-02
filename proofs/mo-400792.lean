import OMAStatements.S_mo_400792
import Mathlib

universe u

namespace W296B

open Equiv

def Sw (α : Type*) [DecidableEq α] : Set (Perm α) := {σ | ∃ a b, a ≠ b ∧ σ = swap a b}

def sw {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) : Subgroup.closure (Sw α) :=
  ⟨swap a b, Subgroup.subset_closure ⟨a, b, hab, rfl⟩⟩

theorem nc_top {α : Type*} [DecidableEq α] (x y : α) (hxy : x ≠ y) :
    Subgroup.normalClosure ({sw x y hxy} : Set (Subgroup.closure (Sw α))) = ⊤ := by
  set H := Subgroup.normalClosure ({sw x y hxy} : Set (Subgroup.closure (Sw α))) with hH
  have conj : ∀ g h : Subgroup.closure (Sw α), h ∈ H → g * h * g⁻¹ ∈ H :=
    fun g h hh => (Subgroup.normalClosure_normal).conj_mem h hh g
  have ht : sw x y hxy ∈ H := Subgroup.subset_normalClosure rfl
  have step1 : ∀ c (hc : x ≠ c), sw x c hc ∈ H := by
    intro c hc
    by_cases hcy : c = y
    · subst hcy; exact ht
    · have hyc : y ≠ c := fun h => hcy h.symm
      have := conj (sw y c hyc) (sw x y hxy) ht
      convert this using 1
      apply Subtype.ext
      change swap x c = swap y c * swap x y * (swap y c)⁻¹
      rw [← swap_apply_apply, swap_apply_left, swap_apply_of_ne_of_ne hxy hc]
  have step2 : ∀ a b (hab : a ≠ b), sw a b hab ∈ H := by
    intro a b hab
    by_cases hax : a = x
    · subst hax; exact step1 b hab
    by_cases hbx : b = x
    · subst hbx
      convert step1 a (Ne.symm hab) using 1
      apply Subtype.ext
      exact swap_comm a b
    · have hxa : x ≠ a := Ne.symm hax
      have := conj (sw x a hxa) (sw x b (Ne.symm hbx)) (step1 b (Ne.symm hbx))
      convert this using 1
      apply Subtype.ext
      change swap a b = swap x a * swap x b * (swap x a)⁻¹
      rw [← swap_apply_apply, swap_apply_left, swap_apply_of_ne_of_ne hbx (Ne.symm hab)]
  rw [eq_top_iff, ← Subgroup.closure_closure_coe_preimage, Subgroup.closure_le]
  rintro z ⟨a, b, hab, he⟩
  have : z = sw a b hab := Subtype.ext he
  rw [this]
  exact step2 a b hab

theorem perm_two (σ : Perm (ULift.{u} Bool)) :
    σ = 1 ∨ σ = swap (ULift.up false) (ULift.up true) := by
  revert σ
  decide

theorem part2 : ∀ κ : Cardinal.{u}, ∃ (N : Type u) (_ : Group N)
    (f : Perm (ULift.{u} Bool) →* N), Function.Injective f ∧
      Subgroup.normalClosure (Set.range f) = ⊤ ∧ κ ≤ Cardinal.mk N := by
  classical
  intro κ
  let X := κ.out ⊕ ULift.{u} Bool
  let x : X := Sum.inr (ULift.up false)
  let y : X := Sum.inr (ULift.up true)
  have hxy : x ≠ y := by
    intro h; injection h with h; injection h with h; cases h
  let g : Perm (ULift.{u} Bool) →* Perm X :=
    (Perm.sumCongrHom κ.out (ULift.{u} Bool)).comp (MonoidHom.inr _ _)
  have hg : ∀ σ, g σ ∈ Subgroup.closure (Sw X) := by
    intro σ
    rcases perm_two σ with rfl | rfl
    · rw [map_one]; exact Subgroup.one_mem _
    · apply Subgroup.subset_closure
      refine ⟨x, y, hxy, ?_⟩
      exact Perm.sumCongr_refl_swap _ _
  let f := g.codRestrict _ hg
  refine ⟨Subgroup.closure (Sw X), inferInstance, f, ?_, ?_, ?_⟩
  · intro a b hab
    have : g a = g b := congrArg Subtype.val hab
    have h2 := Perm.sumCongrHom_injective this
    exact (Prod.mk.inj h2).2
  · apply eq_top_iff.2
    rw [← nc_top x y hxy]
    apply Subgroup.normalClosure_mono
    rintro _ rfl
    refine ⟨swap (ULift.up false) (ULift.up true), ?_⟩
    apply Subtype.ext
    exact Perm.sumCongr_refl_swap _ _
  · have hinj : Function.Injective
        (fun k : κ.out => sw (Sum.inl k : X) x Sum.inl_ne_inr) := by
      intro k l hkl
      have := congrArg (fun s : Subgroup.closure (Sw X) => (s : Perm X) x) hkl
      simp only [sw, swap_apply_right] at this
      exact Sum.inl_injective this
    calc κ = Cardinal.mk κ.out := (Cardinal.mk_out κ).symm
      _ ≤ _ := Cardinal.mk_le_of_injective hinj

end W296B

open Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_400792.main := by
  classical
  refine ⟨⟨PUnit, inferInstance, 1, ?_⟩, ⟨Perm (ULift Bool), inferInstance, ?_⟩⟩
  · intro N _ f _ hN
    have hall : ∀ n : N, n = 1 := by
      intro n
      have hn : n ∈ (⊤ : Subgroup N) := Subgroup.mem_top n
      rw [← hN] at hn
      have hle : Subgroup.normalClosure (Set.range f) ≤ ⊥ := by
        apply Subgroup.normalClosure_le_normal
        rintro _ ⟨p, rfl⟩
        rw [show p = 1 from Subsingleton.elim _ _, map_one]
        exact Subgroup.one_mem _
      exact Subgroup.mem_bot.1 (hle hn)
    have : Subsingleton N := ⟨fun a b => by rw [hall a, hall b]⟩
    exact Cardinal.le_one_iff_subsingleton.2 this
  · exact W296B.part2
