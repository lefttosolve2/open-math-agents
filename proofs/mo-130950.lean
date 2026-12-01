import OMAStatements.S_mo_130950
import Mathlib

namespace OMA.S_mo_130950
open CategoryTheory
universe u

theorem core {X : Type u} [Fintype X] [DecidableEq X] (hc : Fintype.card X = 5)
    {G : Type u} [Group G] [MulAction G X] (ρ : Equiv.Perm X →* MulAut G)
    (hρ : ∀ (γ : Equiv.Perm X) (g : G) (x : X), γ • (g • x) = (ρ γ g) • (γ • x))
    (ex : ∀ x y : X, ∃ g : G, g • x = y)
    (un : ∀ (x : X) (g h : G), g • x = h • x → g = h) : False := by
  have hne : ∀ s : Finset X, s.card < 5 → ∃ d, d ∉ s := by
    intro s hs
    by_contra hh
    push_neg at hh
    have : s = Finset.univ := Finset.eq_univ_of_forall hh
    rw [this, Finset.card_univ, hc] at hs
    omega
  obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, ha⟩ := hne {x0} (by simp)
  have ha' : a ≠ x0 := by simpa using ha
  obtain ⟨ga, hga⟩ := ex x0 a
  have key : ∀ z, ga • z = x0 ∨ ga • z = a ∨ ga • z = z := by
    intro z
    by_contra hh
    push_neg at hh
    obtain ⟨h1, h2, h3⟩ := hh
    obtain ⟨d, hd⟩ := hne {x0, a, z, ga • z}
      (lt_of_le_of_lt Finset.card_le_four (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    obtain ⟨d0, da, dz, dw⟩ := hd
    have f0 : (Equiv.swap (ga • z) d) • x0 = x0 :=
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm d0)
    have fa : (Equiv.swap (ga • z) d) • a = a :=
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) (Ne.symm da)
    have fz : (Equiv.swap (ga • z) d) • z = z :=
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h3) (Ne.symm dz)
    have hρa : ρ (Equiv.swap (ga • z) d) ga = ga := by
      apply un x0
      have := hρ (Equiv.swap (ga • z) d) ga x0
      rw [f0, hga, fa] at this
      rw [hga]; exact this.symm
    have := hρ (Equiv.swap (ga • z) d) ga z
    rw [hρa, fz] at this
    have e2 : (Equiv.swap (ga • z) d) • (ga • z) = d := Equiv.swap_apply_left _ _
    rw [e2] at this
    exact dw this
  have nfix : ∀ z, z ≠ x0 → ga • z ≠ z := by
    intro z hz hf
    obtain ⟨h, hh⟩ := ex x0 z
    have h1 : (ga * h) • x0 = h • x0 := by rw [mul_smul, hh, hf]
    have h2 := un x0 _ _ h1
    have : ga = 1 := mul_right_cancel (b := h) (by rw [h2, one_mul])
    apply ha'
    rw [← hga, this, one_smul]
  have nA : ∀ z, z ≠ x0 → ga • z ≠ a := by
    intro z hz hf
    apply hz
    apply MulAction.injective ga
    show ga • z = ga • x0
    rw [hf, hga]
  have k0 : ∀ z, z ≠ x0 → ga • z = x0 := by
    intro z hz
    rcases key z with h | h | h
    · exact h
    · exact absurd h (nA z hz)
    · exact absurd h (nfix z hz)
  obtain ⟨b, hb⟩ := hne {x0, a} (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have e1 := k0 a ha'
  have e2 := k0 b hb.1
  apply hb.2
  apply MulAction.injective ga
  show ga • b = ga • a
  rw [e1, e2]

instance pgGroupoid (X : Type u) : Groupoid.{u} X where
  Hom _ _ := PUnit.{u+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit

end OMA.S_mo_130950
open OMA.S_mo_130950 CategoryTheory
universe u
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130950.main) := by
  intro h
  let X : Type _ := ULift.{_,0} (Fin 5)
  obtain ⟨G, hG, a, ρ, e, h1, -⟩ := h (Equiv.Perm X) X ⟨⟨0⟩⟩ (fun x y => ⟨PUnit.unit⟩)
    (fun γ x y f => PUnit.unit) (fun _ _ _ => HEq.rfl) (fun _ _ _ _ _ => HEq.rfl)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  letI := hG
  letI := a
  have hX : Fintype.card X = 5 := by simp [X]
  refine @core X _ _ hX G _ _ ρ h1 ?_ ?_ 
  · intro x y
    exact ⟨((e x y) PUnit.unit).1, ((e x y) PUnit.unit).2⟩
  · intro x g h hgh
    have a1 := (e x (g • x)).symm ⟨g, rfl⟩
    have a2 := (e x (g • x)).symm ⟨h, hgh.symm⟩
    have : (e x (g • x)).symm ⟨g, rfl⟩ = (e x (g • x)).symm ⟨h, hgh.symm⟩ := PUnit.ext _ _
    have := (e x (g • x)).symm.injective this
    simpa using this
