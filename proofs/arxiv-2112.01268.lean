import OMAStatements.S_arxiv_2112_01268
import Mathlib

namespace OMA.Aux_arxiv_2112_01268

variable {H V : Type} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]

/-- The averaging operator of a representation of a finite group. -/
noncomputable def avg (ρ : Representation ℂ H V) (x : V) : V :=
  ((Fintype.card H : ℂ)⁻¹) • ∑ g : H, ρ g x

lemma card_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma avg_mem_invariants (ρ : Representation ℂ H V) (x : V) : avg ρ x ∈ ρ.invariants := by
  rw [Representation.mem_invariants]
  intro h
  unfold avg
  rw [map_smul, map_sum]
  congr 1
  have key : ∀ g : H, ρ h (ρ g x) = ρ (h * g) x := fun g => by rw [map_mul]; rfl
  simp_rw [key]
  exact Fintype.sum_bijective (fun g => h * g) (Group.mulLeft_bijective h) _ _ (fun _ => rfl)

lemma avg_mem_of_stable (ρ : Representation ℂ H V) (W' : Submodule ℂ V)
    (hW' : ∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') (x : V) (hx : x ∈ W') : avg ρ x ∈ W' :=
  W'.smul_mem _ (W'.sum_mem fun g _ => hW' g x hx)

lemma form_avg (ρ : Representation ℂ H V) (ω : LinearMap.BilinForm ℂ V)
    (hinv : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (u x : V) (hu : u ∈ ρ.invariants) :
    ω u (avg ρ x) = ω u x := by
  unfold avg
  rw [map_smul, map_sum]
  have key : ∀ g : H, ω u (ρ g x) = ω u x := fun g => by
    have h1 := hinv g u x
    rw [(Representation.mem_invariants ρ u).mp hu g] at h1
    exact h1
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ card_ne, one_mul]

end OMA.Aux_arxiv_2112_01268

open OMA.Aux_arxiv_2112_01268
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  intro H V _ _ _ _ _ ρ ω halt hnd hinv
  intro U W
  have hK : ∀ u ∈ U, ∀ x, ω u (avg ρ x) = ω u x := fun u hu x => form_avg ρ ω hinv u x hu
  have hPU : ∀ x, avg ρ x ∈ U := avg_mem_invariants ρ
  have hsub : ∀ x, x - avg ρ x ∈ W := by
    intro x u hu
    show ω u (x - avg ρ x) = 0
    rw [map_sub, hK u hu, sub_self]
  have hsymm : ∀ x y, ω x y = 0 → ω y x = 0 := fun x y h => halt.isRefl x y h
  have hUW : ∀ x, x ∈ U → x ∈ W → x = 0 := by
    intro x hxU hxW
    apply hnd.1 x
    intro y
    rw [← hK x hxU y]
    exact hsymm _ _ (hxW _ (hPU y))
  have h1 : (ω.restrict U).Nondegenerate := by
    have hl : ∀ u : U, (∀ u' : U, ω u u' = 0) → u = 0 := by
      intro u hu
      apply Subtype.ext
      apply hnd.1
      intro y
      rw [← hK u u.2 y]
      exact hu ⟨_, hPU y⟩
    exact ⟨fun u hu => hl u hu, fun u hu => hl u fun u' => hsymm _ _ (hu u')⟩
  have h2 : (ω.restrict W).Nondegenerate := by
    have hl : ∀ w : W, (∀ w' : W, ω w w' = 0) → w = 0 := by
      intro w hw
      apply Subtype.ext
      apply hnd.1
      intro y
      have e : y = avg ρ y + (y - avg ρ y) := by abel
      rw [e, map_add, hw ⟨_, hsub y⟩, add_zero]
      exact hsymm _ _ (w.2 _ (hPU y))
    exact ⟨fun w hw => hl w hw, fun w hw => hl w fun w' => hsymm _ _ (hw w')⟩
  have h3 : IsCompl U W := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      exact hUW
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have e : x = avg ρ x + (x - avg ρ x) := by abel
      rw [e]
      exact Submodule.add_mem_sup (hPU x) (hsub x)
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro g x hx u hu
    show ω u (ρ g x) = 0
    have h4 := hinv g u x
    rw [(Representation.mem_invariants ρ u).mp hu g] at h4
    rw [h4]
    exact hx u hu
  · intro W' hc hst
    have hle : W' ≤ W := by
      intro w hw u hu
      show ω u w = 0
      have h0 : avg ρ w = 0 :=
        (Submodule.disjoint_def.mp hc.disjoint) _ (hPU w) (avg_mem_of_stable ρ W' hst w hw)
      rw [← hK u hu w, h0, map_zero]
    apply le_antisymm hle
    intro x hx
    have hx' : x ∈ U ⊔ W' := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx'
    have hu0 : u = 0 := by
      apply hUW u hu
      have e : u = (u + w) - w := by abel
      rw [e]
      exact W.sub_mem hx (hle hw)
    rw [hu0, zero_add]
    exact hw
