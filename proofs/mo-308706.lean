import OMAStatements.S_mo_308706
import Mathlib

open Equiv

lemma OMA.nil_of (x z g : Perm (Fin 4)) (hz : ∀ h : Perm (Fin 4), h * z = z * h → h ^ 4 = 1)
    (hx : x * z = z * x) (hg : g * z = z * g) :
    Group.IsNilpotent (Subgroup.closure ({x, g} : Set (Perm (Fin 4)))) := by
  have hle : Subgroup.closure ({x, g} : Set (Perm (Fin 4))) ≤ Subgroup.centralizer {z} := by
    rw [Subgroup.closure_le]
    intro y hy
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    rcases hy with rfl | rfl
    · exact hx.symm
    · exact hg.symm
  have hp : IsPGroup 2 (Subgroup.closure ({x, g} : Set (Perm (Fin 4)))) := by
    intro y
    refine ⟨2, ?_⟩
    have hy := hle y.2
    rw [Subgroup.mem_centralizer_iff] at hy
    have h4 := hz y.1 (hy z (Set.mem_singleton z)).symm
    exact Subtype.ext (by simpa using h4)
  exact hp.isNilpotent

lemma OMA.not_nil (x c : Perm (Fin 4)) (hx1 : x ≠ 1)
    (key : ∀ g : Perm (Fin 4), x * g = g * x → c * g = g * c → g = 1) :
    ¬ Group.IsNilpotent (Subgroup.closure ({x, c} : Set (Perm (Fin 4)))) := by
  intro hn
  have hxK : x ∈ Subgroup.closure ({x, c} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (by simp)
  have hcK : c ∈ Subgroup.closure ({x, c} : Set (Perm (Fin 4))) :=
    Subgroup.subset_closure (by simp)
  have hnt : Nontrivial (Subgroup.closure ({x, c} : Set (Perm (Fin 4)))) :=
    ⟨⟨⟨x, hxK⟩, 1, fun e => hx1 (congrArg Subtype.val e)⟩⟩
  apply Group.IsNilpotent.center_ne_bot (G := Subgroup.closure ({x, c} : Set (Perm (Fin 4))))
  rw [eq_bot_iff]
  intro w hw
  rw [Subgroup.mem_center_iff] at hw
  have e1 := congrArg Subtype.val (hw ⟨x, hxK⟩)
  have e2 := congrArg Subtype.val (hw ⟨c, hcK⟩)
  rw [Subgroup.mem_bot]
  exact Subtype.ext (key w.1 e1 e2)

lemma OMA.d1 : ∀ h : Perm (Fin 4),
    h * (swap 0 1 * swap 2 3) = (swap 0 1 * swap 2 3) * h → h ^ 4 = 1 := by decide +kernel

lemma OMA.d2 : ∀ h : Perm (Fin 4),
    h * (swap 0 3 * swap 1 2) = (swap 0 3 * swap 1 2) * h → h ^ 4 = 1 := by decide +kernel

lemma OMA.d3 : ∀ g : Perm (Fin 4),
    (swap 0 1 * swap 2 3) * g = g * (swap 0 1 * swap 2 3) →
      (swap 0 1 * swap 1 2) * g = g * (swap 0 1 * swap 1 2) → g = 1 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_308706.main := by
  rintro ⟨H, hH⟩
  have h1 : swap (0 : Fin 4) 1 ∈ (H : Set (Perm (Fin 4))) := by
    rw [hH]
    exact OMA.nil_of _ (swap 0 1 * swap 2 3) _ OMA.d1 rfl (by decide +kernel)
  have h2 : swap (1 : Fin 4) 2 ∈ (H : Set (Perm (Fin 4))) := by
    rw [hH]
    exact OMA.nil_of _ (swap 0 3 * swap 1 2) _ OMA.d2 (by decide +kernel) (by decide +kernel)
  have h3 : swap (0 : Fin 4) 1 * swap 1 2 ∈ (H : Set (Perm (Fin 4))) := H.mul_mem h1 h2
  rw [hH] at h3
  exact OMA.not_nil _ _ (by decide +kernel) OMA.d3 h3
