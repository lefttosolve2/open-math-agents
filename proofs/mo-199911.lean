import OMAStatements.S_mo_199911
import Mathlib

namespace OMA.S_mo_199911

lemma zpow_snd (k : ℤ) : ∀ x : ℂ × ℂ, ((shear ^ k) x).2 = x.2 := by
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ n ih => intro x; rw [zpow_add_one, LinearEquiv.mul_apply, ih]; rfl
  | pred n ih => intro x; rw [zpow_sub_one, LinearEquiv.mul_apply, ih]; rfl

lemma e_mem (U : Submodule ℂ (ℂ × ℂ)) (hU : U ≠ ⊥) (hs : stableUnderShear U) :
    ((1 : ℂ), (0 : ℂ)) ∈ U := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff U).1 hU
  have h1 : ((x.2, 0) : ℂ × ℂ) ∈ U := by
    have h := U.sub_mem (hs x hx) hx
    have e : shear x - x = (x.2, 0) := by
      ext <;> simp [shear]
    rwa [e] at h
  by_cases h2 : x.2 = 0
  · have hx1 : x.1 ≠ 0 := by
      intro h
      apply hx0
      ext <;> simp [h, h2]
    have h := U.smul_mem (x.1)⁻¹ hx
    have e : (x.1)⁻¹ • x = ((1 : ℂ), (0 : ℂ)) := by
      ext <;> simp [hx1, h2]
    rwa [e] at h
  · have h := U.smul_mem (x.2)⁻¹ h1
    have e : (x.2)⁻¹ • ((x.2, 0) : ℂ × ℂ) = ((1 : ℂ), (0 : ℂ)) := by
      ext <;> simp [h2]
    rwa [e] at h

end OMA.S_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  refine ⟨⟨LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h1 : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by simp
    rw [h] at h1
    simp at h1
  · intro h
    have h1 : ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by
      rw [h]; exact Submodule.mem_top
    simp at h1
  · intro g x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.2
    rw [LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢
    rw [← hk, OMA.S_mo_199911.zpow_snd]
    exact hx
  · intro U V hU hV hsU hsV hd
    have h1 := OMA.S_mo_199911.e_mem U hU hsU
    have h2 := OMA.S_mo_199911.e_mem V hV hsV
    have h3 := Submodule.disjoint_def.1 hd _ h1 h2
    simp at h3
