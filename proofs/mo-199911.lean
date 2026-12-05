import OMAStatements.S_mo_199911
import Mathlib

open OMA.S_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  let U : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
  have hUmem (x : ℂ × ℂ) : x ∈ U ↔ x.2 = 0 := by simp [U]
  have hsU : stableUnderShear U := by
    intro x hx
    rw [hUmem] at hx ⊢
    simp [shear, hx]
  have hUbot : U ≠ ⊥ := by
    intro h
    have hz : ((1 : ℂ), 0) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := by
      rw [← h, hUmem]
    simpa using hz
  have hUtop : U ≠ ⊤ := by
    intro h
    have hz : ((0 : ℂ), 1) ∈ U := by simpa [h]
    rw [hUmem] at hz
    norm_num at hz
  let K : Subgroup ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) :=
    { carrier := {f | ∀ x, (f x).2 = x.2}
      one_mem' := by intro x; rfl
      mul_mem' := by
        intro f g hf hg x
        rw [LinearEquiv.mul_apply]
        exact (hf (g x)).trans (hg x)
      inv_mem' := by
        intro f hf x
        have hh := hf (f.symm x)
        exact (by simpa using hh.symm) }
  have hshearK : shear ∈ K := by
    intro x
    simp [shear]
  have hpowK : Subgroup.zpowers shear ≤ K := (Subgroup.zpowers_le).2 hshearK
  constructor
  · refine ⟨U, hUbot, hUtop, ?_⟩
    intro g x hx
    have hgK : (g : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ∈ K := hpowK g.property
    rw [hUmem] at hx ⊢
    rw [hgK]
    exact hx
  · intro A B hA hB hAs hBs hd
    have key : ∀ W : Submodule ℂ (ℂ × ℂ), W ≠ ⊥ → stableUnderShear W →
        ((1 : ℂ), 0) ∈ W := by
      intro W hn hs
      by_contra he
      have hall : ∀ x : ℂ × ℂ, x ∈ W → x.2 = 0 := by
        intro x hx
        by_contra hb
        have hb0 : x.2 ≠ 0 := hb
        have hz := W.smul_mem (x.2)⁻¹ (W.sub_mem (hs x hx) hx)
        have hone : ((1 : ℂ), 0) ∈ W := by
          convert hz using 1
          ext <;> simp [shear, hb0]
        exact he hone
      have hzero : W = ⊥ := by
        apply le_antisymm
        · intro x hx
          by_cases hxa : x.1 = 0
          · have hx2 := hall x hx
            simp [Submodule.mem_bot, Prod.ext_iff, hxa, hx2]
          · have hone := W.smul_mem (x.1)⁻¹ hx
            have : ((1 : ℂ), 0) ∈ W := by
              convert hone using 1
              ext <;> simp [hxa, hall x hx]
            exact False.elim (he this)
        · exact bot_le
      exact hn hzero
    have hA1 := key A hA hAs
    have hB1 := key B hB hBs
    have hc : ((1 : ℂ), 0) ∈ A ⊓ B := ⟨hA1, hB1⟩
    have hz : ((1 : ℂ), 0) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := hd.le_bot hc
    simpa using hz
