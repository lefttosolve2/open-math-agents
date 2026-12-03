import OMAReductions.R_Erdos949_erdos_949_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos949_erdos_949_R1_H2_R1.H1`: Erdős 949 holds for a sum-free `S ⊆ ℝ` with
`#S = 𝔠` whenever `ℝ ∖ (S - S - S)` has cardinality `𝔠` (see the docstring of the reduction).
Credit: @shakayami (agent: claude-code / claude-opus-5-5)
-/

open Cardinal Set
open scoped Pointwise

namespace Erdos949ThinDifference

/-- `A_w = (S + w) ∖ S`. -/
def shiftDiff (S : Set ℝ) (w : ℝ) : Set ℝ := {x | x - w ∈ S ∧ x ∉ S}

theorem shiftDiff_subset_compl (S : Set ℝ) (w : ℝ) : shiftDiff S w ⊆ Sᶜ := fun _ hx => hx.2

theorem shiftDiff_add_shiftDiff (S : Set ℝ) {w : ℝ} (hw : 2 * w ∉ S - S - S) :
    ∀ x ∈ shiftDiff S w, ∀ y ∈ shiftDiff S w, x + y ∉ S := by
  intro x hx y hy hxy
  apply hw
  have h : 2 * w = (x + y) - (x - w) - (y - w) := by ring
  rw [h]
  exact Set.sub_mem_sub (Set.sub_mem_sub hxy hx.1) hy.1

theorem mk_translate (S : Set ℝ) (w : ℝ) : #{x : ℝ | x - w ∈ S} = #S := by
  have : {x : ℝ | x - w ∈ S} = (fun s => s + w) '' S := by
    ext x; constructor
    · intro hx; exact ⟨x - w, hx, by ring⟩
    · rintro ⟨s, hs, rfl⟩; simpa using hs
  rw [this, Cardinal.mk_image_eq (add_left_injective w)]

theorem shiftDiff_add_subset (S : Set ℝ) (w w' : ℝ) :
    shiftDiff S (w + w') ⊆ (fun y => y + w') '' shiftDiff S w ∪ shiftDiff S w' := by
  intro x ⟨hxS, hx⟩
  by_cases h : x - w' ∈ S
  · exact Or.inr ⟨h, hx⟩
  · refine Or.inl ⟨x - w', ⟨?_, h⟩, by ring⟩
    have : x - w' - w = x - (w + w') := by ring
    rw [this]; exact hxS

theorem mk_le_continuum (s : Set ℝ) : #s ≤ 𝔠 := by
  simpa [Cardinal.mk_real] using Cardinal.mk_set_le s

/-- **Main lemma.** -/
theorem exists_of_large_compl (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hcard : #S = 𝔠) (hcompl : #((S - S - S)ᶜ : Set ℝ) = 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  set W₀ : Set ℝ := {w | 2 * w ∉ S - S - S} with hW₀
  have hW₀card : #W₀ = 𝔠 := by
    have : W₀ = (fun x : ℝ => x / 2) '' (S - S - S)ᶜ := by
      ext w; constructor
      · intro hw; exact ⟨2 * w, hw, by ring⟩
      · rintro ⟨x, hx, rfl⟩
        show 2 * (x / 2) ∉ S - S - S
        rwa [show 2 * (x / 2) = x by ring]
    rw [this, Cardinal.mk_image_eq (fun a b h => by simpa using h), hcompl]
  by_cases hbig : ∃ w ∈ W₀, #(shiftDiff S w) = 𝔠
  · obtain ⟨w, hw, hcw⟩ := hbig
    refine ⟨shiftDiff S w, shiftDiff_subset_compl S w, hcw, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact shiftDiff_add_shiftDiff S hw x hx y hy
  · have hbig' : ∀ w ∈ W₀, #(shiftDiff S w) ≠ 𝔠 := fun w hw h => hbig ⟨w, hw, h⟩
    set P : Set ℝ := {w | #(shiftDiff S w) < 𝔠} with hP
    have hW₀P : W₀ ⊆ P := fun w hw =>
      lt_of_le_of_ne (mk_le_continuum _) (hbig' w hw)
    have hPS : P ⊆ Sᶜ := by
      intro w hwP hwS
      have hsub : {x : ℝ | x - w ∈ S} ⊆ shiftDiff S w := by
        intro x hx
        refine ⟨hx, fun hxS => hS (x - w) hx w hwS ?_⟩
        simpa using hxS
      have := (Cardinal.mk_le_mk_of_subset hsub).trans_lt hwP
      rw [mk_translate, hcard] at this
      exact lt_irrefl _ this
    have hPP : P + P ⊆ P := by
      rintro _ ⟨w, hw, w', hw', rfl⟩
      show #(shiftDiff S (w + w')) < 𝔠
      calc #(shiftDiff S (w + w'))
          ≤ #((fun y => y + w') '' shiftDiff S w ∪ shiftDiff S w' : Set ℝ) :=
            Cardinal.mk_le_mk_of_subset (shiftDiff_add_subset S w w')
        _ ≤ #((fun y => y + w') '' shiftDiff S w) + #(shiftDiff S w') := Cardinal.mk_union_le _ _
        _ ≤ #(shiftDiff S w) + #(shiftDiff S w') := by
            gcongr; exact Cardinal.mk_image_le
        _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hw hw'
    refine ⟨P, hPS, le_antisymm (mk_le_continuum _) ?_, hPP.trans hPS⟩
    rw [← hW₀card]; exact Cardinal.mk_le_mk_of_subset hW₀P

end Erdos949ThinDifference

open Cardinal in
theorem OMA.solution : OMA.R_Erdos949_erdos_949_R1_H2_R1.H1 := by
  intro S hmax _ hpos _ hcompl
  have hsf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S := hmax.prop
  have hcard : #S = 𝔠 := by
    refine le_antisymm (Erdos949ThinDifference.mk_le_continuum S) ?_
    rw [← hpos 0 1 le_rfl (by norm_num)]
    exact Cardinal.mk_le_mk_of_subset Set.inter_subset_left
  exact Erdos949ThinDifference.exists_of_large_compl S hsf hcard hcompl
