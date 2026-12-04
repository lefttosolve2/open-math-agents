import OMAStatements.S_mo_358403
import Mathlib

/-!
Fix `x`, a compact `K` containing `f y` for `y` near `x`, and an open `U` containing `f x`. The
set `K \ U` is compact, so its image under `i` is compact, hence closed, and it does not contain
`i (f x)` because `i` is injective. By continuity of `i ∘ f`, for `y` near `x` the point
`i (f y)` avoids that image; since `f y ∈ K`, this forces `f y ∈ U`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_358403.main := by
  intro E F G _ _ _ _ i hi hinj f hf hK
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hKc, hev⟩ := hK x
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hxU
  have hcomp : IsCompact (K \ U) := hKc.diff hU
  have hclosed : IsClosed (i '' (K \ U)) := (hcomp.image hi).isClosed
  have hnot : i (f x) ∉ i '' (K \ U) := by
    rintro ⟨z, hz, hzx⟩
    have hzeq : z = f x := hinj hzx
    rw [hzeq] at hz
    exact hz.2 hxU
  have hV : (i ∘ f) ⁻¹' (i '' (K \ U))ᶜ ∈ nhds x :=
    hf.continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hnot)
  filter_upwards [hV, hev] with y hy hyK
  by_contra hyU
  exact hy ⟨f y, ⟨hyK, hyU⟩, rfl⟩
