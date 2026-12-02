import OMAStatements.S_mo_227779
import Mathlib
open Set OMA.S_mo_227779

theorem OMA.solution : type_of% @OMA.S_mo_227779.main := by
  classical
  refine ⟨isOpen_Ioo, Ioo_subset_Icc_self, ?_⟩
  rintro ⟨K,L,hL,hU,H,h0,h1,hfix⟩
  let X := ⋃₀ (↑L : Set (Set ℝ))
  have hc : IsClosed X := by
    unfold X
    rw [sUnion_eq_biUnion]
    apply L.finite_toSet.isClosed_biUnion (f := fun s => s) 
    intro s hs
    obtain ⟨a,b,_,rfl⟩ := K.segment s (hL.1 hs)
    exact isClosed_Icc
  let f : X → X := fun x => H (1,x)
  have hf : Continuous f := H.continuous.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed ((Subtype.val : X → ℝ) '' {x | f x = x}) :=
    hc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hf continuous_id)
  have heq : (Subtype.val : X → ℝ) '' {x | f x = x} = Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have e : H (1,x) = x := hx
      simpa only [e] using h1 x
    · intro hz
      exact ⟨⟨z,hU hz⟩,hfix 1 _ hz,rfl⟩
  rw [heq] at hclosed
  have mem : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    constructor <;> norm_num
  rw [hclosed.closure_eq] at mem
  exact (lt_irrefl _ mem.1)
