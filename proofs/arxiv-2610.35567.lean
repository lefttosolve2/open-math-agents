import OMAStatements.S_arxiv_2610_35567
import Mathlib

open LinearMap.BilinForm in
theorem OMA.helper_diff{V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (U₁ U₂ U₃ : Submodule ℝ V) (h₁₂ : U₁ ≤ U₂) (h₂₃ : U₂ ≤ U₃)
    (h₁ : (B.restrict U₁).Nondegenerate) (h₂ : (B.restrict U₂).Nondegenerate) :
    Disjoint (U₂ ⊓ B.orthogonal U₁) (U₃ ⊓ B.orthogonal U₂) ∧
    (U₂ ⊓ B.orthogonal U₁) ⊔ (U₃ ⊓ B.orthogonal U₂) = U₃ ⊓ B.orthogonal U₁ ∧
    (U₃ ⊓ B.orthogonal U₁) ⊓ B.orthogonal (U₂ ⊓ B.orthogonal U₁) = U₃ ⊓ B.orthogonal U₂ := by
  have hR : B.IsRefl := hB.isRefl
  have c1 := isCompl_orthogonal_of_restrict_nondegenerate hR h₁
  have c2 := isCompl_orthogonal_of_restrict_nondegenerate hR h₂
  have dec : ∀ (W : Submodule ℝ V), IsCompl W (B.orthogonal W) → ∀ v : V,
      ∃ a ∈ W, ∃ b ∈ B.orthogonal W, a + b = v := by
    intro W c v
    have hv : v ∈ W ⊔ B.orthogonal W := by rw [c.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hv
    exact ⟨a, ha, b, hb, e⟩
  have zero2 : ∀ x ∈ U₂, x ∈ B.orthogonal U₂ → x = 0 := fun x hx hx' =>
    (Submodule.disjoint_def.mp c2.disjoint) x hx hx'
  have key : ∀ v ∈ U₃ ⊓ B.orthogonal U₁, ∃ a ∈ U₂ ⊓ B.orthogonal U₁,
      ∃ b ∈ U₃ ⊓ B.orthogonal U₂, a + b = v := by
    intro v hv
    rw [Submodule.mem_inf] at hv
    obtain ⟨a, ha, b, hb, e⟩ := dec U₂ c2 v
    have hb3 : b ∈ U₃ := by
      have : b = v - a := by rw [← e]; abel
      rw [this]; exact U₃.sub_mem hv.1 (h₂₃ ha)
    have ha1 : a ∈ B.orthogonal U₁ := by
      have : a = v - b := by rw [← e]; abel
      rw [this]
      exact (B.orthogonal U₁).sub_mem hv.2 (orthogonal_le h₁₂ hb)
    exact ⟨a, Submodule.mem_inf.mpr ⟨ha, ha1⟩, b, Submodule.mem_inf.mpr ⟨hb3, hb⟩, e⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    exact zero2 x (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hx').2
  · apply le_antisymm
    · apply sup_le
      · exact inf_le_inf h₂₃ le_rfl
      · exact inf_le_inf le_rfl (orthogonal_le h₁₂)
    · intro v hv
      obtain ⟨a, ha, b, hb, e⟩ := key v hv
      rw [← e]
      exact Submodule.add_mem_sup ha hb
  · apply le_antisymm
    · intro v hv
      rw [Submodule.mem_inf] at hv
      obtain ⟨a, ha, b, hb, e⟩ := key v hv.1
      have ha2 : a ∈ B.orthogonal U₂ := by
        intro u hu
        obtain ⟨u1, hu1, u', hu', eu⟩ := dec U₁ c1 u
        have hu'2 : u' ∈ U₂ := by
          have : u' = u - u1 := by rw [← eu]; abel
          rw [this]; exact U₂.sub_mem hu (h₁₂ hu1)
        have hu'D : u' ∈ U₂ ⊓ B.orthogonal U₁ := Submodule.mem_inf.mpr ⟨hu'2, hu'⟩
        have t1 : B u1 a = 0 := (Submodule.mem_inf.mp ha).2 u1 hu1
        have t2 : B u' v = 0 := hv.2 u' hu'D
        have t3 : B u' b = 0 := (Submodule.mem_inf.mp hb).2 u' hu'2
        have t4 : B u' a = 0 := by
          have : a = v - b := by rw [← e]; abel
          rw [this, map_sub, t2, t3, sub_zero]
        show B u a = 0
        rw [← eu, map_add, LinearMap.add_apply, t1, t4, add_zero]
      have : a = 0 := zero2 a (Submodule.mem_inf.mp ha).1 ha2
      rw [← e, this, zero_add]; exact hb
    · intro v hv
      have hv' := Submodule.mem_inf.mp hv
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hv'.1, orthogonal_le h₁₂ hv'.2⟩, ?_⟩
      intro u hu
      exact hv'.2 u (Submodule.mem_inf.mp hu).1

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35567.main := by
  intro V _ _ _ B hB U₁ U₂ U₃ h₁₂ h₂₃ h₁ h₂
  exact OMA.helper_diff B hB U₁ U₂ U₃ h₁₂ h₂₃ h₁ h₂
