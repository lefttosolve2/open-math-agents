import OMAStatements.S_arxiv_2610_35567
import Mathlib

/-!
Both U₁ and U₂ are complemented by their orthogonals (nondegenerate restrictions of a
reflexive form). Disjointness: a common element lies in U₂ and is orthogonal to U₂.
Sup: split x = y + z along U₂ ⊕ U₂^⊥. Last claim: split u ∈ U₂ along U₁ ⊕ U₁^⊥.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35567.main := by
  intro V _ _ _ B hB U₁ U₂ U₃ h₁₂ h₂₃ h₁ h₂
  have c1 := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl h₁
  have c2 := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl h₂
  have mem : ∀ (U W : Submodule ℝ V) (x : V),
      x ∈ OMA.S_arxiv_2610_35567.difference B U W ↔ x ∈ U ∧ ∀ n ∈ W, B n x = 0 := by
    intro U W x
    show x ∈ U ⊓ B.orthogonal W ↔ _
    rw [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  have dec : ∀ (W : Submodule ℝ V), IsCompl W (B.orthogonal W) → ∀ x : V,
      ∃ y ∈ W, ∃ z, (∀ n ∈ W, B n z = 0) ∧ y + z = x := by
    intro W hW x
    have hx : x ∈ W ⊔ B.orthogonal W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
    exact ⟨y, hy, z, LinearMap.BilinForm.mem_orthogonal_iff.mp hz, hyz⟩
  have dis2 : ∀ x : V, x ∈ U₂ → (∀ n ∈ U₂, B n x = 0) → x = 0 := by
    intro x hx ho
    have hx' : x ∈ U₂ ⊓ B.orthogonal U₂ :=
      Submodule.mem_inf.mpr ⟨hx, LinearMap.BilinForm.mem_orthogonal_iff.mpr ho⟩
    rw [c2.disjoint.eq_bot] at hx'
    exact (Submodule.mem_bot ℝ).mp hx'
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    exact dis2 x ((mem _ _ _).mp hx).1 ((mem _ _ _).mp hx').2
  · apply le_antisymm
    · apply sup_le
      · intro x hx
        obtain ⟨h1, h2⟩ := (mem _ _ _).mp hx
        exact (mem _ _ _).mpr ⟨h₂₃ h1, h2⟩
      · intro x hx
        obtain ⟨h1, h2⟩ := (mem _ _ _).mp hx
        exact (mem _ _ _).mpr ⟨h1, fun n hn => h2 n (h₁₂ hn)⟩
    · intro x hx
      obtain ⟨hx3, hx1⟩ := (mem _ _ _).mp hx
      obtain ⟨y, hy, z, hz, hyz⟩ := dec U₂ c2 x
      have hzx : z = x - y := by rw [← hyz]; abel
      apply Submodule.mem_sup.mpr
      refine ⟨y, (mem _ _ _).mpr ⟨hy, ?_⟩, z, (mem _ _ _).mpr ⟨?_, hz⟩, hyz⟩
      · intro n hn
        have e : B n x = B n y + B n z := by rw [← hyz, map_add]
        rw [hx1 n hn, hz n (h₁₂ hn)] at e
        linarith
      · rw [hzx]
        exact U₃.sub_mem hx3 (h₂₃ hy)
  · apply le_antisymm
    · intro x hx
      obtain ⟨hx31, hx21⟩ := (mem _ _ _).mp hx
      obtain ⟨hx3, hx1⟩ := (mem _ _ _).mp hx31
      refine (mem _ _ _).mpr ⟨hx3, ?_⟩
      intro u hu
      obtain ⟨a, ha, c, hc, hac⟩ := dec U₁ c1 u
      have hcu : c ∈ U₂ := by
        have hca : c = u - a := by rw [← hac]; abel
        rw [hca]
        exact U₂.sub_mem hu (h₁₂ ha)
      have e : B u x = B a x + B c x := by rw [← hac, map_add, LinearMap.add_apply]
      rw [e, hx1 a ha, hx21 c ((mem _ _ _).mpr ⟨hcu, hc⟩), add_zero]
    · intro x hx
      obtain ⟨hx3, hx2⟩ := (mem _ _ _).mp hx
      refine (mem _ _ _).mpr ⟨(mem _ _ _).mpr ⟨hx3, fun n hn => hx2 n (h₁₂ hn)⟩, ?_⟩
      intro n hn
      exact hx2 n ((mem _ _ _).mp hn).1
