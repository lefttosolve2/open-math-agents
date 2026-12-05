import OMAStatements.S_arxiv_2606_02921
import Mathlib
open LinearMap.BilinForm in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hA hN K
  have hR : B.IsRefl := hA.isRefl
  constructor
  · intro hK
    set I := B.orthogonal K with hI
    have hIK : B.orthogonal I = K := orthogonal_orthogonal hN hR K
    let P : Set (Submodule ℂ V) := {S | I ≤ S ∧ S ≤ K ∧ S ≤ B.orthogonal S}
    have hPI : I ∈ P := ⟨le_rfl, hK, by rw [hIK]; exact hK⟩
    obtain ⟨S, ⟨hIS, hSK, hSS⟩, hmax⟩ := (wellFounded_gt (α := Submodule ℂ V)).has_min P ⟨I, hPI⟩
    refine ⟨S, hSK, le_antisymm hSS ?_⟩
    intro x hx
    by_contra hxS
    have hxK : x ∈ K := by
      rw [← hIK]; exact orthogonal_le hIS hx
    apply hmax (S ⊔ Submodule.span ℂ {x})
    · refine ⟨hIS.trans le_sup_left, sup_le hSK ?_, ?_⟩
      · rw [Submodule.span_le]; simpa using hxK
      · intro u hu
        rw [mem_orthogonal_iff]
        intro w hw
        obtain ⟨s1, hs1, y1, hy1, rfl⟩ := Submodule.mem_sup.1 hu
        obtain ⟨s2, hs2, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hw
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy2
        have h1 : B s2 s1 = 0 := (mem_orthogonal_iff.1 (hSS hs1)) s2 hs2
        have h2 : B s2 x = 0 := (mem_orthogonal_iff.1 hx) s2 hs2
        have h3 : B x s1 = 0 := hR _ _ ((mem_orthogonal_iff.1 hx) s1 hs1)
        have h4 : B x x = 0 := hA.self_eq_zero x
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          h1, h2, h3, h4]
        ring
    · refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply hxS
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  · rintro ⟨S, hSK, hS⟩
    calc B.orthogonal K ≤ B.orthogonal S := orthogonal_le hSK
      _ = S := hS.symm
      _ ≤ K := hSK
