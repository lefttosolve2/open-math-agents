import OMAStatements.S_mo_244907

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_244907.main := by
  intro ι n v a
  let V := Fin n → ℝ
  let lift (i : ι) : V × V := (v i, a i • v i)
  let W := span ℝ (Set.range lift)
  change W = ⊤ ↔ _
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h f g hfg
    let F := f.coprod g
    have hW : F ∈ W.dualAnnihilator := by
      refine (mem_dualAnnihilator F).2 ?_
      change W ≤ F.ker
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f (v i) + g (a i • v i) = 0
      simpa using hfg i
    have hF := h F hW
    constructor
    · apply LinearMap.ext
      intro x
      simpa [F] using DFunLike.congr_fun hF (x, 0)
    · apply LinearMap.ext
      intro x
      simpa [F] using DFunLike.congr_fun hF (0, x)
  · intro h F hF
    let f := F.comp (LinearMap.inl ℝ V V)
    let g := F.comp (LinearMap.inr ℝ V V)
    have hsplit (x y : V) : F (x, y) = f x + g y := by
      change F (x, y) = F (x, 0) + F (0, y)
      rw [← map_add]
      simp
    have hfg : ∀ i, f (v i) + a i * g (v i) = 0 := by
      intro i
      have hz : F (lift i) = 0 := (mem_dualAnnihilator F).mp hF _ (subset_span (Set.mem_range_self i))
      rw [show lift i = (v i, a i • v i) from rfl, hsplit, map_smul, smul_eq_mul] at hz
      exact hz
    obtain ⟨hf, hg⟩ := h f g hfg
    apply LinearMap.ext
    intro p
    rw [show p = (p.1, p.2) from rfl, hsplit, hf, hg]
    simp
