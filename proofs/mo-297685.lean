import OMAStatements.S_mo_297685
import Mathlib

/-!
The kernel `K` of the dual period map consists of the forms on `N` vanishing on the projection
of `F`. Injectivity of `first` comes from `F ∩ sign F = 0`; exactness in the middle from
`W = W.dualAnnihilator.dualCoannihilator`; surjectivity of `last` from extending a form on `K`
to the whole dual and reflexivity of the finite-dimensional space `N`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297685.main := by
  intro N P _ _ _ _ _ _ F hF
  have Kmem : ∀ φ : Module.Dual ℝ N, φ ∈ LinearMap.ker (OMA.S_mo_297685.dualPeriod F) ↔
      ∀ x ∈ F, φ x.1 = 0 := by
    intro φ
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_dualAnnihilator]
    exact Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, p⟩ h
    have h' : x.val + (0, p) = 0 := h
    have h1 : x.val.1 = 0 := by simpa using congrArg Prod.fst h'
    have h2 : x.val.2 + p = 0 := by simpa using congrArg Prod.snd h'
    have hs : OMA.S_mo_297685.sign x.val = x.val := Prod.ext (by simp [h1]) rfl
    have hx0 : x.val = 0 := Submodule.disjoint_def.mp hF x.val x.property
      (Submodule.mem_map.mpr ⟨x.val, x.property, hs⟩)
    have hp : p = 0 := by
      rw [hx0] at h2
      simpa using h2
    exact Prod.ext (Subtype.ext hx0) hp
  · ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨x, p⟩, rfl⟩
      apply LinearMap.ext
      intro φ
      have := (Kmem φ.val).mp φ.property x.val x.property
      show φ.val (x.val + (0, p)).1 = 0
      simp [this]
    · intro hy
      have hM : y.1 ∈ F.map (LinearMap.fst ℝ N P) := by
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := F.map (LinearMap.fst ℝ N P)),
          Submodule.mem_dualCoannihilator]
        intro φ hφ
        rw [Submodule.mem_dualAnnihilator] at hφ
        have hφK : φ ∈ LinearMap.ker (OMA.S_mo_297685.dualPeriod F) :=
          (Kmem φ).mpr (fun x hx => hφ x.1 (Submodule.mem_map_of_mem hx))
        exact LinearMap.congr_fun hy ⟨φ, hφK⟩
      obtain ⟨x, hxF, hx1⟩ := Submodule.mem_map.mp hM
      refine ⟨(⟨x, hxF⟩, y.2 - x.2), ?_⟩
      show x + (0, y.2 - x.2) = y
      ext
      · simpa using hx1
      · simp
  · intro ψ
    obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend ψ
    obtain ⟨n, hn⟩ := (Module.evalEquiv ℝ N).surjective ψ'
    refine ⟨(n, 0), ?_⟩
    apply LinearMap.ext
    intro φ
    rw [← hψ', ← hn]
    rfl
