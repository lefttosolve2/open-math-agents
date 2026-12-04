import OMAStatements.S_mo_211000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    rw [← MonoidHom.ker_eq_top_iff]
    exact top_le_iff.mp (h ▸ Abelianization.commutator_subset_ker χ)
  · intro h
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ commutator G := by
      by_contra hall
      push_neg at hall
      exact hne ((Subgroup.eq_top_iff' _).mpr hall)
    have hof : (Abelianization.of g : Abelianization G) ≠ 1 := by
      intro h1
      apply hg
      have hk : g ∈ (Abelianization.of : G →* Abelianization G).ker := MonoidHom.mem_ker.mpr h1
      rwa [Abelianization.ker_of] at hk
    haveI : NeZero (Monoid.exponent (Abelianization G)) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨φ, hφ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ hof
    apply hφ
    have hχ := h (φ.comp Abelianization.of)
    have := DFunLike.congr_fun hχ g
    simpa using this
