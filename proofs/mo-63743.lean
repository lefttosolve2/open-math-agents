import OMAStatements.S_mo_63743
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace
open InnerProductSpace OMA.S_mo_63743

theorem OMA.solution : type_of% @OMA.S_mo_63743.main := by
  constructor
  · intro T _ _ a b p hp
    rintro ⟨u, hu⟩
    simpa [hp] using hu p
  intro H _ _ _ p t f hp
  let w := (toDual ℝ H).symm f
  have hw (v : H) : ⟪w, v⟫ = f v := toDual_symm_apply
  have desc (u : H) : Weak p t f u ↔ ∃ c : ℝ, (1 - t) * c = t * f p ∧
      u = w + c • p := by
    constructor
    · intro h
      refine ⟨t * ⟪u, p⟫, ?_, ?_⟩
      · have e := h p
        rw [hp, mul_one] at e
        linear_combination t * e
      · apply ext_inner_right ℝ
        intro v
        rw [inner_add_left, real_inner_smul_left, hw]
        exact sub_eq_iff_eq_add.mp (h v)
    · rintro ⟨c, hc, rfl⟩ v
      rw [inner_add_left, real_inner_smul_left, hw, inner_add_left,
        real_inner_smul_left, hw, hp]
      linear_combination ⟪p, v⟫ * hc
  have uniq (ht : t ≠ 1) : ∃! u, Weak p t f u := by
    have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    let c := t * f p / (1 - t)
    have hc : (1 - t) * c = t * f p := mul_div_cancel₀ _ ht'
    refine ⟨w + c • p, (desc _).mpr ⟨c, hc, rfl⟩, ?_⟩
    intro u hu
    obtain ⟨d, hd, rfl⟩ := (desc u).mp hu
    rw [mul_left_cancel₀ ht' (hd.trans hc.symm)]
  refine ⟨desc, ?_, uniq⟩
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨d, hd, _⟩ := (desc u).mp hu
    by_cases h : t = 1
    · right
      simpa [h] using hd.symm
    · exact Or.inl h
  · rintro (ht | hf)
    · exact (uniq ht).exists
    · exact ⟨w + (0 : ℝ) • p, (desc _).mpr ⟨0, by simp [hf], rfl⟩⟩
