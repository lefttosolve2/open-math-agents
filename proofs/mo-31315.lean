-- Upstream: statements/mo-31315.lean (declaration OMA.S_mo_31315.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_31315
import Mathlib

open OMA.S_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    have h1 : ∀ x ∈ S, ∀ y ∈ S, x.1 - y.1 ≤ 1 ∧ x.2 - y.2 ≤ 1 := by
      intro x hx y hy
      have := hS x hx y hy
      simp only [sqDist] at this
      constructor <;> nlinarith [sq_nonneg (x.1-y.1), sq_nonneg (x.2-y.2)]
    by_cases hne : S.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have bdd1 : BddBelow (Prod.fst '' S) := ⟨x0.1 - 1, by
        rintro _ ⟨y, hy, rfl⟩; linarith [(h1 x0 hx0 y hy).1]⟩
      have bdd2 : BddBelow (Prod.snd '' S) := ⟨x0.2 - 1, by
        rintro _ ⟨y, hy, rfl⟩; linarith [(h1 x0 hx0 y hy).2]⟩
      have ne1 : (Prod.fst '' S).Nonempty := ⟨_, x0, hx0, rfl⟩
      have ne2 : (Prod.snd '' S).Nonempty := ⟨_, x0, hx0, rfl⟩
      refine ⟨sInf (Prod.fst '' S), sInf (Prod.snd '' S), ?_⟩
      intro x hx
      refine ⟨csInf_le bdd1 ⟨x, hx, rfl⟩, ?_, csInf_le bdd2 ⟨x, hx, rfl⟩, ?_⟩
      · have : x.1 - 1 ≤ sInf (Prod.fst '' S) := by
          apply le_csInf ne1
          rintro _ ⟨y, hy, rfl⟩
          linarith [(h1 x hx y hy).1]
        linarith
      · have : x.2 - 1 ≤ sInf (Prod.snd '' S) := by
          apply le_csInf ne2
          rintro _ ⟨y, hy, rfl⟩
          linarith [(h1 x hx y hy).2]
        linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, 0, by simp [hne]⟩
  · intro a b x hx y hy
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
    simp only [sqDist]
    nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 hy2) (sub_nonneg.2 hx1),
      mul_nonneg (sub_nonneg.2 hx4) (sub_nonneg.2 hy3), mul_nonneg (sub_nonneg.2 hy4) (sub_nonneg.2 hx3),
      sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
