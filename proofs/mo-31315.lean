import OMAStatements.S_mo_31315
import Mathlib

open OMA.S_mo_31315

theorem m31315_coord (S : Set Point) (hS : ∀ x ∈ S, ∀ y ∈ S, sqDist x y ≤ 1)
    (g : Point → ℝ) (hg : ∀ x y : Point, (g x - g y) ^ 2 ≤ sqDist x y) (hne : S.Nonempty) :
    ∃ a : ℝ, ∀ x ∈ S, a ≤ g x ∧ g x ≤ a + 1 := by
  obtain ⟨s0, hs0⟩ := hne
  have hdiff : ∀ x ∈ S, ∀ y ∈ S, g x - g y ≤ 1 := by
    intro x hx y hy
    have h := le_trans (hg x y) (hS x hx y hy)
    nlinarith [sq_nonneg (g x - g y - 1)]
  have hbdd : BddBelow (g '' S) := ⟨g s0 - 1, by
    rintro _ ⟨x, hx, rfl⟩
    have := hdiff s0 hs0 x hx
    linarith⟩
  have hnonempty : (g '' S).Nonempty := ⟨g s0, s0, hs0, rfl⟩
  refine ⟨sInf (g '' S), fun x hx => ⟨csInf_le hbdd ⟨x, hx, rfl⟩, ?_⟩⟩
  have : g x - 1 ≤ sInf (g '' S) := by
    apply le_csInf hnonempty
    rintro _ ⟨y, hy, rfl⟩
    have := hdiff x hx y hy
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  refine ⟨?_, ?_⟩
  · intro S hS
    rcases S.eq_empty_or_nonempty with h | hne
    · exact ⟨0, 0, by simp [h]⟩
    obtain ⟨a, ha⟩ := m31315_coord S hS Prod.fst
      (fun x y => by unfold sqDist; nlinarith [sq_nonneg (x.2 - y.2)]) hne
    obtain ⟨b, hb⟩ := m31315_coord S hS Prod.snd
      (fun x y => by unfold sqDist; nlinarith [sq_nonneg (x.1 - y.1)]) hne
    exact ⟨a, b, fun x hx => ⟨(ha x hx).1, (ha x hx).2, (hb x hx).1, (hb x hx).2⟩⟩
  · intro a b x hx y hy
    obtain ⟨h1, h2, h3, h4⟩ := hx
    obtain ⟨h5, h6, h7, h8⟩ := hy
    unfold sqDist
    nlinarith
