import OMAStatements.S_mo_402420
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_402420

theorem x7_mlSum_eq_omit (a0 : Rat) : ∀ ps : List (Rat × Rat), (∀ p ∈ ps, p.1 ≠ a0) →
    ∀ z, mlSum ps z = mlOmit a0 ps z
  | [], _, _ => rfl
  | (a, c) :: ps, h, z => by
    have ha : a ≠ a0 := h (a, c) (by simp)
    have := x7_mlSum_eq_omit a0 ps (fun p hp => h p (by simp [hp])) z
    simp [mlSum, mlOmit, ha, this]

theorem x7_part1 : ∀ ps : List (Rat × Rat), distinctPoles ps →
    ∀ a0 c0 : Rat, (a0, c0) ∈ ps → ∀ z : Rat,
      mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z
  | [], _, _, _, hm, _ => by simp at hm
  | (a, c) :: ps, hd, a0, c0, hm, z => by
    obtain ⟨hd1, hd2⟩ := hd
    by_cases ha : a = a0
    · subst ha
      have hc : c = c0 := by
        rcases List.mem_cons.mp hm with h | h
        · exact (Prod.mk.inj h).2.symm
        · exact absurd rfl (hd1 _ h)
      subst hc
      simp [mlSum, mlOmit, x7_mlSum_eq_omit a ps hd1 z]
    · have hm' : (a0, c0) ∈ ps := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd (Prod.mk.inj h).1.symm ha
        · exact h
      have := x7_part1 ps hd2 a0 c0 hm' z
      simp only [mlSum, mlOmit, ha, if_false, this]
      ring

def x7_res (g : Nat) (u : Fin (g + 1) → Int) : Fin g → Int :=
  fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩

theorem x7_nonneg : ∀ g : Nat, ∀ h : Fin g → Int, 0 ≤ dotG g h h
  | 0, _ => le_refl _
  | k + 1, h => by
    have := x7_nonneg k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    simp only [dotG]
    nlinarith [mul_self_nonneg (h ⟨k, Nat.lt_succ_self k⟩)]

theorem x7_zero_iff : ∀ g : Nat, ∀ h : Fin g → Int, dotG g h h = 0 ↔ ∀ i : Fin g, h i = 0
  | 0, h => by simp [dotG]
  | k + 1, h => by
    have ih := x7_zero_iff k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hn := x7_nonneg k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    simp only [dotG]
    constructor
    · intro h0
      have hs := mul_self_nonneg (h ⟨k, Nat.lt_succ_self k⟩)
      have e1 : h ⟨k, Nat.lt_succ_self k⟩ * h ⟨k, Nat.lt_succ_self k⟩ = 0 := by linarith
      have e2 := ih.mp (by linarith)
      intro i
      rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
      · exact e2 ⟨i.1, hi⟩
      · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
        subst this
        exact mul_self_eq_zero.mp e1
    · intro h0
      rw [h0, (ih.mpr (fun i => h0 _))]
      ring

theorem x7_dot_zero : ∀ g : Nat, ∀ h ω : Fin g → Int, (∀ i, h i = 0) → dotG g h ω = 0
  | 0, _, _, _ => rfl
  | k + 1, h, ω, h0 => by
    simp only [dotG]
    rw [h0, x7_dot_zero k _ _ (fun i => h0 _)]
    ring

theorem x7_sumInt_single (c : Int) : sumInt [c] = c := by simp [sumInt]

end OMA.S_mo_402420

open OMA.S_mo_402420 in
theorem OMA.solution : type_of% @OMA.S_mo_402420.main := by
  refine ⟨⟨x7_part1, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨x7_nonneg, x7_zero_iff, ?_⟩⟩
  · intro ps _ a0 _ _ p _ hp
    exact sub_ne_zero.mpr (Ne.symm hp)
  · intro ω1 ω2 η1 η2 hne cs
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hs
      have e1 : η1 = 0 := (mul_eq_zero.mp h1).resolve_left hs
      have e2 : η2 = 0 := (mul_eq_zero.mp h2).resolve_left hs
      apply hne
      rw [e1, e2]
      ring
    · intro h
      rw [h]
      simp
  · intro c hc
    rw [x7_sumInt_single]
    exact hc
  · intro c
    simp [sumInt]
  · intro g h
    constructor
    · intro hω
      exact (x7_zero_iff g h).mp (hω h)
    · intro h0 ω
      exact x7_dot_zero g h ω h0
