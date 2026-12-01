import OMAStatements.S_mo_479630
import Mathlib

open OMA.S_mo_479630 in
theorem OMA.solution : type_of% @OMA.S_mo_479630.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro l D _ a
    constructor
    · intro hm i
      exact le_iInf fun j => hm (le_of_lt j.2)
    · intro h i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (h i).trans (iInf_le (fun k : {k // i < k} => a k.1) ⟨j, hlt⟩)
  · intro D _ a hm
    funext n
    show (⨅ j : {j : ℕ // n < j}, a j.1) = a (n + 1)
    exact le_antisymm (iInf_le (fun k : {k : ℕ // n < k} => a k.1) ⟨n + 1, Nat.lt_succ_self n⟩)
      (le_iInf fun j => hm (Nat.succ_le_of_lt j.2))
  · rintro ⟨f, hf⟩
    -- f ⊤ = ⊤
    have h1 : f ⊤ = ⊤ := by
      have hm : Monotone (fun i : WithTop ℕ => decide (i = ⊤)) := by
        intro x y hxy
        by_cases hx : x = ⊤
        · subst hx
          have : y = ⊤ := top_le_iff.1 hxy
          simp [this]
        · simp [hx]
      have h := (hf _).1 hm ⊤
      by_contra hne
      have hd : decide (f ⊤ = ⊤) = false := by simp [hne]
      simp only [hd] at h
      exact absurd h (by decide)
    -- some finite n with f n = ⊤
    have h2 : ∃ n : ℕ, f n = ⊤ := by
      by_contra hn
      push Not at hn
      have hc : ∀ i, (fun i : WithTop ℕ => decide (i ≠ ⊤)) i ≤
          (fun i : WithTop ℕ => decide (i ≠ ⊤)) (f i) := by
        intro i
        induction i using WithTop.recTopCoe with
        | top => simp
        | coe n => simp [hn n]
      have hm := (hf _).2 hc
      have := hm (le_top : ((0 : ℕ) : WithTop ℕ) ≤ ⊤)
      simp at this
      exact absurd this (by decide)
    obtain ⟨n, hn⟩ := h2
    have hc : ∀ i, (fun i : WithTop ℕ => decide (i = ⊤ ∨ i = n)) i ≤
        (fun i : WithTop ℕ => decide (i = ⊤ ∨ i = n)) (f i) := by
      intro i
      by_cases hi : i = ⊤ ∨ i = n
      · rcases hi with rfl | rfl
        · simp [h1]
        · simp [hn]
      · simp [hi]
    have hm := (hf _).2 hc
    have hle : ((n : ℕ) : WithTop ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ) := by
      exact_mod_cast Nat.le_succ n
    have := hm hle
    simp at this
    exact absurd this (by decide)
