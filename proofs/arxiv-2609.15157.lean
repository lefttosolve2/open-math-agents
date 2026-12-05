import OMAStatements.S_arxiv_2609_15157
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum
  dsimp
  let m := ∑ p ∈ P, (p : ℝ) * γ p ^ 2
  have hvar : (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - m ^ 2 = ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - m) ^ 2 := by
    have he (p : ℕ) : γ p ^ 2 * ((p : ℝ) - m) ^ 2 = (p : ℝ)^2 * γ p ^ 2 - (2*m) * ((p : ℝ)*γ p ^ 2) + m^2 * γ p ^ 2 := by ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    change _ - m^2 = _ - 2*m*m + m^2*1
    ring
  constructor
  · rw [hvar]; positivity
  · constructor
    · intro hz
      rw [hvar] at hz
      have hall : ∀ p ∈ P, (p : ℝ) - m = 0 := by
        intro p hp
        have hs := Finset.single_le_sum (f := fun q : ℕ => γ q ^ 2 * ((q : ℝ) - m) ^ 2) (s := P) (fun q hq => by positivity) hp
        rw [hz] at hs
        have he := le_antisymm hs (by positivity)
        rcases mul_eq_zero.mp he with h | h
        · exact ((hP p hp).2.2.ne' h).elim
        · exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h
      have hn : P.Nonempty := by
        by_contra h
        simp [Finset.not_nonempty_iff_eq_empty.mp h] at hsum
      obtain ⟨p,hp⟩ := hn
      refine ⟨p, Finset.ext fun q => ?_⟩
      rw [Finset.mem_singleton]
      constructor
      · intro hq
        have he : (q : ℝ) = (p : ℝ) := by linarith [hall q hq, hall p hp]
        exact_mod_cast he
      · rintro rfl; exact hp
    · rintro ⟨p,rfl⟩
      simp only [Finset.sum_singleton] at hsum ⊢
      rw [hsum]; ring
