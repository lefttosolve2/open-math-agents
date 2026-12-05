import OMAReductions.R_OeisA109905_conjecture_R1
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_OeisA109905_conjecture_R1.H2 := by
  intro n hn54 hno
  refine ⟨by omega, ?_, ?_⟩
  · unfold OeisA109905.a
    change Finset.sup ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1) |>.filter Nat.Prime) id = (⊥ : ℕ)
    rw [Finset.sup_eq_bot_iff]
    intro x hx
    exfalso
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨him, hp⟩
    rcases Finset.mem_image.mp him with ⟨k, hk, rfl⟩
    exact hno k hk hp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
