import OMAStatements.S_mse_2392844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2392844.main := by
  intro a b c ha hb hc h
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hc2 := hc.two_le
  have hsq : ∀ x : ℕ, x % 2 = 1 → x ^ 2 % 2 = 1 := fun x hx => by rw [Nat.pow_mod, hx] <;> norm_num
  rcases ha.eq_two_or_odd with rfl | hao
  · rcases le_or_gt c b with hcb | hcb <;> nlinarith
  · rcases hb.eq_two_or_odd with rfl | hbo
    · rcases le_or_gt c a with hca | hca <;> nlinarith
    · rcases hc.eq_two_or_odd with rfl | hco
      · nlinarith
      · have h1 := hsq a hao
        have h2 := hsq b hbo
        have h3 := hsq c hco
        omega
