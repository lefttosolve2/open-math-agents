import OMAStatements.S_mo_384298
import Mathlib

-- Problem: mo-384298
-- Upstream: https://mathoverflow.net/questions/384298
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux384298

theorem part1 (G : Type) [Group G] (H A : Subgroup G) (hH : IsCoatom H)
    (hc : H.normalCore = ⊥) (hA : A.Normal) (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    H ⊓ A = ⊥ := by
  rw [eq_bot_iff, ← hc]
  by_cases hAH : A ≤ H
  · exact inf_le_right.trans ((Subgroup.normal_le_normalCore).2 hAH)
  · have htop : H ⊔ A = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left
      (fun h => hAH (h ▸ le_sup_right)))
    intro n hn
    rw [Subgroup.mem_inf] at hn
    intro g
    have hg : g ∈ H ⊔ A := htop ▸ Subgroup.mem_top g
    rw [Subgroup.mem_sup_of_normal_right] at hg
    obtain ⟨h, hh, a, ha, rfl⟩ := hg
    have e : h * a * n * (h * a)⁻¹ = h * n * h⁻¹ := by
      have := hab a ha n hn.2
      rw [mul_inv_rev, mul_assoc h a n, this]
      group
    rw [e]
    exact H.mul_mem (H.mul_mem hh hn.1) (H.inv_mem hh)

end OMA.Aux384298

theorem OMA.solution : type_of% @OMA.S_mo_384298.main := by
  refine ⟨fun G _ _ H A hH hc hA hab => OMA.Aux384298.part1 G H A hH hc hA hab, ?_⟩
  intro G X _ _ ht hp
  exact MulAction.IsPreprimitive.of_prime_card hp
