import OMAStatements.S_mse_1550304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1550304.main := by
  intro G _ hp
  haveI : Fact (Subgroup.center G).index.Prime := ⟨hp⟩
  haveI hc : IsCyclic (G ⧸ Subgroup.center G) :=
    isCyclic_of_prime_card (p := (Subgroup.center G).index) rfl
  have hcomm : ∀ a b : G, a * b = b * a := fun a b =>
    commutative_of_cyclic_center_quotient (QuotientGroup.mk' (Subgroup.center G))
      (le_of_eq (QuotientGroup.ker_mk' _)) a b
  have htop : Subgroup.center G = ⊤ := by
    rw [eq_top_iff]
    intro g _
    rw [Subgroup.mem_center_iff]
    intro h
    exact hcomm h g
  rw [htop, Subgroup.index_top] at hp
  exact Nat.not_prime_one hp
