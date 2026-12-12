import OMAStatements.S_mo_338887
import Mathlib

-- Problem: mo-338887
-- Upstream: https://mathoverflow.net/questions/338887
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Module IntermediateField in
theorem OMA.solution : type_of% @OMA.S_mo_338887.main := by
  intro F E _ _ _ hdegree
  let : Module.Finite F E := Module.finite_of_finrank_pos (by rw [hdegree]; decide)
  have simpleOrder : IsSimpleOrder (IntermediateField F E) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F E (hdegree.symm ▸ Nat.prime_three)
  have generates (x : E) : F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E) := by
    rw [← IntermediateField.mem_bot, ← IntermediateField.adjoin_simple_eq_bot_iff]
    constructor
    · intro htop hbot
      have h := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp (hbot.symm.trans htop)
      omega
    · intro hbot
      exact (simpleOrder.eq_bot_or_eq_top F⟮x⟯).resolve_left hbot
  refine ⟨generates, ⟨Module.finBasisOfFinrankEq F E hdegree⟩, ?_⟩
  intro b i j hij
  apply (generates _).2
  rintro ⟨c, hc⟩
  have hscalar : b i = c • b j := by
    rw [Algebra.smul_def]
    exact (div_eq_iff (b.ne_zero j)).mp hc.symm
  have hcoord := congrArg (fun y : E => b.repr y i) hscalar
  simp [Basis.repr_self, Ne.symm hij] at hcoord
