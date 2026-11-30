import OMAStatements.S_arxiv_1801_05674
import Mathlib

-- Disproof of arxiv-1801.05674 as formalized (statement PR #120900).
-- Credit: @SulkBash
--
-- The statement asks that, for every Artin algebra A, the injective dimension of the module
-- `ModuleCat.of A (Ring.jacobson A)` equals `leftGlobalDimension A`. With Mathlib's conventions
-- this fails for every semisimple algebra, e.g. R = A = ℚ:
-- * the Jacobson radical of the field ℚ is 0, so the module is a zero object and its injective
--   dimension is `⊥` (`injectiveDimension_eq_bot_iff`);
-- * the global dimension is at least the projective dimension of the nonzero module ℚ, which is
--   not `⊥` (`projectiveDimension_eq_bot_iff`).
-- (The paper's conjecture concerns non-semisimple algebras / uses the convention id 0 = 0.)

open CategoryTheory

namespace OMA.Disproof_arxiv_1801_05674

open OMA.S_arxiv_1801_05674

lemma jacobson_rat : Ring.jacobson ℚ = ⊥ :=
  le_bot_iff.mp (Ring.jacobson_le_of_isMaximal ⊥)

instance : Subsingleton ↥(Ring.jacobson ℚ) :=
  ⟨fun a b => Subtype.ext (by
    rw [Ideal.mem_bot.mp (jacobson_rat.le a.2), Ideal.mem_bot.mp (jacobson_rat.le b.2)])⟩

lemma lhs_eq_bot : injectiveDimension (ModuleCat.of ℚ ↥(Ring.jacobson ℚ)) = ⊥ :=
  (injectiveDimension_eq_bot_iff _).2 (ModuleCat.isZero_of_subsingleton _)

lemma rhs_ne_bot : leftGlobalDimension ℚ ≠ ⊥ := by
  intro h
  have hle : projectiveDimension (ModuleCat.of ℚ ℚ) ≤ leftGlobalDimension ℚ :=
    le_iSup (fun M : ModuleCat.{0} ℚ => projectiveDimension M) (ModuleCat.of ℚ ℚ)
  rw [h, le_bot_iff, projectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton] at hle
  exact not_subsingleton ℚ hle

end OMA.Disproof_arxiv_1801_05674

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_05674.main) := by
  intro h
  have key := h ℚ ℚ ⟨inferInstance, inferInstance⟩
  rw [OMA.Disproof_arxiv_1801_05674.lhs_eq_bot] at key
  exact OMA.Disproof_arxiv_1801_05674.rhs_ne_bot key.symm
