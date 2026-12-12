import Mathlib

/-!
# Complementation can appear in every free ultrapower

Source: https://mathoverflow.net/questions/161863 (M. González, Q1)
Credit: @czm111111

This answers the first question, the converse to preservation of
complementability. There is a fixed real Banach space X with a closed,
uncomplemented subspace Y for which the natural copy of the ultrapower
of Y is complemented in that of X, simultaneously for every free
ultrafilter on the natural numbers. The projections have norm at most 2.

The ultrapower is the usual quotient of bounded sequences with their
sup norm by sequences converging to zero along the ultrafilter.
The natural subspace consists of classes admitting a Y-valued
representative. A projection is required to fix that subspace
pointwise and have image in it.

The specific inclusion in Q2 is a separate question.
-/

noncomputable section

namespace OMA.S_mo_161863

open Filter Topology
open scoped ENNReal

variable {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Seq (X : Type 1) [NormedAddCommGroup X] := lp (fun _ : ℕ => X) ∞

def nullSeq (X : Type 1) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Ultrafilter ℕ) : Submodule ℝ (Seq X) where
  carrier := {x | Tendsto (fun n => x n) (U : Filter ℕ) (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    exact (zero_add (0 : X)) ▸ Tendsto.add hx hy
  smul_mem' := by
    intro c x hx
    change Tendsto (fun n => (c • x) n) (U : Filter ℕ) (𝓝 0)
    rw [lp.coeFn_smul]
    simpa only [smul_zero, Pi.smul_apply] using (tendsto_const_nhds (x := c)).smul
      (show Tendsto (fun n => x n) (U : Filter ℕ) (𝓝 0) from hx)

abbrev Ultra (X : Type 1) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Ultrafilter ℕ) := Seq X ⧸ nullSeq X U

def Copy (Y : Submodule ℝ X) (U : Ultrafilter ℕ) (v : Ultra X U) : Prop :=
  ∃ x : Seq X, (∀ n, x n ∈ Y) ∧ Submodule.Quotient.mk x = v

def Projects {B : Type 1} [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (S : B → Prop) (P : B →L[ℝ] B) : Prop :=
  (∀ x, S (P x)) ∧ ∀ x, S x → P x = x

theorem main :
    ∃ (X : Type 1) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (Y : Submodule ℝ X), IsClosed (Y : Set X) ∧
      (¬ ∃ P : X →L[ℝ] X, Projects (· ∈ Y) P) ∧
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        ∃ P : Ultra X U →L[ℝ] Ultra X U, Projects (Copy Y U) P ∧ ‖P‖ ≤ 2 := by
  sorry

end OMA.S_mo_161863
end
