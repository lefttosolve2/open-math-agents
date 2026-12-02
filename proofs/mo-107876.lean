import OMAStatements.S_mo_107876
import Mathlib

namespace Mo107876

structure DG where
  val : AddCircle (1 : ℝ)

def DG.equiv : DG ≃ Multiplicative (AddCircle (1 : ℝ)) where
  toFun a := Multiplicative.ofAdd a.val
  invFun b := ⟨Multiplicative.toAdd b⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Group DG := DG.equiv.group

theorem mul_val (a b : DG) : (a * b).val = a.val + b.val := rfl
theorem one_val : (1 : DG).val = 0 := rfl

noncomputable instance : MulAction DG (AddCircle (1 : ℝ)) where
  smul g x := g.val + x
  one_smul x := zero_add x
  mul_smul g h x := add_assoc g.val h.val x

theorem smul_def (g : DG) (x : AddCircle (1 : ℝ)) : g • x = g.val + x := rfl

theorem not_countable_circle : ¬ Countable (AddCircle (1 : ℝ)) := by
  intro hc
  have h1 : Countable (Set.Ico (0 : ℝ) (0 + 1)) :=
    (AddCircle.equivIco (1 : ℝ) 0).symm.injective.countable
  have h2 : Cardinal.mk (Set.Ico (0 : ℝ) (0 + 1)) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr h1
  rw [Cardinal.mk_Ico_real (by norm_num)] at h2
  exact absurd h2 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem not_sigma : ¬ @SigmaCompactSpace DG ⊥ := by
  letI : TopologicalSpace DG := ⊥
  have hd : DiscreteTopology DG := ⟨rfl⟩
  intro hs
  have hcov : (Set.univ : Set DG).Countable := by
    rw [← iUnion_compactCovering (X := DG)]
    exact Set.countable_iUnion
      (fun n => ((isCompact_compactCovering DG n).finite_of_discrete).countable)
  have hc : Countable DG := Set.countable_univ_iff.mp hcov
  have hinj : Function.Injective DG.mk := fun a b h => congrArg DG.val h
  exact not_countable_circle hinj.countable

theorem counter :
    ¬ ∀ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : MetricSpace X)
      (_ : MulAction G X), IsTopologicalGroup G → LocallyCompactSpace G →
      Nonempty X → CompactSpace X → ContinuousSMul G X → FaithfulSMul G X →
      (∀ x y : X, x ≠ y → ∃ ε : ℝ, 0 < ε ∧ ∀ g : G, ε ≤ dist (g • x) (g • y)) →
      SigmaCompactSpace G := by
  intro h
  apply not_sigma
  letI : TopologicalSpace DG := ⊥
  have hd : DiscreteTopology DG := ⟨rfl⟩
  refine h DG (AddCircle (1 : ℝ)) inferInstance ⊥ inferInstance inferInstance
    ?_ ?_ ⟨0⟩ inferInstance ?_ ?_ ?_
  · exact { continuous_mul := continuous_of_discreteTopology
            continuous_inv := continuous_of_discreteTopology }
  · infer_instance
  · refine ⟨?_⟩
    apply continuous_prod_of_discrete_left.mpr
    intro g
    show Continuous fun x : AddCircle (1 : ℝ) => g.val + x
    exact continuous_const.add continuous_id
  · refine ⟨?_⟩
    intro g g' hgg
    have h0 := hgg 0
    rw [smul_def, smul_def, add_zero, add_zero] at h0
    cases g
    cases g'
    exact congrArg DG.mk h0
  · intro x y hxy
    refine ⟨dist x y, dist_pos.mpr hxy, fun g => ?_⟩
    rw [smul_def, smul_def, dist_add_left]

end Mo107876

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := Mo107876.counter
