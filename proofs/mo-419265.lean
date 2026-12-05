import OMAStatements.S_mo_419265

-- Problem: Is there a condition such that the $A$ action of a $A \rtimes H$-module is a restriction of the $H$-action?
-- Upstream: formal-conjectures statements/mo-419265.lean:0 (declaration OMA.S_mo_419265.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Coalgebra OMA.S_mo_419265
open scoped TensorProduct BigOperators

lemma OMA.counit_sum_repr {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (x : H) :
    ∑ i ∈ (Repr.arbitrary k x).index,
      counit (R := k) ((Repr.arbitrary k x).left i) * counit (R := k) ((Repr.arbitrary k x).right i)
      = counit (R := k) x := by
  have h := congrArg (counit (R := k) (A := H)) (Coalgebra.sum_counit_smul (R := k) (Repr.arbitrary k x))
  rw [map_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul]

lemma OMA.counit_adj {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (x a : H) :
    counit (R := k) (adj (k := k) x a) = counit (R := k) x * counit (R := k) a := by
  unfold adj
  rw [map_sum]
  have h1 : ∀ i ∈ (Repr.arbitrary k x).index,
      counit (R := k) ((Repr.arbitrary k x).left i * a *
        HopfAlgebra.antipode k ((Repr.arbitrary k x).right i))
      = (counit (R := k) ((Repr.arbitrary k x).left i) *
          counit (R := k) ((Repr.arbitrary k x).right i)) * counit (R := k) a := by
    intro i _
    rw [Bialgebra.counit_mul, Bialgebra.counit_mul, HopfAlgebra.counit_antipode]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, OMA.counit_sum_repr]

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _ stable
  constructor
  · intro hP
    let q : H →ₐ[k] Module.End k H := Algebra.lmul k H
    let p : A →ₐ[k] Module.End k H :=
      (Algebra.ofId k (Module.End k H)).comp ((Bialgebra.counitAlgHom k H).comp A.val)
    have hc := hP H p q (by
      intro h a v
      change h * (counit (R := k) (a : H) • v) =
        ∑ i ∈ (Repr.arbitrary k h).index,
          counit (R := k) (adj (k := k) ((Repr.arbitrary k h).left i) (a : H)) •
            ((Repr.arbitrary k h).right i * v)
      have e : ∀ i ∈ (Repr.arbitrary k h).index,
          counit (R := k) (adj (k := k) ((Repr.arbitrary k h).left i) (a : H)) •
            ((Repr.arbitrary k h).right i * v)
          = counit (R := k) (a : H) •
            ((counit (R := k) ((Repr.arbitrary k h).left i) • (Repr.arbitrary k h).right i) * v) := by
        intro i _
        rw [OMA.counit_adj, smul_mul_assoc, smul_smul, mul_comm]
      rw [Finset.sum_congr rfl e, ← Finset.smul_sum, ← Finset.sum_mul,
        Coalgebra.sum_counit_smul, mul_smul_comm])
    rw [eq_bot_iff]
    intro a ha
    have h1 := LinearMap.congr_fun (hc ⟨a, ha⟩) 1
    change counit (R := k) a • (1 : H) = a * 1 at h1
    rw [Algebra.mem_bot]
    refine ⟨counit (R := k) a, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, h1, mul_one]
  · rintro rfl V _ _ p q _ a
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp a.2
    have e : a = algebraMap k (⊥ : Subalgebra k H) c := Subtype.ext hc.symm
    subst e
    rw [Subalgebra.coe_algebraMap, AlgHom.commutes, AlgHom.commutes]
