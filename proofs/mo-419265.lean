import OMAStatements.S_mo_419265
open OMA.S_mo_419265 Coalgebra
open scoped BigOperators

namespace OMA.X_mo_419265

lemma adj_counit {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h a : H) :
    counit (R := k) (adj (k := k) h a) = counit h * counit a := by
  let r := Repr.arbitrary k h
  have hc : (∑ i ∈ r.index, counit (R := k) (r.left i) * counit (r.right i)) = counit h := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg (counit (R := k) (A := H)) (sum_counit_smul r)
  change counit (R := k) (∑ i ∈ r.index, r.left i * a * HopfAlgebra.antipode k (r.right i)) = _
  rw [map_sum, ← hc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Bialgebra.counit_mul, HopfAlgebra.counit_antipode]
  ring

end OMA.X_mo_419265

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _ stable
  constructor
  · intro hagree
    let p : A →ₐ[k] Module.End k H :=
      (Algebra.ofId k (Module.End k H)).comp ((Bialgebra.counitAlgHom k H).comp A.val)
    let q : H →ₐ[k] Module.End k H := Algebra.lmul k H
    have p_apply (a : A) (v : H) : p a v = counit (R := k) (a : H) • v := rfl
    have q_apply (h v : H) : q h v = h*v := rfl
    have hcompat (h : H) (a : A) (v : H) :
        q h (p a v) = ∑ i ∈ (Repr.arbitrary k h).index,
          p ⟨_,stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v) := by
      let r := Repr.arbitrary k h
      simp only [p_apply,q_apply,OMA.X_mo_419265.adj_counit]
      change h * (counit (R := k) (a : H) • v) =
        ∑ i ∈ r.index, (counit (r.left i) * counit (a : H) : k) • (r.right i * v)
      conv_lhs =>
        rw [Algebra.mul_smul_comm, ← sum_counit_smul r, Finset.sum_mul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_mul_assoc, smul_smul, mul_comm]
    apply le_antisymm ?_ bot_le
    intro a ha
    change a ∈ Set.range (algebraMap k H)
    refine ⟨counit (R := k) a, ?_⟩
    have h := congrArg (fun L : Module.End k H => L (1 : H))
      (hagree H p q hcompat ⟨a,ha⟩)
    rw [p_apply, q_apply, mul_one, ← Algebra.algebraMap_eq_smul_one] at h
    exact h
  · intro h V _ _ p q _ a
    have ha : (a : H) ∈ (⊥ : Subalgebra k H) := h ▸ a.property
    obtain ⟨r,hr⟩ := (show (a : H) ∈ Set.range (algebraMap k H) from ha)
    have e : a = algebraMap k A r := Subtype.ext hr.symm
    rw [e,p.commutes]
    change algebraMap k (Module.End k V) r = q (algebraMap k H r)
    rw [q.commutes]
