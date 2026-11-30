import OMAStatements.S_mo_419265

open Coalgebra OMA.S_mo_419265
open scoped BigOperators

private lemma counit_adj {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h a : H) :
    counit (R := k) (adj (k := k) h a) = counit h * counit a := by
  let r := Repr.arbitrary k h
  have hh := congrArg (counit (R := k) (A := H)) (sum_counit_smul r)
  simp only [map_sum, map_smul, smul_eq_mul] at hh
  simp only [adj, map_sum, Bialgebra.counit_mul, HopfAlgebra.counit_antipode]
  rw [← hh, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _ stable
  constructor
  · intro hyp
    let p : A →ₐ[k] Module.End k H := (Algebra.ofId k (Module.End k H)).comp
      ((Bialgebra.counitAlgHom k H).comp A.val)
    let q := Algebra.lmul k H
    have hc (h : H) (a : A) (v : H) : q h (p a v) =
        ∑ i ∈ (Repr.arbitrary k h).index,
          p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩ (q ((Repr.arbitrary k h).right i) v) := by
      change h * (counit (R := k) (a : H) • v) = ∑ i ∈ (Repr.arbitrary k h).index,
        counit (R := k) (adj (k := k) ((Repr.arbitrary k h).left i) (a : H)) • (((Repr.arbitrary k h).right i) * v)
      simp_rw [counit_adj, mul_comm _ (counit (R := k) (a : H)), mul_smul, ← smul_mul_assoc]
      rw [← Finset.sum_mul, ← Finset.smul_sum, sum_counit_smul, mul_smul_comm, smul_mul_assoc]
    apply le_antisymm _ bot_le
    intro a ha
    have he := congrArg (fun g : Module.End k H => g 1) (hyp H p q hc ⟨a, ha⟩)
    change counit (R := k) a • (1 : H) = a * 1 at he
    exact Algebra.mem_bot.mpr ⟨counit (R := k) a, by simpa [Algebra.smul_def] using he⟩
  · rintro rfl V _ _ p q _ a
    obtain ⟨x, hx⟩ := Algebra.mem_bot.mp a.property
    have h : algebraMap k (⊥ : Subalgebra k H) x = a := Subtype.ext hx
    rw [← h]
    simp
