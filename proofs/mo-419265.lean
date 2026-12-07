import OMAStatements.S_mo_419265

namespace OMA_mo_419265

open Coalgebra Bialgebra HopfAlgebra
open scoped BigOperators

private lemma counit_adj {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (h a : H) :
    counit (R := k) (OMA.S_mo_419265.adj (k := k) h a) =
      counit (R := k) h * counit (R := k) a := by
  unfold OMA.S_mo_419265.adj
  set r := Repr.arbitrary k h
  have hε : ∀ x : H, counit (R := k) x = counitAlgHom k H x := fun _ => rfl
  simp_rw [map_sum, hε, map_mul, ← hε, counit_antipode]
  have hsum :
      ∑ i ∈ r.index, counit (R := k) (r.left i) * counit (R := k) a *
          counit (R := k) (r.right i) =
        (∑ i ∈ r.index, counit (R := k) (r.left i) * counit (R := k) (r.right i)) *
          counit (R := k) a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  have hc : ∑ i ∈ r.index, counit (R := k) (r.left i) * counit (R := k) (r.right i) =
      counit (R := k) h := by
    have h1 := congrArg (counit (R := k) (A := H)) (Coalgebra.sum_counit_smul r)
    simpa [map_sum, LinearMap.map_smul, smul_eq_mul] using h1
  rw [hc]

private theorem main_proof : type_of% @OMA.S_mo_419265.main := by
  intro k H _ _ _ A _hcoideal stable
  constructor
  · intro hagree
    let p : A →ₐ[k] Module.End k H :=
      (Algebra.ofId k (Module.End k H)).comp ((counitAlgHom k H).comp A.val)
    let q : H →ₐ[k] Module.End k H := Algebra.lmul k H
    have hrel : ∀ (h : H) (a : A) (v : H), q h (p a v) =
        ∑ i ∈ (Repr.arbitrary k h).index,
          p ⟨_, stable ((Repr.arbitrary k h).left i) a⟩
            (q ((Repr.arbitrary k h).right i) v) := by
      intro h a v
      have hp : ∀ (b : A) (w : H), p b w = counit (R := k) (b : H) • w := fun _ _ => rfl
      have hq : ∀ (x w : H), q x w = x * w := fun _ _ => rfl
      simp_rw [hp, hq, counit_adj]
      rw [mul_smul_comm]
      have hpull :
          ∑ i ∈ (Repr.arbitrary k h).index,
            (counit (R := k) ((Repr.arbitrary k h).left i) * counit (R := k) (a : H)) •
              ((Repr.arbitrary k h).right i * v) =
          counit (R := k) (a : H) •
            ((∑ i ∈ (Repr.arbitrary k h).index,
              counit (R := k) ((Repr.arbitrary k h).left i) •
                (Repr.arbitrary k h).right i) * v) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, mul_smul, smul_mul_assoc]
      rw [hpull, Coalgebra.sum_counit_smul]
    have heq := hagree H p q hrel
    rw [eq_bot_iff]
    intro x hx
    have h1 := LinearMap.congr_fun (heq ⟨x, hx⟩) (1 : H)
    have hp1 : p ⟨x, hx⟩ (1 : H) = algebraMap k H (counit (R := k) x) := by
      change counit (R := k) x • (1 : H) = algebraMap k H (counit (R := k) x)
      rw [Algebra.algebraMap_eq_smul_one]
    have hq1 : q x (1 : H) = x := by
      change x * (1 : H) = x
      exact mul_one x
    rw [hp1, hq1] at h1
    rw [Algebra.mem_bot]
    exact ⟨counit (R := k) x, h1⟩
  · intro hAbot V _ _ p q _ a
    have ha : (a : H) ∈ (⊥ : Subalgebra k H) := hAbot ▸ a.2
    rw [Algebra.mem_bot] at ha
    rcases ha with ⟨c, hc⟩
    have ha_eq : a = algebraMap k A c := Subtype.ext hc.symm
    rw [ha_eq]
    simp [AlgHom.commutes]

end OMA_mo_419265

theorem OMA.solution : type_of% @OMA.S_mo_419265.main := OMA_mo_419265.main_proof
