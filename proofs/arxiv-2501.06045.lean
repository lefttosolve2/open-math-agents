import OMAStatements.S_arxiv_2501_06045

open TensorProduct Coalgebra
open scoped TensorProduct

namespace CoidealCriterion

theorem result : type_of% @OMA.S_arxiv_2501_06045.main := by
  classical
  intro k H C _ _ _ _ _ _ _ π _ A B coA coB
  let ε : H →ₗ[k] k := counit
  let q := π.toLinearMap
  let η : k →ₗ[k] C := (LinearMap.id : k →ₗ[k] k).smulRight (π 1)
  have hη : η 1 = π 1 := by simp [η]
  have lc (x : H) : ε.lTensor H (comul x) = x ⊗ₜ[k] 1 :=
    lTensor_counit_comul x
  have rc (x : H) : ε.rTensor H (comul x) = 1 ⊗ₜ[k] x :=
    rTensor_counit_comul x
  have left :
      (∀ x ∈ A, q.rTensor H (comul x) = π 1 ⊗ₜ[k] x) ↔
      ∀ x ∈ A, π x = ε x • π 1 := by
    constructor
    · intro h x hx
      have swap (t : H ⊗[k] H) :
          ε.lTensor C (q.rTensor H t) = q.rTensor k (ε.lTensor H t) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add u v hu hv => simp [hu,hv]
      have eq := swap (comul x)
      rw [h x hx,lc] at eq
      simpa [q] using (congrArg (TensorProduct.rid k C) eq).symm
    · intro h x hx
      obtain ⟨t,ht⟩ := coA x hx
      have agree (z : A ⊗[k] H) :
          q.rTensor H (A.subtype.rTensor H z) =
            η.rTensor H (ε.rTensor H (A.subtype.rTensor H z)) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [q,η,h a a.property]
        | add u v hu hv => simp [hu,hv]
      simpa only [ht,rc,LinearMap.rTensor_tmul,hη] using agree t
  have right :
      (∀ x ∈ B, q.lTensor H (comul x) = x ⊗ₜ[k] π 1) ↔
      ∀ x ∈ B, π x = ε x • π 1 := by
    constructor
    · intro h x hx
      have swap (t : H ⊗[k] H) :
          ε.rTensor C (q.lTensor H t) = q.lTensor k (ε.rTensor H t) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add u v hu hv => simp [hu,hv]
      have eq := swap (comul x)
      rw [h x hx,rc] at eq
      simpa [q] using (congrArg (TensorProduct.lid k C) eq).symm
    · intro h x hx
      obtain ⟨t,ht⟩ := coB x hx
      have agree (z : H ⊗[k] B) :
          q.lTensor H (B.subtype.lTensor H z) =
            η.lTensor H (ε.lTensor H (B.subtype.lTensor H z)) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [q,η,h b b.property]
        | add u v hu hv => simp [hu,hv]
      simpa only [ht,lc,LinearMap.lTensor_tmul,hη] using agree t
  have kernel (U : Submodule k H) (h1 : 1 ∈ U) :
      (∀ x ∈ U, π x = ε x • π 1) ↔ U ⊓ LinearMap.ker ε ≤ LinearMap.ker q := by
    constructor
    · intro h x hx
      change π x = 0
      rw [h x hx.1,show ε x = 0 from hx.2,zero_smul]
    · intro h x hx
      have hm : x - ε x • (1:H) ∈ U ⊓ LinearMap.ker ε := by
        exact ⟨U.sub_mem hx (U.smul_mem _ h1), by simp [LinearMap.mem_ker,ε]⟩
      have hh : π (x - ε x • (1:H)) = 0 := h hm
      simpa [sub_eq_zero] using hh
  exact ⟨left,right,fun h => left.trans (kernel A h),fun h => right.trans (kernel B h)⟩

end CoidealCriterion

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := CoidealCriterion.result
