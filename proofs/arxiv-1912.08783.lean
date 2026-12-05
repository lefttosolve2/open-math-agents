import OMAStatements.S_arxiv_1912_08783

open Coalgebra HopfAlgebra WithConv LinearMap OMA.S_arxiv_1912_08783
open scoped Coalgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08783.main := by
  intro k H _ _ _ z
  let l : H →ₗ[k] H := mulLeft k z
  let r : H →ₗ[k] H := mulRight k z
  let i : WithConv (H →ₗ[k] H) := toConv LinearMap.id
  let s : WithConv (H →ₗ[k] H) := toConv (antipode k)
  let c : WithConv (H →ₗ[k] H) := toConv (l.comp (1 : WithConv (H →ₗ[k] H)).ofConv)
  have hc (h : H) : c h = (counit (R := k) h) • z := by
    change z * (1 : WithConv (H →ₗ[k] H)) h = _
    rw [convOne_apply,Algebra.smul_def]
    exact (Algebra.commutes _ _).symm
  have hv (f g : WithConv (H →ₗ[k] H)) (h : H) :
      (toConv (l.comp f.ofConv) * g) h = z * (f*g) h := by
    rw [(ℛ k h).convMul_apply,(ℛ k h).convMul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change (z * f _) * g _ = _
    rw [mul_assoc]
  constructor
  · intro h
    have hh : toConv r * s = c := by
      ext x
      exact (h x).trans (hc x).symm
    have hr : toConv r = c * i := by
      rw [← hh, mul_assoc, show s*i = 1 from antipode_mul_id,mul_one]
    apply Set.mem_center_iff.mpr
    refine ⟨?_,fun b c => (mul_assoc z b c).symm,fun a b => mul_assoc a b z⟩
    intro x
    symm
    have he := congrArg (fun f : WithConv (H →ₗ[k] H) => f x) hr
    change x*z = (c*i) x at he
    rwa [hv,one_mul] at he
  · intro h x
    have hr : toConv r = toConv (l.comp i.ofConv) := by
      ext y
      exact ((Set.mem_center_iff.mp h).comm y).symm
    change (toConv r*s) x = _
    rw [hr,hv,show i*s = 1 from id_mul_antipode,convOne_apply,Algebra.smul_def]
    exact (Algebra.commutes _ _).symm
