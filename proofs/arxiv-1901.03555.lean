import OMAStatements.S_arxiv_1901_03555

/-!
The complete local-unit sufficient condition in the revised erratum.
Source: Christian Herrmann, Direct finiteness of representable regular
rings with involution, arXiv1901.03555v8,29Nov2025, Section0 Erratum,
condition(*), https://arxiv.org/abs/1901.03555v8 ,
DOI10.48550/arXiv.1901.03555 (unrefereed preprint; no final publication
verified). The site brief names no canonical formalizer/PR.

The finite-span/nondegeneracy and regular-ring cancellation argument
and Lean code are authored here. Local invertibility on span(v) makes
rho(r) injective. Testing the adjoint kernel on span(v,w) and using the
local automorphism's surjectivity makes rho(star r) injective, without
assuming the restricted form on W is nondegenerate. Faithfulness and
regularity then supply both inverse identities. All formal hypotheses
are retained; the proper-star/global-adjoint assumptions are unused
because the stronger local agreement supplies what this proof needs.

The source explicitly retracts an earlier direct-finiteness claim. This
file proves ONLY its stated local-unit criterion; it does not prove
direct finiteness or existence of local data from a one-sided inverse.
No external target proof code, merged proof ingredient or other agent
mathematical note is used.
-/
namespace OwnLocalUnits
open OMA.S_arxiv_1901_03555

section
variable {F R V : Type*} [DivisionRing F] [StarRing F] [Ring R] [StarRing R]
    [AddCommGroup V] [Module F V]

lemma pair_zero (B : OMA.S_arxiv_1901_03555.Form F V) (x : V) : B.pair x 0=0 := by
  have h : B.pair x 0+B.pair x 0=B.pair x 0+0 := by
    simpa only [add_zero] using (B.add_right x 0 0).symm
  exact add_left_cancel h

lemma primal_kernel (B : OMA.S_arxiv_1901_03555.Form F V) (ρ : R →+* Module.End F V) (r : R)
    (hl : OMA.S_arxiv_1901_03555.LocallyInvertible B ρ r) (v : V) (hz : ρ r v=0) : v=0 := by
  let U := Submodule.span F ({v} : Set V)
  have hU : Module.Finite F U := inferInstance
  have hv : v∈U := Submodule.subset_span (Set.mem_singleton v)
  obtain ⟨W,hUW,_hW,α,αadj,_hadj,hagree⟩ := hl U hU
  let vu : U := ⟨v,hv⟩
  let vw : W := ⟨v,hUW hv⟩
  have he : (α vw : V)=0 := (hagree vu).1.trans hz
  have hα : α vw=0 := Subtype.ext he
  have hvw : vw=0 := α.injective (by simpa only [map_zero] using hα)
  exact congrArg Subtype.val hvw

lemma adjoint_kernel (B : OMA.S_arxiv_1901_03555.Form F V) (ρ : R →+* Module.End F V) (r : R)
    (hl : OMA.S_arxiv_1901_03555.LocallyInvertible B ρ r) (v : V) (hz : ρ (star r) v=0) : v=0 := by
  apply B.nondegenerate v
  intro w
  let U := Submodule.span F ({v,w} : Set V)
  have hU : Module.Finite F U :=
    Module.Finite.span_of_finite F (by simp)
  have hv : v∈U := Submodule.subset_span (by simp)
  have hw : w∈U := Submodule.subset_span (by simp)
  obtain ⟨W,hUW,_hW,α,αadj,hadj,hagree⟩ := hl U hU
  let vu : U := ⟨v,hv⟩
  let vw : W := ⟨v,hUW hv⟩
  let ww : W := ⟨w,hUW hw⟩
  have he : (αadj vw : V)=0 := (hagree vu).2.trans hz
  have hh := hadj (α.symm ww) vw
  rw [α.apply_symm_apply] at hh
  change B.pair w v=B.pair (α.symm ww : V) (αadj vw : V) at hh
  rw [he,pair_zero] at hh
  exact hh

lemma cancel_regular (ρ : R →+* Module.End F V) (hρ : Function.Injective ρ)
    (r s : R) (hi : Function.Injective (ρ r)) (he : r*s*r=r) : s*r=1 := by
  apply hρ
  apply LinearMap.ext
  intro v
  rw [map_mul,map_one]
  change ρ s (ρ r v)=v
  apply hi
  change (ρ r*ρ s*ρ r) v=ρ r v
  rw [←map_mul,←map_mul,he]
end

lemma own_root : type_of% @OMA.S_arxiv_1901_03555.main := by
  intro F R V _ _ _ _ _ _ B ρ hρ hreg _proper _adj r hl
  have hi : Function.Injective (ρ r) := by
    intro x y hxy
    have hz : ρ r (x-y)=0 := by simp only [map_sub,hxy,sub_self]
    exact sub_eq_zero.mp (primal_kernel B ρ r hl (x-y) hz)
  have hi' : Function.Injective (ρ (star r)) := by
    intro x y hxy
    have hz : ρ (star r) (x-y)=0 := by simp only [map_sub,hxy,sub_self]
    exact sub_eq_zero.mp (adjoint_kernel B ρ r hl (x-y) hz)
  obtain ⟨s,hs⟩ := hreg r
  have hsr := cancel_regular ρ hρ r s hi hs
  have hs' : star r*star s*star r=star r := by
    simpa only [star_mul,mul_assoc] using congrArg star hs
  have hstar := cancel_regular ρ hρ (star r) (star s) hi' hs'
  have hrs : r*s=1 := by simpa only [star_mul,star_star,star_one] using congrArg star hstar
  exact ⟨⟨r,s,hrs,hsr⟩,rfl⟩
end OwnLocalUnits

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := OwnLocalUnits.own_root
