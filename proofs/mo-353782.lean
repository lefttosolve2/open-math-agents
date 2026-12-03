import OMAStatements.S_mo_353782

namespace OMA.S_mo_353782

open Set Filter Topology

private theorem zeroDerivative {K : Set ℝ} {f : ℝ → ℝ} {x d : ℝ}
    (hx : x ∈ K) (hu : UniqueDiffWithinAt ℝ K x)
    (hf : HasDerivWithinAt f d K x) (hzero : f =ᶠ[𝓝[K] x] fun _ => 0) :
    d = 0 :=
  hu.eq_deriv K hf ((hasDerivWithinAt_const x K (0 : ℝ)).congr_of_eventuallyEq_of_mem hzero hx)

end OMA.S_mo_353782

open Set Filter Topology OMA.S_mo_353782

theorem OMA.solution : type_of% @OMA.S_mo_353782.main := by
  intro ι K φ ψ V hacc hloc hsum hder hsupp
  classical
  constructor
  · intro x hx
    obtain ⟨s, U, hU, hxU, hoff⟩ := hloc x hx
    have hnear : ∀ᶠ y in 𝓝[K] x, y ∈ U ∩ K :=
      inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hxU)) self_mem_nhdsWithin
    have hzero (i : ι) (hi : i ∉ s) : ψ i x = 0 :=
      zeroDerivative hx (hacc x hx).uniqueDiffWithinAt (hder i x hx)
        (hnear.mono fun y hy => hoff i hi y hy)
    have hpart : (fun y => ∑ i ∈ s, φ i y) =ᶠ[𝓝[K] x] fun _ => 1 := by
      filter_upwards [hnear] with y hy
      exact (tsum_eq_sum (fun i hi => hoff i hi y hy)).symm.trans (hsum y hy.2)
    have hdiff : HasDerivWithinAt (fun y => ∑ i ∈ s, φ i y) (∑ i ∈ s, ψ i x) K x :=
      HasDerivWithinAt.fun_sum (fun i _ => hder i x hx)
    rw [tsum_eq_sum hzero]
    exact (hacc x hx).uniqueDiffWithinAt.eq_deriv K hdiff
      ((hasDerivWithinAt_const x K (1 : ℝ)).congr_of_eventuallyEq_of_mem hpart hx)
  · intro i x hx
    apply hsupp i
    refine ⟨?_, hx.2⟩
    apply closure_minimal _ isClosed_closure hx.1
    intro y hy
    by_contra! hyout
    have hnear : ∀ᶠ z in 𝓝[K] y, z ∈ (closure (K ∩ Function.support (φ i)))ᶜ ∩ K :=
      inter_mem (nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hyout))
        self_mem_nhdsWithin
    have hyzero : ψ i y = 0 :=
      zeroDerivative hy.1 (hacc y hy.1).uniqueDiffWithinAt (hder i y hy.1)
        (hnear.mono fun z hz => by
          by_contra hne
          exact hz.1 (subset_closure ⟨hz.2, hne⟩))
    exact hy.2 hyzero
