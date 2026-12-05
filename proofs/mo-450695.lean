import OMAStatements.S_mo_450695
import Mathlib
open OMA.S_mo_450695 Set Filter Topology
private def C (x u w : P) : P := (0,-3*x.2*det u w)
private theorem conn : Connection C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold C det
    fun_prop
  all_goals intros; ext <;> simp [C,det] <;> ring
private theorem geoC : Geo C := by
  intro p s
  refine ⟨fun t => p + t • s, fun _ => s, by simp, rfl, fun t => ⟨?_, ?_⟩⟩
  · simpa using (((hasDerivAt_id t).smul_const s).const_add p)
  · convert (hasDerivAt_const t s) using 1 <;> ext <;> simp [C,det,mul_comm]
private abbrev E := P × P × P
private def F (z : E) : E := (z.2.1,z.2.2,(0,3*z.1.2*det z.2.1 z.2.2))
private noncomputable def q (t : ℝ) := (1-t)⁻¹
private noncomputable def sol (t : ℝ) : E := ((t,q t),(1,q t^2),(0,2*q t^3))
private theorem dsol {t : ℝ} (ht : t < 1) : HasDerivAt sol (F (sol t)) t := by
  have hn : 1-t ≠ 0 := by linarith
  have hd : HasDerivAt (fun y : ℝ => 1-y) (-1) t := (hasDerivAt_id t).const_sub 1
  have dq : HasDerivAt q (q t^2) t := (hd.inv hn).congr_deriv (by simp [q, inv_pow])
  apply (((hasDerivAt_id t).prodMk dq).prodMk (((hasDerivAt_const t (1:ℝ)).prodMk (dq.pow 2)).prodMk ((hasDerivAt_const t (0:ℝ)).prodMk ((dq.pow 3).const_mul 2)))).congr_deriv
  ext <;> simp [F,sol,det] <;> ring
private theorem agree (g : ℝ → E) (dg : ∀ t, HasDerivAt g (F (g t)) t) (h0 : g 0 = sol 0) : ∀ t < 1, g t = sol t := by
  let U := {t : ℝ | t < 1 ∧ g t = sol t}
  have loc {x : ℝ} (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, g y = sol y := by
    have hs : ContDiff ℝ 1 F := by unfold F det; fun_prop
    obtain ⟨K,S,hS,hK⟩ := hs.contDiffAt.exists_lipschitzOnWith (x := g x)
    apply ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => S) (K := K) (Eventually.of_forall fun _ => hK) _ _ hx.2
    · filter_upwards [(dg x).continuousAt hS] with t ht using ⟨dg t, ht⟩
    · have hh : S ∈ 𝓝 (sol x) := hx.2 ▸ hS
      filter_upwards [(dsol hx.1).continuousAt hh, gt_mem_nhds hx.1] with t ht ht' using ⟨dsol ht',ht⟩
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => (gt_mem_nhds hx.1).and (loc hx)
  have hsub : closure U ∩ Iio 1 ⊆ U := by
    intro y hy
    haveI : NeBot (𝓝[U] y) := mem_closure_iff_nhdsWithin_neBot.mp hy.1
    have he : g =ᶠ[𝓝[U] y] sol := by filter_upwards [self_mem_nhdsWithin (a := y) (s := U)] with z hz using hz.2
    exact ⟨hy.2,tendsto_nhds_unique ((dg y).continuousAt.continuousWithinAt) (((dsol hy.2).continuousAt.continuousWithinAt : ContinuousWithinAt sol U y).tendsto.congr' he.symm)⟩
  have hU : Iio (1:ℝ) ⊆ U := by
    apply isPreconnected_Iio.subset_of_closure_inter_subset ho
    · exact ⟨0, by norm_num, by exact ⟨by norm_num,h0⟩⟩
    · exact hsub
  intro t ht
  exact (hU ht).2
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450695.main) := by
  intro h
  obtain ⟨x,u,w,hx,hu,hw,H⟩ := h C conn geoC (0,1) (1,1) (0,2) (1,0) (0,1) (0,0) (by norm_num [det])
  let g := fun t => (x t,u t,w t)
  have dg (t : ℝ) : HasDerivAt g (F (g t)) t := by
    have ⟨_,h1,h2,h3⟩ := H t
    convert h1.prodMk (h2.prodMk h3) using 1 <;> ext <;> simp [g,F,C,det,mul_comm] <;> ring
  have eqg := agree g dg (by simp [g,sol,q,hx,hu,hw])
  let k := fun t : ℝ => (1-t)*(x t).2
  have hc : Continuous k := by
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
    exact (continuous_const.sub continuous_id).mul (continuous_snd.comp (continuous_fst.comp hg))
  have hh : Iio (1:ℝ) ⊆ {t | k t = 1} := by
    intro t ht
    change t < 1 at ht
    have hcoord := congrArg (fun z : E => z.1.2) (eqg t ht)
    change (1-t)*(x t).2 = 1
    change (x t).2 = (1-t)⁻¹ at hcoord
    rw [hcoord,mul_inv_cancel₀ (by linarith)]
  have hz := closure_minimal hh (isClosed_eq hc continuous_const)
  have bad : (1:ℝ) ∈ closure (Iio (1:ℝ)) := by simp [closure_Iio]
  have hh1 : k 1 = 1 := hz bad
  norm_num [k] at hh1
