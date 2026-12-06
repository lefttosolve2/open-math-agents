import OMAStatements.S_mo_283297
import Mathlib
open OMA.S_mo_283297 Set
private lemma uniq {e a m : ℝ} {f g : ℝ → E} (hf : Sol e a m f) (hg : Sol e a m g) (h : f 0 = g 0) : EqOn f g (Icc 0 1) := by
  have hc : Continuous (fun t => field e a m t) := by
    let p := fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
    let q := fun i : Fin 4 => ContinuousLinearMap.pi ![(0 : E →L[ℝ] ℝ),0,0,p i]
    let c := ContinuousLinearMap.pi ![p 1,p 2,p 3,(0 : E →L[ℝ] ℝ)]
    have hrepr (t : ℝ) : field e a m t = c + ((1-t^2)/(2*e)+a*(1-t)/e) • q 2 + (-t/e-a/e) • q 1 + (m/e) • q 0 := by
      ext x i
      fin_cases i <;> simp [field,c,q,p,Fin.isValue]
    simp_rw [hrepr]
    fun_prop
  obtain ⟨K,hK⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).bddAbove_image (hc.norm.continuousOn)
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (K := Real.toNNReal K) (v := fun t => field e a m t)
  · intro t ht
    apply ((field e a m t).lipschitz.weaken ?_).lipschitzOnWith
    change ‖field e a m t‖₊ ≤ _
    apply NNReal.coe_le_coe.mp
    exact le_trans (hK ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) (Real.le_coe_toNNReal K)
  · exact fun t ht => (hf t ht).continuousWithinAt
  · intro t ht
    apply (hf t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with x hx hl
    exact ⟨ht.1.trans hx,hl.le⟩
  · simp
  · exact fun t ht => (hg t ht).continuousWithinAt
  · intro t ht
    apply (hg t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with x hx hl
    exact ⟨ht.1.trans hx,hl.le⟩
  · simp
  · exact h

theorem OMA.solution : type_of% @OMA.S_mo_283297.main := by
  intro e α μ he v w hv v0 hw w0
  let F := fun (a b t : ℝ) => a • v t + b • w t
  have sol (a b : ℝ) : Sol e α μ (F a b) := by
    intro t ht
    dsimp only [F]
    rw [map_add, map_smul, map_smul]
    exact ((hv t ht).const_smul a).add ((hw t ht).const_smul b)
  constructor
  · rintro ⟨z,hz,h0,h1,h2,h3,t,ht,hn⟩
    let a := z 0 2
    let b := z 0 3
    have eq := uniq hz (sol a b) (by ext i; fin_cases i <;> simp [F,a,b,v0,w0,h0,h1,Fin.isValue])
    have h := eq (show (1:ℝ) ∈ Icc 0 1 by simp)
    have A := congrFun h 2
    have B := congrFun h 3
    simp [F,h2,h3] at A B
    by_contra hd
    have ha : a = 0 := (mul_eq_zero.mp (show a * (v 1 2*w 1 3-v 1 3*w 1 2) = 0 by linear_combination w 1 2 * B - w 1 3 * A)).resolve_right hd
    have hb : b = 0 := (mul_eq_zero.mp (show b * (v 1 2*w 1 3-v 1 3*w 1 2) = 0 by linear_combination v 1 3 * A - v 1 2 * B)).resolve_right hd
    exact hn (by simpa [F,ha,hb] using eq ht)
  · intro hd
    have mk (a b : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) (A : a*v 1 2+b*w 1 2=0) (B : a*v 1 3+b*w 1 3=0) : ∃ z, Sol e α μ z ∧ z 0 0 = 0 ∧ z 0 1 = 0 ∧ z 1 2 = 0 ∧ z 1 3 = 0 ∧ ∃ t ∈ Icc (0:ℝ) 1, z t ≠ 0 := by
      refine ⟨F a b,sol a b,by simp [F,v0,w0],by simp [F,v0,w0],A,B,0,by simp,?_⟩
      intro h
      rcases hn with ha|hb
      · exact ha (by simpa [F,v0,w0] using congrFun h 2)
      · exact hb (by simpa [F,v0,w0] using congrFun h 3)
    by_cases h : w 1 2 ≠ 0 ∨ v 1 2 ≠ 0
    · apply mk (w 1 2) (-v 1 2) (by simpa using h) <;> first | solve | ring | linear_combination -hd
    · push_neg at h
      by_cases h' : w 1 3 ≠ 0 ∨ v 1 3 ≠ 0
      · apply mk (w 1 3) (-v 1 3) (by simpa using h') <;> simp [h.1,h.2] <;> ring
      · push_neg at h'
        apply mk 1 0 (by simp) <;> simp [h.2,h'.2]
