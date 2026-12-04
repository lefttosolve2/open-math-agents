import OMAStatements.S_mo_154784
import Mathlib

open Set Filter
open scoped Topology

private lemma latticeLoc (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ) (t : ℝ) (hf : ContinuousAt f t)
    (hv : ∀ s, ∃ z : ℤ, f s = c * z) : HasDerivAt f 0 t := by
  apply (hasDerivAt_const t (f t)).congr_of_eventuallyEq
  filter_upwards [hf (Metric.ball_mem_nhds (f t) hc)] with s hs
  obtain ⟨a, ha⟩ := hv s
  obtain ⟨b, hb⟩ := hv t
  change f s = f t
  change f s ∈ Metric.ball (f t) c at hs
  rw [Metric.mem_ball, Real.dist_eq, ha, hb, ← mul_sub, abs_mul, abs_of_pos hc] at hs
  have h : |(a : ℝ) - b| < 1 := by nlinarith
  obtain ⟨h1,h2⟩ := abs_lt.mp h
  have h3 : -1 < a-b := by exact_mod_cast h1
  have h4 : a-b < 1 := by exact_mod_cast h2
  rw [ha,hb, show a = b by omega]

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  classical
  intro L ι _ ℏ hℏ Λ hopen hcover S hS m hBS
  have hex (x : L) : ∃ α, x ∈ Λ α := Set.mem_iUnion.mp (by rw [hcover]; trivial)
  choose i hi using hex
  let F := fun t x => deriv (fun s => S (i x) s x) t
  have hd (α) (t) (x) (ha : x ∈ Λ α) : HasDerivAt (fun s => S α s x) (F t x) t := by
    have d1 := (hS α x ha t).hasDerivAt
    have d2 := (hS (i x) x (hi x) t).hasDerivAt
    have d0 := latticeLoc (Real.pi * ℏ / 2) (by positivity) (fun s => S α s x - S (i x) s x) t (d1.continuousAt.sub d2.continuousAt) (by
      intro s
      obtain ⟨k,hk⟩ := hBS α (i x) s x ha (hi x)
      refine ⟨m α (i x) s x + 4*k, ?_⟩
      grind)
    have he := sub_eq_zero.mp ((d1.sub d2).unique d0)
    grind
  refine ⟨F,hd,?_⟩
  intro hc
  apply continuous_iff_continuousAt.mpr
  intro p
  let U : Set (ℝ × L) := univ ×ˢ Λ (i p.2)
  have hu : IsOpen U := isOpen_univ.prod (hopen _)
  have hp : p ∈ U := ⟨trivial,hi _⟩
  apply ContinuousOn.continuousAt (s := U) _ (hu.mem_nhds hp)
  apply (hc (i p.2)).congr
  intro q hq
  exact (hd (i p.2) q.1 q.2 hq.2).deriv.symm
