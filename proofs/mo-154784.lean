import OMAStatements.S_mo_154784
import Mathlib

open Set Filter
open scoped Topology

namespace OMA.X_mo_154784

private theorem eventually_constant_of_int_range (f : ℝ → ℝ) (t : ℝ)
    (hf : ContinuousAt f t) (h : ∀ s, ∃ i : ℤ, f s = i) :
    f =ᶠ[𝓝 t] fun _ => f t := by
  obtain ⟨i, hi⟩ := h t
  have hn : ∀ᶠ s in 𝓝 t, dist (f s) (f t) < 1 :=
    (Metric.tendsto_nhds.mp hf) 1 zero_lt_one
  filter_upwards [hn] with s hs
  obtain ⟨j, hj⟩ := h s
  rw [Real.dist_eq, hi, hj, abs_lt] at hs
  have h₁ : i - 1 < j := by
    exact_mod_cast (show (i : ℝ) - 1 < (j : ℝ) by linarith [hs.1])
  have h₂ : j < i + 1 := by
    exact_mod_cast (show (j : ℝ) < (i : ℝ) + 1 by linarith [hs.2])
  rw [hi, hj, show j = i by omega]

end OMA.X_mo_154784

open OMA.X_mo_154784 in
theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  classical
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  let c := Real.pi * ℏ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hagree (α β : ι) (t : ℝ) (x : L) (ha : x ∈ Λ α) (hb : x ∈ Λ β) :
      deriv (fun s => S α s x) t = deriv (fun s => S β s x) t := by
    let f : ℝ → ℝ := fun s => (S α s x - S β s x) / c
    have hf : ContinuousAt f t :=
      (((hS α x ha t).continuousAt).sub ((hS β x hb t).continuousAt)).div_const c
    have hInt (s : ℝ) : ∃ i : ℤ, f s = i := by
      obtain ⟨k, hk⟩ := hBS α β s x ha hb
      refine ⟨m α β s x + 4*k, ?_⟩
      dsimp [f]
      rw [div_eq_iff hc.ne', hk]
      push_cast
      dsimp [c]
      ring
    have hlocal : (fun s => S α s x - S β s x) =ᶠ[𝓝 t]
        fun _ => c * f t := by
      filter_upwards [eventually_constant_of_int_range f t hf hInt] with s hs
      rw [← hs]
      dsimp [f]
      field_simp
    have hzero :=
      ((hasDerivAt_const t (c * f t)).congr_of_eventuallyEq hlocal).deriv
    have hder := ((hS α x ha t).hasDerivAt.sub (hS β x hb t).hasDerivAt).deriv
    change deriv (fun s => S α s x - S β s x) t = _ at hder
    rw [hzero] at hder
    exact sub_eq_zero.mp hder.symm
  have hpoint (x : L) : ∃ α, x ∈ Λ α := Set.mem_iUnion.mp (hΛcover ▸ Set.mem_univ x)
  choose α hα using hpoint
  let F (t : ℝ) (x : L) := deriv (fun s => S (α x) s x) t
  have hF (β : ι) (t : ℝ) (x : L) (hx : x ∈ Λ β) :
      F t x = deriv (fun s => S β s x) t := hagree (α x) β t x (hα x) hx
  refine ⟨F, ?_, ?_⟩
  · intro β t x hx
    rw [hF β t x hx]
    exact (hS β x hx t).hasDerivAt
  · intro hcontinuous
    rw [continuous_iff_continuousAt]
    intro p
    let β := α p.2
    have hmem : p ∈ (univ : Set ℝ) ×ˢ Λ β := ⟨mem_univ _, hα p.2⟩
    have hn := (isOpen_univ.prod (hΛopen β)).mem_nhds hmem
    apply ((hcontinuous β p hmem).continuousAt hn).congr
    filter_upwards [hn] with q hq
    exact (hF β q.1 q.2 hq.2).symm
