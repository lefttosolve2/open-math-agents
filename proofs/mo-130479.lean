import OMAStatements.S_mo_130479
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of mo-130479

At a local maximum `x` of `f(x) = ½ xᵀ A x` on the standard simplex, moving a small amount `ε > 0`
of mass from a vertex `i` with `x i > 0` to any vertex `j` remains feasible for `ε ∈ (0, x i)`.
Expanding `f(x + ε d)` quadratically in `ε` gives
`f(x + ε d) = f(x) + ε (nbSum G x j - nbSum G x i) + ε² f(d)`.
Local maximality forces `nbSum G x j - nbSum G x i ≤ -ε f(d)` for all sufficiently small `ε > 0`;
letting `ε → 0⁺` yields `nbSum G x j ≤ nbSum G x i`, and equality on the support follows by
antisymmetry.
-/

open scoped Topology BigOperators
open Filter Set OMA.S_mo_130479

private lemma f_perturbation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x d : Fin n → ℝ) (ε : ℝ) :
    f G (fun k => x k + ε * d k) =
      f G x + ε * (∑ a, d a * nbSum G x a) + ε ^ 2 * f G d := by
  have hnb : ∀ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * x b = nbSum G x a := by
    intro a
    simp [nbSum, Finset.sum_filter]
  have hsymm :
      ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * x a * d b =
        ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * d a * x b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [G.adj_comm b a]
    ring
  have hexp :
      ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * (x a + ε * d a) * (x b + ε * d b) =
        (∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * x a * x b) +
        ε * (∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * x a * d b) +
        ε * (∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * d a * x b) +
        ε ^ 2 * (∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * d a * d b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hlin :
      ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) * d a * x b =
        ∑ a, d a * nbSum G x a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hnb a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  unfold f
  rw [hexp, hsymm, hlin]
  ring

private lemma nbSum_le_of_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (hx : x ∈ simplex n) (hmax : IsLocalMaxOn (f G) (simplex n) x)
    {i j : Fin n} (hxi : 0 < x i) :
    nbSum G x j ≤ nbSum G x i := by
  let d : Fin n → ℝ := fun k => (if k = j then 1 else 0) - (if k = i then 1 else 0)
  let y : ℝ → Fin n → ℝ := fun ε k => x k + ε * d k
  have hy_mem : ∀ ε, 0 ≤ ε → ε ≤ x i → y ε ∈ simplex n := by
    intro ε hε0 hεi
    refine ⟨fun k => ?_, ?_⟩
    · dsimp [y, d]
      split_ifs with h1 h2 h3
      · linarith [hx.1 k]
      · linarith [hx.1 k]
      · subst h3
        linarith
      · linarith [hx.1 k]
    · simp only [y, d, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, add_zero, hx.2]
  have hy_cont : Continuous y :=
    continuous_pi fun k => continuous_const.add (continuous_id.mul continuous_const)
  have hy0 : y 0 = x := by
    ext k
    simp [y]
  have hy_tendsto : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝[simplex n] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y ?_ ?_
    · rw [← hy0]
      exact (hy_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact Filter.mem_of_superset (Ioo_mem_nhdsGT hxi) fun ε hε => hy_mem ε hε.1.le hε.2.le
  have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f G (y ε) ≤ f G x := hy_tendsto.eventually hmax
  have hsum_d : ∑ a, d a * nbSum G x a = nbSum G x j - nbSum G x i := by
    simp [d, sub_mul, Finset.sum_sub_distrib]
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nbSum G x j - nbSum G x i ≤ -(ε * f G d) := by
    filter_upwards [self_mem_nhdsWithin, hEv] with ε (hε : 0 < ε) hle
    have hpert := f_perturbation G x d ε
    rw [hsum_d] at hpert
    have h1 : ε * (nbSum G x j - nbSum G x i + ε * f G d) ≤ 0 := by
      have : f G (y ε) - f G x ≤ 0 := sub_nonpos.mpr hle
      dsimp only [y] at this
      rw [hpert] at this
      linarith
    have h2 : nbSum G x j - nbSum G x i + ε * f G d ≤ 0 :=
      nonpos_of_mul_nonpos_right h1 hε
    linarith
  have htend : Tendsto (fun ε : ℝ => -(ε * f G d)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun ε : ℝ => -(ε * f G d)) := (continuous_id.mul continuous_const).neg
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle0 : nbSum G x j - nbSum G x i ≤ 0 := ge_of_tendsto htend hbound
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_130479.main := by
  intro n G _ x hx hmax
  refine ⟨fun i j hxi => nbSum_le_of_pos G x hx hmax hxi, fun i j hxi hxj => ?_⟩
  exact le_antisymm (nbSum_le_of_pos G x hx hmax hxj) (nbSum_le_of_pos G x hx hmax hxi)
