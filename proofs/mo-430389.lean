import OMAStatements.S_mo_430389
import Mathlib

open Filter Topology
open OMA.S_mo_430389

/-- A finite pair of indices witnesses each failure of the Cauchy tail bound.
Continuity keeps this witness valid as both the point and tolerance vary. -/
theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  classical
  intro u f hu hf
  let tail (p : I × I) (n : ℕ) : Prop :=
    0 < p.2.val → ∀ m ≥ n, ∀ k ≥ n, dist (u m p.1) (u k p.1) ≤ p.2.val / 2
  have existsTail (p : I × I) : ∃ n, tail p n := by
    by_cases hpos : 0 < p.2.val
    · obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (hf p.1) (p.2.val / 4) (by positivity)
      refine ⟨n, fun _ m hm k hk => ?_⟩
      have h := dist_triangle_right (u m p.1) (u k p.1) (f p.1)
      linarith [hn m hm, hn k hk]
    · exact ⟨0, fun h => (hpos h).elim⟩
  let modulus (p : I × I) := Nat.find (existsTail p)
  refine ⟨modulus, ?_, ?_⟩
  · intro p n hn
    have hfail := Nat.find_min (existsTail p) hn
    change ¬ (0 < p.2.val → ∀ m ≥ n, ∀ k ≥ n, dist (u m p.1) (u k p.1) ≤ p.2.val / 2) at hfail
    push Not at hfail
    obtain ⟨hp, m, hm, k, hk, hdist⟩ := hfail
    have tol : Continuous (fun q : I × I => q.2.val) := continuous_subtype_val.comp continuous_snd
    have pairDist : Continuous (fun q : I × I => dist (u m q.1) (u k q.1)) :=
      ((hu m).comp continuous_fst).dist ((hu k).comp continuous_fst)
    filter_upwards [(isOpen_lt continuous_const tol).mem_nhds hp,
      (isOpen_lt (tol.div_const 2) pairDist).mem_nhds hdist] with q hq hpair
    by_contra! hsmall
    have ht := Nat.find_spec (existsTail q)
    exact (not_le_of_gt hpair) (ht hq m (le_trans hsmall hm) k (le_trans hsmall hk))
  · intro x ε hε m hm
    have ht := Nat.find_spec (existsTail (x, ε))
    have bound : dist (u m x) (f x) ≤ ε.val / 2 := by
      apply le_of_tendsto (tendsto_const_nhds.dist (hf x))
      filter_upwards [eventually_ge_atTop (modulus (x, ε))] with k hk
      exact ht hε m hm k hk
    linarith
