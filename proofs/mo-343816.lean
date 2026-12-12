import OMAStatements.S_mo_343816
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_343816

/-- Invert the shifted operator BQ + c on each homogeneous piece. -/
private lemma solveShift {P : Type} [AddCommGroup P] [Module ℝ P]
    {B Q : Module.End ℝ P} {Gr : ℕ → Submodule ℝ P}
    (h : Rules B Q Gr) (n : ℕ) (p : P) (hp : p ∈ Gr n) (c : ℝ) (hc : 0 ≤ c) :
    ∃ z ∈ Gr n, B (Q z) + c • z = p := by
  induction n using Nat.strong_induction_on generalizing p c with
  | h n ih =>
    let k := 4 * (n : ℝ) + 6 + c
    have hk : 0 < k := by unfold k; positivity
    have help : ∃ z, Q z ∈ Gr n ∧ B (Q z) + k • z = B p := by
      by_cases hn : n < 2
      · exact ⟨0, by simp, by simp [h.base n hn p hp]⟩
      have e : n - 2 + 2 = n := by omega
      have hp' : p ∈ Gr (n - 2 + 2) := by rwa [e]
      obtain ⟨z, hz, he⟩ := ih (n - 2) (by omega) (B p) (h.low _ p hp') k hk.le
      exact ⟨z, e ▸ h.raise _ z hz, he⟩
    obtain ⟨z, hz, he⟩ := help
    let v := k⁻¹ • (p - Q z)
    have hv : v ∈ Gr n := (Gr n).smul_mem _ ((Gr n).sub_mem hp hz)
    refine ⟨v, hv, ?_⟩
    have hb : B v = z := by
      unfold v
      rw [map_smul, map_sub, ← he, add_sub_cancel_left, inv_smul_smul₀ hk.ne']
    rw [h.comm n v hv, hb, add_assoc, ← add_smul]
    change Q z + k • (k⁻¹ • (p - Q z)) = p
    rw [smul_inv_smul₀ hk.ne', add_sub_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_343816.main := by
  intro P H L H₀ L₀ _ _ _ _ _ _ _ _ _ _ _ B Q Gr h S zeroQ hd T T₀ cap cut realize compat
  have lift : ∀ d, ∀ p ∈ Gr d, ∃ v, B v = 0 ∧ S v = S p := by
    intro n p hp
    by_cases hn : n < 2
    · exact ⟨p, h.base n hn p hp, rfl⟩
    have hp' : p ∈ Gr (n - 2 + 2) := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)]
    obtain ⟨z, _, he⟩ := solveShift h _ (B p) (h.low _ p hp') 0 le_rfl
    simp only [zero_smul, add_zero] at he
    exact ⟨p - Q z, by rw [map_sub, he, sub_self], by rw [map_sub, zeroQ, sub_zero]⟩
  refine ⟨lift, ?_⟩
  have sub : Submodule.span ℝ {y : L | ∃ d, ∃ p ∈ Gr d, S p = y} ≤
      LinearMap.range T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, p, hp, rfl⟩
    obtain ⟨v, hv, hs⟩ := lift d p hp
    obtain ⟨a, ha⟩ := realize v hv
    exact ⟨a, ha.trans hs⟩
  have dd : Dense (Set.range T) := hd.mono (fun _ hx => sub hx)
  have closed : IsClosed (Set.range T) := T.isometry.isClosedEmbedding.isClosed_range
  have solve : ∀ b l, cut l = T₀ b → ∃! a, T a = l ∧ cap a = b := by
    intro b l eq
    have hl : l ∈ Set.range T := by
      rw [← closed.closure_eq, dd.closure_eq]
      trivial
    obtain ⟨a, ha⟩ := hl
    exact ⟨a, ⟨ha, T₀.injective ((compat a).symm.trans ((congrArg cut ha).trans eq))⟩,
      fun a' ha' => T.injective (ha'.1.trans ha.symm)⟩
  refine ⟨solve, ?_⟩
  intro F G A R data side rim edge inner rimCap rimSide glue f g h
  rcases f with ⟨u, m⟩
  rcases h with ⟨v, n⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hu, rfl⟩
    let b := data.symm (u, g)
    have hb : data b = (u, g) := data.apply_symm_apply _
    obtain ⟨l, ⟨hl, hs⟩, ul⟩ := glue (T₀ b) v (by rw [rimCap, hb]; exact hu)
    obtain ⟨a, ⟨ha, hc⟩, ua⟩ := solve b l hl
    refine ⟨(a, m), ?_, ?_⟩
    · simp only [hc, hb, ha, hs, and_self]
    · rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hg, hv, _⟩
      have cx : cap x = b := data.injective (by rw [hb]; exact Prod.ext hx hg)
      have tx : T x = l := ul _ ⟨by rw [compat, cx], hv⟩
      exact Prod.ext (ua x ⟨tx, cx⟩) ht
  · rintro ⟨⟨a, t⟩, ⟨⟨ha, hm⟩, _, hv, hn⟩, _⟩
    change (data (cap a)).1 = u at ha
    change side (T a) = v at hv
    exact ⟨by rw [← ha, ← hv, ← rimCap, ← compat, rimSide], hm.symm.trans hn⟩
