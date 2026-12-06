import OMAStatements.S_mo_501482
import Mathlib

/-!
# Proof for mo-501482: Pointwise adjointability from the cone point does not imply limit adjointability

Uses the finite poset witness `f (a, b) = ((a, b), a && b)` from `Bool × Bool` to
`(Bool × Bool) × Bool`. It is monotone and left adjointable along each projection
(`Prod.fst` and `Prod.snd`) separately, since on `(b, false)` and `(false, b)` the third
coordinate is `false`. However, the square over `id` (`Prod.fst ∘ f = id`) fails
left adjointability because the unique left adjoints send `(true, true)` to `(true, true)`
and `((true, true), false)`, whereas `f (true, true) = ((true, true), true)`.
-/

open OMA.S_mo_501482

/-- Proof of `OMA.S_mo_501482.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun x => (x, x.1 && x.2), ?_, ?_, ?_, ?_⟩
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨h1, h2⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all
  · refine ⟨rfl, fun b => (b, false), fun b => ((b, false), false), ?_, ?_, ?_⟩
    · intro b ⟨a1, a2⟩
      simp [Prod.le_def]
    · intro b ⟨⟨a1, a2⟩, c⟩
      simp [Prod.le_def]
    · funext b
      simp
  · refine ⟨rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
    · intro b ⟨a1, a2⟩
      simp [Prod.le_def]
    · intro b ⟨⟨a1, a2⟩, c⟩
      simp [Prod.le_def]
    · funext b
      simp
  · rintro ⟨_, l, r, hl, hr, hmate⟩
    have hl_ge : (true, true) ≤ l (true, true) := (hl (true, true) (l (true, true))).mp le_rfl
    have hl_le : l (true, true) ≤ (true, true) := (hl (true, true) (true, true)).mpr le_rfl
    have hl_eq : l (true, true) = (true, true) := le_antisymm hl_le hl_ge
    have hr_le : r (true, true) ≤ ((true, true), false) :=
      (hr (true, true) ((true, true), false)).mpr le_rfl
    have hr2 : (r (true, true)).2 = false := by
      have hle : (r (true, true)).2 ≤ false := hr_le.2
      cases hval : (r (true, true)).2 with
      | false => rfl
      | true =>
        rw [hval] at hle
        exact False.elim ((by decide : ¬ (true ≤ false)) hle)
    have h2 := congrArg (fun u : (Bool × Bool) × Bool => u.2) (congrFun hmate (true, true))
    simp [hl_eq, hr2] at h2
