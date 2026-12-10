import OMAStatements.S_mo_444289
import Mathlib

/-!
Part 1: with constant degree 1 every word of length n has weight n, so a pure chain with n ≠ j is zero.
Part 2: the cycle [x, x²] (length 2, weight 3) is not a boundary: the only words of length 3 and
weight 3 are [x, x, x], whose boundary is [x², x] - [x, x²], so a coefficient comparison fails.
Part 3: when products respect the degree, the associated graded table equals the table itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_444289.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n j hnj v hv _
    have hv0 : v = 0 := by
      rw [← Finsupp.support_eq_empty]
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨h1, h2⟩ := hv w hw
      apply hnj
      rw [← h1, ← h2]
      simp
    subst hv0
    refine ⟨0, fun w hw => absurd hw (by simp), ?_⟩
    simp [OMA.S_mo_444289.bd]
  · intro hK
    have hft : OMA.S_mo_444289.cubic false true = none := rfl
    have hff : OMA.S_mo_444289.cubic false false = some true := rfl
    have hpure : OMA.S_mo_444289.pureDeg OMA.S_mo_444289.degree 2 3
        (Finsupp.single [false, true] (1 : ℚ)) := by
      intro w hw
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hw
      subst hw
      exact ⟨rfl, rfl⟩
    have hcycle : OMA.S_mo_444289.bd OMA.S_mo_444289.cubic
        (Finsupp.single [false, true] (1 : ℚ)) = 0 := by
      unfold OMA.S_mo_444289.bd
      rw [Finsupp.sum_single_index (by simp)]
      simp [OMA.S_mo_444289.bdWord, hft, OMA.S_mo_444289.push]
    obtain ⟨u, hu, hbu⟩ := hK 2 3 (by decide) _ hpure hcycle
    have hsupp : ∀ w ∈ u.support, w = [false, false, false] := by
      intro w hw
      obtain ⟨h1, h2⟩ := hu w hw
      obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h1
      revert h2
      cases a <;> cases b <;> cases c <;> simp [OMA.S_mo_444289.degree]
    have hb : OMA.S_mo_444289.bdWord OMA.S_mo_444289.cubic [false, false, false] =
        Finsupp.single [true, false] 1 - Finsupp.single [false, true] 1 := by
      simp [OMA.S_mo_444289.bdWord, hff, OMA.S_mo_444289.push]
    have hbd : OMA.S_mo_444289.bd OMA.S_mo_444289.cubic u = ∑ w ∈ u.support,
        u w • (Finsupp.single [true, false] (1 : ℚ) - Finsupp.single [false, true] 1) :=
      Finset.sum_congr rfl fun w hw => by simp only [hsupp w hw, hb]
    rw [hbd, ← Finset.sum_smul] at hbu
    have e1 := congrArg (fun φ : OMA.S_mo_444289.Chains Bool => φ [true, false]) hbu
    have e2 := congrArg (fun φ : OMA.S_mo_444289.Chains Bool => φ [false, true]) hbu
    simp at e1 e2
    linarith
  · intro B m d hd hK
    have hgr : OMA.S_mo_444289.gr m d = m := by
      funext x y
      unfold OMA.S_mo_444289.gr
      cases h : m x y with
      | none => rfl
      | some z => simp [hd x y z h]
    rwa [hgr] at hK
