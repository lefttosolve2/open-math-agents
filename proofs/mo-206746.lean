import OMAStatements.S_mo_206746
import Mathlib

open OMA.S_mo_206746

theorem OMA.bd_apply (v : ℤ → Bool × Bool × Bool × Bool) (k : ℤ) :
    boxDiff v k = (false, (v k).1, (v k).1, xor (v k).2.1 (v k).2.2.1) := rfl

theorem OMA.part1 (p q s : ℤ) (v : ℤ → Bool × Bool × Bool × Bool) :
      (∀ k, boxDiff (boxDiff v) k = boxZero) ∧
      (∀ k, boxDiff (uShift v) k = uShift (boxDiff v) k) ∧
      (InBoxAs p q s v → InBoxAs p q s (boxDiff v)) ∧
      (InBoxAs p q s v → InBoxAs p q s (uShift v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rw [OMA.bd_apply, OMA.bd_apply]
    simp [boxZero]
  · intro k; rfl
  · intro hv k
    have h := hv k
    rw [OMA.bd_apply]
    generalize v k = x at h ⊢
    obtain ⟨a, b, c, e⟩ := x
    cases a <;> cases b <;> cases c <;> cases e <;> simp at h ⊢ <;> omega
  · intro hv k
    have h := hv (k - 1)
    simp only [uShift]
    generalize v (k - 1) = x at h ⊢
    obtain ⟨a, b, c, e⟩ := x
    cases a <;> cases b <;> cases c <;> cases e <;> simp at h ⊢ <;> omega

theorem OMA.part2a (p q s : ℤ) (hne : s ≠ q - p) (v : ℤ → Bool × Bool × Bool × Bool)
    (hv : InBoxAs p q s v) (hc : ∀ k, boxDiff v k = boxZero) :
    ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = v k := by
  refine ⟨fun k => ((v k).2.1, if q - k ≤ s then (v k).2.2.2 else false,
    if q - k ≤ s then false else (v k).2.2.2, false), ?_, ?_⟩
  · intro k
    have h1 := hv k
    have h2 := hc k
    rw [OMA.bd_apply] at h2
    simp only
    generalize v k = x at h1 h2 ⊢
    obtain ⟨a, b, c, e⟩ := x
    simp [boxZero] at h2
    by_cases hq : q - k ≤ s <;>
    cases a <;> cases b <;> cases c <;> cases e <;> simp [hq] at h1 h2 ⊢ <;> omega
  · intro k
    have h2 := hc k
    rw [OMA.bd_apply] at h2 ⊢
    simp only
    generalize v k = x at h2 ⊢
    obtain ⟨a, b, c, e⟩ := x
    simp [boxZero] at h2
    by_cases hq : q - k ≤ s <;>
    cases a <;> cases b <;> cases c <;> cases e <;> simp [hq] at h2 ⊢

theorem OMA.part2b (p q s : ℤ) (hs : s = q - p) :
        InBoxAs p q s (torsionCycle p) ∧
        (∀ k, boxDiff (torsionCycle p) k = boxZero) ∧
        (¬ ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = torsionCycle p k) ∧
        (∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = uShift (torsionCycle p) k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    unfold torsionCycle
    split_ifs with h
    · simp; omega
    · simp [boxZero]
  · intro k
    rw [OMA.bd_apply]
    unfold torsionCycle
    split_ifs <;> simp [boxZero]
  · rintro ⟨w, hw, hd⟩
    have h1 := hw (p - 1)
    have h2 := hd (p - 1)
    rw [OMA.bd_apply] at h2
    simp [torsionCycle] at h2
    generalize w (p - 1) = x at h1 h2
    obtain ⟨a, b, c, e⟩ := x
    cases b <;> cases c <;> simp at h1 h2 <;> omega
  · refine ⟨fun k => if k = p then (false, false, true, false) else boxZero, ?_, ?_⟩
    · intro k
      simp only
      split_ifs with h
      · simp; omega
      · simp [boxZero]
    · intro k
      rw [OMA.bd_apply]
      simp only [uShift, torsionCycle]
      by_cases h : k = p
      · subst h; simp
      · have h' : ¬ (k - 1 = p - 1) := by omega
        simp [h, h', boxZero]

theorem OMA.solution : type_of% @OMA.S_mo_206746.main := by
  refine ⟨fun p q s v => OMA.part1 p q s v, fun p q s => ⟨fun h => OMA.part2a p q s h,
    fun h => OMA.part2b p q s h⟩, ?_, ?_⟩
  · intro s x
    refine ⟨?_, ?_⟩
    · intro hx k hk
      have := hx (k - 1) hk
      omega
    · intro h k
      have := h (k + 1)
      simpa [uShift] using this
  · refine ⟨?_, OMA.part2b (-1) 1 2 (by norm_num), OMA.part2b 1 (-1) (-2) (by norm_num)⟩
    intro v1 v2 h1 c1 h2 c2
    exact ⟨OMA.part2a 1 (-1) 0 (by norm_num) v1 h1 c1, OMA.part2a (-1) 1 0 (by norm_num) v2 h2 c2⟩
