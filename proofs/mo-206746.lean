import OMAStatements.S_mo_206746
import Mathlib.Tactic
/-- Pointwise Bool case analysis with omega on the box inequalities; explicit primitives for cycles. -/
theorem OMA.solution : type_of% @OMA.S_mo_206746.main := by
  open OMA.S_mo_206746 in
  have P2 : ∀ p q s : ℤ,
      (s ≠ q - p →
        ∀ v, InBoxAs p q s v → (∀ k, boxDiff v k = boxZero) →
          ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = v k) ∧
      (s = q - p →
        InBoxAs p q s (torsionCycle p) ∧
        (∀ k, boxDiff (torsionCycle p) k = boxZero) ∧
        (¬ ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = torsionCycle p k) ∧
        (∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = uShift (torsionCycle p) k)) := by
    intro p q s
    refine ⟨fun hs v hv hc => ?_, fun hs => ?_⟩
    · refine ⟨fun k => if p - 1 - k ≤ 0 ∧ q - k ≤ s then ((v k).2.1, (v k).2.2.2, false, false)
        else ((v k).2.1, false, (v k).2.2.2, false), ?_, ?_⟩
      · intro k
        have h := hv k
        have h' := hc k
        rcases e : v k with ⟨a, b, c, d⟩
        rw [e] at h
        simp only [boxDiff, e, boxZero, Prod.mk.injEq] at h'
        obtain ⟨-, ha, -, hbc⟩ := h'
        subst ha
        by_cases hc1 : p - 1 - k ≤ 0 ∧ q - k ≤ s
        · simp only [hc1, and_self, if_true]
          cases b <;> cases c <;> cases d <;> simp_all <;> omega
        · simp only [hc1, if_false]
          cases b <;> cases c <;> cases d <;> simp_all <;> omega
      · intro k
        have h' := hc k
        rcases e : v k with ⟨a, b, c, d⟩
        simp only [boxDiff, e, boxZero, Prod.mk.injEq] at h'
        obtain ⟨-, ha, -, hbc⟩ := h'
        subst ha
        by_cases hc1 : p - 1 - k ≤ 0 ∧ q - k ≤ s
        · simp only [boxDiff, hc1, and_self, if_true, e]
          cases b <;> cases c <;> cases d <;> simp_all
        · simp only [boxDiff, hc1, if_false, e]
          cases b <;> cases c <;> cases d <;> simp_all
    · subst hs
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = p - 1
        · simp only [torsionCycle, hk, if_true]; simp
        · simp [torsionCycle, hk, boxZero]
      · intro k
        by_cases hk : k = p - 1 <;> simp [torsionCycle, hk, boxDiff, boxZero]
      · rintro ⟨w, hw, hd⟩
        have h1 := hd (p - 1)
        have h2 := hw (p - 1)
        rcases e : w (p - 1) with ⟨a, b, c, d⟩
        rw [e] at h2
        simp only [boxDiff, e, torsionCycle] at h1
        cases b <;> cases c <;> simp_all <;> omega
      · refine ⟨fun k => if k = p then (false, true, false, false) else boxZero, ?_, ?_⟩
        · intro k
          by_cases hk : k = p
          · simp only [hk, if_true]; simp
          · simp [hk, boxZero]
        · intro k
          simp only [uShift, torsionCycle]
          by_cases hk : k = p
          · subst hk; simp [boxDiff]
          · simp [boxDiff, hk, boxZero, show k - 1 ≠ p - 1 by omega]
  refine ⟨?_, P2, ?_, ?_⟩
  · intro p q s v
    refine ⟨?_, fun k => rfl, ?_, ?_⟩
    · intro k
      rcases e : v k with ⟨a, b, c, d⟩
      simp [boxDiff, e, boxZero]
    · intro h k
      have h := h k
      rcases e : v k with ⟨a, b, c, d⟩
      rw [e] at h
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [boxDiff] <;> omega
    · intro h k
      obtain ⟨h1, h2, h3, h4⟩ := h (k - 1)
      exact ⟨fun e => by have := h1 e; omega, fun e => by have := h2 e; omega,
        fun e => by have := h3 e; omega, fun e => by have := h4 e; omega⟩
  · intro s x
    refine ⟨fun h k hk => ?_, fun h k => ?_⟩
    · have := h (k - 1) hk
      omega
    · simpa [uShift] using h (k + 1)
  · refine ⟨fun v1 v2 h1 c1 h2 c2 =>
      ⟨(P2 1 (-1) 0).1 (by norm_num) v1 h1 c1, (P2 (-1) 1 0).1 (by norm_num) v2 h2 c2⟩,
      (P2 (-1) 1 2).2 (by norm_num), (P2 1 (-1) (-2)).2 (by norm_num)⟩
