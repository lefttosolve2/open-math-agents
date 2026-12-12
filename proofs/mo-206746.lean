import OMAStatements.S_mo_206746
import Mathlib

/-!
Everything is a levelwise computation on four booleans. The differential of a level is
`(false, a, a, xor b c)`. A cycle has `a = false` and `b = c`; it is the boundary of the chain
with `a`-slot `b` and with `e` put in the `b`-slot when `q - k ≤ s`, and in the `c`-slot
otherwise, which is allowed exactly because `s ≠ q - p`. When `s = q - p`, a primitive of the
torsion cycle would need an `a`- or `b`-slot entry at level `p - 1`, which the filtration
forbids, while its `U`-shift is the boundary of the `b`-slot at level `p`. The last part is
the special case of the classification.
-/

open OMA.S_mo_206746 in
theorem OMA.solution : type_of% @OMA.S_mo_206746.main := by
  have hbd : ∀ (v : ℤ → Bool × Bool × Bool × Bool) (k : ℤ),
      boxDiff v k = (false, (v k).1, (v k).1, xor (v k).2.1 (v k).2.2.1) := by
    intro v k
    unfold boxDiff
    generalize v k = x
    obtain ⟨a, b, c, e⟩ := x
    rfl
  have hx : ∀ b c : Bool, xor b c = true → b = true ∨ c = true := by decide
  have hx0 : ∀ b c : Bool, xor b c = false → b = c := by decide
  have hxe : ∀ d e : Bool, xor (d && e) (!d && e) = e := by decide
  have tc : ∀ p k : ℤ, torsionCycle p k =
      if k = p - 1 then (false, false, false, true) else (false, false, false, false) :=
    fun _ _ => rfl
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
    constructor
    · intro hs v hv hcyc
      refine ⟨fun k => ((v k).2.1, decide (q - k ≤ s) && (v k).2.2.2,
        !decide (q - k ≤ s) && (v k).2.2.2, false), ?_, ?_⟩
      · intro k
        obtain ⟨_, h2, h3, h4⟩ := hv k
        have hc := hcyc k
        rw [hbd] at hc
        have hxk : xor (v k).2.1 (v k).2.2.1 = false := congrArg (fun t => t.2.2.2) hc
        refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => (Bool.false_ne_true hh).elim⟩
        · have hcc : (v k).2.2.1 = true := (hx0 _ _ hxk) ▸ hh
          obtain ⟨u1, _⟩ := h2 hh
          obtain ⟨u3, _⟩ := h3 hcc
          exact ⟨by omega, by omega⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
          obtain ⟨hd, he⟩ := hh
          obtain ⟨u1, _⟩ := h4 he
          exact ⟨by omega, hd⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hh
          obtain ⟨hd, he⟩ := hh
          obtain ⟨u1, u2⟩ := h4 he
          exact ⟨by omega, by omega⟩
      · intro k
        have hc := hcyc k
        rw [hbd] at hc
        have hxk : xor (v k).2.1 (v k).2.2.1 = false := congrArg (fun t => t.2.2.2) hc
        have ha : (v k).1 = false := congrArg (fun t => t.2.1) hc
        rw [hbd]
        exact Prod.ext ha.symm (Prod.ext rfl (Prod.ext (hx0 _ _ hxk) (hxe _ _)))
    · intro hs
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        rw [tc]
        by_cases hk : k = p - 1
        · rw [if_pos hk]
          exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim,
            fun h => (Bool.false_ne_true h).elim, fun _ => ⟨by omega, by omega⟩⟩
        · rw [if_neg hk]
          exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim,
            fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩
      · intro k
        rw [hbd, tc]
        split_ifs <;> rfl
      · rintro ⟨w, hw, hwd⟩
        have h1 := hwd (p - 1)
        rw [hbd, tc, if_pos rfl] at h1
        have hxk : xor (w (p - 1)).2.1 (w (p - 1)).2.2.1 = true :=
          congrArg (fun t => t.2.2.2) h1
        obtain ⟨_, h2, h3, _⟩ := hw (p - 1)
        rcases hx _ _ hxk with hb | hc
        · obtain ⟨_, u2⟩ := h2 hb
          omega
        · obtain ⟨u1, _⟩ := h3 hc
          omega
      · refine ⟨fun k => if k = p then (false, true, false, false) else (false, false, false, false),
          ?_, ?_⟩
        · intro k
          by_cases hk : k = p
          · simp only [hk, if_true]
            exact ⟨fun h => (Bool.false_ne_true h).elim, fun _ => ⟨by omega, by omega⟩,
              fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩
          · simp only [hk, if_false]
            exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim,
              fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩
        · intro k
          rw [hbd]
          simp only [uShift, tc]
          by_cases hk : k = p
          · simp only [hk, if_true]
            decide
          · have hk' : ¬ k - 1 = p - 1 := by omega
            simp only [hk, hk', if_false]
            decide
  refine ⟨?_, P2, ?_, ?_⟩
  · intro p q s v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      rw [hbd, hbd]
      simp [boxZero]
    · intro k
      simp only [uShift, hbd]
    · intro hv k
      obtain ⟨h1, h2, h3, _⟩ := hv k
      rw [hbd]
      refine ⟨fun hh => (Bool.false_ne_true hh).elim, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · obtain ⟨u1, u2⟩ := h1 hh
        exact ⟨by omega, u2⟩
      · obtain ⟨u1, u2⟩ := h1 hh
        exact ⟨u1, by omega⟩
      · rcases hx _ _ hh with hb | hc
        · obtain ⟨u1, u2⟩ := h2 hb
          exact ⟨u1, by omega⟩
        · obtain ⟨u1, u2⟩ := h3 hc
          exact ⟨by omega, u2⟩
    · intro hv k
      obtain ⟨h1, h2, h3, h4⟩ := hv (k - 1)
      refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · obtain ⟨u1, u2⟩ := h1 hh
        exact ⟨by omega, by omega⟩
      · obtain ⟨u1, u2⟩ := h2 hh
        exact ⟨by omega, by omega⟩
      · obtain ⟨u1, u2⟩ := h3 hh
        exact ⟨by omega, by omega⟩
      · obtain ⟨u1, u2⟩ := h4 hh
        exact ⟨by omega, by omega⟩
  · intro s x
    constructor
    · intro h k hk
      obtain ⟨u1, u2⟩ := h (k - 1) hk
      exact ⟨by omega, by omega⟩
    · intro h k
      have h1 : uShift x (k + 1) = false := h (k + 1)
      simp only [uShift, add_sub_cancel_right] at h1
      exact h1
  · exact ⟨fun v1 v2 h1 c1 h2 c2 =>
      ⟨(P2 1 (-1) 0).1 (by norm_num) v1 h1 c1, (P2 (-1) 1 0).1 (by norm_num) v2 h2 c2⟩,
      (P2 (-1) 1 2).2 (by norm_num), (P2 1 (-1) (-2)).2 (by norm_num)⟩
