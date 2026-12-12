import OMAStatements.S_mo_206746
import Mathlib

-- Problem: mo-206746
-- Upstream: https://mathoverflow.net/questions/206746
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_206746

namespace OMA.Aux_mo_206746

lemma classify (p q s : ℤ) :
      (s ≠ q - p →
        ∀ v, InBoxAs p q s v → (∀ k, boxDiff v k = boxZero) →
          ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = v k) ∧
      (s = q - p →
        InBoxAs p q s (torsionCycle p) ∧
        (∀ k, boxDiff (torsionCycle p) k = boxZero) ∧
        (¬ ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = torsionCycle p k) ∧
        (∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = uShift (torsionCycle p) k)) := by
  constructor
  · intro hs v hv hd
    have hc (k : ℤ) : (v k).1 = false ∧ (v k).2.1 = (v k).2.2.1 := by
      have h := hd k
      simp [boxDiff, boxZero] at h
      refine ⟨h.1, ?_⟩
      cases hb : (v k).2.1 <;> cases he : (v k).2.2.1 <;> simp [hb, he] at h ⊢
    refine ⟨fun k => ((v k).2.1, if q - k ≤ s then (v k).2.2.2 else false,
      if q - k ≤ s then false else (v k).2.2.2, false), ?_, ?_⟩
    · intro k
      obtain ⟨_, hb, hc', he⟩ := hv k
      refine ⟨?_, ?_, ?_, by simp⟩
      · intro h
        exact ⟨(hc' ((hc k).2 ▸ h)).1, (hb h).2⟩
      · dsimp only
        split
        · intro h
          exact ⟨(he h).1, by assumption⟩
        · simp
      · dsimp only
        split
        · simp
        · intro h
          have := he h
          omega
    · intro k
      obtain ⟨ha, he⟩ := hc k
      apply Prod.ext
      · exact ha.symm
      apply Prod.ext
      · rfl
      apply Prod.ext
      · exact he
      · by_cases h : q - k ≤ s <;> simp [boxDiff, h]
  · intro hs
    subst s
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases h : k = p - 1
      · subst k
        simp [torsionCycle]
      · simp [torsionCycle, h, boxZero]
    · intro k
      by_cases h : k = p - 1 <;> simp [boxDiff, torsionCycle, h, boxZero]
    · rintro ⟨w, hw, hd⟩
      obtain ⟨_, hb, hc, _⟩ := hw (p - 1)
      have b : (w (p - 1)).2.1 = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have := hb h
        omega
      have c : (w (p - 1)).2.2.1 = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have := hc h
        omega
      have := hd (p - 1)
      simp [boxDiff, torsionCycle, b, c] at this
    · refine ⟨fun k => (false, decide (k = p), false, false), ?_, ?_⟩
      · intro k
        simp
        omega
      · intro k
        by_cases h : k = p
        · subst k
          simp [boxDiff, uShift, torsionCycle]
        · have h' : k - 1 ≠ p - 1 := by omega
          simp [boxDiff, uShift, torsionCycle, h, h', boxZero]

end OMA.Aux_mo_206746

open OMA.Aux_mo_206746

theorem OMA.solution : type_of% @OMA.S_mo_206746.main := by
  refine ⟨?_, classify, ?_, ?_, (classify (-1) 1 2).2 (by decide),
    (classify 1 (-1) (-2)).2 (by decide)⟩
  · intro p q s v
    refine ⟨fun k => ?_, fun _ => rfl, ?_, ?_⟩
    · simp [boxDiff, boxZero]
    · intro hv k
      obtain ⟨ha, hb, hc, _⟩ := hv k
      refine ⟨by simp [boxDiff], ?_, ?_, ?_⟩
      · intro h
        have := ha h
        omega
      · intro h
        have := ha h
        omega
      · intro h
        cases b : (v k).2.1 <;> cases c : (v k).2.2.1 <;>
          simp [boxDiff, b, c] at h
        · have := hc c
          omega
        · have := hb b
          omega
    · intro hv k
      obtain ⟨ha, hb, hc, he⟩ := hv (k - 1)
      exact ⟨fun h => by have := ha h; omega, fun h => by have := hb h; omega,
        fun h => by have := hc h; omega, fun h => by have := he h; omega⟩
  · intro s x
    constructor
    · intro hx k h
      have := hx (k - 1) h
      omega
    · intro hx k
      simpa [uShift] using hx (k + 1)
  · intro v w hv dv hw dw
    exact ⟨(classify 1 (-1) 0).1 (by decide) v hv dv,
      (classify (-1) 1 0).1 (by decide) w hw dw⟩
