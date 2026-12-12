import OMAStatements.S_mo_206746
import Mathlib.Data.Int.Basic

open OMA.S_mo_206746

namespace OMA.P_mo_206746

private theorem diff_apply (v : ℤ → Bool × Bool × Bool × Bool) (k : ℤ) :
    boxDiff v k = (false, (v k).1, (v k).1, xor (v k).2.1 (v k).2.2.1) := by
  unfold boxDiff
  generalize v k = x
  obtain ⟨a, b, c, e⟩ := x
  rfl

private theorem xor_false_iff (b c : Bool) : xor b c = false ↔ b = c := by
  cases b <;> cases c <;> decide

private theorem diff_properties (p q s : ℤ) (v : ℤ → Bool × Bool × Bool × Bool) :
    (∀ k, boxDiff (boxDiff v) k = boxZero) ∧
    (∀ k, boxDiff (uShift v) k = uShift (boxDiff v) k) ∧
    (InBoxAs p q s v → InBoxAs p q s (boxDiff v)) ∧
    (InBoxAs p q s v → InBoxAs p q s (uShift v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    simp [diff_apply, boxZero, xor_false_iff]
  · intro k
    simp only [diff_apply, uShift]
  · intro hv k
    rw [diff_apply]
    have ⟨hA, hB, hC, _⟩ := hv k
    refine ⟨fun h => Bool.noConfusion h, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨hi, hj⟩ := hA h
      exact ⟨by omega, hj⟩
    · intro h
      obtain ⟨hi, hj⟩ := hA h
      exact ⟨hi, by omega⟩
    · intro h
      by_cases hb : (v k).2.1 = true
      · obtain ⟨hi, hj⟩ := hB hb
        exact ⟨hi, by omega⟩
      · have hc : (v k).2.2.1 = true := by simpa [Bool.eq_false_iff.mpr hb] using h
        obtain ⟨hi, hj⟩ := hC hc
        exact ⟨by omega, hj⟩
  · intro hv k
    have ⟨hA, hB, hC, hE⟩ := hv (k - 1)
    change _ ∧ _ ∧ _ ∧ _
    simp only [uShift]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨hi, hj⟩ := hA h
      exact ⟨by omega, by omega⟩
    · intro h
      obtain ⟨hi, hj⟩ := hB h
      exact ⟨by omega, by omega⟩
    · intro h
      obtain ⟨hi, hj⟩ := hC h
      exact ⟨by omega, by omega⟩
    · intro h
      obtain ⟨hi, hj⟩ := hE h
      exact ⟨by omega, by omega⟩

theorem acyclic (p q s : ℤ) (hs : s ≠ q - p)
    (v : ℤ → Bool × Bool × Bool × Bool) (hv : InBoxAs p q s v)
    (cycle : ∀ k, boxDiff v k = boxZero) :
    ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = v k := by
  let w (k : ℤ) :=
    if q - k ≤ s then ((v k).2.1, (v k).2.2.2, false, false)
    else ((v k).2.1, false, (v k).2.2.2, false)
  have eq_bc (k : ℤ) : (v k).2.1 = (v k).2.2.1 := by
    apply (xor_false_iff _ _).mp
    simpa only [diff_apply, boxZero] using congrArg (fun z => z.2.2.2) (cycle k)
  refine ⟨w, ?_, ?_⟩
  · intro k
    have ⟨_, hB, hC, hE⟩ := hv k
    have allowA (h : (v k).2.1 = true) : p - k ≤ 0 ∧ q - k ≤ s :=
      ⟨(hC ((eq_bc k).symm.trans h)).1, (hB h).2⟩
    change ((_ = true → _) ∧ (_ = true → _) ∧ (_ = true → _) ∧ (_ = true → _))
    by_cases hq : q - k ≤ s
    · simp only [w, if_pos hq]
      refine ⟨allowA, ?_, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      exact fun h => ⟨(hE h).1, hq⟩
    · simp only [w, if_neg hq]
      refine ⟨allowA, fun h => Bool.noConfusion h, ?_, fun h => Bool.noConfusion h⟩
      intro h
      obtain ⟨hi, hj⟩ := hE h
      exact ⟨by omega, hj⟩
  · intro k
    have ha : (v k).1 = false := by
      simpa only [diff_apply, boxZero] using congrArg (fun z => z.2.1) (cycle k)
    rw [diff_apply]
    conv_rhs => change ((v k).1, (v k).2.1, (v k).2.2.1, (v k).2.2.2)
    by_cases hq : q - k ≤ s <;> simp [w, hq, ha, eq_bc k]

theorem torsion (p q s : ℤ) (hs : s = q - p) :
    InBoxAs p q s (torsionCycle p) ∧
    (∀ k, boxDiff (torsionCycle p) k = boxZero) ∧
    (¬ ∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = torsionCycle p k) ∧
    (∃ w, InBoxAs p q s w ∧ ∀ k, boxDiff w k = uShift (torsionCycle p) k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = p - 1
    · simp [torsionCycle, hk]
      omega
    · simp [torsionCycle, hk, boxZero]
  · intro k
    by_cases hk : k = p - 1 <;> simp [diff_apply, torsionCycle, hk, boxZero]
  · rintro ⟨w, hw, hd⟩
    have hB : (w (p - 1)).2.1 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := ((hw (p - 1)).2.1 h).2
      omega
    have hC : (w (p - 1)).2.2.1 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := ((hw (p - 1)).2.2.1 h).1
      omega
    simpa [diff_apply, torsionCycle, hB, hC] using hd (p - 1)
  · let w (k : ℤ) := if k = p then (false, true, false, false) else boxZero
    refine ⟨w, ?_, ?_⟩
    · intro k
      by_cases hk : k = p
      · simp [w, hk, hs, sub_self] <;> omega
      · simp [w, hk, boxZero]
    · intro k
      have heq : k - 1 = p - 1 ↔ k = p := by omega
      by_cases hk : k = p <;> simp [diff_apply, w, uShift, torsionCycle, heq, hk, boxZero]

end OMA.P_mo_206746

open OMA.P_mo_206746

theorem OMA.solution : type_of% @OMA.S_mo_206746.main := by
  refine ⟨diff_properties, fun p q s => ⟨acyclic p q s, torsion p q s⟩, ?_, ?_⟩
  · intro s x
    constructor
    · intro hx k hk
      obtain ⟨hi, hj⟩ := hx (k - 1) hk
      exact ⟨by omega, by omega⟩
    · intro hx k
      have heq : k + 1 - 1 = k := by omega
      simpa only [uShift, heq] using hx (k + 1)
  · refine ⟨?_, torsion (-1) 1 2 (by omega), torsion 1 (-1) (-2) (by omega)⟩
    intro v1 v2 h1 d1 h2 d2
    exact ⟨acyclic 1 (-1) 0 (by omega) v1 h1 d1, acyclic (-1) 1 0 (by omega) v2 h2 d2⟩
