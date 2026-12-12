import OMAReductions.R_oeis_a078611_R2_H1_R1

namespace OMA.Sol_oeis_a078611_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C301 : ∀ p : ℕ, 301 ≤ p → p ≤ 800 → p % 4 = 1 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | refine absurd x0 ?_ <;> decide
    | refine absurd x1 ?_ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ p : ℕ, 801 ≤ p → p ≤ 1300 → p % 4 = 1 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | refine absurd x0 ?_ <;> decide
    | refine absurd x1 ?_ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ p : ℕ, 1301 ≤ p → p ≤ 1800 → p % 4 = 1 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | refine absurd x0 ?_ <;> decide
    | refine absurd x1 ?_ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1801 : ∀ p : ℕ, 1801 ≤ p → p ≤ 2300 → p % 4 = 1 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | refine absurd x0 ?_ <;> decide
    | refine absurd x1 ?_ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2301 : ∀ p : ℕ, 2301 ≤ p → p ≤ 2800 → p % 4 = 1 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | refine absurd x0 ?_ <;> decide
    | refine absurd x1 ?_ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2801 : ∀ p : ℕ, 2801 ≤ p → p ≤ 3000 → p % 4 = 1 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p h1 h2 x0 x1 x2
  interval_cases p <;> first
    | refine absurd x0 ?_ <;> decide
    | refine absurd x1 ?_ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨18, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨24, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨30, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨36, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨42, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨48, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨54, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨60, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨66, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨72, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨78, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨84, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨90, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨102, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨108, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨114, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨150, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨180, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> done

end OMA.Sol_oeis_a078611_R2_H1_R1_H1

open OMA.Sol_oeis_a078611_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1.H1 := by
  intro p h1 h2 x0 x1 x2
  by_cases c301 : p ≤ 800
  · exact C301 p (by omega) c301 x0 x1 x2
  by_cases c801 : p ≤ 1300
  · exact C801 p (by omega) c801 x0 x1 x2
  by_cases c1301 : p ≤ 1800
  · exact C1301 p (by omega) c1301 x0 x1 x2
  by_cases c1801 : p ≤ 2300
  · exact C1801 p (by omega) c1801 x0 x1 x2
  by_cases c2301 : p ≤ 2800
  · exact C2301 p (by omega) c2301 x0 x1 x2
  exact C2801 p (by omega) h2 x0 x1 x2
