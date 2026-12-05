import OMAReductions.R_oeis_a195378_R1

open OMA.S_oeis_a195378

namespace OMA.PandigitalFib

def allDigits (n : ℕ) : Bool :=
  (List.range 10).all (fun d => (Nat.digits 10 n).contains d)

theorem allDigits_eq (n : ℕ) : allDigits n = true ↔ IsPandigital n := by
  simp [allDigits, IsPandigital]

end OMA.PandigitalFib

open OMA.PandigitalFib in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a195378_R1.H1 := by
  classical
  unfold OMA.R_oeis_a195378_R1.H1 Nat.count
  have eqTest (n : ℕ) : decide (IsTerm n) = allDigits (Nat.fib n) := by
    apply Bool.eq_iff_iff.mpr
    rw [allDigits_eq]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  simp only [eqTest]
  decide
