import OMAReductions.R_oeis_a084746_R1
import Mathlib

/-!
Step `oeis-a084746.R1.H1`.

Finite verification by an explicit witness table certified with `decide` over a small
`Finset.Icc`; only literal arithmetic and literal primality tests are ever evaluated.
-/

namespace OMA.A084746

open Finset Nat

def wk0 : Nat -> Nat
  | 2 => 2
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 2
  | 10 => 3
  | _ => 1

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem wok0 : ∀ m ∈ Finset.Icc 2 10,
    0 < wk0 m ∧ (m ^ wk0 m - wk0 m).Prime := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem mk0 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 10) :
    ∃ k : ℕ, 0 < k ∧ (n ^ k - k).Prime := by
  have hc := wok0 n (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)
  exact ⟨wk0 n, hc.1, hc.2⟩

end OMA.A084746

open OMA.A084746

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n h2 h10
  exact mk0 n (by omega) (by omega)
