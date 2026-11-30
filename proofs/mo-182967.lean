import OMAStatements.S_mo_182967

open OMA.S_mo_182967

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_182967.main := by
  intro a b c ha hb hc
  have hnonneg (n : ℕ) : 0 ≤ increment a b c n := by
    unfold increment
    positivity
  have hsum : Summable (increment a b c) := by
    have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ b) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hb)
    apply Summable.of_nonneg_of_le hnonneg _ (hs.mul_left a)
    intro n
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hlogs := Real.summable_log_one_add_of_summable hsum
  have hterm (n k : ℕ) : 0 ≤ term a b c n k := by
    unfold term
    have := hnonneg n
    positivity
  have hrow (n : ℕ) : HasSum (term a b c n) (Real.log (1 + increment a b c n)) :=
    Real.hasSum_log_one_add (hnonneg n)
  have habs : Summable (fun p : ℕ × ℕ => term a b c p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => hterm p.1 p.2)).mpr
      ⟨fun n => (hrow n).summable, by simpa only [HasSum.tsum_eq (hrow _)] using hlogs⟩
  refine ⟨habs, ?_⟩
  apply Real.hasProd_of_hasSum_log (fun n => by linarith [hnonneg n])
  convert hlogs.hasSum using 1
  have hcomm := Summable.tsum_comm (f := term a b c) habs
  calc
    (∑' k : ℕ, ∑' n : ℕ, term a b c n k) =
        ∑' n : ℕ, ∑' k : ℕ, term a b c n k := hcomm
    _ = _ := tsum_congr fun n => (hrow n).tsum_eq
