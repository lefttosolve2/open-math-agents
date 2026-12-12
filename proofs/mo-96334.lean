import OMAStatements.S_mo_96334
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic



namespace D7Egypt96334

def integerCount (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun k : Fin n => Finset.range (k.val + 2)).filter
    (fun b : Fin n → ℕ => ∑ k : Fin n, b k * (60 / (k.val + 1)) = 60)).card

-- Keep the finite kernel scan synchronous before elaborating the soundness bridge.
def checked : (List.range 6).map (fun i => integerCount (i + 1)) = [1, 2, 3, 5, 6, 13] := by
  decide +kernel

lemma divisor {n : ℕ} (hn : n ≤ 6) (k : Fin n) : k.val + 1 ∣ 60 := by
  have hk : k.val ≤ 5 := by omega
  interval_cases h : k.val <;> norm_num

lemma sum_condition {n : ℕ} (hn : n ≤ 6) (b : Fin n → ℕ) :
    (∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1) = 1) ↔
      ∑ k : Fin n, b k * (60 / (k.val + 1)) = 60 := by
  have hw : ((∑ k : Fin n, b k * (60 / (k.val + 1)) : ℕ) : ℚ) =
      60 * ∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_mul, Nat.cast_div_charZero (divisor hn k)]
    push_cast
    ring
  constructor
  · intro h
    have hc : ((∑ k : Fin n, b k * (60 / (k.val + 1)) : ℕ) : ℚ) = 60 := by
      rw [hw, h]
      norm_num
    exact_mod_cast hc
  · intro h
    rw [h] at hw
    linarith

lemma equal_counts {n : ℕ} (hn : n ≤ 6) : OMA.S_mo_96334.egyptCount n = integerCount n := by
  classical
  unfold OMA.S_mo_96334.egyptCount integerCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro b _
  exact sum_condition hn b

theorem whole : (List.range 6).map (fun i => OMA.S_mo_96334.egyptCount (i + 1)) =
    [1, 2, 3, 5, 6, 13] := by
  calc
    _ = (List.range 6).map (fun i => integerCount (i + 1)) := by
      apply List.map_congr_left
      intro i hi
      apply equal_counts
      have := List.mem_range.mp hi
      omega
    _ = _ := checked

end D7Egypt96334


theorem OMA.solution : type_of% @OMA.S_mo_96334.main := D7Egypt96334.whole
