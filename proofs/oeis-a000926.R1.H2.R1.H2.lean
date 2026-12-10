import OMAReductions.R_oeis_a000926_R1_H2_R1

-- Step oeis-a000926.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a000926.R1.H2.R1
-- Credit: @para1lel

open OMA.S_oeis_a000926

-- Once a and b are chosen, the equation n = ab + (a+b)c determines c.
private def represents (n a b : ℕ) : Bool :=
  let c := (n - a * b) / (a + b)
  decide (0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + c * a)

private def certified (n : ℕ) : Bool :=
  if n ∈ knownIdoneal ∨ n % 3 = 2 ∨ n % 4 = 3 ∨ n % 5 = 4 ∨ n % 5 = 1 then true
  else (List.range 15).any fun a => (List.range 15).any fun b => represents n a b

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem certified_range : (List.range 900).all (fun i => certified (101 + i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000926_R1_H2_R1.H2 := by
  intro n hlo hhi hknown h3 h4 h54 h51 hn
  have hi : n - 101 ∈ List.range 900 := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp certified_range (n - 101) hi
  rw [show 101 + (n - 101) = n by omega] at hc
  have heligible : ¬ (n ∈ knownIdoneal ∨ n % 3 = 2 ∨ n % 4 = 3 ∨ n % 5 = 4 ∨ n % 5 = 1) := by
    rintro (h | h | h | h | h)
    · exact hknown h
    · exact h3 ⟨h, by omega⟩
    · exact h4 ⟨h, by omega⟩
    · exact h54 ⟨h, by omega⟩
    · exact h51 ⟨h, by omega⟩
  rw [certified, if_neg heligible] at hc
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hc
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
  exact hn.2 ⟨a, b, (n - a * b) / (a + b), of_decide_eq_true hb⟩

