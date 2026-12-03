import OMAReductions.R_oeis_a273110_R1

theorem L1 : ∀ x y z : ℕ, (x = 0 ∨ x = y + z) → IsSquare ((x + 4 * y + 4 * z) ^ 2 + (9 * x + 3 * y + 3 * z) ^ 2) := by
  intro x y z hx
  rcases hx with rfl | rfl
  · refine ⟨5 * (y + z), ?_⟩
    ring
  · refine ⟨13 * (y + z), ?_⟩
    ring

theorem L2 : ∀ n : ℕ,
  (List.range 17).any (fun i =>
    let y := i + 1
    (List.range (y + 1)).any (fun z =>
      ([0, y + z] : List ℕ).any (fun x =>
        let b := x ^ 2 + y ^ 2 + z ^ 2
        if b + z ^ 2 ≤ n then
          (List.range (18 - z)).any (fun j => decide (n = b + (z + j) ^ 2))
        else false))) = true →
  ∃ x y z w : ℕ, (x = 0 ∨ x = y + z) ∧ 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  intro n h
  rcases List.any_eq_true.mp h with ⟨i, _, hi⟩
  rcases List.any_eq_true.mp hi with ⟨z, hzmem, hz⟩
  rcases List.any_eq_true.mp hz with ⟨x, hxmem, hx⟩
  try dsimp only at hx
  split at hx
  · rcases List.any_eq_true.mp hx with ⟨j, _, hj⟩
    have hzlt : z < (i + 1) + 1 := List.mem_range.mp hzmem
    refine ⟨x, i + 1, z, z + j, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hxmem
    · omega
    · omega
    · omega
    · exact of_decide_eq_true hj
  · simp at hx

theorem L3 : ∀ n : ℕ, 1 ≤ n → n ≤ 75 →
  (List.range 17).any (fun i =>
    let y := i + 1
    (List.range (y + 1)).any (fun z =>
      ([0, y + z] : List ℕ).any (fun x =>
        let b := x ^ 2 + y ^ 2 + z ^ 2
        if b + z ^ 2 ≤ n then
          (List.range (18 - z)).any (fun j => decide (n = b + (z + j) ^ 2))
        else false))) = true := by
  intro n hlo hhi
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 10000 in
      interval_cases n <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem L4 : ∀ n : ℕ, 76 ≤ n → n ≤ 150 →
  (List.range 17).any (fun i =>
    let y := i + 1
    (List.range (y + 1)).any (fun z =>
      ([0, y + z] : List ℕ).any (fun x =>
        let b := x ^ 2 + y ^ 2 + z ^ 2
        if b + z ^ 2 ≤ n then
          (List.range (18 - z)).any (fun j => decide (n = b + (z + j) ^ 2))
        else false))) = true := by
  intro n hlo hhi
  interval_cases n <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem L5 : ∀ n : ℕ, 151 ≤ n → n ≤ 225 →
  (List.range 17).any (fun i =>
    let y := i + 1
    (List.range (y + 1)).any (fun z =>
      ([0, y + z] : List ℕ).any (fun x =>
        let b := x ^ 2 + y ^ 2 + z ^ 2
        if b + z ^ 2 ≤ n then
          (List.range (18 - z)).any (fun j => decide (n = b + (z + j) ^ 2))
        else false))) = true := by
  intro n hlo hhi
  interval_cases n <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem L6 : ∀ n : ℕ, 226 ≤ n → n ≤ 300 →
  (List.range 17).any (fun i =>
    let y := i + 1
    (List.range (y + 1)).any (fun z =>
      ([0, y + z] : List ℕ).any (fun x =>
        let b := x ^ 2 + y ^ 2 + z ^ 2
        if b + z ^ 2 ≤ n then
          (List.range (18 - z)).any (fun j => decide (n = b + (z + j) ^ 2))
        else false))) = true := by
  intro n hlo hhi
  interval_cases n <;> rfl

theorem L7 : ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ x y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((x + 4 * y + 4 * z) ^ 2 + (9 * x + 3 * y + 3 * z) ^ 2) := by
  intro n h300 hnpos
  obtain ⟨x, y, z, w, hx, hy, hzy, hzw, hn⟩ := L2 n (by
    by_cases h75 : n ≤ 75
    · exact L3 n (by omega) h75
    by_cases h150 : n ≤ 150
    · exact L4 n (by omega) h150
    by_cases h225 : n ≤ 225
    · exact L5 n (by omega) h225
    · exact L6 n (by omega) h300)
  exact ⟨x, y, z, w, hy, hzy, hzw, hn, L1 x y z hx⟩

theorem OMA.solution : OMA.R_oeis_a273110_R1.H1 := by
  unfold OMA.R_oeis_a273110_R1.H1
  exact L7
