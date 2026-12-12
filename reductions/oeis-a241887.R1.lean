import OMAStatements.S_oeis_a241887

/-!
The swap indices stay in a bounded strip. In particular, the only way
an upcoming position can cease to be fresh forces its next output to be
zero. A bounded array computes the same recurrence and certifies the small
positive targets. The tail asks only for predecessor values on two parity
classes of target.
-/

namespace OMA.R_oeis_a241887_R1

open OMA.S_oeis_a241887 (a state)

private theorem state_step (i : ℕ) (x : ℤ) :
    state (i + 1) x =
      if x = (i : ℤ) then state i (state i i - state i ((i : ℤ) - 1))
      else if x = state i i - state i ((i : ℤ) - 1) then state i i
      else state i x := rfl

private theorem bounds (i : ℕ) :
    (∀ x : ℤ, -1 ≤ x → x ≤ (i : ℤ) → -1 ≤ state i x ∧ state i x ≤ (i : ℤ)) ∧
    (∀ x : ℤ, (i : ℤ) < x → state i x = x) ∧
    (state i i = i ∨ (state i i = (i : ℤ) - 1 ∧ state i ((i : ℤ) - 1) = i)) := by
  induction i with
  | zero => exact ⟨fun _ hlo hhi => ⟨hlo, hhi⟩, fun _ _ => rfl, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨hrange, hfuture, hshape⟩ := ih
    let j := state i i - state i ((i : ℤ) - 1)
    have hprev := hrange ((i : ℤ) - 1) (by omega) (by omega)
    have hcur := hrange i (by omega) le_rfl
    have hjhi : j ≤ (i : ℤ) + 1 := by dsimp only [j]; omega
    have hjlo : -1 ≤ j := by
      dsimp only [j]
      rcases hshape with h | ⟨h, h'⟩ <;> omega
    have next (x : ℤ) : state (i + 1) x =
        if x = (i : ℤ) then state i j else if x = j then state i i else state i x :=
      state_step i x
    have extend (x : ℤ) (hx : -1 ≤ x) (hx' : x ≤ (i : ℤ) + 1) :
        -1 ≤ state i x ∧ state i x ≤ (i : ℤ) + 1 := by
      by_cases h : x ≤ (i : ℤ)
      · have hs := hrange x hx h
        omega
      · rw [hfuture x (by omega)]
        exact ⟨hx, hx'⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hlo hhi
      rw [next]
      simp only [Nat.cast_succ] at hhi ⊢
      split_ifs
      · exact extend j hjlo hjhi
      · exact extend i (by omega) (by omega)
      · exact extend x hlo hhi
    · intro x hx
      rw [next, if_neg (by omega), if_neg (by omega), hfuture _ (by omega)]
    · have hn : (↑(i + 1) : ℤ) = (i : ℤ) + 1 := by omega
      rw [next, hn, if_neg (by omega)]
      by_cases h : (i : ℤ) + 1 = j
      · rw [if_pos h]
        right
        constructor
        · dsimp only [j] at h
          omega
        · rw [show (i : ℤ) + 1 - 1 = (i : ℤ) by omega, next, if_pos rfl,
            ← h, hfuture _ (by omega)]
      · rw [if_neg h, hfuture _ (by omega)]
        exact Or.inl rfl

private theorem a_succ (i : ℕ) :
    a (i + 1) = state i i - state i ((i : ℤ) - 1) + 1 := by
  simp only [a, Nat.add_sub_cancel]

/-- A positive target above one is attained exactly at a position whose
predecessor has the corresponding value deficit. -/
theorem occurrence (i : ℕ) {k : ℤ} (hk : 1 < k) :
    a (i + 1) = k ↔ state i ((i : ℤ) - 1) = (i : ℤ) + 1 - k := by
  rw [a_succ]
  rcases (bounds i).2.2 with h | ⟨h, h'⟩
  · omega
  · omega

private def initial : Array ℤ := Array.ofFn fun i : Fin 99 => (i.val : ℤ) - 1

private def value (s : Array ℤ) (x : ℤ) : ℤ :=
  if -1 ≤ x then (s[(x + 1).toNat]?).getD x else x

private def delta (s : Array ℤ) (i : ℕ) : ℤ := value s i - value s ((i : ℤ) - 1)

private def advance (s : Array ℤ) (i : ℕ) : Array ℤ :=
  let j := delta s i
  (s.setIfInBounds (j + 1).toNat (value s i)).setIfInBounds (i + 1) (value s j)

private theorem initial_value (x : ℤ) : value initial x = state 0 x := by
  change value initial x = x
  by_cases h : -1 ≤ x
  · rw [value, if_pos h]
    by_cases hx : (x + 1).toNat < 99
    · have hi : (x + 1).toNat < initial.size := by simpa [initial] using hx
      rw [Array.getElem?_eq_getElem hi]
      simp only [initial, Array.getElem_ofFn, Option.getD_some]
      omega
    · have hi : initial.size ≤ (x + 1).toNat := by simpa [initial] using Nat.le_of_not_gt hx
      simp [Array.getElem?_eq_none hi]
  · simp [value, h]

private theorem lookup_set (s : Array ℤ) (x y v : ℤ) (hy : -1 ≤ y)
    (hi : (y + 1).toNat < s.size) :
    value (s.setIfInBounds (y + 1).toNat v) x = if x = y then v else value s x := by
  by_cases h : x = y
  · subst x
    simp [value, hy, Array.getElem?_setIfInBounds_self_of_lt hi]
  · by_cases hx : -1 ≤ x
    · have hn : (y + 1).toNat ≠ (x + 1).toNat := by omega
      simp [value, h, hx, Array.getElem?_setIfInBounds_ne hn]
    · simp [value, h, hx]

private theorem advance_sound {s : Array ℤ} {i : ℕ} (h : ∀ x, value s x = state i x)
    (hs : s.size = 99) (hi : i < 97) :
    ∀ x, value (advance s i) x = state (i + 1) x := by
  intro x
  obtain ⟨hrange, _, hshape⟩ := bounds i
  have hp := hrange ((i : ℤ) - 1) (by omega) (by omega)
  have hc := hrange i (by omega) le_rfl
  have hδ : delta s i = state i i - state i ((i : ℤ) - 1) := by simp only [delta, h]
  have hlow : -1 ≤ delta s i := by
    rw [hδ]
    rcases hshape with h' | ⟨h', h''⟩ <;> omega
  have hhigh : delta s i ≤ (i : ℤ) + 1 := by omega
  have hindex : ((i : ℤ) + 1).toNat = i + 1 := by omega
  have houter := lookup_set (s.setIfInBounds (delta s i + 1).toNat (value s i)) x
    (i : ℤ) (value s (delta s i)) (by omega)
    (by rw [hindex, Array.size_setIfInBounds, hs]; omega)
  rw [hindex] at houter
  rw [advance, houter, lookup_set _ _ _ _ hlow (by omega), state_step]
  simp only [hδ, h]

private def walk : ℕ → ℕ → Array ℤ → List ℤ → Array ℤ × List ℤ
  | 0, _, s, seen => (s, seen)
  | fuel + 1, i, s, seen => walk fuel (i + 1) (advance s i) ((delta s i + 1) :: seen)

private def Correct (i : ℕ) (s : Array ℤ) : Prop :=
  (∀ x, value s x = state i x) ∧ s.size = 99

private def Attained (seen : List ℤ) : Prop := ∀ k ∈ seen, ∃ n : ℕ, 1 ≤ n ∧ a n = k

private theorem walk_sound (fuel i : ℕ) (s : Array ℤ) (seen : List ℤ)
    (hs : Correct i s) (hb : i + fuel ≤ 97) (ha : Attained seen) :
    Correct (i + fuel) (walk fuel i s seen).1 ∧ Attained (walk fuel i s seen).2 := by
  induction fuel generalizing i s seen with
  | zero => exact ⟨hs, ha⟩
  | succ fuel ih =>
    rw [walk, show i + (fuel + 1) = i + 1 + fuel by omega]
    apply ih _ _ _ ⟨advance_sound hs.1 hs.2 (by omega),
      by simp only [advance, Array.size_setIfInBounds, hs.2]⟩ (by omega)
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨i + 1, by omega, by simp only [a_succ, delta, hs.1]⟩
    · exact ha k hk

private theorem certify (fuel i : ℕ) (s next : Array ℤ) (outputs : List ℤ)
    (hs : Correct i s) (hb : i + fuel ≤ 97)
    (hc : walk fuel i s [] = (next, outputs)) : Correct (i + fuel) next ∧ Attained outputs := by
  have h := walk_sound fuel i s [] hs hb (by simp [Attained])
  rw [hc] at h
  exact h

private theorem empty_correct : Correct 0 initial := ⟨initial_value, by simp [initial]⟩

private def state0 : Array ℤ := #[
  6, 1, 5, 13, 0, 4, 14, 8, 10, 7, 12, 2, 3, 11, 9, -1, 16, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
  31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
  63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
  95, 96, 97
]
private def outputs0 : List ℤ := [17, 6, 3, 10, 10, 8, 3, 7, 0, 8, 2, 5, 0, 4, 0, 2]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem equal0 :
    walk 16 0 initial [] = (state0, outputs0) := by decide
private theorem block0 : Correct 16 state0 ∧ Attained outputs0 :=
  certify 16 0 initial state0 outputs0
    empty_correct (by decide) equal0

private def state1 : Array ℤ := #[
  15, 1, 21, 27, 19, 24, 14, 8, 10, 7, 12, 2, 29, 11, 30, -1, 28, 6, 22, 16, 0, 23, 26, 31, 20, 4, 5, 25, 13, 18, 17, 9,
  3, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
  63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
  95, 96, 97
]
private def outputs1 : List ℤ := [23, 14, 12, 16, 3, 22, 22, 5, 21, 18, 2, 21, 4, 16, 12, 0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem equal1 :
    walk 16 16 state0 [] = (state1, outputs1) := by decide
private theorem block1 : Correct 32 state1 ∧ Attained outputs1 :=
  certify 16 16 state0 state1 outputs1
    block0.1 (by decide) equal1

private def state2 : Array ℤ := #[
  41, 1, 21, 27, 19, 24, 45, 43, 10, 7, 12, 2, 29, 11, 30, 36, 28, 33, 35, 16, 0, 23, 26, 31, 20, 39, 5, 25, 13, 34, 32, 47,
  3, 46, 6, 18, 22, 44, 38, 15, 4, -1, 42, 37, 8, 40, 14, 17, 9, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
  63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
  95, 96, 97
]
private def outputs2 : List ℤ := [31, 33, 6, 37, 7, 0, 43, 37, 25, 0, 39, 15, 18, 29, 17, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem equal2 :
    walk 16 32 state1 [] = (state2, outputs2) := by decide
private theorem block2 : Correct 48 state2 ∧ Attained outputs2 :=
  certify 16 32 state1 state2 outputs2
    block1.1 (by decide) equal2

private def state3 : Array ℤ := #[
  41, 1, 21, 27, 19, 24, 45, 43, 59, 7, 60, 2, 29, 11, 30, 36, 28, 53, 35, 57, 0, 23, 54, 31, 20, 56, 5, 25, 13, 34, 55, 47,
  3, 46, 6, 18, 22, 50, 38, 15, 48, -1, 42, 58, 8, 40, 49, 17, 9, 62, 61, 44, 10, 37, 33, 26, 32, 39, 16, 52, 63, 12, 14, 4,
  51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
  95, 96, 97
]
private def outputs3 : List ℤ := [60, 49, 50, 10, 8, 43, 19, 25, 30, 22, 17, 43, 8, 37, 46, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem equal3 :
    walk 16 48 state2 [] = (state3, outputs3) := by decide
private theorem block3 : Correct 64 state3 ∧ Attained outputs3 :=
  certify 16 48 state2 state3 outputs3
    block2.1 (by decide) equal3

private def state4 : Array ℤ := #[
  41, 1, 21, 77, 19, 24, 45, 43, 59, 7, 60, 2, 29, 11, 64, 36, 28, 53, 35, 57, 0, 23, 54, 31, 20, 56, 71, 25, 67, 34, 55, 47,
  3, 70, 6, 18, 65, 50, 69, 15, 48, -1, 42, 58, 8, 66, 49, 17, 9, 62, 61, 44, 78, 37, 33, 26, 68, 39, 16, 52, 63, 73, 14, 74,
  51, 30, 22, 40, 72, 32, 79, 46, 76, 13, 12, 4, 5, 75, 27, 10, 38, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
  95, 96, 97
]
private def outputs4 : List ℤ := [70, 52, 3, 72, 72, 63, 61, 68, 26, 33, 38, 56, 28, 45, 36, 14]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem equal4 :
    walk 16 64 state3 [] = (state4, outputs4) := by decide
private theorem block4 : Correct 80 state4 ∧ Attained outputs4 :=
  certify 16 64 state3 state4 outputs4
    block3.1 (by decide) equal4

private def state5 : Array ℤ := #[
  41, 1, 91, 77, 19, 24, 45, 43, 59, 7, 83, 2, 29, 11, 64, 36, 28, 53, 93, 57, 89, 23, 54, 31, 81, 84, 71, 25, 67, 34, 85, 47,
  86, 95, 6, 18, 65, 50, 69, 15, 48, -1, 42, 80, 8, 66, 49, 17, 9, 62, 61, 44, 78, 37, 33, 26, 68, 39, 16, 52, 94, 73, 14, 82,
  51, 30, 22, 40, 72, 32, 79, 46, 92, 13, 12, 4, 5, 75, 27, 10, 38, 58, 20, 74, 60, 87, 55, 3, 56, 70, 0, 90, 21, 76, 35, 63,
  88, 96, 97
]
private def outputs5 : List ℤ := [33, 60, 18, 72, 2, 91, 20, 33, 85, 32, 30, 25, 10, 63, 24, 43]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem equal5 :
    walk 16 80 state4 [] = (state5, outputs5) := by decide
private theorem block5 : Correct 96 state5 ∧ Attained outputs5 :=
  certify 16 80 state4 state5 outputs5
    block4.1 (by decide) equal5

private def state6 : Array ℤ := #[
  41, 1, 91, 77, 19, 24, 45, 43, 59, 96, 83, 2, 29, 11, 64, 36, 28, 53, 93, 57, 89, 23, 54, 31, 81, 84, 71, 25, 67, 34, 85, 47,
  86, 95, 6, 18, 65, 50, 69, 15, 48, -1, 42, 80, 8, 66, 49, 17, 9, 62, 61, 44, 78, 37, 33, 26, 68, 39, 16, 52, 94, 73, 14, 82,
  51, 30, 22, 40, 72, 32, 79, 46, 92, 13, 12, 4, 5, 75, 27, 10, 38, 58, 20, 74, 60, 87, 55, 3, 56, 70, 0, 90, 21, 76, 35, 63,
  88, 7, 97
]
private def outputs6 : List ℤ := [9]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem equal6 :
    walk 1 96 state5 [] = (state6, outputs6) := by decide
private theorem block6 : Correct 97 state6 ∧ Attained outputs6 :=
  certify 1 96 state5 state6 outputs6
    block5.1 (by decide) equal6

private theorem append_attained {xs ys : List ℤ} (hx : Attained xs) (hy : Attained ys) :
    Attained (xs ++ ys) := by
  intro k hk
  exact (List.mem_append.mp hk).elim (hx k) (hy k)

private def checkedRange : List ℤ :=
  outputs0 ++
    outputs1 ++
    outputs2 ++
    outputs3 ++
    outputs4 ++
    outputs5 ++
    outputs6

private theorem attained_checked : Attained checkedRange := by
  unfold checkedRange
  apply append_attained block0.2
  apply append_attained block1.2
  apply append_attained block2.2
  apply append_attained block3.2
  apply append_attained block4.2
  apply append_attained block5.2
  exact block6.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ((List.range 9).all fun j => checkedRange.contains ((j : ℤ) + 2)) = true := by
  decide

theorem finite_occurrence {k : ℤ} (hk : 1 < k) (hb : k ≤ 10) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  let j := (k - 2).toNat
  have hj : j < 9 := by dsimp [j]; omega
  have he : (j : ℤ) + 2 = k := by dsimp [j]; omega
  have hm := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  rw [he] at hm
  have hm' : k ∈ checkedRange := List.contains_iff_mem.mp hm
  exact attained_checked k hm'

/-- The predecessor deficit on the remaining even targets. -/
def H1 : Prop := ∀ k : ℤ, 10 < k → k % 2 = 0 →
  ∃ i : ℕ, state i ((i : ℤ) - 1) = (i : ℤ) + 1 - k

/-- The predecessor deficit on the remaining odd targets. -/
def H2 : Prop := ∀ k : ℤ, 10 < k → k % 2 = 1 →
  ∃ i : ℕ, state i ((i : ℤ) - 1) = (i : ℤ) + 1 - k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241887.main := by
  intro h1 h2 k hk
  by_cases hb : k ≤ 10
  · exact finite_occurrence hk hb
  have he : ∃ i : ℕ, state i ((i : ℤ) - 1) = (i : ℤ) + 1 - k := by
    by_cases h : k % 2 = 0
    · exact h1 k (by omega) h
    · exact h2 k (by omega) (by omega)
  obtain ⟨i, hi⟩ := he
  exact ⟨i + 1, by omega, (occurrence i hk).mpr hi⟩

end OMA.R_oeis_a241887_R1
