import OMAStatements.S_mo_455347
/-
Solved by AI. Setup by James Russo.
-/

open OMA.S_mo_455347

namespace Prodway455347P

theorem crosscut_iff {n : ℕ} (b : Board n) (i j : ℕ) : Crosscut b i j ↔
    (cell b i j = some .black ∧ cell b (i + 1) (j + 1) = some .black ∧
      cell b i (j + 1) = some .white ∧ cell b (i + 1) j = some .white) ∨
    (cell b i j = some .white ∧ cell b (i + 1) (j + 1) = some .white ∧
      cell b i (j + 1) = some .black ∧ cell b (i + 1) j = some .black) := by
  constructor
  · rintro ⟨s, h⟩
    cases s
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨.black, h⟩
    · exact ⟨.white, h⟩

instance instCrosscut {n : ℕ} (b : Board n) (i j : ℕ) : Decidable (Crosscut b i j) :=
  decidable_of_iff _ (crosscut_iff b i j).symm

instance instInArea (i j r c : ℕ) : Decidable (InArea i j r c) := by
  unfold InArea; infer_instance

theorem exists_area_iff (r c : ℕ) (P : ℕ → ℕ → Prop) :
    (∃ i j, InArea i j r c ∧ P i j) ↔
      (P r c ∨ (0 < c ∧ P r (c - 1))) ∨ (0 < r ∧ (P (r - 1) c ∨ (0 < c ∧ P (r - 1) (c - 1)))) := by
  constructor
  · rintro ⟨i, j, ⟨hi | hi, hj | hj⟩, h⟩ <;> subst hi hj
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨by omega, by simpa using h⟩)
    · exact Or.inr ⟨by omega, Or.inl (by simpa using h)⟩
    · exact Or.inr ⟨by omega, Or.inr ⟨by omega, by simpa using h⟩⟩
  · rintro ((h | ⟨_, h⟩) | ⟨_, h | ⟨_, h⟩⟩)
    · exact ⟨r, c, ⟨Or.inl rfl, Or.inl rfl⟩, h⟩
    · exact ⟨r, c - 1, ⟨Or.inl rfl, Or.inr (by omega)⟩, h⟩
    · exact ⟨r - 1, c, ⟨Or.inr (by omega), Or.inl rfl⟩, h⟩
    · exact ⟨r - 1, c - 1, ⟨Or.inr (by omega), Or.inr (by omega)⟩, h⟩

instance instInCrosscut {n : ℕ} (b : Board n) (r c : ℕ) : Decidable (InCrosscut b r c) :=
  decidable_of_iff _ (exists_area_iff r c (fun i j => Crosscut b i j)).symm

instance instShareCrosscut {n : ℕ} (b : Board n) (r c r' c' : ℕ) :
    Decidable (ShareCrosscut b r c r' c') :=
  decidable_of_iff _ (exists_area_iff r c (fun i j => InArea i j r' c' ∧ Crosscut b i j)).symm

instance instAdjacent (r c r' c' : ℕ) : Decidable (Adjacent r c r' c') := by
  unfold Adjacent; infer_instance

instance instCaptured {n : ℕ} (b : Board n) (s : Stone) (r c : ℕ) (i j : Fin n) :
    Decidable (Captured b s r c i j) := by
  unfold Captured; infer_instance

instance instLegal {n : ℕ} (late : Bool) (P : Pos n) (m : Move) (b' : Board n) :
    Decidable (Legal late P m b') := by
  cases m <;> (unfold Legal; infer_instance)

def NoEdgeStones {n : ℕ} (b : Board n) : Prop :=
  ∀ i j : Fin n, (i.val = 0 → b i j ≠ some .black) ∧ (j.val = 0 → b i j ≠ some .white)

instance instNoEdgeStones {n : ℕ} (b : Board n) : Decidable (NoEdgeStones b) := by
  unfold NoEdgeStones; infer_instance

theorem not_gameOver {n : ℕ} {P : Pos n} (h : NoEdgeStones P.board) : ¬ GameOver P := by
  rintro (⟨⟨r, c⟩, y, hx, he, -⟩ | ⟨⟨r, c⟩, y, hx, he, -⟩)
  · simp only [Edge1] at he
    subst he
    unfold cell at hx
    split_ifs at hx with hb
    exact (h ⟨0, hb.1⟩ ⟨c, hb.2⟩).1 rfl hx
  · simp only [Edge1] at he
    subst he
    unfold cell at hx
    split_ifs at hx with hb
    exact (h ⟨r, hb.1⟩ ⟨0, hb.2⟩).2 rfl hx

def checkStep {n : ℕ} (late : Bool) (P : Pos n) (m : Move) (Q : Pos n) : Bool :=
  decide (NoEdgeStones P.board) && decide (Legal late P m Q.board) &&
    decide (Q.toMove = P.toMove.other)

theorem checkStep_sound {n : ℕ} {late : Bool} {P Q : Pos n} {m : Move}
    (h : checkStep late P m Q = true) : Step late P Q := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨b', t⟩ := Q
  simp only at h3 h2
  subst h3
  exact Step.move P m b' (not_gameOver h1) h2

def moves : List Move := [
  .place 1 0, .place 1 2, .place 1 4, .place 2 1, .place 2 3,
  .place 2 4, .place 2 5, .place 3 2, .place 3 0, .place 3 4,
  .place 3 1, .place 4 1, .place 4 3, .place 4 2, .place 4 4,
  .place 4 5, .place 5 0, .place 5 4, .place 5 2, .place 5 5,
  .push 1 2 1 3, .push 1 2 2 2, .push 5 4 5 3, .push 2 5 3 5, .push 4 1 4 2,
  .push 5 4 4 4, .push 2 5 2 4, .push 4 1 3 1
  ]

def boards : List (List (List ℕ)) := [

  [[0,0,0,0,0,0,0], [1,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [0,0,2,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,0,2,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,0,2,0,2,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,0,1,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,2,1,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,2,1,1,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,2,1,1,2,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,2,1,1,2,0], [1,0,0,0,0,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,2,1,1,2,0], [1,0,0,0,2,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,2,1,1,2,0], [1,0,1,0,2,0,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,0,1,2,1,0], [1,1,2,0,2,0,0], [0,2,2,1,1,2,0], [1,0,1,0,2,2,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,1,2,1,0,0], [0,2,0,1,0,1,0], [1,1,2,0,2,0,0], [0,2,2,1,1,2,0], [1,0,1,0,2,2,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,2,1,0,0], [0,2,1,1,0,1,0], [1,0,2,0,2,0,0], [0,2,2,1,1,2,0], [1,0,1,0,2,2,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,2,1,0,0], [0,2,1,1,0,1,0], [1,0,2,0,2,0,0], [0,2,0,1,1,2,0], [1,0,1,2,1,2,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,2,1,0,0], [0,2,1,1,0,2,0], [1,0,2,0,2,1,0], [0,2,0,1,0,2,0], [1,0,1,2,1,2,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,2,1,0,0], [0,2,1,1,0,2,0], [1,0,2,0,2,1,0], [0,1,2,1,0,2,0], [1,0,1,0,1,2,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,2,1,0,0], [0,2,1,1,0,2,0], [1,0,2,0,2,0,0], [0,1,2,1,1,2,0], [1,0,1,0,2,2,0], [0,0,0,0,0,0,0]],

  [[0,0,0,0,0,0,0], [1,0,2,0,1,0,0], [0,2,1,1,2,1,0], [1,0,2,0,2,0,0], [0,1,2,1,1,2,0], [1,0,1,0,2,2,0], [0,0,0,0,0,0,0]]
  ]

def ofRows (rows : List (List ℕ)) : Board 7 := fun i j =>
  match (rows.getD i.val []).getD j.val 0 with
  | 1 => some .black
  | 2 => some .white
  | _ => none

def posAt (k : ℕ) : Pos 7 :=
  if k = 0 then start 7
  else ⟨ofRows (boards.getD (k - 1) []), if k % 2 = 0 then .black else .white⟩

def moveAt (k : ℕ) : Move := moves.getD k (.place 0 0)

def next (k : ℕ) : ℕ := if k + 1 < 28 then k + 1 else 20

def allChecks : Bool :=
  (List.range 28).all fun k =>
    checkStep false (posAt k) (moveAt k) (posAt (next k)) &&
      checkStep true (posAt k) (moveAt k) (posAt (next k))

theorem allChecks_eq : allChecks = true := by decide +kernel

def idx (k : ℕ) : ℕ := if k < 20 then k else 20 + (k - 20) % 8

theorem idx_lt (k : ℕ) : idx k < 28 := by
  unfold idx; split_ifs <;> omega

theorem idx_succ (k : ℕ) : idx (k + 1) = next (idx k) := by
  unfold idx next; split_ifs <;> omega

theorem idx_period (k : ℕ) (hk : 20 ≤ k) : idx (k + 8) = idx k := by
  unfold idx; split_ifs <;> omega

def play (k : ℕ) : Pos 7 := posAt (idx k)

theorem play_step (late : Bool) (k : ℕ) : Step late (play k) (play (k + 1)) := by
  have h := List.all_eq_true.mp allChecks_eq (idx k) (List.mem_range.mpr (idx_lt k))
  simp only [Bool.and_eq_true] at h
  apply checkStep_sound (m := moveAt (idx k))
  show checkStep late (posAt (idx k)) (moveAt (idx k)) (posAt (idx (k + 1))) = true
  rw [idx_succ]
  cases late
  · exact h.1
  · exact h.2

end Prodway455347P

theorem OMA.solution : type_of% @OMA.S_mo_455347.main := by
  intro late
  refine ⟨7, by norm_num, Prodway455347P.play, rfl, Prodway455347P.play_step late, 8, 20,
    by norm_num, fun k hk => ?_⟩
  simp only [Prodway455347P.play, Prodway455347P.idx_period k hk]
