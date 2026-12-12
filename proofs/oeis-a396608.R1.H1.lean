import OMAReductions.R_oeis_a396608_R1

/-! A finite certificate for A396608: the greedy terms `a 0, …, a 15` are
`1, 8, 16, 2, 3, 10, 4, 5, 6, 128, 32, 256, 17, 9, 18, 7`, which contain every value in `[1, 10]`.
All cells written up to step 15 lie below 68. The kernel reads the spiral cells `0, …, 67` from a
table `P` (checked step by step against `nextPosition`) and their earlier diagonal neighbours
from a table `nbT` (checked to be exactly the earlier diagonal cells). At each step it checks that
the next term is eligible and that every smaller value is zero, already used, or has two
diagonally adjacent 1-cells. -/
namespace A396608Certificate

open OMA.S_oeis_a396608 OMA.R_oeis_a396608_R1

/-- The spiral cells `0, …, 67`. -/
def P : List (ℤ × ℤ) := [(0, 0), (1, 0), (1, (-1)), (0, (-1)), ((-1), (-1)), ((-1), 0), ((-1), 1), (0, 1), (1, 1), (2, 1), (2, 0), (2, (-1)), (2, (-2)), (1, (-2)), (0, (-2)), ((-1), (-2)), ((-2), (-2)), ((-2), (-1)), ((-2), 0), ((-2), 1), ((-2), 2), ((-1), 2), (0, 2), (1, 2), (2, 2), (3, 2), (3, 1), (3, 0), (3, (-1)), (3, (-2)), (3, (-3)), (2, (-3)), (1, (-3)), (0, (-3)), ((-1), (-3)), ((-2), (-3)), ((-3), (-3)), ((-3), (-2)), ((-3), (-1)), ((-3), 0), ((-3), 1), ((-3), 2), ((-3), 3), ((-2), 3), ((-1), 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (4, 2), (4, 1), (4, 0), (4, (-1)), (4, (-2)), (4, (-3)), (4, (-4)), (3, (-4)), (2, (-4)), (1, (-4)), (0, (-4)), ((-1), (-4)), ((-2), (-4)), ((-3), (-4)), ((-4), (-4)), ((-4), (-3)), ((-4), (-2)), ((-4), (-1))]

def pos (i : ℕ) : ℤ × ℤ := P.getD i (0, 0)

theorem pos_step : ∀ i, i < 67 → nextPosition (pos i).1 (pos i).2 = pos (i + 1) := by
  decide +kernel

theorem position_eq : ∀ i, i < 68 → position i = pos i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [position_succ, ih (by omega)]
    exact pos_step i (by omega)

/-- For each cell below 68, the earlier cells diagonally adjacent to it. -/
def nbT : List (List ℕ) := [[], [], [0], [1], [0], [3], [0], [1, 5], [0], [1], [2, 8], [1], [2], [3, 11], [2, 4], [3], [4], [5, 15], [4, 6], [5], [6], [7, 19], [6, 8], [7, 9], [8], [9], [10, 24], [9, 11], [10, 12], [11], [12], [13, 29], [12, 14], [13, 15], [14, 16], [15], [16], [17, 35], [16, 18], [17, 19], [18, 20], [19], [20], [21, 41], [20, 22], [21, 23], [22, 24], [23, 25], [24], [25], [26, 48], [25, 27], [26, 28], [27, 29], [28, 30], [29], [30], [31, 55], [30, 32], [31, 33], [32, 34], [33, 35], [34, 36], [35], [36], [37, 63], [36, 38], [37, 39]]

def nb (i : ℕ) : List ℕ := nbT.getD i []

def diagB (p q : ℤ × ℤ) : Bool := (p.1 - q.1).natAbs == 1 && (p.2 - q.2).natAbs == 1

theorem diag_iff (p q : ℤ × ℤ) : DiagonallyAdjacent p q ↔ diagB p q = true := by
  simp [DiagonallyAdjacent, diagB]

theorem diag_symm {p q : ℤ × ℤ} (h : DiagonallyAdjacent p q) : DiagonallyAdjacent q p := by
  rw [diag_iff] at h ⊢
  simp only [diagB, Bool.and_eq_true, beq_iff_eq] at h ⊢
  omega

theorem diag_irrefl (p : ℤ × ℤ) : ¬ DiagonallyAdjacent p p := by
  rw [diag_iff]
  simp [diagB]

theorem nb_sound : ∀ i, i < 68 → ∀ j ∈ nb i, j < i ∧ diagB (pos i) (pos j) = true := by
  decide +kernel

theorem nb_complete : ∀ i, i < 68 → ∀ j, j < i → diagB (pos i) (pos j) = true → j ∈ nb i := by
  decide +kernel

/-- Every cell is below 68 and no earlier diagonal neighbour of a cell is in the list. -/
def clean (L : List ℕ) : Bool :=
  L.all (fun i => decide (i < 68) && (nb i).all (fun j => !L.contains j))

/-- Some cell below 68 has an earlier diagonal neighbour in the list. -/
def conflict (L : List ℕ) : Bool :=
  L.any (fun i => decide (i < 68) && (nb i).any (fun j => L.contains j))

theorem clean_spec {L : List ℕ} (h : clean L = true) :
    ∀ i ∈ L, ∀ j ∈ L, ¬ DiagonallyAdjacent (position i) (position j) := by
  have key : ∀ i ∈ L, ∀ j ∈ L, j < i → ¬ DiagonallyAdjacent (position i) (position j) := by
    intro i hi j hj hji hd
    have hc := List.all_eq_true.mp h i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hi68, hnb⟩ := hc
    rw [position_eq i hi68, position_eq j (by omega), diag_iff] at hd
    have hjL := hnb j (nb_complete i hi68 j hji hd)
    rw [List.contains_iff_mem.mpr hj] at hjL
    simp at hjL
  intro i hi j hj hd
  rcases Nat.lt_trichotomy j i with hji | rfl | hij
  · exact key i hi j hj hji hd
  · exact diag_irrefl _ hd
  · exact key j hj i hi hij (diag_symm hd)

theorem conflict_spec {L : List ℕ} (h : conflict L = true) :
    ∃ i ∈ L, ∃ j ∈ L, DiagonallyAdjacent (position i) (position j) := by
  simp only [conflict, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi, hi68, j, hj, hjL⟩ := h
  obtain ⟨hji, hd⟩ := nb_sound i hi68 j hj
  refine ⟨i, hi, j, List.contains_iff_mem.mp hjL, ?_⟩
  rw [position_eq i hi68, position_eq j (by omega), diag_iff]
  exact hd

/-- The greedy terms `a 0, …, a 15`. -/
def c (j : ℕ) : ℕ := [1, 8, 16, 2, 3, 10, 4, 5, 6, 128, 32, 256, 17, 9, 18, 7].getD j 0

/-- The 1-cells of `v` written from cell `s`. -/
def oneList (s v : ℕ) : List ℕ :=
  ((List.range (bitLength v)).filter (fun k => v.testBit (bitLength v - 1 - k))).map (s + ·)

theorem oneAt_iff (s v i : ℕ) : OneAt s v i ↔ i ∈ oneList s v := by
  unfold OneAt oneList
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl, hb⟩
    exact ⟨k, ⟨hk, hb⟩, rfl⟩
  · rintro ⟨k, ⟨hk, hb⟩, rfl⟩
    exact ⟨k, hk, rfl, hb⟩

/-- The provisional cell, the new 1-cells and the old 1-cells at step `n` for the value `v`. -/
def cells (n v : ℕ) : List ℕ :=
  (bitOffset c n + bitLength v) :: (oneList (bitOffset c n) v ++
    (List.range n).flatMap (fun j => oneList (bitOffset c j) (c j)))

theorem mem_cells (n v i : ℕ) : i ∈ cells n v ↔
    ((∃ j, j < n ∧ OneAt (bitOffset c j) (c j) i) ∨ OneAt (bitOffset c n) v i ∨
      i = bitOffset c n + bitLength v) := by
  simp only [cells, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, oneAt_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

def used (n v : ℕ) : Bool := (List.range n).any (fun j => c j == v)

def checkR (n v : ℕ) : Bool := v == 0 || used n v || conflict (cells n v)

def checkE (n v : ℕ) : Bool := v != 0 && !used n v && clean (cells n v)

theorem not_eligible {n v : ℕ} (h : checkR n v = true) : ¬ Eligible c n v := by
  intro he
  simp only [Eligible, Set.mem_ofPred_eq] at he
  obtain ⟨hv, hd, hdiag⟩ := he
  simp only [checkR, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · omega
  · simp only [used, List.any_eq_true, List.mem_range, beq_iff_eq] at h
    obtain ⟨j, hj, hjv⟩ := h
    exact hd j hj hjv
  · obtain ⟨i, hi, j, hj, hij⟩ := conflict_spec h
    exact hdiag i ((mem_cells n v i).mp hi) j ((mem_cells n v j).mp hj) hij

theorem eligible {n v : ℕ} (h : checkE n v = true) : Eligible c n v := by
  simp only [checkE, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hv, hu⟩, hc⟩ := h
  simp only [Eligible, Set.mem_ofPred_eq]
  refine ⟨by omega, ?_, ?_⟩
  · intro j hj hjv
    simp only [used, List.any_eq_false, List.mem_range, beq_iff_eq] at hu
    exact hu j hj hjv
  · intro i hi j hj
    exact clean_spec hc i ((mem_cells n v i).mpr hi) j ((mem_cells n v j).mpr hj)

set_option maxRecDepth 100000 in
theorem steps : ∀ n, 1 ≤ n → n ≤ 15 →
    checkE n (c n) = true ∧ ∀ v, v < c n → checkR n v = true := by
  intro n h1 h2
  interval_cases n <;> decide +kernel

/-- The first sixteen terms of any greedy sequence are the terms of `c`. -/
theorem agree (a : ℕ → ℕ) (ha0 : a 0 = 1)
    (hg : ∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) :
    ∀ n, n ≤ 15 → ∀ j, j ≤ n → a j = c j := by
  intro n
  induction n with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [ha0]
    rfl
  | succ n ih =>
    intro hn j hj
    rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
    · exact ih (by omega) j (by omega)
    · have hjn : j = n + 1 := by omega
      subst hjn
      have hprev : ∀ i, i < n + 1 → a i = c i := fun i hi => ih (by omega) i (by omega)
      obtain ⟨hmem, hlow⟩ := hg (n + 1) (by omega)
      obtain ⟨hE, hR⟩ := steps (n + 1) (by omega) hn
      have hle : a (n + 1) ≤ c (n + 1) :=
        hlow (eligible_congr (fun i hi => (hprev i hi).symm) (eligible hE))
      have hel : Eligible c (n + 1) (a (n + 1)) := eligible_congr hprev hmem
      by_contra hne
      exact not_eligible (hR _ (by omega)) hel

theorem result : H1 := by
  intro a ha0 hg v hv1 hv2
  have hc := agree a ha0 hg 15 le_rfl
  interval_cases v
  · exact ⟨0, hc 0 (by norm_num)⟩
  · exact ⟨3, hc 3 (by norm_num)⟩
  · exact ⟨4, hc 4 (by norm_num)⟩
  · exact ⟨6, hc 6 (by norm_num)⟩
  · exact ⟨7, hc 7 (by norm_num)⟩
  · exact ⟨8, hc 8 (by norm_num)⟩
  · exact ⟨15, hc 15 (by norm_num)⟩
  · exact ⟨1, hc 1 (by norm_num)⟩
  · exact ⟨13, hc 13 (by norm_num)⟩
  · exact ⟨5, hc 5 (by norm_num)⟩

end A396608Certificate

theorem OMA.solution : OMA.R_oeis_a396608_R1.H1 := A396608Certificate.result
