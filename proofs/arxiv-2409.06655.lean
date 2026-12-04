import OMAStatements.S_arxiv_2409_06655

-- Problem: The structure of Hurwitz numbers with fixed ramification profile and varying genus
-- Upstream: formal-conjectures statements/arxiv-2409.06655.lean:0 (declaration OMA.S_arxiv_2409_06655.main)
-- Credit: @R-Dson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2409_06655

/-- Inserting `z` between `l` and `r` adds exactly the brackets of the new
ordered pairs with `z` to the pair sum. -/
lemma pairSum_insert (l r : List (ℤ × ℤ)) (z : ℤ × ℤ) :
    pairSum (l ++ z :: r) =
      pairSum (l ++ r) + (l.map (fun a => bracket a z)).sum + (r.map (bracket z)).sum := by
  induction l with
  | nil =>
    simp [pairSum]
    ring
  | cons a as ih =>
    simp [pairSum, ih, List.map_append, List.sum_append]
    ring

/-- The sum of a pointwise sum of two list functions splits. -/
lemma sum_map_add {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [ih, List.map_cons, List.sum_cons]
    ring

/-- `map` respects pointwise equality of the mapping functions. -/
lemma map_congr_pointwise {α β : Type*} (l : List α) (f g : α → β) (h : ∀ a, f a = g a) :
    l.map f = l.map g := by
  induction l with
  | nil => simp
  | cons a as ih => simp [h a, ih]

/-- Merging the adjacent pair `x :: y` into `x + y` shifts the score by exactly
the bracket `bracket x y` (Lemma 3.8, first identity; no sign assumptions
needed). -/
lemma score_merge (k : ℤ) (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    score (k + bracket x y) (l ++ (x + y) :: r) = score k (l ++ x :: y :: r) := by
  have hxy1 : (x + y).1 = x.1 + y.1 := by simp
  have hxy2 : (x + y).2 = x.2 + y.2 := by simp
  have hm : pairSum (l ++ (x + y) :: r) =
      pairSum (l ++ r) + (l.map (fun a => bracket a (x + y))).sum + (r.map (bracket (x + y))).sum :=
    pairSum_insert l r (x + y)
  have hxy2s : pairSum (l ++ x :: y :: r) =
      pairSum (l ++ r) + (l.map (fun a => bracket a x)).sum + (r.map (bracket x)).sum +
        bracket x y + (l.map (fun a => bracket a y)).sum + (r.map (bracket y)).sum := by
    have h1 : l ++ x :: y :: r = (l ++ [x]) ++ y :: r := by
      simp [List.append_assoc, List.cons_append]
    have h2 : pairSum ((l ++ [x]) ++ y :: r) =
        pairSum ((l ++ [x]) ++ r) + ((l ++ [x]).map (fun a => bracket a y)).sum +
          (r.map (bracket y)).sum :=
      pairSum_insert (l ++ [x]) r y
    have h3 : (l ++ [x]) ++ r = l ++ x :: r := by
      simp [List.append_assoc, List.cons_append]
    have h4 : pairSum (l ++ x :: r) =
        pairSum (l ++ r) + (l.map (fun a => bracket a x)).sum + (r.map (bracket x)).sum :=
      pairSum_insert l r x
    have h5 : ((l ++ [x]).map (fun a => bracket a y)).sum =
        bracket x y + (l.map (fun a => bracket a y)).sum := by
      simp [List.map_append, List.sum_cons]
      ring
    rw [h1, h2, h3, h4, h5]
    ring
  have hb1 : (l.map (fun a => bracket a (x + y))).sum =
      (l.map (fun a => bracket a x)).sum + (l.map (fun a => bracket a y)).sum := by
    have hp : ∀ a : ℤ × ℤ, bracket a (x + y) = bracket a x + bracket a y := fun a => by
      simp [bracket, hxy1, hxy2]
      ring
    rw [map_congr_pointwise l (fun a => bracket a (x + y)) (fun a => bracket a x + bracket a y) hp]
    exact sum_map_add l (fun a => bracket a x) (fun a => bracket a y)
  have hb2 : (r.map (bracket (x + y))).sum =
      (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
    have hp : ∀ b : ℤ × ℤ, bracket (x + y) b = bracket x b + bracket y b := fun b => by
      simp [bracket, hxy1, hxy2]
      ring
    rw [map_congr_pointwise r (fun b => bracket (x + y) b) (fun b => bracket x b + bracket y b) hp]
    exact sum_map_add r (fun b => bracket x b) (fun b => bracket y b)
  have hsnd : ((l ++ (x + y) :: r).map Prod.snd).sum = ((l ++ x :: y :: r).map Prod.snd).sum := by
    simp [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hxy2]
    ring
  simp only [score, hm, hxy2s, hb1, hb2, hsnd]
  ring

/-- Swapping the adjacent pair lowers the score by exactly twice the bracket
(Lemma 3.8, second identity). -/
lemma score_swap (k : ℤ) (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    score k (l ++ y :: x :: r) = score k (l ++ x :: y :: r) - 2 * bracket x y := by
  have h1 : pairSum (l ++ y :: x :: r) =
      pairSum (l ++ r) + (l.map (fun a => bracket a y)).sum + (r.map (bracket y)).sum +
        bracket y x + (l.map (fun a => bracket a x)).sum + (r.map (bracket x)).sum := by
    have h1a : l ++ y :: x :: r = (l ++ [y]) ++ x :: r := by
      simp [List.append_assoc, List.cons_append]
    have h1b : pairSum ((l ++ [y]) ++ x :: r) =
        pairSum ((l ++ [y]) ++ r) + ((l ++ [y]).map (fun a => bracket a x)).sum +
          (r.map (bracket x)).sum :=
      pairSum_insert (l ++ [y]) r x
    have h1c : (l ++ [y]) ++ r = l ++ y :: r := by
      simp [List.append_assoc, List.cons_append]
    have h1d : pairSum (l ++ y :: r) =
        pairSum (l ++ r) + (l.map (fun a => bracket a y)).sum + (r.map (bracket y)).sum :=
      pairSum_insert l r y
    have h1e : ((l ++ [y]).map (fun a => bracket a x)).sum =
        bracket y x + (l.map (fun a => bracket a x)).sum := by
      simp [List.map_append, List.sum_cons]
      ring
    rw [h1a, h1b, h1c, h1d, h1e]
    ring
  have h2 : pairSum (l ++ x :: y :: r) =
      pairSum (l ++ r) + (l.map (fun a => bracket a x)).sum + (r.map (bracket x)).sum +
        bracket x y + (l.map (fun a => bracket a y)).sum + (r.map (bracket y)).sum := by
    have h2a : l ++ x :: y :: r = (l ++ [x]) ++ y :: r := by
      simp [List.append_assoc, List.cons_append]
    have h2b : pairSum ((l ++ [x]) ++ y :: r) =
        pairSum ((l ++ [x]) ++ r) + ((l ++ [x]).map (fun a => bracket a y)).sum +
          (r.map (bracket y)).sum :=
      pairSum_insert (l ++ [x]) r y
    have h2c : (l ++ [x]) ++ r = l ++ x :: r := by
      simp [List.append_assoc, List.cons_append]
    have h2d : pairSum (l ++ x :: r) =
        pairSum (l ++ r) + (l.map (fun a => bracket a x)).sum + (r.map (bracket x)).sum :=
      pairSum_insert l r x
    have h2e : ((l ++ [x]).map (fun a => bracket a y)).sum =
        bracket x y + (l.map (fun a => bracket a y)).sum := by
      simp [List.map_append, List.sum_cons]
      ring
    rw [h2a, h2b, h2c, h2d, h2e]
    ring
  have hsnd : ((l ++ y :: x :: r).map Prod.snd).sum = ((l ++ x :: y :: r).map Prod.snd).sum := by
    simp [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  have hb : bracket y x = -bracket x y := by
    rw [bracket, bracket]
    ring
  simp only [score, h1, h2, hsnd]
  rw [hb]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy2'
  constructor
  · -- merging x y into x + y preserves the score up to the bracket shift
    exact score_merge k l r x y
  · -- passing y past x lowers the score by twice a positive integer
    use bracket x y
    constructor
    · -- the witness is positive under the sign hypotheses
      by_cases hy1z : 0 ≤ y.1
      · have hy1e : y.1 = 0 := by omega
        have hy2p : 0 < y.2 := hy2' hy1z
        have ht : bracket x y = x.1 * y.2 := by
          rw [bracket, hy1e]
          ring
        rw [ht]
        exact mul_pos hx1 hy2p
      · have hy1n : y.1 < 0 := by omega
        have hpos : 0 < -y.1 := by omega
        have h1 : 0 ≤ x.1 * y.2 := mul_nonneg (le_of_lt hx1) hy2
        have h2 : 0 < -y.1 * x.2 := mul_pos hpos hx2
        have ht : bracket x y = x.1 * y.2 + -y.1 * x.2 := by
          rw [bracket]
          ring
        rw [ht]
        exact add_pos_of_nonneg_of_pos h1 h2
    · exact score_swap k l r x y
