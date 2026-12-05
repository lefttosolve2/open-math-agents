import OMAStatements.S_arxiv_2409_06655
import Mathlib

open OMA.S_arxiv_2409_06655

/-!
Lemma 3.8 of Do, He and Robertson (arXiv:2409.06655): in the Hurwitz correlator
algorithm, merging an adjacent pair leaves the score unchanged, while passing the
rightmost positive operator past its neighbour lowers it by twice a positive integer.
-/

lemma bracket_add_right (a b c : ℤ × ℤ) : bracket a (b + c) = bracket a b + bracket a c := by
  simp [bracket, Prod.fst_add, Prod.snd_add]
  ring

lemma bracket_add_left (a b c : ℤ × ℤ) : bracket (a + b) c = bracket a c + bracket b c := by
  simp [bracket, Prod.fst_add, Prod.snd_add]
  ring

lemma pairSum_append (u v : List (ℤ × ℤ)) :
    pairSum (u ++ v) = pairSum u + (u.map (fun a => (v.map (bracket a)).sum)).sum + pairSum v := by
  induction u with
  | nil => simp [pairSum]
  | cons a u' ih =>
    simp only [List.cons_append, pairSum]
    rw [ih]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    abel

lemma sum_snd_append (u v : List (ℤ × ℤ)) :
    ((u ++ v).map Prod.snd).sum = (u.map Prod.snd).sum + (v.map Prod.snd).sum := by
  simp [List.map_append, List.sum_append]

lemma sum_map_bracket_add_left (u : List (ℤ × ℤ)) (a b : ℤ × ℤ) :
    (u.map (bracket (a + b))).sum = (u.map (bracket a)).sum + (u.map (bracket b)).sum := by
  induction u with
  | nil => simp
  | cons z u' ih =>
    simp only [List.map_cons, List.sum_cons, bracket_add_left, ih]
    abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy12
  -- under the sign hypotheses the bracket of x and y is positive
  have hbr_pos : 0 < bracket x y := by
    by_cases h : y.1 < 0
    · have h1 : 0 < -y.1 * x.2 := by nlinarith
      have h2 : 0 ≤ x.1 * y.2 := by nlinarith
      simp [bracket]
      nlinarith
    · have hy10 : y.1 = 0 := by omega
      have hy2pos : 0 < y.2 := hy12 (by omega)
      simp [bracket, hy10]
      nlinarith
  -- swapping two adjacent entries only flips the sign of their bracket
  have hswap : bracket y x = -bracket x y := by
    simp [bracket]
  constructor
  · -- move 1: merging the adjacent pair (x, y) into (x + y) preserves the score
    simp only [score, sum_snd_append, pairSum_append, List.map_cons, List.sum_cons, pairSum,
      bracket_add_right, sum_map_bracket_add_left, Prod.snd_add]
    -- the two sides differ only in the association of the summands under the map binder
    have hfun1 : (fun a => bracket a x + bracket a y + (r.map (bracket a)).sum) =
        (fun a => bracket a x + (bracket a y + (r.map (bracket a)).sum)) := by
      funext a
      abel
    rw [hfun1]
    abel
  · -- move 2: swapping the pair lowers the score by twice the positive bracket
    refine ⟨bracket x y, hbr_pos, ?_⟩
    simp only [score, sum_snd_append, pairSum_append, List.map_cons, List.sum_cons, pairSum]
    rw [hswap]
    -- the two sides differ only in the order of the summands under the map binder
    have hfun : (fun a => bracket a y + (bracket a x + (r.map (bracket a)).sum)) =
        (fun a => bracket a x + (bracket a y + (r.map (bracket a)).sum)) := by
      funext a
      abel
    rw [hfun]
    omega