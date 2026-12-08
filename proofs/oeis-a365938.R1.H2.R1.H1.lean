import OMAReductions.R_oeis_a365938_R1_H2_R1

-- Step oeis-a365938.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365938.R1.H2.R1
-- Credit: @Asynonymous
-- H1 := ∀ k : ℕ, 128 < k → k ≤ 1024 → G k 1 = 1

namespace OMA.GilbreathWindow

open OMA.R_oeis_a365938_R1_H2_R1
open OMA.S_oeis_a365938

private def nxt (r : List ℕ) : List ℕ :=
  r.zipWith (fun a b => if a ≤ b then b - a else a - b) r.tail

private def start : List ℕ := (List.range 1026).map (fun i => Nat.totient (i + 1))

private def run : ℕ → List ℕ → List ℕ
  | 0, r => r
  | n + 1, r => nxt (run n r)

private def cols : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, r => r.getD 1 0 :: cols n (nxt r)

private lemma run_nxt_comm (t : ℕ) (r : List ℕ) :
    run t (nxt r) = nxt (run t r) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih]

private lemma run_eq_fold (t : ℕ) (r : List ℕ) :
    run t r = (List.range t).foldl (fun acc _ => nxt acc) r := by
  induction t generalizing r with
  | zero => simp [run]
  | succ t ih =>
      rw [run, ih, List.range_succ, List.foldl_append]
      rfl

private lemma cols_length (n : ℕ) (r : List ℕ) : (cols n r).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [cols, ih]

private lemma cols_get (n t : ℕ) (ht : t < n) (r : List ℕ) :
    (cols n r)[t]? = some ((run t r).getD 1 0) := by
  induction n generalizing t r with
  | zero => omega
  | succ n ih =>
      cases t with
      | zero => simp [cols, run]
      | succ t =>
          have ht' : t < n := by omega
          have hrun : run (t + 1) r = nxt (run t r) := rfl
          rw [hrun]
          simp only [cols, List.getElem?_cons_succ, ih t ht' (nxt r), run_nxt_comm]

private lemma run_row_eq (t : ℕ) (ht : t ≤ 1024) :
    (run t start).getD 1 0 = G t 1 := by
  have hfold := run_eq_fold t start
  have hget := fold_get? 1026 t (by omega) 1 (by omega)
  have hstart : (List.range 1026).map (fun i => Nat.totient (i + 1)) = start := rfl
  rw [hstart] at hget
  unfold nxt at hfold
  rw [← hfold] at hget
  calc
    (run t start).getD 1 0 = ((run t start)[1]?).getD 0 := by simp [List.getD]
    _ = (some (G t 1)).getD 0 := by rw [hget]
    _ = G t 1 := rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
private lemma cols_all : (cols 1025 start).all (fun x => x == 1) = true := by
  decide

end OMA.GilbreathWindow

theorem OMA.solution : OMA.R_oeis_a365938_R1_H2_R1.H1 := by
  intro k hk1 hk2
  have hmem : (OMA.GilbreathWindow.cols 1025 OMA.GilbreathWindow.start)[k]? = some 1 := by
    have hall := OMA.GilbreathWindow.cols_all
    rw [List.all_eq_true] at hall
    have hidx : k < (OMA.GilbreathWindow.cols 1025 OMA.GilbreathWindow.start).length := by
      rw [OMA.GilbreathWindow.cols_length]; omega
    have hx := hall ((OMA.GilbreathWindow.cols 1025 OMA.GilbreathWindow.start)[k]'(by omega))
      (List.getElem_mem _)
    have hx1 : (OMA.GilbreathWindow.cols 1025 OMA.GilbreathWindow.start)[k]'(by omega) = 1 := by
      simpa using hx
    rw [List.getElem?_eq_getElem hidx]
    simp [hx1]
  have hget := OMA.GilbreathWindow.cols_get 1025 k (by omega) OMA.GilbreathWindow.start
  rw [hmem] at hget
  injection hget with h
  rw [← OMA.GilbreathWindow.run_row_eq k hk2]
  exact h.symm
