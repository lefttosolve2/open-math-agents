import OMAStatements.S_oeis_a286938
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Matrix
open OMA.S_oeis_a286938 (rewriteWord word a)

private def sg : Fin 4 → List (Fin 4) := ![[1], [2], [3, 0], [3, 1]]
private def tg : Fin 3 → List (Fin 4) := ![[], [], [3]]
private def nt : Fin 3 → Fin 3 := ![1, 2, 0]
private def bd (tail : Fin 3) : List (Fin 4) → List Bool
  | [] => List.replicate tail.1 false
  | r :: rs => List.replicate r.1 false ++ (true :: bd tail rs)
private def gp : ℕ → List (Fin 4) × Fin 3
  | 0 => ([], 0)
  | k + 1 => let (rs, t) := gp k; (0 :: (rs.flatMap sg ++ tg t), nt t)
private def ct (r : Fin 4) (rs : List (Fin 4)) : ℤ := rs.count r
private def fl (k t : Fin 3) : ℤ := if t = k then 1 else 0
private def mat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 1, 0, 0, 0, 0; 0, 1, 0, 0, 1, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0]
private def wt : ℕ → Fin 8 → ℤ
  | 0 => ![3, 1, 2, 3, 4, 0, 1, 2]
  | k + 1 => wt k ᵥ* mat

theorem OMA.solution : type_of% @OMA.S_oeis_a286938.main := fun n hn => by
  have ba (t : Fin 3) (rs ys : List (Fin 4)) :
      bd t (rs ++ ys) = rs.flatMap (fun r => List.replicate r.1 false ++ [true]) ++ bd t ys := by
    induction rs with | nil => rfl | cons r rs ih => simp [bd, ih, List.append_assoc]
  have sb (t : Fin 3) (rs : List (Fin 4)) :
      false :: rewriteWord (bd t rs) = bd (nt t) (rs.flatMap sg ++ tg t) := by
    induction rs with
    | nil => fin_cases t <;> rfl
    | cons r rs ih => simp only [List.flatMap_cons, List.append_assoc]; rw [ba, ← ih]; fin_cases r <;> rfl
  have weq (k : ℕ) : word (k + 1) = false :: false :: true :: bd (gp k).2 (gp k).1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [word, ih, gp]; change false :: false :: true :: true :: false :: rewriteWord (bd (gp k).2 (gp k).1) = _; rw [sb]; rfl
  have cs (rs : List (Fin 4)) : ct 0 (rs.flatMap sg) = ct 2 rs ∧ ct 1 (rs.flatMap sg) = ct 0 rs + ct 3 rs ∧
      ct 2 (rs.flatMap sg) = ct 1 rs ∧ ct 3 (rs.flatMap sg) = ct 2 rs + ct 3 rs := by
    induction rs with
    | nil => decide
    | cons r rs ih => rcases ih with ⟨h0, h1, h2, h3⟩; fin_cases r <;> simp [ct, sg] at h0 h1 h2 h3 ⊢ <;> omega
  have lb (t : Fin 3) (rs : List (Fin 4)) : ((bd t rs).length : ℤ) =
      ct 0 rs + 2 * ct 1 rs + 3 * ct 2 rs + 4 * ct 3 rs + fl 1 t + 2 * fl 2 t := by
    induction rs with
    | nil => fin_cases t <;> decide
    | cons r rs ih => fin_cases r <;> simp [bd, ct] at ih ⊢ <;> omega
  let st (rs : List (Fin 4)) (t : Fin 3) : Fin 8 → ℤ := ![1, ct 0 rs, ct 1 rs, ct 2 rs, ct 3 rs, fl 0 t, fl 1 t, fl 2 t]
  have sstep (m : ℕ) : st (gp (m + 1)).1 (gp (m + 1)).2 = mat *ᵥ st (gp m).1 (gp m).2 := by
    rcases he : gp m with ⟨rs, t⟩; simp only [gp, he]
    have ⟨h0, h1, h2, h3⟩ := cs rs
    funext i; fin_cases i <;> fin_cases t <;>
      simp [st, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, tg, nt, fl, ct] at h0 h1 h2 h3 ⊢ <;> omega
  have wtd (m k : ℕ) : (a (m + k + 1) : ℤ) = wt k ⬝ᵥ st (gp m).1 (gp m).2 := by
    induction k generalizing m with
    | zero => rw [a, weq]; simp [wt, st, dotProduct, Fin.sum_univ_succ, Nat.cast_succ]; have := lb (gp m).2 (gp m).1; omega
    | succ k ih =>
      have h := ih (m + 1); rw [sstep, dotProduct_mulVec, ← wt] at h
      simpa only [show m + 1 + k + 1 = m + (k + 1) + 1 by omega] using h
  have wid : wt 5 = (2 : ℤ) • wt 4 - wt 3 + (2 : ℤ) • wt 2 - (3 : ℤ) • wt 1 + wt 0 := by decide
  by_cases he : n = 5
  · subst n; decide
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  simp; rw [wtd k 5, wtd k 4, wtd k 3, wtd k 2, wtd k 1, wtd k 0, wid]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct]; rfl
