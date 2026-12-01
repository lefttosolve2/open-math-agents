import OMAStatements.S_arxiv_2107_00216

open OMA.S_arxiv_2107_00216

private def red : Edges 4 4 := ![(0, 1), (0, 3), (1, 2), (2, 3)]
private def blue : Edges 4 4 := ![(0, 1), (0, 2), (1, 3), (2, 3)]
private def px : Fin 4 → ℝ | 1 => 3 | 3 => 1 | _ => 0
private def py : Fin 4 → ℝ | 2 => 3 | 3 => 1 | _ => 0
private def pos (i : Fin 4) : ℝ × ℝ := (px i, py i)

set_option maxHeartbeats 3000000 in
private lemma neg : innerSum 3 red blue < 0 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_00216.main) := fun h =>
  neg.not_ge <| h 4 4 4 3 (by decide) red blue (by decide) (by decide) (by decide)
    ⟨pos, fun u w he => by fin_cases u <;> fin_cases w <;> first | rfl | norm_num [pos, px, py] at he,
      fun u w z huw _ t h0 h1 he => by
        have ⟨hx, hy⟩ := Prod.mk.inj he; clear he
        fin_cases u <;> fin_cases w <;> norm_num [Fin.lt_def] at huw
        all_goals fin_cases z <;> norm_num [pos, px, py, edgePoint] at hx <;> norm_num [pos, px, py, edgePoint] at hy <;> linarith,
      fun u w x y huw hxy hne _ _ s hs0 hs1 t ht0 ht1 he => by
        have ⟨hx, hy⟩ := Prod.mk.inj he; clear he
        fin_cases u <;> fin_cases w <;> norm_num [Fin.lt_def] at huw
        all_goals fin_cases x <;> fin_cases y <;> norm_num [Fin.lt_def] at hxy <;> (dsimp at hne; norm_num [Prod.mk.injEq] at hne)
        all_goals norm_num [pos, px, py, edgePoint] at hx <;> norm_num [pos, px, py, edgePoint] at hy <;> linarith⟩
