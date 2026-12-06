import OMAStatements.S_mo_287690

/-! Finite adaptive gain-and-offset calibration over an unbounded operating range.
Source: https://mathoverflow.net/questions/287690
Statement credit: AndrewG179, PR #170164. Proof credit: @thomasharvey94. -/

open OMA.S_mo_287690

private theorem returns_unique {s g h p} (r : Returns s g h p) :
    ∀ {q}, Returns s g h q → p = q := by
  induction r with
  | done hd =>
    intro q rq
    cases rq with
    | done hq => simpa [hd] using hq
    | query hq _ => simp [hd] at hq
  | query hq _ ih =>
    intro q rq
    cases rq with
    | done hd => simp [hq] at hd
    | query hd rest =>
      rw [hq] at hd
      cases hd
      exact ih rest

private theorem common_transcript {s h p} (r : Returns s (fun y => y) h p) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ g : ℝ → ℝ, (∀ y, y ≤ t → g y = y) → Returns s g h p := by
  induction r with
  | done hd => exact ⟨0,le_rfl,fun _ _ => .done hd⟩
  | @query hist param q hd _ ih =>
    obtain ⟨t,ht,replay⟩ := ih
    refine ⟨max q t, ht.trans (le_max_right _ _), fun g hg => .query hd ?_⟩
    rw [hg q (le_max_left _ _)]
    exact replay g (fun y hy => hg y (hy.trans (le_max_right _ _)))

private noncomputable def bent (t y : ℝ) := if y ≤ t then y else (y+t)/2

theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  intro ε he ⟨step,hstep⟩
  obtain ⟨p,traceP,goodP⟩ := hstep (fun y => y)
  have identity : ErrorBound (fun y => y) 1 0 0 := by intro x _; simp
  have good := goodP 1 0 0 identity
  obtain ⟨t,ht,imitate⟩ := common_transcript traceP
  have replay := imitate (bent t) (fun y hy => if_pos hy)
  obtain ⟨p',traceQ,goodQ⟩ := hstep (bent t)
  have eq := returns_unique replay traceQ
  subst p'
  have competitor : ErrorBound (bent t) 2 0 t := by
    intro x hx
    simp only [add_zero, bent]
    split_ifs with h <;> rw [abs_le] <;> constructor <;> linarith
  let x := 4*(t+ε+1)
  have hx : 0 < x := by dsimp [x]; linarith
  have a := (abs_le.mp (good x hx))
  simp only [zero_add] at a
  have b := (goodQ 2 0 t competitor) x hx
  have high : t < p.1*x + p.2 := by dsimp [x] at *; linarith [a.2]
  rw [bent, if_neg high.not_ge] at b
  have hb := (abs_le.mp b).2
  dsimp [x] at hb a
  linarith [a.1]
