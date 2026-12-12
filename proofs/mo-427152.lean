import OMAStatements.S_mo_427152

/-!
Original integral proof: @AndrewG179. Constant -1 witness: @caa1982, PR #151049.
Rolle's theorem gives a stronger obstruction: every smooth periodic function,
with any positive period, has a zero second derivative. Consequently neither
strictly positive nor strictly negative forcing can be a periodic second derivative.
Structural replacement: OpenAI Codex and @follperson. Source: Elio Li, MO 427152.
-/
open OMA.S_mo_427152

lemma second_deriv_zero {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : CircleSmooth L v) :
    ∃ x, deriv (deriv v) x = 0 := by
  obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hL
    (hv.1.continuous_deriv (by simp)).continuousOn
    (by simpa only [deriv_comp_add_const, zero_add] using
      (congrArg (fun f : ℝ → ℝ => deriv f 0) (funext hv.2)).symm)
  exact ⟨x, hx⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427152.main) := by
  intro h
  have smooth (c : ℝ) : CircleSmooth 1 (fun _ => c) := ⟨contDiff_const, fun _ => rfl⟩
  obtain ⟨v, hv, hd⟩ := (h 1 (by norm_num) (fun _ => 0) (fun _ => -1) (fun _ => 1)
    (smooth 0) (smooth (-1)) (smooth 1) (by intro x; norm_num)).mp
      ⟨fun _ => -1, smooth (-1), by intro x; simp⟩
  obtain ⟨x, hx⟩ := second_deriv_zero (by norm_num) hv
  simp only [hd x, one_ne_zero] at hx
