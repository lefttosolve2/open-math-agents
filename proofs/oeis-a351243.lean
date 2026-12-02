import OMAStatements.S_oeis_a351243

open OMA.S_oeis_a351243

/-- An overapproximation of the balanced-ternary term test. The fuel
bounds the number of low trits examined. -/
private def passes : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, x => x == 1 || (x % 3 != 0 && passes n ((x + 1) / 3))

private theorem passes_of_term {x : ℤ} (h : Term x) (n : ℕ) : passes n x = true := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h with
    | one => simp [passes]
    | @step x hx d =>
      cases d
      · simp only [if_false, Bool.false_eq_true, passes]
        have hd : (3 * x + -1 + 1) / 3 = x := by omega
        rw [hd, ih hx]
        simp [show (3 * x + -1) % 3 = 2 by omega]
      · simp only [if_true, passes]
        have hd : (3 * x + 1 + 1) / 3 = x := by omega
        rw [hd, ih hx]
        simp [show (3 * x + 1) % 3 = 1 by omega]

private theorem term_pos {x : ℤ} (h : Term x) : 1 ≤ x := by
  induction h with
  | one => decide
  | step _ d ih => cases d <;> simp_all <;> omega

/-- Starting at zero, these are the carries after matching one low
trit of each factor at a time in y = 247*x+c. -/
private def carries : Finset ℤ :=
  {-116, -110, -104, -102, -98, -82, -68, -66, -62, -60, -50, -48, -46, -44,
    0, 44, 46, 48, 50, 60, 62, 66, 68, 82, 98, 102, 104, 110, 116}

private theorem carry_certificate : ∀ c ∈ carries,
    -116 ≤ c ∧ c ≤ 116 ∧ passes 6 (247 + c) = false ∧
    ∀ d e : Bool,
      let diff := 247 * (if d then (1 : ℤ) else -1) + c - (if e then 1 else -1)
      diff % 3 = 0 → diff / 3 ∈ carries := by
  have checked : ∀ c : carries,
      -116 ≤ (c : ℤ) ∧ (c : ℤ) ≤ 116 ∧ passes 6 (247 + c) = false ∧
      ∀ d e : Bool,
        let diff := 247 * (if d then (1 : ℤ) else -1) + c - (if e then 1 else -1)
        diff % 3 = 0 → diff / 3 ∈ carries := by decide
  intro c hc
  exact checked ⟨c, hc⟩

private theorem no_match {x : ℤ} (hx : Term x) :
    ∀ c ∈ carries, ∀ y : ℤ, Term y → y = 247 * x + c → False := by
  induction hx with
  | one =>
    intro c hc y hy heq
    have hn := (carry_certificate c hc).2.2.1
    have hp := passes_of_term hy 6
    rw [heq, mul_one, hn] at hp
    contradiction
  | @step x hx d ih =>
    intro c hc y hy heq
    obtain ⟨hl, _, _, ht⟩ := carry_certificate c hc
    cases hy with
    | one =>
      have hp := term_pos hx
      change 1 = 247 * (3 * x + if d then (1 : ℤ) else -1) + c at heq
      cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at heq <;> omega
    | @step y hy e =>
      let diff : ℤ := 247 * (if d then (1 : ℤ) else -1) + c - (if e then 1 else -1)
      have hdiff : diff = 3 * (y - 247 * x) := by
        dsimp [diff]
        linarith
      have hmod : diff % 3 = 0 := by omega
      exact ih (diff / 3) (ht d e hmod) y hy (by omega)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351243.main) := by
  intro h
  obtain ⟨x, y, hx, hy, hxy⟩ := h 247 (by decide)
  exact no_match hx 0 (by decide) y hy (by simpa using hxy)
