import OMAReductions.R_oeis_a077402_R1

open OMA.S_oeis_a077402

private def orbitDigits : List (List ℕ) := [
  [1, 1, 2, 0, 1],
  [2, 1, 1, 2, 2],
  [1, 1, 0, 1, 2, 1],
  [2, 0, 2, 1, 0, 0, 1],
  [0, 1, 2, 2, 2, 0, 0, 1],
  [1, 1, 2, 1, 2, 0, 2, 1],
  [2, 0, 0, 1, 1, 0, 1, 0, 1],
  [0, 1, 1, 1, 2, 1, 1, 0, 0, 1],
  [1, 1, 1, 2, 0, 1, 0, 2, 1, 1],
  [2, 2, 0, 0, 2, 1, 2, 0, 0, 0, 1],
  [0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 0, 1],
  [1, 0, 0, 1, 2, 2, 2, 2, 0, 0, 1, 1],
  [2, 1, 0, 1, 1, 2, 2, 2, 2, 0, 1, 2],
  [1, 0, 1, 0, 1, 2, 2, 1, 1, 1, 2, 1, 1],
  [2, 1, 0, 2, 2, 0, 2, 1, 0, 2, 0, 2, 2],
  [1, 1, 1, 1, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1],
  [2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 0, 0, 1],
  [0, 1, 2, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1],
  [1, 1, 0, 1, 2, 2, 2, 1, 1, 2, 2, 2, 0, 0, 2, 1],
  [2, 0, 1, 1, 1, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 1],
  [0, 1, 1, 1, 0, 2, 2, 0, 1, 2, 1, 2, 1, 2, 1, 0, 0, 1],
  [1, 1, 1, 2, 2, 0, 2, 2, 0, 1, 2, 1, 1, 0, 0, 2, 1, 1],
  [2, 2, 0, 0, 0, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 0, 0, 0, 1],
  [0, 0, 1, 0, 2, 1, 0, 1, 1, 0, 1, 1, 0, 2, 0, 1, 0, 2, 0, 1],
  [1, 0, 0, 1, 0, 2, 2, 1, 2, 1, 1, 2, 1, 2, 1, 0, 1, 0, 1, 1],
  [2, 1, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 1, 1, 2, 0, 1, 2],
  [1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1],
  [2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 2, 2, 2, 0, 0, 1, 0, 1, 2, 2],
  [1, 1, 2, 0, 2, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1],
  [2, 0, 0, 2, 2, 2, 1, 0, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 0, 0, 1],
  [0, 1, 0, 1, 1, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 1, 2, 1, 0, 0, 1],
  [1, 1, 0, 2, 0, 1, 1, 2, 1, 0, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 0, 1, 1, 1],
  [2, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 2, 2, 2, 0, 1, 2, 2, 1, 2, 1, 2, 2],
  [1, 2, 0, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 1, 2, 2, 1, 0, 2, 0, 2, 0, 2, 2, 1],
  [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1],
  [0, 2, 2, 0, 0, 0, 1, 1, 0, 1, 2, 2, 0, 1, 0, 0, 2, 0, 1, 1, 0, 0, 0, 2, 1, 0, 1],
  [1, 2, 0, 0, 1, 0, 1, 2, 1, 1, 1, 0, 1, 2, 0, 2, 1, 2, 1, 2, 1, 0, 0, 2, 0, 0, 2],
  [0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 0, 0, 2, 1, 2, 2, 2, 0, 0, 2, 0, 1, 1, 2, 0, 2, 0, 1],
  [1, 0, 0, 0, 1, 2, 0, 2, 2, 1, 0, 2, 1, 1, 1, 2, 0, 1, 1, 2, 1, 0, 2, 0, 0, 1, 1, 1],
  [2, 1, 1, 0, 1, 1, 1, 0, 2, 0, 2, 2, 0, 0, 0, 1, 0, 2, 2, 1, 1, 1, 1, 2, 0, 1, 1, 2],
  [1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 1, 2, 1, 0, 1, 2, 2, 2, 0, 1, 2, 2, 1, 1],
  [2, 1, 2, 0, 2, 0, 2, 1, 0, 2, 2, 1, 1, 2, 0, 1, 1, 2, 2, 1, 2, 1, 0, 1, 1, 0, 0, 2, 2],
  [1, 1, 0, 1, 0, 2, 2, 2, 2, 0, 2, 1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 0, 2, 0, 1, 2, 0, 2, 1],
  [2, 0, 1, 0, 2, 2, 1, 0, 0, 1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 1, 1, 2, 2, 1, 0, 2, 0, 1, 0, 0, 1],
  [0, 1, 1, 1, 2, 1, 2, 1, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 2, 1, 0, 0, 1],
  [1, 1, 1, 2, 1, 2, 0, 0, 2, 1, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 0, 1, 2, 1, 0, 2, 1, 1],
  [2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1],
  [0, 0, 1, 1, 0, 2, 0, 2, 1, 0, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2, 0, 1],
  [1, 0, 0, 2, 1, 0, 1, 2, 2, 1, 0, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 0, 0, 2, 1, 0, 1, 1],
  [2, 1, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 2, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 1, 2],
  [1, 0, 2, 1, 1, 1, 0, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 2, 2, 1, 0, 2, 0, 0, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1]
]

private def checkOrbit : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | x, ds :: rest =>
    ds.all (fun d => decide (d < 3)) &&
      decide (ds.getLast? ≠ some 0 ∧ Nat.ofDigits 3 ds = x ∧ ds.reverse ≠ ds) &&
      checkOrbit (x + Nat.ofDigits 3 ds.reverse) rest

private lemma checkOrbit_sound : ∀ (L : List (List ℕ)) (x : ℕ),
    checkOrbit x L = true →
    ∀ k : ℕ, k < L.length → ¬ isPalBase3 (Nat.iterate revAdd3 k x) := by
  intro L
  induction L with
  | nil => intro _ _ k hk; simp at hk
  | cons ds tl ih =>
    intro x h k hk
    simp only [checkOrbit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hlt, hlast, hval, hnpal⟩, hrest⟩
    have hdig : Nat.digits 3 x = ds := by
      rw [← hval]
      apply Nat.digits_ofDigits 3 (by omega) ds hlt
      intro hne hzero
      have hl := List.getLast?_eq_some_getLast hne
      rw [hzero] at hl
      exact hlast hl
    cases k with
    | zero =>
      simp only [Nat.iterate, isPalBase3, hdig]
      exact hnpal
    | succ k' =>
      have hstep : revAdd3 x = x + Nat.ofDigits 3 ds.reverse := by
        unfold revAdd3; rw [hdig]
      have hiter : Nat.iterate revAdd3 (k' + 1) x = Nat.iterate revAdd3 k' (revAdd3 x) :=
        Function.iterate_succ_apply revAdd3 k' x
      rw [hiter, hstep]
      simp only [List.length_cons] at hk
      exact ih (x + Nat.ofDigits 3 ds.reverse) hrest k' (by omega)

private lemma orbit_ok : checkOrbit 103 orbitDigits = true := by decide +kernel
private lemma orbit_len : orbitDigits.length = 51 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  intro k hle
  have h := checkOrbit_sound orbitDigits 103 orbit_ok k
  rw [orbit_len] at h
  exact h (by omega)
