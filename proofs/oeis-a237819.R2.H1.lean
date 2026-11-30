import OMAReductions.R_oeis_a237819_R2

-- Step oeis-a237819.R2.H1: hypothesis H1 of reduction oeis-a237819.R2
-- Credit: @VanyaGlazunov

private def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun d => p % d != 0)

private theorem prime_of_check {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro d hd₂ hdSqrt hdDvd
  have hd : d ∈ List.range' 2 (p.sqrt - 1) := by
    rw [List.mem_range']
    refine ⟨d - 2, ?_, ?_⟩ <;> omega
  have hnot := List.all_eq_true.mp h.2 d hd
  simp [Nat.mod_eq_zero_of_dvd hdDvd] at hnot

private def witnessCheck (n p : ℕ) : Bool :=
  let q := (n - p).sqrt
  primeCheck p && decide (p < n) && primeCheck q && primeCheck (2 * q + 1)

-- The offsets give the interval q² ≤ n - p < (q + 1)² for each selected q
-- when subtraction does not truncate. The witness check also rules out p = 0.
private def candidates (n : ℕ) : List ℕ :=
  [2, 3, 5, 11].flatMap fun q =>
    (List.range (2 * q + 1)).map fun offset => n - (q ^ 2 + offset)

-- Check the 3,495 inputs in blocks so each kernel reduction stays small.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finiteCertificate :
    ∀ block : Fin 15,
      (List.range' (6 + 233 * block.val) 233).all
        (fun n => (candidates n).any (witnessCheck n)) = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem OMA.solution : OMA.R_oeis_a237819_R2.H1 := by
  intro n hlo hhi
  let block : Fin 15 := ⟨(n - 6) / 233, by omega⟩
  have hn : n ∈ List.range' (6 + 233 * block.val) 233 := by
    rw [List.mem_range']
    dsimp [block]
    exact ⟨(n - 6) % 233, by omega, by omega⟩
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp (finiteCertificate block) n hn)
  simp only [witnessCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hp
  exact ⟨p, prime_of_check hp.1, hp.2.1, prime_of_check hp.2.2.1,
    prime_of_check hp.2.2.2⟩
