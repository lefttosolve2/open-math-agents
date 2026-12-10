import OMAReductions.R_oeis_a078611_R2_H1_R1

-- Credit: @vincentkoc, formalizing the finite band in @AaronChapman's reduction.
namespace SymmetricPrimeBand

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem prime_of_trial {n : ℕ} (h : trial n = true) : n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdiv
  have hm := h.2 d (List.mem_range.mpr (by omega : d < n.sqrt + 1))
  exact (hm.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)

private def smallEndpoint (p q : ℕ) : Bool :=
  decide (0 < q ∧ q < p) && (trial q && trial (2 * p - q))

private theorem checked (b : Fin 15) :
    (List.range 50).all (fun j =>
      (List.range 152).any (smallEndpoint (6001 + 4 * (50 * b.val + j)))) = true := by
  fin_cases b <;> decide +kernel

/-- Every center in this residue class and interval has a prime lower endpoint at most 151. -/
theorem endpoints (p : ℕ) (hl : 6000 < p) (hu : p ≤ 9000) (hr : p % 4 = 1) :
    ∃ q, q ≤ 151 ∧ 0 < q ∧ q < p ∧ q.Prime ∧ (2 * p - q).Prime := by
  let i := (p - 6001) / 4
  let b : Fin 15 := ⟨i / 50, by dsimp [i]; omega⟩
  have hp : 6001 + 4 * (50 * b.val + i % 50) = p := by dsimp [b, i]; omega
  have h := List.all_eq_true.mp (checked b) (i % 50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [hp] at h
  obtain ⟨q, hq, hpair⟩ := List.any_eq_true.mp h
  simp only [smallEndpoint, Bool.and_eq_true, decide_eq_true_eq] at hpair
  exact ⟨q, Nat.le_of_lt_succ (List.mem_range.mp hq), hpair.1.1, hpair.1.2,
    prime_of_trial hpair.2.1, prime_of_trial hpair.2.2⟩

end SymmetricPrimeBand

theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1.H3 := by
  intro p hl hu hr _ _
  obtain ⟨q, _, hqpos, hqp, hq, hq'⟩ := SymmetricPrimeBand.endpoints p hl hu hr
  refine ⟨p - q, by omega, by omega, ?_, ?_⟩
  · simpa only [show p - (p - q) = q by omega] using hq
  · simpa only [show p + (p - q) = 2 * p - q by omega] using hq'
