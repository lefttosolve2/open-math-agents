import OMAStatements.S_oeis_a253247

open OMA.S_oeis_a253247 Function in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253247.main) := fun h => by
  have P (m : ℕ) (h1 : IsPeriodicPt (step m) 484 (0,1)) (h2 : ¬IsPeriodicPt (step m) 242 (0,1))
      (h3 : ¬IsPeriodicPt (step m) 44 (0,1)) : period m = 484 := by
    have hd : period m ∣ 484 := h1.minimalPeriod_dvd
    by_contra hne
    rcases (by decide +kernel : ∀ d : Fin 485, (d : ℕ) ∣ 484 → (d : ℕ) ≠ 484 → (d : ℕ) ∣ 242 ∨ (d : ℕ) ∣ 44)
      ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hne with d | d
    exacts [h2 (isPeriodicPt_iff_minimalPeriod_dvd.2 d), h3 (isPeriodicPt_iff_minimalPeriod_dvd.2 d)]
  refine absurd ((h 241 (by decide)).1 ?_) (by decide)
  rw [P 241, P (241^2)]
  · norm_num
  all_goals simp only [IsPeriodicPt, IsFixedPt]; decide +kernel
