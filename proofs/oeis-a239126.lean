import OMAStatements.S_oeis_a239126

-- Original proof: @Aryan-Poonacha (PR #76530). Shorter proof: @placeparks.
-- The two inductions include n = 0, even though the target starts at n = 1.
open OMA.S_oeis_a239126

theorem OMA.solution : type_of% @OMA.S_oeis_a239126.main := by
  intro n hn m
  clear hn
  constructor
  · have h : followsUD n m ↔ 2^(n+1) ∣ m+1 := by
      induction n generalizing m with
      | zero => change m % 2 = 1 ↔ 2 ∣ m+1; omega
      | succ n ih =>
        rw [followsUD, ih, pow_succ 2 (n+1)]
        -- For odd m the shortened step multiplies (m+1)/2 by three after adding one.
        by_cases e : m % 2 = 1
        · rw [and_iff_right e, show m+1 = (m/2+1)*2 by omega,
            Nat.mul_dvd_mul_iff_right (by decide : 0 < 2),
            show (3*m+1)/2+1 = 3*(m/2+1) by omega,
            (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)).dvd_mul_left]
        · exact iff_of_false (fun a => e a.1) fun a => by
            have := dvd_trans (Nat.dvd_mul_left 2 _) a
            omega
    rw [h]
    exact ⟨fun ⟨k,e⟩ => ⟨k, by cases k <;> simp at e ⊢, e⟩, fun ⟨k,_,e⟩ => ⟨k,e⟩⟩
  · suffices ∀ x, ups (2*n) x ≤ n ∧ (followsUD n x → ups (2*n) x = n) from
      fun h => ⟨(this m).2 h, fun x => (this x).1⟩
    -- Prove the bound and equality case together, consuming two steps at a time.
    clear m
    induction n with
    | zero => simp [ups]
    | succ n ih =>
      intro x
      rw [show 2*(n+1) = 2*n+1+1 by omega, followsUD, ups]
      simp only [ups]
      -- Two consecutive up moves are impossible by parity.
      split_ifs <;> grind
