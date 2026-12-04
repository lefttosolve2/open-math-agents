import OMAStatements.S_oeis_a372287

open Function OMA.S_oeis_a372287

namespace OMA.A372287Proof

theorem oddPart_of_even {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) :
    oddPart x = oddPart (x / 2) := by
  rw [oddPart, dif_pos ⟨hx, he⟩]

theorem oddPart_of_odd {x : ℕ} (ho : x % 2 ≠ 0) : oddPart x = x := by
  rw [oddPart, dif_neg (fun h => ho h.2)]

theorem halving_path (x : ℕ) (hx : 0 < x) :
    ∃ r : ℕ, (collatzStep^[r]) x = oddPart x ∧
      oddPart x % 2 = 1 ∧ x = 2 ^ r * oddPart x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 0
    · have hhalf := oddPart_of_even hx he
      obtain ⟨r, hpath, hodd, hfactor⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨r + 1, ?_, by simpa only [hhalf] using hodd, ?_⟩
      · rw [iterate_succ_apply, collatzStep, if_pos he, hhalf]
        exact hpath
      · rw [hhalf, pow_succ]
        calc
          x = (x / 2) * 2 := by omega
          _ = (2 ^ r * oddPart (x / 2)) * 2 := congrArg (· * 2) hfactor
          _ = (2 ^ r * 2) * oddPart (x / 2) := by ac_rfl
    · have hself := oddPart_of_odd he
      refine ⟨0, ?_, ?_, ?_⟩
      · simp [hself]
      · rw [hself]
        omega
      · simp [hself]

theorem reduced_residues (x : ℕ) : reduced x % 2 = 1 ∧ reduced x % 3 ≠ 0 := by
  obtain ⟨r, _, hodd, hfactor⟩ := halving_path (3 * x + 1) (by omega)
  refine ⟨hodd, ?_⟩
  intro h
  have hd : 3 ∣ oddPart (3 * x + 1) := Nat.dvd_of_mod_eq_zero h
  have hmul : 3 ∣ 3 * x + 1 := by
    rw [hfactor]
    exact dvd_mul_of_dvd_right hd _
  have hz := Nat.mod_eq_zero_of_dvd hmul
  omega

theorem compress_path (x t : ℕ) (hx : 0 < x) :
    ∃ j : ℕ, (reduced^[j]) (oddPart x) = oddPart ((collatzStep^[t]) x) := by
  induction t generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    rw [iterate_succ_apply]
    by_cases he : x % 2 = 0
    · rw [collatzStep, if_pos he, oddPart_of_even hx he]
      exact ih (x / 2) (by omega)
    · have hnext : oddPart (collatzStep x) = reduced (oddPart x) := by
        rw [collatzStep, if_neg he, oddPart_of_odd he, reduced]
      have hpos : 0 < collatzStep x := by
        rw [collatzStep, if_neg he]
        omega
      obtain ⟨j, hj⟩ := ih (collatzStep x) hpos
      exact ⟨j + 1, by rwa [iterate_succ_apply, ← hnext]⟩

theorem lift_path (x : ℕ) (hx : x % 2 = 1) (j : ℕ) :
    ∃ t : ℕ, (collatzStep^[t]) x = (reduced^[j]) x := by
  induction j generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨r, hr, _, _⟩ := halving_path (3 * x + 1) (by omega)
    have hnext : (collatzStep^[r + 1]) x = reduced x := by
      rw [iterate_succ_apply, collatzStep, if_neg (by omega : x % 2 ≠ 0)]
      exact hr
    obtain ⟨t, ht⟩ := ih (reduced x) (reduced_residues x).1
    exact ⟨t + (r + 1), by rw [iterate_add_apply, hnext, ht, iterate_succ_apply]⟩

theorem reduced_one : reduced 1 = 1 := by decide +kernel

theorem reduced_five : reduced 5 = 1 := by decide +kernel

end OMA.A372287Proof

open OMA.A372287Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  constructor
  · intro h k hk
    have hpos : 0 < 2 * k - 1 := by omega
    have hodd : (2 * k - 1) % 2 ≠ 0 := by omega
    obtain ⟨t, ht⟩ := h (2 * k - 1) hpos
    obtain ⟨j, hj⟩ := compress_path (2 * k - 1) t hpos
    rw [oddPart_of_odd hodd, ht, oddPart_of_odd (by decide : 1 % 2 ≠ 0)] at hj
    exact ⟨j + 1, by omega, by simp [entry, hj, reduced_one]⟩
  · intro h x hx
    obtain ⟨r, hr, hodd, _⟩ := halving_path x hx
    let k := (oddPart x + 1) / 2
    have hk : 0 < k := by
      dsimp [k]
      omega
    have hstart : 2 * k - 1 = oddPart x := by
      dsimp [k]
      omega
    obtain ⟨n, _, he⟩ := h k hk
    rw [entry, hstart] at he
    have hsmall : reduced ((reduced^[n - 1]) (oddPart x)) = 1 ∨
        reduced ((reduced^[n - 1]) (oddPart x)) = 5 := by
      obtain ⟨ho, hthree⟩ := reduced_residues ((reduced^[n - 1]) (oddPart x))
      omega
    have hhit : (reduced^[(n - 1).succ.succ]) (oddPart x) = 1 := by
      simp only [iterate_succ_apply']
      rcases hsmall with hsmall | hsmall
      · rw [hsmall, reduced_one]
      · rw [hsmall, reduced_five]
    obtain ⟨t, ht⟩ := lift_path (oddPart x) hodd (n - 1).succ.succ
    exact ⟨t + r, by rw [iterate_add_apply, hr, ht, hhit]⟩
