import OMAReductions.R_oeis_a383131_R1_H2_R1

/-! The map is run on natural-number codes: `x ≥ 0` is coded `2x`, `x < 0` is coded `2(-x)+1`.
Every orbit of the 2500 starting values reaches the code `2` of `1` within 341 steps. -/

namespace OMA.A383131

open OMA.S_oeis_a383131

/-- The integer with code `c`. -/
def dec (c : ℕ) : ℤ := if c % 2 = 0 then ((c / 2 : ℕ) : ℤ) else -((c / 2 : ℕ) : ℤ)

/-- The map `f` on codes. -/
def g (c : ℕ) : ℕ :=
  if c % 2 = 0 then (if c / 2 % 2 = 0 then 2 * (c / 2 / 2) + 1 else 6 * (c / 2) + 2)
  else (if c / 2 % 2 = 0 then 2 * (c / 2 / 2) else 6 * (c / 2) - 1)

theorem f_dec (c : ℕ) : f (dec c) = dec (g c) := by
  unfold f dec g
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rcases Nat.mod_two_eq_zero_or_one (c / 2) with h' | h' <;>
    simp only [h, h', Int.even_iff, if_true, if_false, one_ne_zero] <;> split_ifs <;> omega

theorem iter_dec (k : ℕ) : ∀ c, f^[k] (dec c) = dec (g^[k] c) := by
  induction k with
  | zero => intro c; rfl
  | succ k ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, f_dec, ih]

/-- `g` written with kernel-friendly primitives. -/
def gk (c : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod c 2) 0)
    (cond (Nat.beq (Nat.mod (Nat.div c 2) 2) 0) (Nat.add (Nat.mul 2 (Nat.div c 4)) 1) (Nat.add (Nat.mul 6 (Nat.div c 2)) 2))
    (cond (Nat.beq (Nat.mod (Nat.div c 2) 2) 0) (Nat.mul 2 (Nat.div c 4)) (Nat.sub (Nat.mul 6 (Nat.div c 2)) 1))

theorem gk_eq (c : ℕ) : gk c = g c := by
  show cond (Nat.beq (c % 2) 0) (cond (Nat.beq (c / 2 % 2) 0) (2 * (c / 4) + 1) (6 * (c / 2) + 2))
    (cond (Nat.beq (c / 2 % 2) 0) (2 * (c / 4)) (6 * (c / 2) - 1)) = g c
  unfold g
  have e : c / 4 = c / 2 / 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rcases Nat.mod_two_eq_zero_or_one (c / 2) with h' | h' <;>
    simp [h, h', e, show Nat.beq 1 0 = false from rfl]

/-- `run n c` checks that the orbit of `c` hits `2` within `n` steps. -/
def run (n : ℕ) : ℕ → Bool := Nat.rec (fun c => Nat.beq c 2) (fun _ ih c => Nat.beq c 2 || ih (gk c)) n

theorem run_spec (n : ℕ) : ∀ c, run n c = true → ∃ k, g^[k] c = 2 := by
  induction n with
  | zero => intro c h; exact ⟨0, Nat.eq_of_beq_eq_true h⟩
  | succ n ih =>
    intro c h
    change (Nat.beq c 2 || run n (gk c)) = true at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨0, Nat.eq_of_beq_eq_true h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, ← gk_eq, hk]⟩

/-- Codes of the negative starting values `-19989 + 16 j`, `j < 1250`. -/
def FA (j : ℕ) : ℕ := Nat.sub 39979 (Nat.mul 32 j)

/-- Codes of the positive starting values `11 + 16 i`, `i < 1250`. -/
def FB (i : ℕ) : ℕ := Nat.add 22 (Nat.mul 32 i)

/-- Checks `F a, …, F (a + len - 1)`. -/
def chk (F : ℕ → ℕ) (a len : ℕ) : Bool := Nat.rec true (fun i ih => ih && run 341 (F (Nat.add a i))) len

theorem chk_spec (F : ℕ → ℕ) (a len : ℕ) (h : chk F a len = true) : ∀ i < len, run 341 (F (a + i)) = true := by
  induction len with
  | zero => intro i hi; omega
  | succ n ih =>
    change (chk F a n && run 341 (F (Nat.add a n))) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.1 i hi
    · exact h.2

theorem cA0 : chk FA 0 250 = true := by decide +kernel

theorem cA1 : chk FA 250 250 = true := by decide +kernel

theorem cA2 : chk FA 500 250 = true := by decide +kernel

theorem cA3 : chk FA 750 250 = true := by decide +kernel

theorem cA4 : chk FA 1000 250 = true := by decide +kernel

theorem cB0 : chk FB 0 250 = true := by decide +kernel

theorem cB1 : chk FB 250 250 = true := by decide +kernel

theorem cB2 : chk FB 500 250 = true := by decide +kernel

theorem cB3 : chk FB 750 250 = true := by decide +kernel

theorem cB4 : chk FB 1000 250 = true := by decide +kernel

theorem allA (j : ℕ) (hj : j < 1250) : run 341 (FA j) = true := by
  have key : ∀ i < 5, ∀ r < 250, run 341 (FA (250 * i + r)) = true := by
    intro i hi r hr
    interval_cases i
    · exact chk_spec _ _ _ cA0 r hr
    · exact chk_spec _ _ _ cA1 r hr
    · exact chk_spec _ _ _ cA2 r hr
    · exact chk_spec _ _ _ cA3 r hr
    · exact chk_spec _ _ _ cA4 r hr
  have := key (j / 250) (by omega) (j % 250) (Nat.mod_lt _ (by omega))
  rwa [Nat.div_add_mod] at this

theorem allB (j : ℕ) (hj : j < 1250) : run 341 (FB j) = true := by
  have key : ∀ i < 5, ∀ r < 250, run 341 (FB (250 * i + r)) = true := by
    intro i hi r hr
    interval_cases i
    · exact chk_spec _ _ _ cB0 r hr
    · exact chk_spec _ _ _ cB1 r hr
    · exact chk_spec _ _ _ cB2 r hr
    · exact chk_spec _ _ _ cB3 r hr
    · exact chk_spec _ _ _ cB4 r hr
  have := key (j / 250) (by omega) (j % 250) (Nat.mod_lt _ (by omega))
  rwa [Nat.div_add_mod] at this

end OMA.A383131

open OMA.A383131 OMA.S_oeis_a383131 in
theorem OMA.solution : OMA.R_oeis_a383131_R1_H2_R1.H1 := by
  intro n h1 h2 h3
  have key : ∃ c, dec c = n ∧ run 341 c = true := by
    rcases lt_or_ge n 0 with hn | hn
    · refine ⟨FA ((n + 19989) / 16).toNat, ?_, allA _ (by omega)⟩
      simp only [FA, Nat.sub_eq, Nat.mul_eq, dec]
      split_ifs <;> omega
    · refine ⟨FB ((n - 11) / 16).toNat, ?_, allB _ (by omega)⟩
      simp only [FB, Nat.add_eq, Nat.mul_eq, dec]
      split_ifs <;> omega
  obtain ⟨c, e, hc⟩ := key
  obtain ⟨k, hk⟩ := run_spec _ _ hc
  refine ⟨k, ?_⟩
  rw [← e, iter_dec, hk]
  rfl
