import OMAReductions.R_oeis_a365367_R1_H1_R1_H2_R1

open OMA.S_oeis_a365367

/-- An integral translation by a multiple of 3^k survives k roundings. -/
lemma OMA.iterate_translate (k : ℕ) (x : ℚ) (t : ℕ) :
    f^[k] (x + ((3 ^ k * t : ℕ) : ℚ)) = f^[k] x + ((5 ^ k * t : ℕ) : ℚ) := by
  induction k generalizing x t with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have step : f (x + ((3 ^ (k + 1) * t : ℕ) : ℚ)) =
        f x + ((3 ^ k * (5 * t) : ℕ) : ℚ) := by
      unfold f
      rw [round_add_natCast]
      push_cast
      ring
    rw [step, ih]
    push_cast
    ring

/-- Transfer a stopping time of the remainder to any integer in its residue class. -/
lemma OMA.lift_hit (n k : ℕ) (hk : k ≤ 8)
    (hd : (f^[k] ((n % 6561 : ℕ) : ℚ)).den = 1)
    (hlt : ((n % 6561 : ℕ) : ℚ) < f^[k] ((n % 6561 : ℕ) : ℚ)) :
    (f^[k] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[k] (n : ℚ) := by
  let t := 3 ^ (8 - k) * (n / 6561)
  have hn : n % 6561 + 3 ^ k * t = n := by
    dsimp [t]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    exact Nat.mod_add_div n 6561
  have hcast : (n : ℚ) = ((n % 6561 : ℕ) : ℚ) + ((3 ^ k * t : ℕ) : ℚ) := by
    exact_mod_cast hn.symm
  have hshift : ((3 ^ k * t : ℕ) : ℚ) ≤ ((5 ^ k * t : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide : 3 ≤ 5) k)
  rw [hcast, OMA.iterate_translate, Rat.add_natCast_den]
  exact ⟨hd, add_lt_add_of_lt_of_le hlt hshift⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a365367_R1_H1_R1_H2_R1.H1 := by
  intro n _ _ hres
  let residues : Finset ℕ := {
    89, 170, 251, 332, 413, 575, 737, 818, 899, 980, 1061, 1142, 1304, 1466, 1547,
    1628, 1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438, 2519, 2600, 2681, 2762,
    2843, 3005, 3086, 3167, 3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058, 4139,
    4220, 4301, 4382, 4463, 4544, 4625, 4706, 4787, 4949, 5192, 5273, 5354, 5435,
    5597, 5678, 5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407, 6488 }
  have table : ∀ r ∈ residues, ∃ k : Fin 9,
      (f^[k.val] (r : ℚ)).den = 1 ∧ (r : ℚ) < f^[k.val] (r : ℚ) := by
    dsimp only [residues]
    decide +kernel
  obtain ⟨k, hd, hlt⟩ := table (n % 6561) hres
  exact ⟨k.val, OMA.lift_hit n k.val (by omega) hd hlt⟩
