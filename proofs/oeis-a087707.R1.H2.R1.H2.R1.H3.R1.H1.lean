import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1

-- Step oeis-a087707.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R1.H2.R1.H3.R1
-- Credit: @markgoho

open OMA.S_oeis_a087707

namespace OMA.A087707

def g (c : ℕ) : ℕ := (5 * c + 2) / 3

theorem f_nat (c : ℕ) : f (c : ℚ) = 5 / 3 * (c : ℚ) := by
  simp [f]

theorem f_step (c : ℕ) : f (5 / 3 * (c : ℚ)) = 5 / 3 * ((g c : ℕ) : ℚ) := by
  have hr : ⌈5 / 3 * (c : ℚ)⌉ = ((g c : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff]
    obtain ⟨k, hk⟩ : ∃ k, k = g c := ⟨_, rfl⟩
    rw [← hk]
    have h1 : 3 * k ≤ 5 * c + 2 := by rw [hk, g]; omega
    have h2 : 5 * c ≤ 3 * k := by rw [hk, g]; omega
    have h1' : (3 : ℚ) * k ≤ 5 * c + 2 := by exact_mod_cast h1
    have h2' : (5 : ℚ) * c ≤ 3 * k := by exact_mod_cast h2
    push_cast
    constructor <;> linarith
  rw [f, hr]
  push_cast
  rfl

theorem iter (n : ℕ) : ∀ j : ℕ, f^[j + 1] (n : ℚ) = 5 / 3 * ((g^[j] n : ℕ) : ℚ) := by
  intro j
  induction j with
  | zero => simpa using f_nat n
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, f_step, Function.iterate_succ_apply']

theorem g_le (c : ℕ) : c ≤ g c := by
  rw [g]; omega

theorem iter_le (n : ℕ) : ∀ j : ℕ, n ≤ g^[j] n := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (g_le _)

theorem g_add (y w : ℕ) : g (y + 3 * w) = g y + 5 * w := by
  simp only [g]; omega

theorem lift : ∀ j r w : ℕ, g^[j] (r + 3 ^ j * w) = g^[j] r + 5 ^ j * w := by
  intro j
  induction j with
  | zero => intro r w; simp
  | succ j ih =>
    intro r w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show r + 3 ^ (j + 1) * w = r + 3 * (3 ^ j * w) by ring, g_add,
      show g r + 5 * (3 ^ j * w) = g r + 3 ^ j * (5 * w) by ring, ih]
    ring

theorem key (n j : ℕ) (hj : j < 10) : g^[j] n % 3 = g^[j] (n % 59049) % 3 := by
  have h59049 : 59049 = 3 ^ j * (3 * 3 ^ (9 - j)) := by interval_cases j <;> norm_num
  have hn : n = n % 59049 + 3 ^ j * ((3 * 3 ^ (9 - j)) * (n / 59049)) := by
    rw [← mul_assoc, ← h59049]; exact (Nat.mod_add_div n 59049).symm
  have h := congrArg (fun x => g^[j] x) hn
  rw [h, lift,
    show 5 ^ j * (3 * 3 ^ (9 - j) * (n / 59049)) = 3 * (5 ^ j * 3 ^ (9 - j) * (n / 59049)) by ring,
    Nat.add_mul_mod_self_left]

theorem table : ∀ r ∈ ({2690, 4049, 4148, 5507, 9251, 10709, 13625, 15083, 20186, 21644, 24488, 25946, 28853, 30311, 31049, 32507, 35414, 35423, 36872, 36881, 39788, 41246, 41984, 43442, 45602, 46349, 47060, 47807, 52163, 53621, 56537, 57995} : Finset ℕ), ∃ j < 10, g^[j] r % 3 = 0 := by
  decide +kernel

end OMA.A087707

theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hn _ _ _ hmem
  obtain ⟨j, hj, h3⟩ := OMA.A087707.table _ hmem
  rw [← OMA.A087707.key n j hj] at h3
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h3
  have hle := OMA.A087707.iter_le n j
  refine ⟨j + 1, ?_, ?_⟩
  · rw [OMA.A087707.iter, ht]
    have : (5 / 3 * ((3 * t : ℕ) : ℚ)) = ((5 * t : ℕ) : ℚ) := by push_cast; ring
    rw [this]
    exact Rat.den_natCast _
  · rw [OMA.A087707.iter]
    have h1 : (n : ℚ) ≤ ((OMA.A087707.g^[j] n : ℕ) : ℚ) := by exact_mod_cast hle
    have h0 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
