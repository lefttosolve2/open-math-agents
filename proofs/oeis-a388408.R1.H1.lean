import OMAReductions.R_oeis_a388408_R1
import Mathlib

-- Step oeis-a388408.R1.H1: hypothesis H1 of reduction oeis-a388408.R1 (the finite table 2 < k <= 300)
-- Credit: @ehsanmok

/-- A number with a proper divisor `p` (with `2 ≤ p < n`) is not prime. -/
theorem a388408_np {n p : ℕ} (h1 : 2 ≤ p) (h2 : p < n) (h3 : n % p = 0) : ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a388408_R1.H1 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _; exact a388408_np (p := 439) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro hp; exact absurd hp (a388408_np (p := 401) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 42193) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro _; exact a388408_np (p := 359) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro _; exact a388408_np (p := 6263) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro hp; exact absurd hp (a388408_np (p := 107286043) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro _; exact a388408_np (p := 423769) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro hp; exact absurd hp (a388408_np (p := 107) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro _; exact a388408_np (p := 103841) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro hp; exact absurd hp (a388408_np (p := 521) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro _; exact a388408_np (p := 4092839) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro _; exact a388408_np (p := 601) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro _; exact a388408_np (p := 61007) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro _; exact a388408_np (p := 431) (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro hp; exact absurd hp (a388408_np (p := 28163) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 41843) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 192737) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 10243) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 5051) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 593) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 2226937) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 1777) (by norm_num) (by decide +kernel) (by decide +kernel))
  · intro hp; exact absurd hp (a388408_np (p := 563) (by norm_num) (by decide +kernel) (by decide +kernel))
