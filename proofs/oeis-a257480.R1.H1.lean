import OMAReductions.R_oeis_a257480_R1
import Mathlib

-- Step oeis-a257480.R1.H1: hypothesis H1 of reduction oeis-a257480.R1
-- Credit: @ehsanmok

namespace OMA.P_oeis_a257480_R1_H1

open OMA.S_oeis_a257480

def v2f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m % 2 = 0 ∧ m ≠ 0 then v2f f (m / 2) + 1 else 0

theorem v2f_eq : ∀ (f m : ℕ), m ≠ 0 → m ≤ f → m.factorization 2 = v2f f m := by
  intro f
  induction f with
  | zero => intro m hm hle; omega
  | succ f ih =>
    intro m hm hle
    by_cases h : m % 2 = 0
    · have hk : m / 2 ≠ 0 := by omega
      have hm2 : m = 2 * (m / 2) := by omega
      have hv : v2f (f + 1) m = v2f f (m / 2) + 1 := by
        simp [v2f, h, hm]
      rw [hv, ← ih (m / 2) hk (by omega)]
      conv_lhs => rw [hm2]
      rw [Nat.factorization_mul (by norm_num) hk, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      omega
    · have hv : v2f (f + 1) m = 0 := by simp [v2f, h]
      rw [hv]
      exact Nat.factorization_eq_zero_of_not_dvd (by omega)

def v2 (m : ℕ) : ℕ := v2f m m

theorem v2_eq (m : ℕ) (hm : m ≠ 0) : m.factorization 2 = v2 m := v2f_eq m m hm le_rfl

def F' (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ v2 (3 * x + 1)

def S' (n : ℕ) : ℕ :=
  let y := 1 + F' (4 * n - 3)
  (3 + 3 ^ v2 y * (y / 2 ^ v2 y)) / 6

theorem S_eq : S = S' := by
  funext n
  have hF : ∀ x, F x = F' x := fun x => by
    unfold F F'; rw [v2_eq _ (by omega)]
  unfold S S'
  simp only [hF]
  rw [v2_eq (1 + F' (4 * n - 3)) (by omega)]

def reach (g : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || reach g k (g n)

theorem reach_spec (g : ℕ → ℕ) : ∀ (k n : ℕ), reach g k n = true → ∃ j, g^[j] n = 1 := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨0, by simpa [reach] using h⟩
  | succ k ih =>
    intro n h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih (g n) h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

theorem cert : (List.range 100).all (fun i => reach S' 25 (i + 1)) = true := by
  decide +kernel

end OMA.P_oeis_a257480_R1_H1

open OMA.P_oeis_a257480_R1_H1 OMA.S_oeis_a257480 in
theorem OMA.solution : OMA.R_oeis_a257480_R1.H1 := by
  intro n hn h1
  rw [S_eq]
  apply reach_spec S' 25 n
  have := List.all_eq_true.mp cert (n - 1) (List.mem_range.mpr (by omega))
  rwa [show n - 1 + 1 = n by omega] at this
