import OMAReductions.R_oeis_a087790_R1
import Mathlib

-- Step oeis-a087790.R1.H1
-- Credit: @faddat

namespace OMA.A087790Step

open OMA.S_oeis_a087790

lemma s_nat (q : ℕ) : step (q : ℚ) = 4 / 3 * (q : ℚ) := by
  unfold step
  rw [Int.ceil_natCast]
  push_cast
  ring

lemma ceil_val (n q : ℕ) (h1 : 4 * n ≤ 3 * q) (h2 : 3 * q < 4 * n + 3) :
    ⌈(4 / 3 * (n : ℚ))⌉ = (q : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h1' : (4 * n : ℚ) ≤ 3 * (q : ℚ) := by exact_mod_cast h1
  have h2' : 3 * (q : ℚ) < 4 * n + 3 := by exact_mod_cast h2
  simp only [Int.cast_natCast]
  constructor <;> linarith

lemma not_int (n : ℕ) (h : ¬ 3 ∣ n) (m : ℤ) : step^[1] (n : ℚ) ≠ (m : ℚ) := by
  intro hm
  rw [Function.iterate_one, s_nat] at hm
  have h3 : ((3 * m : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by push_cast; linarith
  have h4 : 3 * m = 4 * (n : ℤ) := by exact_mod_cast h3
  omega

lemma shift (n : ℕ) (h : ¬ 3 ∣ n) (j : ℕ) :
    step^[j + 2] (n : ℚ) = step^[j + 1] (((4 * n + 2) / 3 : ℕ) : ℚ) := by
  have h1 : 4 * n ≤ 3 * ((4 * n + 2) / 3) := by omega
  have h2 : 3 * ((4 * n + 2) / 3) < 4 * n + 3 := by omega
  generalize (4 * n + 2) / 3 = q at h1 h2 ⊢
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  rw [s_nat n, s_nat]
  unfold step
  rw [ceil_val n q h1 h2]
  simp only [Int.cast_natCast]

def P (n k : ℕ) : Prop := 1 ≤ k ∧ ∃ m : ℤ, step^[k] (n : ℚ) = (m : ℚ)

lemma Pshift (n : ℕ) (h : ¬ 3 ∣ n) (k : ℕ) : P n (k + 1) ↔ P ((4 * n + 2) / 3) k := by
  rcases k with _ | j
  · constructor
    · rintro ⟨_, m, hm⟩
      exact absurd hm (not_int n h m)
    · rintro ⟨h0, _⟩
      omega
  · unfold P
    rw [shift n h j]
    constructor
    · rintro ⟨_, m, hm⟩; exact ⟨by omega, m, hm⟩
    · rintro ⟨_, m, hm⟩; exact ⟨by omega, m, hm⟩

end OMA.A087790Step

open OMA.S_oeis_a087790 OMA.A087790Step in
theorem OMA.solution : OMA.R_oeis_a087790_R1.H1 := by
  unfold OMA.R_oeis_a087790_R1.H1
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold b
    split
    · omega
    · exact le_rfl
  · intro n hn
    obtain ⟨t, rfl⟩ := hn
    have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] (((3 * t : ℕ)) : ℚ) = (m : ℚ) :=
      ⟨1, le_rfl, 4 * t, by rw [Function.iterate_one, s_nat]; push_cast; ring⟩
    unfold b
    rw [dif_pos hex]
    have : Nat.find hex = 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨le_rfl, 4 * t, by rw [Function.iterate_one, s_nat]; push_cast; ring⟩, ?_⟩
      intro i hi hPi
      have := hPi.1
      omega
    rw [this]
    rfl
  · intro n hn
    have hP : ∀ k, P n (k + 1) ↔ P ((4 * n + 2) / 3) k := Pshift n hn
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] (n : ℚ) = (m : ℚ)
    · have hex' : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (m : ℚ) := by
        obtain ⟨k, hk1, hk⟩ := hex
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have := (hP j).1 ⟨hk1, hk⟩
        exact ⟨j, this⟩
      unfold b
      rw [dif_pos hex, dif_pos hex']
      have hne : ((Nat.find hex' : ℕ) : ℤ) ≠ -1 := by omega
      rw [if_neg hne]
      have : Nat.find hex = Nat.find hex' + 1 := by
        rw [Nat.find_eq_iff]
        refine ⟨(hP _).2 (Nat.find_spec hex'), ?_⟩
        intro i hi hPi
        rcases i with _ | i
        · exact absurd hPi.1 (by omega)
        · exact Nat.find_min hex' (by omega) ((hP i).1 hPi)
      rw [this]
      push_cast
      ring
    · have hex' : ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] (((4 * n + 2) / 3 : ℕ) : ℚ) = (m : ℚ) := by
        rintro ⟨k, hk⟩
        exact hex ⟨k + 1, (hP k).2 hk⟩
      unfold b
      rw [dif_neg hex, dif_neg hex', if_pos rfl]
