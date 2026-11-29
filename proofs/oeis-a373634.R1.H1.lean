import OMAReductions.R_oeis_a373634_R1
import Mathlib

/-!
If `p + polygonal k = 9314` then `k ≤ 35`. For each such `k` the number `p = 9314 - polygonal k`
is not practical: there is a witness `w ≤ p` exceeding the sum of all divisors of `p` up to `w`,
so `w` is not a sum of distinct divisors. The 36 witnesses are checked in the kernel.
-/

namespace A373634Member

/-- The sum of the divisors of `p` that are at most `m`. -/
private def sdl (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (if p % (m + 1) = 0 then m + 1 else 0) + sdl p m

private theorem sdl_eq (p m : ℕ) :
    sdl p m = ∑ d ∈ (Finset.range (m + 1)).filter (fun d => d ∣ p), d := by
  induction m with
  | zero =>
    simp only [sdl]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    omega
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : m + 1 ∣ p
    · rw [if_pos h, Finset.sum_insert (by simp), ← ih]
      simp [sdl, Nat.mod_eq_zero_of_dvd h]
    · rw [if_neg h, ← ih]
      have : ¬ p % (m + 1) = 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
      simp [sdl, this]

theorem not_practical (p w : ℕ) (hw : w ≤ p) (h : sdl p w < w) :
    ¬ OMA.S_oeis_a373634.IsPractical p := by
  rintro ⟨-, hall⟩
  obtain ⟨s, hs, hsum⟩ := hall w hw
  have hsub : s ⊆ (Finset.range (w + 1)).filter (fun d => d ∣ p) := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.dvd_of_mem_divisors (hs hi)⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [← sdl_eq, hsum] at hle
  omega

private def wit : ℕ → ℕ
  | 0 => 4 | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 43 | 5 => 2 | 6 => 2 | 7 => 64 | 8 => 13
  | 9 => 2 | 10 => 2 | 11 => 121 | 12 => 16 | 13 => 2 | 14 => 2 | 15 => 8 | 16 => 4
  | 17 => 2 | 18 => 2 | 19 => 4 | 20 => 92 | 21 => 2 | 22 => 2 | 23 => 61 | 24 => 4
  | 25 => 2 | 26 => 2 | 27 => 4 | 28 => 64 | 29 => 2 | 30 => 2 | 31 => 8 | 32 => 13
  | 33 => 2 | 34 => 2 | 35 => 13
  | _ => 0

set_option maxRecDepth 100000 in
private theorem checked (k : Fin 36) :
    k.val * (15 * k.val - 13) / 2 ≤ 9314 ∧
      wit k.val ≤ 9314 - k.val * (15 * k.val - 13) / 2 ∧
      sdl (9314 - k.val * (15 * k.val - 13) / 2) (wit k.val) < wit k.val := by
  fin_cases k <;> decide +kernel

theorem none (p k : ℕ) (hp : OMA.S_oeis_a373634.IsPractical p)
    (h : p + OMA.S_oeis_a373634.polygonal k = 9314) : False := by
  unfold OMA.S_oeis_a373634.polygonal at h
  have hk : k < 36 := by
    by_contra hge
    have h1 : 36 * (15 * 36 - 13) ≤ k * (15 * k - 13) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨h1, h2, h3⟩ := checked ⟨k, hk⟩
  have hpe : p = 9314 - k * (15 * k - 13) / 2 := by omega
  rw [hpe] at hp
  exact not_practical _ _ h2 h3 hp

end A373634Member

theorem OMA.solution : OMA.R_oeis_a373634_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hp, h⟩
  exact A373634Member.none p k hp h
