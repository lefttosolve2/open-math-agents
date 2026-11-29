import OMAStatements.S_oeis_a350542
import Mathlib

namespace OMA.A350542proof
open OMA.S_oeis_a350542

theorem pmod (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h); omega
  · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
  · have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h); omega

theorem tmod (m : ℕ) (ht : Twin m) (hm : 6 < m) :
    m % 30 = 0 ∨ m % 30 = 12 ∨ m % 30 = 18 := by
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  obtain ⟨a1, a2, a3⟩ := pmod k h1 (by omega)
  obtain ⟨b1, b2, b3⟩ := pmod (k + 1 + 1) h2 (by omega)
  have hk : k = 30 * (k / 30) + k % 30 := by omega
  have hr : k % 30 < 30 := Nat.mod_lt _ (by norm_num)
  generalize k / 30 = q at hk
  generalize k % 30 = r at hk hr
  subst hk
  interval_cases r <;> omega

theorem thm : type_of% @OMA.S_oeis_a350542.main := by
  refine ⟨?_, ⟨12, 18, 30, 42, by norm_num, ?_, by norm_num⟩⟩
  swap
  · unfold Successive Twin
    decide
  rintro x y z w hx ⟨tx, ty, tz, tw, hxy, hyz, hzw, -, -, -⟩
  have a := tmod x tx hx
  have b := tmod y ty (by omega)
  have c := tmod z tz (by omega)
  have d := tmod w tw (by omega)
  by_contra hlt
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    rcases d with d | d | d <;> omega

end OMA.A350542proof

theorem OMA.solution : type_of% @OMA.S_oeis_a350542.main := OMA.A350542proof.thm
