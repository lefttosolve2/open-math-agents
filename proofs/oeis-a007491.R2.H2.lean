import OMAReductions.R_oeis_a007491_R2
import Mathlib

/-!
The finite range 1 ≤ n ≤ 100 of Legendre: for each such n the list below records the least prime
above n ^ 2, and a case-by-case evaluation confirms that it is prime and lies below (n + 1) ^ 2.
-/

namespace A007491Small

def wit : List ℕ := [0, 2, 5, 11, 17, 29, 37, 53, 67, 83, 101, 127, 149, 173, 197, 227, 257, 293, 331, 367, 401, 443, 487, 541, 577, 631, 677, 733, 787, 853, 907, 967, 1031, 1091, 1163, 1229, 1297, 1373, 1447, 1523, 1601, 1693, 1777, 1861, 1949, 2027, 2129, 2213, 2309, 2411, 2503, 2609, 2707, 2819, 2917, 3037, 3137, 3251, 3371, 3491, 3607, 3727, 3847, 3989, 4099, 4229, 4357, 4493, 4637, 4783, 4903, 5051, 5189, 5333, 5477, 5639, 5779, 5939, 6089, 6247, 6421, 6563, 6733, 6899, 7057, 7229, 7411, 7573, 7753, 7927, 8101, 8287, 8467, 8663, 8837, 9029, 9221, 9413, 9613, 9803, 10007]

theorem check : ∀ n : ℕ, n ≤ 100 → 1 ≤ n →
    n ^ 2 < wit.getD n 0 ∧ wit.getD n 0 < (n + 1) ^ 2 ∧ (wit.getD n 0).Prime := by
  intro n h1 h2
  interval_cases n <;> simp only [wit, List.getD_cons_succ, List.getD_cons_zero] <;> norm_num

end A007491Small

theorem OMA.solution : OMA.R_oeis_a007491_R2.H2 := fun n hle h1 =>
  have h := A007491Small.check n hle h1
  ⟨_, h.1, h.2.1, h.2.2⟩
