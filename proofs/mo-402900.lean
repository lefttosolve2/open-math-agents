import OMAStatements.S_mo_402900
import Mathlib

/- For each prime `q ∈ {2, 3, 5, 7}` and each excluded residue of `m`, one of the offsets `s` makes
`m + s` a proper multiple of `q`, so it could not be prime. -/
theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm h
  have nd : ∀ q s : ℕ, q.Prime → q ≤ 7 → s ∈ OMA.S_mo_402900.offsets → ¬ q ∣ m + s := by
    intro q s hq hq7 hs hd
    have e := (Nat.prime_dvd_prime_iff_eq hq (h s hs)).mp hd
    have hs1 : 1 ≤ s := by
      simp only [OMA.S_mo_402900.offsets, Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    omega
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have m1 : ∀ s : ℕ, s ∈ ({1, 31, 33, 39, 63, 91, 159, 169, 219, 235} : Finset ℕ) →
      s ∈ OMA.S_mo_402900.offsets := fun s hs => hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a1 := nd 2 1 p2 (by norm_num) (m1 1 (by decide))
    omega
  · have b1 := nd 3 33 p3 (by norm_num) (m1 33 (by decide))
    have b2 := nd 3 1 p3 (by norm_num) (m1 1 (by decide))
    omega
  · have c1 := nd 5 235 p5 (by norm_num) (m1 235 (by decide))
    have c2 := nd 5 1 p5 (by norm_num) (m1 1 (by decide))
    have c3 := nd 5 33 p5 (by norm_num) (m1 33 (by decide))
    have c4 := nd 5 39 p5 (by norm_num) (m1 39 (by decide))
    omega
  · have d1 := nd 7 63 p7 (by norm_num) (m1 63 (by decide))
    have d2 := nd 7 1 p7 (by norm_num) (m1 1 (by decide))
    have d3 := nd 7 219 p7 (by norm_num) (m1 219 (by decide))
    have d4 := nd 7 31 p7 (by norm_num) (m1 31 (by decide))
    have d5 := nd 7 39 p7 (by norm_num) (m1 39 (by decide))
    have d6 := nd 7 33 p7 (by norm_num) (m1 33 (by decide))
    omega
