import OMAStatements.S_oeis_a211175
import Mathlib

/-!
# Proof of oeis-a211175

Under the assumption that `primeIndices` is finite, picks its greatest element
`last` (note `1 ∈ primeIndices` since `1^2 + 1 = 2` is prime), and proves that
the prime divisors of composite `k^2 + 1` for `k > last` are precisely `2` and
the primes `p ≡ 1 (mod 4)` via `ZMod.exists_sq_eq_neg_one_iff`.
-/

namespace OMA.P_oeis_a211175

open OMA.S_oeis_a211175

end OMA.P_oeis_a211175

theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  intro hfin
  have hne : OMA.S_oeis_a211175.primeIndices.Nonempty :=
    ⟨1, by change Nat.Prime (1 ^ 2 + 1); norm_num⟩
  let s := hfin.toFinset
  have hsne : s.Nonempty := by simpa [s] using hne
  let last := s.max' hsne
  have hlast_mem : last ∈ OMA.S_oeis_a211175.primeIndices :=
    (hfin.mem_toFinset).mp (Finset.max'_mem s hsne)
  have hlast_max : ∀ k ∈ OMA.S_oeis_a211175.primeIndices, k ≤ last := fun k hk =>
    Finset.le_max' s k ((hfin.mem_toFinset).mpr hk)
  refine ⟨last, ⟨hlast_mem, hlast_max⟩, ?_⟩
  ext p
  simp only [OMA.S_oeis_a211175.row, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, k, _, _, _, hdvd⟩
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      refine ⟨hp, ?_⟩
      have : Fact p.Prime := ⟨hp⟩
      have hmod0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (k ^ 2 + 1) p).mpr hdvd
      have hsq : (-1 : ZMod p) = (k : ZMod p) * (k : ZMod p) := by
        push_cast at hmod0
        linear_combination -hmod0
      have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(k : ZMod p), hsq⟩
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      omega
  · rintro (rfl | ⟨hp, hp4⟩)
    · refine ⟨Nat.prime_two, 2 * last + 1, by omega, WithTop.coe_lt_top _, ?_, ?_⟩
      · intro hpr
        have hle := hlast_max (2 * last + 1) hpr
        omega
      · exact ⟨2 * last ^ 2 + 2 * last + 1, by ring⟩
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
      let k := (last + 1) * p + y.val
      have hk_gt : last < k := by
        have hp2 := hp.two_le
        dsimp [k]
        nlinarith
      refine ⟨hp, k, hk_gt, WithTop.coe_lt_top _, ?_, ?_⟩
      · intro hpr
        have hle := hlast_max k hpr
        omega
      · rw [← ZMod.natCast_eq_zero_iff]
        dsimp [k]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        linear_combination -hy
