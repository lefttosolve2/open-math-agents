import OMAReductions.R_oeis_a224274_R1_H2_R1

-- Credit: @wangjinyuan
-- A reduction of the even, carry-free case to a binary local calculation
-- and the sparse family n = 2 * (2 ^ (2 * r + 1) + 1) / 3.

namespace OMA.R_oeis_a224274_R1_H2_R1_H1_R1

open OMA.S_oeis_a224274

-- The binary local calculation. Its informal proof uses
-- v_2(a(n)) = popcount(3*n) - 2 and odd factorials modulo 64.
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    (∀ e : ℕ, 2 ^ e ∣ n → a n ≡ 1 [MOD (2 ^ e) ^ 3]) →
    ∃ r : ℕ, 1 ≤ r ∧ n = 2 * ((2 ^ (2 * r + 1) + 1) / 3)

-- The remaining even indices, with the parent's carry-free condition.
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    let n := 2 * ((2 ^ (2 * r + 1) + 1) / 3)
    4 ≤ n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (a n ≡ 1 [MOD n ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1.H1 := by
  intro hlocal hfamily n hn heven hcuts hcong
  have htwo (e : ℕ) (he : 2 ^ e ∣ n) : a n ≡ 1 [MOD (2 ^ e) ^ 3] := by
    apply hcong.of_dvd
    obtain ⟨q, hq⟩ := he
    refine ⟨q ^ 3, ?_⟩
    rw [hq]
    ring
  obtain ⟨r, hr, rfl⟩ := hlocal n hn heven htwo
  exact hfamily r hr hn hcuts hcong

end OMA.R_oeis_a224274_R1_H2_R1_H1_R1
