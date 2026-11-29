import OMAStatements.S_oeis_a270928

-- Reduction oeis-a270928.R1 of A270928: n = T(x-1) + T(y-1) + T(z-1) with one of x, y, z prime.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves that 225 is not representable (exhaustive over x <= y <= z <= 22) and gives
-- explicit representations for every other 1 <= n <= 250. H1, H2: every n > 250 is representable,
-- split by parity.

namespace OMA.R_oeis_a270928_R1

open OMA.S_oeis_a270928

def H1 : Prop := ∀ n : ℕ, 250 < n → Even n → IsRepresentable n

def H2 : Prop := ∀ n : ℕ, 250 < n → Odd n → IsRepresentable n

lemma no225 : ¬ IsRepresentable 225 := by
  rintro ⟨x, y, z, hx, hxy, hyz, hp, hs⟩
  have hz : z < 23 := by
    by_contra hz
    have : 23 * 22 ≤ z * (z - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hy : y < 23 := by omega
  have hx' : x < 23 := by omega
  interval_cases z <;> interval_cases y <;> interval_cases x <;> first | omega | (norm_num at hp)

set_option maxHeartbeats 4000000 in
lemma smallA (n : ℕ) (h1 : 1 ≤ n) (hle : n ≤ 224) : IsRepresentable n := by
  unfold IsRepresentable
  interval_cases n
  · exact ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 9, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 9, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 8, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 11, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 11, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 12, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 11, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 12, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 11, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 14, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 12, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 14, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 4000000 in
lemma smallB (n : ℕ) (h1 : 226 ≤ n) (hle : n ≤ 250) : IsRepresentable n := by
  unfold IsRepresentable
  interval_cases n
  · exact ⟨11, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 11, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 11, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 12, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 13, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 16, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma small (n : ℕ) (h1 : 1 ≤ n) (hle : n ≤ 250) (h225 : n ≠ 225) : IsRepresentable n := by
  rcases (show n ≤ 224 ∨ 226 ≤ n by omega) with h | h
  · exact smallA n h1 h
  · exact smallB n h hle

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270928.main := by
  intro hA hB n hn
  constructor
  · rintro hr rfl
    exact no225 hr
  · intro h225
    by_cases hle : n ≤ 250
    · exact small n hn hle h225
    · rcases Nat.even_or_odd n with he | ho
      · exact hA n (by omega) he
      · exact hB n (by omega) ho

end OMA.R_oeis_a270928_R1
