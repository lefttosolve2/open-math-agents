import OMAStatements.S_oeis_a395338

namespace OMA.R_oeis_a395338_R1

private theorem pell_suffix {p t : ℕ} (hp : 9 < p) (heq : p ^ 2 = 10 * t ^ 2 + 9) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ IsSquare x ∧ IsSquare y ∧
      p ^ 2 = x * 10 ^ (Nat.digits 10 y).length + y := by
  have hlarge : 3 < t := by
    by_contra! ht
    have ht2 : t ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left ht 2
    have hp2 : 10 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  refine ⟨t ^ 2, 9, by positivity, by decide, ?_, (isSquare_iff_exists_sq _).mpr ⟨t, rfl⟩,
    (isSquare_iff_exists_sq _).mpr ⟨3, rfl⟩, ?_⟩
  · have h := Nat.pow_lt_pow_left hlarge (show 2 ≠ 0 by decide)
    omega
  · have hlen : (Nat.digits 10 9).length = 1 := by decide
    rw [hlen, pow_one, mul_comm]
    exact heq

/-- Unbounded prime values in the Pell and exponential families from OEIS A395338. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧
    ((∃ t : ℕ, p ^ 2 = 10 * t ^ 2 + 9) ∨
      ∃ k : ℕ, let u := 5 * 10 ^ k; p = u ^ 2 + (u - 1) ^ 2)

/-- The square of a positive-length string of maximal digits has twice its length. -/
def H2 : Prop :=
  ∀ b k : ℕ, 3 ≤ b → 0 < k → (Nat.digits b ((b ^ k - 1) ^ 2)).length = 2 * k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395338.main := by
  intro hprimes hdigits
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp, hprime, hpell | ⟨k, hfamily⟩⟩ := hprimes (max N 9)
  · obtain ⟨t, heq⟩ := hpell
    exact ⟨p, ⟨hprime, pell_suffix ((le_max_right N 9).trans_lt hp) heq⟩,
      (le_max_left N 9).trans_lt hp⟩
  · let u := 5 * 10 ^ k
    let v := u - 1
    let t := 2 * u - 1
    change p = u ^ 2 + v ^ 2 at hfamily
    have hpow : 0 < 10 ^ k := by positivity
    have hu : 5 ≤ u := by dsimp [u]; omega
    have huv : u = v + 1 := by dsimp [v]; omega
    have ht : t = 2 * v + 1 := by dsimp [t, v]; omega
    have hbase : 10 ^ (k + 1) = 2 * u := by
      simp only [pow_succ, u]
      ring
    have htbase : t = 10 ^ (k + 1) - 1 := by rw [hbase]
    have hlen : (Nat.digits 10 (t ^ 2)).length = 2 * (k + 1) := by
      rw [htbase]
      exact hdigits 10 (k + 1) (by decide) (by omega)
    have hv : 0 < v := by omega
    have hlt : v < t := by omega
    have hsq : v ^ 2 < t ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    refine ⟨p, ⟨hprime, v ^ 2, t ^ 2, pow_pos hv 2, pow_pos (hv.trans hlt) 2, hsq.ne,
      (isSquare_iff_exists_sq _).mpr ⟨v, rfl⟩, (isSquare_iff_exists_sq _).mpr ⟨t, rfl⟩, ?_⟩,
      (le_max_left N 9).trans_lt hp⟩
    rw [hlen, mul_comm 2 (k + 1), pow_mul, hbase, hfamily, ht, huv]
    ring

end OMA.R_oeis_a395338_R1
