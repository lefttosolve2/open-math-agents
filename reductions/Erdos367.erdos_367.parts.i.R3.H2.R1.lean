import OMAReductions.R_Erdos367_erdos_367_parts_i_R3

namespace OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1

open UniqueFactorizationMonoid

/-- Local comparison. At exponent a ≥ 2 this uses a + 2 ≤ 2a,
and at exponent one both sides contribute the same square. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → 1 ≤ Erdos367.B 2 m ∧
    Erdos367.B 2 m * radical m ^ 2 ≤ m ^ 2

/-- Polynomial radical estimate for the rising factorial, in relative form.
The quotient of the value by its radical should be at most n^(1+1/q). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ n ≥ N,
    (∏ m ∈ Finset.Ico n (n + k), m) ^ q ≤
      radical (∏ m ∈ Finset.Ico n (n + k), m) ^ q * n ^ (q + 1)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R3.H2 := by
  intro localBound growth k hk j
  obtain ⟨N, hN⟩ := growth k hk (2 * (j + 1)) (by omega)
  refine ⟨max N 1, ?_⟩
  intro n hn
  let s := Finset.Ico n (n + k)
  have hm : ∀ m ∈ s, 0 < m := by
    intro m h
    have := (Finset.mem_Ico.mp h).1
    omega
  constructor
  · change 0 < ∏ m ∈ s, Erdos367.B 2 m
    exact Finset.prod_pos fun m h => (localBound m (hm m h)).1
  let F := ∏ m ∈ s, m
  let P := ∏ m ∈ s, Erdos367.B 2 m
  have hr : radical F ≤ ∏ m ∈ s, radical m :=
    Nat.le_of_dvd (Finset.prod_pos fun m _ => Nat.radical_pos m)
      (radical_prod_dvd (s := s) (f := fun m : ℕ => m))
  have hp : P * radical F ^ 2 ≤ F ^ 2 := by
    calc
      _ ≤ P * (∏ m ∈ s, radical m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
      _ = ∏ m ∈ s, (Erdos367.B 2 m * radical m ^ 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ ≤ ∏ m ∈ s, m ^ 2 :=
        Finset.prod_le_prod' fun m h => (localBound m (hm m h)).2
      _ = F ^ 2 := Finset.prod_pow _ _ _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.radical_pos F) (2 * (j + 1)))
  calc
    P ^ (j + 1) * radical F ^ (2 * (j + 1)) = (P * radical F ^ 2) ^ (j + 1) := by
      rw [mul_pow, pow_mul]
    _ ≤ (F ^ 2) ^ (j + 1) := Nat.pow_le_pow_left hp _
    _ = F ^ (2 * (j + 1)) := (pow_mul _ _ _).symm
    _ ≤ radical F ^ (2 * (j + 1)) * n ^ (2 * (j + 1) + 1) := hN n (by omega)
    _ = _ := Nat.mul_comm _ _

end OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1
