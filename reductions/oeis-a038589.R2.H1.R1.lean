import OMAReductions.R_oeis_a038589_R2

-- Reduction oeis-a038589.R2.H1.R1 of step oeis-a038589.R2.H1
-- Credit: @tylerdegroff

namespace OMA.R_oeis_a038589_R2_H1_R1

open Finset OMA.S_oeis_a038589

/-- Hirschhorn, Three classical results on representations of a number, (3). -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    (({p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = m} : Set (ℤ × ℤ)).ncard : ℝ) =
      6 * (((m.divisors.filter (fun d => d % 3 = 1)).card : ℝ) -
        ((m.divisors.filter (fun d => d % 3 = 2)).card : ℝ))

/-- Reindex divisors in a nonzero residue class by their quotient. -/
def H2 : Prop :=
  ∀ m q r : ℕ, 0 < m → 0 < r → r < q →
    ((m.divisors.filter (fun d => d % q = r)).card : ℝ) =
      ∑ k ∈ range m, if q * k + r ∣ m then (1 : ℝ) else 0

lemma finite_ball (n : ℕ) :
    {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (n : ℤ)}.Finite := by
  let I := Set.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  have fi : I.Finite := Set.finite_Icc _ _
  apply (fi.prod fi).subset
  rintro ⟨x,y⟩ h
  change x ^ 2 + x * y + y ^ 2 ≤ (n : ℤ) at h
  have hx : x ^ 2 ≤ 2 * (n : ℤ) := by nlinarith [sq_nonneg (x + y), sq_nonneg y]
  have hy : y ^ 2 ≤ 2 * (n : ℤ) := by nlinarith [sq_nonneg (x + y), sq_nonneg x]
  change (_ ≤ x ∧ x ≤ _) ∧ (_ ≤ y ∧ y ≤ _)
  constructor <;> constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1),
    sq_nonneg (y - 1), sq_nonneg (y + 1)]

lemma increment (n : ℕ) :
    a (n+1) = a n + ({p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 =
      ((n+1 : ℕ) : ℤ)} : Set (ℤ × ℤ)).ncard := by
  unfold a
  let B := {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (n : ℤ)}
  let S := {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = ((n+1 : ℕ) : ℤ)}
  have fs : S.Finite := (finite_ball (n+1)).subset fun _ h => le_of_eq h
  have dis : Disjoint B S := by
    rw [Set.disjoint_left]
    intro p hp hs
    simp only [B, S, Set.mem_ofPred_eq] at hp hs
    omega
  rw [← Set.ncard_union_eq dis (finite_ball n) fs]
  congr 1
  ext p
  simp only [B, S, Set.mem_ofPred_eq, Set.mem_union]
  omega

lemma jump (n d : ℕ) (hd : 0 < d) :
    (((n+1) / d : ℕ) : ℝ) = ((n / d : ℕ) : ℝ) + if d ∣ n+1 then 1 else 0 := by
  have lo := Nat.div_mul_le_self n d
  have hi := Nat.lt_mul_div_succ n hd
  by_cases h : d ∣ n+1
  · obtain ⟨k, hk⟩ := h
    have eq : k = n / d + 1 := by
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [hk.symm, mul_add, mul_one]
      have hlt : n / d < k := (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)
      have le := Nat.mul_le_mul_left d hlt
      nlinarith
    rw [if_pos (show d ∣ n + 1 from ⟨k, hk⟩), hk, Nat.mul_div_cancel_left _ hd, eq]
    push_cast
    rfl
  · have strict : n+1 < d * (n / d + 1) := by
      have ne : n+1 ≠ d * (n / d + 1) := fun e => h ⟨_, e⟩
      omega
    have eq : (n+1) / d = n / d := by
      have upper := (Nat.div_lt_iff_lt_mul hd).mpr
        (show n+1 < (n / d + 1) * d by nlinarith)
      exact le_antisymm (Nat.le_of_lt_succ upper) (Nat.div_le_div_right (Nat.le_succ n))
    rw [if_neg h, eq, add_zero]

theorem main : H1 → H2 → OMA.R_oeis_a038589_R2.H1 := by
  intro shell reindex n
  induction n with
  | zero =>
    have origin : {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ ((0 : ℕ) : ℤ)} =
        {(0,0)} := by
      ext ⟨x,y⟩
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro h
        constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl,rfl⟩
        norm_num
    unfold a
    rw [origin]
    simp
  | succ n ih =>
    rw [increment, Nat.cast_add, ih, shell _ (by omega), reindex _ 3 1 (by omega) (by decide)
      (by decide), reindex _ 3 2 (by omega) (by decide) (by decide)]
    rw [sum_range_succ (n := n+1)]
    have z1 : (n+1) / (3*(n+1)+1) = 0 := Nat.div_eq_of_lt (by omega)
    have z2 : (n+1) / (3*(n+1)+2) = 0 := Nat.div_eq_of_lt (by omega)
    rw [z1, z2, sub_self, add_zero]
    have aux : ∀ k : ℕ,
        (((n+1)/(3*k+1) : ℕ) : ℝ) - (((n+1)/(3*k+2) : ℕ) : ℝ) =
        (((n/(3*k+1) : ℕ) : ℝ) - ((n/(3*k+2) : ℕ) : ℝ)) +
        ((if 3*k+1 ∣ n+1 then (1 : ℝ) else 0) - (if 3*k+2 ∣ n+1 then (1 : ℝ) else 0)) := by
      intro k
      rw [jump n _ (by omega), jump n _ (by omega)]
      ring
    simp_rw [aux]
    rw [sum_add_distrib, sum_sub_distrib (f := fun k => if 3*k+1 ∣ n+1 then (1 : ℝ) else 0)]
    ring

end OMA.R_oeis_a038589_R2_H1_R1
