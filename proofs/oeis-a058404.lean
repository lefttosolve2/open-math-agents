import OMAStatements.S_oeis_a058404

-- Problem: oeis-a058404, Lang's conjecture a(k,0) = A057084(k).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- By induction p(k,x) and q(k,x) have degree at most k. Composing with x + 1 keeps the
-- coefficient of x^k of a polynomial of degree at most k (Taylor shift), and multiplying by
-- (x + c) moves it to x^(k+1). So the coefficients P_k, Q_k of x^k in p(k), q(k) satisfy
-- P_{k+1} = 4 P_k + 2 P_k + Q_k and Q_{k+1} = 4 P_k + 2 Q_k with P_0 = 1, Q_0 = 2, whence
-- P_{k+2} = 8 P_{k+1} - 8 P_k, P_0 = 1, P_1 = 8, the recurrence of A057084.

namespace A058404Aux

open Polynomial OMA.S_oeis_a058404

theorem comp_shift (f : ℤ[X]) (k : ℕ) (hf : f.natDegree ≤ k) (c : ℤ) :
    (f.comp (X + C c)).coeff k = f.coeff k ∧ (f.comp (X + C c)).natDegree ≤ k := by
  rw [← taylor_apply]
  refine ⟨?_, by rw [natDegree_taylor]; exact hf⟩
  rcases hf.lt_or_eq with h | h
  · rw [coeff_eq_zero_of_natDegree_lt h,
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h)]
  · rw [← h, coeff_taylor_natDegree]
    rfl

theorem lin_mul (a : ℤ) (g : ℤ[X]) (k : ℕ) (hg : g.natDegree ≤ k) :
    ((X + C a) * g).natDegree ≤ k + 1 ∧ ((X + C a) * g).coeff (k + 1) = g.coeff k := by
  constructor
  · calc ((X + C a) * g).natDegree ≤ (X + C a).natDegree + g.natDegree := natDegree_mul_le
      _ ≤ 1 + k := add_le_add (natDegree_X_add_C a).le hg
      _ = k + 1 := by ring
  · rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k + 1), mul_zero, add_zero]

def PQ : ℕ → ℤ × ℤ
  | 0 => (1, 2)
  | k + 1 => (6 * (PQ k).1 + (PQ k).2, 4 * (PQ k).1 + 2 * (PQ k).2)

theorem inv : ∀ k : ℕ, (pq k).1.natDegree ≤ k ∧ (pq k).2.natDegree ≤ k ∧
    (pq k).1.coeff k = (PQ k).1 ∧ (pq k).2.coeff k = (PQ k).2
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pq, PQ]
  | k + 1 => by
    obtain ⟨hp, hq, cp, cq⟩ := inv k
    obtain ⟨cp1, hp1⟩ := comp_shift (pq k).1 k hp 1
    obtain ⟨cq1, hq1⟩ := comp_shift (pq k).2 k hq 1
    obtain ⟨d1, e1⟩ := lin_mul 2 ((pq k).1.comp (X + C 1)) k hp1
    obtain ⟨d2, e2⟩ := lin_mul (2 * ((k : ℤ) + 2)) (pq k).1 k hp
    obtain ⟨d3, e3⟩ := lin_mul 3 ((pq k).2.comp (X + C 1)) k hq1
    obtain ⟨d4, e4⟩ := lin_mul 1 ((pq k).1.comp (X + C 1)) k hp1
    obtain ⟨d5, e5⟩ := lin_mul (2 * ((k : ℤ) + 2)) (pq k).2 k hq
    simp only [pq, PQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply natDegree_add_le_of_degree_le
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans d1
      · exact (natDegree_C_mul_le _ _).trans d2
      · exact d3
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans d4
      · exact (natDegree_C_mul_le _ _).trans d5
    · rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, e1, e2, e3, cp1, cq1, cp, cq]
      ring
    · rw [coeff_add, coeff_C_mul, coeff_C_mul, e4, e5, cp1, cp, cq]

theorem PQ_eq : ∀ k : ℕ, (PQ k).1 = A057084 k ∧ (PQ (k + 1)).1 = A057084 (k + 1)
  | 0 => by simp [PQ, A057084]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := PQ_eq k
    refine ⟨h2, ?_⟩
    have f1 : (PQ (k + 2)).1 = 6 * (PQ (k + 1)).1 + (PQ (k + 1)).2 := rfl
    have f2 : (PQ (k + 1)).2 = 4 * (PQ k).1 + 2 * (PQ k).2 := rfl
    have f3 : (PQ (k + 1)).1 = 6 * (PQ k).1 + (PQ k).2 := rfl
    have f4 : A057084 (k + 2) = 8 * A057084 (k + 1) - 8 * A057084 k := rfl
    show (PQ (k + 2)).1 = A057084 (k + 2)
    rw [f1, f2, f4, ← h1, ← h2, f3]
    ring

theorem main' (k : ℕ) : T k 0 = A057084 k := by
  unfold T
  rw [Nat.sub_zero, (inv k).2.2.1, (PQ_eq k).1]

end A058404Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a058404.main := A058404Aux.main'
