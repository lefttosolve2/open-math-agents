import OMAReductions.R_oeis_a099501_R1

/-!
OEIS A099501, Granville and Selfridge's three-element question.
Reduction of oeis-a099501.R1.H2 by @manolosake.

Take 2a² ≤ n² < 2(a+1)². Apart from a singleton, the middle range
is covered by a(2a+1), 2a(a+1), (a+1)(2a+1). If this triple crosses
an endpoint, the gap from n² to 2a², or from (n+1)² to 2(a+1)²,
is at most 3a-2n or 3(a+1)-2(n+1), respectively.

There are further triples around 72s²: take the three corners other
than 72s² in the multiplication table {8s,8s±1} × {9s,9s±1}.
These remove a residue class on each side. Only the two narrow
ranges specified below remain as open hypotheses.
-/

namespace OMA.R_oeis_a099501_R1_H2_R1

/-- The lower endpoint is close to twice a square, outside the minus construction. -/
def H1 : Prop := ∀ n a : ℕ, 30 < n → 2 * a ^ 2 ≤ n ^ 2 →
    n ^ 2 + 2 * n ≤ 2 * a ^ 2 + 3 * a → a % 6 ≠ 5 →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2

/-- The upper endpoint is close to twice a square, outside the plus construction. -/
def H2 : Prop := ∀ n b : ℕ, 30 < n → (n + 1) ^ 2 ≤ 2 * b ^ 2 →
    2 * b ^ 2 + 1 ≤ n ^ 2 + 3 * b → b % 6 ≠ 1 →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2

theorem triple {n x y z m : ℕ} (lo : n ^ 2 < x) (xy : x < y) (yz : y < z)
    (hi : z < (n + 1) ^ 2) (e : x * y * z = 2 * m ^ 2) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have xz := xy.trans yz
  refine ⟨{x,y,z}, ⟨x, by simp⟩, ?_, ?_, m, ?_⟩
  · intro i h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [Finset.mem_Icc]
    omega
  · simp [xy.ne, yz.ne, xz.ne]
  · rw [Finset.prod_insert (by simp [xy.ne, xz.ne]), Finset.prod_insert (by simp [yz.ne]),
      Finset.prod_singleton, ← mul_assoc, e]

theorem minusCorners (n s : ℕ) (h : 1 ≤ s)
    (low : 2 * (6 * s - 1) ^ 2 ≤ n ^ 2)
    (high : n ^ 2 + 2 * n ≤ 2 * (6 * s - 1) ^ 2 + 3 * (6 * s - 1)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have a : 6 * s - 1 + 1 = 6 * s := by omega
  have b : 8 * s - 1 + 1 = 8 * s := by omega
  have c : 9 * s - 1 + 1 = 9 * s := by omega
  have ns : 8 * s ≤ n + 1 := by
    by_contra! H
    have near : 6 * s - 1 ≤ n := by nlinarith
    nlinarith [Nat.pow_le_pow_left (show n + 2 ≤ 8 * s by omega) 2,
      congrArg (fun t : ℕ => t ^ 2) a, Nat.mul_le_mul_left s a.le]
  apply triple (x := (8*s-1)*(9*s-1)) (y := 9*s*(8*s-1)) (z := 8*s*(9*s-1))
    (m := 6*s*(8*s-1)*(9*s-1))
  · nlinarith [congrArg (fun t : ℕ => t ^ 2) a, congrArg (fun t : ℕ => t*s) a,
      congrArg (fun t : ℕ => t*(9*s-1)) b, congrArg (fun t : ℕ => t*s) c]
  · exact Nat.mul_lt_mul_of_pos_left (by omega : 9*s-1 < 9*s) (by omega : 0 < 8*s-1)
      |>.trans_eq (mul_comm _ _)
  · nlinarith [congrArg (fun t : ℕ => t*s) b, congrArg (fun t : ℕ => t*s) c]
  · nlinarith [congrArg (fun t : ℕ => t ^ 2) a, congrArg (fun t : ℕ => t*s) a,
      congrArg (fun t : ℕ => t*s) c]
  · ring

theorem plusCorners (n s : ℕ) (h : 1 ≤ s)
    (high : (n + 1) ^ 2 ≤ 2 * (6 * s + 1) ^ 2)
    (low : 2 * (6 * s + 1) ^ 2 + 1 ≤ n ^ 2 + 3 * (6 * s + 1)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have ns : 8 * s < n := by
    by_contra! H
    nlinarith [Nat.pow_le_pow_left H 2]
  apply triple (x := 8*s*(9*s+1)) (y := 9*s*(8*s+1)) (z := (8*s+1)*(9*s+1))
    (m := 6*s*(8*s+1)*(9*s+1))
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · ring

theorem main : H1 → H2 → OMA.R_oeis_a099501_R1.H2 := by
  intro lower upper n hn _
  let a := Nat.sqrt (n ^ 2 / 2)
  have lo : 2 * a ^ 2 ≤ n ^ 2 := by
    have q : a ^ 2 ≤ n ^ 2 / 2 := by rw [sq a]; exact Nat.sqrt_le _
    omega
  have hi : n ^ 2 < 2 * (a + 1) ^ 2 := by
    have q : n ^ 2 / 2 < (a + 1) ^ 2 := by rw [sq (a+1)]; exact Nat.lt_succ_sqrt _
    omega
  have ha : 1 ≤ a := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 31 ≤ n by omega) 2
    nlinarith [show a = 0 by omega]
  by_cases small : 2 * (a + 1) ^ 2 < (n + 1) ^ 2
  · refine ⟨{2 * (a + 1) ^ 2}, ⟨_, Finset.mem_singleton_self _⟩, ?_, by simp, a + 1, by simp⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
  by_cases right : 2 * a ^ 2 + a ≤ n ^ 2
  · have hh : 2 * (a + 1) ^ 2 + 1 ≤ n ^ 2 + 3 * (a + 1) := by nlinarith
    by_cases e : (a + 1) % 6 = 1
    · obtain ⟨s, hs, eq⟩ : ∃ s : ℕ, 1 ≤ s ∧ a + 1 = 6 * s + 1 :=
        ⟨(a+1)/6, by omega, by omega⟩
      rw [eq] at small hh
      exact plusCorners n s hs (le_of_not_gt small) hh
    · exact upper n (a + 1) hn (le_of_not_gt small) hh e
  by_cases left : n ^ 2 + 2 * n ≤ 2 * a ^ 2 + 3 * a
  · by_cases e : a % 6 = 5
    · obtain ⟨s, hs, eq⟩ : ∃ s : ℕ, 1 ≤ s ∧ a = 6 * s - 1 :=
        ⟨a/6+1, by omega, by omega⟩
      rw [eq] at lo left
      exact minusCorners n s hs lo left
    · exact lower n a hn lo left e
  apply triple (x := a*(2*a+1)) (y := 2*a*(a+1)) (z := (a+1)*(2*a+1))
    (m := a*(a+1)*(2*a+1))
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · ring

end OMA.R_oeis_a099501_R1_H2_R1

