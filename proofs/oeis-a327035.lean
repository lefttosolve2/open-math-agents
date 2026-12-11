import OMAStatements.S_oeis_a327035
import Mathlib

open OMA.S_oeis_a327035

theorem OMA.a327035_rec (n : ℕ) : a (n + 6) = a (n + 3) + a n := rfl

theorem OMA.a327035_closed (m : ℕ) :
    a (3 * m) = Nat.fib (m + 1) ∧ a (3 * m + 1) = Nat.fib (m + 1) ∧
      a (3 * m + 2) = Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl⟩
    | k + 2 =>
      obtain ⟨h0, h1, h2⟩ := ih k (by omega)
      obtain ⟨g0, g1, g2⟩ := ih (k + 1) (by omega)
      have f1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have f2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 2) = 3 * k + 6 by ring, OMA.a327035_rec,
          show 3 * k + 3 = 3 * (k + 1) by ring, g0, h0, show k + 2 + 1 = k + 3 by rfl, f1]
        ring
      · rw [show 3 * (k + 2) + 1 = (3 * k + 1) + 6 by ring, OMA.a327035_rec,
          show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring, g1, h1, show k + 2 + 1 = k + 3 by rfl, f1]
        ring
      · rw [show 3 * (k + 2) + 2 = (3 * k + 2) + 6 by ring, OMA.a327035_rec,
          show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring, g2, h2, f2]
        ring

theorem OMA.a327035_sorted (l : List ℕ) (p q r s : ℕ) (hperm : l.Perm [p, q, r, s])
    (h1 : p ≤ q) (h2 : q ≤ r) (h3 : r ≤ s) :
    List.insertionSort (· ≤ ·) l = [p, q, r, s] := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort _ l
  · have e1 : p ≤ r := by omega
    have e2 : p ≤ s := by omega
    have e3 : q ≤ s := by omega
    simp [List.pairwise_cons, h1, h2, h3, e1, e2, e3]
  · exact (List.perm_insertionSort _ l).trans hperm

theorem OMA.a327035_w0 (x y : ℕ) (hxy : x ≤ y) : MaxIsSumOfTwoMin y y x (x + y) := by
  unfold MaxIsSumOfTwoMin
  rw [OMA.a327035_sorted [y, y, x, x + y] x y y (x + y)
    ((List.Perm.cons y (List.Perm.swap x y [x + y])).trans (List.Perm.swap x y [y, x + y]))
    hxy le_rfl (by omega)]
  simp

theorem OMA.a327035_w1 (x y : ℕ) (hxy : x ≤ y) : MaxIsSumOfTwoMin y x (x + y) (x + y) := by
  unfold MaxIsSumOfTwoMin
  rw [OMA.a327035_sorted [y, x, x + y, x + y] x y (x + y) (x + y)
    (List.Perm.swap x y [x + y, x + y]) hxy (by omega) le_rfl]
  simp

theorem OMA.a327035_w2 (x y : ℕ) (hxy : x ≤ y) : MaxIsSumOfTwoMin x (x + y) (x + y) y := by
  unfold MaxIsSumOfTwoMin
  rw [OMA.a327035_sorted [x, x + y, x + y, y] x y (x + y) (x + y)
    (List.Perm.cons x ((List.Perm.cons (x + y) (List.Perm.swap y (x + y) [])).trans
      (List.Perm.swap y (x + y) [x + y]))) hxy (by omega) le_rfl]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
    obtain ⟨h0, h1, h2⟩ := OMA.a327035_closed m
    interval_cases r
    · exact ⟨m + 1, by simpa using h0⟩
    · exact ⟨m + 1, h1⟩
    · exact ⟨m, h2⟩
  · intro B
    refine ⟨3 * (B + 5), ?_⟩
    rw [(OMA.a327035_closed (B + 5)).1]
    have := Nat.le_fib_self (n := B + 5 + 1) (by omega)
    omega
  · intro n
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
    obtain ⟨h0, h1, h2⟩ := OMA.a327035_closed m
    obtain ⟨g0, g1, g2⟩ := OMA.a327035_closed (m + 1)
    have f : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
    interval_cases r
    · rw [show 3 * m + 0 = 3 * m by ring, show 3 * m + 3 = 3 * (m + 1) by ring, h0, h1, h2, g0,
        show m + 1 + 1 = m + 2 by rfl, f]
      exact OMA.a327035_w0 _ _ hle
    · rw [show 3 * m + 1 + 1 = 3 * m + 2 by ring, show 3 * m + 1 + 2 = 3 * (m + 1) by ring,
        show 3 * m + 1 + 3 = 3 * (m + 1) + 1 by ring, h1, h2, g0, g1,
        show m + 1 + 1 = m + 2 by rfl, f]
      exact OMA.a327035_w1 _ _ hle
    · rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring, show 3 * m + 2 + 2 = 3 * (m + 1) + 1 by ring,
        show 3 * m + 2 + 3 = 3 * (m + 1) + 2 by ring, h2, g0, g1, g2,
        show m + 1 + 1 = m + 2 by rfl, f]
      exact OMA.a327035_w2 _ _ hle
