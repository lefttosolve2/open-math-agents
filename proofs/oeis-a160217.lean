import OMAStatements.S_oeis_a160217

namespace GreedyDyadicCoalescence

open OMA.S_oeis_a160217

private theorem q0 {n : ℕ} (hn : Odd n) : inA n := by
  unfold inA
  rw [padicValNat.eq_zero_of_not_dvd (p := 2) (by
    intro h
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h))]
  decide

private theorem q1 {n : ℕ} (hn : 0 < n) : inA (2 * n) ↔ ¬ inA n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold inA
  rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hn.ne', padicValNat_self]
  simp [Nat.even_iff]
  omega

private theorem q2 (r : ℕ) {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ r) :
    inA (n + 2 ^ r) ↔ inA n := by
  induction r generalizing n with
  | zero => simp at hlt; omega
  | succ r ih =>
    have hpow : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
    rw [hpow] at hlt ⊢
    rcases Nat.even_or_odd n with he | ho
    · rcases he with ⟨k, hk⟩
      have hk' : n = 2 * k := by omega
      have hkp : 0 < k := by omega
      have hkl : k < (2 : ℕ) ^ r := by omega
      rw [hk', ← Nat.mul_add, q1 (by positivity : 0 < k + 2 ^ r), q1 hkp]
      exact not_congr (ih hkp hkl)
    · have h := q0 ho
      have hs : Odd (n + 2 * 2 ^ r) := by rw [Nat.odd_iff] at ho ⊢; omega
      exact iff_of_true (q0 hs) h

private def q3 (previous index candidate : ℕ) : Prop :=
  previous < candidate ∧ (inA candidate ↔ inA index)

private theorem q4 (previous index : ℕ) :
    {k | q3 previous index k}.Nonempty := by
  have ho : Odd (2 * previous + 1) := ⟨previous, by omega⟩
  have ha := q0 ho
  by_cases h : inA index
  · exact ⟨2 * previous + 1, by omega, iff_of_true ha h⟩
  · have he : ¬ inA (2 * (2 * previous + 1)) :=
      (not_congr (q1 (by omega : 0 < 2 * previous + 1))).2 (not_not.mpr ha)
    exact ⟨2 * (2 * previous + 1), by omega, iff_of_false he h⟩

private theorem q5 (m n : ℕ) :
    q3 (seq m (n + 1)) (n + 2) (seq m (n + 2)) := by
  rw [seq]
  exact Nat.sInf_mem (q4 _ _)

private theorem q6 {m n k : ℕ}
    (hk : q3 (seq m (n + 1)) (n + 2) k) : seq m (n + 2) ≤ k := by
  rw [seq]
  exact Nat.sInf_le (s := {j | q3 (seq m (n + 1)) (n + 2) j}) hk

private theorem q7 {l m : ℕ} (hlm : l ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    seq l n ≤ seq m n := by
  induction n, hn using Nat.le_induction with
  | base => simpa [seq] using hlm
  | succ n hn ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have he := q5 m i
    exact q6 ⟨ih.trans_lt he.1, he.2⟩

private theorem q8 {m r n : ℕ} (hm : m ≤ 2 ^ r + 1) (hn : 1 ≤ n)
    (h : n < 2 ^ r) : seq m n ≤ n + 2 ^ r := by
  induction n, hn using Nat.le_induction with
  | base => simpa [seq, Nat.add_comm] using hm
  | succ n hn ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hi : i + 1 < 2 ^ r := by omega
    have hp := ih hi
    exact q6 ⟨by omega, q2 r (by omega) h⟩

private instance (n : ℕ) : Decidable (inA n) := by
  unfold inA
  infer_instance

private def q9 (n : ℕ) : ℕ :=
  if inA n then 2 * n + 1 else 2 * n + 2

private theorem qa (n : ℕ) : 2 * n + 1 ≤ q9 n ∧ q9 n ≤ 2 * n + 2 := by
  by_cases h : inA n <;> simp [q9, h]

private theorem qb (n : ℕ) :
    q3 (q9 n) (n + 1) (q9 (n + 1)) := by
  have hlo := (qa (n + 1)).1
  have hhi := (qa n).2
  refine ⟨by omega, ?_⟩
  by_cases h : inA (n + 1)
  · rw [q9, if_pos h]
    exact iff_of_true (q0 ⟨n + 1, by omega⟩) h
  · have he : Even (n + 1) := by
      by_contra hn
      exact h (q0 (Nat.not_even_iff_odd.mp hn))
    have ho : Odd (n + 2) := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
    rw [q9, if_neg h, show 2 * (n + 1) + 2 = 2 * (n + 2) by omega,
      q1 (by omega : 0 < n + 2)]
    exact iff_of_false (not_not.mpr (q0 ho)) h

private theorem qc {n k : ℕ} (hk : q3 (q9 n) (n + 1) k) :
    q9 (n + 1) ≤ k := by
  by_contra! h
  have hlo := (qa n).1
  have hbelow : 2 * n + 1 < k := hlo.trans_lt hk.1
  have he := q1 (by omega : 0 < n + 1)
  by_cases t : inA (n + 1)
  · rw [q9, if_pos t] at h
    have h' : k = 2 * (n + 1) := by omega
    exact (he.mp (h' ▸ hk.2.mpr t)) t
  · rw [q9, if_neg t] at h
    have h' : k = 2 * (n + 1) ∨ k = 2 * (n + 1) + 1 := by omega
    rcases h' with rfl | rfl
    · exact t (hk.2.mp (he.mpr t))
    · exact t (hk.2.mp (q0 ⟨n + 1, by omega⟩))

private theorem qd {n : ℕ} (hn : 1 ≤ n) : a n = q9 n := by
  unfold a
  induction n, hn using Nat.le_induction with
  | base => simp [seq, q9, q0 (by decide : Odd (1 : ℕ))]
  | succ n hn ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hi := qb (i + 1)
    change q3 (q9 (i + 1)) (i + 2) (q9 (i + 2)) at hi
    rw [← ih] at hi
    apply le_antisymm (q6 hi)
    have he := q5 3 i
    rw [ih] at he
    exact qc he

private theorem qe {m n : ℕ} (hn : 1 ≤ n) (he : seq m n = a n) :
    ∀ k, n ≤ k → seq m k = a k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact he
  | succ k hk ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (hn.trans hk)
    change seq m (i + 2) = a (i + 2)
    unfold a at ih ⊢
    rw [seq, seq, ih]

theorem solution : type_of% @OMA.S_oeis_a160217.main := by
  intro m hm _
  let P := (2 : ℕ) ^ (m + 2)
  let d := P - 2
  have hP : P = 4 * 2 ^ m := by
    dsimp [P]
    rw [pow_add]
    ring
  have hpos : 0 < (2 : ℕ) ^ m := by positivity
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hdP : d < P := by dsimp [d]; omega
  have ht : ¬ inA d := by
    have he : d = 2 * (2 * 2 ^ m - 1) := by dsimp [d]; omega
    have hor : Odd (2 * 2 ^ m - 1) := by rw [Nat.odd_iff]; omega
    rw [he, q1 (by omega)]
    exact not_not.mpr (q0 hor)
  have hpow : m ≤ (2 : ℕ) ^ m := (Nat.lt_two_pow_self).le
  have hbound : m ≤ 2 ^ (m + 2) + 1 := by change m ≤ P + 1; omega
  have hhi : seq m d ≤ d + P := q8 hbound hd hdP
  have hlo : a d ≤ seq m d := q7 hm.le hd
  have he : a d = d + P := by
    rw [qd hd, q9, if_neg ht]
    dsimp [d]
    omega
  exact ⟨d, fun k hk => qe hd (le_antisymm (hhi.trans_eq he.symm) hlo) k hk.le⟩

end GreedyDyadicCoalescence

theorem OMA.solution : type_of% @OMA.S_oeis_a160217.main :=
  GreedyDyadicCoalescence.solution
