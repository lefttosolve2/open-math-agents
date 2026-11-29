import OMAStatements.S_oeis_a391925

/-!
# Proof of the five conjectured row subsequences in A391925

For constants `A`, `B` and carry-state `(u, v)`, consider the predicate
`P A B u v m := A * m + u = product B m ^^^ v`.
Writing `m = 2 * m' + e` with `e < 2`, `P A B u v m` holds iff the low bits match,
`(u + A * e) % 2 = (v ^^^ B * e) % 2`, and `P A B ((u + A * e) / 2) ((v ^^^ B * e) / 2) m'`
holds; at `m = 0`, `P A B u v 0` holds iff `u = v`.

Thus each equation `product B m = A * m` is recognized by a finite automaton reading bits of `m`
from LSB to MSB. For each of the five pairs `(A, B)` and `(C, D)`, we exhibit a finite
bisimulation `R` containing `(0, 0, 0, 0)` together with finite closed dead-state sets `DP`, `DQ`
(states from which no `m` is accepted). Executable boolean checkers verified by `rfl` together
with strong induction on `m` establish all five equivalences.
-/

namespace OEIS_A391925

open OMA.S_oeis_a391925

private theorem product_zero (b : ℕ) : product b 0 = 0 := by
  simp [product]

private theorem product_step (b m e : ℕ) (he : e < 2) :
    product b (2 * m + e) = (e * b) ^^^ (2 * product b m) := by
  have h0 : ((if false then b else 0) ^^^ (2 * 0)) = 0 := by simp
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · have hbit : 2 * m + 0 = Nat.bit false m := by simp [Nat.bit]
    rw [hbit, product, Nat.binaryRec_eq _ _ (Or.inl h0)]
    simp [product]
  · have hbit : 2 * m + 1 = Nat.bit true m := by simp [Nat.bit]
    rw [hbit, product, Nat.binaryRec_eq _ _ (Or.inl h0)]
    simp [product]

private theorem xsplit (Y W : ℕ) : (2 * Y) ^^^ W = 2 * (Y ^^^ (W / 2)) + W % 2 := by
  have e := Nat.div_add_mod ((2 * Y) ^^^ W) (2 ^ 1)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.pow_one] at e
  have h1 : 2 * Y / 2 = Y := by omega
  have h2 : 2 * Y % 2 = 0 := by omega
  rw [h1, h2, Nat.zero_xor] at e
  exact e.symm

private theorem stepP (A B u v m e : ℕ) (he : e < 2) :
    (A * (2 * m + e) + u = product B (2 * m + e) ^^^ v) ↔
      ((u + A * e) % 2 = (v ^^^ B * e) % 2 ∧
        A * m + (u + A * e) / 2 = product B m ^^^ ((v ^^^ B * e) / 2)) := by
  rw [product_step B m e he]
  have h1 : (e * B ^^^ 2 * product B m) ^^^ v =
      2 * (product B m ^^^ ((v ^^^ B * e) / 2)) + (v ^^^ B * e) % 2 := by
    rw [Nat.xor_comm (e * B) (2 * product B m), Nat.xor_assoc, Nat.mul_comm e B,
      Nat.xor_comm (B * e) v]
    exact xsplit (product B m) (v ^^^ B * e)
  have h2 : A * (2 * m + e) = 2 * (A * m) + A * e := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm A 2, Nat.mul_assoc]
  rw [h1, h2]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    omega

private def mem2 (x : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | y :: ys => (x.1 == y.1 && x.2 == y.2) || mem2 x ys

private theorem mem2_sound {x : ℕ × ℕ} {L : List (ℕ × ℕ)} (h : mem2 x L = true) : x ∈ L := by
  induction L with
  | nil => simp [mem2] at h
  | cons y ys ih =>
    simp only [mem2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact List.mem_cons.mpr (Or.inl (Prod.ext h1 h2))
    · exact List.mem_cons.mpr (Or.inr (ih h))

private def mem4 (x : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | y :: ys =>
    (x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 && x.2.2.2 == y.2.2.2) || mem4 x ys

private theorem mem4_sound {x : ℕ × ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (h : mem4 x L = true) : x ∈ L := by
  induction L with
  | nil => simp [mem4] at h
  | cons y ys ih =>
    simp only [mem4, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | h
    · exact List.mem_cons.mpr (Or.inl (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))))
    · exact List.mem_cons.mpr (Or.inr (ih h))

private def checkDeadStep (A B : ℕ) (L : List (ℕ × ℕ)) (p : ℕ × ℕ) (e : ℕ) : Bool :=
  ((p.1 + A * e) % 2 != (p.2 ^^^ B * e) % 2) ||
    mem2 ((p.1 + A * e) / 2, (p.2 ^^^ B * e) / 2) L

private def checkDead (A B : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.all fun p => (p.1 != p.2) && checkDeadStep A B L p 0 && checkDeadStep A B L p 1

private theorem dead_of_check (A B : ℕ) (L : List (ℕ × ℕ)) (hc : checkDead A B L = true) :
    ∀ m, ∀ p ∈ L, A * m + p.1 ≠ product B m ^^^ p.2 := by
  have hall : ∀ p ∈ L,
      p.1 ≠ p.2 ∧
      (∀ e, e < 2 → (p.1 + A * e) % 2 = (p.2 ^^^ B * e) % 2 →
        ((p.1 + A * e) / 2, (p.2 ^^^ B * e) / 2) ∈ L) := by
    intro p hp
    have h1 := List.all_eq_true.mp hc p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    rcases h1 with ⟨⟨hne, hs0⟩, hs1⟩
    refine ⟨hne, fun e he hmod => ?_⟩
    have hstep : checkDeadStep A B L p e = true := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · exact hs0
      · exact hs1
    simp only [checkDeadStep, Bool.or_eq_true, bne_iff_ne] at hstep
    rcases hstep with hne' | hmem
    · exact absurd hmod hne'
    · exact mem2_sound hmem
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hp h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [product_zero, Nat.zero_xor, Nat.mul_zero, Nat.zero_add] at h
      exact (hall p hp).1 h
    · have hmd : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      have he : m % 2 < 2 := by omega
      have hlt : m / 2 < m := by omega
      rw [hmd, stepP A B p.1 p.2 (m / 2) (m % 2) he] at h
      exact ih (m / 2) hlt _ ((hall p hp).2 (m % 2) he h.1) h.2

private def checkBisimStep (A B C D : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ)) (DP DQ : List (ℕ × ℕ))
    (s : ℕ × ℕ × ℕ × ℕ) (e : ℕ) : Bool :=
  let b1 := (s.1 + A * e) % 2 == (s.2.1 ^^^ B * e) % 2
  let b2 := (s.2.2.1 + C * e) % 2 == (s.2.2.2 ^^^ D * e) % 2
  if b1 then
    if b2 then
      mem4 ((s.1 + A * e) / 2, (s.2.1 ^^^ B * e) / 2,
        (s.2.2.1 + C * e) / 2, (s.2.2.2 ^^^ D * e) / 2) R
    else
      mem2 ((s.1 + A * e) / 2, (s.2.1 ^^^ B * e) / 2) DP
  else
    if b2 then
      mem2 ((s.2.2.1 + C * e) / 2, (s.2.2.2 ^^^ D * e) / 2) DQ
    else
      true

private def checkBisim (A B C D : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ)) (DP DQ : List (ℕ × ℕ)) : Bool :=
  R.all fun s =>
    ((s.1 == s.2.1) == (s.2.2.1 == s.2.2.2)) &&
    checkBisimStep A B C D R DP DQ s 0 &&
    checkBisimStep A B C D R DP DQ s 1

private theorem bisim_of_check (A B C D : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ)) (DP DQ : List (ℕ × ℕ))
    (hDP : checkDead A B DP = true) (hDQ : checkDead C D DQ = true)
    (hR : checkBisim A B C D R DP DQ = true) :
    ∀ m, ∀ s ∈ R,
      (A * m + s.1 = product B m ^^^ s.2.1 ↔ C * m + s.2.2.1 = product D m ^^^ s.2.2.2) := by
  have hP := dead_of_check A B DP hDP
  have hQ := dead_of_check C D DQ hDQ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs'
    have hall := List.all_eq_true.mp hR s hs'
    simp only [Bool.and_eq_true] at hall
    rcases hall with ⟨⟨h0b, hs0⟩, hs1⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [product_zero, Nat.zero_xor, Nat.mul_zero, Nat.zero_add]
      have h0' : (s.1 == s.2.1) = (s.2.2.1 == s.2.2.2) := beq_iff_eq.mp h0b
      constructor
      · intro h
        have hb : (s.1 == s.2.1) = true := beq_iff_eq.mpr h
        exact beq_iff_eq.mp (h0'.symm.trans hb)
      · intro h
        have hb : (s.2.2.1 == s.2.2.2) = true := beq_iff_eq.mpr h
        exact beq_iff_eq.mp (h0'.trans hb)
    · have hmd : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
      have he : m % 2 < 2 := by omega
      have hlt : m / 2 < m := by omega
      rw [hmd, stepP A B s.1 s.2.1 (m / 2) (m % 2) he,
        stepP C D s.2.2.1 s.2.2.2 (m / 2) (m % 2) he]
      have hstep : checkBisimStep A B C D R DP DQ s (m % 2) = true := by
        rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h0 | h1
        · rw [h0]; exact hs0
        · rw [h1]; exact hs1
      dsimp only [checkBisimStep] at hstep
      cases hb1 : ((s.1 + A * (m % 2)) % 2 == (s.2.1 ^^^ B * (m % 2)) % 2) <;>
      cases hb2 : ((s.2.2.1 + C * (m % 2)) % 2 == (s.2.2.2 ^^^ D * (m % 2)) % 2) <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hstep
      · have c1 : (s.1 + A * (m % 2)) % 2 ≠ (s.2.1 ^^^ B * (m % 2)) % 2 :=
          by simpa using hb1
        have c2 : (s.2.2.1 + C * (m % 2)) % 2 ≠ (s.2.2.2 ^^^ D * (m % 2)) % 2 :=
          by simpa using hb2
        exact ⟨fun h => absurd h.1 c1, fun h => absurd h.1 c2⟩
      · have c1 : (s.1 + A * (m % 2)) % 2 ≠ (s.2.1 ^^^ B * (m % 2)) % 2 :=
          by simpa using hb1
        exact ⟨fun h => absurd h.1 c1, fun h => absurd h.2 (hQ (m / 2) _ (mem2_sound hstep))⟩
      · have c2 : (s.2.2.1 + C * (m % 2)) % 2 ≠ (s.2.2.2 ^^^ D * (m % 2)) % 2 :=
          by simpa using hb2
        exact ⟨fun h => absurd h.2 (hP (m / 2) _ (mem2_sound hstep)), fun h => absurd h.1 c2⟩
      · have c1 : (s.1 + A * (m % 2)) % 2 = (s.2.1 ^^^ B * (m % 2)) % 2 :=
          beq_iff_eq.mp hb1
        have c2 : (s.2.2.1 + C * (m % 2)) % 2 = (s.2.2.2 ^^^ D * (m % 2)) % 2 :=
          beq_iff_eq.mp hb2
        have hi := ih (m / 2) hlt _ (mem4_sound hstep)
        exact ⟨fun h => ⟨c2, hi.1 h.2⟩, fun h => ⟨c1, hi.2 h.2⟩⟩

private theorem equiv_of_check (A B C D : ℕ) (R : List (ℕ × ℕ × ℕ × ℕ)) (DP DQ : List (ℕ × ℕ))
    (hDP : checkDead A B DP = true) (hDQ : checkDead C D DQ = true)
    (hR : checkBisim A B C D R DP DQ = true) (hinit : mem4 (0, 0, 0, 0) R = true) (i : ℕ) :
    product B i = A * i ↔ product D i = C * i := by
  have h := bisim_of_check A B C D R DP DQ hDP hDQ hR i (0, 0, 0, 0) (mem4_sound hinit)
  simpa [eq_comm] using h

private theorem eq1 (i : ℕ) : product 11 i = 7 * i ↔ product 13 i = 5 * i :=
  equiv_of_check 7 11 5 13
    [(0, 0, 0, 0), (1, 1, 1, 1), (1, 2, 1, 3), (2, 3, 1, 2), (3, 3, 2, 2),
      (3, 5, 2, 6), (4, 5, 3, 6), (5, 4, 3, 7), (5, 7, 3, 5), (6, 6, 4, 4)]
    [] [(0, 1), (1, 3), (3, 7), (4, 5)]
    rfl rfl rfl rfl i

private theorem eq2 (i : ℕ) : product 25 i = 9 * i ↔ product 19 i = 15 * i :=
  equiv_of_check 9 25 15 19
    [(0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 3, 3), (2, 6, 3, 4), (3, 4, 6, 7),
      (3, 5, 5, 6), (4, 4, 7, 7), (4, 12, 7, 9), (5, 12, 8, 9), (5, 13, 9, 8),
      (6, 10, 11, 13), (6, 14, 11, 10), (7, 9, 13, 15), (8, 8, 14, 14)]
    [(0, 1), (1, 2), (1, 3), (2, 6), (2, 7), (3, 5), (3, 7), (5, 13), (5, 15),
      (6, 14), (6, 15), (7, 10), (7, 11), (8, 9)] []
    rfl rfl rfl rfl i

private theorem eq3 (i : ℕ) : product 29 i = 13 * i ↔ product 23 i = 19 * i :=
  equiv_of_check 13 29 19 23
    [(0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 3, 3), (3, 7, 4, 5), (4, 4, 7, 7),
      (6, 14, 9, 11), (7, 14, 10, 11), (7, 15, 11, 10), (8, 12, 13, 8),
      (9, 9, 14, 14), (11, 10, 16, 12)]
    [(0, 1), (1, 3), (2, 3), (3, 7), (4, 6), (5, 4), (7, 15), (8, 13),
      (10, 8), (10, 9), (11, 10)]
    [(4, 3), (8, 6), (13, 8), (17, 13), (18, 13)]
    rfl rfl rfl rfl i

private theorem eq4 (i : ℕ) : product 23 i = 15 * i ↔ product 29 i = 21 * i :=
  equiv_of_check 15 23 21 29
    [(0, 0, 0, 0), (1, 1, 1, 1), (1, 2, 2, 3), (2, 2, 3, 3), (3, 5, 5, 7),
      (4, 4, 6, 6), (7, 11, 10, 14), (8, 10, 12, 15), (8, 11, 11, 14),
      (9, 9, 13, 13), (11, 14, 15, 9), (12, 15, 17, 8)]
    [(4, 5), (11, 14)]
    [(2, 1), (4, 2), (7, 4), (9, 5), (12, 15), (15, 12), (18, 10), (19, 11), (20, 11)]
    rfl rfl rfl rfl i

private theorem eq5 (i : ℕ) : product 49 i = 17 * i ↔ product 61 i = 21 * i :=
  equiv_of_check 17 49 21 61
    [(0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (2, 6, 2, 7), (2, 7, 3, 6),
      (3, 4, 4, 5), (3, 7, 3, 6), (4, 4, 5, 5), (4, 12, 5, 15), (5, 15, 6, 12),
      (5, 15, 7, 12), (6, 10, 7, 8), (6, 14, 7, 13), (7, 8, 9, 10), (7, 9, 9, 11),
      (8, 8, 10, 10), (8, 24, 10, 30), (9, 24, 11, 30), (9, 25, 11, 31),
      (10, 26, 13, 28), (10, 30, 13, 25), (11, 31, 13, 24), (11, 31, 14, 24),
      (12, 20, 15, 17), (12, 28, 15, 27), (13, 20, 16, 17), (13, 23, 17, 18),
      (14, 18, 18, 22), (14, 22, 18, 19), (14, 23, 17, 18), (15, 17, 19, 21),
      (16, 16, 20, 20)]
    [(0, 1), (1, 2), (1, 3), (2, 6), (2, 7), (3, 4), (3, 5), (3, 7), (4, 12),
      (4, 13), (5, 13), (5, 14), (5, 15), (6, 10), (6, 11), (6, 14), (7, 9),
      (7, 11), (9, 25), (9, 27), (10, 26), (10, 27), (10, 30), (11, 29),
      (11, 30), (11, 31), (12, 28), (12, 29), (13, 20), (13, 21), (13, 23),
      (14, 22), (14, 23), (15, 18), (15, 19), (16, 17)] []
    rfl rfl rfl rfl i

end OEIS_A391925

theorem OMA.solution : type_of% @OMA.S_oeis_a391925.main := fun i =>
  ⟨OEIS_A391925.eq1 i, OEIS_A391925.eq2 i, OEIS_A391925.eq3 i,
    OEIS_A391925.eq4 i, OEIS_A391925.eq5 i⟩
