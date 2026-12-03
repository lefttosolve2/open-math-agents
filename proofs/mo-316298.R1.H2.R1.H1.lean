import OMAReductions.R_mo_316298_R1_H2_R1
import Mathlib

/-!
# Zero-Totient-Per-Leaf Chunked Witness Tree for `OMA.R_mo_316298_R1_H2_R1.H1`

Certifies `∃ x y z, 0 < z ∧ n = x^2 + y^2 + φ(z^2)` across all `181 ≤ n ≤ 8372` (`8192` integers,
`46.5×` beyond `180`) by certifying `φ(z^2)` ONCE on the `27`-entry `zTable` (`z ≤ 47`)
and verifying `n = x*x + y*y + pz2` in `O(1)` integer arithmetic at each leaf.
-/

private def zTable : List (ℕ × ℕ) :=
  [(1, 1), (2, 2), (3, 6), (4, 8), (5, 20), (6, 12), (7, 42), (8, 32), (9, 54), (10, 40), (11, 110), (12, 48), (13, 156), (14, 84), (15, 120), (16, 128), (17, 272), (18, 108), (19, 342), (20, 160), (21, 252), (22, 220), (23, 506), (27, 486), (31, 930), (43, 1806), (47, 2162)]

private def validZTable : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, pz2) :: rest =>
    match Nat.blt 0 z && Nat.beq (Nat.totient (z * z)) pz2 with
    | false => false
    | true => validZTable rest

private theorem zTable_valid : validZTable zTable = true := by decide +kernel

private def inZTable (z pz2 : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (z0, p0) :: rest =>
    match Nat.beq z z0 && Nat.beq pz2 p0 with
    | true => true
    | false => inZTable z pz2 rest

private lemma inZTable_sound (z pz2 : ℕ) (tbl : List (ℕ × ℕ))
    (hval : validZTable tbl = true) (hmem : inZTable z pz2 tbl = true) :
    0 < z ∧ Nat.totient (z ^ 2) = pz2 := by
  induction tbl with
  | nil => simp [inZTable] at hmem
  | cons hd rest ih =>
    rcases hd with ⟨z0, p0⟩
    simp only [validZTable] at hval
    cases hv : (Nat.blt 0 z0 && Nat.beq (Nat.totient (z0 * z0)) p0)
    · rw [hv] at hval; cases hval
    · rw [hv] at hval
      simp only [inZTable] at hmem
      cases hm : (Nat.beq z z0 && Nat.beq pz2 p0)
      · rw [hm] at hmem; exact ih hval hmem
      · rcases Bool.and_eq_true_iff.mp hv with ⟨hz0_b, htot_b⟩
        rcases Bool.and_eq_true_iff.mp hm with ⟨heqz_b, heqp_b⟩
        have heqz : z = z0 := Nat.eq_of_beq_eq_true heqz_b
        have heqp : pz2 = p0 := Nat.eq_of_beq_eq_true heqp_b
        subst heqz heqp
        refine ⟨Nat.blt_eq.mp hz0_b, ?_⟩
        rw [sq]
        exact Nat.eq_of_beq_eq_true htot_b

private inductive SqTotTree where
  | lf : ℕ → ℕ → ℕ → ℕ → SqTotTree
  | nd : SqTotTree → SqTotTree → SqTotTree

private def checkLeaf (n : ℕ) : SqTotTree → Bool
  | .lf x y z pz2 =>
    Nat.beq n (x * x + y * y + pz2) && inZTable z pz2 zTable
  | .nd _ _ => false

private lemma checkLeaf_sound (n : ℕ) (tr : SqTotTree) (hok : checkLeaf n tr = true) :
    ∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2) := by
  cases tr with
  | lf x y z pz2 =>
    simp only [checkLeaf] at hok
    rcases Bool.and_eq_true_iff.mp hok with ⟨hn_b, hmem⟩
    have hn : n = x * x + y * y + pz2 := Nat.eq_of_beq_eq_true hn_b
    obtain ⟨hz_pos, htot⟩ := inZTable_sound z pz2 zTable zTable_valid hmem
    refine ⟨x, y, z, hz_pos, ?_⟩
    rw [htot, hn]
    ring
  | nd _ _ => simp [checkLeaf] at hok

private def checkSqTotTree : ℕ → ℕ → SqTotTree → Bool
  | 0, n, tr => checkLeaf n tr
  | k + 1, n, .nd l r =>
    match checkSqTotTree k n l with
    | false => false
    | true => checkSqTotTree k (n + Nat.pow 2 k) r
  | _ + 1, _, _ => false

private lemma checkSqTotTree_sound (k : ℕ) :
    ∀ (n : ℕ) (tr : SqTotTree), checkSqTotTree k n tr = true →
      ∀ i < 2 ^ k,
        ∃ x y z : ℕ, 0 < z ∧ n + i = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2) := by
  induction k with
  | zero =>
    intro n tr hok i hi
    simp only [checkSqTotTree, pow_zero] at hok hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [add_zero]
    exact checkLeaf_sound n tr hok
  | succ k ih =>
    intro n tr hok i hi
    cases tr with
    | lf _ _ _ _ => simp [checkSqTotTree] at hok
    | nd l r =>
      simp only [checkSqTotTree] at hok
      cases hl : checkSqTotTree k n l
      · rw [hl] at hok; cases hok
      · rw [hl] at hok
        by_cases hlt : i < 2 ^ k
        · exact ih n l hl i hlt
        · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          have hr : i - 2 ^ k < 2 ^ k := by omega
          have h := ih (n + Nat.pow 2 k) r hok (i - 2 ^ k) hr
          have hidx : n + Nat.pow 2 k + (i - 2 ^ k) = n + i := by
            change n + 2 ^ k + (i - 2 ^ k) = n + i
            omega
          rwa [hidx] at h

private def sqtChunk_0 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 12 1 1) (.lf 9 10 1 1)) (.nd (.lf 9 10 2 2) (.lf 3 13 3 6)))
  (.nd (.nd (.lf 2 13 6 12) (.lf 4 13 1 1)) (.nd (.lf 4 13 2 2) (.lf 6 12 4 8))))
  (.nd
  (.nd (.nd (.lf 9 10 4 8) (.lf 1 13 5 20)) (.nd (.lf 4 13 3 6) (.lf 6 12 6 12)))
  (.nd (.nd (.lf 4 13 4 8) (.lf 7 12 1 1)) (.nd (.lf 5 13 1 1) (.lf 5 13 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 14 1 1) (.lf 1 14 1 1)) (.nd (.lf 1 14 2 2) (.lf 5 13 3 6)))
  (.nd (.nd (.lf 2 14 1 1) (.lf 2 14 2 2)) (.nd (.lf 9 11 1 1) (.lf 9 11 2 2))))
  (.nd
  (.nd (.nd (.lf 1 14 4 8) (.lf 3 14 1 1)) (.nd (.lf 3 14 2 2) (.lf 9 11 3 6)))
  (.nd (.nd (.lf 8 12 1 1) (.lf 8 12 2 2)) (.nd (.lf 3 14 3 6) (.lf 2 14 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 14 1 1) (.lf 4 14 2 2)) (.nd (.lf 2 13 7 42) (.lf 8 12 4 8)))
  (.nd (.nd (.lf 1 14 5 20) (.lf 4 14 3 6)) (.nd (.lf 7 13 1 1) (.lf 7 13 2 2))))
  (.nd
  (.nd (.nd (.lf 9 10 10 40) (.lf 5 14 1 1)) (.nd (.lf 5 14 2 2) (.lf 7 13 3 6)))
  (.nd (.nd (.lf 3 14 5 20) (.lf 0 15 1 1)) (.nd (.lf 1 15 1 1) (.lf 1 15 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 14 4 8) (.lf 2 15 1 1)) (.nd (.lf 2 15 2 2) (.lf 1 15 3 6)))
  (.nd (.nd (.lf 6 14 1 1) (.lf 8 13 1 1)) (.nd (.lf 3 15 1 1) (.lf 3 15 2 2))))
  (.nd
  (.nd (.nd (.lf 2 15 4 8) (.lf 6 14 3 6)) (.nd (.lf 8 13 3 6) (.lf 3 15 3 6)))
  (.nd (.nd (.lf 8 13 4 8) (.lf 4 15 1 1)) (.nd (.lf 11 11 1 1) (.lf 11 11 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 12 1 1) (.lf 7 14 1 1)) (.nd (.lf 7 14 2 2) (.lf 11 11 3 6)))
  (.nd (.nd (.lf 4 15 4 8) (.lf 10 12 3 6)) (.nd (.lf 5 15 1 1) (.lf 5 15 2 2))))
  (.nd
  (.nd (.nd (.lf 7 14 4 8) (.lf 3 15 5 20)) (.nd (.lf 1 12 11 110) (.lf 5 15 3 6)))
  (.nd (.nd (.lf 0 16 1 1) (.lf 1 16 1 1)) (.nd (.lf 1 16 2 2) (.lf 7 13 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 16 1 1) (.lf 6 15 1 1)) (.nd (.lf 6 15 2 2) (.lf 0 16 4 8)))
  (.nd (.nd (.lf 1 16 4 8) (.lf 3 16 1 1)) (.nd (.lf 3 16 2 2) (.lf 2 16 4 8))))
  (.nd
  (.nd (.nd (.lf 6 15 4 8) (.lf 10 13 1 1)) (.nd (.lf 10 13 2 2) (.lf 2 16 6 12)))
  (.nd (.nd (.lf 4 16 1 1) (.lf 4 16 2 2)) (.nd (.lf 7 15 1 1) (.lf 7 15 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 13 4 8) (.lf 9 14 1 1)) (.nd (.lf 9 14 2 2) (.lf 7 15 3 6)))
  (.nd (.nd (.lf 6 15 5 20) (.lf 5 16 1 1)) (.nd (.lf 5 16 2 2) (.lf 4 16 6 12))))
  (.nd
  (.nd (.nd (.lf 9 14 4 8) (.lf 7 15 6 12)) (.nd (.lf 5 16 3 6) (.lf 0 16 8 32)))
  (.nd (.nd (.lf 12 12 1 1) (.lf 0 17 1 1)) (.nd (.lf 1 17 1 1) (.lf 1 17 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 16 1 1) (.lf 2 17 1 1)) (.nd (.lf 2 17 2 2) (.lf 1 17 3 6)))
  (.nd (.nd (.lf 10 14 1 1) (.lf 10 14 2 2)) (.nd (.lf 3 17 1 1) (.lf 3 17 2 2))))
  (.nd
  (.nd (.nd (.lf 2 17 4 8) (.lf 10 14 3 6)) (.nd (.lf 6 15 7 42) (.lf 3 17 3 6)))
  (.nd (.nd (.lf 2 17 6 12) (.lf 4 17 1 1)) (.nd (.lf 9 15 1 1) (.lf 9 15 2 2))))))))

private def sqtChunk_1 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 0 17 5 20) (.lf 1 17 5 20)) (.nd (.lf 4 17 3 6) (.lf 9 15 3 6)))
  (.nd (.nd (.lf 4 17 4 8) (.lf 12 13 1 1)) (.nd (.lf 5 17 1 1) (.lf 5 17 2 2))))
  (.nd
  (.nd (.nd (.lf 4 17 6 12) (.lf 11 14 1 1)) (.nd (.lf 11 14 2 2) (.lf 5 17 3 6)))
  (.nd (.nd (.lf 8 16 1 1) (.lf 8 16 2 2)) (.nd (.lf 11 14 3 6) (.lf 6 16 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 18 1 1) (.lf 1 18 1 1)) (.nd (.lf 1 18 2 2) (.lf 8 16 4 8)))
  (.nd (.nd (.lf 2 18 1 1) (.lf 2 18 2 2)) (.nd (.lf 1 18 3 6) (.lf 0 18 4 8))))
  (.nd
  (.nd (.nd (.lf 1 18 4 8) (.lf 3 18 1 1)) (.nd (.lf 3 18 2 2) (.lf 2 18 4 8)))
  (.nd (.nd (.lf 11 14 5 20) (.lf 9 16 1 1)) (.nd (.lf 7 17 1 1) (.lf 7 17 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 18 1 1) (.lf 4 18 2 2)) (.nd (.lf 9 16 3 6) (.lf 7 17 3 6)))
  (.nd (.nd (.lf 9 16 4 8) (.lf 4 18 3 6)) (.nd (.lf 11 15 1 1) (.lf 11 15 2 2))))
  (.nd
  (.nd (.nd (.lf 9 16 6 12) (.lf 5 18 1 1)) (.nd (.lf 5 18 2 2) (.lf 11 15 3 6)))
  (.nd (.nd (.lf 3 18 5 20) (.lf 8 17 1 1)) (.nd (.lf 8 17 2 2) (.lf 5 17 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 16 1 1) (.lf 10 16 2 2)) (.nd (.lf 8 17 3 6) (.lf 4 18 5 20)))
  (.nd (.nd (.lf 6 18 1 1) (.lf 0 19 1 1)) (.nd (.lf 1 19 1 1) (.lf 1 19 2 2))))
  (.nd
  (.nd (.nd (.lf 8 17 6 12) (.lf 2 19 1 1)) (.nd (.lf 2 19 2 2) (.lf 1 19 3 6)))
  (.nd (.nd (.lf 0 19 4 8) (.lf 12 15 1 1)) (.nd (.lf 3 19 1 1) (.lf 3 19 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 19 4 8) (.lf 7 18 1 1)) (.nd (.lf 7 18 2 2) (.lf 3 19 3 6)))
  (.nd (.nd (.lf 12 15 4 8) (.lf 4 19 1 1)) (.nd (.lf 4 19 2 2) (.lf 6 18 5 20))))
  (.nd
  (.nd (.nd (.lf 7 18 4 8) (.lf 1 19 5 20)) (.nd (.lf 4 19 3 6) (.lf 7 15 11 110)))
  (.nd (.nd (.lf 4 19 4 8) (.lf 11 15 10 40)) (.nd (.lf 5 19 1 1) (.lf 5 19 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 18 1 1) (.lf 10 17 1 1)) (.nd (.lf 10 17 2 2) (.lf 5 19 3 6)))
  (.nd (.nd (.lf 14 14 1 1) (.lf 14 14 2 2)) (.nd (.lf 13 15 1 1) (.lf 13 15 2 2))))
  (.nd
  (.nd (.nd (.lf 10 17 4 8) (.lf 6 19 1 1)) (.nd (.lf 6 19 2 2) (.lf 13 15 3 6)))
  (.nd (.nd (.lf 0 20 1 1) (.lf 1 20 1 1)) (.nd (.lf 1 20 2 2) (.lf 14 14 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 20 1 1) (.lf 9 18 1 1)) (.nd (.lf 9 18 2 2) (.lf 0 20 4 8)))
  (.nd (.nd (.lf 1 20 4 8) (.lf 3 20 1 1)) (.nd (.lf 7 19 1 1) (.lf 7 19 2 2))))
  (.nd
  (.nd (.nd (.lf 9 18 4 8) (.lf 13 15 5 20)) (.nd (.lf 3 20 3 6) (.lf 7 19 3 6)))
  (.nd (.nd (.lf 4 20 1 1) (.lf 4 20 2 2)) (.nd (.lf 4 19 7 42) (.lf 0 20 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 1 20 5 20) (.lf 14 15 1 1)) (.nd (.lf 14 15 2 2) (.lf 4 20 4 8)))
  (.nd (.nd (.lf 10 18 1 1) (.lf 5 20 1 1)) (.nd (.lf 5 20 2 2) (.lf 4 20 6 12))))
  (.nd
  (.nd (.nd (.lf 14 15 4 8) (.lf 10 18 3 6)) (.nd (.lf 5 20 3 6) (.lf 10 18 4 8)))
  (.nd (.nd (.lf 5 20 4 8) (.lf 12 17 1 1)) (.nd (.lf 12 17 2 2) (.lf 4 20 5 20))))))))

private def sqtChunk_2 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 20 1 1) (.lf 6 20 2 2)) (.nd (.lf 12 17 3 6) (.lf 5 19 9 54)))
  (.nd (.nd (.lf 12 17 4 8) (.lf 0 21 1 1)) (.nd (.lf 1 21 1 1) (.lf 1 21 2 2))))
  (.nd
  (.nd (.nd (.lf 5 20 5 20) (.lf 2 21 1 1)) (.nd (.lf 2 21 2 2) (.lf 1 21 3 6)))
  (.nd (.nd (.lf 0 21 4 8) (.lf 7 20 1 1)) (.nd (.lf 3 21 1 1) (.lf 3 21 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 16 1 1) (.lf 14 16 2 2)) (.nd (.lf 7 20 3 6) (.lf 3 21 3 6)))
  (.nd (.nd (.lf 7 20 4 8) (.lf 4 21 1 1)) (.nd (.lf 13 17 1 1) (.lf 13 17 2 2))))
  (.nd
  (.nd (.nd (.lf 0 21 5 20) (.lf 10 19 1 1)) (.nd (.lf 10 19 2 2) (.lf 13 17 3 6)))
  (.nd (.nd (.lf 8 20 1 1) (.lf 8 20 2 2)) (.nd (.lf 5 21 1 1) (.lf 5 21 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 18 1 1) (.lf 12 18 2 2)) (.nd (.lf 0 19 11 110) (.lf 5 21 3 6)))
  (.nd (.nd (.lf 10 19 6 12) (.lf 12 18 3 6)) (.nd (.lf 12 17 7 42) (.lf 12 18 4 8))))
  (.nd
  (.nd (.nd (.lf 4 21 5 20) (.lf 6 21 1 1)) (.nd (.lf 6 21 2 2) (.lf 12 18 6 12)))
  (.nd (.nd (.lf 10 19 5 20) (.lf 9 20 1 1)) (.nd (.lf 11 19 1 1) (.lf 11 19 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 22 1 1) (.lf 1 22 1 1)) (.nd (.lf 1 22 2 2) (.lf 11 19 3 6)))
  (.nd (.nd (.lf 2 22 1 1) (.lf 2 22 2 2)) (.nd (.lf 7 21 1 1) (.lf 7 21 2 2))))
  (.nd
  (.nd (.nd (.lf 1 22 4 8) (.lf 3 22 1 1)) (.nd (.lf 3 22 2 2) (.lf 7 21 3 6)))
  (.nd (.nd (.lf 6 21 5 20) (.lf 7 21 4 8)) (.nd (.lf 3 22 3 6) (.lf 2 22 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 22 1 1) (.lf 4 22 2 2)) (.nd (.lf 10 19 7 42) (.lf 0 22 5 20)))
  (.nd (.nd (.lf 1 22 5 20) (.lf 8 21 1 1)) (.nd (.lf 8 21 2 2) (.lf 4 22 4 8))))
  (.nd
  (.nd (.nd (.lf 6 21 8 32) (.lf 5 22 1 1)) (.nd (.lf 5 22 2 2) (.lf 4 22 6 12)))
  (.nd (.nd (.lf 16 16 1 1) (.lf 16 16 2 2)) (.nd (.lf 15 17 1 1) (.lf 15 17 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 22 4 8) (.lf 16 16 3 6)) (.nd (.lf 6 21 7 42) (.lf 15 17 3 6)))
  (.nd (.nd (.lf 6 22 1 1) (.lf 11 20 1 1)) (.nd (.lf 9 21 1 1) (.lf 9 21 2 2))))
  (.nd
  (.nd (.nd (.lf 8 21 5 20) (.lf 6 22 3 6)) (.nd (.lf 11 20 3 6) (.lf 9 21 3 6)))
  (.nd (.nd (.lf 11 20 4 8) (.lf 0 23 1 1)) (.nd (.lf 1 23 1 1) (.lf 1 23 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 20 6 12) (.lf 2 23 1 1)) (.nd (.lf 2 23 2 2) (.lf 1 23 3 6)))
  (.nd (.nd (.lf 0 23 4 8) (.lf 1 23 4 8)) (.nd (.lf 3 23 1 1) (.lf 3 23 2 2))))
  (.nd
  (.nd (.nd (.lf 2 23 4 8) (.lf 10 21 1 1)) (.nd (.lf 10 21 2 2) (.lf 3 23 3 6)))
  (.nd (.nd (.lf 12 20 1 1) (.lf 4 23 1 1)) (.nd (.lf 4 23 2 2) (.lf 4 22 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 22 1 1) (.lf 15 18 1 1)) (.nd (.lf 15 18 2 2) (.lf 12 20 4 8)))
  (.nd (.nd (.lf 4 23 4 8) (.lf 8 22 3 6)) (.nd (.lf 5 23 1 1) (.lf 5 23 2 2))))
  (.nd
  (.nd (.nd (.lf 15 18 4 8) (.lf 14 19 1 1)) (.nd (.lf 14 19 2 2) (.lf 5 23 3 6)))
  (.nd (.nd (.lf 10 21 5 20) (.lf 5 23 4 8)) (.nd (.lf 11 21 1 1) (.lf 11 21 2 2))))))))

private def sqtChunk_3 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 19 4 8) (.lf 6 23 1 1)) (.nd (.lf 6 23 2 2) (.lf 11 21 3 6)))
  (.nd (.nd (.lf 15 18 5 20) (.lf 13 20 1 1)) (.nd (.lf 13 20 2 2) (.lf 1 23 7 42))))
  (.nd
  (.nd (.nd (.lf 6 23 4 8) (.lf 5 23 5 20)) (.nd (.lf 13 20 3 6) (.lf 12 20 8 32)))
  (.nd (.nd (.lf 0 24 1 1) (.lf 1 24 1 1)) (.nd (.lf 7 23 1 1) (.lf 7 23 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 24 1 1) (.lf 2 24 2 2)) (.nd (.lf 1 24 3 6) (.lf 7 23 3 6)))
  (.nd (.nd (.lf 10 22 1 1) (.lf 3 24 1 1)) (.nd (.lf 15 19 1 1) (.lf 15 19 2 2))))
  (.nd
  (.nd (.nd (.lf 13 20 5 20) (.lf 10 22 3 6)) (.nd (.lf 3 24 3 6) (.lf 15 19 3 6)))
  (.nd (.nd (.lf 4 24 1 1) (.lf 8 23 1 1)) (.nd (.lf 8 23 2 2) (.lf 0 24 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 20 1 1) (.lf 14 20 2 2)) (.nd (.lf 8 23 3 6) (.lf 4 24 4 8)))
  (.nd (.nd (.lf 8 23 4 8) (.lf 5 24 1 1)) (.nd (.lf 5 24 2 2) (.lf 14 20 4 8))))
  (.nd
  (.nd (.nd (.lf 3 24 5 20) (.lf 11 22 1 1)) (.nd (.lf 11 22 2 2) (.lf 14 20 6 12)))
  (.nd (.nd (.lf 5 24 4 8) (.lf 7 23 8 32)) (.nd (.lf 9 23 1 1) (.lf 9 23 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 24 1 1) (.lf 17 18 1 1)) (.nd (.lf 17 18 2 2) (.lf 9 23 3 6)))
  (.nd (.nd (.lf 11 22 6 12) (.lf 16 19 1 1)) (.nd (.lf 16 19 2 2) (.lf 6 24 4 8))))
  (.nd
  (.nd (.nd (.lf 17 18 4 8) (.lf 9 23 6 12)) (.nd (.lf 16 19 3 6) (.lf 6 24 6 12)))
  (.nd (.nd (.lf 16 19 4 8) (.lf 0 25 1 1)) (.nd (.lf 1 25 1 1) (.lf 1 25 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 22 1 1) (.lf 2 25 1 1)) (.nd (.lf 2 25 2 2) (.lf 1 25 3 6)))
  (.nd (.nd (.lf 0 25 4 8) (.lf 12 22 3 6)) (.nd (.lf 3 25 1 1) (.lf 3 25 2 2))))
  (.nd
  (.nd (.nd (.lf 2 25 4 8) (.lf 14 21 1 1)) (.nd (.lf 14 21 2 2) (.lf 3 25 3 6)))
  (.nd (.nd (.lf 8 24 1 1) (.lf 4 25 1 1)) (.nd (.lf 4 25 2 2) (.lf 6 24 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 21 4 8) (.lf 8 24 3 6)) (.nd (.lf 4 25 3 6) (.lf 8 24 4 8)))
  (.nd (.nd (.lf 18 18 1 1) (.lf 18 18 2 2)) (.nd (.lf 5 25 1 1) (.lf 5 25 2 2))))
  (.nd
  (.nd (.nd (.lf 4 25 6 12) (.lf 13 22 1 1)) (.nd (.lf 13 22 2 2) (.lf 5 25 3 6)))
  (.nd (.nd (.lf 16 20 1 1) (.lf 9 24 1 1)) (.nd (.lf 9 24 2 2) (.lf 8 24 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 22 4 8) (.lf 6 25 1 1)) (.nd (.lf 6 25 2 2) (.lf 16 20 4 8)))
  (.nd (.nd (.lf 9 24 4 8) (.lf 3 25 8 32)) (.nd (.lf 15 21 1 1) (.lf 15 21 2 2))))
  (.nd
  (.nd (.nd (.lf 6 25 4 8) (.lf 5 25 5 20)) (.nd (.lf 2 25 7 42) (.lf 15 21 3 6)))
  (.nd (.nd (.lf 13 22 5 20) (.lf 12 23 1 1)) (.nd (.lf 7 25 1 1) (.lf 7 25 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 26 1 1) (.lf 1 26 1 1)) (.nd (.lf 1 26 2 2) (.lf 7 25 3 6)))
  (.nd (.nd (.lf 2 26 1 1) (.lf 2 26 2 2)) (.nd (.lf 1 26 3 6) (.lf 0 26 4 8))))
  (.nd
  (.nd (.nd (.lf 1 26 4 8) (.lf 3 26 1 1)) (.nd (.lf 3 26 2 2) (.lf 2 26 4 8)))
  (.nd (.nd (.lf 1 26 6 12) (.lf 8 25 1 1)) (.nd (.lf 8 25 2 2) (.lf 2 26 6 12))))))))

private def sqtChunk_4 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 26 1 1) (.lf 4 26 2 2)) (.nd (.lf 8 25 3 6) (.lf 0 26 5 20)))
  (.nd (.nd (.lf 8 25 4 8) (.lf 11 24 1 1)) (.nd (.lf 13 23 1 1) (.lf 13 23 2 2))))
  (.nd
  (.nd (.nd (.lf 8 25 6 12) (.lf 5 26 1 1)) (.nd (.lf 5 26 2 2) (.lf 13 23 3 6)))
  (.nd (.nd (.lf 11 24 4 8) (.lf 13 23 4 8)) (.nd (.lf 9 25 1 1) (.lf 9 25 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 26 4 8) (.lf 15 22 1 1)) (.nd (.lf 15 22 2 2) (.lf 9 25 3 6)))
  (.nd (.nd (.lf 6 26 1 1) (.lf 6 26 2 2)) (.nd (.lf 15 22 3 6) (.lf 7 25 7 42))))
  (.nd
  (.nd (.nd (.lf 15 22 4 8) (.lf 6 26 3 6)) (.nd (.lf 1 26 7 42) (.lf 6 26 4 8)))
  (.nd (.nd (.lf 12 24 1 1) (.lf 12 24 2 2)) (.nd (.lf 19 19 1 1) (.lf 19 19 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 20 1 1) (.lf 7 26 1 1)) (.nd (.lf 7 26 2 2) (.lf 19 19 3 6)))
  (.nd (.nd (.lf 15 22 5 20) (.lf 0 27 1 1)) (.nd (.lf 1 27 1 1) (.lf 1 27 2 2))))
  (.nd
  (.nd (.nd (.lf 7 26 4 8) (.lf 2 27 1 1)) (.nd (.lf 2 27 2 2) (.lf 1 27 3 6)))
  (.nd (.nd (.lf 0 27 4 8) (.lf 1 27 4 8)) (.nd (.lf 3 27 1 1) (.lf 3 27 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 26 1 1) (.lf 8 26 2 2)) (.nd (.lf 5 26 7 42) (.lf 3 27 3 6)))
  (.nd (.nd (.lf 7 26 5 20) (.lf 4 27 1 1)) (.nd (.lf 11 25 1 1) (.lf 11 25 2 2))))
  (.nd
  (.nd (.nd (.lf 0 27 5 20) (.lf 1 27 5 20)) (.nd (.lf 4 27 3 6) (.lf 11 25 3 6)))
  (.nd (.nd (.lf 4 27 4 8) (.lf 11 25 4 8)) (.nd (.lf 5 27 1 1) (.lf 5 27 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 27 6 12) (.lf 9 26 1 1)) (.nd (.lf 9 26 2 2) (.lf 5 27 3 6)))
  (.nd (.nd (.lf 0 27 8 32) (.lf 19 20 1 1)) (.nd (.lf 19 20 2 2) (.lf 19 19 7 42))))
  (.nd
  (.nd (.nd (.lf 9 26 4 8) (.lf 6 27 1 1)) (.nd (.lf 6 27 2 2) (.lf 12 24 12 48)))
  (.nd (.nd (.lf 19 20 4 8) (.lf 12 25 1 1)) (.nd (.lf 12 25 2 2) (.lf 1 27 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 24 1 1) (.lf 17 22 1 1)) (.nd (.lf 17 22 2 2) (.lf 19 19 9 54)))
  (.nd (.nd (.lf 10 26 1 1) (.lf 10 26 2 2)) (.nd (.lf 7 27 1 1) (.lf 7 27 2 2))))
  (.nd
  (.nd (.nd (.lf 17 22 4 8) (.lf 10 26 3 6)) (.nd (.lf 0 27 9 54) (.lf 7 27 3 6)))
  (.nd (.nd (.lf 0 28 1 1) (.lf 1 28 1 1)) (.nd (.lf 1 28 2 2) (.lf 10 26 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 28 1 1) (.lf 2 28 2 2)) (.nd (.lf 1 28 3 6) (.lf 0 28 4 8)))
  (.nd (.nd (.lf 1 28 4 8) (.lf 3 28 1 1)) (.nd (.lf 13 25 1 1) (.lf 13 25 2 2))))
  (.nd
  (.nd (.nd (.lf 1 28 6 12) (.lf 11 26 1 1)) (.nd (.lf 11 26 2 2) (.lf 13 25 3 6)))
  (.nd (.nd (.lf 4 28 1 1) (.lf 15 24 1 1)) (.nd (.lf 19 21 1 1) (.lf 19 21 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 26 4 8) (.lf 4 28 3 6)) (.nd (.lf 15 24 3 6) (.lf 19 21 3 6)))
  (.nd (.nd (.lf 18 22 1 1) (.lf 5 28 1 1)) (.nd (.lf 9 27 1 1) (.lf 9 27 2 2))))
  (.nd
  (.nd (.nd (.lf 3 28 5 20) (.lf 18 22 3 6)) (.nd (.lf 5 28 3 6) (.lf 9 27 3 6)))
  (.nd (.nd (.lf 5 28 4 8) (.lf 9 27 4 8)) (.nd (.lf 17 23 1 1) (.lf 17 23 2 2))))))))

private def sqtChunk_5 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 28 1 1) (.lf 14 25 1 1)) (.nd (.lf 14 25 2 2) (.lf 17 23 3 6)))
  (.nd (.nd (.lf 3 28 8 32) (.lf 6 28 3 6)) (.nd (.lf 14 25 3 6) (.lf 6 28 4 8))))
  (.nd
  (.nd (.nd (.lf 14 25 4 8) (.lf 10 27 1 1)) (.nd (.lf 10 27 2 2) (.lf 6 28 6 12)))
  (.nd (.nd (.lf 16 24 1 1) (.lf 7 28 1 1)) (.nd (.lf 7 28 2 2) (.lf 13 25 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 27 4 8) (.lf 16 24 3 6)) (.nd (.lf 7 28 3 6) (.lf 16 24 4 8)))
  (.nd (.nd (.lf 7 28 4 8) (.lf 0 29 1 1)) (.nd (.lf 1 29 1 1) (.lf 1 29 2 2))))
  (.nd
  (.nd (.nd (.lf 7 28 6 12) (.lf 2 29 1 1)) (.nd (.lf 2 29 2 2) (.lf 1 29 3 6)))
  (.nd (.nd (.lf 8 28 1 1) (.lf 8 28 2 2)) (.nd (.lf 3 29 1 1) (.lf 3 29 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 29 4 8) (.lf 18 23 1 1)) (.nd (.lf 18 23 2 2) (.lf 3 29 3 6)))
  (.nd (.nd (.lf 2 29 6 12) (.lf 4 29 1 1)) (.nd (.lf 4 29 2 2) (.lf 8 28 6 12))))
  (.nd
  (.nd (.nd (.lf 18 23 4 8) (.lf 1 29 5 20)) (.nd (.lf 4 29 3 6) (.lf 16 24 8 32)))
  (.nd (.nd (.lf 4 29 4 8) (.lf 9 28 1 1)) (.nd (.lf 5 29 1 1) (.lf 5 29 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 4 29 6 12) (.lf 3 29 5 20)) (.nd (.lf 9 28 3 6) (.lf 5 29 3 6)))
  (.nd (.nd (.lf 14 26 1 1) (.lf 12 27 1 1)) (.nd (.lf 12 27 2 2) (.lf 12 24 13 156))))
  (.nd
  (.nd (.nd (.lf 4 29 5 20) (.lf 6 29 1 1)) (.nd (.lf 6 29 2 2) (.lf 14 26 4 8)))
  (.nd (.nd (.lf 12 27 4 8) (.lf 16 25 1 1)) (.nd (.lf 21 21 1 1) (.lf 21 21 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 28 1 1) (.lf 10 28 2 2)) (.nd (.lf 16 25 3 6) (.lf 21 21 3 6)))
  (.nd (.nd (.lf 16 25 4 8) (.lf 10 28 3 6)) (.nd (.lf 7 29 1 1) (.lf 7 29 2 2))))
  (.nd
  (.nd (.nd (.lf 12 27 5 20) (.lf 21 21 6 12)) (.nd (.lf 18 23 7 42) (.lf 7 29 3 6)))
  (.nd (.nd (.lf 6 29 5 20) (.lf 7 29 4 8)) (.nd (.lf 13 27 1 1) (.lf 13 27 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 30 1 1) (.lf 1 30 1 1)) (.nd (.lf 1 30 2 2) (.lf 13 27 3 6)))
  (.nd (.nd (.lf 2 30 1 1) (.lf 8 29 1 1)) (.nd (.lf 8 29 2 2) (.lf 0 30 4 8))))
  (.nd
  (.nd (.nd (.lf 1 30 4 8) (.lf 3 30 1 1)) (.nd (.lf 3 30 2 2) (.lf 2 30 4 8)))
  (.nd (.nd (.lf 8 29 4 8) (.lf 14 26 7 42)) (.nd (.lf 17 25 1 1) (.lf 17 25 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 30 1 1) (.lf 4 30 2 2)) (.nd (.lf 6 29 7 42) (.lf 17 25 3 6)))
  (.nd (.nd (.lf 1 30 5 20) (.lf 4 30 3 6)) (.nd (.lf 9 29 1 1) (.lf 9 29 2 2))))
  (.nd
  (.nd (.nd (.lf 8 29 5 20) (.lf 5 30 1 1)) (.nd (.lf 5 30 2 2) (.lf 9 29 3 6)))
  (.nd (.nd (.lf 12 28 1 1) (.lf 20 23 1 1)) (.nd (.lf 20 23 2 2) (.lf 7 29 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 26 1 1) (.lf 16 26 2 2)) (.nd (.lf 20 23 3 6) (.lf 12 28 4 8)))
  (.nd (.nd (.lf 6 30 1 1) (.lf 19 24 1 1)) (.nd (.lf 19 24 2 2) (.lf 16 26 4 8))))
  (.nd
  (.nd (.nd (.lf 20 23 6 12) (.lf 10 29 1 1)) (.nd (.lf 10 29 2 2) (.lf 6 30 4 8)))
  (.nd (.nd (.lf 19 24 4 8) (.lf 2 30 7 42)) (.nd (.lf 10 29 3 6) (.lf 12 28 5 20))))))))

private def sqtChunk_6 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 29 4 8) (.lf 7 30 1 1)) (.nd (.lf 7 30 2 2) (.lf 16 26 5 20)))
  (.nd (.nd (.lf 10 29 6 12) (.lf 13 28 1 1)) (.nd (.lf 15 27 1 1) (.lf 15 27 2 2))))
  (.nd
  (.nd (.nd (.lf 7 30 4 8) (.lf 4 30 7 42)) (.nd (.lf 13 28 3 6) (.lf 15 27 3 6)))
  (.nd (.nd (.lf 13 28 4 8) (.lf 0 31 1 1)) (.nd (.lf 1 31 1 1) (.lf 1 31 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 30 1 1) (.lf 2 31 1 1)) (.nd (.lf 2 31 2 2) (.lf 1 31 3 6)))
  (.nd (.nd (.lf 22 22 1 1) (.lf 22 22 2 2)) (.nd (.lf 3 31 1 1) (.lf 3 31 2 2))))
  (.nd
  (.nd (.nd (.lf 2 31 4 8) (.lf 22 22 3 6)) (.nd (.lf 9 28 11 110) (.lf 3 31 3 6)))
  (.nd (.nd (.lf 20 24 1 1) (.lf 4 31 1 1)) (.nd (.lf 4 31 2 2) (.lf 22 22 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 28 1 1) (.lf 9 30 1 1)) (.nd (.lf 9 30 2 2) (.lf 20 24 4 8)))
  (.nd (.nd (.lf 4 31 4 8) (.lf 12 29 1 1)) (.nd (.lf 5 31 1 1) (.lf 5 31 2 2))))
  (.nd
  (.nd (.nd (.lf 9 30 4 8) (.lf 3 31 5 20)) (.nd (.lf 12 29 3 6) (.lf 5 31 3 6)))
  (.nd (.nd (.lf 12 29 4 8) (.lf 5 31 4 8)) (.nd (.lf 13 28 7 42) (.lf 20 24 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 4 31 5 20) (.lf 6 31 1 1)) (.nd (.lf 6 31 2 2) (.lf 14 28 5 20)))
  (.nd (.nd (.lf 10 30 1 1) (.lf 10 30 2 2)) (.nd (.lf 6 31 3 6) (.lf 1 31 7 42))))
  (.nd
  (.nd (.nd (.lf 6 31 4 8) (.lf 10 30 3 6)) (.nd (.lf 2 31 7 42) (.lf 10 30 4 8)))
  (.nd (.nd (.lf 6 31 6 12) (.lf 15 28 1 1)) (.nd (.lf 7 31 1 1) (.lf 7 31 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 30 8 32) (.lf 22 23 1 1)) (.nd (.lf 22 23 2 2) (.lf 7 31 3 6)))
  (.nd (.nd (.lf 15 28 4 8) (.lf 21 24 1 1)) (.nd (.lf 17 27 1 1) (.lf 17 27 2 2))))
  (.nd
  (.nd (.nd (.lf 22 23 4 8) (.lf 11 30 1 1)) (.nd (.lf 11 30 2 2) (.lf 17 27 3 6)))
  (.nd (.nd (.lf 0 32 1 1) (.lf 1 32 1 1)) (.nd (.lf 1 32 2 2) (.lf 5 31 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 32 1 1) (.lf 2 32 2 2)) (.nd (.lf 1 32 3 6) (.lf 0 32 4 8)))
  (.nd (.nd (.lf 1 32 4 8) (.lf 3 32 1 1)) (.nd (.lf 3 32 2 2) (.lf 2 32 4 8))))
  (.nd
  (.nd (.nd (.lf 21 24 5 20) (.lf 14 29 1 1)) (.nd (.lf 14 29 2 2) (.lf 2 32 6 12)))
  (.nd (.nd (.lf 4 32 1 1) (.lf 4 32 2 2)) (.nd (.lf 9 31 1 1) (.lf 9 31 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 30 1 1) (.lf 12 30 2 2)) (.nd (.lf 19 24 11 110) (.lf 9 31 3 6)))
  (.nd (.nd (.lf 14 29 6 12) (.lf 5 32 1 1)) (.nd (.lf 5 32 2 2) (.lf 12 30 4 8))))
  (.nd
  (.nd (.nd (.lf 3 32 5 20) (.lf 18 27 1 1)) (.nd (.lf 18 27 2 2) (.lf 12 30 6 12)))
  (.nd (.nd (.lf 5 32 4 8) (.lf 17 27 10 40)) (.nd (.lf 23 23 1 1) (.lf 23 23 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 32 1 1) (.lf 10 31 1 1)) (.nd (.lf 10 31 2 2) (.lf 23 23 3 6)))
  (.nd (.nd (.lf 18 27 6 12) (.lf 6 32 3 6)) (.nd (.lf 15 29 1 1) (.lf 15 29 2 2))))
  (.nd
  (.nd (.nd (.lf 10 31 4 8) (.lf 13 30 1 1)) (.nd (.lf 13 30 2 2) (.lf 15 29 3 6)))
  (.nd (.nd (.lf 18 27 5 20) (.lf 7 32 1 1)) (.nd (.lf 7 32 2 2) (.lf 12 30 8 32))))))))

private def sqtChunk_7 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 26 1 1) (.lf 20 26 2 2)) (.nd (.lf 7 32 3 6) (.lf 6 32 5 20)))
  (.nd (.nd (.lf 7 32 4 8) (.lf 20 26 3 6)) (.nd (.lf 11 31 1 1) (.lf 11 31 2 2))))
  (.nd
  (.nd (.nd (.lf 7 32 6 12) (.lf 15 29 5 20)) (.nd (.lf 3 32 9 54) (.lf 11 31 3 6)))
  (.nd (.nd (.lf 8 32 1 1) (.lf 0 33 1 1)) (.nd (.lf 1 33 1 1) (.lf 1 33 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 7 32 5 20) (.lf 2 33 1 1)) (.nd (.lf 2 33 2 2) (.lf 1 33 3 6)))
  (.nd (.nd (.lf 14 30 1 1) (.lf 16 29 1 1)) (.nd (.lf 3 33 1 1) (.lf 3 33 2 2))))
  (.nd
  (.nd (.nd (.lf 2 33 4 8) (.lf 14 30 3 6)) (.nd (.lf 16 29 3 6) (.lf 3 33 3 6)))
  (.nd (.nd (.lf 16 29 4 8) (.lf 4 33 1 1)) (.nd (.lf 4 33 2 2) (.lf 8 32 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 28 1 1) (.lf 22 25 1 1)) (.nd (.lf 22 25 2 2) (.lf 23 23 9 54)))
  (.nd (.nd (.lf 4 33 4 8) (.lf 18 28 3 6)) (.nd (.lf 5 33 1 1) (.lf 5 33 2 2))))
  (.nd
  (.nd (.nd (.lf 22 25 4 8) (.lf 21 26 1 1)) (.nd (.lf 21 26 2 2) (.lf 5 33 3 6)))
  (.nd (.nd (.lf 22 25 6 12) (.lf 5 33 4 8)) (.nd (.lf 21 26 3 6) (.lf 11 31 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 32 1 1) (.lf 6 33 1 1)) (.nd (.lf 6 33 2 2) (.lf 18 28 5 20)))
  (.nd (.nd (.lf 22 25 5 20) (.lf 20 27 1 1)) (.nd (.lf 13 31 1 1) (.lf 13 31 2 2))))
  (.nd
  (.nd (.nd (.lf 6 33 4 8) (.lf 5 33 5 20)) (.nd (.lf 20 27 3 6) (.lf 13 31 3 6)))
  (.nd (.nd (.lf 20 27 4 8) (.lf 13 31 4 8)) (.nd (.lf 7 33 1 1) (.lf 7 33 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 27 6 12) (.lf 13 31 6 12)) (.nd (.lf 0 33 9 54) (.lf 7 33 3 6)))
  (.nd (.nd (.lf 6 33 5 20) (.lf 11 32 1 1)) (.nd (.lf 11 32 2 2) (.lf 18 28 10 40))))
  (.nd
  (.nd (.nd (.lf 20 27 5 20) (.lf 13 31 5 20)) (.nd (.lf 11 32 3 6) (.lf 3 33 9 54)))
  (.nd (.nd (.lf 24 24 1 1) (.lf 8 33 1 1)) (.nd (.lf 23 25 1 1) (.lf 23 25 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 34 1 1) (.lf 1 34 1 1)) (.nd (.lf 1 34 2 2) (.lf 23 25 3 6)))
  (.nd (.nd (.lf 2 34 1 1) (.lf 2 34 2 2)) (.nd (.lf 1 34 3 6) (.lf 0 34 4 8))))
  (.nd
  (.nd (.nd (.lf 1 34 4 8) (.lf 3 34 1 1)) (.nd (.lf 3 34 2 2) (.lf 2 34 4 8)))
  (.nd (.nd (.lf 12 32 1 1) (.lf 12 32 2 2)) (.nd (.lf 9 33 1 1) (.lf 9 33 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 34 1 1) (.lf 4 34 2 2)) (.nd (.lf 7 28 19 342) (.lf 9 33 3 6)))
  (.nd (.nd (.lf 1 34 5 20) (.lf 4 34 3 6)) (.nd (.lf 6 33 9 54) (.lf 4 34 4 8))))
  (.nd
  (.nd (.nd (.lf 1 32 13 156) (.lf 5 34 1 1)) (.nd (.lf 5 34 2 2) (.lf 4 34 6 12)))
  (.nd (.nd (.lf 20 28 1 1) (.lf 20 28 2 2)) (.nd (.lf 15 31 1 1) (.lf 15 31 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 34 4 8) (.lf 10 33 1 1)) (.nd (.lf 10 33 2 2) (.lf 15 31 3 6)))
  (.nd (.nd (.lf 6 34 1 1) (.lf 13 32 1 1)) (.nd (.lf 13 32 2 2) (.lf 20 28 6 12))))
  (.nd
  (.nd (.nd (.lf 10 33 4 8) (.lf 6 34 3 6)) (.nd (.lf 13 32 3 6) (.lf 6 34 4 8)))
  (.nd (.nd (.lf 13 32 4 8) (.lf 24 25 1 1)) (.nd (.lf 19 29 1 1) (.lf 19 29 2 2))))))))

private def sqtChunk_8 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 32 6 12) (.lf 7 34 1 1)) (.nd (.lf 7 34 2 2) (.lf 19 29 3 6)))
  (.nd (.nd (.lf 24 25 4 8) (.lf 19 29 4 8)) (.nd (.lf 11 33 1 1) (.lf 11 33 2 2))))
  (.nd
  (.nd (.nd (.lf 7 34 4 8) (.lf 22 27 1 1)) (.nd (.lf 22 27 2 2) (.lf 11 33 3 6)))
  (.nd (.nd (.lf 7 34 6 12) (.lf 16 31 1 1)) (.nd (.lf 16 31 2 2) (.lf 4 34 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 34 1 1) (.lf 8 34 2 2)) (.nd (.lf 16 31 3 6) (.lf 6 34 8 32)))
  (.nd (.nd (.lf 18 30 1 1) (.lf 0 35 1 1)) (.nd (.lf 1 35 1 1) (.lf 1 35 2 2))))
  (.nd
  (.nd (.nd (.lf 16 31 6 12) (.lf 2 35 1 1)) (.nd (.lf 2 35 2 2) (.lf 1 35 3 6)))
  (.nd (.nd (.lf 0 35 4 8) (.lf 12 33 1 1)) (.nd (.lf 3 35 1 1) (.lf 3 35 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 35 4 8) (.lf 9 34 1 1)) (.nd (.lf 9 34 2 2) (.lf 3 35 3 6)))
  (.nd (.nd (.lf 12 33 4 8) (.lf 4 35 1 1)) (.nd (.lf 4 35 2 2) (.lf 18 30 5 20))))
  (.nd
  (.nd (.nd (.lf 9 34 4 8) (.lf 1 35 5 20)) (.nd (.lf 4 35 3 6) (.lf 7 33 11 110)))
  (.nd (.nd (.lf 4 35 4 8) (.lf 15 32 1 1)) (.nd (.lf 5 35 1 1) (.lf 5 35 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 26 1 1) (.lf 24 26 2 2)) (.nd (.lf 15 32 3 6) (.lf 5 35 3 6)))
  (.nd (.nd (.lf 10 34 1 1) (.lf 10 34 2 2)) (.nd (.lf 13 33 1 1) (.lf 13 33 2 2))))
  (.nd
  (.nd (.nd (.lf 4 35 5 20) (.lf 6 35 1 1)) (.nd (.lf 6 35 2 2) (.lf 13 33 3 6)))
  (.nd (.nd (.lf 12 33 8 32) (.lf 13 33 4 8)) (.nd (.lf 6 35 3 6) (.lf 10 34 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 28 1 1) (.lf 22 28 2 2)) (.nd (.lf 2 35 7 42) (.lf 24 26 5 20)))
  (.nd (.nd (.lf 6 35 6 12) (.lf 22 28 3 6)) (.nd (.lf 7 35 1 1) (.lf 7 35 2 2))))
  (.nd
  (.nd (.nd (.lf 9 34 10 40) (.lf 11 34 1 1)) (.nd (.lf 11 34 2 2) (.lf 7 35 3 6)))
  (.nd (.nd (.lf 16 32 1 1) (.lf 16 32 2 2)) (.nd (.lf 21 29 1 1) (.lf 21 29 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 34 4 8) (.lf 14 33 1 1)) (.nd (.lf 14 33 2 2) (.lf 21 29 3 6)))
  (.nd (.nd (.lf 11 34 6 12) (.lf 8 35 1 1)) (.nd (.lf 8 35 2 2) (.lf 16 32 6 12))))
  (.nd
  (.nd (.nd (.lf 14 33 4 8) (.lf 7 35 5 20)) (.nd (.lf 8 35 3 6) (.lf 10 34 10 40)))
  (.nd (.nd (.lf 0 36 1 1) (.lf 1 36 1 1)) (.nd (.lf 1 36 2 2) (.lf 16 32 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 36 1 1) (.lf 25 26 1 1)) (.nd (.lf 25 26 2 2) (.lf 0 36 4 8)))
  (.nd (.nd (.lf 1 36 4 8) (.lf 3 36 1 1)) (.nd (.lf 9 35 1 1) (.lf 9 35 2 2))))
  (.nd
  (.nd (.nd (.lf 25 26 4 8) (.lf 22 28 7 42)) (.nd (.lf 3 36 3 6) (.lf 9 35 3 6)))
  (.nd (.nd (.lf 4 36 1 1) (.lf 17 32 1 1)) (.nd (.lf 15 33 1 1) (.lf 15 33 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 1 36 5 20) (.lf 4 36 3 6)) (.nd (.lf 17 32 3 6) (.lf 15 33 3 6)))
  (.nd (.nd (.lf 17 32 4 8) (.lf 5 36 1 1)) (.nd (.lf 19 31 1 1) (.lf 19 31 2 2))))
  (.nd
  (.nd (.nd (.lf 3 36 5 20) (.lf 10 35 1 1)) (.nd (.lf 10 35 2 2) (.lf 19 31 3 6)))
  (.nd (.nd (.lf 5 36 4 8) (.lf 19 31 4 8)) (.nd (.lf 10 35 3 6) (.lf 4 36 5 20))))))))

private def sqtChunk_9 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 36 1 1) (.lf 6 36 2 2)) (.nd (.lf 0 35 11 110) (.lf 21 29 9 54)))
  (.nd (.nd (.lf 10 35 6 12) (.lf 6 36 3 6)) (.nd (.lf 1 36 7 42) (.lf 6 36 4 8))))
  (.nd
  (.nd (.nd (.lf 5 36 5 20) (.lf 21 30 1 1)) (.nd (.lf 21 30 2 2) (.lf 6 36 6 12)))
  (.nd (.nd (.lf 10 35 5 20) (.lf 7 36 1 1)) (.nd (.lf 11 35 1 1) (.lf 11 35 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 32 1 1) (.lf 18 32 2 2)) (.nd (.lf 7 36 3 6) (.lf 11 35 3 6)))
  (.nd (.nd (.lf 14 34 1 1) (.lf 14 34 2 2)) (.nd (.lf 25 27 1 1) (.lf 25 27 2 2))))
  (.nd
  (.nd (.nd (.lf 7 36 6 12) (.lf 14 34 3 6)) (.nd (.lf 3 36 9 54) (.lf 25 27 3 6)))
  (.nd (.nd (.lf 8 36 1 1) (.lf 20 31 1 1)) (.nd (.lf 20 31 2 2) (.lf 14 34 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 7 36 5 20) (.lf 8 36 3 6)) (.nd (.lf 20 31 3 6) (.lf 8 36 4 8)))
  (.nd (.nd (.lf 20 31 4 8) (.lf 0 37 1 1)) (.nd (.lf 1 37 1 1) (.lf 1 37 2 2))))
  (.nd
  (.nd (.nd (.lf 20 31 6 12) (.lf 2 37 1 1)) (.nd (.lf 2 37 2 2) (.lf 1 37 3 6)))
  (.nd (.nd (.lf 0 37 4 8) (.lf 9 36 1 1)) (.nd (.lf 3 37 1 1) (.lf 3 37 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 37 4 8) (.lf 15 34 1 1)) (.nd (.lf 15 34 2 2) (.lf 3 37 3 6)))
  (.nd (.nd (.lf 22 30 1 1) (.lf 4 37 1 1)) (.nd (.lf 4 37 2 2) (.lf 11 35 7 42))))
  (.nd
  (.nd (.nd (.lf 15 34 4 8) (.lf 22 30 3 6)) (.nd (.lf 4 37 3 6) (.lf 22 30 4 8)))
  (.nd (.nd (.lf 4 37 4 8) (.lf 14 34 7 42)) (.nd (.lf 5 37 1 1) (.lf 5 37 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 36 1 1) (.lf 10 36 2 2)) (.nd (.lf 7 36 9 54) (.lf 5 37 3 6)))
  (.nd (.nd (.lf 15 34 5 20) (.lf 10 36 3 6)) (.nd (.lf 21 31 1 1) (.lf 21 31 2 2))))
  (.nd
  (.nd (.nd (.lf 4 37 5 20) (.lf 6 37 1 1)) (.nd (.lf 6 37 2 2) (.lf 21 31 3 6)))
  (.nd (.nd (.lf 9 36 8 32) (.lf 25 28 1 1)) (.nd (.lf 25 28 2 2) (.lf 1 37 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 34 1 1) (.lf 18 33 1 1)) (.nd (.lf 18 33 2 2) (.lf 10 36 5 20)))
  (.nd (.nd (.lf 25 28 4 8) (.lf 11 36 1 1)) (.nd (.lf 7 37 1 1) (.lf 7 37 2 2))))
  (.nd
  (.nd (.nd (.lf 18 33 4 8) (.lf 14 35 1 1)) (.nd (.lf 14 35 2 2) (.lf 7 37 3 6)))
  (.nd (.nd (.lf 20 32 1 1) (.lf 20 32 2 2)) (.nd (.lf 14 35 3 6) (.lf 10 36 8 32))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 35 4 8) (.lf 23 30 1 1)) (.nd (.lf 23 30 2 2) (.lf 20 32 4 8)))
  (.nd (.nd (.lf 18 33 5 20) (.lf 8 37 1 1)) (.nd (.lf 8 37 2 2) (.lf 20 32 6 12))))
  (.nd
  (.nd (.nd (.lf 23 30 4 8) (.lf 7 37 5 20)) (.nd (.lf 8 37 3 6) (.lf 4 36 16 128)))
  (.nd (.nd (.lf 12 36 1 1) (.lf 12 36 2 2)) (.nd (.lf 19 24 23 506) (.lf 20 32 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 38 1 1) (.lf 1 38 1 1)) (.nd (.lf 1 38 2 2) (.lf 12 36 4 8)))
  (.nd (.nd (.lf 2 38 1 1) (.lf 2 38 2 2)) (.nd (.lf 9 37 1 1) (.lf 9 37 2 2))))
  (.nd
  (.nd (.nd (.lf 1 38 4 8) (.lf 3 38 1 1)) (.nd (.lf 3 38 2 2) (.lf 9 37 3 6)))
  (.nd (.nd (.lf 1 38 6 12) (.lf 9 37 4 8)) (.nd (.lf 27 27 1 1) (.lf 27 27 2 2))))))))

private def sqtChunk_10 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 38 1 1) (.lf 4 38 2 2)) (.nd (.lf 14 35 7 42) (.lf 27 27 3 6)))
  (.nd (.nd (.lf 1 38 5 20) (.lf 13 36 1 1)) (.nd (.lf 25 29 1 1) (.lf 25 29 2 2))))
  (.nd
  (.nd (.nd (.lf 23 30 10 40) (.lf 5 38 1 1)) (.nd (.lf 5 38 2 2) (.lf 25 29 3 6)))
  (.nd (.nd (.lf 13 36 4 8) (.lf 25 29 4 8)) (.nd (.lf 5 38 3 6) (.lf 0 38 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 30 1 1) (.lf 24 30 2 2)) (.nd (.lf 0 37 11 110) (.lf 4 38 5 20)))
  (.nd (.nd (.lf 6 38 1 1) (.lf 16 35 1 1)) (.nd (.lf 16 35 2 2) (.lf 24 30 4 8))))
  (.nd
  (.nd (.nd (.lf 13 36 5 20) (.lf 6 38 3 6)) (.nd (.lf 16 35 3 6) (.lf 6 38 4 8)))
  (.nd (.nd (.lf 16 35 4 8) (.lf 20 33 1 1)) (.nd (.lf 11 37 1 1) (.lf 11 37 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 36 1 1) (.lf 7 38 1 1)) (.nd (.lf 7 38 2 2) (.lf 11 37 3 6)))
  (.nd (.nd (.lf 20 33 4 8) (.lf 14 36 3 6)) (.nd (.lf 7 38 3 6) (.lf 14 36 4 8))))
  (.nd
  (.nd (.nd (.lf 7 38 4 8) (.lf 11 37 6 12)) (.nd (.lf 6 31 23 506) (.lf 14 36 6 12)))
  (.nd (.nd (.lf 7 38 6 12) (.lf 25 29 10 40)) (.nd (.lf 13 36 7 42) (.lf 25 29 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 38 1 1) (.lf 8 38 2 2)) (.nd (.lf 5 38 7 42) (.lf 14 36 5 20)))
  (.nd (.nd (.lf 7 38 5 20) (.lf 12 37 1 1)) (.nd (.lf 17 35 1 1) (.lf 17 35 2 2))))
  (.nd
  (.nd (.nd (.lf 5 38 12 48) (.lf 19 34 1 1)) (.nd (.lf 19 34 2 2) (.lf 17 35 3 6)))
  (.nd (.nd (.lf 12 37 4 8) (.lf 0 39 1 1)) (.nd (.lf 1 39 1 1) (.lf 1 39 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 34 4 8) (.lf 2 39 1 1)) (.nd (.lf 2 39 2 2) (.lf 1 39 3 6)))
  (.nd (.nd (.lf 0 39 4 8) (.lf 1 39 4 8)) (.nd (.lf 3 39 1 1) (.lf 3 39 2 2))))
  (.nd
  (.nd (.nd (.lf 2 39 4 8) (.lf 17 35 5 20)) (.nd (.lf 7 38 7 42) (.lf 3 39 3 6)))
  (.nd (.nd (.lf 19 34 5 20) (.lf 4 39 1 1)) (.nd (.lf 13 37 1 1) (.lf 13 37 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 39 5 20) (.lf 1 39 5 20)) (.nd (.lf 4 39 3 6) (.lf 13 37 3 6)))
  (.nd (.nd (.lf 10 38 1 1) (.lf 10 38 2 2)) (.nd (.lf 5 39 1 1) (.lf 5 39 2 2))))
  (.nd
  (.nd (.nd (.lf 4 39 6 12) (.lf 18 35 1 1)) (.nd (.lf 18 35 2 2) (.lf 5 39 3 6)))
  (.nd (.nd (.lf 16 36 1 1) (.lf 23 32 1 1)) (.nd (.lf 23 32 2 2) (.lf 10 38 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 34 1 1) (.lf 6 39 1 1)) (.nd (.lf 6 39 2 2) (.lf 16 36 4 8)))
  (.nd (.nd (.lf 23 32 4 8) (.lf 20 34 3 6)) (.nd (.lf 6 39 3 6) (.lf 20 34 4 8))))
  (.nd
  (.nd (.nd (.lf 6 39 4 8) (.lf 11 38 1 1)) (.nd (.lf 11 38 2 2) (.lf 20 34 6 12)))
  (.nd (.nd (.lf 28 28 1 1) (.lf 28 28 2 2)) (.nd (.lf 7 39 1 1) (.lf 7 39 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 38 4 8) (.lf 22 33 1 1)) (.nd (.lf 22 33 2 2) (.lf 7 39 3 6)))
  (.nd (.nd (.lf 26 30 1 1) (.lf 26 30 2 2)) (.nd (.lf 22 33 3 6) (.lf 28 28 6 12))))
  (.nd
  (.nd (.nd (.lf 22 33 4 8) (.lf 26 30 3 6)) (.nd (.lf 4 35 19 342) (.lf 26 30 4 8)))
  (.nd (.nd (.lf 11 38 5 20) (.lf 8 39 1 1)) (.nd (.lf 19 35 1 1) (.lf 19 35 2 2))))))))

private def sqtChunk_11 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 38 1 1) (.lf 12 38 2 2)) (.nd (.lf 8 39 3 6) (.lf 19 35 3 6)))
  (.nd (.nd (.lf 8 39 4 8) (.lf 12 38 3 6)) (.nd (.lf 15 37 1 1) (.lf 15 37 2 2))))
  (.nd
  (.nd (.nd (.lf 8 39 6 12) (.lf 21 34 1 1)) (.nd (.lf 21 34 2 2) (.lf 15 37 3 6)))
  (.nd (.nd (.lf 0 40 1 1) (.lf 1 40 1 1)) (.nd (.lf 9 39 1 1) (.lf 9 39 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 40 1 1) (.lf 2 40 2 2)) (.nd (.lf 1 40 3 6) (.lf 9 39 3 6)))
  (.nd (.nd (.lf 1 40 4 8) (.lf 3 40 1 1)) (.nd (.lf 3 40 2 2) (.lf 2 40 4 8))))
  (.nd
  (.nd (.nd (.lf 1 40 6 12) (.lf 13 38 1 1)) (.nd (.lf 13 38 2 2) (.lf 2 40 6 12)))
  (.nd (.nd (.lf 4 40 1 1) (.lf 4 40 2 2)) (.nd (.lf 23 33 1 1) (.lf 23 33 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 36 1 1) (.lf 10 39 1 1)) (.nd (.lf 10 39 2 2) (.lf 23 33 3 6)))
  (.nd (.nd (.lf 13 38 6 12) (.lf 5 40 1 1)) (.nd (.lf 5 40 2 2) (.lf 18 36 4 8))))
  (.nd
  (.nd (.nd (.lf 10 39 4 8) (.lf 27 30 1 1)) (.nd (.lf 27 30 2 2) (.lf 18 36 6 12)))
  (.nd (.nd (.lf 5 40 4 8) (.lf 9 39 8 32)) (.nd (.lf 27 30 3 6) (.lf 4 40 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 40 1 1) (.lf 26 31 1 1)) (.nd (.lf 26 31 2 2) (.lf 18 36 5 20)))
  (.nd (.nd (.lf 14 38 1 1) (.lf 14 38 2 2)) (.nd (.lf 11 39 1 1) (.lf 11 39 2 2))))
  (.nd
  (.nd (.nd (.lf 26 31 4 8) (.lf 14 38 3 6)) (.nd (.lf 4 39 11 110) (.lf 11 39 3 6)))
  (.nd (.nd (.lf 27 30 5 20) (.lf 7 40 1 1)) (.nd (.lf 7 40 2 2) (.lf 14 38 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 39 8 32) (.lf 11 39 6 12)) (.nd (.lf 7 40 3 6) (.lf 6 40 5 20)))
  (.nd (.nd (.lf 7 40 4 8) (.lf 19 36 1 1)) (.nd (.lf 17 37 1 1) (.lf 17 37 2 2))))
  (.nd
  (.nd (.nd (.lf 7 40 6 12) (.lf 11 39 5 20)) (.nd (.lf 19 36 3 6) (.lf 17 37 3 6)))
  (.nd (.nd (.lf 8 40 1 1) (.lf 12 39 1 1)) (.nd (.lf 21 35 1 1) (.lf 21 35 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 7 40 5 20) (.lf 15 38 1 1)) (.nd (.lf 15 38 2 2) (.lf 21 35 3 6)))
  (.nd (.nd (.lf 12 39 4 8) (.lf 21 35 4 8)) (.nd (.lf 15 38 3 6) (.lf 8 40 6 12))))
  (.nd
  (.nd (.nd (.lf 15 38 4 8) (.lf 17 37 5 20)) (.nd (.lf 26 31 7 42) (.lf 14 38 10 40)))
  (.nd (.nd (.lf 15 38 6 12) (.lf 0 41 1 1)) (.nd (.lf 1 41 1 1) (.lf 1 41 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 30 1 1) (.lf 2 41 1 1)) (.nd (.lf 2 41 2 2) (.lf 1 41 3 6)))
  (.nd (.nd (.lf 0 41 4 8) (.lf 28 30 3 6)) (.nd (.lf 3 41 1 1) (.lf 3 41 2 2))))
  (.nd
  (.nd (.nd (.lf 2 41 4 8) (.lf 18 37 1 1)) (.nd (.lf 18 37 2 2) (.lf 3 41 3 6)))
  (.nd (.nd (.lf 20 36 1 1) (.lf 4 41 1 1)) (.nd (.lf 4 41 2 2) (.lf 17 37 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 40 1 1) (.lf 10 40 2 2)) (.nd (.lf 4 41 3 6) (.lf 20 36 4 8)))
  (.nd (.nd (.lf 4 41 4 8) (.lf 10 40 3 6)) (.nd (.lf 5 41 1 1) (.lf 5 41 2 2))))
  (.nd
  (.nd (.nd (.lf 4 41 6 12) (.lf 22 35 1 1)) (.nd (.lf 22 35 2 2) (.lf 5 41 3 6)))
  (.nd (.nd (.lf 18 37 5 20) (.lf 5 41 4 8)) (.nd (.lf 25 33 1 1) (.lf 25 33 2 2))))))))

private def sqtChunk_12 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 35 4 8) (.lf 6 41 1 1)) (.nd (.lf 6 41 2 2) (.lf 25 33 3 6)))
  (.nd (.nd (.lf 22 35 6 12) (.lf 11 40 1 1)) (.nd (.lf 11 40 2 2) (.lf 1 41 7 42))))
  (.nd
  (.nd (.nd (.lf 6 41 4 8) (.lf 5 41 5 20)) (.nd (.lf 11 40 3 6) (.lf 20 36 8 32)))
  (.nd (.nd (.lf 11 40 4 8) (.lf 3 41 10 40)) (.nd (.lf 7 41 1 1) (.lf 7 41 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 34 1 1) (.lf 17 38 1 1)) (.nd (.lf 17 38 2 2) (.lf 7 41 3 6)))
  (.nd (.nd (.lf 6 41 5 20) (.lf 21 36 1 1)) (.nd (.lf 21 36 2 2) (.lf 24 34 4 8))))
  (.nd
  (.nd (.nd (.lf 17 38 4 8) (.lf 29 30 1 1)) (.nd (.lf 29 30 2 2) (.lf 24 34 6 12)))
  (.nd (.nd (.lf 12 40 1 1) (.lf 8 41 1 1)) (.nd (.lf 15 39 1 1) (.lf 15 39 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 29 30 4 8) (.lf 12 40 3 6)) (.nd (.lf 8 41 3 6) (.lf 15 39 3 6)))
  (.nd (.nd (.lf 8 41 4 8) (.lf 27 32 1 1)) (.nd (.lf 23 35 1 1) (.lf 23 35 2 2))))
  (.nd
  (.nd (.nd (.lf 21 36 5 20) (.lf 15 39 6 12)) (.nd (.lf 27 32 3 6) (.lf 23 35 3 6)))
  (.nd (.nd (.lf 27 32 4 8) (.lf 23 35 4 8)) (.nd (.lf 9 41 1 1) (.lf 9 41 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 42 1 1) (.lf 1 42 1 1)) (.nd (.lf 1 42 2 2) (.lf 9 41 3 6)))
  (.nd (.nd (.lf 2 42 1 1) (.lf 13 40 1 1)) (.nd (.lf 13 40 2 2) (.lf 0 42 4 8))))
  (.nd
  (.nd (.nd (.lf 1 42 4 8) (.lf 3 42 1 1)) (.nd (.lf 3 42 2 2) (.lf 2 42 4 8)))
  (.nd (.nd (.lf 13 40 4 8) (.lf 16 39 1 1)) (.nd (.lf 16 39 2 2) (.lf 2 42 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 42 1 1) (.lf 10 41 1 1)) (.nd (.lf 10 41 2 2) (.lf 0 42 5 20)))
  (.nd (.nd (.lf 16 39 4 8) (.lf 4 42 3 6)) (.nd (.lf 10 41 3 6) (.lf 4 42 4 8))))
  (.nd
  (.nd (.nd (.lf 10 41 4 8) (.lf 5 42 1 1)) (.nd (.lf 5 42 2 2) (.lf 4 42 6 12)))
  (.nd (.nd (.lf 3 42 5 20) (.lf 9 41 8 32)) (.nd (.lf 5 42 3 6) (.lf 23 35 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 40 1 1) (.lf 14 40 2 2)) (.nd (.lf 8 41 9 54) (.lf 4 42 5 20)))
  (.nd (.nd (.lf 6 42 1 1) (.lf 24 35 1 1)) (.nd (.lf 11 41 1 1) (.lf 11 41 2 2))))
  (.nd
  (.nd (.nd (.lf 3 42 8 32) (.lf 19 38 1 1)) (.nd (.lf 19 38 2 2) (.lf 11 41 3 6)))
  (.nd (.nd (.lf 28 32 1 1) (.lf 28 32 2 2)) (.nd (.lf 17 39 1 1) (.lf 17 39 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 38 4 8) (.lf 7 42 1 1)) (.nd (.lf 7 42 2 2) (.lf 17 39 3 6)))
  (.nd (.nd (.lf 19 38 6 12) (.lf 17 39 4 8)) (.nd (.lf 27 33 1 1) (.lf 27 33 2 2))))
  (.nd
  (.nd (.nd (.lf 7 42 4 8) (.lf 11 41 5 20)) (.nd (.lf 10 41 7 42) (.lf 27 33 3 6)))
  (.nd (.nd (.lf 19 38 5 20) (.lf 12 41 1 1)) (.nd (.lf 12 41 2 2) (.lf 28 32 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 42 1 1) (.lf 8 42 2 2)) (.nd (.lf 12 41 3 6) (.lf 6 42 8 32)))
  (.nd (.nd (.lf 26 34 1 1) (.lf 26 34 2 2)) (.nd (.lf 10 41 9 54) (.lf 8 42 4 8))))
  (.nd
  (.nd (.nd (.lf 12 41 6 12) (.lf 26 34 3 6)) (.nd (.lf 3 30 31 930) (.lf 26 34 4 8)))
  (.nd (.nd (.lf 24 35 10 40) (.lf 6 42 7 42)) (.nd (.lf 24 35 7 42) (.lf 26 34 6 12))))))))

private def sqtChunk_13 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 38 1 1) (.lf 9 42 1 1)) (.nd (.lf 9 42 2 2) (.lf 8 42 5 20)))
  (.nd (.nd (.lf 24 35 12 48) (.lf 0 43 1 1)) (.nd (.lf 1 43 1 1) (.lf 1 43 2 2))))
  (.nd
  (.nd (.nd (.lf 9 42 4 8) (.lf 2 43 1 1)) (.nd (.lf 2 43 2 2) (.lf 1 43 3 6)))
  (.nd (.nd (.lf 16 40 1 1) (.lf 16 40 2 2)) (.nd (.lf 3 43 1 1) (.lf 3 43 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 43 4 8) (.lf 30 31 1 1)) (.nd (.lf 30 31 2 2) (.lf 3 43 3 6)))
  (.nd (.nd (.lf 10 42 1 1) (.lf 4 43 1 1)) (.nd (.lf 4 43 2 2) (.lf 16 40 6 12))))
  (.nd
  (.nd (.nd (.lf 30 31 4 8) (.lf 10 42 3 6)) (.nd (.lf 4 43 3 6) (.lf 10 42 4 8)))
  (.nd (.nd (.lf 24 36 1 1) (.lf 28 33 1 1)) (.nd (.lf 5 43 1 1) (.lf 5 43 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 43 6 12) (.lf 14 41 1 1)) (.nd (.lf 14 41 2 2) (.lf 5 43 3 6)))
  (.nd (.nd (.lf 28 33 4 8) (.lf 5 43 4 8)) (.nd (.lf 19 39 1 1) (.lf 19 39 2 2))))
  (.nd
  (.nd (.nd (.lf 14 41 4 8) (.lf 6 43 1 1)) (.nd (.lf 6 43 2 2) (.lf 19 39 3 6)))
  (.nd (.nd (.lf 14 41 6 12) (.lf 17 40 1 1)) (.nd (.lf 17 40 2 2) (.lf 24 36 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 43 4 8) (.lf 5 43 5 20)) (.nd (.lf 17 40 3 6) (.lf 10 42 8 32)))
  (.nd (.nd (.lf 17 40 4 8) (.lf 16 40 7 42)) (.nd (.lf 7 43 1 1) (.lf 7 43 2 2))))
  (.nd
  (.nd (.nd (.lf 17 40 6 12) (.lf 26 35 1 1)) (.nd (.lf 26 35 2 2) (.lf 7 43 3 6)))
  (.nd (.nd (.lf 6 43 5 20) (.lf 7 43 4 8)) (.nd (.lf 15 41 1 1) (.lf 15 41 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 42 1 1) (.lf 12 42 2 2)) (.nd (.lf 24 35 11 110) (.lf 15 41 3 6)))
  (.nd (.nd (.lf 26 35 6 12) (.lf 8 43 1 1)) (.nd (.lf 8 43 2 2) (.lf 12 42 4 8))))
  (.nd
  (.nd (.nd (.lf 6 43 8 32) (.lf 7 43 5 20)) (.nd (.lf 8 43 3 6) (.lf 12 42 6 12)))
  (.nd (.nd (.lf 8 43 4 8) (.lf 20 39 1 1)) (.nd (.lf 31 31 1 1) (.lf 31 31 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 40 1 1) (.lf 18 40 2 2)) (.nd (.lf 20 39 3 6) (.lf 31 31 3 6)))
  (.nd (.nd (.lf 22 38 1 1) (.lf 22 38 2 2)) (.nd (.lf 9 43 1 1) (.lf 9 43 2 2))))
  (.nd
  (.nd (.nd (.lf 8 43 5 20) (.lf 13 42 1 1)) (.nd (.lf 13 42 2 2) (.lf 9 43 3 6)))
  (.nd (.nd (.lf 0 44 1 1) (.lf 1 44 1 1)) (.nd (.lf 1 44 2 2) (.lf 22 38 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 44 1 1) (.lf 2 44 2 2)) (.nd (.lf 1 44 3 6) (.lf 0 44 4 8)))
  (.nd (.nd (.lf 1 44 4 8) (.lf 3 44 1 1)) (.nd (.lf 3 44 2 2) (.lf 2 44 4 8))))
  (.nd
  (.nd (.nd (.lf 1 44 6 12) (.lf 10 43 1 1)) (.nd (.lf 10 43 2 2) (.lf 2 44 6 12)))
  (.nd (.nd (.lf 4 44 1 1) (.lf 4 44 2 2)) (.nd (.lf 27 35 1 1) (.lf 27 35 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 43 4 8) (.lf 4 44 3 6)) (.nd (.lf 0 43 11 110) (.lf 27 35 3 6)))
  (.nd (.nd (.lf 14 42 1 1) (.lf 5 44 1 1)) (.nd (.lf 21 39 1 1) (.lf 21 39 2 2))))
  (.nd
  (.nd (.nd (.lf 3 44 5 20) (.lf 14 42 3 6)) (.nd (.lf 5 44 3 6) (.lf 21 39 3 6)))
  (.nd (.nd (.lf 5 44 4 8) (.lf 21 39 4 8)) (.nd (.lf 11 43 1 1) (.lf 11 43 2 2))))))))

private def sqtChunk_14 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 44 1 1) (.lf 23 38 1 1)) (.nd (.lf 23 38 2 2) (.lf 11 43 3 6)))
  (.nd (.nd (.lf 3 44 8 32) (.lf 6 44 3 6)) (.nd (.lf 23 38 3 6) (.lf 6 44 4 8))))
  (.nd
  (.nd (.nd (.lf 23 38 4 8) (.lf 21 39 5 20)) (.nd (.lf 28 33 11 110) (.lf 6 44 6 12)))
  (.nd (.nd (.lf 23 38 6 12) (.lf 7 44 1 1)) (.nd (.lf 7 44 2 2) (.lf 2 44 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 43 10 40) (.lf 15 42 1 1)) (.nd (.lf 15 42 2 2) (.lf 6 44 5 20)))
  (.nd (.nd (.lf 7 44 4 8) (.lf 12 43 1 1)) (.nd (.lf 25 37 1 1) (.lf 25 37 2 2))))
  (.nd
  (.nd (.nd (.lf 15 42 4 8) (.lf 29 34 1 1)) (.nd (.lf 29 34 2 2) (.lf 25 37 3 6)))
  (.nd (.nd (.lf 8 44 1 1) (.lf 8 44 2 2)) (.nd (.lf 29 34 3 6) (.lf 21 39 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 29 34 4 8) (.lf 18 41 1 1)) (.nd (.lf 18 41 2 2) (.lf 8 44 4 8)))
  (.nd (.nd (.lf 15 42 5 20) (.lf 28 35 1 1)) (.nd (.lf 28 35 2 2) (.lf 8 44 6 12))))
  (.nd
  (.nd (.nd (.lf 18 41 4 8) (.lf 25 37 5 20)) (.nd (.lf 28 35 3 6) (.lf 21 39 9 54)))
  (.nd (.nd (.lf 28 35 4 8) (.lf 9 44 1 1)) (.nd (.lf 13 43 1 1) (.lf 13 43 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 42 1 1) (.lf 16 42 2 2)) (.nd (.lf 9 44 3 6) (.lf 13 43 3 6)))
  (.nd (.nd (.lf 9 44 4 8) (.lf 0 45 1 1)) (.nd (.lf 1 45 1 1) (.lf 1 45 2 2))))
  (.nd
  (.nd (.nd (.lf 28 35 5 20) (.lf 2 45 1 1)) (.nd (.lf 2 45 2 2) (.lf 1 45 3 6)))
  (.nd (.nd (.lf 0 45 4 8) (.lf 1 45 4 8)) (.nd (.lf 3 45 1 1) (.lf 3 45 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 44 1 1) (.lf 10 44 2 2)) (.nd (.lf 29 34 7 42) (.lf 3 45 3 6)))
  (.nd (.nd (.lf 2 45 6 12) (.lf 4 45 1 1)) (.nd (.lf 19 41 1 1) (.lf 19 41 2 2))))
  (.nd
  (.nd (.nd (.lf 0 45 5 20) (.lf 14 43 1 1)) (.nd (.lf 14 43 2 2) (.lf 19 41 3 6)))
  (.nd (.nd (.lf 32 32 1 1) (.lf 32 32 2 2)) (.nd (.lf 5 45 1 1) (.lf 5 45 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 43 4 8) (.lf 17 42 1 1)) (.nd (.lf 17 42 2 2) (.lf 5 45 3 6)))
  (.nd (.nd (.lf 30 34 1 1) (.lf 11 44 1 1)) (.nd (.lf 11 44 2 2) (.lf 32 32 6 12))))
  (.nd
  (.nd (.nd (.lf 17 42 4 8) (.lf 6 45 1 1)) (.nd (.lf 6 45 2 2) (.lf 30 34 4 8)))
  (.nd (.nd (.lf 11 44 4 8) (.lf 3 45 8 32)) (.nd (.lf 29 35 1 1) (.lf 29 35 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 45 4 8) (.lf 25 38 1 1)) (.nd (.lf 25 38 2 2) (.lf 29 35 3 6)))
  (.nd (.nd (.lf 17 42 5 20) (.lf 29 35 4 8)) (.nd (.lf 7 45 1 1) (.lf 7 45 2 2))))
  (.nd
  (.nd (.nd (.lf 25 38 4 8) (.lf 29 35 6 12)) (.nd (.lf 0 45 9 54) (.lf 7 45 3 6)))
  (.nd (.nd (.lf 12 44 1 1) (.lf 20 41 1 1)) (.nd (.lf 20 41 2 2) (.lf 19 41 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 40 1 1) (.lf 22 40 2 2)) (.nd (.lf 20 41 3 6) (.lf 12 44 4 8)))
  (.nd (.nd (.lf 18 42 1 1) (.lf 8 45 1 1)) (.nd (.lf 8 45 2 2) (.lf 22 40 4 8))))
  (.nd
  (.nd (.nd (.lf 20 41 6 12) (.lf 18 42 3 6)) (.nd (.lf 8 45 3 6) (.lf 18 42 4 8)))
  (.nd (.nd (.lf 8 45 4 8) (.lf 24 39 1 1)) (.nd (.lf 27 37 1 1) (.lf 27 37 2 2))))))))

private def sqtChunk_15 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 41 5 20) (.lf 32 32 9 54)) (.nd (.lf 24 39 3 6) (.lf 27 37 3 6)))
  (.nd (.nd (.lf 24 39 4 8) (.lf 13 44 1 1)) (.nd (.lf 9 45 1 1) (.lf 9 45 2 2))))
  (.nd
  (.nd (.nd (.lf 8 45 5 20) (.lf 27 37 6 12)) (.nd (.lf 13 44 3 6) (.lf 9 45 3 6)))
  (.nd (.nd (.lf 13 44 4 8) (.lf 32 33 1 1)) (.nd (.lf 32 33 2 2) (.lf 7 45 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 46 1 1) (.lf 1 46 1 1)) (.nd (.lf 1 46 2 2) (.lf 18 42 8 32)))
  (.nd (.nd (.lf 2 46 1 1) (.lf 2 46 2 2)) (.nd (.lf 21 41 1 1) (.lf 21 41 2 2))))
  (.nd
  (.nd (.nd (.lf 1 46 4 8) (.lf 3 46 1 1)) (.nd (.lf 3 46 2 2) (.lf 21 41 3 6)))
  (.nd (.nd (.lf 1 46 6 12) (.lf 23 40 1 1)) (.nd (.lf 23 40 2 2) (.lf 2 46 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 46 1 1) (.lf 4 46 2 2)) (.nd (.lf 23 40 3 6) (.lf 0 46 5 20)))
  (.nd (.nd (.lf 23 40 4 8) (.lf 29 36 1 1)) (.nd (.lf 17 43 1 1) (.lf 17 43 2 2))))
  (.nd
  (.nd (.nd (.lf 23 40 6 12) (.lf 5 46 1 1)) (.nd (.lf 5 46 2 2) (.lf 17 43 3 6)))
  (.nd (.nd (.lf 29 36 4 8) (.lf 17 43 4 8)) (.nd (.lf 11 45 1 1) (.lf 11 45 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 46 4 8) (.lf 17 43 6 12)) (.nd (.lf 24 39 9 54) (.lf 11 45 3 6)))
  (.nd (.nd (.lf 6 46 1 1) (.lf 28 37 1 1)) (.nd (.lf 28 37 2 2) (.lf 0 46 10 40))))
  (.nd
  (.nd (.nd (.lf 29 36 5 20) (.lf 6 46 3 6)) (.nd (.lf 28 37 3 6) (.lf 6 46 4 8)))
  (.nd (.nd (.lf 28 37 4 8) (.lf 15 44 1 1)) (.nd (.lf 15 44 2 2) (.lf 6 46 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 42 1 1) (.lf 7 46 1 1)) (.nd (.lf 7 46 2 2) (.lf 2 46 12 48)))
  (.nd (.nd (.lf 15 44 4 8) (.lf 12 45 1 1)) (.nd (.lf 12 45 2 2) (.lf 20 42 4 8))))
  (.nd
  (.nd (.nd (.lf 7 46 4 8) (.lf 18 43 1 1)) (.nd (.lf 18 43 2 2) (.lf 20 42 6 12)))
  (.nd (.nd (.lf 24 40 1 1) (.lf 24 40 2 2)) (.nd (.lf 33 33 1 1) (.lf 33 33 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 46 1 1) (.lf 8 46 2 2)) (.nd (.lf 5 46 7 42) (.lf 33 33 3 6)))
  (.nd (.nd (.lf 7 46 5 20) (.lf 8 46 3 6)) (.nd (.lf 31 35 1 1) (.lf 31 35 2 2))))
  (.nd
  (.nd (.nd (.lf 12 45 5 20) (.lf 33 33 6 12)) (.nd (.lf 29 36 9 54) (.lf 31 35 3 6)))
  (.nd (.nd (.lf 16 44 1 1) (.lf 16 44 2 2)) (.nd (.lf 13 45 1 1) (.lf 13 45 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 30 36 1 1) (.lf 9 46 1 1)) (.nd (.lf 9 46 2 2) (.lf 13 45 3 6)))
  (.nd (.nd (.lf 12 45 8 32) (.lf 30 36 3 6)) (.nd (.lf 9 46 3 6) (.lf 30 36 4 8))))
  (.nd
  (.nd (.nd (.lf 9 46 4 8) (.lf 21 42 1 1)) (.nd (.lf 21 42 2 2) (.lf 30 36 6 12)))
  (.nd (.nd (.lf 9 46 6 12) (.lf 0 47 1 1)) (.nd (.lf 1 47 1 1) (.lf 1 47 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 42 4 8) (.lf 2 47 1 1)) (.nd (.lf 2 47 2 2) (.lf 1 47 3 6)))
  (.nd (.nd (.lf 10 46 1 1) (.lf 10 46 2 2)) (.nd (.lf 3 47 1 1) (.lf 3 47 2 2))))
  (.nd
  (.nd (.nd (.lf 2 47 4 8) (.lf 14 45 1 1)) (.nd (.lf 14 45 2 2) (.lf 3 47 3 6)))
  (.nd (.nd (.lf 21 42 5 20) (.lf 4 47 1 1)) (.nd (.lf 4 47 2 2) (.lf 10 46 6 12))))))))

private def sqtChunk_16 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 38 1 1) (.lf 28 38 2 2)) (.nd (.lf 4 47 3 6) (.lf 33 33 9 54)))
  (.nd (.nd (.lf 4 47 4 8) (.lf 28 38 3 6)) (.nd (.lf 5 47 1 1) (.lf 5 47 2 2))))
  (.nd
  (.nd (.nd (.lf 4 47 6 12) (.lf 11 46 1 1)) (.nd (.lf 11 46 2 2) (.lf 5 47 3 6)))
  (.nd (.nd (.lf 14 45 5 20) (.lf 5 47 4 8)) (.nd (.lf 11 46 3 6) (.lf 30 36 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 46 4 8) (.lf 6 47 1 1)) (.nd (.lf 6 47 2 2) (.lf 28 38 5 20)))
  (.nd (.nd (.lf 22 42 1 1) (.lf 20 43 1 1)) (.nd (.lf 15 45 1 1) (.lf 15 45 2 2))))
  (.nd
  (.nd (.nd (.lf 6 47 4 8) (.lf 22 42 3 6)) (.nd (.lf 20 43 3 6) (.lf 15 45 3 6)))
  (.nd (.nd (.lf 20 43 4 8) (.lf 24 41 1 1)) (.nd (.lf 7 47 1 1) (.lf 7 47 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 46 1 1) (.lf 12 46 2 2)) (.nd (.lf 24 41 3 6) (.lf 7 47 3 6)))
  (.nd (.nd (.lf 24 41 4 8) (.lf 12 46 3 6)) (.nd (.lf 4 47 7 42) (.lf 12 46 4 8))))
  (.nd
  (.nd (.nd (.lf 20 43 5 20) (.lf 30 37 1 1)) (.nd (.lf 30 37 2 2) (.lf 12 46 6 12)))
  (.nd (.nd (.lf 4 47 12 48) (.lf 8 47 1 1)) (.nd (.lf 8 47 2 2) (.lf 5 47 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 40 1 1) (.lf 26 40 2 2)) (.nd (.lf 8 47 3 6) (.lf 12 46 5 20)))
  (.nd (.nd (.lf 8 47 4 8) (.lf 16 45 1 1)) (.nd (.lf 16 45 2 2) (.lf 26 40 4 8))))
  (.nd
  (.nd (.nd (.lf 8 47 6 12) (.lf 13 46 1 1)) (.nd (.lf 13 46 2 2) (.lf 26 40 6 12)))
  (.nd (.nd (.lf 16 45 4 8) (.lf 22 42 7 42)) (.nd (.lf 9 47 1 1) (.lf 9 47 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 46 4 8) (.lf 23 42 1 1)) (.nd (.lf 23 42 2 2) (.lf 9 47 3 6)))
  (.nd (.nd (.lf 13 46 6 12) (.lf 19 44 1 1)) (.nd (.lf 19 44 2 2) (.lf 7 47 7 42))))
  (.nd
  (.nd (.nd (.lf 23 42 4 8) (.lf 9 47 6 12)) (.nd (.lf 19 44 3 6) (.lf 15 45 9 54)))
  (.nd (.nd (.lf 0 48 1 1) (.lf 1 48 1 1)) (.nd (.lf 25 41 1 1) (.lf 25 41 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 48 1 1) (.lf 10 47 1 1)) (.nd (.lf 10 47 2 2) (.lf 25 41 3 6)))
  (.nd (.nd (.lf 14 46 1 1) (.lf 3 48 1 1)) (.nd (.lf 17 45 1 1) (.lf 17 45 2 2))))
  (.nd
  (.nd (.nd (.lf 10 47 4 8) (.lf 14 46 3 6)) (.nd (.lf 3 48 3 6) (.lf 17 45 3 6)))
  (.nd (.nd (.lf 4 48 1 1) (.lf 4 48 2 2)) (.nd (.lf 16 45 7 42) (.lf 0 48 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 1 48 5 20) (.lf 4 48 3 6)) (.nd (.lf 13 46 7 42) (.lf 4 48 4 8)))
  (.nd (.nd (.lf 10 47 5 20) (.lf 5 48 1 1)) (.nd (.lf 11 47 1 1) (.lf 11 47 2 2))))
  (.nd
  (.nd (.nd (.lf 3 48 5 20) (.lf 22 43 1 1)) (.nd (.lf 22 43 2 2) (.lf 11 47 3 6)))
  (.nd (.nd (.lf 20 44 1 1) (.lf 20 44 2 2)) (.nd (.lf 22 43 3 6) (.lf 4 48 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 48 1 1) (.lf 15 46 1 1)) (.nd (.lf 15 46 2 2) (.lf 20 44 4 8)))
  (.nd (.nd (.lf 30 38 1 1) (.lf 30 38 2 2)) (.nd (.lf 15 46 3 6) (.lf 6 48 4 8))))
  (.nd
  (.nd (.nd (.lf 15 46 4 8) (.lf 18 45 1 1)) (.nd (.lf 18 45 2 2) (.lf 30 38 4 8)))
  (.nd (.nd (.lf 22 43 5 20) (.lf 7 48 1 1)) (.nd (.lf 7 48 2 2) (.lf 20 44 5 20))))))))

private def sqtChunk_17 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 45 4 8) (.lf 26 41 1 1)) (.nd (.lf 26 41 2 2) (.lf 6 48 5 20)))
  (.nd (.nd (.lf 7 48 4 8) (.lf 4 48 7 42)) (.nd (.lf 29 39 1 1) (.lf 29 39 2 2))))
  (.nd
  (.nd (.nd (.lf 26 41 4 8) (.lf 14 46 9 54)) (.nd (.lf 3 48 9 54) (.lf 29 39 3 6)))
  (.nd (.nd (.lf 8 48 1 1) (.lf 8 48 2 2)) (.nd (.lf 5 48 7 42) (.lf 11 47 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 46 1 1) (.lf 16 46 2 2)) (.nd (.lf 22 43 7 42) (.lf 8 48 4 8)))
  (.nd (.nd (.lf 26 41 5 20) (.lf 21 44 1 1)) (.nd (.lf 13 47 1 1) (.lf 13 47 2 2))))
  (.nd
  (.nd (.nd (.lf 18 45 8 32) (.lf 34 35 1 1)) (.nd (.lf 34 35 2 2) (.lf 13 47 3 6)))
  (.nd (.nd (.lf 28 40 1 1) (.lf 9 48 1 1)) (.nd (.lf 19 45 1 1) (.lf 19 45 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 34 35 4 8) (.lf 25 42 1 1)) (.nd (.lf 25 42 2 2) (.lf 19 45 3 6)))
  (.nd (.nd (.lf 9 48 4 8) (.lf 32 37 1 1)) (.nd (.lf 32 37 2 2) (.lf 28 40 6 12))))
  (.nd
  (.nd (.nd (.lf 25 42 4 8) (.lf 13 47 5 20)) (.nd (.lf 32 37 3 6) (.lf 8 48 8 32)))
  (.nd (.nd (.lf 32 37 4 8) (.lf 0 49 1 1)) (.nd (.lf 1 49 1 1) (.lf 1 49 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 48 1 1) (.lf 2 49 1 1)) (.nd (.lf 2 49 2 2) (.lf 1 49 3 6)))
  (.nd (.nd (.lf 0 49 4 8) (.lf 10 48 3 6)) (.nd (.lf 3 49 1 1) (.lf 3 49 2 2))))
  (.nd
  (.nd (.nd (.lf 2 49 4 8) (.lf 1 49 6 12)) (.nd (.lf 1 48 11 110) (.lf 3 49 3 6)))
  (.nd (.nd (.lf 2 49 6 12) (.lf 4 49 1 1)) (.nd (.lf 4 49 2 2) (.lf 13 47 7 42)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 44 1 1) (.lf 30 39 1 1)) (.nd (.lf 30 39 2 2) (.lf 10 48 5 20)))
  (.nd (.nd (.lf 4 49 4 8) (.lf 11 48 1 1)) (.nd (.lf 5 49 1 1) (.lf 5 49 2 2))))
  (.nd
  (.nd (.nd (.lf 30 39 4 8) (.lf 3 49 5 20)) (.nd (.lf 11 48 3 6) (.lf 5 49 3 6)))
  (.nd (.nd (.lf 11 48 4 8) (.lf 5 49 4 8)) (.nd (.lf 15 47 1 1) (.lf 15 47 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 4 49 5 20) (.lf 6 49 1 1)) (.nd (.lf 6 49 2 2) (.lf 15 47 3 6)))
  (.nd (.nd (.lf 18 46 1 1) (.lf 29 40 1 1)) (.nd (.lf 29 40 2 2) (.lf 1 49 7 42))))
  (.nd
  (.nd (.nd (.lf 6 49 4 8) (.lf 18 46 3 6)) (.nd (.lf 29 40 3 6) (.lf 18 46 4 8)))
  (.nd (.nd (.lf 12 48 1 1) (.lf 12 48 2 2)) (.nd (.lf 7 49 1 1) (.lf 7 49 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 34 36 1 1) (.lf 34 36 2 2)) (.nd (.lf 0 49 9 54) (.lf 7 49 3 6)))
  (.nd (.nd (.lf 6 49 5 20) (.lf 34 36 3 6)) (.nd (.lf 33 37 1 1) (.lf 33 37 2 2))))
  (.nd
  (.nd (.nd (.lf 29 40 5 20) (.lf 7 49 6 12)) (.nd (.lf 30 39 7 42) (.lf 33 37 3 6)))
  (.nd (.nd (.lf 11 48 10 40) (.lf 8 49 1 1)) (.nd (.lf 21 45 1 1) (.lf 21 45 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 38 1 1) (.lf 32 38 2 2)) (.nd (.lf 8 49 3 6) (.lf 21 45 3 6)))
  (.nd (.nd (.lf 8 49 4 8) (.lf 13 48 1 1)) (.nd (.lf 25 43 1 1) (.lf 25 43 2 2))))
  (.nd
  (.nd (.nd (.lf 8 49 6 12) (.lf 19 46 1 1)) (.nd (.lf 19 46 2 2) (.lf 25 43 3 6)))
  (.nd (.nd (.lf 13 48 4 8) (.lf 25 43 4 8)) (.nd (.lf 9 49 1 1) (.lf 9 49 2 2))))))))

private def sqtChunk_18 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 46 4 8) (.lf 21 45 5 20)) (.nd (.lf 21 44 11 110) (.lf 9 49 3 6)))
  (.nd (.nd (.lf 19 46 6 12) (.lf 9 49 4 8)) (.nd (.lf 6 49 9 54) (.lf 7 49 7 42))))
  (.nd
  (.nd (.nd (.lf 13 48 5 20) (.lf 27 42 1 1)) (.nd (.lf 27 42 2 2) (.lf 19 45 11 110)))
  (.nd (.nd (.lf 19 46 5 20) (.lf 21 45 8 32)) (.nd (.lf 17 47 1 1) (.lf 17 47 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 50 1 1) (.lf 1 50 1 1)) (.nd (.lf 1 50 2 2) (.lf 17 47 3 6)))
  (.nd (.nd (.lf 2 50 1 1) (.lf 2 50 2 2)) (.nd (.lf 1 50 3 6) (.lf 0 50 4 8))))
  (.nd
  (.nd (.nd (.lf 1 50 4 8) (.lf 3 50 1 1)) (.nd (.lf 3 50 2 2) (.lf 2 50 4 8)))
  (.nd (.nd (.lf 24 44 1 1) (.lf 24 44 2 2)) (.nd (.lf 3 50 3 6) (.lf 2 50 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 50 1 1) (.lf 4 50 2 2)) (.nd (.lf 19 46 7 42) (.lf 24 44 4 8)))
  (.nd (.nd (.lf 1 50 5 20) (.lf 35 36 1 1)) (.nd (.lf 11 49 1 1) (.lf 11 49 2 2))))
  (.nd
  (.nd (.nd (.lf 27 42 8 32) (.lf 5 50 1 1)) (.nd (.lf 5 50 2 2) (.lf 11 49 3 6)))
  (.nd (.nd (.lf 35 36 4 8) (.lf 15 48 1 1)) (.nd (.lf 15 48 2 2) (.lf 24 44 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 50 4 8) (.lf 18 47 1 1)) (.nd (.lf 18 47 2 2) (.lf 4 50 5 20)))
  (.nd (.nd (.lf 6 50 1 1) (.lf 6 50 2 2)) (.nd (.lf 18 47 3 6) (.lf 17 47 7 42))))
  (.nd
  (.nd (.nd (.lf 18 47 4 8) (.lf 6 50 3 6)) (.nd (.lf 1 50 7 42) (.lf 6 50 4 8)))
  (.nd (.nd (.lf 5 50 5 20) (.lf 12 49 1 1)) (.nd (.lf 12 49 2 2) (.lf 6 50 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 42 1 1) (.lf 7 50 1 1)) (.nd (.lf 7 50 2 2) (.lf 17 47 9 54)))
  (.nd (.nd (.lf 12 49 4 8) (.lf 28 42 3 6)) (.nd (.lf 23 45 1 1) (.lf 23 45 2 2))))
  (.nd
  (.nd (.nd (.lf 7 50 4 8) (.lf 21 46 1 1)) (.nd (.lf 21 46 2 2) (.lf 23 45 3 6)))
  (.nd (.nd (.lf 16 48 1 1) (.lf 25 44 1 1)) (.nd (.lf 25 44 2 2) (.lf 11 49 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 50 1 1) (.lf 8 50 2 2)) (.nd (.lf 25 44 3 6) (.lf 16 48 4 8)))
  (.nd (.nd (.lf 25 44 4 8) (.lf 8 50 3 6)) (.nd (.lf 13 49 1 1) (.lf 13 49 2 2))))
  (.nd
  (.nd (.nd (.lf 25 44 6 12) (.lf 23 45 5 20)) (.nd (.lf 18 47 7 42) (.lf 13 49 3 6)))
  (.nd (.nd (.lf 21 46 5 20) (.lf 13 49 4 8)) (.nd (.lf 27 43 1 1) (.lf 27 43 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 44 5 20) (.lf 9 50 1 1)) (.nd (.lf 9 50 2 2) (.lf 27 43 3 6)))
  (.nd (.nd (.lf 12 49 10 40) (.lf 27 43 4 8)) (.nd (.lf 9 50 3 6) (.lf 28 42 10 40))))
  (.nd
  (.nd (.nd (.lf 9 50 4 8) (.lf 13 49 5 20)) (.nd (.lf 7 50 7 42) (.lf 16 48 8 32)))
  (.nd (.nd (.lf 36 36 1 1) (.lf 17 48 1 1)) (.nd (.lf 35 37 1 1) (.lf 35 37 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 46 10 40) (.lf 14 49 1 1)) (.nd (.lf 14 49 2 2) (.lf 35 37 3 6)))
  (.nd (.nd (.lf 10 50 1 1) (.lf 0 51 1 1)) (.nd (.lf 1 51 1 1) (.lf 1 51 2 2))))
  (.nd
  (.nd (.nd (.lf 14 49 4 8) (.lf 2 51 1 1)) (.nd (.lf 2 51 2 2) (.lf 1 51 3 6)))
  (.nd (.nd (.lf 0 51 4 8) (.lf 20 47 1 1)) (.nd (.lf 3 51 1 1) (.lf 3 51 2 2))))))))

private def sqtChunk_19 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 26 44 1 1) (.lf 26 44 2 2)) (.nd (.lf 20 47 3 6) (.lf 3 51 3 6)))
  (.nd (.nd (.lf 20 47 4 8) (.lf 4 51 1 1)) (.nd (.lf 4 51 2 2) (.lf 26 44 4 8))))
  (.nd
  (.nd (.nd (.lf 0 51 5 20) (.lf 11 50 1 1)) (.nd (.lf 11 50 2 2) (.lf 26 44 6 12)))
  (.nd (.nd (.lf 32 40 1 1) (.lf 32 40 2 2)) (.nd (.lf 5 51 1 1) (.lf 5 51 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 48 1 1) (.lf 18 48 2 2)) (.nd (.lf 35 36 11 110) (.lf 5 51 3 6)))
  (.nd (.nd (.lf 11 50 6 12) (.lf 28 43 1 1)) (.nd (.lf 28 43 2 2) (.lf 18 48 4 8))))
  (.nd
  (.nd (.nd (.lf 4 51 5 20) (.lf 6 51 1 1)) (.nd (.lf 6 51 2 2) (.lf 18 48 6 12)))
  (.nd (.nd (.lf 28 43 4 8) (.lf 10 50 7 42)) (.nd (.lf 31 41 1 1) (.lf 31 41 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 50 1 1) (.lf 23 46 1 1)) (.nd (.lf 23 46 2 2) (.lf 31 41 3 6)))
  (.nd (.nd (.lf 6 51 6 12) (.lf 12 50 3 6)) (.nd (.lf 7 51 1 1) (.lf 7 51 2 2))))
  (.nd
  (.nd (.nd (.lf 23 46 4 8) (.lf 31 41 6 12)) (.nd (.lf 0 51 9 54) (.lf 7 51 3 6)))
  (.nd (.nd (.lf 6 51 5 20) (.lf 16 49 1 1)) (.nd (.lf 16 49 2 2) (.lf 18 48 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 50 10 40) (.lf 31 41 5 20)) (.nd (.lf 16 49 3 6) (.lf 12 50 5 20)))
  (.nd (.nd (.lf 30 42 1 1) (.lf 8 51 1 1)) (.nd (.lf 8 51 2 2) (.lf 5 51 7 42))))
  (.nd
  (.nd (.nd (.lf 16 49 6 12) (.lf 13 50 1 1)) (.nd (.lf 13 50 2 2) (.lf 30 42 4 8)))
  (.nd (.nd (.lf 8 51 4 8) (.lf 31 41 8 32)) (.nd (.lf 13 50 3 6) (.lf 30 42 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 50 4 8) (.lf 34 39 1 1)) (.nd (.lf 34 39 2 2) (.lf 5 51 9 54)))
  (.nd (.nd (.lf 13 50 6 12) (.lf 7 51 8 32)) (.nd (.lf 9 51 1 1) (.lf 9 51 2 2))))
  (.nd
  (.nd (.nd (.lf 34 39 4 8) (.lf 12 50 7 42)) (.nd (.lf 23 46 7 42) (.lf 9 51 3 6)))
  (.nd (.nd (.lf 13 50 5 20) (.lf 33 40 1 1)) (.nd (.lf 17 49 1 1) (.lf 17 49 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 46 1 1) (.lf 22 47 1 1)) (.nd (.lf 22 47 2 2) (.lf 17 49 3 6)))
  (.nd (.nd (.lf 14 50 1 1) (.lf 14 50 2 2)) (.nd (.lf 22 47 3 6) (.lf 24 46 4 8))))
  (.nd
  (.nd (.nd (.lf 22 47 4 8) (.lf 10 51 1 1)) (.nd (.lf 10 51 2 2) (.lf 14 50 4 8)))
  (.nd (.nd (.lf 0 52 1 1) (.lf 1 52 1 1)) (.nd (.lf 1 52 2 2) (.lf 14 50 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 52 1 1) (.lf 2 52 2 2)) (.nd (.lf 1 52 3 6) (.lf 0 52 4 8)))
  (.nd (.nd (.lf 1 52 4 8) (.lf 3 52 1 1)) (.nd (.lf 3 52 2 2) (.lf 2 52 4 8))))
  (.nd
  (.nd (.nd (.lf 1 52 6 12) (.lf 30 42 9 54)) (.nd (.lf 3 52 3 6) (.lf 2 52 6 12)))
  (.nd (.nd (.lf 4 52 1 1) (.lf 4 52 2 2)) (.nd (.lf 11 51 1 1) (.lf 11 51 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 1 52 5 20) (.lf 15 50 1 1)) (.nd (.lf 15 50 2 2) (.lf 11 51 3 6)))
  (.nd (.nd (.lf 33 40 10 40) (.lf 5 52 1 1)) (.nd (.lf 5 52 2 2) (.lf 4 52 6 12))))
  (.nd
  (.nd (.nd (.lf 15 50 4 8) (.lf 11 51 6 12)) (.nd (.lf 5 52 3 6) (.lf 0 52 8 32)))
  (.nd (.nd (.lf 5 52 4 8) (.lf 14 50 7 42)) (.nd (.lf 23 47 1 1) (.lf 23 47 2 2))))))))

private def sqtChunk_20 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 52 1 1) (.lf 25 46 1 1)) (.nd (.lf 25 46 2 2) (.lf 23 47 3 6)))
  (.nd (.nd (.lf 15 50 5 20) (.lf 12 51 1 1)) (.nd (.lf 35 39 1 1) (.lf 35 39 2 2))))
  (.nd
  (.nd (.nd (.lf 25 46 4 8) (.lf 30 43 1 1)) (.nd (.lf 30 43 2 2) (.lf 35 39 3 6)))
  (.nd (.nd (.lf 12 51 4 8) (.lf 7 52 1 1)) (.nd (.lf 27 45 1 1) (.lf 27 45 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 50 1 1) (.lf 16 50 2 2)) (.nd (.lf 7 52 3 6) (.lf 27 45 3 6)))
  (.nd (.nd (.lf 7 52 4 8) (.lf 16 50 3 6)) (.nd (.lf 19 49 1 1) (.lf 19 49 2 2))))
  (.nd
  (.nd (.nd (.lf 12 51 5 20) (.lf 35 39 5 20)) (.nd (.lf 15 50 7 42) (.lf 19 49 3 6)))
  (.nd (.nd (.lf 8 52 1 1) (.lf 8 52 2 2)) (.nd (.lf 13 51 1 1) (.lf 13 51 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 7 52 5 20) (.lf 8 52 3 6)) (.nd (.lf 8 51 11 110) (.lf 13 51 3 6)))
  (.nd (.nd (.lf 12 51 8 32) (.lf 29 44 1 1)) (.nd (.lf 29 44 2 2) (.lf 8 52 6 12))))
  (.nd
  (.nd (.nd (.lf 30 43 8 32) (.lf 19 49 5 20)) (.nd (.lf 29 44 3 6) (.lf 18 48 13 156)))
  (.nd (.nd (.lf 29 44 4 8) (.lf 9 52 1 1)) (.nd (.lf 9 52 2 2) (.lf 8 52 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 48 1 1) (.lf 17 50 1 1)) (.nd (.lf 17 50 2 2) (.lf 23 47 9 54)))
  (.nd (.nd (.lf 26 46 1 1) (.lf 26 46 2 2)) (.nd (.lf 17 50 3 6) (.lf 22 48 4 8))))
  (.nd
  (.nd (.nd (.lf 17 50 4 8) (.lf 14 51 1 1)) (.nd (.lf 14 51 2 2) (.lf 26 46 4 8)))
  (.nd (.nd (.lf 17 50 6 12) (.lf 20 49 1 1)) (.nd (.lf 20 49 2 2) (.lf 26 46 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 52 1 1) (.lf 10 52 2 2)) (.nd (.lf 20 49 3 6) (.lf 22 48 5 20)))
  (.nd (.nd (.lf 20 49 4 8) (.lf 0 53 1 1)) (.nd (.lf 1 53 1 1) (.lf 1 53 2 2))))
  (.nd
  (.nd (.nd (.lf 20 49 6 12) (.lf 2 53 1 1)) (.nd (.lf 2 53 2 2) (.lf 1 53 3 6)))
  (.nd (.nd (.lf 0 53 4 8) (.lf 36 39 1 1)) (.nd (.lf 3 53 1 1) (.lf 3 53 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 53 4 8) (.lf 1 53 6 12)) (.nd (.lf 36 39 3 6) (.lf 3 53 3 6)))
  (.nd (.nd (.lf 18 50 1 1) (.lf 4 53 1 1)) (.nd (.lf 15 51 1 1) (.lf 15 51 2 2))))
  (.nd
  (.nd (.nd (.lf 0 53 5 20) (.lf 18 50 3 6)) (.nd (.lf 4 53 3 6) (.lf 15 51 3 6)))
  (.nd (.nd (.lf 4 53 4 8) (.lf 23 48 1 1)) (.nd (.lf 5 53 1 1) (.lf 5 53 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 30 44 1 1) (.lf 34 41 1 1)) (.nd (.lf 34 41 2 2) (.lf 5 53 3 6)))
  (.nd (.nd (.lf 23 48 4 8) (.lf 30 44 3 6)) (.nd (.lf 21 49 1 1) (.lf 21 49 2 2))))
  (.nd
  (.nd (.nd (.lf 34 41 4 8) (.lf 6 53 1 1)) (.nd (.lf 6 53 2 2) (.lf 21 49 3 6)))
  (.nd (.nd (.lf 12 52 1 1) (.lf 12 52 2 2)) (.nd (.lf 6 53 3 6) (.lf 1 53 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 53 4 8) (.lf 33 42 1 1)) (.nd (.lf 33 42 2 2) (.lf 12 52 4 8)))
  (.nd (.nd (.lf 34 41 5 20) (.lf 16 51 1 1)) (.nd (.lf 7 53 1 1) (.lf 7 53 2 2))))
  (.nd
  (.nd (.nd (.lf 33 42 4 8) (.lf 19 50 1 1)) (.nd (.lf 19 50 2 2) (.lf 7 53 3 6)))
  (.nd (.nd (.lf 16 51 4 8) (.lf 7 53 4 8)) (.nd (.lf 29 45 1 1) (.lf 29 45 2 2))))))))

private def sqtChunk_21 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 50 4 8) (.lf 7 53 6 12)) (.nd (.lf 36 39 9 54) (.lf 29 45 3 6)))
  (.nd (.nd (.lf 33 42 5 20) (.lf 8 53 1 1)) (.nd (.lf 8 53 2 2) (.lf 5 53 7 42))))
  (.nd
  (.nd (.nd (.lf 16 51 5 20) (.lf 7 53 5 20)) (.nd (.lf 8 53 3 6) (.lf 12 52 8 32)))
  (.nd (.nd (.lf 24 48 1 1) (.lf 24 48 2 2)) (.nd (.lf 21 44 23 506) (.lf 21 49 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 53 6 12) (.lf 22 49 1 1)) (.nd (.lf 22 49 2 2) (.lf 24 48 4 8)))
  (.nd (.nd (.lf 38 38 1 1) (.lf 38 38 2 2)) (.nd (.lf 9 53 1 1) (.lf 9 53 2 2))))
  (.nd
  (.nd (.nd (.lf 22 49 4 8) (.lf 38 38 3 6)) (.nd (.lf 33 42 7 42) (.lf 9 53 3 6)))
  (.nd (.nd (.lf 36 40 1 1) (.lf 31 44 1 1)) (.nd (.lf 31 44 2 2) (.lf 24 48 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 52 1 1) (.lf 14 52 2 2)) (.nd (.lf 31 44 3 6) (.lf 36 40 4 8)))
  (.nd (.nd (.lf 31 44 4 8) (.lf 14 52 3 6)) (.nd (.lf 35 41 1 1) (.lf 35 41 2 2))))
  (.nd
  (.nd (.nd (.lf 31 44 6 12) (.lf 10 53 1 1)) (.nd (.lf 10 53 2 2) (.lf 35 41 3 6)))
  (.nd (.nd (.lf 8 53 10 40) (.lf 35 41 4 8)) (.nd (.lf 10 53 3 6) (.lf 36 40 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 54 1 1) (.lf 1 54 1 1)) (.nd (.lf 1 54 2 2) (.lf 14 52 5 20)))
  (.nd (.nd (.lf 2 54 1 1) (.lf 2 54 2 2)) (.nd (.lf 1 54 3 6) (.lf 0 54 4 8))))
  (.nd
  (.nd (.nd (.lf 1 54 4 8) (.lf 3 54 1 1)) (.nd (.lf 3 54 2 2) (.lf 2 54 4 8)))
  (.nd (.nd (.lf 10 53 5 20) (.lf 15 52 1 1)) (.nd (.lf 11 53 1 1) (.lf 11 53 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 54 1 1) (.lf 4 54 2 2)) (.nd (.lf 15 52 3 6) (.lf 11 53 3 6)))
  (.nd (.nd (.lf 15 52 4 8) (.lf 4 54 3 6)) (.nd (.lf 27 47 1 1) (.lf 27 47 2 2))))
  (.nd
  (.nd (.nd (.lf 15 52 6 12) (.lf 5 54 1 1)) (.nd (.lf 5 54 2 2) (.lf 27 47 3 6)))
  (.nd (.nd (.lf 3 54 5 20) (.lf 27 47 4 8)) (.nd (.lf 5 54 3 6) (.lf 35 41 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 54 4 8) (.lf 11 53 5 20)) (.nd (.lf 10 53 7 42) (.lf 4 54 5 20)))
  (.nd (.nd (.lf 6 54 1 1) (.lf 12 53 1 1)) (.nd (.lf 12 53 2 2) (.lf 0 54 10 40))))
  (.nd
  (.nd (.nd (.lf 3 54 8 32) (.lf 29 46 1 1)) (.nd (.lf 29 46 2 2) (.lf 6 54 4 8)))
  (.nd (.nd (.lf 16 52 1 1) (.lf 16 52 2 2)) (.nd (.lf 19 51 1 1) (.lf 19 51 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 29 46 4 8) (.lf 7 54 1 1)) (.nd (.lf 7 54 2 2) (.lf 19 51 3 6)))
  (.nd (.nd (.lf 29 46 6 12) (.lf 37 40 1 1)) (.nd (.lf 37 40 2 2) (.lf 6 54 5 20))))
  (.nd
  (.nd (.nd (.lf 7 54 4 8) (.lf 19 51 6 12)) (.nd (.lf 37 40 3 6) (.lf 29 45 11 110)))
  (.nd (.nd (.lf 37 40 4 8) (.lf 24 49 1 1)) (.nd (.lf 13 53 1 1) (.lf 13 53 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 54 1 1) (.lf 8 54 2 2)) (.nd (.lf 24 49 3 6) (.lf 13 53 3 6)))
  (.nd (.nd (.lf 22 50 1 1) (.lf 22 50 2 2)) (.nd (.lf 31 45 1 1) (.lf 31 45 2 2))))
  (.nd
  (.nd (.nd (.lf 37 40 5 20) (.lf 35 42 1 1)) (.nd (.lf 35 42 2 2) (.lf 31 45 3 6)))
  (.nd (.nd (.lf 12 53 10 40) (.lf 17 52 1 1)) (.nd (.lf 17 52 2 2) (.lf 22 50 6 12))))))))

private def sqtChunk_22 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 35 42 4 8) (.lf 9 54 1 1)) (.nd (.lf 9 54 2 2) (.lf 8 54 5 20)))
  (.nd (.nd (.lf 17 52 4 8) (.lf 20 51 1 1)) (.nd (.lf 20 51 2 2) (.lf 22 50 5 20))))
  (.nd
  (.nd (.nd (.lf 9 54 4 8) (.lf 14 53 1 1)) (.nd (.lf 14 53 2 2) (.lf 16 52 12 48)))
  (.nd (.nd (.lf 20 51 4 8) (.lf 13 53 8 32)) (.nd (.lf 14 53 3 6) (.lf 8 54 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 53 4 8) (.lf 16 52 9 54)) (.nd (.lf 3 50 23 506) (.lf 22 50 8 32)))
  (.nd (.nd (.lf 10 54 1 1) (.lf 10 54 2 2)) (.nd (.lf 24 49 7 42) (.lf 13 53 7 42))))
  (.nd
  (.nd (.nd (.lf 20 51 5 20) (.lf 10 54 3 6)) (.nd (.lf 37 40 9 54) (.lf 10 54 4 8)))
  (.nd (.nd (.lf 14 53 5 20) (.lf 0 55 1 1)) (.nd (.lf 1 55 1 1) (.lf 1 55 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 52 1 1) (.lf 2 55 1 1)) (.nd (.lf 2 55 2 2) (.lf 1 55 3 6)))
  (.nd (.nd (.lf 0 55 4 8) (.lf 27 48 1 1)) (.nd (.lf 3 55 1 1) (.lf 3 55 2 2))))
  (.nd
  (.nd (.nd (.lf 2 55 4 8) (.lf 11 54 1 1)) (.nd (.lf 11 54 2 2) (.lf 3 55 3 6)))
  (.nd (.nd (.lf 27 48 4 8) (.lf 4 55 1 1)) (.nd (.lf 21 51 1 1) (.lf 21 51 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 38 40 1 1) (.lf 38 40 2 2)) (.nd (.lf 4 55 3 6) (.lf 21 51 3 6)))
  (.nd (.nd (.lf 4 55 4 8) (.lf 32 45 1 1)) (.nd (.lf 5 55 1 1) (.lf 5 55 2 2))))
  (.nd
  (.nd (.nd (.lf 27 48 5 20) (.lf 3 55 5 20)) (.nd (.lf 32 45 3 6) (.lf 5 55 3 6)))
  (.nd (.nd (.lf 32 45 4 8) (.lf 5 55 4 8)) (.nd (.lf 14 53 9 54) (.lf 18 52 8 32)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 54 1 1) (.lf 6 55 1 1)) (.nd (.lf 6 55 2 2) (.lf 38 40 5 20)))
  (.nd (.nd (.lf 27 48 8 32) (.lf 16 53 1 1)) (.nd (.lf 16 53 2 2) (.lf 12 54 4 8))))
  (.nd
  (.nd (.nd (.lf 6 55 4 8) (.lf 5 55 5 20)) (.nd (.lf 16 53 3 6) (.lf 12 54 6 12)))
  (.nd (.nd (.lf 16 53 4 8) (.lf 21 51 8 32)) (.nd (.lf 7 55 1 1) (.lf 7 55 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 50 1 1) (.lf 26 49 1 1)) (.nd (.lf 26 49 2 2) (.lf 7 55 3 6)))
  (.nd (.nd (.lf 6 55 5 20) (.lf 24 50 3 6)) (.nd (.lf 26 49 3 6) (.lf 24 50 4 8))))
  (.nd
  (.nd (.nd (.lf 26 49 4 8) (.lf 13 54 1 1)) (.nd (.lf 13 54 2 2) (.lf 24 50 6 12)))
  (.nd (.nd (.lf 28 48 1 1) (.lf 8 55 1 1)) (.nd (.lf 8 55 2 2) (.lf 5 55 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 34 44 1 1) (.lf 34 44 2 2)) (.nd (.lf 8 55 3 6) (.lf 28 48 4 8)))
  (.nd (.nd (.lf 8 55 4 8) (.lf 34 44 3 6)) (.nd (.lf 17 53 1 1) (.lf 17 53 2 2))))
  (.nd
  (.nd (.nd (.lf 8 55 6 12) (.lf 12 54 7 42)) (.nd (.lf 6 55 7 42) (.lf 17 53 3 6)))
  (.nd (.nd (.lf 20 52 1 1) (.lf 20 52 2 2)) (.nd (.lf 9 55 1 1) (.lf 9 55 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 55 5 20) (.lf 30 47 1 1)) (.nd (.lf 30 47 2 2) (.lf 9 55 3 6)))
  (.nd (.nd (.lf 14 54 1 1) (.lf 14 54 2 2)) (.nd (.lf 33 45 1 1) (.lf 33 45 2 2))))
  (.nd
  (.nd (.nd (.lf 30 47 4 8) (.lf 14 54 3 6)) (.nd (.lf 26 49 7 42) (.lf 33 45 3 6)))
  (.nd (.nd (.lf 30 47 6 12) (.lf 39 40 1 1)) (.nd (.lf 39 40 2 2) (.lf 20 52 5 20))))))))

private def sqtChunk_23 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 54 10 40) (.lf 10 55 1 1)) (.nd (.lf 10 55 2 2) (.lf 7 55 9 54)))
  (.nd (.nd (.lf 39 40 4 8) (.lf 28 48 7 42)) (.nd (.lf 23 51 1 1) (.lf 23 51 2 2))))
  (.nd
  (.nd (.nd (.lf 10 55 4 8) (.lf 18 53 1 1)) (.nd (.lf 18 53 2 2) (.lf 23 51 3 6)))
  (.nd (.nd (.lf 0 56 1 1) (.lf 1 56 1 1)) (.nd (.lf 1 56 2 2) (.lf 17 53 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 56 1 1) (.lf 15 54 1 1)) (.nd (.lf 15 54 2 2) (.lf 0 56 4 8)))
  (.nd (.nd (.lf 1 56 4 8) (.lf 3 56 1 1)) (.nd (.lf 11 55 1 1) (.lf 11 55 2 2))))
  (.nd
  (.nd (.nd (.lf 15 54 4 8) (.lf 23 51 5 20)) (.nd (.lf 3 56 3 6) (.lf 11 55 3 6)))
  (.nd (.nd (.lf 4 56 1 1) (.lf 4 56 2 2)) (.nd (.lf 2 53 19 342) (.lf 0 56 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 1 56 5 20) (.lf 4 56 3 6)) (.nd (.lf 32 45 11 110) (.lf 4 56 4 8)))
  (.nd (.nd (.lf 15 54 5 20) (.lf 5 56 1 1)) (.nd (.lf 5 56 2 2) (.lf 4 56 6 12))))
  (.nd
  (.nd (.nd (.lf 3 56 5 20) (.lf 11 55 5 20)) (.nd (.lf 5 56 3 6) (.lf 0 56 8 32)))
  (.nd (.nd (.lf 5 56 4 8) (.lf 12 55 1 1)) (.nd (.lf 19 53 1 1) (.lf 19 53 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 56 1 1) (.lf 6 56 2 2)) (.nd (.lf 12 55 3 6) (.lf 19 53 3 6)))
  (.nd (.nd (.lf 26 50 1 1) (.lf 24 51 1 1)) (.nd (.lf 24 51 2 2) (.lf 6 56 4 8))))
  (.nd
  (.nd (.nd (.lf 5 56 5 20) (.lf 34 45 1 1)) (.nd (.lf 34 45 2 2) (.lf 26 50 4 8)))
  (.nd (.nd (.lf 24 51 4 8) (.lf 7 56 1 1)) (.nd (.lf 7 56 2 2) (.lf 26 50 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 52 1 1) (.lf 22 52 2 2)) (.nd (.lf 7 56 3 6) (.lf 6 56 5 20)))
  (.nd (.nd (.lf 7 56 4 8) (.lf 22 52 3 6)) (.nd (.lf 13 55 1 1) (.lf 13 55 2 2))))
  (.nd
  (.nd (.nd (.lf 24 51 5 20) (.lf 28 48 11 110)) (.nd (.lf 3 56 9 54) (.lf 13 55 3 6)))
  (.nd (.nd (.lf 8 56 1 1) (.lf 8 56 2 2)) (.nd (.lf 39 41 1 1) (.lf 39 41 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 30 48 1 1) (.lf 17 54 1 1)) (.nd (.lf 17 54 2 2) (.lf 39 41 3 6)))
  (.nd (.nd (.lf 38 42 1 1) (.lf 20 53 1 1)) (.nd (.lf 20 53 2 2) (.lf 30 48 4 8))))
  (.nd
  (.nd (.nd (.lf 17 54 4 8) (.lf 38 42 3 6)) (.nd (.lf 20 53 3 6) (.lf 38 42 4 8)))
  (.nd (.nd (.lf 20 53 4 8) (.lf 9 56 1 1)) (.nd (.lf 37 43 1 1) (.lf 37 43 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 53 6 12) (.lf 14 55 1 1)) (.nd (.lf 14 55 2 2) (.lf 37 43 3 6)))
  (.nd (.nd (.lf 9 56 4 8) (.lf 37 43 4 8)) (.nd (.lf 25 51 1 1) (.lf 25 51 2 2))))
  (.nd
  (.nd (.nd (.lf 14 55 4 8) (.lf 27 50 1 1)) (.nd (.lf 27 50 2 2) (.lf 25 51 3 6)))
  (.nd (.nd (.lf 36 44 1 1) (.lf 23 52 1 1)) (.nd (.lf 23 52 2 2) (.lf 13 55 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 56 1 1) (.lf 10 56 2 2)) (.nd (.lf 23 52 3 6) (.lf 36 44 4 8)))
  (.nd (.nd (.lf 18 54 1 1) (.lf 18 54 2 2)) (.nd (.lf 29 49 1 1) (.lf 29 49 2 2))))
  (.nd
  (.nd (.nd (.lf 23 52 6 12) (.lf 18 54 3 6)) (.nd (.lf 17 54 7 42) (.lf 29 49 3 6)))
  (.nd (.nd (.lf 27 50 5 20) (.lf 0 57 1 1)) (.nd (.lf 1 57 1 1) (.lf 1 57 2 2))))))))

private def sqtChunk_24 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 52 5 20) (.lf 2 57 1 1)) (.nd (.lf 2 57 2 2) (.lf 1 57 3 6)))
  (.nd (.nd (.lf 0 57 4 8) (.lf 11 56 1 1)) (.nd (.lf 3 57 1 1) (.lf 3 57 2 2))))
  (.nd
  (.nd (.nd (.lf 2 57 4 8) (.lf 29 49 5 20)) (.nd (.lf 11 56 3 6) (.lf 3 57 3 6)))
  (.nd (.nd (.lf 11 56 4 8) (.lf 4 57 1 1)) (.nd (.lf 4 57 2 2) (.lf 25 51 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 57 5 20) (.lf 1 57 5 20)) (.nd (.lf 4 57 3 6) (.lf 18 54 8 32)))
  (.nd (.nd (.lf 34 46 1 1) (.lf 34 46 2 2)) (.nd (.lf 5 57 1 1) (.lf 5 57 2 2))))
  (.nd
  (.nd (.nd (.lf 11 56 5 20) (.lf 19 54 1 1)) (.nd (.lf 19 54 2 2) (.lf 5 57 3 6)))
  (.nd (.nd (.lf 12 56 1 1) (.lf 16 55 1 1)) (.nd (.lf 16 55 2 2) (.lf 34 46 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 50 1 1) (.lf 6 57 1 1)) (.nd (.lf 6 57 2 2) (.lf 12 56 4 8)))
  (.nd (.nd (.lf 16 55 4 8) (.lf 28 50 3 6)) (.nd (.lf 6 57 3 6) (.lf 28 50 4 8))))
  (.nd
  (.nd (.nd (.lf 6 57 4 8) (.lf 22 53 1 1)) (.nd (.lf 22 53 2 2) (.lf 28 50 6 12)))
  (.nd (.nd (.lf 19 54 5 20) (.lf 3 57 10 40)) (.nd (.lf 7 57 1 1) (.lf 7 57 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 53 4 8) (.lf 30 49 1 1)) (.nd (.lf 30 49 2 2) (.lf 7 57 3 6)))
  (.nd (.nd (.lf 6 57 5 20) (.lf 13 56 1 1)) (.nd (.lf 13 56 2 2) (.lf 4 56 13 156))))
  (.nd
  (.nd (.nd (.lf 30 49 4 8) (.lf 7 57 6 12)) (.nd (.lf 13 56 3 6) (.lf 12 56 8 32)))
  (.nd (.nd (.lf 13 56 4 8) (.lf 8 57 1 1)) (.nd (.lf 17 55 1 1) (.lf 17 55 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 54 1 1) (.lf 20 54 2 2)) (.nd (.lf 8 57 3 6) (.lf 17 55 3 6)))
  (.nd (.nd (.lf 8 57 4 8) (.lf 36 45 1 1)) (.nd (.lf 36 45 2 2) (.lf 20 54 4 8))))
  (.nd
  (.nd (.nd (.lf 13 56 5 20) (.lf 17 55 6 12)) (.nd (.lf 36 45 3 6) (.lf 20 54 6 12)))
  (.nd (.nd (.lf 32 48 1 1) (.lf 25 52 1 1)) (.nd (.lf 9 57 1 1) (.lf 9 57 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 56 1 1) (.lf 14 56 2 2)) (.nd (.lf 25 52 3 6) (.lf 9 57 3 6)))
  (.nd (.nd (.lf 25 52 4 8) (.lf 14 56 3 6)) (.nd (.lf 23 53 1 1) (.lf 23 53 2 2))))
  (.nd
  (.nd (.nd (.lf 36 45 5 20) (.lf 29 50 1 1)) (.nd (.lf 29 50 2 2) (.lf 23 53 3 6)))
  (.nd (.nd (.lf 8 57 8 32) (.lf 23 53 4 8)) (.nd (.lf 29 50 3 6) (.lf 32 48 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 29 50 4 8) (.lf 10 57 1 1)) (.nd (.lf 10 57 2 2) (.lf 14 56 5 20)))
  (.nd (.nd (.lf 29 50 6 12) (.lf 17 55 10 40)) (.nd (.lf 10 57 3 6) (.lf 17 55 7 42))))
  (.nd
  (.nd (.nd (.lf 10 57 4 8) (.lf 21 54 1 1)) (.nd (.lf 21 54 2 2) (.lf 32 48 8 32)))
  (.nd (.nd (.lf 29 50 5 20) (.lf 15 56 1 1)) (.nd (.lf 31 49 1 1) (.lf 31 49 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 58 1 1) (.lf 1 58 1 1)) (.nd (.lf 1 58 2 2) (.lf 31 49 3 6)))
  (.nd (.nd (.lf 2 58 1 1) (.lf 2 58 2 2)) (.nd (.lf 11 57 1 1) (.lf 11 57 2 2))))
  (.nd
  (.nd (.nd (.lf 1 58 4 8) (.lf 3 58 1 1)) (.nd (.lf 3 58 2 2) (.lf 11 57 3 6)))
  (.nd (.nd (.lf 21 54 5 20) (.lf 11 57 4 8)) (.nd (.lf 3 58 3 6) (.lf 2 58 6 12))))))))

private def sqtChunk_25 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 58 1 1) (.lf 4 58 2 2)) (.nd (.lf 29 50 7 42) (.lf 0 58 5 20)))
  (.nd (.nd (.lf 1 58 5 20) (.lf 24 53 1 1)) (.nd (.lf 19 55 1 1) (.lf 19 55 2 2))))
  (.nd
  (.nd (.nd (.lf 21 54 8 32) (.lf 5 58 1 1)) (.nd (.lf 5 58 2 2) (.lf 19 55 3 6)))
  (.nd (.nd (.lf 16 56 1 1) (.lf 12 57 1 1)) (.nd (.lf 37 45 1 1) (.lf 37 45 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 58 4 8) (.lf 16 56 3 6)) (.nd (.lf 12 57 3 6) (.lf 37 45 3 6)))
  (.nd (.nd (.lf 6 58 1 1) (.lf 6 58 2 2)) (.nd (.lf 15 56 7 42) (.lf 16 56 6 12))))
  (.nd
  (.nd (.nd (.lf 24 53 5 20) (.lf 6 58 3 6)) (.nd (.lf 1 58 7 42) (.lf 6 58 4 8)))
  (.nd (.nd (.lf 5 58 5 20) (.lf 2 58 7 42)) (.nd (.lf 21 54 9 54) (.lf 16 56 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 36 46 1 1) (.lf 7 58 1 1)) (.nd (.lf 7 58 2 2) (.lf 31 49 9 54)))
  (.nd (.nd (.lf 24 53 8 32) (.lf 36 46 3 6)) (.nd (.lf 13 57 1 1) (.lf 13 57 2 2))))
  (.nd
  (.nd (.nd (.lf 7 58 4 8) (.lf 4 58 7 42)) (.nd (.lf 8 57 11 110) (.lf 13 57 3 6)))
  (.nd (.nd (.lf 7 58 6 12) (.lf 17 56 1 1)) (.nd (.lf 17 56 2 2) (.lf 19 55 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 58 1 1) (.lf 8 58 2 2)) (.nd (.lf 17 56 3 6) (.lf 36 46 5 20)))
  (.nd (.nd (.lf 17 56 4 8) (.lf 27 52 1 1)) (.nd (.lf 25 53 1 1) (.lf 25 53 2 2))))
  (.nd
  (.nd (.nd (.lf 17 56 6 12) (.lf 13 57 5 20)) (.nd (.lf 27 52 3 6) (.lf 25 53 3 6)))
  (.nd (.nd (.lf 27 52 4 8) (.lf 25 53 4 8)) (.nd (.lf 29 51 1 1) (.lf 29 51 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 56 5 20) (.lf 9 58 1 1)) (.nd (.lf 9 58 2 2) (.lf 29 51 3 6)))
  (.nd (.nd (.lf 22 53 13 156) (.lf 40 43 1 1)) (.nd (.lf 40 43 2 2) (.lf 36 46 10 40))))
  (.nd
  (.nd (.nd (.lf 9 58 4 8) (.lf 25 53 5 20)) (.nd (.lf 40 43 3 6) (.lf 32 48 16 128)))
  (.nd (.nd (.lf 40 43 4 8) (.lf 39 44 1 1)) (.nd (.lf 39 44 2 2) (.lf 13 57 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 56 1 1) (.lf 31 50 1 1)) (.nd (.lf 31 50 2 2) (.lf 4 58 14 84)))
  (.nd (.nd (.lf 10 58 1 1) (.lf 10 58 2 2)) (.nd (.lf 21 55 1 1) (.lf 21 55 2 2))))
  (.nd
  (.nd (.nd (.lf 31 50 4 8) (.lf 38 45 1 1)) (.nd (.lf 38 45 2 2) (.lf 21 55 3 6)))
  (.nd (.nd (.lf 31 50 6 12) (.lf 21 55 4 8)) (.nd (.lf 15 57 1 1) (.lf 15 57 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 38 45 4 8) (.lf 21 55 6 12)) (.nd (.lf 17 56 9 54) (.lf 15 57 3 6)))
  (.nd (.nd (.lf 31 50 5 20) (.lf 0 59 1 1)) (.nd (.lf 1 59 1 1) (.lf 1 59 2 2))))
  (.nd
  (.nd (.nd (.lf 9 58 10 40) (.lf 2 59 1 1)) (.nd (.lf 2 59 2 2) (.lf 1 59 3 6)))
  (.nd (.nd (.lf 28 52 1 1) (.lf 28 52 2 2)) (.nd (.lf 3 59 1 1) (.lf 3 59 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 54 1 1) (.lf 24 54 2 2)) (.nd (.lf 24 53 11 110) (.lf 3 59 3 6)))
  (.nd (.nd (.lf 2 59 6 12) (.lf 4 59 1 1)) (.nd (.lf 4 59 2 2) (.lf 24 54 4 8))))
  (.nd
  (.nd (.nd (.lf 0 59 5 20) (.lf 30 51 1 1)) (.nd (.lf 30 51 2 2) (.lf 24 54 6 12)))
  (.nd (.nd (.lf 4 59 4 8) (.lf 16 57 1 1)) (.nd (.lf 5 59 1 1) (.lf 5 59 2 2))))))))

private def sqtChunk_26 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 58 1 1) (.lf 22 55 1 1)) (.nd (.lf 22 55 2 2) (.lf 5 59 3 6)))
  (.nd (.nd (.lf 16 57 4 8) (.lf 12 58 3 6)) (.nd (.lf 22 55 3 6) (.lf 12 58 4 8))))
  (.nd
  (.nd (.nd (.lf 22 55 4 8) (.lf 6 59 1 1)) (.nd (.lf 6 59 2 2) (.lf 12 58 6 12)))
  (.nd (.nd (.lf 30 51 5 20) (.lf 3 59 8 32)) (.nd (.lf 6 59 3 6) (.lf 1 59 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 50 1 1) (.lf 32 50 2 2)) (.nd (.lf 2 59 7 42) (.lf 12 58 5 20)))
  (.nd (.nd (.lf 42 42 1 1) (.lf 35 48 1 1)) (.nd (.lf 7 59 1 1) (.lf 7 59 2 2))))
  (.nd
  (.nd (.nd (.lf 30 51 8 32) (.lf 13 58 1 1)) (.nd (.lf 13 58 2 2) (.lf 7 59 3 6)))
  (.nd (.nd (.lf 20 56 1 1) (.lf 20 56 2 2)) (.nd (.lf 17 57 1 1) (.lf 17 57 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 58 4 8) (.lf 25 54 1 1)) (.nd (.lf 25 54 2 2) (.lf 17 57 3 6)))
  (.nd (.nd (.lf 13 58 6 12) (.lf 8 59 1 1)) (.nd (.lf 39 45 1 1) (.lf 39 45 2 2))))
  (.nd
  (.nd (.nd (.lf 25 54 4 8) (.lf 7 59 5 20)) (.nd (.lf 8 59 3 6) (.lf 39 45 3 6)))
  (.nd (.nd (.lf 8 59 4 8) (.lf 39 45 4 8)) (.nd (.lf 23 55 1 1) (.lf 23 55 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 59 6 12) (.lf 34 49 1 1)) (.nd (.lf 34 49 2 2) (.lf 23 55 3 6)))
  (.nd (.nd (.lf 14 58 1 1) (.lf 14 58 2 2)) (.nd (.lf 9 59 1 1) (.lf 9 59 2 2))))
  (.nd
  (.nd (.nd (.lf 34 49 4 8) (.lf 14 58 3 6)) (.nd (.lf 39 44 11 110) (.lf 9 59 3 6)))
  (.nd (.nd (.lf 34 49 6 12) (.lf 9 59 4 8)) (.nd (.lf 35 48 7 42) (.lf 14 58 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 54 8 32) (.lf 18 57 1 1)) (.nd (.lf 18 57 2 2) (.lf 20 56 10 40)))
  (.nd (.nd (.lf 34 49 5 20) (.lf 21 56 1 1)) (.nd (.lf 37 47 1 1) (.lf 37 47 2 2))))
  (.nd
  (.nd (.nd (.lf 18 57 4 8) (.lf 10 59 1 1)) (.nd (.lf 10 59 2 2) (.lf 37 47 3 6)))
  (.nd (.nd (.lf 21 56 4 8) (.lf 37 47 4 8)) (.nd (.lf 10 59 3 6) (.lf 39 45 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 59 4 8) (.lf 15 58 1 1)) (.nd (.lf 15 58 2 2) (.lf 14 58 8 32)))
  (.nd (.nd (.lf 26 54 1 1) (.lf 28 53 1 1)) (.nd (.lf 28 53 2 2) (.lf 23 55 7 42))))
  (.nd
  (.nd (.nd (.lf 15 58 4 8) (.lf 26 54 3 6)) (.nd (.lf 28 53 3 6) (.lf 26 54 4 8)))
  (.nd (.nd (.lf 0 60 1 1) (.lf 1 60 1 1)) (.nd (.lf 11 59 1 1) (.lf 11 59 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 60 1 1) (.lf 2 60 2 2)) (.nd (.lf 1 60 3 6) (.lf 11 59 3 6)))
  (.nd (.nd (.lf 1 60 4 8) (.lf 3 60 1 1)) (.nd (.lf 19 57 1 1) (.lf 19 57 2 2))))
  (.nd
  (.nd (.nd (.lf 28 53 5 20) (.lf 42 43 1 1)) (.nd (.lf 42 43 2 2) (.lf 19 57 3 6)))
  (.nd (.nd (.lf 4 60 1 1) (.lf 41 44 1 1)) (.nd (.lf 41 44 2 2) (.lf 0 60 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 58 1 1) (.lf 16 58 2 2)) (.nd (.lf 41 44 3 6) (.lf 4 60 4 8)))
  (.nd (.nd (.lf 41 44 4 8) (.lf 5 60 1 1)) (.nd (.lf 35 49 1 1) (.lf 35 49 2 2))))
  (.nd
  (.nd (.nd (.lf 3 60 5 20) (.lf 19 57 5 20)) (.nd (.lf 5 60 3 6) (.lf 35 49 3 6)))
  (.nd (.nd (.lf 5 60 4 8) (.lf 35 49 4 8)) (.nd (.lf 28 53 7 42) (.lf 4 60 5 20))))))))

private def sqtChunk_27 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 60 1 1) (.lf 39 46 1 1)) (.nd (.lf 39 46 2 2) (.lf 16 58 5 20)))
  (.nd (.nd (.lf 3 60 8 32) (.lf 6 60 3 6)) (.nd (.lf 39 46 3 6) (.lf 6 60 4 8))))
  (.nd
  (.nd (.nd (.lf 39 46 4 8) (.lf 27 54 1 1)) (.nd (.lf 27 54 2 2) (.lf 6 60 6 12)))
  (.nd (.nd (.lf 39 46 6 12) (.lf 7 60 1 1)) (.nd (.lf 13 59 1 1) (.lf 13 59 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 27 54 4 8) (.lf 17 58 1 1)) (.nd (.lf 17 58 2 2) (.lf 13 59 3 6)))
  (.nd (.nd (.lf 34 50 1 1) (.lf 34 50 2 2)) (.nd (.lf 17 58 3 6) (.lf 16 58 10 40))))
  (.nd
  (.nd (.nd (.lf 17 58 4 8) (.lf 34 50 3 6)) (.nd (.lf 3 60 9 54) (.lf 34 50 4 8)))
  (.nd (.nd (.lf 8 60 1 1) (.lf 23 56 1 1)) (.nd (.lf 23 56 2 2) (.lf 34 50 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 7 60 5 20) (.lf 8 60 3 6)) (.nd (.lf 23 56 3 6) (.lf 8 60 4 8)))
  (.nd (.nd (.lf 23 56 4 8) (.lf 37 48 1 1)) (.nd (.lf 37 48 2 2) (.lf 34 50 5 20))))
  (.nd
  (.nd (.nd (.lf 23 56 6 12) (.lf 14 59 1 1)) (.nd (.lf 14 59 2 2) (.lf 35 49 9 54)))
  (.nd (.nd (.lf 37 48 4 8) (.lf 9 60 1 1)) (.nd (.lf 9 60 2 2) (.lf 8 60 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 59 4 8) (.lf 7 59 13 156)) (.nd (.lf 9 60 3 6) (.lf 34 50 8 32)))
  (.nd (.nd (.lf 18 58 1 1) (.lf 18 58 2 2)) (.nd (.lf 21 57 1 1) (.lf 21 57 2 2))))
  (.nd
  (.nd (.nd (.lf 37 48 5 20) (.lf 18 58 3 6)) (.nd (.lf 17 58 7 42) (.lf 21 57 3 6)))
  (.nd (.nd (.lf 14 59 5 20) (.lf 36 49 1 1)) (.nd (.lf 43 43 1 1) (.lf 43 43 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 60 1 1) (.lf 26 55 1 1)) (.nd (.lf 26 55 2 2) (.lf 43 43 3 6)))
  (.nd (.nd (.lf 36 49 4 8) (.lf 10 60 3 6)) (.nd (.lf 15 59 1 1) (.lf 15 59 2 2))))
  (.nd
  (.nd (.nd (.lf 26 55 4 8) (.lf 30 53 1 1)) (.nd (.lf 30 53 2 2) (.lf 15 59 3 6)))
  (.nd (.nd (.lf 24 56 1 1) (.lf 24 56 2 2)) (.nd (.lf 30 53 3 6) (.lf 14 58 13 156)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 40 46 1 1) (.lf 40 46 2 2)) (.nd (.lf 14 59 7 42) (.lf 24 56 4 8)))
  (.nd (.nd (.lf 26 55 5 20) (.lf 0 61 1 1)) (.nd (.lf 1 61 1 1) (.lf 1 61 2 2))))
  (.nd
  (.nd (.nd (.lf 14 59 12 48) (.lf 2 61 1 1)) (.nd (.lf 2 61 2 2) (.lf 1 61 3 6)))
  (.nd (.nd (.lf 32 52 1 1) (.lf 32 52 2 2)) (.nd (.lf 3 61 1 1) (.lf 3 61 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 61 4 8) (.lf 22 57 1 1)) (.nd (.lf 22 57 2 2) (.lf 3 61 3 6)))
  (.nd (.nd (.lf 2 61 6 12) (.lf 4 61 1 1)) (.nd (.lf 4 61 2 2) (.lf 32 52 6 12))))
  (.nd
  (.nd (.nd (.lf 22 57 4 8) (.lf 1 61 5 20)) (.nd (.lf 4 61 3 6) (.lf 24 56 8 32)))
  (.nd (.nd (.lf 12 60 1 1) (.lf 12 60 2 2)) (.nd (.lf 5 61 1 1) (.lf 5 61 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 38 48 1 1) (.lf 38 48 2 2)) (.nd (.lf 30 53 7 42) (.lf 5 61 3 6)))
  (.nd (.nd (.lf 22 57 5 20) (.lf 38 48 3 6)) (.nd (.lf 27 55 1 1) (.lf 27 55 2 2))))
  (.nd
  (.nd (.nd (.lf 4 61 5 20) (.lf 6 61 1 1)) (.nd (.lf 6 61 2 2) (.lf 27 55 3 6)))
  (.nd (.nd (.lf 0 61 10 40) (.lf 25 56 1 1)) (.nd (.lf 25 56 2 2) (.lf 12 60 5 20))))))))

private def sqtChunk_28 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 58 1 1) (.lf 20 58 2 2)) (.nd (.lf 25 56 3 6) (.lf 38 48 5 20)))
  (.nd (.nd (.lf 25 56 4 8) (.lf 13 60 1 1)) (.nd (.lf 7 61 1 1) (.lf 7 61 2 2))))
  (.nd
  (.nd (.nd (.lf 25 56 6 12) (.lf 27 55 5 20)) (.nd (.lf 13 60 3 6) (.lf 7 61 3 6)))
  (.nd (.nd (.lf 13 60 4 8) (.lf 7 61 4 8)) (.nd (.lf 23 57 1 1) (.lf 23 57 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 56 5 20) (.lf 7 61 6 12)) (.nd (.lf 37 48 11 110) (.lf 23 57 3 6)))
  (.nd (.nd (.lf 4 61 12 48) (.lf 8 61 1 1)) (.nd (.lf 8 61 2 2) (.lf 5 61 7 42))))
  (.nd
  (.nd (.nd (.lf 13 60 5 20) (.lf 42 45 1 1)) (.nd (.lf 42 45 2 2) (.lf 12 60 12 48)))
  (.nd (.nd (.lf 8 61 4 8) (.lf 33 52 1 1)) (.nd (.lf 33 52 2 2) (.lf 27 55 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 60 1 1) (.lf 41 46 1 1)) (.nd (.lf 41 46 2 2) (.lf 5 61 9 54)))
  (.nd (.nd (.lf 33 52 4 8) (.lf 14 60 3 6)) (.nd (.lf 9 61 1 1) (.lf 9 61 2 2))))
  (.nd
  (.nd (.nd (.lf 41 46 4 8) (.lf 18 59 1 1)) (.nd (.lf 18 59 2 2) (.lf 9 61 3 6)))
  (.nd (.nd (.lf 42 45 5 20) (.lf 28 55 1 1)) (.nd (.lf 28 55 2 2) (.lf 7 61 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 56 1 1) (.lf 26 56 2 2)) (.nd (.lf 28 55 3 6) (.lf 14 60 5 20)))
  (.nd (.nd (.lf 30 54 1 1) (.lf 30 54 2 2)) (.nd (.lf 30 53 11 110) (.lf 26 56 4 8))))
  (.nd
  (.nd (.nd (.lf 28 55 6 12) (.lf 10 61 1 1)) (.nd (.lf 10 61 2 2) (.lf 30 54 4 8)))
  (.nd (.nd (.lf 18 59 5 20) (.lf 15 60 1 1)) (.nd (.lf 35 51 1 1) (.lf 35 51 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 61 4 8) (.lf 5 61 14 84)) (.nd (.lf 15 60 3 6) (.lf 35 51 3 6)))
  (.nd (.nd (.lf 15 60 4 8) (.lf 32 53 1 1)) (.nd (.lf 32 53 2 2) (.lf 30 54 5 20))))
  (.nd
  (.nd (.nd (.lf 15 60 6 12) (.lf 35 51 6 12)) (.nd (.lf 32 53 3 6) (.lf 3 61 11 110)))
  (.nd (.nd (.lf 32 53 4 8) (.lf 9 61 10 40)) (.nd (.lf 11 61 1 1) (.lf 11 61 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 62 1 1) (.lf 1 62 1 1)) (.nd (.lf 1 62 2 2) (.lf 11 61 3 6)))
  (.nd (.nd (.lf 2 62 1 1) (.lf 2 62 2 2)) (.nd (.lf 1 62 3 6) (.lf 0 62 4 8))))
  (.nd
  (.nd (.nd (.lf 1 62 4 8) (.lf 3 62 1 1)) (.nd (.lf 3 62 2 2) (.lf 2 62 4 8)))
  (.nd (.nd (.lf 16 60 1 1) (.lf 16 60 2 2)) (.nd (.lf 3 62 3 6) (.lf 2 62 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 62 1 1) (.lf 4 62 2 2)) (.nd (.lf 10 61 7 42) (.lf 16 60 4 8)))
  (.nd (.nd (.lf 1 62 5 20) (.lf 12 61 1 1)) (.nd (.lf 29 55 1 1) (.lf 29 55 2 2))))
  (.nd
  (.nd (.nd (.lf 10 61 12 48) (.lf 5 62 1 1)) (.nd (.lf 5 62 2 2) (.lf 29 55 3 6)))
  (.nd (.nd (.lf 44 44 1 1) (.lf 44 44 2 2)) (.nd (.lf 25 57 1 1) (.lf 25 57 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 62 4 8) (.lf 31 54 1 1)) (.nd (.lf 31 54 2 2) (.lf 25 57 3 6)))
  (.nd (.nd (.lf 6 62 1 1) (.lf 20 59 1 1)) (.nd (.lf 20 59 2 2) (.lf 44 44 6 12))))
  (.nd
  (.nd (.nd (.lf 31 54 4 8) (.lf 6 62 3 6)) (.nd (.lf 20 59 3 6) (.lf 6 62 4 8)))
  (.nd (.nd (.lf 20 59 4 8) (.lf 17 60 1 1)) (.nd (.lf 13 61 1 1) (.lf 13 61 2 2))))))))

private def sqtChunk_29 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 59 6 12) (.lf 7 62 1 1)) (.nd (.lf 7 62 2 2) (.lf 13 61 3 6)))
  (.nd (.nd (.lf 17 60 4 8) (.lf 36 51 1 1)) (.nd (.lf 33 53 1 1) (.lf 33 53 2 2))))
  (.nd
  (.nd (.nd (.lf 7 62 4 8) (.lf 13 61 6 12)) (.nd (.lf 36 51 3 6) (.lf 33 53 3 6)))
  (.nd (.nd (.lf 40 48 1 1) (.lf 40 48 2 2)) (.nd (.lf 12 61 7 42) (.lf 29 55 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 62 1 1) (.lf 8 62 2 2)) (.nd (.lf 5 62 7 42) (.lf 40 48 4 8)))
  (.nd (.nd (.lf 7 62 5 20) (.lf 8 62 3 6)) (.nd (.lf 18 59 11 110) (.lf 8 62 4 8))))
  (.nd
  (.nd (.nd (.lf 36 51 5 20) (.lf 14 61 1 1)) (.nd (.lf 14 61 2 2) (.lf 8 62 6 12)))
  (.nd (.nd (.lf 28 56 1 1) (.lf 28 56 2 2)) (.nd (.lf 21 59 1 1) (.lf 21 59 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 60 1 1) (.lf 9 62 1 1)) (.nd (.lf 9 62 2 2) (.lf 21 59 3 6)))
  (.nd (.nd (.lf 14 61 6 12) (.lf 35 52 1 1)) (.nd (.lf 35 52 2 2) (.lf 18 60 4 8))))
  (.nd
  (.nd (.nd (.lf 9 62 4 8) (.lf 21 59 6 12)) (.nd (.lf 35 52 3 6) (.lf 18 60 6 12)))
  (.nd (.nd (.lf 35 52 4 8) (.lf 33 53 10 40)) (.nd (.lf 36 51 7 42) (.lf 28 56 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 58 1 1) (.lf 24 58 2 2)) (.nd (.lf 17 60 9 54) (.lf 18 60 5 20)))
  (.nd (.nd (.lf 10 62 1 1) (.lf 10 62 2 2)) (.nd (.lf 15 61 1 1) (.lf 15 61 2 2))))
  (.nd
  (.nd (.nd (.lf 35 52 5 20) (.lf 10 62 3 6)) (.nd (.lf 36 51 9 54) (.lf 15 61 3 6)))
  (.nd (.nd (.lf 41 46 13 156) (.lf 15 61 4 8)) (.nd (.lf 1 62 11 110) (.lf 10 62 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 62 8 32) (.lf 15 61 6 12)) (.nd (.lf 14 61 7 42) (.lf 24 58 5 20)))
  (.nd (.nd (.lf 35 52 8 32) (.lf 19 60 1 1)) (.nd (.lf 19 60 2 2) (.lf 10 62 5 20))))
  (.nd
  (.nd (.nd (.lf 9 62 10 40) (.lf 11 62 1 1)) (.nd (.lf 11 62 2 2) (.lf 28 56 12 48)))
  (.nd (.nd (.lf 19 60 4 8) (.lf 0 63 1 1)) (.nd (.lf 1 63 1 1) (.lf 1 63 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 62 4 8) (.lf 2 63 1 1)) (.nd (.lf 2 63 2 2) (.lf 1 63 3 6)))
  (.nd (.nd (.lf 0 63 4 8) (.lf 16 61 1 1)) (.nd (.lf 3 63 1 1) (.lf 3 63 2 2))))
  (.nd
  (.nd (.nd (.lf 2 63 4 8) (.lf 1 63 6 12)) (.nd (.lf 16 61 3 6) (.lf 3 63 3 6)))
  (.nd (.nd (.lf 16 61 4 8) (.lf 4 63 1 1)) (.nd (.lf 31 55 1 1) (.lf 31 55 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 62 1 1) (.lf 25 58 1 1)) (.nd (.lf 25 58 2 2) (.lf 31 55 3 6)))
  (.nd (.nd (.lf 4 63 4 8) (.lf 12 62 3 6)) (.nd (.lf 5 63 1 1) (.lf 5 63 2 2))))
  (.nd
  (.nd (.nd (.lf 25 58 4 8) (.lf 3 63 5 20)) (.nd (.lf 17 60 11 110) (.lf 5 63 3 6)))
  (.nd (.nd (.lf 20 60 1 1) (.lf 40 49 1 1)) (.nd (.lf 40 49 2 2) (.lf 2 62 13 156)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 4 63 5 20) (.lf 6 63 1 1)) (.nd (.lf 6 63 2 2) (.lf 20 60 4 8)))
  (.nd (.nd (.lf 40 49 4 8) (.lf 3 63 8 32)) (.nd (.lf 17 61 1 1) (.lf 17 61 2 2))))
  (.nd
  (.nd (.nd (.lf 6 63 4 8) (.lf 13 62 1 1)) (.nd (.lf 13 62 2 2) (.lf 17 61 3 6)))
  (.nd (.nd (.lf 6 63 6 12) (.lf 17 61 4 8)) (.nd (.lf 7 63 1 1) (.lf 7 63 2 2))))))))

private def sqtChunk_30 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 62 4 8) (.lf 39 50 1 1)) (.nd (.lf 39 50 2 2) (.lf 7 63 3 6)))
  (.nd (.nd (.lf 6 63 5 20) (.lf 7 63 4 8)) (.nd (.lf 39 50 3 6) (.lf 31 55 7 42))))
  (.nd
  (.nd (.nd (.lf 39 50 4 8) (.lf 17 61 5 20)) (.nd (.lf 25 58 7 42) (.lf 20 60 8 32)))
  (.nd (.nd (.lf 13 62 5 20) (.lf 8 63 1 1)) (.nd (.lf 35 53 1 1) (.lf 35 53 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 30 56 1 1) (.lf 30 56 2 2)) (.nd (.lf 8 63 3 6) (.lf 35 53 3 6)))
  (.nd (.nd (.lf 14 62 1 1) (.lf 21 60 1 1)) (.nd (.lf 21 60 2 2) (.lf 30 56 4 8))))
  (.nd
  (.nd (.nd (.lf 8 63 6 12) (.lf 18 61 1 1)) (.nd (.lf 18 61 2 2) (.lf 14 62 4 8)))
  (.nd (.nd (.lf 21 60 4 8) (.lf 32 55 1 1)) (.nd (.lf 9 63 1 1) (.lf 9 63 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 44 46 1 1) (.lf 44 46 2 2)) (.nd (.lf 32 55 3 6) (.lf 9 63 3 6)))
  (.nd (.nd (.lf 32 55 4 8) (.lf 24 59 1 1)) (.nd (.lf 43 47 1 1) (.lf 43 47 2 2))))
  (.nd
  (.nd (.nd (.lf 21 60 5 20) (.lf 9 63 6 12)) (.nd (.lf 24 59 3 6) (.lf 43 47 3 6)))
  (.nd (.nd (.lf 24 59 4 8) (.lf 43 47 4 8)) (.nd (.lf 13 62 9 54) (.lf 30 56 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 42 48 1 1) (.lf 10 63 1 1)) (.nd (.lf 10 63 2 2) (.lf 44 46 5 20)))
  (.nd (.nd (.lf 34 54 1 1) (.lf 37 52 1 1)) (.nd (.lf 37 52 2 2) (.lf 42 48 4 8))))
  (.nd
  (.nd (.nd (.lf 10 63 4 8) (.lf 34 54 3 6)) (.nd (.lf 37 52 3 6) (.lf 34 54 4 8)))
  (.nd (.nd (.lf 37 52 4 8) (.lf 14 62 7 42)) (.nd (.lf 19 61 1 1) (.lf 19 61 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 60 1 1) (.lf 22 60 2 2)) (.nd (.lf 18 61 7 42) (.lf 19 61 3 6)))
  (.nd (.nd (.lf 10 63 5 20) (.lf 22 60 3 6)) (.nd (.lf 11 63 1 1) (.lf 11 63 2 2))))
  (.nd
  (.nd (.nd (.lf 37 52 5 20) (.lf 27 58 1 1)) (.nd (.lf 27 58 2 2) (.lf 11 63 3 6)))
  (.nd (.nd (.lf 0 64 1 1) (.lf 1 64 1 1)) (.nd (.lf 1 64 2 2) (.lf 43 47 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 64 1 1) (.lf 2 64 2 2)) (.nd (.lf 1 64 3 6) (.lf 0 64 4 8)))
  (.nd (.nd (.lf 1 64 4 8) (.lf 3 64 1 1)) (.nd (.lf 25 59 1 1) (.lf 25 59 2 2))))
  (.nd
  (.nd (.nd (.lf 1 64 6 12) (.lf 11 63 5 20)) (.nd (.lf 3 64 3 6) (.lf 25 59 3 6)))
  (.nd (.nd (.lf 4 64 1 1) (.lf 12 63 1 1)) (.nd (.lf 33 55 1 1) (.lf 33 55 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 1 64 5 20) (.lf 4 64 3 6)) (.nd (.lf 12 63 3 6) (.lf 33 55 3 6)))
  (.nd (.nd (.lf 12 63 4 8) (.lf 5 64 1 1)) (.nd (.lf 39 51 1 1) (.lf 39 51 2 2))))
  (.nd
  (.nd (.nd (.lf 3 64 5 20) (.lf 25 59 5 20)) (.nd (.lf 5 64 3 6) (.lf 39 51 3 6)))
  (.nd (.nd (.lf 5 64 4 8) (.lf 23 60 1 1)) (.nd (.lf 23 60 2 2) (.lf 4 64 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 64 1 1) (.lf 17 62 1 1)) (.nd (.lf 17 62 2 2) (.lf 19 61 9 54)))
  (.nd (.nd (.lf 23 60 4 8) (.lf 6 64 3 6)) (.nd (.lf 13 63 1 1) (.lf 13 63 2 2))))
  (.nd
  (.nd (.nd (.lf 17 62 4 8) (.lf 35 54 1 1)) (.nd (.lf 35 54 2 2) (.lf 13 63 3 6)))
  (.nd (.nd (.lf 17 62 6 12) (.lf 7 64 1 1)) (.nd (.lf 7 64 2 2) (.lf 25 59 7 42))))))))

private def sqtChunk_31 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 58 1 1) (.lf 30 57 1 1)) (.nd (.lf 30 57 2 2) (.lf 6 64 5 20)))
  (.nd (.nd (.lf 7 64 4 8) (.lf 43 48 1 1)) (.nd (.lf 43 48 2 2) (.lf 28 58 4 8))))
  (.nd
  (.nd (.nd (.lf 30 57 4 8) (.lf 26 59 1 1)) (.nd (.lf 26 59 2 2) (.lf 28 58 6 12)))
  (.nd (.nd (.lf 8 64 1 1) (.lf 8 64 2 2)) (.nd (.lf 21 61 1 1) (.lf 21 61 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 59 4 8) (.lf 14 63 1 1)) (.nd (.lf 14 63 2 2) (.lf 21 61 3 6)))
  (.nd (.nd (.lf 18 62 1 1) (.lf 18 62 2 2)) (.nd (.lf 14 63 3 6) (.lf 8 64 6 12))))
  (.nd
  (.nd (.nd (.lf 14 63 4 8) (.lf 18 62 3 6)) (.nd (.lf 17 62 7 42) (.lf 18 62 4 8)))
  (.nd (.nd (.lf 24 60 1 1) (.lf 9 64 1 1)) (.nd (.lf 37 53 1 1) (.lf 37 53 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 30 57 8 32) (.lf 34 55 1 1)) (.nd (.lf 34 55 2 2) (.lf 37 53 3 6)))
  (.nd (.nd (.lf 9 64 4 8) (.lf 37 53 4 8)) (.nd (.lf 34 55 3 6) (.lf 18 62 5 20))))
  (.nd
  (.nd (.nd (.lf 34 55 4 8) (.lf 37 53 6 12)) (.nd (.lf 30 57 7 42) (.lf 8 64 8 32)))
  (.nd (.nd (.lf 34 55 6 12) (.lf 21 61 8 32)) (.nd (.lf 15 63 1 1) (.lf 15 63 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 64 1 1) (.lf 10 64 2 2)) (.nd (.lf 26 59 7 42) (.lf 15 63 3 6)))
  (.nd (.nd (.lf 34 55 5 20) (.lf 40 51 1 1)) (.nd (.lf 40 51 2 2) (.lf 10 64 4 8))))
  (.nd
  (.nd (.nd (.lf 14 63 10 40) (.lf 19 62 1 1)) (.nd (.lf 19 62 2 2) (.lf 10 64 6 12)))
  (.nd (.nd (.lf 40 51 4 8) (.lf 18 62 7 42)) (.nd (.lf 27 59 1 1) (.lf 27 59 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 36 54 1 1) (.lf 36 54 2 2)) (.nd (.lf 3 64 11 110) (.lf 27 59 3 6)))
  (.nd (.nd (.lf 19 62 6 12) (.lf 11 64 1 1)) (.nd (.lf 11 64 2 2) (.lf 36 54 4 8))))
  (.nd
  (.nd (.nd (.lf 40 51 5 20) (.lf 27 59 6 12)) (.nd (.lf 11 64 3 6) (.lf 36 54 6 12)))
  (.nd (.nd (.lf 11 64 4 8) (.lf 0 65 1 1)) (.nd (.lf 1 65 1 1) (.lf 1 65 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 64 6 12) (.lf 2 65 1 1)) (.nd (.lf 2 65 2 2) (.lf 1 65 3 6)))
  (.nd (.nd (.lf 46 46 1 1) (.lf 46 46 2 2)) (.nd (.lf 3 65 1 1) (.lf 3 65 2 2))))
  (.nd
  (.nd (.nd (.lf 2 65 4 8) (.lf 46 46 3 6)) (.nd (.lf 23 60 11 110) (.lf 3 65 3 6)))
  (.nd (.nd (.lf 12 64 1 1) (.lf 4 65 1 1)) (.nd (.lf 4 65 2 2) (.lf 46 46 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 62 1 1) (.lf 20 62 2 2)) (.nd (.lf 4 65 3 6) (.lf 12 64 4 8)))
  (.nd (.nd (.lf 4 65 4 8) (.lf 20 62 3 6)) (.nd (.lf 5 65 1 1) (.lf 5 65 2 2))))
  (.nd
  (.nd (.nd (.lf 4 65 6 12) (.lf 38 53 1 1)) (.nd (.lf 38 53 2 2) (.lf 5 65 3 6)))
  (.nd (.nd (.lf 0 65 8 32) (.lf 5 65 4 8)) (.nd (.lf 17 63 1 1) (.lf 17 63 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 38 53 4 8) (.lf 6 65 1 1)) (.nd (.lf 6 65 2 2) (.lf 17 63 3 6)))
  (.nd (.nd (.lf 30 58 1 1) (.lf 13 64 1 1)) (.nd (.lf 13 64 2 2) (.lf 1 65 7 42))))
  (.nd
  (.nd (.nd (.lf 6 65 4 8) (.lf 30 58 3 6)) (.nd (.lf 13 64 3 6) (.lf 30 58 4 8)))
  (.nd (.nd (.lf 13 64 4 8) (.lf 32 57 1 1)) (.nd (.lf 7 65 1 1) (.lf 7 65 2 2))))))))

private def sqtChunk_32 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 26 60 1 1) (.lf 26 60 2 2)) (.nd (.lf 32 57 3 6) (.lf 7 65 3 6)))
  (.nd (.nd (.lf 32 57 4 8) (.lf 26 60 3 6)) (.nd (.lf 41 51 1 1) (.lf 41 51 2 2))))
  (.nd
  (.nd (.nd (.lf 13 64 5 20) (.lf 21 62 1 1)) (.nd (.lf 21 62 2 2) (.lf 41 51 3 6)))
  (.nd (.nd (.lf 4 65 12 48) (.lf 8 65 1 1)) (.nd (.lf 8 65 2 2) (.lf 5 65 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 64 1 1) (.lf 18 63 1 1)) (.nd (.lf 18 63 2 2) (.lf 26 60 5 20)))
  (.nd (.nd (.lf 8 65 4 8) (.lf 24 61 1 1)) (.nd (.lf 24 61 2 2) (.lf 14 64 4 8))))
  (.nd
  (.nd (.nd (.lf 18 63 4 8) (.lf 41 51 5 20)) (.nd (.lf 24 61 3 6) (.lf 14 64 6 12)))
  (.nd (.nd (.lf 40 52 1 1) (.lf 40 52 2 2)) (.nd (.lf 9 65 1 1) (.lf 9 65 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 8 65 5 20) (.lf 40 52 3 6)) (.nd (.lf 40 51 11 110) (.lf 9 65 3 6)))
  (.nd (.nd (.lf 18 63 5 20) (.lf 9 65 4 8)) (.nd (.lf 32 57 7 42) (.lf 40 52 6 12))))
  (.nd
  (.nd (.nd (.lf 24 61 5 20) (.lf 9 65 6 12)) (.nd (.lf 13 64 9 54) (.lf 27 59 11 110)))
  (.nd (.nd (.lf 8 65 8 32) (.lf 15 64 1 1)) (.nd (.lf 29 59 1 1) (.lf 29 59 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 63 8 32) (.lf 10 65 1 1)) (.nd (.lf 10 65 2 2) (.lf 29 59 3 6)))
  (.nd (.nd (.lf 22 62 1 1) (.lf 27 60 1 1)) (.nd (.lf 19 63 1 1) (.lf 19 63 2 2))))
  (.nd
  (.nd (.nd (.lf 10 65 4 8) (.lf 22 62 3 6)) (.nd (.lf 27 60 3 6) (.lf 19 63 3 6)))
  (.nd (.nd (.lf 27 60 4 8) (.lf 44 49 1 1)) (.nd (.lf 33 57 1 1) (.lf 33 57 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 64 5 20) (.lf 29 59 5 20)) (.nd (.lf 44 49 3 6) (.lf 33 57 3 6)))
  (.nd (.nd (.lf 44 49 4 8) (.lf 33 57 4 8)) (.nd (.lf 11 65 1 1) (.lf 11 65 2 2))))
  (.nd
  (.nd (.nd (.lf 27 60 5 20) (.lf 43 50 1 1)) (.nd (.lf 43 50 2 2) (.lf 11 65 3 6)))
  (.nd (.nd (.lf 16 64 1 1) (.lf 16 64 2 2)) (.nd (.lf 43 50 3 6) (.lf 22 60 17 272)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 66 1 1) (.lf 1 66 1 1)) (.nd (.lf 1 66 2 2) (.lf 16 64 4 8)))
  (.nd (.nd (.lf 2 66 1 1) (.lf 35 56 1 1)) (.nd (.lf 35 56 2 2) (.lf 0 66 4 8))))
  (.nd
  (.nd (.nd (.lf 1 66 4 8) (.lf 3 66 1 1)) (.nd (.lf 3 66 2 2) (.lf 2 66 4 8)))
  (.nd (.nd (.lf 35 56 4 8) (.lf 12 65 1 1)) (.nd (.lf 12 65 2 2) (.lf 16 64 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 66 1 1) (.lf 23 62 1 1)) (.nd (.lf 23 62 2 2) (.lf 0 66 5 20)))
  (.nd (.nd (.lf 12 65 4 8) (.lf 4 66 3 6)) (.nd (.lf 23 62 3 6) (.lf 4 66 4 8))))
  (.nd
  (.nd (.nd (.lf 23 62 4 8) (.lf 5 66 1 1)) (.nd (.lf 5 66 2 2) (.lf 4 66 6 12)))
  (.nd (.nd (.lf 28 60 1 1) (.lf 17 64 1 1)) (.nd (.lf 17 64 2 2) (.lf 11 65 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 58 1 1) (.lf 32 58 2 2)) (.nd (.lf 17 64 3 6) (.lf 28 60 4 8)))
  (.nd (.nd (.lf 6 66 1 1) (.lf 6 66 2 2)) (.nd (.lf 13 65 1 1) (.lf 13 65 2 2))))
  (.nd
  (.nd (.nd (.lf 17 64 6 12) (.lf 26 61 1 1)) (.nd (.lf 26 61 2 2) (.lf 13 65 3 6)))
  (.nd (.nd (.lf 5 66 5 20) (.lf 13 65 4 8)) (.nd (.lf 26 61 3 6) (.lf 28 60 5 20))))))))

private def sqtChunk_33 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 26 61 4 8) (.lf 7 66 1 1)) (.nd (.lf 7 66 2 2) (.lf 32 58 5 20)))
  (.nd (.nd (.lf 26 61 6 12) (.lf 40 53 1 1)) (.nd (.lf 21 63 1 1) (.lf 21 63 2 2))))
  (.nd
  (.nd (.nd (.lf 7 66 4 8) (.lf 13 65 5 20)) (.nd (.lf 40 53 3 6) (.lf 21 63 3 6)))
  (.nd (.nd (.lf 40 53 4 8) (.lf 21 63 4 8)) (.nd (.lf 47 47 1 1) (.lf 47 47 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 66 1 1) (.lf 14 65 1 1)) (.nd (.lf 14 65 2 2) (.lf 47 47 3 6)))
  (.nd (.nd (.lf 7 66 5 20) (.lf 8 66 3 6)) (.nd (.lf 45 49 1 1) (.lf 45 49 2 2))))
  (.nd
  (.nd (.nd (.lf 14 65 4 8) (.lf 21 63 5 20)) (.nd (.lf 15 64 11 110) (.lf 45 49 3 6)))
  (.nd (.nd (.lf 36 56 1 1) (.lf 36 56 2 2)) (.nd (.lf 5 66 9 54) (.lf 13 65 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 44 50 1 1) (.lf 9 66 1 1)) (.nd (.lf 9 66 2 2) (.lf 36 56 4 8)))
  (.nd (.nd (.lf 14 65 5 20) (.lf 29 60 1 1)) (.nd (.lf 31 59 1 1) (.lf 31 59 2 2))))
  (.nd
  (.nd (.nd (.lf 9 66 4 8) (.lf 45 49 5 20)) (.nd (.lf 29 60 3 6) (.lf 31 59 3 6)))
  (.nd (.nd (.lf 29 60 4 8) (.lf 31 59 4 8)) (.nd (.lf 15 65 1 1) (.lf 15 65 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 29 60 6 12) (.lf 22 63 1 1)) (.nd (.lf 22 63 2 2) (.lf 15 65 3 6)))
  (.nd (.nd (.lf 10 66 1 1) (.lf 19 64 1 1)) (.nd (.lf 19 64 2 2) (.lf 47 47 7 42))))
  (.nd
  (.nd (.nd (.lf 22 63 4 8) (.lf 10 66 3 6)) (.nd (.lf 19 64 3 6) (.lf 10 66 4 8)))
  (.nd (.nd (.lf 19 64 4 8) (.lf 45 49 10 40)) (.nd (.lf 1 66 11 110) (.lf 10 66 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 42 52 1 1) (.lf 25 62 1 1)) (.nd (.lf 25 62 2 2) (.lf 47 47 9 54)))
  (.nd (.nd (.lf 22 63 5 20) (.lf 42 52 3 6)) (.nd (.lf 35 57 1 1) (.lf 35 57 2 2))))
  (.nd
  (.nd (.nd (.lf 25 62 4 8) (.lf 11 66 1 1)) (.nd (.lf 11 66 2 2) (.lf 35 57 3 6)))
  (.nd (.nd (.lf 25 62 6 12) (.lf 16 65 1 1)) (.nd (.lf 16 65 2 2) (.lf 31 59 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 66 4 8) (.lf 35 57 6 12)) (.nd (.lf 16 65 3 6) (.lf 42 52 5 20)))
  (.nd (.nd (.lf 16 65 4 8) (.lf 0 67 1 1)) (.nd (.lf 1 67 1 1) (.lf 1 67 2 2))))
  (.nd
  (.nd (.nd (.lf 16 65 6 12) (.lf 2 67 1 1)) (.nd (.lf 2 67 2 2) (.lf 1 67 3 6)))
  (.nd (.nd (.lf 20 64 1 1) (.lf 20 64 2 2)) (.nd (.lf 3 67 1 1) (.lf 3 67 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 66 1 1) (.lf 12 66 2 2)) (.nd (.lf 18 57 31 930) (.lf 3 67 3 6)))
  (.nd (.nd (.lf 2 67 6 12) (.lf 4 67 1 1)) (.nd (.lf 4 67 2 2) (.lf 12 66 4 8))))
  (.nd
  (.nd (.nd (.lf 0 67 5 20) (.lf 1 67 5 20)) (.nd (.lf 4 67 3 6) (.lf 12 66 6 12)))
  (.nd (.nd (.lf 4 67 4 8) (.lf 47 48 1 1)) (.nd (.lf 5 67 1 1) (.lf 5 67 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 40 54 1 1) (.lf 46 49 1 1)) (.nd (.lf 46 49 2 2) (.lf 5 67 3 6)))
  (.nd (.nd (.lf 26 62 1 1) (.lf 26 62 2 2)) (.nd (.lf 46 49 3 6) (.lf 40 54 4 8))))
  (.nd
  (.nd (.nd (.lf 46 49 4 8) (.lf 6 67 1 1)) (.nd (.lf 6 67 2 2) (.lf 26 62 4 8)))
  (.nd (.nd (.lf 46 49 6 12) (.lf 3 67 8 32)) (.nd (.lf 6 67 3 6) (.lf 26 62 6 12))))))))

private def sqtChunk_34 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 67 4 8) (.lf 5 67 5 20)) (.nd (.lf 2 67 7 42) (.lf 40 54 5 20)))
  (.nd (.nd (.lf 46 49 5 20) (.lf 21 64 1 1)) (.nd (.lf 7 67 1 1) (.lf 7 67 2 2))))
  (.nd
  (.nd (.nd (.lf 2 67 12 48) (.lf 12 66 7 42)) (.nd (.lf 21 64 3 6) (.lf 7 67 3 6)))
  (.nd (.nd (.lf 21 64 4 8) (.lf 24 63 1 1)) (.nd (.lf 39 55 1 1) (.lf 39 55 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 64 6 12) (.lf 18 65 1 1)) (.nd (.lf 18 65 2 2) (.lf 39 55 3 6)))
  (.nd (.nd (.lf 14 66 1 1) (.lf 8 67 1 1)) (.nd (.lf 8 67 2 2) (.lf 5 67 7 42))))
  (.nd
  (.nd (.nd (.lf 18 65 4 8) (.lf 14 66 3 6)) (.nd (.lf 8 67 3 6) (.lf 14 66 4 8)))
  (.nd (.nd (.lf 8 67 4 8) (.lf 31 60 1 1)) (.nd (.lf 29 61 1 1) (.lf 29 61 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 63 5 20) (.lf 39 55 5 20)) (.nd (.lf 31 60 3 6) (.lf 29 61 3 6)))
  (.nd (.nd (.lf 31 60 4 8) (.lf 29 61 4 8)) (.nd (.lf 9 67 1 1) (.lf 9 67 2 2))))
  (.nd
  (.nd (.nd (.lf 8 67 5 20) (.lf 27 62 1 1)) (.nd (.lf 27 62 2 2) (.lf 9 67 3 6)))
  (.nd (.nd (.lf 24 63 8 32) (.lf 9 67 4 8)) (.nd (.lf 27 62 3 6) (.lf 7 67 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 64 1 1) (.lf 15 66 1 1)) (.nd (.lf 15 66 2 2) (.lf 14 66 8 32)))
  (.nd (.nd (.lf 27 62 6 12) (.lf 22 64 3 6)) (.nd (.lf 19 65 1 1) (.lf 19 65 2 2))))
  (.nd
  (.nd (.nd (.lf 15 66 4 8) (.lf 10 67 1 1)) (.nd (.lf 10 67 2 2) (.lf 19 65 3 6)))
  (.nd (.nd (.lf 27 62 5 20) (.lf 19 65 4 8)) (.nd (.lf 25 63 1 1) (.lf 25 63 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 67 4 8) (.lf 41 54 1 1)) (.nd (.lf 41 54 2 2) (.lf 25 63 3 6)))
  (.nd (.nd (.lf 15 66 5 20) (.lf 25 63 4 8)) (.nd (.lf 41 54 3 6) (.lf 29 61 7 42))))
  (.nd
  (.nd (.nd (.lf 41 54 4 8) (.lf 19 65 5 20)) (.nd (.lf 8 67 9 54) (.lf 3 67 11 110)))
  (.nd (.nd (.lf 48 48 1 1) (.lf 48 48 2 2)) (.nd (.lf 11 67 1 1) (.lf 11 67 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 66 1 1) (.lf 16 66 2 2)) (.nd (.lf 27 62 7 42) (.lf 11 67 3 6)))
  (.nd (.nd (.lf 46 50 1 1) (.lf 46 50 2 2)) (.nd (.lf 37 57 1 1) (.lf 37 57 2 2))))
  (.nd
  (.nd (.nd (.lf 10 67 8 32) (.lf 30 61 1 1)) (.nd (.lf 30 61 2 2) (.lf 37 57 3 6)))
  (.nd (.nd (.lf 0 68 1 1) (.lf 1 68 1 1)) (.nd (.lf 45 51 1 1) (.lf 45 51 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 68 1 1) (.lf 2 68 2 2)) (.nd (.lf 1 68 3 6) (.lf 45 51 3 6)))
  (.nd (.nd (.lf 1 68 4 8) (.lf 3 68 1 1)) (.nd (.lf 3 68 2 2) (.lf 2 68 4 8))))
  (.nd
  (.nd (.nd (.lf 1 68 6 12) (.lf 34 59 1 1)) (.nd (.lf 34 59 2 2) (.lf 2 68 6 12)))
  (.nd (.nd (.lf 4 68 1 1) (.lf 4 68 2 2)) (.nd (.lf 34 59 3 6) (.lf 0 68 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 34 59 4 8) (.lf 17 66 1 1)) (.nd (.lf 17 66 2 2) (.lf 4 68 4 8)))
  (.nd (.nd (.lf 34 59 6 12) (.lf 5 68 1 1)) (.nd (.lf 5 68 2 2) (.lf 4 68 6 12))))
  (.nd
  (.nd (.nd (.lf 17 66 4 8) (.lf 16 66 7 42)) (.nd (.lf 5 68 3 6) (.lf 0 68 8 32)))
  (.nd (.nd (.lf 5 68 4 8) (.lf 39 56 1 1)) (.nd (.lf 13 67 1 1) (.lf 13 67 2 2))))))))

private def sqtChunk_35 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 68 1 1) (.lf 6 68 2 2)) (.nd (.lf 39 56 3 6) (.lf 13 67 3 6)))
  (.nd (.nd (.lf 39 56 4 8) (.lf 6 68 3 6)) (.nd (.lf 21 65 1 1) (.lf 21 65 2 2))))
  (.nd
  (.nd (.nd (.lf 5 68 5 20) (.lf 13 67 6 12)) (.nd (.lf 31 60 11 110) (.lf 21 65 3 6)))
  (.nd (.nd (.lf 24 64 1 1) (.lf 7 68 1 1)) (.nd (.lf 7 68 2 2) (.lf 2 68 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 39 56 5 20) (.lf 24 64 3 6)) (.nd (.lf 7 68 3 6) (.lf 24 64 4 8)))
  (.nd (.nd (.lf 18 66 1 1) (.lf 18 66 2 2)) (.nd (.lf 31 61 1 1) (.lf 31 61 2 2))))
  (.nd
  (.nd (.nd (.lf 7 68 6 12) (.lf 14 67 1 1)) (.nd (.lf 14 67 2 2) (.lf 31 61 3 6)))
  (.nd (.nd (.lf 8 68 1 1) (.lf 33 60 1 1)) (.nd (.lf 33 60 2 2) (.lf 24 64 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 67 4 8) (.lf 38 57 1 1)) (.nd (.lf 38 57 2 2) (.lf 8 68 4 8)))
  (.nd (.nd (.lf 33 60 4 8) (.lf 21 65 8 32)) (.nd (.lf 27 63 1 1) (.lf 27 63 2 2))))
  (.nd
  (.nd (.nd (.lf 38 57 4 8) (.lf 31 61 5 20)) (.nd (.lf 5 68 9 54) (.lf 27 63 3 6)))
  (.nd (.nd (.lf 14 67 5 20) (.lf 9 68 1 1)) (.nd (.lf 35 59 1 1) (.lf 35 59 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 33 60 5 20) (.lf 22 65 1 1)) (.nd (.lf 22 65 2 2) (.lf 35 59 3 6)))
  (.nd (.nd (.lf 9 68 4 8) (.lf 35 59 4 8)) (.nd (.lf 15 67 1 1) (.lf 15 67 2 2))))
  (.nd
  (.nd (.nd (.lf 22 65 4 8) (.lf 19 66 1 1)) (.nd (.lf 19 66 2 2) (.lf 15 67 3 6)))
  (.nd (.nd (.lf 22 65 6 12) (.lf 25 64 1 1)) (.nd (.lf 25 64 2 2) (.lf 31 61 7 42)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 68 1 1) (.lf 10 68 2 2)) (.nd (.lf 25 64 3 6) (.lf 8 68 10 40)))
  (.nd (.nd (.lf 25 64 4 8) (.lf 45 52 1 1)) (.nd (.lf 45 52 2 2) (.lf 10 68 4 8))))
  (.nd
  (.nd (.nd (.lf 25 64 6 12) (.lf 37 58 1 1)) (.nd (.lf 37 58 2 2) (.lf 10 68 6 12)))
  (.nd (.nd (.lf 40 56 1 1) (.lf 40 56 2 2)) (.nd (.lf 37 58 3 6) (.lf 27 63 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 37 58 4 8) (.lf 40 56 3 6)) (.nd (.lf 33 60 9 54) (.lf 40 56 4 8)))
  (.nd (.nd (.lf 30 62 1 1) (.lf 11 68 1 1)) (.nd (.lf 11 68 2 2) (.lf 40 56 6 12))))
  (.nd
  (.nd (.nd (.lf 45 52 5 20) (.lf 30 62 3 6)) (.nd (.lf 11 68 3 6) (.lf 30 62 4 8)))
  (.nd (.nd (.lf 11 68 4 8) (.lf 28 63 1 1)) (.nd (.lf 23 65 1 1) (.lf 23 65 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 66 1 1) (.lf 20 66 2 2)) (.nd (.lf 28 63 3 6) (.lf 23 65 3 6)))
  (.nd (.nd (.lf 28 63 4 8) (.lf 0 69 1 1)) (.nd (.lf 1 69 1 1) (.lf 1 69 2 2))))
  (.nd
  (.nd (.nd (.lf 11 68 5 20) (.lf 2 69 1 1)) (.nd (.lf 2 69 2 2) (.lf 1 69 3 6)))
  (.nd (.nd (.lf 12 68 1 1) (.lf 12 68 2 2)) (.nd (.lf 3 69 1 1) (.lf 3 69 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 64 1 1) (.lf 26 64 2 2)) (.nd (.lf 37 58 7 42) (.lf 3 69 3 6)))
  (.nd (.nd (.lf 2 69 6 12) (.lf 4 69 1 1)) (.nd (.lf 17 67 1 1) (.lf 17 67 2 2))))
  (.nd
  (.nd (.nd (.lf 0 69 5 20) (.lf 1 69 5 20)) (.nd (.lf 4 69 3 6) (.lf 17 67 3 6)))
  (.nd (.nd (.lf 4 69 4 8) (.lf 17 67 4 8)) (.nd (.lf 5 69 1 1) (.lf 5 69 2 2))))))))

private def sqtChunk_36 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 69 6 12) (.lf 42 55 1 1)) (.nd (.lf 42 55 2 2) (.lf 5 69 3 6)))
  (.nd (.nd (.lf 0 69 8 32) (.lf 13 68 1 1)) (.nd (.lf 13 68 2 2) (.lf 23 65 7 42))))
  (.nd
  (.nd (.nd (.lf 42 55 4 8) (.lf 6 69 1 1)) (.nd (.lf 6 69 2 2) (.lf 12 68 8 32)))
  (.nd (.nd (.lf 13 68 4 8) (.lf 24 65 1 1)) (.nd (.lf 49 49 1 1) (.lf 49 49 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 48 50 1 1) (.lf 31 62 1 1)) (.nd (.lf 31 62 2 2) (.lf 49 49 3 6)))
  (.nd (.nd (.lf 38 58 1 1) (.lf 38 58 2 2)) (.nd (.lf 7 69 1 1) (.lf 7 69 2 2))))
  (.nd
  (.nd (.nd (.lf 31 62 4 8) (.lf 18 67 1 1)) (.nd (.lf 18 67 2 2) (.lf 7 69 3 6)))
  (.nd (.nd (.lf 6 69 5 20) (.lf 41 56 1 1)) (.nd (.lf 41 56 2 2) (.lf 38 58 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 68 1 1) (.lf 14 68 2 2)) (.nd (.lf 41 56 3 6) (.lf 48 50 5 20)))
  (.nd (.nd (.lf 41 56 4 8) (.lf 8 69 1 1)) (.nd (.lf 8 69 2 2) (.lf 14 68 4 8))))
  (.nd
  (.nd (.nd (.lf 41 56 6 12) (.lf 7 69 5 20)) (.nd (.lf 8 69 3 6) (.lf 14 68 6 12)))
  (.nd (.nd (.lf 8 69 4 8) (.lf 49 49 8 32)) (.nd (.lf 45 53 1 1) (.lf 45 53 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 41 56 5 20) (.lf 31 61 13 156)) (.nd (.lf 6 69 7 42) (.lf 45 53 3 6)))
  (.nd (.nd (.lf 22 66 1 1) (.lf 22 66 2 2)) (.nd (.lf 9 69 1 1) (.lf 9 69 2 2))))
  (.nd
  (.nd (.nd (.lf 8 69 5 20) (.lf 22 66 3 6)) (.nd (.lf 31 62 7 42) (.lf 9 69 3 6)))
  (.nd (.nd (.lf 41 56 8 32) (.lf 15 68 1 1)) (.nd (.lf 19 67 1 1) (.lf 19 67 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 44 54 1 1) (.lf 44 54 2 2)) (.nd (.lf 15 68 3 6) (.lf 19 67 3 6)))
  (.nd (.nd (.lf 15 68 4 8) (.lf 44 54 3 6)) (.nd (.lf 41 56 7 42) (.lf 44 54 4 8))))
  (.nd
  (.nd (.nd (.lf 15 68 6 12) (.lf 10 69 1 1)) (.nd (.lf 10 69 2 2) (.lf 44 54 6 12)))
  (.nd (.nd (.lf 8 69 10 40) (.lf 45 53 8 32)) (.nd (.lf 10 69 3 6) (.lf 14 68 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 62 1 1) (.lf 30 63 1 1)) (.nd (.lf 30 63 2 2) (.lf 44 54 5 20)))
  (.nd (.nd (.lf 10 69 6 12) (.lf 32 62 3 6)) (.nd (.lf 43 55 1 1) (.lf 43 55 2 2))))
  (.nd
  (.nd (.nd (.lf 30 63 4 8) (.lf 34 61 1 1)) (.nd (.lf 34 61 2 2) (.lf 43 55 3 6)))
  (.nd (.nd (.lf 16 68 1 1) (.lf 16 68 2 2)) (.nd (.lf 11 69 1 1) (.lf 11 69 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 34 61 4 8) (.lf 23 66 1 1)) (.nd (.lf 23 66 2 2) (.lf 11 69 3 6)))
  (.nd (.nd (.lf 30 63 5 20) (.lf 20 67 1 1)) (.nd (.lf 20 67 2 2) (.lf 16 68 6 12))))
  (.nd
  (.nd (.nd (.lf 23 66 4 8) (.lf 43 55 5 20)) (.nd (.lf 20 67 3 6) (.lf 9 69 9 54)))
  (.nd (.nd (.lf 36 60 1 1) (.lf 36 60 2 2)) (.nd (.lf 42 55 11 110) (.lf 16 68 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 70 1 1) (.lf 1 70 1 1)) (.nd (.lf 1 70 2 2) (.lf 36 60 4 8)))
  (.nd (.nd (.lf 2 70 1 1) (.lf 12 69 1 1)) (.nd (.lf 12 69 2 2) (.lf 0 70 4 8))))
  (.nd
  (.nd (.nd (.lf 1 70 4 8) (.lf 3 70 1 1)) (.nd (.lf 3 70 2 2) (.lf 2 70 4 8)))
  (.nd (.nd (.lf 12 69 4 8) (.lf 17 68 1 1)) (.nd (.lf 17 68 2 2) (.lf 36 60 5 20))))))))

private def sqtChunk_37 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 70 1 1) (.lf 4 70 2 2)) (.nd (.lf 17 68 3 6) (.lf 0 70 5 20)))
  (.nd (.nd (.lf 17 68 4 8) (.lf 4 70 3 6)) (.nd (.lf 30 63 9 54) (.lf 4 70 4 8))))
  (.nd
  (.nd (.nd (.lf 12 69 5 20) (.lf 5 70 1 1)) (.nd (.lf 5 70 2 2) (.lf 4 70 6 12)))
  (.nd (.nd (.lf 3 70 5 20) (.lf 14 68 11 110)) (.nd (.lf 13 69 1 1) (.lf 13 69 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 66 1 1) (.lf 33 62 1 1)) (.nd (.lf 33 62 2 2) (.lf 13 69 3 6)))
  (.nd (.nd (.lf 6 70 1 1) (.lf 29 64 1 1)) (.nd (.lf 29 64 2 2) (.lf 24 66 4 8))))
  (.nd
  (.nd (.nd (.lf 33 62 4 8) (.lf 45 54 1 1)) (.nd (.lf 45 54 2 2) (.lf 6 70 4 8)))
  (.nd (.nd (.lf 29 64 4 8) (.lf 2 70 7 42)) (.nd (.lf 35 61 1 1) (.lf 35 61 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 68 1 1) (.lf 7 70 1 1)) (.nd (.lf 7 70 2 2) (.lf 35 61 3 6)))
  (.nd (.nd (.lf 33 62 5 20) (.lf 18 68 3 6)) (.nd (.lf 27 65 1 1) (.lf 27 65 2 2))))
  (.nd
  (.nd (.nd (.lf 7 70 4 8) (.lf 14 69 1 1)) (.nd (.lf 14 69 2 2) (.lf 27 65 3 6)))
  (.nd (.nd (.lf 45 54 5 20) (.lf 44 55 1 1)) (.nd (.lf 44 55 2 2) (.lf 24 66 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 70 1 1) (.lf 8 70 2 2)) (.nd (.lf 44 55 3 6) (.lf 18 68 5 20)))
  (.nd (.nd (.lf 44 55 4 8) (.lf 37 60 1 1)) (.nd (.lf 37 60 2 2) (.lf 8 70 4 8))))
  (.nd
  (.nd (.nd (.lf 44 55 6 12) (.lf 22 67 1 1)) (.nd (.lf 22 67 2 2) (.lf 8 70 6 12)))
  (.nd (.nd (.lf 37 60 4 8) (.lf 6 70 7 42)) (.nd (.lf 22 67 3 6) (.lf 18 68 8 32)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 67 4 8) (.lf 9 70 1 1)) (.nd (.lf 9 70 2 2) (.lf 8 70 5 20)))
  (.nd (.nd (.lf 22 67 6 12) (.lf 19 68 1 1)) (.nd (.lf 15 69 1 1) (.lf 15 69 2 2))))
  (.nd
  (.nd (.nd (.lf 9 70 4 8) (.lf 18 68 7 42)) (.nd (.lf 19 68 3 6) (.lf 15 69 3 6)))
  (.nd (.nd (.lf 19 68 4 8) (.lf 32 63 1 1)) (.nd (.lf 32 63 2 2) (.lf 27 65 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 30 64 1 1) (.lf 30 64 2 2)) (.nd (.lf 32 63 3 6) (.lf 35 61 9 54)))
  (.nd (.nd (.lf 10 70 1 1) (.lf 10 70 2 2)) (.nd (.lf 39 59 1 1) (.lf 39 59 2 2))))
  (.nd
  (.nd (.nd (.lf 19 68 5 20) (.lf 10 70 3 6)) (.nd (.lf 6 53 47 2162) (.lf 39 59 3 6)))
  (.nd (.nd (.lf 48 52 1 1) (.lf 28 65 1 1)) (.nd (.lf 28 65 2 2) (.lf 10 70 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 32 63 5 20) (.lf 42 57 1 1)) (.nd (.lf 42 57 2 2) (.lf 48 52 4 8)))
  (.nd (.nd (.lf 28 65 4 8) (.lf 16 69 1 1)) (.nd (.lf 23 67 1 1) (.lf 23 67 2 2))))
  (.nd
  (.nd (.nd (.lf 42 57 4 8) (.lf 11 70 1 1)) (.nd (.lf 11 70 2 2) (.lf 23 67 3 6)))
  (.nd (.nd (.lf 20 68 1 1) (.lf 20 68 2 2)) (.nd (.lf 11 70 3 6) (.lf 48 52 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 70 4 8) (.lf 20 68 3 6)) (.nd (.lf 33 60 19 342) (.lf 20 68 4 8)))
  (.nd (.nd (.lf 26 66 1 1) (.lf 26 66 2 2)) (.nd (.lf 32 63 7 42) (.lf 20 68 6 12))))
  (.nd
  (.nd (.nd (.lf 16 69 5 20) (.lf 26 66 3 6)) (.nd (.lf 19 68 9 54) (.lf 26 66 4 8)))
  (.nd (.nd (.lf 11 70 5 20) (.lf 0 71 1 1)) (.nd (.lf 1 71 1 1) (.lf 1 71 2 2))))))))

private def sqtChunk_38 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 70 1 1) (.lf 2 71 1 1)) (.nd (.lf 2 71 2 2) (.lf 1 71 3 6)))
  (.nd (.nd (.lf 0 71 4 8) (.lf 12 70 3 6)) (.nd (.lf 3 71 1 1) (.lf 3 71 2 2))))
  (.nd
  (.nd (.nd (.lf 2 71 4 8) (.lf 1 71 6 12)) (.nd (.lf 42 57 7 42) (.lf 3 71 3 6)))
  (.nd (.nd (.lf 2 71 6 12) (.lf 4 71 1 1)) (.nd (.lf 33 63 1 1) (.lf 33 63 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 71 5 20) (.lf 1 71 5 20)) (.nd (.lf 4 71 3 6) (.lf 33 63 3 6)))
  (.nd (.nd (.lf 4 71 4 8) (.lf 21 68 1 1)) (.nd (.lf 5 71 1 1) (.lf 5 71 2 2))))
  (.nd
  (.nd (.nd (.lf 4 71 6 12) (.lf 13 70 1 1)) (.nd (.lf 13 70 2 2) (.lf 5 71 3 6)))
  (.nd (.nd (.lf 44 56 1 1) (.lf 44 56 2 2)) (.nd (.lf 13 70 3 6) (.lf 12 70 8 32))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 70 4 8) (.lf 6 71 1 1)) (.nd (.lf 6 71 2 2) (.lf 44 56 4 8)))
  (.nd (.nd (.lf 13 70 6 12) (.lf 40 59 1 1)) (.nd (.lf 40 59 2 2) (.lf 44 56 6 12))))
  (.nd
  (.nd (.nd (.lf 6 71 4 8) (.lf 18 69 1 1)) (.nd (.lf 18 69 2 2) (.lf 24 66 13 156)))
  (.nd (.nd (.lf 40 59 4 8) (.lf 33 63 8 32)) (.nd (.lf 7 71 1 1) (.lf 7 71 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 69 4 8) (.lf 15 69 18 108)) (.nd (.lf 0 71 9 54) (.lf 7 71 3 6)))
  (.nd (.nd (.lf 14 70 1 1) (.lf 14 70 2 2)) (.nd (.lf 43 57 1 1) (.lf 43 57 2 2))))
  (.nd
  (.nd (.nd (.lf 40 59 5 20) (.lf 50 51 1 1)) (.nd (.lf 50 51 2 2) (.lf 43 57 3 6)))
  (.nd (.nd (.lf 18 69 5 20) (.lf 8 71 1 1)) (.nd (.lf 8 71 2 2) (.lf 14 70 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 68 1 1) (.lf 22 68 2 2)) (.nd (.lf 8 71 3 6) (.lf 33 63 9 54)))
  (.nd (.nd (.lf 8 71 4 8) (.lf 48 53 1 1)) (.nd (.lf 25 67 1 1) (.lf 25 67 2 2))))
  (.nd
  (.nd (.nd (.lf 8 71 6 12) (.lf 43 57 5 20)) (.nd (.lf 48 53 3 6) (.lf 25 67 3 6)))
  (.nd (.nd (.lf 32 64 1 1) (.lf 39 60 1 1)) (.nd (.lf 9 71 1 1) (.lf 9 71 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 71 5 20) (.lf 15 70 1 1)) (.nd (.lf 15 70 2 2) (.lf 9 71 3 6)))
  (.nd (.nd (.lf 42 58 1 1) (.lf 42 58 2 2)) (.nd (.lf 15 70 3 6) (.lf 32 64 6 12))))
  (.nd
  (.nd (.nd (.lf 15 70 4 8) (.lf 42 58 3 6)) (.nd (.lf 40 59 9 54) (.lf 42 58 4 8)))
  (.nd (.nd (.lf 15 70 6 12) (.lf 14 70 7 42)) (.nd (.lf 18 69 9 54) (.lf 32 64 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 66 1 1) (.lf 10 71 1 1)) (.nd (.lf 10 71 2 2) (.lf 7 71 9 54)))
  (.nd (.nd (.lf 15 70 5 20) (.lf 28 66 3 6)) (.nd (.lf 10 71 3 6) (.lf 28 66 4 8))))
  (.nd
  (.nd (.nd (.lf 10 71 4 8) (.lf 22 68 7 42)) (.nd (.lf 0 71 11 110) (.lf 28 66 6 12)))
  (.nd (.nd (.lf 10 71 6 12) (.lf 23 68 1 1)) (.nd (.lf 23 68 2 2) (.lf 25 67 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 70 1 1) (.lf 16 70 2 2)) (.nd (.lf 23 68 3 6) (.lf 28 66 5 20)))
  (.nd (.nd (.lf 23 68 4 8) (.lf 20 69 1 1)) (.nd (.lf 11 71 1 1) (.lf 11 71 2 2))))
  (.nd
  (.nd (.nd (.lf 23 68 6 12) (.lf 26 67 1 1)) (.nd (.lf 26 67 2 2) (.lf 11 71 3 6)))
  (.nd (.nd (.lf 20 69 4 8) (.lf 11 71 4 8)) (.nd (.lf 26 67 3 6) (.lf 28 66 8 32))))))))

private def sqtChunk_39 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 26 67 4 8) (.lf 11 71 6 12)) (.nd (.lf 39 60 9 54) (.lf 16 70 5 20)))
  (.nd (.nd (.lf 26 67 6 12) (.lf 33 63 15 120)) (.nd (.lf 15 70 9 54) (.lf 28 66 10 40))))
  (.nd
  (.nd (.nd (.lf 20 69 5 20) (.lf 11 71 5 20)) (.nd (.lf 10 71 7 42) (.lf 9 69 19 342)))
  (.nd (.nd (.lf 0 72 1 1) (.lf 1 72 1 1)) (.nd (.lf 31 65 1 1) (.lf 31 65 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 72 1 1) (.lf 17 70 1 1)) (.nd (.lf 17 70 2 2) (.lf 31 65 3 6)))
  (.nd (.nd (.lf 1 72 4 8) (.lf 3 72 1 1)) (.nd (.lf 35 63 1 1) (.lf 35 63 2 2))))
  (.nd
  (.nd (.nd (.lf 17 70 4 8) (.lf 29 66 1 1)) (.nd (.lf 29 66 2 2) (.lf 35 63 3 6)))
  (.nd (.nd (.lf 4 72 1 1) (.lf 4 72 2 2)) (.nd (.lf 21 69 1 1) (.lf 21 69 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 50 52 1 1) (.lf 50 52 2 2)) (.nd (.lf 26 67 7 42) (.lf 21 69 3 6)))
  (.nd (.nd (.lf 17 70 5 20) (.lf 5 72 1 1)) (.nd (.lf 13 71 1 1) (.lf 13 71 2 2))))
  (.nd
  (.nd (.nd (.lf 3 72 5 20) (.lf 37 62 1 1)) (.nd (.lf 37 62 2 2) (.lf 13 71 3 6)))
  (.nd (.nd (.lf 5 72 4 8) (.lf 13 71 4 8)) (.nd (.lf 27 67 1 1) (.lf 27 67 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 72 1 1) (.lf 6 72 2 2)) (.nd (.lf 48 53 11 110) (.lf 27 67 3 6)))
  (.nd (.nd (.lf 18 70 1 1) (.lf 18 70 2 2)) (.nd (.lf 1 72 7 42) (.lf 6 72 4 8))))
  (.nd
  (.nd (.nd (.lf 5 72 5 20) (.lf 18 70 3 6)) (.nd (.lf 17 70 7 42) (.lf 18 70 4 8)))
  (.nd (.nd (.lf 37 62 5 20) (.lf 7 72 1 1)) (.nd (.lf 47 55 1 1) (.lf 47 55 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 29 66 10 40) (.lf 14 71 1 1)) (.nd (.lf 14 71 2 2) (.lf 47 55 3 6)))
  (.nd (.nd (.lf 7 72 4 8) (.lf 47 55 4 8)) (.nd (.lf 39 61 1 1) (.lf 39 61 2 2))))
  (.nd
  (.nd (.nd (.lf 14 71 4 8) (.lf 22 69 1 1)) (.nd (.lf 22 69 2 2) (.lf 39 61 3 6)))
  (.nd (.nd (.lf 8 72 1 1) (.lf 25 68 1 1)) (.nd (.lf 25 68 2 2) (.lf 13 71 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 34 64 1 1) (.lf 34 64 2 2)) (.nd (.lf 25 68 3 6) (.lf 8 72 4 8)))
  (.nd (.nd (.lf 30 66 1 1) (.lf 30 66 2 2)) (.nd (.lf 28 63 23 506) (.lf 34 64 4 8))))
  (.nd
  (.nd (.nd (.lf 25 68 6 12) (.lf 19 70 1 1)) (.nd (.lf 19 70 2 2) (.lf 30 66 4 8)))
  (.nd (.nd (.lf 22 69 5 20) (.lf 9 72 1 1)) (.nd (.lf 15 71 1 1) (.lf 15 71 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 70 4 8) (.lf 25 67 13 156)) (.nd (.lf 9 72 3 6) (.lf 15 71 3 6)))
  (.nd (.nd (.lf 9 72 4 8) (.lf 28 67 1 1)) (.nd (.lf 45 57 1 1) (.lf 45 57 2 2))))
  (.nd
  (.nd (.nd (.lf 9 72 6 12) (.lf 15 71 6 12)) (.nd (.lf 28 67 3 6) (.lf 45 57 3 6)))
  (.nd (.nd (.lf 28 67 4 8) (.lf 41 60 1 1)) (.nd (.lf 41 60 2 2) (.lf 39 61 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 72 1 1) (.lf 10 72 2 2)) (.nd (.lf 41 60 3 6) (.lf 30 66 8 32)))
  (.nd (.nd (.lf 38 62 1 1) (.lf 38 62 2 2)) (.nd (.lf 23 69 1 1) (.lf 23 69 2 2))))
  (.nd
  (.nd (.nd (.lf 28 67 5 20) (.lf 38 62 3 6)) (.nd (.lf 1 72 11 110) (.lf 23 69 3 6)))
  (.nd (.nd (.lf 9 72 8 32) (.lf 16 71 1 1)) (.nd (.lf 16 71 2 2) (.lf 38 62 6 12))))))))

private def sqtChunk_40 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 70 1 1) (.lf 20 70 2 2)) (.nd (.lf 16 71 3 6) (.lf 10 72 5 20)))
  (.nd (.nd (.lf 16 71 4 8) (.lf 11 72 1 1)) (.nd (.lf 11 72 2 2) (.lf 20 70 4 8))))
  (.nd
  (.nd (.nd (.lf 16 71 6 12) (.lf 50 53 1 1)) (.nd (.lf 50 53 2 2) (.lf 20 70 6 12)))
  (.nd (.nd (.lf 11 72 4 8) (.lf 45 57 10 40)) (.nd (.lf 33 65 1 1) (.lf 33 65 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 50 53 4 8) (.lf 31 66 1 1)) (.nd (.lf 31 66 2 2) (.lf 33 65 3 6)))
  (.nd (.nd (.lf 50 53 6 12) (.lf 35 64 1 1)) (.nd (.lf 35 64 2 2) (.lf 10 72 10 40))))
  (.nd
  (.nd (.nd (.lf 31 66 4 8) (.lf 33 65 6 12)) (.nd (.lf 35 64 3 6) (.lf 45 57 9 54)))
  (.nd (.nd (.lf 12 72 1 1) (.lf 0 73 1 1)) (.nd (.lf 1 73 1 1) (.lf 1 73 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 35 64 6 12) (.lf 2 73 1 1)) (.nd (.lf 2 73 2 2) (.lf 1 73 3 6)))
  (.nd (.nd (.lf 0 73 4 8) (.lf 24 69 1 1)) (.nd (.lf 3 73 1 1) (.lf 3 73 2 2))))
  (.nd
  (.nd (.nd (.lf 2 73 4 8) (.lf 21 70 1 1)) (.nd (.lf 21 70 2 2) (.lf 3 73 3 6)))
  (.nd (.nd (.lf 24 69 4 8) (.lf 4 73 1 1)) (.nd (.lf 4 73 2 2) (.lf 12 72 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 70 4 8) (.lf 1 73 5 20)) (.nd (.lf 4 73 3 6) (.lf 39 61 11 110)))
  (.nd (.nd (.lf 4 73 4 8) (.lf 13 72 1 1)) (.nd (.lf 5 73 1 1) (.lf 5 73 2 2))))
  (.nd
  (.nd (.nd (.lf 24 69 5 20) (.lf 3 73 5 20)) (.nd (.lf 13 72 3 6) (.lf 5 73 3 6)))
  (.nd (.nd (.lf 13 72 4 8) (.lf 5 73 4 8)) (.nd (.lf 35 64 7 42) (.lf 30 66 18 108)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 42 60 1 1) (.lf 6 73 1 1)) (.nd (.lf 6 73 2 2) (.lf 33 65 9 54)))
  (.nd (.nd (.lf 24 69 8 32) (.lf 42 60 3 6)) (.nd (.lf 6 73 3 6) (.lf 42 60 4 8))))
  (.nd
  (.nd (.nd (.lf 6 73 4 8) (.lf 5 73 5 20)) (.nd (.lf 2 73 7 42) (.lf 42 60 6 12)))
  (.nd (.nd (.lf 6 73 6 12) (.lf 3 73 10 40)) (.nd (.lf 7 73 1 1) (.lf 7 73 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 72 1 1) (.lf 34 65 1 1)) (.nd (.lf 34 65 2 2) (.lf 7 73 3 6)))
  (.nd (.nd (.lf 22 70 1 1) (.lf 22 70 2 2)) (.nd (.lf 25 69 1 1) (.lf 25 69 2 2))))
  (.nd
  (.nd (.nd (.lf 34 65 4 8) (.lf 30 67 1 1)) (.nd (.lf 30 67 2 2) (.lf 25 69 3 6)))
  (.nd (.nd (.lf 36 64 1 1) (.lf 8 73 1 1)) (.nd (.lf 8 73 2 2) (.lf 22 70 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 30 67 4 8) (.lf 36 64 3 6)) (.nd (.lf 8 73 3 6) (.lf 36 64 4 8)))
  (.nd (.nd (.lf 8 73 4 8) (.lf 5 73 12 48)) (.nd (.lf 19 71 1 1) (.lf 19 71 2 2))))
  (.nd
  (.nd (.nd (.lf 8 73 6 12) (.lf 25 69 5 20)) (.nd (.lf 6 73 7 42) (.lf 19 71 3 6)))
  (.nd (.nd (.lf 28 68 1 1) (.lf 15 72 1 1)) (.nd (.lf 9 73 1 1) (.lf 9 73 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 73 5 20) (.lf 38 63 1 1)) (.nd (.lf 38 63 2 2) (.lf 9 73 3 6)))
  (.nd (.nd (.lf 50 54 1 1) (.lf 44 59 1 1)) (.nd (.lf 44 59 2 2) (.lf 28 68 6 12))))
  (.nd
  (.nd (.nd (.lf 38 63 4 8) (.lf 50 54 3 6)) (.nd (.lf 44 59 3 6) (.lf 50 54 4 8)))
  (.nd (.nd (.lf 44 59 4 8) (.lf 22 70 7 42)) (.nd (.lf 49 55 1 1) (.lf 49 55 2 2))))))))

private def sqtChunk_41 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 72 5 20) (.lf 10 73 1 1)) (.nd (.lf 10 73 2 2) (.lf 49 55 3 6)))
  (.nd (.nd (.lf 38 63 5 20) (.lf 49 55 4 8)) (.nd (.lf 10 73 3 6) (.lf 50 54 5 20))))
  (.nd
  (.nd (.nd (.lf 10 73 4 8) (.lf 26 69 1 1)) (.nd (.lf 26 69 2 2) (.lf 28 68 8 32)))
  (.nd (.nd (.lf 16 72 1 1) (.lf 20 71 1 1)) (.nd (.lf 20 71 2 2) (.lf 19 71 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 40 62 1 1) (.lf 33 66 1 1)) (.nd (.lf 33 66 2 2) (.lf 16 72 4 8)))
  (.nd (.nd (.lf 20 71 4 8) (.lf 43 60 1 1)) (.nd (.lf 11 73 1 1) (.lf 11 73 2 2))))
  (.nd
  (.nd (.nd (.lf 33 66 4 8) (.lf 21 69 21 252)) (.nd (.lf 43 60 3 6) (.lf 11 73 3 6)))
  (.nd (.nd (.lf 43 60 4 8) (.lf 11 73 4 8)) (.nd (.lf 47 57 1 1) (.lf 47 57 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 71 5 20) (.lf 11 73 6 12)) (.nd (.lf 15 72 9 54) (.lf 47 57 3 6)))
  (.nd (.nd (.lf 33 66 5 20) (.lf 29 68 1 1)) (.nd (.lf 29 68 2 2) (.lf 49 55 7 42))))
  (.nd
  (.nd (.nd (.lf 43 60 5 20) (.lf 11 73 5 20)) (.nd (.lf 29 68 3 6) (.lf 16 72 8 32)))
  (.nd (.nd (.lf 29 68 4 8) (.lf 12 73 1 1)) (.nd (.lf 12 73 2 2) (.lf 40 62 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 74 1 1) (.lf 1 74 1 1)) (.nd (.lf 1 74 2 2) (.lf 49 55 9 54)))
  (.nd (.nd (.lf 2 74 1 1) (.lf 2 74 2 2)) (.nd (.lf 21 71 1 1) (.lf 21 71 2 2))))
  (.nd
  (.nd (.nd (.lf 1 74 4 8) (.lf 3 74 1 1)) (.nd (.lf 3 74 2 2) (.lf 21 71 3 6)))
  (.nd (.nd (.lf 1 74 6 12) (.lf 21 71 4 8)) (.nd (.lf 27 69 1 1) (.lf 27 69 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 74 1 1) (.lf 4 74 2 2)) (.nd (.lf 20 71 9 54) (.lf 27 69 3 6)))
  (.nd (.nd (.lf 1 74 5 20) (.lf 4 74 3 6)) (.nd (.lf 13 73 1 1) (.lf 13 73 2 2))))
  (.nd
  (.nd (.nd (.lf 4 73 13 156) (.lf 5 74 1 1)) (.nd (.lf 5 74 2 2) (.lf 13 73 3 6)))
  (.nd (.nd (.lf 3 74 5 20) (.lf 13 73 4 8)) (.nd (.lf 45 59 1 1) (.lf 45 59 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 72 1 1) (.lf 18 72 2 2)) (.nd (.lf 15 66 31 930) (.lf 45 59 3 6)))
  (.nd (.nd (.lf 6 74 1 1) (.lf 32 67 1 1)) (.nd (.lf 32 67 2 2) (.lf 18 72 4 8))))
  (.nd
  (.nd (.nd (.lf 3 74 8 32) (.lf 51 54 1 1)) (.nd (.lf 51 54 2 2) (.lf 6 74 4 8)))
  (.nd (.nd (.lf 32 67 4 8) (.lf 36 65 1 1)) (.nd (.lf 36 65 2 2) (.lf 6 74 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 30 68 1 1) (.lf 7 74 1 1)) (.nd (.lf 7 74 2 2) (.lf 18 72 5 20)))
  (.nd (.nd (.lf 36 65 4 8) (.lf 30 68 3 6)) (.nd (.lf 7 74 3 6) (.lf 30 68 4 8))))
  (.nd
  (.nd (.nd (.lf 7 74 4 8) (.lf 4 74 7 42)) (.nd (.lf 3 72 19 342) (.lf 30 68 6 12)))
  (.nd (.nd (.lf 44 60 1 1) (.lf 49 56 1 1)) (.nd (.lf 49 56 2 2) (.lf 13 73 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 74 1 1) (.lf 8 74 2 2)) (.nd (.lf 49 56 3 6) (.lf 44 60 4 8)))
  (.nd (.nd (.lf 49 56 4 8) (.lf 19 72 1 1)) (.nd (.lf 19 72 2 2) (.lf 8 74 4 8))))
  (.nd
  (.nd (.nd (.lf 49 56 6 12) (.lf 18 72 7 42)) (.nd (.lf 19 72 3 6) (.lf 8 74 6 12)))
  (.nd (.nd (.lf 19 72 4 8) (.lf 48 57 1 1)) (.nd (.lf 15 73 1 1) (.lf 15 73 2 2))))))))

private def sqtChunk_42 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 49 56 5 20) (.lf 9 74 1 1)) (.nd (.lf 9 74 2 2) (.lf 15 73 3 6)))
  (.nd (.nd (.lf 48 57 4 8) (.lf 15 73 4 8)) (.nd (.lf 9 74 3 6) (.lf 30 68 10 40))))
  (.nd
  (.nd (.nd (.lf 9 74 4 8) (.lf 15 73 6 12)) (.nd (.lf 7 74 7 42) (.lf 44 60 8 32)))
  (.nd (.nd (.lf 9 74 6 12) (.lf 40 63 1 1)) (.nd (.lf 23 71 1 1) (.lf 23 71 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 48 57 5 20) (.lf 47 58 1 1)) (.nd (.lf 47 58 2 2) (.lf 23 71 3 6)))
  (.nd (.nd (.lf 10 74 1 1) (.lf 10 74 2 2)) (.nd (.lf 33 67 1 1) (.lf 33 67 2 2))))
  (.nd
  (.nd (.nd (.lf 47 58 4 8) (.lf 35 66 1 1)) (.nd (.lf 35 66 2 2) (.lf 33 67 3 6)))
  (.nd (.nd (.lf 20 72 1 1) (.lf 16 73 1 1)) (.nd (.lf 16 73 2 2) (.lf 10 74 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 35 66 4 8) (.lf 20 72 3 6)) (.nd (.lf 16 73 3 6) (.lf 20 72 4 8)))
  (.nd (.nd (.lf 16 73 4 8) (.lf 8 74 9 54)) (.nd (.lf 37 65 1 1) (.lf 37 65 2 2))))
  (.nd
  (.nd (.nd (.lf 16 73 6 12) (.lf 11 74 1 1)) (.nd (.lf 11 74 2 2) (.lf 37 65 3 6)))
  (.nd (.nd (.lf 35 66 5 20) (.lf 37 65 4 8)) (.nd (.lf 29 69 1 1) (.lf 29 69 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 74 4 8) (.lf 37 65 6 12)) (.nd (.lf 48 57 9 54) (.lf 29 69 3 6)))
  (.nd (.nd (.lf 42 62 1 1) (.lf 42 62 2 2)) (.nd (.lf 40 63 7 42) (.lf 23 71 7 42))))
  (.nd
  (.nd (.nd (.lf 35 66 8 32) (.lf 42 62 3 6)) (.nd (.lf 47 58 7 42) (.lf 42 62 4 8)))
  (.nd (.nd (.lf 11 74 5 20) (.lf 24 71 1 1)) (.nd (.lf 17 73 1 1) (.lf 17 73 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 74 1 1) (.lf 12 74 2 2)) (.nd (.lf 24 71 3 6) (.lf 17 73 3 6)))
  (.nd (.nd (.lf 24 71 4 8) (.lf 0 75 1 1)) (.nd (.lf 1 75 1 1) (.lf 1 75 2 2))))
  (.nd
  (.nd (.nd (.lf 24 71 6 12) (.lf 2 75 1 1)) (.nd (.lf 2 75 2 2) (.lf 1 75 3 6)))
  (.nd (.nd (.lf 0 75 4 8) (.lf 1 75 4 8)) (.nd (.lf 3 75 1 1) (.lf 3 75 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 50 56 1 1) (.lf 50 56 2 2)) (.nd (.lf 11 74 7 42) (.lf 3 75 3 6)))
  (.nd (.nd (.lf 2 75 6 12) (.lf 4 75 1 1)) (.nd (.lf 4 75 2 2) (.lf 50 56 4 8))))
  (.nd
  (.nd (.nd (.lf 0 75 5 20) (.lf 13 74 1 1)) (.nd (.lf 13 74 2 2) (.lf 50 56 6 12)))
  (.nd (.nd (.lf 32 68 1 1) (.lf 32 68 2 2)) (.nd (.lf 5 75 1 1) (.lf 5 75 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 36 66 1 1) (.lf 18 73 1 1)) (.nd (.lf 18 73 2 2) (.lf 5 75 3 6)))
  (.nd (.nd (.lf 13 74 6 12) (.lf 44 61 1 1)) (.nd (.lf 44 61 2 2) (.lf 36 66 4 8))))
  (.nd
  (.nd (.nd (.lf 18 73 4 8) (.lf 6 75 1 1)) (.nd (.lf 6 75 2 2) (.lf 36 66 6 12)))
  (.nd (.nd (.lf 44 61 4 8) (.lf 3 75 8 32)) (.nd (.lf 25 71 1 1) (.lf 25 71 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 72 1 1) (.lf 38 65 1 1)) (.nd (.lf 38 65 2 2) (.lf 25 71 3 6)))
  (.nd (.nd (.lf 14 74 1 1) (.lf 14 74 2 2)) (.nd (.lf 7 75 1 1) (.lf 7 75 2 2))))
  (.nd
  (.nd (.nd (.lf 38 65 4 8) (.lf 14 74 3 6)) (.nd (.lf 0 75 9 54) (.lf 7 75 3 6)))
  (.nd (.nd (.lf 6 75 5 20) (.lf 7 75 4 8)) (.nd (.lf 4 75 7 42) (.lf 14 74 6 12))))))))

private def sqtChunk_43 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 70 1 1) (.lf 28 70 2 2)) (.nd (.lf 13 74 7 42) (.lf 22 72 5 20)))
  (.nd (.nd (.lf 38 65 5 20) (.lf 8 75 1 1)) (.nd (.lf 19 73 1 1) (.lf 19 73 2 2))))
  (.nd
  (.nd (.nd (.lf 6 75 8 32) (.lf 43 62 1 1)) (.nd (.lf 43 62 2 2) (.lf 19 73 3 6)))
  (.nd (.nd (.lf 40 64 1 1) (.lf 40 64 2 2)) (.nd (.lf 43 62 3 6) (.lf 22 72 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 43 62 4 8) (.lf 15 74 1 1)) (.nd (.lf 15 74 2 2) (.lf 40 64 4 8)))
  (.nd (.nd (.lf 43 62 6 12) (.lf 7 75 8 32)) (.nd (.lf 9 75 1 1) (.lf 9 75 2 2))))
  (.nd
  (.nd (.nd (.lf 15 74 4 8) (.lf 19 73 5 20)) (.nd (.lf 38 65 7 42) (.lf 9 75 3 6)))
  (.nd (.nd (.lf 43 62 5 20) (.lf 23 72 1 1)) (.nd (.lf 35 67 1 1) (.lf 35 67 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 46 60 1 1) (.lf 26 71 1 1)) (.nd (.lf 26 71 2 2) (.lf 35 67 3 6)))
  (.nd (.nd (.lf 23 72 4 8) (.lf 46 60 3 6)) (.nd (.lf 31 69 1 1) (.lf 31 69 2 2))))
  (.nd
  (.nd (.nd (.lf 26 71 4 8) (.lf 10 75 1 1)) (.nd (.lf 10 75 2 2) (.lf 31 69 3 6)))
  (.nd (.nd (.lf 26 71 6 12) (.lf 20 73 1 1)) (.nd (.lf 20 73 2 2) (.lf 19 73 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 74 1 1) (.lf 42 63 1 1)) (.nd (.lf 42 63 2 2) (.lf 46 60 5 20)))
  (.nd (.nd (.lf 20 73 4 8) (.lf 51 56 1 1)) (.nd (.lf 51 56 2 2) (.lf 16 74 4 8))))
  (.nd
  (.nd (.nd (.lf 42 63 4 8) (.lf 29 70 1 1)) (.nd (.lf 29 70 2 2) (.lf 16 74 6 12)))
  (.nd (.nd (.lf 51 56 4 8) (.lf 35 67 8 32)) (.nd (.lf 11 75 1 1) (.lf 11 75 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 29 70 4 8) (.lf 50 57 1 1)) (.nd (.lf 50 57 2 2) (.lf 11 75 3 6)))
  (.nd (.nd (.lf 42 63 5 20) (.lf 11 75 4 8)) (.nd (.lf 50 57 3 6) (.lf 35 67 7 42))))
  (.nd
  (.nd (.nd (.lf 50 57 4 8) (.lf 11 75 6 12)) (.nd (.lf 26 71 7 42) (.lf 9 75 9 54)))
  (.nd (.nd (.lf 24 72 1 1) (.lf 24 72 2 2)) (.nd (.lf 18 73 11 110) (.lf 31 69 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 42 63 8 32) (.lf 17 74 1 1)) (.nd (.lf 17 74 2 2) (.lf 24 72 4 8)))
  (.nd (.nd (.lf 50 57 5 20) (.lf 12 75 1 1)) (.nd (.lf 21 73 1 1) (.lf 21 73 2 2))))
  (.nd
  (.nd (.nd (.lf 17 74 4 8) (.lf 16 74 7 42)) (.nd (.lf 12 75 3 6) (.lf 21 73 3 6)))
  (.nd (.nd (.lf 0 76 1 1) (.lf 1 76 1 1)) (.nd (.lf 1 76 2 2) (.lf 24 72 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 76 1 1) (.lf 2 76 2 2)) (.nd (.lf 1 76 3 6) (.lf 0 76 4 8)))
  (.nd (.nd (.lf 1 76 4 8) (.lf 3 76 1 1)) (.nd (.lf 3 76 2 2) (.lf 2 76 4 8))))
  (.nd
  (.nd (.nd (.lf 12 75 5 20) (.lf 21 73 5 20)) (.nd (.lf 3 76 3 6) (.lf 2 76 6 12)))
  (.nd (.nd (.lf 4 76 1 1) (.lf 4 76 2 2)) (.nd (.lf 13 75 1 1) (.lf 13 75 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 1 76 5 20) (.lf 4 76 3 6)) (.nd (.lf 8 75 11 110) (.lf 13 75 3 6)))
  (.nd (.nd (.lf 18 74 1 1) (.lf 5 76 1 1)) (.nd (.lf 5 76 2 2) (.lf 4 76 6 12))))
  (.nd
  (.nd (.nd (.lf 3 76 5 20) (.lf 18 74 3 6)) (.nd (.lf 5 76 3 6) (.lf 18 74 4 8)))
  (.nd (.nd (.lf 5 76 4 8) (.lf 25 72 1 1)) (.nd (.lf 25 72 2 2) (.lf 4 76 5 20))))))))

private def sqtChunk_44 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 76 1 1) (.lf 22 73 1 1)) (.nd (.lf 22 73 2 2) (.lf 0 76 10 40)))
  (.nd (.nd (.lf 25 72 4 8) (.lf 6 76 3 6)) (.nd (.lf 43 63 1 1) (.lf 43 63 2 2))))
  (.nd
  (.nd (.nd (.lf 22 73 4 8) (.lf 14 75 1 1)) (.nd (.lf 14 75 2 2) (.lf 43 63 3 6)))
  (.nd (.nd (.lf 22 73 6 12) (.lf 7 76 1 1)) (.nd (.lf 7 76 2 2) (.lf 2 76 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 75 4 8) (.lf 43 63 6 12)) (.nd (.lf 7 76 3 6) (.lf 6 76 5 20)))
  (.nd (.nd (.lf 54 54 1 1) (.lf 54 54 2 2)) (.nd (.lf 53 55 1 1) (.lf 53 55 2 2))))
  (.nd
  (.nd (.nd (.lf 7 76 6 12) (.lf 19 74 1 1)) (.nd (.lf 19 74 2 2) (.lf 53 55 3 6)))
  (.nd (.nd (.lf 8 76 1 1) (.lf 8 76 2 2)) (.nd (.lf 19 74 3 6) (.lf 54 54 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 74 4 8) (.lf 8 76 3 6)) (.nd (.lf 51 56 11 110) (.lf 8 76 4 8)))
  (.nd (.nd (.lf 19 74 6 12) (.lf 35 68 1 1)) (.nd (.lf 15 75 1 1) (.lf 15 75 2 2))))
  (.nd
  (.nd (.nd (.lf 14 75 8 32) (.lf 53 55 5 20)) (.nd (.lf 35 68 3 6) (.lf 15 75 3 6)))
  (.nd (.nd (.lf 35 68 4 8) (.lf 9 76 1 1)) (.nd (.lf 23 73 1 1) (.lf 23 73 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 72 1 1) (.lf 31 70 1 1)) (.nd (.lf 31 70 2 2) (.lf 23 73 3 6)))
  (.nd (.nd (.lf 50 58 1 1) (.lf 50 58 2 2)) (.nd (.lf 31 70 3 6) (.lf 26 72 4 8))))
  (.nd
  (.nd (.nd (.lf 31 70 4 8) (.lf 45 62 1 1)) (.nd (.lf 45 62 2 2) (.lf 50 58 4 8)))
  (.nd (.nd (.lf 31 70 6 12) (.lf 54 54 7 42)) (.nd (.lf 45 62 3 6) (.lf 50 58 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 76 1 1) (.lf 39 66 1 1)) (.nd (.lf 39 66 2 2) (.lf 26 72 5 20)))
  (.nd (.nd (.lf 31 70 5 20) (.lf 16 75 1 1)) (.nd (.lf 29 71 1 1) (.lf 29 71 2 2))))
  (.nd
  (.nd (.nd (.lf 39 66 4 8) (.lf 54 54 9 54)) (.nd (.lf 16 75 3 6) (.lf 29 71 3 6)))
  (.nd (.nd (.lf 16 75 4 8) (.lf 29 71 4 8)) (.nd (.lf 35 68 7 42) (.lf 15 75 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 75 6 12) (.lf 29 71 6 12)) (.nd (.lf 3 76 11 110) (.lf 10 76 5 20)))
  (.nd (.nd (.lf 39 66 5 20) (.lf 11 76 1 1)) (.nd (.lf 11 76 2 2) (.lf 23 73 7 42))))
  (.nd
  (.nd (.nd (.lf 16 75 5 20) (.lf 29 71 5 20)) (.nd (.lf 11 76 3 6) (.lf 15 75 9 54)))
  (.nd (.nd (.lf 48 60 1 1) (.lf 24 73 1 1)) (.nd (.lf 41 65 1 1) (.lf 41 65 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 76 6 12) (.lf 48 60 3 6)) (.nd (.lf 24 73 3 6) (.lf 41 65 3 6)))
  (.nd (.nd (.lf 24 73 4 8) (.lf 27 72 1 1)) (.nd (.lf 17 75 1 1) (.lf 17 75 2 2))))
  (.nd
  (.nd (.nd (.lf 11 76 5 20) (.lf 21 74 1 1)) (.nd (.lf 21 74 2 2) (.lf 17 75 3 6)))
  (.nd (.nd (.lf 12 76 1 1) (.lf 12 76 2 2)) (.nd (.lf 21 74 3 6) (.lf 48 60 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 70 1 1) (.lf 32 70 2 2)) (.nd (.lf 16 73 19 342) (.lf 12 76 4 8)))
  (.nd (.nd (.lf 21 74 6 12) (.lf 0 77 1 1)) (.nd (.lf 1 77 1 1) (.lf 1 77 2 2))))
  (.nd
  (.nd (.nd (.lf 27 72 5 20) (.lf 2 77 1 1)) (.nd (.lf 2 77 2 2) (.lf 1 77 3 6)))
  (.nd (.nd (.lf 0 77 4 8) (.lf 1 77 4 8)) (.nd (.lf 3 77 1 1) (.lf 3 77 2 2))))))))

private def sqtChunk_45 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 77 4 8) (.lf 30 71 1 1)) (.nd (.lf 30 71 2 2) (.lf 3 77 3 6)))
  (.nd (.nd (.lf 2 77 6 12) (.lf 4 77 1 1)) (.nd (.lf 4 77 2 2) (.lf 41 65 7 42))))
  (.nd
  (.nd (.nd (.lf 30 71 4 8) (.lf 18 75 1 1)) (.nd (.lf 18 75 2 2) (.lf 12 76 8 32)))
  (.nd (.nd (.lf 4 77 4 8) (.lf 52 57 1 1)) (.nd (.lf 5 77 1 1) (.lf 5 77 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 40 66 1 1) (.lf 40 66 2 2)) (.nd (.lf 52 57 3 6) (.lf 5 77 3 6)))
  (.nd (.nd (.lf 22 74 1 1) (.lf 22 74 2 2)) (.nd (.lf 1 74 27 486) (.lf 40 66 4 8))))
  (.nd
  (.nd (.nd (.lf 4 77 5 20) (.lf 6 77 1 1)) (.nd (.lf 6 77 2 2) (.lf 22 74 4 8)))
  (.nd (.nd (.lf 28 72 1 1) (.lf 28 72 2 2)) (.nd (.lf 6 77 3 6) (.lf 22 74 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 76 1 1) (.lf 14 76 2 2)) (.nd (.lf 2 77 7 42) (.lf 28 72 4 8)))
  (.nd (.nd (.lf 6 77 6 12) (.lf 14 76 3 6)) (.nd (.lf 7 77 1 1) (.lf 7 77 2 2))))
  (.nd
  (.nd (.nd (.lf 18 75 8 32) (.lf 50 59 1 1)) (.nd (.lf 50 59 2 2) (.lf 7 77 3 6)))
  (.nd (.nd (.lf 6 77 5 20) (.lf 7 77 4 8)) (.nd (.lf 19 75 1 1) (.lf 19 75 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 50 59 4 8) (.lf 33 70 1 1)) (.nd (.lf 33 70 2 2) (.lf 19 75 3 6)))
  (.nd (.nd (.lf 50 59 6 12) (.lf 8 77 1 1)) (.nd (.lf 45 63 1 1) (.lf 45 63 2 2))))
  (.nd
  (.nd (.nd (.lf 33 70 4 8) (.lf 7 77 5 20)) (.nd (.lf 8 77 3 6) (.lf 45 63 3 6)))
  (.nd (.nd (.lf 8 77 4 8) (.lf 15 76 1 1)) (.nd (.lf 31 71 1 1) (.lf 31 71 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 8 77 6 12) (.lf 23 74 1 1)) (.nd (.lf 23 74 2 2) (.lf 31 71 3 6)))
  (.nd (.nd (.lf 15 76 4 8) (.lf 31 71 4 8)) (.nd (.lf 9 77 1 1) (.lf 9 77 2 2))))
  (.nd
  (.nd (.nd (.lf 23 74 4 8) (.lf 45 63 5 20)) (.nd (.lf 24 73 11 110) (.lf 9 77 3 6)))
  (.nd (.nd (.lf 23 74 6 12) (.lf 9 77 4 8)) (.nd (.lf 6 77 9 54) (.lf 7 77 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 76 5 20) (.lf 31 71 5 20)) (.nd (.lf 50 59 7 42) (.lf 17 75 11 110)))
  (.nd (.nd (.lf 23 74 5 20) (.lf 20 75 1 1)) (.nd (.lf 20 75 2 2) (.lf 19 75 7 42))))
  (.nd
  (.nd (.nd (.lf 33 70 10 40) (.lf 10 77 1 1)) (.nd (.lf 10 77 2 2) (.lf 7 77 9 54)))
  (.nd (.nd (.lf 16 76 1 1) (.lf 16 76 2 2)) (.nd (.lf 10 77 3 6) (.lf 45 63 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 77 4 8) (.lf 41 66 1 1)) (.nd (.lf 41 66 2 2) (.lf 16 76 4 8)))
  (.nd (.nd (.lf 10 77 6 12) (.lf 9 77 8 32)) (.nd (.lf 41 66 3 6) (.lf 16 76 6 12))))
  (.nd
  (.nd (.nd (.lf 41 66 4 8) (.lf 3 77 18 108)) (.nd (.lf 23 74 7 42) (.lf 45 63 9 54)))
  (.nd (.nd (.lf 10 77 5 20) (.lf 9 77 10 40)) (.nd (.lf 11 77 1 1) (.lf 11 77 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 74 1 1) (.lf 47 62 1 1)) (.nd (.lf 47 62 2 2) (.lf 11 77 3 6)))
  (.nd (.nd (.lf 34 70 1 1) (.lf 36 69 1 1)) (.nd (.lf 27 73 1 1) (.lf 27 73 2 2))))
  (.nd
  (.nd (.nd (.lf 47 62 4 8) (.lf 34 70 3 6)) (.nd (.lf 36 69 3 6) (.lf 27 73 3 6)))
  (.nd (.nd (.lf 36 69 4 8) (.lf 17 76 1 1)) (.nd (.lf 21 75 1 1) (.lf 21 75 2 2))))))))

private def sqtChunk_46 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 38 68 1 1) (.lf 38 68 2 2)) (.nd (.lf 17 76 3 6) (.lf 21 75 3 6)))
  (.nd (.nd (.lf 17 76 4 8) (.lf 12 77 1 1)) (.nd (.lf 43 65 1 1) (.lf 43 65 2 2))))
  (.nd
  (.nd (.nd (.lf 36 69 5 20) (.lf 27 73 5 20)) (.nd (.lf 12 77 3 6) (.lf 43 65 3 6)))
  (.nd (.nd (.lf 12 77 4 8) (.lf 43 65 4 8)) (.nd (.lf 51 59 1 1) (.lf 51 59 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 78 1 1) (.lf 1 78 1 1)) (.nd (.lf 1 78 2 2) (.lf 51 59 3 6)))
  (.nd (.nd (.lf 2 78 1 1) (.lf 40 67 1 1)) (.nd (.lf 40 67 2 2) (.lf 0 78 4 8))))
  (.nd
  (.nd (.nd (.lf 1 78 4 8) (.lf 3 78 1 1)) (.nd (.lf 3 78 2 2) (.lf 2 78 4 8)))
  (.nd (.nd (.lf 40 67 4 8) (.lf 34 70 7 42)) (.nd (.lf 13 77 1 1) (.lf 13 77 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 78 1 1) (.lf 25 74 1 1)) (.nd (.lf 25 74 2 2) (.lf 13 77 3 6)))
  (.nd (.nd (.lf 1 78 5 20) (.lf 4 78 3 6)) (.nd (.lf 25 74 3 6) (.lf 4 78 4 8))))
  (.nd
  (.nd (.nd (.lf 25 74 4 8) (.lf 5 78 1 1)) (.nd (.lf 5 78 2 2) (.lf 4 78 6 12)))
  (.nd (.nd (.lf 3 78 5 20) (.lf 28 73 1 1)) (.nd (.lf 28 73 2 2) (.lf 43 65 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 78 4 8) (.lf 13 77 5 20)) (.nd (.lf 28 73 3 6) (.lf 4 78 5 20)))
  (.nd (.nd (.lf 6 78 1 1) (.lf 45 64 1 1)) (.nd (.lf 49 61 1 1) (.lf 49 61 2 2))))
  (.nd
  (.nd (.nd (.lf 28 73 6 12) (.lf 14 77 1 1)) (.nd (.lf 14 77 2 2) (.lf 49 61 3 6)))
  (.nd (.nd (.lf 45 64 4 8) (.lf 49 61 4 8)) (.nd (.lf 33 71 1 1) (.lf 33 71 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 77 4 8) (.lf 7 78 1 1)) (.nd (.lf 7 78 2 2) (.lf 33 71 3 6)))
  (.nd (.nd (.lf 14 77 6 12) (.lf 19 76 1 1)) (.nd (.lf 19 76 2 2) (.lf 6 78 5 20))))
  (.nd
  (.nd (.nd (.lf 7 78 4 8) (.lf 49 61 5 20)) (.nd (.lf 19 76 3 6) (.lf 32 70 22 220)))
  (.nd (.nd (.lf 19 76 4 8) (.lf 31 72 1 1)) (.nd (.lf 31 72 2 2) (.lf 4 78 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 78 1 1) (.lf 8 78 2 2)) (.nd (.lf 31 72 3 6) (.lf 6 78 8 32)))
  (.nd (.nd (.lf 26 74 1 1) (.lf 26 74 2 2)) (.nd (.lf 15 77 1 1) (.lf 15 77 2 2))))
  (.nd
  (.nd (.nd (.lf 19 76 5 20) (.lf 26 74 3 6)) (.nd (.lf 18 73 23 506) (.lf 15 77 3 6)))
  (.nd (.nd (.lf 45 64 10 40) (.lf 44 65 1 1)) (.nd (.lf 44 65 2 2) (.lf 26 74 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 31 72 5 20) (.lf 9 78 1 1)) (.nd (.lf 9 78 2 2) (.lf 8 78 5 20)))
  (.nd (.nd (.lf 44 65 4 8) (.lf 33 71 10 40)) (.nd (.lf 29 73 1 1) (.lf 29 73 2 2))))
  (.nd
  (.nd (.nd (.lf 9 78 4 8) (.lf 53 58 1 1)) (.nd (.lf 53 58 2 2) (.lf 29 73 3 6)))
  (.nd (.nd (.lf 20 76 1 1) (.lf 20 76 2 2)) (.nd (.lf 47 63 1 1) (.lf 47 63 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 53 58 4 8) (.lf 20 76 3 6)) (.nd (.lf 12 77 11 110) (.lf 47 63 3 6)))
  (.nd (.nd (.lf 10 78 1 1) (.lf 16 77 1 1)) (.nd (.lf 16 77 2 2) (.lf 20 76 6 12))))
  (.nd
  (.nd (.nd (.lf 21 74 17 272) (.lf 10 78 3 6)) (.nd (.lf 16 77 3 6) (.lf 10 78 4 8)))
  (.nd (.nd (.lf 16 77 4 8) (.lf 26 74 7 42)) (.nd (.lf 1 78 11 110) (.lf 20 76 5 20))))))))

private def sqtChunk_47 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 36 70 1 1) (.lf 34 71 1 1)) (.nd (.lf 34 71 2 2) (.lf 26 74 12 48)))
  (.nd (.nd (.lf 44 65 10 40) (.lf 24 75 1 1)) (.nd (.lf 24 75 2 2) (.lf 36 70 4 8))))
  (.nd
  (.nd (.nd (.lf 34 71 4 8) (.lf 11 78 1 1)) (.nd (.lf 11 78 2 2) (.lf 36 70 6 12)))
  (.nd (.nd (.lf 32 72 1 1) (.lf 32 72 2 2)) (.nd (.lf 11 78 3 6) (.lf 29 73 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 46 64 1 1) (.lf 46 64 2 2)) (.nd (.lf 53 58 7 42) (.lf 32 72 4 8)))
  (.nd (.nd (.lf 34 71 5 20) (.lf 21 76 1 1)) (.nd (.lf 17 77 1 1) (.lf 17 77 2 2))))
  (.nd
  (.nd (.nd (.lf 24 75 5 20) (.lf 50 61 1 1)) (.nd (.lf 50 61 2 2) (.lf 17 77 3 6)))
  (.nd (.nd (.lf 40 68 1 1) (.lf 40 68 2 2)) (.nd (.lf 50 61 3 6) (.lf 32 72 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 78 1 1) (.lf 30 73 1 1)) (.nd (.lf 30 73 2 2) (.lf 40 68 4 8)))
  (.nd (.nd (.lf 50 61 6 12) (.lf 12 78 3 6)) (.nd (.lf 30 73 3 6) (.lf 12 78 4 8))))
  (.nd
  (.nd (.nd (.lf 30 73 4 8) (.lf 17 77 5 20)) (.nd (.lf 34 71 7 42) (.lf 12 78 6 12)))
  (.nd (.nd (.lf 50 61 5 20) (.lf 0 79 1 1)) (.nd (.lf 1 79 1 1) (.lf 1 79 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 78 10 40) (.lf 2 79 1 1)) (.nd (.lf 2 79 2 2) (.lf 1 79 3 6)))
  (.nd (.nd (.lf 0 79 4 8) (.lf 1 79 4 8)) (.nd (.lf 3 79 1 1) (.lf 3 79 2 2))))
  (.nd
  (.nd (.nd (.lf 2 79 4 8) (.lf 13 78 1 1)) (.nd (.lf 13 78 2 2) (.lf 3 79 3 6)))
  (.nd (.nd (.lf 2 79 6 12) (.lf 4 79 1 1)) (.nd (.lf 4 79 2 2) (.lf 17 77 7 42)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 76 1 1) (.lf 22 76 2 2)) (.nd (.lf 4 79 3 6) (.lf 40 68 10 40)))
  (.nd (.nd (.lf 4 79 4 8) (.lf 22 76 3 6)) (.nd (.lf 5 79 1 1) (.lf 5 79 2 2))))
  (.nd
  (.nd (.nd (.lf 4 79 6 12) (.lf 37 70 1 1)) (.nd (.lf 37 70 2 2) (.lf 5 79 3 6)))
  (.nd (.nd (.lf 56 56 1 1) (.lf 33 72 1 1)) (.nd (.lf 55 57 1 1) (.lf 55 57 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 37 70 4 8) (.lf 6 79 1 1)) (.nd (.lf 6 79 2 2) (.lf 55 57 3 6)))
  (.nd (.nd (.lf 14 78 1 1) (.lf 14 78 2 2)) (.nd (.lf 39 69 1 1) (.lf 39 69 2 2))))
  (.nd
  (.nd (.nd (.lf 6 79 4 8) (.lf 14 78 3 6)) (.nd (.lf 2 79 7 42) (.lf 39 69 3 6)))
  (.nd (.nd (.lf 37 70 5 20) (.lf 39 69 4 8)) (.nd (.lf 7 79 1 1) (.lf 7 79 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 44 66 1 1) (.lf 44 66 2 2)) (.nd (.lf 13 78 7 42) (.lf 7 79 3 6)))
  (.nd (.nd (.lf 6 79 5 20) (.lf 44 66 3 6)) (.nd (.lf 4 79 7 42) (.lf 44 66 4 8))))
  (.nd
  (.nd (.nd (.lf 37 70 8 32) (.lf 26 75 1 1)) (.nd (.lf 26 75 2 2) (.lf 44 66 6 12)))
  (.nd (.nd (.lf 52 60 1 1) (.lf 8 79 1 1)) (.nd (.lf 8 79 2 2) (.lf 5 79 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 75 4 8) (.lf 15 78 1 1)) (.nd (.lf 15 78 2 2) (.lf 52 60 4 8)))
  (.nd (.nd (.lf 8 79 4 8) (.lf 56 56 7 42)) (.nd (.lf 15 78 3 6) (.lf 52 60 6 12))))
  (.nd
  (.nd (.nd (.lf 15 78 4 8) (.lf 29 74 1 1)) (.nd (.lf 29 74 2 2) (.lf 5 79 9 54)))
  (.nd (.nd (.lf 26 75 5 20) (.lf 14 78 7 42)) (.nd (.lf 9 79 1 1) (.lf 9 79 2 2))))))))

private def sqtChunk_48 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 29 74 4 8) (.lf 56 56 9 54)) (.nd (.lf 33 72 9 54) (.lf 9 79 3 6)))
  (.nd (.nd (.lf 15 78 5 20) (.lf 20 77 1 1)) (.nd (.lf 20 77 2 2) (.lf 7 79 7 42))))
  (.nd
  (.nd (.nd (.lf 26 75 8 32) (.lf 9 79 6 12)) (.nd (.lf 20 77 3 6) (.lf 52 60 8 32)))
  (.nd (.nd (.lf 20 77 4 8) (.lf 36 71 1 1)) (.nd (.lf 43 67 1 1) (.lf 43 67 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 78 1 1) (.lf 10 79 1 1)) (.nd (.lf 10 79 2 2) (.lf 43 67 3 6)))
  (.nd (.nd (.lf 38 70 1 1) (.lf 38 70 2 2)) (.nd (.lf 10 79 3 6) (.lf 16 78 4 8))))
  (.nd
  (.nd (.nd (.lf 10 79 4 8) (.lf 38 70 3 6)) (.nd (.lf 15 78 7 42) (.lf 38 70 4 8)))
  (.nd (.nd (.lf 24 76 1 1) (.lf 32 73 1 1)) (.nd (.lf 27 75 1 1) (.lf 27 75 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 36 71 5 20) (.lf 24 76 3 6)) (.nd (.lf 32 73 3 6) (.lf 27 75 3 6)))
  (.nd (.nd (.lf 32 73 4 8) (.lf 40 69 1 1)) (.nd (.lf 11 79 1 1) (.lf 11 79 2 2))))
  (.nd
  (.nd (.nd (.lf 32 73 6 12) (.lf 27 75 6 12)) (.nd (.lf 40 69 3 6) (.lf 11 79 3 6)))
  (.nd (.nd (.lf 40 69 4 8) (.lf 11 79 4 8)) (.nd (.lf 21 77 1 1) (.lf 21 77 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 73 5 20) (.lf 17 78 1 1)) (.nd (.lf 17 78 2 2) (.lf 21 77 3 6)))
  (.nd (.nd (.lf 30 74 1 1) (.lf 30 74 2 2)) (.nd (.lf 17 78 3 6) (.lf 43 67 7 42))))
  (.nd
  (.nd (.nd (.lf 17 78 4 8) (.lf 45 66 1 1)) (.nd (.lf 45 66 2 2) (.lf 30 74 4 8)))
  (.nd (.nd (.lf 17 78 6 12) (.lf 12 79 1 1)) (.nd (.lf 12 79 2 2) (.lf 30 74 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 42 68 1 1) (.lf 55 58 1 1)) (.nd (.lf 55 58 2 2) (.lf 43 67 9 54)))
  (.nd (.nd (.lf 12 79 4 8) (.lf 42 68 3 6)) (.nd (.lf 55 58 3 6) (.lf 42 68 4 8))))
  (.nd
  (.nd (.nd (.lf 55 58 4 8) (.lf 54 59 1 1)) (.nd (.lf 54 59 2 2) (.lf 42 68 6 12)))
  (.nd (.nd (.lf 0 80 1 1) (.lf 1 80 1 1)) (.nd (.lf 1 80 2 2) (.lf 11 79 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 80 1 1) (.lf 2 80 2 2)) (.nd (.lf 1 80 3 6) (.lf 0 80 4 8)))
  (.nd (.nd (.lf 18 78 1 1) (.lf 3 80 1 1)) (.nd (.lf 13 79 1 1) (.lf 13 79 2 2))))
  (.nd
  (.nd (.nd (.lf 1 80 6 12) (.lf 22 77 1 1)) (.nd (.lf 22 77 2 2) (.lf 13 79 3 6)))
  (.nd (.nd (.lf 4 80 1 1) (.lf 4 80 2 2)) (.nd (.lf 33 73 1 1) (.lf 33 73 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 77 4 8) (.lf 39 70 1 1)) (.nd (.lf 39 70 2 2) (.lf 33 73 3 6)))
  (.nd (.nd (.lf 22 77 6 12) (.lf 5 80 1 1)) (.nd (.lf 5 80 2 2) (.lf 18 78 5 20))))
  (.nd
  (.nd (.nd (.lf 39 70 4 8) (.lf 13 79 5 20)) (.nd (.lf 5 80 3 6) (.lf 0 80 8 32)))
  (.nd (.nd (.lf 5 80 4 8) (.lf 55 57 20 160)) (.nd (.lf 47 65 1 1) (.lf 47 65 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 80 1 1) (.lf 14 79 1 1)) (.nd (.lf 14 79 2 2) (.lf 47 65 3 6)))
  (.nd (.nd (.lf 39 70 5 20) (.lf 6 80 3 6)) (.nd (.lf 41 69 1 1) (.lf 41 69 2 2))))
  (.nd
  (.nd (.nd (.lf 14 79 4 8) (.lf 19 78 1 1)) (.nd (.lf 19 78 2 2) (.lf 41 69 3 6)))
  (.nd (.nd (.lf 14 79 6 12) (.lf 7 80 1 1)) (.nd (.lf 7 80 2 2) (.lf 13 79 7 42))))))))

private def sqtChunk_49 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 26 76 1 1) (.lf 26 76 2 2)) (.nd (.lf 7 80 3 6) (.lf 6 80 5 20)))
  (.nd (.nd (.lf 7 80 4 8) (.lf 26 76 3 6)) (.nd (.lf 23 77 1 1) (.lf 23 77 2 2))))
  (.nd
  (.nd (.nd (.lf 7 80 6 12) (.lf 41 69 5 20)) (.nd (.lf 39 70 7 42) (.lf 23 77 3 6)))
  (.nd (.nd (.lf 8 80 1 1) (.lf 8 80 2 2)) (.nd (.lf 15 79 1 1) (.lf 15 79 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 7 80 5 20) (.lf 50 63 1 1)) (.nd (.lf 50 63 2 2) (.lf 15 79 3 6)))
  (.nd (.nd (.lf 46 66 1 1) (.lf 43 68 1 1)) (.nd (.lf 43 68 2 2) (.lf 8 80 6 12))))
  (.nd
  (.nd (.nd (.lf 50 63 4 8) (.lf 46 66 3 6)) (.nd (.lf 43 68 3 6) (.lf 46 66 4 8)))
  (.nd (.nd (.lf 36 72 1 1) (.lf 9 80 1 1)) (.nd (.lf 9 80 2 2) (.lf 8 80 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 78 1 1) (.lf 34 73 1 1)) (.nd (.lf 34 73 2 2) (.lf 36 72 4 8)))
  (.nd (.nd (.lf 9 80 4 8) (.lf 20 78 3 6)) (.nd (.lf 34 73 3 6) (.lf 20 78 4 8))))
  (.nd
  (.nd (.nd (.lf 34 73 4 8) (.lf 26 76 7 42)) (.nd (.lf 12 79 11 110) (.lf 20 78 6 12)))
  (.nd (.nd (.lf 34 73 6 12) (.lf 16 79 1 1)) (.nd (.lf 57 57 1 1) (.lf 57 57 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 80 1 1) (.lf 10 80 2 2)) (.nd (.lf 16 79 3 6) (.lf 57 57 3 6)))
  (.nd (.nd (.lf 16 79 4 8) (.lf 24 77 1 1)) (.nd (.lf 55 59 1 1) (.lf 55 59 2 2))))
  (.nd
  (.nd (.nd (.lf 16 79 6 12) (.lf 57 57 6 12)) (.nd (.lf 24 77 3 6) (.lf 55 59 3 6)))
  (.nd (.nd (.lf 24 77 4 8) (.lf 55 59 4 8)) (.nd (.lf 45 67 1 1) (.lf 45 67 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 54 60 1 1) (.lf 54 60 2 2)) (.nd (.lf 3 80 11 110) (.lf 45 67 3 6)))
  (.nd (.nd (.lf 9 80 10 40) (.lf 11 80 1 1)) (.nd (.lf 11 80 2 2) (.lf 54 60 4 8))))
  (.nd
  (.nd (.nd (.lf 24 77 5 20) (.lf 21 78 1 1)) (.nd (.lf 21 78 2 2) (.lf 54 60 6 12)))
  (.nd (.nd (.lf 11 80 4 8) (.lf 48 65 1 1)) (.nd (.lf 17 79 1 1) (.lf 17 79 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 78 4 8) (.lf 45 67 5 20)) (.nd (.lf 48 65 3 6) (.lf 17 79 3 6)))
  (.nd (.nd (.lf 48 65 4 8) (.lf 17 79 4 8)) (.nd (.lf 16 79 7 42) (.lf 57 57 7 42))))
  (.nd
  (.nd (.nd (.lf 11 80 5 20) (.lf 17 79 6 12)) (.nd (.lf 24 75 19 342) (.lf 47 65 11 110)))
  (.nd (.nd (.lf 12 80 1 1) (.lf 12 80 2 2)) (.nd (.lf 24 77 7 42) (.lf 55 59 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 52 62 1 1) (.lf 52 62 2 2)) (.nd (.lf 16 79 9 54) (.lf 12 80 4 8)))
  (.nd (.nd (.lf 11 80 8 32) (.lf 37 72 1 1)) (.nd (.lf 25 77 1 1) (.lf 25 77 2 2))))
  (.nd
  (.nd (.nd (.lf 21 78 8 32) (.lf 54 60 7 42)) (.nd (.lf 37 72 3 6) (.lf 25 77 3 6)))
  (.nd (.nd (.lf 28 76 1 1) (.lf 0 81 1 1)) (.nd (.lf 1 81 1 1) (.lf 1 81 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 37 72 6 12) (.lf 2 81 1 1)) (.nd (.lf 2 81 2 2) (.lf 1 81 3 6)))
  (.nd (.nd (.lf 22 78 1 1) (.lf 13 80 1 1)) (.nd (.lf 3 81 1 1) (.lf 3 81 2 2))))
  (.nd
  (.nd (.nd (.lf 2 81 4 8) (.lf 22 78 3 6)) (.nd (.lf 13 80 3 6) (.lf 3 81 3 6)))
  (.nd (.nd (.lf 13 80 4 8) (.lf 4 81 1 1)) (.nd (.lf 4 81 2 2) (.lf 28 76 5 20))))))))

private def sqtChunk_50 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 0 81 5 20) (.lf 41 70 1 1)) (.nd (.lf 41 70 2 2) (.lf 17 79 9 54)))
  (.nd (.nd (.lf 4 81 4 8) (.lf 12 80 7 42)) (.nd (.lf 5 81 1 1) (.lf 5 81 2 2))))
  (.nd
  (.nd (.nd (.lf 41 70 4 8) (.lf 3 81 5 20)) (.nd (.lf 9 80 11 110) (.lf 5 81 3 6)))
  (.nd (.nd (.lf 41 70 6 12) (.lf 5 81 4 8)) (.nd (.lf 37 72 7 42) (.lf 25 77 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 80 1 1) (.lf 6 81 1 1)) (.nd (.lf 6 81 2 2) (.lf 22 78 8 32)))
  (.nd (.nd (.lf 41 70 5 20) (.lf 14 80 3 6)) (.nd (.lf 19 79 1 1) (.lf 19 79 2 2))))
  (.nd
  (.nd (.nd (.lf 6 81 4 8) (.lf 26 77 1 1)) (.nd (.lf 26 77 2 2) (.lf 19 79 3 6)))
  (.nd (.nd (.lf 6 81 6 12) (.lf 19 79 4 8)) (.nd (.lf 7 81 1 1) (.lf 7 81 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 26 77 4 8) (.lf 23 78 1 1)) (.nd (.lf 23 78 2 2) (.lf 7 81 3 6)))
  (.nd (.nd (.lf 6 81 5 20) (.lf 29 76 1 1)) (.nd (.lf 29 76 2 2) (.lf 8 80 13 156))))
  (.nd
  (.nd (.nd (.lf 23 78 4 8) (.lf 19 79 5 20)) (.nd (.lf 29 76 3 6) (.lf 3 81 9 54)))
  (.nd (.nd (.lf 29 76 4 8) (.lf 8 81 1 1)) (.nd (.lf 49 65 1 1) (.lf 49 65 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 38 72 1 1) (.lf 38 72 2 2)) (.nd (.lf 8 81 3 6) (.lf 49 65 3 6)))
  (.nd (.nd (.lf 34 74 1 1) (.lf 34 74 2 2)) (.nd (.lf 41 70 9 54) (.lf 38 72 4 8))))
  (.nd
  (.nd (.nd (.lf 29 76 5 20) (.lf 54 61 1 1)) (.nd (.lf 54 61 2 2) (.lf 34 74 4 8)))
  (.nd (.nd (.lf 34 73 13 156) (.lf 20 79 1 1)) (.nd (.lf 9 81 1 1) (.lf 9 81 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 54 61 4 8) (.lf 49 65 5 20)) (.nd (.lf 20 79 3 6) (.lf 9 81 3 6)))
  (.nd (.nd (.lf 20 79 4 8) (.lf 32 75 1 1)) (.nd (.lf 32 75 2 2) (.lf 34 74 5 20))))
  (.nd
  (.nd (.nd (.lf 20 79 6 12) (.lf 53 62 1 1)) (.nd (.lf 53 62 2 2) (.lf 19 79 9 54)))
  (.nd (.nd (.lf 16 80 1 1) (.lf 16 80 2 2)) (.nd (.lf 27 77 1 1) (.lf 27 77 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 78 1 1) (.lf 10 81 1 1)) (.nd (.lf 10 81 2 2) (.lf 27 77 3 6)))
  (.nd (.nd (.lf 42 70 1 1) (.lf 42 70 2 2)) (.nd (.lf 10 81 3 6) (.lf 24 78 4 8))))
  (.nd
  (.nd (.nd (.lf 10 81 4 8) (.lf 42 70 3 6)) (.nd (.lf 29 76 9 54) (.lf 42 70 4 8)))
  (.nd (.nd (.lf 53 62 5 20) (.lf 52 63 1 1)) (.nd (.lf 52 63 2 2) (.lf 16 80 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 30 76 1 1) (.lf 30 76 2 2)) (.nd (.lf 52 63 3 6) (.lf 24 78 5 20)))
  (.nd (.nd (.lf 52 63 4 8) (.lf 30 76 3 6)) (.nd (.lf 11 81 1 1) (.lf 11 81 2 2))))
  (.nd
  (.nd (.nd (.lf 52 63 6 12) (.lf 34 74 9 54)) (.nd (.lf 4 81 11 110) (.lf 11 81 3 6)))
  (.nd (.nd (.lf 32 75 10 40) (.lf 17 80 1 1)) (.nd (.lf 17 80 2 2) (.lf 24 78 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 52 63 5 20) (.lf 11 81 6 12)) (.nd (.lf 17 80 3 6) (.lf 30 76 5 20)))
  (.nd (.nd (.lf 17 80 4 8) (.lf 44 69 1 1)) (.nd (.lf 37 73 1 1) (.lf 37 73 2 2))))
  (.nd
  (.nd (.nd (.lf 17 80 6 12) (.lf 35 74 1 1)) (.nd (.lf 35 74 2 2) (.lf 37 73 3 6)))
  (.nd (.nd (.lf 44 69 4 8) (.lf 12 81 1 1)) (.nd (.lf 12 81 2 2) (.lf 30 76 8 32))))))))

private def sqtChunk_51 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 35 74 4 8) (.lf 25 78 1 1)) (.nd (.lf 25 78 2 2) (.lf 27 77 9 54)))
  (.nd (.nd (.lf 12 81 4 8) (.lf 28 77 1 1)) (.nd (.lf 33 75 1 1) (.lf 33 75 2 2))))
  (.nd
  (.nd (.nd (.lf 25 78 4 8) (.lf 37 73 5 20)) (.nd (.lf 28 77 3 6) (.lf 33 75 3 6)))
  (.nd (.nd (.lf 28 77 4 8) (.lf 33 75 4 8)) (.nd (.lf 41 71 1 1) (.lf 41 71 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 82 1 1) (.lf 1 82 1 1)) (.nd (.lf 1 82 2 2) (.lf 41 71 3 6)))
  (.nd (.nd (.lf 2 82 1 1) (.lf 2 82 2 2)) (.nd (.lf 13 81 1 1) (.lf 13 81 2 2))))
  (.nd
  (.nd (.nd (.lf 1 82 4 8) (.lf 3 82 1 1)) (.nd (.lf 3 82 2 2) (.lf 13 81 3 6)))
  (.nd (.nd (.lf 56 60 1 1) (.lf 31 76 1 1)) (.nd (.lf 31 76 2 2) (.lf 2 82 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 82 1 1) (.lf 4 82 2 2)) (.nd (.lf 31 76 3 6) (.lf 56 60 4 8)))
  (.nd (.nd (.lf 31 76 4 8) (.lf 4 82 3 6)) (.nd (.lf 55 61 1 1) (.lf 55 61 2 2))))
  (.nd
  (.nd (.nd (.lf 31 76 6 12) (.lf 5 82 1 1)) (.nd (.lf 5 82 2 2) (.lf 55 61 3 6)))
  (.nd (.nd (.lf 3 82 5 20) (.lf 55 61 4 8)) (.nd (.lf 5 82 3 6) (.lf 56 60 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 82 4 8) (.lf 14 81 1 1)) (.nd (.lf 14 81 2 2) (.lf 4 82 5 20)))
  (.nd (.nd (.lf 6 82 1 1) (.lf 19 80 1 1)) (.nd (.lf 19 80 2 2) (.lf 41 71 7 42))))
  (.nd
  (.nd (.nd (.lf 14 81 4 8) (.lf 6 82 3 6)) (.nd (.lf 19 80 3 6) (.lf 6 82 4 8)))
  (.nd (.nd (.lf 19 80 4 8) (.lf 2 82 7 42)) (.nd (.lf 23 79 1 1) (.lf 23 79 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 36 74 1 1) (.lf 7 82 1 1)) (.nd (.lf 7 82 2 2) (.lf 23 79 3 6)))
  (.nd (.nd (.lf 14 81 5 20) (.lf 36 74 3 6)) (.nd (.lf 53 63 1 1) (.lf 53 63 2 2))))
  (.nd
  (.nd (.nd (.lf 7 82 4 8) (.lf 34 75 1 1)) (.nd (.lf 34 75 2 2) (.lf 53 63 3 6)))
  (.nd (.nd (.lf 40 72 1 1) (.lf 40 72 2 2)) (.nd (.lf 15 81 1 1) (.lf 15 81 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 82 1 1) (.lf 8 82 2 2)) (.nd (.lf 5 82 7 42) (.lf 15 81 3 6)))
  (.nd (.nd (.lf 7 82 5 20) (.lf 48 67 1 1)) (.nd (.lf 48 67 2 2) (.lf 8 82 4 8))))
  (.nd
  (.nd (.nd (.lf 14 81 10 40) (.lf 53 63 5 20)) (.nd (.lf 48 67 3 6) (.lf 8 82 6 12)))
  (.nd (.nd (.lf 20 80 1 1) (.lf 20 80 2 2)) (.nd (.lf 19 80 7 42) (.lf 40 72 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 48 67 6 12) (.lf 9 82 1 1)) (.nd (.lf 9 82 2 2) (.lf 20 80 4 8)))
  (.nd (.nd (.lf 19 80 12 48) (.lf 53 63 8 32)) (.nd (.lf 9 82 3 6) (.lf 20 80 6 12))))
  (.nd
  (.nd (.nd (.lf 9 82 4 8) (.lf 27 78 1 1)) (.nd (.lf 27 78 2 2) (.lf 40 72 8 32)))
  (.nd (.nd (.lf 9 82 6 12) (.lf 16 81 1 1)) (.nd (.lf 16 81 2 2) (.lf 20 80 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 27 78 4 8) (.lf 33 75 18 108)) (.nd (.lf 16 81 3 6) (.lf 23 79 9 54)))
  (.nd (.nd (.lf 10 82 1 1) (.lf 10 82 2 2)) (.nd (.lf 51 65 1 1) (.lf 51 65 2 2))))
  (.nd
  (.nd (.nd (.lf 16 81 6 12) (.lf 30 77 1 1)) (.nd (.lf 30 77 2 2) (.lf 51 65 3 6)))
  (.nd (.nd (.lf 27 78 5 20) (.lf 47 68 1 1)) (.nd (.lf 47 68 2 2) (.lf 10 82 6 12))))))))

private def sqtChunk_52 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 44 70 1 1) (.lf 44 70 2 2)) (.nd (.lf 47 68 3 6) (.lf 15 81 9 54)))
  (.nd (.nd (.lf 47 68 4 8) (.lf 21 80 1 1)) (.nd (.lf 21 80 2 2) (.lf 44 70 4 8))))
  (.nd
  (.nd (.nd (.lf 47 68 6 12) (.lf 11 82 1 1)) (.nd (.lf 11 82 2 2) (.lf 44 70 6 12)))
  (.nd (.nd (.lf 21 80 4 8) (.lf 57 60 1 1)) (.nd (.lf 17 81 1 1) (.lf 17 81 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 82 4 8) (.lf 20 80 9 54)) (.nd (.lf 57 60 3 6) (.lf 17 81 3 6)))
  (.nd (.nd (.lf 50 66 1 1) (.lf 56 61 1 1)) (.nd (.lf 56 61 2 2) (.lf 4 82 15 120))))
  (.nd
  (.nd (.nd (.lf 21 80 5 20) (.lf 50 66 3 6)) (.nd (.lf 56 61 3 6) (.lf 50 66 4 8)))
  (.nd (.nd (.lf 56 61 4 8) (.lf 33 76 1 1)) (.nd (.lf 25 79 1 1) (.lf 25 79 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 82 1 1) (.lf 55 62 1 1)) (.nd (.lf 55 62 2 2) (.lf 25 79 3 6)))
  (.nd (.nd (.lf 33 76 4 8) (.lf 12 82 3 6)) (.nd (.lf 55 62 3 6) (.lf 12 82 4 8))))
  (.nd
  (.nd (.nd (.lf 55 62 4 8) (.lf 46 69 1 1)) (.nd (.lf 46 69 2 2) (.lf 12 82 6 12)))
  (.nd (.nd (.lf 55 62 6 12) (.lf 17 81 8 32)) (.nd (.lf 46 69 3 6) (.lf 44 70 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 80 1 1) (.lf 18 81 1 1)) (.nd (.lf 18 81 2 2) (.lf 12 82 5 20)))
  (.nd (.nd (.lf 55 62 5 20) (.lf 0 83 1 1)) (.nd (.lf 1 83 1 1) (.lf 1 83 2 2))))
  (.nd
  (.nd (.nd (.lf 18 81 4 8) (.lf 2 83 1 1)) (.nd (.lf 2 83 2 2) (.lf 1 83 3 6)))
  (.nd (.nd (.lf 0 83 4 8) (.lf 1 83 4 8)) (.nd (.lf 3 83 1 1) (.lf 3 83 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 83 4 8) (.lf 1 83 6 12)) (.nd (.lf 57 60 9 54) (.lf 3 83 3 6)))
  (.nd (.nd (.lf 18 81 5 20) (.lf 4 83 1 1)) (.nd (.lf 4 83 2 2) (.lf 25 79 7 42))))
  (.nd
  (.nd (.nd (.lf 0 83 5 20) (.lf 1 83 5 20)) (.nd (.lf 4 83 3 6) (.lf 40 72 16 128)))
  (.nd (.nd (.lf 4 83 4 8) (.lf 25 79 12 48)) (.nd (.lf 5 83 1 1) (.lf 5 83 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 4 83 6 12) (.lf 26 79 1 1)) (.nd (.lf 26 79 2 2) (.lf 5 83 3 6)))
  (.nd (.nd (.lf 14 82 1 1) (.lf 36 75 1 1)) (.nd (.lf 19 81 1 1) (.lf 19 81 2 2))))
  (.nd
  (.nd (.nd (.lf 26 79 4 8) (.lf 6 83 1 1)) (.nd (.lf 6 83 2 2) (.lf 19 81 3 6)))
  (.nd (.nd (.lf 48 68 1 1) (.lf 23 80 1 1)) (.nd (.lf 23 80 2 2) (.lf 14 82 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 34 76 1 1) (.lf 34 76 2 2)) (.nd (.lf 23 80 3 6) (.lf 48 68 4 8)))
  (.nd (.nd (.lf 23 80 4 8) (.lf 34 76 3 6)) (.nd (.lf 7 83 1 1) (.lf 7 83 2 2))))
  (.nd
  (.nd (.nd (.lf 36 75 5 20) (.lf 19 81 5 20)) (.nd (.lf 0 83 9 54) (.lf 7 83 3 6)))
  (.nd (.nd (.lf 6 83 5 20) (.lf 7 83 4 8)) (.nd (.lf 4 83 7 42) (.lf 48 68 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 42 72 1 1) (.lf 15 82 1 1)) (.nd (.lf 15 82 2 2) (.lf 34 76 5 20)))
  (.nd (.nd (.lf 36 75 8 32) (.lf 8 83 1 1)) (.nd (.lf 8 83 2 2) (.lf 42 72 4 8))))
  (.nd
  (.nd (.nd (.lf 15 82 4 8) (.lf 51 66 1 1)) (.nd (.lf 51 66 2 2) (.lf 42 72 6 12)))
  (.nd (.nd (.lf 8 83 4 8) (.lf 20 81 1 1)) (.nd (.lf 59 59 1 1) (.lf 59 59 2 2))))))))

private def sqtChunk_53 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 58 60 1 1) (.lf 58 60 2 2)) (.nd (.lf 20 81 3 6) (.lf 59 59 3 6)))
  (.nd (.nd (.lf 20 81 4 8) (.lf 58 60 3 6)) (.nd (.lf 9 83 1 1) (.lf 9 83 2 2))))
  (.nd
  (.nd (.nd (.lf 8 83 5 20) (.lf 59 59 6 12)) (.nd (.lf 36 75 9 54) (.lf 9 83 3 6)))
  (.nd (.nd (.lf 24 80 1 1) (.lf 44 71 1 1)) (.nd (.lf 44 71 2 2) (.lf 7 83 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 82 1 1) (.lf 16 82 2 2)) (.nd (.lf 44 71 3 6) (.lf 24 80 4 8)))
  (.nd (.nd (.lf 30 78 1 1) (.lf 30 78 2 2)) (.nd (.lf 46 69 11 110) (.lf 16 82 4 8))))
  (.nd
  (.nd (.nd (.lf 44 71 6 12) (.lf 10 83 1 1)) (.nd (.lf 10 83 2 2) (.lf 30 78 4 8)))
  (.nd (.nd (.lf 20 81 8 32) (.lf 59 59 8 32)) (.nd (.lf 37 75 1 1) (.lf 37 75 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 83 4 8) (.lf 39 74 1 1)) (.nd (.lf 39 74 2 2) (.lf 37 75 3 6)))
  (.nd (.nd (.lf 10 83 6 12) (.lf 35 76 1 1)) (.nd (.lf 21 81 1 1) (.lf 21 81 2 2))))
  (.nd
  (.nd (.nd (.lf 39 74 4 8) (.lf 37 75 6 12)) (.nd (.lf 35 76 3 6) (.lf 21 81 3 6)))
  (.nd (.nd (.lf 35 76 4 8) (.lf 21 81 4 8)) (.nd (.lf 11 83 1 1) (.lf 11 83 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 54 64 1 1) (.lf 17 82 1 1)) (.nd (.lf 17 82 2 2) (.lf 11 83 3 6)))
  (.nd (.nd (.lf 46 70 1 1) (.lf 46 70 2 2)) (.nd (.lf 33 77 1 1) (.lf 33 77 2 2))))
  (.nd
  (.nd (.nd (.lf 17 82 4 8) (.lf 46 70 3 6)) (.nd (.lf 3 78 31 930) (.lf 33 77 3 6)))
  (.nd (.nd (.lf 17 82 6 12) (.lf 25 80 1 1)) (.nd (.lf 25 80 2 2) (.lf 46 70 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 39 74 8 32) (.lf 11 83 5 20)) (.nd (.lf 25 80 3 6) (.lf 54 64 5 20)))
  (.nd (.nd (.lf 25 80 4 8) (.lf 12 83 1 1)) (.nd (.lf 53 65 1 1) (.lf 53 65 2 2))))
  (.nd
  (.nd (.nd (.lf 25 80 6 12) (.lf 33 77 5 20)) (.nd (.lf 12 83 3 6) (.lf 53 65 3 6)))
  (.nd (.nd (.lf 12 83 4 8) (.lf 53 65 4 8)) (.nd (.lf 35 76 7 42) (.lf 21 81 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 80 5 20) (.lf 22 81 1 1)) (.nd (.lf 22 81 2 2) (.lf 46 70 8 32)))
  (.nd (.nd (.lf 18 82 1 1) (.lf 18 82 2 2)) (.nd (.lf 22 81 3 6) (.lf 11 83 7 42))))
  (.nd
  (.nd (.nd (.lf 22 81 4 8) (.lf 18 82 3 6)) (.nd (.lf 17 82 7 42) (.lf 18 82 4 8)))
  (.nd (.nd (.lf 0 84 1 1) (.lf 1 84 1 1)) (.nd (.lf 13 83 1 1) (.lf 13 83 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 2 84 1 1) (.lf 2 84 2 2)) (.nd (.lf 1 84 3 6) (.lf 13 83 3 6)))
  (.nd (.nd (.lf 1 84 4 8) (.lf 3 84 1 1)) (.nd (.lf 45 71 1 1) (.lf 45 71 2 2))))
  (.nd
  (.nd (.nd (.lf 1 84 6 12) (.lf 38 75 1 1)) (.nd (.lf 38 75 2 2) (.lf 45 71 3 6)))
  (.nd (.nd (.lf 4 84 1 1) (.lf 4 84 2 2)) (.nd (.lf 38 75 3 6) (.lf 0 84 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 80 1 1) (.lf 26 80 2 2)) (.nd (.lf 25 80 9 54) (.lf 4 84 4 8)))
  (.nd (.nd (.lf 38 75 6 12) (.lf 5 84 1 1)) (.nd (.lf 29 79 1 1) (.lf 29 79 2 2))))
  (.nd
  (.nd (.nd (.lf 3 84 5 20) (.lf 14 83 1 1)) (.nd (.lf 14 83 2 2) (.lf 29 79 3 6)))
  (.nd (.nd (.lf 5 84 4 8) (.lf 29 79 4 8)) (.nd (.lf 23 81 1 1) (.lf 23 81 2 2))))))))

private def sqtChunk_54 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 6 84 1 1) (.lf 42 73 1 1)) (.nd (.lf 42 73 2 2) (.lf 23 81 3 6)))
  (.nd (.nd (.lf 14 83 6 12) (.lf 6 84 3 6)) (.nd (.lf 42 73 3 6) (.lf 6 84 4 8))))
  (.nd
  (.nd (.nd (.lf 42 73 4 8) (.lf 29 79 5 20)) (.nd (.lf 19 80 19 342) (.lf 6 84 6 12)))
  (.nd (.nd (.lf 14 83 5 20) (.lf 7 84 1 1)) (.nd (.lf 7 84 2 2) (.lf 45 71 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 78 1 1) (.lf 47 70 1 1)) (.nd (.lf 47 70 2 2) (.lf 6 84 5 20)))
  (.nd (.nd (.lf 7 84 4 8) (.lf 32 78 3 6)) (.nd (.lf 15 83 1 1) (.lf 15 83 2 2))))
  (.nd
  (.nd (.nd (.lf 47 70 4 8) (.lf 26 80 7 42)) (.nd (.lf 3 84 9 54) (.lf 15 83 3 6)))
  (.nd (.nd (.lf 8 84 1 1) (.lf 55 64 1 1)) (.nd (.lf 55 64 2 2) (.lf 29 79 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 82 1 1) (.lf 20 82 2 2)) (.nd (.lf 55 64 3 6) (.lf 8 84 4 8)))
  (.nd (.nd (.lf 55 64 4 8) (.lf 27 80 1 1)) (.nd (.lf 27 80 2 2) (.lf 20 82 4 8))))
  (.nd
  (.nd (.nd (.lf 55 64 6 12) (.lf 15 83 5 20)) (.nd (.lf 27 80 3 6) (.lf 20 82 6 12)))
  (.nd (.nd (.lf 27 80 4 8) (.lf 9 84 1 1)) (.nd (.lf 9 84 2 2) (.lf 8 84 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 55 64 5 20) (.lf 30 79 1 1)) (.nd (.lf 30 79 2 2) (.lf 20 82 5 20)))
  (.nd (.nd (.lf 9 84 4 8) (.lf 16 83 1 1)) (.nd (.lf 39 75 1 1) (.lf 39 75 2 2))))
  (.nd
  (.nd (.nd (.lf 30 79 4 8) (.lf 32 78 7 42)) (.nd (.lf 16 83 3 6) (.lf 39 75 3 6)))
  (.nd (.nd (.lf 16 83 4 8) (.lf 39 75 4 8)) (.nd (.lf 35 77 1 1) (.lf 35 77 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 84 1 1) (.lf 41 74 1 1)) (.nd (.lf 41 74 2 2) (.lf 35 77 3 6)))
  (.nd (.nd (.lf 30 79 5 20) (.lf 10 84 3 6)) (.nd (.lf 49 69 1 1) (.lf 49 69 2 2))))
  (.nd
  (.nd (.nd (.lf 41 74 4 8) (.lf 21 82 1 1)) (.nd (.lf 21 82 2 2) (.lf 49 69 3 6)))
  (.nd (.nd (.lf 41 74 6 12) (.lf 49 69 4 8)) (.nd (.lf 21 82 3 6) (.lf 20 82 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 82 4 8) (.lf 33 78 1 1)) (.nd (.lf 33 78 2 2) (.lf 10 84 5 20)))
  (.nd (.nd (.lf 41 74 5 20) (.lf 11 84 1 1)) (.nd (.lf 17 83 1 1) (.lf 17 83 2 2))))
  (.nd
  (.nd (.nd (.lf 33 78 4 8) (.lf 49 69 5 20)) (.nd (.lf 11 84 3 6) (.lf 17 83 3 6)))
  (.nd (.nd (.lf 28 80 1 1) (.lf 28 80 2 2)) (.nd (.lf 25 81 1 1) (.lf 25 81 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 84 6 12) (.lf 28 80 3 6)) (.nd (.lf 9 84 9 54) (.lf 25 81 3 6)))
  (.nd (.nd (.lf 33 78 5 20) (.lf 52 67 1 1)) (.nd (.lf 52 67 2 2) (.lf 28 80 6 12))))
  (.nd
  (.nd (.nd (.lf 11 84 5 20) (.lf 17 83 5 20)) (.nd (.lf 52 67 3 6) (.lf 39 75 9 54)))
  (.nd (.nd (.lf 12 84 1 1) (.lf 12 84 2 2)) (.nd (.lf 31 79 1 1) (.lf 31 79 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 48 70 1 1) (.lf 48 70 2 2)) (.nd (.lf 21 82 7 42) (.lf 31 79 3 6)))
  (.nd (.nd (.lf 22 82 1 1) (.lf 45 72 1 1)) (.nd (.lf 45 72 2 2) (.lf 48 70 4 8))))
  (.nd
  (.nd (.nd (.lf 52 67 5 20) (.lf 18 83 1 1)) (.nd (.lf 18 83 2 2) (.lf 22 82 4 8)))
  (.nd (.nd (.lf 45 72 4 8) (.lf 25 81 8 32)) (.nd (.lf 57 63 1 1) (.lf 57 63 2 2))))))))

private def sqtChunk_55 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 38 76 1 1) (.lf 38 76 2 2)) (.nd (.lf 31 76 27 486) (.lf 57 63 3 6)))
  (.nd (.nd (.lf 18 83 6 12) (.lf 0 85 1 1)) (.nd (.lf 1 85 1 1) (.lf 1 85 2 2))))
  (.nd
  (.nd (.nd (.lf 45 72 5 20) (.lf 2 85 1 1)) (.nd (.lf 2 85 2 2) (.lf 1 85 3 6)))
  (.nd (.nd (.lf 56 64 1 1) (.lf 56 64 2 2)) (.nd (.lf 3 85 1 1) (.lf 3 85 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 85 4 8) (.lf 26 81 1 1)) (.nd (.lf 26 81 2 2) (.lf 3 85 3 6)))
  (.nd (.nd (.lf 34 78 1 1) (.lf 4 85 1 1)) (.nd (.lf 4 85 2 2) (.lf 56 64 6 12))))
  (.nd
  (.nd (.nd (.lf 26 81 4 8) (.lf 34 78 3 6)) (.nd (.lf 4 85 3 6) (.lf 34 78 4 8)))
  (.nd (.nd (.lf 4 85 4 8) (.lf 22 82 7 42)) (.nd (.lf 5 85 1 1) (.lf 5 85 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 84 1 1) (.lf 23 82 1 1)) (.nd (.lf 23 82 2 2) (.lf 5 85 3 6)))
  (.nd (.nd (.lf 26 81 5 20) (.lf 14 84 3 6)) (.nd (.lf 23 82 3 6) (.lf 14 84 4 8))))
  (.nd
  (.nd (.nd (.lf 23 82 4 8) (.lf 6 85 1 1)) (.nd (.lf 6 85 2 2) (.lf 14 84 6 12)))
  (.nd (.nd (.lf 23 82 6 12) (.lf 32 79 1 1)) (.nd (.lf 32 79 2 2) (.lf 1 85 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 85 4 8) (.lf 5 85 5 20)) (.nd (.lf 32 79 3 6) (.lf 14 84 5 20)))
  (.nd (.nd (.lf 54 66 1 1) (.lf 54 66 2 2)) (.nd (.lf 7 85 1 1) (.lf 7 85 2 2))))
  (.nd
  (.nd (.nd (.lf 32 79 6 12) (.lf 54 66 3 6)) (.nd (.lf 26 81 7 42) (.lf 7 85 3 6)))
  (.nd (.nd (.lf 6 85 5 20) (.lf 15 84 1 1)) (.nd (.lf 15 84 2 2) (.lf 54 66 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 32 79 5 20) (.lf 7 85 6 12)) (.nd (.lf 15 84 3 6) (.lf 3 85 9 54)))
  (.nd (.nd (.lf 15 84 4 8) (.lf 8 85 1 1)) (.nd (.lf 27 81 1 1) (.lf 27 81 2 2))))
  (.nd
  (.nd (.nd (.lf 15 84 6 12) (.lf 7 85 5 20)) (.nd (.lf 8 85 3 6) (.lf 27 81 3 6)))
  (.nd (.nd (.lf 8 85 4 8) (.lf 39 76 1 1)) (.nd (.lf 37 77 1 1) (.lf 37 77 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 82 1 1) (.lf 49 70 1 1)) (.nd (.lf 49 70 2 2) (.lf 37 77 3 6)))
  (.nd (.nd (.lf 39 76 4 8) (.lf 24 82 3 6)) (.nd (.lf 9 85 1 1) (.lf 9 85 2 2))))
  (.nd
  (.nd (.nd (.lf 49 70 4 8) (.lf 35 78 1 1)) (.nd (.lf 35 78 2 2) (.lf 9 85 3 6)))
  (.nd (.nd (.lf 16 84 1 1) (.lf 16 84 2 2)) (.nd (.lf 35 78 3 6) (.lf 7 85 7 42))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 35 78 4 8) (.lf 16 84 3 6)) (.nd (.lf 32 79 9 54) (.lf 16 84 4 8)))
  (.nd (.nd (.lf 49 70 5 20) (.lf 60 61 1 1)) (.nd (.lf 60 61 2 2) (.lf 16 84 6 12))))
  (.nd
  (.nd (.nd (.lf 4 85 14 84) (.lf 10 85 1 1)) (.nd (.lf 10 85 2 2) (.lf 7 85 9 54)))
  (.nd (.nd (.lf 52 68 1 1) (.lf 52 68 2 2)) (.nd (.lf 21 83 1 1) (.lf 21 83 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 85 4 8) (.lf 58 63 1 1)) (.nd (.lf 58 63 2 2) (.lf 21 83 3 6)))
  (.nd (.nd (.lf 10 85 6 12) (.lf 21 83 4 8)) (.nd (.lf 58 63 3 6) (.lf 52 68 6 12))))
  (.nd
  (.nd (.nd (.lf 58 63 4 8) (.lf 21 83 6 12)) (.nd (.lf 49 70 7 42) (.lf 16 84 8 32)))
  (.nd (.nd (.lf 10 85 5 20) (.lf 17 84 1 1)) (.nd (.lf 11 85 1 1) (.lf 11 85 2 2))))))))

private def sqtChunk_56 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 35 78 10 40) (.lf 25 82 1 1)) (.nd (.lf 25 82 2 2) (.lf 11 85 3 6)))
  (.nd (.nd (.lf 17 84 4 8) (.lf 11 85 4 8)) (.nd (.lf 45 73 1 1) (.lf 45 73 2 2))))
  (.nd
  (.nd (.nd (.lf 25 82 4 8) (.lf 11 85 6 12)) (.nd (.lf 48 57 43 1806) (.lf 45 73 3 6)))
  (.nd (.nd (.lf 25 82 6 12) (.lf 31 80 1 1)) (.nd (.lf 51 69 1 1) (.lf 51 69 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 84 5 20) (.lf 11 85 5 20)) (.nd (.lf 31 80 3 6) (.lf 51 69 3 6)))
  (.nd (.nd (.lf 31 80 4 8) (.lf 12 85 1 1)) (.nd (.lf 12 85 2 2) (.lf 21 83 7 42))))
  (.nd
  (.nd (.nd (.lf 31 80 6 12) (.lf 22 83 1 1)) (.nd (.lf 22 83 2 2) (.lf 52 68 12 48)))
  (.nd (.nd (.lf 40 76 1 1) (.lf 40 76 2 2)) (.nd (.lf 22 83 3 6) (.lf 14 84 16 128))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 84 1 1) (.lf 55 66 1 1)) (.nd (.lf 55 66 2 2) (.lf 40 76 4 8)))
  (.nd (.nd (.lf 22 83 6 12) (.lf 18 84 3 6)) (.nd (.lf 55 66 3 6) (.lf 18 84 4 8))))
  (.nd
  (.nd (.nd (.lf 55 66 4 8) (.lf 42 75 1 1)) (.nd (.lf 42 75 2 2) (.lf 18 84 6 12)))
  (.nd (.nd (.lf 22 83 5 20) (.lf 47 72 1 1)) (.nd (.lf 13 85 1 1) (.lf 13 85 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 86 1 1) (.lf 1 86 1 1)) (.nd (.lf 1 86 2 2) (.lf 13 85 3 6)))
  (.nd (.nd (.lf 2 86 1 1) (.lf 2 86 2 2)) (.nd (.lf 29 81 1 1) (.lf 29 81 2 2))))
  (.nd
  (.nd (.nd (.lf 1 86 4 8) (.lf 3 86 1 1)) (.nd (.lf 3 86 2 2) (.lf 29 81 3 6)))
  (.nd (.nd (.lf 42 75 5 20) (.lf 29 81 4 8)) (.nd (.lf 3 86 3 6) (.lf 2 86 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 86 1 1) (.lf 4 86 2 2)) (.nd (.lf 22 83 7 42) (.lf 0 86 5 20)))
  (.nd (.nd (.lf 1 86 5 20) (.lf 19 84 1 1)) (.nd (.lf 23 83 1 1) (.lf 23 83 2 2))))
  (.nd
  (.nd (.nd (.lf 42 75 8 32) (.lf 5 86 1 1)) (.nd (.lf 5 86 2 2) (.lf 23 83 3 6)))
  (.nd (.nd (.lf 32 80 1 1) (.lf 32 80 2 2)) (.nd (.lf 5 86 3 6) (.lf 0 86 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 86 4 8) (.lf 32 80 3 6)) (.nd (.lf 42 75 7 42) (.lf 32 80 4 8)))
  (.nd (.nd (.lf 6 86 1 1) (.lf 53 68 1 1)) (.nd (.lf 53 68 2 2) (.lf 32 80 6 12))))
  (.nd
  (.nd (.nd (.lf 19 84 5 20) (.lf 6 86 3 6)) (.nd (.lf 53 68 3 6) (.lf 6 86 4 8)))
  (.nd (.nd (.lf 53 68 4 8) (.lf 2 86 7 42)) (.nd (.lf 49 71 1 1) (.lf 49 71 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 60 62 1 1) (.lf 7 86 1 1)) (.nd (.lf 7 86 2 2) (.lf 49 71 3 6)))
  (.nd (.nd (.lf 19 84 8 32) (.lf 60 62 3 6)) (.nd (.lf 15 85 1 1) (.lf 15 85 2 2))))
  (.nd
  (.nd (.nd (.lf 7 86 4 8) (.lf 27 82 1 1)) (.nd (.lf 27 82 2 2) (.lf 15 85 3 6)))
  (.nd (.nd (.lf 20 84 1 1) (.lf 41 76 1 1)) (.nd (.lf 41 76 2 2) (.lf 23 83 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 86 1 1) (.lf 30 81 1 1)) (.nd (.lf 30 81 2 2) (.lf 20 84 4 8)))
  (.nd (.nd (.lf 41 76 4 8) (.lf 24 83 1 1)) (.nd (.lf 35 79 1 1) (.lf 35 79 2 2))))
  (.nd
  (.nd (.nd (.lf 30 81 4 8) (.lf 15 85 5 20)) (.nd (.lf 24 83 3 6) (.lf 35 79 3 6)))
  (.nd (.nd (.lf 24 83 4 8) (.lf 35 79 4 8)) (.nd (.lf 43 75 1 1) (.lf 43 75 2 2))))))))

private def sqtChunk_57 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 41 76 5 20) (.lf 9 86 1 1)) (.nd (.lf 9 86 2 2) (.lf 43 75 3 6)))
  (.nd (.nd (.lf 30 81 5 20) (.lf 16 85 1 1)) (.nd (.lf 16 85 2 2) (.lf 49 71 7 42))))
  (.nd
  (.nd (.nd (.lf 9 86 4 8) (.lf 35 79 5 20)) (.nd (.lf 16 85 3 6) (.lf 20 84 8 32)))
  (.nd (.nd (.lf 48 72 1 1) (.lf 33 80 1 1)) (.nd (.lf 33 80 2 2) (.lf 15 85 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 56 66 1 1) (.lf 56 66 2 2)) (.nd (.lf 33 80 3 6) (.lf 48 72 4 8)))
  (.nd (.nd (.lf 10 86 1 1) (.lf 21 84 1 1)) (.nd (.lf 21 84 2 2) (.lf 56 66 4 8))))
  (.nd
  (.nd (.nd (.lf 16 85 5 20) (.lf 45 74 1 1)) (.nd (.lf 45 74 2 2) (.lf 10 86 4 8)))
  (.nd (.nd (.lf 21 84 4 8) (.lf 43 75 8 32)) (.nd (.lf 45 74 3 6) (.lf 48 72 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 82 1 1) (.lf 28 82 2 2)) (.nd (.lf 41 76 9 54) (.lf 56 66 5 20)))
  (.nd (.nd (.lf 45 74 6 12) (.lf 28 82 3 6)) (.nd (.lf 17 85 1 1) (.lf 17 85 2 2))))
  (.nd
  (.nd (.nd (.lf 21 84 5 20) (.lf 11 86 1 1)) (.nd (.lf 11 86 2 2) (.lf 17 85 3 6)))
  (.nd (.nd (.lf 45 74 5 20) (.lf 17 85 4 8)) (.nd (.lf 31 81 1 1) (.lf 31 81 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 86 4 8) (.lf 17 85 6 12)) (.nd (.lf 19 84 11 110) (.lf 31 81 3 6)))
  (.nd (.nd (.lf 38 78 1 1) (.lf 40 77 1 1)) (.nd (.lf 40 77 2 2) (.lf 56 66 10 40))))
  (.nd
  (.nd (.nd (.lf 45 74 8 32) (.lf 38 78 3 6)) (.nd (.lf 40 77 3 6) (.lf 38 78 4 8)))
  (.nd (.nd (.lf 40 77 4 8) (.lf 36 79 1 1)) (.nd (.lf 47 73 1 1) (.lf 47 73 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 86 1 1) (.lf 50 71 1 1)) (.nd (.lf 50 71 2 2) (.lf 47 73 3 6)))
  (.nd (.nd (.lf 36 79 4 8) (.lf 12 86 3 6)) (.nd (.lf 50 71 3 6) (.lf 12 86 4 8))))
  (.nd
  (.nd (.nd (.lf 50 71 4 8) (.lf 18 85 1 1)) (.nd (.lf 18 85 2 2) (.lf 12 86 6 12)))
  (.nd (.nd (.lf 50 71 6 12) (.lf 31 81 8 32)) (.nd (.lf 18 85 3 6) (.lf 17 85 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 34 80 1 1) (.lf 34 80 2 2)) (.nd (.lf 11 86 7 42) (.lf 12 86 5 20)))
  (.nd (.nd (.lf 50 71 5 20) (.lf 44 75 1 1)) (.nd (.lf 44 75 2 2) (.lf 34 80 4 8))))
  (.nd
  (.nd (.nd (.lf 11 86 12 48) (.lf 13 86 1 1)) (.nd (.lf 13 86 2 2) (.lf 34 80 6 12)))
  (.nd (.nd (.lf 44 75 4 8) (.lf 0 87 1 1)) (.nd (.lf 1 87 1 1) (.lf 1 87 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 86 4 8) (.lf 2 87 1 1)) (.nd (.lf 2 87 2 2) (.lf 1 87 3 6)))
  (.nd (.nd (.lf 0 87 4 8) (.lf 59 64 1 1)) (.nd (.lf 3 87 1 1) (.lf 3 87 2 2))))
  (.nd
  (.nd (.nd (.lf 2 87 4 8) (.lf 1 87 6 12)) (.nd (.lf 59 64 3 6) (.lf 3 87 3 6)))
  (.nd (.nd (.lf 59 64 4 8) (.lf 4 87 1 1)) (.nd (.lf 19 85 1 1) (.lf 19 85 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 87 5 20) (.lf 58 65 1 1)) (.nd (.lf 58 65 2 2) (.lf 19 85 3 6)))
  (.nd (.nd (.lf 14 86 1 1) (.lf 14 86 2 2)) (.nd (.lf 5 87 1 1) (.lf 5 87 2 2))))
  (.nd
  (.nd (.nd (.lf 58 65 4 8) (.lf 14 86 3 6)) (.nd (.lf 33 80 11 110) (.lf 5 87 3 6)))
  (.nd (.nd (.lf 58 65 6 12) (.lf 5 87 4 8)) (.nd (.lf 44 75 7 42) (.lf 14 86 6 12))))))))

private def sqtChunk_58 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 52 70 1 1) (.lf 6 87 1 1)) (.nd (.lf 6 87 2 2) (.lf 48 72 15 120)))
  (.nd (.nd (.lf 58 65 5 20) (.lf 52 70 3 6)) (.nd (.lf 37 79 1 1) (.lf 37 79 2 2))))
  (.nd
  (.nd (.nd (.lf 6 87 4 8) (.lf 5 87 5 20)) (.nd (.lf 2 87 7 42) (.lf 37 79 3 6)))
  (.nd (.nd (.lf 6 87 6 12) (.lf 37 79 4 8)) (.nd (.lf 7 87 1 1) (.lf 7 87 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 58 65 8 32) (.lf 15 86 1 1)) (.nd (.lf 15 86 2 2) (.lf 7 87 3 6)))
  (.nd (.nd (.lf 30 82 1 1) (.lf 20 85 1 1)) (.nd (.lf 20 85 2 2) (.lf 19 85 7 42))))
  (.nd
  (.nd (.nd (.lf 15 86 4 8) (.lf 30 82 3 6)) (.nd (.lf 20 85 3 6) (.lf 30 82 4 8)))
  (.nd (.nd (.lf 24 84 1 1) (.lf 8 87 1 1)) (.nd (.lf 8 87 2 2) (.lf 30 82 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 85 6 12) (.lf 24 84 3 6)) (.nd (.lf 8 87 3 6) (.lf 24 84 4 8)))
  (.nd (.nd (.lf 8 87 4 8) (.lf 37 79 8 32)) (.nd (.lf 51 71 1 1) (.lf 51 71 2 2))))
  (.nd
  (.nd (.nd (.lf 20 85 5 20) (.lf 52 70 7 42)) (.nd (.lf 6 87 7 42) (.lf 51 71 3 6)))
  (.nd (.nd (.lf 13 86 14 84) (.lf 55 68 1 1)) (.nd (.lf 9 87 1 1) (.lf 9 87 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 86 1 1) (.lf 16 86 2 2)) (.nd (.lf 55 68 3 6) (.lf 9 87 3 6)))
  (.nd (.nd (.lf 55 68 4 8) (.lf 16 86 3 6)) (.nd (.lf 6 87 9 54) (.lf 16 86 4 8))))
  (.nd
  (.nd (.nd (.lf 55 68 6 12) (.lf 51 71 5 20)) (.nd (.lf 15 86 7 42) (.lf 16 86 6 12)))
  (.nd (.nd (.lf 8 87 8 32) (.lf 30 82 7 42)) (.nd (.lf 21 85 1 1) (.lf 21 85 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 55 68 5 20) (.lf 10 87 1 1)) (.nd (.lf 10 87 2 2) (.lf 21 85 3 6)))
  (.nd (.nd (.lf 8 87 10 40) (.lf 28 83 1 1)) (.nd (.lf 28 83 2 2) (.lf 14 86 14 84))))
  (.nd
  (.nd (.nd (.lf 10 87 4 8) (.lf 54 69 1 1)) (.nd (.lf 54 69 2 2) (.lf 1 87 11 110)))
  (.nd (.nd (.lf 28 83 4 8) (.lf 25 84 1 1)) (.nd (.lf 25 84 2 2) (.lf 51 71 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 40 78 1 1) (.lf 17 86 1 1)) (.nd (.lf 17 86 2 2) (.lf 3 87 11 110)))
  (.nd (.nd (.lf 62 62 1 1) (.lf 62 62 2 2)) (.nd (.lf 11 87 1 1) (.lf 11 87 2 2))))
  (.nd
  (.nd (.nd (.lf 17 86 4 8) (.lf 42 77 1 1)) (.nd (.lf 42 77 2 2) (.lf 11 87 3 6)))
  (.nd (.nd (.lf 36 80 1 1) (.lf 36 80 2 2)) (.nd (.lf 42 77 3 6) (.lf 62 62 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 42 77 4 8) (.lf 36 80 3 6)) (.nd (.lf 55 68 9 54) (.lf 36 80 4 8)))
  (.nd (.nd (.lf 17 86 5 20) (.lf 16 86 9 54)) (.nd (.lf 59 65 1 1) (.lf 59 65 2 2))))
  (.nd
  (.nd (.nd (.lf 54 69 8 32) (.lf 22 85 1 1)) (.nd (.lf 22 85 2 2) (.lf 59 65 3 6)))
  (.nd (.nd (.lf 44 76 1 1) (.lf 12 87 1 1)) (.nd (.lf 12 87 2 2) (.lf 36 80 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 85 4 8) (.lf 34 81 1 1)) (.nd (.lf 34 81 2 2) (.lf 44 76 4 8)))
  (.nd (.nd (.lf 18 86 1 1) (.lf 18 86 2 2)) (.nd (.lf 34 81 3 6) (.lf 44 76 6 12))))
  (.nd
  (.nd (.nd (.lf 34 81 4 8) (.lf 18 86 3 6)) (.nd (.lf 17 86 7 42) (.lf 18 86 4 8)))
  (.nd (.nd (.lf 22 85 5 20) (.lf 62 62 7 42)) (.nd (.lf 29 83 1 1) (.lf 29 83 2 2))))))))

private def sqtChunk_59 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 26 84 1 1) (.lf 26 84 2 2)) (.nd (.lf 42 77 7 42) (.lf 29 83 3 6)))
  (.nd (.nd (.lf 34 81 5 20) (.lf 26 84 3 6)) (.nd (.lf 13 87 1 1) (.lf 13 87 2 2))))
  (.nd
  (.nd (.nd (.lf 22 85 8 32) (.lf 46 75 1 1)) (.nd (.lf 46 75 2 2) (.lf 13 87 3 6)))
  (.nd (.nd (.lf 0 88 1 1) (.lf 1 88 1 1)) (.nd (.lf 1 88 2 2) (.lf 59 65 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 88 1 1) (.lf 2 88 2 2)) (.nd (.lf 1 88 3 6) (.lf 0 88 4 8)))
  (.nd (.nd (.lf 1 88 4 8) (.lf 3 88 1 1)) (.nd (.lf 23 85 1 1) (.lf 23 85 2 2))))
  (.nd
  (.nd (.nd (.lf 1 88 6 12) (.lf 19 86 1 1)) (.nd (.lf 19 86 2 2) (.lf 23 85 3 6)))
  (.nd (.nd (.lf 4 88 1 1) (.lf 4 88 2 2)) (.nd (.lf 39 79 1 1) (.lf 39 79 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 86 4 8) (.lf 14 87 1 1)) (.nd (.lf 14 87 2 2) (.lf 39 79 3 6)))
  (.nd (.nd (.lf 19 86 6 12) (.lf 5 88 1 1)) (.nd (.lf 5 88 2 2) (.lf 4 88 6 12))))
  (.nd
  (.nd (.nd (.lf 14 87 4 8) (.lf 23 85 5 20)) (.nd (.lf 5 88 3 6) (.lf 0 88 8 32)))
  (.nd (.nd (.lf 5 88 4 8) (.lf 13 87 10 40)) (.nd (.lf 43 77 1 1) (.lf 43 77 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 6 88 1 1) (.lf 6 88 2 2)) (.nd (.lf 46 75 7 42) (.lf 43 77 3 6)))
  (.nd (.nd (.lf 14 87 5 20) (.lf 27 84 1 1)) (.nd (.lf 35 81 1 1) (.lf 35 81 2 2))))
  (.nd
  (.nd (.nd (.lf 5 88 5 20) (.lf 30 83 1 1)) (.nd (.lf 30 83 2 2) (.lf 35 81 3 6)))
  (.nd (.nd (.lf 27 84 4 8) (.lf 7 88 1 1)) (.nd (.lf 15 87 1 1) (.lf 15 87 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 86 1 1) (.lf 20 86 2 2)) (.nd (.lf 7 88 3 6) (.lf 15 87 3 6)))
  (.nd (.nd (.lf 7 88 4 8) (.lf 24 85 1 1)) (.nd (.lf 24 85 2 2) (.lf 20 86 4 8))))
  (.nd
  (.nd (.nd (.lf 27 84 5 20) (.lf 35 81 5 20)) (.nd (.lf 24 85 3 6) (.lf 20 86 6 12)))
  (.nd (.nd (.lf 8 88 1 1) (.lf 8 88 2 2)) (.nd (.lf 5 88 7 42) (.lf 6 88 8 32)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 7 88 5 20) (.lf 33 82 1 1)) (.nd (.lf 33 82 2 2) (.lf 8 88 4 8)))
  (.nd (.nd (.lf 54 70 1 1) (.lf 61 64 1 1)) (.nd (.lf 61 64 2 2) (.lf 8 88 6 12))))
  (.nd
  (.nd (.nd (.lf 33 82 4 8) (.lf 54 70 3 6)) (.nd (.lf 61 64 3 6) (.lf 54 70 4 8)))
  (.nd (.nd (.lf 61 64 4 8) (.lf 9 88 1 1)) (.nd (.lf 9 88 2 2) (.lf 8 88 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 61 64 6 12) (.lf 50 73 1 1)) (.nd (.lf 50 73 2 2) (.lf 43 77 9 54)))
  (.nd (.nd (.lf 9 88 4 8) (.lf 6 88 9 54)) (.nd (.lf 47 75 1 1) (.lf 47 75 2 2))))
  (.nd
  (.nd (.nd (.lf 50 73 4 8) (.lf 21 86 1 1)) (.nd (.lf 21 86 2 2) (.lf 47 75 3 6)))
  (.nd (.nd (.lf 28 84 1 1) (.lf 40 79 1 1)) (.nd (.lf 40 79 2 2) (.lf 20 86 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 88 1 1) (.lf 10 88 2 2)) (.nd (.lf 40 79 3 6) (.lf 28 84 4 8)))
  (.nd (.nd (.lf 42 78 1 1) (.lf 42 78 2 2)) (.nd (.lf 25 85 1 1) (.lf 25 85 2 2))))
  (.nd
  (.nd (.nd (.lf 40 79 6 12) (.lf 58 67 1 1)) (.nd (.lf 58 67 2 2) (.lf 25 85 3 6)))
  (.nd (.nd (.lf 21 86 5 20) (.lf 36 81 1 1)) (.nd (.lf 17 87 1 1) (.lf 17 87 2 2))))))))

private def sqtChunk_60 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 58 67 4 8) (.lf 25 85 6 12)) (.nd (.lf 36 81 3 6) (.lf 17 87 3 6)))
  (.nd (.nd (.lf 36 81 4 8) (.lf 11 88 1 1)) (.nd (.lf 11 88 2 2) (.lf 42 78 5 20))))
  (.nd
  (.nd (.nd (.lf 36 81 6 12) (.lf 25 85 5 20)) (.nd (.lf 11 88 3 6) (.lf 28 84 8 32)))
  (.nd (.nd (.lf 11 88 4 8) (.lf 57 68 1 1)) (.nd (.lf 57 68 2 2) (.lf 47 75 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 36 81 5 20) (.lf 49 74 1 1)) (.nd (.lf 49 74 2 2) (.lf 42 78 8 32)))
  (.nd (.nd (.lf 22 86 1 1) (.lf 22 86 2 2)) (.nd (.lf 49 74 3 6) (.lf 10 88 10 40))))
  (.nd
  (.nd (.nd (.lf 49 74 4 8) (.lf 22 86 3 6)) (.nd (.lf 55 66 23 506) (.lf 22 86 4 8)))
  (.nd (.nd (.lf 12 88 1 1) (.lf 12 88 2 2)) (.nd (.lf 21 86 9 54) (.lf 22 86 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 46 76 1 1) (.lf 18 87 1 1)) (.nd (.lf 18 87 2 2) (.lf 12 88 4 8)))
  (.nd (.nd (.lf 49 74 5 20) (.lf 29 84 1 1)) (.nd (.lf 29 84 2 2) (.lf 46 76 4 8))))
  (.nd
  (.nd (.nd (.lf 18 87 4 8) (.lf 26 85 1 1)) (.nd (.lf 26 85 2 2) (.lf 46 76 6 12)))
  (.nd (.nd (.lf 29 84 4 8) (.lf 20 86 11 110)) (.nd (.lf 26 85 3 6) (.lf 12 88 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 26 85 4 8) (.lf 23 85 13 156)) (.nd (.lf 36 81 9 54) (.lf 46 76 5 20)))
  (.nd (.nd (.lf 18 87 5 20) (.lf 13 88 1 1)) (.nd (.lf 13 88 2 2) (.lf 4 88 13 156))))
  (.nd
  (.nd (.nd (.lf 29 84 5 20) (.lf 8 88 11 110)) (.nd (.lf 13 88 3 6) (.lf 12 88 8 32)))
  (.nd (.nd (.lf 13 88 4 8) (.lf 0 89 1 1)) (.nd (.lf 1 89 1 1) (.lf 1 89 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 88 6 12) (.lf 2 89 1 1)) (.nd (.lf 2 89 2 2) (.lf 1 89 3 6)))
  (.nd (.nd (.lf 0 89 4 8) (.lf 48 75 1 1)) (.nd (.lf 3 89 1 1) (.lf 3 89 2 2))))
  (.nd
  (.nd (.nd (.lf 2 89 4 8) (.lf 43 78 1 1)) (.nd (.lf 43 78 2 2) (.lf 3 89 3 6)))
  (.nd (.nd (.lf 48 75 4 8) (.lf 4 89 1 1)) (.nd (.lf 63 63 1 1) (.lf 63 63 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 88 1 1) (.lf 14 88 2 2)) (.nd (.lf 4 89 3 6) (.lf 63 63 3 6)))
  (.nd (.nd (.lf 4 89 4 8) (.lf 14 88 3 6)) (.nd (.lf 5 89 1 1) (.lf 5 89 2 2))))
  (.nd
  (.nd (.nd (.lf 48 75 5 20) (.lf 35 82 1 1)) (.nd (.lf 35 82 2 2) (.lf 5 89 3 6)))
  (.nd (.nd (.lf 43 78 5 20) (.lf 5 89 4 8)) (.nd (.lf 27 85 1 1) (.lf 27 85 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 30 84 1 1) (.lf 6 89 1 1)) (.nd (.lf 6 89 2 2) (.lf 27 85 3 6)))
  (.nd (.nd (.lf 35 82 6 12) (.lf 30 84 3 6)) (.nd (.lf 6 89 3 6) (.lf 30 84 4 8))))
  (.nd
  (.nd (.nd (.lf 6 89 4 8) (.lf 5 89 5 20)) (.nd (.lf 2 89 7 42) (.lf 30 84 6 12)))
  (.nd (.nd (.lf 35 82 5 20) (.lf 15 88 1 1)) (.nd (.lf 7 89 1 1) (.lf 7 89 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 86 1 1) (.lf 24 86 2 2)) (.nd (.lf 15 88 3 6) (.lf 7 89 3 6)))
  (.nd (.nd (.lf 50 74 1 1) (.lf 50 74 2 2)) (.nd (.lf 33 83 1 1) (.lf 33 83 2 2))))
  (.nd
  (.nd (.nd (.lf 15 88 6 12) (.lf 50 74 3 6)) (.nd (.lf 48 75 9 54) (.lf 33 83 3 6)))
  (.nd (.nd (.lf 4 89 12 48) (.lf 8 89 1 1)) (.nd (.lf 8 89 2 2) (.lf 50 74 6 12))))))))

private def sqtChunk_61 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 58 68 1 1) (.lf 58 68 2 2)) (.nd (.lf 8 89 3 6) (.lf 24 86 5 20)))
  (.nd (.nd (.lf 8 89 4 8) (.lf 53 72 1 1)) (.nd (.lf 53 72 2 2) (.lf 58 68 4 8))))
  (.nd
  (.nd (.nd (.lf 8 89 6 12) (.lf 33 83 5 20)) (.nd (.lf 53 72 3 6) (.lf 58 68 6 12)))
  (.nd (.nd (.lf 16 88 1 1) (.lf 16 88 2 2)) (.nd (.lf 9 89 1 1) (.lf 9 89 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 89 5 20) (.lf 38 81 1 1)) (.nd (.lf 38 81 2 2) (.lf 9 89 3 6)))
  (.nd (.nd (.lf 15 88 10 40) (.lf 28 85 1 1)) (.nd (.lf 21 87 1 1) (.lf 21 87 2 2))))
  (.nd
  (.nd (.nd (.lf 38 81 4 8) (.lf 9 89 6 12)) (.nd (.lf 28 85 3 6) (.lf 21 87 3 6)))
  (.nd (.nd (.lf 28 85 4 8) (.lf 31 84 1 1)) (.nd (.lf 31 84 2 2) (.lf 16 88 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 36 82 1 1) (.lf 10 89 1 1)) (.nd (.lf 10 89 2 2) (.lf 7 89 9 54)))
  (.nd (.nd (.lf 31 84 4 8) (.lf 36 82 3 6)) (.nd (.lf 49 75 1 1) (.lf 49 75 2 2))))
  (.nd
  (.nd (.nd (.lf 10 89 4 8) (.lf 21 87 5 20)) (.nd (.lf 0 89 11 110) (.lf 49 75 3 6)))
  (.nd (.nd (.lf 10 89 6 12) (.lf 17 88 1 1)) (.nd (.lf 17 88 2 2) (.lf 58 68 12 48)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 56 70 1 1) (.lf 56 70 2 2)) (.nd (.lf 17 88 3 6) (.lf 36 82 5 20)))
  (.nd (.nd (.lf 17 88 4 8) (.lf 56 70 3 6)) (.nd (.lf 11 89 1 1) (.lf 11 89 2 2))))
  (.nd
  (.nd (.nd (.lf 17 88 6 12) (.lf 34 83 1 1)) (.nd (.lf 34 83 2 2) (.lf 11 89 3 6)))
  (.nd (.nd (.lf 31 84 8 32) (.lf 11 89 4 8)) (.nd (.lf 34 83 3 6) (.lf 21 87 7 42)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 34 83 4 8) (.lf 22 87 1 1)) (.nd (.lf 22 87 2 2) (.lf 56 70 5 20)))
  (.nd (.nd (.lf 34 83 6 12) (.lf 49 75 8 32)) (.nd (.lf 22 87 3 6) (.lf 36 82 10 40))))
  (.nd
  (.nd (.nd (.lf 22 87 4 8) (.lf 11 89 5 20)) (.nd (.lf 10 89 7 42) (.lf 21 87 9 54)))
  (.nd (.nd (.lf 34 83 5 20) (.lf 12 89 1 1)) (.nd (.lf 29 85 1 1) (.lf 29 85 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 88 1 1) (.lf 62 65 1 1)) (.nd (.lf 62 65 2 2) (.lf 29 85 3 6)))
  (.nd (.nd (.lf 26 86 1 1) (.lf 26 86 2 2)) (.nd (.lf 62 65 3 6) (.lf 18 88 4 8))))
  (.nd
  (.nd (.nd (.lf 62 65 4 8) (.lf 51 74 1 1)) (.nd (.lf 51 74 2 2) (.lf 26 86 4 8)))
  (.nd (.nd (.lf 32 84 1 1) (.lf 41 80 1 1)) (.nd (.lf 39 81 1 1) (.lf 39 81 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 51 74 4 8) (.lf 32 84 3 6)) (.nd (.lf 41 80 3 6) (.lf 39 81 3 6)))
  (.nd (.nd (.lf 41 80 4 8) (.lf 60 67 1 1)) (.nd (.lf 13 89 1 1) (.lf 13 89 2 2))))
  (.nd
  (.nd (.nd (.lf 41 80 6 12) (.lf 37 82 1 1)) (.nd (.lf 37 82 2 2) (.lf 13 89 3 6)))
  (.nd (.nd (.lf 60 67 4 8) (.lf 13 89 4 8)) (.nd (.lf 23 87 1 1) (.lf 23 87 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 0 90 1 1) (.lf 1 90 1 1)) (.nd (.lf 1 90 2 2) (.lf 23 87 3 6)))
  (.nd (.nd (.lf 2 90 1 1) (.lf 19 88 1 1)) (.nd (.lf 19 88 2 2) (.lf 0 90 4 8))))
  (.nd
  (.nd (.nd (.lf 1 90 4 8) (.lf 3 90 1 1)) (.nd (.lf 3 90 2 2) (.lf 2 90 4 8)))
  (.nd (.nd (.lf 19 88 4 8) (.lf 26 86 7 42)) (.nd (.lf 35 83 1 1) (.lf 35 83 2 2))))))))

private def sqtChunk_62 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 90 1 1) (.lf 14 89 1 1)) (.nd (.lf 14 89 2 2) (.lf 35 83 3 6)))
  (.nd (.nd (.lf 1 90 5 20) (.lf 4 90 3 6)) (.nd (.lf 14 89 3 6) (.lf 4 90 4 8))))
  (.nd
  (.nd (.nd (.lf 14 89 4 8) (.lf 5 90 1 1)) (.nd (.lf 5 90 2 2) (.lf 4 90 6 12)))
  (.nd (.nd (.lf 3 90 5 20) (.lf 23 87 8 32)) (.nd (.lf 5 90 3 6) (.lf 13 89 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 5 90 4 8) (.lf 35 83 5 20)) (.nd (.lf 37 82 7 42) (.lf 4 90 5 20)))
  (.nd (.nd (.lf 6 90 1 1) (.lf 6 90 2 2)) (.nd (.lf 47 77 1 1) (.lf 47 77 2 2))))
  (.nd
  (.nd (.nd (.lf 3 90 8 32) (.lf 6 90 3 6)) (.nd (.lf 1 90 7 42) (.lf 47 77 3 6)))
  (.nd (.nd (.lf 20 88 1 1) (.lf 24 87 1 1)) (.nd (.lf 15 89 1 1) (.lf 15 89 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 89 8 32) (.lf 7 90 1 1)) (.nd (.lf 7 90 2 2) (.lf 15 89 3 6)))
  (.nd (.nd (.lf 24 87 4 8) (.lf 15 89 4 8)) (.nd (.lf 7 90 3 6) (.lf 6 90 5 20))))
  (.nd
  (.nd (.nd (.lf 7 90 4 8) (.lf 47 77 5 20)) (.nd (.lf 14 89 7 42) (.lf 12 88 17 272)))
  (.nd (.nd (.lf 7 90 6 12) (.lf 40 81 1 1)) (.nd (.lf 40 81 2 2) (.lf 20 88 5 20)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 90 1 1) (.lf 8 90 2 2)) (.nd (.lf 40 81 3 6) (.lf 6 90 8 32)))
  (.nd (.nd (.lf 38 82 1 1) (.lf 38 82 2 2)) (.nd (.lf 14 89 9 54) (.lf 8 90 4 8))))
  (.nd
  (.nd (.nd (.lf 40 81 6 12) (.lf 38 82 3 6)) (.nd (.lf 12 89 11 110) (.lf 38 82 4 8)))
  (.nd (.nd (.lf 24 87 8 32) (.lf 16 89 1 1)) (.nd (.lf 16 89 2 2) (.lf 38 82 6 12)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 28 86 1 1) (.lf 9 90 1 1)) (.nd (.lf 9 90 2 2) (.lf 8 90 5 20)))
  (.nd (.nd (.lf 16 89 4 8) (.lf 21 88 1 1)) (.nd (.lf 31 85 1 1) (.lf 31 85 2 2))))
  (.nd
  (.nd (.nd (.lf 9 90 4 8) (.lf 6 90 9 54)) (.nd (.lf 21 88 3 6) (.lf 31 85 3 6)))
  (.nd (.nd (.lf 64 64 1 1) (.lf 64 64 2 2)) (.nd (.lf 25 87 1 1) (.lf 25 87 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 89 5 20) (.lf 64 64 3 6)) (.nd (.lf 24 87 9 54) (.lf 25 87 3 6)))
  (.nd (.nd (.lf 10 90 1 1) (.lf 10 90 2 2)) (.nd (.lf 40 81 7 42) (.lf 64 64 6 12))))
  (.nd
  (.nd (.nd (.lf 21 88 5 20) (.lf 10 90 3 6)) (.nd (.lf 11 88 19 342) (.lf 10 90 4 8)))
  (.nd (.nd (.lf 16 89 8 32) (.lf 55 72 1 1)) (.nd (.lf 17 89 1 1) (.lf 17 89 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 34 84 1 1) (.lf 34 84 2 2)) (.nd (.lf 55 72 3 6) (.lf 17 89 3 6)))
  (.nd (.nd (.lf 55 72 4 8) (.lf 34 84 3 6)) (.nd (.lf 16 89 7 42) (.lf 34 84 4 8))))
  (.nd
  (.nd (.nd (.lf 55 72 6 12) (.lf 11 90 1 1)) (.nd (.lf 11 90 2 2) (.lf 34 84 6 12)))
  (.nd (.nd (.lf 60 68 1 1) (.lf 60 68 2 2)) (.nd (.lf 51 75 1 1) (.lf 51 75 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 88 1 1) (.lf 22 88 2 2)) (.nd (.lf 16 89 9 54) (.lf 51 75 3 6)))
  (.nd (.nd (.lf 11 90 6 12) (.lf 48 77 1 1)) (.nd (.lf 48 77 2 2) (.lf 22 88 4 8))))
  (.nd
  (.nd (.nd (.lf 41 80 13 156) (.lf 29 86 1 1)) (.nd (.lf 29 86 2 2) (.lf 22 88 6 12)))
  (.nd (.nd (.lf 48 77 4 8) (.lf 10 90 7 42)) (.nd (.lf 41 81 1 1) (.lf 41 81 2 2))))))))

private def sqtChunk_63 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 90 1 1) (.lf 18 89 1 1)) (.nd (.lf 18 89 2 2) (.lf 41 81 3 6)))
  (.nd (.nd (.lf 29 86 6 12) (.lf 32 85 1 1)) (.nd (.lf 32 85 2 2) (.lf 12 90 4 8))))
  (.nd
  (.nd (.nd (.lf 18 89 4 8) (.lf 41 81 6 12)) (.nd (.lf 32 85 3 6) (.lf 12 90 6 12)))
  (.nd (.nd (.lf 32 85 4 8) (.lf 51 75 8 32)) (.nd (.lf 37 83 1 1) (.lf 37 83 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 32 85 6 12) (.lf 41 81 5 20)) (.nd (.lf 11 90 7 42) (.lf 37 83 3 6)))
  (.nd (.nd (.lf 58 70 1 1) (.lf 58 70 2 2)) (.nd (.lf 45 79 1 1) (.lf 45 79 2 2))))
  (.nd
  (.nd (.nd (.lf 32 85 5 20) (.lf 13 90 1 1)) (.nd (.lf 13 90 2 2) (.lf 45 79 3 6)))
  (.nd (.nd (.lf 48 77 10 40) (.lf 23 88 1 1)) (.nd (.lf 23 88 2 2) (.lf 58 70 6 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 50 76 1 1) (.lf 50 76 2 2)) (.nd (.lf 23 88 3 6) (.lf 51 75 9 54)))
  (.nd (.nd (.lf 23 88 4 8) (.lf 0 91 1 1)) (.nd (.lf 1 91 1 1) (.lf 1 91 2 2))))
  (.nd
  (.nd (.nd (.lf 23 88 6 12) (.lf 2 91 1 1)) (.nd (.lf 2 91 2 2) (.lf 1 91 3 6)))
  (.nd (.nd (.lf 0 91 4 8) (.lf 1 91 4 8)) (.nd (.lf 3 91 1 1) (.lf 3 91 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 2 91 4 8) (.lf 47 78 1 1)) (.nd (.lf 47 78 2 2) (.lf 3 91 3 6)))
  (.nd (.nd (.lf 14 90 1 1) (.lf 4 91 1 1)) (.nd (.lf 27 87 1 1) (.lf 27 87 2 2))))
  (.nd
  (.nd (.nd (.lf 47 78 4 8) (.lf 14 90 3 6)) (.nd (.lf 4 91 3 6) (.lf 27 87 3 6)))
  (.nd (.nd (.lf 4 91 4 8) (.lf 27 87 4 8)) (.nd (.lf 5 91 1 1) (.lf 5 91 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 4 91 6 12) (.lf 3 91 5 20)) (.nd (.lf 13 90 7 42) (.lf 5 91 3 6)))
  (.nd (.nd (.lf 47 78 5 20) (.lf 5 91 4 8)) (.nd (.lf 33 85 1 1) (.lf 33 85 2 2))))
  (.nd
  (.nd (.nd (.lf 4 91 5 20) (.lf 6 91 1 1)) (.nd (.lf 6 91 2 2) (.lf 33 85 3 6)))
  (.nd (.nd (.lf 24 88 1 1) (.lf 20 89 1 1)) (.nd (.lf 20 89 2 2) (.lf 1 91 7 42)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 40 82 1 1) (.lf 15 90 1 1)) (.nd (.lf 15 90 2 2) (.lf 24 88 4 8)))
  (.nd (.nd (.lf 20 89 4 8) (.lf 52 75 1 1)) (.nd (.lf 7 91 1 1) (.lf 7 91 2 2))))
  (.nd
  (.nd (.nd (.lf 15 90 4 8) (.lf 38 83 1 1)) (.nd (.lf 38 83 2 2) (.lf 7 91 3 6)))
  (.nd (.nd (.lf 44 80 1 1) (.lf 44 80 2 2)) (.nd (.lf 38 83 3 6) (.lf 24 88 5 20))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 38 83 4 8) (.lf 44 80 3 6)) (.nd (.lf 48 77 11 110) (.lf 44 80 4 8)))
  (.nd (.nd (.lf 15 90 5 20) (.lf 8 91 1 1)) (.nd (.lf 8 91 2 2) (.lf 44 80 6 12))))
  (.nd
  (.nd (.nd (.lf 52 75 5 20) (.lf 7 91 5 20)) (.nd (.lf 8 91 3 6) (.lf 24 88 8 32)))
  (.nd (.nd (.lf 36 84 1 1) (.lf 28 87 1 1)) (.nd (.lf 55 73 1 1) (.lf 55 73 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 90 1 1) (.lf 31 86 1 1)) (.nd (.lf 31 86 2 2) (.lf 55 73 3 6)))
  (.nd (.nd (.lf 28 87 4 8) (.lf 60 69 1 1)) (.nd (.lf 9 91 1 1) (.lf 9 91 2 2))))
  (.nd
  (.nd (.nd (.lf 31 86 4 8) (.lf 55 73 6 12)) (.nd (.lf 60 69 3 6) (.lf 9 91 3 6)))
  (.nd (.nd (.lf 60 69 4 8) (.lf 25 88 1 1)) (.nd (.lf 25 88 2 2) (.lf 36 84 5 20))))))))

private def sqTotTree8192 : SqTotTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (sqtChunk_0) (sqtChunk_1)) (.nd (sqtChunk_2) (sqtChunk_3)))
  (.nd (.nd (sqtChunk_4) (sqtChunk_5)) (.nd (sqtChunk_6) (sqtChunk_7))))
  (.nd
  (.nd (.nd (sqtChunk_8) (sqtChunk_9)) (.nd (sqtChunk_10) (sqtChunk_11)))
  (.nd (.nd (sqtChunk_12) (sqtChunk_13)) (.nd (sqtChunk_14) (sqtChunk_15)))))
  (.nd
  (.nd
  (.nd (.nd (sqtChunk_16) (sqtChunk_17)) (.nd (sqtChunk_18) (sqtChunk_19)))
  (.nd (.nd (sqtChunk_20) (sqtChunk_21)) (.nd (sqtChunk_22) (sqtChunk_23))))
  (.nd
  (.nd (.nd (sqtChunk_24) (sqtChunk_25)) (.nd (sqtChunk_26) (sqtChunk_27)))
  (.nd (.nd (sqtChunk_28) (sqtChunk_29)) (.nd (sqtChunk_30) (sqtChunk_31))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (sqtChunk_32) (sqtChunk_33)) (.nd (sqtChunk_34) (sqtChunk_35)))
  (.nd (.nd (sqtChunk_36) (sqtChunk_37)) (.nd (sqtChunk_38) (sqtChunk_39))))
  (.nd
  (.nd (.nd (sqtChunk_40) (sqtChunk_41)) (.nd (sqtChunk_42) (sqtChunk_43)))
  (.nd (.nd (sqtChunk_44) (sqtChunk_45)) (.nd (sqtChunk_46) (sqtChunk_47)))))
  (.nd
  (.nd
  (.nd (.nd (sqtChunk_48) (sqtChunk_49)) (.nd (sqtChunk_50) (sqtChunk_51)))
  (.nd (.nd (sqtChunk_52) (sqtChunk_53)) (.nd (sqtChunk_54) (sqtChunk_55))))
  (.nd
  (.nd (.nd (sqtChunk_56) (sqtChunk_57)) (.nd (sqtChunk_58) (sqtChunk_59)))
  (.nd (.nd (sqtChunk_60) (sqtChunk_61)) (.nd (sqtChunk_62) (sqtChunk_63)))))))

private theorem cert_sqtot_8192 : checkSqTotTree 13 181 sqTotTree8192 = true := by decide +kernel

theorem OMA.solution : OMA.R_mo_316298_R1_H2_R1.H1 := by
  intro n hn180 hn_top
  have hi : n - 181 < 2 ^ 13 := by omega
  have h := checkSqTotTree_sound 13 181 sqTotTree8192 cert_sqtot_8192 (n - 181) hi
  have hidx : 181 + (n - 181) = n := by omega
  rwa [hidx] at h
