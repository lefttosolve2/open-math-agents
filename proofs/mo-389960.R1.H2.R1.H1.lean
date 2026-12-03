import OMAReductions.R_mo_389960_R1_H2_R1
import Mathlib

/-!
# Chunked Balanced Binary Witness Tree Certificate for `OMA.R_mo_389960_R1_H2_R1.H1`

Certifies Zhi-Wei Sun's Four Weighted Cubes Conjecture across all `181 ≤ n ≤ 8372` (`8192` integers,
`46.5×` beyond `180`) using 64 independent 128-leaf chunks of 5-bit witnesses `(a, b, c, d ≤ 25)`.
-/

private inductive CubeTree where
  | lf : ℕ → ℕ → ℕ → ℕ → CubeTree
  | nd : CubeTree → CubeTree → CubeTree

private def checkCubeLeaf (n : ℕ) : CubeTree → Bool
  | .lf a b c d =>
    Nat.ble (max b 1) a &&
    Nat.ble (max d 1) c &&
    Nat.beq n ((3 * (a * a * a + b * b * b) + (c * c * c + d * d * d)) / 6)
  | .nd _ _ => false

private lemma checkCubeLeaf_sound (n : ℕ) (tr : CubeTree) (hok : checkCubeLeaf n tr = true) :
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      n = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  cases tr with
  | lf a b c d =>
    simp only [checkCubeLeaf, Bool.and_assoc] at hok
    rcases Bool.and_eq_true_iff.mp hok with ⟨hab_b, hrest⟩
    rcases Bool.and_eq_true_iff.mp hrest with ⟨hcd_b, hdiv_b⟩
    have hab : max b 1 ≤ a := Nat.ble_eq.mp hab_b
    have hcd : max d 1 ≤ c := Nat.ble_eq.mp hcd_b
    have hdiv : n = (3 * (a * a * a + b * b * b) + (c * c * c + d * d * d)) / 6 :=
      Nat.eq_of_beq_eq_true hdiv_b
    refine ⟨a, b, c, d, hab, hcd, ?_⟩
    have hp : 3 * (a * a * a + b * b * b) + (c * c * c + d * d * d) =
        3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3) := by ring
    rwa [← hp]
  | nd _ _ => simp [checkCubeLeaf] at hok

private def checkCubeTree : ℕ → ℕ → CubeTree → Bool
  | 0, n, tr => checkCubeLeaf n tr
  | k + 1, n, .nd l r =>
    match checkCubeTree k n l with
    | false => false
    | true => checkCubeTree k (n + Nat.pow 2 k) r
  | _ + 1, _, _ => false

private lemma checkCubeTree_sound (k : ℕ) :
    ∀ (n : ℕ) (tr : CubeTree), checkCubeTree k n tr = true →
      ∀ i < 2 ^ k,
        ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
          n + i = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  induction k with
  | zero =>
    intro n tr hok i hi
    simp only [checkCubeTree, pow_zero] at hok hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [add_zero]
    exact checkCubeLeaf_sound n tr hok
  | succ k ih =>
    intro n tr hok i hi
    cases tr with
    | lf _ _ _ _ => simp [checkCubeTree] at hok
    | nd l r =>
      simp only [checkCubeTree] at hok
      cases hl : checkCubeTree k n l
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

private def cbChunk_0 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 7 2 3 2) (.lf 7 0 4 0)) (.nd (.lf 7 0 4 2) (.lf 7 2 3 3)))
  (.nd (.nd (.lf 7 3 1 0) (.lf 7 3 2 0)) (.nd (.lf 7 3 2 2) (.lf 4 3 8 7))))
  (.nd
  (.nd (.nd (.lf 7 3 3 0) (.lf 7 3 3 2)) (.nd (.lf 6 5 4 4) (.lf 7 0 4 4)))
  (.nd (.nd (.lf 7 1 4 4) (.lf 7 3 3 3)) (.nd (.lf 7 3 4 0) (.lf 7 2 4 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 7 3 4 2) (.lf 6 4 7 2)) (.nd (.lf 6 3 7 5) (.lf 7 3 4 3)))
  (.nd (.nd (.lf 6 4 7 3) (.lf 6 5 5 4)) (.nd (.lf 7 4 1 0) (.lf 7 4 2 0))))
  (.nd
  (.nd (.nd (.lf 7 4 2 1) (.lf 7 4 2 2)) (.nd (.lf 7 3 5 2) (.lf 7 4 3 0)))
  (.nd (.nd (.lf 7 4 3 2) (.lf 7 3 5 3)) (.nd (.lf 7 2 6 0) (.lf 7 4 3 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 7 0 5 5) (.lf 7 4 4 0)) (.nd (.lf 7 4 4 2) (.lf 6 6 1 0)))
  (.nd (.nd (.lf 6 6 2 0) (.lf 6 6 2 2)) (.nd (.lf 4 0 10 5) (.lf 6 6 3 0))))
  (.nd
  (.nd (.nd (.lf 6 6 3 2) (.lf 7 3 6 2)) (.nd (.lf 4 2 10 5) (.lf 7 4 4 4)))
  (.nd (.nd (.lf 6 6 3 3) (.lf 6 6 4 0)) (.nd (.lf 6 5 6 5) (.lf 6 6 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 7 1 7 0) (.lf 7 0 7 2)) (.nd (.lf 6 6 4 3) (.lf 7 2 6 5)))
  (.nd (.nd (.lf 7 0 7 3) (.lf 7 5 1 0)) (.nd (.lf 7 5 2 0) (.lf 7 5 2 2))))
  (.nd
  (.nd (.nd (.lf 6 6 4 4) (.lf 7 5 3 0)) (.nd (.lf 7 5 3 2) (.lf 7 4 6 2)))
  (.nd (.nd (.lf 6 6 5 3) (.lf 6 5 6 6)) (.nd (.lf 7 5 3 3) (.lf 7 5 4 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 7 4 5 5) (.lf 7 5 4 2)) (.nd (.lf 6 6 5 4) (.lf 6 5 7 5)))
  (.nd (.nd (.lf 7 5 4 3) (.lf 7 4 6 4)) (.nd (.lf 6 1 8 7) (.lf 6 6 6 0))))
  (.nd
  (.nd (.nd (.lf 6 6 6 2) (.lf 7 5 5 0)) (.nd (.lf 7 5 4 4) (.lf 8 0 1 0)))
  (.nd (.nd (.lf 8 0 2 0) (.lf 8 1 2 1)) (.nd (.lf 8 1 2 2) (.lf 8 2 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 2 2 0) (.lf 8 2 2 2)) (.nd (.lf 7 3 7 5) (.lf 8 2 3 0)))
  (.nd (.nd (.lf 8 2 3 2) (.lf 8 0 4 0)) (.nd (.lf 8 1 4 0) (.lf 8 0 4 2))))
  (.nd
  (.nd (.nd (.lf 8 3 1 0) (.lf 8 3 2 0)) (.nd (.lf 8 3 2 1) (.lf 8 3 2 2)))
  (.nd (.nd (.lf 6 6 7 0) (.lf 8 3 3 0)) (.nd (.lf 8 3 3 2) (.lf 8 0 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 8 0 4 4) (.lf 8 3 3 3)) (.nd (.lf 7 6 1 0) (.lf 7 6 2 0)))
  (.nd (.nd (.lf 7 6 2 1) (.lf 7 6 2 2)) (.nd (.lf 6 6 7 4) (.lf 7 6 3 0))))
  (.nd
  (.nd (.nd (.lf 7 6 3 2) (.lf 7 1 7 7)) (.nd (.lf 8 0 5 4) (.lf 8 4 1 0)))
  (.nd (.nd (.lf 8 4 2 0) (.lf 8 4 2 2)) (.nd (.lf 7 6 4 2) (.lf 8 4 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 4 3 2) (.lf 7 6 4 3)) (.nd (.lf 7 5 7 3) (.lf 8 2 6 0)))
  (.nd (.nd (.lf 8 4 3 3) (.lf 8 4 4 0)) (.nd (.lf 7 3 7 7) (.lf 8 4 4 2))))
  (.nd
  (.nd (.nd (.lf 7 6 5 2) (.lf 8 0 6 4)) (.nd (.lf 8 4 4 3) (.lf 7 6 5 3)))
  (.nd (.nd (.lf 8 3 6 0) (.lf 8 3 6 2)) (.nd (.lf 7 3 9 2) (.lf 8 4 5 0))))))))

private def cbChunk_1 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 8 4 4 4) (.lf 8 4 5 2)) (.nd (.lf 7 6 5 4) (.lf 8 0 6 5)))
  (.nd (.nd (.lf 8 4 5 3) (.lf 8 0 7 2)) (.nd (.lf 7 6 6 0) (.lf 7 6 6 2))))
  (.nd
  (.nd (.nd (.lf 8 2 7 0) (.lf 8 5 1 0)) (.nd (.lf 8 5 2 0) (.lf 8 5 2 1)))
  (.nd (.nd (.lf 8 5 2 2) (.lf 6 6 8 5)) (.nd (.lf 8 5 3 0) (.lf 8 5 3 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 4 6 2) (.lf 7 6 6 4)) (.nd (.lf 8 5 3 3) (.lf 8 4 6 3)))
  (.nd (.nd (.lf 8 5 4 0) (.lf 8 5 4 2)) (.nd (.lf 8 3 7 3) (.lf 8 2 6 6))))
  (.nd
  (.nd (.nd (.lf 8 5 4 3) (.lf 8 4 6 4)) (.nd (.lf 7 4 9 4) (.lf 7 6 6 5)))
  (.nd (.nd (.lf 8 3 7 4) (.lf 7 6 7 2)) (.nd (.lf 8 5 4 4) (.lf 8 5 5 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 8 3 6 6) (.lf 8 1 8 1)) (.nd (.lf 7 7 1 0) (.lf 7 7 2 0)))
  (.nd (.nd (.lf 7 7 2 2) (.lf 8 4 7 2)) (.nd (.lf 7 7 3 0) (.lf 7 7 3 2))))
  (.nd
  (.nd (.nd (.lf 8 4 7 3) (.lf 8 5 5 4)) (.nd (.lf 7 6 6 6) (.lf 7 7 3 3)))
  (.nd (.nd (.lf 7 7 4 0) (.lf 8 5 6 0)) (.nd (.lf 7 7 4 2) (.lf 8 3 8 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 7 6 7 5) (.lf 7 7 4 3)) (.nd (.lf 8 5 6 3) (.lf 8 5 5 5)))
  (.nd (.nd (.lf 7 4 9 6) (.lf 8 3 7 6)) (.nd (.lf 7 7 5 0) (.lf 8 6 1 0))))
  (.nd
  (.nd (.nd (.lf 9 1 1 0) (.lf 9 1 2 0)) (.nd (.lf 9 0 2 2) (.lf 9 2 1 0)))
  (.nd (.nd (.lf 9 2 2 0) (.lf 9 2 2 1)) (.nd (.lf 9 2 2 2) (.lf 7 6 7 6)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 2 3 0) (.lf 9 2 3 2)) (.nd (.lf 9 0 4 0) (.lf 8 6 4 2)))
  (.nd (.nd (.lf 9 2 3 3) (.lf 9 3 1 0)) (.nd (.lf 9 3 2 0) (.lf 9 3 2 2))))
  (.nd
  (.nd (.nd (.lf 8 4 7 6) (.lf 9 3 3 0)) (.nd (.lf 9 3 3 2) (.lf 8 6 5 0)))
  (.nd (.nd (.lf 8 6 4 4) (.lf 9 1 4 4)) (.nd (.lf 9 3 3 3) (.lf 9 3 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 9 2 4 4) (.lf 9 3 4 2)) (.nd (.lf 8 3 9 0) (.lf 8 3 9 2)))
  (.nd (.nd (.lf 9 3 4 3) (.lf 8 4 8 5)) (.nd (.lf 8 6 5 4) (.lf 9 4 1 0))))
  (.nd
  (.nd (.nd (.lf 9 4 2 0) (.lf 9 4 2 1)) (.nd (.lf 9 4 2 2) (.lf 9 3 5 2)))
  (.nd (.nd (.lf 9 4 3 0) (.lf 9 4 3 2)) (.nd (.lf 9 3 5 3) (.lf 9 2 6 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 4 3 3) (.lf 9 0 5 5)) (.nd (.lf 9 4 4 0) (.lf 9 4 4 2)))
  (.nd (.nd (.lf 9 3 5 4) (.lf 9 2 5 5)) (.nd (.lf 9 4 4 3) (.lf 8 3 8 7))))
  (.nd
  (.nd (.nd (.lf 8 0 9 6) (.lf 9 3 6 0)) (.nd (.lf 9 3 6 2) (.lf 6 0 12 5)))
  (.nd (.nd (.lf 9 4 4 4) (.lf 9 4 5 2)) (.nd (.lf 9 3 5 5) (.lf 8 6 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 9 4 5 3) (.lf 9 1 7 0)) (.nd (.lf 9 0 7 2) (.lf 9 3 6 4)))
  (.nd (.nd (.lf 9 2 6 5) (.lf 9 0 7 3)) (.nd (.lf 9 5 1 0) (.lf 9 5 2 0))))
  (.nd
  (.nd (.nd (.lf 8 7 2 1) (.lf 8 7 2 2)) (.nd (.lf 9 5 3 0) (.lf 8 7 3 0)))
  (.nd (.nd (.lf 8 7 3 2) (.lf 9 3 6 5)) (.nd (.lf 9 3 7 0) (.lf 9 5 3 3))))))))

private def cbChunk_2 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 5 4 0) (.lf 8 7 4 0)) (.nd (.lf 9 5 4 2) (.lf 9 2 6 6)))
  (.nd (.nd (.lf 8 5 9 2) (.lf 9 5 4 3)) (.nd (.lf 9 4 6 4) (.lf 8 5 9 3))))
  (.nd
  (.nd (.nd (.lf 9 3 7 4) (.lf 9 2 7 5)) (.nd (.lf 9 5 5 0) (.lf 9 5 4 4)))
  (.nd (.nd (.lf 9 5 5 2) (.lf 9 3 6 6)) (.nd (.lf 9 0 8 2) (.lf 9 5 5 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 9 4 6 5) (.lf 9 2 8 1)) (.nd (.lf 9 4 7 2) (.lf 9 3 7 5)))
  (.nd (.nd (.lf 8 6 7 6) (.lf 9 5 5 4)) (.nd (.lf 8 7 5 4) (.lf 8 6 8 4))))
  (.nd
  (.nd (.nd (.lf 9 2 7 6) (.lf 8 0 9 8)) (.nd (.lf 9 5 6 0) (.lf 9 5 6 2)))
  (.nd (.nd (.lf 7 7 9 2) (.lf 8 4 9 7)) (.nd (.lf 9 5 6 3) (.lf 9 5 5 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 8 7 5 5) (.lf 8 6 8 5)) (.nd (.lf 9 3 7 6) (.lf 9 6 1 0)))
  (.nd (.nd (.lf 9 6 2 0) (.lf 9 6 2 1)) (.nd (.lf 9 6 2 2) (.lf 8 5 9 6))))
  (.nd
  (.nd (.nd (.lf 9 6 3 0) (.lf 9 6 3 2)) (.nd (.lf 9 1 7 7) (.lf 8 1 10 7)))
  (.nd (.nd (.lf 9 6 3 3) (.lf 9 2 7 7)) (.nd (.lf 9 6 4 0) (.lf 9 6 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 9 5 7 2) (.lf 8 7 7 2)) (.nd (.lf 9 6 4 3) (.lf 9 5 7 3)))
  (.nd (.nd (.lf 8 7 7 3) (.lf 9 2 9 0)) (.nd (.lf 9 2 9 2) (.lf 9 3 7 7))))
  (.nd
  (.nd (.nd (.lf 9 6 4 4) (.lf 9 6 5 2)) (.nd (.lf 8 7 7 4) (.lf 8 6 9 4)))
  (.nd (.nd (.lf 9 6 5 3) (.lf 8 0 11 5)) (.nd (.lf 9 5 6 6) (.lf 10 0 1 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 0 2 0) (.lf 10 1 2 1)) (.nd (.lf 10 1 2 2) (.lf 10 2 1 0)))
  (.nd (.nd (.lf 10 2 2 0) (.lf 10 2 2 2)) (.nd (.lf 9 0 8 7) (.lf 10 2 3 0))))
  (.nd
  (.nd (.nd (.lf 10 2 3 2) (.lf 10 0 4 0)) (.nd (.lf 10 1 4 0) (.lf 8 8 1 0)))
  (.nd (.nd (.lf 10 3 1 0) (.lf 10 3 2 0)) (.nd (.lf 10 3 2 1) (.lf 10 3 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 8 8 3 2) (.lf 10 3 3 0)) (.nd (.lf 10 3 3 2) (.lf 10 0 5 0)))
  (.nd (.nd (.lf 8 8 3 3) (.lf 10 3 3 3)) (.nd (.lf 9 5 8 4) (.lf 10 3 4 0))))
  (.nd
  (.nd (.nd (.lf 10 3 4 2) (.lf 10 2 5 2)) (.nd (.lf 8 8 4 3) (.lf 10 3 4 3)))
  (.nd (.nd (.lf 10 2 5 3) (.lf 8 6 10 0)) (.nd (.lf 10 0 5 4) (.lf 10 4 1 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 4 2 0) (.lf 10 4 2 2)) (.nd (.lf 10 3 5 2) (.lf 9 7 1 0)))
  (.nd (.nd (.lf 9 7 2 0) (.lf 9 7 2 2)) (.nd (.lf 9 4 8 7) (.lf 9 7 3 0))))
  (.nd
  (.nd (.nd (.lf 9 7 3 2) (.lf 10 4 4 0)) (.nd (.lf 8 8 5 4) (.lf 10 4 4 2)))
  (.nd (.nd (.lf 9 7 3 3) (.lf 9 7 4 0)) (.nd (.lf 10 4 4 3) (.lf 9 7 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 3 6 0) (.lf 10 3 6 2)) (.nd (.lf 9 7 4 3) (.lf 10 4 5 0)))
  (.nd (.nd (.lf 10 4 4 4) (.lf 10 4 5 2)) (.nd (.lf 10 3 5 5) (.lf 9 7 5 0))))
  (.nd
  (.nd (.nd (.lf 9 7 4 4) (.lf 9 7 5 2)) (.nd (.lf 10 1 7 2) (.lf 10 3 6 4)))
  (.nd (.nd (.lf 9 7 5 3) (.lf 10 5 1 0)) (.nd (.lf 10 5 2 0) (.lf 10 5 2 1))))))))

private def cbChunk_3 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 5 2 2) (.lf 8 6 10 6)) (.nd (.lf 10 5 3 0) (.lf 10 5 3 2)))
  (.nd (.nd (.lf 10 4 6 2) (.lf 10 3 6 5)) (.nd (.lf 10 5 3 3) (.lf 9 7 6 0))))
  (.nd
  (.nd (.nd (.lf 10 5 4 0) (.lf 10 5 4 2)) (.nd (.lf 10 3 7 3) (.lf 9 7 6 3)))
  (.nd (.nd (.lf 10 5 4 3) (.lf 10 4 6 4)) (.nd (.lf 8 8 7 4) (.lf 9 3 10 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 3 7 4) (.lf 9 7 6 4)) (.nd (.lf 10 5 4 4) (.lf 10 5 5 2)))
  (.nd (.nd (.lf 10 3 6 6) (.lf 9 6 7 7)) (.nd (.lf 10 5 5 3) (.lf 10 4 6 5))))
  (.nd
  (.nd (.nd (.lf 10 4 7 0) (.lf 10 4 7 2)) (.nd (.lf 10 3 7 5) (.lf 9 7 6 5)))
  (.nd (.nd (.lf 9 7 7 0) (.lf 10 5 5 4)) (.nd (.lf 9 6 9 2) (.lf 10 0 8 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 7 7 3) (.lf 10 5 6 0)) (.nd (.lf 10 5 6 2) (.lf 10 3 8 2)))
  (.nd (.nd (.lf 8 8 8 3) (.lf 8 3 10 10)) (.nd (.lf 10 5 6 3) (.lf 10 5 5 5))))
  (.nd
  (.nd (.nd (.lf 8 8 7 6) (.lf 10 3 7 6)) (.nd (.lf 8 6 9 9) (.lf 10 6 1 0)))
  (.nd (.nd (.lf 10 6 2 0) (.lf 10 6 2 2)) (.nd (.lf 9 2 9 9) (.lf 10 6 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 6 3 2) (.lf 9 7 7 5)) (.nd (.lf 9 6 8 7) (.lf 8 6 10 8)))
  (.nd (.nd (.lf 10 6 3 3) (.lf 10 6 4 0)) (.nd (.lf 10 5 6 5) (.lf 9 8 1 0))))
  (.nd
  (.nd (.nd (.lf 9 8 2 0) (.lf 9 8 2 1)) (.nd (.lf 9 8 2 2) (.lf 10 5 7 3)))
  (.nd (.nd (.lf 9 8 3 0) (.lf 9 8 3 2)) (.nd (.lf 10 3 7 7) (.lf 10 6 5 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 8 3 3) (.lf 10 6 5 2)) (.nd (.lf 9 8 4 0) (.lf 9 8 4 2)))
  (.nd (.nd (.lf 10 6 5 3) (.lf 10 5 6 6)) (.nd (.lf 9 8 4 3) (.lf 10 3 9 2))))
  (.nd
  (.nd (.nd (.lf 8 3 13 2) (.lf 10 4 8 5)) (.nd (.lf 10 6 5 4) (.lf 10 5 7 5)))
  (.nd (.nd (.lf 9 8 4 4) (.lf 9 8 5 2)) (.nd (.lf 10 1 8 7) (.lf 10 6 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 9 8 5 3) (.lf 10 4 7 7)) (.nd (.lf 10 5 8 0) (.lf 10 6 6 3)))
  (.nd (.nd (.lf 10 6 5 5) (.lf 9 7 7 7)) (.nd (.lf 9 6 9 7) (.lf 9 8 5 4))))
  (.nd
  (.nd (.nd (.lf 10 4 8 6) (.lf 10 6 6 4)) (.nd (.lf 10 5 7 6) (.lf 9 8 6 0)))
  (.nd (.nd (.lf 9 8 6 2) (.lf 10 5 8 4)) (.nd (.lf 9 5 11 4) (.lf 9 6 10 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 9 8 6 3) (.lf 9 8 5 5)) (.nd (.lf 9 0 12 4) (.lf 10 6 6 5)))
  (.nd (.nd (.lf 11 0 1 0) (.lf 11 1 1 0)) (.nd (.lf 11 1 2 0) (.lf 11 0 2 2))))
  (.nd
  (.nd (.nd (.lf 11 2 1 0) (.lf 11 2 2 0)) (.nd (.lf 10 7 1 0) (.lf 10 7 2 0)))
  (.nd (.nd (.lf 10 7 2 1) (.lf 10 7 2 2)) (.nd (.lf 11 2 3 2) (.lf 10 7 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 7 3 2) (.lf 11 2 3 3)) (.nd (.lf 11 3 1 0) (.lf 11 3 2 0)))
  (.nd (.nd (.lf 11 3 2 2) (.lf 10 7 4 0)) (.nd (.lf 11 3 3 0) (.lf 11 3 3 2))))
  (.nd
  (.nd (.nd (.lf 10 5 9 2) (.lf 10 7 4 3)) (.nd (.lf 11 1 4 4) (.lf 11 3 3 3)))
  (.nd (.nd (.lf 11 3 4 0) (.lf 11 2 4 4)) (.nd (.lf 11 3 4 2) (.lf 10 7 4 4))))))))

private def cbChunk_4 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 7 5 2) (.lf 11 3 4 3)) (.nd (.lf 9 6 11 2) (.lf 10 7 5 3)))
  (.nd (.nd (.lf 11 4 1 0) (.lf 11 4 2 0)) (.nd (.lf 11 4 2 1) (.lf 11 4 2 2))))
  (.nd
  (.nd (.nd (.lf 11 3 5 2) (.lf 11 4 3 0)) (.nd (.lf 11 4 3 2) (.lf 11 3 5 3)))
  (.nd (.nd (.lf 11 2 6 0) (.lf 11 4 3 3)) (.nd (.lf 11 0 5 5) (.lf 11 4 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 4 4 2) (.lf 11 3 5 4)) (.nd (.lf 11 2 5 5) (.lf 11 4 4 3)))
  (.nd (.nd (.lf 10 7 5 5) (.lf 10 6 8 5)) (.nd (.lf 11 3 6 0) (.lf 11 3 6 2))))
  (.nd
  (.nd (.nd (.lf 7 3 13 10) (.lf 11 4 4 4)) (.nd (.lf 11 4 5 2) (.lf 11 3 5 5)))
  (.nd (.nd (.lf 10 0 11 0) (.lf 11 4 5 3)) (.nd (.lf 11 1 7 0) (.lf 11 0 7 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 3 6 4) (.lf 11 2 6 5)) (.nd (.lf 11 0 7 3) (.lf 11 5 1 0)))
  (.nd (.nd (.lf 9 9 1 0) (.lf 9 9 2 0)) (.nd (.lf 9 9 2 2) (.lf 11 5 3 0))))
  (.nd
  (.nd (.nd (.lf 9 9 3 0) (.lf 9 9 3 2)) (.nd (.lf 11 3 6 5) (.lf 11 3 7 0)))
  (.nd (.nd (.lf 11 5 3 3) (.lf 9 9 3 3)) (.nd (.lf 9 9 4 0) (.lf 11 5 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 9 9 4 2) (.lf 9 8 9 0)) (.nd (.lf 11 5 4 3) (.lf 9 9 4 3)))
  (.nd (.nd (.lf 9 3 13 2) (.lf 11 3 7 4)) (.nd (.lf 11 2 7 5) (.lf 11 5 5 0))))
  (.nd
  (.nd (.nd (.lf 11 5 4 4) (.lf 9 9 4 4)) (.nd (.lf 9 9 5 2) (.lf 11 0 8 2)))
  (.nd (.nd (.lf 11 5 5 3) (.lf 9 9 5 3)) (.nd (.lf 11 2 8 1) (.lf 10 8 1 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 10 8 2 0) (.lf 10 8 2 2)) (.nd (.lf 11 5 5 4) (.lf 10 8 3 0)))
  (.nd (.nd (.lf 10 8 3 2) (.lf 11 2 7 6)) (.nd (.lf 9 8 8 7) (.lf 11 5 6 0))))
  (.nd
  (.nd (.nd (.lf 10 8 3 3) (.lf 10 8 4 0)) (.nd (.lf 10 7 8 4) (.lf 10 8 4 2)))
  (.nd (.nd (.lf 11 5 5 5) (.lf 9 9 5 5)) (.nd (.lf 10 8 4 3) (.lf 11 3 7 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 6 1 0) (.lf 11 6 2 0)) (.nd (.lf 11 6 2 1) (.lf 11 6 2 2)))
  (.nd (.nd (.lf 10 8 4 4) (.lf 11 6 3 0)) (.nd (.lf 11 6 3 2) (.lf 11 1 7 7))))
  (.nd
  (.nd (.nd (.lf 10 8 5 3) (.lf 11 6 3 3)) (.nd (.lf 11 2 7 7) (.lf 11 6 4 0)))
  (.nd (.nd (.lf 11 6 4 2) (.lf 9 9 7 0)) (.nd (.lf 10 8 5 4) (.lf 11 6 4 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 5 7 3) (.lf 9 9 7 3)) (.nd (.lf 9 8 8 8) (.lf 10 8 6 0)))
  (.nd (.nd (.lf 10 8 6 2) (.lf 11 6 4 4)) (.nd (.lf 11 6 5 2) (.lf 10 8 6 3))))
  (.nd
  (.nd (.nd (.lf 10 8 5 5) (.lf 11 6 5 3)) (.nd (.lf 9 8 9 7) (.lf 11 5 6 6)))
  (.nd (.nd (.lf 9 9 6 6) (.lf 10 8 6 4)) (.nd (.lf 11 4 8 5) (.lf 8 8 12 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 6 5 4) (.lf 11 5 7 5)) (.nd (.lf 9 9 7 5) (.lf 11 0 8 7)))
  (.nd (.nd (.lf 11 6 6 0) (.lf 11 6 6 2)) (.nd (.lf 11 4 7 7) (.lf 10 8 6 5))))
  (.nd
  (.nd (.nd (.lf 10 8 7 0) (.lf 11 6 6 3)) (.nd (.lf 11 6 5 5) (.lf 8 7 11 10)))
  (.nd (.nd (.lf 10 8 7 3) (.lf 9 9 8 3)) (.nd (.lf 11 4 9 0) (.lf 11 6 6 4))))))))

private def cbChunk_5 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 5 7 6) (.lf 9 9 7 6)) (.nd (.lf 10 8 7 4) (.lf 11 5 8 4)))
  (.nd (.nd (.lf 9 9 8 4) (.lf 7 1 13 12)) (.nd (.lf 11 2 9 6) (.lf 10 8 6 6))))
  (.nd
  (.nd (.nd (.lf 11 4 9 4) (.lf 11 6 6 5)) (.nd (.lf 10 6 10 7) (.lf 11 6 7 2)))
  (.nd (.nd (.lf 11 0 10 2) (.lf 10 8 7 5)) (.nd (.lf 11 6 7 3) (.lf 11 0 8 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 7 1 0) (.lf 11 7 2 0)) (.nd (.lf 11 7 2 2) (.lf 11 4 8 7)))
  (.nd (.nd (.lf 11 7 3 0) (.lf 11 7 3 2)) (.nd (.lf 9 9 7 7) (.lf 11 0 9 7))))
  (.nd
  (.nd (.nd (.lf 11 6 6 6) (.lf 11 7 3 3)) (.nd (.lf 11 7 4 0) (.lf 11 2 9 7)))
  (.nd (.nd (.lf 11 7 4 2) (.lf 9 9 8 6)) (.nd (.lf 11 6 7 5) (.lf 11 7 4 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 0 10 5) (.lf 11 5 9 3)) (.nd (.lf 9 9 9 3) (.lf 11 3 10 4)))
  (.nd (.nd (.lf 11 7 5 0) (.lf 11 7 4 4)) (.nd (.lf 11 7 5 2) (.lf 11 6 8 2))))
  (.nd
  (.nd (.nd (.lf 9 9 9 4) (.lf 11 7 5 3)) (.nd (.lf 11 6 8 3) (.lf 12 0 1 0)))
  (.nd (.nd (.lf 12 0 2 0) (.lf 10 9 2 1)) (.nd (.lf 10 9 2 2) (.lf 12 2 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 2 2 0) (.lf 12 2 2 2)) (.nd (.lf 9 9 8 7) (.lf 12 2 3 0)))
  (.nd (.nd (.lf 12 2 3 2) (.lf 12 0 4 0)) (.nd (.lf 10 9 4 0) (.lf 12 0 4 2))))
  (.nd
  (.nd (.nd (.lf 12 3 1 0) (.lf 12 3 2 0)) (.nd (.lf 12 3 2 1) (.lf 12 3 2 2)))
  (.nd (.nd (.lf 11 3 10 6) (.lf 12 3 3 0)) (.nd (.lf 12 3 3 2) (.lf 12 0 5 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 0 4 4) (.lf 12 3 3 3)) (.nd (.lf 11 6 7 7) (.lf 12 3 4 0)))
  (.nd (.nd (.lf 12 3 4 2) (.lf 12 2 5 2)) (.nd (.lf 11 2 11 0) (.lf 12 3 4 3))))
  (.nd
  (.nd (.nd (.lf 12 2 5 3) (.lf 11 7 7 0)) (.nd (.lf 12 0 5 4) (.lf 12 4 1 0)))
  (.nd (.nd (.lf 12 4 2 0) (.lf 12 4 2 2)) (.nd (.lf 12 3 5 2) (.lf 12 4 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 4 3 2) (.lf 12 3 5 3)) (.nd (.lf 9 7 13 2) (.lf 12 2 6 0)))
  (.nd (.nd (.lf 12 4 3 3) (.lf 12 4 4 0)) (.nd (.lf 9 9 9 7) (.lf 12 4 4 2))))
  (.nd
  (.nd (.nd (.lf 12 3 5 4) (.lf 12 0 6 4)) (.nd (.lf 12 4 4 3) (.lf 11 2 9 9)))
  (.nd (.nd (.lf 12 3 6 0) (.lf 12 3 6 2)) (.nd (.lf 11 7 7 5) (.lf 12 4 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 4 4 4) (.lf 12 4 5 2)) (.nd (.lf 12 3 5 5) (.lf 12 0 6 5)))
  (.nd (.nd (.lf 11 8 1 0) (.lf 11 8 2 0)) (.nd (.lf 11 8 2 1) (.lf 11 8 2 2))))
  (.nd
  (.nd (.nd (.lf 12 2 7 0) (.lf 12 5 1 0)) (.nd (.lf 12 5 2 0) (.lf 12 5 2 1)))
  (.nd (.nd (.lf 12 5 2 2) (.lf 11 8 3 3)) (.nd (.lf 12 5 3 0) (.lf 12 5 3 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 8 4 2) (.lf 12 3 6 5)) (.nd (.lf 12 5 3 3) (.lf 11 8 4 3)))
  (.nd (.nd (.lf 12 5 4 0) (.lf 12 5 4 2)) (.nd (.lf 12 3 7 3) (.lf 12 2 6 6))))
  (.nd
  (.nd (.nd (.lf 12 5 4 3) (.lf 11 8 4 4)) (.nd (.lf 11 8 5 2) (.lf 11 6 8 8)))
  (.nd (.nd (.lf 12 3 7 4) (.lf 11 8 5 3)) (.nd (.lf 12 5 4 4) (.lf 12 5 5 2))))))))

private def cbChunk_6 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 3 6 6) (.lf 10 9 8 1)) (.nd (.lf 12 5 5 3) (.lf 12 4 6 5)))
  (.nd (.nd (.lf 11 8 5 4) (.lf 12 4 7 2)) (.nd (.lf 12 3 7 5) (.lf 9 2 13 11))))
  (.nd
  (.nd (.nd (.lf 11 8 6 0) (.lf 12 5 5 4)) (.nd (.lf 11 7 9 2) (.lf 12 0 8 4)))
  (.nd (.nd (.lf 12 2 7 6) (.lf 12 5 6 0)) (.nd (.lf 11 8 5 5) (.lf 12 3 8 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 9 8 12 7) (.lf 8 8 12 10)) (.nd (.lf 12 5 6 3) (.lf 12 5 5 5)))
  (.nd (.nd (.lf 11 7 9 4) (.lf 12 3 7 6)) (.nd (.lf 11 5 9 9) (.lf 12 6 1 0))))
  (.nd
  (.nd (.nd (.lf 12 6 2 0) (.lf 12 6 2 2)) (.nd (.lf 10 4 11 11) (.lf 12 6 3 0)))
  (.nd (.nd (.lf 12 6 3 2) (.lf 11 8 6 5)) (.nd (.lf 11 7 8 7) (.lf 11 8 7 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 6 3 3) (.lf 12 6 4 0)) (.nd (.lf 12 5 6 5) (.lf 12 6 4 2)))
  (.nd (.nd (.lf 12 5 7 2) (.lf 10 9 9 0)) (.nd (.lf 12 6 4 3) (.lf 12 5 7 3))))
  (.nd
  (.nd (.nd (.lf 11 8 7 4) (.lf 12 2 9 2)) (.nd (.lf 12 3 7 7) (.lf 12 6 5 0)))
  (.nd (.nd (.lf 12 6 4 4) (.lf 12 6 5 2)) (.nd (.lf 11 6 11 0) (.lf 12 0 9 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 6 5 3) (.lf 12 5 6 6)) (.nd (.lf 11 8 7 5) (.lf 10 10 1 0)))
  (.nd (.nd (.lf 10 10 2 0) (.lf 10 10 2 2)) (.nd (.lf 12 6 5 4) (.lf 10 10 3 0))))
  (.nd
  (.nd (.nd (.lf 10 10 3 2) (.lf 11 8 8 0)) (.nd (.lf 11 8 8 1) (.lf 12 6 6 0)))
  (.nd (.nd (.lf 10 10 3 3) (.lf 10 10 4 0)) (.nd (.lf 12 5 8 0) (.lf 10 10 4 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 6 5 5) (.lf 11 8 7 6)) (.nd (.lf 10 10 4 3) (.lf 12 5 8 3)))
  (.nd (.nd (.lf 11 8 8 4) (.lf 12 6 6 4)) (.nd (.lf 12 5 7 6) (.lf 10 10 5 0))))
  (.nd
  (.nd (.nd (.lf 10 10 4 4) (.lf 10 10 5 2)) (.nd (.lf 10 3 12 11) (.lf 11 7 10 5)))
  (.nd (.nd (.lf 10 10 5 3) (.lf 11 5 12 4)) (.nd (.lf 11 8 8 5) (.lf 12 6 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 6 7 0) (.lf 11 9 1 0)) (.nd (.lf 11 9 2 0) (.lf 11 9 2 2)))
  (.nd (.nd (.lf 12 6 7 3) (.lf 11 9 3 0)) (.nd (.lf 12 7 1 0) (.lf 12 7 2 0))))
  (.nd
  (.nd (.nd (.lf 12 7 2 1) (.lf 12 7 2 2)) (.nd (.lf 11 9 3 3) (.lf 12 7 3 0)))
  (.nd (.nd (.lf 12 7 3 2) (.lf 11 9 4 2)) (.nd (.lf 11 8 9 0) (.lf 12 7 3 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 9 4 3) (.lf 12 7 4 0)) (.nd (.lf 12 7 4 2) (.lf 12 3 8 8)))
  (.nd (.nd (.lf 12 5 9 2) (.lf 12 7 4 3)) (.nd (.lf 11 9 4 4) (.lf 11 9 5 2))))
  (.nd
  (.nd (.nd (.lf 11 8 9 4) (.lf 12 3 10 4)) (.nd (.lf 11 9 5 3) (.lf 12 7 4 4)))
  (.nd (.nd (.lf 12 7 5 2) (.lf 10 10 7 2)) (.nd (.lf 11 7 11 1) (.lf 12 7 5 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 11 9 5 4) (.lf 12 4 10 0)) (.nd (.lf 11 8 9 5) (.lf 11 8 8 7)))
  (.nd (.nd (.lf 12 6 7 6) (.lf 11 9 6 0)) (.nd (.lf 12 7 5 4) (.lf 12 6 8 4))))
  (.nd
  (.nd (.nd (.lf 12 5 8 7) (.lf 11 9 6 3)) (.nd (.lf 11 9 5 5) (.lf 12 7 6 2)))
  (.nd (.nd (.lf 12 4 10 4) (.lf 12 4 9 7)) (.nd (.lf 11 0 12 9) (.lf 12 7 6 3))))))))

private def cbChunk_7 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 7 5 5) (.lf 10 10 7 5)) (.nd (.lf 11 8 9 6) (.lf 11 7 9 9)))
  (.nd (.nd (.lf 10 7 12 9) (.lf 12 7 6 4)) (.nd (.lf 12 4 10 5) (.lf 12 5 9 6))))
  (.nd
  (.nd (.nd (.lf 10 10 8 0) (.lf 11 9 6 5)) (.nd (.lf 11 9 7 0) (.lf 11 9 7 2)))
  (.nd (.nd (.lf 10 10 8 3) (.lf 12 2 11 1)) (.nd (.lf 11 9 7 3) (.lf 12 7 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 10 10 7 6) (.lf 12 7 7 2)) (.nd (.lf 9 9 13 0) (.lf 10 10 8 4)))
  (.nd (.nd (.lf 12 7 7 3) (.lf 13 0 1 0)) (.nd (.lf 13 1 1 0) (.lf 13 1 2 0))))
  (.nd
  (.nd (.nd (.lf 13 0 2 2) (.lf 13 2 1 0)) (.nd (.lf 13 2 2 0) (.lf 13 2 2 1)))
  (.nd (.nd (.lf 13 2 2 2) (.lf 10 10 8 5)) (.nd (.lf 13 2 3 0) (.lf 13 2 3 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 0 4 0) (.lf 13 0 4 2)) (.nd (.lf 13 2 3 3) (.lf 13 3 1 0)))
  (.nd (.nd (.lf 13 3 2 0) (.lf 13 3 2 2)) (.nd (.lf 11 9 8 0) (.lf 13 3 3 0))))
  (.nd
  (.nd (.nd (.lf 13 3 3 2) (.lf 12 4 11 1)) (.nd (.lf 13 0 4 4) (.lf 12 8 1 0)))
  (.nd (.nd (.lf 12 8 2 0) (.lf 12 8 2 2)) (.nd (.lf 13 2 4 4) (.lf 12 8 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 8 3 2) (.lf 11 9 8 4)) (.nd (.lf 13 3 4 3) (.lf 12 7 7 6)))
  (.nd (.nd (.lf 12 8 3 3) (.lf 13 4 1 0)) (.nd (.lf 13 4 2 0) (.lf 13 4 2 1))))
  (.nd
  (.nd (.nd (.lf 13 4 2 2) (.lf 13 3 5 2)) (.nd (.lf 13 4 3 0) (.lf 13 4 3 2)))
  (.nd (.nd (.lf 13 3 5 3) (.lf 13 2 6 0)) (.nd (.lf 13 4 3 3) (.lf 12 8 5 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 4 4 0) (.lf 13 4 4 2)) (.nd (.lf 13 3 5 4) (.lf 13 2 5 5)))
  (.nd (.nd (.lf 13 4 4 3) (.lf 11 6 12 8)) (.nd (.lf 11 8 11 3) (.lf 13 3 6 0))))
  (.nd
  (.nd (.nd (.lf 13 3 6 2) (.lf 12 6 9 7)) (.nd (.lf 13 4 4 4) (.lf 13 4 5 2)))
  (.nd (.nd (.lf 13 3 5 5) (.lf 11 8 11 4)) (.nd (.lf 13 4 5 3) (.lf 12 8 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 8 6 2) (.lf 13 3 6 4)) (.nd (.lf 13 2 6 5) (.lf 12 8 6 3)))
  (.nd (.nd (.lf 13 5 1 0) (.lf 13 5 2 0)) (.nd (.lf 13 5 2 2) (.lf 13 2 7 3))))
  (.nd
  (.nd (.nd (.lf 11 10 1 0) (.lf 11 10 2 0)) (.nd (.lf 11 10 2 1) (.lf 11 10 2 2)))
  (.nd (.nd (.lf 13 3 7 0) (.lf 11 10 3 0)) (.nd (.lf 11 10 3 2) (.lf 13 4 5 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 5 4 2) (.lf 11 10 3 3)) (.nd (.lf 12 4 11 7) (.lf 11 10 4 0)))
  (.nd (.nd (.lf 11 10 4 2) (.lf 12 8 7 2)) (.nd (.lf 13 3 7 4) (.lf 11 10 4 3))))
  (.nd
  (.nd (.nd (.lf 13 5 5 0) (.lf 13 5 4 4)) (.nd (.lf 13 5 5 2) (.lf 13 3 6 6)))
  (.nd (.nd (.lf 13 0 8 2) (.lf 11 10 4 4)) (.nd (.lf 11 10 5 2) (.lf 13 2 8 1)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 4 7 2) (.lf 11 10 5 3)) (.nd (.lf 13 0 7 6) (.lf 13 5 5 4)))
  (.nd (.nd (.lf 12 7 9 6) (.lf 13 0 8 4)) (.nd (.lf 13 2 7 6) (.lf 11 9 10 0))))
  (.nd
  (.nd (.nd (.lf 11 10 5 4) (.lf 13 5 6 2)) (.nd (.lf 10 8 11 11) (.lf 11 9 8 8)))
  (.nd (.nd (.lf 11 10 6 0) (.lf 13 5 5 5)) (.nd (.lf 12 7 10 2) (.lf 13 0 8 5))))))))

private def cbChunk_8 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 3 7 6) (.lf 13 6 1 0)) (.nd (.lf 13 6 2 0) (.lf 13 6 2 1)))
  (.nd (.nd (.lf 13 6 2 2) (.lf 12 3 10 10)) (.nd (.lf 13 6 3 0) (.lf 13 6 3 2))))
  (.nd
  (.nd (.nd (.lf 12 8 7 6) (.lf 12 7 9 7)) (.nd (.lf 13 6 3 3) (.lf 13 2 7 7)))
  (.nd (.nd (.lf 13 6 4 0) (.lf 13 6 4 2)) (.nd (.lf 13 5 7 2) (.lf 13 4 8 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 6 4 3) (.lf 11 10 6 5)) (.nd (.lf 13 4 7 6) (.lf 11 10 7 2)))
  (.nd (.nd (.lf 13 2 9 2) (.lf 13 3 7 7)) (.nd (.lf 13 6 4 4) (.lf 12 9 1 0))))
  (.nd
  (.nd (.nd (.lf 12 9 2 0) (.lf 12 9 2 1)) (.nd (.lf 12 9 2 2) (.lf 11 9 10 6)))
  (.nd (.nd (.lf 12 9 3 0) (.lf 12 9 3 2)) (.nd (.lf 12 5 12 5) (.lf 13 4 8 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 9 3 3) (.lf 13 6 5 4)) (.nd (.lf 12 9 4 0) (.lf 12 9 4 2)))
  (.nd (.nd (.lf 12 8 8 6) (.lf 13 6 6 0)) (.nd (.lf 12 9 4 3) (.lf 13 4 7 7))))
  (.nd
  (.nd (.nd (.lf 13 2 8 7) (.lf 13 5 8 0)) (.nd (.lf 13 6 6 3) (.lf 13 6 5 5)))
  (.nd (.nd (.lf 12 9 4 4) (.lf 12 9 5 2)) (.nd (.lf 11 10 8 1) (.lf 11 10 8 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 9 5 3) (.lf 13 5 7 6)) (.nd (.lf 11 10 8 3) (.lf 13 4 9 3)))
  (.nd (.nd (.lf 13 5 8 4) (.lf 11 10 7 6)) (.nd (.lf 12 7 10 7) (.lf 12 9 5 4))))
  (.nd
  (.nd (.nd (.lf 11 10 8 4) (.lf 12 8 8 7)) (.nd (.lf 13 6 6 5) (.lf 12 9 6 0)))
  (.nd (.nd (.lf 12 9 6 2) (.lf 13 0 10 2)) (.nd (.lf 13 5 8 5) (.lf 13 6 7 3)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 9 6 3) (.lf 13 7 1 0)) (.nd (.lf 13 7 2 0) (.lf 13 7 2 2)))
  (.nd (.nd (.lf 13 4 8 7) (.lf 13 7 3 0)) (.nd (.lf 13 7 3 2) (.lf 13 1 10 4))))
  (.nd
  (.nd (.nd (.lf 12 8 9 6) (.lf 13 6 6 6)) (.nd (.lf 13 7 3 3) (.lf 13 7 4 0)))
  (.nd (.nd (.lf 13 2 9 7) (.lf 13 7 4 2)) (.nd (.lf 13 5 9 2) (.lf 13 6 7 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 7 4 3) (.lf 11 10 8 6)) (.nd (.lf 12 9 7 2) (.lf 11 10 9 2)))
  (.nd (.nd (.lf 13 3 10 4) (.lf 13 7 5 0)) (.nd (.lf 13 7 4 4) (.lf 13 7 5 2))))
  (.nd
  (.nd (.nd (.lf 13 6 8 2) (.lf 11 8 12 8)) (.nd (.lf 13 7 5 3) (.lf 12 9 7 4)))
  (.nd (.nd (.lf 11 10 9 4) (.lf 12 8 9 7)) (.nd (.lf 13 6 7 6) (.lf 12 9 6 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 7 5 4) (.lf 13 6 8 4)) (.nd (.lf 13 5 8 7) (.lf 11 5 12 12)))
  (.nd (.nd (.lf 13 0 9 8) (.lf 13 7 6 0)) (.nd (.lf 13 7 6 2) (.lf 11 10 8 7))))
  (.nd
  (.nd (.nd (.lf 13 4 9 7) (.lf 13 7 6 3)) (.nd (.lf 13 7 5 5) (.lf 13 6 8 5)))
  (.nd (.nd (.lf 12 9 8 0) (.lf 12 9 8 1)) (.nd (.lf 12 9 8 2) (.lf 13 7 6 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 6 12 7) (.lf 12 9 8 3)) (.nd (.lf 11 9 12 2) (.lf 13 6 7 7)))
  (.nd (.nd (.lf 12 9 7 6) (.lf 12 8 10 6)) (.nd (.lf 11 10 9 6) (.lf 12 9 8 4))))
  (.nd
  (.nd (.nd (.lf 13 2 11 2) (.lf 13 7 6 5)) (.nd (.lf 13 7 7 0) (.lf 13 7 7 2)))
  (.nd (.nd (.lf 13 6 9 2) (.lf 11 7 14 6)) (.nd (.lf 11 11 1 0) (.lf 11 11 2 0))))))))

private def cbChunk_9 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 11 11 2 2) (.lf 12 9 8 5)) (.nd (.lf 11 11 3 0) (.lf 11 11 3 2)))
  (.nd (.nd (.lf 13 7 7 4) (.lf 13 6 9 4)) (.nd (.lf 13 5 9 7) (.lf 11 11 3 3))))
  (.nd
  (.nd (.nd (.lf 11 11 4 0) (.lf 13 7 6 6)) (.nd (.lf 11 11 4 2) (.lf 11 10 9 7)))
  (.nd (.nd (.lf 13 2 9 9) (.lf 11 11 4 3)) (.nd (.lf 12 4 13 8) (.lf 13 7 7 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 9 8 6) (.lf 12 9 9 0)) (.nd (.lf 11 11 5 0) (.lf 11 11 4 4)))
  (.nd (.nd (.lf 11 11 5 2) (.lf 13 8 1 0)) (.nd (.lf 13 8 2 0) (.lf 13 8 2 1))))
  (.nd
  (.nd (.nd (.lf 13 8 2 2) (.lf 11 3 14 11)) (.nd (.lf 13 8 3 0) (.lf 13 8 3 2)))
  (.nd (.nd (.lf 11 6 13 11) (.lf 11 11 5 4)) (.nd (.lf 13 8 3 3) (.lf 12 10 1 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 10 2 0) (.lf 12 10 2 2)) (.nd (.lf 11 11 6 0) (.lf 12 10 3 0)))
  (.nd (.nd (.lf 12 10 3 2) (.lf 12 9 9 5)) (.nd (.lf 11 11 6 3) (.lf 14 0 1 0))))
  (.nd
  (.nd (.nd (.lf 14 0 2 0) (.lf 14 1 2 1)) (.nd (.lf 14 1 2 2) (.lf 14 2 1 0)))
  (.nd (.nd (.lf 14 2 2 0) (.lf 14 2 2 2)) (.nd (.lf 12 10 4 3) (.lf 14 2 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 2 3 2) (.lf 14 0 4 0)) (.nd (.lf 14 1 4 0) (.lf 14 0 4 2)))
  (.nd (.nd (.lf 14 3 1 0) (.lf 14 3 2 0)) (.nd (.lf 14 3 2 1) (.lf 14 3 2 2))))
  (.nd
  (.nd (.nd (.lf 12 10 5 3) (.lf 14 3 3 0)) (.nd (.lf 14 3 3 2) (.lf 14 0 5 0)))
  (.nd (.nd (.lf 14 0 4 4) (.lf 14 3 3 3)) (.nd (.lf 12 10 5 4) (.lf 14 3 4 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 3 4 2) (.lf 14 2 5 2)) (.nd (.lf 12 9 8 8) (.lf 14 3 4 3)))
  (.nd (.nd (.lf 14 2 5 3) (.lf 13 7 9 4)) (.nd (.lf 14 0 5 4) (.lf 14 4 1 0))))
  (.nd
  (.nd (.nd (.lf 14 4 2 0) (.lf 14 4 2 2)) (.nd (.lf 14 3 5 2) (.lf 14 4 3 0)))
  (.nd (.nd (.lf 14 4 3 2) (.lf 14 3 5 3)) (.nd (.lf 13 8 6 5) (.lf 14 2 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 4 3 3) (.lf 14 4 4 0)) (.nd (.lf 12 6 11 11) (.lf 14 4 4 2)))
  (.nd (.nd (.lf 14 3 5 4) (.lf 14 0 6 4)) (.nd (.lf 14 4 4 3) (.lf 12 10 6 5))))
  (.nd
  (.nd (.nd (.lf 14 3 6 0) (.lf 14 3 6 2)) (.nd (.lf 11 10 11 6) (.lf 14 4 5 0)))
  (.nd (.nd (.lf 14 4 4 4) (.lf 14 4 5 2)) (.nd (.lf 14 3 5 5) (.lf 14 0 6 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 4 5 3) (.lf 14 0 7 2)) (.nd (.lf 14 1 7 2) (.lf 14 3 6 4)))
  (.nd (.nd (.lf 14 2 7 0) (.lf 14 5 1 0)) (.nd (.lf 14 5 2 0) (.lf 14 5 2 1))))
  (.nd
  (.nd (.nd (.lf 14 5 2 2) (.lf 13 7 10 2)) (.nd (.lf 14 5 3 0) (.lf 14 5 3 2)))
  (.nd (.nd (.lf 14 4 6 2) (.lf 14 3 6 5)) (.nd (.lf 14 5 3 3) (.lf 14 4 6 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 5 4 0) (.lf 14 5 4 2)) (.nd (.lf 14 3 7 3) (.lf 14 2 6 6)))
  (.nd (.nd (.lf 14 5 4 3) (.lf 14 4 6 4)) (.nd (.lf 12 9 11 2) (.lf 11 11 8 6))))
  (.nd
  (.nd (.nd (.lf 14 3 7 4) (.lf 14 2 7 5)) (.nd (.lf 14 5 4 4) (.lf 14 5 5 2)))
  (.nd (.nd (.lf 14 3 6 6) (.lf 14 1 8 1)) (.nd (.lf 14 5 5 3) (.lf 14 4 6 5))))))))

private def cbChunk_10 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 4 7 0) (.lf 14 4 7 2)) (.nd (.lf 13 9 1 0) (.lf 13 9 2 0)))
  (.nd (.nd (.lf 13 9 2 2) (.lf 14 5 5 4)) (.nd (.lf 13 9 3 0) (.lf 13 9 3 2))))
  (.nd
  (.nd (.nd (.lf 14 2 7 6) (.lf 14 5 6 0)) (.nd (.lf 14 5 6 2) (.lf 13 9 3 3)))
  (.nd (.nd (.lf 13 9 4 0) (.lf 11 10 12 5)) (.nd (.lf 13 9 4 2) (.lf 14 5 5 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 8 9 2) (.lf 13 9 4 3)) (.nd (.lf 12 7 11 11) (.lf 14 6 1 0)))
  (.nd (.nd (.lf 14 6 2 0) (.lf 14 6 2 2)) (.nd (.lf 13 9 5 0) (.lf 14 6 3 0))))
  (.nd
  (.nd (.nd (.lf 14 6 3 2) (.lf 14 0 7 7)) (.nd (.lf 13 0 11 10) (.lf 13 9 5 3)))
  (.nd (.nd (.lf 14 6 3 3) (.lf 14 6 4 0)) (.nd (.lf 14 5 6 5) (.lf 14 6 4 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 5 7 2) (.lf 13 9 5 4)) (.nd (.lf 14 6 4 3) (.lf 14 5 7 3)))
  (.nd (.nd (.lf 14 4 7 6) (.lf 14 2 9 2)) (.nd (.lf 13 9 6 0) (.lf 14 6 5 0))))
  (.nd
  (.nd (.nd (.lf 14 6 4 4) (.lf 14 6 5 2)) (.nd (.lf 13 9 6 3) (.lf 13 9 5 5)))
  (.nd (.nd (.lf 14 6 5 3) (.lf 14 5 6 6)) (.nd (.lf 14 3 9 0) (.lf 14 3 9 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 9 6 4) (.lf 14 4 8 5)) (.nd (.lf 14 6 5 4) (.lf 14 5 7 5)))
  (.nd (.nd (.lf 13 7 9 9) (.lf 14 0 8 7)) (.nd (.lf 14 1 8 7) (.lf 14 6 6 0))))
  (.nd
  (.nd (.nd (.lf 14 6 6 2) (.lf 14 4 7 7)) (.nd (.lf 13 9 6 5) (.lf 14 6 6 3)))
  (.nd (.nd (.lf 14 6 5 5) (.lf 13 8 10 2)) (.nd (.lf 12 7 13 9) (.lf 13 9 7 3)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 4 8 6) (.lf 14 6 6 4)) (.nd (.lf 14 5 7 6) (.lf 14 3 8 7)))
  (.nd (.nd (.lf 12 11 1 0) (.lf 12 11 2 0)) (.nd (.lf 12 11 2 1) (.lf 12 11 2 2))))
  (.nd
  (.nd (.nd (.lf 14 2 9 6) (.lf 12 11 3 0)) (.nd (.lf 12 11 3 2) (.lf 14 6 6 5)))
  (.nd (.nd (.lf 14 6 7 0) (.lf 12 11 3 3)) (.nd (.lf 14 1 10 0) (.lf 12 11 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 11 4 2) (.lf 14 0 8 8)) (.nd (.lf 14 7 1 0) (.lf 14 7 2 0)))
  (.nd (.nd (.lf 14 7 2 1) (.lf 14 7 2 2)) (.nd (.lf 14 6 7 4) (.lf 14 7 3 0))))
  (.nd
  (.nd (.nd (.lf 14 7 3 2) (.lf 12 11 4 4)) (.nd (.lf 12 11 5 2) (.lf 14 7 3 3)))
  (.nd (.nd (.lf 14 3 10 2) (.lf 14 7 4 0)) (.nd (.lf 14 7 4 2) (.lf 13 9 7 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 5 9 2) (.lf 14 7 4 3)) (.nd (.lf 13 9 8 4) (.lf 14 5 9 3)))
  (.nd (.nd (.lf 12 11 5 4) (.lf 14 3 10 4)) (.nd (.lf 14 2 10 5) (.lf 14 7 4 4))))
  (.nd
  (.nd (.nd (.lf 14 7 5 2) (.lf 12 11 6 2)) (.nd (.lf 11 10 13 6) (.lf 14 7 5 3)))
  (.nd (.nd (.lf 14 6 8 3) (.lf 12 11 6 3)) (.nd (.lf 12 11 5 5) (.lf 14 4 10 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 6 7 6) (.lf 14 4 8 8)) (.nd (.lf 14 7 5 4) (.lf 12 11 6 4)))
  (.nd (.nd (.lf 13 9 7 7) (.lf 14 0 9 8)) (.nd (.lf 14 7 6 0) (.lf 14 7 6 2))))
  (.nd
  (.nd (.nd (.lf 14 4 10 4) (.lf 14 4 9 7)) (.nd (.lf 11 11 10 8) (.lf 14 7 6 3)))
  (.nd (.nd (.lf 14 7 5 5) (.lf 12 11 6 5)) (.nd (.lf 12 10 10 7) (.lf 12 11 7 2))))))))

private def cbChunk_11 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 9 9 3) (.lf 14 7 6 4)) (.nd (.lf 12 11 7 3) (.lf 14 5 9 6)))
  (.nd (.nd (.lf 14 0 11 0) (.lf 14 6 7 7)) (.nd (.lf 13 9 9 4) (.lf 14 1 10 7))))
  (.nd
  (.nd (.nd (.lf 12 11 7 4) (.lf 13 10 1 0)) (.nd (.lf 13 10 2 0) (.lf 13 10 2 1)))
  (.nd (.nd (.lf 13 10 2 2) (.lf 14 7 7 2)) (.nd (.lf 13 10 3 0) (.lf 13 10 3 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 7 7 3) (.lf 14 6 9 3)) (.nd (.lf 13 10 3 3) (.lf 14 3 11 2)))
  (.nd (.nd (.lf 13 10 4 0) (.lf 13 10 4 2)) (.nd (.lf 14 7 7 4) (.lf 14 6 9 4))))
  (.nd
  (.nd (.nd (.lf 13 10 4 3) (.lf 12 11 8 0)) (.nd (.lf 14 7 6 6) (.lf 12 11 8 2)))
  (.nd (.nd (.lf 12 9 11 10) (.lf 14 3 11 4)) (.nd (.lf 13 10 4 4) (.lf 13 10 5 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 7 7 5) (.lf 12 11 7 6)) (.nd (.lf 13 10 5 3) (.lf 14 0 10 8)))
  (.nd (.nd (.lf 12 11 8 4) (.lf 14 4 11 1)) (.nd (.lf 14 4 10 7) (.lf 14 8 1 0))))
  (.nd
  (.nd (.nd (.lf 14 8 2 0) (.lf 14 8 2 2)) (.nd (.lf 13 9 10 2) (.lf 14 8 3 0)))
  (.nd (.nd (.lf 14 8 3 2) (.lf 13 10 6 0)) (.nd (.lf 13 10 6 2) (.lf 14 7 7 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 8 3 3) (.lf 14 8 4 0)) (.nd (.lf 13 10 6 3) (.lf 14 8 4 2)))
  (.nd (.nd (.lf 13 9 9 7) (.lf 13 8 10 9)) (.nd (.lf 14 8 4 3) (.lf 13 3 13 10))))
  (.nd
  (.nd (.nd (.lf 13 10 6 4) (.lf 14 6 10 0)) (.nd (.lf 14 4 9 9) (.lf 14 8 5 0)))
  (.nd (.nd (.lf 14 8 4 4) (.lf 14 8 5 2)) (.nd (.lf 12 11 9 0) (.lf 12 11 9 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 8 5 3) (.lf 10 10 13 12)) (.nd (.lf 13 10 6 5) (.lf 14 4 10 8)))
  (.nd (.nd (.lf 13 10 7 2) (.lf 14 6 9 7)) (.nd (.lf 14 8 5 4) (.lf 13 10 7 3))))
  (.nd
  (.nd (.nd (.lf 12 11 9 4) (.lf 12 10 12 4)) (.nd (.lf 13 8 12 5) (.lf 14 8 6 0)))
  (.nd (.nd (.lf 14 8 6 2) (.lf 13 10 7 4)) (.nd (.lf 14 6 10 5) (.lf 14 8 6 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 8 5 5) (.lf 13 10 6 6)) (.nd (.lf 12 11 9 5) (.lf 12 11 8 7)))
  (.nd (.nd (.lf 14 3 10 9) (.lf 14 8 6 4)) (.nd (.lf 14 7 9 4) (.lf 13 10 7 5))))
  (.nd
  (.nd (.nd (.lf 14 5 9 9) (.lf 14 3 12 3)) (.nd (.lf 14 0 11 8) (.lf 14 0 12 5)))
  (.nd (.nd (.lf 14 1 12 5) (.lf 14 6 10 6)) (.nd (.lf 13 10 8 0) (.lf 14 8 6 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 8 7 0) (.lf 14 8 7 2)) (.nd (.lf 15 0 1 0) (.lf 15 1 1 0)))
  (.nd (.nd (.lf 15 1 2 0) (.lf 15 0 2 2)) (.nd (.lf 15 2 1 0) (.lf 15 2 2 0))))
  (.nd
  (.nd (.nd (.lf 15 2 2 1) (.lf 15 2 2 2)) (.nd (.lf 14 8 7 4) (.lf 15 2 3 0)))
  (.nd (.nd (.lf 15 2 3 2) (.lf 15 0 4 0)) (.nd (.lf 15 0 4 2) (.lf 15 2 3 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 3 1 0) (.lf 15 3 2 0)) (.nd (.lf 15 3 2 2) (.lf 13 10 8 5)))
  (.nd (.nd (.lf 15 3 3 0) (.lf 15 3 3 2)) (.nd (.lf 12 10 11 9) (.lf 15 0 4 4))))
  (.nd
  (.nd (.nd (.lf 15 1 4 4) (.lf 15 3 3 3)) (.nd (.lf 15 3 4 0) (.lf 15 2 4 4)))
  (.nd (.nd (.lf 15 3 4 2) (.lf 14 8 8 2)) (.nd (.lf 13 9 10 8) (.lf 15 3 4 3))))))))

private def cbChunk_12 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 8 8 3) (.lf 14 3 10 10)) (.nd (.lf 15 4 1 0) (.lf 15 4 2 0)))
  (.nd (.nd (.lf 15 4 2 1) (.lf 15 4 2 2)) (.nd (.lf 15 3 5 2) (.lf 15 4 3 0))))
  (.nd
  (.nd (.nd (.lf 15 4 3 2) (.lf 15 3 5 3)) (.nd (.lf 15 2 6 0) (.lf 12 12 1 0)))
  (.nd (.nd (.lf 12 12 2 0) (.lf 12 12 2 2)) (.nd (.lf 15 4 4 2) (.lf 12 12 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 12 12 3 2) (.lf 15 4 4 3)) (.nd (.lf 12 4 17 5) (.lf 14 9 1 0)))
  (.nd (.nd (.lf 14 9 2 0) (.lf 14 9 2 1)) (.nd (.lf 14 9 2 2) (.lf 12 12 4 2))))
  (.nd
  (.nd (.nd (.lf 14 9 3 0) (.lf 14 9 3 2)) (.nd (.lf 12 12 4 3) (.lf 15 4 5 3)))
  (.nd (.nd (.lf 14 9 3 3) (.lf 15 0 7 2)) (.nd (.lf 14 9 4 0) (.lf 14 9 4 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 12 4 4) (.lf 15 5 1 0)) (.nd (.lf 15 5 2 0) (.lf 15 5 2 2)))
  (.nd (.nd (.lf 12 12 5 3) (.lf 15 5 3 0)) (.nd (.lf 15 5 3 2) (.lf 15 4 6 2))))
  (.nd
  (.nd (.nd (.lf 14 9 4 4) (.lf 14 9 5 2)) (.nd (.lf 15 5 3 3) (.lf 15 5 4 0)))
  (.nd (.nd (.lf 14 9 5 3) (.lf 15 5 4 2)) (.nd (.lf 15 2 6 6) (.lf 13 11 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 11 2 0) (.lf 13 11 2 2)) (.nd (.lf 14 7 10 7) (.lf 13 11 3 0)))
  (.nd (.nd (.lf 13 11 3 2) (.lf 15 5 5 0)) (.nd (.lf 15 5 4 4) (.lf 15 5 5 2))))
  (.nd
  (.nd (.nd (.lf 13 11 3 3) (.lf 13 11 4 0)) (.nd (.lf 15 5 5 3) (.lf 13 11 4 2)))
  (.nd (.nd (.lf 14 9 6 3) (.lf 14 9 5 5)) (.nd (.lf 13 11 4 3) (.lf 15 0 7 6)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 5 5 4) (.lf 14 1 12 9)) (.nd (.lf 14 9 6 4) (.lf 13 11 5 0)))
  (.nd (.nd (.lf 13 11 4 4) (.lf 13 11 5 2)) (.nd (.lf 15 5 6 2) (.lf 14 6 12 5))))
  (.nd
  (.nd (.nd (.lf 13 11 5 3) (.lf 15 5 6 3)) (.nd (.lf 15 5 5 5) (.lf 14 4 11 10)))
  (.nd (.nd (.lf 14 9 6 5) (.lf 15 3 7 6)) (.nd (.lf 15 6 1 0) (.lf 15 6 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 6 2 1) (.lf 15 6 2 2)) (.nd (.lf 14 8 10 3) (.lf 15 6 3 0)))
  (.nd (.nd (.lf 15 6 3 2) (.lf 15 1 7 7)) (.nd (.lf 12 7 16 8) (.lf 15 6 3 3))))
  (.nd
  (.nd (.nd (.lf 13 11 5 5) (.lf 15 6 4 0)) (.nd (.lf 15 6 4 2) (.lf 14 9 6 6)))
  (.nd (.nd (.lf 15 4 8 3) (.lf 15 6 4 3)) (.nd (.lf 15 5 7 3) (.lf 15 4 7 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 12 12 8 0) (.lf 14 9 7 5)) (.nd (.lf 15 3 7 7) (.lf 15 6 4 4)))
  (.nd (.nd (.lf 15 6 5 2) (.lf 12 11 12 2)) (.nd (.lf 15 0 9 4) (.lf 15 6 5 3))))
  (.nd
  (.nd (.nd (.lf 13 11 7 0) (.lf 15 5 6 6)) (.nd (.lf 14 9 8 2) (.lf 12 12 8 4)))
  (.nd (.nd (.lf 13 11 7 3) (.lf 14 9 8 3)) (.nd (.lf 15 6 5 4) (.lf 15 5 7 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 9 7 6) (.lf 15 0 8 7)) (.nd (.lf 15 6 6 0) (.lf 15 6 6 2)))
  (.nd (.nd (.lf 15 4 7 7) (.lf 12 12 8 5)) (.nd (.lf 15 5 8 0) (.lf 15 6 6 3))))
  (.nd
  (.nd (.nd (.lf 15 6 5 5) (.lf 12 11 12 5)) (.nd (.lf 15 5 8 3) (.lf 15 4 8 6)))
  (.nd (.nd (.lf 15 4 9 0) (.lf 15 6 6 4)) (.nd (.lf 15 5 7 6) (.lf 14 5 12 9))))))))

private def cbChunk_13 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 4 9 3) (.lf 15 5 8 4)) (.nd (.lf 14 4 11 11) (.lf 13 7 14 9)))
  (.nd (.nd (.lf 13 11 8 0) (.lf 14 9 7 7)) (.nd (.lf 15 4 9 4) (.lf 15 6 6 5))))
  (.nd
  (.nd (.nd (.lf 13 11 8 3) (.lf 15 6 7 2)) (.nd (.lf 15 0 10 2) (.lf 15 5 8 5)))
  (.nd (.nd (.lf 15 6 7 3) (.lf 15 0 8 8)) (.nd (.lf 15 7 1 0) (.lf 15 7 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 7 2 2) (.lf 15 4 8 7)) (.nd (.lf 15 7 3 0) (.lf 15 7 3 2)))
  (.nd (.nd (.lf 15 1 10 4) (.lf 15 0 9 7)) (.nd (.lf 15 6 6 6) (.lf 15 7 3 3))))
  (.nd
  (.nd (.nd (.lf 15 7 4 0) (.lf 13 11 8 5)) (.nd (.lf 15 7 4 2) (.lf 14 10 1 0)))
  (.nd (.nd (.lf 14 10 2 0) (.lf 14 10 2 2)) (.nd (.lf 15 0 10 5) (.lf 14 10 3 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 10 3 2) (.lf 13 11 7 7)) (.nd (.lf 15 7 5 0) (.lf 15 7 4 4)))
  (.nd (.nd (.lf 14 10 3 3) (.lf 14 10 4 0)) (.nd (.lf 13 1 15 11) (.lf 14 10 4 2))))
  (.nd
  (.nd (.nd (.lf 15 6 8 3) (.lf 13 11 9 2)) (.nd (.lf 14 10 4 3) (.lf 15 6 7 6)))
  (.nd (.nd (.lf 14 6 12 9) (.lf 15 7 5 4)) (.nd (.lf 15 6 8 4) (.lf 14 10 5 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 10 4 4) (.lf 14 10 5 2)) (.nd (.lf 15 7 6 0) (.lf 15 7 6 2)))
  (.nd (.nd (.lf 14 10 5 3) (.lf 12 12 8 8)) (.nd (.lf 15 7 6 3) (.lf 15 7 5 5))))
  (.nd
  (.nd (.nd (.lf 15 6 8 5) (.lf 12 11 12 8)) (.nd (.lf 14 10 5 4) (.lf 14 9 10 2)))
  (.nd (.nd (.lf 15 7 6 4) (.lf 13 11 8 7)) (.nd (.lf 14 9 8 8) (.lf 14 10 6 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 10 6 2) (.lf 15 1 11 1)) (.nd (.lf 15 0 10 7) (.lf 14 10 6 3)))
  (.nd (.nd (.lf 14 10 5 5) (.lf 15 2 11 2)) (.nd (.lf 15 7 6 5) (.lf 15 7 7 0))))
  (.nd
  (.nd (.nd (.lf 15 7 7 2) (.lf 14 10 6 4)) (.nd (.lf 11 11 13 11) (.lf 15 7 7 3)))
  (.nd (.nd (.lf 15 6 9 3) (.lf 15 4 10 6)) (.nd (.lf 15 3 11 1) (.lf 14 9 10 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 6 16 6) (.lf 15 7 7 4)) (.nd (.lf 15 6 9 4) (.lf 14 10 6 5)))
  (.nd (.nd (.lf 14 10 7 0) (.lf 14 10 7 2)) (.nd (.lf 15 7 6 6) (.lf 13 11 10 2))))
  (.nd
  (.nd (.nd (.lf 14 10 7 3) (.lf 13 11 8 8)) (.nd (.lf 13 11 10 3) (.lf 14 8 12 5)))
  (.nd (.nd (.lf 15 7 7 5) (.lf 15 6 8 7)) (.nd (.lf 14 10 7 4) (.lf 15 1 10 8))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 11 10 4) (.lf 13 11 9 7)) (.nd (.lf 15 8 1 0) (.lf 15 8 2 0)))
  (.nd (.nd (.lf 15 8 2 1) (.lf 15 8 2 2)) (.nd (.lf 12 10 15 5) (.lf 15 8 3 0))))
  (.nd
  (.nd (.nd (.lf 15 8 3 2) (.lf 14 10 7 5)) (.nd (.lf 13 11 10 5) (.lf 15 8 3 3)))
  (.nd (.nd (.lf 15 6 9 6) (.lf 15 8 4 0)) (.nd (.lf 15 8 4 2) (.lf 15 5 9 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 10 8 0) (.lf 15 8 4 3)) (.nd (.lf 14 9 11 2) (.lf 14 9 10 7)))
  (.nd (.nd (.lf 14 10 8 3) (.lf 13 12 1 0)) (.nd (.lf 13 12 2 0) (.lf 13 12 2 1))))
  (.nd
  (.nd (.nd (.lf 13 12 2 2) (.lf 15 6 8 8)) (.nd (.lf 13 12 3 0) (.lf 13 12 3 2)))
  (.nd (.nd (.lf 14 9 11 4) (.lf 13 11 9 8)) (.nd (.lf 13 12 3 3) (.lf 15 6 10 4))))))))

private def cbChunk_14 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 12 4 0) (.lf 13 12 4 2)) (.nd (.lf 15 8 5 4) (.lf 15 1 10 9)))
  (.nd (.nd (.lf 13 12 4 3) (.lf 14 10 8 5)) (.nd (.lf 15 8 6 0) (.lf 15 8 6 2))))
  (.nd
  (.nd (.nd (.lf 15 7 9 2) (.lf 15 5 11 4)) (.nd (.lf 13 12 4 4) (.lf 13 12 5 2)))
  (.nd (.nd (.lf 15 8 5 5) (.lf 14 10 7 7)) (.nd (.lf 13 12 5 3) (.lf 14 9 10 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 3 10 9) (.lf 15 8 6 4)) (.nd (.lf 15 7 9 4) (.lf 15 5 11 5)))
  (.nd (.nd (.lf 14 10 8 6) (.lf 13 12 5 4)) (.nd (.lf 15 1 11 8) (.lf 13 11 11 4))))
  (.nd
  (.nd (.nd (.lf 12 11 14 4) (.lf 13 12 6 0)) (.nd (.lf 13 12 6 2) (.lf 15 8 6 5)))
  (.nd (.nd (.lf 15 7 8 7) (.lf 15 8 7 2)) (.nd (.lf 13 12 6 3) (.lf 13 12 5 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 8 7 3) (.lf 13 11 11 5)) (.nd (.lf 13 11 9 9) (.lf 15 3 11 8)))
  (.nd (.nd (.lf 13 12 6 4) (.lf 14 5 12 12)) (.nd (.lf 15 8 7 4) (.lf 15 4 12 3))))
  (.nd
  (.nd (.nd (.lf 14 5 14 9) (.lf 14 10 8 7)) (.nd (.lf 15 8 6 6) (.lf 15 7 9 6)))
  (.nd (.nd (.lf 15 6 11 0) (.lf 15 6 11 2)) (.nd (.lf 13 12 6 5) (.lf 15 0 10 10)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 13 12 7 2) (.lf 14 5 13 11)) (.nd (.lf 14 4 15 7) (.lf 13 12 7 3)))
  (.nd (.nd (.lf 15 7 10 0) (.lf 15 4 11 8)) (.nd (.lf 15 7 10 2) (.lf 15 8 8 0))))
  (.nd
  (.nd (.nd (.lf 15 8 8 1) (.lf 13 12 7 4)) (.nd (.lf 15 1 11 9) (.lf 15 0 12 7)))
  (.nd (.nd (.lf 15 8 8 3) (.lf 13 12 6 6)) (.nd (.lf 12 12 11 8) (.lf 15 8 7 6)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 11 1 0) (.lf 14 11 2 0)) (.nd (.lf 14 11 2 1) (.lf 14 11 2 2)))
  (.nd (.nd (.lf 13 9 14 9) (.lf 14 11 3 0)) (.nd (.lf 14 11 3 2) (.lf 15 3 11 9))))
  (.nd
  (.nd (.nd (.lf 14 9 12 5) (.lf 14 11 3 3)) (.nd (.lf 13 12 8 0) (.lf 16 0 1 0)))
  (.nd (.nd (.lf 16 0 2 0) (.lf 16 1 2 1)) (.nd (.lf 16 1 2 2) (.lf 15 9 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 9 2 0) (.lf 15 9 2 2)) (.nd (.lf 13 12 7 6) (.lf 15 9 3 0)))
  (.nd (.nd (.lf 15 9 3 2) (.lf 16 0 4 0)) (.nd (.lf 16 1 4 0) (.lf 16 0 4 2))))
  (.nd
  (.nd (.nd (.lf 16 3 1 0) (.lf 16 3 2 0)) (.nd (.lf 16 3 2 1) (.lf 16 3 2 2)))
  (.nd (.nd (.lf 15 8 9 0) (.lf 16 3 3 0)) (.nd (.lf 16 3 3 2) (.lf 16 0 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 0 4 4) (.lf 16 3 3 3)) (.nd (.lf 13 11 11 8) (.lf 16 3 4 0)))
  (.nd (.nd (.lf 16 3 4 2) (.lf 15 9 5 2)) (.nd (.lf 15 8 9 4) (.lf 16 3 4 3))))
  (.nd
  (.nd (.nd (.lf 15 9 5 3) (.lf 14 11 6 3)) (.nd (.lf 16 0 5 4) (.lf 16 4 1 0)))
  (.nd (.nd (.lf 16 4 2 0) (.lf 16 4 2 2)) (.nd (.lf 16 3 5 2) (.lf 16 4 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 4 3 2) (.lf 16 3 5 3)) (.nd (.lf 15 4 13 2) (.lf 15 9 6 0)))
  (.nd (.nd (.lf 16 4 3 3) (.lf 16 4 4 0)) (.nd (.lf 15 7 11 4) (.lf 16 4 4 2))))
  (.nd
  (.nd (.nd (.lf 16 3 5 4) (.lf 16 0 6 4)) (.nd (.lf 16 4 4 3) (.lf 14 11 7 2)))
  (.nd (.nd (.lf 16 3 6 0) (.lf 16 3 6 2)) (.nd (.lf 14 11 7 3) (.lf 16 4 5 0))))))))

private def cbChunk_15 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 4 4 4) (.lf 16 4 5 2)) (.nd (.lf 16 3 5 5) (.lf 16 0 6 5)))
  (.nd (.nd (.lf 16 4 5 3) (.lf 16 0 7 2)) (.nd (.lf 16 1 7 2) (.lf 16 3 6 4))))
  (.nd
  (.nd (.nd (.lf 14 11 6 6) (.lf 16 5 1 0)) (.nd (.lf 16 5 2 0) (.lf 16 5 2 1)))
  (.nd (.nd (.lf 16 5 2 2) (.lf 15 8 8 8)) (.nd (.lf 16 5 3 0) (.lf 16 5 3 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 4 6 2) (.lf 16 3 6 5)) (.nd (.lf 16 5 3 3) (.lf 16 4 6 3)))
  (.nd (.nd (.lf 16 5 4 0) (.lf 16 5 4 2)) (.nd (.lf 16 3 7 3) (.lf 15 9 6 6))))
  (.nd
  (.nd (.nd (.lf 16 5 4 3) (.lf 16 4 6 4)) (.nd (.lf 14 11 8 3) (.lf 15 6 10 10)))
  (.nd (.nd (.lf 16 3 7 4) (.lf 15 9 7 5)) (.nd (.lf 16 5 4 4) (.lf 16 5 5 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 3 6 6) (.lf 16 1 8 1)) (.nd (.lf 16 5 5 3) (.lf 16 4 6 5)))
  (.nd (.nd (.lf 16 4 7 0) (.lf 16 4 7 2)) (.nd (.lf 16 3 7 5) (.lf 15 6 12 7))))
  (.nd
  (.nd (.nd (.lf 16 4 7 3) (.lf 16 5 5 4)) (.nd (.lf 14 11 8 5) (.lf 16 0 8 4)))
  (.nd (.nd (.lf 15 9 7 6) (.lf 16 5 6 0)) (.nd (.lf 16 5 6 2) (.lf 16 3 8 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 2 14 1) (.lf 15 8 9 8)) (.nd (.lf 16 5 6 3) (.lf 16 5 5 5)))
  (.nd (.nd (.lf 15 2 14 3) (.lf 16 3 7 6)) (.nd (.lf 15 3 12 10) (.lf 16 6 1 0))))
  (.nd
  (.nd (.nd (.lf 16 6 2 0) (.lf 16 6 2 2)) (.nd (.lf 14 11 9 0) (.lf 16 6 3 0)))
  (.nd (.nd (.lf 16 6 3 2) (.lf 16 0 7 7)) (.nd (.lf 14 11 9 3) (.lf 14 10 12 3)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 6 3 3) (.lf 16 6 4 0)) (.nd (.lf 16 5 6 5) (.lf 16 6 4 2)))
  (.nd (.nd (.lf 16 5 7 2) (.lf 16 1 9 0)) (.nd (.lf 16 6 4 3) (.lf 16 5 7 3))))
  (.nd
  (.nd (.nd (.lf 16 4 7 6) (.lf 15 9 9 2)) (.nd (.lf 16 3 7 7) (.lf 16 6 5 0)))
  (.nd (.nd (.lf 16 6 4 4) (.lf 16 6 5 2)) (.nd (.lf 14 11 9 5) (.lf 14 11 8 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 6 5 3) (.lf 16 5 6 6)) (.nd (.lf 16 3 9 0) (.lf 16 3 9 2)))
  (.nd (.nd (.lf 13 12 11 2) (.lf 16 4 8 5)) (.nd (.lf 15 10 1 0) (.lf 15 10 2 0))))
  (.nd
  (.nd (.nd (.lf 15 10 2 1) (.lf 15 10 2 2)) (.nd (.lf 16 1 8 7) (.lf 15 10 3 0)))
  (.nd (.nd (.lf 15 10 3 2) (.lf 16 4 7 7)) (.nd (.lf 16 5 8 0) (.lf 15 10 3 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 13 13 1 0) (.lf 13 13 2 0)) (.nd (.lf 13 13 2 2) (.lf 16 5 8 3)))
  (.nd (.nd (.lf 13 13 3 0) (.lf 13 13 3 2)) (.nd (.lf 16 5 7 6) (.lf 16 3 8 7))))
  (.nd
  (.nd (.nd (.lf 16 0 9 6) (.lf 13 13 3 3)) (.nd (.lf 13 13 4 0) (.lf 15 10 4 4)))
  (.nd (.nd (.lf 13 13 4 2) (.lf 15 3 12 11)) (.nd (.lf 15 5 14 3) (.lf 13 13 4 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 6 7 0) (.lf 16 6 7 2)) (.nd (.lf 16 1 10 0) (.lf 16 5 8 5)))
  (.nd (.nd (.lf 13 13 5 0) (.lf 13 13 4 4)) (.nd (.lf 16 7 1 0) (.lf 16 7 2 0))))
  (.nd
  (.nd (.nd (.lf 16 7 2 1) (.lf 16 7 2 2)) (.nd (.lf 15 10 6 0) (.lf 16 7 3 0)))
  (.nd (.nd (.lf 16 7 3 2) (.lf 16 0 9 7)) (.nd (.lf 16 1 9 7) (.lf 16 7 3 3))))))))

private def cbChunk_16 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 10 5 5) (.lf 16 7 4 0)) (.nd (.lf 16 7 4 2) (.lf 16 3 8 8)))
  (.nd (.nd (.lf 13 13 6 0) (.lf 16 7 4 3)) (.nd (.lf 16 0 10 5) (.lf 14 12 1 0))))
  (.nd
  (.nd (.nd (.lf 14 12 2 0) (.lf 14 12 2 2)) (.nd (.lf 15 9 10 5) (.lf 14 12 3 0)))
  (.nd (.nd (.lf 14 12 3 2) (.lf 16 6 8 2)) (.nd (.lf 13 13 6 4) (.lf 16 7 5 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 12 3 3) (.lf 14 12 4 0)) (.nd (.lf 15 7 11 10) (.lf 14 12 4 2)))
  (.nd (.nd (.lf 15 10 7 3) (.lf 16 4 8 8)) (.nd (.lf 14 12 4 3) (.lf 16 6 8 4))))
  (.nd
  (.nd (.nd (.lf 13 13 6 5) (.lf 13 13 7 0)) (.nd (.lf 16 7 6 0) (.lf 14 12 5 0)))
  (.nd (.nd (.lf 14 12 4 4) (.lf 14 12 5 2)) (.nd (.lf 15 10 6 6) (.lf 16 7 6 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 12 5 3) (.lf 16 6 8 5)) (.nd (.lf 14 11 11 3) (.lf 13 13 7 4)))
  (.nd (.nd (.lf 15 10 7 5) (.lf 16 7 6 4)) (.nd (.lf 14 12 5 4) (.lf 16 5 9 6))))
  (.nd
  (.nd (.nd (.lf 13 13 6 6) (.lf 16 6 7 7)) (.nd (.lf 16 0 10 7) (.lf 14 12 6 0)))
  (.nd (.nd (.lf 14 12 6 2) (.lf 15 10 8 2)) (.nd (.lf 13 13 7 5) (.lf 14 12 6 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 12 5 5) (.lf 16 7 7 2)) (.nd (.lf 15 2 13 11) (.lf 15 10 7 6)))
  (.nd (.nd (.lf 16 7 7 3) (.lf 14 12 6 4)) (.nd (.lf 13 13 8 2) (.lf 16 3 11 2))))
  (.nd
  (.nd (.nd (.lf 16 3 10 7) (.lf 13 13 8 3)) (.nd (.lf 16 7 7 4) (.lf 16 6 9 4)))
  (.nd (.nd (.lf 16 5 9 7) (.lf 13 13 7 6)) (.nd (.lf 16 7 6 6) (.lf 14 12 6 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 12 7 0) (.lf 14 12 7 2)) (.nd (.lf 15 9 9 9) (.lf 13 11 13 10)))
  (.nd (.nd (.lf 14 12 7 3) (.lf 16 6 8 7)) (.nd (.lf 14 9 15 0) (.lf 16 0 10 8))))
  (.nd
  (.nd (.nd (.lf 15 10 7 7) (.lf 16 4 11 1)) (.nd (.lf 14 12 7 4) (.lf 16 8 1 0)))
  (.nd (.nd (.lf 16 8 2 0) (.lf 16 8 2 2)) (.nd (.lf 13 12 12 7) (.lf 16 8 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 8 3 2) (.lf 15 10 9 2)) (.nd (.lf 13 13 7 7) (.lf 16 7 7 6)))
  (.nd (.nd (.lf 16 8 3 3) (.lf 16 8 4 0)) (.nd (.lf 16 7 8 4) (.lf 16 8 4 2))))
  (.nd
  (.nd (.nd (.lf 16 5 9 8) (.lf 13 13 8 6)) (.nd (.lf 16 8 4 3) (.lf 15 8 13 4)))
  (.nd (.nd (.lf 14 12 8 0) (.lf 14 12 8 2)) (.nd (.lf 13 13 9 3) (.lf 16 8 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 8 4 4) (.lf 16 8 5 2)) (.nd (.lf 16 6 10 3) (.lf 13 12 13 0)))
  (.nd (.nd (.lf 16 8 5 3) (.lf 15 10 8 7)) (.nd (.lf 15 9 11 7) (.lf 14 12 8 4))))
  (.nd
  (.nd (.nd (.lf 16 7 7 7) (.lf 16 6 9 7)) (.nd (.lf 16 8 5 4) (.lf 16 0 10 9)))
  (.nd (.nd (.lf 16 4 11 6) (.lf 15 5 13 11)) (.nd (.lf 13 13 8 7) (.lf 16 8 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 8 6 2) (.lf 14 12 8 5)) (.nd (.lf 16 6 10 5) (.lf 16 8 6 3)))
  (.nd (.nd (.lf 16 8 5 5) (.lf 16 0 12 4)) (.nd (.lf 16 1 12 4) (.lf 15 5 15 6))))
  (.nd
  (.nd (.nd (.lf 16 3 10 9) (.lf 16 8 6 4)) (.nd (.lf 16 7 9 4) (.lf 13 11 13 11)))
  (.nd (.nd (.lf 15 11 1 0) (.lf 15 11 2 0)) (.nd (.lf 15 11 2 2) (.lf 16 0 12 5))))))))

private def cbChunk_17 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 11 3 0) (.lf 15 11 3 2)) (.nd (.lf 16 4 11 7) (.lf 16 8 6 5)))
  (.nd (.nd (.lf 16 8 7 0) (.lf 15 11 3 3)) (.nd (.lf 15 11 4 0) (.lf 15 10 10 4))))
  (.nd
  (.nd (.nd (.lf 15 11 4 2) (.lf 15 10 9 7)) (.nd (.lf 13 13 8 8) (.lf 15 11 4 3)))
  (.nd (.nd (.lf 16 4 12 2) (.lf 14 11 10 10)) (.nd (.lf 16 8 7 4) (.lf 16 4 12 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 11 5 0) (.lf 15 11 4 4)) (.nd (.lf 15 11 5 2) (.lf 16 8 6 6)))
  (.nd (.nd (.lf 16 7 9 6) (.lf 15 11 5 3)) (.nd (.lf 16 6 10 7) (.lf 14 11 11 9))))
  (.nd
  (.nd (.nd (.lf 16 0 10 10) (.lf 16 8 7 5)) (.nd (.lf 15 6 13 11) (.lf 15 11 5 4)))
  (.nd (.nd (.lf 15 9 10 10) (.lf 16 7 10 0)) (.nd (.lf 16 7 10 2) (.lf 16 6 11 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 11 6 0) (.lf 15 11 6 2)) (.nd (.lf 16 0 11 9) (.lf 14 1 15 14)))
  (.nd (.nd (.lf 15 11 6 3) (.lf 15 11 5 5)) (.nd (.lf 15 9 11 9) (.lf 16 7 10 4))))
  (.nd
  (.nd (.nd (.lf 16 8 7 6) (.lf 16 7 9 7)) (.nd (.lf 15 11 6 4) (.lf 16 8 8 4)))
  (.nd (.nd (.lf 15 8 14 1) (.lf 14 12 10 0)) (.nd (.lf 13 13 9 8) (.lf 14 12 10 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 14 11 13 2) (.lf 14 12 8 8)) (.nd (.lf 14 12 10 3) (.lf 16 6 10 8)))
  (.nd (.nd (.lf 15 11 6 5) (.lf 15 11 7 0)) (.nd (.lf 15 11 7 2) (.lf 16 9 1 0))))
  (.nd
  (.nd (.nd (.lf 16 9 2 0) (.lf 16 9 2 1)) (.nd (.lf 16 9 2 2) (.lf 16 1 13 2)))
  (.nd (.nd (.lf 16 9 3 0) (.lf 16 9 3 2)) (.nd (.lf 13 13 11 1) (.lf 15 11 7 4)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 9 3 3) (.lf 16 7 10 6)) (.nd (.lf 16 9 4 0) (.lf 16 9 4 2)))
  (.nd (.nd (.lf 15 11 6 6) (.lf 16 8 9 2)) (.nd (.lf 16 9 4 3) (.lf 15 9 13 4))))
  (.nd
  (.nd (.nd (.lf 13 13 11 4) (.lf 16 8 9 3)) (.nd (.lf 15 11 7 5) (.lf 16 3 13 3)))
  (.nd (.nd (.lf 16 9 4 4) (.lf 16 9 5 2)) (.nd (.lf 16 6 11 7) (.lf 16 8 9 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 9 5 3) (.lf 15 11 8 0)) (.nd (.lf 15 11 8 2) (.lf 13 13 9 9)))
  (.nd (.nd (.lf 16 7 11 0) (.lf 15 11 8 3)) (.nd (.lf 16 7 10 7) (.lf 16 9 5 4))))
  (.nd
  (.nd (.nd (.lf 16 7 11 3) (.lf 15 11 7 6)) (.nd (.lf 14 11 12 9) (.lf 16 9 6 0)))
  (.nd (.nd (.lf 16 9 6 2) (.lf 16 3 11 10)) (.nd (.lf 15 4 13 13) (.lf 16 7 11 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 9 6 3) (.lf 16 9 5 5)) (.nd (.lf 16 5 12 7) (.lf 17 0 1 0)))
  (.nd (.nd (.lf 17 1 1 0) (.lf 17 1 2 0)) (.nd (.lf 17 0 2 2) (.lf 17 2 1 0))))
  (.nd
  (.nd (.nd (.lf 17 2 2 0) (.lf 17 2 2 1)) (.nd (.lf 17 2 2 2) (.lf 16 6 12 5)))
  (.nd (.nd (.lf 17 2 3 0) (.lf 17 2 3 2)) (.nd (.lf 17 0 4 0) (.lf 17 0 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 2 3 3) (.lf 17 3 1 0)) (.nd (.lf 17 3 2 0) (.lf 14 13 2 1)))
  (.nd (.nd (.lf 14 13 2 2) (.lf 17 3 3 0)) (.nd (.lf 14 13 3 0) (.lf 14 13 3 2))))
  (.nd
  (.nd (.nd (.lf 17 0 4 4) (.lf 17 1 4 4)) (.nd (.lf 17 3 3 3) (.lf 17 3 4 0)))
  (.nd (.nd (.lf 14 13 4 0) (.lf 17 3 4 2)) (.nd (.lf 16 5 12 8) (.lf 16 9 6 6))))))))

private def cbChunk_18 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 3 4 3) (.lf 13 13 12 2)) (.nd (.lf 16 5 13 4) (.lf 17 4 1 0)))
  (.nd (.nd (.lf 17 4 2 0) (.lf 17 4 2 1)) (.nd (.lf 17 4 2 2) (.lf 17 3 5 2))))
  (.nd
  (.nd (.nd (.lf 17 4 3 0) (.lf 17 4 3 2)) (.nd (.lf 17 3 5 3) (.lf 17 2 6 0)))
  (.nd (.nd (.lf 17 4 3 3) (.lf 17 0 5 5)) (.nd (.lf 17 4 4 0) (.lf 17 4 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 3 5 4) (.lf 14 13 5 4)) (.nd (.lf 17 4 4 3) (.lf 13 13 11 8)))
  (.nd (.nd (.lf 16 9 7 6) (.lf 17 3 6 0)) (.nd (.lf 17 3 6 2) (.lf 16 9 8 4))))
  (.nd
  (.nd (.nd (.lf 17 4 4 4) (.lf 17 4 5 2)) (.nd (.lf 17 3 5 5) (.lf 14 13 5 5)))
  (.nd (.nd (.lf 17 4 5 3) (.lf 17 1 7 0)) (.nd (.lf 17 0 7 2) (.lf 17 3 6 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 13 6 4) (.lf 17 0 7 3)) (.nd (.lf 17 5 1 0) (.lf 17 5 2 0)))
  (.nd (.nd (.lf 17 5 2 2) (.lf 17 2 7 3)) (.nd (.lf 17 5 3 0) (.lf 17 5 3 2))))
  (.nd
  (.nd (.nd (.lf 17 4 6 2) (.lf 17 3 6 5)) (.nd (.lf 14 13 6 5) (.lf 17 5 3 3)))
  (.nd (.nd (.lf 17 5 4 0) (.lf 17 4 5 5)) (.nd (.lf 17 5 4 2) (.lf 17 2 6 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 9 8 6) (.lf 17 5 4 3)) (.nd (.lf 17 4 6 4) (.lf 16 8 11 4)))
  (.nd (.nd (.lf 17 3 7 4) (.lf 14 13 7 4)) (.nd (.lf 17 5 5 0) (.lf 17 5 4 4))))
  (.nd
  (.nd (.nd (.lf 17 5 5 2) (.lf 17 3 6 6)) (.nd (.lf 17 0 8 2) (.lf 17 5 5 3)))
  (.nd (.nd (.lf 17 4 6 5) (.lf 17 2 8 1)) (.nd (.lf 17 4 7 2) (.lf 16 10 1 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 10 2 0) (.lf 16 10 2 2)) (.nd (.lf 15 12 1 0) (.lf 15 12 2 0)))
  (.nd (.nd (.lf 15 12 2 1) (.lf 15 12 2 2)) (.nd (.lf 17 5 6 0) (.lf 15 12 3 0))))
  (.nd
  (.nd (.nd (.lf 15 12 3 2) (.lf 16 10 4 0)) (.nd (.lf 17 5 6 3) (.lf 15 12 3 3)))
  (.nd (.nd (.lf 16 8 11 6) (.lf 15 12 4 0)) (.nd (.lf 15 12 4 2) (.lf 17 6 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 6 2 0) (.lf 17 6 2 1)) (.nd (.lf 17 6 2 2) (.lf 16 10 5 0)))
  (.nd (.nd (.lf 17 6 3 0) (.lf 17 6 3 2)) (.nd (.lf 17 1 7 7) (.lf 15 12 4 4))))
  (.nd
  (.nd (.nd (.lf 17 6 3 3) (.lf 17 2 7 7)) (.nd (.lf 17 6 4 0) (.lf 17 6 4 2)))
  (.nd (.nd (.lf 17 5 7 2) (.lf 17 4 8 3)) (.nd (.lf 17 6 4 3) (.lf 17 5 7 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 4 7 6) (.lf 17 2 9 0)) (.nd (.lf 15 12 5 4) (.lf 16 10 6 0)))
  (.nd (.nd (.lf 17 6 4 4) (.lf 17 6 5 2)) (.nd (.lf 15 12 6 0) (.lf 15 12 6 2))))
  (.nd
  (.nd (.nd (.lf 17 6 5 3) (.lf 16 7 13 3)) (.nd (.lf 17 5 6 6) (.lf 15 12 6 3)))
  (.nd (.nd (.lf 15 12 5 5) (.lf 16 10 6 4)) (.nd (.lf 15 11 11 5) (.lf 17 6 5 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 5 7 5) (.lf 15 12 6 4)) (.nd (.lf 17 0 8 7) (.lf 17 6 6 0)))
  (.nd (.nd (.lf 17 6 6 2) (.lf 17 4 7 7)) (.nd (.lf 17 2 8 7) (.lf 16 10 6 5))))
  (.nd
  (.nd (.nd (.lf 17 6 6 3) (.lf 17 6 5 5)) (.nd (.lf 16 6 13 8) (.lf 15 12 6 5)))
  (.nd (.nd (.lf 16 10 7 3) (.lf 15 12 7 2)) (.nd (.lf 17 6 6 4) (.lf 17 5 7 6))))))))

private def cbChunk_19 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 12 7 3) (.lf 17 4 9 3)) (.nd (.lf 16 10 7 4) (.lf 13 12 13 12)))
  (.nd (.nd (.lf 16 6 14 3) (.lf 17 2 9 6)) (.nd (.lf 15 12 7 4) (.lf 16 10 6 6))))
  (.nd
  (.nd (.nd (.lf 17 6 6 5) (.lf 16 4 14 8)) (.nd (.lf 15 12 6 6) (.lf 17 0 10 2)))
  (.nd (.nd (.lf 17 5 8 5) (.lf 17 6 7 3)) (.nd (.lf 17 0 8 8) (.lf 17 7 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 7 2 0) (.lf 17 7 2 2)) (.nd (.lf 17 4 8 7) (.lf 17 7 3 0)))
  (.nd (.nd (.lf 17 7 3 2) (.lf 16 10 8 2)) (.nd (.lf 17 0 9 7) (.lf 17 6 6 6))))
  (.nd
  (.nd (.nd (.lf 17 7 3 3) (.lf 17 7 4 0)) (.nd (.lf 17 2 9 7) (.lf 17 7 4 2)))
  (.nd (.nd (.lf 16 10 7 6) (.lf 17 6 7 5)) (.nd (.lf 17 7 4 3) (.lf 15 12 7 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 5 9 3) (.lf 17 4 9 6)) (.nd (.lf 15 12 8 4) (.lf 17 7 5 0)))
  (.nd (.nd (.lf 17 7 4 4) (.lf 17 7 5 2)) (.nd (.lf 17 6 8 2) (.lf 14 2 17 14))))
  (.nd
  (.nd (.nd (.lf 17 7 5 3) (.lf 17 6 8 3)) (.nd (.lf 16 9 9 9) (.lf 17 4 10 2)))
  (.nd (.nd (.lf 17 6 7 6) (.lf 14 13 10 5)) (.nd (.lf 17 7 5 4) (.lf 17 6 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 5 8 7) (.lf 16 10 7 7)) (.nd (.lf 17 0 9 8) (.lf 17 7 6 0)))
  (.nd (.nd (.lf 17 7 6 2) (.lf 13 12 16 5)) (.nd (.lf 17 4 9 7) (.lf 17 7 6 3))))
  (.nd
  (.nd (.nd (.lf 17 7 5 5) (.lf 17 6 8 5)) (.nd (.lf 16 8 13 2) (.lf 15 12 8 6)))
  (.nd (.nd (.lf 15 12 9 0) (.lf 17 7 6 4)) (.nd (.lf 15 10 13 9) (.lf 17 5 9 6)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 12 9 3) (.lf 17 6 7 7)) (.nd (.lf 17 1 11 1) (.lf 16 10 9 4)))
  (.nd (.nd (.lf 16 7 14 3) (.lf 17 2 11 0)) (.nd (.lf 15 12 9 4) (.lf 17 7 6 5))))
  (.nd
  (.nd (.nd (.lf 17 7 7 0) (.lf 17 7 7 2)) (.nd (.lf 17 6 9 2) (.lf 16 6 13 10)))
  (.nd (.nd (.lf 17 7 7 3) (.lf 16 10 8 7)) (.nd (.lf 17 4 10 6) (.lf 14 13 11 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 12 9 5) (.lf 15 12 8 7)) (.nd (.lf 17 7 7 4) (.lf 17 6 9 4)))
  (.nd (.nd (.lf 17 5 9 7) (.lf 15 11 12 7)) (.nd (.lf 17 0 9 9) (.lf 17 7 6 6))))
  (.nd
  (.nd (.nd (.lf 16 9 12 2) (.lf 17 3 11 4)) (.nd (.lf 17 2 9 9) (.lf 14 12 14 4)))
  (.nd (.nd (.lf 16 10 9 6) (.lf 17 7 7 5)) (.nd (.lf 17 6 8 7) (.lf 17 0 10 8))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 12 9 6) (.lf 17 4 11 0)) (.nd (.lf 17 4 11 2) (.lf 17 8 1 0)))
  (.nd (.nd (.lf 16 11 1 0) (.lf 16 11 2 0)) (.nd (.lf 16 11 2 1) (.lf 16 11 2 2))))
  (.nd
  (.nd (.nd (.lf 17 8 3 0) (.lf 16 11 3 0)) (.nd (.lf 16 11 3 2) (.lf 15 11 13 2)))
  (.nd (.nd (.lf 17 8 3 3) (.lf 16 11 3 3)) (.nd (.lf 17 8 4 0) (.lf 16 11 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 11 4 2) (.lf 16 10 9 7)) (.nd (.lf 17 8 4 3) (.lf 16 11 4 3)))
  (.nd (.nd (.lf 16 7 12 11) (.lf 15 12 9 7)) (.nd (.lf 17 4 9 9) (.lf 17 6 10 2))))
  (.nd
  (.nd (.nd (.lf 17 8 4 4) (.lf 16 11 4 4)) (.nd (.lf 16 11 5 2) (.lf 17 1 11 7)))
  (.nd (.nd (.lf 17 8 5 3) (.lf 16 11 5 3)) (.nd (.lf 15 12 10 5) (.lf 17 4 10 8))))))))

private def cbChunk_20 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 6 10 4) (.lf 17 7 7 7)) (.nd (.lf 17 6 9 7) (.lf 14 14 1 0)))
  (.nd (.nd (.lf 14 14 2 0) (.lf 14 14 2 2)) (.nd (.lf 16 8 11 11) (.lf 14 14 3 0))))
  (.nd
  (.nd (.nd (.lf 14 14 3 2) (.lf 16 11 6 2)) (.nd (.lf 17 5 11 4) (.lf 17 6 10 5)))
  (.nd (.nd (.lf 14 14 3 3) (.lf 14 14 4 0)) (.nd (.lf 16 11 5 5) (.lf 14 14 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 9 12 7) (.lf 15 12 9 8)) (.nd (.lf 14 14 4 3) (.lf 16 11 6 4)))
  (.nd (.nd (.lf 17 5 11 5) (.lf 17 5 9 9)) (.nd (.lf 17 0 11 8) (.lf 14 14 5 0))))
  (.nd
  (.nd (.nd (.lf 14 14 4 4) (.lf 14 14 5 2)) (.nd (.lf 17 6 10 6) (.lf 17 3 12 4)))
  (.nd (.nd (.lf 14 14 5 3) (.lf 16 11 6 5)) (.nd (.lf 17 8 7 2) (.lf 16 11 7 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 12 11 0) (.lf 17 8 7 3)) (.nd (.lf 14 14 5 4) (.lf 17 4 10 9)))
  (.nd (.nd (.lf 15 12 11 3) (.lf 17 3 12 5)) (.nd (.lf 14 13 12 5) (.lf 14 14 6 0))))
  (.nd
  (.nd (.nd (.lf 14 14 6 2) (.lf 16 8 14 5)) (.nd (.lf 16 9 13 3) (.lf 14 14 6 3)))
  (.nd (.nd (.lf 14 14 5 5) (.lf 15 13 1 0)) (.nd (.lf 15 13 2 0) (.lf 15 13 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 0 10 10) (.lf 15 13 3 0)) (.nd (.lf 15 13 3 2) (.lf 16 7 15 4)))
  (.nd (.nd (.lf 17 2 10 10) (.lf 15 12 9 9)) (.nd (.lf 15 13 3 3) (.lf 15 13 4 0))))
  (.nd
  (.nd (.nd (.lf 17 8 8 0) (.lf 15 13 4 2)) (.nd (.lf 16 11 8 1) (.lf 14 14 6 5)))
  (.nd (.nd (.lf 15 13 4 3) (.lf 14 14 7 2)) (.nd (.lf 16 11 8 3) (.lf 15 11 13 8)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 14 7 3) (.lf 15 13 5 0)) (.nd (.lf 15 13 4 4) (.lf 15 13 5 2)))
  (.nd (.nd (.lf 16 11 8 4) (.lf 16 6 13 12)) (.nd (.lf 15 13 5 3) (.lf 17 4 12 6))))
  (.nd
  (.nd (.nd (.lf 17 3 11 9) (.lf 16 9 13 6)) (.nd (.lf 17 7 10 5) (.lf 14 14 6 6)))
  (.nd (.nd (.lf 15 13 5 4) (.lf 17 8 8 5)) (.nd (.lf 16 11 8 5) (.lf 15 9 16 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 9 1 0) (.lf 17 9 2 0)) (.nd (.lf 17 9 2 2) (.lf 17 0 13 2)))
  (.nd (.nd (.lf 17 9 3 0) (.lf 17 9 3 2)) (.nd (.lf 15 13 5 5) (.lf 17 2 13 2))))
  (.nd
  (.nd (.nd (.lf 14 14 8 0) (.lf 17 9 3 3)) (.nd (.lf 17 9 4 0) (.lf 15 13 6 4)))
  (.nd (.nd (.lf 17 9 4 2) (.lf 16 11 8 6)) (.nd (.lf 16 11 9 0) (.lf 17 9 4 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 14 7 6) (.lf 17 8 9 3)) (.nd (.lf 16 11 9 3) (.lf 14 14 8 4)))
  (.nd (.nd (.lf 17 9 5 0) (.lf 17 9 4 4)) (.nd (.lf 17 9 5 2) (.lf 15 13 7 2))))
  (.nd
  (.nd (.nd (.lf 16 11 9 4) (.lf 17 9 5 3)) (.nd (.lf 15 13 7 3) (.lf 16 4 16 8)))
  (.nd (.nd (.lf 17 7 11 0) (.lf 14 14 8 5)) (.nd (.lf 17 7 10 7) (.lf 17 9 5 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 13 7 4) (.lf 17 8 9 5)) (.nd (.lf 17 8 8 7) (.lf 16 11 8 7)))
  (.nd (.nd (.lf 17 9 6 0) (.lf 17 9 6 2)) (.nd (.lf 14 13 11 10) (.lf 17 7 11 4))))
  (.nd
  (.nd (.nd (.lf 17 9 6 3) (.lf 17 9 5 5)) (.nd (.lf 17 6 12 4) (.lf 15 13 7 5)))
  (.nd (.nd (.lf 14 14 8 6) (.lf 14 14 9 2)) (.nd (.lf 17 9 6 4) (.lf 12 12 16 14))))))))

private def cbChunk_21 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 9 14 0) (.lf 14 14 9 3)) (.nd (.lf 15 13 8 0) (.lf 15 13 8 2)))
  (.nd (.nd (.lf 17 6 12 5) (.lf 16 9 14 3)) (.nd (.lf 15 13 8 3) (.lf 14 14 9 4))))
  (.nd
  (.nd (.nd (.lf 17 9 6 5) (.lf 17 9 7 0)) (.nd (.lf 17 9 7 2) (.lf 16 11 10 0)))
  (.nd (.nd (.lf 16 11 10 2) (.lf 17 9 7 3)) (.nd (.lf 17 8 8 8) (.lf 16 11 8 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 7 11 6) (.lf 14 14 8 7)) (.nd (.lf 16 8 15 5) (.lf 17 9 7 4)))
  (.nd (.nd (.lf 17 8 10 4) (.lf 16 11 10 4)) (.nd (.lf 17 8 9 7) (.lf 15 13 8 5))))
  (.nd
  (.nd (.nd (.lf 17 9 6 6) (.lf 15 12 11 9)) (.nd (.lf 17 5 13 4) (.lf 15 12 12 7)))
  (.nd (.nd (.lf 17 6 10 10) (.lf 17 4 12 9)) (.nd (.lf 17 9 7 5) (.lf 15 13 7 7))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 14 14 9 6) (.lf 16 8 15 6)) (.nd (.lf 16 4 14 13) (.lf 17 2 11 11)))
  (.nd (.nd (.lf 16 9 14 6) (.lf 17 9 8 0)) (.nd (.lf 17 9 8 2) (.lf 15 13 9 2))))
  (.nd
  (.nd (.nd (.lf 17 6 12 7) (.lf 17 9 8 3)) (.nd (.lf 17 0 12 10) (.lf 16 12 1 0)))
  (.nd (.nd (.lf 16 12 2 0) (.lf 16 12 2 2)) (.nd (.lf 14 14 10 3) (.lf 18 0 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 0 2 0) (.lf 18 1 2 1)) (.nd (.lf 18 1 2 2) (.lf 18 2 1 0)))
  (.nd (.nd (.lf 18 2 2 0) (.lf 18 2 2 2)) (.nd (.lf 16 8 15 7) (.lf 18 2 3 0))))
  (.nd
  (.nd (.nd (.lf 18 2 3 2) (.lf 18 0 4 0)) (.nd (.lf 18 1 4 0) (.lf 18 0 4 2)))
  (.nd (.nd (.lf 18 3 1 0) (.lf 18 3 2 0)) (.nd (.lf 18 3 2 1) (.lf 18 3 2 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 12 4 4) (.lf 18 3 3 0)) (.nd (.lf 18 3 3 2) (.lf 18 0 5 0)))
  (.nd (.nd (.lf 18 0 4 4) (.lf 18 3 3 3)) (.nd (.lf 16 11 11 3) (.lf 18 3 4 0))))
  (.nd
  (.nd (.nd (.lf 18 3 4 2) (.lf 18 2 5 2)) (.nd (.lf 16 12 5 4) (.lf 18 3 4 3)))
  (.nd (.nd (.lf 18 2 5 3) (.lf 14 14 10 6)) (.nd (.lf 18 0 5 4) (.lf 18 4 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 4 2 0) (.lf 18 4 2 2)) (.nd (.lf 18 3 5 2) (.lf 18 4 3 0)))
  (.nd (.nd (.lf 18 4 3 2) (.lf 18 3 5 3)) (.nd (.lf 17 8 9 9) (.lf 17 10 1 0))))
  (.nd
  (.nd (.nd (.lf 17 10 2 0) (.lf 17 10 2 1)) (.nd (.lf 17 10 2 2) (.lf 18 4 4 2)))
  (.nd (.nd (.lf 17 10 3 0) (.lf 17 10 3 2)) (.nd (.lf 18 4 4 3) (.lf 15 13 9 7))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 10 3 3) (.lf 18 3 6 2)) (.nd (.lf 17 10 4 0) (.lf 17 10 4 2)))
  (.nd (.nd (.lf 18 4 4 4) (.lf 18 4 5 2)) (.nd (.lf 17 10 4 3) (.lf 18 0 6 5))))
  (.nd
  (.nd (.nd (.lf 18 4 5 3) (.lf 18 0 7 2)) (.nd (.lf 18 1 7 2) (.lf 18 3 6 4)))
  (.nd (.nd (.lf 17 10 4 4) (.lf 18 5 1 0)) (.nd (.lf 18 5 2 0) (.lf 18 5 2 1)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 5 2 2) (.lf 13 12 15 14)) (.nd (.lf 18 5 3 0) (.lf 18 5 3 2)))
  (.nd (.nd (.lf 18 4 6 2) (.lf 18 3 6 5)) (.nd (.lf 18 5 3 3) (.lf 17 10 5 4))))
  (.nd
  (.nd (.nd (.lf 18 5 4 0) (.lf 18 5 4 2)) (.nd (.lf 18 3 7 3) (.lf 17 10 6 0)))
  (.nd (.nd (.lf 18 5 4 3) (.lf 18 4 6 4)) (.nd (.lf 15 12 11 11) (.lf 14 14 10 8))))))))

private def cbChunk_22 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 10 6 3) (.lf 17 10 5 5)) (.nd (.lf 18 5 4 4) (.lf 18 5 5 2)))
  (.nd (.nd (.lf 18 3 6 6) (.lf 18 1 8 1)) (.nd (.lf 18 5 5 3) (.lf 18 4 6 5))))
  (.nd
  (.nd (.nd (.lf 18 4 7 0) (.lf 18 4 7 2)) (.nd (.lf 18 3 7 5) (.lf 16 12 8 4)))
  (.nd (.nd (.lf 18 4 7 3) (.lf 18 5 5 4)) (.nd (.lf 17 8 12 4) (.lf 18 0 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 10 6 5) (.lf 18 5 6 0)) (.nd (.lf 18 5 6 2) (.lf 18 3 8 2)))
  (.nd (.nd (.lf 13 13 17 2) (.lf 17 10 7 3)) (.nd (.lf 18 5 6 3) (.lf 18 5 5 5))))
  (.nd
  (.nd (.nd (.lf 17 8 12 5) (.lf 18 3 7 6)) (.nd (.lf 17 9 10 6) (.lf 18 6 1 0)))
  (.nd (.nd (.lf 18 6 2 0) (.lf 18 6 2 2)) (.nd (.lf 17 9 9 8) (.lf 18 6 3 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 6 3 2) (.lf 18 0 7 7)) (.nd (.lf 17 4 14 8) (.lf 14 14 10 9)))
  (.nd (.nd (.lf 18 6 3 3) (.lf 18 6 4 0)) (.nd (.lf 18 5 6 5) (.lf 18 6 4 2))))
  (.nd
  (.nd (.nd (.lf 18 5 7 2) (.lf 18 1 9 0)) (.nd (.lf 18 6 4 3) (.lf 18 5 7 3)))
  (.nd (.nd (.lf 18 4 7 6) (.lf 17 10 8 1)) (.nd (.lf 18 3 7 7) (.lf 18 6 5 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 6 4 4) (.lf 18 6 5 2)) (.nd (.lf 17 9 11 3) (.lf 18 0 9 4)))
  (.nd (.nd (.lf 18 6 5 3) (.lf 18 5 6 6)) (.nd (.lf 18 3 9 0) (.lf 17 10 8 4))))
  (.nd
  (.nd (.nd (.lf 17 9 11 4) (.lf 18 4 8 5)) (.nd (.lf 18 6 5 4) (.lf 18 5 7 5)))
  (.nd (.nd (.lf 17 8 12 7) (.lf 18 0 8 7)) (.nd (.lf 15 14 1 0) (.lf 15 14 2 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 15 14 2 1) (.lf 15 14 2 2)) (.nd (.lf 18 5 8 0) (.lf 15 14 3 0)))
  (.nd (.nd (.lf 15 14 3 2) (.lf 16 9 13 12)) (.nd (.lf 17 4 14 9) (.lf 15 14 3 3))))
  (.nd
  (.nd (.nd (.lf 18 4 8 6) (.lf 15 14 4 0)) (.nd (.lf 15 14 4 2) (.lf 18 3 8 7)))
  (.nd (.nd (.lf 18 0 9 6) (.lf 15 14 4 3)) (.nd (.lf 15 13 12 2) (.lf 17 4 13 11)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 10 8 6) (.lf 17 10 9 0)) (.nd (.lf 17 10 9 2) (.lf 15 14 4 4)))
  (.nd (.nd (.lf 15 14 5 2) (.lf 18 6 7 2)) (.nd (.lf 18 1 10 0) (.lf 15 14 5 3))))
  (.nd
  (.nd (.nd (.lf 18 6 7 3) (.lf 18 0 8 8)) (.nd (.lf 18 7 1 0) (.lf 18 7 2 0)))
  (.nd (.nd (.lf 18 7 2 1) (.lf 18 7 2 2)) (.nd (.lf 15 14 5 4) (.lf 18 7 3 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 7 3 2) (.lf 18 0 9 7)) (.nd (.lf 15 14 6 0) (.lf 18 7 3 3)))
  (.nd (.nd (.lf 18 3 10 2) (.lf 18 7 4 0)) (.nd (.lf 18 7 4 2) (.lf 15 14 6 3))))
  (.nd
  (.nd (.nd (.lf 15 14 5 5) (.lf 18 7 4 3)) (.nd (.lf 18 0 10 5) (.lf 18 5 9 3)))
  (.nd (.nd (.lf 18 4 9 6) (.lf 15 14 6 4)) (.nd (.lf 18 2 10 5) (.lf 18 7 4 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 7 5 2) (.lf 18 6 8 2)) (.nd (.lf 14 14 13 2) (.lf 18 7 5 3)))
  (.nd (.nd (.lf 18 6 8 3) (.lf 17 10 9 6)) (.nd (.lf 16 11 13 6) (.lf 15 14 6 5))))
  (.nd
  (.nd (.nd (.lf 18 6 7 6) (.lf 15 14 7 2)) (.nd (.lf 18 7 5 4) (.lf 18 6 8 4)))
  (.nd (.nd (.lf 15 14 7 3) (.lf 17 11 1 0)) (.nd (.lf 17 11 2 0) (.lf 17 11 2 2))))))))

private def cbChunk_23 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 4 10 4) (.lf 17 11 3 0)) (.nd (.lf 17 11 3 2) (.lf 18 7 6 3)))
  (.nd (.nd (.lf 18 7 5 5) (.lf 18 6 8 5)) (.nd (.lf 17 11 3 3) (.lf 17 11 4 0))))
  (.nd
  (.nd (.nd (.lf 17 10 10 4) (.lf 17 11 4 2)) (.nd (.lf 17 10 9 7) (.lf 18 5 9 6)))
  (.nd (.nd (.lf 17 11 4 3) (.lf 18 6 7 7)) (.nd (.lf 18 0 10 7) (.lf 18 1 10 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 2 11 0) (.lf 17 11 5 0)) (.nd (.lf 17 11 4 4) (.lf 17 11 5 2)))
  (.nd (.nd (.lf 15 14 8 1) (.lf 16 13 1 0)) (.nd (.lf 16 13 2 0) (.lf 16 13 2 1))))
  (.nd
  (.nd (.nd (.lf 16 13 2 2) (.lf 18 6 9 3)) (.nd (.lf 16 13 3 0) (.lf 16 13 3 2)))
  (.nd (.nd (.lf 17 11 5 4) (.lf 18 4 9 8)) (.nd (.lf 16 13 3 3) (.lf 18 6 9 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 13 4 0) (.lf 16 13 4 2)) (.nd (.lf 17 11 6 2) (.lf 17 7 13 10)))
  (.nd (.nd (.lf 16 13 4 3) (.lf 17 11 6 3)) (.nd (.lf 17 11 5 5) (.lf 16 12 10 8))))
  (.nd
  (.nd (.nd (.lf 18 7 7 5) (.lf 18 6 8 7)) (.nd (.lf 16 13 4 4) (.lf 16 13 5 2)))
  (.nd (.nd (.lf 18 4 11 0) (.lf 18 4 11 1)) (.nd (.lf 16 13 5 3) (.lf 18 8 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 8 2 0) (.lf 18 8 2 2)) (.nd (.lf 16 11 14 3) (.lf 18 8 3 0)))
  (.nd (.nd (.lf 18 8 3 2) (.lf 16 13 5 4)) (.nd (.lf 17 11 7 0) (.lf 17 11 7 2))))
  (.nd
  (.nd (.nd (.lf 18 8 3 3) (.lf 18 8 4 0)) (.nd (.lf 16 13 6 2) (.lf 18 8 4 2)))
  (.nd (.nd (.lf 15 14 9 3) (.lf 17 1 15 10)) (.nd (.lf 18 8 4 3) (.lf 16 13 5 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 11 7 4) (.lf 18 6 10 0)) (.nd (.lf 15 14 9 4) (.lf 18 8 5 0)))
  (.nd (.nd (.lf 18 8 4 4) (.lf 18 8 5 2)) (.nd (.lf 18 6 10 3) (.lf 16 9 15 11))))
  (.nd
  (.nd (.nd (.lf 18 8 5 3) (.lf 14 14 12 10)) (.nd (.lf 17 10 9 9) (.lf 17 11 7 5)))
  (.nd (.nd (.lf 18 7 7 7) (.lf 15 14 8 7)) (.nd (.lf 18 8 5 4) (.lf 18 0 10 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 13 7 2) (.lf 16 11 14 6)) (.nd (.lf 17 11 8 0) (.lf 18 8 6 0)))
  (.nd (.nd (.lf 18 8 6 2) (.lf 18 7 9 2)) (.nd (.lf 17 11 8 3) (.lf 18 8 6 3))))
  (.nd
  (.nd (.nd (.lf 18 8 5 5) (.lf 16 13 7 4)) (.nd (.lf 17 11 7 6) (.lf 17 7 13 11)))
  (.nd (.nd (.lf 15 14 9 6) (.lf 18 8 6 4)) (.nd (.lf 18 7 9 4) (.lf 16 12 12 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 5 9 9) (.lf 18 3 12 3)) (.nd (.lf 18 0 11 8) (.lf 16 13 7 5)))
  (.nd (.nd (.lf 18 1 12 5) (.lf 15 14 10 0)) (.nd (.lf 15 14 10 2) (.lf 18 8 6 5))))
  (.nd
  (.nd (.nd (.lf 18 8 7 0) (.lf 18 8 7 2)) (.nd (.lf 16 13 8 0) (.lf 16 13 8 1)))
  (.nd (.nd (.lf 18 8 7 3) (.lf 15 12 16 0)) (.nd (.lf 17 10 11 7) (.lf 17 11 7 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 4 12 2) (.lf 15 14 9 7)) (.nd (.lf 18 8 7 4) (.lf 18 4 12 3)))
  (.nd (.nd (.lf 17 1 15 11) (.lf 16 13 8 4)) (.nd (.lf 17 11 8 6) (.lf 18 8 6 6))))
  (.nd
  (.nd (.nd (.lf 18 7 9 6) (.lf 18 6 11 1)) (.nd (.lf 15 14 10 5) (.lf 17 11 9 3)))
  (.nd (.nd (.lf 18 0 10 10) (.lf 18 8 7 5)) (.nd (.lf 17 5 13 13) (.lf 16 13 8 5))))))))

private def cbChunk_24 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 2 10 10) (.lf 17 11 9 4)) (.nd (.lf 18 7 10 2) (.lf 18 6 11 4)))
  (.nd (.nd (.lf 18 8 8 0) (.lf 18 8 8 2)) (.nd (.lf 18 0 11 9) (.lf 16 13 7 7))))
  (.nd
  (.nd (.nd (.lf 18 8 8 3) (.lf 15 14 10 6)) (.nd (.lf 17 10 11 8) (.lf 17 11 8 7)))
  (.nd (.nd (.lf 18 8 7 6) (.lf 18 7 9 7)) (.nd (.lf 16 13 8 6) (.lf 18 8 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 13 9 2) (.lf 15 12 16 6)) (.nd (.lf 18 5 12 3) (.lf 16 13 9 3)))
  (.nd (.nd (.lf 15 13 13 9) (.lf 18 3 12 7)) (.nd (.lf 18 7 10 5) (.lf 18 6 10 8))))
  (.nd
  (.nd (.nd (.lf 18 5 12 4) (.lf 18 8 8 5)) (.nd (.lf 17 11 9 6) (.lf 18 9 1 0)))
  (.nd (.nd (.lf 18 9 2 0) (.lf 18 9 2 1)) (.nd (.lf 18 9 2 2) (.lf 18 1 13 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 9 3 0) (.lf 18 9 3 2)) (.nd (.lf 18 5 12 5) (.lf 16 13 9 5)))
  (.nd (.nd (.lf 18 9 3 3) (.lf 17 11 10 2)) (.nd (.lf 18 9 4 0) (.lf 18 9 4 2))))
  (.nd
  (.nd (.nd (.lf 18 8 8 6) (.lf 18 8 9 2)) (.nd (.lf 18 9 4 3) (.lf 18 2 13 4)))
  (.nd (.nd (.lf 18 3 13 2) (.lf 18 8 9 3)) (.nd (.lf 17 11 10 4) (.lf 17 11 9 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 9 4 4) (.lf 18 9 5 2)) (.nd (.lf 18 6 11 7) (.lf 18 8 9 4)))
  (.nd (.nd (.lf 18 9 5 3) (.lf 18 3 13 4)) (.nd (.lf 18 2 13 5) (.lf 18 2 11 10))))
  (.nd
  (.nd (.nd (.lf 17 11 10 5) (.lf 18 7 11 2)) (.nd (.lf 18 7 10 7) (.lf 18 9 5 4)))
  (.nd (.nd (.lf 16 13 10 0) (.lf 18 8 8 7)) (.nd (.lf 18 4 13 2) (.lf 18 9 6 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 9 6 2) (.lf 18 3 11 10)) (.nd (.lf 15 12 16 8) (.lf 17 12 1 0)))
  (.nd (.nd (.lf 17 12 2 0) (.lf 17 12 2 1)) (.nd (.lf 17 12 2 2) (.lf 17 11 10 6))))
  (.nd
  (.nd (.nd (.lf 17 12 3 0) (.lf 17 12 3 2)) (.nd (.lf 18 9 6 4) (.lf 17 11 9 8)))
  (.nd (.nd (.lf 17 12 3 3) (.lf 18 7 9 9)) (.nd (.lf 17 12 4 0) (.lf 17 12 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 10 13 4) (.lf 16 13 10 5)) (.nd (.lf 17 12 4 3) (.lf 18 4 11 10)))
  (.nd (.nd (.lf 18 9 6 5) (.lf 18 8 10 0)) (.nd (.lf 18 9 7 2) (.lf 18 8 10 2))))
  (.nd
  (.nd (.nd (.lf 17 12 4 4) (.lf 17 12 5 2)) (.nd (.lf 18 8 10 3) (.lf 17 11 11 1)))
  (.nd (.nd (.lf 17 12 5 3) (.lf 18 5 13 2)) (.nd (.lf 15 14 10 9) (.lf 18 9 7 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 8 10 4) (.lf 18 8 9 7)) (.nd (.lf 18 5 12 8) (.lf 17 12 5 4)))
  (.nd (.nd (.lf 16 13 9 8) (.lf 17 11 11 4)) (.nd (.lf 16 12 11 11) (.lf 17 12 6 0))))
  (.nd
  (.nd (.nd (.lf 17 12 6 2) (.lf 18 9 7 5)) (.nd (.lf 18 8 10 5) (.lf 18 1 11 11)))
  (.nd (.nd (.lf 17 12 6 3) (.lf 17 12 5 5)) (.nd (.lf 18 2 11 11) (.lf 17 11 11 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 9 8 0) (.lf 18 9 8 1)) (.nd (.lf 17 12 6 4) (.lf 16 13 11 0)))
  (.nd (.nd (.lf 16 13 11 2) (.lf 18 9 8 3)) (.nd (.lf 18 1 12 10) (.lf 16 13 11 3))))
  (.nd
  (.nd (.nd (.lf 18 9 7 6) (.lf 18 8 10 6)) (.nd (.lf 15 15 1 0) (.lf 15 15 2 0)))
  (.nd (.nd (.lf 15 15 2 2) (.lf 18 8 9 8)) (.nd (.lf 15 15 3 0) (.lf 15 15 3 2))))))))

private def cbChunk_25 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 3 13 8) (.lf 17 12 7 3)) (.nd (.lf 15 14 12 6) (.lf 15 15 3 3)))
  (.nd (.nd (.lf 15 15 4 0) (.lf 18 9 8 5)) (.nd (.lf 15 15 4 2) (.lf 17 12 7 4))))
  (.nd
  (.nd (.nd (.lf 16 13 9 9) (.lf 15 15 4 3)) (.nd (.lf 18 4 11 11) (.lf 17 12 6 6)))
  (.nd (.nd (.lf 18 8 11 0) (.lf 18 9 7 7)) (.nd (.lf 15 15 5 0) (.lf 15 15 4 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 15 15 5 2) (.lf 17 12 7 5)) (.nd (.lf 18 4 13 8) (.lf 15 15 5 3)))
  (.nd (.nd (.lf 18 9 8 6) (.lf 18 9 9 0)) (.nd (.lf 18 9 9 2) (.lf 18 8 11 4))))
  (.nd
  (.nd (.nd (.lf 17 12 8 0) (.lf 15 15 5 4)) (.nd (.lf 17 12 8 2) (.lf 17 10 13 8)))
  (.nd (.nd (.lf 17 9 13 11) (.lf 17 12 8 3)) (.nd (.lf 15 15 6 0) (.lf 15 15 6 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 12 7 6) (.lf 18 8 11 5)) (.nd (.lf 15 15 6 3) (.lf 18 10 1 0)))
  (.nd (.nd (.lf 18 10 2 0) (.lf 18 10 2 2)) (.nd (.lf 17 9 15 6) (.lf 16 14 1 0))))
  (.nd
  (.nd (.nd (.lf 16 14 2 0) (.lf 16 14 2 2)) (.nd (.lf 18 9 8 7) (.lf 16 14 3 0)))
  (.nd (.nd (.lf 16 14 3 2) (.lf 18 10 4 0)) (.nd (.lf 15 14 13 2) (.lf 18 10 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 0 1 0) (.lf 19 1 1 0)) (.nd (.lf 19 1 2 0) (.lf 19 0 2 2)))
  (.nd (.nd (.lf 19 2 1 0) (.lf 19 2 2 0)) (.nd (.lf 19 2 2 1) (.lf 19 2 2 2))))
  (.nd
  (.nd (.nd (.lf 18 10 4 4) (.lf 19 2 3 0)) (.nd (.lf 19 2 3 2) (.lf 19 0 4 0)))
  (.nd (.nd (.lf 19 0 4 2) (.lf 19 2 3 3)) (.nd (.lf 19 3 1 0) (.lf 19 3 2 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 3 2 2) (.lf 17 12 9 3)) (.nd (.lf 19 3 3 0) (.lf 19 3 3 2)))
  (.nd (.nd (.lf 18 1 13 10) (.lf 19 0 4 4)) (.nd (.lf 19 1 4 4) (.lf 19 3 3 3))))
  (.nd
  (.nd (.nd (.lf 19 3 4 0) (.lf 19 2 4 4)) (.nd (.lf 19 3 4 2) (.lf 16 14 6 0)))
  (.nd (.nd (.lf 18 10 5 5) (.lf 19 3 4 3)) (.nd (.lf 18 9 9 7) (.lf 16 14 6 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 4 1 0) (.lf 19 4 2 0)) (.nd (.lf 19 4 2 1) (.lf 19 4 2 2)))
  (.nd (.nd (.lf 19 3 5 2) (.lf 19 4 3 0)) (.nd (.lf 19 4 3 2) (.lf 19 3 5 3))))
  (.nd
  (.nd (.nd (.lf 19 2 6 0) (.lf 19 4 3 3)) (.nd (.lf 19 0 5 5) (.lf 19 4 4 0)))
  (.nd (.nd (.lf 19 4 4 2) (.lf 19 3 5 4)) (.nd (.lf 19 2 5 5) (.lf 19 4 4 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 14 7 0) (.lf 16 14 7 2)) (.nd (.lf 19 3 6 0) (.lf 19 3 6 2)))
  (.nd (.nd (.lf 16 14 7 3) (.lf 19 4 4 4)) (.nd (.lf 19 4 5 2) (.lf 19 3 5 5))))
  (.nd
  (.nd (.nd (.lf 18 6 14 3) (.lf 19 4 5 3)) (.nd (.lf 19 1 7 0) (.lf 18 10 6 6)))
  (.nd (.nd (.lf 19 3 6 4) (.lf 19 2 6 5)) (.nd (.lf 19 0 7 3) (.lf 19 5 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 5 2 0) (.lf 19 5 2 2)) (.nd (.lf 19 2 7 3) (.lf 19 5 3 0)))
  (.nd (.nd (.lf 19 5 3 2) (.lf 19 4 6 2)) (.nd (.lf 19 3 6 5) (.lf 19 3 7 0))))
  (.nd
  (.nd (.nd (.lf 19 5 3 3) (.lf 19 5 4 0)) (.nd (.lf 19 4 5 5) (.lf 19 5 4 2)))
  (.nd (.nd (.lf 19 2 6 6) (.lf 16 14 8 2)) (.nd (.lf 19 5 4 3) (.lf 19 4 6 4))))))))

private def cbChunk_26 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 10 7 6) (.lf 19 3 7 4)) (.nd (.lf 19 2 7 5) (.lf 19 5 5 0)))
  (.nd (.nd (.lf 19 5 4 4) (.lf 19 5 5 2)) (.nd (.lf 19 3 6 6) (.lf 19 0 8 2))))
  (.nd
  (.nd (.nd (.lf 19 5 5 3) (.lf 19 4 6 5)) (.nd (.lf 19 2 8 1) (.lf 19 4 7 2)))
  (.nd (.nd (.lf 19 3 7 5) (.lf 19 0 7 6)) (.nd (.lf 19 5 5 4) (.lf 18 4 12 12)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 0 8 4) (.lf 19 2 7 6)) (.nd (.lf 17 12 9 8) (.lf 19 5 6 0)))
  (.nd (.nd (.lf 19 5 6 2) (.lf 18 10 7 7)) (.nd (.lf 18 7 11 11) (.lf 19 5 6 3))))
  (.nd
  (.nd (.nd (.lf 19 5 5 5) (.lf 16 14 7 7)) (.nd (.lf 19 0 8 5) (.lf 19 3 7 6)))
  (.nd (.nd (.lf 19 6 1 0) (.lf 19 6 2 0)) (.nd (.lf 19 6 2 1) (.lf 19 6 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 14 8 6) (.lf 19 6 3 0)) (.nd (.lf 19 6 3 2) (.lf 19 1 7 7)))
  (.nd (.nd (.lf 15 15 8 8) (.lf 19 6 3 3)) (.nd (.lf 19 2 7 7) (.lf 19 6 4 0))))
  (.nd
  (.nd (.nd (.lf 19 6 4 2) (.lf 19 5 7 2)) (.nd (.lf 19 4 8 3) (.lf 19 6 4 3)))
  (.nd (.nd (.lf 19 5 7 3) (.lf 19 4 7 6)) (.nd (.lf 17 13 1 0) (.lf 17 13 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 13 2 2) (.lf 19 6 4 4)) (.nd (.lf 17 13 3 0) (.lf 17 13 3 2)))
  (.nd (.nd (.lf 19 0 9 4) (.lf 19 6 5 3)) (.nd (.lf 17 12 9 9) (.lf 17 13 3 3))))
  (.nd
  (.nd (.nd (.lf 17 13 4 0) (.lf 18 5 13 11)) (.nd (.lf 17 13 4 2) (.lf 18 9 10 9)))
  (.nd (.nd (.lf 19 6 5 4) (.lf 17 13 4 3)) (.nd (.lf 19 0 9 5) (.lf 19 0 8 7)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 6 6 0) (.lf 19 6 6 2)) (.nd (.lf 17 13 5 0) (.lf 17 13 4 4)))
  (.nd (.nd (.lf 17 13 5 2) (.lf 19 6 6 3)) (.nd (.lf 19 6 5 5) (.lf 17 13 5 3))))
  (.nd
  (.nd (.nd (.lf 18 11 1 0) (.lf 18 11 2 0)) (.nd (.lf 18 11 2 1) (.lf 18 11 2 2)))
  (.nd (.nd (.lf 19 5 7 6) (.lf 18 11 3 0)) (.nd (.lf 18 11 3 2) (.lf 19 5 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 9 12 5) (.lf 18 11 3 3)) (.nd (.lf 17 13 6 0) (.lf 18 11 4 0)))
  (.nd (.nd (.lf 18 11 4 2) (.lf 19 6 6 5)) (.nd (.lf 17 13 6 3) (.lf 18 11 4 3))))
  (.nd
  (.nd (.nd (.lf 19 0 10 2) (.lf 19 5 8 5)) (.nd (.lf 19 6 7 3) (.lf 19 0 8 8)))
  (.nd (.nd (.lf 19 7 1 0) (.lf 19 7 2 0)) (.nd (.lf 19 7 2 2) (.lf 19 4 8 7))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 7 3 0) (.lf 19 7 3 2)) (.nd (.lf 19 1 10 4) (.lf 19 0 9 7)))
  (.nd (.nd (.lf 19 6 6 6) (.lf 19 7 3 3)) (.nd (.lf 19 7 4 0) (.lf 17 13 7 0))))
  (.nd
  (.nd (.nd (.lf 19 7 4 2) (.lf 19 5 9 2)) (.nd (.lf 19 6 7 5) (.lf 19 7 4 3)))
  (.nd (.nd (.lf 18 11 6 0) (.lf 18 11 6 2)) (.nd (.lf 19 4 9 6) (.lf 19 3 10 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 7 5 0) (.lf 19 7 4 4)) (.nd (.lf 19 7 5 2) (.lf 19 6 8 2)))
  (.nd (.nd (.lf 18 9 12 7) (.lf 19 7 5 3)) (.nd (.lf 17 13 6 6) (.lf 18 11 6 4))))
  (.nd
  (.nd (.nd (.lf 19 4 10 2) (.lf 19 6 7 6)) (.nd (.lf 17 11 12 11) (.lf 19 7 5 4)))
  (.nd (.nd (.lf 17 13 7 5) (.lf 19 5 8 7)) (.nd (.lf 15 14 12 12) (.lf 19 0 9 8))))))))

private def cbChunk_27 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 7 6 0) (.lf 19 7 6 2)) (.nd (.lf 18 10 10 7) (.lf 18 11 7 2)))
  (.nd (.nd (.lf 19 7 6 3) (.lf 19 7 5 5)) (.nd (.lf 18 11 7 3) (.lf 17 13 8 3))))
  (.nd
  (.nd (.nd (.lf 19 3 10 6) (.lf 16 14 11 3)) (.nd (.lf 19 7 6 4) (.lf 17 13 7 6)))
  (.nd (.nd (.lf 18 11 7 4) (.lf 18 8 14 5)) (.nd (.lf 19 6 7 7) (.lf 19 1 11 1)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 11 6 6) (.lf 15 15 11 7)) (.nd (.lf 19 2 11 0) (.lf 19 2 11 2)))
  (.nd (.nd (.lf 19 7 6 5) (.lf 19 7 7 0)) (.nd (.lf 19 7 7 2) (.lf 19 6 9 2))))
  (.nd
  (.nd (.nd (.lf 17 13 8 5) (.lf 19 7 7 3)) (.nd (.lf 19 6 9 3) (.lf 19 4 10 6)))
  (.nd (.nd (.lf 19 3 11 1) (.lf 18 11 8 0)) (.nd (.lf 18 11 8 1) (.lf 19 7 7 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 13 7 7) (.lf 19 5 9 7)) (.nd (.lf 18 11 8 3) (.lf 19 0 9 9)))
  (.nd (.nd (.lf 19 7 6 6) (.lf 18 11 7 6)) (.nd (.lf 19 3 11 4) (.lf 17 13 8 6))))
  (.nd
  (.nd (.nd (.lf 18 11 8 4) (.lf 18 6 13 12)) (.nd (.lf 19 7 7 5) (.lf 19 6 8 7)))
  (.nd (.nd (.lf 17 13 9 3) (.lf 19 1 10 8)) (.nd (.lf 19 4 11 0) (.lf 19 4 11 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 8 1 0) (.lf 19 8 2 0)) (.nd (.lf 19 8 2 1) (.lf 19 8 2 2)))
  (.nd (.nd (.lf 16 13 14 8) (.lf 19 8 3 0)) (.nd (.lf 19 8 3 2) (.lf 14 11 18 16))))
  (.nd
  (.nd (.nd (.lf 17 12 12 8) (.lf 19 8 3 3)) (.nd (.lf 18 11 7 7) (.lf 19 8 4 0)))
  (.nd (.nd (.lf 19 8 4 2) (.lf 19 5 9 8)) (.nd (.lf 16 14 11 7) (.lf 19 8 4 3)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 10 14 12) (.lf 18 11 8 6)) (.nd (.lf 18 11 9 0) (.lf 18 11 9 2)))
  (.nd (.nd (.lf 19 6 10 2) (.lf 19 8 4 4)) (.nd (.lf 19 8 5 2) (.lf 19 6 8 8))))
  (.nd
  (.nd (.nd (.lf 19 1 11 7) (.lf 19 8 5 3)) (.nd (.lf 18 7 14 10) (.lf 17 13 9 6)))
  (.nd (.nd (.lf 18 11 9 4) (.lf 19 6 10 4)) (.nd (.lf 19 7 7 7) (.lf 19 6 9 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 8 5 4) (.lf 19 1 10 9)) (.nd (.lf 19 4 11 6) (.lf 15 15 12 7)))
  (.nd (.nd (.lf 19 8 6 0) (.lf 19 8 6 2)) (.nd (.lf 19 7 9 2) (.lf 18 11 8 7))))
  (.nd
  (.nd (.nd (.lf 17 13 8 8) (.lf 19 8 6 3)) (.nd (.lf 19 8 5 5) (.lf 19 0 12 4)))
  (.nd (.nd (.lf 16 13 15 5) (.lf 17 12 12 9)) (.nd (.lf 19 3 10 9) (.lf 19 8 6 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 7 9 4) (.lf 19 5 11 5)) (.nd (.lf 16 15 1 0) (.lf 16 15 2 0)))
  (.nd (.nd (.lf 16 15 2 1) (.lf 16 15 2 2)) (.nd (.lf 18 11 9 6) (.lf 16 15 3 0))))
  (.nd
  (.nd (.nd (.lf 16 15 3 2) (.lf 19 8 6 5)) (.nd (.lf 19 7 8 7) (.lf 16 15 3 3)))
  (.nd (.nd (.lf 15 15 13 3) (.lf 16 15 4 0)) (.nd (.lf 16 15 4 2) (.lf 18 11 10 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 11 10 2) (.lf 16 15 4 3)) (.nd (.lf 19 3 12 5) (.lf 18 11 8 8)))
  (.nd (.nd (.lf 19 8 7 4) (.lf 19 4 12 3)) (.nd (.lf 18 8 15 5) (.lf 16 15 4 4))))
  (.nd
  (.nd (.nd (.lf 16 15 5 2) (.lf 19 7 9 6)) (.nd (.lf 19 6 11 0) (.lf 16 15 5 3)))
  (.nd (.nd (.lf 17 13 9 8) (.lf 19 0 10 10)) (.nd (.lf 19 8 7 5) (.lf 17 12 11 11))))))))

private def cbChunk_28 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 14 12 7) (.lf 19 2 10 10)) (.nd (.lf 16 15 5 4) (.lf 19 4 11 8)))
  (.nd (.nd (.lf 19 7 10 2) (.lf 19 8 8 0)) (.nd (.lf 16 15 6 0) (.lf 16 15 6 2))))
  (.nd
  (.nd (.nd (.lf 19 1 11 9) (.lf 19 0 12 7)) (.nd (.lf 19 8 8 3) (.lf 16 15 6 3)))
  (.nd (.nd (.lf 16 15 5 5) (.lf 19 8 7 6)) (.nd (.lf 19 7 9 7) (.lf 18 12 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 12 2 0) (.lf 18 12 2 2)) (.nd (.lf 18 10 13 2) (.lf 18 12 3 0)))
  (.nd (.nd (.lf 18 12 3 2) (.lf 19 3 11 9)) (.nd (.lf 17 13 11 4) (.lf 18 11 9 8))))
  (.nd
  (.nd (.nd (.lf 18 12 3 3) (.lf 18 12 4 0)) (.nd (.lf 19 8 8 5) (.lf 18 12 4 2)))
  (.nd (.nd (.lf 16 14 12 8) (.lf 19 9 1 0)) (.nd (.lf 19 9 2 0) (.lf 19 9 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 15 7 3) (.lf 19 9 3 0)) (.nd (.lf 19 9 3 2) (.lf 18 12 5 0)))
  (.nd (.nd (.lf 18 12 4 4) (.lf 18 12 5 2)) (.nd (.lf 19 9 3 3) (.lf 19 9 4 0))))
  (.nd
  (.nd (.nd (.lf 18 12 5 3) (.lf 19 9 4 2)) (.nd (.lf 16 15 6 6) (.lf 19 8 9 2)))
  (.nd (.nd (.lf 19 9 4 3) (.lf 19 3 13 2)) (.nd (.lf 18 12 5 4) (.lf 17 13 11 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 15 7 5) (.lf 19 9 5 0)) (.nd (.lf 19 9 4 4) (.lf 19 9 5 2)))
  (.nd (.nd (.lf 18 12 6 2) (.lf 19 0 11 10)) (.nd (.lf 19 9 5 3) (.lf 18 12 6 3))))
  (.nd
  (.nd (.nd (.lf 18 12 5 5) (.lf 16 15 8 2)) (.nd (.lf 19 7 11 1) (.lf 18 11 9 9)))
  (.nd (.nd (.lf 19 9 5 4) (.lf 18 12 6 4)) (.nd (.lf 19 8 9 5) (.lf 17 14 1 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 14 2 0) (.lf 17 14 2 1)) (.nd (.lf 17 14 2 2) (.lf 19 4 13 3)))
  (.nd (.nd (.lf 17 14 3 0) (.lf 17 14 3 2)) (.nd (.lf 19 9 5 5) (.lf 18 12 6 5))))
  (.nd
  (.nd (.nd (.lf 17 14 3 3) (.lf 18 12 7 2)) (.nd (.lf 17 14 4 0) (.lf 17 14 4 2)))
  (.nd (.nd (.lf 18 12 7 3) (.lf 18 6 17 0)) (.nd (.lf 17 14 4 3) (.lf 19 7 9 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 3 13 6) (.lf 19 6 12 5)) (.nd (.lf 18 12 7 4) (.lf 19 4 13 5)))
  (.nd (.nd (.lf 17 14 4 4) (.lf 17 14 5 2)) (.nd (.lf 19 9 7 0) (.lf 18 12 6 6))))
  (.nd
  (.nd (.nd (.lf 17 14 5 3) (.lf 17 11 13 13)) (.nd (.lf 19 9 7 3) (.lf 16 15 8 6)))
  (.nd (.nd (.lf 16 15 9 0) (.lf 18 12 7 5)) (.nd (.lf 18 10 11 11) (.lf 17 14 5 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 9 7 4) (.lf 19 8 10 4)) (.nd (.lf 16 14 11 11) (.lf 17 14 6 0)))
  (.nd (.nd (.lf 17 14 6 2) (.lf 19 9 6 6)) (.nd (.lf 16 15 9 4) (.lf 19 5 13 4))))
  (.nd
  (.nd (.nd (.lf 17 14 6 3) (.lf 17 14 5 5)) (.nd (.lf 19 4 12 9) (.lf 19 9 7 5)))
  (.nd (.nd (.lf 18 12 7 6) (.lf 18 11 12 3)) (.nd (.lf 17 14 6 4) (.lf 18 12 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 15 9 5) (.lf 16 15 8 7)) (.nd (.lf 19 9 8 0) (.lf 19 9 8 2)))
  (.nd (.nd (.lf 19 0 13 8) (.lf 19 6 12 7)) (.nd (.lf 19 9 8 3) (.lf 19 0 12 10))))
  (.nd
  (.nd (.nd (.lf 17 14 6 5) (.lf 18 12 8 5)) (.nd (.lf 17 14 7 2) (.lf 19 8 10 6)))
  (.nd (.nd (.lf 19 7 10 9) (.lf 17 14 7 3)) (.nd (.lf 19 2 14 1) (.lf 19 8 9 8))))))))

private def cbChunk_29 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 15 9 6) (.lf 18 12 7 7)) (.nd (.lf 19 2 14 3) (.lf 17 14 7 4)))
  (.nd (.nd (.lf 19 3 12 10) (.lf 17 13 11 9)) (.nd (.lf 19 7 12 4) (.lf 17 14 6 6))))
  (.nd
  (.nd (.nd (.lf 18 12 8 6) (.lf 18 12 9 2)) (.nd (.lf 16 15 10 2) (.lf 18 8 13 13)))
  (.nd (.nd (.lf 19 4 11 11) (.lf 17 14 7 5)) (.nd (.lf 19 8 11 0) (.lf 19 9 7 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 8 10 7) (.lf 19 6 12 8)) (.nd (.lf 19 8 11 3) (.lf 18 12 9 4)))
  (.nd (.nd (.lf 17 14 8 0) (.lf 17 14 8 1)) (.nd (.lf 17 14 8 2) (.lf 19 9 9 2))))
  (.nd
  (.nd (.nd (.lf 19 0 13 9) (.lf 17 14 8 3)) (.nd (.lf 19 4 14 1) (.lf 19 9 9 3)))
  (.nd (.nd (.lf 17 14 7 6) (.lf 18 12 8 7)) (.nd (.lf 16 15 10 5) (.lf 17 14 8 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 7 12 6) (.lf 19 9 9 4)) (.nd (.lf 17 10 16 12) (.lf 19 8 9 9)))
  (.nd (.nd (.lf 19 10 1 0) (.lf 19 10 2 0)) (.nd (.lf 19 10 2 1) (.lf 19 10 2 2))))
  (.nd
  (.nd (.nd (.lf 18 4 17 10) (.lf 19 10 3 0)) (.nd (.lf 19 10 3 2) (.lf 19 9 8 7)))
  (.nd (.nd (.lf 18 12 9 6) (.lf 19 10 3 3)) (.nd (.lf 19 0 12 11) (.lf 19 10 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 10 4 2) (.lf 17 14 7 7)) (.nd (.lf 19 8 11 6) (.lf 19 10 4 3)))
  (.nd (.nd (.lf 17 11 14 13) (.lf 18 12 10 0)) (.nd (.lf 19 6 12 9) (.lf 18 12 10 2))))
  (.nd
  (.nd (.nd (.lf 17 14 8 6) (.lf 19 10 4 4)) (.nd (.lf 19 10 5 2) (.lf 19 3 12 11)))
  (.nd (.nd (.lf 19 5 14 3) (.lf 19 10 5 3)) (.nd (.lf 18 5 18 3) (.lf 18 8 15 11)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 12 10 4) (.lf 18 12 9 7)) (.nd (.lf 16 15 10 7) (.lf 17 14 9 4)))
  (.nd (.nd (.lf 19 10 5 4) (.lf 19 9 10 2)) (.nd (.lf 15 15 13 11) (.lf 19 9 8 8))))
  (.nd
  (.nd (.nd (.lf 19 10 6 0) (.lf 19 10 6 2)) (.nd (.lf 18 12 10 5) (.lf 16 15 11 4)))
  (.nd (.nd (.lf 16 13 17 3) (.lf 19 10 6 3)) (.nd (.lf 19 10 5 5) (.lf 19 9 9 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 8 10 9) (.lf 19 8 12 2)) (.nd (.lf 19 3 13 10) (.lf 19 10 6 4)))
  (.nd (.nd (.lf 19 7 13 4) (.lf 16 15 9 9)) (.nd (.lf 19 5 13 9) (.lf 15 12 18 14))))
  (.nd
  (.nd (.nd (.lf 19 9 10 5) (.lf 18 12 10 6)) (.nd (.lf 18 11 13 6) (.lf 19 8 12 4)))
  (.nd (.nd (.lf 19 5 14 6) (.lf 19 10 6 5)) (.nd (.lf 16 15 10 8) (.lf 19 10 7 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 7 11 10) (.lf 18 8 17 0)) (.nd (.lf 19 10 7 3) (.lf 19 8 11 8)))
  (.nd (.nd (.lf 16 15 11 6) (.lf 19 8 12 5)) (.nd (.lf 17 14 10 0) (.lf 17 14 10 2))))
  (.nd
  (.nd (.nd (.lf 19 10 7 4) (.lf 17 13 11 11)) (.nd (.lf 17 14 8 8) (.lf 20 0 1 0)))
  (.nd (.nd (.lf 20 0 2 0) (.lf 20 1 2 1)) (.nd (.lf 20 1 2 2) (.lf 20 2 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 2 2 0) (.lf 20 2 2 2)) (.nd (.lf 19 10 7 5) (.lf 20 2 3 0)))
  (.nd (.nd (.lf 20 2 3 2) (.lf 20 0 4 0)) (.nd (.lf 20 1 4 0) (.lf 20 0 4 2))))
  (.nd
  (.nd (.nd (.lf 20 3 1 0) (.lf 18 13 1 0)) (.nd (.lf 18 13 2 0) (.lf 18 13 2 1)))
  (.nd (.nd (.lf 18 13 2 2) (.lf 20 3 3 0)) (.nd (.lf 18 13 3 0) (.lf 18 13 3 2))))))))

private def cbChunk_30 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 0 4 4) (.lf 20 3 3 3)) (.nd (.lf 18 13 3 3) (.lf 20 3 4 0)))
  (.nd (.nd (.lf 18 13 4 0) (.lf 18 13 4 2)) (.nd (.lf 18 5 16 13) (.lf 20 3 4 3))))
  (.nd
  (.nd (.nd (.lf 18 13 4 3) (.lf 19 8 12 7)) (.nd (.lf 20 0 5 4) (.lf 20 4 1 0)))
  (.nd (.nd (.lf 20 4 2 0) (.lf 20 4 2 2)) (.nd (.lf 18 13 4 4) (.lf 20 4 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 4 3 2) (.lf 20 3 5 3)) (.nd (.lf 18 13 5 3) (.lf 20 2 6 0)))
  (.nd (.nd (.lf 20 4 3 3) (.lf 20 4 4 0)) (.nd (.lf 19 10 7 7) (.lf 20 4 4 2))))
  (.nd
  (.nd (.nd (.lf 20 3 5 4) (.lf 18 13 5 4)) (.nd (.lf 20 4 4 3) (.lf 17 13 14 6)))
  (.nd (.nd (.lf 20 3 6 0) (.lf 18 13 6 0)) (.nd (.lf 18 13 6 2) (.lf 20 4 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 4 4 4) (.lf 20 4 5 2)) (.nd (.lf 20 3 5 5) (.lf 18 13 5 5)))
  (.nd (.nd (.lf 20 4 5 3) (.lf 20 0 7 2)) (.nd (.lf 20 1 7 2) (.lf 20 3 6 4))))
  (.nd
  (.nd (.nd (.lf 18 13 6 4) (.lf 20 5 1 0)) (.nd (.lf 20 5 2 0) (.lf 20 5 2 1)))
  (.nd (.nd (.lf 20 5 2 2) (.lf 17 9 16 15)) (.nd (.lf 20 5 3 0) (.lf 20 5 3 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 4 6 2) (.lf 20 3 6 5)) (.nd (.lf 20 5 3 3) (.lf 20 4 6 3)))
  (.nd (.nd (.lf 20 5 4 0) (.lf 20 5 4 2)) (.nd (.lf 20 3 7 3) (.lf 20 2 6 6))))
  (.nd
  (.nd (.nd (.lf 20 5 4 3) (.lf 20 4 6 4)) (.nd (.lf 19 7 14 5) (.lf 17 14 10 8)))
  (.nd (.nd (.lf 20 3 7 4) (.lf 18 13 7 4)) (.nd (.lf 20 5 4 4) (.lf 20 5 5 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 3 6 6) (.lf 18 13 6 6)) (.nd (.lf 20 5 5 3) (.lf 20 4 6 5)))
  (.nd (.nd (.lf 20 4 7 0) (.lf 20 4 7 2)) (.nd (.lf 20 3 7 5) (.lf 18 13 7 5))))
  (.nd
  (.nd (.nd (.lf 20 4 7 3) (.lf 20 5 5 4)) (.nd (.lf 19 11 1 0) (.lf 16 16 1 0)))
  (.nd (.nd (.lf 16 16 2 0) (.lf 16 16 2 2)) (.nd (.lf 19 11 3 0) (.lf 16 16 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 16 16 3 2) (.lf 19 9 12 5)) (.nd (.lf 20 5 6 3) (.lf 19 11 3 3)))
  (.nd (.nd (.lf 16 16 3 3) (.lf 16 16 4 0)) (.nd (.lf 19 11 4 2) (.lf 20 6 1 0))))
  (.nd
  (.nd (.nd (.lf 20 6 2 0) (.lf 20 6 2 2)) (.nd (.lf 16 16 4 3) (.lf 20 6 3 0)))
  (.nd (.nd (.lf 20 6 3 2) (.lf 20 0 7 7)) (.nd (.lf 19 11 5 0) (.lf 19 11 4 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 6 3 3) (.lf 20 6 4 0)) (.nd (.lf 20 5 6 5) (.lf 20 6 4 2)))
  (.nd (.nd (.lf 16 16 5 3) (.lf 20 1 9 0)) (.nd (.lf 20 6 4 3) (.lf 20 5 7 3))))
  (.nd
  (.nd (.nd (.lf 20 4 7 6) (.lf 19 11 5 4)) (.nd (.lf 16 16 5 4) (.lf 20 6 5 0)))
  (.nd (.nd (.lf 20 6 4 4) (.lf 20 6 5 2)) (.nd (.lf 19 11 6 0) (.lf 16 16 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 6 5 3) (.lf 20 5 6 6)) (.nd (.lf 19 11 6 3) (.lf 19 11 5 5)))
  (.nd (.nd (.lf 16 16 5 5) (.lf 20 4 8 5)) (.nd (.lf 20 6 5 4) (.lf 20 5 7 5))))
  (.nd
  (.nd (.nd (.lf 19 11 6 4) (.lf 16 16 6 4)) (.nd (.lf 20 1 8 7) (.lf 17 15 1 0)))
  (.nd (.nd (.lf 17 15 2 0) (.lf 17 15 2 2)) (.nd (.lf 20 5 8 0) (.lf 17 15 3 0))))))))

private def cbChunk_31 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 15 3 2) (.lf 18 12 13 3)) (.nd (.lf 19 11 6 5) (.lf 16 16 6 5)))
  (.nd (.nd (.lf 17 15 3 3) (.lf 17 15 4 0)) (.nd (.lf 20 5 7 6) (.lf 17 15 4 2))))
  (.nd
  (.nd (.nd (.lf 16 16 7 3) (.lf 20 5 8 4)) (.nd (.lf 17 15 4 3) (.lf 19 9 13 0)))
  (.nd (.nd (.lf 20 2 9 6) (.lf 19 11 7 4)) (.nd (.lf 16 16 7 4) (.lf 17 15 5 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 15 4 4) (.lf 17 15 5 2)) (.nd (.lf 19 11 6 6) (.lf 16 16 6 6)))
  (.nd (.nd (.lf 17 15 5 3) (.lf 20 0 8 8)) (.nd (.lf 20 7 1 0) (.lf 20 7 2 0))))
  (.nd
  (.nd (.nd (.lf 20 7 2 1) (.lf 20 7 2 2)) (.nd (.lf 17 15 5 4) (.lf 20 7 3 0)))
  (.nd (.nd (.lf 20 7 3 2) (.lf 20 0 9 7)) (.nd (.lf 20 1 9 7) (.lf 20 7 3 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 15 6 2) (.lf 20 7 4 0)) (.nd (.lf 20 7 4 2) (.lf 17 15 6 3)))
  (.nd (.nd (.lf 17 15 5 5) (.lf 20 7 4 3)) (.nd (.lf 20 0 10 5) (.lf 19 11 7 6))))
  (.nd
  (.nd (.nd (.lf 16 16 7 6) (.lf 17 15 6 4)) (.nd (.lf 19 11 8 4) (.lf 20 7 4 4)))
  (.nd (.nd (.lf 20 7 5 2) (.lf 20 6 8 2)) (.nd (.lf 19 8 12 11) (.lf 20 7 5 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 6 8 3) (.lf 20 4 10 0)) (.nd (.lf 17 14 13 3) (.lf 17 15 6 5)))
  (.nd (.nd (.lf 17 15 7 0) (.lf 17 15 7 2)) (.nd (.lf 20 7 5 4) (.lf 20 6 8 4))))
  (.nd
  (.nd (.nd (.lf 17 15 7 3) (.lf 20 0 9 8)) (.nd (.lf 20 7 6 0) (.lf 20 7 6 2)))
  (.nd (.nd (.lf 19 11 7 7) (.lf 16 16 7 7)) (.nd (.lf 17 15 7 4) (.lf 20 7 6 3)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 7 5 5) (.lf 20 6 8 5)) (.nd (.lf 17 14 13 5) (.lf 17 15 6 6)))
  (.nd (.nd (.lf 16 16 8 6) (.lf 20 7 6 4)) (.nd (.lf 20 4 10 5) (.lf 20 5 9 6))))
  (.nd
  (.nd (.nd (.lf 19 11 9 3) (.lf 17 15 7 5)) (.nd (.lf 20 0 10 7) (.lf 20 1 10 7)))
  (.nd (.nd (.lf 20 2 11 0) (.lf 20 2 11 1)) (.nd (.lf 19 11 9 4) (.lf 20 7 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 15 8 0) (.lf 20 7 7 2)) (.nd (.lf 18 12 13 8) (.lf 20 0 11 4)))
  (.nd (.nd (.lf 20 7 7 3) (.lf 20 6 9 3)) (.nd (.lf 20 3 11 0) (.lf 18 13 11 0))))
  (.nd
  (.nd (.nd (.lf 17 15 7 6) (.lf 16 16 8 7)) (.nd (.lf 20 7 7 4) (.lf 17 15 8 4)))
  (.nd (.nd (.lf 20 5 9 7) (.lf 20 0 11 5)) (.nd (.lf 20 7 6 6) (.lf 15 14 17 13))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 15 12 11) (.lf 20 3 11 4)) (.nd (.lf 20 2 9 9) (.lf 19 9 12 10)))
  (.nd (.nd (.lf 20 7 7 5) (.lf 17 15 8 5)) (.nd (.lf 17 14 13 7) (.lf 19 11 9 6))))
  (.nd
  (.nd (.nd (.lf 16 16 9 6) (.lf 20 4 11 1)) (.nd (.lf 20 4 10 7) (.lf 20 8 1 0)))
  (.nd (.nd (.lf 20 8 2 0) (.lf 20 8 2 2)) (.nd (.lf 19 0 17 4) (.lf 20 8 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 8 3 2) (.lf 16 16 10 0)) (.nd (.lf 19 11 10 2) (.lf 20 7 7 6)))
  (.nd (.nd (.lf 20 8 3 3) (.lf 20 8 4 0)) (.nd (.lf 20 7 8 4) (.lf 20 8 4 2))))
  (.nd
  (.nd (.nd (.lf 20 5 9 8) (.lf 17 15 9 3)) (.nd (.lf 20 8 4 3) (.lf 19 11 10 4)))
  (.nd (.nd (.lf 19 11 9 7) (.lf 16 16 9 7)) (.nd (.lf 20 4 9 9) (.lf 20 8 5 0))))))))

private def cbChunk_32 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 8 4 4) (.lf 20 8 5 2)) (.nd (.lf 20 6 10 3) (.lf 17 14 13 8)))
  (.nd (.nd (.lf 20 8 5 3) (.lf 19 11 10 5)) (.nd (.lf 16 16 10 5) (.lf 20 4 10 8))))
  (.nd
  (.nd (.nd (.lf 20 7 7 7) (.lf 17 15 8 7)) (.nd (.lf 20 8 5 4) (.lf 18 14 1 0)))
  (.nd (.nd (.lf 18 14 2 0) (.lf 18 14 2 2)) (.nd (.lf 17 12 16 12) (.lf 18 14 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 12 1 0) (.lf 19 12 2 0)) (.nd (.lf 19 12 2 1) (.lf 19 12 2 2)))
  (.nd (.nd (.lf 18 14 3 3) (.lf 19 12 3 0)) (.nd (.lf 19 12 3 2) (.lf 18 14 4 2))))
  (.nd
  (.nd (.nd (.lf 17 15 9 6) (.lf 19 12 3 3)) (.nd (.lf 18 14 4 3) (.lf 19 12 4 0)))
  (.nd (.nd (.lf 19 12 4 2) (.lf 20 3 12 3)) (.nd (.lf 20 0 11 8) (.lf 19 12 4 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 14 4 4) (.lf 18 14 5 2)) (.nd (.lf 20 4 11 7) (.lf 20 8 6 5)))
  (.nd (.nd (.lf 18 14 5 3) (.lf 19 12 4 4)) (.nd (.lf 19 12 5 2) (.lf 19 11 11 0))))
  (.nd
  (.nd (.nd (.lf 20 8 7 3) (.lf 19 12 5 3)) (.nd (.lf 18 14 5 4) (.lf 20 4 10 9)))
  (.nd (.nd (.lf 17 15 10 4) (.lf 17 15 9 7)) (.nd (.lf 20 8 7 4) (.lf 18 14 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 12 5 4) (.lf 19 9 13 10)) (.nd (.lf 19 11 11 4) (.lf 18 14 6 3)))
  (.nd (.nd (.lf 18 14 5 5) (.lf 19 12 6 2)) (.nd (.lf 17 15 10 5) (.lf 18 7 16 15))))
  (.nd
  (.nd (.nd (.lf 20 0 10 10) (.lf 19 12 6 3)) (.nd (.lf 19 12 5 5) (.lf 19 9 14 8)))
  (.nd (.nd (.lf 20 2 10 10) (.lf 19 11 9 9)) (.nd (.lf 16 16 9 9) (.lf 19 12 6 4)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 8 8 0) (.lf 20 8 8 2)) (.nd (.lf 20 0 11 9) (.lf 18 14 6 5)))
  (.nd (.nd (.lf 18 14 7 0) (.lf 18 14 7 2)) (.nd (.lf 19 11 10 8) (.lf 20 7 10 4))))
  (.nd
  (.nd (.nd (.lf 18 14 7 3) (.lf 19 12 6 5)) (.nd (.lf 20 6 9 9) (.lf 19 12 7 2)))
  (.nd (.nd (.lf 16 16 11 6) (.lf 15 0 20 20)) (.nd (.lf 19 12 7 3) (.lf 20 3 11 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 13 11 9) (.lf 20 3 12 7)) (.nd (.lf 20 7 10 5) (.lf 18 14 6 6)))
  (.nd (.nd (.lf 19 12 7 4) (.lf 20 8 8 5)) (.nd (.lf 18 12 15 5) (.lf 20 9 1 0))))
  (.nd
  (.nd (.nd (.lf 20 9 2 0) (.lf 20 9 2 1)) (.nd (.lf 20 9 2 2) (.lf 20 1 13 2)))
  (.nd (.nd (.lf 20 9 3 0) (.lf 20 9 3 2)) (.nd (.lf 19 12 7 5) (.lf 19 9 14 9))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 9 3 3) (.lf 18 14 8 2)) (.nd (.lf 20 9 4 0) (.lf 20 9 4 2)))
  (.nd (.nd (.lf 18 14 8 3) (.lf 19 12 8 0)) (.nd (.lf 20 9 4 3) (.lf 19 12 8 2))))
  (.nd
  (.nd (.nd (.lf 18 14 7 6) (.lf 20 8 9 3)) (.nd (.lf 19 12 8 3) (.lf 18 14 8 4)))
  (.nd (.nd (.lf 20 9 4 4) (.lf 20 9 5 2)) (.nd (.lf 17 15 9 9) (.lf 20 8 9 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 9 5 3) (.lf 20 3 13 4)) (.nd (.lf 18 13 13 4) (.lf 20 2 11 10)))
  (.nd (.nd (.lf 20 7 11 0) (.lf 18 14 8 5)) (.nd (.lf 20 7 10 7) (.lf 20 9 5 4))))
  (.nd
  (.nd (.nd (.lf 20 7 11 3) (.lf 20 8 8 7)) (.nd (.lf 19 12 8 5) (.lf 20 9 6 0)))
  (.nd (.nd (.lf 20 9 6 2) (.lf 18 14 7 7)) (.nd (.lf 16 16 11 8) (.lf 20 7 11 4))))))))

private def cbChunk_33 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 9 6 3) (.lf 20 9 5 5)) (.nd (.lf 19 12 7 7) (.lf 20 4 13 4)))
  (.nd (.nd (.lf 18 14 8 6) (.lf 18 14 9 2)) (.nd (.lf 20 9 6 4) (.lf 19 0 18 4))))
  (.nd
  (.nd (.nd (.lf 20 8 9 6) (.lf 19 12 8 6)) (.nd (.lf 19 12 9 0) (.lf 19 12 9 2)))
  (.nd (.nd (.lf 19 10 13 9) (.lf 19 9 14 10)) (.nd (.lf 19 12 9 3) (.lf 18 14 9 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 9 6 5) (.lf 20 8 10 0)) (.nd (.lf 20 9 7 2) (.lf 20 8 10 2)))
  (.nd (.nd (.lf 19 12 9 4) (.lf 20 9 7 3)) (.nd (.lf 20 8 10 3) (.lf 19 11 10 10))))
  (.nd
  (.nd (.nd (.lf 16 16 10 10) (.lf 18 14 8 7)) (.nd (.lf 17 13 17 7) (.lf 20 9 7 4)))
  (.nd (.nd (.lf 20 8 10 4) (.lf 20 8 9 7)) (.nd (.lf 19 12 9 5) (.lf 20 9 6 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 13 13 7) (.lf 19 11 11 9)) (.nd (.lf 16 16 11 9) (.lf 19 11 12 7)))
  (.nd (.nd (.lf 20 6 10 10) (.lf 20 9 7 5)) (.nd (.lf 20 8 10 5) (.lf 20 1 11 11))))
  (.nd
  (.nd (.nd (.lf 18 14 9 6) (.lf 16 12 18 15)) (.nd (.lf 20 2 11 11) (.lf 19 9 13 12)))
  (.nd (.nd (.lf 20 9 8 0) (.lf 20 9 8 1)) (.nd (.lf 20 9 8 2) (.lf 17 15 12 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 6 12 7) (.lf 20 9 8 3)) (.nd (.lf 20 1 12 10) (.lf 18 14 10 2)))
  (.nd (.nd (.lf 20 9 7 6) (.lf 18 14 8 8)) (.nd (.lf 18 14 10 3) (.lf 20 9 8 4))))
  (.nd
  (.nd (.nd (.lf 19 12 10 2) (.lf 20 8 9 8)) (.nd (.lf 16 16 13 2) (.lf 19 12 8 8)))
  (.nd (.nd (.lf 18 14 10 4) (.lf 18 14 9 7)) (.nd (.lf 16 15 13 13) (.lf 17 15 12 6)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 16 16 12 8) (.lf 20 9 8 5)) (.nd (.lf 19 11 13 4) (.lf 19 12 9 7)))
  (.nd (.nd (.lf 18 13 14 2) (.lf 20 6 13 0)) (.nd (.lf 18 14 10 5) (.lf 18 13 14 3))))
  (.nd
  (.nd (.nd (.lf 17 15 10 10) (.lf 20 9 7 7)) (.nd (.lf 20 8 10 7) (.lf 20 7 12 5)))
  (.nd (.nd (.lf 19 12 10 5) (.lf 20 8 11 3)) (.nd (.lf 19 11 11 10) (.lf 16 16 11 10)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 9 8 6) (.lf 20 9 9 0)) (.nd (.lf 20 9 9 2) (.lf 20 8 11 4)))
  (.nd (.nd (.lf 17 15 12 7) (.lf 20 9 9 3)) (.nd (.lf 20 2 13 9) (.lf 18 13 14 5))))
  (.nd
  (.nd (.nd (.lf 20 4 14 3) (.lf 18 14 9 8)) (.nd (.lf 20 7 12 6) (.lf 20 9 9 4)))
  (.nd (.nd (.lf 19 11 13 6) (.lf 20 8 11 5)) (.nd (.lf 20 8 9 9) (.lf 20 10 1 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 10 2 0) (.lf 20 10 2 2)) (.nd (.lf 16 15 16 8) (.lf 17 16 1 0)))
  (.nd (.nd (.lf 17 16 2 0) (.lf 17 16 2 1)) (.nd (.lf 17 16 2 2) (.lf 20 8 10 8))))
  (.nd
  (.nd (.nd (.lf 17 16 3 0) (.lf 17 16 3 2)) (.nd (.lf 18 14 10 7) (.lf 20 10 4 2)))
  (.nd (.nd (.lf 17 16 3 3) (.lf 18 14 11 3)) (.nd (.lf 17 16 4 0) (.lf 17 16 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 12 10 7) (.lf 19 11 13 7)) (.nd (.lf 17 16 4 3) (.lf 20 10 5 0)))
  (.nd (.nd (.lf 20 10 4 4) (.lf 20 10 5 2)) (.nd (.lf 20 3 12 11) (.lf 18 13 12 11))))
  (.nd
  (.nd (.nd (.lf 17 16 4 4) (.lf 17 16 5 2)) (.nd (.lf 16 13 17 15) (.lf 19 13 1 0)))
  (.nd (.nd (.lf 19 13 2 0) (.lf 19 13 2 2)) (.nd (.lf 20 10 5 4) (.lf 19 13 3 0))))))))

private def cbChunk_34 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 13 3 2) (.lf 19 8 16 10)) (.nd (.lf 20 9 8 8) (.lf 17 16 5 4)))
  (.nd (.nd (.lf 19 13 3 3) (.lf 19 13 4 0)) (.nd (.lf 16 16 11 11) (.lf 19 13 4 2))))
  (.nd
  (.nd (.nd (.lf 20 10 5 5) (.lf 20 7 13 3)) (.nd (.lf 19 13 4 3) (.lf 20 8 10 9)))
  (.nd (.nd (.lf 17 16 6 3) (.lf 17 16 5 5)) (.nd (.lf 16 16 13 8) (.lf 19 13 5 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 13 4 4) (.lf 19 13 5 2)) (.nd (.lf 17 16 6 4) (.lf 20 9 10 5)))
  (.nd (.nd (.lf 19 13 5 3) (.lf 20 8 12 4)) (.nd (.lf 20 5 14 6) (.lf 20 10 6 5))))
  (.nd
  (.nd (.nd (.lf 20 10 7 0) (.lf 20 10 7 2)) (.nd (.lf 19 13 5 4) (.lf 20 7 11 10)))
  (.nd (.nd (.lf 17 16 6 5) (.lf 20 6 12 10)) (.nd (.lf 17 16 7 2) (.lf 19 13 6 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 13 6 2) (.lf 17 16 7 3)) (.nd (.lf 20 10 7 4) (.lf 19 13 6 3)))
  (.nd (.nd (.lf 19 13 5 5) (.lf 19 1 16 14)) (.nd (.lf 20 9 9 8) (.lf 20 10 6 6))))
  (.nd
  (.nd (.nd (.lf 20 7 13 6) (.lf 19 13 6 4)) (.nd (.lf 16 15 17 5) (.lf 17 16 6 6)))
  (.nd (.nd (.lf 18 14 12 2) (.lf 20 10 7 5)) (.nd (.lf 20 1 14 9) (.lf 18 14 12 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 12 10 9) (.lf 17 16 7 5)) (.nd (.lf 16 16 13 9) (.lf 19 13 6 5)))
  (.nd (.nd (.lf 19 13 7 0) (.lf 19 13 7 2)) (.nd (.lf 20 9 11 2) (.lf 20 9 10 7))))
  (.nd
  (.nd (.nd (.lf 19 13 7 3) (.lf 17 16 8 1)) (.nd (.lf 17 16 8 2) (.lf 19 12 12 4)))
  (.nd (.nd (.lf 20 10 7 6) (.lf 17 16 8 3)) (.nd (.lf 19 13 7 4) (.lf 20 10 8 4)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 16 7 6) (.lf 17 15 12 10)) (.nd (.lf 20 8 11 9) (.lf 19 13 6 6)))
  (.nd (.nd (.lf 20 8 12 7) (.lf 19 12 12 5)) (.nd (.lf 18 15 1 0) (.lf 18 15 2 0))))
  (.nd
  (.nd (.nd (.lf 18 15 2 1) (.lf 18 15 2 2)) (.nd (.lf 20 9 9 9) (.lf 18 15 3 0)))
  (.nd (.nd (.lf 18 15 3 2) (.lf 17 16 8 5)) (.nd (.lf 16 15 17 7) (.lf 18 15 3 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 13 8 0) (.lf 18 15 4 0)) (.nd (.lf 18 15 4 2) (.lf 20 9 10 8)))
  (.nd (.nd (.lf 19 13 8 3) (.lf 18 15 4 3)) (.nd (.lf 20 0 15 7) (.lf 20 4 13 11))))
  (.nd
  (.nd (.nd (.lf 19 13 7 6) (.lf 20 10 9 2)) (.nd (.lf 20 8 13 2) (.lf 18 15 4 4)))
  (.nd (.nd (.lf 18 15 5 2) (.lf 17 16 9 0)) (.nd (.lf 17 16 9 2) (.lf 18 15 5 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 8 12 8) (.lf 21 0 1 0)) (.nd (.lf 21 1 1 0) (.lf 21 1 2 0)))
  (.nd (.nd (.lf 21 0 2 2) (.lf 21 2 1 0)) (.nd (.lf 21 2 2 0) (.lf 21 2 2 1))))
  (.nd
  (.nd (.nd (.lf 21 2 2 2) (.lf 19 12 12 7)) (.nd (.lf 21 2 3 0) (.lf 21 2 3 2)))
  (.nd (.nd (.lf 21 0 4 0) (.lf 21 0 4 2)) (.nd (.lf 21 2 3 3) (.lf 21 3 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 3 2 0) (.lf 21 3 2 2)) (.nd (.lf 17 16 8 7) (.lf 21 3 3 0)))
  (.nd (.nd (.lf 21 3 3 2) (.lf 18 15 6 4)) (.nd (.lf 21 0 4 4) (.lf 21 1 4 4))))
  (.nd
  (.nd (.nd (.lf 21 3 3 3) (.lf 21 3 4 0)) (.nd (.lf 21 2 4 4) (.lf 21 3 4 2)))
  (.nd (.nd (.lf 20 10 9 6) (.lf 18 14 13 3)) (.nd (.lf 21 3 4 3) (.lf 18 15 6 5))))))))

private def cbChunk_35 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 14 12 8) (.lf 21 4 1 0)) (.nd (.lf 21 4 2 0) (.lf 21 4 2 1)))
  (.nd (.nd (.lf 20 11 1 0) (.lf 20 11 2 0)) (.nd (.lf 20 11 2 1) (.lf 20 11 2 2))))
  (.nd
  (.nd (.nd (.lf 21 3 5 3) (.lf 20 11 3 0)) (.nd (.lf 20 11 3 2) (.lf 21 0 5 5)))
  (.nd (.nd (.lf 21 4 4 0) (.lf 20 11 3 3)) (.nd (.lf 21 3 5 4) (.lf 20 11 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 11 4 2) (.lf 20 10 9 7)) (.nd (.lf 20 8 13 7) (.lf 20 11 4 3)))
  (.nd (.nd (.lf 21 3 6 2) (.lf 19 12 11 10)) (.nd (.lf 21 4 4 4) (.lf 21 4 5 2))))
  (.nd
  (.nd (.nd (.lf 21 3 5 5) (.lf 20 11 4 4)) (.nd (.lf 20 11 5 2) (.lf 21 1 7 0)))
  (.nd (.nd (.lf 21 0 7 2) (.lf 20 11 5 3)) (.nd (.lf 21 2 6 5) (.lf 21 0 7 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 5 1 0) (.lf 21 5 2 0)) (.nd (.lf 21 5 2 2) (.lf 21 2 7 3)))
  (.nd (.nd (.lf 21 5 3 0) (.lf 21 5 3 2)) (.nd (.lf 21 4 6 2) (.lf 21 3 6 5))))
  (.nd
  (.nd (.nd (.lf 20 11 6 0) (.lf 21 5 3 3)) (.nd (.lf 21 5 4 0) (.lf 21 4 5 5)))
  (.nd (.nd (.lf 21 5 4 2) (.lf 20 11 6 3)) (.nd (.lf 20 11 5 5) (.lf 21 5 4 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 4 6 4) (.lf 20 8 12 10)) (.nd (.lf 21 3 7 4) (.lf 20 11 6 4)))
  (.nd (.nd (.lf 21 5 5 0) (.lf 21 5 4 4)) (.nd (.lf 21 5 5 2) (.lf 21 3 6 6))))
  (.nd
  (.nd (.nd (.lf 18 15 7 7) (.lf 21 5 5 3)) (.nd (.lf 21 4 6 5) (.lf 21 2 8 1)))
  (.nd (.nd (.lf 21 4 7 2) (.lf 20 11 6 5)) (.nd (.lf 21 0 7 6) (.lf 21 5 5 4)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 15 9 0) (.lf 21 0 8 4)) (.nd (.lf 20 11 7 3) (.lf 17 16 10 7)))
  (.nd (.nd (.lf 21 5 6 0) (.lf 21 5 6 2)) (.nd (.lf 18 14 11 11) (.lf 20 10 11 4))))
  (.nd
  (.nd (.nd (.lf 21 5 6 3) (.lf 21 5 5 5)) (.nd (.lf 18 15 9 4) (.lf 21 0 8 5)))
  (.nd (.nd (.lf 20 11 6 6) (.lf 21 6 1 0)) (.nd (.lf 21 6 2 0) (.lf 21 6 2 1)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 6 2 2) (.lf 20 10 11 5)) (.nd (.lf 21 6 3 0) (.lf 21 6 3 2)))
  (.nd (.nd (.lf 21 1 7 7) (.lf 18 15 8 7)) (.nd (.lf 21 6 3 3) (.lf 21 2 7 7))))
  (.nd
  (.nd (.nd (.lf 21 6 4 0) (.lf 21 6 4 2)) (.nd (.lf 21 5 7 2) (.lf 20 11 8 2)))
  (.nd (.nd (.lf 21 6 4 3) (.lf 21 5 7 3)) (.nd (.lf 21 4 7 6) (.lf 21 2 9 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 2 9 2) (.lf 20 11 7 6)) (.nd (.lf 21 6 4 4) (.lf 21 6 5 2)))
  (.nd (.nd (.lf 20 11 8 4) (.lf 21 0 9 4)) (.nd (.lf 21 6 5 3) (.lf 20 4 13 13))))
  (.nd
  (.nd (.nd (.lf 21 5 6 6) (.lf 21 3 9 2)) (.nd (.lf 19 9 18 2) (.lf 21 4 8 5)))
  (.nd (.nd (.lf 19 10 17 5) (.lf 21 6 5 4)) (.nd (.lf 21 5 7 5) (.lf 21 0 9 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 0 8 7) (.lf 21 6 6 0)) (.nd (.lf 21 6 6 2) (.lf 21 4 7 7)))
  (.nd (.nd (.lf 21 2 8 7) (.lf 21 5 8 0)) (.nd (.lf 21 6 6 3) (.lf 21 6 5 5))))
  (.nd
  (.nd (.nd (.lf 19 12 13 9) (.lf 21 5 8 3)) (.nd (.lf 21 4 8 6) (.lf 21 4 9 0)))
  (.nd (.nd (.lf 21 6 6 4) (.lf 21 5 7 6)) (.nd (.lf 20 11 9 0) (.lf 20 11 9 2))))))))

private def cbChunk_36 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 5 8 4) (.lf 20 6 16 0)) (.nd (.lf 20 11 9 3) (.lf 21 2 9 6)))
  (.nd (.nd (.lf 17 16 12 2) (.lf 21 4 9 4)) (.nd (.lf 21 6 6 5) (.lf 19 4 20 2))))
  (.nd
  (.nd (.nd (.lf 21 6 7 2) (.lf 21 0 10 2)) (.nd (.lf 21 5 8 5) (.lf 21 6 7 3)))
  (.nd (.nd (.lf 19 14 1 0) (.lf 21 7 1 0)) (.nd (.lf 21 7 2 0) (.lf 19 14 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 4 8 7) (.lf 19 14 3 0)) (.nd (.lf 19 14 3 2) (.lf 20 11 8 7)))
  (.nd (.nd (.lf 21 0 9 7) (.lf 19 14 3 3)) (.nd (.lf 21 7 3 3) (.lf 19 14 4 0))))
  (.nd
  (.nd (.nd (.lf 19 14 4 2) (.lf 21 7 4 2)) (.nd (.lf 21 5 9 2) (.lf 19 14 4 3)))
  (.nd (.nd (.lf 21 7 4 3) (.lf 21 0 10 5)) (.nd (.lf 21 5 9 3) (.lf 21 4 9 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 3 10 4) (.lf 19 14 4 4)) (.nd (.lf 21 7 4 4) (.lf 21 7 5 2)))
  (.nd (.nd (.lf 21 6 8 2) (.lf 19 14 5 3)) (.nd (.lf 21 7 5 3) (.lf 21 6 8 3))))
  (.nd
  (.nd (.nd (.lf 21 4 10 0) (.lf 21 4 10 2)) (.nd (.lf 21 6 7 6) (.lf 20 11 10 0)))
  (.nd (.nd (.lf 19 14 5 4) (.lf 21 6 8 4)) (.nd (.lf 21 5 8 7) (.lf 20 11 8 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 14 6 0) (.lf 21 7 6 0)) (.nd (.lf 21 7 6 2) (.lf 20 6 13 13)))
  (.nd (.nd (.lf 21 4 9 7) (.lf 19 14 6 3)) (.nd (.lf 19 14 5 5) (.lf 21 6 8 5))))
  (.nd
  (.nd (.nd (.lf 20 10 12 7) (.lf 18 15 9 9)) (.nd (.lf 17 16 11 9) (.lf 19 14 6 4)))
  (.nd (.nd (.lf 17 16 12 7) (.lf 21 5 9 6)) (.nd (.lf 18 14 15 2) (.lf 21 6 7 7)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 11 10 5) (.lf 21 0 10 7)) (.nd (.lf 18 15 10 8) (.lf 21 2 11 0)))
  (.nd (.nd (.lf 21 2 11 2) (.lf 19 14 6 5)) (.nd (.lf 21 7 7 0) (.lf 19 14 7 2))))
  (.nd
  (.nd (.nd (.lf 21 6 9 2) (.lf 17 15 16 6)) (.nd (.lf 19 14 7 3) (.lf 20 12 1 0)))
  (.nd (.nd (.lf 20 12 2 0) (.lf 20 12 2 2)) (.nd (.lf 21 3 10 7) (.lf 20 12 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 12 3 2) (.lf 21 6 9 4)) (.nd (.lf 21 5 9 7) (.lf 20 11 9 8)))
  (.nd (.nd (.lf 20 12 3 3) (.lf 20 12 4 0)) (.nd (.lf 17 16 13 3) (.lf 20 12 4 2))))
  (.nd
  (.nd (.nd (.lf 21 2 9 9) (.lf 18 7 18 17)) (.nd (.lf 20 12 4 3) (.lf 21 7 7 5)))
  (.nd (.nd (.lf 21 6 8 7) (.lf 21 0 10 8)) (.nd (.lf 21 1 10 8) (.lf 20 12 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 12 4 4) (.lf 21 8 1 0)) (.nd (.lf 21 8 2 0) (.lf 21 8 2 1)))
  (.nd (.nd (.lf 21 8 2 2) (.lf 20 7 16 6)) (.nd (.lf 21 8 3 0) (.lf 21 8 3 2))))
  (.nd
  (.nd (.nd (.lf 17 16 11 10) (.lf 19 14 7 6)) (.nd (.lf 21 8 3 3) (.lf 21 6 9 6)))
  (.nd (.nd (.lf 21 8 4 0) (.lf 21 8 4 2)) (.nd (.lf 21 5 9 8) (.lf 20 12 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 8 4 3) (.lf 18 15 12 4)) (.nd (.lf 20 7 13 13) (.lf 20 12 6 3)))
  (.nd (.nd (.lf 20 12 5 5) (.lf 21 6 10 2)) (.nd (.lf 21 8 4 4) (.lf 21 8 5 2))))
  (.nd
  (.nd (.nd (.lf 21 6 8 8) (.lf 20 12 6 4)) (.nd (.lf 21 8 5 3) (.lf 18 15 12 5)))
  (.nd (.nd (.lf 17 17 1 0) (.lf 17 17 2 0)) (.nd (.lf 17 17 2 2) (.lf 21 7 7 7))))))))

private def cbChunk_37 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 17 3 0) (.lf 17 17 3 2)) (.nd (.lf 21 1 10 9) (.lf 20 12 6 5)))
  (.nd (.nd (.lf 20 12 7 0) (.lf 17 17 3 3)) (.nd (.lf 17 17 4 0) (.lf 19 14 9 2))))
  (.nd
  (.nd (.nd (.lf 17 17 4 2) (.lf 21 6 10 5)) (.nd (.lf 21 8 6 3) (.lf 17 17 4 3)))
  (.nd (.nd (.lf 21 0 12 4) (.lf 19 13 13 6)) (.nd (.lf 20 12 7 4) (.lf 21 3 10 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 17 17 5 0) (.lf 17 17 4 4)) (.nd (.lf 17 17 5 2) (.lf 20 12 6 6)))
  (.nd (.nd (.lf 21 0 11 8) (.lf 17 17 5 3)) (.nd (.lf 21 0 12 5) (.lf 20 9 12 12))))
  (.nd
  (.nd (.nd (.lf 21 6 10 6) (.lf 20 12 7 5)) (.nd (.lf 21 8 6 5) (.lf 17 17 5 4)))
  (.nd (.nd (.lf 21 8 7 2) (.lf 18 15 11 9)) (.nd (.lf 19 12 13 12) (.lf 21 8 7 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 17 6 0) (.lf 17 17 6 2)) (.nd (.lf 21 3 11 8) (.lf 21 3 12 5)))
  (.nd (.nd (.lf 17 17 6 3) (.lf 17 17 5 5)) (.nd (.lf 21 4 12 3) (.lf 17 16 13 8))))
  (.nd
  (.nd (.nd (.lf 20 12 7 6) (.lf 21 8 6 6)) (.nd (.lf 17 17 6 4) (.lf 20 12 8 4)))
  (.nd (.nd (.lf 21 6 11 2) (.lf 21 6 10 7)) (.nd (.lf 21 0 10 10) (.lf 18 16 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 16 2 0) (.lf 18 16 2 2)) (.nd (.lf 21 2 10 10) (.lf 18 16 3 0)))
  (.nd (.nd (.lf 18 16 3 2) (.lf 17 17 7 0)) (.nd (.lf 17 17 7 2) (.lf 21 8 8 1))))
  (.nd
  (.nd (.nd (.lf 18 16 3 3) (.lf 18 16 4 0)) (.nd (.lf 21 0 12 7) (.lf 18 16 4 2)))
  (.nd (.nd (.lf 21 3 10 10) (.lf 20 12 7 7)) (.nd (.lf 18 16 4 3) (.lf 17 17 7 4)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 6 9 9) (.lf 21 8 8 4)) (.nd (.lf 17 15 17 5) (.lf 18 16 5 0)))
  (.nd (.nd (.lf 18 16 4 4) (.lf 18 16 5 2)) (.nd (.lf 21 3 11 9) (.lf 20 8 13 13))))
  (.nd
  (.nd (.nd (.lf 18 16 5 3) (.lf 20 12 9 3)) (.nd (.lf 17 17 7 5) (.lf 21 8 8 5)))
  (.nd (.nd (.lf 20 10 14 6) (.lf 17 15 15 12)) (.nd (.lf 21 9 1 0) (.lf 21 9 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 9 2 2) (.lf 17 17 8 0)) (.nd (.lf 21 9 3 0) (.lf 21 9 3 2)))
  (.nd (.nd (.lf 18 16 6 2) (.lf 17 17 8 3)) (.nd (.lf 21 0 12 8) (.lf 21 9 3 3))))
  (.nd
  (.nd (.nd (.lf 21 9 4 0) (.lf 17 17 7 6)) (.nd (.lf 21 9 4 2) (.lf 21 8 9 0)))
  (.nd (.nd (.lf 17 17 8 4) (.lf 21 9 4 3)) (.nd (.lf 21 3 13 2) (.lf 21 8 9 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 15 12 9) (.lf 17 16 12 11)) (.nd (.lf 21 9 5 0) (.lf 21 9 4 4)))
  (.nd (.nd (.lf 21 9 5 2) (.lf 21 8 9 4)) (.nd (.lf 17 17 8 5) (.lf 21 9 5 3))))
  (.nd
  (.nd (.nd (.lf 18 16 7 0) (.lf 18 16 7 2)) (.nd (.lf 19 14 11 0) (.lf 21 7 11 1)))
  (.nd (.nd (.lf 18 16 7 3) (.lf 21 9 5 4)) (.nd (.lf 17 17 7 7) (.lf 21 8 9 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 8 8 7) (.lf 20 12 10 0)) (.nd (.lf 21 9 6 0) (.lf 21 9 6 2)))
  (.nd (.nd (.lf 20 11 13 2) (.lf 17 17 8 6)) (.nd (.lf 21 9 6 3) (.lf 21 9 5 5))))
  (.nd
  (.nd (.nd (.lf 21 6 12 4) (.lf 21 5 12 7)) (.nd (.lf 17 17 9 3) (.lf 21 0 12 9)))
  (.nd (.nd (.lf 21 9 6 4) (.lf 18 16 7 5)) (.nd (.lf 20 9 14 11) (.lf 21 8 9 6))))))))

private def cbChunk_38 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 17 9 4) (.lf 21 3 13 6)) (.nd (.lf 18 15 11 11) (.lf 20 9 15 9)))
  (.nd (.nd (.lf 18 16 8 0) (.lf 18 16 8 2)) (.nd (.lf 21 9 6 5) (.lf 21 9 7 0))))
  (.nd
  (.nd (.nd (.lf 21 9 7 2) (.lf 21 8 10 2)) (.nd (.lf 17 17 8 7) (.lf 21 9 7 3)))
  (.nd (.nd (.lf 18 16 7 6) (.lf 18 15 12 10)) (.nd (.lf 19 14 11 6) (.lf 18 16 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 15 14 1) (.lf 21 9 7 4)) (.nd (.lf 21 8 10 4) (.lf 21 4 13 6)))
  (.nd (.nd (.lf 21 8 9 7) (.lf 20 12 10 6)) (.nd (.lf 21 9 6 6) (.lf 17 16 15 2))))
  (.nd
  (.nd (.nd (.lf 21 5 13 4) (.lf 18 16 8 5)) (.nd (.lf 21 6 10 10) (.lf 21 4 12 9)))
  (.nd (.nd (.lf 21 9 7 5) (.lf 21 8 10 5)) (.nd (.lf 20 11 12 9) (.lf 20 10 12 12))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 16 15 4) (.lf 18 16 7 7)) (.nd (.lf 17 17 10 0) (.lf 21 9 8 0)))
  (.nd (.nd (.lf 21 9 8 2) (.lf 21 0 13 8)) (.nd (.lf 17 17 8 8) (.lf 21 9 8 3))))
  (.nd
  (.nd (.nd (.lf 18 16 8 6) (.lf 18 16 9 2)) (.nd (.lf 20 12 10 7) (.lf 21 9 7 6)))
  (.nd (.nd (.lf 21 8 10 6) (.lf 18 16 9 3)) (.nd (.lf 21 9 8 4) (.lf 17 16 13 11)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 8 9 8) (.lf 19 14 12 3)) (.nd (.lf 21 5 13 6) (.lf 18 16 9 4)))
  (.nd (.nd (.lf 19 12 16 9) (.lf 20 13 1 0)) (.nd (.lf 20 13 2 0) (.lf 20 13 2 1))))
  (.nd
  (.nd (.nd (.lf 20 13 2 2) (.lf 21 5 12 9)) (.nd (.lf 20 13 3 0) (.lf 20 13 3 2)))
  (.nd (.nd (.lf 21 3 14 3) (.lf 18 16 8 7)) (.nd (.lf 20 13 3 3) (.lf 21 8 11 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 13 4 0) (.lf 20 13 4 2)) (.nd (.lf 21 6 12 8) (.lf 21 8 11 3)))
  (.nd (.nd (.lf 20 13 4 3) (.lf 21 4 13 8)) (.nd (.lf 17 17 10 6) (.lf 21 9 8 6))))
  (.nd
  (.nd (.nd (.lf 19 15 1 0) (.lf 19 15 2 0)) (.nd (.lf 19 15 2 2) (.lf 20 13 5 2)))
  (.nd (.nd (.lf 19 15 3 0) (.lf 19 15 3 2)) (.nd (.lf 20 13 5 3) (.lf 20 11 14 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 14 12 6) (.lf 19 15 3 3)) (.nd (.lf 19 15 4 0) (.lf 17 16 14 10)))
  (.nd (.nd (.lf 19 15 4 2) (.lf 21 10 1 0)) (.nd (.lf 21 10 2 0) (.lf 21 10 2 1))))
  (.nd
  (.nd (.nd (.lf 21 10 2 2) (.lf 20 13 6 0)) (.nd (.lf 21 10 3 0) (.lf 21 10 3 2)))
  (.nd (.nd (.lf 19 15 5 0) (.lf 19 15 4 4)) (.nd (.lf 21 10 3 3) (.lf 20 13 5 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 10 4 0) (.lf 21 10 4 2)) (.nd (.lf 20 12 11 7) (.lf 21 8 11 6)))
  (.nd (.nd (.lf 21 10 4 3) (.lf 19 14 12 7)) (.nd (.lf 21 7 12 7) (.lf 19 15 5 4))))
  (.nd
  (.nd (.nd (.lf 21 2 14 7) (.lf 21 4 13 9)) (.nd (.lf 21 10 4 4) (.lf 21 10 5 2)))
  (.nd (.nd (.lf 19 15 6 0) (.lf 19 15 6 2)) (.nd (.lf 21 10 5 3) (.lf 17 17 9 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 15 6 3) (.lf 19 15 5 5)) (.nd (.lf 19 9 16 16) (.lf 20 13 7 3)))
  (.nd (.nd (.lf 21 9 10 0) (.lf 21 10 5 4)) (.nd (.lf 19 15 6 4) (.lf 18 14 17 7))))
  (.nd
  (.nd (.nd (.lf 21 9 8 8) (.lf 21 10 6 0)) (.nd (.lf 21 10 6 2) (.lf 21 7 13 0)))
  (.nd (.nd (.lf 19 14 13 2) (.lf 20 13 6 6)) (.nd (.lf 21 10 6 3) (.lf 21 10 5 5))))))))

private def cbChunk_39 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 15 6 5) (.lf 19 15 7 0)) (.nd (.lf 19 15 7 2) (.lf 20 13 7 5)))
  (.nd (.nd (.lf 21 10 6 4) (.lf 19 15 7 3)) (.nd (.lf 21 8 12 3) (.lf 21 5 13 9))))
  (.nd
  (.nd (.nd (.lf 18 10 21 11) (.lf 21 9 10 5)) (.nd (.lf 20 13 8 0) (.lf 19 15 7 4)))
  (.nd (.nd (.lf 20 13 8 2) (.lf 18 16 11 1)) (.nd (.lf 21 10 6 5) (.lf 20 13 8 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 15 6 6) (.lf 18 16 11 3)) (.nd (.lf 20 13 7 6) (.lf 21 10 7 3)))
  (.nd (.nd (.lf 21 8 11 8) (.lf 20 13 8 4)) (.nd (.lf 19 15 7 5) (.lf 18 16 11 4))))
  (.nd
  (.nd (.nd (.lf 21 9 10 6) (.lf 21 10 7 4)) (.nd (.lf 18 13 17 13) (.lf 21 6 14 3)))
  (.nd (.nd (.lf 21 9 9 8) (.lf 21 10 6 6)) (.nd (.lf 19 15 8 2) (.lf 20 13 8 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 17 17 12 3) (.lf 19 15 8 3)) (.nd (.lf 18 16 9 9) (.lf 21 10 7 5)))
  (.nd (.nd (.lf 20 12 12 7) (.lf 19 15 7 6)) (.nd (.lf 17 17 12 4) (.lf 20 13 7 7))))
  (.nd
  (.nd (.nd (.lf 19 15 8 4) (.lf 21 1 15 5)) (.nd (.lf 21 10 8 0) (.lf 21 10 8 1)))
  (.nd (.nd (.lf 21 10 8 2) (.lf 21 9 10 7)) (.nd (.lf 20 13 8 6) (.lf 21 10 8 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 13 9 2) (.lf 21 2 13 11)) (.nd (.lf 21 10 7 6) (.lf 20 13 9 3)))
  (.nd (.nd (.lf 21 7 13 7) (.lf 21 10 8 4)) (.nd (.lf 21 9 11 4) (.lf 20 11 15 0))))
  (.nd
  (.nd (.nd (.lf 21 8 11 9) (.lf 20 13 9 4)) (.nd (.lf 19 15 7 7) (.lf 21 3 13 11)))
  (.nd (.nd (.lf 21 2 15 6) (.lf 20 12 13 3)) (.nd (.lf 21 5 14 8) (.lf 21 10 8 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 9 11 5) (.lf 19 15 8 6)) (.nd (.lf 19 15 9 2) (.lf 20 13 9 5)))
  (.nd (.nd (.lf 20 13 8 7) (.lf 21 3 15 6)) (.nd (.lf 19 15 9 3) (.lf 21 10 7 7))))
  (.nd
  (.nd (.nd (.lf 19 14 11 11) (.lf 17 17 10 10)) (.nd (.lf 21 9 10 8) (.lf 21 6 12 11)))
  (.nd (.nd (.lf 19 15 9 4) (.lf 21 4 13 11)) (.nd (.lf 21 10 8 6) (.lf 21 10 9 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 10 9 2) (.lf 21 8 13 2)) (.nd (.lf 21 1 14 10) (.lf 21 10 9 3)))
  (.nd (.nd (.lf 21 8 13 3) (.lf 17 17 12 7)) (.nd (.lf 19 15 8 7) (.lf 19 13 13 13))))
  (.nd
  (.nd (.nd (.lf 21 4 15 6) (.lf 21 10 9 4)) (.nd (.lf 21 8 13 4) (.lf 20 11 15 6)))
  (.nd (.nd (.lf 20 13 10 0) (.lf 20 13 10 2)) (.nd (.lf 19 13 16 7) (.lf 21 3 14 10))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 13 8 8) (.lf 21 7 14 4)) (.nd (.lf 18 16 11 8) (.lf 21 10 9 5)))
  (.nd (.nd (.lf 21 10 8 7) (.lf 19 15 9 6)) (.nd (.lf 20 13 10 4) (.lf 21 5 15 5))))
  (.nd
  (.nd (.nd (.lf 20 13 9 7) (.lf 21 0 15 8)) (.nd (.lf 17 17 13 0) (.lf 17 17 13 2)))
  (.nd (.nd (.lf 21 5 13 11) (.lf 18 15 14 11)) (.nd (.lf 19 15 10 0) (.lf 21 9 12 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 15 10 2) (.lf 20 13 10 5)) (.nd (.lf 19 15 8 8) (.lf 21 10 9 6)))
  (.nd (.nd (.lf 17 17 13 4) (.lf 18 15 16 3)) (.nd (.lf 21 5 15 6) (.lf 20 4 18 12))))
  (.nd
  (.nd (.nd (.lf 21 9 12 4) (.lf 19 15 10 4)) (.nd (.lf 19 15 9 7) (.lf 21 11 1 0)))
  (.nd (.nd (.lf 21 11 2 0) (.lf 21 11 2 2)) (.nd (.lf 16 15 21 5) (.lf 21 11 3 0))))))))

private def cbChunk_40 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 11 3 2) (.lf 21 9 11 8)) (.nd (.lf 21 9 12 5) (.lf 19 15 10 5)))
  (.nd (.nd (.lf 21 11 3 3) (.lf 21 11 4 0)) (.nd (.lf 21 10 10 4) (.lf 21 11 4 2))))
  (.nd
  (.nd (.nd (.lf 21 10 9 7) (.lf 21 1 14 11)) (.nd (.lf 21 11 4 3) (.lf 21 5 15 7)))
  (.nd (.nd (.lf 21 2 14 11) (.lf 21 6 12 12)) (.nd (.lf 17 17 13 6) (.lf 21 11 5 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 11 4 4) (.lf 21 11 5 2)) (.nd (.lf 19 15 10 6) (.lf 20 13 11 0)))
  (.nd (.nd (.lf 21 11 5 3) (.lf 20 13 10 7)) (.nd (.lf 19 15 9 8) (.lf 22 0 1 0))))
  (.nd
  (.nd (.nd (.lf 22 0 2 0) (.lf 22 1 2 1)) (.nd (.lf 22 1 2 2) (.lf 22 2 1 0)))
  (.nd (.nd (.lf 22 2 2 0) (.lf 22 2 2 2)) (.nd (.lf 20 13 11 4) (.lf 22 2 3 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 2 3 2) (.lf 22 0 4 0)) (.nd (.lf 22 1 4 0) (.lf 22 0 4 2)))
  (.nd (.nd (.lf 22 3 1 0) (.lf 22 3 2 0)) (.nd (.lf 22 3 2 1) (.lf 22 3 2 2))))
  (.nd
  (.nd (.nd (.lf 20 13 9 9) (.lf 22 3 3 0)) (.nd (.lf 22 3 3 2) (.lf 22 0 5 0)))
  (.nd (.nd (.lf 22 0 4 4) (.lf 22 3 3 3)) (.nd (.lf 21 5 13 12) (.lf 22 3 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 3 4 2) (.lf 22 2 5 2)) (.nd (.lf 18 16 13 5) (.lf 22 3 4 3)))
  (.nd (.nd (.lf 22 2 5 3) (.lf 21 11 7 2)) (.nd (.lf 22 0 5 4) (.lf 22 4 1 0))))
  (.nd
  (.nd (.nd (.lf 22 4 2 0) (.lf 22 4 2 2)) (.nd (.lf 22 3 5 2) (.lf 22 4 3 0)))
  (.nd (.nd (.lf 22 4 3 2) (.lf 22 3 5 3)) (.nd (.lf 21 11 7 4) (.lf 22 2 6 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 4 3 3) (.lf 22 4 4 0)) (.nd (.lf 17 17 12 10) (.lf 22 4 4 2)))
  (.nd (.nd (.lf 22 3 5 4) (.lf 22 0 6 4)) (.nd (.lf 22 4 4 3) (.lf 20 14 1 0))))
  (.nd
  (.nd (.nd (.lf 20 14 2 0) (.lf 18 17 2 1)) (.nd (.lf 18 17 2 2) (.lf 20 14 3 0)))
  (.nd (.nd (.lf 18 17 3 0) (.lf 18 17 3 2)) (.nd (.lf 22 3 5 5) (.lf 22 0 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 14 3 3) (.lf 20 14 4 0)) (.nd (.lf 18 17 4 0) (.lf 20 14 4 2)))
  (.nd (.nd (.lf 22 2 7 0) (.lf 22 5 1 0)) (.nd (.lf 22 5 2 0) (.lf 22 5 2 1))))
  (.nd
  (.nd (.nd (.lf 22 5 2 2) (.lf 21 7 13 11)) (.nd (.lf 22 5 3 0) (.lf 22 5 3 2)))
  (.nd (.nd (.lf 20 14 4 4) (.lf 20 14 5 2)) (.nd (.lf 22 5 3 3) (.lf 22 4 6 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 5 4 0) (.lf 22 5 4 2)) (.nd (.lf 22 3 7 3) (.lf 22 2 6 6)))
  (.nd (.nd (.lf 22 5 4 3) (.lf 22 4 6 4)) (.nd (.lf 20 14 5 4) (.lf 18 17 5 4))))
  (.nd
  (.nd (.nd (.lf 22 3 7 4) (.lf 22 2 7 5)) (.nd (.lf 22 5 4 4) (.lf 22 5 5 2)))
  (.nd (.nd (.lf 20 14 6 2) (.lf 21 11 7 7)) (.nd (.lf 22 5 5 3) (.lf 20 14 6 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 14 5 5) (.lf 18 17 5 5)) (.nd (.lf 22 3 7 5) (.lf 20 7 16 15)))
  (.nd (.nd (.lf 22 4 7 3) (.lf 22 5 5 4)) (.nd (.lf 18 17 6 4) (.lf 22 0 8 4))))
  (.nd
  (.nd (.nd (.lf 22 2 7 6) (.lf 22 5 6 0)) (.nd (.lf 22 5 6 2) (.lf 22 3 8 2)))
  (.nd (.nd (.lf 19 15 12 5) (.lf 21 7 14 10)) (.nd (.lf 22 5 6 3) (.lf 22 5 5 5))))))))

private def cbChunk_41 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 17 6 5) (.lf 20 14 7 2)) (.nd (.lf 18 17 7 2) (.lf 22 6 1 0)))
  (.nd (.nd (.lf 22 6 2 0) (.lf 22 6 2 2)) (.nd (.lf 21 1 16 9) (.lf 22 6 3 0))))
  (.nd
  (.nd (.nd (.lf 22 6 3 2) (.lf 22 0 7 7)) (.nd (.lf 20 14 7 4) (.lf 18 17 7 4)))
  (.nd (.nd (.lf 22 6 3 3) (.lf 22 6 4 0)) (.nd (.lf 22 5 6 5) (.lf 22 6 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 5 7 2) (.lf 22 1 9 0)) (.nd (.lf 22 6 4 3) (.lf 22 5 7 3)))
  (.nd (.nd (.lf 22 4 7 6) (.lf 20 14 7 5)) (.nd (.lf 22 3 7 7) (.lf 22 6 5 0))))
  (.nd
  (.nd (.nd (.lf 22 6 4 4) (.lf 22 6 5 2)) (.nd (.lf 19 14 13 12) (.lf 22 0 9 4)))
  (.nd (.nd (.lf 22 6 5 3) (.lf 22 5 6 6)) (.nd (.lf 18 17 8 2) (.lf 22 3 9 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 14 8 3) (.lf 18 17 8 3)) (.nd (.lf 22 6 5 4) (.lf 22 5 7 5)))
  (.nd (.nd (.lf 20 14 7 6) (.lf 22 0 8 7)) (.nd (.lf 22 1 8 7) (.lf 22 6 6 0))))
  (.nd
  (.nd (.nd (.lf 22 6 6 2) (.lf 22 4 7 7)) (.nd (.lf 22 5 8 0) (.lf 22 6 6 3)))
  (.nd (.nd (.lf 22 6 5 5) (.lf 21 11 9 7)) (.nd (.lf 21 10 12 7) (.lf 22 5 8 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 16 1 0) (.lf 19 16 2 0)) (.nd (.lf 19 16 2 1) (.lf 19 16 2 2)))
  (.nd (.nd (.lf 22 0 9 6) (.lf 19 16 3 0)) (.nd (.lf 19 16 3 2) (.lf 19 15 13 2))))
  (.nd
  (.nd (.nd (.lf 22 2 9 6) (.lf 19 16 3 3)) (.nd (.lf 20 13 11 10) (.lf 19 16 4 0)))
  (.nd (.nd (.lf 19 16 4 2) (.lf 22 6 7 2)) (.nd (.lf 22 1 10 0) (.lf 19 16 4 3)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 6 7 3) (.lf 21 12 1 0)) (.nd (.lf 22 7 1 0) (.lf 22 7 2 0)))
  (.nd (.nd (.lf 22 7 2 1) (.lf 22 7 2 2)) (.nd (.lf 21 12 3 0) (.lf 22 7 3 0))))
  (.nd
  (.nd (.nd (.lf 22 7 3 2) (.lf 19 16 5 3)) (.nd (.lf 21 12 3 3) (.lf 22 7 3 3)))
  (.nd (.nd (.lf 21 12 4 0) (.lf 22 7 4 0)) (.nd (.lf 22 7 4 2) (.lf 22 3 8 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 12 4 3) (.lf 22 7 4 3)) (.nd (.lf 22 0 10 5) (.lf 22 5 9 3)))
  (.nd (.nd (.lf 19 16 6 0) (.lf 19 16 6 2)) (.nd (.lf 21 12 4 4) (.lf 22 7 4 4))))
  (.nd
  (.nd (.nd (.lf 22 7 5 2) (.lf 19 16 6 3)) (.nd (.lf 21 12 5 3) (.lf 22 7 5 3)))
  (.nd (.nd (.lf 22 6 8 3) (.lf 22 4 10 0)) (.nd (.lf 18 13 19 13) (.lf 19 16 6 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 6 7 6) (.lf 21 12 5 4)) (.nd (.lf 22 7 5 4) (.lf 22 6 8 4)))
  (.nd (.nd (.lf 22 5 8 7) (.lf 21 12 6 0)) (.nd (.lf 22 7 6 0) (.lf 22 7 6 2))))
  (.nd
  (.nd (.nd (.lf 22 4 10 4) (.lf 19 16 6 5)) (.nd (.lf 21 12 6 3) (.lf 21 12 5 5)))
  (.nd (.nd (.lf 22 7 5 5) (.lf 22 6 8 5)) (.nd (.lf 19 16 7 3) (.lf 20 14 10 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 12 6 4) (.lf 22 7 6 4)) (.nd (.lf 18 17 8 8) (.lf 22 5 9 6)))
  (.nd (.nd (.lf 19 16 7 4) (.lf 22 6 7 7)) (.nd (.lf 22 0 10 7) (.lf 22 1 10 7))))
  (.nd
  (.nd (.nd (.lf 19 16 6 6) (.lf 20 14 9 7)) (.nd (.lf 21 12 6 5) (.lf 22 7 6 5)))
  (.nd (.nd (.lf 21 12 7 2) (.lf 22 7 7 2)) (.nd (.lf 19 16 7 5) (.lf 21 12 7 3))))))))

private def cbChunk_42 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 7 7 3) (.lf 22 6 9 3)) (.nd (.lf 20 14 10 5) (.lf 18 17 10 5)))
  (.nd (.nd (.lf 22 3 10 7) (.lf 21 12 7 4)) (.nd (.lf 22 7 7 4) (.lf 19 16 8 2))))
  (.nd
  (.nd (.nd (.lf 22 5 9 7) (.lf 21 12 6 6)) (.nd (.lf 22 7 6 6) (.lf 19 15 13 8)))
  (.nd (.nd (.lf 21 8 16 0) (.lf 19 16 7 6)) (.nd (.lf 22 2 9 9) (.lf 21 12 7 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 7 7 5) (.lf 22 6 8 7)) (.nd (.lf 18 17 10 6) (.lf 22 0 10 8)))
  (.nd (.nd (.lf 22 4 11 0) (.lf 20 14 9 8)) (.nd (.lf 21 12 8 0) (.lf 22 8 1 0))))
  (.nd
  (.nd (.nd (.lf 22 8 2 0) (.lf 22 8 2 2)) (.nd (.lf 19 16 8 5) (.lf 22 8 3 0)))
  (.nd (.nd (.lf 22 8 3 2) (.lf 20 13 13 9)) (.nd (.lf 21 12 7 6) (.lf 22 7 7 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 8 3 3) (.lf 22 8 4 0)) (.nd (.lf 19 16 7 7) (.lf 22 8 4 2)))
  (.nd (.nd (.lf 22 5 9 8) (.lf 18 17 11 0)) (.nd (.lf 22 8 4 3) (.lf 18 17 10 7))))
  (.nd
  (.nd (.nd (.lf 17 17 15 9) (.lf 19 16 8 6)) (.nd (.lf 19 16 9 0) (.lf 22 8 5 0)))
  (.nd (.nd (.lf 22 8 4 4) (.lf 22 8 5 2)) (.nd (.lf 19 16 9 3) (.lf 20 14 11 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 8 5 3) (.lf 17 17 16 4)) (.nd (.lf 22 2 11 7) (.lf 21 12 7 7)))
  (.nd (.nd (.lf 22 7 7 7) (.lf 22 6 9 7)) (.nd (.lf 22 8 5 4) (.lf 22 0 10 9))))
  (.nd
  (.nd (.nd (.lf 22 4 11 6) (.lf 20 14 11 5)) (.nd (.lf 21 12 8 6) (.lf 22 8 6 0)))
  (.nd (.nd (.lf 22 8 6 2) (.lf 22 7 9 2)) (.nd (.lf 19 16 9 5) (.lf 22 8 6 3)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 8 5 5) (.lf 22 0 12 4)) (.nd (.lf 22 1 12 4) (.lf 20 14 10 8)))
  (.nd (.nd (.lf 22 3 10 9) (.lf 22 8 6 4)) (.nd (.lf 22 7 9 4) (.lf 19 12 20 2))))
  (.nd
  (.nd (.nd (.lf 22 5 9 9) (.lf 18 17 11 6)) (.nd (.lf 22 0 11 8) (.lf 22 0 12 5)))
  (.nd (.nd (.lf 22 1 12 5) (.lf 22 6 10 6)) (.nd (.lf 19 16 9 6) (.lf 22 8 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 8 7 0) (.lf 22 8 7 2)) (.nd (.lf 21 11 11 9) (.lf 21 10 12 11)))
  (.nd (.nd (.lf 22 8 7 3) (.lf 21 9 15 8)) (.nd (.lf 18 16 14 11) (.lf 19 16 10 0))))
  (.nd
  (.nd (.nd (.lf 19 16 10 2) (.lf 22 3 12 5)) (.nd (.lf 22 8 7 4) (.lf 19 16 8 8)))
  (.nd (.nd (.lf 19 15 13 10) (.lf 21 0 15 14)) (.nd (.lf 20 14 11 7) (.lf 22 8 6 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 7 9 6) (.lf 19 16 10 4)) (.nd (.lf 22 6 10 7) (.lf 19 16 9 7)))
  (.nd (.nd (.lf 22 0 10 10) (.lf 22 8 7 5)) (.nd (.lf 19 15 14 8) (.lf 20 14 10 9))))
  (.nd
  (.nd (.nd (.lf 21 12 10 0) (.lf 22 7 10 0)) (.nd (.lf 22 7 10 2) (.lf 22 6 11 4)))
  (.nd (.nd (.lf 22 8 8 0) (.lf 22 8 8 2)) (.nd (.lf 22 0 11 9) (.lf 20 12 16 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 8 8 3) (.lf 22 3 10 10)) (.nd (.lf 21 12 10 4) (.lf 22 7 10 4)))
  (.nd (.nd (.lf 22 8 7 6) (.lf 22 7 9 7)) (.nd (.lf 22 6 9 9) (.lf 22 8 8 4))))
  (.nd
  (.nd (.nd (.lf 20 13 14 9) (.lf 21 7 17 7)) (.nd (.lf 20 14 11 8) (.lf 19 16 10 6)))
  (.nd (.nd (.lf 18 17 12 5) (.lf 21 12 10 5)) (.nd (.lf 22 7 10 5) (.lf 19 16 9 8))))))))

private def cbChunk_43 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 5 12 4) (.lf 22 8 8 5)) (.nd (.lf 20 15 1 0) (.lf 22 9 1 0)))
  (.nd (.nd (.lf 22 9 2 0) (.lf 22 9 2 1)) (.nd (.lf 22 9 2 2) (.lf 20 15 3 0))))
  (.nd
  (.nd (.nd (.lf 22 9 3 0) (.lf 22 9 3 2)) (.nd (.lf 22 5 12 5) (.lf 20 15 3 3)))
  (.nd (.nd (.lf 22 9 3 3) (.lf 20 15 4 0)) (.nd (.lf 22 9 4 0) (.lf 22 9 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 8 8 6) (.lf 20 15 4 3)) (.nd (.lf 22 9 4 3) (.lf 22 2 13 4)))
  (.nd (.nd (.lf 20 14 10 10) (.lf 22 8 9 3)) (.nd (.lf 19 13 19 6) (.lf 20 15 4 4))))
  (.nd
  (.nd (.nd (.lf 22 9 4 4) (.lf 22 9 5 2)) (.nd (.lf 22 6 11 7) (.lf 20 15 5 3)))
  (.nd (.nd (.lf 22 9 5 3) (.lf 22 3 13 4)) (.nd (.lf 20 14 11 9) (.lf 21 12 11 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 7 11 0) (.lf 21 12 10 7)) (.nd (.lf 20 15 5 4) (.lf 22 9 5 4)))
  (.nd (.nd (.lf 22 7 11 3) (.lf 22 8 8 7)) (.nd (.lf 20 15 6 0) (.lf 22 9 6 0))))
  (.nd
  (.nd (.nd (.lf 22 9 6 2) (.lf 22 3 11 10)) (.nd (.lf 21 12 11 4) (.lf 20 15 6 3)))
  (.nd (.nd (.lf 21 13 1 0) (.lf 21 13 2 0)) (.nd (.lf 21 13 2 2) (.lf 22 4 13 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 13 3 0) (.lf 21 13 3 2)) (.nd (.lf 22 9 6 4) (.lf 17 17 14 13)))
  (.nd (.nd (.lf 22 8 9 6) (.lf 21 13 3 3)) (.nd (.lf 21 13 4 0) (.lf 22 6 12 5))))
  (.nd
  (.nd (.nd (.lf 21 13 4 2) (.lf 20 14 13 3)) (.nd (.lf 18 17 13 3) (.lf 21 13 4 3)))
  (.nd (.nd (.lf 22 9 6 5) (.lf 20 15 7 2)) (.nd (.lf 22 9 7 2) (.lf 22 8 10 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 13 5 0) (.lf 21 13 4 4)) (.nd (.lf 21 13 5 2) (.lf 21 12 11 6)))
  (.nd (.nd (.lf 22 7 11 6) (.lf 21 13 5 3)) (.nd (.lf 20 15 7 4) (.lf 22 9 7 4))))
  (.nd
  (.nd (.nd (.lf 22 8 10 4) (.lf 22 8 9 7)) (.nd (.lf 20 15 6 6) (.lf 21 13 5 4)))
  (.nd (.nd (.lf 18 17 11 10) (.lf 17 17 16 10)) (.nd (.lf 22 5 13 4) (.lf 21 11 14 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 13 6 0) (.lf 21 13 6 2)) (.nd (.lf 22 8 10 5) (.lf 22 1 11 11)))
  (.nd (.nd (.lf 21 13 6 3) (.lf 21 13 5 5)) (.nd (.lf 22 2 11 11) (.lf 20 15 8 0))))
  (.nd
  (.nd (.nd (.lf 22 9 8 0) (.lf 22 9 8 1)) (.nd (.lf 21 13 6 4) (.lf 19 16 12 4)))
  (.nd (.nd (.lf 20 15 8 3) (.lf 22 9 8 3)) (.nd (.lf 22 1 12 10) (.lf 20 15 7 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 9 7 6) (.lf 22 8 10 6)) (.nd (.lf 20 15 8 4) (.lf 22 9 8 4)))
  (.nd (.nd (.lf 21 13 6 5) (.lf 21 13 7 0)) (.nd (.lf 21 13 7 2) (.lf 22 7 12 3))))
  (.nd
  (.nd (.nd (.lf 22 3 13 8) (.lf 21 13 7 3)) (.nd (.lf 20 13 16 4) (.lf 22 3 12 10)))
  (.nd (.nd (.lf 20 15 8 5) (.lf 22 9 8 5)) (.nd (.lf 20 14 13 7) (.lf 21 13 7 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 15 18 11) (.lf 22 6 13 0)) (.nd (.lf 22 4 11 11) (.lf 19 11 19 15)))
  (.nd (.nd (.lf 21 13 6 6) (.lf 22 9 7 7)) (.nd (.lf 22 8 10 7) (.lf 22 7 12 5))))
  (.nd
  (.nd (.nd (.lf 22 6 12 8) (.lf 22 8 11 3)) (.nd (.lf 21 13 7 5) (.lf 20 15 8 6)))
  (.nd (.nd (.lf 22 9 8 6) (.lf 22 9 9 0)) (.nd (.lf 22 9 9 2) (.lf 22 8 11 4))))))))

private def cbChunk_44 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 15 9 3) (.lf 21 13 8 0)) (.nd (.lf 21 13 8 2) (.lf 18 17 11 11)))
  (.nd (.nd (.lf 22 4 14 3) (.lf 21 13 8 3)) (.nd (.lf 20 15 9 4) (.lf 22 9 9 4))))
  (.nd
  (.nd (.nd (.lf 22 2 14 6) (.lf 21 13 7 6)) (.nd (.lf 22 8 9 9) (.lf 22 10 1 0)))
  (.nd (.nd (.lf 22 10 2 0) (.lf 22 10 2 2)) (.nd (.lf 21 12 10 10) (.lf 22 10 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 10 3 2) (.lf 20 15 8 7)) (.nd (.lf 22 9 8 7) (.lf 18 18 1 0)))
  (.nd (.nd (.lf 18 18 2 0) (.lf 18 18 2 2)) (.nd (.lf 21 13 8 5) (.lf 18 18 3 0))))
  (.nd
  (.nd (.nd (.lf 18 18 3 2) (.lf 22 7 11 9)) (.nd (.lf 22 10 4 3) (.lf 22 7 12 7)))
  (.nd (.nd (.lf 18 18 3 3) (.lf 18 18 4 0)) (.nd (.lf 21 13 7 7) (.lf 18 18 4 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 10 4 4) (.lf 22 10 5 2)) (.nd (.lf 18 18 4 3) (.lf 19 16 13 3)))
  (.nd (.nd (.lf 22 10 5 3) (.lf 21 13 8 6)) (.nd (.lf 21 13 9 2) (.lf 18 18 5 0))))
  (.nd
  (.nd (.nd (.lf 18 18 4 4) (.lf 18 18 5 2)) (.nd (.lf 22 10 5 4) (.lf 22 9 10 2)))
  (.nd (.nd (.lf 18 18 5 3) (.lf 20 15 8 8)) (.nd (.lf 22 9 8 8) (.lf 22 10 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 10 6 2) (.lf 21 12 13 2)) (.nd (.lf 18 18 5 4) (.lf 22 10 6 3)))
  (.nd (.nd (.lf 22 10 5 5) (.lf 20 15 9 7)) (.nd (.lf 22 9 9 7) (.lf 18 18 6 0))))
  (.nd
  (.nd (.nd (.lf 18 18 6 2) (.lf 22 10 6 4)) (.nd (.lf 21 13 8 7) (.lf 18 18 6 3)))
  (.nd (.nd (.lf 18 18 5 5) (.lf 22 5 13 9)) (.nd (.lf 20 15 10 5) (.lf 22 9 10 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 6 18 10) (.lf 18 18 6 4)) (.nd (.lf 19 16 13 6) (.lf 22 10 6 5)))
  (.nd (.nd (.lf 22 10 7 0) (.lf 22 10 7 2)) (.nd (.lf 21 12 11 10) (.lf 22 7 11 10))))
  (.nd
  (.nd (.nd (.lf 22 10 7 3) (.lf 19 17 1 0)) (.nd (.lf 19 17 2 0) (.lf 19 17 2 2)))
  (.nd (.nd (.lf 18 18 7 0) (.lf 19 17 3 0)) (.nd (.lf 19 17 3 2) (.lf 18 16 15 13)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 18 7 3) (.lf 20 15 9 8)) (.nd (.lf 19 17 3 3) (.lf 19 17 4 0)))
  (.nd (.nd (.lf 21 13 10 2) (.lf 19 17 4 2)) (.nd (.lf 18 18 7 4) (.lf 21 13 10 3))))
  (.nd
  (.nd (.nd (.lf 19 17 4 3) (.lf 22 10 7 5)) (.nd (.lf 22 1 14 9) (.lf 18 18 6 6)))
  (.nd (.nd (.lf 22 7 12 9) (.lf 19 17 5 0)) (.nd (.lf 19 17 4 4) (.lf 19 17 5 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 10 8 0) (.lf 18 18 7 5)) (.nd (.lf 19 17 5 3) (.lf 22 9 10 7)))
  (.nd (.nd (.lf 22 10 8 3) (.lf 22 9 11 3)) (.nd (.lf 18 17 14 8) (.lf 21 13 10 5))))
  (.nd
  (.nd (.nd (.lf 19 17 5 4) (.lf 18 18 8 2)) (.nd (.lf 22 6 13 9) (.lf 22 10 8 4)))
  (.nd (.nd (.lf 18 18 8 3) (.lf 19 17 6 0)) (.nd (.lf 19 17 6 2) (.lf 18 13 21 13)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 18 18 7 6) (.lf 19 17 6 3)) (.nd (.lf 19 17 5 5) (.lf 18 18 8 4)))
  (.nd (.nd (.lf 19 16 13 8) (.lf 22 10 8 5)) (.nd (.lf 22 9 9 9) (.lf 19 17 6 4))))
  (.nd
  (.nd (.nd (.lf 17 16 18 14) (.lf 19 16 14 0)) (.nd (.lf 21 13 9 8) (.lf 19 16 14 2)))
  (.nd (.nd (.lf 19 15 17 2) (.lf 22 10 7 7)) (.nd (.lf 20 15 10 8) (.lf 22 9 10 8))))))))

private def cbChunk_45 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 6 12 11) (.lf 19 17 6 5)) (.nd (.lf 19 17 7 0) (.lf 19 17 7 2)))
  (.nd (.nd (.lf 22 10 8 6) (.lf 18 18 7 7)) (.nd (.lf 19 17 7 3) (.lf 20 14 12 12))))
  (.nd
  (.nd (.nd (.lf 21 12 12 10) (.lf 22 10 9 3)) (.nd (.lf 21 13 11 1) (.lf 21 13 10 7)))
  (.nd (.nd (.lf 19 17 7 4) (.lf 18 18 9 2)) (.nd (.lf 21 13 11 3) (.lf 22 10 9 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 7 14 3) (.lf 19 17 6 6)) (.nd (.lf 22 5 15 4) (.lf 20 14 13 11)))
  (.nd (.nd (.lf 21 13 11 4) (.lf 22 5 12 12)) (.nd (.lf 22 7 14 4) (.lf 19 17 7 5))))
  (.nd
  (.nd (.nd (.lf 19 16 13 9) (.lf 22 10 8 7)) (.nd (.lf 22 9 11 7) (.lf 22 8 11 10)))
  (.nd (.nd (.lf 22 5 15 5) (.lf 19 16 14 6)) (.nd (.lf 19 17 8 0) (.lf 19 17 8 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 7 14 5) (.lf 18 18 8 7)) (.nd (.lf 19 17 8 3) (.lf 22 9 10 9)))
  (.nd (.nd (.lf 22 9 12 2) (.lf 22 0 13 12)) (.nd (.lf 19 17 7 6) (.lf 20 15 12 3))))
  (.nd
  (.nd (.nd (.lf 22 10 9 6) (.lf 19 17 8 4)) (.nd (.lf 22 7 13 9) (.lf 18 15 17 15)))
  (.nd (.nd (.lf 22 5 15 6) (.lf 21 13 11 6)) (.nd (.lf 22 9 12 4) (.lf 22 7 14 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 11 1 0) (.lf 22 11 2 0)) (.nd (.lf 22 11 2 1) (.lf 22 11 2 2)))
  (.nd (.nd (.lf 19 15 17 7) (.lf 22 11 3 0)) (.nd (.lf 22 11 3 2) (.lf 20 15 12 5))))
  (.nd
  (.nd (.nd (.lf 22 9 12 5) (.lf 22 11 3 3)) (.nd (.lf 22 6 15 3) (.lf 22 11 4 0)))
  (.nd (.nd (.lf 22 11 4 2) (.lf 21 14 1 0)) (.nd (.lf 21 14 2 0) (.lf 21 14 2 1)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 14 2 2) (.lf 22 5 15 7)) (.nd (.lf 21 14 3 0) (.lf 21 14 3 2)))
  (.nd (.nd (.lf 18 18 10 4) (.lf 22 11 4 4)) (.nd (.lf 21 14 3 3) (.lf 19 17 9 3))))
  (.nd
  (.nd (.nd (.lf 21 14 4 0) (.lf 21 14 4 2)) (.nd (.lf 22 6 15 5) (.lf 22 3 14 11)))
  (.nd (.nd (.lf 21 14 4 3) (.lf 19 17 9 4)) (.nd (.lf 18 18 10 5) (.lf 20 15 10 10)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 11 5 4) (.lf 18 15 20 8)) (.nd (.lf 21 14 4 4) (.lf 21 14 5 2)))
  (.nd (.nd (.lf 22 11 6 0) (.lf 22 11 6 2)) (.nd (.lf 21 14 5 3) (.lf 19 17 8 7))))
  (.nd
  (.nd (.nd (.lf 19 13 17 16) (.lf 22 11 6 3)) (.nd (.lf 22 11 5 5) (.lf 20 15 12 7)))
  (.nd (.nd (.lf 22 9 12 7) (.lf 21 14 5 4)) (.nd (.lf 22 4 14 11) (.lf 22 11 6 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 13 12 5) (.lf 21 14 6 0)) (.nd (.lf 21 14 6 2) (.lf 22 5 13 12)))
  (.nd (.nd (.lf 22 8 14 3) (.lf 22 0 16 6)) (.nd (.lf 21 14 6 3) (.lf 21 14 5 5))))
  (.nd
  (.nd (.nd (.lf 22 10 11 0) (.lf 22 11 6 5)) (.nd (.lf 22 10 10 7) (.lf 20 16 1 0)))
  (.nd (.nd (.lf 20 16 2 0) (.lf 20 16 2 2)) (.nd (.lf 22 11 7 3) (.lf 20 16 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 16 3 2) (.lf 19 17 10 2)) (.nd (.lf 18 18 10 7) (.lf 19 17 8 8)))
  (.nd (.nd (.lf 20 16 3 3) (.lf 20 16 4 0)) (.nd (.lf 21 14 6 5) (.lf 20 16 4 2))))
  (.nd
  (.nd (.nd (.lf 22 11 6 6) (.lf 21 13 10 10)) (.nd (.lf 20 16 4 3) (.lf 21 14 7 3)))
  (.nd (.nd (.lf 22 9 13 4) (.lf 22 10 11 5)) (.nd (.lf 22 11 7 5) (.lf 20 16 5 0))))))))

private def cbChunk_46 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 16 4 4) (.lf 20 16 5 2)) (.nd (.lf 22 7 12 12) (.lf 21 13 11 9)))
  (.nd (.nd (.lf 20 16 5 3) (.lf 21 14 6 6)) (.nd (.lf 22 11 8 1) (.lf 22 11 8 2))))
  (.nd
  (.nd (.nd (.lf 22 9 11 10) (.lf 22 7 15 5)) (.nd (.lf 20 16 5 4) (.lf 21 14 7 5)))
  (.nd (.nd (.lf 22 10 11 6) (.lf 22 11 7 6)) (.nd (.lf 23 0 1 0) (.lf 23 1 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 1 2 0) (.lf 23 0 2 2)) (.nd (.lf 23 2 1 0) (.lf 23 2 2 0)))
  (.nd (.nd (.lf 23 2 2 1) (.lf 23 2 2 2)) (.nd (.lf 18 17 16 6) (.lf 23 2 3 0))))
  (.nd
  (.nd (.nd (.lf 23 2 3 2) (.lf 23 0 4 0)) (.nd (.lf 23 0 4 2) (.lf 23 2 3 3)))
  (.nd (.nd (.lf 23 3 1 0) (.lf 23 3 2 0)) (.nd (.lf 23 3 2 2) (.lf 21 11 16 9))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 3 3 0) (.lf 23 3 3 2)) (.nd (.lf 22 11 7 7) (.lf 23 0 4 4)))
  (.nd (.nd (.lf 23 1 4 4) (.lf 23 3 3 3)) (.nd (.lf 23 3 4 0) (.lf 23 2 4 4))))
  (.nd
  (.nd (.nd (.lf 23 3 4 2) (.lf 22 11 8 6)) (.nd (.lf 22 11 9 0) (.lf 23 3 4 3)))
  (.nd (.nd (.lf 22 10 12 2) (.lf 21 12 15 7)) (.nd (.lf 23 4 1 0) (.lf 23 4 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 4 2 1) (.lf 23 4 2 2)) (.nd (.lf 23 3 5 2) (.lf 23 4 3 0)))
  (.nd (.nd (.lf 23 4 3 2) (.lf 23 3 5 3)) (.nd (.lf 23 2 6 0) (.lf 23 4 3 3))))
  (.nd
  (.nd (.nd (.lf 23 0 5 5) (.lf 23 4 4 0)) (.nd (.lf 23 4 4 2) (.lf 23 3 5 4)))
  (.nd (.nd (.lf 23 2 5 5) (.lf 23 4 4 3)) (.nd (.lf 22 11 9 5) (.lf 22 11 8 7)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 3 6 0) (.lf 23 3 6 2)) (.nd (.lf 22 6 16 5) (.lf 23 4 4 4)))
  (.nd (.nd (.lf 23 4 5 2) (.lf 23 3 5 5)) (.nd (.lf 18 18 11 8) (.lf 23 4 5 3))))
  (.nd
  (.nd (.nd (.lf 23 1 7 0) (.lf 23 0 7 2)) (.nd (.lf 23 3 6 4) (.lf 23 2 6 5)))
  (.nd (.nd (.lf 23 0 7 3) (.lf 23 5 1 0)) (.nd (.lf 23 5 2 0) (.lf 23 5 2 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 2 7 3) (.lf 23 5 3 0)) (.nd (.lf 23 5 3 2) (.lf 23 4 6 2)))
  (.nd (.nd (.lf 23 3 6 5) (.lf 23 3 7 0)) (.nd (.lf 23 5 3 3) (.lf 23 5 4 0))))
  (.nd
  (.nd (.nd (.lf 23 4 5 5) (.lf 23 5 4 2)) (.nd (.lf 23 2 6 6) (.lf 22 11 8 8)))
  (.nd (.nd (.lf 23 5 4 3) (.lf 23 4 6 4)) (.nd (.lf 22 8 15 5) (.lf 23 3 7 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 2 7 5) (.lf 23 5 5 0)) (.nd (.lf 23 5 4 4) (.lf 23 5 5 2)))
  (.nd (.nd (.lf 23 3 6 6) (.lf 23 0 8 2)) (.nd (.lf 23 5 5 3) (.lf 23 4 6 5))))
  (.nd
  (.nd (.nd (.lf 23 2 8 1) (.lf 23 4 7 2)) (.nd (.lf 23 3 7 5) (.lf 23 0 7 6)))
  (.nd (.nd (.lf 23 5 5 4) (.lf 19 17 12 3)) (.nd (.lf 23 0 8 4) (.lf 23 2 7 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 14 9 7) (.lf 23 5 6 0)) (.nd (.lf 23 5 6 2) (.lf 19 17 12 4)))
  (.nd (.nd (.lf 22 4 17 4) (.lf 23 5 6 3)) (.nd (.lf 23 5 5 5) (.lf 22 12 1 0))))
  (.nd
  (.nd (.nd (.lf 22 12 2 0) (.lf 22 12 2 2)) (.nd (.lf 23 6 1 0) (.lf 23 6 2 0)))
  (.nd (.nd (.lf 23 6 2 1) (.lf 23 6 2 2)) (.nd (.lf 20 14 14 13) (.lf 23 6 3 0))))))))

private def cbChunk_47 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 6 3 2) (.lf 22 12 4 0)) (.nd (.lf 18 18 13 2) (.lf 23 6 3 3)))
  (.nd (.nd (.lf 23 2 7 7) (.lf 23 6 4 0)) (.nd (.lf 23 6 4 2) (.lf 23 5 7 2))))
  (.nd
  (.nd (.nd (.lf 23 4 8 3) (.lf 23 6 4 3)) (.nd (.lf 23 5 7 3) (.lf 22 12 5 0)))
  (.nd (.nd (.lf 22 12 4 4) (.lf 22 12 5 2)) (.nd (.lf 23 3 7 7) (.lf 23 6 4 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 6 5 2) (.lf 20 16 10 0)) (.nd (.lf 23 0 9 4) (.lf 23 6 5 3)))
  (.nd (.nd (.lf 19 16 16 7) (.lf 23 5 6 6)) (.nd (.lf 22 12 5 4) (.lf 18 18 11 10))))
  (.nd
  (.nd (.nd (.lf 23 4 8 5) (.lf 22 11 11 4)) (.nd (.lf 23 6 5 4) (.lf 22 12 6 0)))
  (.nd (.nd (.lf 22 12 6 2) (.lf 23 0 8 7)) (.nd (.lf 23 6 6 0) (.lf 23 6 6 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 12 5 5) (.lf 23 2 8 7)) (.nd (.lf 23 5 8 0) (.lf 23 6 6 3)))
  (.nd (.nd (.lf 23 6 5 5) (.lf 22 12 6 4)) (.nd (.lf 23 5 8 3) (.lf 23 4 8 6))))
  (.nd
  (.nd (.nd (.lf 23 4 9 0) (.lf 23 6 6 4)) (.nd (.lf 23 5 7 6) (.lf 22 7 14 12)))
  (.nd (.nd (.lf 23 4 9 3) (.lf 23 5 8 4)) (.nd (.lf 21 13 14 7) (.lf 22 12 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 12 7 0) (.lf 22 12 7 2)) (.nd (.lf 23 4 9 4) (.lf 23 6 6 5)))
  (.nd (.nd (.lf 22 12 7 3) (.lf 23 6 7 2)) (.nd (.lf 23 0 10 2) (.lf 23 5 8 5))))
  (.nd
  (.nd (.nd (.lf 23 6 7 3) (.lf 23 0 8 8)) (.nd (.lf 23 7 1 0) (.lf 23 7 2 0)))
  (.nd (.nd (.lf 23 7 2 2) (.lf 23 4 8 7)) (.nd (.lf 23 7 3 0) (.lf 23 7 3 2)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 1 10 4) (.lf 23 0 9 7)) (.nd (.lf 23 6 6 6) (.lf 23 7 3 3)))
  (.nd (.nd (.lf 23 7 4 0) (.lf 22 12 7 5)) (.nd (.lf 23 7 4 2) (.lf 23 5 9 2))))
  (.nd
  (.nd (.nd (.lf 23 6 7 5) (.lf 23 7 4 3)) (.nd (.lf 23 0 10 5) (.lf 23 5 9 3)))
  (.nd (.nd (.lf 22 12 8 0) (.lf 22 12 8 2)) (.nd (.lf 23 7 5 0) (.lf 23 7 4 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 7 5 2) (.lf 23 6 8 2)) (.nd (.lf 22 7 15 11) (.lf 23 7 5 3)))
  (.nd (.nd (.lf 22 12 7 6) (.lf 23 4 10 0)) (.nd (.lf 23 4 10 2) (.lf 23 6 7 6))))
  (.nd
  (.nd (.nd (.lf 22 10 14 3) (.lf 23 7 5 4)) (.nd (.lf 23 6 8 4) (.lf 23 5 8 7)))
  (.nd (.nd (.lf 18 18 14 0) (.lf 23 0 9 8)) (.nd (.lf 23 7 6 0) (.lf 23 7 6 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 18 14 3) (.lf 22 12 8 5)) (.nd (.lf 23 7 6 3) (.lf 23 7 5 5)))
  (.nd (.nd (.lf 23 6 8 5) (.lf 22 11 12 5)) (.nd (.lf 23 3 10 6) (.lf 20 16 10 8))))
  (.nd
  (.nd (.nd (.lf 23 7 6 4) (.lf 22 12 7 7)) (.nd (.lf 23 5 9 6) (.lf 22 2 18 3)))
  (.nd (.nd (.lf 23 6 7 7) (.lf 23 1 11 1)) (.nd (.lf 23 0 10 7) (.lf 22 9 15 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 12 8 6) (.lf 22 12 9 2)) (.nd (.lf 23 7 6 5) (.lf 23 7 7 0)))
  (.nd (.nd (.lf 23 7 7 2) (.lf 23 6 9 2)) (.nd (.lf 22 5 15 13) (.lf 23 7 7 3))))
  (.nd
  (.nd (.nd (.lf 23 6 9 3) (.lf 21 15 1 0)) (.nd (.lf 21 15 2 0) (.lf 21 15 2 2)))
  (.nd (.nd (.lf 21 5 21 8) (.lf 21 15 3 0)) (.nd (.lf 21 15 3 2) (.lf 23 5 9 7))))))))

private def cbChunk_48 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 18 18 14 6) (.lf 23 0 9 9)) (.nd (.lf 21 15 3 3) (.lf 21 15 4 0)))
  (.nd (.nd (.lf 23 3 11 4) (.lf 21 15 4 2)) (.nd (.lf 17 17 20 8) (.lf 22 11 11 9))))
  (.nd
  (.nd (.nd (.lf 21 15 4 3) (.lf 23 6 8 7)) (.nd (.lf 23 0 10 8) (.lf 23 1 10 8)))
  (.nd (.nd (.lf 23 4 11 0) (.lf 21 15 5 0)) (.nd (.lf 23 8 1 0) (.lf 23 8 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 8 2 1) (.lf 23 8 2 2)) (.nd (.lf 21 15 5 3) (.lf 23 8 3 0)))
  (.nd (.nd (.lf 19 18 1 0) (.lf 19 18 2 0)) (.nd (.lf 19 18 2 1) (.lf 19 18 2 2))))
  (.nd
  (.nd (.nd (.lf 21 15 5 4) (.lf 19 18 3 0)) (.nd (.lf 19 18 3 2) (.lf 23 5 9 8)))
  (.nd (.nd (.lf 21 13 14 10) (.lf 19 18 3 3)) (.nd (.lf 21 15 6 2) (.lf 19 18 4 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 18 4 2) (.lf 21 15 6 3)) (.nd (.lf 21 15 5 5) (.lf 19 18 4 3)))
  (.nd (.nd (.lf 23 8 5 2) (.lf 23 6 8 8)) (.nd (.lf 23 1 11 7) (.lf 23 8 5 3))))
  (.nd
  (.nd (.nd (.lf 22 12 10 4) (.lf 19 18 4 4)) (.nd (.lf 19 18 5 2) (.lf 23 6 10 4)))
  (.nd (.nd (.lf 23 7 7 7) (.lf 19 18 5 3)) (.nd (.lf 23 8 5 4) (.lf 23 1 10 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 4 11 6) (.lf 21 15 6 5)) (.nd (.lf 23 8 6 0) (.lf 23 8 6 2)))
  (.nd (.nd (.lf 19 18 5 4) (.lf 23 5 11 4)) (.nd (.lf 21 15 7 3) (.lf 23 8 6 3))))
  (.nd
  (.nd (.nd (.lf 23 8 5 5) (.lf 19 18 6 2)) (.nd (.lf 21 13 13 12) (.lf 22 8 16 9)))
  (.nd (.nd (.lf 21 15 7 4) (.lf 19 18 6 3)) (.nd (.lf 19 18 5 5) (.lf 23 5 11 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 5 9 9) (.lf 21 15 6 6)) (.nd (.lf 23 1 11 8) (.lf 19 18 6 4)))
  (.nd (.nd (.lf 20 16 12 7) (.lf 22 12 9 8)) (.nd (.lf 23 3 12 4) (.lf 23 8 6 5))))
  (.nd
  (.nd (.nd (.lf 23 7 8 7) (.lf 23 8 7 2)) (.nd (.lf 22 11 12 9) (.lf 22 10 12 12)))
  (.nd (.nd (.lf 23 8 7 3) (.lf 19 18 6 5)) (.nd (.lf 21 15 8 0) (.lf 19 18 7 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 3 12 5) (.lf 19 16 15 13)) (.nd (.lf 19 18 7 3) (.lf 23 4 12 3)))
  (.nd (.nd (.lf 22 12 11 0) (.lf 22 12 11 1)) (.nd (.lf 23 8 6 6) (.lf 23 7 9 6))))
  (.nd
  (.nd (.nd (.lf 19 18 7 4) (.lf 21 15 8 4)) (.nd (.lf 23 6 10 7) (.lf 23 0 10 10)))
  (.nd (.nd (.lf 19 18 6 6) (.lf 20 16 13 3)) (.nd (.lf 20 15 13 13) (.lf 23 2 10 10))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 7 10 0) (.lf 22 13 1 0)) (.nd (.lf 22 13 2 0) (.lf 22 13 2 1)))
  (.nd (.nd (.lf 22 13 2 2) (.lf 23 8 8 2)) (.nd (.lf 22 13 3 0) (.lf 22 13 3 2))))
  (.nd
  (.nd (.nd (.lf 23 8 8 3) (.lf 19 18 8 0)) (.nd (.lf 22 13 3 3) (.lf 23 8 7 6)))
  (.nd (.nd (.lf 22 13 4 0) (.lf 22 13 4 2)) (.nd (.lf 19 18 8 3) (.lf 20 16 11 10)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 13 4 3) (.lf 19 18 7 6)) (.nd (.lf 21 15 8 6) (.lf 21 15 9 2)))
  (.nd (.nd (.lf 19 18 8 4) (.lf 23 7 10 5)) (.nd (.lf 22 13 4 4) (.lf 22 13 5 2))))
  (.nd
  (.nd (.nd (.lf 23 8 8 5) (.lf 21 14 11 11)) (.nd (.lf 22 13 5 3) (.lf 23 9 1 0)))
  (.nd (.nd (.lf 23 9 2 0) (.lf 23 9 2 2)) (.nd (.lf 19 18 8 5) (.lf 23 9 3 0))))))))

private def cbChunk_49 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 9 3 2) (.lf 22 13 5 4)) (.nd (.lf 23 2 13 2) (.lf 20 17 1 0)))
  (.nd (.nd (.lf 20 17 2 0) (.lf 20 17 2 1)) (.nd (.lf 20 17 2 2) (.lf 23 9 4 2))))
  (.nd
  (.nd (.nd (.lf 20 17 3 0) (.lf 20 17 3 2)) (.nd (.lf 23 9 4 3) (.lf 22 13 5 5)))
  (.nd (.nd (.lf 20 17 3 3) (.lf 19 18 8 6)) (.nd (.lf 20 17 4 0) (.lf 20 17 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 9 4 4) (.lf 23 9 5 2)) (.nd (.lf 20 17 4 3) (.lf 23 0 11 10)))
  (.nd (.nd (.lf 23 9 5 3) (.lf 23 2 13 5)) (.nd (.lf 21 15 9 6) (.lf 22 12 10 9))))
  (.nd
  (.nd (.nd (.lf 20 17 4 4) (.lf 20 17 5 2)) (.nd (.lf 23 9 5 4) (.lf 23 6 12 2)))
  (.nd (.nd (.lf 20 17 5 3) (.lf 23 8 8 7)) (.nd (.lf 23 4 13 2) (.lf 23 9 6 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 9 6 2) (.lf 21 15 10 2)) (.nd (.lf 19 18 9 5) (.lf 20 17 5 4)))
  (.nd (.nd (.lf 23 9 5 5) (.lf 22 13 7 4)) (.nd (.lf 20 16 11 11) (.lf 20 17 6 0))))
  (.nd
  (.nd (.nd (.lf 20 17 6 2) (.lf 23 9 6 4)) (.nd (.lf 21 15 10 4) (.lf 21 15 9 7)))
  (.nd (.nd (.lf 20 17 6 3) (.lf 20 17 5 5)) (.nd (.lf 22 11 12 11) (.lf 22 13 7 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 12 17 17) (.lf 20 16 12 10)) (.nd (.lf 20 17 6 4) (.lf 23 9 6 5)))
  (.nd (.nd (.lf 23 9 7 0) (.lf 23 9 7 2)) (.nd (.lf 22 13 8 0) (.lf 22 13 8 1))))
  (.nd
  (.nd (.nd (.lf 23 9 7 3) (.lf 23 8 8 8)) (.nd (.lf 18 18 14 11) (.lf 22 13 8 3)))
  (.nd (.nd (.lf 20 17 6 5) (.lf 21 12 15 14)) (.nd (.lf 20 17 7 2) (.lf 19 18 8 8)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 4 13 6) (.lf 20 17 7 3)) (.nd (.lf 23 5 12 8) (.lf 23 9 6 6)))
  (.nd (.nd (.lf 22 12 10 10) (.lf 19 18 10 4)) (.nd (.lf 21 12 18 7) (.lf 20 17 7 4))))
  (.nd
  (.nd (.nd (.lf 23 4 12 9) (.lf 23 9 7 5)) (.nd (.lf 23 8 10 5) (.lf 20 17 6 6)))
  (.nd (.nd (.lf 21 9 18 15) (.lf 21 2 20 15)) (.nd (.lf 22 12 11 9) (.lf 22 11 14 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 9 8 0) (.lf 20 17 7 5)) (.nd (.lf 23 0 13 8) (.lf 22 13 7 7)))
  (.nd (.nd (.lf 23 9 8 3) (.lf 23 0 12 10)) (.nd (.lf 21 15 11 0) (.lf 21 15 11 1))))
  (.nd
  (.nd (.nd (.lf 23 9 7 6) (.lf 20 17 8 1)) (.nd (.lf 20 17 8 2) (.lf 23 9 8 4)))
  (.nd (.nd (.lf 22 13 9 2) (.lf 20 17 8 3)) (.nd (.lf 23 7 12 3) (.lf 22 13 9 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 20 17 7 6) (.lf 21 15 11 4)) (.nd (.lf 23 3 12 10) (.lf 20 17 8 4)))
  (.nd (.nd (.lf 23 7 12 4) (.lf 23 9 8 5)) (.nd (.lf 23 5 12 9) (.lf 22 10 13 13))))
  (.nd
  (.nd (.nd (.lf 20 16 12 11) (.lf 22 12 13 3)) (.nd (.lf 23 4 11 11) (.lf 21 15 11 5)))
  (.nd (.nd (.lf 21 15 9 9) (.lf 23 9 7 7)) (.nd (.lf 23 8 10 7) (.lf 22 13 9 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 13 8 7) (.lf 21 14 15 2)) (.nd (.lf 19 18 11 0) (.lf 19 18 11 2)))
  (.nd (.nd (.lf 23 9 8 6) (.lf 20 17 7 7)) (.nd (.lf 19 18 11 3) (.lf 23 8 11 4))))
  (.nd
  (.nd (.nd (.lf 23 4 14 1) (.lf 23 9 9 3)) (.nd (.lf 21 15 11 6) (.lf 22 12 11 10)))
  (.nd (.nd (.lf 20 17 8 6) (.lf 20 17 9 0)) (.nd (.lf 20 17 9 2) (.lf 23 9 9 4))))))))

private def cbChunk_50 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 14 14 9) (.lf 20 17 9 3)) (.nd (.lf 23 10 1 0) (.lf 23 10 2 0)))
  (.nd (.nd (.lf 23 10 2 1) (.lf 23 10 2 2)) (.nd (.lf 21 7 22 4) (.lf 23 10 3 0))))
  (.nd
  (.nd (.nd (.lf 23 10 3 2) (.lf 23 9 8 7)) (.nd (.lf 23 8 10 8) (.lf 23 10 3 3)))
  (.nd (.nd (.lf 22 13 8 8) (.lf 23 10 4 0)) (.nd (.lf 23 10 4 2) (.lf 22 6 19 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 19 18 10 8) (.lf 23 10 4 3)) (.nd (.lf 20 17 8 7) (.lf 23 7 12 7)))
  (.nd (.nd (.lf 22 13 9 7) (.lf 23 2 14 7)) (.nd (.lf 19 18 11 6) (.lf 23 10 4 4))))
  (.nd
  (.nd (.nd (.lf 23 10 5 2) (.lf 21 15 10 9)) (.nd (.lf 21 15 12 2) (.lf 23 10 5 3)))
  (.nd (.nd (.lf 22 11 15 7) (.lf 22 13 10 5)) (.nd (.lf 22 12 13 7) (.lf 17 17 20 13))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 11 14 10) (.lf 20 17 9 6)) (.nd (.lf 23 10 5 4) (.lf 23 9 10 2)))
  (.nd (.nd (.lf 22 9 15 13) (.lf 23 9 8 8)) (.nd (.lf 23 10 6 0) (.lf 23 10 6 2))))
  (.nd
  (.nd (.nd (.lf 23 7 13 0) (.lf 23 7 13 2)) (.nd (.lf 20 17 10 0) (.lf 23 10 6 3)))
  (.nd (.nd (.lf 23 10 5 5) (.lf 23 9 9 7)) (.nd (.lf 20 17 8 8) (.lf 23 8 12 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 13 9 8) (.lf 23 10 6 4)) (.nd (.lf 22 12 11 11) (.lf 23 8 12 3)))
  (.nd (.nd (.lf 20 17 10 4) (.lf 19 18 12 2)) (.nd (.lf 20 17 9 7) (.lf 20 16 13 11))))
  (.nd
  (.nd (.nd (.lf 22 11 15 8) (.lf 19 18 12 3)) (.nd (.lf 22 12 13 8) (.lf 23 10 6 5)))
  (.nd (.nd (.lf 19 16 19 5) (.lf 23 10 7 2)) (.nd (.lf 23 7 11 10) (.lf 20 17 10 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 10 7 3) (.lf 22 13 10 7)) (.nd (.lf 22 10 14 13) (.lf 22 13 11 3)))
  (.nd (.nd (.lf 23 6 14 1) (.lf 23 9 10 6)) (.nd (.lf 23 10 7 4) (.lf 19 18 11 8))))
  (.nd
  (.nd (.nd (.lf 23 6 14 3) (.lf 23 9 9 8)) (.nd (.lf 23 10 6 6) (.lf 21 14 13 12)))
  (.nd (.nd (.lf 23 7 13 6) (.lf 23 4 14 8)) (.nd (.lf 20 17 10 6) (.lf 23 1 12 12)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 10 7 5) (.lf 23 0 14 9)) (.nd (.lf 20 17 9 8) (.lf 23 7 12 9)))
  (.nd (.nd (.lf 22 13 9 9) (.lf 22 12 14 5)) (.nd (.lf 23 1 15 5) (.lf 23 10 8 0))))
  (.nd
  (.nd (.nd (.lf 23 10 8 1) (.lf 23 10 8 2)) (.nd (.lf 23 9 10 7) (.lf 23 8 10 10)))
  (.nd (.nd (.lf 23 10 8 3) (.lf 22 13 10 8)) (.nd (.lf 22 12 13 9) (.lf 23 10 7 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 6 16 15) (.lf 21 16 1 0)) (.nd (.lf 21 16 2 0) (.lf 21 16 2 1)))
  (.nd (.nd (.lf 21 16 2 2) (.lf 20 17 11 3)) (.nd (.lf 21 16 3 0) (.lf 21 16 3 2))))
  (.nd
  (.nd (.nd (.lf 21 15 13 2) (.lf 23 2 15 6)) (.nd (.lf 21 16 3 3) (.lf 19 18 11 9)))
  (.nd (.nd (.lf 21 16 4 0) (.lf 21 16 4 2)) (.nd (.lf 23 9 9 9) (.lf 22 6 18 12)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 16 4 3) (.lf 21 15 13 4)) (.nd (.lf 23 3 15 6) (.lf 22 14 1 0)))
  (.nd (.nd (.lf 22 14 2 0) (.lf 22 14 2 2)) (.nd (.lf 21 16 4 4) (.lf 22 14 3 0))))
  (.nd
  (.nd (.nd (.lf 22 14 3 2) (.lf 20 16 13 12)) (.nd (.lf 21 16 5 3) (.lf 23 10 8 6)))
  (.nd (.nd (.lf 22 14 3 3) (.lf 22 14 4 0)) (.nd (.lf 23 8 13 2) (.lf 22 14 4 2))))))))

private def cbChunk_51 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 10 9 3) (.lf 21 16 5 4)) (.nd (.lf 22 14 4 3) (.lf 23 8 12 8)))
  (.nd (.nd (.lf 19 18 13 2) (.lf 21 16 6 0)) (.nd (.lf 21 16 6 2) (.lf 22 14 5 0))))
  (.nd
  (.nd (.nd (.lf 22 14 4 4) (.lf 22 14 5 2)) (.nd (.lf 21 16 6 3) (.lf 21 16 5 5)))
  (.nd (.nd (.lf 22 14 5 3) (.lf 23 5 12 12)) (.nd (.lf 23 7 14 4) (.lf 23 6 13 10)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 16 6 4) (.lf 23 10 8 7)) (.nd (.lf 22 14 5 4) (.lf 23 8 11 10)))
  (.nd (.nd (.lf 22 13 11 8) (.lf 22 12 14 8)) (.nd (.lf 22 13 12 5) (.lf 22 14 6 0))))
  (.nd
  (.nd (.nd (.lf 22 14 6 2) (.lf 19 18 11 10)) (.nd (.lf 21 16 6 5) (.lf 22 14 6 3)))
  (.nd (.nd (.lf 22 14 5 5) (.lf 23 1 13 12)) (.nd (.lf 23 4 14 10) (.lf 21 16 7 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 10 9 6) (.lf 22 14 6 4)) (.nd (.lf 22 1 20 8) (.lf 20 17 10 9)))
  (.nd (.nd (.lf 20 17 12 2) (.lf 21 16 7 4)) (.nd (.lf 19 18 13 6) (.lf 23 7 14 6))))
  (.nd
  (.nd (.nd (.lf 23 11 1 0) (.lf 23 11 2 0)) (.nd (.lf 23 11 2 2) (.lf 22 14 6 5)))
  (.nd (.nd (.lf 23 11 3 0) (.lf 23 11 3 2)) (.nd (.lf 22 13 10 10) (.lf 21 16 7 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 14 7 3) (.lf 23 11 3 3)) (.nd (.lf 23 11 4 0) (.lf 23 10 10 4)))
  (.nd (.nd (.lf 23 11 4 2) (.lf 23 10 9 7)) (.nd (.lf 22 14 7 4) (.lf 23 11 4 3))))
  (.nd
  (.nd (.nd (.lf 21 16 8 2) (.lf 22 12 14 9)) (.nd (.lf 22 13 12 7) (.lf 22 14 6 6)))
  (.nd (.nd (.lf 23 11 5 0) (.lf 23 11 4 4)) (.nd (.lf 23 11 5 2) (.lf 23 9 12 6)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 11 15 11) (.lf 23 11 5 3)) (.nd (.lf 21 15 14 0) (.lf 22 12 13 11)))
  (.nd (.nd (.lf 20 16 15 10) (.lf 22 0 20 9)) (.nd (.lf 23 6 13 11) (.lf 23 11 5 4))))
  (.nd
  (.nd (.nd (.lf 22 14 8 0) (.lf 22 14 8 2)) (.nd (.lf 23 8 11 11) (.lf 21 16 8 5)))
  (.nd (.nd (.lf 23 11 6 0) (.lf 23 11 6 2)) (.nd (.lf 23 7 13 10) (.lf 22 13 13 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 11 6 3) (.lf 23 11 5 5)) (.nd (.lf 23 9 11 9) (.lf 21 16 7 7)))
  (.nd (.nd (.lf 23 9 12 7) (.lf 23 8 12 10)) (.nd (.lf 23 11 6 4) (.lf 23 8 14 0))))
  (.nd
  (.nd (.nd (.lf 19 18 13 8) (.lf 23 8 14 2)) (.nd (.lf 21 16 8 6) (.lf 21 16 9 0)))
  (.nd (.nd (.lf 21 16 9 2) (.lf 22 14 8 5)) (.nd (.lf 19 18 14 1) (.lf 21 16 9 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 11 6 5) (.lf 23 11 7 0)) (.nd (.lf 23 11 7 2) (.lf 23 4 16 4)))
  (.nd (.nd (.lf 23 10 11 3) (.lf 23 11 7 3)) (.nd (.lf 22 13 11 10) (.lf 22 12 14 10))))
  (.nd
  (.nd (.nd (.lf 19 18 14 4) (.lf 23 9 13 0)) (.nd (.lf 23 9 13 2) (.lf 23 11 7 4)))
  (.nd (.nd (.lf 22 14 8 6) (.lf 22 14 9 2)) (.nd (.lf 23 2 13 13) (.lf 21 16 9 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 11 6 6) (.lf 22 14 9 3)) (.nd (.lf 19 18 14 5) (.lf 20 17 13 2)))
  (.nd (.nd (.lf 23 5 14 11) (.lf 23 10 9 9)) (.nd (.lf 23 11 7 5) (.lf 22 14 9 4))))
  (.nd
  (.nd (.nd (.lf 20 17 12 8) (.lf 23 5 15 9)) (.nd (.lf 23 7 12 12) (.lf 22 13 12 9)))
  (.nd (.nd (.lf 20 17 13 4) (.lf 23 11 8 0)) (.nd (.lf 23 11 8 2) (.lf 21 16 9 6))))))))

private def cbChunk_52 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 2 19 13) (.lf 23 11 8 3)) (.nd (.lf 23 6 15 8) (.lf 22 11 15 12)))
  (.nd (.nd (.lf 23 10 11 6) (.lf 23 11 7 6)) (.nd (.lf 20 17 13 5) (.lf 23 4 15 10))))
  (.nd
  (.nd (.nd (.lf 23 11 8 4) (.lf 21 16 10 2)) (.nd (.lf 23 4 13 13) (.lf 21 8 19 17)))
  (.nd (.nd (.lf 21 16 8 8) (.lf 23 9 13 6)) (.nd (.lf 18 18 15 14) (.lf 23 1 16 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 14 9 6) (.lf 23 8 14 7)) (.nd (.lf 23 11 8 5) (.lf 19 17 16 12)))
  (.nd (.nd (.lf 21 16 9 7) (.lf 20 17 13 6)) (.nd (.lf 19 19 1 0) (.lf 19 19 2 0))))
  (.nd
  (.nd (.nd (.lf 19 19 2 2) (.lf 22 14 10 0)) (.nd (.lf 19 19 3 0) (.lf 19 19 3 2)))
  (.nd (.nd (.lf 23 3 16 8) (.lf 22 14 8 8)) (.nd (.lf 22 14 10 3) (.lf 19 19 3 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 19 4 0) (.lf 23 11 8 6)) (.nd (.lf 19 19 4 2) (.lf 23 10 12 2)))
  (.nd (.nd (.lf 22 14 10 4) (.lf 19 19 4 3)) (.nd (.lf 23 11 9 3) (.lf 23 10 12 3))))
  (.nd
  (.nd (.nd (.lf 22 13 12 10) (.lf 19 18 13 10)) (.nd (.lf 19 19 5 0) (.lf 19 19 4 4)))
  (.nd (.nd (.lf 19 19 5 2) (.lf 23 10 12 4)) (.nd (.lf 22 14 10 5) (.lf 19 19 5 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 16 9 8) (.lf 22 7 20 7)) (.nd (.lf 23 0 16 9) (.lf 19 18 14 8)))
  (.nd (.nd (.lf 18 18 18 8) (.lf 19 19 5 4)) (.nd (.lf 23 11 8 7) (.lf 23 10 12 5))))
  (.nd
  (.nd (.nd (.lf 22 11 17 8) (.lf 21 15 12 12)) (.nd (.lf 19 19 6 0) (.lf 19 19 6 2)))
  (.nd (.nd (.lf 20 16 16 10) (.lf 22 14 10 6)) (.nd (.lf 19 19 6 3) (.lf 19 19 5 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 16 11 2) (.lf 22 14 9 8)) (.nd (.lf 23 8 15 2) (.lf 21 16 11 3)))
  (.nd (.nd (.lf 19 19 6 4) (.lf 23 11 9 6)) (.nd (.lf 23 10 12 6) (.lf 20 17 13 8))))
  (.nd
  (.nd (.nd (.lf 23 7 13 12) (.lf 22 13 13 9)) (.nd (.lf 21 16 11 4) (.lf 24 0 1 0)))
  (.nd (.nd (.lf 24 0 2 0) (.lf 24 1 2 1)) (.nd (.lf 24 1 2 2) (.lf 20 18 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 18 2 0) (.lf 20 18 2 2)) (.nd (.lf 23 11 8 8) (.lf 20 18 3 0)))
  (.nd (.nd (.lf 20 18 3 2) (.lf 24 0 4 0)) (.nd (.lf 24 1 4 0) (.lf 24 0 4 2))))
  (.nd
  (.nd (.nd (.lf 24 3 1 0) (.lf 24 3 2 0)) (.nd (.lf 24 3 2 1) (.lf 24 3 2 2)))
  (.nd (.nd (.lf 22 11 17 9) (.lf 24 3 3 0)) (.nd (.lf 24 3 3 2) (.lf 24 0 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 0 4 4) (.lf 24 3 3 3)) (.nd (.lf 23 9 13 9) (.lf 24 3 4 0)))
  (.nd (.nd (.lf 24 3 4 2) (.lf 20 18 5 2)) (.nd (.lf 22 14 9 9) (.lf 24 3 4 3))))
  (.nd
  (.nd (.nd (.lf 20 18 5 3) (.lf 21 15 14 10)) (.nd (.lf 24 0 5 4) (.lf 24 4 1 0)))
  (.nd (.nd (.lf 24 4 2 0) (.lf 24 4 2 2)) (.nd (.lf 23 12 1 0) (.lf 23 12 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 12 2 1) (.lf 23 12 2 2)) (.nd (.lf 23 11 10 6) (.lf 23 12 3 0)))
  (.nd (.nd (.lf 23 12 3 2) (.lf 24 4 4 0)) (.nd (.lf 19 19 8 4) (.lf 23 12 3 3))))
  (.nd
  (.nd (.nd (.lf 24 3 5 4) (.lf 23 12 4 0)) (.nd (.lf 23 12 4 2) (.lf 23 10 13 4)))
  (.nd (.nd (.lf 24 3 6 0) (.lf 23 12 4 3)) (.nd (.lf 23 8 14 10) (.lf 24 4 5 0))))))))

private def cbChunk_53 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 4 4 4) (.lf 24 4 5 2)) (.nd (.lf 24 3 5 5) (.lf 23 12 4 4)))
  (.nd (.nd (.lf 23 12 5 2) (.lf 24 0 7 2)) (.nd (.lf 24 1 7 2) (.lf 23 12 5 3))))
  (.nd
  (.nd (.nd (.lf 20 18 7 0) (.lf 24 5 1 0)) (.nd (.lf 24 5 2 0) (.lf 24 5 2 1)))
  (.nd (.nd (.lf 24 5 2 2) (.lf 22 0 18 16)) (.nd (.lf 24 5 3 0) (.lf 24 5 3 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 4 6 2) (.lf 24 3 6 5)) (.nd (.lf 24 5 3 3) (.lf 23 12 6 2)))
  (.nd (.nd (.lf 24 5 4 0) (.lf 24 5 4 2)) (.nd (.lf 24 3 7 3) (.lf 23 12 6 3))))
  (.nd
  (.nd (.nd (.lf 24 5 4 3) (.lf 24 4 6 4)) (.nd (.lf 19 19 9 4) (.lf 23 11 9 9)))
  (.nd (.nd (.lf 24 3 7 4) (.lf 23 12 6 4)) (.nd (.lf 24 5 4 4) (.lf 24 5 5 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 3 6 6) (.lf 24 1 8 1)) (.nd (.lf 24 5 5 3) (.lf 24 4 6 5)))
  (.nd (.nd (.lf 24 4 7 0) (.lf 24 4 7 2)) (.nd (.lf 24 3 7 5) (.lf 23 12 6 5))))
  (.nd
  (.nd (.nd (.lf 24 4 7 3) (.lf 24 5 5 4)) (.nd (.lf 22 12 17 1) (.lf 24 0 8 4)))
  (.nd (.nd (.lf 23 12 7 3) (.lf 24 5 6 0)) (.nd (.lf 22 15 1 0) (.lf 22 15 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 15 2 1) (.lf 22 15 2 2)) (.nd (.lf 24 5 6 3) (.lf 22 15 3 0)))
  (.nd (.nd (.lf 22 15 3 2) (.lf 24 3 7 6)) (.nd (.lf 23 12 6 6) (.lf 24 6 1 0))))
  (.nd
  (.nd (.nd (.lf 24 6 2 0) (.lf 24 6 2 2)) (.nd (.lf 22 15 4 2) (.lf 24 6 3 0)))
  (.nd (.nd (.lf 24 6 3 2) (.lf 22 15 4 3)) (.nd (.lf 19 19 10 2) (.lf 23 11 11 7)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 6 3 3) (.lf 24 6 4 0)) (.nd (.lf 24 5 6 5) (.lf 24 6 4 2)))
  (.nd (.nd (.lf 22 15 5 2) (.lf 23 12 8 2)) (.nd (.lf 24 6 4 3) (.lf 22 15 5 3))))
  (.nd
  (.nd (.nd (.lf 24 4 7 6) (.lf 20 18 9 2)) (.nd (.lf 24 3 7 7) (.lf 24 6 5 0)))
  (.nd (.nd (.lf 24 6 4 4) (.lf 24 6 5 2)) (.nd (.lf 22 15 5 4) (.lf 24 0 9 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 6 5 3) (.lf 24 5 6 6)) (.nd (.lf 22 15 6 0) (.lf 22 15 6 2)))
  (.nd (.nd (.lf 21 16 13 3) (.lf 24 4 8 5)) (.nd (.lf 24 6 5 4) (.lf 22 15 6 3))))
  (.nd
  (.nd (.nd (.lf 22 15 5 5) (.lf 24 0 8 7)) (.nd (.lf 24 1 8 7) (.lf 24 6 6 0)))
  (.nd (.nd (.lf 24 6 6 2) (.lf 22 15 6 4)) (.nd (.lf 24 5 8 0) (.lf 24 6 6 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 6 5 5) (.lf 22 14 13 0)) (.nd (.lf 22 14 13 2) (.lf 24 5 8 3)))
  (.nd (.nd (.lf 24 4 8 6) (.lf 24 6 6 4)) (.nd (.lf 24 5 7 6) (.lf 22 15 6 5))))
  (.nd
  (.nd (.nd (.lf 23 12 9 0) (.lf 22 15 7 2)) (.nd (.lf 23 10 13 9) (.lf 22 14 13 4)))
  (.nd (.nd (.lf 22 15 7 3) (.lf 19 18 15 10)) (.nd (.lf 23 7 17 2) (.lf 24 6 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 6 7 0) (.lf 24 6 7 2)) (.nd (.lf 22 15 7 4) (.lf 24 5 8 5)))
  (.nd (.nd (.lf 24 6 7 3) (.lf 24 0 8 8)) (.nd (.lf 24 7 1 0) (.lf 24 7 2 0))))
  (.nd
  (.nd (.nd (.lf 24 7 2 1) (.lf 24 7 2 2)) (.nd (.lf 21 17 1 0) (.lf 21 17 2 0)))
  (.nd (.nd (.lf 21 17 2 2) (.lf 23 12 8 7)) (.nd (.lf 21 17 3 0) (.lf 21 17 3 2))))))))

private def cbChunk_54 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 3 10 2) (.lf 24 7 4 0)) (.nd (.lf 24 7 4 2) (.lf 21 17 3 3)))
  (.nd (.nd (.lf 21 17 4 0) (.lf 24 7 4 3)) (.nd (.lf 21 17 4 2) (.lf 24 5 9 3))))
  (.nd
  (.nd (.nd (.lf 22 15 8 3) (.lf 21 17 4 3)) (.nd (.lf 20 18 10 5) (.lf 24 7 4 4)))
  (.nd (.nd (.lf 24 7 5 2) (.lf 24 6 8 2)) (.nd (.lf 21 17 5 0) (.lf 21 17 4 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 17 5 2) (.lf 24 4 10 0)) (.nd (.lf 19 19 10 8) (.lf 21 17 5 3)))
  (.nd (.nd (.lf 24 6 7 6) (.lf 24 4 8 8)) (.nd (.lf 24 7 5 4) (.lf 24 6 8 4))))
  (.nd
  (.nd (.nd (.lf 22 15 8 5) (.lf 21 17 5 4)) (.nd (.lf 24 7 6 0) (.lf 24 7 6 2)))
  (.nd (.nd (.lf 24 4 10 4) (.lf 24 4 9 7)) (.nd (.lf 21 17 6 0) (.lf 21 17 6 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 7 5 5) (.lf 24 6 8 5)) (.nd (.lf 21 17 6 3) (.lf 21 17 5 5)))
  (.nd (.nd (.lf 19 18 15 11) (.lf 24 7 6 4)) (.nd (.lf 24 4 10 5) (.lf 22 15 8 6))))
  (.nd
  (.nd (.nd (.lf 21 17 6 4) (.lf 24 6 7 7)) (.nd (.lf 23 12 10 5) (.lf 24 1 10 7)))
  (.nd (.nd (.lf 22 15 9 3) (.lf 20 18 11 1)) (.nd (.lf 20 18 10 7) (.lf 24 7 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 6 8 6) (.lf 24 7 7 2)) (.nd (.lf 21 17 6 5) (.lf 21 17 7 0)))
  (.nd (.nd (.lf 21 17 7 2) (.lf 24 6 9 3)) (.nd (.lf 19 19 10 9) (.lf 21 17 7 3))))
  (.nd
  (.nd (.nd (.lf 24 3 10 7) (.lf 24 4 9 8)) (.nd (.lf 24 7 7 4) (.lf 24 6 9 4)))
  (.nd (.nd (.lf 22 15 9 5) (.lf 21 17 7 4)) (.nd (.lf 24 7 6 6) (.lf 21 16 14 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 19 19 12 4) (.lf 24 3 11 4)) (.nd (.lf 21 17 6 6) (.lf 20 17 16 5)))
  (.nd (.nd (.lf 24 7 7 5) (.lf 24 6 8 7)) (.nd (.lf 23 8 14 13) (.lf 24 0 10 8))))
  (.nd
  (.nd (.nd (.lf 21 17 7 5) (.lf 24 4 11 1)) (.nd (.lf 24 4 10 7) (.lf 24 8 1 0)))
  (.nd (.nd (.lf 24 8 2 0) (.lf 24 8 2 2)) (.nd (.lf 23 12 10 7) (.lf 24 8 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 8 3 2) (.lf 22 14 14 5)) (.nd (.lf 20 17 16 6) (.lf 24 7 7 6)))
  (.nd (.nd (.lf 24 8 3 3) (.lf 24 8 4 0)) (.nd (.lf 24 7 8 4) (.lf 24 8 4 2))))
  (.nd
  (.nd (.nd (.lf 24 5 9 8) (.lf 23 13 1 0)) (.nd (.lf 23 13 2 0) (.lf 23 13 2 2)))
  (.nd (.nd (.lf 20 17 15 10) (.lf 23 13 3 0)) (.nd (.lf 23 13 3 2) (.lf 24 8 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 8 4 4) (.lf 24 8 5 2)) (.nd (.lf 23 13 3 3) (.lf 23 13 4 0)))
  (.nd (.nd (.lf 24 8 5 3) (.lf 23 13 4 2)) (.nd (.lf 20 18 11 7) (.lf 24 4 10 8))))
  (.nd
  (.nd (.nd (.lf 23 13 4 3) (.lf 24 6 9 7)) (.nd (.lf 24 8 5 4) (.lf 24 0 10 9)))
  (.nd (.nd (.lf 21 17 7 7) (.lf 23 13 5 0)) (.nd (.lf 23 13 4 4) (.lf 23 13 5 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 8 6 2) (.lf 24 7 9 2)) (.nd (.lf 23 13 5 3) (.lf 24 8 6 3)))
  (.nd (.nd (.lf 24 8 5 5) (.lf 24 0 12 4)) (.nd (.lf 24 1 12 4) (.lf 23 2 15 15))))
  (.nd
  (.nd (.nd (.lf 23 13 5 4) (.lf 24 8 6 4)) (.nd (.lf 24 7 9 4) (.lf 23 9 16 8)))
  (.nd (.nd (.lf 24 5 9 9) (.lf 23 13 6 0)) (.nd (.lf 23 13 6 2) (.lf 24 0 12 5))))))))

private def cbChunk_55 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 1 12 5) (.lf 23 13 6 3)) (.nd (.lf 23 13 5 5) (.lf 24 8 6 5)))
  (.nd (.nd (.lf 24 8 7 0) (.lf 24 8 7 2)) (.nd (.lf 23 11 14 5) (.lf 23 13 6 4))))
  (.nd
  (.nd (.nd (.lf 24 8 7 3) (.lf 21 13 17 16)) (.nd (.lf 23 10 15 8) (.lf 24 4 10 9)))
  (.nd (.nd (.lf 22 15 11 0) (.lf 22 15 11 2)) (.nd (.lf 24 8 7 4) (.lf 23 12 12 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 15 11 3) (.lf 23 13 6 5)) (.nd (.lf 23 13 7 0) (.lf 24 8 6 6)))
  (.nd (.nd (.lf 24 7 9 6) (.lf 24 6 11 1)) (.nd (.lf 23 13 7 3) (.lf 21 17 9 6))))
  (.nd
  (.nd (.nd (.lf 24 0 10 10) (.lf 24 8 7 5)) (.nd (.lf 19 19 11 10) (.lf 23 6 18 8)))
  (.nd (.nd (.lf 23 13 7 4) (.lf 24 7 10 0)) (.nd (.lf 24 7 10 2) (.lf 24 6 11 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 8 8 0) (.lf 23 13 6 6)) (.nd (.lf 21 17 10 2) (.lf 23 12 12 5)))
  (.nd (.nd (.lf 24 8 8 3) (.lf 21 17 10 3)) (.nd (.lf 20 18 11 9) (.lf 23 13 7 5))))
  (.nd
  (.nd (.nd (.lf 24 8 7 6) (.lf 24 7 9 7)) (.nd (.lf 24 6 9 9) (.lf 24 8 8 4)))
  (.nd (.nd (.lf 21 17 9 7) (.lf 21 16 13 11)) (.nd (.lf 23 13 8 0) (.lf 23 13 8 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 15 11 6) (.lf 24 3 12 7)) (.nd (.lf 23 13 8 3) (.lf 24 6 10 8)))
  (.nd (.nd (.lf 24 5 12 4) (.lf 24 8 8 5)) (.nd (.lf 23 13 7 6) (.lf 24 9 1 0))))
  (.nd
  (.nd (.nd (.lf 24 9 2 0) (.lf 24 9 2 1)) (.nd (.lf 24 9 2 2) (.lf 23 12 10 10)))
  (.nd (.nd (.lf 24 9 3 0) (.lf 24 9 3 2)) (.nd (.lf 24 5 12 5) (.lf 22 14 13 11)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 9 3 3) (.lf 24 7 10 6)) (.nd (.lf 24 9 4 0) (.lf 24 9 4 2)))
  (.nd (.nd (.lf 24 8 8 6) (.lf 24 8 9 2)) (.nd (.lf 24 9 4 3) (.lf 23 12 12 7))))
  (.nd
  (.nd (.nd (.lf 21 17 9 8) (.lf 24 8 9 3)) (.nd (.lf 23 7 17 11) (.lf 23 13 7 7)))
  (.nd (.nd (.lf 24 9 4 4) (.lf 24 9 5 2)) (.nd (.lf 22 15 10 9) (.lf 24 8 9 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 9 5 3) (.lf 19 19 11 11)) (.nd (.lf 23 13 8 6) (.lf 23 13 9 2)))
  (.nd (.nd (.lf 24 7 11 0) (.lf 24 7 11 2)) (.nd (.lf 24 7 10 7) (.lf 24 9 5 4))))
  (.nd
  (.nd (.nd (.lf 21 17 11 1) (.lf 24 8 8 7)) (.nd (.lf 24 4 13 2) (.lf 24 9 6 0)))
  (.nd (.nd (.lf 24 9 6 2) (.lf 23 13 9 4)) (.nd (.lf 23 12 13 2) (.lf 24 7 11 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 9 6 3) (.lf 24 9 5 5)) (.nd (.lf 21 17 11 4) (.lf 22 15 12 5)))
  (.nd (.nd (.lf 24 0 12 9) (.lf 24 1 12 9)) (.nd (.lf 24 9 6 4) (.lf 23 13 8 7))))
  (.nd
  (.nd (.nd (.lf 24 8 9 6) (.lf 24 7 9 9)) (.nd (.lf 24 6 11 8) (.lf 24 6 12 5)))
  (.nd (.nd (.lf 21 17 11 5) (.lf 21 17 9 9)) (.nd (.lf 24 4 13 5) (.lf 24 4 11 10)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 9 6 5) (.lf 24 8 10 0)) (.nd (.lf 24 9 7 2) (.lf 24 8 10 2)))
  (.nd (.nd (.lf 23 11 13 11) (.lf 24 9 7 3)) (.nd (.lf 23 13 9 6) (.lf 24 5 13 0))))
  (.nd
  (.nd (.nd (.lf 24 7 11 6) (.lf 24 5 13 2)) (.nd (.lf 22 14 15 8) (.lf 24 9 7 4)))
  (.nd (.nd (.lf 24 8 10 4) (.lf 24 8 9 7)) (.nd (.lf 24 5 12 8) (.lf 24 9 6 6))))))))

private def cbChunk_56 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 12 13 6) (.lf 23 13 10 2)) (.nd (.lf 24 5 13 4) (.lf 23 13 8 8)))
  (.nd (.nd (.lf 23 13 10 3) (.lf 24 9 7 5)) (.nd (.lf 24 8 10 5) (.lf 24 1 11 11))))
  (.nd
  (.nd (.nd (.lf 23 12 12 9) (.lf 21 15 17 11)) (.nd (.lf 23 13 10 4) (.lf 23 13 9 7)))
  (.nd (.nd (.lf 24 9 8 0) (.lf 24 9 8 1)) (.nd (.lf 24 9 8 2) (.lf 24 1 13 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 6 12 7) (.lf 24 9 8 3)) (.nd (.lf 24 1 12 10) (.lf 19 19 12 11)))
  (.nd (.nd (.lf 24 9 7 6) (.lf 24 8 10 6)) (.nd (.lf 24 7 10 9) (.lf 22 16 1 0))))
  (.nd
  (.nd (.nd (.lf 22 16 2 0) (.lf 22 16 2 2)) (.nd (.lf 21 17 10 9) (.lf 22 16 3 0)))
  (.nd (.nd (.lf 22 16 3 2) (.lf 22 14 16 0)) (.nd (.lf 21 17 12 3) (.lf 24 3 12 10))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 16 3 3) (.lf 22 16 4 0)) (.nd (.lf 24 3 14 1) (.lf 22 16 4 2)))
  (.nd (.nd (.lf 21 17 12 4) (.lf 24 6 13 0)) (.nd (.lf 22 16 4 3) (.lf 23 13 9 8))))
  (.nd
  (.nd (.nd (.lf 24 8 11 0) (.lf 24 9 7 7)) (.nd (.lf 24 8 10 7) (.lf 22 16 5 0)))
  (.nd (.nd (.lf 22 16 4 4) (.lf 22 16 5 2)) (.nd (.lf 21 17 12 5) (.lf 24 6 13 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 16 5 3) (.lf 24 9 9 0)) (.nd (.lf 24 9 9 2) (.lf 24 8 11 4)))
  (.nd (.nd (.lf 24 4 14 0) (.lf 24 9 9 3)) (.nd (.lf 22 16 5 4) (.lf 23 13 11 1))))
  (.nd
  (.nd (.nd (.lf 23 13 10 7) (.lf 23 12 14 2)) (.nd (.lf 24 7 12 6) (.lf 22 16 6 0)))
  (.nd (.nd (.lf 22 16 6 2) (.lf 24 8 11 5)) (.nd (.lf 24 8 9 9) (.lf 24 10 1 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 10 2 0) (.lf 24 10 2 2)) (.nd (.lf 23 12 14 4) (.lf 24 10 3 0)))
  (.nd (.nd (.lf 24 10 3 2) (.lf 22 16 6 4)) (.nd (.lf 24 9 8 7) (.lf 24 8 10 8))))
  (.nd
  (.nd (.nd (.lf 24 10 3 3) (.lf 24 10 4 0)) (.nd (.lf 21 16 14 12) (.lf 24 10 4 2)))
  (.nd (.nd (.lf 23 13 9 9) (.lf 24 7 11 9)) (.nd (.lf 24 10 4 3) (.lf 22 16 6 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 19 1 0) (.lf 20 19 2 0)) (.nd (.lf 20 19 2 1) (.lf 20 19 2 2)))
  (.nd (.nd (.lf 24 10 4 4) (.lf 20 19 3 0)) (.nd (.lf 20 19 3 2) (.lf 24 5 14 3))))
  (.nd
  (.nd (.nd (.lf 24 10 5 3) (.lf 20 19 3 3)) (.nd (.lf 22 16 7 4) (.lf 20 19 4 0)))
  (.nd (.nd (.lf 20 19 4 2) (.lf 24 5 14 4)) (.nd (.lf 24 10 5 4) (.lf 20 19 4 3))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 1 13 10) (.lf 21 16 16 8)) (.nd (.lf 24 9 8 8) (.lf 24 10 6 0)))
  (.nd (.nd (.lf 24 10 6 2) (.lf 20 19 4 4)) (.nd (.lf 20 19 5 2) (.lf 24 10 6 3))))
  (.nd
  (.nd (.nd (.lf 24 10 5 5) (.lf 20 19 5 3)) (.nd (.lf 23 14 1 0) (.lf 23 14 2 0)))
  (.nd (.nd (.lf 23 14 2 1) (.lf 23 14 2 2)) (.nd (.lf 23 10 17 7) (.lf 23 14 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 14 3 2) (.lf 24 5 13 9)) (.nd (.lf 24 6 11 11) (.lf 23 14 3 3)))
  (.nd (.nd (.lf 20 19 6 0) (.lf 23 14 4 0)) (.nd (.lf 23 14 4 2) (.lf 24 10 6 5))))
  (.nd
  (.nd (.nd (.lf 24 10 7 0) (.lf 23 14 4 3)) (.nd (.lf 20 19 5 5) (.lf 24 7 11 10)))
  (.nd (.nd (.lf 24 10 7 3) (.lf 23 13 12 3)) (.nd (.lf 24 8 11 8) (.lf 23 14 4 4))))))))

private def cbChunk_57 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 14 5 2) (.lf 22 16 8 5)) (.nd (.lf 24 10 7 4) (.lf 23 14 5 3)))
  (.nd (.nd (.lf 23 11 13 13) (.lf 21 16 16 9)) (.nd (.lf 24 9 9 8) (.lf 24 10 6 6))))
  (.nd
  (.nd (.nd (.lf 24 7 13 6) (.lf 20 19 6 5)) (.nd (.lf 23 14 5 4) (.lf 20 19 7 2)))
  (.nd (.nd (.lf 23 13 11 8) (.lf 24 10 7 5)) (.nd (.lf 23 14 6 0) (.lf 23 14 6 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 16 8 6) (.lf 22 16 9 2)) (.nd (.lf 24 0 15 5) (.lf 23 14 6 3)))
  (.nd (.nd (.lf 23 14 5 5) (.lf 24 10 8 2)) (.nd (.lf 24 9 11 2) (.lf 24 9 10 7))))
  (.nd
  (.nd (.nd (.lf 20 19 6 6) (.lf 23 14 6 4)) (.nd (.lf 21 15 17 13) (.lf 22 16 9 4)))
  (.nd (.nd (.lf 24 10 7 6) (.lf 23 13 12 6)) (.nd (.lf 20 19 7 5) (.lf 24 10 8 4))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 9 11 4) (.lf 21 17 13 7)) (.nd (.lf 24 8 11 9) (.lf 23 14 6 5)))
  (.nd (.nd (.lf 24 8 12 7) (.lf 23 14 7 2)) (.nd (.lf 20 19 8 1) (.lf 20 19 8 2))))
  (.nd
  (.nd (.nd (.lf 23 14 7 3) (.lf 24 10 8 5)) (.nd (.lf 20 19 8 3) (.lf 24 4 12 12)))
  (.nd (.nd (.lf 22 15 12 11) (.lf 20 19 7 6)) (.nd (.lf 23 14 7 4) (.lf 24 3 15 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 19 8 4) (.lf 24 10 7 7)) (.nd (.lf 23 14 6 6) (.lf 24 9 10 8)))
  (.nd (.nd (.lf 22 16 9 6) (.lf 21 17 11 11)) (.nd (.lf 24 0 15 7) (.lf 24 4 13 11))))
  (.nd
  (.nd (.nd (.lf 23 14 7 5) (.lf 24 10 9 2)) (.nd (.lf 20 19 8 5) (.lf 24 0 14 10)))
  (.nd (.nd (.lf 24 5 15 0) (.lf 24 10 9 3)) (.nd (.lf 19 18 18 11) (.lf 23 14 8 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 14 8 1) (.lf 23 14 8 2)) (.nd (.lf 20 19 7 7) (.lf 24 10 9 4)))
  (.nd (.nd (.lf 23 14 8 3) (.lf 21 18 1 0)) (.nd (.lf 21 18 2 0) (.lf 21 18 2 1))))
  (.nd
  (.nd (.nd (.lf 21 18 2 2) (.lf 20 19 8 6)) (.nd (.lf 21 18 3 0) (.lf 21 18 3 2)))
  (.nd (.nd (.lf 24 5 14 9) (.lf 24 10 8 7)) (.nd (.lf 21 18 3 3) (.lf 24 8 11 10)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 18 4 0) (.lf 21 18 4 2)) (.nd (.lf 22 16 10 5) (.lf 24 1 15 8)))
  (.nd (.nd (.lf 21 18 4 3) (.lf 24 5 13 11)) (.nd (.lf 24 4 15 7) (.lf 24 9 10 9))))
  (.nd
  (.nd (.nd (.lf 24 9 12 2) (.lf 24 0 13 12)) (.nd (.lf 21 18 4 4) (.lf 21 18 5 2)))
  (.nd (.nd (.lf 23 14 7 7) (.lf 23 13 11 10)) (.nd (.lf 21 18 5 3) (.lf 20 19 8 7))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 5 15 6) (.lf 22 16 10 6)) (.nd (.lf 24 9 12 4) (.lf 23 14 8 6)))
  (.nd (.nd (.lf 24 11 1 0) (.lf 24 11 2 0)) (.nd (.lf 24 11 2 1) (.lf 24 11 2 2))))
  (.nd
  (.nd (.nd (.lf 23 14 9 3) (.lf 24 11 3 0)) (.nd (.lf 24 11 3 2) (.lf 23 13 13 6)))
  (.nd (.nd (.lf 24 9 12 5) (.lf 24 11 3 3)) (.nd (.lf 21 18 6 3) (.lf 24 11 4 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 11 4 2) (.lf 24 10 9 7)) (.nd (.lf 23 13 12 9) (.lf 24 11 4 3)))
  (.nd (.nd (.lf 21 18 6 4) (.lf 22 16 11 1)) (.nd (.lf 22 16 10 7) (.lf 20 19 10 0))))
  (.nd
  (.nd (.nd (.lf 23 14 9 5) (.lf 24 11 4 4)) (.nd (.lf 24 11 5 2) (.lf 20 19 8 8)))
  (.nd (.nd (.lf 23 12 13 12) (.lf 24 11 5 3)) (.nd (.lf 21 18 6 5) (.lf 22 16 11 4))))))))

private def cbChunk_58 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 18 7 2) (.lf 20 19 10 4)) (.nd (.lf 21 16 15 13) (.lf 21 18 7 3)))
  (.nd (.nd (.lf 24 11 5 4) (.lf 22 14 14 14)) (.nd (.lf 24 8 11 11) (.lf 24 3 16 3))))
  (.nd
  (.nd (.nd (.lf 24 11 6 0) (.lf 24 11 6 2)) (.nd (.lf 22 16 9 9) (.lf 24 7 13 10)))
  (.nd (.nd (.lf 20 19 10 5) (.lf 24 11 6 3)) (.nd (.lf 24 11 5 5) (.lf 23 7 16 16)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 9 12 7) (.lf 23 14 10 0)) (.nd (.lf 23 14 10 2) (.lf 24 11 6 4)))
  (.nd (.nd (.lf 23 13 11 11) (.lf 23 14 8 8)) (.nd (.lf 19 19 16 8) (.lf 24 5 13 12))))
  (.nd
  (.nd (.nd (.lf 22 16 11 6) (.lf 23 12 16 0)) (.nd (.lf 21 18 8 0) (.lf 21 18 8 1)))
  (.nd (.nd (.lf 21 18 8 2) (.lf 24 11 6 5)) (.nd (.lf 24 10 10 7) (.lf 24 11 7 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 4 16 4) (.lf 24 10 11 3)) (.nd (.lf 24 11 7 3) (.lf 23 13 14 2)))
  (.nd (.nd (.lf 24 0 15 10) (.lf 21 18 8 4)) (.nd (.lf 23 14 10 5) (.lf 24 10 11 4))))
  (.nd
  (.nd (.nd (.lf 24 11 7 4) (.lf 24 8 14 5)) (.nd (.lf 24 9 13 3) (.lf 20 18 13 13)))
  (.nd (.nd (.lf 24 11 6 6) (.lf 23 13 14 4)) (.nd (.lf 20 19 11 0) (.lf 21 18 8 5)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 19 10 7) (.lf 24 10 11 5)) (.nd (.lf 24 11 7 5) (.lf 24 7 15 4)))
  (.nd (.nd (.lf 24 3 13 13) (.lf 23 14 10 6)) (.nd (.lf 24 7 12 12) (.lf 21 18 7 7))))
  (.nd
  (.nd (.nd (.lf 22 16 12 2) (.lf 24 11 8 0)) (.nd (.lf 24 11 8 1) (.lf 24 11 8 2)))
  (.nd (.nd (.lf 24 9 11 10) (.lf 24 7 15 5)) (.nd (.lf 24 11 8 3) (.lf 21 18 9 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 18 9 2) (.lf 24 11 7 6)) (.nd (.lf 24 7 13 11) (.lf 21 18 9 3)))
  (.nd (.nd (.lf 24 11 8 4) (.lf 24 6 13 12)) (.nd (.lf 21 17 13 11) (.lf 24 4 13 13))))
  (.nd
  (.nd (.nd (.lf 23 14 11 0) (.lf 21 18 9 4)) (.nd (.lf 23 14 10 7) (.lf 22 16 12 5)))
  (.nd (.nd (.lf 20 19 10 8) (.lf 24 8 14 7)) (.nd (.lf 24 11 8 5) (.lf 20 18 16 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 17 15 6) (.lf 24 9 12 9)) (.nd (.lf 20 19 11 6) (.lf 21 18 9 5)))
  (.nd (.nd (.lf 21 18 8 7) (.lf 22 15 14 11)) (.nd (.lf 24 11 7 7) (.lf 23 12 14 12))))
  (.nd
  (.nd (.nd (.lf 24 5 16 6) (.lf 22 15 16 0)) (.nd (.lf 22 15 15 9) (.lf 22 16 12 6)))
  (.nd (.nd (.lf 22 12 19 13) (.lf 24 11 8 6)) (.nd (.lf 24 11 9 0) (.lf 24 11 9 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 10 12 2) (.lf 24 6 16 0)) (.nd (.lf 24 11 9 3) (.lf 21 18 9 6)))
  (.nd (.nd (.lf 22 16 10 10) (.lf 24 5 13 13)) (.nd (.lf 23 14 10 8) (.lf 20 19 11 7))))
  (.nd
  (.nd (.nd (.lf 24 11 9 4) (.lf 24 10 12 4)) (.nd (.lf 21 17 14 10) (.lf 24 4 16 8)))
  (.nd (.nd (.lf 21 18 10 0) (.lf 21 18 10 2)) (.nd (.lf 22 16 11 9) (.lf 24 0 16 9)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 18 8 8) (.lf 20 19 12 2)) (.nd (.lf 24 11 9 5) (.lf 24 11 8 7)))
  (.nd (.nd (.lf 23 0 17 17) (.lf 20 19 12 3)) (.nd (.lf 21 18 10 4) (.lf 23 13 14 8))))
  (.nd
  (.nd (.nd (.lf 21 18 9 7) (.lf 19 18 17 15)) (.nd (.lf 21 16 16 13) (.lf 20 19 12 4)))
  (.nd (.nd (.lf 24 3 16 9) (.lf 24 8 15 0)) (.nd (.lf 24 9 12 10) (.lf 24 0 17 2))))))))

private def cbChunk_59 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 9 14 0) (.lf 21 18 10 5)) (.nd (.lf 24 11 9 6) (.lf 20 19 11 8)))
  (.nd (.nd (.lf 24 7 13 12) (.lf 20 19 12 5)) (.nd (.lf 22 16 13 2) (.lf 22 15 15 10))))
  (.nd
  (.nd (.nd (.lf 21 17 13 12) (.lf 22 16 13 3)) (.nd (.lf 23 14 10 9) (.lf 24 11 10 0)))
  (.nd (.nd (.lf 24 11 10 2) (.lf 24 8 14 9)) (.nd (.lf 21 15 18 14) (.lf 24 11 8 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 18 10 6) (.lf 20 15 22 12)) (.nd (.lf 24 8 15 5) (.lf 24 6 13 13)))
  (.nd (.nd (.lf 21 18 9 8) (.lf 24 11 10 4)) (.nd (.lf 24 10 11 9) (.lf 24 11 9 7))))
  (.nd
  (.nd (.nd (.lf 24 10 12 7) (.lf 23 13 12 12)) (.nd (.lf 22 16 13 5) (.lf 22 16 11 10)))
  (.nd (.nd (.lf 24 0 16 10) (.lf 20 19 10 10)) (.nd (.lf 24 1 15 12) (.lf 23 14 12 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 11 10 5) (.lf 21 17 14 11)) (.nd (.lf 24 4 14 13) (.lf 21 18 11 0)))
  (.nd (.nd (.lf 21 18 11 2) (.lf 21 18 10 7)) (.nd (.lf 23 15 1 0) (.lf 23 15 2 0))))
  (.nd
  (.nd (.nd (.lf 23 15 2 2) (.lf 20 19 12 7)) (.nd (.lf 23 15 3 0) (.lf 24 12 1 0)))
  (.nd (.nd (.lf 24 12 2 0) (.lf 24 12 2 2)) (.nd (.lf 21 18 11 4) (.lf 22 17 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 17 2 0) (.lf 22 17 2 1)) (.nd (.lf 22 17 2 2) (.lf 24 11 9 8)))
  (.nd (.nd (.lf 22 17 3 0) (.lf 22 17 3 2)) (.nd (.lf 24 8 15 7) (.lf 24 12 4 2))))
  (.nd
  (.nd (.nd (.lf 22 17 3 3) (.lf 21 17 16 5)) (.nd (.lf 22 17 4 0) (.lf 22 17 4 2)))
  (.nd (.nd (.lf 23 15 5 2) (.lf 24 4 15 12)) (.nd (.lf 22 17 4 3) (.lf 24 12 5 0)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 12 4 4) (.lf 24 12 5 2)) (.nd (.lf 24 11 11 0) (.lf 24 11 11 2)))
  (.nd (.nd (.lf 22 17 4 4) (.lf 22 17 5 2)) (.nd (.lf 24 11 11 3) (.lf 21 18 11 6))))
  (.nd
  (.nd (.nd (.lf 22 17 5 3) (.lf 20 19 13 4)) (.nd (.lf 24 12 5 4) (.lf 23 15 6 2)))
  (.nd (.nd (.lf 24 9 13 10) (.lf 24 11 11 4)) (.nd (.lf 23 15 6 3) (.lf 25 0 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 1 1 0) (.lf 25 1 2 0)) (.nd (.lf 25 0 2 2) (.lf 25 2 1 0)))
  (.nd (.nd (.lf 25 2 2 0) (.lf 25 2 2 1)) (.nd (.lf 25 2 2 2) (.lf 24 11 9 9))))
  (.nd
  (.nd (.nd (.lf 25 2 3 0) (.lf 25 2 3 2)) (.nd (.lf 25 0 4 0) (.lf 25 0 4 2)))
  (.nd (.nd (.lf 25 2 3 3) (.lf 25 3 1 0)) (.nd (.lf 25 3 2 0) (.lf 25 3 2 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 23 15 7 2) (.lf 25 3 3 0)) (.nd (.lf 25 3 3 2) (.lf 24 12 6 5)))
  (.nd (.nd (.lf 25 0 4 4) (.lf 25 1 4 4)) (.nd (.lf 25 3 3 3) (.lf 25 3 4 0))))
  (.nd
  (.nd (.nd (.lf 25 2 4 4) (.lf 25 3 4 2)) (.nd (.lf 22 17 7 2) (.lf 22 16 14 4)))
  (.nd (.nd (.lf 25 3 4 3) (.lf 22 17 7 3)) (.nd (.lf 23 15 6 6) (.lf 25 4 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 4 2 0) (.lf 25 4 2 1)) (.nd (.lf 25 4 2 2) (.lf 25 3 5 2)))
  (.nd (.nd (.lf 25 4 3 0) (.lf 25 4 3 2)) (.nd (.lf 25 3 5 3) (.lf 25 2 6 0))))
  (.nd
  (.nd (.nd (.lf 25 4 3 3) (.lf 25 0 5 5)) (.nd (.lf 25 4 4 0) (.lf 25 4 4 2)))
  (.nd (.nd (.lf 25 3 5 4) (.lf 25 2 5 5)) (.nd (.lf 25 4 4 3) (.lf 23 15 8 3))))))))

private def cbChunk_60 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 12 8 0) (.lf 25 3 6 0)) (.nd (.lf 25 3 6 2) (.lf 23 15 7 6)))
  (.nd (.nd (.lf 25 4 4 4) (.lf 25 4 5 2)) (.nd (.lf 25 3 5 5) (.lf 23 0 22 4))))
  (.nd
  (.nd (.nd (.lf 25 4 5 3) (.lf 25 1 7 0)) (.nd (.lf 25 0 7 2) (.lf 25 3 6 4)))
  (.nd (.nd (.lf 25 2 6 5) (.lf 25 0 7 3)) (.nd (.lf 25 5 1 0) (.lf 25 5 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 5 2 2) (.lf 25 2 7 3)) (.nd (.lf 25 5 3 0) (.lf 25 5 3 2)))
  (.nd (.nd (.lf 25 4 6 2) (.lf 25 3 6 5)) (.nd (.lf 25 3 7 0) (.lf 25 5 3 3))))
  (.nd
  (.nd (.nd (.lf 25 5 4 0) (.lf 25 4 5 5)) (.nd (.lf 25 5 4 2) (.lf 25 2 6 6)))
  (.nd (.nd (.lf 21 18 11 9) (.lf 25 5 4 3)) (.nd (.lf 25 4 6 4) (.lf 23 15 8 6))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 3 7 4) (.lf 25 2 7 5)) (.nd (.lf 25 5 5 0) (.lf 25 5 4 4)))
  (.nd (.nd (.lf 25 5 5 2) (.lf 25 3 6 6)) (.nd (.lf 25 0 8 2) (.lf 25 5 5 3))))
  (.nd
  (.nd (.nd (.lf 25 4 6 5) (.lf 25 2 8 1)) (.nd (.lf 25 4 7 2) (.lf 25 3 7 5)))
  (.nd (.nd (.lf 25 0 7 6) (.lf 25 5 5 4)) (.nd (.lf 23 14 13 8) (.lf 25 0 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 2 7 6) (.lf 24 11 10 10)) (.nd (.lf 25 5 6 0) (.lf 25 5 6 2)))
  (.nd (.nd (.lf 23 15 8 7) (.lf 21 18 13 2)) (.nd (.lf 25 5 6 3) (.lf 25 5 5 5))))
  (.nd
  (.nd (.nd (.lf 21 18 13 3) (.lf 25 0 8 5)) (.nd (.lf 25 3 7 6) (.lf 25 6 1 0)))
  (.nd (.nd (.lf 25 6 2 0) (.lf 25 6 2 1)) (.nd (.lf 25 6 2 2) (.lf 24 9 15 8)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 6 3 0) (.lf 25 6 3 2)) (.nd (.lf 25 1 7 7) (.lf 23 15 9 6)))
  (.nd (.nd (.lf 25 6 3 3) (.lf 25 2 7 7)) (.nd (.lf 25 6 4 0) (.lf 25 6 4 2))))
  (.nd
  (.nd (.nd (.lf 25 5 7 2) (.lf 25 4 8 3)) (.nd (.lf 25 6 4 3) (.lf 25 5 7 3)))
  (.nd (.nd (.lf 25 4 7 6) (.lf 25 2 9 0)) (.nd (.lf 25 2 9 2) (.lf 25 3 7 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 6 4 4) (.lf 25 6 5 2)) (.nd (.lf 24 11 13 0) (.lf 25 0 9 4)))
  (.nd (.nd (.lf 25 6 5 3) (.lf 24 12 8 8)) (.nd (.lf 25 5 6 6) (.lf 25 3 9 2))))
  (.nd
  (.nd (.nd (.lf 23 15 9 7) (.lf 25 4 8 5)) (.nd (.lf 22 17 8 8) (.lf 25 6 5 4)))
  (.nd (.nd (.lf 25 5 7 5) (.lf 25 0 9 5)) (.nd (.lf 25 0 8 7) (.lf 25 6 6 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 6 6 2) (.lf 25 4 7 7)) (.nd (.lf 25 2 8 7) (.lf 25 5 8 0)))
  (.nd (.nd (.lf 25 6 6 3) (.lf 25 6 5 5)) (.nd (.lf 24 12 10 5) (.lf 25 5 8 3))))
  (.nd
  (.nd (.nd (.lf 25 4 8 6) (.lf 25 4 9 0)) (.nd (.lf 25 6 6 4) (.lf 25 5 7 6)))
  (.nd (.nd (.lf 21 18 13 7) (.lf 25 4 9 3)) (.nd (.lf 25 5 8 4) (.lf 20 19 14 8)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 15 10 6) (.lf 25 2 9 6)) (.nd (.lf 24 10 15 2) (.lf 25 4 9 4)))
  (.nd (.nd (.lf 25 6 6 5) (.lf 24 12 10 6)) (.nd (.lf 25 6 7 2) (.lf 25 0 10 2))))
  (.nd
  (.nd (.nd (.lf 25 5 8 5) (.lf 25 6 7 3)) (.nd (.lf 25 0 8 8) (.lf 25 7 1 0)))
  (.nd (.nd (.lf 25 7 2 0) (.lf 25 7 2 2)) (.nd (.lf 25 4 8 7) (.lf 25 7 3 0))))))))

private def cbChunk_61 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 7 3 2) (.lf 25 1 10 4)) (.nd (.lf 25 0 9 7) (.lf 25 6 6 6)))
  (.nd (.nd (.lf 25 7 3 3) (.lf 25 7 4 0)) (.nd (.lf 25 2 9 7) (.lf 25 7 4 2))))
  (.nd
  (.nd (.nd (.lf 25 5 9 2) (.lf 25 6 7 5)) (.nd (.lf 25 7 4 3) (.lf 20 20 1 0)))
  (.nd (.nd (.lf 20 20 2 0) (.lf 20 20 2 2)) (.nd (.lf 25 3 10 4) (.lf 20 20 3 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 20 3 2) (.lf 25 7 5 2)) (.nd (.lf 25 6 8 2) (.lf 24 12 11 4)))
  (.nd (.nd (.lf 20 20 3 3) (.lf 24 13 1 0)) (.nd (.lf 24 13 2 0) (.lf 24 13 2 1))))
  (.nd
  (.nd (.nd (.lf 24 13 2 2) (.lf 23 15 9 9)) (.nd (.lf 24 13 3 0) (.lf 24 13 3 2)))
  (.nd (.nd (.lf 25 5 8 7) (.lf 24 12 11 5)) (.nd (.lf 24 13 3 3) (.lf 20 20 5 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 13 4 0) (.lf 24 13 4 2)) (.nd (.lf 25 4 9 7) (.lf 25 7 6 3)))
  (.nd (.nd (.lf 24 13 4 3) (.lf 25 6 8 5)) (.nd (.lf 21 17 17 9) (.lf 25 3 10 6))))
  (.nd
  (.nd (.nd (.lf 24 11 13 8) (.lf 25 7 6 4)) (.nd (.lf 24 13 4 4) (.lf 24 13 5 2)))
  (.nd (.nd (.lf 24 12 11 6) (.lf 25 6 7 7)) (.nd (.lf 24 13 5 3) (.lf 20 20 6 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 20 20 6 2) (.lf 25 2 11 0)) (.nd (.lf 25 2 11 2) (.lf 20 20 6 3)))
  (.nd (.nd (.lf 20 20 5 5) (.lf 24 13 5 4)) (.nd (.lf 25 6 9 2) (.lf 24 9 16 8))))
  (.nd
  (.nd (.nd (.lf 25 7 7 3) (.lf 24 13 6 0)) (.nd (.lf 24 13 6 2) (.lf 25 3 11 1)))
  (.nd (.nd (.lf 25 3 10 7) (.lf 23 15 11 7)) (.nd (.lf 24 13 6 3) (.lf 24 13 5 5)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 5 9 7) (.lf 23 14 15 6)) (.nd (.lf 25 0 9 9) (.lf 20 20 6 5)))
  (.nd (.nd (.lf 24 13 6 4) (.lf 20 20 7 2)) (.nd (.lf 25 2 9 9) (.lf 21 19 1 0))))
  (.nd
  (.nd (.nd (.lf 21 19 2 0) (.lf 21 19 2 2)) (.nd (.lf 25 6 8 7) (.lf 21 19 3 0)))
  (.nd (.nd (.lf 21 19 3 2) (.lf 25 4 11 0)) (.nd (.lf 24 13 6 5) (.lf 25 8 1 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 8 2 0) (.lf 25 8 2 1)) (.nd (.lf 25 8 2 2) (.lf 21 19 4 2)))
  (.nd (.nd (.lf 25 8 3 0) (.lf 25 8 3 2)) (.nd (.lf 21 19 4 3) (.lf 24 7 18 5))))
  (.nd
  (.nd (.nd (.lf 25 8 3 3) (.lf 24 13 7 4)) (.nd (.lf 25 8 4 0) (.lf 25 8 4 2)))
  (.nd (.nd (.lf 21 19 4 4) (.lf 21 19 5 2)) (.nd (.lf 25 8 4 3) (.lf 24 12 12 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 19 5 3) (.lf 20 20 8 2)) (.nd (.lf 25 4 9 9) (.lf 24 13 7 5)))
  (.nd (.nd (.lf 25 8 4 4) (.lf 25 8 5 2)) (.nd (.lf 21 19 5 4) (.lf 25 1 11 7))))
  (.nd
  (.nd (.nd (.lf 25 8 5 3) (.lf 24 10 16 0)) (.nd (.lf 24 13 8 0) (.lf 21 19 6 0)))
  (.nd (.nd (.lf 21 19 6 2) (.lf 25 7 7 7)) (.nd (.lf 25 6 9 7) (.lf 25 8 5 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 21 19 5 5) (.lf 25 4 11 6)) (.nd (.lf 24 13 7 6) (.lf 25 8 6 0)))
  (.nd (.nd (.lf 25 8 6 2) (.lf 21 19 6 4)) (.nd (.lf 25 5 11 4) (.lf 25 6 10 5))))
  (.nd
  (.nd (.nd (.lf 25 8 6 3) (.lf 25 8 5 5)) (.nd (.lf 25 0 12 4) (.lf 20 19 16 0)))
  (.nd (.nd (.lf 22 17 10 10) (.lf 20 20 7 7)) (.nd (.lf 25 8 6 4) (.lf 21 19 6 5))))))))

private def cbChunk_62 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 19 7 0) (.lf 21 19 7 2)) (.nd (.lf 25 0 11 8) (.lf 25 1 11 8)))
  (.nd (.nd (.lf 21 19 7 3) (.lf 20 20 9 2)) (.nd (.lf 25 6 10 6) (.lf 24 13 7 7))))
  (.nd
  (.nd (.nd (.lf 25 8 6 5) (.lf 25 7 8 7)) (.nd (.lf 25 8 7 2) (.lf 24 5 19 4)))
  (.nd (.nd (.lf 21 18 15 5) (.lf 25 8 7 3)) (.nd (.lf 23 16 1 0) (.lf 23 16 2 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 16 2 1) (.lf 23 16 2 2)) (.nd (.lf 21 17 16 13) (.lf 23 16 3 0)))
  (.nd (.nd (.lf 23 16 3 2) (.lf 21 19 7 5)) (.nd (.lf 23 14 15 9) (.lf 23 16 3 3))))
  (.nd
  (.nd (.nd (.lf 25 7 9 6) (.lf 23 16 4 0)) (.nd (.lf 23 16 4 2) (.lf 25 6 10 7)))
  (.nd (.nd (.lf 21 19 8 0) (.lf 23 16 4 3)) (.nd (.lf 23 15 13 4) (.lf 22 17 13 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 21 19 8 3) (.lf 25 7 10 0)) (.nd (.lf 25 4 11 8) (.lf 23 16 4 4)))
  (.nd (.nd (.lf 23 16 5 2) (.lf 25 8 8 1)) (.nd (.lf 25 8 8 2) (.lf 23 16 5 3))))
  (.nd
  (.nd (.nd (.lf 20 20 9 6) (.lf 25 8 8 3)) (.nd (.lf 25 3 10 10) (.lf 24 11 15 5)))
  (.nd (.nd (.lf 25 8 7 6) (.lf 25 7 9 7)) (.nd (.lf 23 16 5 4) (.lf 25 8 8 4)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 11 13 11) (.lf 21 19 8 5)) (.nd (.lf 23 16 6 0) (.lf 23 16 6 2)))
  (.nd (.nd (.lf 25 3 11 9) (.lf 20 20 8 8)) (.nd (.lf 20 20 10 3) (.lf 23 16 6 3))))
  (.nd
  (.nd (.nd (.lf 23 16 5 5) (.lf 21 19 7 7)) (.nd (.lf 22 15 19 5) (.lf 24 11 15 6)))
  (.nd (.nd (.lf 25 9 1 0) (.lf 25 9 2 0)) (.nd (.lf 25 9 2 2) (.lf 23 15 12 9)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 9 3 0) (.lf 25 9 3 2)) (.nd (.lf 25 5 12 5) (.lf 25 2 13 2)))
  (.nd (.nd (.lf 25 0 12 8) (.lf 25 9 3 3)) (.nd (.lf 25 9 4 0) (.lf 23 16 6 5))))
  (.nd
  (.nd (.nd (.lf 25 9 4 2) (.lf 23 16 7 2)) (.nd (.lf 25 8 9 2) (.lf 25 9 4 3)))
  (.nd (.nd (.lf 23 16 7 3) (.lf 25 8 9 3)) (.nd (.lf 22 16 14 13) (.lf 25 3 13 3)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 9 5 0) (.lf 25 9 4 4)) (.nd (.lf 25 9 5 2) (.lf 25 8 9 4)))
  (.nd (.nd (.lf 25 0 11 10) (.lf 25 9 5 3)) (.nd (.lf 23 16 6 6) (.lf 24 4 18 12))))
  (.nd
  (.nd (.nd (.lf 25 7 11 0) (.lf 20 20 9 8)) (.nd (.lf 25 7 10 7) (.lf 25 9 5 4)))
  (.nd (.nd (.lf 23 16 7 5) (.lf 25 8 9 5)) (.nd (.lf 25 8 8 7) (.lf 25 4 13 2))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 25 9 6 0) (.lf 25 9 6 2)) (.nd (.lf 25 4 13 3) (.lf 23 16 8 0)))
  (.nd (.nd (.lf 25 9 6 3) (.lf 25 9 5 5)) (.nd (.lf 24 12 11 11) (.lf 25 5 12 7))))
  (.nd
  (.nd (.nd (.lf 23 16 8 3) (.lf 20 20 11 1)) (.nd (.lf 25 9 6 4) (.lf 23 16 7 6)))
  (.nd (.nd (.lf 23 15 12 10) (.lf 25 8 9 6)) (.nd (.lf 23 16 8 4) (.lf 21 19 10 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 25 6 12 5) (.lf 21 19 8 8)) (.nd (.lf 21 19 10 3) (.lf 24 13 11 0)))
  (.nd (.nd (.lf 25 9 6 5) (.lf 25 9 7 0)) (.nd (.lf 25 9 7 2) (.lf 25 8 10 2))))
  (.nd
  (.nd (.nd (.lf 23 16 8 5) (.lf 25 9 7 3)) (.nd (.lf 25 8 8 8) (.lf 22 18 1 0)))
  (.nd (.nd (.lf 22 18 2 0) (.lf 22 18 2 2)) (.nd (.lf 20 20 9 9) (.lf 22 18 3 0))))))))

private def cbChunk_63 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 18 3 2) (.lf 25 4 13 6)) (.nd (.lf 25 8 9 7) (.lf 25 5 12 8)))
  (.nd (.nd (.lf 22 18 3 3) (.lf 22 18 4 0)) (.nd (.lf 25 5 13 4) (.lf 22 18 4 2))))
  (.nd
  (.nd (.nd (.lf 23 16 9 0) (.lf 23 16 9 2)) (.nd (.lf 22 18 4 3) (.lf 25 8 10 5)))
  (.nd (.nd (.lf 23 16 9 3) (.lf 23 15 13 9)) (.nd (.lf 23 14 16 9) (.lf 22 18 5 0)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 22 18 4 4) (.lf 22 18 5 2)) (.nd (.lf 25 9 8 2) (.lf 25 0 13 8)))
  (.nd (.nd (.lf 22 18 5 3) (.lf 25 9 8 3)) (.nd (.lf 25 0 12 10) (.lf 24 13 11 6))))
  (.nd
  (.nd (.nd (.lf 25 3 11 11) (.lf 25 9 7 6)) (.nd (.lf 22 18 5 4) (.lf 25 7 10 9)))
  (.nd (.nd (.lf 25 9 8 4) (.lf 23 16 8 7)) (.nd (.lf 25 8 9 8) (.lf 22 18 6 0))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 22 18 6 2) (.lf 21 18 13 13)) (.nd (.lf 20 20 11 7) (.lf 22 18 6 3)))
  (.nd (.nd (.lf 22 18 5 5) (.lf 21 19 11 1)) (.nd (.lf 25 9 8 5) (.lf 24 14 1 0))))
  (.nd
  (.nd (.nd (.lf 24 14 2 0) (.lf 24 14 2 2)) (.nd (.lf 25 3 14 3) (.lf 24 14 3 0)))
  (.nd (.nd (.lf 24 14 3 2) (.lf 25 8 11 0)) (.nd (.lf 25 9 7 7) (.lf 25 8 10 7)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 14 3 3) (.lf 24 14 4 0)) (.nd (.lf 22 17 14 7) (.lf 24 14 4 2)))
  (.nd (.nd (.lf 22 18 7 0) (.lf 22 18 7 2)) (.nd (.lf 24 14 4 3) (.lf 25 0 13 9))))
  (.nd
  (.nd (.nd (.lf 22 18 7 3) (.lf 23 16 8 8)) (.nd (.lf 25 9 9 3) (.lf 24 14 5 0)))
  (.nd (.nd (.lf 24 14 4 4) (.lf 24 14 5 2)) (.nd (.lf 22 18 7 4) (.lf 23 16 10 4)))))))
  (.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 14 5 3) (.lf 23 16 9 7)) (.nd (.lf 25 8 9 9) (.lf 25 10 1 0)))
  (.nd (.nd (.lf 25 10 2 0) (.lf 25 10 2 1)) (.nd (.lf 25 10 2 2) (.lf 24 10 16 11))))
  (.nd
  (.nd (.nd (.lf 25 10 3 0) (.lf 25 10 3 2)) (.nd (.lf 25 9 8 7) (.lf 24 14 6 0)))
  (.nd (.nd (.lf 25 10 3 3) (.lf 25 0 12 11)) (.nd (.lf 25 10 4 0) (.lf 25 10 4 2)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 24 14 5 5) (.lf 22 18 8 2)) (.nd (.lf 25 10 4 3) (.lf 24 7 16 15)))
  (.nd (.nd (.lf 22 18 8 3) (.lf 24 14 6 4)) (.nd (.lf 25 2 14 7) (.lf 25 4 13 9))))
  (.nd
  (.nd (.nd (.lf 25 10 4 4) (.lf 25 10 5 2)) (.nd (.lf 25 3 12 11) (.lf 22 18 8 4)))
  (.nd (.nd (.lf 25 10 5 3) (.lf 23 16 9 8)) (.nd (.lf 21 19 11 7) (.lf 24 14 6 5))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (.lf 24 14 7 0) (.lf 24 14 7 2)) (.nd (.lf 25 9 10 0) (.lf 25 10 5 4)))
  (.nd (.nd (.lf 24 14 7 3) (.lf 22 18 8 5)) (.nd (.lf 25 9 8 8) (.lf 25 10 6 0))))
  (.nd
  (.nd (.nd (.lf 25 10 6 2) (.lf 25 7 13 0)) (.nd (.lf 24 14 7 4) (.lf 21 19 12 3)))
  (.nd (.nd (.lf 25 10 6 3) (.lf 25 10 5 5)) (.nd (.lf 25 9 9 7) (.lf 24 14 6 6)))))
  (.nd
  (.nd
  (.nd (.nd (.lf 23 16 11 3) (.lf 21 19 12 4)) (.nd (.lf 25 10 6 4) (.lf 25 7 13 4)))
  (.nd (.nd (.lf 22 18 8 6) (.lf 24 14 7 5)) (.nd (.lf 22 17 15 5) (.lf 25 9 10 5))))
  (.nd
  (.nd (.nd (.lf 21 18 17 0) (.lf 22 18 9 3)) (.nd (.lf 21 19 11 8) (.lf 21 19 12 5)))
  (.nd (.nd (.lf 25 10 6 5) (.lf 24 14 8 2)) (.nd (.lf 25 10 7 2) (.lf 22 18 9 4))))))))

private def cubeTree8192 : CubeTree :=
(.nd
  (.nd
  (.nd
  (.nd
  (.nd (.nd (cbChunk_0) (cbChunk_1)) (.nd (cbChunk_2) (cbChunk_3)))
  (.nd (.nd (cbChunk_4) (cbChunk_5)) (.nd (cbChunk_6) (cbChunk_7))))
  (.nd
  (.nd (.nd (cbChunk_8) (cbChunk_9)) (.nd (cbChunk_10) (cbChunk_11)))
  (.nd (.nd (cbChunk_12) (cbChunk_13)) (.nd (cbChunk_14) (cbChunk_15)))))
  (.nd
  (.nd
  (.nd (.nd (cbChunk_16) (cbChunk_17)) (.nd (cbChunk_18) (cbChunk_19)))
  (.nd (.nd (cbChunk_20) (cbChunk_21)) (.nd (cbChunk_22) (cbChunk_23))))
  (.nd
  (.nd (.nd (cbChunk_24) (cbChunk_25)) (.nd (cbChunk_26) (cbChunk_27)))
  (.nd (.nd (cbChunk_28) (cbChunk_29)) (.nd (cbChunk_30) (cbChunk_31))))))
  (.nd
  (.nd
  (.nd
  (.nd (.nd (cbChunk_32) (cbChunk_33)) (.nd (cbChunk_34) (cbChunk_35)))
  (.nd (.nd (cbChunk_36) (cbChunk_37)) (.nd (cbChunk_38) (cbChunk_39))))
  (.nd
  (.nd (.nd (cbChunk_40) (cbChunk_41)) (.nd (cbChunk_42) (cbChunk_43)))
  (.nd (.nd (cbChunk_44) (cbChunk_45)) (.nd (cbChunk_46) (cbChunk_47)))))
  (.nd
  (.nd
  (.nd (.nd (cbChunk_48) (cbChunk_49)) (.nd (cbChunk_50) (cbChunk_51)))
  (.nd (.nd (cbChunk_52) (cbChunk_53)) (.nd (cbChunk_54) (cbChunk_55))))
  (.nd
  (.nd (.nd (cbChunk_56) (cbChunk_57)) (.nd (cbChunk_58) (cbChunk_59)))
  (.nd (.nd (cbChunk_60) (cbChunk_61)) (.nd (cbChunk_62) (cbChunk_63)))))))

private theorem cert_cubes_8192 : checkCubeTree 13 181 cubeTree8192 = true := by decide +kernel

theorem OMA.solution : OMA.R_mo_389960_R1_H2_R1.H1 := by
  intro n hn180 hn_top
  have hi : n - 181 < 2 ^ 13 := by omega
  have h := checkCubeTree_sound 13 181 cubeTree8192 cert_cubes_8192 (n - 181) hi
  have hidx : 181 + (n - 181) = n := by omega
  rwa [hidx] at h
