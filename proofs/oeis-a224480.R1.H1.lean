import OMAReductions.R_oeis_a224480_R1

-- Step oeis-a224480.R1.H1: hypothesis H1 of reduction oeis-a224480.R1
-- Credit: @EN1AK
-- Kernel-certified Rabin verifier adapted from the accepted oeis-a224418 checker.

namespace OMA_oeis_a224480_R1_H1

open Finset Polynomial
open OMA.S_oeis_a224480

private def primeCoeffList : List ℕ := [1,
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
  31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def a (k : ℕ) : ℕ := primeCoeffList.getD k 0

private def PrimeCert (i p : ℕ) : Prop := Nat.count Nat.Prime p = i ∧ Nat.nth Nat.Prime i = p

private lemma nth_prime_of_count {p i : ℕ} (hp : p.Prime)
    (hc : Nat.count Nat.Prime p = i) : Nat.nth Nat.Prime i = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma count_shifted_segment {r d : ℕ} (hd : 0 < d) (hr : r.Prime)
    (hgap : ∀ m, r < m → m < r + d → ¬ m.Prime) :
    Nat.count (fun k => Nat.Prime (r + k)) d = 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst d
      simp [Nat.count_one, hr]
    · rw [Nat.count_succ, ih (by omega) (fun m hrm hm => hgap m hrm (by omega)),
        if_neg (hgap (r + d) (by omega) (by omega))]

private lemma PrimeCert.next {i r p : ℕ} (h : PrimeCert i r)
    (hr : r.Prime) (hp : p.Prime) (hrp : r < p)
    (hgap : ∀ m, r < m → m < p → ¬ m.Prime) : PrimeCert (i + 1) p := by
  have hseg : Nat.count (fun k => Nat.Prime (r + k)) (p - r) = 1 :=
    count_shifted_segment (by omega) hr (fun m hrm hm => hgap m hrm (by omega))
  have hc : Nat.count Nat.Prime p = i + 1 := by
    rw [show p = r + (p - r) by omega, Nat.count_add, h.1, hseg]
  exact ⟨hc, nth_prime_of_count hp hc⟩

private lemma cert_0 : PrimeCert 0 2 := ⟨by decide +kernel, Nat.nth_prime_zero_eq_two⟩

private lemma cert_1 : PrimeCert 1 3 :=
  cert_0.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_2 : PrimeCert 2 5 :=
  cert_1.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_3 : PrimeCert 3 7 :=
  cert_2.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_4 : PrimeCert 4 11 :=
  cert_3.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_5 : PrimeCert 5 13 :=
  cert_4.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_6 : PrimeCert 6 17 :=
  cert_5.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_7 : PrimeCert 7 19 :=
  cert_6.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_8 : PrimeCert 8 23 :=
  cert_7.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_9 : PrimeCert 9 29 :=
  cert_8.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_10 : PrimeCert 10 31 :=
  cert_9.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_11 : PrimeCert 11 37 :=
  cert_10.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_12 : PrimeCert 12 41 :=
  cert_11.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_13 : PrimeCert 13 43 :=
  cert_12.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_14 : PrimeCert 14 47 :=
  cert_13.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_15 : PrimeCert 15 53 :=
  cert_14.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_16 : PrimeCert 16 59 :=
  cert_15.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_17 : PrimeCert 17 61 :=
  cert_16.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_18 : PrimeCert 18 67 :=
  cert_17.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_19 : PrimeCert 19 71 :=
  cert_18.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_20 : PrimeCert 20 73 :=
  cert_19.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_21 : PrimeCert 21 79 :=
  cert_20.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_22 : PrimeCert 22 83 :=
  cert_21.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_23 : PrimeCert 23 89 :=
  cert_22.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_24 : PrimeCert 24 97 :=
  cert_23.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_25 : PrimeCert 25 101 :=
  cert_24.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_26 : PrimeCert 26 103 :=
  cert_25.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_27 : PrimeCert 27 107 :=
  cert_26.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_28 : PrimeCert 28 109 :=
  cert_27.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_29 : PrimeCert 29 113 :=
  cert_28.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_30 : PrimeCert 30 127 :=
  cert_29.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_31 : PrimeCert 31 131 :=
  cert_30.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_32 : PrimeCert 32 137 :=
  cert_31.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_33 : PrimeCert 33 139 :=
  cert_32.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_34 : PrimeCert 34 149 :=
  cert_33.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_35 : PrimeCert 35 151 :=
  cert_34.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_36 : PrimeCert 36 157 :=
  cert_35.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_37 : PrimeCert 37 163 :=
  cert_36.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_38 : PrimeCert 38 167 :=
  cert_37.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_39 : PrimeCert 39 173 :=
  cert_38.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_40 : PrimeCert 40 179 :=
  cert_39.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_41 : PrimeCert 41 181 :=
  cert_40.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_42 : PrimeCert 42 191 :=
  cert_41.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_43 : PrimeCert 43 193 :=
  cert_42.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_44 : PrimeCert 44 197 :=
  cert_43.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_45 : PrimeCert 45 199 :=
  cert_44.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_46 : PrimeCert 46 211 :=
  cert_45.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_47 : PrimeCert 47 223 :=
  cert_46.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_48 : PrimeCert 48 227 :=
  cert_47.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_49 : PrimeCert 49 229 :=
  cert_48.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_50 : PrimeCert 50 233 :=
  cert_49.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_51 : PrimeCert 51 239 :=
  cert_50.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_52 : PrimeCert 52 241 :=
  cert_51.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_53 : PrimeCert 53 251 :=
  cert_52.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_54 : PrimeCert 54 257 :=
  cert_53.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_55 : PrimeCert 55 263 :=
  cert_54.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_56 : PrimeCert 56 269 :=
  cert_55.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_57 : PrimeCert 57 271 :=
  cert_56.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_58 : PrimeCert 58 277 :=
  cert_57.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_59 : PrimeCert 59 281 :=
  cert_58.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_60 : PrimeCert 60 283 :=
  cert_59.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_61 : PrimeCert 61 293 :=
  cert_60.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_62 : PrimeCert 62 307 :=
  cert_61.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_63 : PrimeCert 63 311 :=
  cert_62.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_64 : PrimeCert 64 313 :=
  cert_63.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_65 : PrimeCert 65 317 :=
  cert_64.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_66 : PrimeCert 66 331 :=
  cert_65.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_67 : PrimeCert 67 337 :=
  cert_66.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_68 : PrimeCert 68 347 :=
  cert_67.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_69 : PrimeCert 69 349 :=
  cert_68.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_70 : PrimeCert 70 353 :=
  cert_69.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_71 : PrimeCert 71 359 :=
  cert_70.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_72 : PrimeCert 72 367 :=
  cert_71.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_73 : PrimeCert 73 373 :=
  cert_72.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_74 : PrimeCert 74 379 :=
  cert_73.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_75 : PrimeCert 75 383 :=
  cert_74.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_76 : PrimeCert 76 389 :=
  cert_75.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_77 : PrimeCert 77 397 :=
  cert_76.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_78 : PrimeCert 78 401 :=
  cert_77.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_79 : PrimeCert 79 409 :=
  cert_78.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_80 : PrimeCert 80 419 :=
  cert_79.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_81 : PrimeCert 81 421 :=
  cert_80.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_82 : PrimeCert 82 431 :=
  cert_81.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_83 : PrimeCert 83 433 :=
  cert_82.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_84 : PrimeCert 84 439 :=
  cert_83.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_85 : PrimeCert 85 443 :=
  cert_84.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_86 : PrimeCert 86 449 :=
  cert_85.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_87 : PrimeCert 87 457 :=
  cert_86.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_88 : PrimeCert 88 461 :=
  cert_87.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_89 : PrimeCert 89 463 :=
  cert_88.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_90 : PrimeCert 90 467 :=
  cert_89.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_91 : PrimeCert 91 479 :=
  cert_90.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_92 : PrimeCert 92 487 :=
  cert_91.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_93 : PrimeCert 93 491 :=
  cert_92.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_94 : PrimeCert 94 499 :=
  cert_93.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_95 : PrimeCert 95 503 :=
  cert_94.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_96 : PrimeCert 96 509 :=
  cert_95.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_97 : PrimeCert 97 521 :=
  cert_96.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_98 : PrimeCert 98 523 :=
  cert_97.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma cert_99 : PrimeCert 99 541 :=
  cert_98.next (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro m hrm hmp; interval_cases m <;> decide +kernel)

private lemma a_zero : a 0 = 1 := by decide

private lemma a_eq_prime (k : ℕ) (hk : 1 ≤ k) (hk100 : k ≤ 100) :
    a k = Nat.nth Nat.Prime (k - 1) := by
  interval_cases k
  · simpa [a, primeCoeffList] using cert_0.2.symm
  · simpa [a, primeCoeffList] using cert_1.2.symm
  · simpa [a, primeCoeffList] using cert_2.2.symm
  · simpa [a, primeCoeffList] using cert_3.2.symm
  · simpa [a, primeCoeffList] using cert_4.2.symm
  · simpa [a, primeCoeffList] using cert_5.2.symm
  · simpa [a, primeCoeffList] using cert_6.2.symm
  · simpa [a, primeCoeffList] using cert_7.2.symm
  · simpa [a, primeCoeffList] using cert_8.2.symm
  · simpa [a, primeCoeffList] using cert_9.2.symm
  · simpa [a, primeCoeffList] using cert_10.2.symm
  · simpa [a, primeCoeffList] using cert_11.2.symm
  · simpa [a, primeCoeffList] using cert_12.2.symm
  · simpa [a, primeCoeffList] using cert_13.2.symm
  · simpa [a, primeCoeffList] using cert_14.2.symm
  · simpa [a, primeCoeffList] using cert_15.2.symm
  · simpa [a, primeCoeffList] using cert_16.2.symm
  · simpa [a, primeCoeffList] using cert_17.2.symm
  · simpa [a, primeCoeffList] using cert_18.2.symm
  · simpa [a, primeCoeffList] using cert_19.2.symm
  · simpa [a, primeCoeffList] using cert_20.2.symm
  · simpa [a, primeCoeffList] using cert_21.2.symm
  · simpa [a, primeCoeffList] using cert_22.2.symm
  · simpa [a, primeCoeffList] using cert_23.2.symm
  · simpa [a, primeCoeffList] using cert_24.2.symm
  · simpa [a, primeCoeffList] using cert_25.2.symm
  · simpa [a, primeCoeffList] using cert_26.2.symm
  · simpa [a, primeCoeffList] using cert_27.2.symm
  · simpa [a, primeCoeffList] using cert_28.2.symm
  · simpa [a, primeCoeffList] using cert_29.2.symm
  · simpa [a, primeCoeffList] using cert_30.2.symm
  · simpa [a, primeCoeffList] using cert_31.2.symm
  · simpa [a, primeCoeffList] using cert_32.2.symm
  · simpa [a, primeCoeffList] using cert_33.2.symm
  · simpa [a, primeCoeffList] using cert_34.2.symm
  · simpa [a, primeCoeffList] using cert_35.2.symm
  · simpa [a, primeCoeffList] using cert_36.2.symm
  · simpa [a, primeCoeffList] using cert_37.2.symm
  · simpa [a, primeCoeffList] using cert_38.2.symm
  · simpa [a, primeCoeffList] using cert_39.2.symm
  · simpa [a, primeCoeffList] using cert_40.2.symm
  · simpa [a, primeCoeffList] using cert_41.2.symm
  · simpa [a, primeCoeffList] using cert_42.2.symm
  · simpa [a, primeCoeffList] using cert_43.2.symm
  · simpa [a, primeCoeffList] using cert_44.2.symm
  · simpa [a, primeCoeffList] using cert_45.2.symm
  · simpa [a, primeCoeffList] using cert_46.2.symm
  · simpa [a, primeCoeffList] using cert_47.2.symm
  · simpa [a, primeCoeffList] using cert_48.2.symm
  · simpa [a, primeCoeffList] using cert_49.2.symm
  · simpa [a, primeCoeffList] using cert_50.2.symm
  · simpa [a, primeCoeffList] using cert_51.2.symm
  · simpa [a, primeCoeffList] using cert_52.2.symm
  · simpa [a, primeCoeffList] using cert_53.2.symm
  · simpa [a, primeCoeffList] using cert_54.2.symm
  · simpa [a, primeCoeffList] using cert_55.2.symm
  · simpa [a, primeCoeffList] using cert_56.2.symm
  · simpa [a, primeCoeffList] using cert_57.2.symm
  · simpa [a, primeCoeffList] using cert_58.2.symm
  · simpa [a, primeCoeffList] using cert_59.2.symm
  · simpa [a, primeCoeffList] using cert_60.2.symm
  · simpa [a, primeCoeffList] using cert_61.2.symm
  · simpa [a, primeCoeffList] using cert_62.2.symm
  · simpa [a, primeCoeffList] using cert_63.2.symm
  · simpa [a, primeCoeffList] using cert_64.2.symm
  · simpa [a, primeCoeffList] using cert_65.2.symm
  · simpa [a, primeCoeffList] using cert_66.2.symm
  · simpa [a, primeCoeffList] using cert_67.2.symm
  · simpa [a, primeCoeffList] using cert_68.2.symm
  · simpa [a, primeCoeffList] using cert_69.2.symm
  · simpa [a, primeCoeffList] using cert_70.2.symm
  · simpa [a, primeCoeffList] using cert_71.2.symm
  · simpa [a, primeCoeffList] using cert_72.2.symm
  · simpa [a, primeCoeffList] using cert_73.2.symm
  · simpa [a, primeCoeffList] using cert_74.2.symm
  · simpa [a, primeCoeffList] using cert_75.2.symm
  · simpa [a, primeCoeffList] using cert_76.2.symm
  · simpa [a, primeCoeffList] using cert_77.2.symm
  · simpa [a, primeCoeffList] using cert_78.2.symm
  · simpa [a, primeCoeffList] using cert_79.2.symm
  · simpa [a, primeCoeffList] using cert_80.2.symm
  · simpa [a, primeCoeffList] using cert_81.2.symm
  · simpa [a, primeCoeffList] using cert_82.2.symm
  · simpa [a, primeCoeffList] using cert_83.2.symm
  · simpa [a, primeCoeffList] using cert_84.2.symm
  · simpa [a, primeCoeffList] using cert_85.2.symm
  · simpa [a, primeCoeffList] using cert_86.2.symm
  · simpa [a, primeCoeffList] using cert_87.2.symm
  · simpa [a, primeCoeffList] using cert_88.2.symm
  · simpa [a, primeCoeffList] using cert_89.2.symm
  · simpa [a, primeCoeffList] using cert_90.2.symm
  · simpa [a, primeCoeffList] using cert_91.2.symm
  · simpa [a, primeCoeffList] using cert_92.2.symm
  · simpa [a, primeCoeffList] using cert_93.2.symm
  · simpa [a, primeCoeffList] using cert_94.2.symm
  · simpa [a, primeCoeffList] using cert_95.2.symm
  · simpa [a, primeCoeffList] using cert_96.2.symm
  · simpa [a, primeCoeffList] using cert_97.2.symm
  · simpa [a, primeCoeffList] using cert_98.2.symm
  · simpa [a, primeCoeffList] using cert_99.2.symm

private lemma map_P_eq (n q : ℕ) (hn : 1 ≤ n) (hn100 : n ≤ 100) :
    (P n).map (Int.castRingHom (ZMod q)) =
      ∑ k ∈ Finset.range (n + 1), C (a k : ZMod q) * X ^ (n - k) := by
  classical
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  simp only [P, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C]
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, a_zero, Nat.cast_one, map_one, one_mul]
  conv_rhs => rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [show 1 + k = k + 1 by omega, show n - (k + 1) = n - (1 + k) by omega]
  congr 2
  rw [a_eq_prime (k + 1) (by omega) (by omega)]
  simp


private def powNatGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with
        | true => acc * b
        | false => acc
      powNatGo fuel (b * b) (e / 2) acc'

private def pow2 (e : ℕ) : ℕ := powNatGo 25 2 e 1

private lemma powNatGo_eq : ∀ fuel b e acc : ℕ,
    e < 2 ^ fuel → powNatGo fuel b e acc = acc * b ^ e
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powNatGo]
  | fuel + 1, b, e, acc, he => by
    unfold powNatGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        omega
      rw [powNatGo_eq fuel (b * b) (e / 2) _ he2]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have hr : e % 2 < 2 := Nat.mod_lt e (by decide)
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [show b * b = b ^ 2 by ring, ← pow_mul]
      rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h | h
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma pow2_eq (e : ℕ) (he : e < 2 ^ 25) : pow2 e = 2 ^ e := by
  unfold pow2
  rw [powNatGo_eq 25 2 e 1 he, one_mul]

private def Packed (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ n ∈ Finset.range N, f n * 2 ^ (W * n) ∧ ∀ n < N, f n < 2 ^ W

private lemma sum_lt_pow_of_lt (W : ℕ) (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, f i < 2 ^ W) → ∑ i ∈ Finset.range k, f i * 2 ^ (W * i) < 2 ^ (W * k)
  | 0, _ => by simp
  | k + 1, hf => by
    rw [Finset.sum_range_succ]
    have ih := sum_lt_pow_of_lt W f k (fun i hi => hf i (by omega))
    have hk : f k ≤ 2 ^ W - 1 := Nat.le_sub_one_of_lt (hf k (by omega))
    have hmul : f k * 2 ^ (W * k) ≤ (2 ^ W - 1) * 2 ^ (W * k) := Nat.mul_le_mul_right _ hk
    have hpow : 2 ^ (W * (k + 1)) = 2 ^ W * 2 ^ (W * k) := by
      rw [← pow_add, show W * (k + 1) = W + W * k by ring]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
    have hsub : (2 ^ W - 1) * 2 ^ (W * k) + 2 ^ (W * k) = 2 ^ W * 2 ^ (W * k) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma packed_lane_div (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (n : ℕ) (hn : n < N) :
    (V / 2 ^ (W * n)) % 2 ^ W = f n := by
  rcases hP with ⟨rfl, hlt⟩
  have hsplit : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) =
      (∑ i ∈ Finset.range n, f i * 2 ^ (W * i)) +
      (f n * 2 ^ (W * n) +
       (∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)) * 2 ^ (W * (n + 1))) := by
    have hN : N = n + 1 + (N - (n + 1)) := by omega
    conv_lhs => rw [hN, Finset.sum_range_add, Finset.sum_range_succ]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, show W * (n + 1 + j) = W * j + W * (n + 1) by ring]
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)
  set hi := ∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)
  have hlo : lo < 2 ^ (W * n) := sum_lt_pow_of_lt W f n (fun i hi' => hlt i (by omega))
  have hpos : 0 < 2 ^ (W * n) := Nat.pow_pos (by decide)
  have hpow1 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
    rw [← pow_add, show W * (n + 1) = W + W * n by ring]
  have hcomb : f n * 2 ^ (W * n) + hi * 2 ^ (W * (n + 1)) = (f n + hi * 2 ^ W) * 2 ^ (W * n) := by
    rw [hpow1]; ring
  rw [hcomb, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt n hn)]

private lemma packed_add_shift (W N s : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (hs : 1 ≤ s)
    (hbnd : ∀ n < N, f n + (if s ≤ n then f (n - s) else 0) < 2 ^ W) :
    Packed W N (fun n => f n + if s ≤ n then f (n - s) else 0)
      ((V + V * 2 ^ (W * s)) % 2 ^ (W * N)) := by
  refine ⟨?_, hbnd⟩
  rcases hP with ⟨rfl, _⟩
  set f' : ℕ → ℕ := fun n => f n + if s ≤ n then f (n - s) else 0
  have hmain : (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) +
      (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) * 2 ^ (W * s) =
      (∑ n ∈ Finset.range N, f' n * 2 ^ (W * n)) +
      (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
    rw [Finset.sum_mul]
    have hmul : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) * 2 ^ (W * s) =
        ∑ i ∈ Finset.range N, f i * 2 ^ (W * (i + s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, show W * (i + s) = W * i + W * s by ring]
    rw [hmul]
    have hcut : Finset.range N = Finset.range (N - s) ∪ Finset.Ico (N - s) N := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - s)) (Finset.Ico (N - s) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
    conv_lhs => arg 2; rw [hcut, Finset.sum_union hdisj]
    have hhigh : ∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s)) =
        (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [mul_assoc, ← pow_add, show W * (j + s) = W * (j + s - N) + W * N by
        have : j + s - N + N = j + s := by omega
        calc W * (j + s) = W * (j + s - N + N) := by rw [this]
          _ = W * (j + s - N) + W * N := Nat.mul_add _ _ _]
    rw [hhigh, ← add_assoc]
    congr 1
    have hlow' : ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) =
        ∑ n ∈ Finset.range N, (if s ≤ n then f (n - s) else 0) * 2 ^ (W * n) := by
      have hIco : ∑ n ∈ Finset.Ico s N, f (n - s) * 2 ^ (W * n) =
          ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) := by
        refine Finset.sum_nbij' (fun n => n - s) (fun i => i + s) ?_ ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn; omega
        · intro i _; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn
          have : n - s + s = n := by omega
          rw [this]
      rw [← hIco]
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hlow', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f']
    ring
  rw [hmain, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sum_lt_pow_of_lt W f' N hbnd)]

private lemma land_two_pow_sub_one (x k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (x &&& (2 ^ k - 1)).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]


private lemma a_le (k : ℕ) : a k ≤ 541 := by
  unfold a
  by_cases hk : k < primeCoeffList.length
  · rw [List.getD_eq_getElem _ _ hk]
    have hall : ∀ x ∈ primeCoeffList, x ≤ 541 := by decide +kernel
    exact hall _ (List.get_mem primeCoeffList ⟨k, hk⟩)
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

private def P400 : ℕ := ∑ n ∈ Finset.range 401, a n * 2 ^ (403 * n)

private def P400_LIT : ℕ := 174591269777352896449872737394543018827248592690903974607518844229167663976051060773584370423394183907872179844678046720882520471057523296657492847372540829887321705446792695263011978871935937170295850444315131331983086017068154984891320709153650763531277678134268159441759731764667223392745687520679180452940645378935550864524063248956621935610682853056860091872332336701941951009673085891034118326321227528038930787093468231568518183090122800490030603385358997113789804102436699028506147495872729376443560027731922530836255357806326612580924496095125834805485138815924951240938688067834655718323075437319015699252803638506818258852685409367389958875372591427334706883616395167733830456536714249459313987704041713528241848842380544481805408636368393947017707005598833969589326458332395738408407484599260838869501690997034327632803629896710205909600890476908114985049083492276192531262503643165778585519980413473902652874272373728353127619717799247430451066701887155631102569648740309378083520777066182918651393709621042511355756119808778524665611253059300556603105557998151926991056215887793997747138533046099178856361858921300458986806032435918036518711200814215160496748391510723274477453469600628757311331988627276913645830629228762374680439099404060391278964925011781094690167369073408655880519114041611309526251506594559312597911126571968887488861582097234820826816511942348915180903944996367795215645841554784788413042091306248218289966157997218732977324742460110614482006090012810565621004437477121040975926091430589763565032631324468905894611634456069729939199293782958195076071321732883137822174557069566688283197279419485790517220893260402293385313348469383076328636831626469449596605674446429113972237247599101037322929746360846966023539246119272247360844644467311277557996965967157872001072747164884528096593535485879283355548406336698489426843586341913627403972405832548359504098563674231381054731645776614123565898534709072134612818795723670841151556743366394567131977749156695125595564230006191105980835007785634278694366887256608779388606056075170839659155541446187749727459906830358123844768048520622656075442972599703310298987128348840015145078284026657385485723202130553931525687591893312676038694120796567204724065455284768191171980886097203392620436803470757774408582073575404550630212087320374009902038535595844855006296435062870028544954960972311927643870024132736676054838829864284301879134713208020554302566383043551969578785373444389227200458399837587949937807673988010246031734959274138169616311228700483701609048947262465964448388290287086600682097169287695136087355748457044911084060932147566902496065934339873402772850100816813420277527617639665151255330247102134553676872329791322736570061246834673906739132989767719626294301577950814911055899364334342701391945446605643553021532903176526885865656254490847662900913937359314986403444206356288030252330136844654313534389742224226437738728492929440459159531220477977659162901763148134687905079210388072449680703631581610271616050198826441427176283392472659930722466886347953111241975089298858685268512150869624008372517308737423429211856415856526968000991917696870962704046914224482417355148150902994206037125362058657447766208108414664376362099127196405018978908763838996735722086403776838605713084894954710720841546972918183633557467922340005521650626735404019314638326300961225441893185538918667729156191313704052580291600977686273144682952741314866023037469181222133937229755510137042716952993600730798024312793347543163643470618731258433621031448079147221506315007731584304088264774094913106754817530463752989991984262795994208805937782373982781400243626088189002882000851843877978369516936866146407280421102516014248249576055284574620021963684071501322702113757257491590221295032286031807045740018357599309856081916356884564750046363033667521999527106215130343346514842484135162749585618833833015552491863500665355790385970412133512898066220781004589564374682940212513169485073689488295689958113032403867203735414849984095315263299770722732632497538593243280544734307482714692234668852506246030489514897100315302349743103103158705950567350175914128436594342567160089058838134274468931940626945260442648546852896065025008916780957991239807337523213872362719245677616624383621292187854821387511607921048414526564834653975439884155601425512879658067101310587853928402510792123660661152226644881724193267628050550704329143742457408826943694276932391355585254872972866056634034215220905820695701589259817342176215758645217254511626812172402385620816244315002660728109119900598112821691430495677222675750444938536477579612197423458698979592655106313031191266271927170918008474748725307897838626454682999043553313747368337975770234471883870491821337142613933446095928280694494360061242523527560422871895091201717572738372930356488803981730203515040235585680388213755243307228396524362068451504010891221848614005566620286996112585605136988961815893791040848645782148578490444869025563374363793401181377528936861747072219026611252792758400882895729593611713832938196979709947177766059658318018670815243765320457101718047310908339989755271532798483852153512611409173445814466830062535479117395628337464764919702183596369709012589579814094596658940641954787541267618091840847750506870352155022577677828973807313668131366155979274287922939406101803080936213066388440567181181532600558634045810347613080073908015013926845334450710985207739154575499482210735443722357720263516905726160148200620065904634949987529609679062445423570024535431040293879375100146409793912080634304255642826643118812913469899021993599993021215525299880172357689619941011048547312872338461769334235665161718153023254320090085231951621419607497327867878052973851229592419921937323749414114605122571412208554042885722473357956551922312512223904114756087947061380452521431597708818179177186099677326075650853144554488343296151160044089398551106273844564630461298088493030038951600145001190687797466634384430737445541917277684972456353072866637357588886097715877753652320935658477845598510662030918072415644623541159353134134965849900545169841564940729656316051456517048365044820758311330082045063042504358825627263142666687314504661341484528844753938031881000767461237410863884767621908953140076828878110646388764581788860374982450601809660020500583846555393157446773567349064950969811996796301498083113778310391398397493105640462860692859297369291700905628709154972186451220894330670715595927664822110599201675960953762381219881386315221693277726235651726663499833337099886390395825231292717172694516620457791938510971198716627357714035466318143783074599214025440000519770503094365601893471895095098566652060617119273130970169783899899606997852486150641977047758284233856656721836967892696388929525247232622913842550675581733520814558686213286384347578167587707334906763406029988205407206046706059835927877369480115849984515905086032307228954200700900646244007050600765237535292995816079751729198017519560009368152529867227693996218453909520684245854332873278347634595992275747046693380657123501594715093260869893387475112092024634654024230302165927570057162125225186830108131040434473188562881673189411063074930953032619017368276654584815589231981830949219930233745683828952102318539900237515774021103290571232015050916586497593372575166628404134827361221930715582574807152045694024216640538444663008712113490414785524386193311224673761659417251364056271232240398329666657608224682131052726861282654871047406961599937515248955475531541055896503370554093495007635717562197828658066653689617550535479709337585486666185784412447185172248490292806748598481166244363715091855771839526016562800245423001857476326973950799716710643796880681741182131752684540379126062914307539015303892867216170400157279307176802934186937907439951182875228094988096781077266794386632960822815820621230274296656615795687748728716203080364063878141353399596168743092879361842872534159302294951950108786748850796388982993734658677090451280574293726850579017832429606651834153381108911804255994151246896514167813042618284878827156193894118553215906474037349896968498922169429721049898940574278582523523606569445171213063938232949859439429362425790852100665174987818049986263932693855014875171230068515131068869070541039876299828115880214986652206011975905440092480307128166560235050728652838513976151041143155209433229995996188714262106429767703364908254505091966403666142818148644274205716981039965239895610686326816466161877870868838779653143690076431526718064870717708601551054916679628357179803952648020399334346170183990302125486909664788866133536393222448076209052463952146053992813391898697283011844056427862124913730048020926701541800569884195652292932270726453052000205399399530267995085130664087431686882066594174489278919370975105021021008434578062745732632482520121646923853875085386978423807275955144313374125750561011485265714883878561543189455755869083541784192336050734014962016041449300169926306880391552294443268196552400232183881831119002080659941652676772941594107530801690663485566658450377505516262856495721228364310082340262229093406659992665443886995943002459515442057416876912984810694854979975149619017291543432265450195770751394620639318287589617767095415012840747721872814924299472106797022137785353436898451862987036871356888877004826533224271871654649599597123462097878278044806138533896322365267994342348299027630174200777466218016165698719651400350231235363693116274030244262406702886550755421882221409999810352998477389791150601141804543268255481612428657544631261595182712305385980741565015050960020948842211928550358619137812648936251093598703822459637334201349855336226999060784699851950874274384393922124824801835997895652852955311652415386396344420673280627274381413496915315858826563996897216375838550798101420620137245376409750599181339988708851593209157685938035228785222971600221163359341387009315316388114730355907768016563468745189053981132409107895370562695259775662514317679552509039219986893387696456108993021534868405393633037489290332936370432191063834218080302320590726099379111751153791621451505103357177291493059810616378831685029969190134913550709790256014540266942846997705038006806422560613961448101133558144328987493777332938180210260633387191728702689780304113571838360512893784937235921429941238514612088711525257567767811537551842386908947128132115057883929546896972721436331612052384462859203641442832307868738851590258542498397378543688213017674198662798057441197810250876993572608473655620814487705957102249934226864229541867184390529482450754713795679405452509614072874558255625990455671860321789444116891825548784036823725148570928996699369470758591693308171448505646229663794572826728620092267251437265446987462263372352788588974371335283094578126949137493327171516606602286691489993073100196762102544684440004774903658302855271887199625351547478837066060888943090805327681170861468818504136242359323340004252391846940992519295613252855814875576213427896997107735568198798283284678934845827203151389422832055634689823741450795146165501995401297307255515598273475829401916909262634871606965767118563953536356793667698646952495964936950816192038539478299929220312487184848883727856952770843499615388215279194646901713381374484140437304378246988829267851738299478633024672663905796789881712544180701727356149393126925948672907441490640104602811377010194199364731876853480331507652569676812522630350014498630568400379213553599219952393064546185639742516613281918860622093395061151356656237959230093958974339201270994944067623115645032794808348712927393390632515319962957207077759372467591465762606322147229839410509444448880438870511581201868907351514669100943897425910881992873888739950394692134352304099081027325008388679541692074473385811158538077378864868094562620648755432583291137135169040874609552898141513711831694463265797597138758470321213008728616758356401648256543352918233377411018378401510733703282093717834450420876782285391075706401234109526295598943221469796071150020475219926638044295174561099360638021928431828994473282741529422280804326601744892109778190404218880385027861882247386327929974745923691819847029668893103384258216737112065

private def P400_eq_lit : PLift (P400 = P400_LIT) := ⟨by decide +kernel⟩

private lemma P400_packed : Packed 403 401 a P400 := by
  refine ⟨rfl, fun n hn => ?_⟩
  exact lt_of_le_of_lt (a_le n) (by decide)

private theorem irreducible_of_frobenius_tests {q n : ℕ} (hq : q.Prime) {f : (ZMod q)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = n) (hpos : 0 < n)
    (hfull : f ∣ X ^ (q ^ n) - X)
    (htest : ∀ r : ℕ, r.Prime → r ∣ n →
      IsCoprime f (X ^ (q ^ (n / r)) - X)) : Irreducible f := by
  subst n
  let : Fact q.Prime := ⟨hq⟩
  rcases irreducible_or_factor (not_isUnit_of_natDegree_pos f hpos) with
    hirr | ⟨a, b, ha, hb, hab⟩
  · exact hirr
  · exfalso
    have ha0 : a ≠ 0 := by
      intro he
      exact hf.ne_zero (by simp [hab, he])
    have hb0 : b ≠ 0 := by
      intro he
      exact hf.ne_zero (by simp [hab, he])
    have hba : b ∣ f := ⟨a, by rw [hab, mul_comm]⟩
    have hbpos := natDegree_pos_of_not_isUnit_of_dvd_monic hf hb hba
    obtain ⟨g, hg, hga⟩ := WfDvdMonoid.exists_irreducible_factor ha ha0
    have hgf : g ∣ f := hga.trans ⟨b, hab⟩
    have hlt : g.natDegree < f.natDegree := by
      have hle := natDegree_le_of_dvd hga ha0
      rw [hab, natDegree_mul ha0 hb0]
      omega
    have hd := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      (by simpa [Nat.card_zmod] using hgf.trans hfull)
    obtain ⟨m, hm⟩ := hd
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp at hm
      omega
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hrd : r ∣ f.natDegree := by
      rw [hm, mul_comm]
      exact hrm.mul_right _
    have hgdiv : g.natDegree ∣ f.natDegree / r := by
      apply (Nat.dvd_div_iff_mul_dvd hrd).2
      rw [hm, mul_comm r]
      exact Nat.mul_dvd_mul_left _ hrm
    have hsmall := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 hgdiv
    exact hg.not_isUnit ((htest r hr hrd).isUnit_of_dvd' hgf
      (by simpa [Nat.card_zmod] using hsmall))


/-! ### Part 2: 80-bit SWAR-GMP Polynomial Encoding & Soundness -/

private def lane80 (V i : ℕ) : ℕ := (V >>> (80 * i)) % 2 ^ 80

private noncomputable def decode (q m V : ℕ) : (ZMod q)[X] :=
  ∑ i ∈ Finset.range m, C ((lane80 V i : ℕ) : ZMod q) * X ^ i

private def Valid (B m V : ℕ) : Prop :=
  V < 2 ^ (80 * m) ∧ ∀ i < m, lane80 V i < B

private lemma lane80_eq_div (V i : ℕ) : lane80 V i = (V / 2 ^ (80 * i)) % 2 ^ 80 := by
  simp [lane80, Nat.shiftRight_eq_div_pow]

private lemma lane80_lt (V i : ℕ) : lane80 V i < 2 ^ 80 := by
  rw [lane80_eq_div]; exact Nat.mod_lt _ (by positivity)

private lemma valid_packed {B m V : ℕ} (hB : B ≤ 2 ^ 80) (hV : Valid B m V) :
    Packed 80 m (lane80 V) V := by
  refine ⟨?_, fun i hi => lt_of_lt_of_le (hV.2 i hi) hB⟩
  have hgen : ∀ k U : ℕ, U < 2 ^ (80 * k) → U = ∑ i ∈ Finset.range k, lane80 U i * 2 ^ (80 * i) := by
    intro k
    induction k with
    | zero =>
      intro U hU
      have : U = 0 := by simpa using hU
      simp [this]
    | succ k ih =>
      intro U hU
      have hdiv : U / 2 ^ 80 < 2 ^ (80 * k) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 80)]
        rw [← pow_add, show 80 * k + 80 = 80 * (k + 1) by ring]
        exact hU
      have hih := ih (U / 2 ^ 80) hdiv
      have hsum_shift : 2 ^ 80 * ∑ i ∈ Finset.range k, lane80 (U / 2 ^ 80) i * 2 ^ (80 * i) =
          ∑ i ∈ Finset.range k, lane80 U (i + 1) * 2 ^ (80 * (i + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hl : lane80 (U / 2 ^ 80) i = lane80 U (i + 1) := by
          rw [lane80_eq_div, lane80_eq_div, Nat.div_div_eq_div_mul, ← pow_add,
            show 80 + 80 * i = 80 * (i + 1) by ring]
        rw [hl, ← mul_assoc, mul_comm (2 ^ 80) (lane80 U (i + 1)), mul_assoc, ← pow_add,
          show 80 + 80 * i = 80 * (i + 1) by ring]
      calc U = 2 ^ 80 * (U / 2 ^ 80) + U % 2 ^ 80 := (Nat.div_add_mod U (2 ^ 80)).symm
        _ = (∑ i ∈ Finset.range k, lane80 U (i + 1) * 2 ^ (80 * (i + 1))) + lane80 U 0 * 2 ^ (80 * 0) := by
            rw [hih, hsum_shift, lane80_eq_div]; simp only [mul_zero, pow_zero, Nat.div_one, mul_one]
        _ = ∑ i ∈ Finset.range (k + 1), lane80 U i * 2 ^ (80 * i) := (Finset.sum_range_succ' (fun i => lane80 U i * 2 ^ (80 * i)) k).symm
  exact hgen m V hV.1

private lemma valid_of_sum {B m : ℕ} (hB : B ≤ 2 ^ 80) (a : ℕ → ℕ) (ha : ∀ i < m, a i < B) :
    let V := ∑ i ∈ Finset.range m, a i * 2 ^ (80 * i)
    Valid B m V ∧ ∀ i < m, lane80 V i = a i := by
  intro V
  have hlt80 : ∀ i < m, a i < 2 ^ 80 := fun i hi => lt_of_lt_of_le (ha i hi) hB
  have hP : Packed 80 m a V := ⟨rfl, hlt80⟩
  have hlane : ∀ i < m, lane80 V i = a i := fun i hi => by
    rw [lane80_eq_div]; exact packed_lane_div 80 m a V hP i hi
  exact ⟨⟨sum_lt_pow_of_lt 80 a m hlt80, fun i hi => by rw [hlane i hi]; exact ha i hi⟩, hlane⟩

private lemma valid_mono {B1 B2 m V : ℕ} (h : B1 ≤ B2) (hV : Valid B1 m V) : Valid B2 m V :=
  ⟨hV.1, fun i hi => lt_of_lt_of_le (hV.2 i hi) h⟩

private lemma valid_weaken_len {B m1 m2 V : ℕ} (hm : m1 ≤ m2) (hB : 0 < B) (hV : Valid B m1 V) :
    Valid B m2 V := by
  refine ⟨lt_of_lt_of_le hV.1 (Nat.pow_le_pow_right (by decide) (by omega)), fun i hi => ?_⟩
  by_cases h1 : i < m1
  · exact hV.2 i h1
  · have hge : 2 ^ (80 * m1) ≤ 2 ^ (80 * i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hV.1 hge)]
    simpa using hB

private lemma decode_weaken_len {q m1 m2 V : ℕ} (hm : m1 ≤ m2) (hV : V < 2 ^ (80 * m1)) :
    decode q m2 V = decode q m1 V := by
  unfold decode
  have hsub : Finset.range m1 ⊆ Finset.range m2 := Finset.range_mono hm
  rw [← Finset.sum_subset hsub]
  intro i hi1 hi2
  simp only [Finset.mem_range] at hi1 hi2
  have hge : 2 ^ (80 * m1) ≤ 2 ^ (80 * i) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hV hge)]
  simp

private lemma testBit_packed (m : ℕ) (a : ℕ → ℕ) (ha : ∀ i < m, a i < 2 ^ 80) :
    ∀ k : ℕ, (∑ i ∈ Finset.range m, a i * 2 ^ (80 * i)).testBit k =
      if k / 80 < m then (a (k / 80)).testBit (k % 80) else false := by
  induction m with
  | zero => intro k; simp
  | succ m ih =>
    intro k
    rw [Finset.sum_range_succ]
    set lo := ∑ i ∈ Finset.range m, a i * 2 ^ (80 * i)
    have hlo : lo < 2 ^ (80 * m) := sum_lt_pow_of_lt 80 a m (fun i hi => ha i (by omega))
    rw [add_comm, mul_comm (a m) (2 ^ (80 * m)), Nat.testBit_two_pow_mul_add (a m) hlo k]
    by_cases hlt : k < 80 * m
    · rw [if_pos hlt]
      have hdiv : k / 80 < m := by omega
      have hdiv1 : k / 80 < m + 1 := by omega
      rw [if_pos hdiv1]
      have hih := ih (fun i hi => ha i (by omega)) k
      rw [if_pos hdiv] at hih
      exact hih
    · rw [if_neg hlt]
      by_cases hdiv : k / 80 = m
      · rw [if_pos (by omega), hdiv]
        congr 1; omega
      · have hgt : m < k / 80 := by omega
        rw [if_neg (by omega)]
        apply Nat.testBit_lt_two_pow
        have h80 : 80 ≤ k - 80 * m := by omega
        exact lt_of_lt_of_le (ha m (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) h80)

private lemma ones_eq_sum (m : ℕ) :
    (2 ^ (80 * m) - 1) / (2 ^ 80 - 1) = ∑ i ∈ Finset.range m, 2 ^ (80 * i) := by
  have hmul : (∑ i ∈ Finset.range m, 2 ^ (80 * i)) * (2 ^ 80 - 1) = 2 ^ (80 * m) - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ 2 ^ (80 * m) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ 80 := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (80 * m) * 2 ^ 80 = 2 ^ (80 * (m + 1)) := by
        rw [← pow_add, show 80 * m + 80 = 80 * (m + 1) by ring]
      rw [Nat.mul_sub_left_distrib, mul_one, hpow]
      omega
  rw [← hmul, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 80 - 1)]

private lemma ones_mul_eq_sum (m d : ℕ) :
    ((2 ^ (80 * m) - 1) / (2 ^ 80 - 1)) * d = ∑ i ∈ Finset.range m, d * 2 ^ (80 * i) := by
  rw [ones_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma valid_add {B1 B2 m A B : ℕ} (hB : B1 + B2 ≤ 2 ^ 80)
    (hA : Valid B1 m A) (hB' : Valid B2 m B) :
    Valid (B1 + B2) m (A + B) ∧ ∀ i < m, lane80 (A + B) i = lane80 A i + lane80 B i := by
  have hPA := (valid_packed (by omega) hA).1
  have hPB := (valid_packed (by omega) hB').1
  have hsum : A + B = ∑ i ∈ Finset.range m, (lane80 A i + lane80 B i) * 2 ^ (80 * i) := by
    conv_lhs => rw [hPA, hPB]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact valid_of_sum hB (fun i => lane80 A i + lane80 B i) (fun i hi => by
    have := hA.2 i hi; have := hB'.2 i hi; omega)

private lemma decode_add {q B1 B2 m A B : ℕ} (hB : B1 + B2 ≤ 2 ^ 80)
    (hA : Valid B1 m A) (hB' : Valid B2 m B) :
    decode q m (A + B) = decode q m A + decode q m B := by
  have h := (valid_add hB hA hB').2
  unfold decode
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi), Nat.cast_add, map_add]
  ring

private lemma valid_mul_scalar {B m c A : ℕ} (hB : c * B ≤ 2 ^ 80) (hc : 0 < c)
    (hA : Valid B m A) :
    Valid (c * B) m (c * A) ∧ ∀ i < m, lane80 (c * A) i = c * lane80 A i := by
  have hB80 : B ≤ 2 ^ 80 := by
    calc B = 1 * B := (one_mul B).symm
      _ ≤ c * B := Nat.mul_le_mul_right B hc
      _ ≤ 2 ^ 80 := hB
  have hPA := (valid_packed hB80 hA).1
  have hsum : c * A = ∑ i ∈ Finset.range m, (c * lane80 A i) * 2 ^ (80 * i) := by
    conv_lhs => rw [hPA]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact valid_of_sum hB (fun i => c * lane80 A i) (fun i hi =>
    Nat.mul_lt_mul_of_pos_left (hA.2 i hi) hc)

private lemma decode_mul_scalar {q B m c A : ℕ} (hB : c * B ≤ 2 ^ 80) (hc : 0 < c)
    (hA : Valid B m A) :
    decode q m (c * A) = C (c : ZMod q) * decode q m A := by
  have h := (valid_mul_scalar hB hc hA).2
  unfold decode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi), Nat.cast_mul, map_mul]
  ring

private lemma valid_shiftLeft {B m s A : ℕ} (hB : B ≤ 2 ^ 80) (hBpos : 0 < B) (hA : Valid B m A) :
    Valid B (m + s) (A <<< (80 * s)) ∧
    ∀ i < m + s, lane80 (A <<< (80 * s)) i = if s ≤ i then lane80 A (i - s) else 0 := by
  have hPA := (valid_packed hB hA).1
  have hsum : A <<< (80 * s) =
      ∑ i ∈ Finset.range (m + s), (if s ≤ i then lane80 A (i - s) else 0) * 2 ^ (80 * i) := by
    rw [Nat.shiftLeft_eq]
    conv_lhs => rw [hPA, Finset.sum_mul]
    have hmul : ∑ i ∈ Finset.range m, lane80 A i * 2 ^ (80 * i) * 2 ^ (80 * s) =
        ∑ i ∈ Finset.range m, lane80 A i * 2 ^ (80 * (i + s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, show 80 * i + 80 * s = 80 * (i + s) by ring]
    rw [hmul]
    symm
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + s)).filter (fun i => s ≤ i) = Finset.Ico s (m + s) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt]
    refine Finset.sum_nbij' (fun i => i - s) (fun j => j + s) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro j _; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi
      have : i - s + s = i := by omega
      rw [this]
  rw [hsum]
  exact valid_of_sum hB (fun i => if s ≤ i then lane80 A (i - s) else 0) (fun i hi => by
    split_ifs with hsi
    · exact hA.2 (i - s) (by omega)
    · exact hBpos)

private lemma decode_shiftLeft {q B m s A : ℕ} (hB : B ≤ 2 ^ 80) (hBpos : 0 < B) (hA : Valid B m A) :
    decode q (m + s) (A <<< (80 * s)) = decode q m A * X ^ s := by
  have h := (valid_shiftLeft (s := s) hB hBpos hA).2
  unfold decode
  have h1 : ∑ i ∈ Finset.range (m + s), C ((lane80 (A <<< (80 * s)) i : ℕ) : ZMod q) * X ^ i =
      ∑ i ∈ Finset.Ico s (m + s), C ((lane80 A (i - s) : ℕ) : ZMod q) * X ^ i := by
    have hsub : Finset.Ico s (m + s) ⊆ Finset.range (m + s) := fun i hi => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [h i (by omega), if_pos hi.1]
    · intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
      rw [h i hi1, if_neg (by omega)]; simp
  rw [h1, Finset.sum_mul]
  refine Finset.sum_nbij' (fun i => i - s) (fun j => j + s) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
  · intro i hi; simp only [Finset.mem_Ico] at hi; omega
  · intro j _; omega
  · intro i hi; simp only [Finset.mem_Ico] at hi
    rw [mul_assoc, ← pow_add, show i - s + s = i by omega]

private lemma valid_mul_poly {B1 B2 m1 m2 A B : ℕ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hprod : m1 * B1 * B2 ≤ 2 ^ 80)
    (hA : Valid B1 m1 A) (hB : Valid B2 m2 B) :
    let conv (k : ℕ) := ∑ i ∈ Finset.range m1,
      if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0
    Valid (m1 * B1 * B2) (m1 + m2 - 1) (A * B) ∧
    ∀ k < m1 + m2 - 1, lane80 (A * B) k = conv k := by
  intro conv
  have hB1_80 : B1 ≤ 2 ^ 80 := by
    have : 1 * B1 * 1 ≤ m1 * B1 * B2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hm1 (le_refl B1)) hB2
    omega
  have hB2_80 : B2 ≤ 2 ^ 80 := by
    have : 1 * 1 * B2 ≤ m1 * B1 * B2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hm1 hB1) (le_refl B2)
    omega
  have hPA := (valid_packed hB1_80 hA).1
  have hPB := (valid_packed hB2_80 hB).1
  have hAB : A * B = ∑ k ∈ Finset.range (m1 + m2 - 1), conv k * 2 ^ (80 * k) := by
    conv_lhs => rw [hPA, hPB, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hre : ∑ i ∈ Finset.range m1, ∑ j ∈ Finset.range m2,
        lane80 A i * 2 ^ (80 * i) * (lane80 B j * 2 ^ (80 * j)) =
        ∑ i ∈ Finset.range m1, ∑ k ∈ Finset.range (m1 + m2 - 1),
          (if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0) * 2 ^ (80 * k) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (m1 + m2 - 1)).filter (fun k => i ≤ k ∧ k - i < m2) =
          Finset.Ico i (i + m2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      refine Finset.sum_nbij' (fun k => k - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro j _; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        rw [show lane80 A i * 2 ^ (80 * i) * (lane80 B (k - i) * 2 ^ (80 * (k - i))) =
          lane80 A i * lane80 B (k - i) * (2 ^ (80 * i) * 2 ^ (80 * (k - i))) by ring]
        rw [← pow_add, show 80 * i + 80 * (k - i) = 80 * k by
          have : i + (k - i) = k := by omega
          calc 80 * i + 80 * (k - i) = 80 * (i + (k - i)) := (Nat.mul_add _ _ _).symm
            _ = 80 * k := by rw [this]]
    rw [hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  rw [hAB]
  refine valid_of_sum hprod conv fun k _ => ?_
  have hle : conv k ≤ ∑ _i ∈ Finset.range m1, (B1 * B2 - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_range] at hi
    split_ifs with h
    · have h1 := hA.2 i hi
      have h2 := hB.2 (k - i) h.2
      have hmul : lane80 A i * lane80 B (k - i) < B1 * B2 :=
        Nat.mul_lt_mul'' h1 h2
      omega
    · omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have hlt : m1 * (B1 * B2 - 1) < m1 * (B1 * B2) := by
    have : 0 < B1 * B2 := Nat.mul_pos hB1 hB2
    exact Nat.mul_lt_mul_of_pos_left (by omega) hm1
  have heq : m1 * (B1 * B2) = m1 * B1 * B2 := by ring
  omega

private lemma decode_mul_poly {q B1 B2 m1 m2 A B : ℕ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hprod : m1 * B1 * B2 ≤ 2 ^ 80)
    (hA : Valid B1 m1 A) (hB : Valid B2 m2 B) :
    decode q (m1 + m2 - 1) (A * B) = decode q m1 A * decode q m2 B := by
  have h := (valid_mul_poly hm1 hm2 hB1 hB2 hprod hA hB).2
  unfold decode
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs : ∑ i ∈ Finset.range m1, ∑ j ∈ Finset.range m2,
      C ((lane80 A i : ℕ) : ZMod q) * X ^ i * (C ((lane80 B j : ℕ) : ZMod q) * X ^ j) =
      ∑ k ∈ Finset.range (m1 + m2 - 1),
        C (((∑ i ∈ Finset.range m1, if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0 : ℕ) : ZMod q)) * X ^ k := by
    trans ∑ i ∈ Finset.range m1, ∑ k ∈ Finset.range (m1 + m2 - 1),
      C (((if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0 : ℕ) : ZMod q)) * X ^ k
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      symm
      have hite : ∀ k, C (((if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0 : ℕ) : ZMod q)) * X ^ k =
          if i ≤ k ∧ k - i < m2 then C (((lane80 A i * lane80 B (k - i) : ℕ) : ZMod q)) * X ^ k else 0 := by
        intro k; split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (m1 + m2 - 1)).filter (fun k => i ≤ k ∧ k - i < m2) =
          Finset.Ico i (i + m2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      refine Finset.sum_nbij' (fun k => k - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro j _; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        rw [Nat.cast_mul, map_mul]
        have hpow : X ^ i * X ^ (k - i) = (X : (ZMod q)[X]) ^ k := by
          rw [← pow_add, show i + (k - i) = k by omega]
        calc C ((lane80 A i : ℕ) : ZMod q) * C ((lane80 B (k - i) : ℕ) : ZMod q) * X ^ k
            = C ((lane80 A i : ℕ) : ZMod q) * C ((lane80 B (k - i) : ℕ) : ZMod q) * (X ^ i * X ^ (k - i)) := by rw [hpow]
          _ = C ((lane80 A i : ℕ) : ZMod q) * X ^ i * (C ((lane80 B (k - i) : ℕ) : ZMod q) * X ^ (k - i)) := by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_sum, map_sum, Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk)]

private lemma valid_shiftRight {B m s V : ℕ} (hB : B ≤ 2 ^ 80) (hV : Valid B (m + s) V) :
    Valid B m (V >>> (80 * s)) ∧ ∀ i < m, lane80 (V >>> (80 * s)) i = lane80 V (i + s) := by
  have h1 : V >>> (80 * s) < 2 ^ (80 * m) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (80 * s)),
      ← pow_add, show 80 * m + 80 * s = 80 * (m + s) by ring]
    exact hV.1
  have hlane : ∀ i < m, lane80 (V >>> (80 * s)) i = lane80 V (i + s) := fun i _ => by
    rw [lane80_eq_div, lane80_eq_div, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← pow_add, show 80 * s + 80 * i = 80 * (i + s) by ring]
  exact ⟨⟨h1, fun i hi => by rw [hlane i hi]; exact hV.2 (i + s) (by omega)⟩, hlane⟩

private lemma valid_land_low {m V : ℕ} (hV : V < 2 ^ (80 * m)) :
    Valid (2 ^ 39) m (Nat.land V (((2 ^ (80 * m) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1))) := by
  have hPV := (valid_packed (le_refl (2 ^ 80)) ⟨hV, fun i _ => lane80_lt V i⟩).1
  set mask := ((2 ^ (80 * m) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1)
  have hmask : mask = ∑ i ∈ Finset.range m, (2 ^ 39 - 1) * 2 ^ (80 * i) :=
    ones_mul_eq_sum m (2 ^ 39 - 1)
  have heq : Nat.land V mask = ∑ i ∈ Finset.range m, (lane80 V i % 2 ^ 39) * 2 ^ (80 * i) := by
    apply Nat.eq_of_testBit_eq
    intro k
    change (V &&& mask).testBit k = (∑ i ∈ Finset.range m, (lane80 V i % 2 ^ 39) * 2 ^ (80 * i)).testBit k
    have h1 := testBit_packed m (lane80 V) (fun i _ => lane80_lt V i) k
    have h2 := testBit_packed m (fun _ => 2 ^ 39 - 1) (fun _ _ => Nat.lt_of_lt_of_le (by decide : 2 ^ 39 - 1 < 2 ^ 39) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) k
    have h3 := testBit_packed m (fun i => lane80 V i % 2 ^ 39)
      (fun i _ => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) k
    have hVbit : V.testBit k = if k / 80 < m then (lane80 V (k / 80)).testBit (k % 80) else false := by
      rw [← h1]; exact congrArg (·.testBit k) hPV
    have hMbit : mask.testBit k = if k / 80 < m then (2 ^ 39 - 1).testBit (k % 80) else false := by
      rw [← h2]; exact congrArg (·.testBit k) hmask
    have hlhs : (V &&& mask).testBit k =
        (if k / 80 < m then (lane80 V (k / 80) % 2 ^ 39).testBit (k % 80) else false) := by
      rw [Nat.testBit_and, hVbit, hMbit]
      split_ifs with hkm
      · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
        by_cases hb : k % 80 < 39 <;> simp [hb]
      · simp
    exact hlhs.trans h3.symm
  rw [heq]
  exact (valid_of_sum (by decide) (fun i => lane80 V i % 2 ^ 39)
    (fun i _ => Nat.mod_lt _ (by decide))).1

/-! ### Part 3: SWAR-GMP Modulo Reduction Soundness -/

private def swarStep2 (q signMask bias R1 : ℕ) : ℕ :=
  R1 - ((Nat.land (R1 + bias) signMask) >>> 79) * q

private def swarMod (q mu mask40 signMask bias V : ℕ) : ℕ :=
  swarStep2 q signMask bias (V - (Nat.land ((V * mu) >>> 40) mask40) * q)

private lemma barrett_lane_bounds {q v : ℕ} (hq2 : 2 ≤ q) (hv : v < 2 ^ 39) :
    let mu := 2 ^ 40 / q
    let q0 := (v * mu) / 2 ^ 40
    q0 * q ≤ v ∧ v - q0 * q < 2 * q := by
  intro mu q0
  have hq0 : 0 < q := by omega
  have hmu_le : mu * q ≤ 2 ^ 40 := Nat.div_mul_le_self (2 ^ 40) q
  have hmu_ge : 2 ^ 40 < mu * q + q := by
    have hdm : q * mu + 2 ^ 40 % q = 2 ^ 40 := Nat.div_add_mod (2 ^ 40) q
    have hm : 2 ^ 40 % q < q := Nat.mod_lt (2 ^ 40) hq0
    have hcomm : q * mu = mu * q := mul_comm q mu
    omega
  have h1 : q0 * q ≤ v := by
    have hq0_le : q0 * 2 ^ 40 ≤ v * mu := Nat.div_mul_le_self (v * mu) (2 ^ 40)
    have hmul : q0 * q * 2 ^ 40 ≤ v * 2 ^ 40 := by
      calc q0 * q * 2 ^ 40 = q0 * 2 ^ 40 * q := by ring
        _ ≤ v * mu * q := Nat.mul_le_mul_right q hq0_le
        _ = v * (mu * q) := by ring
        _ ≤ v * 2 ^ 40 := Nat.mul_le_mul_left v hmu_le
    exact Nat.le_of_mul_le_mul_right hmul (by decide)
  have h2 : v - q0 * q < 2 * q := by
    have hq0_gt : v * mu < q0 * 2 ^ 40 + 2 ^ 40 := by
      have hdm : 2 ^ 40 * q0 + (v * mu) % 2 ^ 40 = v * mu := Nat.div_add_mod (v * mu) (2 ^ 40)
      have hm : (v * mu) % 2 ^ 40 < 2 ^ 40 := Nat.mod_lt (v * mu) (by decide)
      have hcomm : 2 ^ 40 * q0 = q0 * 2 ^ 40 := mul_comm _ _
      omega
    have hmul : v * 2 ^ 40 < (q0 * q + 2 * q) * 2 ^ 40 := by
      have h1' : v * 2 ^ 40 ≤ v * (mu * q + q) := Nat.mul_le_mul_left v (by omega)
      have h2' : v * mu * q < (q0 * 2 ^ 40 + 2 ^ 40) * q := Nat.mul_lt_mul_of_pos_right hq0_gt hq0
      have h3' : v * q < 2 ^ 40 * q := Nat.mul_lt_mul_of_pos_right (lt_trans hv (by decide)) hq0
      have h4' : v * (mu * q + q) = v * mu * q + v * q := by ring
      have h5' : (q0 * 2 ^ 40 + 2 ^ 40) * q + 2 ^ 40 * q = (q0 * q + 2 * q) * 2 ^ 40 := by ring
      omega
    have hlt : v < q0 * q + 2 * q := Nat.lt_of_mul_lt_mul_right hmul
    omega
  exact ⟨h1, h2⟩

private lemma swarMod_sound {q m B V : ℕ}
    (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) (hB : B ≤ 2 ^ 39) (hV : Valid B m V) :
    let ones := (2 ^ (80 * m) - 1) / (2 ^ 80 - 1)
    let mu := 2 ^ 40 / q
    let R := swarMod q mu (ones * (2 ^ 40 - 1)) (ones * 2 ^ 79) (ones * (2 ^ 79 - q)) V
    Valid q m R ∧ ∀ i < m, (lane80 R i : ZMod q) = (lane80 V i : ZMod q) := by
  intro ones mu R
  have hPV := (valid_packed (by omega) hV).1
  have hmu_le : mu ≤ 2 ^ 39 := by
    have : 2 ^ 40 / q ≤ 2 ^ 40 / 2 := Nat.div_le_div_left hq2 (by decide)
    exact le_trans this (by decide)
  have hv_lt : ∀ i < m, lane80 V i < 2 ^ 39 := fun i hi => lt_of_lt_of_le (hV.2 i hi) hB
  -- Step 1: V * mu is lane-wise (lane80 V i * mu)
  have hVmu_lane : ∀ i < m, lane80 V i * mu < 2 ^ 80 := fun i hi => by
    have h1 := hv_lt i hi
    calc lane80 V i * mu < 2 ^ 39 * 2 ^ 40 := by
          have : mu < 2 ^ 40 := lt_of_le_of_lt hmu_le (by decide)
          exact Nat.mul_lt_mul'' h1 this
      _ = 2 ^ 79 := by rw [← pow_add]
      _ < 2 ^ 80 := by decide
  have hVmu : V * mu = ∑ i ∈ Finset.range m, (lane80 V i * mu) * 2 ^ (80 * i) := by
    conv_lhs => rw [hPV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 2: Q = Nat.land ((V * mu) >>> 40) (ones * (2^40 - 1))
  set q0 : ℕ → ℕ := fun i => (lane80 V i * mu) / 2 ^ 40
  have hq0_lt40 : ∀ i < m, q0 i < 2 ^ 40 := fun i hi => by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 40)]
    have : 2 ^ 40 * 2 ^ 40 = 2 ^ 80 := by decide
    rw [this]; exact hVmu_lane i hi
  set Q := Nat.land ((V * mu) >>> 40) (ones * (2 ^ 40 - 1))
  have hQ_eq : Q = ∑ i ∈ Finset.range m, q0 i * 2 ^ (80 * i) := by
    apply Nat.eq_of_testBit_eq
    intro k
    change (((V * mu) >>> 40) &&& (ones * (2 ^ 40 - 1))).testBit k = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hVmu, ones_mul_eq_sum]
    rw [testBit_packed m (fun i => lane80 V i * mu) hVmu_lane (40 + k)]
    rw [testBit_packed m (fun _ => 2 ^ 40 - 1) (fun _ _ => by decide) k]
    rw [testBit_packed m q0 (fun i hi => lt_trans (hq0_lt40 i hi) (by decide)) k]
    by_cases hkm : k / 80 < m
    · rw [if_pos hkm, if_pos hkm, Nat.testBit_two_pow_sub_one]
      by_cases hb : k % 80 < 40
      · have hdiv40 : (40 + k) / 80 = k / 80 := by omega
        have hmod40 : (40 + k) % 80 = k % 80 + 40 := by omega
        rw [hdiv40, if_pos hkm, hmod40]
        simp only [hb, decide_true, Bool.and_true]
        dsimp only [q0]
        rw [Nat.testBit_div_two_pow]
      · simp only [hb, decide_false, Bool.and_false]
        symm
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (hq0_lt40 (k / 80) hkm) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    · simp [hkm]
  -- Step 3: R1 = V - Q * q = sum (v_i - q0_i * q) * 2^(80 * i)
  set r1 : ℕ → ℕ := fun i => lane80 V i - q0 i * q
  have hr1_b : ∀ i < m, q0 i * q ≤ lane80 V i ∧ r1 i < 2 * q :=
    fun i hi => barrett_lane_bounds hq2 (hv_lt i hi)
  set R1 := V - Q * q
  have hR1_eq : R1 = ∑ i ∈ Finset.range m, r1 i * 2 ^ (80 * i) := by
    apply Nat.sub_eq_of_eq_add
    rw [hQ_eq, Finset.sum_mul, ← Finset.sum_add_distrib, hPV]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle := (hr1_b i (Finset.mem_range.mp hi)).1
    have hsub : r1 i + q0 i * q = lane80 V i := Nat.sub_add_cancel hle
    calc lane80 V i * 2 ^ (80 * i) = (r1 i + q0 i * q) * 2 ^ (80 * i) := by rw [hsub]
      _ = r1 i * 2 ^ (80 * i) + q0 i * 2 ^ (80 * i) * q := by ring
  -- Step 4: R1 + bias = sum (r1 i + (2^79 - q)) * 2^(80 * i)
  set bi : ℕ → ℕ := fun i => r1 i + (2 ^ 79 - q)
  have h79 : (2 : ℕ) ^ 79 + 2 ^ 79 = 2 ^ 80 := by decide
  have h15_79 : (2 : ℕ) ^ 15 < 2 ^ 79 := by decide
  have hbi_lt : ∀ i < m, bi i < 2 ^ 80 := fun i hi => by
    have := (hr1_b i hi).2; dsimp only [bi]; omega
  have hR1bi : R1 + ones * (2 ^ 79 - q) = ∑ i ∈ Finset.range m, bi i * 2 ^ (80 * i) := by
    rw [hR1_eq, ones_mul_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [bi]; ring
  -- Step 5: C = (Nat.land (R1 + bias) (ones * 2^79)) >>> 79
  set c0 : ℕ → ℕ := fun i => if q ≤ r1 i then 1 else 0
  set C := (Nat.land (R1 + ones * (2 ^ 79 - q)) (ones * 2 ^ 79)) >>> 79
  have hC_eq : C = ∑ i ∈ Finset.range m, c0 i * 2 ^ (80 * i) := by
    apply Nat.eq_of_testBit_eq
    intro k
    change (((R1 + ones * (2 ^ 79 - q)) &&& (ones * 2 ^ 79)) >>> 79).testBit k = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, hR1bi, ones_mul_eq_sum]
    rw [testBit_packed m bi hbi_lt (79 + k)]
    rw [testBit_packed m (fun _ => 2 ^ 79) (fun _ _ => by decide) (79 + k)]
    rw [testBit_packed m c0 (fun i _ => by dsimp only [c0]; split_ifs <;> decide) k]
    by_cases hmod0 : k % 80 = 0
    · have hdiv79 : (79 + k) / 80 = k / 80 := by omega
      have hmod79 : (79 + k) % 80 = 79 := by omega
      rw [hdiv79, hmod79]
      by_cases hkm : k / 80 < m
      · rw [if_pos hkm, if_pos hkm, if_pos hkm, Nat.testBit_two_pow_self, Bool.and_true, hmod0]
        dsimp only [bi, c0]
        have hr1_lt := (hr1_b (k / 80) hkm).2
        have hq79 : q ≤ 2 ^ 79 := le_of_lt (lt_trans hq15 h15_79)
        by_cases hqr : q ≤ r1 (k / 80)
        · rw [if_pos hqr]
          have hge79 : 2 ^ 79 ≤ r1 (k / 80) + (2 ^ 79 - q) := by omega
          have hlt80 : r1 (k / 80) + (2 ^ 79 - q) < 2 ^ 80 := by omega
          have hbit : (r1 (k / 80) + (2 ^ 79 - q)).testBit 79 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv1 : (r1 (k / 80) + (2 ^ 79 - q)) / 2 ^ 79 = 1 := by
              apply Nat.div_eq_of_lt_le
              · simpa [one_mul] using hge79
              · rw [show (1 + 1) * 2 ^ 79 = 2 ^ 79 + 2 ^ 79 by ring, h79]
                exact hlt80
            rw [hdiv1]; decide
          rw [hbit]; rfl
        · rw [if_neg hqr]
          have hlt79 : r1 (k / 80) + (2 ^ 79 - q) < 2 ^ 79 := by omega
          rw [Nat.testBit_lt_two_pow hlt79]
          simp
      · simp [hkm]
    · have hmod79 : (79 + k) % 80 ≠ 79 := by omega
      have hleft : (if (79 + k) / 80 < m then (2 ^ 79).testBit ((79 + k) % 80) else false) = false := by
        split_ifs
        · exact Nat.testBit_two_pow_of_ne hmod79.symm
        · rfl
      rw [hleft, Bool.and_false]
      symm
      split_ifs
      · dsimp only [c0]
        split_ifs
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        · simp
      · rfl
  -- Step 6: R = R1 - C * q = sum (r1 i - c0 i * q) * 2^(80 * i)
  set r2 : ℕ → ℕ := fun i => r1 i - c0 i * q
  have hR_eq : R = ∑ i ∈ Finset.range m, r2 i * 2 ^ (80 * i) := by
    change R1 - C * q = _
    apply Nat.sub_eq_of_eq_add
    rw [hC_eq, Finset.sum_mul, ← Finset.sum_add_distrib, hR1_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : c0 i * q ≤ r1 i := by dsimp only [c0]; split_ifs <;> omega
    have hsub : r2 i + c0 i * q = r1 i := Nat.sub_add_cancel hle
    calc r1 i * 2 ^ (80 * i) = (r2 i + c0 i * q) * 2 ^ (80 * i) := by rw [hsub]
      _ = r2 i * 2 ^ (80 * i) + c0 i * 2 ^ (80 * i) * q := by ring
  have hr2_lt : ∀ i < m, r2 i < q := fun i hi => by
    have := (hr1_b i hi).2
    dsimp only [r2, c0]
    split_ifs <;> omega
  have hval := valid_of_sum (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) r2 hr2_lt
  rw [← hR_eq] at hval
  refine ⟨hval.1, fun i hi => ?_⟩
  rw [hval.2 i hi]
  have hle1 := (hr1_b i hi).1
  have hle2 : c0 i * q ≤ r1 i := by dsimp only [c0]; split_ifs <;> omega
  have heq_nat : r2 i + (q0 i + c0 i) * q = lane80 V i := by
    have h1 : r2 i + c0 i * q = r1 i := Nat.sub_add_cancel hle2
    have h2 : r1 i + q0 i * q = lane80 V i := Nat.sub_add_cancel hle1
    linarith
  have hcast := congrArg (fun x : ℕ => (x : ZMod q)) heq_nat
  push_cast at hcast
  simp only [ZMod.natCast_self, mul_zero, add_zero] at hcast
  exact hcast

private lemma decode_swarMod {q m B V : ℕ}
    (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) (hB : B ≤ 2 ^ 39) (hV : Valid B m V) :
    let ones := (2 ^ (80 * m) - 1) / (2 ^ 80 - 1)
    let mu := 2 ^ 40 / q
    decode q m (swarMod q mu (ones * (2 ^ 40 - 1)) (ones * 2 ^ 79) (ones * (2 ^ 79 - q)) V) =
      decode q m V := by
  have h := (swarMod_sound hq2 hq15 hB hV).2
  unfold decode
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

/-! ### Part 4: Frobenius Composition & Polynomial Algebra Lemmas -/

private lemma comp_mod_congr {R : Type*} [CommRing R] {f g h1 h2 : R[X]}
    (h : f ∣ h1 - h2) : f ∣ g.comp h1 - g.comp h2 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.add_comp,
      show p.comp h1 + q.comp h1 - (p.comp h2 + q.comp h2) =
        (p.comp h1 - p.comp h2) + (q.comp h1 - q.comp h2) by ring]
    exact dvd_add hp hq
  | monomial n a =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow h1 h2 n)) _

private lemma comp_X_pow_prime {q : ℕ} [Fact q.Prime] (f : (ZMod q)[X]) :
    f.comp (X ^ q) = f ^ q := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [Polynomial.add_comp, hg, hh, add_pow_char]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← map_pow,
      ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm q n]

private lemma comp_X_pow_prime_pow {q : ℕ} [Fact q.Prime] (f : (ZMod q)[X]) :
    ∀ k : ℕ, f.comp (X ^ (q ^ k)) = f ^ (q ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, show (X : (ZMod q)[X]) ^ (q ^ k * q) = ((X : (ZMod q)[X]) ^ (q ^ k)).comp (X ^ q) by
      rw [Polynomial.X_pow_comp, ← pow_mul, mul_comm]]
    rw [← Polynomial.comp_assoc, comp_X_pow_prime_pow f k, Polynomial.pow_comp, comp_X_pow_prime, ← pow_mul, mul_comm]

private lemma frob_comp_mod {q : ℕ} [Fact q.Prime] {f g h : (ZMod q)[X]} {a b : ℕ}
    (hg : f ∣ g - X ^ (q ^ a)) (hh : f ∣ h - X ^ (q ^ b)) :
    f ∣ g.comp h - X ^ (q ^ (a + b)) := by
  have h1 : f ∣ g.comp h - g.comp (X ^ (q ^ b)) := comp_mod_congr hh
  have h2 : g.comp (X ^ (q ^ b)) - X ^ (q ^ (a + b)) = (g - X ^ (q ^ a)).comp (X ^ (q ^ b)) := by
    rw [Polynomial.sub_comp, Polynomial.X_pow_comp, ← pow_mul, ← pow_add, add_comm]
  have h3 : f ∣ (g - X ^ (q ^ a)).comp (X ^ (q ^ b)) := by
    rcases hg with ⟨u, hu⟩
    rw [hu, Polynomial.mul_comp, comp_X_pow_prime_pow f b]
    have hpos : 1 ≤ q ^ b := Nat.one_le_pow b q (Fact.out : q.Prime).pos
    exact dvd_mul_of_dvd_left (dvd_pow_self f (by omega)) _
  have hcomb : g.comp h - X ^ (q ^ (a + b)) =
      (g.comp h - g.comp (X ^ (q ^ b))) + (g.comp (X ^ (q ^ b)) - X ^ (q ^ (a + b))) := by ring
  rw [hcomb]
  exact dvd_add h1 (h2 ▸ h3)

private lemma dvd_sub_trans {R : Type*} [CommRing R] {f a b c : R}
    (h1 : f ∣ a - b) (h2 : f ∣ b - c) : f ∣ a - c := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact dvd_add h1 h2

private lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {f a1 a2 b1 b2 : R}
    (ha : f ∣ a1 - a2) (hb : f ∣ b1 - b2) : f ∣ a1 * b1 - a2 * b2 := by
  have : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

/-! ### Part 5: Packing `f` and `negF` from `P400`, SWAR Context, & Checker -/

private def packPolyGo (q mask403 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, accF, accNeg => (accF, accNeg)
  | j + 1, pCur, accF, accNeg =>
    let c := (Nat.land pCur mask403) % q
    let nc := (q - c) % q
    packPolyGo q mask403 j (pCur >>> 403) ((accF <<< 80) + c) ((accNeg <<< 80) + nc)

private def packPoly (n q : ℕ) : ℕ × ℕ :=
  packPolyGo q (pow2 403 - 1) (n + 1) P400_LIT 0 0

private lemma packPolyGo_sound (q : ℕ) (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) :
    ∀ j k accF accNeg : ℕ,
      j + k ≤ 401 →
      Valid q k accF → Valid q k accNeg →
      (∀ i < k, lane80 accF i = a (k - 1 - i) % q) →
      (∀ i < k, lane80 accNeg i = (q - a (k - 1 - i) % q) % q) →
      let res := packPolyGo q (2 ^ 403 - 1) j (P400 >>> (403 * k)) accF accNeg
      Valid q (k + j) res.1 ∧ Valid q (k + j) res.2 ∧
      (∀ i < k + j, lane80 res.1 i = a (k + j - 1 - i) % q) ∧
      (∀ i < k + j, lane80 res.2 i = (q - a (k + j - 1 - i) % q) % q)
  | 0, k, accF, accNeg, _, hVF, hVN, hF, hN => by
    simpa [packPolyGo] using ⟨hVF, hVN, hF, hN⟩
  | j + 1, k, accF, accNeg, hjk, hVF, hVN, hF, hN => by
    unfold packPolyGo
    dsimp only
    have hq0 : 0 < q := by omega
    have hlaneP : Nat.land (P400 >>> (403 * k)) (2 ^ 403 - 1) = a k := by
      rw [land_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
      exact packed_lane_div 403 401 a P400 P400_packed k (by omega)
    set c := a k % q
    set nc := (q - c) % q
    have hc_lt : c < q := Nat.mod_lt _ hq0
    have hnc_lt : nc < q := Nat.mod_lt _ hq0
    have hshF := valid_shiftLeft (s := 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hq0 hVF
    have hshN := valid_shiftLeft (s := 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hq0 hVN
    have hF' : Valid q (k + 1) ((accF <<< 80) + c) ∧
        ∀ i < k + 1, lane80 ((accF <<< 80) + c) i = a (k - i) % q := by
      have hPF := (valid_packed (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hshF.1).1
      have hsum : (accF <<< 80) + c =
          ∑ i ∈ Finset.range (k + 1), (if i = 0 then c else lane80 accF (i - 1)) * 2 ^ (80 * i) := by
        have h1 : accF <<< 80 = ∑ i ∈ Finset.range k, lane80 accF i * 2 ^ (80 * (i + 1)) := by
          have hz : lane80 (accF <<< (80 * 1)) 0 = 0 := by rw [hshF.2 0 (by omega)]; simp
          calc accF <<< 80 = accF <<< (80 * 1) := by rw [show (80 : ℕ) = 80 * 1 by decide]
            _ = ∑ i ∈ Finset.range (k + 1), lane80 (accF <<< (80 * 1)) i * 2 ^ (80 * i) := hPF
            _ = (∑ i ∈ Finset.range k, lane80 (accF <<< (80 * 1)) (i + 1) * 2 ^ (80 * (i + 1))) +
                lane80 (accF <<< (80 * 1)) 0 * 2 ^ (80 * 0) :=
                Finset.sum_range_succ' (fun i => lane80 (accF <<< (80 * 1)) i * 2 ^ (80 * i)) k
            _ = ∑ i ∈ Finset.range k, lane80 accF i * 2 ^ (80 * (i + 1)) := by
                rw [hz, zero_mul, add_zero]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hshF.2 (i + 1) (by simp only [Finset.mem_range] at hi; omega)]
                simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
        calc (accF <<< 80) + c =
              (∑ i ∈ Finset.range k, (if i + 1 = 0 then c else lane80 accF (i + 1 - 1)) * 2 ^ (80 * (i + 1))) +
              (if 0 = 0 then c else lane80 accF (0 - 1)) * 2 ^ (80 * 0) := by
                rw [h1]; simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, mul_zero, pow_zero, mul_one]
          _ = ∑ i ∈ Finset.range (k + 1), (if i = 0 then c else lane80 accF (i - 1)) * 2 ^ (80 * i) :=
              (Finset.sum_range_succ' (fun i => (if i = 0 then c else lane80 accF (i - 1)) * 2 ^ (80 * i)) k).symm
      rw [hsum]
      have hv := valid_of_sum (m := k + 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80))))
        (fun i => if i = 0 then c else lane80 accF (i - 1))
        (fun i hi => by split_ifs with h0; exact hc_lt; exact hVF.2 (i - 1) (by omega))
      refine ⟨hv.1, fun i hi => ?_⟩
      rw [hv.2 i hi]
      split_ifs with h0
      · subst h0; simp only [Nat.sub_zero, c]
      · rw [hF (i - 1) (by omega), show k - 1 - (i - 1) = k - i by omega]
    have hN' : Valid q (k + 1) ((accNeg <<< 80) + nc) ∧
        ∀ i < k + 1, lane80 ((accNeg <<< 80) + nc) i = (q - a (k - i) % q) % q := by
      have hPN := (valid_packed (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hshN.1).1
      have hsum : (accNeg <<< 80) + nc =
          ∑ i ∈ Finset.range (k + 1), (if i = 0 then nc else lane80 accNeg (i - 1)) * 2 ^ (80 * i) := by
        have h1 : accNeg <<< 80 = ∑ i ∈ Finset.range k, lane80 accNeg i * 2 ^ (80 * (i + 1)) := by
          have hz : lane80 (accNeg <<< (80 * 1)) 0 = 0 := by rw [hshN.2 0 (by omega)]; simp
          calc accNeg <<< 80 = accNeg <<< (80 * 1) := by rw [show (80 : ℕ) = 80 * 1 by decide]
            _ = ∑ i ∈ Finset.range (k + 1), lane80 (accNeg <<< (80 * 1)) i * 2 ^ (80 * i) := hPN
            _ = (∑ i ∈ Finset.range k, lane80 (accNeg <<< (80 * 1)) (i + 1) * 2 ^ (80 * (i + 1))) +
                lane80 (accNeg <<< (80 * 1)) 0 * 2 ^ (80 * 0) :=
                Finset.sum_range_succ' (fun i => lane80 (accNeg <<< (80 * 1)) i * 2 ^ (80 * i)) k
            _ = ∑ i ∈ Finset.range k, lane80 accNeg i * 2 ^ (80 * (i + 1)) := by
                rw [hz, zero_mul, add_zero]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hshN.2 (i + 1) (by simp only [Finset.mem_range] at hi; omega)]
                simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
        calc (accNeg <<< 80) + nc =
              (∑ i ∈ Finset.range k, (if i + 1 = 0 then nc else lane80 accNeg (i + 1 - 1)) * 2 ^ (80 * (i + 1))) +
              (if 0 = 0 then nc else lane80 accNeg (0 - 1)) * 2 ^ (80 * 0) := by
                rw [h1]; simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, mul_zero, pow_zero, mul_one]
          _ = ∑ i ∈ Finset.range (k + 1), (if i = 0 then nc else lane80 accNeg (i - 1)) * 2 ^ (80 * i) :=
              (Finset.sum_range_succ' (fun i => (if i = 0 then nc else lane80 accNeg (i - 1)) * 2 ^ (80 * i)) k).symm
      rw [hsum]
      have hv := valid_of_sum (m := k + 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80))))
        (fun i => if i = 0 then nc else lane80 accNeg (i - 1))
        (fun i hi => by split_ifs with h0; exact hnc_lt; exact hVN.2 (i - 1) (by omega))
      refine ⟨hv.1, fun i hi => ?_⟩
      rw [hv.2 i hi]
      split_ifs with h0
      · subst h0; simp only [Nat.sub_zero, nc, c]
      · rw [hN (i - 1) (by omega), show k - 1 - (i - 1) = k - i by omega]
    have hshr : (P400 >>> (403 * k)) >>> 403 = P400 >>> (403 * (k + 1)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 403 * k + 403 = 403 * (k + 1) by ring]
    rw [hlaneP, hshr]
    have hrec := packPolyGo_sound q hq2 hq15 j (k + 1) ((accF <<< 80) + c) ((accNeg <<< 80) + nc)
      (by omega) hF'.1 hN'.1 (by simpa using hF'.2) (by simpa using hN'.2)
    simpa only [show k + 1 + j = k + (j + 1) by omega] using hrec

private lemma packPoly_sound {n q : ℕ} (hn : n ≤ 400) (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) :
    let res := packPoly n q
    let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n + 1), C (a k : ZMod q) * X ^ (n - k)
    Valid q (n + 1) res.1 ∧ Valid q (n + 1) res.2 ∧
    decode q (n + 1) res.1 = f ∧ decode q (n + 1) res.2 = -f ∧
    f.Monic ∧ f.natDegree = n := by
  intro res f
  have h0 : Valid q 0 0 := ⟨by simp, fun _ hi => by omega⟩
  have hrec := packPolyGo_sound q hq2 hq15 (n + 1) 0 0 0 (by omega) h0 h0
    (fun _ hi => by omega) (fun _ hi => by omega)
  have hpow403 : pow2 403 - 1 = 2 ^ 403 - 1 := by rw [pow2_eq 403 (by decide)]
  have hres_eq : res = packPolyGo q (2 ^ 403 - 1) (n + 1) (P400 >>> (403 * 0)) 0 0 := by
    simp [res, packPoly, hpow403, P400_eq_lit.down]
  rw [← hres_eq, zero_add] at hrec
  rcases hrec with ⟨hVF, hVN, hF, hN⟩
  have hdecF : decode q (n + 1) res.1 = f := by
    unfold decode
    dsimp only [f]
    refine Finset.sum_nbij' (fun i => n - i) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro i hi; simp only [Finset.mem_range] at hi; omega
    · intro k hk; simp only [Finset.mem_range] at hk; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      rw [hF i hi, show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
      simp [ZMod.natCast_mod]
  have hdecN : decode q (n + 1) res.2 = -f := by
    rw [← hdecF]
    unfold decode
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [hF i hi, hN i hi]
    have hsub_cast : (((q - a (n + 1 - 1 - i) % q) % q : ℕ) : ZMod q) =
        -((a (n + 1 - 1 - i) % q : ℕ) : ZMod q) := by
      have hle : a (n + 1 - 1 - i) % q ≤ q := le_of_lt (Nat.mod_lt _ (by omega))
      rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    rw [hsub_cast, map_neg, neg_mul]
  have hf_split : f = X ^ n + ∑ k ∈ Finset.Ico 1 (n + 1), C (a k : ZMod q) * X ^ (n - k) := by
    dsimp only [f]
    rw [Finset.sum_range_succ']
    have h0' : a 0 = 1 := a_zero
    rw [h0', Nat.cast_one, map_one, Nat.sub_zero, one_mul, add_comm]
    congr 1
    refine Finset.sum_nbij' (fun k => k + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro k _; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro k _; rfl
  have hdeg_tail : (∑ k ∈ Finset.Ico 1 (n + 1), C (a k : ZMod q) * X ^ (n - k)).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    calc (C (a k : ZMod q) * X ^ (n - k)).degree
        ≤ (C (a k : ZMod q)).degree + (X ^ (n - k)).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + ((n - k : ℕ) : WithBot ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (n - k))
      _ < (n : WithBot ℕ) := by
        rw [zero_add]
        have hk1 : 1 ≤ k := hk.1
        have hk2 : k < n + 1 := hk.2
        have hsub : n - k < n := by omega
        exact WithBot.coe_lt_coe.mpr hsub
  haveI : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hdeg_tail' : (∑ k ∈ Finset.Ico 1 (n + 1), C (a k : ZMod q) * X ^ (n - k)).degree <
      ((X : (ZMod q)[X]) ^ n).degree := by
    rw [Polynomial.degree_X_pow]; exact hdeg_tail
  have hmonic : f.Monic := by
    rw [hf_split]
    exact (Polynomial.monic_X_pow n).add_of_left hdeg_tail'
  have hdeg : f.natDegree = n := by
    rw [hf_split]
    have h1 := Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_tail'
    rw [h1, Polynomial.natDegree_X_pow]
  exact ⟨hVF, hVN, hdecF, hdecN, hmonic, hdeg⟩

private def revPolyGo (mask80 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | j + 1, cur, acc => revPolyGo mask80 j (cur >>> 80) ((acc <<< 80) + Nat.land cur mask80)

private def computeFinv (f n q : ℕ) : ℕ :=
  let mask80 := pow2 80 - 1
  let revF := revPolyGo mask80 (n + 1) f 0
  let pow80 := pow2 80
  let pow40 := pow2 40
  let signBit := pow2 79
  let mu := pow40 / q
  let rec newton : ℕ → ℕ → ℕ → ℕ
    | 0, _, g => g
    | k + 1, len, g =>
      if Nat.ble n len then g
      else
        let len2 := Nat.min n (2 * len)
        let ones := (pow2 (80 * len2) - 1) / (pow80 - 1)
        let m40 := ones * (pow40 - 1)
        let sm := ones * signBit
        let bi := ones * (signBit - q)
        let maskLen2 := pow2 (80 * len2) - 1
        let rf := Nat.land revF maskLen2
        let t := swarMod q mu m40 sm bi (Nat.land (rf * g) maskLen2)
        let negT := swarMod q mu m40 sm bi (ones * q - t + 2)
        let g' := swarMod q mu m40 sm bi (Nat.land (g * negT) maskLen2)
        newton k len2 g'
  revPolyGo mask80 n (newton 10 1 1) 0

private structure MulCtx where
  n : ℕ
  n80 : ℕ
  nm1_80 : ℕ
  q : ℕ
  mu : ℕ
  m40N : ℕ
  smN : ℕ
  biN : ℕ
  m40_2N : ℕ
  sm2N : ℕ
  bi2N : ℕ
  m40_N1 : ℕ
  smN1 : ℕ
  biN1 : ℕ
  negF : ℕ
  finv : ℕ
  boundN : ℕ
  mask80 : ℕ
  mask39N : ℕ

private def swarN (c : MulCtx) (V : ℕ) : ℕ := swarMod c.q c.mu c.m40N c.smN c.biN V
private def swar2N (c : MulCtx) (V : ℕ) : ℕ := swarMod c.q c.mu c.m40_2N c.sm2N c.bi2N V
private def swarN1 (c : MulCtx) (V : ℕ) : ℕ := swarMod c.q c.mu c.m40_N1 c.smN1 c.biN1 V

private structure CtxValid (c : MulCtx) (f : (ZMod c.q)[X]) : Prop where
  hn2 : 2 ≤ c.n
  hn400 : c.n ≤ 400
  hq2 : 2 ≤ c.q
  hq14 : c.q < 2 ^ 14
  hn80 : c.n80 = 80 * c.n
  hnm1 : c.nm1_80 = 80 * (c.n - 1)
  hmu : c.mu = 2 ^ 40 / c.q
  hm40N : c.m40N = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * (2 ^ 40 - 1)
  hsmN : c.smN = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * 2 ^ 79
  hbiN : c.biN = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * (2 ^ 79 - c.q)
  hm40_2N : c.m40_2N = ((2 ^ (80 * (2 * c.n)) - 1) / (2 ^ 80 - 1)) * (2 ^ 40 - 1)
  hsm2N : c.sm2N = ((2 ^ (80 * (2 * c.n)) - 1) / (2 ^ 80 - 1)) * 2 ^ 79
  hbi2N : c.bi2N = ((2 ^ (80 * (2 * c.n)) - 1) / (2 ^ 80 - 1)) * (2 ^ 79 - c.q)
  hm40_N1 : c.m40_N1 = ((2 ^ (80 * (c.n + 1)) - 1) / (2 ^ 80 - 1)) * (2 ^ 40 - 1)
  hsmN1 : c.smN1 = ((2 ^ (80 * (c.n + 1)) - 1) / (2 ^ 80 - 1)) * 2 ^ 79
  hbiN1 : c.biN1 = ((2 ^ (80 * (c.n + 1)) - 1) / (2 ^ 80 - 1)) * (2 ^ 79 - c.q)
  hnegV : Valid c.q (c.n + 1) c.negF
  hnegD : decode c.q (c.n + 1) c.negF = -f
  hfinvV : Valid c.q c.n c.finv
  hboundN : c.boundN = 2 ^ (80 * c.n)
  hmask80 : c.mask80 = 2 ^ 80 - 1
  hmask39N : c.mask39N = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1)

private def mulModStep (c : MulCtx) (P : ℕ) : Option ℕ :=
  let Q := swarN c (Nat.land (((P >>> c.n80) * c.finv) >>> c.nm1_80) c.mask39N)
  let R := swar2N c (P + Q * c.negF)
  if Nat.blt R c.boundN then some R else none

private def mulMod (c : MulCtx) (A B : ℕ) : Option ℕ :=
  mulModStep c (swar2N c (A * B))

private lemma mulMod_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {A B R : ℕ} (hA : Valid c.q c.n A) (hB : Valid c.q c.n B)
    (hres : mulMod c A B = some R) :
    Valid c.q c.n R ∧ f ∣ decode c.q c.n R - decode c.q c.n A * decode c.q c.n B := by
  have hnq2 : c.n * c.q * c.q ≤ 2 ^ 38 := by
    calc c.n * c.q * c.q ≤ 400 * 2 ^ 14 * 2 ^ 14 :=
          Nat.mul_le_mul (Nat.mul_le_mul hc.hn400 (le_of_lt hc.hq14)) (le_of_lt hc.hq14)
      _ ≤ 2 ^ 38 := by decide
  have hABv := valid_mul_poly (by have := hc.hn2; omega) (by have := hc.hn2; omega)
    (by have := hc.hq2; omega) (by have := hc.hq2; omega)
    (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hA hB
  have hABv2 : Valid (c.n * c.q * c.q) (2 * c.n) (A * B) :=
    valid_weaken_len (by have := hc.hn2; omega) (by have := hc.hn2; have := hc.hq2; positivity) hABv.1
  have hABd : decode c.q (2 * c.n) (A * B) = decode c.q c.n A * decode c.q c.n B := by
    rw [decode_weaken_len (by have := hc.hn2; omega) hABv.1.1]
    exact decode_mul_poly (q := c.q) (by have := hc.hn2; omega) (by have := hc.hn2; omega)
      (by have := hc.hq2; omega) (by have := hc.hq2; omega) (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hA hB
  set P := swar2N c (A * B)
  have hPs := swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) (le_trans hnq2 (by decide : 2 ^ 38 ≤ 2 ^ 39)) hABv2
  have hPv : Valid c.q (2 * c.n) P := by
    simpa [P, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using hPs.1
  have hPd : decode c.q (2 * c.n) P = decode c.q c.n A * decode c.q c.n B := by
    rw [← hABd]
    simpa [P, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using
      decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) (le_trans hnq2 (by decide : 2 ^ 38 ≤ 2 ^ 39)) hABv2
  -- Q is bounded by mask39N, so swarN gives Valid q n Q unconditionally!
  set Qraw := ((P >>> c.n80) * c.finv) >>> c.nm1_80
  have hPhi : Valid c.q c.n (P >>> c.n80) := by
    rw [hc.hn80]
    have hP' : Valid c.q (c.n + c.n) P := by rwa [show c.n + c.n = 2 * c.n by omega]
    exact (valid_shiftRight (by have := hc.hq14; omega) hP').1
  have hPF := (valid_mul_poly (by have := hc.hn2; omega) (by have := hc.hn2; omega)
    (by have := hc.hq2; omega) (by have := hc.hq2; omega)
    (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hPhi hc.hfinvV).1
  have hQraw_lt : Qraw < 2 ^ (80 * c.n) := by
    dsimp only [Qraw]
    rw [hc.hnm1, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (80 * (c.n - 1))),
      ← pow_add, show 80 * c.n + 80 * (c.n - 1) = 80 * (c.n + c.n - 1) by have := hc.hn2; omega]
    exact hPF.1
  have hQmask : Valid (2 ^ 39) c.n (Nat.land Qraw c.mask39N) := by
    rw [hc.hmask39N]; exact valid_land_low hQraw_lt
  set Q := swarN c (Nat.land Qraw c.mask39N)
  have hQv : Valid c.q c.n Q := by
    simpa [Q, swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
      (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) (le_refl (2 ^ 39)) hQmask).1
  -- Q * negF has length n + (n + 1) - 1 = 2 * n
  have hQNv : Valid (c.n * c.q * c.q) (2 * c.n) (Q * c.negF) := by
    have h := (valid_mul_poly (by have := hc.hn2; omega) (by omega)
      (by have := hc.hq2; omega) (by have := hc.hq2; omega)
      (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hQv hc.hnegV).1
    simpa only [show c.n + (c.n + 1) - 1 = 2 * c.n by omega] using h
  have hQNd : decode c.q (2 * c.n) (Q * c.negF) = decode c.q c.n Q * (-f) := by
    have h := decode_mul_poly (q := c.q) (by have := hc.hn2; omega) (by omega)
      (by have := hc.hq2; omega) (by have := hc.hq2; omega)
      (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hQv hc.hnegV
    rw [show c.n + (c.n + 1) - 1 = 2 * c.n by omega, hc.hnegD] at h
    exact h
  have hsum_b : c.q + c.n * c.q * c.q ≤ 2 ^ 39 := by
    have := hc.hq14; omega
  have hPQNv := (valid_add (le_trans hsum_b (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hPv hQNv).1
  have hPQNd := decode_add (q := c.q) (le_trans hsum_b (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hPv hQNv
  set R0 := swar2N c (P + Q * c.negF)
  have hR0v : Valid c.q (2 * c.n) R0 := by
    simpa [R0, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using
      (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_b hPQNv).1
  have hR0d : decode c.q (2 * c.n) R0 = decode c.q c.n A * decode c.q c.n B - decode c.q c.n Q * f := by
    have h := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_b hPQNv
    have h' : decode c.q (2 * c.n) R0 = decode c.q (2 * c.n) (P + Q * c.negF) := by
      simpa [R0, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using h
    rw [h', hPQNd, hPd, hQNd]
    ring
  unfold mulMod mulModStep at hres
  change (if Nat.blt R0 c.boundN then some R0 else none) = some R at hres
  by_cases hlt : Nat.blt R0 c.boundN = true
  · rw [if_pos hlt] at hres
    injection hres with hEq
    subst hEq
    have hRlt : R0 < 2 ^ (80 * c.n) := by rw [← hc.hboundN]; exact Nat.blt_eq.mp hlt
    have hRv : Valid c.q c.n R0 := ⟨hRlt, fun i hi => hR0v.2 i (by omega)⟩
    have hRd : decode c.q c.n R0 = decode c.q (2 * c.n) R0 :=
      (decode_weaken_len (by omega : c.n ≤ 2 * c.n) hRlt).symm
    refine ⟨hRv, ?_⟩
    rw [hRd, hR0d]
    refine ⟨-decode c.q c.n Q, ?_⟩
    ring
  · rw [if_neg hlt] at hres; cases hres

private def powModGo (c : MulCtx) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, res => some res
  | fuel + 1, b, e, res =>
    match Nat.beq e 0 with
    | true => some res
    | false =>
      match (match Nat.beq (e % 2) 1 with | true => mulMod c res b | false => some res) with
      | none => none
      | some res' =>
        let e' := e / 2
        match Nat.beq e' 0 with
        | true => some res'
        | false =>
          match mulMod c b b with
          | none => none
          | some b' => powModGo c fuel b' e' res'

private lemma powModGo_sound {c : MulCtx} {f base : (ZMod c.q)[X]} (hc : CtxValid c f) :
    ∀ fuel b e res k step R : ℕ,
      e < 2 ^ fuel →
      Valid c.q c.n b → Valid c.q c.n res →
      f ∣ decode c.q c.n res - base ^ k →
      f ∣ decode c.q c.n b - base ^ step →
      powModGo c fuel b e res = some R →
      Valid c.q c.n R ∧ f ∣ decode c.q c.n R - base ^ (k + e * step)
  | 0, b, e, res, k, step, R, he, _, hresV, hresD, _, hEq => by
    have he0 : e = 0 := by omega
    subst he0
    simp only [powModGo, Option.some.injEq] at hEq
    subst hEq
    simpa using ⟨hresV, hresD⟩
  | fuel + 1, b, e, res, k, step, R, he, hbV, hresV, hresD, hbD, hEq => by
    unfold powModGo at hEq
    cases h0 : Nat.beq e 0
    · rw [h0] at hEq
      dsimp only at hEq
      have hr : e % 2 = 0 ∨ e % 2 = 1 := by omega
      have hstep1 : ∃ res', (match Nat.beq (e % 2) 1 with | true => mulMod c res b | false => some res) = some res' ∧
          Valid c.q c.n res' ∧ f ∣ decode c.q c.n res' - base ^ (k + (e % 2) * step) := by
        rcases hr with h | h
        · simp only [h]
          exact ⟨res, rfl, hresV, by simpa using hresD⟩
        · simp only [h]
          cases hm : mulMod c res b with
          | none => simp [h, hm] at hEq
          | some res' =>
            have hms := mulMod_sound hc hresV hbV hm
            refine ⟨res', rfl, hms.1, ?_⟩
            have hd := dvd_mul_sub_mul hresD hbD
            rw [← pow_add] at hd
            simpa [one_mul] using dvd_sub_trans hms.2 hd
      obtain ⟨res', hres'_eq, hres'V, hres'D⟩ := hstep1
      rw [hres'_eq] at hEq
      dsimp only at hEq
      cases h0' : Nat.beq (e / 2) 0
      · rw [h0'] at hEq
        dsimp only at hEq
        cases hbb : mulMod c b b with
        | none => rw [hbb] at hEq; cases hEq
        | some b' =>
          rw [hbb] at hEq
          dsimp only at hEq
          have hbbs := mulMod_sound hc hbV hbV hbb
          have hb'D : f ∣ decode c.q c.n b' - base ^ (2 * step) := by
            have hd := dvd_mul_sub_mul hbD hbD
            rw [← pow_add, show step + step = 2 * step by ring] at hd
            exact dvd_sub_trans hbbs.2 hd
          have he2 : e / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
            omega
          have hrec := powModGo_sound hc fuel b' (e / 2) res' (k + (e % 2) * step) (2 * step) R
            he2 hbbs.1 hres'V hres'D hb'D hEq
          have hexp : k + (e % 2) * step + (e / 2) * (2 * step) = k + e * step := by
            have hdm := Nat.div_add_mod e 2
            nlinarith
          rwa [hexp] at hrec
      · rw [h0'] at hEq
        simp only [Option.some.injEq] at hEq
        subst hEq
        have he2 : e / 2 = 0 := Nat.beq_eq.mp h0'
        have he_eq : e = e % 2 := by omega
        rw [← he_eq] at hres'D
        exact ⟨hres'V, hres'D⟩
    · rw [h0] at hEq
      simp only [Option.some.injEq] at hEq
      subst hEq
      have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0
      simpa using ⟨hresV, hresD⟩

private def babyStepsGo (c : MulCtx) (g : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, acc => some acc.reverse
  | k + 1, cur, acc =>
    match mulMod c cur g with
    | none => none
    | some nxt => babyStepsGo c g k nxt (cur :: acc)

private lemma babyStepsGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {g : ℕ} (hgV : Valid c.q c.n g) :
    ∀ k cur acc res,
      Valid c.q c.n cur →
      f ∣ decode c.q c.n cur - (decode c.q c.n g) ^ acc.length →
      (∀ i (hi : i < acc.length),
        Valid c.q c.n (acc.reverse[i]'(by simpa using hi)) ∧
        f ∣ decode c.q c.n (acc.reverse[i]'(by simpa using hi)) - (decode c.q c.n g) ^ i) →
      babyStepsGo c g k cur acc = some res →
      res.length = acc.length + k ∧
      ∀ i (hi : i < res.length),
        Valid c.q c.n (res[i]'hi) ∧
        f ∣ decode c.q c.n (res[i]'hi) - (decode c.q c.n g) ^ i
  | 0, cur, acc, res, _, _, hacc, hEq => by
    simp only [babyStepsGo, Option.some.injEq] at hEq
    subst hEq
    refine ⟨by simp, fun i hi => hacc i (by simpa using hi)⟩
  | k + 1, cur, acc, res, hcurV, hcurD, hacc, hEq => by
    unfold babyStepsGo at hEq
    cases hm : mulMod c cur g with
    | none => rw [hm] at hEq; cases hEq
    | some nxt =>
      rw [hm] at hEq
      have hms := mulMod_sound hc hcurV hgV hm
      have hnxtD : f ∣ decode c.q c.n nxt - (decode c.q c.n g) ^ (cur :: acc).length := by
        have hd := dvd_mul_sub_mul hcurD (by simp : f ∣ decode c.q c.n g - decode c.q c.n g)
        simp only [List.length_cons, pow_succ]
        exact dvd_sub_trans hms.2 hd
      have hacc' : ∀ i (hi : i < (cur :: acc).length),
          Valid c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) ∧
          f ∣ decode c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) - (decode c.q c.n g) ^ i := by
        intro i hi
        simp only [List.reverse_cons]
        by_cases hlt : i < acc.length
        · have hget : (acc.reverse ++ [cur])[i]'(by simp; simp at hi; omega) =
              acc.reverse[i]'(by simpa using hlt) :=
            List.getElem_append_left (by simpa using hlt)
          rw [hget]
          exact hacc i hlt
        · have heqi : i = acc.length := by simp at hi; omega
          subst heqi
          have hget : (acc.reverse ++ [cur])[acc.length]'(by simp) = cur := by
            simp [List.getElem_append_right]
          rw [hget]
          exact ⟨hcurV, hcurD⟩
      have hrec := babyStepsGo_sound hc hgV k nxt (cur :: acc) res hms.1 hnxtD hacc' hEq
      simpa only [List.length_cons, show acc.length + 1 + k = acc.length + (k + 1) by omega] using hrec

private def linCombGo (c : MulCtx) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => swarN c acc
  | curH, b :: rest, acc =>
    let coeff := Nat.land curH c.mask80
    let acc' := match Nat.beq coeff 0 with | true => acc | false => acc + coeff * b
    linCombGo c (curH >>> 80) rest acc'

private lemma linCombGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {g : ℕ} (hgV : Valid c.q c.n g) :
    ∀ (bs : List ℕ) (h s0 acc k : ℕ),
      bs.length + k ≤ 25 →
      Valid c.q c.n h →
      Valid (k * c.q * c.q + 1) c.n acc →
      (∀ i (hi : i < bs.length),
        Valid c.q c.n (bs[i]'hi) ∧
        f ∣ decode c.q c.n (bs[i]'hi) - (decode c.q c.n g) ^ (i + k)) →
      let R := linCombGo c (h >>> (80 * (s0 + k))) bs acc
      Valid c.q c.n R ∧
      f ∣ decode c.q c.n R - (decode c.q c.n acc +
        ∑ i ∈ Finset.range bs.length,
          C ((lane80 h (s0 + k + i) : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (i + k))
  | [], h, s0, acc, k, hlen, _, haccV, _ => by
    dsimp only [linCombGo, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
    have hb : k * c.q * c.q + 1 ≤ 2 ^ 39 := by
      have hk : k ≤ 25 := by omega
      calc k * c.q * c.q + 1 ≤ 25 * 2 ^ 14 * 2 ^ 14 + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hk (le_of_lt hc.hq14)) (le_of_lt hc.hq14)) 1
        _ ≤ 2 ^ 39 := by decide
    have hs := swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hb haccV
    have hd := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hb haccV
    refine ⟨?_, ?_⟩
    · simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using hs.1
    · have hdeq : decode c.q c.n (swarN c acc) = decode c.q c.n acc := by
        simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using hd
      rw [hdeq, add_zero, sub_self]
      exact dvd_zero f
  | b :: rest, h, s0, acc, k, hlen, hhV, haccV, hbs => by
    unfold linCombGo
    dsimp only
    have hb0 := hbs 0 (by simp)
    have hcoeff_eq : Nat.land (h >>> (80 * (s0 + k))) c.mask80 = lane80 h (s0 + k) := by
      rw [hc.hmask80, land_two_pow_sub_one, lane80]
    have hcoeff_lt : lane80 h (s0 + k) < c.q := by
      by_cases hlt : s0 + k < c.n
      · exact hhV.2 (s0 + k) hlt
      · have hge : 2 ^ (80 * c.n) ≤ 2 ^ (80 * (s0 + k)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hhV.1 hge)]
        have := hc.hq2; omega
    have hshr : (h >>> (80 * (s0 + k))) >>> 80 = h >>> (80 * (s0 + (k + 1))) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 80 * (s0 + k) + 80 = 80 * (s0 + (k + 1)) by ring]
    set coeff := lane80 h (s0 + k)
    set acc' := match Nat.beq coeff 0 with | true => acc | false => acc + coeff * b
    have hacc'B : Valid ((k + 1) * c.q * c.q + 1) c.n acc' ∧
        decode c.q c.n acc' = decode c.q c.n acc + C ((coeff : ℕ) : ZMod c.q) * decode c.q c.n b := by
      dsimp only [acc']
      cases h0 : Nat.beq coeff 0
      · have hpos : 0 < coeff := by
          have : coeff ≠ 0 := fun hz => by simp [hz] at h0
          omega
        have hcb_le : coeff * c.q ≤ 2 ^ 80 := by
          calc coeff * c.q ≤ 2 ^ 14 * 2 ^ 14 :=
                Nat.mul_le_mul (le_of_lt (lt_trans hcoeff_lt hc.hq14)) (le_of_lt hc.hq14)
            _ ≤ 2 ^ 80 := by decide
        have hmulV := (valid_mul_scalar hcb_le hpos hb0.1).1
        have hmulD := decode_mul_scalar (q := c.q) hcb_le hpos hb0.1
        have hadd_le : (k * c.q * c.q + 1) + coeff * c.q ≤ (k + 1) * c.q * c.q + 1 := by
          have : coeff * c.q ≤ c.q * c.q := Nat.mul_le_mul_right c.q (le_of_lt hcoeff_lt)
          nlinarith
        have hadd_80 : (k * c.q * c.q + 1) + coeff * c.q ≤ 2 ^ 80 := by
          have hk : k + 1 ≤ 25 := by simp only [List.length_cons] at hlen; omega
          calc (k * c.q * c.q + 1) + coeff * c.q ≤ (k + 1) * c.q * c.q + 1 := hadd_le
            _ ≤ 25 * 2 ^ 14 * 2 ^ 14 + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hk (le_of_lt hc.hq14)) (le_of_lt hc.hq14)) 1
            _ ≤ 2 ^ 80 := by decide
        have hv := valid_mono hadd_le (valid_add hadd_80 haccV hmulV).1
        have hd := decode_add (q := c.q) hadd_80 haccV hmulV
        rw [hmulD] at hd
        exact ⟨hv, hd⟩
      · have hz : coeff = 0 := Nat.beq_eq.mp h0
        refine ⟨valid_mono (by nlinarith) haccV, ?_⟩
        simp [hz]
    have hbs' : ∀ i (hi : i < rest.length),
        Valid c.q c.n (rest[i]'hi) ∧
        f ∣ decode c.q c.n (rest[i]'hi) - (decode c.q c.n g) ^ (i + (k + 1)) := by
      intro i hi
      have h := hbs (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, show i + 1 + k = i + (k + 1) by omega] using h
    have hrec := linCombGo_sound hc hgV rest h s0 acc' (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hhV hacc'B.1 hbs'
    rw [hcoeff_eq, hshr]
    refine ⟨hrec.1, ?_⟩
    have hsum_split : ∑ i ∈ Finset.range (b :: rest).length,
        C ((lane80 h (s0 + k + i) : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (i + k) =
        C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k +
        ∑ i ∈ Finset.range rest.length,
          C ((lane80 h (s0 + (k + 1) + i) : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (i + (k + 1)) := by
      rw [List.length_cons, Finset.sum_range_succ', add_comm]
      simp only [add_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show s0 + k + (i + 1) = s0 + (k + 1) + i by omega,
        show i + 1 + k = i + (k + 1) by omega]
    rw [hsum_split]
    have hdiff : decode c.q c.n acc' - (decode c.q c.n acc + C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k) =
        C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n b - (decode c.q c.n g) ^ k) := by
      rw [hacc'B.2]; ring
    have hd1 : f ∣ decode c.q c.n acc' - (decode c.q c.n acc + C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k) := by
      rw [hdiff]; exact dvd_mul_of_dvd_right (by simpa using hb0.2) _
    have htotal := dvd_add hrec.2 hd1
    convert htotal using 1
    ring

private def giantGo (c : MulCtx) (h G : ℕ) (bs : List ℕ) (s numBlocks : ℕ) : ℕ → ℕ → Option ℕ
  | 0, acc => some acc
  | j + 1, acc =>
    let L := linCombGo c (h >>> (80 * (j * s))) bs 0
    match (match Nat.beq (j + 1) numBlocks with
      | true => some L
      | false =>
        match mulMod c acc G with
        | none => none
        | some prod => some (swarN c (prod + L))) with
    | none => none
    | some acc' => giantGo c h G bs s numBlocks j acc'

private lemma giantGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {h g G : ℕ} {bs : List ℕ} {s numBlocks : ℕ}
    (hs_len : bs.length = s) (hs_le : s ≤ 25) (hnb_pos : 0 < numBlocks)
    (hhV : Valid c.q c.n h) (hgV : Valid c.q c.n g) (hGV : Valid c.q c.n G)
    (hGD : f ∣ decode c.q c.n G - (decode c.q c.n g) ^ s)
    (hbs : ∀ i (hi : i < bs.length),
      Valid c.q c.n (bs[i]'hi) ∧
      f ∣ decode c.q c.n (bs[i]'hi) - (decode c.q c.n g) ^ i) :
    ∀ j acc R : ℕ,
      j ≤ numBlocks →
      Valid c.q c.n acc →
      (j < numBlocks →
        f ∣ decode c.q c.n acc -
          ∑ k ∈ Finset.Ico (j * s) (numBlocks * s),
            C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s)) →
      giantGo c h G bs s numBlocks j acc = some R →
      Valid c.q c.n R ∧
      f ∣ decode c.q c.n R -
        ∑ k ∈ Finset.range (numBlocks * s),
          C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k
  | 0, acc, R, _, haccV, haccD, hEq => by
    simp only [giantGo, Option.some.injEq] at hEq
    subst hEq
    have h0 := haccD hnb_pos
    simp only [zero_mul, Nat.sub_zero, Nat.Ico_zero_eq_range] at h0
    exact ⟨haccV, h0⟩
  | j + 1, acc, R, hjle, haccV, haccD, hEq => by
    unfold giantGo at hEq
    dsimp only at hEq
    have h0V : Valid (0 * c.q * c.q + 1) c.n 0 := ⟨by positivity, fun _ _ => by simp [lane80_eq_div]⟩
    have hL := linCombGo_sound hc hgV bs h (j * s) 0 0 (by omega) hhV h0V (by simpa using hbs)
    set L := linCombGo c (h >>> (80 * (j * s))) bs 0
    have hL_sum : f ∣ decode c.q c.n L -
        ∑ k ∈ Finset.Ico (j * s) ((j + 1) * s),
          C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
      have h0dec : decode c.q c.n 0 = 0 := by simp [decode, lane80_eq_div]
      have hL2 := hL.2
      simp only [add_zero, h0dec, zero_add] at hL2
      convert hL2 using 2
      symm
      rw [hs_len]
      refine Finset.sum_nbij' (fun i => j * s + i) (fun k => k - j * s) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
        have : (j + 1) * s = j * s + s := by ring
        omega
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        have : (j + 1) * s = j * s + s := by ring
        omega
      · intro i _; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro i _; simp
    cases htop : Nat.beq (j + 1) numBlocks
    · rw [htop] at hEq
      dsimp only at hEq
      have hlt : j + 1 < numBlocks := by
        have hne : j + 1 ≠ numBlocks := fun he => by simp [he] at htop
        omega
      cases hmul : mulMod c acc G with
      | none => rw [hmul] at hEq; cases hEq
      | some prod =>
        rw [hmul] at hEq
        dsimp only at hEq
        have hms := mulMod_sound hc haccV hGV hmul
        have hL_eq : L = linCombGo c (h >>> (80 * (j * s + 0))) bs 0 := by simp [L]
        have hL1 : Valid c.q c.n L := hL_eq.symm ▸ hL.1
        have hq2_39 : c.q + c.q ≤ 2 ^ 39 := by have := hc.hq14; omega
        have hq2_80 : c.q + c.q ≤ 2 ^ 80 := le_trans hq2_39 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))
        have haddV := (valid_add hq2_80 hms.1 hL1).1
        have haddD := decode_add (q := c.q) hq2_80 hms.1 hL1
        have hswV : Valid c.q c.n (swarN c (prod + L)) := by
          simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
            (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 haddV).1
        have hswD : decode c.q c.n (swarN c (prod + L)) = decode c.q c.n prod + decode c.q c.n L := by
          rw [← haddD]
          simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
            decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 haddV
        have hacc'D : f ∣ decode c.q c.n (swarN c (prod + L)) -
            ∑ k ∈ Finset.Ico (j * s) (numBlocks * s),
              C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
          have hIco_split : Finset.Ico (j * s) (numBlocks * s) =
              Finset.Ico (j * s) ((j + 1) * s) ∪ Finset.Ico ((j + 1) * s) (numBlocks * s) := by
            have h1 : j * s ≤ (j + 1) * s := Nat.mul_le_mul_right s (by omega)
            have h2 : (j + 1) * s ≤ numBlocks * s := Nat.mul_le_mul_right s (by omega)
            ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ico (j * s) ((j + 1) * s))
              (Finset.Ico ((j + 1) * s) (numBlocks * s)) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [Finset.mem_Ico] at hk1 hk2; omega
          rw [hIco_split, Finset.sum_union hdisj, hswD]
          have hprodD : f ∣ decode c.q c.n prod -
              ∑ k ∈ Finset.Ico ((j + 1) * s) (numBlocks * s),
                C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
            have hd := dvd_sub_trans hms.2 (dvd_mul_sub_mul (haccD hlt) hGD)
            convert hd using 2
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [Finset.mem_Ico] at hk
            rw [mul_assoc, ← pow_add, show k - (j + 1) * s + s = k - j * s by
              have : (j + 1) * s = j * s + s := by ring
              omega]
          have htot := dvd_add hL_sum hprodD
          convert htot using 1; ring
        exact giantGo_sound hc hs_len hs_le hnb_pos hhV hgV hGV hGD hbs j (swarN c (prod + L)) R
          (by omega) hswV (fun _ => hacc'D) hEq
    · rw [htop] at hEq
      dsimp only at hEq
      have heqnb : j + 1 = numBlocks := Nat.beq_eq.mp htop
      have hL_sum' : f ∣ decode c.q c.n L -
          ∑ k ∈ Finset.Ico (j * s) (numBlocks * s),
            C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
        rwa [← heqnb]
      exact giantGo_sound hc hs_len hs_le hnb_pos hhV hgV hGV hGD hbs j L R
        (by omega) hL.1 (fun _ => hL_sum') hEq

private def compMod (c : MulCtx) (s : ℕ) (h g : ℕ) : Option ℕ :=
  match babyStepsGo c g (s + 1) 1 [] with
  | none => none
  | some bsFull =>
    let G := bsFull.getLastD 1
    let bs := bsFull.take s
    let numBlocks := (c.n + s - 1) / s
    giantGo c h G bs s numBlocks numBlocks 0

private lemma compMod_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {s h g R : ℕ} (hs1 : 1 ≤ s) (hs25 : s ≤ 25)
    (hhV : Valid c.q c.n h) (hgV : Valid c.q c.n g)
    (hres : compMod c s h g = some R) :
    Valid c.q c.n R ∧ f ∣ decode c.q c.n R - (decode c.q c.n h).comp (decode c.q c.n g) := by
  unfold compMod at hres
  cases hbsFull : babyStepsGo c g (s + 1) 1 [] with
  | none => rw [hbsFull] at hres; cases hres
  | some bsFull =>
    rw [hbsFull] at hres
    dsimp only at hres
    have h1V : Valid c.q c.n 1 := by
      refine ⟨lt_of_lt_of_le (by decide : 1 < 2 ^ 80) (Nat.pow_le_pow_right (by decide) (by have := hc.hn2; omega)),
        fun i _ => ?_⟩
      cases i with
      | zero => rw [lane80_eq_div]; simp; exact hc.hq2
      | succ i =>
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp; have := hc.hq2; omega
    have h1D : decode c.q c.n 1 = 1 := by
      unfold decode
      rw [Finset.sum_eq_single 0]
      · rw [lane80_eq_div]; simp
      · intro i _ hi
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp
      · intro h0; simp only [Finset.mem_range] at h0; have := hc.hn2; omega
    have hbs := babyStepsGo_sound hc hgV (s + 1) 1 [] bsFull h1V
      (by simp [h1D]) (fun _ hi => by simp at hi) hbsFull
    have hlen : bsFull.length = s + 1 := by simpa using hbs.1
    set G := bsFull.getLastD 1
    have hgetLastD : ∀ (l : List ℕ) (d : ℕ) (h : l ≠ []), l.getLastD d = l.getLast h := by
      intro l
      induction l with
      | nil => intro _ h; exact (h rfl).elim
      | cons a t ih =>
        intro d _
        cases t with
        | nil => rfl
        | cons b t' =>
          change (b :: t').getLastD a = (a :: b :: t').getLast (List.cons_ne_nil a (b :: t'))
          rw [List.getLast_cons (List.cons_ne_nil b t')]
          exact ih a (List.cons_ne_nil b t')
    have hGeq : G = bsFull[s]'(by omega) := by
      dsimp only [G]
      have hne : bsFull ≠ [] := fun h => by simp [h] at hlen
      rw [hgetLastD bsFull 1 hne, List.getLast_eq_getElem]
      congr 1; omega
    have hGs := hbs.2 s (by omega)
    rw [← hGeq] at hGs
    set bs := bsFull.take s
    have hbs_len : bs.length = s := by simp [bs, hlen]
    have hbs_s : ∀ i (hi : i < bs.length),
        Valid c.q c.n (bs[i]'hi) ∧ f ∣ decode c.q c.n (bs[i]'hi) - (decode c.q c.n g) ^ i := by
      intro i hi
      have hlt : i < s := by omega
      have hget : bs[i]'hi = bsFull[i]'(by omega) := List.getElem_take
      rw [hget]
      exact hbs.2 i (by omega)
    set numBlocks := (c.n + s - 1) / s
    have hnb_pos : 0 < numBlocks := by
      dsimp only [numBlocks]
      exact Nat.div_pos (by have := hc.hn2; omega) hs1
    have hnb_ge : c.n ≤ numBlocks * s := by
      dsimp only [numBlocks]
      have hdm : s * ((c.n + s - 1) / s) + (c.n + s - 1) % s = c.n + s - 1 := Nat.div_add_mod (c.n + s - 1) s
      have hm : (c.n + s - 1) % s < s := Nat.mod_lt (c.n + s - 1) hs1
      have hcomm : s * ((c.n + s - 1) / s) = ((c.n + s - 1) / s) * s := mul_comm _ _
      omega
    have h0V : Valid c.q c.n 0 := ⟨by positivity, fun _ _ => by simp [lane80_eq_div]; have := hc.hq2; omega⟩
    have hgiant := giantGo_sound hc hbs_len hs25 hnb_pos hhV hgV hGs.1 hGs.2 hbs_s numBlocks 0 R
      (le_refl numBlocks) h0V (fun hlt => by omega) hres
    refine ⟨hgiant.1, ?_⟩
    have hcomp_eq : (decode c.q c.n h).comp (decode c.q c.n g) =
        ∑ k ∈ Finset.range (numBlocks * s),
          C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k := by
      unfold decode
      rw [Polynomial.sum_comp]
      have hsub : Finset.range c.n ⊆ Finset.range (numBlocks * s) := Finset.range_mono hnb_ge
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
      · intro k hk1 hk2
        simp only [Finset.mem_range] at hk1 hk2
        have hge : 2 ^ (80 * c.n) ≤ 2 ^ (80 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hhV.1 hge)]
        simp
    rw [hcomp_eq]
    exact hgiant.2

private def findDegGo (mask80 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, v =>
    match Nat.beq (Nat.land (v >>> (80 * (d + 1))) mask80) 0 with
    | true => findDegGo mask80 d v
    | false => d + 1

private def gcdGo (c : MulCtx) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a, da, b, db =>
    match Nat.beq b 0 with
    | true => Nat.blt 0 a && Nat.blt a c.q
    | false =>
      match Nat.blt da db with
      | true => gcdGo c fuel b db a da
      | false =>
        if Nat.ble da c.n && Nat.beq (b >>> (80 * (db + 1))) 0 then
          let la := Nat.land (a >>> (80 * da)) c.mask80
          let lb := Nat.land (b >>> (80 * db)) c.mask80
          let a' := swarN1 c (lb * a + (((c.q - la) * b) <<< (80 * (da - db))))
          match Nat.beq a' 0 with
          | true => Nat.blt 0 b && Nat.blt b c.q
          | false =>
            let da' := findDegGo c.mask80 (da - 1) a'
            gcdGo c fuel a' da' b db
        else false

private lemma isUnit_decode_const {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {a : ℕ} (ha0 : 0 < a) (haq : a < c.q) :
    IsUnit (decode c.q (c.n + 1) a) := by
  have hdec : decode c.q (c.n + 1) a = C (a : ZMod c.q) := by
    unfold decode
    rw [Finset.sum_eq_single 0]
    · rw [lane80_eq_div, mul_zero, pow_zero, Nat.div_one]
      have ha80 : a < 2 ^ 80 := lt_trans haq (lt_trans hc.hq14 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 14 < 80)))
      rw [Nat.mod_eq_of_lt ha80, pow_zero, mul_one]
    · intro i _ hi
      rw [lane80_eq_div]
      have h14_80 : 2 ^ 14 < 2 ^ 80 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 14 < 80)
      have ha80 : a < 2 ^ (80 * i) := lt_of_lt_of_le (lt_trans haq (lt_trans hc.hq14 h14_80))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 80 ≤ 80 * i))
      rw [Nat.div_eq_of_lt ha80]; simp
    · intro h0; simp only [Finset.mem_range] at h0; omega
  rw [hdec]
  have hne : (a : ZMod c.q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff a c.q).mp hz
    have hle := Nat.le_of_dvd ha0 hd
    omega
  exact (isUnit_iff_ne_zero.mpr hne).map C

private lemma gcdGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] :
    ∀ fuel a da b db : ℕ,
      Valid c.q (c.n + 1) a → Valid c.q (c.n + 1) b →
      gcdGo c fuel a da b db = true →
      IsCoprime (decode c.q (c.n + 1) a) (decode c.q (c.n + 1) b)
  | 0, _, _, _, _, _, _, h => by simp [gcdGo] at h
  | fuel + 1, a, da, b, db, haV, hbV, h => by
    unfold gcdGo at h
    cases hb0 : Nat.beq b 0
    · rw [hb0] at h; dsimp only at h
      cases hlt : Nat.blt da db
      · rw [hlt] at h; dsimp only at h
        by_cases hchk : (Nat.ble da c.n && Nat.beq (b >>> (80 * (db + 1))) 0) = true
        · rw [if_pos hchk] at h
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hchk
          rcases hchk with ⟨hda_le, hb_hi⟩
          have hdb_le : db ≤ da := by
            have hnot : ¬ da < db := fun hc' => by simp [Nat.blt_eq.mpr hc'] at hlt
            omega
          have hq0 : 0 < c.q := by have := hc.hq2; omega
          set la := Nat.land (a >>> (80 * da)) c.mask80
          set lb := Nat.land (b >>> (80 * db)) c.mask80
          have hla_eq : la = lane80 a da := by dsimp only [la]; rw [hc.hmask80, land_two_pow_sub_one, lane80]
          have hlb_eq : lb = lane80 b db := by dsimp only [lb]; rw [hc.hmask80, land_two_pow_sub_one, lane80]
          have hla_lt : la < c.q := by rw [hla_eq]; exact haV.2 da (by omega)
          have hlb_lt : lb < c.q := by rw [hlb_eq]; exact hbV.2 db (by omega)
          -- b < 2^(80 * (db + 1)), so b is Valid q (db + 1)
          have hb_lt : b < 2 ^ (80 * (db + 1)) := by
            rw [Nat.shiftRight_eq_div_pow] at hb_hi
            exact (Nat.div_eq_zero_iff_lt (by positivity : 0 < 2 ^ (80 * (db + 1)))).mp hb_hi
          have hbV_small : Valid c.q (db + 1) b := ⟨hb_lt, fun i hi => hbV.2 i (by omega)⟩
          have hq_sub_pos : 0 < c.q - la := by omega
          have hq_sub_le : (c.q - la) * c.q ≤ 2 ^ 38 := by
            calc (c.q - la) * c.q ≤ 2 ^ 14 * 2 ^ 14 :=
                  Nat.mul_le_mul (by have := hc.hq14; omega) (le_of_lt hc.hq14)
              _ ≤ 2 ^ 38 := by decide
          have hqbV := (valid_mul_scalar (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hq_sub_pos hbV_small).1
          have hqbD := decode_mul_scalar (q := c.q) (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hq_sub_pos hbV_small
          have hshV := (valid_shiftLeft (s := da - db) (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) (Nat.mul_pos hq_sub_pos hq0) hqbV).1
          have hshD := decode_shiftLeft (q := c.q) (s := da - db) (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) (Nat.mul_pos hq_sub_pos hq0) hqbV
          have hlen_eq : db + 1 + (da - db) = da + 1 := by omega
          have hshV' : Valid ((c.q - la) * c.q) (c.n + 1) (((c.q - la) * b) <<< (80 * (da - db))) :=
            valid_weaken_len (by omega) (Nat.mul_pos hq_sub_pos hq0) hshV
          have hshD' : decode c.q (c.n + 1) (((c.q - la) * b) <<< (80 * (da - db))) =
              C (((c.q - la : ℕ) : ZMod c.q)) * decode c.q (c.n + 1) b * X ^ (da - db) := by
            rw [decode_weaken_len (by omega : db + 1 + (da - db) ≤ c.n + 1) hshV.1, hshD, hqbD,
              decode_weaken_len (by omega : db + 1 ≤ c.n + 1) hb_lt]
          -- lb * a (handle lb = 0 or lb > 0 cleanly!)
          have hlba : Valid (c.q * c.q) (c.n + 1) (lb * a) ∧
              decode c.q (c.n + 1) (lb * a) = C (lb : ZMod c.q) * decode c.q (c.n + 1) a := by
            by_cases hlb0 : lb = 0
            · rw [hlb0, zero_mul, Nat.cast_zero, map_zero, zero_mul]
              refine ⟨⟨by positivity, fun _ _ => by simp [lane80_eq_div]; positivity⟩, ?_⟩
              simp [decode, lane80_eq_div]
            · have hle : lb * c.q ≤ c.q * c.q := Nat.mul_le_mul_right c.q (le_of_lt hlb_lt)
              have h80 : lb * c.q ≤ 2 ^ 80 := by
                calc lb * c.q ≤ 2 ^ 14 * 2 ^ 14 :=
                      Nat.mul_le_mul (le_of_lt (lt_trans hlb_lt hc.hq14)) (le_of_lt hc.hq14)
                  _ ≤ 2 ^ 80 := by decide
              exact ⟨valid_mono hle (valid_mul_scalar h80 (by omega) haV).1,
                decode_mul_scalar (q := c.q) h80 (by omega) haV⟩
          have hsum_le : c.q * c.q + (c.q - la) * c.q ≤ 2 ^ 39 := by
            calc c.q * c.q + (c.q - la) * c.q ≤ 2 ^ 14 * 2 ^ 14 + 2 ^ 14 * 2 ^ 14 :=
                  Nat.add_le_add (Nat.mul_le_mul (le_of_lt hc.hq14) (le_of_lt hc.hq14))
                    (Nat.mul_le_mul (by have := hc.hq14; omega) (le_of_lt hc.hq14))
              _ ≤ 2 ^ 39 := by decide
          have hsumV := (valid_add (le_trans hsum_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hlba.1 hshV').1
          have hsumD := decode_add (q := c.q) (le_trans hsum_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hlba.1 hshV'
          set a' := swarN1 c (lb * a + (((c.q - la) * b) <<< (80 * (da - db))))
          have ha'V : Valid c.q (c.n + 1) a' := by
            simpa [a', swarN1, hc.hmu, hc.hm40_N1, hc.hsmN1, hc.hbiN1] using
              (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_le hsumV).1
          have ha'D : decode c.q (c.n + 1) a' =
              C (lb : ZMod c.q) * decode c.q (c.n + 1) a +
              C ((c.q - la : ℕ) : ZMod c.q) * decode c.q (c.n + 1) b * X ^ (da - db) := by
            have hd := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_le hsumV
            have hd' : decode c.q (c.n + 1) a' = decode c.q (c.n + 1) (lb * a + (((c.q - la) * b) <<< (80 * (da - db)))) := by
              simpa [a', swarN1, hc.hmu, hc.hm40_N1, hc.hsmN1, hc.hbiN1] using hd
            rw [hd', hsumD, hlba.2, hshD']
          cases ha'0 : Nat.beq a' 0
          · rw [ha'0] at h; dsimp only at h
            have hcop := gcdGo_sound hc fuel a' (findDegGo c.mask80 (da - 1) a') b db ha'V hbV h
            rcases hcop with ⟨u, v, huv⟩
            refine ⟨u * C (lb : ZMod c.q),
              v + u * C ((c.q - la : ℕ) : ZMod c.q) * X ^ (da - db), ?_⟩
            rw [ha'D] at huv
            linear_combination huv
          · rw [ha'0] at h
            simp only [Bool.and_eq_true, Nat.blt_eq] at h
            obtain ⟨u, hu⟩ := isUnit_decode_const hc h.1 h.2; exact ⟨0, ↑u⁻¹, by rw [← hu]; simp⟩
        · rw [if_neg hchk] at h; cases h
      · rw [hlt] at h; dsimp only at h
        exact (gcdGo_sound hc fuel b db a da hbV haV h).symm
    · rw [hb0] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨u, hu⟩ := isUnit_decode_const hc h.1 h.2; exact ⟨↑u⁻¹, 0, by rw [← hu]; simp⟩

/-! ### Part 6: Small Primality & Prime-Factor Completeness -/

private def isPrimeSmallGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else isPrimeSmallGo n fuel (d + 2)

private def isPrimeSmall (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if Nat.beq n 2 then true
  else if Nat.beq (n % 2) 0 then false
  else isPrimeSmallGo n 100 3

private lemma isPrimeSmallGo_sound (n : ℕ) (hodd : n % 2 = 1) :
    ∀ fuel d : ℕ, d % 2 = 1 → 3 ≤ d →
      isPrimeSmallGo n fuel d = true →
      ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, _, _, _, h => by simp [isPrimeSmallGo] at h
  | fuel + 1, d, hd_odd, hd3, h => by
    unfold isPrimeSmallGo at h
    by_cases hlt : Nat.blt n (d * d) = true
    · intro k hk1 hk2 _
      have hlt' : n < d * d := Nat.blt_eq.mp hlt
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [if_neg hlt] at h
      by_cases hdiv : Nat.beq (n % d) 0 = true
      · rw [if_pos hdiv] at h; cases h
      · rw [if_neg hdiv] at h
        intro k hk1 hk2 hdvd
        by_cases hk_eq : k = d
        · subst hk_eq
          have hmod : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hdiv (Nat.beq_eq.mpr hmod)
        · by_cases hk_even : k % 2 = 0
          · have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk_even
            have h2n : 2 ∣ n := h2.trans hdvd
            omega
          · exact isPrimeSmallGo_sound n hodd fuel (d + 2) (by omega) (by omega) h k (by omega) hk2 hdvd

private lemma isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  by_cases hlt : Nat.blt n 2 = true
  · rw [if_pos hlt] at h; cases h
  · rw [if_neg hlt] at h
    by_cases h2 : Nat.beq n 2 = true
    · have : n = 2 := Nat.beq_eq.mp h2
      subst this; exact Nat.prime_two
    · rw [if_neg h2] at h
      by_cases hev : Nat.beq (n % 2) 0 = true
      · rw [if_pos hev] at h; cases h
      · rw [if_neg hev] at h
        have hn3 : 3 ≤ n := by
          have : ¬ n < 2 := fun hc => hlt (Nat.blt_eq.mpr hc)
          have : n ≠ 2 := fun hc => h2 (Nat.beq_eq.mpr hc)
          omega
        have hodd : n % 2 = 1 := by
          have : n % 2 ≠ 0 := fun hc => hev (Nat.beq_eq.mpr hc)
          omega
        rw [Nat.prime_def]
        refine ⟨by omega, fun d hd => ?_⟩
        by_contra hne
        push Not at hne
        rcases hne with ⟨hd1, hdn⟩
        have hd2 : 2 ≤ d := by
          have hd0 : d ≠ 0 := fun hz => by subst hz; simp at hd; omega
          omega
        obtain ⟨m, hm⟩ := hd
        have hm2 : 2 ≤ m := by
          by_contra hm1
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> omega
        set k := min d m
        have hk2 : 2 ≤ k := le_min hd2 hm2
        have hkdvd : k ∣ n := by
          rcases min_cases d m with ⟨heq, _⟩ | ⟨heq, _⟩
          · dsimp only [k]; rw [heq]; exact ⟨m, hm⟩
          · dsimp only [k]; rw [heq]; exact ⟨d, by linarith⟩
        have hksq : k * k ≤ n := by
          have : k * k ≤ d * m := Nat.mul_le_mul (min_le_left d m) (min_le_right d m)
          omega
        have hkodd : k % 2 = 1 := by
          by_contra hk_ev
          have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          have h2n : 2 ∣ n := h2k.trans hkdvd
          omega
        exact isPrimeSmallGo_sound n hodd 100 3 (by decide) (by decide) h k (by omega) hksq hkdvd

private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if Nat.beq (n % r) 0 then stripFactor r fuel (n / r) else n

private def stripAll : List ℕ → ℕ → ℕ
  | [], n => n
  | r :: rest, n => stripAll rest (stripFactor r 10 n)

private def allPrimeSmall : List ℕ → Bool
  | [] => true
  | r :: rest => isPrimeSmall r && allPrimeSmall rest

private lemma stripFactor_dvd (r : ℕ) (hr : 1 ≤ r) :
    ∀ fuel n : ℕ, n ∣ r ^ fuel * stripFactor r fuel n
  | 0, n => by simp [stripFactor]
  | fuel + 1, n => by
    unfold stripFactor
    split_ifs with h0
    · have hdiv : r ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h0)
      have ih := stripFactor_dvd r hr fuel (n / r)
      have hmul : r * (n / r) = n := Nat.mul_div_cancel' hdiv
      calc n = r * (n / r) := hmul.symm
        _ ∣ r * (r ^ fuel * stripFactor r fuel (n / r)) := Nat.mul_dvd_mul_left r ih
        _ = r ^ (fuel + 1) * stripFactor r fuel (n / r) := by rw [pow_succ', mul_assoc]
    · exact dvd_mul_of_dvd_right (dvd_refl n) _

private lemma prime_dvd_of_stripAll_eq_one :
    ∀ (pfs : List ℕ) (n r : ℕ), (∀ p ∈ pfs, Nat.Prime p) →
      r.Prime → r ∣ n → stripAll pfs n = 1 → r ∈ pfs := by
  intro pfs
  induction pfs with
  | nil =>
    intro n r _ hr hdvd h1
    simp only [stripAll] at h1
    subst h1
    exact (hr.not_dvd_one hdvd).elim
  | cons p rest ih =>
    intro n r hp hr hdvd h1
    simp only [stripAll] at h1
    have hp_prime : p.Prime := hp p (by simp)
    have hsf := stripFactor_dvd p hp_prime.one_le 10 n
    have hr_mul : r ∣ p ^ 10 * stripFactor p 10 n := hdvd.trans hsf
    rcases hr.dvd_mul.mp hr_mul with hpow | hrem
    · have hrp : r ∣ p := hr.dvd_of_dvd_pow hpow
      have heq : r = p := ((hp_prime.dvd_iff_eq hr.ne_one).mp hrp).symm
      subst heq; simp
    · exact List.mem_cons_of_mem p (ih (stripFactor p 10 n) r (fun x hx => hp x (by simp [hx])) hr hrem h1)

/-! ### Part 7: Frobenius Power Chain & Complete Per-`n` Verifier -/

private def isqrtGo (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if Nat.ble n (k * k) then k else isqrtGo n f (k + 1)

private def buildFrobGo (c : MulCtx) (s lim : ℕ) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, acc => some acc.reverse
  | k + 1, m, cur, acc =>
    if Nat.blt lim (2 * m) then some (cur :: acc).reverse
    else
      match compMod c s cur cur with
      | none => none
      | some nxt => buildFrobGo c s lim k (2 * m) nxt (cur :: acc)

private lemma buildFrobGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {s lim : ℕ} (hs1 : 1 ≤ s) (hs25 : s ≤ 25) :
    ∀ k cur acc res,
      Valid c.q c.n cur →
      f ∣ decode c.q c.n cur - X ^ (c.q ^ (2 ^ acc.length)) →
      (∀ i (hi : i < acc.length),
        Valid c.q c.n (acc.reverse[i]'(by simpa using hi)) ∧
        f ∣ decode c.q c.n (acc.reverse[i]'(by simpa using hi)) - X ^ (c.q ^ (2 ^ i))) →
      buildFrobGo c s lim k (2 ^ acc.length) cur acc = some res →
      (lim < 2 ^ (acc.length + k) → lim < 2 ^ res.length) ∧
      ∀ i (hi : i < res.length),
        Valid c.q c.n (res[i]'hi) ∧
        f ∣ decode c.q c.n (res[i]'hi) - X ^ (c.q ^ (2 ^ i))
  | 0, cur, acc, res, _, _, hacc, hEq => by
    simp only [buildFrobGo, Option.some.injEq] at hEq
    subst hEq
    refine ⟨by simp, fun i hi => hacc i (by simpa using hi)⟩
  | k + 1, cur, acc, res, hcurV, hcurD, hacc, hEq => by
    unfold buildFrobGo at hEq
    split_ifs at hEq with hstop
    · simp only [Option.some.injEq] at hEq
      subst hEq
      have hlt : lim < 2 * 2 ^ acc.length := Nat.blt_eq.mp hstop
      refine ⟨fun _ => by
        simp only [List.length_reverse, List.length_cons, pow_succ']
        exact hlt, fun i hi => ?_⟩
      simp only [List.reverse_cons]
      by_cases hlti : i < acc.length
      · have hget : (acc.reverse ++ [cur])[i]'(by simp; simp at hi; omega) =
            acc.reverse[i]'(by simpa using hlti) := List.getElem_append_left (by simpa using hlti)
        rw [hget]; exact hacc i hlti
      · have heqi : i = acc.length := by simp at hi; omega
        subst heqi
        have hget : (acc.reverse ++ [cur])[acc.length]'(by simp) = cur := by
          simp [List.getElem_append_right]
        rw [hget]; exact ⟨hcurV, hcurD⟩
    · cases hcm : compMod c s cur cur with
      | none => rw [hcm] at hEq; cases hEq
      | some nxt =>
        rw [hcm] at hEq
        have hcms := compMod_sound hc hs1 hs25 hcurV hcurV hcm
        have hnxtD : f ∣ decode c.q c.n nxt - X ^ (c.q ^ (2 ^ (cur :: acc).length)) := by
          have hfrob := frob_comp_mod hcurD hcurD
          have hexp : 2 ^ acc.length + 2 ^ acc.length = 2 ^ (cur :: acc).length := by
            simp [pow_succ]; ring
          rw [hexp] at hfrob
          exact dvd_sub_trans hcms.2 hfrob
        have hacc' : ∀ i (hi : i < (cur :: acc).length),
            Valid c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) ∧
            f ∣ decode c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) - X ^ (c.q ^ (2 ^ i)) := by
          intro i hi
          simp only [List.reverse_cons]
          by_cases hlti : i < acc.length
          · have hget : (acc.reverse ++ [cur])[i]'(by simp; simp at hi; omega) =
                acc.reverse[i]'(by simpa using hlti) := List.getElem_append_left (by simpa using hlti)
            rw [hget]; exact hacc i hlti
          · have heqi : i = acc.length := by simp at hi; omega
            subst heqi
            have hget : (acc.reverse ++ [cur])[acc.length]'(by simp) = cur := by
              simp [List.getElem_append_right]
            rw [hget]; exact ⟨hcurV, hcurD⟩
        have hpow2 : 2 * 2 ^ acc.length = 2 ^ (cur :: acc).length := by
          simp [pow_succ']
        rw [hpow2] at hEq
        have hrec := buildFrobGo_sound hc hs1 hs25 k nxt (cur :: acc) res hcms.1 hnxtD hacc' hEq
        simpa only [List.length_cons, show acc.length + 1 + k = acc.length + (k + 1) by omega] using hrec

private def frobPowGo (c : MulCtx) (s : ℕ) : ℕ → List ℕ → ℕ → Bool → Option ℕ
  | _, [], res, _ => some res
  | e, fk :: rest, res, first =>
    if Nat.beq e 0 then some res
    else if Nat.beq (e % 2) 1 then
      match (if first then some fk else compMod c s res fk) with
      | none => none
      | some res' => frobPowGo c s (e / 2) rest res' false
    else frobPowGo c s (e / 2) rest res first

private lemma frobPowGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {s : ℕ} (hs1 : 1 ≤ s) (hs25 : s ≤ 25) :
    ∀ fs e res first k accExp R,
      e < 2 ^ fs.length →
      (first = true → accExp = 0) →
      Valid c.q c.n res →
      f ∣ decode c.q c.n res - X ^ (c.q ^ accExp) →
      (∀ i (hi : i < fs.length),
        Valid c.q c.n (fs[i]'hi) ∧
        f ∣ decode c.q c.n (fs[i]'hi) - X ^ (c.q ^ (2 ^ (i + k)))) →
      frobPowGo c s e fs res first = some R →
      Valid c.q c.n R ∧ f ∣ decode c.q c.n R - X ^ (c.q ^ (accExp + e * 2 ^ k))
  | [], e, res, _, k, accExp, R, he, _, hresV, hresD, _, hEq => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp only [frobPowGo, Option.some.injEq] at hEq
    subst hEq
    simpa using ⟨hresV, hresD⟩
  | fk :: rest, e, res, first, k, accExp, R, he, hfirst, hresV, hresD, hfs, hEq => by
    unfold frobPowGo at hEq
    by_cases h0 : Nat.beq e 0 = true
    · rw [if_pos h0] at hEq
      simp only [Option.some.injEq] at hEq
      subst hEq
      have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0
      simpa using ⟨hresV, hresD⟩
    · rw [if_neg h0] at hEq
      have he2 : e / 2 < 2 ^ rest.length := by
        simp only [List.length_cons, pow_succ] at he; omega
      have hfs' : ∀ i (hi : i < rest.length),
          Valid c.q c.n (rest[i]'hi) ∧
          f ∣ decode c.q c.n (rest[i]'hi) - X ^ (c.q ^ (2 ^ (i + (k + 1)))) := by
        intro i hi
        have h := hfs (i + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ, show i + 1 + k = i + (k + 1) by omega] using h
      by_cases hodd : Nat.beq (e % 2) 1 = true
      · rw [if_pos hodd] at hEq
        have hfk := hfs 0 (by simp)
        simp only [zero_add] at hfk
        have hstep : ∃ res', (if first = true then some fk else compMod c s res fk) = some res' ∧
            Valid c.q c.n res' ∧ f ∣ decode c.q c.n res' - X ^ (c.q ^ (accExp + 2 ^ k)) := by
          cases first
          · simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢
            cases hcm : compMod c s res fk with
            | none => rw [hcm] at hEq; cases hEq
            | some res' =>
              have hcms := compMod_sound hc hs1 hs25 hresV hfk.1 hcm
              exact ⟨res', rfl, hcms.1, dvd_sub_trans hcms.2 (frob_comp_mod hresD hfk.2)⟩
          · simp only [↓reduceIte]
            have ha0 := hfirst rfl
            subst ha0
            exact ⟨fk, rfl, hfk.1, by simpa using hfk.2⟩
        obtain ⟨res', hres'_eq, hres'V, hres'D⟩ := hstep
        rw [hres'_eq] at hEq
        dsimp only at hEq
        have hrec := frobPowGo_sound hc hs1 hs25 rest (e / 2) res' false (k + 1)
          (accExp + 2 ^ k) R he2 (fun h => by cases h) hres'V hres'D hfs' hEq
        have he1 : e % 2 = 1 := Nat.beq_eq.mp hodd
        have hexp : accExp + 2 ^ k + (e / 2) * 2 ^ (k + 1) = accExp + e * 2 ^ k := by
          have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
          rw [pow_succ']
          calc accExp + 2 ^ k + (e / 2) * (2 * 2 ^ k) = accExp + (2 * (e / 2) + 1) * 2 ^ k := by ring
            _ = accExp + e * 2 ^ k := by rw [← he1, hdm]
        rwa [hexp] at hrec
      · rw [if_neg hodd] at hEq
        have hrec := frobPowGo_sound hc hs1 hs25 rest (e / 2) res first (k + 1)
          accExp R he2 hfirst hresV hresD hfs' hEq
        have he0' : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h1 => hodd (Nat.beq_eq.mpr h1)
          omega
        have hexp : accExp + (e / 2) * 2 ^ (k + 1) = accExp + e * 2 ^ k := by
          have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
          rw [pow_succ']
          calc accExp + (e / 2) * (2 * 2 ^ k) = accExp + (2 * (e / 2) + 0) * 2 ^ k := by ring
            _ = accExp + e * 2 ^ k := by rw [← he0', hdm]
        rwa [hexp] at hrec

private def checkCoprimeDiff (c : MulCtx) (fP hr : ℕ) : Bool :=
  let diff := swarN c (hr + ((c.q - 1) <<< 80))
  if Nat.beq diff 0 then false
  else
    let dd := findDegGo c.mask80 (c.n - 1) diff
    gcdGo c (3 * c.n) fP c.n diff dd

private lemma checkCoprimeDiff_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {fP hr e : ℕ}
    (hfP_V : Valid c.q (c.n + 1) fP) (hfP_D : decode c.q (c.n + 1) fP = f)
    (hhr_V : Valid c.q c.n hr) (hhr_D : f ∣ decode c.q c.n hr - X ^ (c.q ^ e))
    (hres : checkCoprimeDiff c fP hr = true) :
    IsCoprime f (X ^ (c.q ^ e) - X) := by
  unfold checkCoprimeDiff at hres
  dsimp only at hres
  have hq0 : 0 < c.q := by have := hc.hq2; omega
  have hq80 : c.q ≤ 2 ^ 80 := le_of_lt (lt_trans hc.hq14 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 14 < 80)))
  have hqm1_lt80 : c.q - 1 < 2 ^ 80 := lt_of_lt_of_le (by omega) hq80
  have h1V : Valid c.q 1 (c.q - 1) := by
    refine ⟨by simpa using hqm1_lt80, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [lane80_eq_div]; simp [Nat.mod_eq_of_lt hqm1_lt80]; omega
  have hqm1_V : Valid c.q c.n ((c.q - 1) <<< 80) := by
    have hsh := (valid_shiftLeft (s := 1) hq80 hq0 h1V).1
    exact valid_weaken_len (by have := hc.hn2; omega) hq0 hsh
  have hqm1_D : decode c.q c.n ((c.q - 1) <<< 80) = -X := by
    have hsh := (valid_shiftLeft (s := 1) hq80 hq0 h1V).1
    have hsd := decode_shiftLeft (q := c.q) (s := 1) hq80 hq0 h1V
    rw [decode_weaken_len (by have := hc.hn2; omega) hsh.1, hsd]
    have hd1 : decode c.q 1 (c.q - 1) = C ((c.q - 1 : ℕ) : ZMod c.q) := by
      unfold decode
      rw [Finset.sum_range_one, lane80_eq_div, mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hqm1_lt80, pow_zero, mul_one]
    rw [hd1, pow_one, Nat.cast_sub (by omega : 1 ≤ c.q), ZMod.natCast_self, Nat.cast_one, zero_sub, map_neg, map_one]
    ring
  have hq2_39 : c.q + c.q ≤ 2 ^ 39 := by have := hc.hq14; omega
  have hq2_80 : c.q + c.q ≤ 2 ^ 80 := le_trans hq2_39 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))
  have hadd_V := (valid_add hq2_80 hhr_V hqm1_V).1
  have hadd_D := decode_add (q := c.q) hq2_80 hhr_V hqm1_V
  set diff := swarN c (hr + ((c.q - 1) <<< 80))
  have hdiff_V : Valid c.q c.n diff := by
    simpa [diff, swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
      (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 hadd_V).1
  have hdiff_D : decode c.q c.n diff = decode c.q c.n hr - X := by
    have hd := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 hadd_V
    have hd' : decode c.q c.n diff = decode c.q c.n (hr + ((c.q - 1) <<< 80)) := by
      simpa [diff, swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using hd
    rw [hd', hadd_D, hqm1_D]; ring
  by_cases h0 : Nat.beq diff 0 = true
  · rw [if_pos h0] at hres; cases hres
  · rw [if_neg h0] at hres
    have hdiff_V1 : Valid c.q (c.n + 1) diff := valid_weaken_len (by omega) hq0 hdiff_V
    have hcop := gcdGo_sound hc (3 * c.n) fP c.n diff (findDegGo c.mask80 (c.n - 1) diff)
      hfP_V hdiff_V1 hres
    rw [hfP_D, decode_weaken_len (by omega : c.n ≤ c.n + 1) hdiff_V.1, hdiff_D] at hcop
    rcases hhr_D with ⟨w, hw⟩
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u + v * w, v, ?_⟩
    have hsub : decode c.q c.n hr - X = (X ^ (c.q ^ e) - X) + f * w := by linear_combination hw
    rw [hsub] at huv
    linear_combination huv

private def checkAllR (c : MulCtx) (s fP X xq : ℕ) (frobs : List ℕ) : List ℕ → Bool
  | [] => true
  | r :: rest =>
    if Nat.beq r c.n then
      if checkCoprimeDiff c fP xq then checkAllR c s fP X xq frobs rest else false
    else
      match frobPowGo c s (c.n / r) frobs X true with
      | none => false
      | some hr =>
        if checkCoprimeDiff c fP hr then checkAllR c s fP X xq frobs rest else false

private lemma checkAllR_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {s fP xq : ℕ} {frobs : List ℕ}
    (hs1 : 1 ≤ s) (hs25 : s ≤ 25)
    (hfP_V : Valid c.q (c.n + 1) fP) (hfP_D : decode c.q (c.n + 1) fP = f)
    (hxq_V : Valid c.q c.n xq) (hxq_D : f ∣ decode c.q c.n xq - X ^ c.q)
    (hX_V : Valid c.q c.n (2 ^ 80)) (hX_D : decode c.q c.n (2 ^ 80) = X)
    (hfrobs : ∀ i (hi : i < frobs.length),
      Valid c.q c.n (frobs[i]'hi) ∧ f ∣ decode c.q c.n (frobs[i]'hi) - X ^ (c.q ^ (2 ^ i))) :
    ∀ rs : List ℕ,
      (∀ r ∈ rs, r ≠ c.n → c.n / r < 2 ^ frobs.length) →
      checkAllR c s fP (2 ^ 80) xq frobs rs = true →
      ∀ r ∈ rs, IsCoprime f (X ^ (c.q ^ (c.n / r)) - X)
  | [], _, _, _, hr => by simp at hr
  | r :: rest, hlim, hres, r', hr' => by
    unfold checkAllR at hres
    simp only [List.mem_cons] at hr'
    by_cases hrn : Nat.beq r c.n = true
    · rw [if_pos hrn] at hres
      by_cases hcop1 : checkCoprimeDiff c fP xq = true
      · rw [if_pos hcop1] at hres
        rcases hr' with hrr | hr_rest
        · subst hrr
          have heq : r' = c.n := Nat.beq_eq.mp hrn
          rw [heq, Nat.div_self (by have := hc.hn2; omega)]
          exact checkCoprimeDiff_sound hc hfP_V hfP_D hxq_V (by simpa using hxq_D) hcop1
        · exact checkAllR_sound hc hs1 hs25 hfP_V hfP_D hxq_V hxq_D hX_V hX_D hfrobs rest
            (fun x hx => hlim x (by simp [hx])) hres r' hr_rest
      · rw [if_neg hcop1] at hres; cases hres
    · rw [if_neg hrn] at hres
      cases hfp : frobPowGo c s (c.n / r) frobs (2 ^ 80) true with
      | none => rw [hfp] at hres; cases hres
      | some hr =>
        rw [hfp] at hres; dsimp only at hres
        by_cases hcop2 : checkCoprimeDiff c fP hr = true
        · rw [if_pos hcop2] at hres
          rcases hr' with hrr | hr_rest
          · subst hrr
            have hne : r' ≠ c.n := fun he => hrn (Nat.beq_eq.mpr he)
            have hfps := frobPowGo_sound hc hs1 hs25 frobs (c.n / r') (2 ^ 80) true 0 0 hr
              (hlim r' (by simp) hne) (fun _ => rfl) hX_V (by rw [hX_D]; simp)
              (by simpa using hfrobs) hfp
            simp only [zero_add, pow_zero, mul_one] at hfps
            exact checkCoprimeDiff_sound hc hfP_V hfP_D hfps.1 hfps.2 hcop2
          · exact checkAllR_sound hc hs1 hs25 hfP_V hfP_D hxq_V hxq_D hX_V hX_D hfrobs rest
              (fun x hx => hlim x (by simp [hx])) hres r' hr_rest
        · rw [if_neg hcop2] at hres; cases hres

private def checkOne (n q : ℕ) (pfs : List ℕ) : Bool :=
  if !(Nat.ble 2 n && Nat.ble n 400 && Nat.ble 2 q && Nat.blt q (pow2 14) &&
      isPrimeSmall q && allPrimeSmall pfs &&
      Nat.beq (stripAll pfs n) 1) then false
  else
    let (fP, negFP) := packPoly n q
    let finvRaw := computeFinv fP n q
    let pow80 := pow2 80
    let pow40 := pow2 40
    let signBit := pow2 79
    let mu := pow40 / q
    let onesN := (pow2 (80 * n) - 1) / (pow80 - 1)
    let ones2N := (pow2 (80 * (2 * n)) - 1) / (pow80 - 1)
    let onesN1 := (pow2 (80 * (n + 1)) - 1) / (pow80 - 1)
    let mask39N := onesN * (pow2 39 - 1)
    let finv := swarMod q mu (onesN * (pow40 - 1)) (onesN * signBit) (onesN * (signBit - q))
      (Nat.land finvRaw mask39N)
    let c : MulCtx := ⟨n, 80 * n, 80 * (n - 1), q, mu,
      onesN * (pow40 - 1), onesN * signBit, onesN * (signBit - q),
      ones2N * (pow40 - 1), ones2N * signBit, ones2N * (signBit - q),
      onesN1 * (pow40 - 1), onesN1 * signBit, onesN1 * (signBit - q),
      negFP, finv, pow2 (80 * n), pow80 - 1, mask39N⟩
    let s := isqrtGo n 25 1
    if !(Nat.ble 1 s && Nat.ble s 25) then false
    else
      let X := pow80
      match powModGo c 20 X q 1 with
      | none => false
      | some xq =>
        match pfs with
        | 2 :: rest =>
          let half := n / 2
          if !(Nat.beq (2 * half) n) then false
          else
            match buildFrobGo c s half 10 1 xq [] with
            | none => false
            | some frobs =>
              match frobPowGo c s half frobs X true with
              | none => false
              | some hHalf =>
                if !checkCoprimeDiff c fP hHalf then false
                else
                  match compMod c s hHalf hHalf with
                  | none => false
                  | some hn =>
                    if Nat.beq hn X then checkAllR c s fP X xq frobs rest else false
        | _ =>
          match buildFrobGo c s n 10 1 xq [] with
          | none => false
          | some frobs =>
            match frobPowGo c s n frobs X true with
            | none => false
            | some hn =>
              if Nat.beq hn X then checkAllR c s fP X xq frobs pfs else false

private lemma allPrimeSmall_sound : ∀ pfs : List ℕ, allPrimeSmall pfs = true → ∀ r ∈ pfs, r.Prime
  | [], _, _, hr => by simp at hr
  | p :: rest, h, r, hr => by
    simp only [allPrimeSmall, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hrest
    · exact isPrimeSmall_sound h.1
    · exact allPrimeSmall_sound rest h.2 r hrest

private lemma checkOne_sound {n q : ℕ} {pfs : List ℕ} (h : checkOne n q pfs = true) :
    q.Prime ∧
    Irreducible (∑ k ∈ Finset.range (n + 1), C (a k : ZMod q) * X ^ (n - k)) := by
  unfold checkOne at h
  by_cases hpre : (!(Nat.ble 2 n && Nat.ble n 400 && Nat.ble 2 q && Nat.blt q (pow2 14) &&
      isPrimeSmall q && allPrimeSmall pfs &&
      Nat.beq (stripAll pfs n) 1)) = true
  · rw [if_pos hpre] at h; cases h
  · rw [if_neg hpre] at h
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
      Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hpre
    -- Extract all preconditions cleanly
    have hpre' : 2 ≤ n ∧ n ≤ 400 ∧ 2 ≤ q ∧ q < 2 ^ 14 ∧
        isPrimeSmall q = true ∧ allPrimeSmall pfs = true ∧ stripAll pfs n = 1 := by
      have hp14 : pow2 14 = 2 ^ 14 := pow2_eq 14 (by decide)
      rw [hp14] at hpre
      rcases hpre with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases hpre' with ⟨hn2, hn400, hq2, hq14, hqPrimeB, hpfsPrimeB, hstrip⟩
    have hqPrime : q.Prime := isPrimeSmall_sound hqPrimeB
    haveI : Fact q.Prime := ⟨hqPrime⟩
    have hpfsPrime : ∀ r ∈ pfs, r.Prime := allPrimeSmall_sound pfs hpfsPrimeB
    have hpack := packPoly_sound hn400 hq2 (lt_trans hq14 (by decide))
    set f : (ZMod q)[X] := ∑ k ∈ Finset.range (n + 1), C (a k : ZMod q) * X ^ (n - k)
    dsimp only at h
    set fP := (packPoly n q).1
    set negFP := (packPoly n q).2
    have hpow80 : pow2 80 = 2 ^ 80 := pow2_eq 80 (by decide)
    have hpow40 : pow2 40 = 2 ^ 40 := pow2_eq 40 (by decide)
    have hpow79 : pow2 79 = 2 ^ 79 := pow2_eq 79 (by decide)
    have hpow39 : pow2 39 = 2 ^ 39 := pow2_eq 39 (by decide)
    have hpowN : pow2 (80 * n) = 2 ^ (80 * n) := pow2_eq _ (by omega)
    have hpow2N : pow2 (80 * (2 * n)) = 2 ^ (80 * (2 * n)) := pow2_eq _ (by omega)
    have hpowN1 : pow2 (80 * (n + 1)) = 2 ^ (80 * (n + 1)) := pow2_eq _ (by omega)
    -- Prove finv is Valid q n
    set onesN := (pow2 (80 * n) - 1) / (pow2 80 - 1)
    set mask39N := onesN * (pow2 39 - 1)
    have hmask39N_eq : mask39N = ((2 ^ (80 * n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1) := by
      simp [mask39N, onesN, hpowN, hpow80, hpow39]
    have hfinvMask : Valid (2 ^ 39) n (Nat.land (computeFinv fP n q) mask39N) := by
      rw [hmask39N_eq]
      -- Masking with mask39N clears all bits >= 80*n too!
      have hmask_lt : ((2 ^ (80 * n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1) < 2 ^ (80 * n) := by
        rw [ones_mul_eq_sum]
        exact sum_lt_pow_of_lt 80 (fun _ => 2 ^ 39 - 1) n (fun _ _ => by decide)
      set m39 := ((2 ^ (80 * n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1)
      have heq : Nat.land (computeFinv fP n q) m39 =
          Nat.land (computeFinv fP n q % 2 ^ (80 * n)) m39 := by
        apply Nat.eq_of_testBit_eq
        intro k
        change (computeFinv fP n q &&& m39).testBit k = ((computeFinv fP n q % 2 ^ (80 * n)) &&& m39).testBit k
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
        by_cases hk : k < 80 * n
        · simp [hk]
        · have hfalse : m39.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask_lt (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hfalse]
      rw [heq]
      exact valid_land_low (Nat.mod_lt _ (by positivity))
    set finv := swarMod q (pow2 40 / q) (onesN * (pow2 40 - 1)) (onesN * pow2 79)
      (onesN * (pow2 79 - q)) (Nat.land (computeFinv fP n q) mask39N)
    have hfinvV : Valid q n finv := by
      simpa [finv, onesN, hpowN, hpow80, hpow40, hpow79] using
        (swarMod_sound hq2 (lt_trans hq14 (by decide)) (le_refl (2 ^ 39)) hfinvMask).1
    set c : MulCtx := ⟨n, 80 * n, 80 * (n - 1), q, pow2 40 / q,
      onesN * (pow2 40 - 1), onesN * pow2 79, onesN * (pow2 79 - q),
      ((pow2 (80 * (2 * n)) - 1) / (pow2 80 - 1)) * (pow2 40 - 1),
      ((pow2 (80 * (2 * n)) - 1) / (pow2 80 - 1)) * pow2 79,
      ((pow2 (80 * (2 * n)) - 1) / (pow2 80 - 1)) * (pow2 79 - q),
      ((pow2 (80 * (n + 1)) - 1) / (pow2 80 - 1)) * (pow2 40 - 1),
      ((pow2 (80 * (n + 1)) - 1) / (pow2 80 - 1)) * pow2 79,
      ((pow2 (80 * (n + 1)) - 1) / (pow2 80 - 1)) * (pow2 79 - q),
      negFP, finv, pow2 (80 * n), pow2 80 - 1, mask39N⟩
    have hc : CtxValid c f :=
      ⟨hn2, hn400, hq2, hq14, rfl, rfl, by simp [c, hpow40],
        by simp [c, onesN, hpowN, hpow80, hpow40], by simp [c, onesN, hpowN, hpow80, hpow79],
        by simp [c, onesN, hpowN, hpow80, hpow79],
        by simp [c, hpow2N, hpow80, hpow40], by simp [c, hpow2N, hpow80, hpow79],
        by simp [c, hpow2N, hpow80, hpow79],
        by simp [c, hpowN1, hpow80, hpow40], by simp [c, hpowN1, hpow80, hpow79],
        by simp [c, hpowN1, hpow80, hpow79],
        hpack.2.1, hpack.2.2.2.1, hfinvV, hpowN, by simp [c, hpow80], hmask39N_eq⟩
    set s := isqrtGo n 25 1
    by_cases hsbad : (!(Nat.ble 1 s && Nat.ble s 25)) = true
    · rw [if_pos hsbad] at h; cases h
    · rw [if_neg hsbad] at h
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false, Nat.ble_eq] at hsbad
      rcases hsbad with ⟨hs1, hs25⟩
      have hX_V : Valid q n (2 ^ 80) := by
        refine ⟨Nat.pow_lt_pow_right (by decide) (by omega), fun i _ => ?_⟩
        rcases i with _ | _ | i
        · rw [lane80_eq_div]; simp; omega
        · rw [lane80_eq_div]; simp; exact hq2
        · rw [lane80_eq_div, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
          simp; omega
      have hX_D : decode q n (2 ^ 80) = X := by
        unfold decode
        rw [Finset.sum_eq_single 1]
        · rw [lane80_eq_div]; simp
        · intro i _ hi
          rcases i with _ | _ | i
          · rw [lane80_eq_div]; simp
          · exact (hi rfl).elim
          · rw [lane80_eq_div, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]; simp
        · intro h1; simp only [Finset.mem_range] at h1; omega
      have h1V : Valid q n 1 := by
        refine ⟨lt_of_lt_of_le (by decide : 1 < 2 ^ 80) (Nat.pow_le_pow_right (by decide) (by omega)),
          fun i _ => ?_⟩
        cases i with
        | zero => rw [lane80_eq_div]; simp; exact hq2
        | succ i =>
          rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp; omega
      have h1D : decode q n 1 = 1 := by
        unfold decode
        rw [Finset.sum_eq_single 0]
        · rw [lane80_eq_div]; simp
        · intro i _ hi
          rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp
        · intro h0; simp only [Finset.mem_range] at h0; omega
      have hmain_goals : f ∣ X ^ (q ^ n) - X ∧ ∀ r ∈ pfs, IsCoprime f (X ^ (q ^ (n / r)) - X) := by
        change (match powModGo c 20 (pow2 80) q 1 with | none => false | some xq => _) = true at h
        rw [hpow80] at h
        cases hxq : powModGo c 20 (2 ^ 80) q 1 with
        | none => rw [hxq] at h; cases h
        | some xq =>
          rw [hxq] at h
          dsimp only at h
          have hxqs := powModGo_sound (base := (X : (ZMod q)[X])) hc 20 (2 ^ 80) q 1 0 1 xq
            (lt_trans hq14 (by decide)) hX_V h1V (by change f ∣ decode q n 1 - X ^ 0; rw [h1D]; simp) (by change f ∣ decode q n (2 ^ 80) - X ^ 1; rw [hX_D]; simp) hxq
          simp only [zero_add, mul_one] at hxqs
          cases hpfs_eq : pfs with
          | nil =>
            rw [hpfs_eq] at hstrip; simp [stripAll] at hstrip; omega
          | cons r0 rest =>
            rw [hpfs_eq] at h
            by_cases hr0 : r0 = 2
            · subst hr0
              change (if (!(Nat.beq (2 * (n / 2)) n)) = true then false else _) = true at h
              by_cases heven : (!(Nat.beq (2 * (n / 2)) n)) = true
              · rw [if_pos heven] at h; cases h
              · rw [if_neg heven] at h
                have heven' : 2 * (n / 2) = n := by
                  simp only [Bool.not_eq_true', Bool.not_eq_false, Nat.beq_eq] at heven; exact heven
                cases hbf : buildFrobGo c s (n / 2) 10 1 xq [] with
                | none => rw [hbf] at h; cases h
                | some frobs =>
                  rw [hbf] at h; dsimp only at h
                  have hbfs := buildFrobGo_sound hc hs1 hs25 10 xq [] frobs hxqs.1
                    (by simpa using hxqs.2) (fun _ hi => by simp at hi) hbf
                  have hlim_half : n / 2 < 2 ^ frobs.length := hbfs.1 (by simp; omega)
                  cases hfp : frobPowGo c s (n / 2) frobs (2 ^ 80) true with
                  | none => rw [hfp] at h; cases h
                  | some hHalf =>
                    rw [hfp] at h; dsimp only at h
                    have hfps := frobPowGo_sound hc hs1 hs25 frobs (n / 2) (2 ^ 80) true 0 0 hHalf
                      hlim_half (fun _ => rfl) hX_V (by change f ∣ decode q n (2 ^ 80) - X ^ (q ^ 0); rw [hX_D]; simp) (by simpa using hbfs.2) hfp
                    simp only [zero_add, pow_zero, mul_one] at hfps
                    by_cases hcop2 : (!checkCoprimeDiff c fP hHalf) = true
                    · rw [if_pos hcop2] at h; cases h
                    · rw [if_neg hcop2] at h
                      have hcop2' : checkCoprimeDiff c fP hHalf = true := by
                        simp only [Bool.not_eq_true', Bool.not_eq_false] at hcop2; exact hcop2
                      have hcop_two := checkCoprimeDiff_sound hc hpack.1 hpack.2.2.1 hfps.1 hfps.2 hcop2'
                      cases hcm : compMod c s hHalf hHalf with
                      | none => rw [hcm] at h; cases h
                      | some hn =>
                        rw [hcm] at h; dsimp only at h
                        have hcms := compMod_sound hc hs1 hs25 hfps.1 hfps.1 hcm
                        by_cases hhnX : Nat.beq hn (2 ^ 80) = true
                        · rw [if_pos hhnX] at h
                          have hhnX' : hn = 2 ^ 80 := Nat.beq_eq.mp hhnX
                          have hfull : f ∣ X ^ (q ^ n) - X := by
                            have hfrob := frob_comp_mod hfps.2 hfps.2
                            have hexp : n / 2 + n / 2 = n := by omega
                            rw [hexp] at hfrob
                            have hsub := dvd_sub_trans hcms.2 hfrob
                            rw [hhnX', hX_D] at hsub
                            simpa [neg_sub] using dvd_neg.mpr hsub
                          have hrest := checkAllR_sound hc hs1 hs25 hpack.1 hpack.2.2.1 hxqs.1 hxqs.2
                            hX_V hX_D hbfs.2 rest (fun r hr _ => by
                              have hrp : r.Prime := hpfsPrime r (by rw [hpfs_eq]; simp [hr])
                              have : n / r ≤ n / 2 := Nat.div_le_div_left hrp.two_le (by decide)
                              change n / r < 2 ^ frobs.length
                              omega) h
                          refine ⟨hfull, fun r hr => ?_⟩
                          simp only [List.mem_cons] at hr
                          rcases hr with rfl | hrm
                          · exact hcop_two
                          · exact hrest r hrm
                        · rw [if_neg hhnX] at h; cases h
            · -- r0 != 2: falls into wildcard branch!
              have hwild : (match buildFrobGo c s n 10 1 xq [] with
                | none => false
                | some frobs =>
                  match frobPowGo c s n frobs (2 ^ 80) true with
                  | none => false
                  | some hn =>
                    if Nat.beq hn (2 ^ 80) then checkAllR c s fP (2 ^ 80) xq frobs (r0 :: rest) else false) = true := by
                cases r0 with
                | zero => exact h
                | succ r1 =>
                  cases r1 with
                  | zero => exact h
                  | succ r2 =>
                    cases r2 with
                    | zero => exact (hr0 rfl).elim
                    | succ r3 => exact h
              cases hbf : buildFrobGo c s n 10 1 xq [] with
              | none => rw [hbf] at hwild; cases hwild
              | some frobs =>
                rw [hbf] at hwild; dsimp only at hwild
                have hbfs := buildFrobGo_sound hc hs1 hs25 10 xq [] frobs hxqs.1
                  (by simpa using hxqs.2) (fun _ hi => by simp at hi) hbf
                have hlim_n : n < 2 ^ frobs.length := hbfs.1 (by simp; omega)
                cases hfp : frobPowGo c s n frobs (2 ^ 80) true with
                | none => rw [hfp] at hwild; cases hwild
                | some hn =>
                  rw [hfp] at hwild; dsimp only at hwild
                  have hfps := frobPowGo_sound hc hs1 hs25 frobs n (2 ^ 80) true 0 0 hn
                    hlim_n (fun _ => rfl) hX_V (by change f ∣ decode q n (2 ^ 80) - X ^ (q ^ 0); rw [hX_D]; simp) (by simpa using hbfs.2) hfp
                  simp only [zero_add, pow_zero, mul_one] at hfps
                  by_cases hhnX : Nat.beq hn (2 ^ 80) = true
                  · rw [if_pos hhnX] at hwild
                    have hhnX' : hn = 2 ^ 80 := Nat.beq_eq.mp hhnX
                    have hfull : f ∣ X ^ (q ^ n) - X := by
                      have hsub := hfps.2
                      rw [hhnX', hX_D] at hsub
                      simpa [neg_sub] using dvd_neg.mpr hsub
                    have hall := checkAllR_sound hc hs1 hs25 hpack.1 hpack.2.2.1 hxqs.1 hxqs.2
                      hX_V hX_D hbfs.2 (r0 :: rest) (fun r hr _ => by
                        have hrp : r.Prime := hpfsPrime r (by rw [hpfs_eq]; exact hr)
                        exact lt_of_le_of_lt (Nat.div_le_self n r) hlim_n) hwild
                    exact ⟨hfull, hall⟩
                  · rw [if_neg hhnX] at hwild; cases hwild
      refine ⟨hqPrime, ?_⟩
      exact irreducible_of_frobenius_tests hqPrime hpack.2.2.2.2.1
        hpack.2.2.2.2.2 (by omega) hmain_goals.1 fun r hr hdvd =>
          hmain_goals.2 r (prime_dvd_of_stripAll_eq_one pfs n r hpfsPrime hr hdvd hstrip)


private lemma case_1 : ∃ q : ℕ, q.Prime ∧ q ≤ (1 + 4) * (1 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 1).map (Int.castRingHom (ZMod q))) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨2, by decide, by norm_num, ?_⟩
  rw [map_P_eq 1 2 (by decide) (by decide)]
  have hpoly : (∑ k ∈ Finset.range (1 + 1), C (a k : ZMod 2) * X ^ (1 - k)) =
      (X : (ZMod 2)[X]) := by
    norm_num [Finset.sum_range_succ, a, primeCoeffList]
    ext n
    cases n with
    | zero =>
      rw [Polynomial.coeff_ofNat_zero]
      rfl
    | succ n => simp
  rw [hpoly]
  exact Polynomial.irreducible_X

private def rabinCert_2 : PLift (checkOne 2 5 [2] = true) := ⟨by decide +kernel⟩

private lemma case_2 : ∃ q : ℕ, q.Prime ∧ q ≤ (2 + 4) * (2 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 2).map (Int.castRingHom (ZMod q))) := by
  refine ⟨5, (checkOne_sound rabinCert_2.down).1, by norm_num, ?_⟩
  rw [map_P_eq 2 5 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_2.down).2

private def rabinCert_3 : PLift (checkOne 3 2 [3] = true) := ⟨by decide +kernel⟩

private lemma case_3 : ∃ q : ℕ, q.Prime ∧ q ≤ (3 + 4) * (3 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 3).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_3.down).1, by norm_num, ?_⟩
  rw [map_P_eq 3 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_3.down).2

private def rabinCert_4 : PLift (checkOne 4 5 [2] = true) := ⟨by decide +kernel⟩

private lemma case_4 : ∃ q : ℕ, q.Prime ∧ q ≤ (4 + 4) * (4 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 4).map (Int.castRingHom (ZMod q))) := by
  refine ⟨5, (checkOne_sound rabinCert_4.down).1, by norm_num, ?_⟩
  rw [map_P_eq 4 5 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_4.down).2

private def rabinCert_5 : PLift (checkOne 5 2 [5] = true) := ⟨by decide +kernel⟩

private lemma case_5 : ∃ q : ℕ, q.Prime ∧ q ≤ (5 + 4) * (5 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 5).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_5.down).1, by norm_num, ?_⟩
  rw [map_P_eq 5 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_5.down).2

private def rabinCert_6 : PLift (checkOne 6 59 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_6 : ∃ q : ℕ, q.Prime ∧ q ≤ (6 + 4) * (6 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 6).map (Int.castRingHom (ZMod q))) := by
  refine ⟨59, (checkOne_sound rabinCert_6.down).1, by norm_num, ?_⟩
  rw [map_P_eq 6 59 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_6.down).2

private def rabinCert_7 : PLift (checkOne 7 2 [7] = true) := ⟨by decide +kernel⟩

private lemma case_7 : ∃ q : ℕ, q.Prime ∧ q ≤ (7 + 4) * (7 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 7).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_7.down).1, by norm_num, ?_⟩
  rw [map_P_eq 7 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_7.down).2

private def rabinCert_8 : PLift (checkOne 8 43 [2] = true) := ⟨by decide +kernel⟩

private lemma case_8 : ∃ q : ℕ, q.Prime ∧ q ≤ (8 + 4) * (8 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 8).map (Int.castRingHom (ZMod q))) := by
  refine ⟨43, (checkOne_sound rabinCert_8.down).1, by norm_num, ?_⟩
  rw [map_P_eq 8 43 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_8.down).2

private def rabinCert_9 : PLift (checkOne 9 13 [3] = true) := ⟨by decide +kernel⟩

private lemma case_9 : ∃ q : ℕ, q.Prime ∧ q ≤ (9 + 4) * (9 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 9).map (Int.castRingHom (ZMod q))) := by
  refine ⟨13, (checkOne_sound rabinCert_9.down).1, by norm_num, ?_⟩
  rw [map_P_eq 9 13 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_9.down).2

private def rabinCert_10 : PLift (checkOne 10 3 [2, 5] = true) := ⟨by decide +kernel⟩

private lemma case_10 : ∃ q : ℕ, q.Prime ∧ q ≤ (10 + 4) * (10 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 10).map (Int.castRingHom (ZMod q))) := by
  refine ⟨3, (checkOne_sound rabinCert_10.down).1, by norm_num, ?_⟩
  rw [map_P_eq 10 3 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_10.down).2

private def rabinCert_11 : PLift (checkOne 11 5 [11] = true) := ⟨by decide +kernel⟩

private lemma case_11 : ∃ q : ℕ, q.Prime ∧ q ≤ (11 + 4) * (11 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 11).map (Int.castRingHom (ZMod q))) := by
  refine ⟨5, (checkOne_sound rabinCert_11.down).1, by norm_num, ?_⟩
  rw [map_P_eq 11 5 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_11.down).2

private def rabinCert_12 : PLift (checkOne 12 67 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_12 : ∃ q : ℕ, q.Prime ∧ q ≤ (12 + 4) * (12 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 12).map (Int.castRingHom (ZMod q))) := by
  refine ⟨67, (checkOne_sound rabinCert_12.down).1, by norm_num, ?_⟩
  rw [map_P_eq 12 67 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_12.down).2

private def rabinCert_13 : PLift (checkOne 13 2 [13] = true) := ⟨by decide +kernel⟩

private lemma case_13 : ∃ q : ℕ, q.Prime ∧ q ≤ (13 + 4) * (13 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 13).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_13.down).1, by norm_num, ?_⟩
  rw [map_P_eq 13 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_13.down).2

private def rabinCert_14 : PLift (checkOne 14 5 [2, 7] = true) := ⟨by decide +kernel⟩

private lemma case_14 : ∃ q : ℕ, q.Prime ∧ q ≤ (14 + 4) * (14 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 14).map (Int.castRingHom (ZMod q))) := by
  refine ⟨5, (checkOne_sound rabinCert_14.down).1, by norm_num, ?_⟩
  rw [map_P_eq 14 5 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_14.down).2

private def rabinCert_15 : PLift (checkOne 15 2 [3, 5] = true) := ⟨by decide +kernel⟩

private lemma case_15 : ∃ q : ℕ, q.Prime ∧ q ≤ (15 + 4) * (15 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 15).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_15.down).1, by norm_num, ?_⟩
  rw [map_P_eq 15 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_15.down).2

private def rabinCert_16 : PLift (checkOne 16 109 [2] = true) := ⟨by decide +kernel⟩

private lemma case_16 : ∃ q : ℕ, q.Prime ∧ q ≤ (16 + 4) * (16 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 16).map (Int.castRingHom (ZMod q))) := by
  refine ⟨109, (checkOne_sound rabinCert_16.down).1, by norm_num, ?_⟩
  rw [map_P_eq 16 109 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_16.down).2

private def rabinCert_17 : PLift (checkOne 17 43 [17] = true) := ⟨by decide +kernel⟩

private lemma case_17 : ∃ q : ℕ, q.Prime ∧ q ≤ (17 + 4) * (17 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 17).map (Int.castRingHom (ZMod q))) := by
  refine ⟨43, (checkOne_sound rabinCert_17.down).1, by norm_num, ?_⟩
  rw [map_P_eq 17 43 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_17.down).2

private def rabinCert_18 : PLift (checkOne 18 157 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_18 : ∃ q : ℕ, q.Prime ∧ q ≤ (18 + 4) * (18 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 18).map (Int.castRingHom (ZMod q))) := by
  refine ⟨157, (checkOne_sound rabinCert_18.down).1, by norm_num, ?_⟩
  rw [map_P_eq 18 157 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_18.down).2

private def rabinCert_19 : PLift (checkOne 19 17 [19] = true) := ⟨by decide +kernel⟩

private lemma case_19 : ∃ q : ℕ, q.Prime ∧ q ≤ (19 + 4) * (19 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 19).map (Int.castRingHom (ZMod q))) := by
  refine ⟨17, (checkOne_sound rabinCert_19.down).1, by norm_num, ?_⟩
  rw [map_P_eq 19 17 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_19.down).2

private def rabinCert_20 : PLift (checkOne 20 3 [2, 5] = true) := ⟨by decide +kernel⟩

private lemma case_20 : ∃ q : ℕ, q.Prime ∧ q ≤ (20 + 4) * (20 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 20).map (Int.castRingHom (ZMod q))) := by
  refine ⟨3, (checkOne_sound rabinCert_20.down).1, by norm_num, ?_⟩
  rw [map_P_eq 20 3 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_20.down).2

private def rabinCert_21 : PLift (checkOne 21 131 [3, 7] = true) := ⟨by decide +kernel⟩

private lemma case_21 : ∃ q : ℕ, q.Prime ∧ q ≤ (21 + 4) * (21 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 21).map (Int.castRingHom (ZMod q))) := by
  refine ⟨131, (checkOne_sound rabinCert_21.down).1, by norm_num, ?_⟩
  rw [map_P_eq 21 131 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_21.down).2

private def rabinCert_22 : PLift (checkOne 22 71 [2, 11] = true) := ⟨by decide +kernel⟩

private lemma case_22 : ∃ q : ℕ, q.Prime ∧ q ≤ (22 + 4) * (22 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 22).map (Int.castRingHom (ZMod q))) := by
  refine ⟨71, (checkOne_sound rabinCert_22.down).1, by norm_num, ?_⟩
  rw [map_P_eq 22 71 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_22.down).2

private def rabinCert_23 : PLift (checkOne 23 2 [23] = true) := ⟨by decide +kernel⟩

private lemma case_23 : ∃ q : ℕ, q.Prime ∧ q ≤ (23 + 4) * (23 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 23).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_23.down).1, by norm_num, ?_⟩
  rw [map_P_eq 23 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_23.down).2

private def rabinCert_24 : PLift (checkOne 24 5 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_24 : ∃ q : ℕ, q.Prime ∧ q ≤ (24 + 4) * (24 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 24).map (Int.castRingHom (ZMod q))) := by
  refine ⟨5, (checkOne_sound rabinCert_24.down).1, by norm_num, ?_⟩
  rw [map_P_eq 24 5 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_24.down).2

private def rabinCert_25 : PLift (checkOne 25 137 [5] = true) := ⟨by decide +kernel⟩

private lemma case_25 : ∃ q : ℕ, q.Prime ∧ q ≤ (25 + 4) * (25 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 25).map (Int.castRingHom (ZMod q))) := by
  refine ⟨137, (checkOne_sound rabinCert_25.down).1, by norm_num, ?_⟩
  rw [map_P_eq 25 137 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_25.down).2

private def rabinCert_26 : PLift (checkOne 26 293 [2, 13] = true) := ⟨by decide +kernel⟩

private lemma case_26 : ∃ q : ℕ, q.Prime ∧ q ≤ (26 + 4) * (26 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 26).map (Int.castRingHom (ZMod q))) := by
  refine ⟨293, (checkOne_sound rabinCert_26.down).1, by norm_num, ?_⟩
  rw [map_P_eq 26 293 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_26.down).2

private def rabinCert_27 : PLift (checkOne 27 13 [3] = true) := ⟨by decide +kernel⟩

private lemma case_27 : ∃ q : ℕ, q.Prime ∧ q ≤ (27 + 4) * (27 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 27).map (Int.castRingHom (ZMod q))) := by
  refine ⟨13, (checkOne_sound rabinCert_27.down).1, by norm_num, ?_⟩
  rw [map_P_eq 27 13 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_27.down).2

private def rabinCert_28 : PLift (checkOne 28 47 [2, 7] = true) := ⟨by decide +kernel⟩

private lemma case_28 : ∃ q : ℕ, q.Prime ∧ q ≤ (28 + 4) * (28 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 28).map (Int.castRingHom (ZMod q))) := by
  refine ⟨47, (checkOne_sound rabinCert_28.down).1, by norm_num, ?_⟩
  rw [map_P_eq 28 47 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_28.down).2

private def rabinCert_29 : PLift (checkOne 29 509 [29] = true) := ⟨by decide +kernel⟩

private lemma case_29 : ∃ q : ℕ, q.Prime ∧ q ≤ (29 + 4) * (29 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 29).map (Int.castRingHom (ZMod q))) := by
  refine ⟨509, (checkOne_sound rabinCert_29.down).1, by norm_num, ?_⟩
  rw [map_P_eq 29 509 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_29.down).2

private def rabinCert_30 : PLift (checkOne 30 97 [2, 3, 5] = true) := ⟨by decide +kernel⟩

private lemma case_30 : ∃ q : ℕ, q.Prime ∧ q ≤ (30 + 4) * (30 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 30).map (Int.castRingHom (ZMod q))) := by
  refine ⟨97, (checkOne_sound rabinCert_30.down).1, by norm_num, ?_⟩
  rw [map_P_eq 30 97 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_30.down).2

private def rabinCert_31 : PLift (checkOne 31 137 [31] = true) := ⟨by decide +kernel⟩

private lemma case_31 : ∃ q : ℕ, q.Prime ∧ q ≤ (31 + 4) * (31 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 31).map (Int.castRingHom (ZMod q))) := by
  refine ⟨137, (checkOne_sound rabinCert_31.down).1, by norm_num, ?_⟩
  rw [map_P_eq 31 137 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_31.down).2

private def rabinCert_32 : PLift (checkOne 32 79 [2] = true) := ⟨by decide +kernel⟩

private lemma case_32 : ∃ q : ℕ, q.Prime ∧ q ≤ (32 + 4) * (32 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 32).map (Int.castRingHom (ZMod q))) := by
  refine ⟨79, (checkOne_sound rabinCert_32.down).1, by norm_num, ?_⟩
  rw [map_P_eq 32 79 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_32.down).2

private def rabinCert_33 : PLift (checkOne 33 877 [3, 11] = true) := ⟨by decide +kernel⟩

private lemma case_33 : ∃ q : ℕ, q.Prime ∧ q ≤ (33 + 4) * (33 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 33).map (Int.castRingHom (ZMod q))) := by
  refine ⟨877, (checkOne_sound rabinCert_33.down).1, by norm_num, ?_⟩
  rw [map_P_eq 33 877 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_33.down).2

private def rabinCert_34 : PLift (checkOne 34 313 [2, 17] = true) := ⟨by decide +kernel⟩

private lemma case_34 : ∃ q : ℕ, q.Prime ∧ q ≤ (34 + 4) * (34 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 34).map (Int.castRingHom (ZMod q))) := by
  refine ⟨313, (checkOne_sound rabinCert_34.down).1, by norm_num, ?_⟩
  rw [map_P_eq 34 313 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_34.down).2

private def rabinCert_35 : PLift (checkOne 35 13 [5, 7] = true) := ⟨by decide +kernel⟩

private lemma case_35 : ∃ q : ℕ, q.Prime ∧ q ≤ (35 + 4) * (35 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 35).map (Int.castRingHom (ZMod q))) := by
  refine ⟨13, (checkOne_sound rabinCert_35.down).1, by norm_num, ?_⟩
  rw [map_P_eq 35 13 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_35.down).2

private def rabinCert_36 : PLift (checkOne 36 41 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_36 : ∃ q : ℕ, q.Prime ∧ q ≤ (36 + 4) * (36 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 36).map (Int.castRingHom (ZMod q))) := by
  refine ⟨41, (checkOne_sound rabinCert_36.down).1, by norm_num, ?_⟩
  rw [map_P_eq 36 41 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_36.down).2

private def rabinCert_37 : PLift (checkOne 37 2 [37] = true) := ⟨by decide +kernel⟩

private lemma case_37 : ∃ q : ℕ, q.Prime ∧ q ≤ (37 + 4) * (37 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 37).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_37.down).1, by norm_num, ?_⟩
  rw [map_P_eq 37 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_37.down).2

private def rabinCert_38 : PLift (checkOne 38 151 [2, 19] = true) := ⟨by decide +kernel⟩

private lemma case_38 : ∃ q : ℕ, q.Prime ∧ q ≤ (38 + 4) * (38 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 38).map (Int.castRingHom (ZMod q))) := by
  refine ⟨151, (checkOne_sound rabinCert_38.down).1, by norm_num, ?_⟩
  rw [map_P_eq 38 151 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_38.down).2

private def rabinCert_39 : PLift (checkOne 39 389 [3, 13] = true) := ⟨by decide +kernel⟩

private lemma case_39 : ∃ q : ℕ, q.Prime ∧ q ≤ (39 + 4) * (39 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 39).map (Int.castRingHom (ZMod q))) := by
  refine ⟨389, (checkOne_sound rabinCert_39.down).1, by norm_num, ?_⟩
  rw [map_P_eq 39 389 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_39.down).2

private def rabinCert_40 : PLift (checkOne 40 397 [2, 5] = true) := ⟨by decide +kernel⟩

private lemma case_40 : ∃ q : ℕ, q.Prime ∧ q ≤ (40 + 4) * (40 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 40).map (Int.castRingHom (ZMod q))) := by
  refine ⟨397, (checkOne_sound rabinCert_40.down).1, by norm_num, ?_⟩
  rw [map_P_eq 40 397 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_40.down).2

private def rabinCert_41 : PLift (checkOne 41 277 [41] = true) := ⟨by decide +kernel⟩

private lemma case_41 : ∃ q : ℕ, q.Prime ∧ q ≤ (41 + 4) * (41 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 41).map (Int.castRingHom (ZMod q))) := by
  refine ⟨277, (checkOne_sound rabinCert_41.down).1, by norm_num, ?_⟩
  rw [map_P_eq 41 277 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_41.down).2

private def rabinCert_42 : PLift (checkOne 42 7 [2, 3, 7] = true) := ⟨by decide +kernel⟩

private lemma case_42 : ∃ q : ℕ, q.Prime ∧ q ≤ (42 + 4) * (42 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 42).map (Int.castRingHom (ZMod q))) := by
  refine ⟨7, (checkOne_sound rabinCert_42.down).1, by norm_num, ?_⟩
  rw [map_P_eq 42 7 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_42.down).2

private def rabinCert_43 : PLift (checkOne 43 433 [43] = true) := ⟨by decide +kernel⟩

private lemma case_43 : ∃ q : ℕ, q.Prime ∧ q ≤ (43 + 4) * (43 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 43).map (Int.castRingHom (ZMod q))) := by
  refine ⟨433, (checkOne_sound rabinCert_43.down).1, by norm_num, ?_⟩
  rw [map_P_eq 43 433 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_43.down).2

private def rabinCert_44 : PLift (checkOne 44 83 [2, 11] = true) := ⟨by decide +kernel⟩

private lemma case_44 : ∃ q : ℕ, q.Prime ∧ q ≤ (44 + 4) * (44 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 44).map (Int.castRingHom (ZMod q))) := by
  refine ⟨83, (checkOne_sound rabinCert_44.down).1, by norm_num, ?_⟩
  rw [map_P_eq 44 83 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_44.down).2

private def rabinCert_45 : PLift (checkOne 45 107 [3, 5] = true) := ⟨by decide +kernel⟩

private lemma case_45 : ∃ q : ℕ, q.Prime ∧ q ≤ (45 + 4) * (45 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 45).map (Int.castRingHom (ZMod q))) := by
  refine ⟨107, (checkOne_sound rabinCert_45.down).1, by norm_num, ?_⟩
  rw [map_P_eq 45 107 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_45.down).2

private def rabinCert_46 : PLift (checkOne 46 179 [2, 23] = true) := ⟨by decide +kernel⟩

private lemma case_46 : ∃ q : ℕ, q.Prime ∧ q ≤ (46 + 4) * (46 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 46).map (Int.castRingHom (ZMod q))) := by
  refine ⟨179, (checkOne_sound rabinCert_46.down).1, by norm_num, ?_⟩
  rw [map_P_eq 46 179 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_46.down).2

private def rabinCert_47 : PLift (checkOne 47 2 [47] = true) := ⟨by decide +kernel⟩

private lemma case_47 : ∃ q : ℕ, q.Prime ∧ q ≤ (47 + 4) * (47 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 47).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_47.down).1, by norm_num, ?_⟩
  rw [map_P_eq 47 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_47.down).2

private def rabinCert_48 : PLift (checkOne 48 283 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_48 : ∃ q : ℕ, q.Prime ∧ q ≤ (48 + 4) * (48 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 48).map (Int.castRingHom (ZMod q))) := by
  refine ⟨283, (checkOne_sound rabinCert_48.down).1, by norm_num, ?_⟩
  rw [map_P_eq 48 283 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_48.down).2

private def rabinCert_49 : PLift (checkOne 49 79 [7] = true) := ⟨by decide +kernel⟩

private lemma case_49 : ∃ q : ℕ, q.Prime ∧ q ≤ (49 + 4) * (49 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 49).map (Int.castRingHom (ZMod q))) := by
  refine ⟨79, (checkOne_sound rabinCert_49.down).1, by norm_num, ?_⟩
  rw [map_P_eq 49 79 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_49.down).2

private def rabinCert_50 : PLift (checkOne 50 67 [2, 5] = true) := ⟨by decide +kernel⟩

private lemma case_50 : ∃ q : ℕ, q.Prime ∧ q ≤ (50 + 4) * (50 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 50).map (Int.castRingHom (ZMod q))) := by
  refine ⟨67, (checkOne_sound rabinCert_50.down).1, by norm_num, ?_⟩
  rw [map_P_eq 50 67 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_50.down).2

private def rabinCert_51 : PLift (checkOne 51 571 [3, 17] = true) := ⟨by decide +kernel⟩

private lemma case_51 : ∃ q : ℕ, q.Prime ∧ q ≤ (51 + 4) * (51 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 51).map (Int.castRingHom (ZMod q))) := by
  refine ⟨571, (checkOne_sound rabinCert_51.down).1, by norm_num, ?_⟩
  rw [map_P_eq 51 571 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_51.down).2

private def rabinCert_52 : PLift (checkOne 52 11 [2, 13] = true) := ⟨by decide +kernel⟩

private lemma case_52 : ∃ q : ℕ, q.Prime ∧ q ≤ (52 + 4) * (52 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 52).map (Int.castRingHom (ZMod q))) := by
  refine ⟨11, (checkOne_sound rabinCert_52.down).1, by norm_num, ?_⟩
  rw [map_P_eq 52 11 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_52.down).2

private def rabinCert_53 : PLift (checkOne 53 463 [53] = true) := ⟨by decide +kernel⟩

private lemma case_53 : ∃ q : ℕ, q.Prime ∧ q ≤ (53 + 4) * (53 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 53).map (Int.castRingHom (ZMod q))) := by
  refine ⟨463, (checkOne_sound rabinCert_53.down).1, by norm_num, ?_⟩
  rw [map_P_eq 53 463 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_53.down).2

private def rabinCert_54 : PLift (checkOne 54 43 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_54 : ∃ q : ℕ, q.Prime ∧ q ≤ (54 + 4) * (54 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 54).map (Int.castRingHom (ZMod q))) := by
  refine ⟨43, (checkOne_sound rabinCert_54.down).1, by norm_num, ?_⟩
  rw [map_P_eq 54 43 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_54.down).2

private def rabinCert_55 : PLift (checkOne 55 53 [5, 11] = true) := ⟨by decide +kernel⟩

private lemma case_55 : ∃ q : ℕ, q.Prime ∧ q ≤ (55 + 4) * (55 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 55).map (Int.castRingHom (ZMod q))) := by
  refine ⟨53, (checkOne_sound rabinCert_55.down).1, by norm_num, ?_⟩
  rw [map_P_eq 55 53 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_55.down).2

private def rabinCert_56 : PLift (checkOne 56 557 [2, 7] = true) := ⟨by decide +kernel⟩

private lemma case_56 : ∃ q : ℕ, q.Prime ∧ q ≤ (56 + 4) * (56 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 56).map (Int.castRingHom (ZMod q))) := by
  refine ⟨557, (checkOne_sound rabinCert_56.down).1, by norm_num, ?_⟩
  rw [map_P_eq 56 557 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_56.down).2

private def rabinCert_57 : PLift (checkOne 57 547 [3, 19] = true) := ⟨by decide +kernel⟩

private lemma case_57 : ∃ q : ℕ, q.Prime ∧ q ≤ (57 + 4) * (57 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 57).map (Int.castRingHom (ZMod q))) := by
  refine ⟨547, (checkOne_sound rabinCert_57.down).1, by norm_num, ?_⟩
  rw [map_P_eq 57 547 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_57.down).2

private def rabinCert_58 : PLift (checkOne 58 73 [2, 29] = true) := ⟨by decide +kernel⟩

private lemma case_58 : ∃ q : ℕ, q.Prime ∧ q ≤ (58 + 4) * (58 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 58).map (Int.castRingHom (ZMod q))) := by
  refine ⟨73, (checkOne_sound rabinCert_58.down).1, by norm_num, ?_⟩
  rw [map_P_eq 58 73 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_58.down).2

private def rabinCert_59 : PLift (checkOne 59 97 [59] = true) := ⟨by decide +kernel⟩

private lemma case_59 : ∃ q : ℕ, q.Prime ∧ q ≤ (59 + 4) * (59 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 59).map (Int.castRingHom (ZMod q))) := by
  refine ⟨97, (checkOne_sound rabinCert_59.down).1, by norm_num, ?_⟩
  rw [map_P_eq 59 97 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_59.down).2

private def rabinCert_60 : PLift (checkOne 60 127 [2, 3, 5] = true) := ⟨by decide +kernel⟩

private lemma case_60 : ∃ q : ℕ, q.Prime ∧ q ≤ (60 + 4) * (60 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 60).map (Int.castRingHom (ZMod q))) := by
  refine ⟨127, (checkOne_sound rabinCert_60.down).1, by norm_num, ?_⟩
  rw [map_P_eq 60 127 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_60.down).2

private def rabinCert_61 : PLift (checkOne 61 97 [61] = true) := ⟨by decide +kernel⟩

private lemma case_61 : ∃ q : ℕ, q.Prime ∧ q ≤ (61 + 4) * (61 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 61).map (Int.castRingHom (ZMod q))) := by
  refine ⟨97, (checkOne_sound rabinCert_61.down).1, by norm_num, ?_⟩
  rw [map_P_eq 61 97 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_61.down).2

private def rabinCert_62 : PLift (checkOne 62 61 [2, 31] = true) := ⟨by decide +kernel⟩

private lemma case_62 : ∃ q : ℕ, q.Prime ∧ q ≤ (62 + 4) * (62 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 62).map (Int.castRingHom (ZMod q))) := by
  refine ⟨61, (checkOne_sound rabinCert_62.down).1, by norm_num, ?_⟩
  rw [map_P_eq 62 61 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_62.down).2

private def rabinCert_63 : PLift (checkOne 63 2 [3, 7] = true) := ⟨by decide +kernel⟩

private lemma case_63 : ∃ q : ℕ, q.Prime ∧ q ≤ (63 + 4) * (63 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 63).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_63.down).1, by norm_num, ?_⟩
  rw [map_P_eq 63 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_63.down).2

private def rabinCert_64 : PLift (checkOne 64 43 [2] = true) := ⟨by decide +kernel⟩

private lemma case_64 : ∃ q : ℕ, q.Prime ∧ q ≤ (64 + 4) * (64 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 64).map (Int.castRingHom (ZMod q))) := by
  refine ⟨43, (checkOne_sound rabinCert_64.down).1, by norm_num, ?_⟩
  rw [map_P_eq 64 43 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_64.down).2

private def rabinCert_65 : PLift (checkOne 65 983 [5, 13] = true) := ⟨by decide +kernel⟩

private lemma case_65 : ∃ q : ℕ, q.Prime ∧ q ≤ (65 + 4) * (65 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 65).map (Int.castRingHom (ZMod q))) := by
  refine ⟨983, (checkOne_sound rabinCert_65.down).1, by norm_num, ?_⟩
  rw [map_P_eq 65 983 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_65.down).2

private def rabinCert_66 : PLift (checkOne 66 1783 [2, 3, 11] = true) := ⟨by decide +kernel⟩

private lemma case_66 : ∃ q : ℕ, q.Prime ∧ q ≤ (66 + 4) * (66 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 66).map (Int.castRingHom (ZMod q))) := by
  refine ⟨1783, (checkOne_sound rabinCert_66.down).1, by norm_num, ?_⟩
  rw [map_P_eq 66 1783 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_66.down).2

private def rabinCert_67 : PLift (checkOne 67 157 [67] = true) := ⟨by decide +kernel⟩

private lemma case_67 : ∃ q : ℕ, q.Prime ∧ q ≤ (67 + 4) * (67 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 67).map (Int.castRingHom (ZMod q))) := by
  refine ⟨157, (checkOne_sound rabinCert_67.down).1, by norm_num, ?_⟩
  rw [map_P_eq 67 157 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_67.down).2

private def rabinCert_68 : PLift (checkOne 68 23 [2, 17] = true) := ⟨by decide +kernel⟩

private lemma case_68 : ∃ q : ℕ, q.Prime ∧ q ≤ (68 + 4) * (68 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 68).map (Int.castRingHom (ZMod q))) := by
  refine ⟨23, (checkOne_sound rabinCert_68.down).1, by norm_num, ?_⟩
  rw [map_P_eq 68 23 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_68.down).2

private def rabinCert_69 : PLift (checkOne 69 103 [3, 23] = true) := ⟨by decide +kernel⟩

private lemma case_69 : ∃ q : ℕ, q.Prime ∧ q ≤ (69 + 4) * (69 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 69).map (Int.castRingHom (ZMod q))) := by
  refine ⟨103, (checkOne_sound rabinCert_69.down).1, by norm_num, ?_⟩
  rw [map_P_eq 69 103 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_69.down).2

private def rabinCert_70 : PLift (checkOne 70 83 [2, 5, 7] = true) := ⟨by decide +kernel⟩

private lemma case_70 : ∃ q : ℕ, q.Prime ∧ q ≤ (70 + 4) * (70 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 70).map (Int.castRingHom (ZMod q))) := by
  refine ⟨83, (checkOne_sound rabinCert_70.down).1, by norm_num, ?_⟩
  rw [map_P_eq 70 83 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_70.down).2

private def rabinCert_71 : PLift (checkOne 71 293 [71] = true) := ⟨by decide +kernel⟩

private lemma case_71 : ∃ q : ℕ, q.Prime ∧ q ≤ (71 + 4) * (71 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 71).map (Int.castRingHom (ZMod q))) := by
  refine ⟨293, (checkOne_sound rabinCert_71.down).1, by norm_num, ?_⟩
  rw [map_P_eq 71 293 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_71.down).2

private def rabinCert_72 : PLift (checkOne 72 103 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_72 : ∃ q : ℕ, q.Prime ∧ q ≤ (72 + 4) * (72 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 72).map (Int.castRingHom (ZMod q))) := by
  refine ⟨103, (checkOne_sound rabinCert_72.down).1, by norm_num, ?_⟩
  rw [map_P_eq 72 103 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_72.down).2

private def rabinCert_73 : PLift (checkOne 73 547 [73] = true) := ⟨by decide +kernel⟩

private lemma case_73 : ∃ q : ℕ, q.Prime ∧ q ≤ (73 + 4) * (73 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 73).map (Int.castRingHom (ZMod q))) := by
  refine ⟨547, (checkOne_sound rabinCert_73.down).1, by norm_num, ?_⟩
  rw [map_P_eq 73 547 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_73.down).2

private def rabinCert_74 : PLift (checkOne 74 19 [2, 37] = true) := ⟨by decide +kernel⟩

private lemma case_74 : ∃ q : ℕ, q.Prime ∧ q ≤ (74 + 4) * (74 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 74).map (Int.castRingHom (ZMod q))) := by
  refine ⟨19, (checkOne_sound rabinCert_74.down).1, by norm_num, ?_⟩
  rw [map_P_eq 74 19 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_74.down).2

private def rabinCert_75 : PLift (checkOne 75 3 [3, 5] = true) := ⟨by decide +kernel⟩

private lemma case_75 : ∃ q : ℕ, q.Prime ∧ q ≤ (75 + 4) * (75 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 75).map (Int.castRingHom (ZMod q))) := by
  refine ⟨3, (checkOne_sound rabinCert_75.down).1, by norm_num, ?_⟩
  rw [map_P_eq 75 3 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_75.down).2

private def rabinCert_76 : PLift (checkOne 76 23 [2, 19] = true) := ⟨by decide +kernel⟩

private lemma case_76 : ∃ q : ℕ, q.Prime ∧ q ≤ (76 + 4) * (76 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 76).map (Int.castRingHom (ZMod q))) := by
  refine ⟨23, (checkOne_sound rabinCert_76.down).1, by norm_num, ?_⟩
  rw [map_P_eq 76 23 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_76.down).2

private def rabinCert_77 : PLift (checkOne 77 137 [7, 11] = true) := ⟨by decide +kernel⟩

private lemma case_77 : ∃ q : ℕ, q.Prime ∧ q ≤ (77 + 4) * (77 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 77).map (Int.castRingHom (ZMod q))) := by
  refine ⟨137, (checkOne_sound rabinCert_77.down).1, by norm_num, ?_⟩
  rw [map_P_eq 77 137 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_77.down).2

private def rabinCert_78 : PLift (checkOne 78 3 [2, 3, 13] = true) := ⟨by decide +kernel⟩

private lemma case_78 : ∃ q : ℕ, q.Prime ∧ q ≤ (78 + 4) * (78 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 78).map (Int.castRingHom (ZMod q))) := by
  refine ⟨3, (checkOne_sound rabinCert_78.down).1, by norm_num, ?_⟩
  rw [map_P_eq 78 3 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_78.down).2

private def rabinCert_79 : PLift (checkOne 79 211 [79] = true) := ⟨by decide +kernel⟩

private lemma case_79 : ∃ q : ℕ, q.Prime ∧ q ≤ (79 + 4) * (79 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 79).map (Int.castRingHom (ZMod q))) := by
  refine ⟨211, (checkOne_sound rabinCert_79.down).1, by norm_num, ?_⟩
  rw [map_P_eq 79 211 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_79.down).2

private def rabinCert_80 : PLift (checkOne 80 1567 [2, 5] = true) := ⟨by decide +kernel⟩

private lemma case_80 : ∃ q : ℕ, q.Prime ∧ q ≤ (80 + 4) * (80 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 80).map (Int.castRingHom (ZMod q))) := by
  refine ⟨1567, (checkOne_sound rabinCert_80.down).1, by norm_num, ?_⟩
  rw [map_P_eq 80 1567 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_80.down).2

private def rabinCert_81 : PLift (checkOne 81 773 [3] = true) := ⟨by decide +kernel⟩

private lemma case_81 : ∃ q : ℕ, q.Prime ∧ q ≤ (81 + 4) * (81 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 81).map (Int.castRingHom (ZMod q))) := by
  refine ⟨773, (checkOne_sound rabinCert_81.down).1, by norm_num, ?_⟩
  rw [map_P_eq 81 773 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_81.down).2

private def rabinCert_82 : PLift (checkOne 82 67 [2, 41] = true) := ⟨by decide +kernel⟩

private lemma case_82 : ∃ q : ℕ, q.Prime ∧ q ≤ (82 + 4) * (82 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 82).map (Int.castRingHom (ZMod q))) := by
  refine ⟨67, (checkOne_sound rabinCert_82.down).1, by norm_num, ?_⟩
  rw [map_P_eq 82 67 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_82.down).2

private def rabinCert_83 : PLift (checkOne 83 457 [83] = true) := ⟨by decide +kernel⟩

private lemma case_83 : ∃ q : ℕ, q.Prime ∧ q ≤ (83 + 4) * (83 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 83).map (Int.castRingHom (ZMod q))) := by
  refine ⟨457, (checkOne_sound rabinCert_83.down).1, by norm_num, ?_⟩
  rw [map_P_eq 83 457 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_83.down).2

private def rabinCert_84 : PLift (checkOne 84 229 [2, 3, 7] = true) := ⟨by decide +kernel⟩

private lemma case_84 : ∃ q : ℕ, q.Prime ∧ q ≤ (84 + 4) * (84 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 84).map (Int.castRingHom (ZMod q))) := by
  refine ⟨229, (checkOne_sound rabinCert_84.down).1, by norm_num, ?_⟩
  rw [map_P_eq 84 229 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_84.down).2

private def rabinCert_85 : PLift (checkOne 85 2 [5, 17] = true) := ⟨by decide +kernel⟩

private lemma case_85 : ∃ q : ℕ, q.Prime ∧ q ≤ (85 + 4) * (85 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 85).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2, (checkOne_sound rabinCert_85.down).1, by norm_num, ?_⟩
  rw [map_P_eq 85 2 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_85.down).2

private def rabinCert_86 : PLift (checkOne 86 457 [2, 43] = true) := ⟨by decide +kernel⟩

private lemma case_86 : ∃ q : ℕ, q.Prime ∧ q ≤ (86 + 4) * (86 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 86).map (Int.castRingHom (ZMod q))) := by
  refine ⟨457, (checkOne_sound rabinCert_86.down).1, by norm_num, ?_⟩
  rw [map_P_eq 86 457 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_86.down).2

private def rabinCert_87 : PLift (checkOne 87 691 [3, 29] = true) := ⟨by decide +kernel⟩

private lemma case_87 : ∃ q : ℕ, q.Prime ∧ q ≤ (87 + 4) * (87 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 87).map (Int.castRingHom (ZMod q))) := by
  refine ⟨691, (checkOne_sound rabinCert_87.down).1, by norm_num, ?_⟩
  rw [map_P_eq 87 691 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_87.down).2

private def rabinCert_88 : PLift (checkOne 88 2087 [2, 11] = true) := ⟨by decide +kernel⟩

private lemma case_88 : ∃ q : ℕ, q.Prime ∧ q ≤ (88 + 4) * (88 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 88).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2087, (checkOne_sound rabinCert_88.down).1, by norm_num, ?_⟩
  rw [map_P_eq 88 2087 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_88.down).2

private def rabinCert_89 : PLift (checkOne 89 1361 [89] = true) := ⟨by decide +kernel⟩

private lemma case_89 : ∃ q : ℕ, q.Prime ∧ q ≤ (89 + 4) * (89 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 89).map (Int.castRingHom (ZMod q))) := by
  refine ⟨1361, (checkOne_sound rabinCert_89.down).1, by norm_num, ?_⟩
  rw [map_P_eq 89 1361 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_89.down).2

private def rabinCert_90 : PLift (checkOne 90 337 [2, 3, 5] = true) := ⟨by decide +kernel⟩

private lemma case_90 : ∃ q : ℕ, q.Prime ∧ q ≤ (90 + 4) * (90 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 90).map (Int.castRingHom (ZMod q))) := by
  refine ⟨337, (checkOne_sound rabinCert_90.down).1, by norm_num, ?_⟩
  rw [map_P_eq 90 337 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_90.down).2

private def rabinCert_91 : PLift (checkOne 91 1787 [7, 13] = true) := ⟨by decide +kernel⟩

private lemma case_91 : ∃ q : ℕ, q.Prime ∧ q ≤ (91 + 4) * (91 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 91).map (Int.castRingHom (ZMod q))) := by
  refine ⟨1787, (checkOne_sound rabinCert_91.down).1, by norm_num, ?_⟩
  rw [map_P_eq 91 1787 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_91.down).2

private def rabinCert_92 : PLift (checkOne 92 521 [2, 23] = true) := ⟨by decide +kernel⟩

private lemma case_92 : ∃ q : ℕ, q.Prime ∧ q ≤ (92 + 4) * (92 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 92).map (Int.castRingHom (ZMod q))) := by
  refine ⟨521, (checkOne_sound rabinCert_92.down).1, by norm_num, ?_⟩
  rw [map_P_eq 92 521 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_92.down).2

private def rabinCert_93 : PLift (checkOne 93 3433 [3, 31] = true) := ⟨by decide +kernel⟩

private lemma case_93 : ∃ q : ℕ, q.Prime ∧ q ≤ (93 + 4) * (93 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 93).map (Int.castRingHom (ZMod q))) := by
  refine ⟨3433, (checkOne_sound rabinCert_93.down).1, by norm_num, ?_⟩
  rw [map_P_eq 93 3433 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_93.down).2

private def rabinCert_94 : PLift (checkOne 94 419 [2, 47] = true) := ⟨by decide +kernel⟩

private lemma case_94 : ∃ q : ℕ, q.Prime ∧ q ≤ (94 + 4) * (94 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 94).map (Int.castRingHom (ZMod q))) := by
  refine ⟨419, (checkOne_sound rabinCert_94.down).1, by norm_num, ?_⟩
  rw [map_P_eq 94 419 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_94.down).2

private def rabinCert_95 : PLift (checkOne 95 383 [5, 19] = true) := ⟨by decide +kernel⟩

private lemma case_95 : ∃ q : ℕ, q.Prime ∧ q ≤ (95 + 4) * (95 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 95).map (Int.castRingHom (ZMod q))) := by
  refine ⟨383, (checkOne_sound rabinCert_95.down).1, by norm_num, ?_⟩
  rw [map_P_eq 95 383 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_95.down).2

private def rabinCert_96 : PLift (checkOne 96 2579 [2, 3] = true) := ⟨by decide +kernel⟩

private lemma case_96 : ∃ q : ℕ, q.Prime ∧ q ≤ (96 + 4) * (96 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 96).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2579, (checkOne_sound rabinCert_96.down).1, by norm_num, ?_⟩
  rw [map_P_eq 96 2579 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_96.down).2

private def rabinCert_97 : PLift (checkOne 97 43 [97] = true) := ⟨by decide +kernel⟩

private lemma case_97 : ∃ q : ℕ, q.Prime ∧ q ≤ (97 + 4) * (97 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 97).map (Int.castRingHom (ZMod q))) := by
  refine ⟨43, (checkOne_sound rabinCert_97.down).1, by norm_num, ?_⟩
  rw [map_P_eq 97 43 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_97.down).2

private def rabinCert_98 : PLift (checkOne 98 97 [2, 7] = true) := ⟨by decide +kernel⟩

private lemma case_98 : ∃ q : ℕ, q.Prime ∧ q ≤ (98 + 4) * (98 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 98).map (Int.castRingHom (ZMod q))) := by
  refine ⟨97, (checkOne_sound rabinCert_98.down).1, by norm_num, ?_⟩
  rw [map_P_eq 98 97 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_98.down).2

private def rabinCert_99 : PLift (checkOne 99 2111 [3, 11] = true) := ⟨by decide +kernel⟩

private lemma case_99 : ∃ q : ℕ, q.Prime ∧ q ≤ (99 + 4) * (99 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 99).map (Int.castRingHom (ZMod q))) := by
  refine ⟨2111, (checkOne_sound rabinCert_99.down).1, by norm_num, ?_⟩
  rw [map_P_eq 99 2111 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_99.down).2

private def rabinCert_100 : PLift (checkOne 100 263 [2, 5] = true) := ⟨by decide +kernel⟩

private lemma case_100 : ∃ q : ℕ, q.Prime ∧ q ≤ (100 + 4) * (100 + 5) + 1 ∧
    Irreducible ((OMA.S_oeis_a224480.P 100).map (Int.castRingHom (ZMod q))) := by
  refine ⟨263, (checkOne_sound rabinCert_100.down).1, by norm_num, ?_⟩
  rw [map_P_eq 100 263 (by decide) (by decide)]
  exact (checkOne_sound rabinCert_100.down).2

end OMA_oeis_a224480_R1_H1

open OMA_oeis_a224480_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a224480_R1.H1 := by
  intro n hn1 hn100
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100
