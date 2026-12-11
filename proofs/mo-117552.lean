import OMAStatements.S_mo_117552
import Mathlib

/-!
Every item is an explicit computation with 3 x 3 matrices: determinants, traces and the
Cayley-Hamilton identity are polynomial identities checked by ring; the conjugacy
relation uses Cayley-Hamilton with det M = 1. Bijectivity in characteristic p uses the
iterated additive Frobenius and iterated p-th roots.
-/

open OMA.S_mo_117552 in
theorem OMA.solution : type_of% @OMA.S_mo_117552.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ a b
    have hgen : ∀ M : Mat3 K, M 0 2 = 1 → M 1 2 = 0 → M 2 2 = 0 → M 1 0 = 1 → M 2 0 = 0 →
        matDet (cyclicBasis M vecE3) = 1 := by
      intro M h02 h12 h22 h10 h20
      have m0 : matVec M vecE3 0 = 1 := by
        show M 0 0 * 0 + M 0 1 * 0 + M 0 2 * 1 = 1
        rw [h02]
        ring
      have m1 : matVec M vecE3 1 = 0 := by
        show M 1 0 * 0 + M 1 1 * 0 + M 1 2 * 1 = 0
        rw [h12]
        ring
      have m2 : matVec M vecE3 2 = 0 := by
        show M 2 0 * 0 + M 2 1 * 0 + M 2 2 * 1 = 0
        rw [h22]
        ring
      have n0 : matVec M (matVec M vecE3) 0 = M 0 0 := by
        show M 0 0 * matVec M vecE3 0 + M 0 1 * matVec M vecE3 1 + M 0 2 * matVec M vecE3 2
          = M 0 0
        rw [m0, m1, m2]
        ring
      have n1 : matVec M (matVec M vecE3) 1 = M 1 0 := by
        show M 1 0 * matVec M vecE3 0 + M 1 1 * matVec M vecE3 1 + M 1 2 * matVec M vecE3 2
          = M 1 0
        rw [m0, m1, m2]
        ring
      have n2 : matVec M (matVec M vecE3) 2 = M 2 0 := by
        show M 2 0 * matVec M vecE3 0 + M 2 1 * matVec M vecE3 1 + M 2 2 * matVec M vecE3 2
          = M 2 0
        rw [m0, m1, m2]
        ring
      show (0 : K) * (matVec M vecE3 1 * matVec M (matVec M vecE3) 2
            - matVec M (matVec M vecE3) 1 * matVec M vecE3 2)
          - matVec M vecE3 0 * (0 * matVec M (matVec M vecE3) 2
            - matVec M (matVec M vecE3) 1 * 1)
          + matVec M (matVec M vecE3) 0 * (0 * matVec M vecE3 2 - matVec M vecE3 1 * 1) = 1
      rw [n0, n1, n2, m0, m1, m2, h10, h20]
      ring
    refine ⟨?_, ?_, hgen _ rfl rfl rfl rfl rfl⟩
    · show a * ((0 : K) * 0 - 0 * 1) - (-b) * (1 * 0 - 0 * 0) + 1 * (1 * 1 - 0 * 0) = 1
      ring
    · show ((a + 0 + 0, (a * 0 - (-b) * 1) + (a * 0 - 1 * 0) + (0 * 0 - 0 * 1)) : K × K) = (a, b)
      congr 1 <;> ring
  · intro K _ M
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [matMul, matTr, matTr2, matDet, matId] <;> ring
    · intro hdet v
      have hdet' : M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
          + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) = 1 := hdet
      have key : ∀ (m n w : Fin 3 → K) (t : K),
          m 0 * ((n 1 - t * m 1) * w 2 - w 1 * (n 2 - t * m 2))
            - (n 0 - t * m 0) * (m 1 * w 2 - w 1 * m 2)
            + w 0 * (m 1 * (n 2 - t * m 2) - (n 1 - t * m 1) * m 2)
          = w 0 * (m 1 * n 2 - n 1 * m 2) - m 0 * (w 1 * n 2 - n 1 * w 2)
            + n 0 * (w 1 * m 2 - m 1 * w 2) := by
        intro m n w t
        ring
      have hc0 : ∀ i : Fin 3, matMul M (conjMat M v) i 0
          = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) i 0 := by
        intro i
        show M i 0 * matVec M v 0 + M i 1 * matVec M v 1 + M i 2 * matVec M v 2
          = matVec M v i * matTr M
            + ((M i 0 * matVec M v 0 + M i 1 * matVec M v 1 + M i 2 * matVec M v 2)
              - matTr M * matVec M v i) * 1 + v i * 0
        ring
      have hc2 : ∀ i : Fin 3, matMul M (conjMat M v) i 2
          = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) i 2 := by
        intro i
        show M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2
          = (M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2) * 1
            + (matVec M (matVec M v) i - matTr M * matVec M v i) * 0 + v i * 0
        ring
      have hc10 : matMul M (conjMat M v) 0 1
          = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) 0 1 := by
        show M 0 0 * (matVec M (matVec M v) 0 - matTr M * matVec M v 0)
            + M 0 1 * (matVec M (matVec M v) 1 - matTr M * matVec M v 1)
            + M 0 2 * (matVec M (matVec M v) 2 - matTr M * matVec M v 2)
          = matVec M v 0 * (-(matTr2 M))
            + (matVec M (matVec M v) 0 - matTr M * matVec M v 0) * 0 + v 0 * 1
        simp only [matVec, matTr, matTr2]
        linear_combination (v 0) * hdet'
      have hc11 : matMul M (conjMat M v) 1 1
          = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) 1 1 := by
        show M 1 0 * (matVec M (matVec M v) 0 - matTr M * matVec M v 0)
            + M 1 1 * (matVec M (matVec M v) 1 - matTr M * matVec M v 1)
            + M 1 2 * (matVec M (matVec M v) 2 - matTr M * matVec M v 2)
          = matVec M v 1 * (-(matTr2 M))
            + (matVec M (matVec M v) 1 - matTr M * matVec M v 1) * 0 + v 1 * 1
        simp only [matVec, matTr, matTr2]
        linear_combination (v 1) * hdet'
      have hc12 : matMul M (conjMat M v) 2 1
          = matMul (conjMat M v) (steinbergSec (matTr M) (matTr2 M)) 2 1 := by
        show M 2 0 * (matVec M (matVec M v) 0 - matTr M * matVec M v 0)
            + M 2 1 * (matVec M (matVec M v) 1 - matTr M * matVec M v 1)
            + M 2 2 * (matVec M (matVec M v) 2 - matTr M * matVec M v 2)
          = matVec M v 2 * (-(matTr2 M))
            + (matVec M (matVec M v) 2 - matTr M * matVec M v 2) * 0 + v 2 * 1
        simp only [matVec, matTr, matTr2]
        linear_combination (v 2) * hdet'
      constructor
      · exact key (matVec M v) (matVec M (matVec M v)) v (matTr M)
      · funext i j
        fin_cases j
        · exact hc0 i
        · fin_cases i
          · exact hc10
          · exact hc11
          · exact hc12
        · exact hc2 i
  · intro K _ q a b
    have hgen : ∀ M : Mat3 K, M 0 2 = 1 → M 1 2 = 0 → M 2 2 = 0 → M 1 0 = 1 → M 2 0 = 0 →
        matDet (cyclicBasis M vecE3) = 1 := by
      intro M h02 h12 h22 h10 h20
      have m0 : matVec M vecE3 0 = 1 := by
        show M 0 0 * 0 + M 0 1 * 0 + M 0 2 * 1 = 1
        rw [h02]
        ring
      have m1 : matVec M vecE3 1 = 0 := by
        show M 1 0 * 0 + M 1 1 * 0 + M 1 2 * 1 = 0
        rw [h12]
        ring
      have m2 : matVec M vecE3 2 = 0 := by
        show M 2 0 * 0 + M 2 1 * 0 + M 2 2 * 1 = 0
        rw [h22]
        ring
      have n0 : matVec M (matVec M vecE3) 0 = M 0 0 := by
        show M 0 0 * matVec M vecE3 0 + M 0 1 * matVec M vecE3 1 + M 0 2 * matVec M vecE3 2
          = M 0 0
        rw [m0, m1, m2]
        ring
      have n1 : matVec M (matVec M vecE3) 1 = M 1 0 := by
        show M 1 0 * matVec M vecE3 0 + M 1 1 * matVec M vecE3 1 + M 1 2 * matVec M vecE3 2
          = M 1 0
        rw [m0, m1, m2]
        ring
      have n2 : matVec M (matVec M vecE3) 2 = M 2 0 := by
        show M 2 0 * matVec M vecE3 0 + M 2 1 * matVec M vecE3 1 + M 2 2 * matVec M vecE3 2
          = M 2 0
        rw [m0, m1, m2]
        ring
      show (0 : K) * (matVec M vecE3 1 * matVec M (matVec M vecE3) 2
            - matVec M (matVec M vecE3) 1 * matVec M vecE3 2)
          - matVec M vecE3 0 * (0 * matVec M (matVec M vecE3) 2
            - matVec M (matVec M vecE3) 1 * 1)
          + matVec M (matVec M vecE3) 0 * (0 * matVec M vecE3 2 - matVec M vecE3 1 * 1) = 1
      rw [n0, n1, n2, m0, m1, m2, h10, h20]
      ring
    refine ⟨?_, ?_, hgen _ rfl rfl rfl rfl rfl⟩
    · show a * ((a ^ q - a) * 0 - 0 * 1) - (-b) * (1 * 0 - 0 * 0)
        + 1 * (1 * 1 - (a ^ q - a) * 0) = 1
      ring
    · show ((a + (a ^ q - a) + 0,
          (a * (a ^ q - a) - (-b) * 1) + (a * 0 - 1 * 0) + ((a ^ q - a) * 0 - 0 * 1)) : K × K)
        = (a ^ q, b + a * (a ^ q - a))
      congr 1 <;> ring
  · intro K _ p d hp _ hfrob hroot
    have hadj : ∀ a b : K, adjQuot (popovMat (p ^ d) a b)
        = (a ^ (p ^ d), b + a * (a ^ (p ^ d) - a)) := by
      intro a b
      show ((a + (a ^ (p ^ d) - a) + 0,
          (a * (a ^ (p ^ d) - a) - (-b) * 1) + (a * 0 - 1 * 0)
            + ((a ^ (p ^ d) - a) * 0 - 0 * 1)) : K × K)
        = (a ^ (p ^ d), b + a * (a ^ (p ^ d) - a))
      congr 1 <;> ring
    have hfq : ∀ n : ℕ, ∀ x y : K, (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
      intro n
      induction n with
      | zero =>
        intro x y
        simp
      | succ n ih =>
        intro x y
        rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, hfrob]
    have hrq : ∀ n : ℕ, ∀ y : K, ∃ x : K, x ^ (p ^ n) = y := by
      intro n
      induction n with
      | zero =>
        intro y
        exact ⟨y, by simp⟩
      | succ n ih =>
        intro y
        obtain ⟨z, hz⟩ := hroot y
        obtain ⟨x, hx⟩ := ih z
        exact ⟨x, by rw [pow_succ, pow_mul, hx, hz]⟩
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : adjQuot (popovMat (p ^ d) a b) = adjQuot (popovMat (p ^ d) a' b') := h
      rw [hadj, hadj] at h'
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      have h3 : (a - a') ^ (p ^ d) = 0 := by rw [hfq, h1, sub_self]
      have ha : a = a' :=
        sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero d (by omega))).mp h3)
      subst ha
      have hb : b = b' := add_right_cancel h2
      rw [hb]
    · rintro ⟨c, e⟩
      obtain ⟨a, ha⟩ := hrq d c
      refine ⟨(a, e - a * (c - a)), ?_⟩
      show adjQuot (popovMat (p ^ d) a (e - a * (c - a))) = (c, e)
      rw [hadj, ha, sub_add_cancel]
  · intro K _ p d hp hd hpK
    constructor
    · intro g
      show (if 1 % p ^ d = 0 then g.getD (1 / p ^ d) 0 else 0) ≠ (1 : K)
      have h3 : p ^ 1 ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd
      rw [pow_one] at h3
      have h4 : 1 % p ^ d ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        exact one_ne_zero
      rw [if_neg h4]
      exact zero_ne_one
    · intro a
      have hz : ((p ^ d : ℕ) : K) = 0 := by
        rw [Nat.cast_pow, hpK, zero_pow (by omega)]
      rw [hz]
      ring
