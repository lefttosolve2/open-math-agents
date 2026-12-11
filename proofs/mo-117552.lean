-- Upstream: statements/mo-117552.lean (declaration OMA.S_mo_117552.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_117552
import Mathlib

open OMA.S_mo_117552

theorem OMA.solution : type_of% @OMA.S_mo_117552.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ a b
    refine ⟨?_, ?_, ?_⟩
    · simp [matDet, steinbergSec]
    · simp [adjQuot, matTr, matTr2, steinbergSec]
    · simp [matDet, cyclicBasis, matVec, steinbergSec, vecE3]
  · intro K _ M
    refine ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, matTr, matTr2, matDet, matId] <;> ring
    · intro h v
      simp only [matDet] at h
      refine ⟨?_, ?_⟩
      · simp only [matDet, conjMat, cyclicBasis]
        simp
        ring
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp [matMul, conjMat, matVec, steinbergSec, matTr, matTr2] <;>
          first
            | ring1
            | linear_combination (v 0) * h
            | linear_combination (v 1) * h
            | linear_combination (v 2) * h
  · intro K _ q a b
    refine ⟨?_, ?_, ?_⟩
    · simp [matDet, popovMat]
    · simp [adjQuot, matTr, matTr2, popovMat]
      ring
    · simp [matDet, cyclicBasis, matVec, popovMat, vecE3]
  · intro K _ p d hp hd hfrob hsurj
    have hf : ∀ n : ℕ, ∀ x y : K, (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
      intro n
      induction n with
      | zero => intro x y; simp
      | succ n ih =>
        intro x y
        rw [pow_succ, pow_mul, ih, hfrob, ← pow_mul, ← pow_mul]
    have hs : ∀ n : ℕ, ∀ y : K, ∃ x : K, x ^ (p ^ n) = y := by
      intro n
      induction n with
      | zero => intro y; exact ⟨y, by simp⟩
      | succ n ih =>
        intro y
        obtain ⟨z, hz⟩ := hsurj y
        obtain ⟨x, hx⟩ := ih z
        exact ⟨x, by rw [pow_succ, pow_mul, hx, hz]⟩
    have hval : ∀ a b : K, adjQuot (popovMat (p ^ d) a b) = (a ^ (p ^ d), b + a * (a ^ (p ^ d) - a)) := by
      intro a b
      simp [adjQuot, matTr, matTr2, popovMat]
      ring
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ e
      simp only [hval, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have ha : a = a' := by
        have : (a - a') ^ (p ^ d) = 0 := by rw [hf, e1, sub_self]
        exact sub_eq_zero.mp (pow_eq_zero_iff (by positivity) |>.mp this)
      subst ha
      simp only [Prod.mk.injEq, true_and]
      linear_combination e2
    · rintro ⟨u, w⟩
      obtain ⟨a, ha⟩ := hs d u
      refine ⟨(a, w - a * (a ^ (p ^ d) - a)), ?_⟩
      simp only [hval, ha, Prod.mk.injEq, true_and]
      ring
  · intro K _ p d hp hd hp0
    refine ⟨?_, ?_⟩
    · intro g
      have h2 : 2 ≤ p ^ d := le_trans hp (Nat.le_self_pow (by omega) p)
      have : 1 % p ^ d ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [compPowCoeff, this]
    · intro a
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp [pow_succ, hp0]
