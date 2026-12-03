import OMAStatements.S_arxiv_1911_09172
import Mathlib

namespace OMA.PFibRot

open OMA.S_arxiv_1911_09172

/-- Closed form of the orbit of `(0, m)` under the rotation map. -/
theorem iterate_formula (n m k : ℕ) :
    (@rotationMap n)^[k] (0, (m : ZMod n)) =
      ((-1 : ZMod n) ^ (k + 1) * (Nat.fib k : ZMod n) * (m : ZMod n),
       (-1 : ZMod n) ^ k * (Nat.fib (k + 1) : ZMod n) * (m : ZMod n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have e : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [e]
    simp only [rotationMap]
    refine Prod.ext ?_ ?_
    · simp only
      ring
    · simp only
      push_cast
      ring

/-- Cassini-type identity for consecutive Fibonacci numbers, in `ZMod n`. -/
theorem cassini (n k : ℕ) :
    (Nat.fib (k + 1) : ZMod n) ^ 2 - (Nat.fib (k + 1) : ZMod n) * (Nat.fib k : ZMod n)
      - (Nat.fib k : ZMod n) ^ 2 = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [e, pow_succ]
    push_cast
    linear_combination (-1 : ZMod n) * ih

/-- The Fibonacci sequence mod `n` is `k`-periodic iff `F k = 0` and `F (k+1) = 1`. -/
theorem shift_iff (n k : ℕ) :
    (∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n)) ↔
      ((Nat.fib k : ZMod n) = 0 ∧ (Nat.fib (k + 1) : ZMod n) = 1) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0
      simpa using h0
    · have h1 := h 1
      rw [Nat.add_comm 1 k] at h1
      simpa using h1
  · rintro ⟨h0, h1⟩
    have key : ∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n) ∧
        (Nat.fib (j + 1 + k) : ZMod n) = (Nat.fib (j + 1) : ZMod n) := by
      intro j
      induction j with
      | zero =>
        refine ⟨?_, ?_⟩
        · simpa using h0
        · rw [Nat.add_comm (0 + 1) k]
          simpa using h1
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        have e1 : Nat.fib (j + 1 + 1 + k) = Nat.fib (j + k) + Nat.fib (j + 1 + k) := by
          have e : j + 1 + 1 + k = (j + k) + 2 := by ring
          have e' : j + k + 1 = j + 1 + k := by ring
          rw [e, Nat.fib_add_two, e']
        have e2 : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
        rw [e1, e2]
        push_cast
        rw [ih.1, ih.2]
    exact fun j => (key j).1

/-- Every point of the finite grid is periodic for the (invertible) rotation map. -/
theorem exists_period (n : ℕ) (hn : 0 < n) (p : ZMod n × ZMod n) :
    ∃ k > 0, (@rotationMap n)^[k] p = p := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let σ : Equiv.Perm (ZMod n × ZMod n) :=
    { toFun := rotationMap
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun q => by simp [rotationMap]
      right_inv := fun q => by simp [rotationMap] }
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have h1 : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
  have h2 : (⇑σ)^[orderOf σ] p = p := by
    rw [Equiv.Perm.iterate_eq_pow, h1]
    rfl
  exact h2

/-- Periodicity of `(0, m)` in terms of Fibonacci numbers, for `m` coprime to `n`. -/
theorem periodic_iff (n m k : ℕ) (hmn : m.Coprime n) :
    Function.IsPeriodicPt (@rotationMap n) k (0, (m : ZMod n)) ↔
      ((Nat.fib k : ZMod n) = 0 ∧ (Nat.fib (k + 1) : ZMod n) = 1) := by
  have hu : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hmn
  have hs : ((-1 : ZMod n) ^ k) * ((-1 : ZMod n) ^ k) = 1 := by
    rw [← mul_pow]
    simp
  have hc := cassini n k
  show (@rotationMap n)^[k] (0, (m : ZMod n)) = (0, (m : ZMod n)) ↔ _
  rw [iterate_formula, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hF : (Nat.fib k : ZMod n) = 0 :=
      neg_one_pow_mul_eq_zero_iff.mp (hu.mul_left_eq_zero.mp h1)
    have hG : (-1 : ZMod n) ^ k * (Nat.fib (k + 1) : ZMod n) = 1 := by
      apply hu.mul_left_inj.mp
      rw [one_mul]
      exact h2
    have hE : (Nat.fib (k + 1) : ZMod n) = (-1) ^ k := by
      linear_combination ((-1 : ZMod n) ^ k) * hG - (Nat.fib (k + 1) : ZMod n) * hs
    refine ⟨hF, ?_⟩
    linear_combination hE + hs - hc
      + ((Nat.fib (k + 1) : ZMod n) + (-1) ^ k) * hE
      - ((Nat.fib (k + 1) : ZMod n) + (Nat.fib k : ZMod n)) * hF
  · rintro ⟨hF, hB⟩
    refine ⟨?_, ?_⟩
    · rw [hF]
      simp
    · linear_combination ((-1 : ZMod n) ^ k) * (m : ZMod n) * hB - (m : ZMod n) * hc
        + (m : ZMod n) * ((Nat.fib (k + 1) : ZMod n) + 1) * hB
        - (m : ZMod n) * ((Nat.fib (k + 1) : ZMod n) + (Nat.fib k : ZMod n)) * hF

end OMA.PFibRot

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_09172.main := by
  intro m n hn
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk, h⟩ := OMA.PFibRot.exists_period n hn (0, (m : ZMod n))
    exact ⟨k, hk, h⟩
  · intro hmn k
    rw [OMA.PFibRot.shift_iff]
    exact OMA.PFibRot.periodic_iff n m k hmn
