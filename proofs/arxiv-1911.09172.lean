import OMAStatements.S_arxiv_1911_09172
import Mathlib

/-!
The map is a permutation of a finite set, so its order gives a positive period. For the
second claim, the j-th iterate of (0, m) is ((-1)^(j+1) fib j m, (-1)^j fib (j+1) m). When m
is a unit, period k means fib k = 0 and (-1)^k fib (k+1) = 1, while the Fibonacci condition
means fib k = 0 and fib (k+1) = 1; Cassini's identity shows these agree.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_09172.main := by
  intro m n hn
  have : NeZero n := ⟨by omega⟩
  have hclosed : ∀ j : ℕ, (@OMA.S_arxiv_1911_09172.rotationMap n)^[j] (0, (m : ZMod n)) =
      ((-1 : ZMod n) ^ (j + 1) * (Nat.fib j : ZMod n) * m,
        (-1 : ZMod n) ^ j * (Nat.fib (j + 1) : ZMod n) * m) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      have e : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
      simp only [OMA.S_arxiv_1911_09172.rotationMap, Prod.mk.injEq]
      rw [e, Nat.cast_add]
      constructor <;> ring
  refine ⟨?_, ?_⟩
  · let σ : Equiv.Perm (ZMod n × ZMod n) :=
      ⟨@OMA.S_arxiv_1911_09172.rotationMap n, fun p => (p.1 + p.2, p.1),
        fun p => by simp [OMA.S_arxiv_1911_09172.rotationMap],
        fun p => by simp [OMA.S_arxiv_1911_09172.rotationMap]⟩
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    have h := congrArg (fun τ : Equiv.Perm (ZMod n × ZMod n) => τ (0, (m : ZMod n)))
      (pow_orderOf_eq_one σ)
    exact h
  · intro hcop k
    have hu : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
    have hu1 : IsUnit ((-1 : ZMod n) ^ (k + 1)) := by
      apply IsUnit.pow
      exact isUnit_one.neg
    have hper : Function.IsPeriodicPt (@OMA.S_arxiv_1911_09172.rotationMap n) k
        (0, (m : ZMod n)) ↔ ((Nat.fib k : ZMod n) = 0 ∧
          (-1 : ZMod n) ^ k * (Nat.fib (k + 1) : ZMod n) = 1) := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [hclosed k, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · exact hu1.mul_right_eq_zero.mp (hu.mul_left_inj.mp (h1.trans (zero_mul _).symm))
        · exact hu.mul_left_inj.mp (h2.trans (one_mul _).symm)
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [h1, mul_zero, zero_mul]
        · rw [h2, one_mul]
    have hfib : (∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = (Nat.fib j : ZMod n)) ↔
        ((Nat.fib k : ZMod n) = 0 ∧ (Nat.fib (k + 1) : ZMod n) = 1) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h 0
          rw [zero_add, Nat.fib_zero, Nat.cast_zero] at h0
          exact h0
        · have h1 := h 1
          rw [add_comm, Nat.fib_one, Nat.cast_one] at h1
          exact h1
      · rintro ⟨hQ1, hQ2⟩
        have key : ∀ j : ℕ, (Nat.fib (j + k) : ZMod n) = Nat.fib j ∧
            (Nat.fib (j + 1 + k) : ZMod n) = Nat.fib (j + 1) := by
          intro j
          induction j with
          | zero =>
            constructor
            · rw [zero_add, Nat.fib_zero, Nat.cast_zero]
              exact hQ1
            · rw [zero_add, add_comm, Nat.fib_one, Nat.cast_one]
              exact hQ2
          | succ j ih =>
            refine ⟨ih.2, ?_⟩
            have e1 : Nat.fib (j + 1 + 1 + k) = Nat.fib (j + k) + Nat.fib (j + 1 + k) := by
              rw [show j + 1 + 1 + k = (j + k) + 2 by omega, Nat.fib_add_two,
                show j + k + 1 = j + 1 + k by omega]
            have e2 : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
            rw [e1, e2, Nat.cast_add, Nat.cast_add, ih.1, ih.2]
        exact fun j => (key j).1
    have cass : ∀ i : ℕ, (Nat.fib (i + 1) : ℤ) ^ 2 - Nat.fib (i + 1) * Nat.fib i -
        (Nat.fib i : ℤ) ^ 2 = (-1) ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have e : Nat.fib (i + 1 + 1) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
        rw [e, Nat.cast_add, pow_succ (-1 : ℤ) i, ← ih]
        ring
    have hc := congrArg (Int.cast : ℤ → ZMod n) (cass k)
    push_cast at hc
    rw [hper, hfib]
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨hA, ?_⟩
      have hF2 : (Nat.fib (k + 1) : ZMod n) ^ 2 = (-1 : ZMod n) ^ k := by
        rw [← hc, hA]
        ring
      have hε : ((-1 : ZMod n) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hFe : (Nat.fib (k + 1) : ZMod n) = (-1 : ZMod n) ^ k := by
        linear_combination (-1 : ZMod n) ^ k * hB - (Nat.fib (k + 1) : ZMod n) * hε
      linear_combination (1 + (Nat.fib (k + 1) : ZMod n) + (-1 : ZMod n) ^ k) * hFe - hF2 + hε
    · rintro ⟨hA, hC⟩
      refine ⟨hA, ?_⟩
      have hF2 : (Nat.fib (k + 1) : ZMod n) ^ 2 = (-1 : ZMod n) ^ k := by
        rw [← hc, hA]
        ring
      linear_combination ((-1 : ZMod n) ^ k + (Nat.fib (k + 1) : ZMod n) + 1) * hC - hF2
