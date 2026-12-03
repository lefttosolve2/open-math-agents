import OMAStatements.S_mo_470969
import Mathlib

/-!
Suppose `P.eval p = count p` for every prime `p`. For a prime `p` with `p % 4 = 3`,
`-1` is not a square mod `p`, so `x^2 + y^2 = 0` forces `x = y = 0`; hence only the
zero triple is counted and `count p = 1`. By Dirichlet there are infinitely many such
primes, so `P` agrees with the constant `1` on an infinite set and `P = 1`. But a direct
computation gives `count 2 = 2`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hone : ∀ p (hp : p.Prime), p % 4 = 3 → @OMA.S_mo_470969.count p ⟨hp⟩ = 1 := by
    intro p hp h4
    have : Fact p.Prime := ⟨hp⟩
    have hns : ¬ IsSquare (-1 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    have key : ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
      intro x y hxy
      by_cases hy : y = 0
      · subst hy
        refine ⟨?_, rfl⟩
        simpa using hxy
      · exfalso
        apply hns
        refine ⟨x / y, ?_⟩
        have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
        rw [div_mul_div_comm, ← sq, ← sq, show x ^ 2 = -y ^ 2 by linear_combination hxy,
          neg_div, div_self hy2]
    unfold OMA.S_mo_470969.count
    rw [Finset.card_eq_one]
    refine ⟨(0, 0, 0), ?_⟩
    ext ⟨x, y, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -, h3⟩
      obtain ⟨hx, hy⟩ := key x y h1
      obtain ⟨hz, -⟩ := key z y (by rw [add_comm]; exact h3)
      exact ⟨hx, hy, hz⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
  have hinf : Set.Infinite {x : ℚ | P.eval x = (Polynomial.C (1 : ℚ)).eval x} := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨b, hb⟩
    have hu : IsUnit (3 : ZMod 4) := IsUnit.of_mul_eq_one (3 : ZMod 4) (by decide)
    obtain ⟨p, hpgt, hp, hp4⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu ⌈b⌉₊
    have h4 : p % 4 = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by simp [hp4])
      simpa using this
    have hmem : (p : ℚ) ∈ {x : ℚ | P.eval x = (Polynomial.C (1 : ℚ)).eval x} := by
      simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
      rw [hcon p hp, hone p hp h4, Nat.cast_one]
    have hle := hb hmem
    have hlt : (⌈b⌉₊ : ℚ) < p := by exact_mod_cast hpgt
    linarith [Nat.le_ceil b]
  have hP := Polynomial.eq_of_infinite_eval_eq P _ hinf
  have h2 := hcon 2 Nat.prime_two
  have hc2 : @OMA.S_mo_470969.count 2 ⟨Nat.prime_two⟩ = 2 := by decide +kernel
  rw [hc2, hP, Polynomial.eval_C] at h2
  norm_num at h2
