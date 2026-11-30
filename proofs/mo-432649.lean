import OMAStatements.S_mo_432649
import Mathlib

theorem OMA.S432649_inner (n p : ℕ) (hp : p.Prime) :
    ∑ v ∈ (Finset.Icc 1 n).filter (fun v => p ∣ v), (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) =
      - ∑ w ∈ (Finset.Icc 1 n).filter (fun w => w * p ≤ n),
          (-1 : ℤ) ^ (ArithmeticFunction.cardFactors w) := by
  rw [← Finset.sum_neg_distrib]
  symm
  apply Finset.sum_nbij' (fun w => w * p) (fun v => v / p)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_Icc] at hw ⊢
    refine ⟨⟨?_, hw.2⟩, dvd_mul_left p w⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp.ne_zero)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
    obtain ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩ := hv
    rw [Nat.mul_div_cancel_left k hp.pos]
    have hk : k ≠ 0 := by rintro rfl; simp at h1
    have hk2 : k ≤ p * k := Nat.le_mul_of_pos_left k hp.pos
    refine ⟨⟨by omega, by omega⟩, by rw [mul_comm]; exact h2⟩
  · intro w hw
    exact Nat.mul_div_cancel w hp.pos
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    exact Nat.div_mul_cancel hv.2
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_Icc] at hw
    rw [ArithmeticFunction.cardFactors_mul (by omega) hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp, pow_succ]
    ring

theorem OMA.S432649_pi (n v : ℕ) (hv : 1 ≤ v) :
    (Nat.primeCounting (n / v) : ℤ) =
      ∑ p ∈ Finset.Icc 1 n, if p.Prime ∧ v * p ≤ n then (1 : ℤ) else 0 := by
  have hs : (Finset.Icc 1 n).filter (fun p => p.Prime ∧ v * p ≤ n) = Nat.primesBelow (n / v + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hv]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, h3⟩
      exact ⟨by rw [mul_comm]; exact h3, hp⟩
    · rintro ⟨h3, hp⟩
      have h2 := hp.two_le
      refine ⟨⟨by omega, by nlinarith⟩, hp, by rw [mul_comm]; exact h3⟩
  rw [Finset.sum_boole, hs, Nat.primesBelow_card_eq_primeCounting']
  rfl

theorem OMA.S432649_om (n v : ℕ) (hv : v ∈ Finset.Icc 1 n) :
    (v.primeFactors.card : ℤ) = ∑ p ∈ Finset.Icc 1 n, if p.Prime ∧ p ∣ v then (1 : ℤ) else 0 := by
  simp only [Finset.mem_Icc] at hv
  have hs : (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ∣ v) = v.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨_, hp, hd⟩
      exact ⟨hp, hd, by omega⟩
    · rintro ⟨hp, hd, _⟩
      have := Nat.le_of_dvd (by omega) hd
      have := hp.two_le
      exact ⟨⟨by omega, by omega⟩, hp, hd⟩
  rw [Finset.sum_boole, hs]

theorem OMA.S432649_zero (n : ℕ) :
    ∑ v ∈ Finset.Icc 1 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) *
        (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) = 0 := by
  have e : ∀ v ∈ Finset.Icc 1 n, ((Nat.primeCounting (n / v) : ℤ) + (v.primeFactors.card : ℤ)) *
        (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) =
      ∑ p ∈ Finset.Icc 1 n, ((if p.Prime ∧ v * p ≤ n then (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) else 0)
        + (if p.Prime ∧ p ∣ v then (-1 : ℤ) ^ (ArithmeticFunction.cardFactors v) else 0)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    rw [OMA.S432649_pi n v hv1, OMA.S432649_om n v hv, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  rw [Finset.sum_add_distrib]
  by_cases hpr : p.Prime
  · simp only [hpr, true_and]
    rw [← Finset.sum_filter, ← Finset.sum_filter, OMA.S432649_inner n p hpr]
    have : (Finset.Icc 1 n).filter (fun v => v * p ≤ n) = (Finset.Icc 1 n).filter (fun v => v * p ≤ n) := rfl
    ring
  · simp [hpr]

theorem OMA.solution : type_of% @OMA.S_mo_432649.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hZ := OMA.S432649_zero n
  have hI : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.sum_insert (by simp)] at hZ
  simp only [Nat.div_one, Nat.primeFactors_one, Finset.card_empty, ArithmeticFunction.cardFactors_one,
    pow_zero, mul_one, Nat.cast_zero, add_zero] at hZ
  linarith
