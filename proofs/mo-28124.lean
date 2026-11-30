import OMAStatements.S_mo_28124
import Mathlib

open Finset

theorem OMA.P28124.GH {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) (s : Finset ι) :
    (∑ A ∈ s.powerset, Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i) : ℝ) : ℂ))
      = ∏ i ∈ s, ((Real.cos (θ i) : ℂ) + Complex.I * Real.sin (θ i)) ∧
    (∑ A ∈ s.powerset, (A.card : ℂ) * Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i) : ℝ) : ℂ))
      = (∏ i ∈ s, ((Real.cos (θ i) : ℂ) + Complex.I * Real.sin (θ i))) *
        ∑ i ∈ s, ((((Real.sin (θ i)) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((Real.sin (θ i) * Real.cos (θ i) : ℝ) : ℂ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e1 : ∀ A ∈ s.powerset, (∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ insert a s \ A, Real.cos (θ i)
        = Real.cos (θ a) * ((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i)) := by
      intro A hA
      rw [Finset.mem_powerset] at hA
      have haA : a ∉ A := fun h => ha (hA h)
      rw [Finset.insert_sdiff_of_notMem s haA,
        Finset.prod_insert (fun h => ha (Finset.mem_sdiff.1 h).1)]
      ring
    have e2 : ∀ A ∈ s.powerset,
        (∏ i ∈ insert a A, Real.sin (θ i)) * ∏ i ∈ insert a s \ insert a A, Real.cos (θ i)
        = Real.sin (θ a) * ((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i)) := by
      intro A hA
      rw [Finset.mem_powerset] at hA
      have haA : a ∉ A := fun h => ha (hA h)
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha, Finset.prod_insert haA]
      ring
    have c2 : ∀ A ∈ s.powerset, (insert a A).card = A.card + 1 := by
      intro A hA
      rw [Finset.mem_powerset] at hA
      exact Finset.card_insert_of_notMem (fun h => ha (hA h))
    have s1 : ∑ A ∈ s.powerset, Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ insert a s \ A, Real.cos (θ i) : ℝ) : ℂ) =
        (Real.cos (θ a) : ℂ) * ∑ A ∈ s.powerset, Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      rw [e1 A hA]
      push_cast
      ring
    have s2 : ∑ A ∈ s.powerset, Complex.I ^ (insert a A).card *
        (((∏ i ∈ insert a A, Real.sin (θ i)) * ∏ i ∈ insert a s \ insert a A, Real.cos (θ i) : ℝ) : ℂ) =
        Complex.I * (Real.sin (θ a) : ℂ) * ∑ A ∈ s.powerset, Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      rw [e2 A hA, c2 A hA]
      push_cast
      ring
    have s3 : ∑ A ∈ s.powerset, (A.card : ℂ) * Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ insert a s \ A, Real.cos (θ i) : ℝ) : ℂ) =
        (Real.cos (θ a) : ℂ) * ∑ A ∈ s.powerset, (A.card : ℂ) * Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      rw [e1 A hA]
      push_cast
      ring
    have s4 : ∑ A ∈ s.powerset, ((insert a A).card : ℂ) * Complex.I ^ (insert a A).card *
        (((∏ i ∈ insert a A, Real.sin (θ i)) * ∏ i ∈ insert a s \ insert a A, Real.cos (θ i) : ℝ) : ℂ) =
        Complex.I * (Real.sin (θ a) : ℂ) * ((∑ A ∈ s.powerset, (A.card : ℂ) * Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i) : ℝ) : ℂ)) +
        ∑ A ∈ s.powerset, Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ s \ A, Real.cos (θ i) : ℝ) : ℂ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      rw [e2 A hA, c2 A hA]
      push_cast
      ring
    have hcs : (Real.cos (θ a) : ℂ) ^ 2 + (Real.sin (θ a) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ a)
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert ha, Finset.prod_insert ha,
      Finset.sum_insert ha, s1, s2, s3, s4, ih1, ih2]
    generalize (∏ i ∈ s, ((Real.cos (θ i) : ℂ) + Complex.I * Real.sin (θ i))) = P
    generalize (∑ i ∈ s, ((((Real.sin (θ i)) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((Real.sin (θ i) * Real.cos (θ i) : ℝ) : ℂ))) = K
    constructor
    · ring
    · simp only [Complex.ofReal_pow, Complex.ofReal_mul]
      linear_combination (-(Complex.I * (Real.sin (θ a) : ℂ) * P)) * hcs +
        (-(P * (Real.sin (θ a) : ℂ) ^ 2 * (Real.cos (θ a) : ℂ))) * hI

theorem OMA.P28124.L1 (n : ℕ) : Complex.I ^ n =
    (((if Even n then (-1 : ℝ) ^ (n / 2) else 0 : ℝ)) : ℂ) +
      Complex.I * (((if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) else 0 : ℝ)) : ℂ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have he : Even (2 * k) := even_two_mul k
    have ho : ¬ Odd (2 * k) := Nat.not_odd_iff_even.2 he
    rw [if_pos he, if_neg ho, show 2 * k / 2 = k by omega,
      show Complex.I ^ (2 * k) = (Complex.I ^ 2) ^ k by ring, Complex.I_sq]
    push_cast
    ring
  · have ho : Odd (2 * k + 1) := odd_two_mul_add_one k
    have he : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 ho
    rw [if_neg he, if_pos ho, show (2 * k + 1 - 1) / 2 = k by omega,
      show Complex.I ^ (2 * k + 1) = (Complex.I ^ 2) ^ k * Complex.I by ring, Complex.I_sq]
    push_cast
    ring

theorem OMA.P28124.L2 (n : ℕ) : (n : ℂ) * Complex.I ^ n =
    -(((if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) else 0 : ℝ)) : ℂ) +
      Complex.I * ((((if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) else 0 : ℝ)) : ℂ) -
        (((if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) else 0 : ℝ)) : ℂ)) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have he : Even (2 * k) := even_two_mul k
    have ho : ¬ Odd (2 * k) := Nat.not_odd_iff_even.2 he
    rcases k with _ | j
    · simp
    · rw [if_pos ⟨he, by omega⟩, if_neg ho, if_neg (fun h => ho h.1),
        show (2 * (j + 1) - 2) / 2 = j by omega,
        show Complex.I ^ (2 * (j + 1)) = (Complex.I ^ 2) ^ (j + 1) by ring, Complex.I_sq]
      push_cast
      ring
  · have ho : Odd (2 * k + 1) := odd_two_mul_add_one k
    have he : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 ho
    rcases k with _ | j
    · simp
    · rw [if_neg (fun h => he h.1), if_pos ho, if_pos ⟨ho, by omega⟩,
        show (2 * (j + 1) + 1 - 1) / 2 = j + 1 by omega,
        show (2 * (j + 1) + 1 - 3) / 2 = j by omega,
        show Complex.I ^ (2 * (j + 1) + 1) = (Complex.I ^ 2) ^ (j + 1) * Complex.I by ring,
        Complex.I_sq]
      push_cast
      ring

theorem OMA.P28124.regroup (m : ℕ) (θ : Fin m → ℝ) (c : ℕ → ℝ) :
    ∑ n ∈ range (m + 1), c n * OMA.S_mo_28124.e θ n =
      ∑ A ∈ (univ : Finset (Fin m)).powerset,
        c A.card * ((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ univ \ A, Real.cos (θ i)) := by
  have h : ∀ A ∈ (univ : Finset (Fin m)).powerset, A.card ∈ range (m + 1) := by
    intro A _
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    exact Finset.mem_range.2 (Nat.lt_succ_of_le this)
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro n _
  rw [OMA.S_mo_28124.e, Finset.mul_sum, Finset.powersetCard_eq_filter]
  apply Finset.sum_congr rfl
  intro A hA
  rw [(Finset.mem_filter.1 hA).2]

theorem OMA.P28124.reim {a b c d : ℝ}
    (h : (a : ℂ) + Complex.I * (b : ℂ) = (c : ℂ) + Complex.I * (d : ℂ)) : a = c ∧ b = d := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im] at h1 h2
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_28124.main := by
  intro m θ
  obtain ⟨hG, hH⟩ := OMA.P28124.GH θ (univ : Finset (Fin m))
  have hprod : ∏ i ∈ (univ : Finset (Fin m)), ((Real.cos (θ i) : ℂ) + Complex.I * Real.sin (θ i)) =
      (Real.cos (∑ i, θ i) : ℂ) + Complex.I * Real.sin (∑ i, θ i) := by
    have hx : ∀ x : ℝ, (Real.cos x : ℂ) + Complex.I * Real.sin x = Complex.exp (x * Complex.I) := by
      intro x
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    simp only [hx]
    rw [← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
  have r0 := OMA.P28124.regroup m θ (fun n => if Even n then (-1 : ℝ) ^ (n / 2) else 0)
  have r1 := OMA.P28124.regroup m θ (fun n => if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) else 0)
  have r2 := OMA.P28124.regroup m θ
    (fun n => if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) else 0)
  have r3 := OMA.P28124.regroup m θ
    (fun n => if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) else 0)
  beta_reduce at r0 r1 r2 r3
  have hf0 : OMA.S_mo_28124.f0 θ = ∑ n ∈ range (m + 1), (if Even n then (-1 : ℝ) ^ (n / 2) else 0) * OMA.S_mo_28124.e θ n := by
    rw [OMA.S_mo_28124.f0]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [r0] at hf0
  have hf1 : OMA.S_mo_28124.f1 θ = ∑ n ∈ range (m + 1), (if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) else 0) * OMA.S_mo_28124.e θ n := by
    rw [OMA.S_mo_28124.f1]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [r1] at hf1
  have hf2 : OMA.S_mo_28124.f2 θ = ∑ n ∈ range (m + 1), (if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) else 0) * OMA.S_mo_28124.e θ n := by
    rw [OMA.S_mo_28124.f2]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [r2] at hf2
  have hf3 : OMA.S_mo_28124.f3 θ = ∑ n ∈ range (m + 1), (if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) else 0) * OMA.S_mo_28124.e θ n := by
    rw [OMA.S_mo_28124.f3]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp
  rw [r3] at hf3
  have hGf : ((OMA.S_mo_28124.f0 θ : ℝ) : ℂ) + Complex.I * ((OMA.S_mo_28124.f1 θ : ℝ) : ℂ) =
      ∑ A ∈ (univ : Finset (Fin m)).powerset, Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ univ \ A, Real.cos (θ i) : ℝ) : ℂ) := by
    rw [hf0, hf1, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    rw [OMA.P28124.L1 A.card]
    push_cast
    ring
  have hHf : -((OMA.S_mo_28124.f2 θ : ℝ) : ℂ) +
      Complex.I * (((OMA.S_mo_28124.f1 θ : ℝ) : ℂ) - ((OMA.S_mo_28124.f3 θ : ℝ) : ℂ)) =
      ∑ A ∈ (univ : Finset (Fin m)).powerset, (A.card : ℂ) * Complex.I ^ A.card *
        (((∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ univ \ A, Real.cos (θ i) : ℝ) : ℂ) := by
    rw [hf1, hf2, hf3, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    rw [OMA.P28124.L2 A.card]
    push_cast
    ring
  have h01 := hGf.trans (hG.trans hprod)
  obtain ⟨hre, him⟩ := OMA.P28124.reim h01
  refine ⟨hre, him, fun hS => ?_⟩
  have h2 := hHf.trans hH
  rw [hprod, hS, Real.cos_pi, Real.sin_pi, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum] at h2
  have h3 : ((-(OMA.S_mo_28124.f2 θ) : ℝ) : ℂ) +
      Complex.I * ((OMA.S_mo_28124.f1 θ - OMA.S_mo_28124.f3 θ : ℝ) : ℂ) =
      ((-(∑ i, Real.sin (θ i) ^ 2) : ℝ) : ℂ) +
      Complex.I * ((-(∑ i, Real.sin (θ i) * Real.cos (θ i)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_sub, h2]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
    ring
  obtain ⟨h4, h5⟩ := OMA.P28124.reim h3
  rw [hS, Real.sin_pi] at him
  have hs2 : ∀ i, Real.sin (2 * θ i) = 2 * (Real.sin (θ i) * Real.cos (θ i)) := fun i => by
    rw [Real.sin_two_mul]; ring
  simp only [hs2, ← Finset.mul_sum]
  constructor
  · linarith
  · linarith
