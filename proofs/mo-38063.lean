import OMAStatements.S_mo_38063
import Mathlib

private theorem unpack (n : ℕ) (r : Fin n → ℤ) (c : ℤ)
    (hr : ∀ i, -4 ≤ r i ∧ r i ≤ 4)
    (h : (∑ i, r i * (5 : ℤ)^i.val) + c * 5^n = 0) :
    (∀ i, r i = 0) ∧ c = 0 := by
  induction n with
  | zero =>
    refine ⟨(fun i => Fin.elim0 i), ?_⟩
    simpa using h
  | succ n ih =>
    have hs : (∑ i : Fin (n+1), r i * (5 : ℤ)^i.val) + c * 5^(n+1) =
        r 0 + 5 * ((∑ i : Fin n, r i.succ * (5 : ℤ)^i.val) + c * 5^n) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [mul_add, Finset.mul_sum]
      have he : (∑ i : Fin n, r i.succ * (5^i.val * 5)) =
          ∑ i : Fin n, 5 * (r i.succ * 5^i.val) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [he]
      ring
    rw [hs] at h
    have hz : r 0 = 0 := by have := hr 0; omega
    have ht : (∑ i : Fin n, r i.succ * (5 : ℤ)^i.val) + c * 5^n = 0 := by omega
    obtain ⟨hh, hc⟩ := ih (fun i => r i.succ) (fun i => hr i.succ) ht
    exact ⟨fun i => Fin.cases (motive := fun j => r j = 0) hz hh i, hc⟩

private theorem packed_eq (n : ℕ) (a : Fin n → ℤ) (T t : ℤ) (x y : Fin n → ℤ) :
    t * (-(∑ i : Fin n, (5 : ℤ)^i.val) - T * 5^n) +
      (∑ i, x i * (5 : ℤ)^i.val) +
      (∑ i, y i * (2 * (5 : ℤ)^i.val + a i * 5^n)) =
    (∑ i, (x i + 2 * y i - t) * (5 : ℤ)^i.val) +
      ((∑ i, a i * y i) - T * t) * 5^n := by
  simp only [mul_sub, mul_neg, mul_add, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have h₁ : (∑ i, y i * (2 * (5 : ℤ)^i.val)) = ∑ i, 2 * y i * (5 : ℤ)^i.val := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have h₂ : (∑ i, y i * (a i * (5 : ℤ)^n)) = ∑ i, a i * y i * (5 : ℤ)^n := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h₁, h₂]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_38063.main := by
  intro n a T
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1, (fun i => if b i then -1 else 1), (fun i => if b i then 1 else 0), by omega, ?_, Or.inl (by omega), ?_⟩
    · intro i
      by_cases h : b i = true <;> norm_num [h]
    · rw [packed_eq]
      have hzero : (∑ i, ((if b i then (-1 : ℤ) else 1) + 2 * (if b i then 1 else 0) - 1) * 5^i.val) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases h : b i = true <;> norm_num [h]
      have he : (∑ i, a i * (if b i then (1 : ℤ) else 0)) = T := by
        rw [← hb]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : b i = true <;> simp [h]
      rw [hzero, he]
      ring
  · rintro ⟨t,x,y,ht,hbounds,hn,hrel⟩
    rw [packed_eq] at hrel
    obtain ⟨hr, hc⟩ := unpack n (fun i => x i + 2 * y i - t) ((∑ i, a i * y i) - T * t)
      (by intro i; have := hbounds i; omega) hrel
    have htn : t ≠ 0 := by
      intro h
      rcases hn with hn | ⟨i, hi⟩
      · exact hn h
      · have := hr i; have := hbounds i
        rcases hi with hi | hi <;> omega
    have htpm : t = 1 ∨ t = -1 := by omega
    let b : Fin n → Bool := fun i => decide (y i = t)
    have hy : ∀ i, y i = if b i then t else 0 := by
      intro i
      have := hr i
      have := hbounds i
      simp only [b, decide_eq_true_eq]
      split_ifs <;> omega
    refine ⟨b, ?_⟩
    have he : (∑ i, a i * y i) = (∑ i, if b i then a i else 0) * t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hy i]
      by_cases h : b i = true <;> simp [h]
    rw [he, ← sub_mul] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right htn)
