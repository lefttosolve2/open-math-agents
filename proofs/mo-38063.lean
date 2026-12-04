import OMAStatements.S_mo_38063
open OMA.S_mo_38063
namespace OMAAux_S_mo_38063
lemma digits : ∀ (n : ℕ) (d : Fin n → ℤ), (∀ i, -4 ≤ d i ∧ d i ≤ 4) →
    (5 : ℤ)^n ∣ ∑ i, d i * 5^i.val → ∀ i, d i = 0 := by
  intro n
  induction n with
  | zero => intro d _ _ i; exact i.elim0
  | succ n ih =>
    intro d hd h
    have e : ∑ i : Fin (n+1), d i * 5^i.val = d 0 + 5 * ∑ i : Fin n, d i.succ * 5^i.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Fin.val_succ, pow_succ]
        ring
    rw [e] at h
    have h5 : (5:ℤ) ∣ d 0 := by
      have h1 : (5:ℤ) ∣ d 0 + 5 * ∑ i : Fin n, d i.succ * 5^i.val :=
        dvd_trans (dvd_pow_self 5 (Nat.succ_ne_zero n)) h
      exact (Int.dvd_add_left (dvd_mul_right _ _)).mp h1
    have h0 : d 0 = 0 := by
      have := hd 0
      omega
    rw [h0, zero_add, pow_succ'] at h
    have h' := (mul_dvd_mul_iff_left (by norm_num : (5:ℤ) ≠ 0)).mp h
    have := ih (fun i => d i.succ) (fun i => hd _) h'
    intro i
    refine Fin.cases h0 this i
theorem main_aux : ∀ (n : ℕ) (a : Fin n → ℤ) (T : ℤ),
    (∃ b : Fin n → Bool, (∑ i, if b i then a i else 0) = T) ↔
    (∃ (t : ℤ) (x y : Fin n → ℤ),
      (-1 ≤ t ∧ t ≤ 1) ∧
      (∀ i, (-1 ≤ x i ∧ x i ≤ 1) ∧ (-1 ≤ y i ∧ y i ≤ 1)) ∧
      (t ≠ 0 ∨ ∃ i, x i ≠ 0 ∨ y i ≠ 0) ∧
      t * (-(∑ i : Fin n, (5 : ℤ)^i.val) - T * 5^n) +
        (∑ i, x i * (5 : ℤ)^i.val) +
        (∑ i, y i * (2 * (5 : ℤ)^i.val + a i * 5^n)) = 0)  := by
  intro n a T
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1, fun i => if b i then -1 else 1, fun i => if b i then 1 else 0,
      by norm_num, fun i => by cases h : b i <;> simp [h], Or.inl one_ne_zero, ?_⟩
    have h1 : ∑ i : Fin n, (if b i then (-1:ℤ) else 1) * 5^i.val
        + ∑ i : Fin n, (if b i then (1:ℤ) else 0) * (2 * 5^i.val + a i * 5^n)
        = ∑ i : Fin n, (5:ℤ)^i.val + (∑ i, if b i then a i else 0) * 5^n := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases b i <;> simp <;> ring
    rw [hb] at h1
    linear_combination h1
  · rintro ⟨t, x, y, ht, hxy, hnz, heq⟩
    have split : ∑ i : Fin n, (x i + 2 * y i - t) * 5^i.val
        = ∑ i, x i * 5^i.val + 2 * ∑ i, y i * 5^i.val - t * ∑ i : Fin n, (5:ℤ)^i.val := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have split2 : ∑ i : Fin n, y i * (2 * (5 : ℤ)^i.val + a i * 5^n)
        = 2 * ∑ i, y i * 5^i.val + (∑ i, y i * a i) * 5^n := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [split2] at heq
    have hsum : ∑ i : Fin n, (x i + 2 * y i - t) * 5^i.val = 5^n * (t * T - ∑ i, y i * a i) := by
      rw [split]
      linear_combination heq
    have hd : ∀ i, x i + 2 * y i - t = 0 := by
      refine digits n (fun i => x i + 2 * y i - t) (fun i => ?_) ⟨_, hsum⟩
      have := hxy i
      omega
    have hA : t * T = ∑ i, y i * a i := by
      have h0 : ∑ i : Fin n, (x i + 2 * y i - t) * 5^i.val = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hd i, zero_mul])
      rw [h0] at hsum
      have := (mul_eq_zero.mp hsum.symm).resolve_left (pow_ne_zero n (by norm_num))
      linarith
    have ht1 : t = 1 ∨ t = -1 := by
      by_contra hc
      have t0 : t = 0 := by omega
      rcases hnz with h | ⟨i, h⟩
      · exact h t0
      · have := hd i
        have := hxy i
        omega
    rcases ht1 with rfl | rfl
    · refine ⟨fun i => decide (y i = 1), ?_⟩
      rw [one_mul] at hA
      rw [hA]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := hd i
      have := hxy i
      have : y i = 1 ∨ y i = 0 := by omega
      rcases this with h | h <;> simp [h]
    · refine ⟨fun i => decide (y i = -1), ?_⟩
      have hT : T = ∑ i, -(y i * a i) := by
        rw [Finset.sum_neg_distrib]
        linarith
      rw [hT]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := hd i
      have := hxy i
      have : y i = -1 ∨ y i = 0 := by omega
      rcases this with h | h <;> simp [h]
end OMAAux_S_mo_38063

theorem OMA.solution : type_of% @OMA.S_mo_38063.main := by exact @OMAAux_S_mo_38063.main_aux
