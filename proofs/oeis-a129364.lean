import OMAStatements.S_oeis_a129364
import Mathlib

open OMA.S_oeis_a129364 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129364.main := by
  intro n hn
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hcnt : ∀ q : ℕ, (∑ j ∈ Finset.Icc 1 n, if q ∣ j then 1 else 0) = n / q := by
    intro q
    rw [Finset.sum_boole, Nat.cast_id, hIcc, Nat.Ioc_filter_dvd_card_eq_div]
  have core : ∀ q : ℕ, 1 ≤ q →
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, (k / d) * (if q ∣ d then 1 else 0) ≤
        (n / q) * (n / q) := by
    intro q hq
    have hA : ∀ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, (k / d) * (if q ∣ d then 1 else 0) =
        ∑ x ∈ ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
          (fun x : ℕ × ℕ => x.1 * x.2 ≤ n)).filter (fun x => x.1 * x.2 = k),
          x.2 * (if q ∣ x.1 then 1 else 0) := by
      intro k hk
      rw [← Nat.sum_divisorsAntidiagonal (fun d m => m * (if q ∣ d then 1 else 0))]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      obtain ⟨d, m⟩ := x
      have hk' := Finset.mem_Icc.mp hk
      simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc]
      constructor
      · rintro ⟨h1, -⟩
        subst h1
        have hd : d ≠ 0 := by
          rintro rfl
          simp at hk'
        have hm : m ≠ 0 := by
          rintro rfl
          simp at hk'
        have e1 : d ≤ d * m := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hm)
        have e2 : m ≤ d * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hd)
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hk'.2⟩, rfl⟩
      · rintro ⟨-, h⟩
        exact ⟨h, by omega⟩
    have hmaps : ∀ x ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun x : ℕ × ℕ => x.1 * x.2 ≤ n), x.1 * x.2 ∈ Finset.Icc 1 n := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
      exact ⟨Nat.mul_pos hx.1.1.1 hx.1.2.1, hx.2⟩
    rw [Finset.sum_congr rfl hA, Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter,
      Finset.sum_product_right]
    have hD : ∀ m ∈ Finset.Icc 1 n,
        (∑ d ∈ Finset.Icc 1 n, if d * m ≤ n then m * (if q ∣ d then 1 else 0) else 0) =
          m * (n / q / m) := by
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have h1 : ∀ d ∈ Finset.Icc 1 n,
          (if d * m ≤ n then m * (if q ∣ d then 1 else 0) else 0) =
            m * (if (d * m ≤ n ∧ q ∣ d) then 1 else 0) := by
        intro d _
        split_ifs <;> simp_all
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
      congr 1
      have h2 : (Finset.Icc 1 n).filter (fun d => d * m ≤ n ∧ q ∣ d) =
          (Finset.Ioc 0 (n / m)).filter (fun d => q ∣ d) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
          Nat.le_div_iff_mul_le (show 0 < m by omega)]
        constructor
        · rintro ⟨⟨h1, -⟩, h2, h3⟩
          exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right d (by omega)) h2⟩, h2, h3⟩
      rw [h2, Nat.Ioc_filter_dvd_card_eq_div, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        mul_comm]
    rw [Finset.sum_congr rfl hD]
    have hsub : Finset.Icc 1 (n / q) ⊆ Finset.Icc 1 n :=
      Finset.Icc_subset_Icc le_rfl (Nat.div_le_self n q)
    have hz : ∀ m ∈ Finset.Icc 1 n, m ∉ Finset.Icc 1 (n / q) → m * (n / q / m) = 0 := by
      intro m hm hm'
      have h3 := Finset.mem_Icc.mp hm
      have h4 : n / q < m := by
        by_contra h
        exact hm' (Finset.mem_Icc.mpr ⟨h3.1, by omega⟩)
      rw [Nat.div_eq_of_lt h4, mul_zero]
    rw [← Finset.sum_subset hsub hz]
    calc ∑ m ∈ Finset.Icc 1 (n / q), m * (n / q / m)
        ≤ ∑ m ∈ Finset.Icc 1 (n / q), n / q :=
          Finset.sum_le_sum (fun m _ => Nat.mul_div_le _ _)
      _ = (n / q) * (n / q) := by simp
  have ha0 : a n ≠ 0 := by
    unfold a A066841
    exact Finset.prod_ne_zero_iff.mpr (fun k _ => Finset.prod_ne_zero_iff.mpr
      (fun d hd => pow_ne_zero _ (Nat.pos_of_mem_divisors hd).ne'))
  have hA0 : A092287 n ≠ 0 := by
    unfold A092287
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => Finset.prod_ne_zero_iff.mpr
      (fun k _ => (Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hj).1).ne'))
  rw [← Nat.factorization_prime_le_iff_dvd ha0 hA0]
  intro p pp
  have hfa : (a n).factorization p =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, (k / d) * d.factorization p := by
    unfold a A066841
    rw [Nat.factorization_prod (fun k _ => Finset.prod_ne_zero_iff.mpr
      (fun d hd => pow_ne_zero _ (Nat.pos_of_mem_divisors hd).ne')), Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.factorization_prod (fun d hd => pow_ne_zero _ (Nat.pos_of_mem_divisors hd).ne'),
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hfA : (A092287 n).factorization p =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, min (j.factorization p) (k.factorization p) := by
    unfold A092287
    rw [Nat.factorization_prod (fun j hj => Finset.prod_ne_zero_iff.mpr
      (fun k _ => (Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hj).1).ne')),
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Nat.factorization_prod (fun k _ => (Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hj).1).ne'),
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Nat.factorization_gcd (by have := Finset.mem_Icc.mp hj; omega)
      (by have := Finset.mem_Icc.mp hk; omega)]
    rfl
  have hv : ∀ d : ℕ, d ∈ Finset.Icc 1 n →
      d.factorization p = ∑ e ∈ Finset.Icc 1 n, if p ^ e ∣ d then 1 else 0 := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hd0 : d ≠ 0 := by omega
    have hlt := Nat.factorization_lt p hd0
    rw [Finset.sum_boole, Nat.cast_id]
    have h1 : (Finset.Icc 1 n).filter (fun e => p ^ e ∣ d) = Finset.Icc 1 (d.factorization p) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc, pp.pow_dvd_iff_le_factorization hd0]
      omega
    rw [h1, Nat.card_Icc, Nat.add_sub_cancel]
  have hmin : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
      min (j.factorization p) (k.factorization p) =
        ∑ e ∈ Finset.Icc 1 n, (if p ^ e ∣ j then 1 else 0) * (if p ^ e ∣ k then 1 else 0) := by
    intro j hj k hk
    have hj' := Finset.mem_Icc.mp hj
    have hk' := Finset.mem_Icc.mp hk
    have hj0 : j ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    have hjl := Nat.factorization_lt p hj0
    have hkl := Nat.factorization_lt p hk0
    have h1 : ∀ e ∈ Finset.Icc 1 n,
        (if p ^ e ∣ j then 1 else 0) * (if p ^ e ∣ k then 1 else 0) =
          if (p ^ e ∣ j ∧ p ^ e ∣ k) then 1 else 0 := by
      intro e _
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_boole, Nat.cast_id]
    have h2 : (Finset.Icc 1 n).filter (fun e => p ^ e ∣ j ∧ p ^ e ∣ k) =
        Finset.Icc 1 (min (j.factorization p) (k.factorization p)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc, pp.pow_dvd_iff_le_factorization hj0,
        pp.pow_dvd_iff_le_factorization hk0, le_min_iff]
      omega
    rw [h2, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hfa, hfA]
  calc ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, (k / d) * d.factorization p
      = ∑ k ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors,
          (k / d) * (if p ^ e ∣ d then 1 else 0) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        rw [hv d (Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          (Nat.divisor_le hd).trans (Finset.mem_Icc.mp hk).2⟩), Finset.mul_sum]
    _ = ∑ e ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors,
          (k / d) * (if p ^ e ∣ d then 1 else 0) := Finset.sum_comm
    _ ≤ ∑ e ∈ Finset.Icc 1 n, (n / p ^ e) * (n / p ^ e) :=
        Finset.sum_le_sum (fun e _ => core (p ^ e) (Nat.one_le_pow _ _ pp.pos))
    _ = ∑ e ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (if p ^ e ∣ j then 1 else 0) * (if p ^ e ∣ k then 1 else 0) := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [← Finset.sum_mul_sum, hcnt]
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (if p ^ e ∣ j then 1 else 0) * (if p ^ e ∣ k then 1 else 0) := Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          min (j.factorization p) (k.factorization p) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [hmin j hj k hk]
