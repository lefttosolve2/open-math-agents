import OMAStatements.S_mo_480288
import Mathlib

namespace OMA.X_mo_480288

open Finset OMA.S_mo_480288 Filter

open scoped Classical in
noncomputable def T (s : Finset ℕ) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter (fun m => ∀ q, q.Prime → q ∣ m → q ∈ s)

noncomputable def C (σ : ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (p : ℝ) ^ (-σ))⁻¹

lemma T_empty_card (X : ℝ) (hX : 0 ≤ X) (σ : ℝ) (hσ : 0 < σ) :
    ((T ∅ X).card : ℝ) ≤ X ^ σ := by
  have hsub : T ∅ X ⊆ (Icc 1 ⌊X⌋₊).filter (fun m => m = 1) := by
    intro m hm
    simp only [T, mem_filter, Finset.notMem_empty] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hd
    exact hm.2 p hp hd
  by_cases h1 : 1 ≤ X
  · have : ((Icc 1 ⌊X⌋₊).filter (fun m => m = 1)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      simp only [mem_filter] at ha hb
      rw [ha.2, hb.2]
    calc ((T ∅ X).card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card hsub).trans this
      _ ≤ X ^ σ := Real.one_le_rpow h1 hσ.le
  · have : T ∅ X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro m hm
      simp only [T, mem_filter, mem_Icc] at hm
      have h2 : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (hm.1.1.trans hm.1.2)
      have := Nat.floor_le hX
      exact h1 (by linarith)
    rw [this]
    simp only [card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg hX σ

lemma T_insert_sub (s : Finset ℕ) (p : ℕ) (hp : p.Prime) (X : ℝ) (hX : 0 ≤ X) :
    T (insert p s) X ⊆ (range (⌊X⌋₊ + 1)).biUnion
      (fun e => (T s (X / (p : ℝ) ^ e)).image (fun m => p ^ e * m)) := by
  intro m hm
  simp only [T, mem_filter, mem_Icc, mem_insert] at hm
  obtain ⟨⟨hm1, hmX⟩, hall⟩ := hm
  have hm0 : m ≠ 0 := by omega
  set e := m.factorization p with he
  set m' := m / p ^ e with hm'
  have hdec : p ^ e * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hm'pos : 1 ≤ m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, mul_zero] at hdec; omega
    · exact h
  have hmXr : (m : ℝ) ≤ X := by
    have := Nat.floor_le hX
    have : (m : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hmX
    linarith
  rw [mem_biUnion]
  refine ⟨e, ?_, ?_⟩
  · rw [mem_range]
    have h1 : e < p ^ e := Nat.lt_pow_self hp.one_lt
    have h2 : p ^ e ≤ m := by rw [← hdec]; exact Nat.le_mul_of_pos_right _ hm'pos
    have h3 : m ≤ ⌊X⌋₊ := hmX
    omega
  · rw [mem_image]
    refine ⟨m', ?_, hdec⟩
    simp only [T, mem_filter, mem_Icc]
    refine ⟨⟨hm'pos, ?_⟩, ?_⟩
    · apply Nat.le_floor
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
      rw [le_div_iff₀ hpe]
      have : ((p ^ e * m' : ℕ) : ℝ) = (m : ℝ) := by rw [hdec]
      push_cast at this
      linarith
    · intro q hq hqd
      have hqm : q ∣ m := by rw [← hdec]; exact Dvd.dvd.mul_left hqd _
      rcases hall q hq hqm with h | h
      · exfalso
        rw [h] at hqd
        exact Nat.not_dvd_ordCompl hp hm0 hqd
      · exact h

lemma T_card_le (σ : ℝ) (hσ0 : 0 < σ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ X : ℝ, 0 ≤ X → ((T s X).card : ℝ) ≤ X ^ σ * C σ s := by
  induction s using Finset.induction_on with
  | empty =>
    intro X hX
    simp only [C, prod_empty, mul_one]
    exact T_empty_card X hX σ hσ0
  | insert p s hps ih =>
    intro X hX
    have hp : p.Prime := hs p (mem_insert_self p s)
    have ih' := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    set r : ℝ := (p : ℝ) ^ (-σ) with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by positivity) _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hCs : 0 ≤ C σ s := by
      apply prod_nonneg
      intro q hq
      have hq1 : (1 : ℝ) < q := by exact_mod_cast (hs q (mem_insert_of_mem hq)).one_lt
      have : (q : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
      exact inv_nonneg.mpr (by linarith)
    have key : ∀ e : ℕ, (X / (p : ℝ) ^ e) ^ σ = X ^ σ * r ^ e := by
      intro e
      rw [Real.div_rpow hX (by positivity), hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      ring_nf
    calc ((T (insert p s) X).card : ℝ)
        ≤ ∑ e ∈ range (⌊X⌋₊ + 1), ((T s (X / (p : ℝ) ^ e)).card : ℝ) := by
          have h1 := card_le_card (T_insert_sub s p hp X hX)
          have h2 := card_biUnion_le (s := range (⌊X⌋₊ + 1))
            (t := fun e => (T s (X / (p : ℝ) ^ e)).image (fun m => p ^ e * m))
          have h3 : ∑ e ∈ range (⌊X⌋₊ + 1), ((T s (X / (p : ℝ) ^ e)).image (fun m => p ^ e * m)).card
              ≤ ∑ e ∈ range (⌊X⌋₊ + 1), (T s (X / (p : ℝ) ^ e)).card :=
            sum_le_sum (fun e _ => card_image_le)
          exact_mod_cast h1.trans (h2.trans h3)
      _ ≤ ∑ e ∈ range (⌊X⌋₊ + 1), X ^ σ * r ^ e * C σ s := by
          apply sum_le_sum
          intro e _
          rw [← key]
          exact ih' _ (div_nonneg hX (by positivity))
      _ = X ^ σ * C σ s * ∑ e ∈ range (⌊X⌋₊ + 1), r ^ e := by
          rw [mul_sum]; apply sum_congr rfl; intro e _; ring
      _ ≤ X ^ σ * C σ s * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.rpow_nonneg hX σ) hCs)
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := ⌊X⌋₊ + 1) hr0 hr1
          rw [← Finset.range_eq_Ico] at this
          simpa [div_eq_mul_inv] using this
      _ = X ^ σ * C σ (insert p s) := by
          simp only [C]; rw [prod_insert hps]; ring

lemma inv_le_exp (t : ℝ) (ht1 : t < 1) : (1 - t)⁻¹ ≤ Real.exp (t / (1 - t)) := by
  have hne : 1 - t ≠ 0 := (by linarith : 0 < 1 - t).ne'
  have h : (1 - t)⁻¹ = t / (1 - t) + 1 := by field_simp; ring
  rw [h]; exact Real.add_one_le_exp _

lemma C_le_exp (σ : ℝ) (hσ : 0 < σ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    C σ s ≤ Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ s, (p : ℝ) ^ (-σ)) := by
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
  rw [mul_sum, Real.exp_sum, C]
  apply Finset.prod_le_prod
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    have : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
    have ht0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
    have ht2 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have ht1 : (p : ℝ) ^ (-σ) < 1 := by linarith
    refine (inv_le_exp _ ht1).trans (Real.exp_le_exp.mpr ?_)
    rw [div_eq_mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_right _ ht0
    apply inv_anti₀ hK
    linarith

lemma term_le (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (n : ℝ) (hn : 1 ≤ n) :
    n ^ (-σ) * (1 - σ) ≤ n ^ (1 - σ) - (n - 1) ^ (1 - σ) := by
  have hn0 : 0 < n := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -1 / n) (by
    rw [neg_div, neg_le_neg_iff, div_le_one hn0]; exact hn) (p := 1 - σ) (by linarith) (by linarith)
  have h1 : n - 1 = n * (1 + -1 / n) := by field_simp; ring
  have h2 : (n - 1) ^ (1 - σ) = n ^ (1 - σ) * (1 + -1 / n) ^ (1 - σ) := by
    rw [h1, Real.mul_rpow hn0.le]
    have : 0 ≤ 1 + -1 / n := by
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hn0]; exact hn
    exact this
  have h3 : n ^ (-σ) = n ^ (1 - σ) / n := by
    rw [← Real.rpow_sub_one hn0.ne']; ring_nf
  have hpos : 0 ≤ n ^ (1 - σ) := Real.rpow_nonneg hn0.le _
  rw [h2, h3]
  have := mul_le_mul_of_nonneg_left hb hpos
  have e : n ^ (1 - σ) * (1 + (1 - σ) * (-1 / n)) = n ^ (1 - σ) - n ^ (1 - σ) / n * (1 - σ) := by
    field_simp
    ring
  linarith

lemma sum_le (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (N : ℕ) :
    (∑ i ∈ range N, ((i : ℝ) + 1) ^ (-σ)) * (1 - σ) ≤ (N : ℝ) ^ (1 - σ) := by
  induction N with
  | zero => simp [Real.zero_rpow (by linarith : (1 - σ) ≠ 0)]
  | succ N ih =>
    rw [sum_range_succ, add_mul]
    have := term_le σ hσ0 hσ1 ((N : ℝ) + 1) (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)])
    push_cast
    have e : (N : ℝ) + 1 - 1 = N := by ring
    rw [e] at this
    linarith

lemma Icc_sum_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Icc 1 N, f p = ∑ i ∈ Finset.range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

lemma primes_sum_le (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (y : ℝ) (hy : 0 ≤ y) :
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (p : ℝ) ^ (-σ) ≤ y ^ (1 - σ) / (1 - σ) := by
  have h1 : ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (p : ℝ) ^ (-σ) ≤
      ∑ p ∈ Icc 1 ⌊y⌋₊, (p : ℝ) ^ (-σ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
  have h2 : ∑ p ∈ Icc 1 ⌊y⌋₊, (p : ℝ) ^ (-σ) = ∑ i ∈ range ⌊y⌋₊, ((i : ℝ) + 1) ^ (-σ) := by
    rw [Icc_sum_eq]
    apply sum_congr rfl
    intro i _
    push_cast
    ring_nf
  have h3 := sum_le σ hσ0 hσ1 ⌊y⌋₊
  have h4 : (⌊y⌋₊ : ℝ) ^ (1 - σ) ≤ y ^ (1 - σ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hy) (by linarith)
  rw [le_div_iff₀ (by linarith)]
  rw [h2] at h1
  nlinarith

noncomputable def P (y : ℝ) : Finset ℕ := (Icc 1 ⌊y⌋₊).filter Nat.Prime

lemma covered_le (x : ℕ) (hx : 1 ≤ x) (y : ℝ) :
    coveredProportion x y ≤
      ((T (P y) (3 * x)).card : ℝ) * (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := by
  classical
  unfold coveredProportion
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  apply div_le_div_of_nonneg_right _ hx0.le
  set h : ℝ := (x : ℝ) ^ (99 / 100 : ℝ) with hh
  set k := ⌊h⌋₊ with hk
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hh1 : 1 ≤ h := Real.one_le_rpow hx1 (by norm_num)
  have hhx : h ≤ x := by
    calc h ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one _
  have hsub : ((Finset.Ioc x (2 * x)).filter fun n : ℕ =>
      ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ h) ⊆
      (T (P y) (3 * x)).biUnion (fun m => Icc (m - k) (m + k)) := by
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hn1, hn2⟩, m, ⟨hm0, hmp⟩, hmn⟩ := hn
    rw [abs_le] at hmn
    have hn2r : (n : ℝ) ≤ 2 * x := by exact_mod_cast hn2
    rw [mem_biUnion]
    refine ⟨m, ?_, ?_⟩
    · simp only [T, mem_filter, mem_Icc]
      refine ⟨⟨hm0, ?_⟩, ?_⟩
      · apply Nat.le_floor
        push_cast
        linarith
      · intro q hq hqd
        simp only [P, mem_filter, mem_Icc]
        refine ⟨⟨hq.one_lt.le, ?_⟩, hq⟩
        exact Nat.le_floor (hmp q hq hqd)
    · rw [mem_Icc]
      constructor
      · have : m ≤ n + k := by
          by_contra hc
          push Not at hc
          have h1 : ((m - n : ℕ) : ℝ) ≤ h := by
            rw [Nat.cast_sub (by omega)]; linarith
          have h2 : m - n ≤ k := Nat.le_floor h1
          omega
        omega
      · have : n ≤ m + k := by
          by_contra hc
          push Not at hc
          have h1 : ((n - m : ℕ) : ℝ) ≤ h := by
            rw [Nat.cast_sub (by omega)]; linarith
          have h2 : n - m ≤ k := Nat.le_floor h1
          omega
        exact this
  have hcard := card_le_card hsub
  have hb := card_biUnion_le (s := T (P y) (3 * x)) (t := fun m => Icc (m - k) (m + k))
  have hI : ∀ m ∈ T (P y) (3 * x), (Icc (m - k) (m + k)).card ≤ 2 * k + 1 := by
    intro m _
    rw [Nat.card_Icc]
    omega
  have hs := sum_le_sum hI
  rw [sum_const, smul_eq_mul] at hs
  have htot : (((Finset.Ioc x (2 * x)).filter fun n : ℕ =>
      ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ h).card : ℝ) ≤
      ((T (P y) (3 * x)).card : ℝ) * (2 * k + 1) := by
    exact_mod_cast hcard.trans (hb.trans hs)
  have hk : (k : ℝ) ≤ h := Nat.floor_le (by linarith)
  refine le_trans ?_ (htot.trans ?_)
  · have hsub2 : ((do let a ← Finset.Ioc x (2 * x); pure (a : ℝ) : Finset ℝ).filter fun n : ℝ =>
        ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ h) ⊆ ((Finset.Ioc x (2 * x)).filter fun n : ℕ =>
        ∃ m : ℕ, IsSmooth y m ∧ |(m : ℝ) - n| ≤ h).image (fun n : ℕ => (n : ℝ)) := by
      intro r hr
      simp at hr
      obtain ⟨⟨a, ha, rfl⟩, hm⟩ := hr
      rw [mem_image]
      exact ⟨a, by simp only [mem_filter, mem_Ioc]; exact ⟨ha, hm⟩, rfl⟩
    exact_mod_cast (card_le_card hsub2).trans card_image_le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith

lemma covered_nonneg (x : ℕ) (y : ℝ) : 0 ≤ coveredProportion x y := by
  unfold coveredProportion
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma bound (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (x : ℕ) (hx : 1 ≤ x) (y : ℝ) (hy : 0 ≤ y) :
    coveredProportion x y ≤ 3 * (3 : ℝ) ^ σ * Real.exp (Real.log x * (σ - 1 / 100) +
      (1 - (2 : ℝ) ^ (-σ))⁻¹ * (y ^ (1 - σ) / (1 - σ))) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hPs : ∀ p ∈ P y, p.Prime := fun p hp => (mem_filter.mp hp).2
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := inv_nonneg.mpr (by linarith)
  have hT := T_card_le σ hσ0 (P y) hPs (3 * x) (by positivity)
  have hC := C_le_exp σ hσ0 (P y) hPs
  have hS := primes_sum_le σ hσ0 hσ1 y hy
  have hC' : C σ (P y) ≤ Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * (y ^ (1 - σ) / (1 - σ))) :=
    hC.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hK))
  have hT' : ((T (P y) (3 * x)).card : ℝ) ≤
      (3 * (x : ℝ)) ^ σ * Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * (y ^ (1 - σ) / (1 - σ))) :=
    hT.trans (mul_le_mul_of_nonneg_left hC' (Real.rpow_nonneg (by positivity) _))
  refine (covered_le x hx y).trans ?_
  have hxpos : (0 : ℝ) ≤ 3 * (x : ℝ) ^ (99 / 100 : ℝ) := by positivity
  calc ((T (P y) (3 * x)).card : ℝ) * (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x
      ≤ (3 * (x : ℝ)) ^ σ * Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * (y ^ (1 - σ) / (1 - σ))) *
          (3 * (x : ℝ) ^ (99 / 100 : ℝ)) / x := by
        apply div_le_div_of_nonneg_right _ hx0.le
        exact mul_le_mul_of_nonneg_right hT' hxpos
    _ = 3 * (3 : ℝ) ^ σ * Real.exp (Real.log x * (σ - 1 / 100) +
      (1 - (2 : ℝ) ^ (-σ))⁻¹ * (y ^ (1 - σ) / (1 - σ))) := by
        rw [Real.mul_rpow (by norm_num) hx0.le, Real.rpow_def_of_pos hx0,
          Real.rpow_def_of_pos hx0, Real.exp_add]
        have hxe : (x : ℝ) = Real.exp (Real.log x) := (Real.exp_log hx0).symm
        have e1 : Real.exp (Real.log x * (σ - 1 / 100)) * Real.exp (Real.log x) =
            Real.exp (Real.log x * σ) * Real.exp (Real.log x * (99 / 100)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [Real.exp_log hx0] at e1
        rw [div_eq_iff hx0.ne']
        linear_combination (-(3 * 3 ^ σ * Real.exp ((1 - 2 ^ (-σ))⁻¹ * (y ^ (1 - σ) / (1 - σ))))) * e1

lemma tendsto_aux (ε K β : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (hβ : β < 1) :
    Tendsto (fun L : ℝ => -ε * L + K * L ^ β) atTop atBot := by
  have h1 : Tendsto (fun L : ℝ => L ^ (1 - β)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have hev : ∀ᶠ L : ℝ in atTop, -ε * L + K * L ^ β ≤ -(ε / 2) * L := by
    filter_upwards [h1.eventually_ge_atTop (2 * K / ε + 1), eventually_gt_atTop 0] with L hL hL0
    have hpos : 0 < L ^ (1 - β) := Real.rpow_pos_of_pos hL0 _
    have e : L ^ β = L / L ^ (1 - β) := by
      rw [Real.rpow_sub hL0, Real.rpow_one]; field_simp
    rw [e]
    have : K * (L / L ^ (1 - β)) ≤ ε / 2 * L := by
      rw [mul_div_assoc', div_le_iff₀ hpos]
      have h3 : K ≤ ε / 2 * L ^ (1 - β) := by
        have h4 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ ε / 2)
        have : ε / 2 * (2 * K / ε + 1) = K + ε / 2 := by field_simp
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h3 hL0.le]
    linarith
  refine tendsto_atBot_mono' _ hev ?_
  have : Tendsto (fun L : ℝ => (ε / 2) * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have := tendsto_neg_atTop_atBot.comp this
  refine this.congr (fun L => ?_)
  simp

theorem part1 (a : ℝ) (ha1 : 1 < a) (ha2 : a < 100 / 99) :
    Tendsto (fun x : ℕ => coveredProportion x (Real.log x ^ a)) atTop (nhds 0) := by
  set δ := 1 - 1 / a with hδ
  set σ := (δ + 1 / 100) / 2 with hσ
  have ha0 : 0 < a := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, div_lt_one ha0]; exact ha1
  have hδ1 : δ < 1 / 100 := by
    rw [hδ]
    have : 99 / 100 < 1 / a := by rw [lt_div_iff₀ ha0]; linarith
    linarith
  have hσ0 : 0 < σ := by linarith
  have hσ1 : σ < 1 := by linarith
  set K := (1 - (2 : ℝ) ^ (-σ))⁻¹ with hKdef
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 ≤ K / (1 - σ) := div_nonneg (inv_nonneg.mpr (by linarith)) (by linarith)
  set β := a * (1 - σ) with hβ
  have hβ1 : β < 1 := by
    have : a * (1 - δ) = 1 := by rw [hδ]; field_simp; ring
    have : a * (1 - σ) < a * (1 - δ) := by
      apply mul_lt_mul_of_pos_left _ ha0; linarith
    linarith
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hE := (tendsto_aux (1 / 100 - σ) (K / (1 - σ)) β (by linarith) hK hβ1).comp hlog
  have hB : Tendsto (fun x : ℕ => 3 * (3 : ℝ) ^ σ *
      Real.exp (-(1 / 100 - σ) * Real.log x + K / (1 - σ) * Real.log x ^ β)) atTop (nhds 0) := by
    have := (Real.tendsto_exp_atBot.comp hE).const_mul (3 * (3 : ℝ) ^ σ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun x => covered_nonneg x _) ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hx1 : 1 ≤ x := by omega
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  refine (bound σ hσ0 hσ1 x hx1 _ (Real.rpow_nonneg hL _)).trans (le_of_eq ?_)
  congr 2
  rw [← Real.rpow_mul hL]
  ring

theorem part2 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 99) :
    ∃ y : ℕ → ℝ,
        (∀ᶠ x : ℕ in atTop,
          Real.log x ^ (1 + ε) < y x ∧
          y x < Real.exp (Real.log x ^ (2 / 3 : ℝ))) ∧
        Tendsto (fun x => coveredProportion x (y x)) atTop (nhds 0) := by
  set a := (1 + ε + 100 / 99) / 2 with ha
  have ha1 : 1 < a := by linarith
  have ha2 : a < 100 / 99 := by linarith
  have ha3 : 1 + ε < a := by linarith
  refine ⟨fun x => Real.log x ^ a, ?_, part1 a ha1 ha2⟩
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ L : ℝ in atTop, a * Real.log L < L ^ (2 / 3 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).bound
      (by positivity : (0 : ℝ) < 1 / (2 * a))
    filter_upwards [ho, eventually_gt_atTop 1] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hp : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
      abs_of_pos (Real.log_pos hL1)] at hL
    have : a * Real.log L ≤ a * (1 / (2 * a) * L ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hL (by linarith)
    have e : a * (1 / (2 * a) * L ^ (2 / 3 : ℝ)) = L ^ (2 / 3 : ℝ) / 2 := by
      field_simp
    linarith
  filter_upwards [hlog.eventually_gt_atTop 1, hlog.eventually hsmall] with x hx1 hx2
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hx1 ha3, ?_⟩
  have hL0 : 0 < Real.log x := by linarith
  rw [Real.rpow_def_of_pos hL0, Real.exp_lt_exp]
  linarith

end OMA.X_mo_480288

theorem OMA.solution : type_of% @OMA.S_mo_480288.main :=
  ⟨OMA.X_mo_480288.part1, OMA.X_mo_480288.part2⟩
