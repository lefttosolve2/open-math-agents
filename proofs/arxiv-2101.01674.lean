import OMAStatements.S_arxiv_2101_01674

open OMA.S_arxiv_2101_01674

private noncomputable def zeta (p r : ℕ) (k : ℤ) (m : ℕ) : ℂ :=
  Complex.exp ((k : ℂ) * (m : ℂ) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I)

private lemma zeta_neg_eq_mirror {p r : ℕ} (hp : 0 < p) (k : ℤ) {m : ℕ} (hm : m ≤ 2 * p) :
    zeta p r (-k) m = zeta p r k (2 * p - m) := by
  unfold zeta
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hcast : ((2 * p - m : ℕ) : ℂ) = 2 * (p : ℂ) - (m : ℂ) := by
    rw [Nat.cast_sub hm]; push_cast; ring
  rw [hcast]
  have hdiff : (k : ℂ) * (2 * (p : ℂ) - (m : ℂ)) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I =
      ((-k : ℤ) : ℂ) * (m : ℂ) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I +
        ((k * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hpC]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma zeta_zero (p r : ℕ) (k : ℤ) : zeta p r k 0 = 1 := by
  simp [zeta]

private lemma zeta_p {p r : ℕ} (hp : 0 < p) (hr : Odd r) (k : ℤ) :
    zeta p r k p = (-1 : ℂ) ^ k := by
  unfold zeta
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h1 : (k : ℂ) * (p : ℂ) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I =
      ((k * (r : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp [hpC]
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rcases hr with ⟨t, rfl⟩
  have hkr : k * ((2 * t + 1 : ℕ) : ℤ) = k + 2 * (k * (t : ℤ)) := by push_cast; ring
  rw [hkr, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

private lemma zeta_add (p r : ℕ) (k : ℤ) (a b : ℕ) :
    zeta p r k (a + b) = zeta p r k a * zeta p r k b := by
  unfold zeta
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zeta_mul_nat (p r : ℕ) (k : ℤ) (a b : ℕ) :
    zeta p r k (a * b) = (zeta p r k a) ^ b := by
  induction b with
  | zero => simp [zeta]
  | succ b ih =>
    rw [Nat.mul_succ, zeta_add, ih, pow_succ]

private lemma geom_zeta_sum {p r s : ℕ} (hp : 0 < p) (hr : Odd r) (hcop : Nat.Coprime r p)
    (k : ℤ) :
    ∑ t ∈ Finset.range p, zeta p r k (2 * t + s) =
      if (p : ℤ) ∣ k then zeta p r k s * (p : ℂ) else 0 := by
  have hterm : ∀ t : ℕ, zeta p r k (2 * t + s) = zeta p r k s * (zeta p r k 2) ^ t := by
    intro t
    rw [zeta_add, zeta_mul_nat, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, hq⟩
    have hq1 : zeta p r k 2 = 1 := by
      unfold zeta
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have harg : (k : ℂ) * (2 : ℕ) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I =
          ((q * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hq]; push_cast; field_simp [hpC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hq1]
  · have hne : zeta p r k 2 ≠ 1 := by
      intro heq
      unfold zeta at heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hmul : (k : ℂ) * (r : ℂ) = (n : ℂ) * (p : ℂ) := by
        have h2 : ((k : ℂ) * (r : ℂ) / (p : ℂ) - (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
          have : (k : ℂ) * (2 : ℕ) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I =
              (k : ℂ) * (r : ℂ) / (p : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [this] at hn
          linear_combination hn
        have h3 : (k : ℂ) * (r : ℂ) / (p : ℂ) - (n : ℂ) = 0 :=
          (mul_eq_zero.mp h2).resolve_right (by
            rw [mul_assoc]; exact mul_ne_zero (by norm_num) hpiI)
        have h4 : (k : ℂ) * (r : ℂ) / (p : ℂ) = (n : ℂ) := sub_eq_zero.mp h3
        calc (k : ℂ) * (r : ℂ) = (k : ℂ) * (r : ℂ) / (p : ℂ) * (p : ℂ) := by field_simp [hpC]
          _ = (n : ℂ) * (p : ℂ) := by rw [h4]
      have hint : k * (r : ℤ) = n * (p : ℤ) := by
        exact_mod_cast hmul
      have hdvd_kr : (p : ℤ) ∣ k * (r : ℤ) := ⟨n, by linarith⟩
      have hcopZ : IsCoprime (p : ℤ) (r : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop.symm)
      exact hdvd (hcopZ.dvd_of_dvd_mul_right hdvd_kr)
    have hpow : (zeta p r k 2) ^ p = 1 := by
      rw [← zeta_mul_nat]
      unfold zeta
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have harg : (k : ℂ) * ((2 * p : ℕ) : ℂ) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I =
          ((k * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hpC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul (zeta p r k 2) p
    rw [hpow, sub_self] at hgeom
    have hsum0 : ∑ t ∈ Finset.range p, (zeta p r k 2) ^ t = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
    rw [hsum0, mul_zero]

private lemma half_sum_formula {p r s : ℕ} (hp : 2 ≤ p) (hr : Odd r) (hs : s ≤ 1) (k : ℤ) :
    (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s), (zeta p r k m + zeta p r (-k) m)) +
      (if s = 0 then (1 : ℂ) else 0) + (if p % 2 = s then (-1 : ℂ) ^ k else 0) =
      ∑ t ∈ Finset.range p, zeta p r k (2 * t + s) := by
  have hp0 : 0 < p := by omega
  let A := (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s)
  let B := (Finset.Icc (p + 1) (2 * p - 1)).filter (fun m => m % 2 = s)
  let C := (Finset.range (2 * p)).filter (fun m => m % 2 = s)
  have hsumB : ∑ m ∈ A, zeta p r (-k) m = ∑ m ∈ B, zeta p r k m := by
    refine Finset.sum_bij (fun m _ => 2 * p - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [A, B, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro m hm
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨2 * p - m, ?_, by omega⟩
      simp only [A, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro m hm
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hm
      exact zeta_neg_eq_mirror hp0 k (by omega)
  have hsumC : ∑ t ∈ Finset.range p, zeta p r k (2 * t + s) = ∑ m ∈ C, zeta p r k m := by
    refine Finset.sum_bij (fun t _ => 2 * t + s) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      simp only [C, Finset.mem_filter, Finset.mem_range] at ht ⊢
      omega
    · intro t₁ _ t₂ _ h; omega
    · intro m hm
      simp only [C, Finset.mem_filter, Finset.mem_range] at hm
      exact ⟨m / 2, Finset.mem_range.mpr (by omega), by omega⟩
  rw [Finset.sum_add_distrib, hsumB, hsumC]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    simp only [A, B, Finset.mem_filter, Finset.mem_Icc] at hmA hmB
    omega
  have h0A : 0 ∉ A := by simp [A]
  have h0B : 0 ∉ B := by simp [B]
  have hpA : p ∉ A := by simp [A]; omega
  have hpB : p ∉ B := by simp [B]
  have hC_eq : C = (A ∪ B) ∪ (if s = 0 then {0} else ∅) ∪ (if p % 2 = s then {p} else ∅) := by
    ext m
    simp only [C, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    by_cases hs0 : s = 0 <;> by_cases hps : p % 2 = s
    · rw [if_pos hs0, if_pos hps]; simp only [Finset.mem_singleton]; omega
    · rw [if_pos hs0, if_neg hps]; simp only [Finset.mem_singleton, Finset.notMem_empty, or_false]; omega
    · rw [if_neg hs0, if_pos hps]; simp only [Finset.mem_singleton, Finset.notMem_empty, or_false]; omega
    · rw [if_neg hs0, if_neg hps]; simp only [Finset.notMem_empty, or_false]; omega
  have hdisj1 : Disjoint (A ∪ B) (if s = 0 then {0} else ∅) := by
    split_ifs <;> simp [h0A, h0B]
  have hdisj2 : Disjoint ((A ∪ B) ∪ (if s = 0 then {0} else ∅)) (if p % 2 = s then {p} else ∅) := by
    split_ifs <;> simp [hpA, hpB, hp0.ne']
  rw [hC_eq, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_union hAB]
  have hterm0 : (∑ m ∈ (if s = 0 then ({0} : Finset ℕ) else ∅), zeta p r k m) =
      if s = 0 then 1 else 0 := by
    split_ifs <;> simp [zeta_zero]
  have htermp : (∑ m ∈ (if p % 2 = s then ({p} : Finset ℕ) else ∅), zeta p r k m) =
      if p % 2 = s then (-1 : ℂ) ^ k else 0 := by
    split_ifs <;> simp [zeta_p hp0 hr k]
  rw [hterm0, htermp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674.main := by
  intro p r j l s hp hr hcop hj1 hj2 hl1 hl2 hs
  have hp0 : 0 < p := by omega
  have hT_eq : Tsum p r j l s =
      (if j + l = p then (-1 : ℂ) ^ s * (p : ℂ) else 0) - (if j = l then (p : ℂ) else 0) := by
    have hsplit : Tsum p r j l s =
        (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s),
          (zeta p r ((j : ℤ) + l) m + zeta p r (-((j : ℤ) + l)) m)) -
        (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s),
          (zeta p r ((j : ℤ) - l) m + zeta p r (-((j : ℤ) - l)) m)) := by
      unfold Tsum zeta
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : (((j : ℤ) + (l : ℤ) : ℤ) : ℂ) = (j : ℂ) + (l : ℂ) := by push_cast; ring
      have h2 : ((-((j : ℤ) + (l : ℤ)) : ℤ) : ℂ) = -(j : ℂ) - (l : ℂ) := by push_cast; ring
      have h3 : (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) = (j : ℂ) - (l : ℂ) := by push_cast; ring
      have h4 : ((-((j : ℤ) - (l : ℤ)) : ℤ) : ℂ) = -(j : ℂ) + (l : ℂ) := by push_cast; ring
      rw [h1, h2, h3, h4]
      ring
    have hf1 := half_sum_formula hp hr hs ((j : ℤ) + l)
    have hf2 := half_sum_formula hp hr hs ((j : ℤ) - l)
    have hparity : (-1 : ℂ) ^ ((j : ℤ) + l) = (-1 : ℂ) ^ ((j : ℤ) - l) := by
      have hdiff : (j : ℤ) + l = ((j : ℤ) - l) + 2 * (l : ℤ) := by ring
      rw [hdiff, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    rw [hsplit]
    have hsub : (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s),
          (zeta p r ((j : ℤ) + l) m + zeta p r (-((j : ℤ) + l)) m)) -
        (∑ m ∈ (Finset.Icc 1 (p - 1)).filter (fun m => m % 2 = s),
          (zeta p r ((j : ℤ) - l) m + zeta p r (-((j : ℤ) - l)) m)) =
        (∑ t ∈ Finset.range p, zeta p r ((j : ℤ) + l) (2 * t + s)) -
        (∑ t ∈ Finset.range p, zeta p r ((j : ℤ) - l) (2 * t + s)) := by
      rw [← hf1, ← hf2, hparity]
      ring
    rw [hsub, geom_zeta_sum hp0 hr hcop, geom_zeta_sum hp0 hr hcop]
    have hpZ : (2 : ℤ) ≤ p := by omega
    have hj1Z : (1 : ℤ) ≤ j := by omega
    have hj2Z : (j : ℤ) ≤ p - 1 := by omega
    have hl1Z : (1 : ℤ) ≤ l := by omega
    have hl2Z : (l : ℤ) ≤ p - 1 := by omega
    have hdvd1 : ((p : ℤ) ∣ (j : ℤ) + l) ↔ j + l = p := by
      constructor
      · rintro ⟨q, hq⟩
        have hq_pos : 0 < q := by nlinarith
        have hq_lt : q < 2 := by nlinarith
        have : q = 1 := by omega
        subst this; omega
      · intro h; exact ⟨1, by omega⟩
    have hdvd2 : ((p : ℤ) ∣ (j : ℤ) - l) ↔ j = l := by
      constructor
      · rintro ⟨q, hq⟩
        have hq1 : -1 < q := by nlinarith
        have hq2 : q < 1 := by nlinarith
        have : q = 0 := by omega
        subst this; omega
      · intro h; subst h; simp
    have hzeta1 : j + l = p → zeta p r ((j : ℤ) + l) s = (-1 : ℂ) ^ s := by
      intro hjl
      have hcast : ((j : ℤ) + l : ℤ) = (p : ℤ) := by omega
      rw [hcast]
      unfold zeta
      rw [Int.cast_natCast]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
      have harg : (p : ℂ) * (s : ℂ) * (r : ℂ) * Real.pi / (p : ℂ) * Complex.I =
          ((s * r : ℕ) : ℂ) * (Real.pi * Complex.I) := by
        push_cast; field_simp [hpC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      rcases hr with ⟨t, rfl⟩
      rw [show s * (2 * t + 1) = s + 2 * (s * t) by ring, pow_add, pow_mul]
      norm_num
    have hzeta2 : j = l → zeta p r ((j : ℤ) - l) s = 1 := by
      intro hjl; subst hjl; simp [zeta]
    congr 1
    · by_cases h : j + l = p
      · rw [if_pos (hdvd1.mpr h), if_pos h, hzeta1 h]
      · rw [if_neg (mt hdvd1.mp h), if_neg h]
    · by_cases h : j = l
      · rw [if_pos (hdvd2.mpr h), if_pos h, hzeta2 h, one_mul]
      · rw [if_neg (mt hdvd2.mp h), if_neg h]
  rw [hT_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hne _; simp [hne]
  · intro hp_odd hne hjl_even
    have hjl_ne : j + l ≠ p := by
      intro h; subst h; exact Nat.not_even_iff_odd.mpr hp_odd hjl_even
    simp [hne, hjl_ne]
  · intro hp_odd hjl
    have hjl_ne : j + l ≠ p := by
      intro h; subst hjl; rcases hp_odd with ⟨t, ht⟩; omega
    rw [if_neg hjl_ne, if_pos hjl, zero_sub]
  · intro hp_even hne hjl_odd
    have hjl_ne : j + l ≠ p := by
      intro h; subst h; exact Nat.not_even_iff_odd.mpr hjl_odd hp_even
    simp [hne, hjl_ne]
  · intro _ hne _; simp [hne]
  · intro _ hjl hs0
    subst hs0 hjl
    by_cases h : j + j = p
    · rw [if_pos h, if_pos h, if_pos rfl]; ring
    · rw [if_neg h, if_neg h, if_pos rfl]; ring
  · intro _ hjl hs1
    subst hs1 hjl
    by_cases h : j + j = p
    · rw [if_pos h, if_pos h, if_pos rfl]; ring
    · rw [if_neg h, if_neg h, if_pos rfl]; ring
