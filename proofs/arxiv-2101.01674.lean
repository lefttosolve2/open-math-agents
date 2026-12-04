import OMAStatements.S_arxiv_2101_01674

namespace OMA.X_arxiv_2101_01674

open Finset Complex
open OMA.S_arxiv_2101_01674

noncomputable def root (p r : ℕ) : ℂ :=
  exp ((r : ℂ) * Real.pi / p * I)

noncomputable def wave (z : ℂ) (k m : ℕ) : ℂ :=
  z ^ (k * m) + (z ^ (k * m))⁻¹

lemma root_pow (p r : ℕ) (hp : p ≠ 0) (hr : Odd r) : root p r ^ p = -1 := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [root, ← exp_nat_mul]
  have he : (p : ℂ) * ((r : ℂ) * Real.pi / p * I) = (r : ℂ) * (Real.pi * I) := by
    field_simp
  rw [he, exp_nat_mul, exp_pi_mul_I]
  exact hr.neg_one_pow

lemma root_step (p r k : ℕ) (hp : p ≠ 0) (hc : Nat.Coprime r p) :
    root p r ^ (k * 2) = 1 ↔ p ∣ k := by
  rw [root, ← exp_nat_mul]
  have he : ((k * 2 : ℕ) : ℂ) * ((r : ℂ) * Real.pi / p * I) =
      2 * Real.pi * I * ((k * r : ℕ) : ℂ) / p := by
    push_cast
    ring
  rw [he, exp_two_pi_mul_I_mul_div_eq_one_iff hp]
  exact ⟨hc.symm.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h r⟩

lemma sum_wave (z : ℂ) (p k s : ℕ) (hp : z ^ (2 * p) = 1) :
    (∑ i ∈ range p, wave z k (2 * i + s)) =
      if z ^ (k * 2) = 1 then (p : ℂ) * wave z k s else 0 := by
  let q := z ^ (k * 2)
  have hq : q ^ p = 1 := by
    dsimp [q]
    rw [← pow_mul, mul_assoc, mul_comm k, pow_mul, hp, one_pow]
  have hqi : q⁻¹ ^ p = 1 := by rw [inv_pow, hq, inv_one]
  have hfactor (i : ℕ) :
      wave z k (2 * i + s) = z ^ (k * s) * q ^ i +
        (z ^ (k * s))⁻¹ * (q⁻¹) ^ i := by
    rw [wave, Nat.mul_add, ← Nat.mul_assoc, pow_add, pow_mul, mul_inv_rev, inv_pow]
    ring
  by_cases h : q = 1
  · change (∑ i ∈ range p, wave z k (2 * i + s)) =
      if q = 1 then (p : ℂ) * wave z k s else 0
    simp only [hfactor, h, if_pos, one_pow, inv_one, mul_one, sum_const, card_range, nsmul_eq_mul]
    rfl
  · have hzero (a : ℂ) (ha : a ≠ 1) (hap : a ^ p = 1) :
        ∑ i ∈ range p, a ^ i = 0 := by
      have hm := geom_sum_mul a p
      rw [hap, sub_self, mul_eq_zero] at hm
      exact hm.resolve_right (sub_ne_zero.mpr ha)
    have hinv : q⁻¹ ≠ 1 := by simpa using h
    change (∑ i ∈ range p, wave z k (2 * i + s)) =
      if q = 1 then (p : ℂ) * wave z k s else 0
    simp only [if_neg h, hfactor, sum_add_distrib, ← mul_sum,
      hzero q h hq, hzero q⁻¹ hinv hqi, mul_zero, add_zero]

lemma wave_reflect (z : ℂ) (p k m : ℕ) (hz : z ≠ 0) (hp : z ^ (2 * p) = 1)
    (hm : m ≤ 2 * p) : wave z k (2 * p - m) = wave z k m := by
  have hmul : z ^ (k * (2 * p - m)) * z ^ (k * m) = 1 := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hm,
      mul_comm k, pow_mul, hp, one_pow]
  have he := (eq_div_iff (pow_ne_zero (k * m) hz)).2 hmul
  simp [wave, he, add_comm]

lemma wave_zero (z : ℂ) (k : ℕ) : wave z k 0 = 2 := by
  simp [wave]
  norm_num

lemma wave_end (z : ℂ) (p j l : ℕ) (hp : z ^ p = -1) :
    wave z (j + l) p = wave z (Nat.dist j l) p := by
  have h (k : ℕ) : z ^ (k * p) = (-1 : ℂ) ^ k := by rw [mul_comm, pow_mul, hp]
  have ha : j + l = Nat.dist j l + 2 * min j l := by
    rcases le_total j l with hjl | hlj
    · rw [Nat.dist_eq_sub_of_le hjl, min_eq_left hjl]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hlj, min_eq_right hlj]
      omega
  have he : (-1 : ℂ) ^ (j + l) = (-1 : ℂ) ^ (Nat.dist j l) := by
    rw [ha, pow_add, pow_mul]
    norm_num
  simp only [wave, h, he]

lemma reflect_sum (f : ℕ → ℂ) (p s : ℕ) (hp : 2 ≤ p) (hs : s ≤ 1)
    (h0 : f 0 = 0) (he : f p = 0)
    (href : ∀ m ≤ 2 * p, f (2 * p - m) = f m) :
    (∑ i ∈ range p, f (2 * i + s)) =
      2 * ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s), f m := by
  let A := (Icc 1 (p - 1)).filter (fun m => m % 2 = s)
  let B := (Icc (p + 1) (2 * p - 1)).filter (fun m => m % 2 = s)
  let C := (range (2 * p)).filter (fun m => m % 2 = s)
  have hC : (∑ i ∈ range p, f (2 * i + s)) = ∑ m ∈ C, f m := by
    refine sum_bij' (fun i _ => 2 * i + s) (fun m _ => m / 2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [C, mem_filter, mem_range] at *
      omega
    · intro m hm
      simp only [C, mem_filter, mem_range] at *
      omega
    · intro i hi
      omega
    · intro m hm
      simp only [C, mem_filter, mem_range] at hm
      omega
    · simp
  have hAB : (∑ m ∈ B, f m) = ∑ m ∈ A, f m := by
    refine sum_bij' (fun m _ => 2 * p - m) (fun m _ => 2 * p - m) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [A, B, mem_filter, mem_Icc] at *
      omega
    · intro m hm
      simp only [A, B, mem_filter, mem_Icc] at *
      omega
    · intro m hm
      simp only [B, mem_filter, mem_Icc] at hm
      omega
    · intro m hm
      simp only [A, mem_filter, mem_Icc] at hm
      omega
    · intro m hm
      simp only [B, mem_filter, mem_Icc] at hm
      exact (href m (by omega)).symm
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro m hm hn
    simp only [A, B, mem_filter, mem_Icc] at *
    omega
  have hsub : A ∪ B ⊆ C := by
    intro m hm
    simp only [A, B, C, mem_union, mem_filter, mem_Icc, mem_range] at *
    omega
  have hsums : (∑ m ∈ A ∪ B, f m) = ∑ m ∈ C, f m := by
    refine sum_subset hsub ?_
    intro m hm hnot
    simp only [A, B, C, mem_union, mem_filter, mem_Icc, mem_range] at *
    have h : m = 0 ∨ m = p := by omega
    rcases h with rfl | rfl
    · exact h0
    · exact he
  rw [hC, ← hsums, sum_union hd, hAB]
  exact (two_mul _).symm

lemma summand (p r j l m : ℕ) :
    (exp (((j : ℂ) + l) * m * r * Real.pi / p * I) -
      exp (((j : ℂ) - l) * m * r * Real.pi / p * I) -
      exp ((-(j : ℂ) + l) * m * r * Real.pi / p * I) +
      exp ((-(j : ℂ) - l) * m * r * Real.pi / p * I)) =
      wave (root p r) (j + l) m - wave (root p r) (Nat.dist j l) m := by
  have hpos (k : ℕ) : exp ((k : ℂ) * m * r * Real.pi / p * I) =
      root p r ^ (k * m) := by
    rw [root, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hneg (k : ℕ) : exp (-(k : ℂ) * m * r * Real.pi / p * I) =
      (root p r ^ (k * m))⁻¹ := by
    rw [show -(k : ℂ) * m * r * Real.pi / p * I =
      -((k : ℂ) * m * r * Real.pi / p * I) by ring, exp_neg, hpos]
  have hjl : -(j : ℂ) - l = -((j + l : ℕ) : ℂ) := by push_cast; ring
  rw [hjl, ← Nat.cast_add, hpos, hneg]
  rcases le_total j l with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    have h₁ : (j : ℂ) - l = -((l - j : ℕ) : ℂ) := by rw [Nat.cast_sub h]; ring
    have h₂ : -(j : ℂ) + l = ((l - j : ℕ) : ℂ) := by rw [Nat.cast_sub h]; ring
    rw [h₁, h₂, hneg, hpos, wave, wave]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h]
    have h₁ : (j : ℂ) - l = ((j - l : ℕ) : ℂ) := (Nat.cast_sub h).symm
    have h₂ : -(j : ℂ) + l = -((j - l : ℕ) : ℂ) := by rw [Nat.cast_sub h]; ring
    rw [h₁, h₂, hneg, hpos, wave, wave]
    ring

lemma closed_form (p r j l s : ℕ) (hp : 2 ≤ p) (hr : Odd r) (hc : Nat.Coprime r p)
    (hj : 1 ≤ j) (hj' : j ≤ p - 1) (hl : 1 ≤ l) (hl' : l ≤ p - 1) (hs : s ≤ 1) :
    Tsum p r j l s = (if j + l = p then (-1 : ℂ) ^ s * p else 0) -
      (if j = l then (p : ℂ) else 0) := by
  let z := root p r
  have hzp : z ^ p = -1 := root_pow p r (by omega) hr
  have hz : z ≠ 0 := exp_ne_zero _
  have hz2 : z ^ (2 * p) = 1 := by rw [mul_comm, pow_mul, hzp]; norm_num
  have hT : Tsum p r j l s =
      ∑ m ∈ (Icc 1 (p - 1)).filter (fun m => m % 2 = s),
        (wave z (j + l) m - wave z (Nat.dist j l) m) := sum_congr rfl (fun m _ => summand p r j l m)
  have hm := reflect_sum (fun m => wave z (j + l) m - wave z (Nat.dist j l) m) p s hp hs
    (by simp [wave_zero]) (by rw [wave_end z p j l hzp, sub_self])
    (fun m h => by rw [wave_reflect z p (j + l) m hz hz2 h,
      wave_reflect z p (Nat.dist j l) m hz hz2 h])
  rw [← hT, sum_sub_distrib, sum_wave z p (j + l) s hz2,
    sum_wave z p (Nat.dist j l) s hz2] at hm
  have hstep (k : ℕ) : z ^ (k * 2) = 1 ↔ p ∣ k := root_step p r k (by omega) hc
  simp only [hstep] at hm
  have hd₁ : p ∣ j + l ↔ j + l = p := by
    constructor
    · rintro ⟨a, ha⟩
      have : a = 1 := by
        rcases a with _ | _ | a
        · simp at ha
          omega
        · rfl
        · simp only [Nat.mul_add, Nat.mul_one] at ha
          omega
      simpa [this] using ha
    · rintro rfl
      exact dvd_rfl
  have hd₂ : p ∣ Nat.dist j l ↔ j = l := by
    have hb : Nat.dist j l < p := by
      rcases le_total j l with h | h
      · rw [Nat.dist_eq_sub_of_le h]
        omega
      · rw [Nat.dist_eq_sub_of_le_right h]
        omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hb]
    exact ⟨Nat.eq_of_dist_eq_zero, Nat.dist_eq_zero⟩
  simp only [hd₁, hd₂] at hm
  have hplus : (if j + l = p then (p : ℂ) * wave z (j + l) s else 0) =
      2 * (if j + l = p then (-1 : ℂ) ^ s * p else 0) := by
    split_ifs with h
    · rw [wave, h, pow_mul, hzp]
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · norm_num
        ring
      · norm_num
        ring
    · simp
  have hminus : (if j = l then (p : ℂ) * wave z (Nat.dist j l) s else 0) =
      2 * (if j = l then (p : ℂ) else 0) := by
    split_ifs with h
    · subst l
      simp [wave]
      ring
    · simp
  rw [hplus, hminus, ← mul_sub] at hm
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hm).symm

end OMA.X_arxiv_2101_01674

open OMA.X_arxiv_2101_01674

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674.main := by
  intro p r j l s hp hr hc hj hj' hl hl' hs
  have ht := closed_form p r j l s hp hr hc hj hj' hl hl' hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros _ h _
    simpa [h] using ht
  · intro h₁ h₂ h₃
    have h : j + l ≠ p := by
      rcases h₁ with ⟨a, ha⟩
      rcases h₃ with ⟨b, hb⟩
      omega
    simpa [h₂, h] using ht
  · intro h₁ h₂
    subst j
    have h : l + l ≠ p := by
      rcases h₁ with ⟨a, ha⟩
      omega
    simpa [h] using ht
  · intro h₁ h₂ h₃
    have h : j + l ≠ p := by
      rcases h₁ with ⟨a, ha⟩
      rcases h₃ with ⟨b, hb⟩
      omega
    simpa [h₂, h] using ht
  · intros _ h _
    simpa [h] using ht
  · intro _ h₂ h₃
    subst j
    subst s
    by_cases h : l + l = p <;> simpa [h] using ht
  · intro _ h₂ h₃
    subst j
    subst s
    by_cases h : l + l = p
    · simp [h] at ht ⊢
      rw [ht]
      ring
    · simpa [h] using ht
