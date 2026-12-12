import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1_H2_R1

-- Credit: @NathanNT
open Finset Filter Real
open scoped ENat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H2.R3.H1.lean#L161-L178 (via LTS Wiki)
private lemma apFree_translate {s : Set ℕ} {l : ℕ∞} (M : ℕ) (hs : s.IsAPOfLengthFree l) :
    {x | x + M ∈ s}.IsAPOfLengthFree l := by
  intro u hu hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun x => x + M) '' u)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact (add_left_injective M).injOn.encard_image
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

-- On [floor(√m),m) the logarithm stays comparable to log N. A
-- telescoping sum gives the remaining factor of log N.
private lemma interval_weight (s : ℝ) (hs : 0 < s) (N m : ℕ)
    (hN : 16 ≤ N) (hm : Nat.sqrt N + 1 ≤ m) :
    log (N : ℝ) ^ (1+s) ≤
      (4 * 8 ^ s) * ∑ a ∈ Ico (Nat.sqrt m) m, log (a : ℝ) ^ s / a := by
  let r := Nat.sqrt m
  have hm4 : 4 ≤ m := (Nat.le_sqrt'.mpr (by omega : 4 ^ 2 ≤ N)).trans (by omega)
  have hr : 2 ≤ r := Nat.le_sqrt'.mpr hm4
  have hrm : r ^ 2 ≤ m := Nat.sqrt_le' m
  have hle : r ≤ m := (Nat.le_self_pow (by decide) r).trans hrm
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hln := Real.log_pos hn
  have hmn : log (N : ℝ) ≤ 2 * log (m : ℝ) := by
    have hu : N ≤ m ^ 2 := (Nat.lt_succ_sqrt' N).le.trans (Nat.pow_le_pow_left hm _)
    have h := Real.log_le_log (by linarith : 0 < (N : ℝ))
      (show (N : ℝ) ≤ (m : ℝ) ^ 2 by exact_mod_cast hu)
    simpa [Real.log_pow] using h
  have hmr : 2 * log (r : ℝ) ≤ log (m : ℝ) := by
    have h := Real.log_le_log (show 0 < (r : ℝ) ^ 2 by positivity)
      (by exact_mod_cast hrm : (r : ℝ) ^ 2 ≤ m)
    simpa [Real.log_pow] using h
  have hmn' : log (m : ℝ) ≤ 4 * log (r : ℝ) := by
    have hl : r+1 ≤ r^2 := by nlinarith
    have hu : m ≤ r ^ 4 :=
      (Nat.lt_succ_sqrt' m).le.trans ((Nat.pow_le_pow_left hl 2).trans_eq (pow_mul r 2 2).symm)
    have h := Real.log_le_log (by linarith : 0 < (m : ℝ))
      (by exact_mod_cast hu : (m : ℝ) ≤ (r : ℝ) ^ 4)
    simpa [Real.log_pow] using h
  have hsum : (∑ a ∈ Ico r m, (log ((a+1 : ℕ) : ℝ) - log (a : ℝ))) =
      log (m : ℝ) - log (r : ℝ) :=
    sum_Ico_sub (fun a : ℕ => log (a : ℝ)) hle
  rw [Real.rpow_add hln, Real.rpow_one]
  calc
    _ ≤ 4 * (log (m : ℝ) - log (r : ℝ)) * log (N : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ∑ a ∈ Ico r m, 4 * (log ((a+1 : ℕ) : ℝ) - log (a : ℝ)) * log (N : ℝ)^s := by
      rw [← hsum, mul_sum, sum_mul]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      have ha' : (r : ℝ) ≤ a := by exact_mod_cast (mem_Ico.mp ha).1
      have ha0 : (0 : ℝ) < a := by linarith
      have hla := Real.log_le_log (by linarith : (0 : ℝ) < r) ha'
      have hpow : log (N : ℝ)^s ≤ 8^s * log (a : ℝ)^s := by
        have hla' := Real.log_pos (by linarith : (1 : ℝ) < a)
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hla'.le]
        exact Real.rpow_le_rpow hln.le (by linarith) hs.le
      have hdiff : log ((a+1 : ℕ) : ℝ) - log (a : ℝ) ≤ 1 / (a : ℝ) := by
        push_cast
        rw [← Real.log_div (by positivity) ha0.ne']
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
          rw [add_div, div_self ha0.ne']; linarith)
      calc
        _ ≤ 4 * (1 / (a : ℝ)) * log (N : ℝ)^s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by norm_num)) (by positivity)
        _ ≤ 4 * (1 / (a : ℝ)) * (8^s * log (a : ℝ)^s) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring

-- Each b ∈ B contributes to the coefficient of each a in the short
-- interval exactly once, at shift b-a. A single maximizing shift keeps
-- the progression-free property without having to glue pieces together.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3_H1_R1_H2_R1.H1 := by
  intro s hs k _
  refine ⟨8 * 8 ^ s, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with N hN
  intro m hm B hB hfree
  have hm' := (mem_Icc.mp hm).1
  have hm0 : 0 < m := by omega
  have hr : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  let I := Ico (Nat.sqrt m) m
  let W := fun a : ℕ => log (a : ℝ) ^ s / a
  let S := range (2*m)
  let F := fun t => I.filter (fun a => a + t ∈ B)
  let g := fun t => ∑ a ∈ F t, W a
  have hcount (a) (ha : a ∈ I) : (S.filter (fun t => a+t ∈ B)).card = B.card := by
    obtain ⟨hal,hau⟩ := mem_Ico.mp ha
    have him : (S.filter (fun t => a+t ∈ B)).image (fun t => a+t) = B := by
      ext b
      constructor
      · intro hb
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
        exact (mem_filter.mp ht).2
      · intro hb
        obtain ⟨hl,hu⟩ := mem_Icc.mp (hB hb)
        refine mem_image.mpr ⟨b-a, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
        rwa [Nat.add_sub_of_le (by omega)]
    exact (card_image_of_injective _ (add_right_injective a)).symm.trans (congrArg card him)
  have heq : ∑ t ∈ S, g t = B.card * ∑ a ∈ I, W a := by
    unfold g F
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [← sum_filter, sum_const, hcount a ha, nsmul_eq_mul]
  obtain ⟨t,_,ht⟩ := S.exists_max_image g ⟨0,mem_range.mpr (by omega)⟩
  have hu : B.card * (∑ a ∈ I, W a) ≤ 2 * (m : ℝ) * g t := by
    rw [← heq]
    have h := sum_le_card_nsmul S g (g t) ht
    simpa [S, nsmul_eq_mul] using h
  refine ⟨F t, ?_, ?_⟩
  · intro T hT
    apply apFree_translate t hfree T
    exact fun _ hx => (mem_filter.mp (hT hx)).2
  · change (B.card : ℝ) / m * log (N : ℝ) ^ (1+s) ≤ 8 * 8^s * g t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ B.card * ((4 * 8 ^ s) * ∑ a ∈ I, W a) :=
        mul_le_mul_of_nonneg_left (interval_weight s hs N m hN hm') (Nat.cast_nonneg _)
      _ = (4 * 8 ^ s) * (B.card * (∑ a ∈ I, W a)) := by ring
      _ ≤ (4 * 8 ^ s) * (2 * m * g t) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
