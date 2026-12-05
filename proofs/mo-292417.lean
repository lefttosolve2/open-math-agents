import OMAStatements.S_mo_292417

open Finset
open OMA.S_mo_292417

noncomputable section

private theorem kernel_pos (d : ℕ) : 0 < kernel d := by
  unfold kernel
  exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < d + 3 by omega)))

private theorem kernel_antitone : Antitone kernel := by
  intro d e h
  unfold kernel
  apply inv_le_inv₀
    (Real.log_pos (by exact_mod_cast (show 1 < e + 3 by omega)))
    (Real.log_pos (by exact_mod_cast (show 1 < d + 3 by omega))) |>.mpr
  apply Real.log_le_log
  · exact_mod_cast (show 0 < d + 3 by omega)
  · exact_mod_cast Nat.add_le_add_right h 3

private theorem payoff_nonneg (n m : ℕ) : 0 ≤ payoff n m := by
  unfold payoff
  split
  · exact (kernel_pos _).le
  · exact le_rfl

private theorem payoff_formula (n m : ℕ) :
    payoff n m =
      if 2 < (m : ℤ) - (n : ℤ) then (Real.log ((m : ℝ) - (n : ℝ)))⁻¹ else 0 := by
  by_cases h : n+3 ≤ m
  · have hs : 2 < (m : ℤ) - (n : ℤ) := by omega
    have hgap : m-n-3+3 = m-n := by omega
    simp [payoff, kernel, h, hs, hgap, Nat.cast_sub (by omega : n ≤ m)]
  · have hs : ¬ 2 < (m : ℤ) - (n : ℤ) := by omega
    simp [payoff, h, hs]

private theorem weight_eq (j : ℕ) :
    weight j = (1 - ∑ i ∈ range j, weight i * kernel (j-i)) / kernel 0 := by
  rw [weight, Fin.sum_univ_eq_sum_range (fun i : ℕ => weight i * kernel (j-i)) j]

private theorem row_value (j : ℕ) :
    (∑ i ∈ range (j + 1), weight i * kernel (j-i)) = 1 := by
  rw [sum_range_succ, Nat.sub_self, weight_eq j, div_mul_cancel₀ _ (kernel_pos 0).ne']
  ring

private theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [weight_eq]
    apply div_nonneg _ (kernel_pos 0).le
    cases j with
    | zero => simp
    | succ k =>
      apply sub_nonneg.mpr
      rw [← row_value k]
      refine sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left (kernel_antitone (by omega))
        (ih i (mem_range.mp hi))

private theorem sum_shift (l d : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc l (l+d), f n) = ∑ i ∈ range (d+1), f (l+i) := by
  symm
  apply sum_bij (fun i _ => l + i)
  · intro i hi
    simp only [mem_range, mem_Icc] at *
    omega
  · intro i hi j hj h
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n-l, mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem sum_reverse (d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (d+1), f (d-i)) = ∑ i ∈ range (d+1), f i := by
  apply sum_bij (fun i _ => d-i)
  · intro i hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    simp only [mem_range] at *
    omega
  · intro i hi
    have hi' := mem_range.mp hi
    exact ⟨d-i, mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private def triangular (i j : ℕ) : ℝ :=
  if i ≤ j then kernel (j-i) else 0

private theorem alice_row {d j : ℕ} (hj : j ≤ d) :
    (∑ i ∈ range (d+1), weight i * triangular i j) = 1 := by
  calc
    _ = ∑ i ∈ range (j+1), weight i * triangular i j := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi hni
      have hi' : j < i := by
        simp only [mem_range] at hni
        omega
      simp [triangular, not_le.mpr hi']
    _ = ∑ i ∈ range (j+1), weight i * kernel (j-i) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      simp [triangular, show i ≤ j by omega]
    _ = 1 := row_value j

private theorem bob_column {d i : ℕ} (hi : i ≤ d) :
    (∑ j ∈ range (d+1), weight (d-j) * triangular i j) = 1 := by
  rw [← sum_reverse d (fun j => weight (d-j) * triangular i j)]
  calc
    _ = ∑ j ∈ range (d+1), weight j * triangular j (d-i) := by
      apply sum_congr rfl
      intro j hj
      have h : j < d+1 := mem_range.mp hj
      have hrefl : d-(d-j) = j := by omega
      have horder : i ≤ d-j ↔ j ≤ d-i := by omega
      have hgap : d-j-i = d-i-j := by omega
      simp only [hrefl, triangular, horder, hgap]
    _ = 1 := alice_row (Nat.sub_le _ _)

private theorem payoff_shift (l i j : ℕ) :
    payoff (l+i) (l+3+j) = triangular i j := by
  have h : l+i+3 ≤ l+3+j ↔ i ≤ j := by omega
  have hgap : l+3+j-(l+i)-3 = j-i := by omega
  simp only [payoff, triangular, h, hgap]

private theorem payoff_before {n l m : ℕ} (h : n ≤ l) (hm : l+3 ≤ m) :
    payoff n m ≤ payoff l m := by
  have hn : n+3 ≤ m := by omega
  simp only [payoff, if_pos hn, if_pos hm]
  exact kernel_antitone (by omega)

private theorem divide_mass (l : Finset ℕ) (w : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (hpos : ∀ n ∈ l, 0 ≤ w n) (htot : (∑ n ∈ l, w n) = t) :
    distribution l (fun n => w n / t) := by
  constructor
  · exact fun n hn => div_nonneg (hpos n hn) ht.le
  · rw [← sum_div, htot, div_self ht.ne']

private theorem maximum_of_strategies {a b : ℕ} {v : ℝ} (hv : v ∈ guaranteed a b)
    (q : ℕ → ℝ) (hq : distribution (Icc (a+1) b) q)
    (h : ∀ n ∈ Icc 1 b, (∑ m ∈ Icc (a+1) b, q m * payoff n m) ≤ v) :
    IsGreatest (guaranteed a b) v := by
  refine ⟨hv, ?_⟩
  intro u hu
  obtain ⟨w, hw, hcols⟩ := hu
  calc
    u = ∑ m ∈ Icc (a+1) b, q m * u := by rw [← sum_mul, hq.2, one_mul]
    _ ≤ ∑ m ∈ Icc (a+1) b, q m * ∑ n ∈ Icc 1 b, w n * payoff n m :=
      sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hcols m hm) (hq.1 m hm)
    _ = ∑ n ∈ Icc 1 b, w n * ∑ m ∈ Icc (a+1) b, q m * payoff n m := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro m hm
      ring
    _ ≤ ∑ n ∈ Icc 1 b, w n * v :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (hw.1 n hn)
    _ = v := by rw [← sum_mul, hw.2, one_mul]

private theorem large_a {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    IsGreatest (guaranteed a b) (∑ i ∈ range (b-a), weight i)⁻¹ := by
  let l := a-2
  let d := b-(a+1)
  have hleft : l+3 = a+1 := by dsimp [l]; omega
  have hright : l+3+d = b := by dsimp [l, d]; omega
  have hcount : d+1 = b-a := by dsimp [d]; omega
  rw [← hcount]
  let total := ∑ i ∈ range (d+1), weight i
  change IsGreatest (guaranteed a b) total⁻¹
  have hzero : weight 0 = 1 / kernel 0 := by simp [weight_eq 0]
  have htotal : 0 < total := by
    have hfirst : 0 < weight 0 := by
      rw [hzero]
      exact div_pos zero_lt_one (kernel_pos 0)
    exact hfirst.trans_le (single_le_sum (fun i _ => weight_nonneg i)
      (mem_range.mpr (Nat.succ_pos d)))
  have hs : Icc l (l+d) ⊆ Icc 1 b := by
    intro n hn
    simp only [mem_Icc] at *
    dsimp [l] at *
    omega
  let w : ℕ → ℝ := fun n => if n ∈ Icc l (l+d) then weight (n-l) else 0
  have hwpos (n : ℕ) : 0 ≤ w n := by
    unfold w
    split
    · exact weight_nonneg _
    · exact le_rfl
  have halice (f : ℕ → ℝ) :
      (∑ n ∈ Icc 1 b, w n * f n) = ∑ i ∈ range (d+1), weight i * f (l+i) := by
    calc
      _ = ∑ n ∈ Icc l (l+d), w n * f n := by
        symm
        apply sum_subset hs
        intro n hn hnot
        simp only [w, if_neg hnot, zero_mul]
      _ = _ := by
        rw [sum_shift]
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have hm : l+i ∈ Icc l (l+d) := mem_Icc.mpr (by omega)
        have he : l+i-l = i := by omega
        simp only [w, if_pos hm, he]
  have hwmass : (∑ n ∈ Icc 1 b, w n) = total := by
    simpa [total] using halice (fun _ => 1)
  have hwscore (m : ℕ) (hm : m ∈ Icc (a+1) b) :
      (∑ n ∈ Icc 1 b, w n * payoff n m) = 1 := by
    let j := m-(l+3)
    have hm' := mem_Icc.mp hm
    have hindex : j ≤ d := by dsimp [j]; omega
    have hshift : l+3+j = m := by dsimp [j]; omega
    rw [halice (fun n => payoff n m), ← hshift]
    simp_rw [payoff_shift]
    exact alice_row hindex
  have hv : total⁻¹ ∈ guaranteed a b := by
    refine ⟨fun n => w n / total,
      divide_mass _ w htotal (fun n _ => hwpos n) hwmass, ?_⟩
    intro m hm
    simp_rw [div_mul_eq_mul_div, ← sum_div, hwscore m hm, one_div]
    exact le_rfl
  let q : ℕ → ℝ := fun m => weight (b-m)
  have hbob (f : ℕ → ℝ) :
      (∑ m ∈ Icc (a+1) b, q m * f m) =
        ∑ j ∈ range (d+1), weight (d-j) * f (l+3+j) := by
    rw [← hleft, ← hright, sum_shift]
    apply sum_congr rfl
    intro j hj
    have hdiff : b-(l+3+j) = d-j := by omega
    simp [q, hdiff]
  have hqmass : (∑ m ∈ Icc (a+1) b, q m) = total := by
    simpa [total, sum_reverse d weight] using hbob (fun _ => 1)
  have hqscore (i : ℕ) (hi : i ≤ d) :
      (∑ m ∈ Icc (a+1) b, q m * payoff (l+i) m) = 1 := by
    rw [hbob (fun m => payoff (l+i) m)]
    simp_rw [payoff_shift]
    exact bob_column hi
  have hqupper (n : ℕ) :
      (∑ m ∈ Icc (a+1) b, q m * payoff n m) ≤ 1 := by
    by_cases hn : n ≤ l+d
    · let i := max n l-l
      have hi : i ≤ d := by
        dsimp [i]
        omega
      calc
        _ ≤ ∑ m ∈ Icc (a+1) b, q m * payoff (l+i) m := by
          apply sum_le_sum
          intro m hm
          apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
          by_cases hnl : n ≤ l
          · have ht : l+i = l := by simp [i, max_eq_right hnl]
            rw [ht]
            exact payoff_before hnl (by rw [hleft]; exact (mem_Icc.mp hm).1)
          · have ht : l+i = n := by simp [i, max_eq_left (by omega : l ≤ n)]; omega
            rw [ht]
        _ = 1 := hqscore i hi
    · have hz : (∑ m ∈ Icc (a+1) b, q m * payoff n m) = 0 := by
        apply sum_eq_zero
        intro m hm
        have hm' := (mem_Icc.mp hm).2
        have hbad : ¬ n+3 ≤ m := by omega
        simp [payoff, hbad]
      rw [hz]
      exact zero_le_one
  apply maximum_of_strategies hv (fun m => q m / total)
    (divide_mass _ q htotal (fun m _ => weight_nonneg _) hqmass)
  intro n hn
  simp_rw [div_mul_eq_mul_div, ← sum_div, ← one_div]
  exact (div_le_div_iff_of_pos_right htotal).mpr (hqupper n)

private theorem small_a {a b : ℕ} (ha : a < 3) (hab : a < b) :
    IsGreatest (guaranteed a b) 0 := by
  constructor
  · let w : ℕ → ℝ := fun n => if n = 1 then 1 else 0
    have hwpos : ∀ n, 0 ≤ w n := by
      intro n
      unfold w
      split <;> norm_num
    have hin : 1 ∈ Icc 1 b := mem_Icc.mpr (by omega)
    have hwtotal : (∑ n ∈ Icc 1 b, w n) = 1 := by
      rw [sum_eq_single 1]
      · simp [w]
      · intro n hn h
        simp [w, h]
      · exact fun h => (h hin).elim
    exact ⟨w, ⟨fun n _ => hwpos n, hwtotal⟩, fun m _ =>
      sum_nonneg fun n _ => mul_nonneg (hwpos n) (payoff_nonneg n m)⟩
  · intro u hu
    obtain ⟨w, hw, hscore⟩ := hu
    have hm : a+1 ∈ Icc (a+1) b := mem_Icc.mpr (by omega)
    have hz : (∑ n ∈ Icc 1 b, w n * payoff n (a+1)) = 0 := by
      apply sum_eq_zero
      intro n hn
      have hn' := (mem_Icc.mp hn).1
      have hbad : ¬ n+3 ≤ a+1 := by omega
      simp [payoff, hbad]
    simpa [hz] using hscore (a+1) hm

private theorem mixed_eq (a b : ℕ) : mixedGuaranteed a b = guaranteed a b := by
  ext v
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    intro m hm
    let q : ℕ → ℝ := fun j => if j = m then 1 else 0
    have point_mass (f : ℕ → ℝ) :
        (∑ j ∈ Icc (a+1) b, q j * f j) = f m := by
      rw [sum_eq_single m]
      · simp [q]
      · intro j hj hne
        simp [q, hne]
      · exact fun h => (h hm).elim
    have hq : distribution (Icc (a+1) b) q := by
      constructor
      · intro j hj
        unfold q
        split <;> norm_num
      · simpa using point_mass (fun _ => 1)
    exact (h q hq).trans_eq (point_mass (fun j => ∑ n ∈ Icc 1 b, w n * payoff n j))
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    intro q hq
    calc
      v = ∑ m ∈ Icc (a+1) b, q m * v := by rw [← sum_mul, hq.2, one_mul]
      _ ≤ ∑ m ∈ Icc (a+1) b, q m * ∑ n ∈ Icc 1 b, w n * payoff n m :=
        sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h m hm) (hq.1 m hm)

theorem OMA.solution : type_of% @OMA.S_mo_292417.main := by
  intro a b hab
  rw [mixed_eq]
  by_cases ha : 3 ≤ a
  · rw [if_pos ha]
    exact large_a ha hab
  · rw [if_neg ha]
    exact small_a (by omega) hab
