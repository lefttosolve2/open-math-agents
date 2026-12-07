import FormalConjectures.ErdosProblems.«860»

open Finset

namespace E860

lemma card_Ioc_dvd (a b d : ℕ) (hab : a ≤ b) : #{x ∈ Ioc a b | d ∣ x} = b / d - a / d := by
  have := Nat.Ioc_filter_dvd_card_eq_div b d; have := Nat.Ioc_filter_dvd_card_eq_div a d
  have h : #{x ∈ Ioc 0 b | d ∣ x} = #{x ∈ Ioc 0 a | d ∣ x} + #{x ∈ Ioc a b | d ∣ x} := by
    rw [← card_union_of_disjoint (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)), ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab]
  omega

lemma card_Ioo_dvd_le (m L d : ℕ) (hd : 0 < d) : (#{x ∈ Ioo m (m + L) | d ∣ x} : ℝ) ≤ L / d + 1 := by
  have h := (card_le_card (filter_subset_filter _ Ioo_subset_Ioc_self)).trans_eq (card_Ioc_dvd m (m + L) d (by omega))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have : ((m + L) / d - m / d) * d ≤ L + d := by
    have := Nat.div_add_mod (m + L) d; have := Nat.div_add_mod m d; have := Nat.mod_lt m hd; have := Nat.mod_lt (m + L) hd
    rw [Nat.sub_mul, mul_comm _ d, mul_comm _ d]; omega
  have hc : ((#{x ∈ Ioo m (m + L) | d ∣ x} : ℕ) : ℝ) * d ≤ L + d := by exact_mod_cast (Nat.mul_le_mul_right d h).trans this
  rw [div_add_one hdR.ne', le_div_iff₀ hdR]; linarith

lemma card_Ioo_dvd_ge (m L d : ℕ) (hd : 0 < d) : (L : ℝ) / d - 2 ≤ (#{x ∈ Ioo m (m + L) | d ∣ x} : ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Nat.cast_zero, zero_div]; linarith [(#{x ∈ Ioo m (m + 0) | d ∣ x}).cast_nonneg (α := ℝ)]
  rw [show Ioo m (m + L) = Ioc m (m + L - 1) by ext x; simp only [mem_Ioo, mem_Ioc]; omega, card_Ioc_dvd _ _ _ (by omega)]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have : L ≤ ((m + L - 1) / d - m / d) * d + 2 * d := by
    have := Nat.div_add_mod (m + L - 1) d; have := Nat.div_add_mod m d; have := Nat.mod_lt m hd; have := Nat.mod_lt (m + L - 1) hd
    rw [Nat.sub_mul, mul_comm _ d, mul_comm _ d]; omega
  have hc : (L : ℝ) ≤ (((m + L - 1) / d - m / d : ℕ) : ℝ) * d + 2 * d := by exact_mod_cast this
  rw [sub_le_iff_le_add, div_le_iff₀ hdR]; linarith

lemma key {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (n m L : ℕ) (hpn : ∀ i, p i ≤ n) (S : Finset ι) (hL1 : 32 * n ≤ L) (hL2 : 16 * n ^ 2 * #S ≤ L ^ 2) :
    #S ≤ #(S.biUnion fun i => {x ∈ Ioo m (m + L) | p i ∣ x}) := by
  set T : ι → Finset ℕ := fun i => {x ∈ Ioo m (m + L) | p i ∣ x}
  set U := S.biUnion T
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hn : 0 < n := (hp i0).pos.trans_le (hpn i0)
  have hpos i : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
  have hsn : #S ≤ n + 1 := by
    have := card_le_card (show S.image p ⊆ range (n + 1) from fun _ hx => by obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact mem_range.2 (Nat.lt_succ_of_le (hpn i)))
    rwa [card_image_of_injective _ hinj, card_range] at this
  let r a := #{i ∈ S | a ∈ T i}
  have hTU {i} (hi : i ∈ S) : T i ⊆ U := subset_biUnion_of_mem T hi
  have hA : ∑ i ∈ S, #(T i) = ∑ a ∈ U, r a := by
    rw [sum_congr rfl fun i hi => by rw [← inter_eq_right.2 (hTU hi), ← filter_mem_eq_inter, card_filter], sum_comm]
    exact sum_congr rfl fun _ _ => by simp only [r, card_filter]
  have hB : ∑ a ∈ U, r a ^ 2 = ∑ i ∈ S, ∑ j ∈ S, #(T i ∩ T j) := by
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j _ => by rw [← inter_eq_right.2 (inter_subset_left.trans (hTU hi)), ← filter_mem_eq_inter, card_filter]]
    conv_rhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    simp only [r, card_filter, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h1 : a ∈ T i <;> by_cases h2 : a ∈ T j <;> simp [h1, h2, mem_inter]
  set σ : ℝ := ∑ i ∈ S, (1 : ℝ) / p i
  have hAge : (L : ℝ) * σ - 2 * #S ≤ ∑ i ∈ S, (#(T i) : ℝ) := by
    rw [show (L : ℝ) * σ - 2 * #S = ∑ i ∈ S, ((L : ℝ) / p i - 2) by simp only [sum_sub_distrib, σ, mul_sum, mul_one_div, sum_const, nsmul_eq_mul]; ring]
    exact sum_le_sum fun i _ => card_Ioo_dvd_ge m L (p i) (hp i).pos
  have hBle : ∑ i ∈ S, ∑ j ∈ S, (#(T i ∩ T j) : ℝ) ≤ (L : ℝ) * σ ^ 2 + (#S : ℝ) ^ 2 + L * σ := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => show (#(T i ∩ T j) : ℝ) ≤ (L : ℝ) * ((1 / p i) * (1 / p j)) + 1 + (if i = j then (L : ℝ) * (1 / p i) else 0) by
      by_cases hij : i = j
      · subst hij; simp only [inter_self, if_true]
        have := card_Ioo_dvd_le m L (p i) (hp i).pos; have : 0 ≤ (L : ℝ) * ((1 / p i) * (1 / p i)) := by have := hpos i; positivity
        rw [div_eq_mul_one_div] at *; linarith
      · simp only [hij, if_false, add_zero]
        have h1 : (#(T i ∩ T j) : ℝ) ≤ #{x ∈ Ioo m (m + L) | p i * p j ∣ x} := by
          exact_mod_cast card_le_card fun x hx => by
            simp only [T, mem_inter, mem_filter] at hx ⊢
            exact ⟨hx.1.1, ((Nat.coprime_primes (hp i) (hp j)).2 fun h => hij (hinj h)).mul_dvd_of_dvd_of_dvd hx.1.2 hx.2.2⟩
        have h2 := card_Ioo_dvd_le m L (p i * p j) (Nat.mul_pos (hp i).pos (hp j).pos)
        push_cast at h2; have : (L : ℝ) / (p i * p j) = L * ((1 / p i) * (1 / p j)) := by field_simp
        linarith).trans_eq ?_
    simp only [sum_add_distrib, show ∑ i ∈ S, ∑ j ∈ S, (L : ℝ) * ((1 / p i) * (1 / p j)) = L * σ ^ 2 by dsimp only [σ]; rw [sq, sum_mul_sum, mul_sum]; simp_rw [mul_sum],
      show ∑ _i ∈ S, ∑ _j ∈ S, (1 : ℝ) = (#S : ℝ) ^ 2 by simp [sq],
      show ∑ i ∈ S, ∑ j ∈ S, (if i = j then (L : ℝ) * (1 / p i) else 0) = L * σ by dsimp only [σ]; rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [sum_ite_eq, if_pos hi]]
  have hAR : (∑ i ∈ S, (#(T i) : ℝ)) = ∑ a ∈ U, (r a : ℝ) := by exact_mod_cast hA
  have hBR : (∑ a ∈ U, (r a : ℝ) ^ 2) = ∑ i ∈ S, ∑ j ∈ S, (#(T i ∩ T j) : ℝ) := by exact_mod_cast hB
  have hCS : (∑ i ∈ S, (#(T i) : ℝ)) ^ 2 ≤ #U * ∑ a ∈ U, (r a : ℝ) ^ 2 := hAR ▸ sq_sum_le_card_mul_sum_sq
  have hσ : (#S : ℝ) / n ≤ σ := by
    rw [show (#S : ℝ) / n = ∑ _i ∈ S, (1 : ℝ) / n by rw [sum_const, nsmul_eq_mul, mul_one_div]]
    exact sum_le_sum fun i _ => one_div_le_one_div_of_le (hpos i) (by exact_mod_cast hpn i)
  have hs0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨i0, hi0⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1R : 32 * (n : ℝ) ≤ L := by exact_mod_cast hL1
  have hL2R : 16 * (n : ℝ) ^ 2 * #S ≤ L ^ 2 := by exact_mod_cast hL2
  have hsnR : (#S : ℝ) ≤ 2 * n := by
    have : (#S : ℝ) ≤ n + 1 := by exact_mod_cast hsn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set X := (L : ℝ) * σ; set B := ∑ a ∈ U, (r a : ℝ) ^ 2
  have hXs : L * (#S : ℝ) / n ≤ X := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hσ (by linarith)
  have hX16 : 16 * (#S : ℝ) ≤ X := ((le_div_iff₀ hn0).2 (by nlinarith)).trans hXs
  have hX3 : 16 * (#S : ℝ) ^ 3 ≤ X ^ 2 :=
    (show 16 * (#S : ℝ) ^ 3 ≤ (L * (#S : ℝ) / n) ^ 2 by rw [div_pow]; exact (le_div_iff₀ (by positivity)).2 (by nlinarith)).trans
      (by nlinarith [show 0 ≤ L * (#S : ℝ) / n by positivity])
  have hsB : (#S : ℝ) * B ≤ 3 * X ^ 2 / 16 := by
    have : (#S : ℝ) * B ≤ #S * (L * σ ^ 2 + (#S : ℝ) ^ 2 + X) := mul_le_mul_of_nonneg_left (hBR.symm ▸ hBle) hs0.le
    have : 16 * (#S : ℝ) * (L * σ ^ 2) ≤ X ^ 2 := by
      have : 16 * (#S : ℝ) ≤ L := by linarith
      have : 16 * (#S : ℝ) * (L * σ ^ 2) ≤ L * (L * σ ^ 2) := mul_le_mul_of_nonneg_right this (by positivity)
      have : L * (L * σ ^ 2) = X ^ 2 := by dsimp [X]; ring
      linarith
    nlinarith
  have hBpos : 0 < B := by_contra fun hb => by push Not at hb; nlinarith [sq_nonneg X]
  exact_mod_cast le_of_mul_le_mul_right (by nlinarith [sq_nonneg X] : (#S : ℝ) * B ≤ #U * B) hBpos

end E860

open E860 Filter Asymptotics in
theorem OMA.solution : type_of% @Erdos860.erdos_860.variants.erdos_pomerance_upper := by
  have hbd n : Erdos860.h n ≤ 32 * n * (Nat.sqrt (Nat.primeCounting n) + 1) := by
    let L := 32 * n * (Nat.sqrt (Nat.primeCounting n) + 1)
    refine Nat.sInf_le fun m _ => ?_
    let p (i : Fin (Nat.primeCounting n)) := Nat.nth Nat.Prime i.val
    obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 fun S =>
      key p (fun _ => Nat.prime_nth_prime _) ((Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective) n m L
        (fun i => Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count (n := n + 1) i.isLt)) S (by dsimp [L]; nlinarith) (by
          have : #S ≤ Nat.primeCounting n := by simpa using card_le_univ S
          have := Nat.lt_succ_sqrt (Nat.primeCounting n); have : #S ≤ (Nat.sqrt (Nat.primeCounting n) + 1) ^ 2 := by nlinarith
          have := Nat.mul_le_mul_left (16 * n ^ 2) this; dsimp [L]; nlinarith)
    exact ⟨f, hf, fun i => by have := hft i; simp only [mem_filter, mem_Ioo] at this; exact ⟨this.1.1, this.1.2, this.2⟩⟩
  have hl4 : Real.log 4 + 0.6 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
  refine IsBigO.of_bound 100 ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (ε := 0.6) (by norm_num)), eventually_ge_atTop 3] with n hn hn3
  simp only [Nat.floor_natCast] at hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hsq : √(Nat.primeCounting n : ℝ) ≤ √2 * √n / √(Real.log n) := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt (hn.trans (by gcongr))
  have hh : (Erdos860.h n : ℝ) ≤ 32 * n * (√(Nat.primeCounting n : ℝ) + 1) :=
    (Nat.cast_le.2 (hbd n)).trans (by push_cast; have := Real.nat_sqrt_le_real_sqrt (a := Nat.primeCounting n); gcongr)
  have hg : (n : ℝ) ^ (3 / 2 : ℝ) = n * √n := by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
  have hone : (1 : ℝ) ≤ √n / √(Real.log n) := (le_div_iff₀ (Real.sqrt_pos.2 hlog)).2 (by rw [one_mul]; exact Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)))
  have h2 : √2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hg]
  calc (Erdos860.h n : ℝ) ≤ 32 * n * (√2 * √n / √(Real.log n) + √n / √(Real.log n)) := hh.trans (by gcongr)
    _ = 32 * (√2 + 1) * (n * √n / √(Real.log n)) := by ring
    _ ≤ 100 * (n * √n / √(Real.log n)) := by nlinarith [show 0 ≤ (n : ℝ) * √n / √(Real.log n) by positivity]
