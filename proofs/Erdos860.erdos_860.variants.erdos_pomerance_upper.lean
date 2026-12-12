import FormalConjectures.ErdosProblems.«860»

section
open Finset Filter Asymptotics Real

private lemma card_Ioc_dvd (a b d : ℕ) (hab : a ≤ b) : #{x ∈ Ioc a b | d ∣ x} = b / d - a / d := by
  have h1 := Nat.Ioc_filter_dvd_card_eq_div b d; have h2 := Nat.Ioc_filter_dvd_card_eq_div a d
  have hdisj : Disjoint {x ∈ Ioc 0 a | d ∣ x} {x ∈ Ioc a b | d ∣ x} := disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)
  have : #{x ∈ Ioc 0 b | d ∣ x} = #{x ∈ Ioc 0 a | d ∣ x} + #{x ∈ Ioc a b | d ∣ x} := by
    rw [← card_union_of_disjoint hdisj, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab]
  omega

private lemma card_Ioo_dvd_le (m L d : ℕ) (hd : 0 < d) : (#{x ∈ Ioo m (m + L) | d ∣ x} : ℝ) ≤ L / d + 1 := by
  have h := card_le_card (filter_subset_filter (d ∣ ·) (Ioo_subset_Ioc_self (a := m) (b := m + L)))
  rw [card_Ioc_dvd _ _ _ (by omega)] at h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have : ((m + L) / d - m / d) * d ≤ L + d := by
    rw [Nat.sub_mul, Nat.mul_comm _ d, Nat.mul_comm _ d]
    have := Nat.div_add_mod (m + L) d; have := Nat.div_add_mod m d; have := Nat.mod_lt m hd; have := Nat.mod_lt (m + L) hd; omega
  have hc : (#{x ∈ Ioo m (m + L) | d ∣ x} : ℝ) * d ≤ L + d := by exact_mod_cast (Nat.mul_le_mul_right d h).trans this
  rw [div_add_one hdR.ne', le_div_iff₀ hdR]; linarith

private lemma card_Ioo_dvd_ge (m L d : ℕ) (hd : 0 < d) : (L : ℝ) / d - 2 ≤ (#{x ∈ Ioo m (m + L) | d ∣ x} : ℝ) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Nat.cast_zero, zero_div]; linarith [(#{x ∈ Ioo m (m + 0) | d ∣ x}).cast_nonneg (α := ℝ)]
  rw [show Ioo m (m + L) = Ioc m (m + L - 1) by ext x; simp only [mem_Ioo, mem_Ioc]; omega, card_Ioc_dvd _ _ _ (by omega)]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have : L ≤ ((m + L - 1) / d - m / d) * d + 2 * d := by
    rw [Nat.sub_mul, Nat.mul_comm _ d, Nat.mul_comm _ d]
    have := Nat.div_add_mod (m + L - 1) d; have := Nat.div_add_mod m d; have := Nat.mod_lt m hd; have := Nat.mod_lt (m + L - 1) hd; omega
  have hc : (L : ℝ) ≤ (((m + L - 1) / d - m / d : ℕ) : ℝ) * d + 2 * d := by exact_mod_cast this
  rw [sub_le_iff_le_add, div_le_iff₀ hdR]; linarith

private lemma key {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (n m L : ℕ) (hpn : ∀ i, p i ≤ n) (S : Finset ι)
    (hL1 : 32 * n ≤ L) (hL2 : 16 * n ^ 2 * #S ≤ L ^ 2) :
    #S ≤ #(S.biUnion fun i => {x ∈ Ioo m (m + L) | p i ∣ x}) := by
  set T : ι → Finset ℕ := fun i => {x ∈ Ioo m (m + L) | p i ∣ x} with hT
  set U := S.biUnion T with hU
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hn : 0 < n := lt_of_lt_of_le (hp i0).pos (hpn i0)
  have hpos i : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
  have hsn : #S ≤ n + 1 := by
    have : #(S.image p) ≤ #(range (n + 1)) := card_le_card fun x hx => let ⟨i, _, e⟩ := mem_image.1 hx; e ▸ mem_range.2 (Nat.lt_succ_of_le (hpn i))
    rwa [card_image_of_injective _ hinj, card_range] at this
  set r : ℕ → ℕ := fun a => #{i ∈ S | a ∈ T i} with hr
  have hTU i (hi : i ∈ S) : T i ⊆ U := subset_biUnion_of_mem T hi
  have hA : ∑ i ∈ S, #(T i) = ∑ a ∈ U, r a := by
    have h1 i (hi : i ∈ S) : #(T i) = ∑ a ∈ U, if a ∈ T i then 1 else 0 := by rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hTU i hi)]
    rw [sum_congr rfl h1, sum_comm]; exact sum_congr rfl fun a _ => by simp only [hr, card_filter]
  have hB : ∑ a ∈ U, r a ^ 2 = ∑ i ∈ S, ∑ j ∈ S, #(T i ∩ T j) := by
    have h1 i (hi : i ∈ S) j (_ : j ∈ S) : #(T i ∩ T j) = ∑ a ∈ U, if a ∈ T i ∩ T j then 1 else 0 := by
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (inter_subset_left.trans (hTU i hi))]
    rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => h1 i hi j hj]
    conv_rhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    simp only [hr, card_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h1 : a ∈ T i <;> by_cases h2 : a ∈ T j <;> simp [h1, h2, mem_inter]
  set σ : ℝ := ∑ i ∈ S, (1 : ℝ) / p i with hσ
  have hAge : (L : ℝ) * σ - 2 * #S ≤ ∑ i ∈ S, (#(T i) : ℝ) :=
    (show (L : ℝ) * σ - 2 * #S = ∑ i ∈ S, ((L : ℝ) / p i - 2) by simp only [sum_sub_distrib, hσ, mul_sum, mul_one_div, sum_const, nsmul_eq_mul]; ring) ▸
      sum_le_sum fun i _ => card_Ioo_dvd_ge m L (p i) (hp i).pos
  have hBle : ∑ i ∈ S, ∑ j ∈ S, (#(T i ∩ T j) : ℝ) ≤ (L : ℝ) * σ ^ 2 + (#S : ℝ) ^ 2 + L * σ := by
    have hpt i (_ : i ∈ S) j (_ : j ∈ S) : (#(T i ∩ T j) : ℝ) ≤ (L : ℝ) * ((1 / p i) * (1 / p j)) + 1 + if i = j then (L : ℝ) * (1 / p i) else 0 := by
      by_cases hij : i = j
      · subst hij; simp only [inter_self, if_true]
        have := card_Ioo_dvd_le m L (p i) (hp i).pos; have : 0 ≤ (L : ℝ) * ((1 / p i) * (1 / p i)) := by have := hpos i; positivity
        rw [div_eq_mul_one_div] at *; linarith
      · simp only [hij, if_false, add_zero]
        have hsub : T i ∩ T j ⊆ {x ∈ Ioo m (m + L) | p i * p j ∣ x} := fun x hx => by
          rw [mem_inter] at hx; simp only [hT, mem_filter] at hx ⊢
          exact ⟨hx.1.1, ((Nat.coprime_primes (hp i) (hp j)).2 fun h => hij (hinj h)).mul_dvd_of_dvd_of_dvd hx.1.2 hx.2.2⟩
        have h1 : (#(T i ∩ T j) : ℝ) ≤ #{x ∈ Ioo m (m + L) | p i * p j ∣ x} := by exact_mod_cast card_le_card hsub
        have h2 := card_Ioo_dvd_le m L (p i * p j) (Nat.mul_pos (hp i).pos (hp j).pos); push_cast at h2
        have : (L : ℝ) / (p i * p j) = L * ((1 / p i) * (1 / p j)) := by field_simp
        linarith
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => hpt i hi j hj).trans (le_of_eq ?_)
    simp only [sum_add_distrib]
    rw [show ∑ i ∈ S, ∑ j ∈ S, (L : ℝ) * ((1 / p i) * (1 / p j)) = L * σ ^ 2 by rw [hσ, sq, sum_mul_sum, mul_sum]; simp_rw [mul_sum],
      show ∑ i ∈ S, ∑ j ∈ S, (1 : ℝ) = (#S : ℝ) ^ 2 by simp [sq],
      show ∑ i ∈ S, ∑ j ∈ S, (if i = j then (L : ℝ) * (1 / p i) else 0) = L * σ by rw [hσ, mul_sum]; exact sum_congr rfl fun i hi => by rw [sum_ite_eq, if_pos hi]]
  have hAR : (∑ i ∈ S, (#(T i) : ℝ)) = ∑ a ∈ U, (r a : ℝ) := by exact_mod_cast hA
  have hBR : (∑ a ∈ U, (r a : ℝ) ^ 2) = ∑ i ∈ S, ∑ j ∈ S, (#(T i ∩ T j) : ℝ) := by exact_mod_cast hB
  have hCS : (∑ i ∈ S, (#(T i) : ℝ)) ^ 2 ≤ #U * ∑ a ∈ U, (r a : ℝ) ^ 2 := by rw [hAR]; exact sq_sum_le_card_mul_sum_sq
  have hσge : (#S : ℝ) / n ≤ σ := by
    rw [hσ, show (#S : ℝ) / n = ∑ _ ∈ S, (1 : ℝ) / n by rw [sum_const, nsmul_eq_mul, mul_one_div]]
    exact sum_le_sum fun i _ => one_div_le_one_div_of_le (hpos i) (by exact_mod_cast hpn i)
  let sR : ℝ := (#S : ℝ); let nR : ℝ := (n : ℝ); let LR : ℝ := (L : ℝ); let A' := ∑ i ∈ S, (#(T i) : ℝ); let B' := ∑ a ∈ U, (r a : ℝ) ^ 2; let X := LR * σ
  have hs0 : 0 < sR := by dsimp [sR]; exact_mod_cast card_pos.2 ⟨i0, hi0⟩
  have hn0 : 0 < nR := by dsimp [nR]; exact_mod_cast hn
  have hL1R : 32 * nR ≤ LR := by dsimp [nR, LR]; exact_mod_cast hL1
  have hL2R : 16 * nR ^ 2 * sR ≤ LR ^ 2 := by dsimp [nR, sR, LR]; exact_mod_cast hL2
  have hsnR : sR ≤ 2 * nR := by
    have : sR ≤ nR + 1 := by dsimp [sR, nR]; exact_mod_cast hsn
    have : (1 : ℝ) ≤ nR := by dsimp [nR]; exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hXs : LR * sR / nR ≤ X := by rw [show X = LR * σ from rfl, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hσge (by linarith)
  have hX16 : 16 * sR ≤ X := ((le_div_iff₀ hn0).2 (by nlinarith)).trans hXs
  have hX3 : 16 * sR ^ 3 ≤ X ^ 2 :=
    (show 16 * sR ^ 3 ≤ (LR * sR / nR) ^ 2 by rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith).trans (by nlinarith [show 0 ≤ LR * sR / nR by positivity])
  have hsXσ : sR * (LR * σ ^ 2) ≤ X ^ 2 / 16 := by
    dsimp [X]; have := mul_le_mul_of_nonneg_right (by linarith : 16 * sR ≤ LR) (mul_nonneg (by linarith : 0 ≤ LR) (sq_nonneg σ)); linarith
  have hsB : sR * B' ≤ 3 * X ^ 2 / 16 := by
    have : sR * B' ≤ sR * (LR * σ ^ 2 + sR ^ 2 + LR * σ) := mul_le_mul_of_nonneg_left (by change ∑ a ∈ U, (r a : ℝ) ^ 2 ≤ _; rw [hBR]; exact hBle) hs0.le; nlinarith
  have hA2 : 49 * X ^ 2 / 64 ≤ A' ^ 2 := by nlinarith
  have hBpos : 0 < B' := by by_contra! hb; nlinarith
  have hfin : (#S : ℝ) ≤ #U := le_of_mul_le_mul_right (by nlinarith [sq_nonneg X] : sR * B' ≤ (#U : ℝ) * B') hBpos
  exact_mod_cast hfin

theorem OMA.solution : type_of% @Erdos860.erdos_860.variants.erdos_pomerance_upper := by
  have hbd (n : ℕ) : Erdos860.h n ≤ 32 * n * (Nat.sqrt (Nat.primeCounting n) + 1) := by
    set L := 32 * n * (Nat.sqrt (Nat.primeCounting n) + 1)
    refine Nat.sInf_le fun m _ => ?_
    let p : Fin (Nat.primeCounting n) → ℕ := fun i => Nat.nth Nat.Prime i.val
    have hall S : #S ≤ #(S.biUnion fun i => {x ∈ Ioo m (m + L) | p i ∣ x}) :=
      key p (fun _ => Nat.prime_nth_prime _) ((Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective) n m L
        (fun i => Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count (n := n + 1) i.isLt)) S (by dsimp [L]; nlinarith)
        (by have h1 : #S ≤ Nat.primeCounting n := by simpa using card_le_univ S
            have h2 := Nat.lt_succ_sqrt (Nat.primeCounting n)
            have := Nat.mul_le_mul_left (16 * n ^ 2) (by nlinarith : #S ≤ (Nat.sqrt (Nat.primeCounting n) + 1) ^ 2)
            dsimp [L]; nlinarith)
    obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
    exact ⟨f, hf, fun i => by have := hft i; simp only [mem_filter, mem_Ioo] at this; exact ⟨this.1.1, this.1.2, this.2⟩⟩
  have hl4 : log 4 + 0.6 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; linarith [log_two_lt_d9]
  have hpi : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ (log 4 + 0.6) * n / log n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (ε := 0.6) (by norm_num))] with n hn; simpa using hn
  refine IsBigO.of_bound 100 ?_
  filter_upwards [hpi, eventually_ge_atTop 3] with n hn hn3
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog : 0 < log n := log_pos (by linarith)
  have hlogle : log n ≤ n := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsq : √(Nat.primeCounting n : ℝ) ≤ √2 * √n / √(log n) := by
    rw [← sqrt_mul (by norm_num), ← sqrt_div (by positivity)]; exact sqrt_le_sqrt (hn.trans (by gcongr))
  have hh : (Erdos860.h n : ℝ) ≤ 32 * n * (√(Nat.primeCounting n : ℝ) + 1) :=
    (Nat.cast_le.2 (hbd n)).trans (by push_cast; have := nat_sqrt_le_real_sqrt (a := Nat.primeCounting n); gcongr)
  have hg : (n : ℝ) ^ (3 / 2 : ℝ) = n * √n := by rw [sqrt_eq_rpow, ← rpow_one_add' (by positivity) (by norm_num)]; norm_num
  have hone : (1 : ℝ) ≤ √n / √(log n) := by rw [le_div_iff₀ (sqrt_pos.2 hlog), one_mul]; exact sqrt_le_sqrt hlogle
  have h2 : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), hg]
  calc (Erdos860.h n : ℝ) ≤ 32 * n * (√(Nat.primeCounting n : ℝ) + 1) := hh
    _ ≤ 32 * n * (√2 * √n / √(log n) + √n / √(log n)) := by gcongr
    _ = 32 * (√2 + 1) * (n * √n / √(log n)) := by ring
    _ ≤ 100 * (n * √n / √(log n)) := by nlinarith [show (0 : ℝ) ≤ n * √n / √(log n) by positivity]

end
