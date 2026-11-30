import OMAStatements.S_oeis_a342676

open Filter Topology OMA.S_oeis_a342676

namespace OMA_oeis_a342676_proof

/-! ### Section 1: Decimal digits, lunar multiplication, and upper bound -/

def dig (n k : ℕ) : ℕ := (Nat.digits 10 n).getD k 0

lemma dig_eq_div_mod (n k : ℕ) : dig n k = (n / 10 ^ k) % 10 := by
  induction k generalizing n with
  | zero =>
    simp only [dig, pow_zero, Nat.div_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)]
      simp
  | succ k ih =>
    simp only [dig]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)]
      simp only [List.getD_cons_succ]
      rw [← dig, ih (n / 10), Nat.div_div_eq_div_mul, pow_succ']

lemma dig_lt_ten (n k : ℕ) : dig n k < 10 := by
  rw [dig_eq_div_mod]
  exact Nat.mod_lt _ (by omega)

lemma dig_eq_zero_of_lt {n k : ℕ} (h : n < 10 ^ k) : dig n k = 0 := by
  rw [dig_eq_div_mod, Nat.div_eq_of_lt h]

lemma dig_log_pos {n : ℕ} (hn : n ≠ 0) : 1 ≤ dig n (Nat.log 10 n) := by
  rw [dig_eq_div_mod]
  have h1 : 10 ^ Nat.log 10 n ≤ n := Nat.pow_log_le_self 10 hn
  have h2 : n < 10 ^ (Nat.log 10 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hq1 : 1 ≤ n / 10 ^ Nat.log 10 n :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using h1)
  have hq2 : n / 10 ^ Nat.log 10 n < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ'] using h2
  rw [Nat.mod_eq_of_lt hq2]
  exact hq1

lemma eq_of_dig_eq {m n : ℕ} (h : ∀ k, dig m k = dig n k) : m = n := by
  induction hsum : m + n using Nat.strong_induction_on generalizing m n with
  | h s ih =>
    have h0 : m % 10 = n % 10 := by
      have := h 0
      simpa [dig_eq_div_mod] using this
    rcases eq_or_ne (m / 10 + n / 10) 0 with hq | hq
    · have hm : m / 10 = 0 := by omega
      have hn : n / 10 = 0 := by omega
      omega
    · have hlt : m / 10 + n / 10 < s := by omega
      have hdiv : m / 10 = n / 10 := ih (m / 10 + n / 10) hlt (fun k => by
        have hk := h (k + 1)
        simpa [dig_eq_div_mod, pow_succ', Nat.div_div_eq_div_mul] using hk) rfl
      omega

lemma sum_digits_lt_pow {L : ℕ} {f : ℕ → ℕ} (hf : ∀ k < L, f k < 10) :
    ∑ k ∈ Finset.range L, f k * 10 ^ k < 10 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun k hk => hf k (by omega))
    have h2 : f L ≤ 9 := Nat.lt_succ_iff.1 (hf L (by omega))
    have h3 : f L * 10 ^ L ≤ 9 * 10 ^ L := Nat.mul_le_mul_right _ h2
    omega

lemma dig_sum_range {L : ℕ} {f : ℕ → ℕ} (hf : ∀ k < L, f k < 10) (j : ℕ) :
    dig (∑ k ∈ Finset.range L, f k * 10 ^ k) j = if j < L then f j else 0 := by
  split_ifs with hj
  · rw [dig_eq_div_mod]
    have hsplit : ∑ k ∈ Finset.range L, f k * 10 ^ k =
        (∑ k ∈ Finset.range j, f k * 10 ^ k) + f j * 10 ^ j +
        (∑ k ∈ Finset.Ico (j + 1) L, f k * 10 ^ (k - (j + 1))) * 10 ^ (j + 1) := by
      have h1 : ∑ k ∈ Finset.range L, f k * 10 ^ k =
          (∑ k ∈ Finset.range (j + 1), f k * 10 ^ k) +
          ∑ k ∈ Finset.Ico (j + 1) L, f k * 10 ^ k := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ L)]
      rw [h1, Finset.sum_range_succ, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk.1]
    rw [hsplit]
    set low := ∑ k ∈ Finset.range j, f k * 10 ^ k
    set high := ∑ k ∈ Finset.Ico (j + 1) L, f k * 10 ^ (k - (j + 1))
    have hlow : low < 10 ^ j := sum_digits_lt_pow (fun k hk => hf k (by omega))
    have hrew : low + f j * 10 ^ j + high * 10 ^ (j + 1) =
        low + 10 ^ j * (f j + 10 * high) := by
      rw [pow_succ']
      ring
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j hj)]
  · apply dig_eq_zero_of_lt
    calc ∑ k ∈ Finset.range L, f k * 10 ^ k
        < 10 ^ L := sum_digits_lt_pow hf
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by omega) (by omega)

lemma lunarDigit_lt_ten (r s k : ℕ) : lunarDigit r s k < 10 := by
  unfold lunarDigit
  have : (Finset.range (k + 1)).sup (fun i => min (dig r i) (dig s (k - i))) ≤ 9 := by
    apply Finset.sup_le
    intro i _
    have := dig_lt_ten r i
    omega
  change (Finset.range (k + 1)).sup (fun i => min (dig r i) (dig s (k - i))) < 10
  omega

lemma lunarDigit_eq_zero_of_gt {r s k : ℕ} (hk : Nat.log 10 r + Nat.log 10 s < k) :
    lunarDigit r s k = 0 := by
  unfold lunarDigit
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hir : Nat.log 10 r < i
  · have hr : r < 10 ^ i := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) r)
      (Nat.pow_le_pow_right (by omega) hir)
    have h0 : dig r i = 0 := dig_eq_zero_of_lt hr
    change min (dig r i) (dig s (k - i)) ≤ 0
    omega
  · have his : Nat.log 10 s < k - i := by omega
    have hs : s < 10 ^ (k - i) := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) s)
      (Nat.pow_le_pow_right (by omega) his)
    have h0 : dig s (k - i) = 0 := dig_eq_zero_of_lt hs
    change min (dig r i) (dig s (k - i)) ≤ 0
    omega

lemma dig_lunarMul (r s k : ℕ) : dig (lunarMul r s) k = lunarDigit r s k := by
  unfold lunarMul
  rw [dig_sum_range (fun j _ => lunarDigit_lt_ten r s j)]
  split_ifs with hk
  · rfl
  · symm
    exact lunarDigit_eq_zero_of_gt (by omega)

lemma lunarDigit_comm (r s k : ℕ) : lunarDigit r s k = lunarDigit s r k := by
  unfold lunarDigit
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [Finset.mem_range] at hi
    calc min ((Nat.digits 10 r).getD i 0) ((Nat.digits 10 s).getD (k - i) 0)
        = min ((Nat.digits 10 s).getD (k - i) 0) ((Nat.digits 10 r).getD (k - (k - i)) 0) := by
          rw [Nat.sub_sub_self (by omega), min_comm]
      _ ≤ _ := Finset.le_sup (f := fun j => min ((Nat.digits 10 s).getD j 0) ((Nat.digits 10 r).getD (k - j) 0))
          (Finset.mem_range.2 (by omega))
  · apply Finset.sup_le
    intro i hi
    rw [Finset.mem_range] at hi
    calc min ((Nat.digits 10 s).getD i 0) ((Nat.digits 10 r).getD (k - i) 0)
        = min ((Nat.digits 10 r).getD (k - i) 0) ((Nat.digits 10 s).getD (k - (k - i)) 0) := by
          rw [Nat.sub_sub_self (by omega), min_comm]
      _ ≤ _ := Finset.le_sup (f := fun j => min ((Nat.digits 10 r).getD j 0) ((Nat.digits 10 s).getD (k - j) 0))
          (Finset.mem_range.2 (by omega))

lemma lunarMul_comm (r s : ℕ) : lunarMul r s = lunarMul s r := by
  apply eq_of_dig_eq
  intro k
  rw [dig_lunarMul, dig_lunarMul, lunarDigit_comm]

lemma lunarMul_zero_left (s : ℕ) : lunarMul 0 s = 0 := by
  apply eq_of_dig_eq
  intro k
  rw [dig_lunarMul]
  have hd0 : dig 0 k = 0 := by simp [dig_eq_div_mod]
  rw [hd0]
  unfold lunarDigit
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i _
  simp

lemma dig_ninety (j : ℕ) : dig 90 j = if j = 1 then 9 else 0 := by
  rw [dig_eq_div_mod]
  match j with
  | 0 => norm_num
  | 1 => norm_num
  | j + 2 =>
    have h : 90 < 10 ^ (j + 2) := by
      have : 10 ^ 2 ≤ 10 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.div_eq_of_lt h]
    simp

lemma dig_ten_mul (m k : ℕ) : dig (10 * m) k = if k = 0 then 0 else dig m (k - 1) := by
  cases k with
  | zero =>
    simp [dig_eq_div_mod]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [dig_eq_div_mod, dig_eq_div_mod, pow_succ', Nat.mul_div_mul_left _ _ (by omega)]

lemma lunarMul_ninety (m : ℕ) : lunarMul m 90 = 10 * m := by
  apply eq_of_dig_eq
  intro k
  rw [dig_lunarMul, dig_ten_mul]
  change (Finset.range (k + 1)).sup (fun i => min (dig m i) (dig 90 (k - i))) = _
  cases k with
  | zero =>
    simp [dig_ninety]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      rw [dig_ninety]
      split_ifs with h
      · have hik : i = k := by omega
        subst hik
        exact min_le_left _ _
      · simp
    · calc dig m k = min (dig m k) (dig 90 (k + 1 - k)) := by
            rw [Nat.add_sub_cancel_left, dig_ninety]
            simp only [↓reduceIte]
            have := dig_lt_ten m k
            omega
        _ ≤ _ := Finset.le_sup (f := fun i => min (dig m i) (dig 90 (k + 1 - i)))
            (Finset.mem_range.2 (by omega))

lemma not_isLunarPrime_zero : ¬ IsLunarPrime 0 := by
  intro h
  have h0 := h.2.2 0 (by simp) 0 (by simp) (lunarMul_zero_left 0)
  omega

lemma not_isLunarPrime_ten_mul {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≠ 9) :
    ¬ IsLunarPrime (10 * m) := by
  intro h
  have hr : m ∈ Finset.range (10 * (10 * m) + 1) := Finset.mem_range.2 (by omega)
  have hs : 90 ∈ Finset.range (10 * (10 * m) + 1) := Finset.mem_range.2 (by omega)
  have hres := h.2.2 m hr 90 hs (lunarMul_ninety m)
  omega

lemma a_le_upper (n : ℕ) : a n ≤ n + 1 - n / 10 := by
  unfold a
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (p := IsLunarPrime)
  rw [Finset.card_range] at hsum
  have hnon : n / 10 ≤ ((Finset.range (n + 1)).filter (fun x => ¬ IsLunarPrime x)).card := by
    let S := ((Finset.range (n / 10 + 1)).erase 9).image (fun m => 10 * m)
    have hsub : S ⊆ (Finset.range (n + 1)).filter (fun x => ¬ IsLunarPrime x) := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨m, hm, rfl⟩
      rw [Finset.mem_erase, Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa using not_isLunarPrime_zero
      · exact not_isLunarPrime_ten_mul (Nat.pos_of_ne_zero hm0) hm.1
    have hcardS : S.card = ((Finset.range (n / 10 + 1)).erase 9).card :=
      Finset.card_image_of_injective _ (fun x y h => by omega)
    have herase : n / 10 ≤ ((Finset.range (n / 10 + 1)).erase 9).card := by
      have := Finset.pred_card_le_card_erase (s := Finset.range (n / 10 + 1)) (a := 9)
      rw [Finset.card_range] at this
      omega
    exact le_trans herase (hcardS ▸ Finset.card_le_card hsub)
  omega

/-! ### Section 2: Combinatorial Toolkit -/

lemma greedy_coloring {α : Type*} [DecidableEq α] (V : Finset α)
    (adj : α → α → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v)
    (hsym : ∀ u v, adj u v → adj v u)
    (D : ℕ) (hdeg : ∀ v ∈ V, (V.filter (fun u => adj v u)).card ≤ D) :
    ∃ c : α → Fin (D + 1), ∀ u ∈ V, ∀ v ∈ V, adj u v → c u ≠ c v := by
  induction V using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | @insert v₀ V hv₀ ih =>
    have hdeg' : ∀ v ∈ V, (V.filter (fun u => adj v u)).card ≤ D := fun v hv => by
      calc (V.filter (fun u => adj v u)).card
          ≤ ((insert v₀ V).filter (fun u => adj v u)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
        _ ≤ D := hdeg v (Finset.mem_insert_of_mem hv)
    rcases ih hdeg' with ⟨c, hc⟩
    let used := (V.filter (fun u => adj v₀ u)).image c
    have hused : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc used.card ≤ (V.filter (fun u => adj v₀ u)).card := Finset.card_image_le
        _ ≤ ((insert v₀ V).filter (fun u => adj v₀ u)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
        _ ≤ D := hdeg v₀ (Finset.mem_insert_self _ _)
        _ < D + 1 := Nat.lt_succ_self D
    have hne : ((Finset.univ : Finset (Fin (D + 1))) \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have := Finset.sdiff_eq_empty_iff_subset.1 hempty
      have := Finset.card_le_card this
      omega
    rcases hne with ⟨k, hk⟩
    rw [Finset.mem_sdiff] at hk
    refine ⟨Function.update c v₀ k, ?_⟩
    intro u hu v hv hadj
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd hadj (hirr _)
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hv₀ hv)]
      intro hEq
      apply hk.2
      exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, hadj⟩, hEq.symm⟩
    · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hv₀ hu)]
      intro hEq
      apply hk.2
      exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, hsym _ _ hadj⟩, hEq⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hv₀ hu),
          Function.update_of_ne (by rintro rfl; exact hv₀ hv)]
      exact hc u hu v hv hadj

lemma pigeonhole_coloring {α : Type*} [DecidableEq α] {m : ℕ} (hm : 0 < m)
    (X : Finset α) (c : α → Fin m) :
    ∃ k : Fin m, X.card ≤ m * (X.filter (fun x => c x = k)).card := by
  have hsum : X.card = ∑ k : Fin m, (X.filter (fun x => c x = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  by_contra h
  push Not at h
  have hlt : ∑ k : Fin m, m * (X.filter (fun x => c x = k)).card <
      ∑ _k : Fin m, X.card := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    · intro k _
      exact h k
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

def extendZero {ℓ : ℕ} {U : Finset (Fin ℓ)} (f : U → Fin 10) (i : Fin ℓ) : Fin 10 :=
  if h : i ∈ U then f ⟨i, h⟩ else 0

lemma sum_prod_disjoint_blocks_aux {ℓ : ℕ} (ℬ : Finset (Finset (Fin ℓ))) :
    ∀ (U : Finset (Fin ℓ)),
      (∀ B ∈ ℬ, B ⊆ U) →
      (ℬ : Set (Finset (Fin ℓ))).PairwiseDisjoint id →
      ∀ (w : ∀ B : Finset (Fin ℓ), (B → Fin 10) → ℝ),
      ∑ f : U → Fin 10, ∏ B ∈ ℬ, w B (fun u : B => extendZero f u.1) =
        (10 : ℝ) ^ (U.card - (ℬ.biUnion id).card) * ∏ B ∈ ℬ, ∑ g : B → Fin 10, w B g := by
  classical
  induction ℬ using Finset.induction_on with
  | empty =>
    intro U _ _ w
    simp [Fintype.card_pi]
  | @insert B₀ ℬ hB₀ ih =>
    intro U hsub hdisj w
    have hB₀U : B₀ ⊆ U := hsub B₀ (Finset.mem_insert_self _ _)
    have hdisj_B₀ : ∀ B ∈ ℬ, Disjoint B₀ B := fun B hB =>
      hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hB) (by rintro rfl; exact hB₀ hB)
    have hsub' : ∀ B ∈ ℬ, B ⊆ U \ B₀ := by
      intro B hB x hx
      rw [Finset.mem_sdiff]
      exact ⟨hsub B (Finset.mem_insert_of_mem hB) hx,
        Finset.disjoint_right.1 (hdisj_B₀ B hB) hx⟩
    have hdisj' : (ℬ : Set (Finset (Fin ℓ))).PairwiseDisjoint id :=
      hdisj.subset (by intro B hB; exact Finset.mem_insert_of_mem hB)
    let e : (U → Fin 10) ≃ (B₀ → Fin 10) × ((U \ B₀ : Finset (Fin ℓ)) → Fin 10) :=
      { toFun := fun f =>
          (fun u => f ⟨u.1, hB₀U u.2⟩,
           fun u => f ⟨u.1, (Finset.mem_sdiff.1 u.2).1⟩)
        invFun := fun p u =>
          if h : u.1 ∈ B₀ then p.1 ⟨u.1, h⟩
          else p.2 ⟨u.1, Finset.mem_sdiff.2 ⟨u.2, h⟩⟩
        left_inv := fun f => by
          ext ⟨i, hi⟩
          by_cases h : i ∈ B₀ <;> simp [h]
        right_inv := fun p => by
          ext ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ B₀ := (Finset.mem_sdiff.1 hi).2
            simp [hni] }
    rw [Fintype.sum_equiv e _ (fun p =>
      w B₀ p.1 * ∏ B ∈ ℬ, w B (fun u : B => extendZero p.2 u.1))]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, ih (U \ B₀) hsub' hdisj' w, Finset.prod_insert hB₀]
      have hcard_biUnion : ((insert B₀ ℬ).biUnion id).card = B₀.card + (ℬ.biUnion id).card := by
        rw [Finset.biUnion_insert]
        exact Finset.card_union_of_disjoint ((Finset.disjoint_biUnion_right _ _ _).2 hdisj_B₀)
      have hcard_sdiff : (U \ B₀).card = U.card - B₀.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hB₀U]
      rw [hcard_biUnion, hcard_sdiff, Nat.sub_sub]
      ring
    · intro f
      rw [Finset.prod_insert hB₀]
      congr 1
      · congr 1
        ext ⟨i, hi⟩
        simp [e, extendZero, hB₀U hi]
      · apply Finset.prod_congr rfl
        intro B hB
        congr 1
        ext ⟨i, hi⟩
        have hiU' : i ∈ U \ B₀ := hsub' B hB hi
        have hiU : i ∈ U := (Finset.mem_sdiff.1 hiU').1
        simp [e, extendZero, hiU, hiU']

lemma sum_prod_disjoint_blocks {ℓ : ℕ} (ℬ : Finset (Finset (Fin ℓ)))
    (hdisj : (ℬ : Set (Finset (Fin ℓ))).PairwiseDisjoint id)
    (w : ∀ B : Finset (Fin ℓ), (B → Fin 10) → ℝ) :
    ∑ f : Fin ℓ → Fin 10, ∏ B ∈ ℬ, w B (fun u : B => f u.1) =
      (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * ∏ B ∈ ℬ, ∑ g : B → Fin 10, w B g := by
  let e : (Fin ℓ → Fin 10) ≃ (↥(Finset.univ : Finset (Fin ℓ)) → Fin 10) :=
    { toFun := fun f u => f u.1
      invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun f => ∏ B ∈ ℬ, w B (fun u : B => extendZero f u.1))]
  · have h := sum_prod_disjoint_blocks_aux ℬ Finset.univ (fun _ _ => Finset.subset_univ _) hdisj w
    simpa using h
  · intro f
    apply Finset.prod_congr rfl
    intro B _
    congr 1
    ext ⟨i, hi⟩
    simp [e, extendZero]

lemma card_filter_disjoint_good {ℓ : ℕ} (ℬ : Finset (Finset (Fin ℓ)))
    (hdisj : (ℬ : Set (Finset (Fin ℓ))).PairwiseDisjoint id)
    (Good : ∀ B : Finset (Fin ℓ), (B → Fin 10) → Prop)
    [∀ B, DecidablePred (Good B)]
    {p : ℝ} (_hp : 0 ≤ p)
    (hgood : ∀ B ∈ ℬ, ((Finset.univ.filter (Good B)).card : ℝ) ≤ p * (10 : ℝ) ^ B.card) :
    (((Finset.univ : Finset (Fin ℓ → Fin 10)).filter
      (fun f => ∀ B ∈ ℬ, Good B (fun u : B => f u.1))).card : ℝ) ≤
      (10 : ℝ) ^ ℓ * p ^ ℬ.card := by
  let w : ∀ B : Finset (Fin ℓ), (B → Fin 10) → ℝ :=
    fun B g => if Good B g then 1 else 0
  have hlhs : (((Finset.univ : Finset (Fin ℓ → Fin 10)).filter
      (fun f => ∀ B ∈ ℬ, Good B (fun u : B => f u.1))).card : ℝ) =
      ∑ f : Fin ℓ → Fin 10, ∏ B ∈ ℬ, w B (fun u : B => f u.1) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : ∀ B ∈ ℬ, Good B (fun u : B => f u.1)
    · rw [if_pos hf, Nat.cast_one]
      symm
      exact Finset.prod_eq_one (fun B hB => by simp [w, hf B hB])
    · rw [if_neg hf, Nat.cast_zero]
      push Not at hf
      rcases hf with ⟨B, hB, hng⟩
      symm
      exact Finset.prod_eq_zero hB (by simp [w, hng])
  rw [hlhs, sum_prod_disjoint_blocks ℬ hdisj w]
  have hprod : ∏ B ∈ ℬ, ∑ g : B → Fin 10, w B g ≤ ∏ B ∈ ℬ, (p * (10 : ℝ) ^ B.card) := by
    apply Finset.prod_le_prod
    · intro B _
      apply Finset.sum_nonneg
      intro g _
      dsimp [w]
      split_ifs <;> positivity
    · intro B hB
      have : ∑ g : B → Fin 10, w B g = ((Finset.univ.filter (Good B)).card : ℝ) := by
        simp [w, Finset.sum_boole]
      rw [this]
      exact hgood B hB
  have hsum_card : ∑ B ∈ ℬ, B.card = (ℬ.biUnion id).card := by
    rw [Finset.card_biUnion (fun B₁ hB₁ B₂ hB₂ hne => hdisj hB₁ hB₂ hne)]
    rfl
  have hle_ell : (ℬ.biUnion id).card ≤ ℓ := by
    calc (ℬ.biUnion id).card ≤ (Finset.univ : Finset (Fin ℓ)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = ℓ := by simp
  calc (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * ∏ B ∈ ℬ, ∑ g : B → Fin 10, w B g
      ≤ (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * ∏ B ∈ ℬ, (p * (10 : ℝ) ^ B.card) := by
        gcongr
    _ = (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * (p ^ ℬ.card * (10 : ℝ) ^ (∑ B ∈ ℬ, B.card)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    _ = (10 : ℝ) ^ ℓ * p ^ ℬ.card := by
        rw [hsum_card]
        have : (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * (10 : ℝ) ^ (ℬ.biUnion id).card = (10 : ℝ) ^ ℓ := by
          rw [← pow_add, Nat.sub_add_cancel hle_ell]
        calc (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * (p ^ ℬ.card * (10 : ℝ) ^ (ℬ.biUnion id).card)
            = ((10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * (10 : ℝ) ^ (ℬ.biUnion id).card) * p ^ ℬ.card := by ring
          _ = (10 : ℝ) ^ ℓ * p ^ ℬ.card := by rw [this]

lemma exp_markov_disjoint_blocks {ℓ : ℕ} (ℬ : Finset (Finset (Fin ℓ)))
    (hdisj : (ℬ : Set (Finset (Fin ℓ))).PairwiseDisjoint id)
    (hcard4 : ∀ B ∈ ℬ, B.card = 4) (m : ℕ) :
    (((Finset.univ : Finset (Fin ℓ → Fin 10)).filter
      (fun f => m ≤ (ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card)).card : ℝ) *
      (2 : ℝ) ^ m ≤
      (10 : ℝ) ^ ℓ * (10001 / 10000 : ℝ) ^ ℬ.card := by
  let w : ∀ B : Finset (Fin ℓ), (B → Fin 10) → ℝ :=
    fun B g => if (∀ u : B, (g u).val = 9) then 2 else 1
  have hid : ∑ f : Fin ℓ → Fin 10,
      (2 : ℝ) ^ ((ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card) =
      ∑ f : Fin ℓ → Fin 10, ∏ B ∈ ℬ, w B (fun u : B => f u.1) := by
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.prod_filter_mul_prod_filter_not ℬ (fun B => ∀ u ∈ B, (f u).val = 9)]
    have h1 : ∏ B ∈ ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9), w B (fun u : B => f u.1) =
        (2 : ℝ) ^ ((ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card) := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro B hB
      rw [Finset.mem_filter] at hB
      dsimp [w]
      rw [if_pos (fun u : B => hB.2 u.1 u.2)]
    have h2 : ∏ B ∈ ℬ.filter (fun B => ¬ ∀ u ∈ B, (f u).val = 9), w B (fun u : B => f u.1) = 1 := by
      apply Finset.prod_eq_one
      intro B hB
      rw [Finset.mem_filter] at hB
      dsimp [w]
      rw [if_neg (fun h => hB.2 (fun u hu => h ⟨u, hu⟩))]
    rw [h1, h2, mul_one]
  have hmarkov : (((Finset.univ : Finset (Fin ℓ → Fin 10)).filter
      (fun f => m ≤ (ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card)).card : ℝ) *
      (2 : ℝ) ^ m ≤
      ∑ f : Fin ℓ → Fin 10,
        (2 : ℝ) ^ ((ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card) := by
    calc (((Finset.univ : Finset (Fin ℓ → Fin 10)).filter
          (fun f => m ≤ (ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card)).card : ℝ) *
          (2 : ℝ) ^ m
        = ∑ _f ∈ (Finset.univ : Finset (Fin ℓ → Fin 10)).filter
            (fun f => m ≤ (ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card), (2 : ℝ) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ (Finset.univ : Finset (Fin ℓ → Fin 10)).filter
            (fun f => m ≤ (ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card),
            (2 : ℝ) ^ ((ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card) := by
          apply Finset.sum_le_sum
          intro f hf
          rw [Finset.mem_filter] at hf
          exact pow_le_pow_right₀ (by norm_num) hf.2
      _ ≤ ∑ f : Fin ℓ → Fin 10,
            (2 : ℝ) ^ ((ℬ.filter (fun B => ∀ u ∈ B, (f u).val = 9)).card) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro f
          positivity
  refine le_trans hmarkov ?_
  rw [hid, sum_prod_disjoint_blocks ℬ hdisj w]
  have hblock : ∀ B ∈ ℬ, ∑ g : B → Fin 10, w B g = (10 : ℝ) ^ B.card * (10001 / 10000 : ℝ) := by
    intro B hB
    have hsplit : ∀ g : B → Fin 10, w B g = 1 + if g = (fun _ => (9 : Fin 10)) then 1 else 0 := by
      intro g
      dsimp [w]
      have hiff : (∀ u : B, (g u).val = 9) ↔ g = (fun _ => (9 : Fin 10)) := by
        constructor
        · intro h; ext u; exact h u
        · rintro rfl u; rfl
      by_cases h : ∀ u : B, (g u).val = 9
      · rw [if_pos h, if_pos (hiff.1 h)]; norm_num
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; norm_num
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Fintype.card_coe, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcard4 B hB]
    norm_num
  rw [Finset.prod_congr rfl hblock, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const]
  have hsum_card : ∑ B ∈ ℬ, B.card = (ℬ.biUnion id).card := by
    rw [Finset.card_biUnion (fun B₁ hB₁ B₂ hB₂ hne => hdisj hB₁ hB₂ hne)]
    rfl
  have hle_ell : (ℬ.biUnion id).card ≤ ℓ := by
    calc (ℬ.biUnion id).card ≤ (Finset.univ : Finset (Fin ℓ)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = ℓ := by simp
  rw [hsum_card]
  have : (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * (10 : ℝ) ^ (ℬ.biUnion id).card = (10 : ℝ) ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hle_ell]
  exact le_of_eq (by
    calc (10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * ((10 : ℝ) ^ (ℬ.biUnion id).card * (10001 / 10000 : ℝ) ^ ℬ.card)
        = ((10 : ℝ) ^ (ℓ - (ℬ.biUnion id).card) * (10 : ℝ) ^ (ℬ.biUnion id).card) * (10001 / 10000 : ℝ) ^ ℬ.card := by ring
      _ = (10 : ℝ) ^ ℓ * (10001 / 10000 : ℝ) ^ ℬ.card := by rw [this])

/-! ### Section 3: The Five Bad Sets and Cardinality Bounds -/

def toDigitsFin (ℓ n : ℕ) : Fin ℓ → Fin 10 :=
  fun t => ⟨dig n t.val, dig_lt_ten n t.val⟩

lemma toDigitsFin_injOn {ℓ m n : ℕ} (hm : m < 10 ^ ℓ) (hn : n < 10 ^ ℓ)
    (heq : toDigitsFin ℓ m = toDigitsFin ℓ n) : m = n := by
  apply eq_of_dig_eq
  intro k
  by_cases hk : k < ℓ
  · exact congrArg (fun f => (f ⟨k, hk⟩).val) heq
  · rw [dig_eq_zero_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))),
        dig_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))]

/-! #### Case 0: No 9 digits -/

def Bad0 (ℓ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  Finset.univ.filter (fun f => ∀ t : Fin ℓ, (f t).val ≠ 9)

lemma card_Bad0 (ℓ : ℕ) : ((Bad0 ℓ).card : ℝ) ≤ (10 : ℝ) ^ ℓ * (9 / 10 : ℝ) ^ ℓ := by
  have hcard : (Bad0 ℓ).card ≤ 9 ^ ℓ := by
    let φ : (Fin ℓ → Fin 10) → (Fin ℓ → Fin 9) := fun f t =>
      if h : (f t).val < 9 then ⟨(f t).val, h⟩ else ⟨0, by decide⟩
    have hinj : Set.InjOn φ (Bad0 ℓ : Set (Fin ℓ → Fin 10)) := by
      intro f hf g hg hfg
      rw [Finset.mem_coe, Bad0, Finset.mem_filter] at hf hg
      ext t
      have hft : (f t).val < 9 := by have := (f t).isLt; have := hf.2 t; omega
      have hgt : (g t).val < 9 := by have := (g t).isLt; have := hg.2 t; omega
      have := congrArg (fun h => (h t).val) hfg
      simpa [φ, hft, hgt] using this
    calc (Bad0 ℓ).card = ((Bad0 ℓ).image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin ℓ → Fin 9)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 9 ^ ℓ := by simp [Fintype.card_pi]
  have hr : ((Bad0 ℓ).card : ℝ) ≤ (9 : ℝ) ^ ℓ := by exact_mod_cast hcard
  calc ((Bad0 ℓ).card : ℝ) ≤ (9 : ℝ) ^ ℓ := hr
    _ = (10 : ℝ) ^ ℓ * (9 / 10 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num

/-! #### Case 1: One 9-digit in a factor -/

def Bad1Pos (ℓ d : ℕ) : Finset (Fin ℓ → Fin 10) :=
  Finset.univ.filter (fun f => ∀ t : Fin ℓ,
    if h : t.val + d < ℓ then ¬ ((f t).val = 9 ∧ (f ⟨t.val + d, h⟩).val = 0)
    else (f t).val ≠ 9)

def Bad1Neg (ℓ d : ℕ) : Finset (Fin ℓ → Fin 10) :=
  Finset.univ.filter (fun f => ∀ t : Fin ℓ,
    if h : d ≤ t.val then ¬ ((f t).val = 9 ∧ (f ⟨t.val - d, by omega⟩).val = 0)
    else (f t).val ≠ 9)

def Bad1 (ℓ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  (Finset.Ico 1 ℓ).biUnion (fun d => Bad1Pos ℓ d ∪ Bad1Neg ℓ d)

def block1 (ℓ d : ℕ) (t : Fin ℓ) : Finset (Fin ℓ) :=
  if h : t.val + d < ℓ then {t, ⟨t.val + d, h⟩} else {t}

lemma self_mem_block1 {ℓ d : ℕ} (t : Fin ℓ) : t ∈ block1 ℓ d t := by
  unfold block1
  split_ifs <;> simp

lemma card_Bad1Neg_eq (ℓ d : ℕ) : (Bad1Neg ℓ d).card = (Bad1Pos ℓ d).card := by
  let rev : (Fin ℓ → Fin 10) → (Fin ℓ → Fin 10) := fun f t => f ⟨ℓ - 1 - t.val, by omega⟩
  have hinv : ∀ f, rev (rev f) = f := by
    intro f; ext t
    have : ℓ - 1 - (ℓ - 1 - t.val) = t.val := by omega
    simp [rev, this]
  apply Finset.card_bij (fun f _ => rev f)
  · intro f hf
    rw [Bad1Neg, Finset.mem_filter] at hf
    rw [Bad1Pos, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun t => ?_⟩
    have ht := hf.2 ⟨ℓ - 1 - t.val, by omega⟩
    dsimp only at ht
    by_cases h : t.val + d < ℓ
    · rw [dif_pos h]
      have h' : d ≤ ℓ - 1 - t.val := by omega
      rw [dif_pos h'] at ht
      have hsub : ℓ - 1 - t.val - d = ℓ - 1 - (t.val + d) := by omega
      simpa [rev, hsub] using ht
    · rw [dif_neg h]
      have h' : ¬ d ≤ ℓ - 1 - t.val := by omega
      rw [dif_neg h'] at ht
      simpa [rev] using ht
  · intro f₁ _ f₂ _ h
    have := congrArg rev h
    simpa [hinv] using this
  · intro g hg
    refine ⟨rev g, ?_, hinv g⟩
    rw [Bad1Pos, Finset.mem_filter] at hg
    rw [Bad1Neg, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun t => ?_⟩
    have ht := hg.2 ⟨ℓ - 1 - t.val, by omega⟩
    dsimp only at ht
    by_cases h : d ≤ t.val
    · rw [dif_pos h]
      have h' : ℓ - 1 - t.val + d < ℓ := by omega
      rw [dif_pos h'] at ht
      have hsub2 : ℓ - 1 - t.val + d = ℓ - 1 - (t.val - d) := by omega
      simpa [rev, hsub2] using ht
    · rw [dif_neg h]
      have h' : ¬ (ℓ - 1 - t.val + d < ℓ) := by omega
      rw [dif_neg h'] at ht
      have hsub1 : ℓ - 1 - (ℓ - 1 - t.val) = t.val := by omega
      simpa [rev, hsub1] using ht

lemma card_Bad1Pos {ℓ d : ℕ} (hd1 : 1 ≤ d) :
    ((Bad1Pos ℓ d).card : ℝ) ≤ (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3) := by
  classical
  let adj : Fin ℓ → Fin ℓ → Prop := fun t u => t ≠ u ∧ ¬ Disjoint (block1 ℓ d t) (block1 ℓ d u)
  have hdeg : ∀ t ∈ (Finset.univ : Finset (Fin ℓ)),
      ((Finset.univ : Finset (Fin ℓ)).filter (fun u => adj t u)).card ≤ 2 := by
    intro t _
    let S₁ : Finset (Fin ℓ) := if h : t.val + d < ℓ then {⟨t.val + d, h⟩} else ∅
    let S₂ : Finset (Fin ℓ) := if h : d ≤ t.val then {⟨t.val - d, by omega⟩} else ∅
    have hsub : (Finset.univ.filter (fun u => adj t u)) ⊆ S₁ ∪ S₂ := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rcases hu.2 with ⟨hne, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwt, hwu⟩
      have hwt' : w.val = t.val ∨ w.val = t.val + d := by
        unfold block1 at hwt
        split_ifs at hwt <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
        · rcases hwt with rfl | rfl <;> simp
        · subst hwt; left; rfl
      have hwu' : w.val = u.val ∨ w.val = u.val + d := by
        unfold block1 at hwu
        split_ifs at hwu <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hwu
        · rcases hwu with rfl | rfl <;> simp
        · subst hwu; left; rfl
      have hne' : t.val ≠ u.val := fun h => hne (Fin.ext h)
      have ht_lt := t.isLt
      have hu_lt := u.isLt
      rw [Finset.mem_union]
      rcases hwt' with h1 | h1 <;> rcases hwu' with h2 | h2
      · omega
      · right
        have hd_le : d ≤ t.val := by omega
        have hu_eq : u = ⟨t.val - d, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [S₂, hd_le, hu_eq]
      · left
        have hlt : t.val + d < ℓ := by omega
        have hu_eq : u = ⟨t.val + d, hlt⟩ := Fin.ext (by dsimp; omega)
        simp [S₁, hlt, hu_eq]
      · omega
    have h1 : S₁.card ≤ 1 := by dsimp [S₁]; split_ifs <;> simp
    have h2 : S₂.card ≤ 1 := by dsimp [S₂]; split_ifs <;> simp
    calc (Finset.univ.filter (fun u => adj t u)).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  rcases greedy_coloring Finset.univ adj (fun _ h => h.1 rfl)
      (fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩) 2 hdeg with ⟨c, hc⟩
  rcases pigeonhole_coloring (by omega : 0 < 3) (Finset.univ : Finset (Fin ℓ)) c with ⟨k, hk⟩
  rw [Finset.card_univ, Fintype.card_fin] at hk
  set I := (Finset.univ : Finset (Fin ℓ)).filter (fun t => c t = k)
  have hIcard : ℓ / 3 ≤ I.card := by omega
  have hIdisj : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≠ t₂ → Disjoint (block1 ℓ d t₁) (block1 ℓ d t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    by_contra hnd
    have h1 := (Finset.mem_filter.1 ht₁).2
    have h2 := (Finset.mem_filter.1 ht₂).2
    exact hc t₁ (Finset.mem_univ _) t₂ (Finset.mem_univ _) ⟨hne, hnd⟩ (h1.trans h2.symm)
  have hIinj : Set.InjOn (block1 ℓ d) (I : Set (Fin ℓ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    have hdis := hIdisj t₁ ht₁ t₂ ht₂ hne
    have hmem : t₁ ∈ block1 ℓ d t₂ := heq ▸ self_mem_block1 t₁
    exact Finset.disjoint_left.1 hdis (self_mem_block1 t₁) hmem
  set ℬ := I.image (block1 ℓ d)
  have hℬcard : ℓ / 3 ≤ ℬ.card := by
    rw [Finset.card_image_of_injOn hIinj]
    exact hIcard
  have hℬdisj : (ℬ : Set (Finset (Fin ℓ))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.1 hB₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.1 hB₂ with ⟨t₂, ht₂, rfl⟩
    exact hIdisj t₁ ht₁ t₂ ht₂ (fun h => hne (by rw [h]))
  let Good : ∀ B : Finset (Fin ℓ), (B → Fin 10) → Prop := fun B g =>
    ∀ t ∈ I, ∀ hB : block1 ℓ d t = B,
      if h : t.val + d < ℓ then
        ¬ ((g ⟨t, hB ▸ self_mem_block1 t⟩).val = 9 ∧
           (g ⟨⟨t.val + d, h⟩, hB ▸ by simp [block1, h]⟩).val = 0)
      else (g ⟨t, hB ▸ self_mem_block1 t⟩).val ≠ 9
  have hsub_bad : Bad1Pos ℓ d ⊆
      (Finset.univ : Finset (Fin ℓ → Fin 10)).filter
        (fun f => ∀ B ∈ ℬ, Good B (fun u : B => f u.1)) := by
    intro f hf
    rw [Bad1Pos, Finset.mem_filter] at hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun B _ t _ _ => hf.2 t⟩
  have hgood_bound : ∀ B ∈ ℬ,
      ((Finset.univ.filter (Good B)).card : ℝ) ≤ (99 / 100 : ℝ) * (10 : ℝ) ^ B.card := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨t₀, ht₀, rfl⟩
    by_cases h : t₀.val + d < ℓ
    · let t₁ : Fin ℓ := ⟨t₀.val + d, h⟩
      have hne : t₀ ≠ t₁ := by intro heq; have := congrArg Fin.val heq; dsimp [t₁] at this; omega
      have hcardB : (block1 ℓ d t₀).card = 2 := by
        rw [block1, dif_pos h]
        exact Finset.card_pair hne
      let g₀ : block1 ℓ d t₀ → Fin 10 := fun u =>
        if u.1 = t₀ then ⟨9, by decide⟩ else ⟨0, by decide⟩
      have hng₀ : ¬ Good (block1 ℓ d t₀) g₀ := by
        intro hG
        have hG' := hG t₀ ht₀ rfl
        rw [dif_pos h] at hG'
        apply hG'
        refine ⟨by simp [g₀], ?_⟩
        have hne' : (⟨t₀.val + d, h⟩ : Fin ℓ) ≠ t₀ := hne.symm
        dsimp only [g₀]
        rw [if_neg hne']
      have hfilt_sub : Finset.univ.filter (Good (block1 ℓ d t₀)) ⊆ Finset.univ.erase g₀ := by
        intro g hg
        rw [Finset.mem_filter] at hg
        rw [Finset.mem_erase]
        exact ⟨fun heq => hng₀ (heq ▸ hg.2), Finset.mem_univ _⟩
      have hle : (Finset.univ.filter (Good (block1 ℓ d t₀))).card ≤ 99 := by
        calc (Finset.univ.filter (Good (block1 ℓ d t₀))).card
            ≤ (Finset.univ.erase g₀).card := Finset.card_le_card hfilt_sub
          _ = Fintype.card (block1 ℓ d t₀ → Fin 10) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          _ = 99 := by simp [Fintype.card_pi, hcardB]
      rw [hcardB]
      have hle' : ((Finset.univ.filter (Good (block1 ℓ d t₀))).card : ℝ) ≤ 99 := by
        exact_mod_cast hle
      linarith
    · have hcardB : (block1 ℓ d t₀).card = 1 := by simp [block1, h]
      let g₀ : block1 ℓ d t₀ → Fin 10 := fun _ => ⟨9, by decide⟩
      have hng₀ : ¬ Good (block1 ℓ d t₀) g₀ := by
        intro hG
        have hG' := hG t₀ ht₀ rfl
        rw [dif_neg h] at hG'
        exact hG' rfl
      have hfilt_sub : Finset.univ.filter (Good (block1 ℓ d t₀)) ⊆ Finset.univ.erase g₀ := by
        intro g hg
        rw [Finset.mem_filter] at hg
        rw [Finset.mem_erase]
        exact ⟨fun heq => hng₀ (heq ▸ hg.2), Finset.mem_univ _⟩
      have hle : (Finset.univ.filter (Good (block1 ℓ d t₀))).card ≤ 9 := by
        calc (Finset.univ.filter (Good (block1 ℓ d t₀))).card
            ≤ (Finset.univ.erase g₀).card := Finset.card_le_card hfilt_sub
          _ = Fintype.card (block1 ℓ d t₀ → Fin 10) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          _ = 9 := by simp [Fintype.card_pi, hcardB]
      rw [hcardB]
      have hle' : ((Finset.univ.filter (Good (block1 ℓ d t₀))).card : ℝ) ≤ 9 := by
        exact_mod_cast hle
      linarith
  calc ((Bad1Pos ℓ d).card : ℝ)
      ≤ (((Finset.univ : Finset (Fin ℓ → Fin 10)).filter
          (fun f => ∀ B ∈ ℬ, Good B (fun u : B => f u.1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_bad
    _ ≤ (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ ℬ.card :=
        card_filter_disjoint_good ℬ hℬdisj Good (by norm_num) hgood_bound
    _ ≤ (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hℬcard) (by positivity)

lemma card_Bad1 (ℓ : ℕ) :
    ((Bad1 ℓ).card : ℝ) ≤ 2 * (ℓ : ℝ) * (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3) := by
  have h1 : ((Bad1 ℓ).card : ℝ) ≤ ∑ d ∈ Finset.Ico 1 ℓ,
      (((Bad1Pos ℓ d).card : ℝ) + ((Bad1Neg ℓ d).card : ℝ)) := by
    have hnat : (Bad1 ℓ).card ≤ ∑ d ∈ Finset.Ico 1 ℓ, ((Bad1Pos ℓ d).card + (Bad1Neg ℓ d).card) := by
      calc (Bad1 ℓ).card
          ≤ ∑ d ∈ Finset.Ico 1 ℓ, (Bad1Pos ℓ d ∪ Bad1Neg ℓ d).card := Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Ico 1 ℓ, ((Bad1Pos ℓ d).card + (Bad1Neg ℓ d).card) :=
            Finset.sum_le_sum (fun d _ => Finset.card_union_le _ _)
    exact_mod_cast hnat
  have h2 : ∑ d ∈ Finset.Ico 1 ℓ, (((Bad1Pos ℓ d).card : ℝ) + ((Bad1Neg ℓ d).card : ℝ)) ≤
      ∑ _d ∈ Finset.Ico 1 ℓ, (2 * (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3)) := by
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_Ico] at hd
    rw [card_Bad1Neg_eq]
    have := card_Bad1Pos (ℓ := ℓ) hd.1
    linarith
  have hcard : ((Finset.Ico 1 ℓ).card : ℝ) ≤ (ℓ : ℝ) := by
    have : (Finset.Ico 1 ℓ).card ≤ ℓ := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  calc ((Bad1 ℓ).card : ℝ)
      ≤ ∑ _d ∈ Finset.Ico 1 ℓ, (2 * (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3)) := le_trans h1 h2
    _ = ((Finset.Ico 1 ℓ).card : ℝ) * (2 * (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ℓ : ℝ) * (2 * (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3)) := by gcongr
    _ = 2 * (ℓ : ℝ) * (10 : ℝ) ^ ℓ * (99 / 100 : ℝ) ^ (ℓ / 3) := by ring

/-! #### Case 2 & 3 (Unified): 2 or 3 nine-digits in a factor -/

def nbhd23 (ℓ d₁ d₂ : ℕ) (t : Fin ℓ) : Finset (Fin ℓ) :=
  Finset.univ.filter (fun u : Fin ℓ =>
    u = t ∨ u.val = t.val + d₁ ∨ t.val = u.val + d₁ ∨ u.val = t.val + d₂ ∨ t.val = u.val + d₂)

lemma self_mem_nbhd23 {ℓ d₁ d₂ : ℕ} (t : Fin ℓ) : t ∈ nbhd23 ℓ d₁ d₂ t := by
  simp [nbhd23]

lemma mem_nbhd23_symm {ℓ d₁ d₂ : ℕ} {t u : Fin ℓ} :
    u ∈ nbhd23 ℓ d₁ d₂ t ↔ t ∈ nbhd23 ℓ d₁ d₂ u := by
  simp only [nbhd23, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

lemma card_nbhd23_le (ℓ d₁ d₂ : ℕ) (t : Fin ℓ) : (nbhd23 ℓ d₁ d₂ t).card ≤ 5 := by
  let S₁ : Finset (Fin ℓ) := if h : t.val + d₁ < ℓ then {⟨t.val + d₁, h⟩} else ∅
  let S₂ : Finset (Fin ℓ) := if h : d₁ ≤ t.val then {⟨t.val - d₁, by omega⟩} else ∅
  let S₃ : Finset (Fin ℓ) := if h : t.val + d₂ < ℓ then {⟨t.val + d₂, h⟩} else ∅
  let S₄ : Finset (Fin ℓ) := if h : d₂ ≤ t.val then {⟨t.val - d₂, by omega⟩} else ∅
  have hsub : nbhd23 ℓ d₁ d₂ t ⊆ {t} ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro u hu
    have ht_lt := t.isLt
    have hu_lt := u.isLt
    simp only [nbhd23, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases hu with rfl | h | h | h | h
    · left; left; left; left; rfl
    · left; left; left; right
      have hlt : t.val + d₁ < ℓ := by omega
      have : u = ⟨t.val + d₁, hlt⟩ := Fin.ext (by dsimp; exact h)
      simp [S₁, hlt, this]
    · left; left; right
      have hle : d₁ ≤ t.val := by omega
      have : u = ⟨t.val - d₁, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [S₂, hle, this]
    · left; right
      have hlt : t.val + d₂ < ℓ := by omega
      have : u = ⟨t.val + d₂, hlt⟩ := Fin.ext (by dsimp; exact h)
      simp [S₃, hlt, this]
    · right
      have hle : d₂ ≤ t.val := by omega
      have : u = ⟨t.val - d₂, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [S₄, hle, this]
  have h1 : S₁.card ≤ 1 := by dsimp [S₁]; split_ifs <;> simp
  have h2 : S₂.card ≤ 1 := by dsimp [S₂]; split_ifs <;> simp
  have h3 : S₃.card ≤ 1 := by dsimp [S₃]; split_ifs <;> simp
  have h4 : S₄.card ≤ 1 := by dsimp [S₄]; split_ifs <;> simp
  calc (nbhd23 ℓ d₁ d₂ t).card
      ≤ ({t} ∪ S₁ ∪ S₂ ∪ S₃ ∪ S₄).card := Finset.card_le_card hsub
    _ ≤ ({t} ∪ S₁ ∪ S₂ ∪ S₃).card + S₄.card := Finset.card_union_le _ _
    _ ≤ ({t} ∪ S₁ ∪ S₂).card + S₃.card + S₄.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ ({t} ∪ S₁).card + S₂.card + S₃.card + S₄.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ ({t} : Finset (Fin ℓ)).card + S₁.card + S₂.card + S₃.card + S₄.card := by
        gcongr; exact Finset.card_union_le _ _
    _ ≤ 5 := by simp; omega

def Bad23Pair (ℓ d₁ d₂ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  Finset.univ.filter (fun f => ∀ t : Fin ℓ, (f t).val = 9 →
    ∃ u ∈ nbhd23 ℓ d₁ d₂ t, u ≠ t ∧ (f u).val = 9)

def Bad23 (ℓ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  (Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ).biUnion (fun p => Bad23Pair ℓ p.1 p.2)

lemma card_good23_block_le {ℓ : ℕ} (B₀ : Finset (Fin ℓ)) (t₀ : Fin ℓ)
    (ht₀ : t₀ ∈ B₀) (hB₀_le : B₀.card ≤ 5)
    (P : (B₀ → Fin 10) → Prop) [DecidablePred P]
    (hP : ∀ g : B₀ → Fin 10, (g ⟨t₀, ht₀⟩).val = 9 → (∀ v : B₀, v.1 ≠ t₀ → (g v).val ≠ 9) → ¬ P g) :
    ((Finset.univ.filter P).card : ℝ) ≤ (19 / 20 : ℝ) * (10 : ℝ) ^ B₀.card := by
  have hB₀_pos : 1 ≤ B₀.card := Finset.card_pos.2 ⟨t₀, ht₀⟩
  let Rest := B₀.erase t₀
  have hRest_card : Rest.card = B₀.card - 1 := Finset.card_erase_of_mem ht₀
  let ψ : (Rest → Fin 9) → (B₀ → Fin 10) := fun h v =>
    if hv : v.1 = t₀ then (9 : Fin 10)
    else ⟨(h ⟨v.1, Finset.mem_erase.2 ⟨hv, v.2⟩⟩).val, by
      have := (h ⟨v.1, Finset.mem_erase.2 ⟨hv, v.2⟩⟩).isLt; omega⟩
  have hψ_bad : ∀ h : Rest → Fin 9, ¬ P (ψ h) := by
    intro h
    apply hP (ψ h)
    · simp [ψ]
    · intro v hv
      simp only [ψ, dif_neg hv]
      have := (h ⟨v.1, Finset.mem_erase.2 ⟨hv, v.2⟩⟩).isLt
      omega
  have hψ_inj : Function.Injective ψ := by
    intro h₁ h₂ heq
    ext ⟨u, hu⟩
    have hu' := Finset.mem_erase.1 hu
    have := congrArg (fun g => (g ⟨u, hu'.2⟩).val) heq
    simpa [ψ, dif_neg hu'.1] using this
  have hbad_ge : 9 ^ (B₀.card - 1) ≤ (Finset.univ.filter (fun g : B₀ → Fin 10 => ¬ P g)).card := by
    have himg_sub : (Finset.univ : Finset (Rest → Fin 9)).image ψ ⊆
        Finset.univ.filter (fun g : B₀ → Fin 10 => ¬ P g) := by
      intro g hg
      rcases Finset.mem_image.1 hg with ⟨h, _, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ_bad h⟩
    calc 9 ^ (B₀.card - 1) = Fintype.card (Rest → Fin 9) := by
          simp [Fintype.card_pi, hRest_card]
      _ = ((Finset.univ : Finset (Rest → Fin 9)).image ψ).card := by
          rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ]
      _ ≤ (Finset.univ.filter (fun g : B₀ → Fin 10 => ¬ P g)).card :=
          Finset.card_le_card himg_sub
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (B₀ → Fin 10))) (p := P)
  rw [Finset.card_univ, Fintype.card_pi] at htot
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at htot
  have hgood_le_nat : (Finset.univ.filter P).card + 9 ^ (B₀.card - 1) ≤ 10 ^ B₀.card := by
    omega
  have hgood_le_real : ((Finset.univ.filter P).card : ℝ) + (9 : ℝ) ^ (B₀.card - 1) ≤
      (10 : ℝ) ^ B₀.card := by exact_mod_cast hgood_le_nat
  have hratio : (1 / 20 : ℝ) * (10 : ℝ) ^ B₀.card ≤ (9 : ℝ) ^ (B₀.card - 1) := by
    have hB₀_eq : B₀.card = (B₀.card - 1) + 1 := by omega
    have hpow_le : (9 / 10 : ℝ) ^ 4 ≤ (9 / 10 : ℝ) ^ (B₀.card - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 : (1 / 20 : ℝ) * 10 ≤ (9 / 10 : ℝ) ^ 4 := by norm_num
    have h2 : (1 / 20 : ℝ) * 10 ≤ (9 / 10 : ℝ) ^ (B₀.card - 1) := le_trans h1 hpow_le
    have h3 : (1 / 20 : ℝ) * 10 * (10 : ℝ) ^ (B₀.card - 1) ≤
        (9 / 10 : ℝ) ^ (B₀.card - 1) * (10 : ℝ) ^ (B₀.card - 1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [← mul_pow] at h3
    have h4 : (9 / 10 : ℝ) * 10 = 9 := by norm_num
    rw [h4] at h3
    calc (1 / 20 : ℝ) * (10 : ℝ) ^ B₀.card
        = (1 / 20 : ℝ) * ((10 : ℝ) ^ (B₀.card - 1) * 10) := by
          conv_lhs => rw [hB₀_eq, pow_succ]
      _ = (1 / 20 : ℝ) * 10 * (10 : ℝ) ^ (B₀.card - 1) := by ring
      _ ≤ (9 : ℝ) ^ (B₀.card - 1) := h3
  linarith

lemma card_Bad23Pair (ℓ d₁ d₂ : ℕ) :
    ((Bad23Pair ℓ d₁ d₂).card : ℝ) ≤ (10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25) := by
  let adj : Fin ℓ → Fin ℓ → Prop := fun t u =>
    t ≠ u ∧ ¬ Disjoint (nbhd23 ℓ d₁ d₂ t) (nbhd23 ℓ d₁ d₂ u)
  have hdeg : ∀ t ∈ (Finset.univ : Finset (Fin ℓ)),
      ((Finset.univ : Finset (Fin ℓ)).filter (fun u => adj t u)).card ≤ 24 := by
    intro t _
    let U := (nbhd23 ℓ d₁ d₂ t).biUnion (nbhd23 ℓ d₁ d₂)
    have htU : t ∈ U := Finset.mem_biUnion.2 ⟨t, self_mem_nbhd23 t, self_mem_nbhd23 t⟩
    have hsub : (Finset.univ.filter (fun u => adj t u)) ⊆ U.erase t := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rcases hu.2 with ⟨hne, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwt, hwu⟩
      rw [Finset.mem_erase]
      refine ⟨hne.symm, Finset.mem_biUnion.2 ⟨w, hwt, mem_nbhd23_symm.1 hwu⟩⟩
    have hUcard : U.card ≤ 25 := by
      calc U.card ≤ ∑ w ∈ nbhd23 ℓ d₁ d₂ t, (nbhd23 ℓ d₁ d₂ w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ nbhd23 ℓ d₁ d₂ t, 5 := Finset.sum_le_sum (fun w _ => card_nbhd23_le ℓ d₁ d₂ w)
        _ = (nbhd23 ℓ d₁ d₂ t).card * 5 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 5 * 5 := Nat.mul_le_mul_right 5 (card_nbhd23_le ℓ d₁ d₂ t)
        _ = 25 := by norm_num
    calc (Finset.univ.filter (fun u => adj t u)).card
        ≤ (U.erase t).card := Finset.card_le_card hsub
      _ = U.card - 1 := Finset.card_erase_of_mem htU
      _ ≤ 24 := by omega
  rcases greedy_coloring Finset.univ adj (fun _ h => h.1 rfl)
      (fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩) 24 hdeg with ⟨c, hc⟩
  rcases pigeonhole_coloring (by omega : 0 < 25) (Finset.univ : Finset (Fin ℓ)) c with ⟨k, hk⟩
  rw [Finset.card_univ, Fintype.card_fin] at hk
  set I := (Finset.univ : Finset (Fin ℓ)).filter (fun t => c t = k)
  have hIcard : ℓ / 25 ≤ I.card := by omega
  have hIdisj : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ ≠ t₂ → Disjoint (nbhd23 ℓ d₁ d₂ t₁) (nbhd23 ℓ d₁ d₂ t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    by_contra hnd
    have h1 := (Finset.mem_filter.1 ht₁).2
    have h2 := (Finset.mem_filter.1 ht₂).2
    exact hc t₁ (Finset.mem_univ _) t₂ (Finset.mem_univ _) ⟨hne, hnd⟩ (h1.trans h2.symm)
  have hIinj : Set.InjOn (nbhd23 ℓ d₁ d₂) (I : Set (Fin ℓ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    have hdis := hIdisj t₁ ht₁ t₂ ht₂ hne
    have hmem : t₁ ∈ nbhd23 ℓ d₁ d₂ t₂ := heq ▸ self_mem_nbhd23 t₁
    exact Finset.disjoint_left.1 hdis (self_mem_nbhd23 t₁) hmem
  set ℬ := I.image (nbhd23 ℓ d₁ d₂)
  have hℬcard : ℓ / 25 ≤ ℬ.card := by
    rw [Finset.card_image_of_injOn hIinj]
    exact hIcard
  have hℬdisj : (ℬ : Set (Finset (Fin ℓ))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.1 hB₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.1 hB₂ with ⟨t₂, ht₂, rfl⟩
    exact hIdisj t₁ ht₁ t₂ ht₂ (fun h => hne (by rw [h]))
  let Good : ∀ B : Finset (Fin ℓ), (B → Fin 10) → Prop := fun B g =>
    ∀ u : B, u.1 ∈ I → nbhd23 ℓ d₁ d₂ u.1 = B →
      ¬ ((g u).val = 9 ∧ ∀ v : B, v.1 ≠ u.1 → (g v).val ≠ 9)
  have hsub_bad : Bad23Pair ℓ d₁ d₂ ⊆
      (Finset.univ : Finset (Fin ℓ → Fin 10)).filter
        (fun f => ∀ B ∈ ℬ, Good B (fun u : B => f u.1)) := by
    intro f hf
    rw [Bad23Pair, Finset.mem_filter] at hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun B _ u _ hB => ?_⟩
    rintro ⟨ht9, hrest⟩
    rcases hf.2 u.1 ht9 with ⟨w, hw, hne, hw9⟩
    exact hrest ⟨w, hB ▸ hw⟩ hne hw9
  have hgood_bound : ∀ B ∈ ℬ,
      ((Finset.univ.filter (Good B)).card : ℝ) ≤ (19 / 20 : ℝ) * (10 : ℝ) ^ B.card := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨t₀, ht₀, rfl⟩
    exact card_good23_block_le (nbhd23 ℓ d₁ d₂ t₀) t₀ (self_mem_nbhd23 t₀) (card_nbhd23_le ℓ d₁ d₂ t₀)
      (Good (nbhd23 ℓ d₁ d₂ t₀))
      (fun g h9 hrest hG => hG ⟨t₀, self_mem_nbhd23 t₀⟩ ht₀ rfl ⟨h9, hrest⟩)
  calc ((Bad23Pair ℓ d₁ d₂).card : ℝ)
      ≤ (((Finset.univ : Finset (Fin ℓ → Fin 10)).filter
          (fun f => ∀ B ∈ ℬ, Good B (fun u : B => f u.1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_bad
    _ ≤ (10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ ℬ.card :=
        card_filter_disjoint_good ℬ hℬdisj Good (by norm_num) hgood_bound
    _ ≤ (10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hℬcard) (by positivity)

lemma card_Bad23 (ℓ : ℕ) :
    ((Bad23 ℓ).card : ℝ) ≤ (ℓ : ℝ) ^ 2 * (10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25) := by
  have h1 : ((Bad23 ℓ).card : ℝ) ≤
      ∑ p ∈ Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ, ((Bad23Pair ℓ p.1 p.2).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ)
      (t := fun p => Bad23Pair ℓ p.1 p.2))
  have h2 : ∑ p ∈ Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ, ((Bad23Pair ℓ p.1 p.2).card : ℝ) ≤
      ∑ _p ∈ Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ, ((10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25)) :=
    Finset.sum_le_sum (fun p _ => card_Bad23Pair ℓ p.1 p.2)
  have hcard : ((Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ).card : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
    have : (Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ).card ≤ ℓ ^ 2 := by
      rw [Finset.card_product, Nat.card_Ico, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast this
  calc ((Bad23 ℓ).card : ℝ)
      ≤ ∑ _p ∈ Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ, ((10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25)) :=
        le_trans h1 h2
    _ = ((Finset.Ico 1 ℓ ×ˢ Finset.Ico 1 ℓ).card : ℝ) * ((10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ℓ : ℝ) ^ 2 * ((10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25)) := by gcongr
    _ = (ℓ : ℝ) ^ 2 * (10 : ℝ) ^ ℓ * (19 / 20 : ℝ) ^ (ℓ / 25) := by ring

/-! #### Case 4a: Both A and B have cardinality ≤ ℓ / 200 -/

def SmallSubsets (ℓ : ℕ) : Finset (Finset ℕ) :=
  (Finset.range ℓ).powerset.filter (fun s => s.card ≤ ℓ / 200)

def Bad4a (ℓ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  Finset.univ.filter (fun f =>
    ∃ A ∈ SmallSubsets ℓ, ∃ B ∈ SmallSubsets ℓ,
      ∀ t : Fin ℓ, (f t).val = 9 ↔ ∃ i ∈ A, ∃ j ∈ B, i + j = t.val)

lemma sum_powerset_pow {α : Type*} [DecidableEq α] (s : Finset α) (x : ℝ) :
    ∑ t ∈ s.powerset, x ^ t.card = (1 + x) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha, pow_succ]
    · rw [Finset.sum_image]
      · have h2 : ∑ t ∈ s.powerset, x ^ (insert a t).card =
            ∑ t ∈ s.powerset, x ^ t.card * x := by
          apply Finset.sum_congr rfl
          intro t ht
          have hna : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
          rw [Finset.card_insert_of_notMem hna, pow_succ]
        rw [h2, ← Finset.sum_mul, ih]
        ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.1 ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.1 ht₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rcases Finset.mem_image.1 hu₂ with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hu₁ (Finset.mem_insert_self a t))

lemma card_SmallSubsets (ℓ : ℕ) :
    ((SmallSubsets ℓ).card : ℝ) ≤ (200 : ℝ) ^ (ℓ / 200) * (201 / 200 : ℝ) ^ ℓ := by
  have h1 : ((SmallSubsets ℓ).card : ℝ) * (1 / 200 : ℝ) ^ (ℓ / 200) ≤
      ∑ s ∈ SmallSubsets ℓ, (1 / 200 : ℝ) ^ s.card := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s hs
    rw [SmallSubsets, Finset.mem_filter] at hs
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs.2
  have h2 : ∑ s ∈ SmallSubsets ℓ, (1 / 200 : ℝ) ^ s.card ≤
      ∑ s ∈ (Finset.range ℓ).powerset, (1 / 200 : ℝ) ^ s.card := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro _ _ _; positivity
  rw [sum_powerset_pow, Finset.card_range] at h2
  have h3 : (1 + 1 / 200 : ℝ) = 201 / 200 := by norm_num
  rw [h3] at h2
  have h4 := le_trans h1 h2
  have hpos : (0 : ℝ) < (1 / 200 : ℝ) ^ (ℓ / 200) := by positivity
  calc ((SmallSubsets ℓ).card : ℝ)
      = ((SmallSubsets ℓ).card : ℝ) * (1 / 200 : ℝ) ^ (ℓ / 200) * (200 : ℝ) ^ (ℓ / 200) := by
        rw [mul_assoc, ← mul_pow]
        norm_num
    _ ≤ (201 / 200 : ℝ) ^ ℓ * (200 : ℝ) ^ (ℓ / 200) := by gcongr
    _ = (200 : ℝ) ^ (ℓ / 200) * (201 / 200 : ℝ) ^ ℓ := by ring

lemma card_Bad4a (ℓ : ℕ) :
    ((Bad4a ℓ).card : ℝ) ≤ (10 : ℝ) ^ ℓ * (Real.exp (-2)) ^ (ℓ / 200) := by
  let Fiber (p : Finset ℕ × Finset ℕ) : Finset (Fin ℓ → Fin 10) :=
    Finset.univ.filter (fun f => ∀ t : Fin ℓ, (f t).val = 9 ↔ ∃ i ∈ p.1, ∃ j ∈ p.2, i + j = t.val)
  have hsub : Bad4a ℓ ⊆ (SmallSubsets ℓ ×ˢ SmallSubsets ℓ).biUnion Fiber := by
    intro f hf
    rw [Bad4a, Finset.mem_filter] at hf
    rcases hf.2 with ⟨A, hA, B, hB, hAB⟩
    exact Finset.mem_biUnion.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hAB⟩⟩
  have hfiber : ∀ p, (Fiber p).card ≤ 9 ^ ℓ := by
    intro p
    let φ : (Fin ℓ → Fin 10) → (Fin ℓ → Fin 9) := fun f t =>
      if h : (f t).val < 9 then ⟨(f t).val, h⟩ else ⟨0, by decide⟩
    have hinj : Set.InjOn φ (Fiber p : Set (Fin ℓ → Fin 10)) := by
      intro f hf g hg hfg
      rw [Finset.mem_coe, Finset.mem_filter] at hf hg
      ext t
      by_cases ht : ∃ i ∈ p.1, ∃ j ∈ p.2, i + j = t.val
      · have hf9 : (f t).val = 9 := (hf.2 t).2 ht
        have hg9 : (g t).val = 9 := (hg.2 t).2 ht
        omega
      · have hft : (f t).val < 9 := by
          have := (f t).isLt
          have hne : (f t).val ≠ 9 := fun h => ht ((hf.2 t).1 h)
          omega
        have hgt : (g t).val < 9 := by
          have := (g t).isLt
          have hne : (g t).val ≠ 9 := fun h => ht ((hg.2 t).1 h)
          omega
        have := congrArg (fun h => (h t).val) hfg
        simpa [φ, hft, hgt] using this
    calc (Fiber p).card = ((Fiber p).image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin ℓ → Fin 9)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 9 ^ ℓ := by simp [Fintype.card_pi]
  have hcard_nat : (Bad4a ℓ).card ≤ (SmallSubsets ℓ).card * (SmallSubsets ℓ).card * 9 ^ ℓ := by
    calc (Bad4a ℓ).card
        ≤ ((SmallSubsets ℓ ×ˢ SmallSubsets ℓ).biUnion Fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ SmallSubsets ℓ ×ˢ SmallSubsets ℓ, (Fiber p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ SmallSubsets ℓ ×ˢ SmallSubsets ℓ, 9 ^ ℓ := Finset.sum_le_sum (fun p _ => hfiber p)
      _ = (SmallSubsets ℓ).card * (SmallSubsets ℓ).card * 9 ^ ℓ := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
  have hcard_real : ((Bad4a ℓ).card : ℝ) ≤
      ((SmallSubsets ℓ).card : ℝ) * ((SmallSubsets ℓ).card : ℝ) * (9 : ℝ) ^ ℓ := by
    exact_mod_cast hcard_nat
  have hS := card_SmallSubsets ℓ
  have hbase : (40000 : ℝ) * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ 200 ≤ Real.exp (-2) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h40000 : (40000 : ℝ) ≤ Real.exp 16 := by
      calc (40000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
        _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) hexp1 16
        _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    have hrat : (201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ) ≤ Real.exp (-9 / 100) := by
      have := Real.add_one_le_exp (-9 / 100 : ℝ)
      linarith
    have hpow : ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ 200 ≤ Real.exp (-18) := by
      calc ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ 200
          ≤ (Real.exp (-9 / 100)) ^ 200 := pow_le_pow_left₀ (by positivity) hrat 200
        _ = Real.exp (-18) := by rw [← Real.exp_nat_mul]; norm_num
    calc (40000 : ℝ) * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ 200
        ≤ Real.exp 16 * Real.exp (-18) := by gcongr
      _ = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  have hle_ell : 200 * (ℓ / 200) ≤ ℓ := Nat.mul_div_le ℓ 200
  have hdecay : ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ ℓ ≤
      ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ (200 * (ℓ / 200)) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hle_ell
  calc ((Bad4a ℓ).card : ℝ)
      ≤ ((200 : ℝ) ^ (ℓ / 200) * (201 / 200 : ℝ) ^ ℓ) *
        ((200 : ℝ) ^ (ℓ / 200) * (201 / 200 : ℝ) ^ ℓ) * (9 : ℝ) ^ ℓ := by
        refine le_trans hcard_real ?_
        gcongr
    _ = (10 : ℝ) ^ ℓ * ((40000 : ℝ) ^ (ℓ / 200) * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ ℓ) := by
        have h1 : (200 : ℝ) ^ (ℓ / 200) * (200 : ℝ) ^ (ℓ / 200) = (40000 : ℝ) ^ (ℓ / 200) := by
          rw [← mul_pow]; norm_num
        have h2 : (201 / 200 : ℝ) ^ ℓ * (201 / 200 : ℝ) ^ ℓ * (9 : ℝ) ^ ℓ =
            (10 : ℝ) ^ ℓ * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ ℓ := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
        calc ((200 : ℝ) ^ (ℓ / 200) * (201 / 200 : ℝ) ^ ℓ) *
              ((200 : ℝ) ^ (ℓ / 200) * (201 / 200 : ℝ) ^ ℓ) * (9 : ℝ) ^ ℓ
            = ((200 : ℝ) ^ (ℓ / 200) * (200 : ℝ) ^ (ℓ / 200)) *
              ((201 / 200 : ℝ) ^ ℓ * (201 / 200 : ℝ) ^ ℓ * (9 : ℝ) ^ ℓ) := by ring
          _ = (40000 : ℝ) ^ (ℓ / 200) * ((10 : ℝ) ^ ℓ * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ ℓ) := by
              rw [h1, h2]
          _ = (10 : ℝ) ^ ℓ * ((40000 : ℝ) ^ (ℓ / 200) * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ ℓ) := by ring
    _ ≤ (10 : ℝ) ^ ℓ * ((40000 : ℝ) ^ (ℓ / 200) * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ (200 * (ℓ / 200))) := by
        gcongr
    _ = (10 : ℝ) ^ ℓ * ((40000 : ℝ) * ((201 / 200 : ℝ) ^ 2 * (9 / 10 : ℝ)) ^ 200) ^ (ℓ / 200) := by
        rw [pow_mul, ← mul_pow]
    _ ≤ (10 : ℝ) ^ ℓ * (Real.exp (-2)) ^ (ℓ / 200) := by
        gcongr

/-! #### Case 4b: One factor has ≥ 4 nines and the other has > ℓ / 200 nines -/

def quadBlock (ℓ d₁ d₂ d₃ x : ℕ) : Finset (Fin ℓ) :=
  if h : x + d₃ < ℓ ∧ 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < d₃ then
    {⟨x, by omega⟩, ⟨x + d₁, by omega⟩, ⟨x + d₂, by omega⟩, ⟨x + d₃, by omega⟩}
  else ∅

lemma card_quadBlock {ℓ d₁ d₂ d₃ x : ℕ} (hx : x + d₃ < ℓ)
    (h1 : 0 < d₁) (h2 : d₁ < d₂) (h3 : d₂ < d₃) :
    (quadBlock ℓ d₁ d₂ d₃ x).card = 4 := by
  have hcond : x + d₃ < ℓ ∧ 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < d₃ := ⟨hx, h1, h2, h3⟩
  rw [quadBlock, dif_pos hcond]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; omega

def Bad4bTriple (ℓ d₁ d₂ d₃ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  Finset.univ.filter (fun f =>
    ∃ X ∈ (Finset.range (ℓ - d₃)).powerset, ℓ / 200 < X.card ∧
      ∀ x ∈ X, ∀ u ∈ quadBlock ℓ d₁ d₂ d₃ x, (f u).val = 9)

def ValidTriples (ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range ℓ ×ˢ (Finset.range ℓ ×ˢ Finset.range ℓ)).filter
    (fun t => 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2)

def Bad4b (ℓ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  (ValidTriples ℓ).biUnion (fun t => Bad4bTriple ℓ t.1 t.2.1 t.2.2)

lemma card_Bad4bTriple {ℓ d₁ d₂ d₃ : ℕ} (hd1 : 0 < d₁) (hd2 : d₁ < d₂) (hd3 : d₂ < d₃)
    (hdℓ : d₃ < ℓ) :
    ((Bad4bTriple ℓ d₁ d₂ d₃).card : ℝ) ≤
      13 * (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600) := by
  classical
  set V := Finset.range (ℓ - d₃)
  let adj : ℕ → ℕ → Prop := fun x y =>
    x ≠ y ∧ ¬ Disjoint (quadBlock ℓ d₁ d₂ d₃ x) (quadBlock ℓ d₁ d₂ d₃ y)
  have hdeg : ∀ x ∈ V, (V.filter (fun y => adj x y)).card ≤ 12 := by
    intro x hx
    rw [Finset.mem_range] at hx
    let offs : Finset ℕ := {0, d₁, d₂, d₃}
    let pairs := (offs ×ˢ offs).filter (fun p => p.1 ≠ p.2)
    have hsub : V.filter (fun y => adj x y) ⊆ pairs.image (fun p => x + p.1 - p.2) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      have hyV := Finset.mem_range.1 hy.1
      rcases hy.2 with ⟨hne, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨w, hwx, hwy⟩
      have hxcond : x + d₃ < ℓ ∧ 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < d₃ := ⟨by omega, hd1, hd2, hd3⟩
      have hycond : y + d₃ < ℓ ∧ 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < d₃ := ⟨by omega, hd1, hd2, hd3⟩
      rw [quadBlock, dif_pos hxcond] at hwx
      rw [quadBlock, dif_pos hycond] at hwy
      have hwx' : ∃ a ∈ offs, w.val = x + a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwx
        rcases hwx with rfl | rfl | rfl | rfl
        · exact ⟨0, by simp [offs], by simp⟩
        · exact ⟨d₁, by simp [offs], rfl⟩
        · exact ⟨d₂, by simp [offs], rfl⟩
        · exact ⟨d₃, by simp [offs], rfl⟩
      have hwy' : ∃ b ∈ offs, w.val = y + b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwy
        rcases hwy with rfl | rfl | rfl | rfl
        · exact ⟨0, by simp [offs], by simp⟩
        · exact ⟨d₁, by simp [offs], rfl⟩
        · exact ⟨d₂, by simp [offs], rfl⟩
        · exact ⟨d₃, by simp [offs], rfl⟩
      rcases hwx' with ⟨a, ha, hwa⟩
      rcases hwy' with ⟨b, hb, hwb⟩
      have hab : a ≠ b := by omega
      refine Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩, ?_⟩
      omega
    have hoffs_card : offs.card = 4 := by
      dsimp [offs]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
    have hpairs_card : pairs.card ≤ 12 := by
      have htot := Finset.card_filter_add_card_filter_not (s := offs ×ˢ offs) (p := fun p => p.1 ≠ p.2)
      rw [Finset.card_product, hoffs_card] at htot
      change pairs.card + ((offs ×ˢ offs).filter (fun p => ¬ p.1 ≠ p.2)).card = 4 * 4 at htot
      have hdiag : (offs.image (fun a => (a, a))) ⊆ (offs ×ˢ offs).filter (fun p => ¬ p.1 ≠ p.2) := by
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨a, ha, rfl⟩
        simp [ha]
      have hdiag_card : 4 ≤ ((offs ×ˢ offs).filter (fun p => ¬ p.1 ≠ p.2)).card := by
        calc 4 = offs.card := hoffs_card.symm
          _ = (offs.image (fun a => (a, a))).card :=
              (Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)).symm
          _ ≤ ((offs ×ˢ offs).filter (fun p => ¬ p.1 ≠ p.2)).card := Finset.card_le_card hdiag
      omega
    calc (V.filter (fun y => adj x y)).card
        ≤ (pairs.image (fun p => x + p.1 - p.2)).card := Finset.card_le_card hsub
      _ ≤ pairs.card := Finset.card_image_le
      _ ≤ 12 := hpairs_card
  rcases greedy_coloring V adj (fun _ h => h.1 rfl)
      (fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩) 12 hdeg with ⟨c, hc⟩
  let ℬ (k : Fin 13) : Finset (Finset (Fin ℓ)) :=
    (V.filter (fun x => c x = k)).image (quadBlock ℓ d₁ d₂ d₃)
  let ClassBad (k : Fin 13) : Finset (Fin ℓ → Fin 10) :=
    Finset.univ.filter (fun f =>
      ℓ / 2600 ≤ ((ℬ k).filter (fun B => ∀ u ∈ B, (f u).val = 9)).card)
  have hdisj_k : ∀ k : Fin 13, (ℬ k : Set (Finset (Fin ℓ))).PairwiseDisjoint id := by
    intro k B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.1 hB₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.1 hB₂ with ⟨x₂, hx₂, rfl⟩
    rw [Finset.mem_filter] at hx₁ hx₂
    by_contra hnd
    have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
    exact hc x₁ hx₁.1 x₂ hx₂.1 ⟨hxne, hnd⟩ (hx₁.2.trans hx₂.2.symm)
  have hinj_k : ∀ k : Fin 13, Set.InjOn (quadBlock ℓ d₁ d₂ d₃) (V.filter (fun x => c x = k) : Set ℕ) := by
    intro k x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
    by_contra hne
    have hdis : Disjoint (quadBlock ℓ d₁ d₂ d₃ x₁) (quadBlock ℓ d₁ d₂ d₃ x₂) := by
      by_contra hnd
      exact hc x₁ hx₁.1 x₂ hx₂.1 ⟨hne, hnd⟩ (hx₁.2.trans hx₂.2.symm)
    have hne_block : (quadBlock ℓ d₁ d₂ d₃ x₁).Nonempty := by
      rw [← Finset.card_pos, card_quadBlock (by have := Finset.mem_range.1 hx₁.1; omega) hd1 hd2 hd3]
      omega
    rcases hne_block with ⟨u, hu⟩
    exact Finset.disjoint_left.1 hdis hu (heq ▸ hu)
  have hsub_union : Bad4bTriple ℓ d₁ d₂ d₃ ⊆ Finset.univ.biUnion ClassBad := by
    intro f hf
    rw [Bad4bTriple, Finset.mem_filter] at hf
    rcases hf.2 with ⟨X, hXV, hXcard, hX9⟩
    rw [Finset.mem_powerset] at hXV
    rcases pigeonhole_coloring (by omega : 0 < 13) X c with ⟨k, hk⟩
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_filter.2 ⟨Finset.mem_univ f, ?_⟩⟩
    have hXk : ℓ / 2600 ≤ (X.filter (fun x => c x = k)).card := by omega
    have himg : (X.filter (fun x => c x = k)).image (quadBlock ℓ d₁ d₂ d₃) ⊆
        (ℬ k).filter (fun B => ∀ u ∈ B, (f u).val = 9) := by
      intro B hB
      rcases Finset.mem_image.1 hB with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hXV hx.1, hx.2⟩, rfl⟩,
        hX9 x hx.1⟩
    have hinjX : Set.InjOn (quadBlock ℓ d₁ d₂ d₃) (X.filter (fun x => c x = k) : Set ℕ) :=
      (hinj_k k).mono (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        exact ⟨hXV hx.1, hx.2⟩)
    calc ℓ / 2600 ≤ (X.filter (fun x => c x = k)).card := hXk
      _ = ((X.filter (fun x => c x = k)).image (quadBlock ℓ d₁ d₂ d₃)).card :=
          (Finset.card_image_of_injOn hinjX).symm
      _ ≤ ((ℬ k).filter (fun B => ∀ u ∈ B, (f u).val = 9)).card := Finset.card_le_card himg
  have hclass_bound : ∀ k : Fin 13, ((ClassBad k).card : ℝ) ≤
      (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600) := by
    intro k
    have hcard4 : ∀ B ∈ ℬ k, B.card = 4 := by
      intro B hB
      rcases Finset.mem_image.1 hB with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hx
      exact card_quadBlock (by omega) hd1 hd2 hd3
    have hmarkov := exp_markov_disjoint_blocks (ℬ k) (hdisj_k k) hcard4 (ℓ / 2600)
    have hℬle : (ℬ k).card ≤ ℓ := by
      calc (ℬ k).card ≤ (V.filter (fun x => c x = k)).card := Finset.card_image_le
        _ ≤ V.card := Finset.card_filter_le _ _
        _ = ℓ - d₃ := Finset.card_range _
        _ ≤ ℓ := Nat.sub_le _ _
    have hexp_bound : (10001 / 10000 : ℝ) ^ 2600 ≤ 100 / 74 := by
      have h1 : (10001 / 10000 : ℝ) ≤ Real.exp (1 / 10000) := by
        have := Real.add_one_le_exp (1 / 10000 : ℝ); linarith
      have h2 : (10001 / 10000 : ℝ) ^ 2600 ≤ Real.exp (26 / 100) := by
        calc (10001 / 10000 : ℝ) ^ 2600
            ≤ (Real.exp (1 / 10000)) ^ 2600 := pow_le_pow_left₀ (by positivity) h1 2600
          _ = Real.exp (26 / 100) := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : (74 / 100 : ℝ) ≤ Real.exp (-26 / 100) := by
        have := Real.add_one_le_exp (-26 / 100 : ℝ); linarith
      have h4 : Real.exp (26 / 100) ≤ 100 / 74 := by
        have hpos : 0 < Real.exp (26 / 100) := Real.exp_pos _
        have hmul : (74 / 100 : ℝ) * Real.exp (26 / 100) ≤ 1 := by
          calc (74 / 100 : ℝ) * Real.exp (26 / 100)
              ≤ Real.exp (-26 / 100) * Real.exp (26 / 100) := by gcongr
            _ = 1 := by rw [← Real.exp_add]; norm_num
        linarith
      exact le_trans h2 h4
    have hpow_le : (10001 / 10000 : ℝ) ^ (ℬ k).card ≤
        (100 / 74 : ℝ) * (100 / 74 : ℝ) ^ (ℓ / 2600) := by
      have hℓ : (ℬ k).card ≤ 2600 * (ℓ / 2600 + 1) := by
        have := Nat.lt_mul_div_succ ℓ (by omega : 0 < 2600)
        omega
      calc (10001 / 10000 : ℝ) ^ (ℬ k).card
          ≤ (10001 / 10000 : ℝ) ^ (2600 * (ℓ / 2600 + 1)) :=
            pow_le_pow_right₀ (by norm_num) hℓ
        _ = ((10001 / 10000 : ℝ) ^ 2600) ^ (ℓ / 2600 + 1) := by rw [pow_mul]
        _ ≤ (100 / 74 : ℝ) ^ (ℓ / 2600 + 1) :=
            pow_le_pow_left₀ (by positivity) hexp_bound _
        _ = (100 / 74 : ℝ) * (100 / 74 : ℝ) ^ (ℓ / 2600) := by rw [pow_succ']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ / 2600) := by positivity
    have hmul : ((ClassBad k).card : ℝ) * (2 : ℝ) ^ (ℓ / 2600) ≤
        (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600) * (2 : ℝ) ^ (ℓ / 2600) := by
      have hrew : (25 / 37 : ℝ) ^ (ℓ / 2600) * (2 : ℝ) ^ (ℓ / 2600) = (100 / 74 : ℝ) ^ (ℓ / 2600) := by
        rw [← mul_pow]; norm_num
      calc ((ClassBad k).card : ℝ) * (2 : ℝ) ^ (ℓ / 2600)
          ≤ (10 : ℝ) ^ ℓ * (10001 / 10000 : ℝ) ^ (ℬ k).card := hmarkov
        _ ≤ (10 : ℝ) ^ ℓ * ((100 / 74 : ℝ) * (100 / 74 : ℝ) ^ (ℓ / 2600)) := by gcongr
        _ = (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (100 / 74 : ℝ) ^ (ℓ / 2600) := by ring
        _ = (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * ((25 / 37 : ℝ) ^ (ℓ / 2600) * (2 : ℝ) ^ (ℓ / 2600)) := by
            rw [hrew]
        _ = (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600) * (2 : ℝ) ^ (ℓ / 2600) := by ring
    exact le_of_mul_le_mul_right hmul h2pos
  have hcard_union : ((Bad4bTriple ℓ d₁ d₂ d₃).card : ℝ) ≤ ∑ k : Fin 13, ((ClassBad k).card : ℝ) := by
    have hnat : (Bad4bTriple ℓ d₁ d₂ d₃).card ≤ ∑ k : Fin 13, (ClassBad k).card :=
      le_trans (Finset.card_le_card hsub_union) Finset.card_biUnion_le
    exact_mod_cast hnat
  calc ((Bad4bTriple ℓ d₁ d₂ d₃).card : ℝ)
      ≤ ∑ _k : Fin 13, ((100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600)) :=
        le_trans hcard_union (Finset.sum_le_sum (fun k _ => hclass_bound k))
    _ = 13 * (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring

lemma card_Bad4b (ℓ : ℕ) :
    ((Bad4b ℓ).card : ℝ) ≤
      13 * (100 / 74 : ℝ) * (ℓ : ℝ) ^ 3 * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600) := by
  have h1 : ((Bad4b ℓ).card : ℝ) ≤
      ∑ t ∈ ValidTriples ℓ, ((Bad4bTriple ℓ t.1 t.2.1 t.2.2).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := ValidTriples ℓ)
      (t := fun t => Bad4bTriple ℓ t.1 t.2.1 t.2.2))
  have h2 : ∑ t ∈ ValidTriples ℓ, ((Bad4bTriple ℓ t.1 t.2.1 t.2.2).card : ℝ) ≤
      ∑ _t ∈ ValidTriples ℓ, (13 * (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600)) := by
    apply Finset.sum_le_sum
    intro t ht
    rw [ValidTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_range, Finset.mem_range, Finset.mem_range] at ht
    exact card_Bad4bTriple ht.2.1 ht.2.2.1 ht.2.2.2 ht.1.2.2
  have hcard : ((ValidTriples ℓ).card : ℝ) ≤ (ℓ : ℝ) ^ 3 := by
    have : (ValidTriples ℓ).card ≤ ℓ ^ 3 := by
      calc (ValidTriples ℓ).card
          ≤ (Finset.range ℓ ×ˢ (Finset.range ℓ ×ˢ Finset.range ℓ)).card :=
            Finset.card_filter_le _ _
        _ = ℓ ^ 3 := by simp [Finset.card_product]; ring
    exact_mod_cast this
  calc ((Bad4b ℓ).card : ℝ)
      ≤ ∑ _t ∈ ValidTriples ℓ, (13 * (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600)) :=
        le_trans h1 h2
    _ = ((ValidTriples ℓ).card : ℝ) *
        (13 * (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ℓ : ℝ) ^ 3 * (13 * (100 / 74 : ℝ) * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600)) := by
        gcongr
    _ = 13 * (100 / 74 : ℝ) * (ℓ : ℝ) ^ 3 * (10 : ℝ) ^ ℓ * (25 / 37 : ℝ) ^ (ℓ / 2600) := by ring

/-! ### Section 4: Covering all composite numbers not divisible by 10 -/

def BadAll (ℓ : ℕ) : Finset (Fin ℓ → Fin 10) :=
  Bad0 ℓ ∪ Bad1 ℓ ∪ Bad23 ℓ ∪ Bad4a ℓ ∪ Bad4b ℓ

lemma dig_lunarMul_eq_nine_iff {r s k : ℕ} :
    dig (lunarMul r s) k = 9 ↔ ∃ i ≤ k, dig r i = 9 ∧ dig s (k - i) = 9 := by
  rw [dig_lunarMul]
  unfold lunarDigit
  change (Finset.range (k + 1)).sup (fun i => min (dig r i) (dig s (k - i))) = 9 ↔ _
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hle : (Finset.range (k + 1)).sup (fun i => min (dig r i) (dig s (k - i))) ≤ 8 := by
      apply Finset.sup_le
      intro i hi
      rw [Finset.mem_range] at hi
      have hri := dig_lt_ten r i
      have hsi := dig_lt_ten s (k - i)
      have hne := hno i (by omega)
      omega
    omega
  · rintro ⟨i, hik, hri, hsi⟩
    apply le_antisymm
    · exact Nat.lt_succ_iff.1 (lunarDigit_lt_ten r s k)
    · calc 9 = min (dig r i) (dig s (k - i)) := by rw [hri, hsi]; simp
        _ ≤ _ := Finset.le_sup (f := fun j => min (dig r j) (dig s (k - j)))
            (Finset.mem_range.2 (by omega))

lemma le_log_of_dig_ne_zero {m k : ℕ} (h : dig m k ≠ 0) : k ≤ Nat.log 10 m := by
  by_contra hgt
  have hlt : m < 10 ^ k := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) m)
    (Nat.pow_le_pow_right (by omega) (by omega))
  exact h (dig_eq_zero_of_lt hlt)

lemma factor_mem_BadAll {ℓ n r s : ℕ} (hℓ : 2 ≤ ℓ)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hr9 : r ≠ 9) (hs9 : s ≠ 9)
    (hmul : lunarMul r s = n)
    (hpq : Nat.log 10 r + Nat.log 10 s = ℓ - 1)
    (hr_low : 1 ≤ dig r 0) (hs_low : 1 ≤ dig s 0) :
    toDigitsFin ℓ n ∈ BadAll ℓ := by
  set p := Nat.log 10 r
  set q := Nat.log 10 s
  set A := (Finset.range (p + 1)).filter (fun i => dig r i = 9)
  set B := (Finset.range (q + 1)).filter (fun j => dig s j = 9)
  have hsumset : ∀ (t : Fin ℓ),
      (toDigitsFin ℓ n t).val = 9 ↔ ∃ i ∈ A, ∃ j ∈ B, i + j = t.val := by
    intro t
    change dig n t.val = 9 ↔ _
    rw [← hmul, dig_lunarMul_eq_nine_iff]
    constructor
    · rintro ⟨i, hit, hri, hsi⟩
      have hip : i ≤ p := le_log_of_dig_ne_zero (by omega)
      have hsq : t.val - i ≤ q := le_log_of_dig_ne_zero (by omega)
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hri⟩,
        t.val - i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hsi⟩, by omega⟩
    · rintro ⟨i, hi, j, hj, hij⟩
      rw [Finset.mem_filter] at hi hj
      exact ⟨i, by omega, hi.2, by rw [show t.val - i = j by omega]; exact hj.2⟩
  -- Helper for the one-sided cases on (r, s)
  have hcase0 : A.card = 0 → toDigitsFin ℓ n ∈ Bad0 ℓ := by
    intro hA0
    rw [Bad0, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun t ht => ?_⟩
    rcases (hsumset t).1 ht with ⟨i, hi, _, _, _⟩
    rw [Finset.card_eq_zero.1 hA0] at hi
    simp at hi
  have hcase1 : ∀ {r' s' : ℕ}, r' ≠ 0 → s' ≠ 0 → r' ≠ 9 → lunarMul r' s' = n →
      Nat.log 10 r' + Nat.log 10 s' = ℓ - 1 → 1 ≤ dig r' 0 →
      ((Finset.range (Nat.log 10 r' + 1)).filter (fun i => dig r' i = 9)).card = 1 →
      toDigitsFin ℓ n ∈ Bad1 ℓ := by
    intro r' s' hr'0 hs'0 hr'9 hmul' hpq' hr'_low hA1
    set p' := Nat.log 10 r'
    set q' := Nat.log 10 s'
    set A' := (Finset.range (p' + 1)).filter (fun i => dig r' i = 9)
    set B' := (Finset.range (q' + 1)).filter (fun j => dig s' j = 9)
    rcases Finset.card_eq_one.1 hA1 with ⟨i₀, hi₀_eq⟩
    have hi₀_mem : i₀ ∈ A' := by rw [hi₀_eq]; simp
    rw [Finset.mem_filter, Finset.mem_range] at hi₀_mem
    have hp'_pos : 1 ≤ p' := by
      by_contra hp'0
      have hp'z : p' = 0 := by omega
      have hi₀z : i₀ = 0 := by omega
      have hr'eq9 : r' = 9 := by
        apply eq_of_dig_eq
        intro k
        cases k with
        | zero =>
          have : dig 9 0 = 9 := by simp [dig_eq_div_mod]
          rw [this, ← hi₀z, hi₀_mem.2]
        | succ k =>
          have h9 : dig 9 (k + 1) = 0 := dig_eq_zero_of_lt (by
            have : 10 ^ 1 ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
          have hr'lt : r' < 10 ^ (k + 1) := lt_of_lt_of_le
            (Nat.lt_pow_succ_log_self (by omega) r')
            (Nat.pow_le_pow_right (by omega) (by omega))
          rw [h9, dig_eq_zero_of_lt hr'lt]
      exact hr'9 hr'eq9
    have hsum' : ∀ (t : Fin ℓ),
        (toDigitsFin ℓ n t).val = 9 → ∃ j ∈ B', i₀ + j = t.val := by
      intro t ht
      change dig n t.val = 9 at ht
      rw [← hmul', dig_lunarMul_eq_nine_iff] at ht
      rcases ht with ⟨i, hit, hri, hsi⟩
      have hip : i ≤ p' := le_log_of_dig_ne_zero (by omega)
      have hiA' : i ∈ A' := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hri⟩
      rw [hi₀_eq, Finset.mem_singleton] at hiA'
      subst hiA'
      have hsq : t.val - i ≤ q' := le_log_of_dig_ne_zero (by omega)
      exact ⟨t.val - i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hsi⟩, by omega⟩
    by_cases hi₀0 : i₀ = 0
    · -- Take i₁ = p' > 0, d = p'
      refine Finset.mem_biUnion.2 ⟨p', Finset.mem_Ico.2 ⟨hp'_pos, by omega⟩,
        Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => ?_⟩)⟩
      have hpos_p' : 1 ≤ dig r' p' := dig_log_pos hr'0
      by_cases hlt : t.val + p' < ℓ
      · rw [dif_pos hlt]
        rintro ⟨ht9, htd0⟩
        rcases hsum' t ht9 with ⟨j, hj, hij⟩
        rw [Finset.mem_filter, Finset.mem_range] at hj
        have hdig_ge : 1 ≤ dig n (t.val + p') := by
          rw [← hmul', dig_lunarMul]
          unfold lunarDigit
          change 1 ≤ (Finset.range (t.val + p' + 1)).sup (fun i => min (dig r' i) (dig s' (t.val + p' - i)))
          calc 1 ≤ min (dig r' p') (dig s' (t.val + p' - p')) := by
                rw [Nat.add_sub_cancel, show t.val = j by omega, hj.2]
                omega
            _ ≤ _ := Finset.le_sup (f := fun i => min (dig r' i) (dig s' (t.val + p' - i)))
                (Finset.mem_range.2 (by omega))
        change dig n (t.val + p') = 0 at htd0
        omega
      · rw [dif_neg hlt]
        intro ht9
        rcases hsum' t ht9 with ⟨j, hj, hij⟩
        rw [Finset.mem_filter, Finset.mem_range] at hj
        omega
    · -- i₀ > 0: take i₁ = 0 < i₀, d = i₀
      refine Finset.mem_biUnion.2 ⟨i₀, Finset.mem_Ico.2 ⟨by omega, by omega⟩,
        Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => ?_⟩)⟩
      by_cases hle : i₀ ≤ t.val
      · rw [dif_pos hle]
        rintro ⟨ht9, htd0⟩
        rcases hsum' t ht9 with ⟨j, hj, hij⟩
        rw [Finset.mem_filter, Finset.mem_range] at hj
        have hdig_ge : 1 ≤ dig n (t.val - i₀) := by
          rw [← hmul', dig_lunarMul]
          unfold lunarDigit
          change 1 ≤ (Finset.range (t.val - i₀ + 1)).sup (fun i => min (dig r' i) (dig s' (t.val - i₀ - i)))
          calc 1 ≤ min (dig r' 0) (dig s' (t.val - i₀ - 0)) := by
                rw [Nat.sub_zero, show t.val - i₀ = j by omega, hj.2]
                omega
            _ ≤ _ := Finset.le_sup (f := fun i => min (dig r' i) (dig s' (t.val - i₀ - i)))
                (Finset.mem_range.2 (by omega))
        change dig n (t.val - i₀) = 0 at htd0
        omega
      · rw [dif_neg hle]
        intro ht9
        rcases hsum' t ht9 with ⟨j, hj, hij⟩
        omega
  have hcase23 : ∀ {r' s' : ℕ}, lunarMul r' s' = n →
      Nat.log 10 r' + Nat.log 10 s' = ℓ - 1 →
      2 ≤ ((Finset.range (Nat.log 10 r' + 1)).filter (fun i => dig r' i = 9)).card →
      ((Finset.range (Nat.log 10 r' + 1)).filter (fun i => dig r' i = 9)).card ≤ 3 →
      toDigitsFin ℓ n ∈ Bad23 ℓ := by
    intro r' s' hmul' hpq' hge2 hle3
    set p' := Nat.log 10 r'
    set q' := Nat.log 10 s'
    set A' := (Finset.range (p' + 1)).filter (fun i => dig r' i = 9)
    set B' := (Finset.range (q' + 1)).filter (fun j => dig s' j = 9)
    have hex_d : ∃ d₁ ∈ Finset.Ico 1 ℓ, ∃ d₂ ∈ Finset.Ico 1 ℓ,
        ∀ i ∈ A', ∃ i' ∈ A', i' = i + d₁ ∨ i = i' + d₁ ∨ i' = i + d₂ ∨ i = i' + d₂ := by
      let e := A'.orderEmbOfFin rfl
      have hcard_cases : A'.card = 2 ∨ A'.card = 3 := by omega
      rcases hcard_cases with h2 | h3
      · let i₁ := e ⟨0, by omega⟩
        let i₂ := e ⟨1, by omega⟩
        have hlt12 : i₁ < i₂ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
        have hi₁ : i₁ ∈ A' := Finset.orderEmbOfFin_mem A' rfl _
        have hi₂ : i₂ ∈ A' := Finset.orderEmbOfFin_mem A' rfl _
        have hi₂_lt : i₂ < ℓ := by
          have := (Finset.mem_filter.1 hi₂).1; rw [Finset.mem_range] at this; omega
        refine ⟨i₂ - i₁, Finset.mem_Ico.2 ⟨by omega, by omega⟩,
                i₂ - i₁, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        intro i hi
        have hmem_range : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        rcases hmem_range with ⟨⟨idx, hidx⟩, rfl⟩
        have : idx = 0 ∨ idx = 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨i₂, hi₂, Or.inl (by omega)⟩
        · exact ⟨i₁, hi₁, Or.inr (Or.inl (by omega))⟩
      · let i₁ := e ⟨0, by omega⟩
        let i₂ := e ⟨1, by omega⟩
        let i₃ := e ⟨2, by omega⟩
        have hlt12 : i₁ < i₂ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
        have hlt23 : i₂ < i₃ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
        have hi₁ : i₁ ∈ A' := Finset.orderEmbOfFin_mem A' rfl _
        have hi₂ : i₂ ∈ A' := Finset.orderEmbOfFin_mem A' rfl _
        have hi₃ : i₃ ∈ A' := Finset.orderEmbOfFin_mem A' rfl _
        have hi₃_lt : i₃ < ℓ := by
          have := (Finset.mem_filter.1 hi₃).1; rw [Finset.mem_range] at this; omega
        refine ⟨i₂ - i₁, Finset.mem_Ico.2 ⟨by omega, by omega⟩,
                i₃ - i₂, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        intro i hi
        have hmem_range : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
        rcases hmem_range with ⟨⟨idx, hidx⟩, rfl⟩
        have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact ⟨i₂, hi₂, Or.inl (by omega)⟩
        · exact ⟨i₁, hi₁, Or.inr (Or.inl (by omega))⟩
        · exact ⟨i₂, hi₂, Or.inr (Or.inr (Or.inr (by omega)))⟩
    rcases hex_d with ⟨d₁, hd₁, d₂, hd₂, hstep⟩
    refine Finset.mem_biUnion.2 ⟨(d₁, d₂), Finset.mem_product.2 ⟨hd₁, hd₂⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t ht => ?_⟩⟩
    change dig n t.val = 9 at ht
    rw [← hmul', dig_lunarMul_eq_nine_iff] at ht
    rcases ht with ⟨i, hit, hri, hsi⟩
    have hip : i ≤ p' := le_log_of_dig_ne_zero (by omega)
    have hsq : t.val - i ≤ q' := le_log_of_dig_ne_zero (by omega)
    have hiA' : i ∈ A' := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hri⟩
    rcases hstep i hiA' with ⟨i', hi'A', hrel⟩
    have hi'p : i' ≤ p' := by
      have := (Finset.mem_filter.1 hi'A').1; rw [Finset.mem_range] at this; omega
    have hi'9 : dig r' i' = 9 := (Finset.mem_filter.1 hi'A').2
    set j := t.val - i
    have hlt' : i' + j < ℓ := by omega
    let u : Fin ℓ := ⟨i' + j, hlt'⟩
    have hd1_pos : 1 ≤ d₁ := (Finset.mem_Ico.1 hd₁).1
    have hd2_pos : 1 ≤ d₂ := (Finset.mem_Ico.1 hd₂).1
    have hu_mem : u ∈ nbhd23 ℓ d₁ d₂ t := by
      simp only [nbhd23, Finset.mem_filter, Finset.mem_univ, true_and, u]
      rcases hrel with h | h | h | h
      · right; left; omega
      · right; right; left; omega
      · right; right; right; left; omega
      · right; right; right; right; omega
    have hu_ne : u ≠ t := by
      intro heq
      have hv : i' + j = t.val := congrArg Fin.val heq
      rcases hrel with h | h | h | h <;> omega
    have hu9 : (toDigitsFin ℓ n u).val = 9 := by
      change dig n (i' + j) = 9
      rw [← hmul', dig_lunarMul_eq_nine_iff]
      exact ⟨i', by omega, hi'9, by simpa [Nat.add_sub_cancel_left] using hsi⟩
    exact ⟨u, hu_mem, hu_ne, hu9⟩
  have hcase4b : ∀ {r' s' : ℕ}, lunarMul r' s' = n →
      Nat.log 10 r' + Nat.log 10 s' = ℓ - 1 →
      ℓ / 200 < ((Finset.range (Nat.log 10 r' + 1)).filter (fun i => dig r' i = 9)).card →
      4 ≤ ((Finset.range (Nat.log 10 s' + 1)).filter (fun j => dig s' j = 9)).card →
      toDigitsFin ℓ n ∈ Bad4b ℓ := by
    intro r' s' hmul' hpq' hA_big hB4
    set p' := Nat.log 10 r'
    set q' := Nat.log 10 s'
    set A' := (Finset.range (p' + 1)).filter (fun i => dig r' i = 9)
    set B' := (Finset.range (q' + 1)).filter (fun j => dig s' j = 9)
    let e := B'.orderEmbOfFin rfl
    let j₁ := e ⟨0, by omega⟩
    let j₂ := e ⟨1, by omega⟩
    let j₃ := e ⟨2, by omega⟩
    let j₄ := e ⟨3, by omega⟩
    have hj12 : j₁ < j₂ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have hj23 : j₂ < j₃ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have hj34 : j₃ < j₄ := e.strictMono (Fin.mk_lt_mk.2 (by omega))
    have hj1_mem : j₁ ∈ B' := Finset.orderEmbOfFin_mem B' rfl _
    have hj2_mem : j₂ ∈ B' := Finset.orderEmbOfFin_mem B' rfl _
    have hj3_mem : j₃ ∈ B' := Finset.orderEmbOfFin_mem B' rfl _
    have hj4_mem : j₄ ∈ B' := Finset.orderEmbOfFin_mem B' rfl _
    have hj4_le : j₄ ≤ q' := by
      have := (Finset.mem_filter.1 hj4_mem).1; rw [Finset.mem_range] at this; omega
    set d₁ := j₂ - j₁
    set d₂ := j₃ - j₁
    set d₃ := j₄ - j₁
    have htriple : (d₁, d₂, d₃) ∈ ValidTriples ℓ := by
      rw [ValidTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_range, Finset.mem_range, Finset.mem_range]
      dsimp only
      exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
    refine Finset.mem_biUnion.2 ⟨(d₁, d₂, d₃), htriple,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    dsimp only
    let X := A'.image (fun i => i + j₁)
    refine ⟨X, Finset.mem_powerset.2 ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      have hip : i ≤ p' := by
        have := (Finset.mem_filter.1 hi).1; rw [Finset.mem_range] at this; omega
      rw [Finset.mem_range]
      omega
    · have hXcard : X.card = A'.card :=
        Finset.card_image_of_injective _ (fun a b h => by omega)
      rw [hXcard]
      exact hA_big
    · intro x hx u hu
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      have hi_mem := Finset.mem_filter.1 hi
      have hip : i ≤ p' := by rw [Finset.mem_range] at hi_mem; omega
      have hcond : i + j₁ + d₃ < ℓ ∧ 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < d₃ := ⟨by omega, by omega, by omega, by omega⟩
      rw [quadBlock, dif_pos hcond] at hu
      change dig n u.val = 9
      rw [← hmul', dig_lunarMul_eq_nine_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · dsimp only
        exact ⟨i, by omega, hi_mem.2, by
          simpa [Nat.add_sub_cancel_left] using (Finset.mem_filter.1 hj1_mem).2⟩
      · dsimp only
        exact ⟨i, by omega, hi_mem.2, by
          rw [show i + j₁ + d₁ - i = j₂ by omega]; exact (Finset.mem_filter.1 hj2_mem).2⟩
      · dsimp only
        exact ⟨i, by omega, hi_mem.2, by
          rw [show i + j₁ + d₂ - i = j₃ by omega]; exact (Finset.mem_filter.1 hj3_mem).2⟩
      · dsimp only
        exact ⟨i, by omega, hi_mem.2, by
          rw [show i + j₁ + d₃ - i = j₄ by omega]; exact (Finset.mem_filter.1 hj4_mem).2⟩
  -- Dispatch all cases!
  by_cases hA0 : A.card = 0
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (hcase0 hA0))))
  by_cases hB0 : B.card = 0
  · have hmem0 : toDigitsFin ℓ n ∈ Bad0 ℓ := by
      rw [Bad0, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun t ht => ?_⟩
      rcases (hsumset t).1 ht with ⟨_, _, j, hj, _⟩
      rw [Finset.card_eq_zero.1 hB0] at hj
      simp at hj
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hmem0)))
  by_cases hA1 : A.card = 1
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hcase1 hr0 hs0 hr9 hmul hpq hr_low hA1))))
  by_cases hB1 : B.card = 1
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hcase1 hs0 hr0 hs9 (by rw [lunarMul_comm, hmul])
        (by omega) hs_low hB1))))
  by_cases hA23 : A.card ≤ 3
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hcase23 hmul hpq (show 2 ≤ A.card by omega) hA23)))
  by_cases hB23 : B.card ≤ 3
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hcase23 (by rw [lunarMul_comm, hmul]) (by omega)
        (show 2 ≤ B.card by omega) hB23)))
  by_cases h4a : A.card ≤ ℓ / 200 ∧ B.card ≤ ℓ / 200
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [Bad4a, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, A, ?_, B, ?_, hsumset⟩
    · rw [SmallSubsets, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun i hi => Finset.mem_range.2 ?_, h4a.1⟩
      have := (Finset.mem_filter.1 hi).1; rw [Finset.mem_range] at this; omega
    · rw [SmallSubsets, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun j hj => Finset.mem_range.2 ?_, h4a.2⟩
      have := (Finset.mem_filter.1 hj).1; rw [Finset.mem_range] at this; omega
  · refine Finset.mem_union_right _ ?_
    by_cases hAbig : ℓ / 200 < A.card
    · exact hcase4b hmul hpq hAbig (show 4 ≤ B.card by omega)
    · exact hcase4b (by rw [lunarMul_comm, hmul]) (by omega)
        (show ℓ / 200 < B.card by omega) (show 4 ≤ A.card by omega)

def badExact (ℓ : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (ℓ - 1)) (10 ^ ℓ)).filter (fun n => n % 10 ≠ 0 ∧ ¬ IsLunarPrime n)

lemma card_badExact_le_BadAll {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (badExact ℓ).card ≤ (BadAll ℓ).card := by
  have himg_sub : (badExact ℓ).image (toDigitsFin ℓ) ⊆ BadAll ℓ := by
    intro f hf
    rcases Finset.mem_image.1 hf with ⟨n, hn, rfl⟩
    rw [badExact, Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hlo, hhi⟩, hmod, hnp⟩
    have hn10 : 10 ≤ n := le_trans (by
      have : 10 ^ 1 ≤ 10 ^ (ℓ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this) hlo
    have hfac : ∃ r s, lunarMul r s = n ∧ r ≠ 9 ∧ s ≠ 9 := by
      unfold IsLunarPrime at hnp
      push Not at hnp
      rcases hnp (by omega) (by omega) with ⟨r, _, s, _, hmul, hr9, hs9⟩
      exact ⟨r, s, hmul, hr9, hs9⟩
    rcases hfac with ⟨r, s, hmul, hr9, hs9⟩
    have hr0 : r ≠ 0 := by rintro rfl; rw [lunarMul_zero_left] at hmul; omega
    have hs0 : s ≠ 0 := by rintro rfl; rw [lunarMul_comm, lunarMul_zero_left] at hmul; omega
    have hlogn : Nat.log 10 n = ℓ - 1 := by
      apply Nat.log_eq_iff (by left; omega) |>.2
      exact ⟨hlo, by rwa [Nat.sub_add_cancel (by omega)]⟩
    have hpq : Nat.log 10 r + Nat.log 10 s = ℓ - 1 := by
      apply le_antisymm
      · by_contra hgt
        have hpos : 1 ≤ dig n (Nat.log 10 r + Nat.log 10 s) := by
          rw [← hmul, dig_lunarMul]
          unfold lunarDigit
          change 1 ≤ (Finset.range (Nat.log 10 r + Nat.log 10 s + 1)).sup
            (fun i => min (dig r i) (dig s (Nat.log 10 r + Nat.log 10 s - i)))
          calc 1 ≤ min (dig r (Nat.log 10 r)) (dig s (Nat.log 10 r + Nat.log 10 s - Nat.log 10 r)) := by
                rw [Nat.add_sub_cancel_left]
                exact le_min (dig_log_pos hr0) (dig_log_pos hs0)
            _ ≤ _ := Finset.le_sup (f := fun i => min (dig r i) (dig s (Nat.log 10 r + Nat.log 10 s - i)))
                (Finset.mem_range.2 (by omega))
        have hzero : dig n (Nat.log 10 r + Nat.log 10 s) = 0 :=
          dig_eq_zero_of_lt (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) (by omega)))
        omega
      · by_contra hlt
        have hzero : dig n (ℓ - 1) = 0 := by
          rw [← hmul, dig_lunarMul]
          exact lunarDigit_eq_zero_of_gt (by omega)
        have hpos : 1 ≤ dig n (ℓ - 1) := by
          rw [← hlogn]; exact dig_log_pos (by omega)
        omega
    have hlow : 1 ≤ dig r 0 ∧ 1 ≤ dig s 0 := by
      have h0 : dig n 0 = min (dig r 0) (dig s 0) := by
        rw [← hmul, dig_lunarMul]
        unfold lunarDigit
        simp [dig]
      have hn0 : 1 ≤ dig n 0 := by rw [dig_eq_div_mod]; simp; omega
      omega
    exact factor_mem_BadAll hℓ hr0 hs0 hr9 hs9 hmul hpq hlow.1 hlow.2
  have hinj : Set.InjOn (toDigitsFin ℓ) (badExact ℓ : Set ℕ) := by
    intro m hm n hn heq
    rw [Finset.mem_coe, badExact, Finset.mem_filter, Finset.mem_Ico] at hm hn
    exact toDigitsFin_injOn hm.1.2 hn.1.2 heq
  calc (badExact ℓ).card = ((badExact ℓ).image (toDigitsFin ℓ)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (BadAll ℓ).card := Finset.card_le_card himg_sub

/-! ### Section 5: Asymptotic decay and final squeeze -/

lemma tendsto_poly_mul_pow_div (C : ℝ) (d K : ℕ) (hK : 0 < K) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun ℓ : ℕ => C * (ℓ : ℝ) ^ d * r ^ (ℓ / K)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ d * r ^ m) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one d hr0 hr1
  have h2 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ d * r ^ m) atTop (𝓝 0) := by
    have hshift : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    by_cases hr : r = 0
    · subst hr
      exact tendsto_atTop_of_eventually_const (i₀ := 1) (fun m hm => by
        rw [zero_pow (by omega)]; ring)
    · have := hshift.div_const r
      rw [zero_div] at this
      refine this.congr (fun m => ?_)
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hr]
  have hdiv : Tendsto (fun ℓ : ℕ => ℓ / K) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b * K, fun ℓ hℓ => (Nat.le_div_iff_mul_le hK).2 hℓ⟩)
  have h3 : Tendsto (fun ℓ : ℕ => |C| * (K : ℝ) ^ d * (((ℓ / K + 1 : ℕ) : ℝ) ^ d * r ^ (ℓ / K)))
      atTop (𝓝 0) := by
    simpa using (h2.comp hdiv).const_mul (|C| * (K : ℝ) ^ d)
  refine squeeze_zero_norm (fun ℓ => ?_) h3
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast,
    abs_of_nonneg (a := r) hr0]
  have hℓ : (ℓ : ℝ) ≤ (K : ℝ) * ((ℓ / K + 1 : ℕ) : ℝ) := by
    have : ℓ ≤ K * (ℓ / K + 1) := by
      have := Nat.lt_mul_div_succ ℓ hK
      omega
    exact_mod_cast this
  have hpow : (ℓ : ℝ) ^ d ≤ (K : ℝ) ^ d * ((ℓ / K + 1 : ℕ) : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ d
  calc |C| * (ℓ : ℝ) ^ d * r ^ (ℓ / K)
      ≤ |C| * ((K : ℝ) ^ d * ((ℓ / K + 1 : ℕ) : ℝ) ^ d) * r ^ (ℓ / K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (abs_nonneg C)) (pow_nonneg hr0 _)
    _ = |C| * (K : ℝ) ^ d * (((ℓ / K + 1 : ℕ) : ℝ) ^ d * r ^ (ℓ / K)) := by ring

lemma tendsto_badExact_div_ten_pow :
    Tendsto (fun ℓ : ℕ => ((badExact ℓ).card : ℝ) / (10 : ℝ) ^ ℓ) atTop (𝓝 0) := by
  let g (ℓ : ℕ) : ℝ :=
    (9 / 10 : ℝ) ^ ℓ +
    2 * (ℓ : ℝ) * (99 / 100 : ℝ) ^ (ℓ / 3) +
    (ℓ : ℝ) ^ 2 * (19 / 20 : ℝ) ^ (ℓ / 25) +
    (Real.exp (-2)) ^ (ℓ / 200) +
    13 * (100 / 74 : ℝ) * (ℓ : ℝ) ^ 3 * (25 / 37 : ℝ) ^ (ℓ / 2600)
  have hg : Tendsto g atTop (𝓝 0) := by
    have t0 : Tendsto (fun ℓ : ℕ => (1 : ℝ) * (ℓ : ℝ) ^ 0 * (9 / 10 : ℝ) ^ (ℓ / 1)) atTop (𝓝 0) :=
      tendsto_poly_mul_pow_div 1 0 1 (by omega) (by norm_num) (by norm_num)
    have t1 : Tendsto (fun ℓ : ℕ => (2 : ℝ) * (ℓ : ℝ) ^ 1 * (99 / 100 : ℝ) ^ (ℓ / 3)) atTop (𝓝 0) :=
      tendsto_poly_mul_pow_div 2 1 3 (by omega) (by norm_num) (by norm_num)
    have t2 : Tendsto (fun ℓ : ℕ => (1 : ℝ) * (ℓ : ℝ) ^ 2 * (19 / 20 : ℝ) ^ (ℓ / 25)) atTop (𝓝 0) :=
      tendsto_poly_mul_pow_div 1 2 25 (by omega) (by norm_num) (by norm_num)
    have t3 : Tendsto (fun ℓ : ℕ => (1 : ℝ) * (ℓ : ℝ) ^ 0 * (Real.exp (-2)) ^ (ℓ / 200)) atTop (𝓝 0) :=
      tendsto_poly_mul_pow_div 1 0 200 (by omega) (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.2 (by norm_num))
    have t4 : Tendsto (fun ℓ : ℕ => (13 * (100 / 74 : ℝ)) * (ℓ : ℝ) ^ 3 * (25 / 37 : ℝ) ^ (ℓ / 2600))
        atTop (𝓝 0) :=
      tendsto_poly_mul_pow_div (13 * (100 / 74 : ℝ)) 3 2600 (by omega) (by norm_num) (by norm_num)
    have hsum := (((t0.add t1).add t2).add t3).add t4
    simp only [add_zero] at hsum
    exact hsum.congr (fun ℓ => by simp [g])
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hg
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  have h1 : ((badExact ℓ).card : ℝ) ≤ ((BadAll ℓ).card : ℝ) := by
    exact_mod_cast card_badExact_le_BadAll hℓ
  have h2 : ((BadAll ℓ).card : ℝ) ≤
      ((Bad0 ℓ).card : ℝ) + ((Bad1 ℓ).card : ℝ) + ((Bad23 ℓ).card : ℝ) +
      ((Bad4a ℓ).card : ℝ) + ((Bad4b ℓ).card : ℝ) := by
    have hnat : (BadAll ℓ).card ≤
        (Bad0 ℓ).card + (Bad1 ℓ).card + (Bad23 ℓ).card + (Bad4a ℓ).card + (Bad4b ℓ).card := by
      unfold BadAll
      have u1 := Finset.card_union_le (Bad0 ℓ ∪ Bad1 ℓ ∪ Bad23 ℓ ∪ Bad4a ℓ) (Bad4b ℓ)
      have u2 := Finset.card_union_le (Bad0 ℓ ∪ Bad1 ℓ ∪ Bad23 ℓ) (Bad4a ℓ)
      have u3 := Finset.card_union_le (Bad0 ℓ ∪ Bad1 ℓ) (Bad23 ℓ)
      have u4 := Finset.card_union_le (Bad0 ℓ) (Bad1 ℓ)
      omega
    exact_mod_cast hnat
  have h3 : ((BadAll ℓ).card : ℝ) ≤ (10 : ℝ) ^ ℓ * g ℓ := by
    have b0 := card_Bad0 ℓ
    have b1 := card_Bad1 ℓ
    have b23 := card_Bad23 ℓ
    have b4a := card_Bad4a ℓ
    have b4b := card_Bad4b ℓ
    dsimp [g]
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ ℓ)]
  linarith

lemma sum_ten_pow_le (L : ℕ) :
    ∑ ℓ ∈ Finset.range (L + 1), (10 : ℝ) ^ ℓ ≤ 2 * (10 : ℝ) ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : (0 : ℝ) ≤ (10 : ℝ) ^ L := by positivity
    linarith

lemma main_proof : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 10)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (Metric.tendsto_atTop.1 tendsto_badExact_div_ten_pow) (ε / 40) (by linarith)
  rcases hev with ⟨M₀, hM₀⟩
  set M := max M₀ 2
  have hM : ∀ ℓ ≥ M, ((badExact ℓ).card : ℝ) ≤ (ε / 40) * (10 : ℝ) ^ ℓ := by
    intro ℓ hℓ
    have h := hM₀ ℓ (le_trans (le_max_left _ _) hℓ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ ℓ)] at h
    exact le_of_lt h
  -- Choose N large enough that (10^M + 10) / N < ε / 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * ((10 : ℝ) ^ M + 10)) / ε)
  refine ⟨max N₁ (max (10 ^ M) 10), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 10 ^ M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn10 : 10 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsmall : ((10 : ℝ) ^ M + 10) / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hlt : 2 * ((10 : ℝ) ^ M + 10) / ε < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hn1)
    rw [div_lt_iff₀ hε] at hlt
    linarith
  -- Upper bound: a n / n ≤ 9 / 10 + 19 / (10 * n) < 9 / 10 + ε
  have hupper : (a n : ℝ) / n - 9 / 10 < ε := by
    have ha_le := a_le_upper n
    have hdiv_ge : (n : ℝ) - 9 ≤ 10 * ((n / 10 : ℕ) : ℝ) := by
      have hnat : n ≤ 10 * (n / 10) + 9 := by omega
      have hcast : (n : ℝ) ≤ 10 * ((n / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast hnat
      linarith
    have ha_real : (a n : ℝ) ≤ (n : ℝ) + 1 - ((n / 10 : ℕ) : ℝ) := by
      have : a n + n / 10 ≤ n + 1 := by omega
      have hcast : (a n : ℝ) + ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    have ha_real2 : (a n : ℝ) ≤ (9 / 10 : ℝ) * (n : ℝ) + 19 / 10 := by linarith
    have h1 : (a n : ℝ) / (n : ℝ) ≤ 9 / 10 + (19 / 10) / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : (9 / 10 + 19 / 10 / (n : ℝ)) * (n : ℝ) = (9 / 10 : ℝ) * (n : ℝ) + 19 / 10 := by
        field_simp
      linarith
    have h2 : (19 / 10 : ℝ) / (n : ℝ) < ε / 2 := by
      calc (19 / 10 : ℝ) / (n : ℝ) ≤ ((10 : ℝ) ^ M + 10) / (n : ℝ) := by
            gcongr; have : (1 : ℝ) ≤ (10 : ℝ) ^ M := one_le_pow₀ (by norm_num); linarith
        _ < ε / 2 := hsmall
    linarith
  -- Lower bound: count non-lunar-primes in range (n + 1)
  have hlower : 9 / 10 - (a n : ℝ) / n < ε := by
    set L := Nat.log 10 n + 1
    have hL_ge : M ≤ L := by
      have : M ≤ Nat.log 10 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hnM
      omega
    have h10L_lo : 10 ^ (L - 1) ≤ n := by
      have : L - 1 = Nat.log 10 n := by omega
      rw [this]
      exact Nat.pow_log_le_self 10 (by omega)
    have h10L_hi : n < 10 ^ L := Nat.lt_pow_succ_log_self (by omega) n
    let NonPrimes := (Finset.range (n + 1)).filter (fun x => ¬ IsLunarPrime x)
    let Div10 := (Finset.range (n / 10 + 1)).image (fun m => 10 * m)
    let Small := Finset.range (10 ^ M)
    let BigBad := (Finset.Ico M (L + 1)).biUnion badExact
    have hsub_non : NonPrimes ⊆ Div10 ∪ Small ∪ BigBad := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      by_cases hmod : x % 10 = 0
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_image.2 ⟨x / 10, Finset.mem_range.2 (by omega), by omega⟩
      by_cases hsm : x < 10 ^ M
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.2 hsm))
      · refine Finset.mem_union_right _ ?_
        set ℓ := Nat.log 10 x + 1
        have hxpos : x ≠ 0 := by omega
        have hℓ_ge : M ≤ ℓ := by
          have : M ≤ Nat.log 10 x := (Nat.le_log_iff_pow_le (by omega) hxpos).2 (by omega)
          omega
        have hℓ_le : ℓ ≤ L := by
          have : Nat.log 10 x ≤ Nat.log 10 n := Nat.log_mono_right (by omega)
          omega
        refine Finset.mem_biUnion.2 ⟨ℓ, Finset.mem_Ico.2 ⟨hℓ_ge, by omega⟩, ?_⟩
        rw [badExact, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨?_, Nat.lt_pow_succ_log_self (by omega) x⟩, hmod, hx.2⟩
        have : ℓ - 1 = Nat.log 10 x := by omega
        rw [this]
        exact Nat.pow_log_le_self 10 hxpos
    have hBig_bound : (BigBad.card : ℝ) ≤ (ε / 2) * (n : ℝ) := by
      have h1 : (BigBad.card : ℝ) ≤ ∑ ℓ ∈ Finset.Ico M (L + 1), ((badExact ℓ).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.Ico M (L + 1)) (t := badExact))
      have h2 : ∑ ℓ ∈ Finset.Ico M (L + 1), ((badExact ℓ).card : ℝ) ≤
          ∑ ℓ ∈ Finset.Ico M (L + 1), ((ε / 40) * (10 : ℝ) ^ ℓ) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        exact hM ℓ (Finset.mem_Ico.1 hℓ).1
      have h3 : ∑ ℓ ∈ Finset.Ico M (L + 1), (10 : ℝ) ^ ℓ ≤ ∑ ℓ ∈ Finset.range (L + 1), (10 : ℝ) ^ ℓ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => Finset.mem_range.2 (Finset.mem_Ico.1 hℓ).2)
          (fun _ _ _ => by positivity)
      have h4 : (10 : ℝ) ^ L ≤ 10 * (n : ℝ) := by
        have hL_eq : L = (L - 1) + 1 := by omega
        have h10L_real : (10 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast h10L_lo
        calc (10 : ℝ) ^ L = 10 * (10 : ℝ) ^ (L - 1) := by conv_lhs => rw [hL_eq, pow_succ']
          _ ≤ 10 * (n : ℝ) := by gcongr
      calc (BigBad.card : ℝ)
          ≤ (ε / 40) * ∑ ℓ ∈ Finset.Ico M (L + 1), (10 : ℝ) ^ ℓ := by
            rw [Finset.mul_sum]; exact le_trans h1 h2
        _ ≤ (ε / 40) * ∑ ℓ ∈ Finset.range (L + 1), (10 : ℝ) ^ ℓ := by gcongr
        _ ≤ (ε / 40) * (2 * (10 : ℝ) ^ L) := by gcongr; exact sum_ten_pow_le L
        _ ≤ (ε / 40) * (2 * (10 * (n : ℝ))) := by gcongr
        _ = (ε / 2) * (n : ℝ) := by ring
    have hNon_le : (NonPrimes.card : ℝ) ≤ ((n / 10 : ℕ) : ℝ) + 1 + (10 : ℝ) ^ M + (BigBad.card : ℝ) := by
      have hnat : NonPrimes.card ≤ (n / 10 + 1) + 10 ^ M + BigBad.card := by
        calc NonPrimes.card
            ≤ (Div10 ∪ Small ∪ BigBad).card := Finset.card_le_card hsub_non
          _ ≤ (Div10 ∪ Small).card + BigBad.card := Finset.card_union_le _ _
          _ ≤ Div10.card + Small.card + BigBad.card := by gcongr; exact Finset.card_union_le _ _
          _ ≤ (n / 10 + 1) + 10 ^ M + BigBad.card := by
              have hd : Div10.card ≤ n / 10 + 1 := le_trans Finset.card_image_le (by rw [Finset.card_range])
              have hs : Small.card = 10 ^ M := Finset.card_range _
              omega
      have hcast : (NonPrimes.card : ℝ) ≤ (((n / 10 + 1) + 10 ^ M + BigBad.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hsum_a := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1)) (p := IsLunarPrime)
    rw [Finset.card_range] at hsum_a
    change a n + NonPrimes.card = n + 1 at hsum_a
    have ha_ge : (n : ℝ) + 1 - (NonPrimes.card : ℝ) = (a n : ℝ) := by
      have hcast : (a n : ℝ) + (NonPrimes.card : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hsum_a
      linarith
    have hdiv_le : ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) / 10 := by
      have : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
      have hcast : 10 * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have ha_lower : (9 / 10 : ℝ) * (n : ℝ) - (10 : ℝ) ^ M - (ε / 2) * (n : ℝ) ≤ (a n : ℝ) := by
      linarith
    have hdiv_n : 9 / 10 - (10 : ℝ) ^ M / (n : ℝ) - ε / 2 ≤ (a n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have : (9 / 10 - (10 : ℝ) ^ M / (n : ℝ) - ε / 2) * (n : ℝ) =
          (9 / 10 : ℝ) * (n : ℝ) - (10 : ℝ) ^ M - (ε / 2) * (n : ℝ) := by field_simp
      linarith
    have h2 : (10 : ℝ) ^ M / (n : ℝ) < ε / 2 := by
      calc (10 : ℝ) ^ M / (n : ℝ) ≤ ((10 : ℝ) ^ M + 10) / (n : ℝ) := by gcongr; linarith
        _ < ε / 2 := hsmall
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, hupper⟩

end OMA_oeis_a342676_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a342676.main :=
  OMA_oeis_a342676_proof.main_proof
