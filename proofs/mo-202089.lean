import OMAStatements.S_mo_202089

namespace OMA.P_mo_202089

private lemma part1 :
    ∀ m n t : ℕ, 1 ≤ t → t ≤ n →
      (∀ E : Finset (Fin m × Fin n), m * (t - 1) < E.card → OMA.S_mo_202089.HasSubboard E 1 t) ∧
      (∃ E : Finset (Fin m × Fin n), E.card = m * (t - 1) ∧ ¬ OMA.S_mo_202089.HasSubboard E 1 t) := by
  intro m n t ht htn
  constructor
  · intro E hE
    let rowSlice : Fin m → Finset (Fin m × Fin n) := fun r => E.filter (fun p => p.1 = r)
    have hsum : ∑ r : Fin m, (rowSlice r).card = E.card := by
      simpa [rowSlice] using Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := E) (t := (Finset.univ : Finset (Fin m)))
        (fun x _ => Finset.mem_univ x.1) |>.symm
    have hlt_sum : ∑ _r : Fin m, (t - 1) < ∑ r : Fin m, (rowSlice r).card := by
      rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      exact hE
    obtain ⟨r, _, hr⟩ := Finset.exists_lt_of_sum_lt hlt_sum
    have hr_ge : t ≤ (rowSlice r).card := by omega
    let B0 : Finset (Fin n) := (rowSlice r).image Prod.snd
    have hB0_card : B0.card = (rowSlice r).card := by
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
      have h1 : p₁.1 = r := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = r := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    obtain ⟨B, hBB0, hBcard⟩ := Finset.exists_subset_card_eq (hB0_card.symm ▸ hr_ge)
    refine ⟨{r}, B, Finset.card_singleton r, hBcard, ?_⟩
    intro p hp
    rw [Finset.mem_product, Finset.mem_singleton] at hp
    rcases hp with ⟨rfl, hb⟩
    have hb0 : p.2 ∈ B0 := hBB0 hb
    rcases Finset.mem_image.mp hb0 with ⟨q, hq, hq2⟩
    have hq_mem : q ∈ E := (Finset.mem_filter.mp hq).1
    have hq_fst : q.1 = p.1 := (Finset.mem_filter.mp hq).2
    have hqp : q = p := Prod.ext hq_fst hq2
    rwa [← hqp]
  · let colPrefix : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 < t - 1)
    have hcol_card : colPrefix.card = t - 1 := by
      have heq : colPrefix = Finset.image (Fin.castLE (by omega : t - 1 ≤ n)) Finset.univ := by
        ext j
        simp only [colPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff, Fin.val_castLE]
        constructor
        · intro hj
          exact ⟨⟨j.1, hj⟩, rfl⟩
        · rintro ⟨k, hk⟩
          rw [← hk]
          exact k.2
      rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
    refine ⟨Finset.univ ×ˢ colPrefix, ?_, ?_⟩
    · rw [Finset.card_product, Finset.card_fin, hcol_card]
    · rintro ⟨A, B, hA, hB, hAB⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hsub : B ⊆ colPrefix := by
        intro b hb
        have hmem := hAB ((Finset.mem_product (p := (a, b))).mpr ⟨ha, hb⟩)
        exact (Finset.mem_product.mp hmem).2
      have hle := Finset.card_le_card hsub
      rw [hB, hcol_card] at hle
      omega

private lemma double_counting_bound :
    ∀ m n s t : ℕ, 1 ≤ s → 1 ≤ t →
      ∀ E : Finset (Fin m × Fin n), ¬ OMA.S_mo_202089.HasSubboard E s t →
        ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s ≤
          (t - 1) * Nat.choose m s := by
  intro m n s t _ ht E hfree
  let colRows : Fin n → Finset (Fin m) := fun c => (E.filter (fun p => p.2 = c)).image Prod.fst
  have hcol_card : ∀ c, (colRows c).card = (E.filter (fun p => p.2 = c)).card := by
    intro c
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
  let S_A : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard s
  let rel : Finset (Fin m) → Fin n → Prop := fun A c => A ×ˢ ({c} : Finset (Fin n)) ⊆ E
  have hLHS : ∑ c : Fin n, Nat.choose ((E.filter (fun p => p.2 = c)).card) s =
      ∑ c : Fin n, ∑ A ∈ S_A, if rel A c then 1 else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hcol_card c, ← Finset.card_powersetCard s (colRows c)]
    have hfilt : (colRows c).powersetCard s = S_A.filter (fun A => rel A c) := by
      ext A
      simp only [S_A, Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hsub, hcard⟩
        refine ⟨hcard, fun p hp => ?_⟩
        rw [Finset.mem_product, Finset.mem_singleton] at hp
        rcases hp with ⟨hp1, rfl⟩
        rcases Finset.mem_image.mp (hsub hp1) with ⟨q, hq, hq1⟩
        have hqE : q ∈ E := (Finset.mem_filter.mp hq).1
        have hq2 : q.2 = p.2 := (Finset.mem_filter.mp hq).2
        rwa [← Prod.ext hq1 hq2]
      · rintro ⟨hcard, hrel⟩
        refine ⟨fun r hr => ?_, hcard⟩
        have hrE : (r, c) ∈ E := hrel (Finset.mem_product.mpr ⟨hr, Finset.mem_singleton_self c⟩)
        exact Finset.mem_image.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨hrE, rfl⟩, rfl⟩
    rw [hfilt, Finset.card_filter]
  rw [hLHS, Finset.sum_comm]
  have hRHS_card : (t - 1) * Nat.choose m s = ∑ _A ∈ S_A, (t - 1) := by
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul, mul_comm]
  rw [hRHS_card]
  refine Finset.sum_le_sum fun A hA => ?_
  have hA_card : A.card = s := (Finset.mem_powersetCard.mp hA).2
  rw [← Finset.card_filter]
  by_contra hgt
  have hge : t ≤ ((Finset.univ : Finset (Fin n)).filter (fun c => rel A c)).card := by
    have := Nat.lt_of_not_le hgt
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
  apply hfree
  refine ⟨A, B, hA_card, hBcard, fun p hp => ?_⟩
  rw [Finset.mem_product] at hp
  have hpB := (Finset.mem_filter.mp (hBsub hp.2)).2
  exact hpB (Finset.mem_product.mpr ⟨hp.1, Finset.mem_singleton_self p.2⟩)

private lemma desc_pow_le : ∀ d s : ℕ, 1 ≤ s → s ≤ d → (d - (s - 1)) ^ s ≤ Nat.descFactorial d s := by
  intro d s hs hsd
  have hgen : ∀ j ≤ s, (d - (s - 1)) ^ j ≤ Nat.descFactorial d j := by
    intro j hj
    induction j with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ s := Nat.le_of_succ_le hj
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (d - k)]
      have hle : d - (s - 1) ≤ d - k := Nat.sub_le_sub_left (by omega) d
      exact Nat.mul_le_mul (ih hk) hle
  exact hgen s le_rfl

private lemma kst_real_bound :
    ∀ m n s t : ℕ, 1 ≤ s → 1 ≤ t →
      ∀ E : Finset (Fin m × Fin n), ¬ OMA.S_mo_202089.HasSubboard E s t →
        (E.card : ℝ) ≤
          ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
            ((s : ℝ) - 1) * (n : ℝ) := by
  intro m n s t hs ht E hfree
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE0 : E = ∅ := by
      ext p
      exact Fin.elim0 p.2
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    simp only [hE0, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht1 _) (Nat.cast_nonneg m))
      (Real.rpow_nonneg le_rfl _)
  · let deg : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card
    have hE_sum : (E.card : ℝ) = ∑ c : Fin n, (deg c : ℝ) := by
      have hnat : ∑ c : Fin n, deg c = E.card := by
        simpa [deg] using (Finset.card_eq_sum_card_fiberwise
          (f := Prod.snd) (s := E) (t := (Finset.univ : Finset (Fin n)))
          (fun x _ => Finset.mem_univ x.2)).symm
      rw [← hnat, Nat.cast_sum]
    let y : Fin n → ℝ := fun c => max 0 ((deg c : ℝ) - ((s : ℝ) - 1))
    have hy_nonneg : ∀ c, 0 ≤ y c := fun _ => le_max_left _ _
    have hdeg_le : ∀ c, (deg c : ℝ) ≤ y c + ((s : ℝ) - 1) := fun c => by
      have := le_max_right (0 : ℝ) ((deg c : ℝ) - ((s : ℝ) - 1))
      linarith
    have hy_pow_le : ∀ c, y c ^ s ≤ (Nat.factorial s : ℝ) * (Nat.choose (deg c) s : ℝ) := by
      intro c
      by_cases hc : s ≤ deg c
      · have hy_eq : y c = ((deg c - (s - 1) : ℕ) : ℝ) := by
          dsimp only [y]
          have h1 : (0 : ℝ) ≤ (deg c : ℝ) - ((s : ℝ) - 1) := by
            have : (s : ℝ) ≤ deg c := Nat.cast_le.mpr hc
            linarith
          rw [max_eq_right h1, Nat.cast_sub (le_trans (Nat.sub_le s 1) hc), Nat.cast_sub hs, Nat.cast_one]
        rw [hy_eq, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.cast_le.mpr (desc_pow_le (deg c) s hs hc)
      · have h0 : y c = 0 := by
          dsimp only [y]
          have hle : (deg c : ℝ) - ((s : ℝ) - 1) ≤ 0 := by
            have : (deg c : ℝ) + 1 ≤ s := by
              have := Nat.lt_of_not_ge hc
              exact_mod_cast this
            linarith
          exact max_eq_left hle
        rw [h0, zero_pow (Nat.ne_of_gt hs)]
        positivity
    let Y : ℝ := ∑ c : Fin n, y c
    have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun c _ => hy_nonneg c
    have hE_le_Y : (E.card : ℝ) ≤ Y + ((s : ℝ) - 1) * (n : ℝ) := by
      rw [hE_sum]
      calc
        ∑ c : Fin n, (deg c : ℝ) ≤ ∑ c : Fin n, (y c + ((s : ℝ) - 1)) :=
          Finset.sum_le_sum fun c _ => hdeg_le c
        _ = Y + ((s : ℝ) - 1) * (n : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
    have hdc := double_counting_bound m n s t hs ht E hfree
    have hdc_real : ∑ c : Fin n, (Nat.choose (deg c) s : ℝ) ≤ ((t : ℝ) - 1) * (Nat.choose m s : ℝ) := by
      have hcast : (∑ c : Fin n, (Nat.choose (deg c) s : ℝ)) =
          ((∑ c : Fin n, Nat.choose (deg c) s : ℕ) : ℝ) := by simp [deg]
      rw [hcast]
      have := (Nat.cast_le (α := ℝ)).mpr hdc
      rw [Nat.cast_mul, Nat.cast_sub ht, Nat.cast_one] at this
      exact this
    have hY_pow : Y ^ s ≤ (n : ℝ) ^ (s - 1) * ∑ c : Fin n, y c ^ s := by
      have htang : ∀ x a : ℝ, 0 ≤ x → 0 ≤ a → ∀ k : ℕ, 1 ≤ k →
          a ^ k + (k : ℝ) * a ^ (k - 1) * (x - a) ≤ x ^ k := by
        intro x a hx ha k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k' =>
            have hih : a ^ (k' + 1) + ((k' + 1 : ℕ) : ℝ) * a ^ k' * (x - a) ≤ x ^ (k' + 1) := by
              simpa [Nat.add_sub_cancel] using ih (by omega)
            have hx_mul := mul_le_mul_of_nonneg_left hih hx
            have h1 : x * (a ^ (k' + 1) + ((k' + 1 : ℕ) : ℝ) * a ^ k' * (x - a)) =
                (a ^ (k' + 1 + 1) + ((k' + 1 + 1 : ℕ) : ℝ) * a ^ (k' + 1) * (x - a)) +
                ((k' + 1 : ℕ) : ℝ) * a ^ k' * (x - a) ^ 2 := by
              push_cast
              ring
            have hnonneg : 0 ≤ ((k' + 1 : ℕ) : ℝ) * a ^ k' * (x - a) ^ 2 := by positivity
            have hpow : x * x ^ (k' + 1) = x ^ (k' + 1 + 1) := by ring
            simp only [Nat.add_sub_cancel]
            linarith [hx_mul, h1, hnonneg, hpow]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let a : ℝ := Y / (n : ℝ)
      have ha : 0 ≤ a := div_nonneg hY_nonneg hn_pos.le
      have hsum_tang : ∑ c : Fin n, (a ^ s + (s : ℝ) * a ^ (s - 1) * (y c - a)) ≤
          ∑ c : Fin n, y c ^ s :=
        Finset.sum_le_sum fun c _ => htang (y c) a (hy_nonneg c) ha s hs
      have hLHS_sum : ∑ c : Fin n, (a ^ s + (s : ℝ) * a ^ (s - 1) * (y c - a)) =
          (n : ℝ) * a ^ s := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        have hY_eq : ∑ c : Fin n, y c - (n : ℝ) * a = 0 := by
          change Y - (n : ℝ) * (Y / (n : ℝ)) = 0
          rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
        rw [hY_eq, mul_zero, add_zero]
      rw [hLHS_sum] at hsum_tang
      have hmul := mul_le_mul_of_nonneg_left hsum_tang (pow_nonneg hn_pos.le (s - 1))
      have hpow_eq : (n : ℝ) ^ (s - 1) * ((n : ℝ) * a ^ s) = Y ^ s := by
        have hs_eq : (n : ℝ) ^ (s - 1) * (n : ℝ) = (n : ℝ) ^ s := by
          cases s with
          | zero => omega
          | succ k => simp [pow_succ]
        change (n : ℝ) ^ (s - 1) * ((n : ℝ) * (Y / (n : ℝ)) ^ s) = Y ^ s
        rw [div_pow, ← mul_assoc, hs_eq, mul_div_cancel₀ _ (pow_pos hn_pos s).ne']
      linarith [hmul, hpow_eq]
    have hsum_y_pow : ∑ c : Fin n, y c ^ s ≤ (Nat.factorial s : ℝ) * (((t : ℝ) - 1) * (Nat.choose m s : ℝ)) := by
      calc
        ∑ c : Fin n, y c ^ s ≤ ∑ c : Fin n, (Nat.factorial s : ℝ) * (Nat.choose (deg c) s : ℝ) :=
          Finset.sum_le_sum fun c _ => hy_pow_le c
        _ = (Nat.factorial s : ℝ) * ∑ c : Fin n, (Nat.choose (deg c) s : ℝ) := by
          rw [← Finset.mul_sum]
        _ ≤ (Nat.factorial s : ℝ) * (((t : ℝ) - 1) * (Nat.choose m s : ℝ)) :=
          mul_le_mul_of_nonneg_left hdc_real (Nat.cast_nonneg _)
    have hm_bound : (Nat.factorial s : ℝ) * (Nat.choose m s : ℝ) ≤ (m : ℝ) ^ s := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_pow]
      exact Nat.cast_le.mpr (Nat.descFactorial_le_pow m s)
    have hY_pow2 : Y ^ s ≤ ((t : ℝ) - 1) * (m : ℝ) ^ s * (n : ℝ) ^ (s - 1) := by
      have ht1 : 0 ≤ (t : ℝ) - 1 := by
        have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        linarith
      calc
        Y ^ s ≤ (n : ℝ) ^ (s - 1) * ((Nat.factorial s : ℝ) * (((t : ℝ) - 1) * (Nat.choose m s : ℝ))) :=
          hY_pow.trans (mul_le_mul_of_nonneg_left hsum_y_pow (pow_nonneg (Nat.cast_nonneg n) _))
        _ = (n : ℝ) ^ (s - 1) * ((t : ℝ) - 1) * ((Nat.factorial s : ℝ) * (Nat.choose m s : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ (s - 1) * ((t : ℝ) - 1) * (m : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left hm_bound (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) ht1)
        _ = ((t : ℝ) - 1) * (m : ℝ) ^ s * (n : ℝ) ^ (s - 1) := by ring
    have hs_pos_r : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hrpow : (Y ^ s) ^ (1 / (s : ℝ)) ≤
        (((t : ℝ) - 1) * (m : ℝ) ^ s * (n : ℝ) ^ (s - 1)) ^ (1 / (s : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hY_nonneg s) hY_pow2 (by positivity)
    have hY_lhs : (Y ^ s) ^ (1 / (s : ℝ)) = Y := by
      rw [← Real.rpow_natCast Y s, ← Real.rpow_mul hY_nonneg, mul_one_div_cancel hs_pos_r.ne',
        Real.rpow_one]
    have ht1 : 0 ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hRHS_eq : (((t : ℝ) - 1) * (m : ℝ) ^ s * (n : ℝ) ^ (s - 1)) ^ (1 / (s : ℝ)) =
        ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by
      rw [Real.mul_rpow (mul_nonneg ht1 (pow_nonneg hm0 s)) (pow_nonneg hn0 _),
        Real.mul_rpow ht1 (pow_nonneg hm0 s)]
      have hm_rpow : ((m : ℝ) ^ s) ^ (1 / (s : ℝ)) = (m : ℝ) := by
        rw [← Real.rpow_natCast (m : ℝ) s, ← Real.rpow_mul hm0, mul_one_div_cancel hs_pos_r.ne',
          Real.rpow_one]
      have hn_rpow : ((n : ℝ) ^ (s - 1)) ^ (1 / (s : ℝ)) = (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) (s - 1), ← Real.rpow_mul hn0, Nat.cast_sub hs, Nat.cast_one]
        congr 1
        field_simp [hs_pos_r.ne']
      rw [hm_rpow, hn_rpow]
    rw [hY_lhs, hRHS_eq] at hrpow
    linarith [hE_le_Y, hrpow]

private lemma reiman_bound :
    ∀ m n : ℕ, 0 < n →
      ∀ E : Finset (Fin m × Fin n), ¬ OMA.S_mo_202089.HasSubboard E 2 2 →
        (E.card : ℝ) ≤
          ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
  intro m n hn E hfree
  let deg : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card
  have hE_sum : (E.card : ℝ) = ∑ c : Fin n, (deg c : ℝ) := by
    have hnat : ∑ c : Fin n, deg c = E.card := by
      simpa [deg] using (Finset.card_eq_sum_card_fiberwise
        (f := Prod.snd) (s := E) (t := (Finset.univ : Finset (Fin n)))
        (fun x _ => Finset.mem_univ x.2)).symm
    rw [← hnat, Nat.cast_sum]
  have hdc := double_counting_bound m n 2 2 (by omega) (by omega) E hfree
  have hdc2 : ∑ c : Fin n, deg c * (deg c - 1) ≤ m * (m - 1) := by
    have hnat : ∀ k : ℕ, 2 * Nat.choose k 2 = k * (k - 1) := fun k => by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hmul : 2 * ∑ c : Fin n, Nat.choose (deg c) 2 ≤ 2 * Nat.choose m 2 := by
      simpa [deg] using Nat.mul_le_mul_left 2 hdc
    rw [Finset.mul_sum] at hmul
    simp_rw [hnat] at hmul
    exact hmul
  have hreal_dc : ∑ c : Fin n, ((deg c : ℝ) ^ 2 - (deg c : ℝ)) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have hcast : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := fun k => by
      cases k with
      | zero => simp
      | succ k => push_cast; ring
    have hcast_le := (Nat.cast_le (α := ℝ)).mpr hdc2
    rw [Nat.cast_sum] at hcast_le
    simp_rw [hcast] at hcast_le
    have hmr : (m : ℝ) ^ 2 - (m : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by ring
    rwa [hmr] at hcast_le
  have hsum_sq : ∑ c : Fin n, (deg c : ℝ) ^ 2 ≤ (E.card : ℝ) + (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Finset.sum_sub_distrib, ← hE_sum] at hreal_dc
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun c => (deg c : ℝ))
  rw [Finset.card_fin, ← hE_sum] at hcs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hquad : (E.card : ℝ) ^ 2 ≤ (n : ℝ) * ((E.card : ℝ) + (m : ℝ) * ((m : ℝ) - 1)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum_sq hn_pos.le)
  have hsq : (2 * (E.card : ℝ) - (n : ℝ)) ^ 2 ≤
      (n : ℝ) ^ 2 * (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) := by
    have hrhs : (n : ℝ) ^ 2 * (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) =
        (n : ℝ) ^ 2 + 4 * (n : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
      field_simp [hn_pos.ne']
    rw [hrhs]
    nlinarith [hquad]
  have hsqrt : 2 * (E.card : ℝ) - (n : ℝ) ≤
      (n : ℝ) * Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) := by
    have hr1 : 0 ≤ 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := by
      have hm_prod : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by
            push_cast
            linarith
          exact mul_nonneg (Nat.cast_nonneg _) hk1
      have hnum : 0 ≤ 4 * (m : ℝ) * ((m : ℝ) - 1) := by
        rw [mul_assoc]
        exact mul_nonneg (by norm_num) hm_prod
      positivity
    have hr2 : (n : ℝ) * Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) =
        Real.sqrt ((n : ℝ) ^ 2 * (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
    rw [hr2]
    exact Real.le_sqrt_of_sq_le hsq
  linarith

end OMA.P_mo_202089

/-- Complete proof of Zarankiewicz / Kővári–Sós–Turán / Reiman bounds and `z(7, 7; 2, 2) = 22`. -/
theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  refine ⟨OMA.P_mo_202089.part1, ?_, OMA.P_mo_202089.reiman_bound, ?_⟩
  · intro m n s t hs ht E hfree
    refine ⟨OMA.P_mo_202089.double_counting_bound m n s t hs ht E hfree,
      OMA.P_mo_202089.kst_real_bound m n s t hs ht E hfree, ?_⟩
    let E' : Finset (Fin n × Fin m) := E.map ⟨Prod.swap, Prod.swap_injective⟩
    have hfree' : ¬ OMA.S_mo_202089.HasSubboard E' t s := by
      rintro ⟨B, A, hB, hA, hBA⟩
      apply hfree
      refine ⟨A, B, hA, hB, fun p hp => ?_⟩
      have hp' := hBA ((Finset.mem_product (p := (p.2, p.1))).mpr
        ⟨(Finset.mem_product.mp hp).2, (Finset.mem_product.mp hp).1⟩)
      rcases Finset.mem_map.mp hp' with ⟨q, hq, hq_swap⟩
      have hqp : q = p := by
        rcases p with ⟨a, b⟩
        rcases q with ⟨a', b'⟩
        simp only [Function.Embedding.coeFn_mk, Prod.swap_prod_mk, Prod.mk.injEq] at hq_swap
        exact Prod.ext hq_swap.2 hq_swap.1
      rwa [← hqp]
    have hcard' : E'.card = E.card := Finset.card_map _
    have hk := OMA.P_mo_202089.kst_real_bound n m t s ht hs E' hfree'
    rwa [hcard'] at hk
  · constructor
    · intro E hE
      by_contra hfree
      have hrb := OMA.P_mo_202089.reiman_bound 7 7 (by norm_num) E hfree
      simp only [Nat.cast_ofNat] at hrb
      have hval : ((7 : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (7 : ℝ) * ((7 : ℝ) - 1) / (7 : ℝ))) = 21 := by
        have h25 : 1 + 4 * (7 : ℝ) * ((7 : ℝ) - 1) / (7 : ℝ) = 5 ^ 2 := by norm_num
        rw [h25, Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hval] at hrb
      have hE_r : (22 : ℝ) ≤ E.card := by exact_mod_cast hE
      linarith
    · let E : Finset (Fin 7 × Fin 7) :=
        Finset.univ.filter fun p : Fin 7 × Fin 7 =>
          p.2 - p.1 = 0 ∨ p.2 - p.1 = 1 ∨ p.2 - p.1 = 3
      refine ⟨E, by decide, ?_⟩
      rintro ⟨A, B, hA, hB, hAB⟩
      rw [Finset.card_eq_two] at hA hB
      rcases hA with ⟨a₁, a₂, ha, rfl⟩
      rcases hB with ⟨b₁, b₂, hb, rfl⟩
      have hcheck : ∀ x₁ x₂ y₁ y₂ : Fin 7, x₁ ≠ x₂ → y₁ ≠ y₂ →
          ¬ ((x₁, y₁) ∈ E ∧ (x₁, y₂) ∈ E ∧ (x₂, y₁) ∈ E ∧ (x₂, y₂) ∈ E) := by
        decide
      exact hcheck a₁ a₂ b₁ b₂ ha hb
        ⟨hAB (Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩),
         hAB (Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,
           Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
         hAB (Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
           Finset.mem_insert_self _ _⟩),
         hAB (Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
           Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩
