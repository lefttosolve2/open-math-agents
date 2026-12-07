import OMAStatements.S_mo_508648

namespace Proof_S_mo_508648

open Finset

private def words (q k : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ : Finset (Fin k → Fin q)).image List.ofFn

private lemma mem_words {q k : ℕ} {w : List (Fin q)} : w ∈ words q k ↔ w.length = k :=
  ⟨fun hw => by obtain ⟨_, _, rfl⟩ := mem_image.mp hw; simp,
   fun hw => by subst k; exact mem_image.mpr ⟨fun i => w[i.val], mem_univ _, List.ofFn_getElem⟩⟩

private lemma card_words (q k : ℕ) : (words q k).card = q ^ k := by
  rw [words, card_image_of_injective _ List.ofFn_injective]; simp

private def join {q : ℕ} (X Y : Finset (List (Fin q))) : Finset (List (Fin q)) :=
  (X ×ˢ Y).image fun p => p.1 ++ p.2

private lemma mem_join {q : ℕ} {X Y : Finset (List (Fin q))} {w : List (Fin q)} :
    w ∈ join X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ++ y = w := by simp [join, Finset.mem_image, and_assoc]

private lemma card_join {q k : ℕ} {X Y : Finset (List (Fin q))} (hX : X ⊆ words q k) :
    (join X Y).card = X.card * Y.card := by
  rw [← card_product, join, card_image_iff]
  intro x hx y hy h
  have hxk := mem_words.mp (hX (mem_product.mp hx).1); have hyk := mem_words.mp (hX (mem_product.mp hy).1)
  exact Prod.ext
    (by simpa only [List.take_left' hxk, List.take_left' hyk] using congrArg (List.take k) h)
    (by simpa only [List.drop_left' hxk, List.drop_left' hyk] using congrArg (List.drop k) h)

private def good {q : ℕ} (S : ℕ → Finset (List (Fin q))) (k : ℕ) : Finset (List (Fin q)) :=
  (words q k).filter fun w => ∀ i ∈ range k, w.take (i + 1) ∉ S (i + 1)

private lemma good_take {q j k : ℕ} {S : ℕ → Finset (List (Fin q))}
    (hjk : j ≤ k) {w : List (Fin q)} (hw : w ∈ good S k) : w.take j ∈ good S j := by
  obtain ⟨hw, hav⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem_words.mpr (by simp [mem_words.mp hw, min_eq_left hjk]), fun i hi => ?_⟩
  have := mem_range.mp hi
  rw [List.take_take, min_eq_left (by omega)]
  exact hav i (mem_range.mpr (by omega))

private noncomputable def density (q k : ℕ) (X : Finset (List (Fin q))) : ℝ := (X.card : ℝ) / (q : ℝ) ^ k

private lemma density_words {q : ℕ} (hq : 0 < q) (k : ℕ) : density q k (words q k) = 1 := by
  rw [density, card_words, Nat.cast_pow, div_self (by positivity)]

private lemma renewal_bound {n : ℕ} (hn : 0 < n) (d γ : ℕ → ℝ)
    (hd : ∀ i ∈ range n, 0 ≤ d i) (hγ : ∀ i, 0 ≤ γ i) (hanti : Antitone γ) (hγ0 : γ 0 = 1)
    (hrec : ∀ j < n, γ (j + 1) ≤ ∑ i ∈ range (j + 1), d i * γ (j - i)) :
    (1 - ∑ i ∈ range n, d i) * γ n ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
  let c := ∑ i ∈ range n, d i; change (1 - c) * γ n ≤ _
  by_cases hc' : c < 1
  · by_cases hc : 0 < c
    · have hb : (1 : ℝ) ≤ c⁻¹ := (one_le_inv₀ hc).2 hc'.le
      let F : ℝ → ℝ := fun t => ∑ i ∈ range n, d i * t ^ (i + 1)
      have hF1 : F 1 = c := by simp [F, c]
      have hFtop : 1 ≤ F c⁻¹ := calc
        1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
        _ = ∑ i ∈ range n, d i * c⁻¹ := sum_mul _ _ _
        _ ≤ F c⁻¹ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (by simpa only [pow_one] using pow_le_pow_right₀ hb (by omega : 1 ≤ i + 1)) (hd i hi)
      have hcont : Continuous F := by unfold F; fun_prop
      obtain ⟨t, ht, hroot⟩ := intermediate_value_Icc hb hcont.continuousOn ⟨hF1 ▸ hc'.le, hFtop⟩
      have ht1 : 1 < t := lt_of_le_of_ne ht.1 fun h => hc'.ne (by rwa [← h, hF1] at hroot)
      have ht0 : 0 < t := by linarith
      let p : ℕ → ℝ := fun i => d i * t ^ (i + 1); let g : ℕ → ℝ := fun j => γ j * t ^ j
      have hwrec : ∀ j ∈ range n, g (j + 1) ≤ ∑ i ∈ range (j + 1), p i * g (j - i) := fun j hj => by
        refine (mul_le_mul_of_nonneg_right (hrec j (mem_range.mp hj)) (by positivity)).trans_eq ?_
        rw [sum_mul]; refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi; dsimp only [p, g]; rw [show j + 1 = i + 1 + (j - i) by omega, pow_add]; ring
      have hsum := sum_le_sum hwrec
      rw [sum_range_diag_flip n fun i j => p i * g j] at hsum; simp_rw [← mul_sum] at hsum
      have htail : (∑ i ∈ range n, p i * ∑ j ∈ Ico (n - i) (n + 1), g j) ≤ 1 := by
        simp_rw [sum_Ico_eq_sub g ((Nat.sub_le n _).trans (Nat.le_succ n)), mul_sub]
        rw [sum_sub_distrib, ← sum_mul, show ∑ i ∈ range n, p i = 1 from hroot, one_mul, sum_range_succ']
        have hg0 : g 0 = 1 := by simp [g, hγ0]
        linarith
      have htail' : (∑ i ∈ range n, p i * ∑ j ∈ Ico (n - i) (n + 1), γ n * t ^ j) ≤ 1 :=
        (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hanti (by have := (mem_Ico.mp hj).2; omega)) (by positivity))
          (mul_nonneg (hd i hi) (by positivity))).trans htail
      have hgeom : (∑ i ∈ range n, p i * ∑ j ∈ Ico (n - i) (n + 1), γ n * t ^ j) * (t - 1) = (1 - c) * γ n * t ^ (n + 1) := by
        rw [sum_mul]
        calc _ = ∑ i ∈ range n, (p i * (γ n * t ^ (n + 1)) - d i * (γ n * t ^ (n + 1))) :=
              sum_congr rfl fun i hi => by
                rw [← mul_sum, mul_assoc (p i), mul_assoc (γ n), geom_sum_Ico_mul t (by omega)]
                have ha : t ^ (i + 1) * t ^ (n - i) = t ^ (n + 1) := by rw [← pow_add, show i + 1 + (n - i) = n + 1 by have := mem_range.mp hi; omega]
                rw [mul_sub, mul_sub, sub_right_inj]
                calc p i * (γ n * t ^ (n - i)) = d i * γ n * (t ^ (i + 1) * t ^ (n - i)) := by dsimp [p]; ring
                  _ = _ := by rw [ha]; ring
          _ = _ := by rw [sum_sub_distrib, ← sum_mul, ← sum_mul, show ∑ i ∈ range n, p i = 1 from hroot, one_mul]; change γ n * t ^ (n + 1) - c * (γ n * t ^ (n + 1)) = _; ring
      have hprod : (1 - c) * γ n * t ^ (n + 1) ≤ t - 1 := by
        rw [← hgeom]; simpa only [one_mul] using mul_le_mul_of_nonneg_right htail' (sub_nonneg.mpr ht1.le)
      refine ((le_div_iff₀ (by positivity : 0 < t ^ (n + 1))).mpr hprod).trans ?_
      let s : ℝ := 1 - t⁻¹
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : 0 ≤ s := sub_nonneg.mpr ((inv_le_one₀ ht0).mpr ht1.le)
      have hpow : t⁻¹ ^ n ≤ Real.exp (-((n : ℝ) * s)) := by
        rw [← mul_neg, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by simpa [s] using Real.one_sub_le_exp_neg s) _
      refine (le_div_iff₀ (mul_pos (Real.exp_pos _) hn0)).mpr ?_
      rw [show (t - 1) / t ^ (n + 1) = s * t⁻¹ ^ n by rw [pow_succ, inv_pow]; dsimp [s]; field_simp]
      calc s * t⁻¹ ^ n * (Real.exp 1 * (n : ℝ)) = ((n : ℝ) * s) * t⁻¹ ^ n * Real.exp 1 := by ring
        _ ≤ ((n : ℝ) * s) * Real.exp (-((n : ℝ) * s)) * Real.exp 1 := by gcongr
        _ ≤ 1 := by
          have h := mul_le_mul_of_nonneg_right (Real.mul_exp_neg_le_exp_neg_one ((n : ℝ) * s)) (Real.exp_nonneg 1)
          rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    · have hcz : c = 0 := le_antisymm (le_of_not_gt hc) (sum_nonneg hd)
      have hz := (sum_eq_zero_iff_of_nonneg hd).mp hcz
      have h := hrec (n - 1) (by omega); rw [show n - 1 + 1 = n by omega] at h
      rw [sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]] at h
      simp only [hcz, sub_zero, one_mul]; exact h.trans (by positivity)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hc')) (hγ n)).trans (by positivity)

private lemma avoidance_bound : type_of% @OMA.S_mo_508648.main := by
  intro n q hn A B hA hB havoid
  by_cases hne : A.Nonempty
  · have hq : 0 < q := by
      have hc := card_le_card (fun a ha => mem_words.mpr (hA a ha) : A ⊆ words q n)
      rw [card_words] at hc; by_contra! h
      have hqz : q = 0 := by omega
      simp [hqz, Nat.ne_of_gt hn] at hc; exact hne.ne_empty hc
    let S : ℕ → Finset (List (Fin q)) := fun i => A.image (List.drop (n - i))
    let loss : ℕ → Finset (List (Fin q)) := fun i => join (words q 1) (S i) \ S (i + 1)
    let α : ℕ → ℝ := fun j => density q j (S j)
    let γ : ℕ → ℝ := fun j => density q j (good S j)
    let d : ℕ → ℝ := fun i => α i - α (i + 1)
    have hSw : ∀ i ≤ n, S i ⊆ words q i := fun i hi w hw => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw; exact mem_words.mpr (by simp [hA a ha]; omega)
    have hS0 : S 0 = words q 0 := Subset.antisymm (hSw 0 (Nat.zero_le _)) fun w hw => by
      obtain ⟨a, ha⟩ := hne
      exact mem_image.mpr ⟨a, ha, (List.length_eq_zero_iff.mp (by simp [hA a ha])).trans (List.length_eq_zero_iff.mp (mem_words.mp hw)).symm⟩
    have hSj : ∀ i, i + 1 ≤ n → S (i + 1) ⊆ join (words q 1) (S i) := fun i hi w hw => by
      have hlen := mem_words.mp (hSw (i + 1) hi hw)
      refine mem_join.mpr ⟨w.take 1, mem_words.mpr (by simp [hlen]), w.drop 1, ?_, List.take_append_drop _ _⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
      exact mem_image.mpr ⟨a, ha, by rw [List.drop_drop]; congr 1; omega⟩
    have hd : ∀ i < n, density q (i + 1) (loss i) = d i := fun i hi => by
      dsimp only [d, α, density, loss]
      rw [card_sdiff_of_subset (hSj i (by omega)), Nat.cast_sub (card_le_card (hSj i (by omega))),
        card_join Subset.rfl, card_words, Nat.cast_mul, Nat.cast_pow, pow_one, sub_div]
      congr 1; rw [pow_succ]; field_simp
    have hanti : Antitone γ := fun j k hjk => by
      have hsub : good S k ⊆ join (good S j) (words q (k - j)) := fun w hw =>
        mem_join.mpr ⟨_, good_take hjk hw, _, mem_words.mpr (by simp [mem_words.mp (mem_filter.mp hw).1]), List.take_append_drop j w⟩
      have hc := card_le_card hsub; rw [card_join (show good S j ⊆ words q j from filter_subset _ _), card_words] at hc
      have hc' : ((good S k).card : ℝ) ≤ (good S j).card * (q : ℝ) ^ (k - j) := by exact_mod_cast hc
      dsimp only [γ, density]; refine (div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ k)).mpr (hc'.trans_eq ?_)
      rw [show (q : ℝ) ^ k = (q : ℝ) ^ j * (q : ℝ) ^ (k - j) by rw [← pow_add, show j + (k - j) = k by omega]]; field_simp
    have hr : ∀ j < n, γ (j + 1) ≤ ∑ i ∈ range (j + 1), d i * γ (j - i) := fun j hj => by
      classical
      have hcov : good S (j + 1) ⊆ (range (j + 1)).biUnion fun i => join (good S (j - i)) (loss i) := fun w hw => by
        obtain ⟨hwW, hav⟩ := mem_filter.mp hw; have hwlen := mem_words.mp hwW
        let P : ℕ → Prop := fun i => w.drop (j - i) ∉ S (i + 1)
        have hj : P j := by simpa [P, List.take_of_length_le (show w.length ≤ j + 1 by omega)] using hav j (mem_range.mpr (by omega))
        have hex : ∃ i, P i := ⟨j, hj⟩
        let i := Nat.find hex; have hij : i ≤ j := Nat.find_min' hex hj
        have hprev : (w.drop (j - i)).drop 1 ∈ S i := by
          rw [List.drop_drop]; by_cases hz : i = 0
          · rw [hz, hS0]; exact mem_words.mpr (by simp [hwlen])
          · have ht : w.drop (j - (i - 1)) ∈ S (i - 1 + 1) := not_not.mp (Nat.find_min hex (show i - 1 < i by omega))
            simpa only [show j - i + 1 = j - (i - 1) by omega, show i - 1 + 1 = i by omega] using ht
        have hlen : (w.drop (j - i)).length = i + 1 := by simp [hwlen]; omega
        exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_join.mpr ⟨w.take (j - i), good_take (by omega) hw,
          w.drop (j - i), mem_sdiff.mpr ⟨mem_join.mpr ⟨_, mem_words.mpr (by simp [hlen]), _, hprev, List.take_append_drop _ _⟩,
          Nat.find_spec hex⟩, List.take_append_drop _ _⟩⟩
      have hc' : ((good S (j + 1)).card : ℝ) ≤ ∑ i ∈ range (j + 1), ((join (good S (j - i)) (loss i)).card : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      refine (div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ (j + 1))).mpr (hc'.trans_eq ?_)
      rw [sum_mul]; refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [← hd i (by omega), card_join (show good S (j - i) ⊆ words q (j - i) from filter_subset _ _), Nat.cast_mul]; dsimp only [γ, density]
      rw [← mul_div_mul_comm, ← pow_add, show i + 1 + (j - i) = j + 1 by omega, div_mul_cancel₀ _ (by positivity), mul_comm]
    have h := renewal_bound hn d γ (fun i hi => hd i (mem_range.mp hi) ▸ by unfold density; positivity)
      (fun _ => by dsimp only [γ, density]; positivity) hanti (by simpa [γ, good] using density_words hq 0) hr
    have hα0 : α 0 = 1 := by simp only [α, hS0, density_words hq]
    rw [show ∑ i ∈ range n, d i = 1 - α n by change ∑ i ∈ range n, (α i - α (i + 1)) = _; rw [sum_range_sub', hα0], sub_sub_cancel] at h
    have hBB : B ⊆ good S n := fun b hb => mem_filter.mpr ⟨mem_words.mpr (hB b hb), fun i hi hm => by
      obtain ⟨a, ha, he⟩ := mem_image.mp hm; exact havoid a ha b hb (i + 1) (by omega) (mem_range.mp hi) he⟩
    have hBγ : density q n B ≤ γ n := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hBB) (by positivity)
    have hb := (mul_le_mul_of_nonneg_left hBγ (by unfold α density; positivity)).trans h
    have hSn : S n = A := by ext w; simp [S]
    have hb' : ((A.card : ℝ) * B.card) / (q : ℝ) ^ (2 * n) ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
      simpa only [α, hSn, density, div_mul_div_comm, ← pow_add, two_mul] using hb
    calc _ ≤ (1 / (Real.exp 1 * (n : ℝ))) * (q : ℝ) ^ (2 * n) := (div_le_iff₀ (by positivity)).mp hb'
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]; positivity

end Proof_S_mo_508648

theorem OMA.solution : type_of% @OMA.S_mo_508648.main := Proof_S_mo_508648.avoidance_bound
