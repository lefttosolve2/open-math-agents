import OMAStatements.S_mo_415866

open Set Filter
open scoped Topology NNReal ENNReal BigOperators

namespace OMA.S_mo_415866

noncomputable def scale (b : ℕ) : ℝ := 2 * ((b : ℝ) + 2)
noncomputable def intervalLength (b n : ℕ) : ℝ := 1 / (scale b)^n
noncomputable def constant (b : ℕ) : ℝ := 1 / (4 * (scale b)^2)
noncomputable def rationalPoint (p : ℤ) (q : ℕ) : ℝ := (p : ℝ) / q

def firstBand (b n q : ℕ) : Prop :=
  0 < q ∧ 4 * (q : ℝ)^2 < (scale b)^n ∧
    ∀ m < n, (scale b)^m ≤ 4 * (q : ℝ)^2

noncomputable def childLeft (b n : ℕ) (a : ℝ) (i : Fin (b + 2)) : ℝ :=
  a + 2 * (i.val : ℝ) * intervalLength b (n+1)

def lost (b n : ℕ) (a : ℝ) (i : Fin (b + 2)) : Prop :=
  ∃ (x : ℝ), x ∈ Icc (childLeft b n a i) (childLeft b n a i + intervalLength b (n+1)) ∧
    ∃ (p : ℤ) (q : ℕ), firstBand b n q ∧ |x - rationalPoint p q| ≤ constant b / (q : ℝ)^2

lemma scale_large (b : ℕ) : 4 ≤ scale b := by
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) b]

lemma length_pos (b n : ℕ) : 0 < intervalLength b n := by
  have h : 0 < scale b := by linarith [scale_large b]
  exact one_div_pos.mpr (pow_pos h n)

lemma length_step (b n : ℕ) :
    intervalLength b n = scale b * intervalLength b (n + 1) := by
  have h : 0 < scale b := by linarith [scale_large b]
  unfold intervalLength
  rw [pow_succ]
  field_simp [h.ne']

lemma child_contained (b n : ℕ) (a : ℝ) (i : Fin (b + 2)) :
    a ≤ childLeft b n a i ∧
      childLeft b n a i + intervalLength b (n + 1) ≤ a + intervalLength b n := by
  have hp := (length_pos b (n+1)).le
  have hi : (i.val : ℝ) + 1 ≤ (b : ℝ) + 2 := by
    exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have h := mul_le_mul_of_nonneg_right (show 2 * (i.val : ℝ) + 1 ≤ scale b by unfold scale; linarith) hp
  rw [length_step b n]
  unfold childLeft
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

lemma band_exists (b q : ℕ) (hq : 0 < q) : ∃ n, firstBand b n q := by
  have hR : 1 < scale b := by linarith [scale_large b]
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (4 * (q : ℝ)^2) hR
  classical
  let H : ∃ k : ℕ, 4 * (q : ℝ)^2 < scale b ^ k := ⟨n,h⟩
  refine ⟨Nat.find H, hq, Nat.find_spec H, fun m hm => ?_⟩
  exact le_of_not_gt (Nat.find_min H hm)

lemma small_forbidden_radius {b n q : ℕ} (h : firstBand b n q) :
    constant b / (q : ℝ)^2 ≤ intervalLength b (n+1) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast h.1
  have hq0 : 0 < (q : ℝ) := by linarith
  have hR : 0 < scale b := by linarith [scale_large b]
  cases n with
  | zero =>
    have ht := h.2.1
    rw [pow_zero] at ht
    nlinarith only [ht, hq, mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ (q : ℝ) + 1 by positivity)]
  | succ m =>
    have h₀ := h.2.2 m (Nat.lt_succ_self m)
    unfold constant intervalLength
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simp only [one_mul, Nat.succ_eq_add_one, pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (scale b))]

lemma rational_separated {p r : ℤ} {q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hne : rationalPoint p q ≠ rationalPoint r s) :
    1 / ((q : ℝ) * (s : ℝ)) ≤ |rationalPoint p q - rationalPoint r s| := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have he : rationalPoint p q - rationalPoint r s =
      ((p : ℝ) * (s : ℝ) - (r : ℝ) * (q : ℝ)) / ((q : ℝ) * (s : ℝ)) := by
    unfold rationalPoint
    field_simp
  have hi : p * (s : ℤ) - r * (q : ℤ) ≠ 0 := by
    intro hz
    have hz' : (p : ℝ) * (s : ℝ) - (r : ℝ) * (q : ℝ) = 0 := by exact_mod_cast hz
    exact hne (sub_eq_zero.mp (by rw [he, hz', zero_div]))
  have h1 : (1 : ℤ) ≤ |p * (s : ℤ) - r * (q : ℤ)| := by
    have hpos := abs_pos.mpr hi
    omega
  have h1' : (1 : ℝ) ≤ |(p : ℝ) * (s : ℝ) - (r : ℝ) * (q : ℝ)| := by exact_mod_cast h1
  rw [he, abs_div, abs_of_pos (mul_pos hqR hsR)]
  exact div_le_div_of_nonneg_right h1' (mul_pos hqR hsR).le

lemma band_separated {b n q s : ℕ} {p r : ℤ}
    (hq : firstBand b n q) (hs : firstBand b n s)
    (hne : rationalPoint p q ≠ rationalPoint r s) :
    4 * intervalLength b n < |rationalPoint p q - rationalPoint r s| := by
  apply lt_of_lt_of_le _ (rational_separated hq.1 hs.1 hne)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.1
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs.1
  unfold intervalLength
  rw [mul_one_div]
  exact (div_lt_div_iff₀ (by have hR := scale_large b; positivity) (mul_pos hqR hsR)).2
    (by nlinarith only [hq.2.1, hs.2.1, sq_nonneg ((q : ℝ) - (s : ℝ))])

lemma lost_slots_close {b n : ℕ} {a : ℝ} {i j : Fin (b+2)}
    (hi : lost b n a i) (hj : lost b n a j) : j.val < i.val + 2 := by
  obtain ⟨x, hx, p, q, hq, hpx⟩ := hi
  obtain ⟨y, hy, r, s, hs, hry⟩ := hj
  have hXp := (abs_le.mp (hpx.trans (small_forbidden_radius hq)))
  have hYr := (abs_le.mp (hry.trans (small_forbidden_radius hs)))
  have hxP₀ := (child_contained b n a i).1.trans hx.1
  have hxP₁ := hx.2.trans (child_contained b n a i).2
  have hyP₀ := (child_contained b n a j).1.trans hy.1
  have hyP₁ := hy.2.trans (child_contained b n a j).2
  have hl := length_pos b (n+1)
  have hlen : intervalLength b (n+1) ≤ intervalLength b n := by
    rw [length_step b n]
    exact le_mul_of_one_le_left hl.le (by linarith [scale_large b])
  have he : rationalPoint p q = rationalPoint r s := by
    by_contra hne
    have hrange : |rationalPoint p q - rationalPoint r s| ≤ 3 * intervalLength b n :=
      abs_le.mpr ⟨by linarith [hXp.1, hYr.2], by linarith [hXp.2, hYr.1]⟩
    linarith [band_separated hq hs hne, length_pos b n]
  by_contra ht
  have hij : (i.val : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast (le_of_not_gt ht)
  have hmul := mul_le_mul_of_nonneg_right hij hl.le
  have hx' := hx.2
  have hy' := hy.1
  unfold childLeft at hx' hy'
  linarith [hXp.1, hYr.2]

lemma enough_slots (b n : ℕ) (a : ℝ) :
    ∃ f : Fin b ↪ Fin (b+2), ∀ j, ¬ lost b n a (f j) := by
  classical
  let bad := (Finset.univ : Finset (Fin (b+2))).filter (lost b n a)
  let good := (Finset.univ : Finset (Fin (b+2))).filter (fun i => ¬ lost b n a i)
  let parity : Fin (b+2) → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  have hb : bad.card ≤ 2 := by
    have hi : Set.InjOn parity (↑bad : Set (Fin (b+2))) := by
      intro i hi j hj hij
      have h₁ : lost b n a i := (Finset.mem_filter.mp hi).2
      have h₂ : lost b n a j := (Finset.mem_filter.mp hj).2
      have ha := lost_slots_close h₁ h₂
      have hb := lost_slots_close h₂ h₁
      have he : i.val % 2 = j.val % 2 := congrArg Fin.val hij
      apply Fin.ext
      omega
    simpa using Finset.card_le_card_of_injOn parity (t := Finset.univ)
      (fun x _ => Finset.mem_univ (parity x)) hi
  have ht : bad.card + good.card = b + 2 := by
    simpa [bad, good] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (b+2)))) (p := lost b n a)
  have hg : Fintype.card (Fin b) ≤ Fintype.card ↥good := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hg
  refine ⟨f.trans (Function.Embedding.subtype _), fun j => ?_⟩
  exact (Finset.mem_filter.mp (f j).property).2

end OMA.S_mo_415866

namespace OMA.S_mo_415866

noncomputable def select (b n : ℕ) (a : ℝ) : Fin b ↪ Fin (b+2) :=
  Classical.choose (enough_slots b n a)

lemma select_safe (b n : ℕ) (a : ℝ) (j : Fin b) :
    ¬ lost b n a (select b n a j) :=
  Classical.choose_spec (enough_slots b n a) j

noncomputable def leftEnd (b : ℕ) (u : ℕ → Fin b) : ℕ → ℝ
  | 0 => 0
  | n + 1 => childLeft b n (leftEnd b u n) (select b n (leftEnd b u n) (u n))

noncomputable def rightEnd (b : ℕ) (u : ℕ → Fin b) (n : ℕ) : ℝ :=
  leftEnd b u n + intervalLength b n

lemma left_mono (b : ℕ) (u : ℕ → Fin b) : Monotone (leftEnd b u) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (child_contained b n (leftEnd b u n) (select b n (leftEnd b u n) (u n))).1

lemma right_anti (b : ℕ) (u : ℕ → Fin b) : Antitone (rightEnd b u) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (child_contained b n (leftEnd b u n) (select b n (leftEnd b u n) (u n))).2

lemma left_le_right (b : ℕ) (u : ℕ → Fin b) (n m : ℕ) :
    leftEnd b u n ≤ rightEnd b u m := by
  have hdiag (k : ℕ) : leftEnd b u k ≤ rightEnd b u k :=
    le_add_of_nonneg_right (length_pos b k).le
  rcases le_total n m with h | h
  · exact ((left_mono b u) h).trans (hdiag m)
  · exact (hdiag n).trans ((right_anti b u) h)

noncomputable def cantorPoint (b : ℕ) (u : ℕ → Fin b) : ℝ :=
  sSup (range (leftEnd b u))

lemma point_in_interval (b : ℕ) (u : ℕ → Fin b) (n : ℕ) :
    cantorPoint b u ∈ Icc (leftEnd b u n) (rightEnd b u n) := by
  have hd : BddAbove (range (leftEnd b u)) :=
    ⟨rightEnd b u n, by rintro _ ⟨m,rfl⟩; exact left_le_right b u m n⟩
  refine ⟨le_csSup hd ⟨n,rfl⟩, csSup_le (range_nonempty _) ?_⟩
  rintro _ ⟨m,rfl⟩
  exact left_le_right b u m n

lemma cantor_avoids (b : ℕ) (u : ℕ → Fin b) : cantorPoint b u ∈ BadlyApproximable := by
  have hb : 0 < scale b := by linarith [scale_large b]
  refine ⟨constant b, by unfold constant; positivity, fun p q hq => ?_⟩
  obtain ⟨n,hn⟩ := band_exists b q hq
  by_contra h
  have had := select_safe b n (leftEnd b u n) (u n)
  apply had
  exact ⟨cantorPoint b u, point_in_interval b u (n+1), p, q, hn, le_of_not_gt h⟩

lemma prefix_left_eq {b : ℕ} {u v : ℕ → Fin b} {n : ℕ} (h : ∀ i < n, u i = v i) :
    leftEnd b u n = leftEnd b v n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [leftEnd, leftEnd, hn (fun i hi => h i (hi.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

lemma points_separated {b : ℕ} {u v : ℕ → Fin b} {n : ℕ}
    (hsame : ∀ i < n, u i = v i) (hdiff : u n ≠ v n) :
    intervalLength b (n+1) ≤ |cantorPoint b u - cantorPoint b v| := by
  have hab := prefix_left_eq hsame
  let a := leftEnd b v n
  let i := select b n a (u n)
  let j := select b n a (v n)
  have hi : i ≠ j := (select b n a).injective.ne hdiff
  have hx := point_in_interval b u (n+1)
  have hy := point_in_interval b v (n+1)
  have hx' : cantorPoint b u ∈ Icc (childLeft b n a i)
      (childLeft b n a i + intervalLength b (n+1)) := by
    simpa only [rightEnd, leftEnd, hab] using hx
  have hy' : cantorPoint b v ∈ Icc (childLeft b n a j)
      (childLeft b n a j + intervalLength b (n+1)) := hy
  have hl := (length_pos b (n+1)).le
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hlt' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (Nat.succ_le_of_lt hlt)
    have hmul := mul_le_mul_of_nonneg_right hlt' hl
    have hleft := hx'.2
    have hright := hy'.1
    unfold childLeft at hleft hright
    exact (show intervalLength b (n+1) ≤ -(cantorPoint b u - cantorPoint b v) by linarith)
      |>.trans (neg_le_abs _)
  · have hgt' : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (Nat.succ_le_of_lt hgt)
    have hmul := mul_le_mul_of_nonneg_right hgt' hl
    have hleft := hy'.2
    have hright := hx'.1
    unfold childLeft at hleft hright
    exact (show intervalLength b (n+1) ≤ cantorPoint b u - cantorPoint b v by linarith)
      |>.trans (le_abs_self _)

lemma first_distinct {b : ℕ} {u v : ℕ → Fin b} (h : u ≠ v) :
    ∃ n, (∀ i < n, u i = v i) ∧ u n ≠ v n := by
  classical
  have hE : ∃ n, u n ≠ v n := by
    by_contra e
    exact h (funext (not_exists_not.mp e))
  exact ⟨Nat.find hE, fun i hi => not_not.mp (Nat.find_min hE hi), Nat.find_spec hE⟩

lemma point_injective (b : ℕ) : Function.Injective (cantorPoint b) := by
  intro u v hp
  by_contra h
  obtain ⟨n, hn, hn'⟩ := first_distinct h
  have hs := points_separated hn hn'
  rw [hp, sub_self, abs_zero] at hs
  exact (length_pos b (n+1)).not_ge hs

noncomputable def readDigits (b : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : x ∈ range (cantorPoint b) then Real.ofDigits (Classical.choose h) else 0

lemma read_point (b : ℕ) (u : ℕ → Fin b) :
    readDigits b (cantorPoint b u) = Real.ofDigits u := by
  classical
  have h : cantorPoint b u ∈ range (cantorPoint b) := ⟨u,rfl⟩
  unfold readDigits
  rw [dif_pos h]
  congr 1
  exact point_injective b (Classical.choose_spec h)

noncomputable def holderExponent (b : ℕ) : ℝ := Real.log b / Real.log (scale b)

lemma exponent_pos {b : ℕ} (hb : 1 < b) : 0 < holderExponent b := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  exact div_pos (Real.log_pos hb') (Real.log_pos (by linarith [scale_large b]))

lemma interval_power {b : ℕ} (hb : 1 < b) (n : ℕ) :
    intervalLength b n ^ holderExponent b = ((b : ℝ)^n)⁻¹ := by
  have hR : 0 < scale b := by linarith [scale_large b]
  have hlogR : 0 < Real.log (scale b) := Real.log_pos (by linarith [scale_large b])
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [Real.rpow_def_of_pos (length_pos b n), intervalLength, one_div, Real.log_inv, Real.log_pow,
    holderExponent]
  have harg : -((n : ℝ) * Real.log (scale b)) * (Real.log b / Real.log (scale b)) =
      -((n : ℝ) * Real.log b) := by
    field_simp [hlogR.ne']
  rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hb']

lemma decoded_dist {b : ℕ} (hb : 1 < b) (u v : ℕ → Fin b) :
    |Real.ofDigits u - Real.ofDigits v| ≤
      (b : ℝ) * |cantorPoint b u - cantorPoint b v| ^ holderExponent b := by
  by_cases h : u = v
  · subst v
    rw [sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨n, hn, hn'⟩ := first_distinct h
  have hbase : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  calc
    _ ≤ ((b : ℝ)^n)⁻¹ := Real.abs_ofDigits_sub_ofDigits_le hn
    _ = (b : ℝ) * (intervalLength b (n+1)) ^ holderExponent b := by
      rw [interval_power hb, pow_succ]
      field_simp [hbase.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (length_pos b (n+1)).le
        (points_separated hn hn') (exponent_pos hb).le) hbase.le

lemma read_holder {b : ℕ} (hb : 1 < b) :
    HolderOnWith (b : ℝ≥0) (Real.toNNReal (holderExponent b))
      (readDigits b) (range (cantorPoint b)) := by
  intro x hx y hy
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have hexp := (exponent_pos hb).le
  have hcast : ENNReal.ofReal (b : ℝ) = ((b : ℝ≥0) : ℝ≥0∞) := by simp
  rw [read_point, read_point, edist_dist, edist_dist, Real.coe_toNNReal _ hexp, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hexp,
    ← hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) b)]
  exact ENNReal.ofReal_le_ofReal (by simpa using decoded_dist hb u v)

lemma range_decoded {b : ℕ} (hb : 1 < b) :
    Icc (0 : ℝ) 1 ⊆ readDigits b '' range (cantorPoint b) := by
  intro y hy
  obtain ⟨u, _, hu⟩ := Real.ofDigits_SurjOn hb hy
  exact ⟨cantorPoint b u, ⟨u,rfl⟩, (read_point b u).trans hu⟩

lemma dimension_lower_fixed {b : ℕ} (hb : 1 < b) :
    ENNReal.ofReal (holderExponent b) ≤ dimH BadlyApproximable := by
  have hrpos : 0 < Real.toNNReal (holderExponent b) := Real.toNNReal_pos.mpr (exponent_pos hb)
  have hdim : dimH (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior, Module.finrank_self, Nat.cast_one]
    rw [interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  have hL := (dimH_mono (range_decoded hb)).trans ((read_holder hb).dimH_image_le hrpos)
  rw [hdim, ENNReal.le_div_iff_mul_le] at hL
  · rw [one_mul] at hL
    change ((Real.toNNReal (holderExponent b) : ℝ≥0) : ℝ≥0∞) ≤ _
    exact hL.trans (dimH_mono (by rintro _ ⟨u,rfl⟩; exact cantor_avoids b u))
  · exact Or.inl (by exact_mod_cast hrpos.ne')
  · exact Or.inl ENNReal.coe_ne_top

end OMA.S_mo_415866

open OMA.S_mo_415866

theorem OMA.solution : type_of% @OMA.S_mo_415866.main := by
  have hdim_le : dimH BadlyApproximable ≤ 1 :=
    (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  apply le_antisymm hdim_le
  by_contra hdim
  have hlt : dimH BadlyApproximable < 1 := lt_of_not_ge hdim
  have hfinite : dimH BadlyApproximable ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  let d := (dimH BadlyApproximable).toReal
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have hd₁ : d < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hfinite ENNReal.one_ne_top).mpr hlt
  have hlim : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b, hb, hh⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hlim.eventually (eventually_gt_atTop (d * Real.log 4 / (1-d))))).exists
  have hb₁ : 1 < b := by omega
  have hb₂ : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : 0 < (b : ℝ) := by linarith
  have hR₀ : 0 < scale b := by linarith [scale_large b]
  have hR₁ : 0 < Real.log (scale b) := Real.log_pos (by linarith [scale_large b])
  have hscale : scale b ≤ 4 * (b : ℝ) := by unfold scale; linarith
  have hlog := Real.log_le_log hR₀ hscale
  rw [Real.log_mul (by norm_num) hb₀.ne'] at hlog
  have hbound : d * Real.log 4 < Real.log (b : ℝ) * (1-d) :=
    (div_lt_iff₀ (sub_pos.mpr hd₁)).mp hh
  have hdlt : d < holderExponent b := by
    apply (lt_div_iff₀ hR₁).mpr
    have hmul := mul_le_mul_of_nonneg_left hlog hd₀
    nlinarith only [hmul, hbound]
  have hcontr := ENNReal.toReal_mono hfinite (dimension_lower_fixed hb₁)
  rw [ENNReal.toReal_ofReal (exponent_pos hb₁).le] at hcontr
  exact hdlt.not_ge hcontr
