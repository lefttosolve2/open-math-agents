import OMAStatements.S_mo_498130

/-!
# Optimal margins for even-dimensional threshold functions

We prove that in every even dimension `m = 2 * (k + 2)` (`m ≥ 4`), the maximum margin
of an admissible weight vector is `optimum k = √(m / (m + 3))`, attained precisely by
the coordinate permutations of `(2r, r, ..., r)` where `r = optimum k`.

The lower bound shows that for `profile j r`, every signed sum is an odd integer
multiple of `r`, with `-r` attained and every coordinate pivotal. The upper bound
uses the pivotal condition to deduce `margin w ≤ w i` for all `i`, pairs sorted
coordinates to bound `margin w` by the maximum adjacent gap via a greedy sign choice
(yielding `2 * margin w ≤ w j` for some `j`), and concludes from the unit-norm
constraint and equality analysis.
-/

open OMA.S_mo_498130

private lemma card_coord (k : ℕ) : Fintype.card (Coord k) = 2 * (k + 2) := by
  simp [Coord, mul_comm]

private lemma optimum_pos (k : ℕ) : 0 < optimum k := by
  rw [optimum]
  apply Real.sqrt_pos.mpr
  rw [card_coord]
  positivity

private lemma optimum_sq (k : ℕ) :
    (optimum k) ^ 2 = (Fintype.card (Coord k) : ℝ) / (Fintype.card (Coord k) + 3) := by
  rw [optimum, Real.sq_sqrt]
  positivity

private lemma optimum_sq_mul (k : ℕ) :
    ((Fintype.card (Coord k) : ℝ) + 3) * (optimum k) ^ 2 = Fintype.card (Coord k) := by
  rw [optimum_sq]
  have hpos : (0 : ℝ) < (Fintype.card (Coord k) : ℝ) + 3 := by positivity
  field_simp [hpos.ne']

private lemma score_insert {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    {s : Finset I} {i : I} (hi : i ∉ s) :
    score w (insert i s) = score w s + 2 * w i := by
  unfold score
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsum : ∑ x ∈ Finset.univ.erase i, (if x ∈ insert i s then w x else -w x) =
      ∑ x ∈ Finset.univ.erase i, (if x ∈ s then w x else -w x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ i := Finset.ne_of_mem_erase hx
    simp [Finset.mem_insert, hne]
  rw [hsum]
  simp only [Finset.mem_insert_self, ↓reduceIte, hi]
  ring

private lemma sum_sq_profile (k : ℕ) (j : Coord k) (r : ℝ) :
    ∑ i : Coord k, (profile j r i) ^ 2 = ((Fintype.card (Coord k) : ℝ) + 3) * r ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (profile j r i) ^ 2 =
      ((Finset.univ.erase j).card : ℝ) * r ^ 2 := by
    have h1 : ∑ i ∈ Finset.univ.erase j, (profile j r i) ^ 2 =
        ∑ _i ∈ Finset.univ.erase j, r ^ 2 :=
      Finset.sum_congr rfl (fun i hi => by simp [profile, Finset.ne_of_mem_erase hi])
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hrest]
  simp only [profile, ↓reduceIte]
  have hcard : (Finset.univ.erase j).card = Fintype.card (Coord k) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  have hge : 1 ≤ Fintype.card (Coord k) := by rw [card_coord]; omega
  rw [hcard, Nat.cast_sub hge, Nat.cast_one]
  ring

private lemma score_profile_eq (k : ℕ) (j : Coord k) (r : ℝ) (s : Finset (Coord k)) :
    score (profile j r) s =
      r * ((if j ∈ s then (2 : ℤ) else -2) +
        (2 * (((Finset.univ.erase j).filter (· ∈ s)).card : ℤ) - (2 * k + 3 : ℤ)) : ℤ) := by
  unfold score
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (if i ∈ s then profile j r i else -profile j r i) =
      (((Finset.univ.erase j).filter (· ∈ s)).card : ℝ) * r -
      (((Finset.univ.erase j).filter (· ∉ s)).card : ℝ) * r := by
    have h1 : ∑ i ∈ Finset.univ.erase j, (if i ∈ s then profile j r i else -profile j r i) =
        ∑ i ∈ Finset.univ.erase j, (if i ∈ s then r else -r) :=
      Finset.sum_congr rfl (fun i hi => by simp [profile, Finset.ne_of_mem_erase hi])
    rw [h1, Finset.sum_ite]
    simp [sub_eq_add_neg]
  have hpart : ((Finset.univ.erase j).filter (· ∈ s)).card +
      ((Finset.univ.erase j).filter (· ∉ s)).card = 2 * k + 3 := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i, (if i ∈ s then 1 else 0) + (if i ∉ s then 1 else 0) = 1 := by
      intro i
      by_cases hi : i ∈ s <;> simp [hi]
    simp only [h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, card_coord]
    omega
  rw [hrest]
  have hpartR : (((Finset.univ.erase j).filter (· ∉ s)).card : ℝ) =
      (2 * k + 3 : ℝ) - (((Finset.univ.erase j).filter (· ∈ s)).card : ℝ) := by
    have : (((Finset.univ.erase j).filter (· ∈ s)).card : ℝ) +
        (((Finset.univ.erase j).filter (· ∉ s)).card : ℝ) = (2 * k + 3 : ℝ) := by
      exact_mod_cast hpart
    linarith
  rw [hpartR]
  by_cases hj : j ∈ s <;> simp [profile, hj] <;> ring

private lemma le_abs_score_profile (k : ℕ) (j : Coord k) {r : ℝ} (hr : 0 ≤ r)
    (s : Finset (Coord k)) :
    r ≤ |score (profile j r) s| := by
  rw [score_profile_eq]
  set z : ℤ := (if j ∈ s then (2 : ℤ) else -2) +
    (2 * (((Finset.univ.erase j).filter (· ∈ s)).card : ℤ) - (2 * k + 3 : ℤ))
  have hz_ne : z ≠ 0 := by
    intro h0
    have hmod : z % 2 = 0 := by omega
    have hmod1 : z % 2 = 1 := by
      dsimp only [z]
      split_ifs <;> omega
    omega
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    exact_mod_cast this
  rw [abs_mul, abs_of_nonneg hr]
  nlinarith

private lemma profile_admissible_and_margin (k : ℕ) (j : Coord k) :
    admissible (profile j (optimum k)) ∧ margin (profile j (optimum k)) = optimum k := by
  set r := optimum k
  have hr : 0 < r := optimum_pos k
  have hcard_erase : (Finset.univ.erase j).card = 2 * k + 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, card_coord]
    omega
  obtain ⟨s0, hs0_sub, hs0_card⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ.erase j) (n := k + 2) (by omega)
  have hj_not_s0 : j ∉ s0 := fun h => (Finset.mem_erase.mp (hs0_sub h)).1 rfl
  have hs0_filter : (Finset.univ.erase j).filter (· ∈ s0) = s0 := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hs0_sub hx
  have hscore_s0 : score (profile j r) s0 = -r := by
    rw [score_profile_eq, hs0_filter, hs0_card, if_neg hj_not_s0]
    push_cast
    ring
  have hmargin : margin (profile j r) = r := by
    apply le_antisymm
    · calc margin (profile j r) ≤ |score (profile j r) s0| :=
            Finset.inf'_le _ (Finset.mem_univ s0)
        _ = |-r| := by rw [hscore_s0]
        _ = r := by rw [abs_neg, abs_of_pos hr]
    · exact Finset.le_inf' _ _ (fun s _ => le_abs_score_profile k j hr.le s)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hmargin⟩
  · intro i
    unfold profile
    split_ifs <;> linarith
  · rw [sum_sq_profile, optimum_sq_mul]
  · rw [hmargin]; exact hr
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨s0, hj_not_s0, by linarith, ?_⟩
      rw [score_insert _ hj_not_s0, hscore_s0]
      simp only [profile, ↓reduceIte]
      linarith
    · have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hcard_u : ((Finset.univ.erase j).erase i).card = 2 * k + 2 := by
        rw [Finset.card_erase_of_mem hi_mem, hcard_erase]
        omega
      obtain ⟨t, ht_sub, ht_card⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ.erase j).erase i) (n := k) (by omega)
      have hi_not_t : i ∉ t := fun h => (Finset.mem_erase.mp (ht_sub h)).1 rfl
      have hj_not_t : j ∉ t := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (ht_sub h)).2).1 rfl
      have hi_not_ins : i ∉ insert j t := by simp [hij, hi_not_t]
      have hfilt : (Finset.univ.erase j).filter (· ∈ insert j t) = t := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert]
        constructor
        · rintro ⟨hxj, rfl | hxt⟩
          · exact (hxj rfl).elim
          · exact hxt
        · intro hxt
          exact ⟨fun h => hj_not_t (h ▸ hxt), Or.inr hxt⟩
      have hsc : score (profile j r) (insert j t) = -r := by
        rw [score_profile_eq, hfilt, ht_card, if_pos (Finset.mem_insert_self j t)]
        push_cast
        ring
      refine ⟨insert j t, hi_not_ins, by linarith, ?_⟩
      rw [score_insert _ hi_not_ins, hsc]
      simp only [profile, hij, ↓reduceIte]
      linarith

private lemma margin_le_weight {I : Type*} [Fintype I] [DecidableEq I]
    {w : I → ℝ} (hw : admissible w) (i : I) : margin w ≤ w i := by
  obtain ⟨s, hi, hs_neg, hs_pos⟩ := hw.2.2.2 i
  have h1 : margin w ≤ |score w s| := Finset.inf'_le _ (Finset.mem_univ s)
  have h2 : margin w ≤ |score w (insert i s)| := Finset.inf'_le _ (Finset.mem_univ (insert i s))
  rw [abs_of_neg hs_neg] at h1
  rw [abs_of_pos hs_pos, score_insert w hi] at h2
  linarith

private lemma exists_signs_abs_sum_le :
    ∀ (n : ℕ) (d : Fin n → ℝ) (M : ℝ), 0 ≤ M → (∀ t, 0 ≤ d t) → (∀ t, d t ≤ M) →
      ∃ ε : Fin n → Bool, |∑ t, if ε t then d t else -d t| ≤ M
  | 0, _, _, hM, _, _ => ⟨Fin.elim0, by simpa using hM⟩
  | n + 1, d, M, hM, hd0, hdM => by
    obtain ⟨ε', hε'⟩ := exists_signs_abs_sum_le n (fun t => d t.castSucc) M hM
      (fun t => hd0 t.castSucc) (fun t => hdM t.castSucc)
    set S := ∑ t : Fin n, if ε' t then d t.castSucc else -d t.castSucc
    have hS : -M ≤ S ∧ S ≤ M := abs_le.mp hε'
    have hlast0 : 0 ≤ d (Fin.last n) := hd0 (Fin.last n)
    have hlastM : d (Fin.last n) ≤ M := hdM (Fin.last n)
    refine ⟨Fin.snoc ε' (decide (S < 0)), ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    by_cases hlt : S < 0
    · simp only [hlt, decide_true, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private def pairEquiv (k : ℕ) : Coord k ≃ Fin (2 * (k + 2)) where
  toFun x := ⟨2 * x.1.1 + if x.2 then 1 else 0, by
    rcases x with ⟨⟨t, ht⟩, b⟩
    cases b <;> simp <;> omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
  left_inv x := by
    rcases x with ⟨⟨t, ht⟩, b⟩
    cases b
    · apply Prod.ext
      · ext; simp
      · simp
    · apply Prod.ext
      · ext; simp; omega
      · simp
  right_inv i := by
    rcases i with ⟨i, hi⟩
    ext
    dsimp
    by_cases h : i % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

private lemma exists_two_mul_margin_le (k : ℕ) {w : Coord k → ℝ} (hw : admissible w) :
    ∃ j : Coord k, 2 * margin w ≤ w j := by
  let e0 : Coord k ≃ Fin (2 * (k + 2)) :=
    (Fintype.equivFin (Coord k)).trans (finCongr (card_coord k))
  let f : Fin (2 * (k + 2)) → ℝ := w ∘ e0.symm
  let e : Coord k ≃ Coord k := (pairEquiv k).trans ((Tuple.sort f).trans e0.symm)
  have hmono : ∀ t : Fin (k + 2), w (e (t, false)) ≤ w (e (t, true)) := by
    intro t
    change (f ∘ Tuple.sort f) (pairEquiv k (t, false)) ≤ (f ∘ Tuple.sort f) (pairEquiv k (t, true))
    apply Tuple.monotone_sort f
    change (pairEquiv k (t, false)).1 ≤ (pairEquiv k (t, true)).1
    simp [pairEquiv]
  let d : Fin (k + 2) → ℝ := fun t => w (e (t, true)) - w (e (t, false))
  have hd0 : ∀ t, 0 ≤ d t := fun t => sub_nonneg.mpr (hmono t)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have hdM : ∀ t, d t ≤ M := fun t => Finset.le_sup' d (Finset.mem_univ t)
  have hM0 : 0 ≤ M := le_trans (hd0 ⟨0, by omega⟩) (hdM ⟨0, by omega⟩)
  obtain ⟨ε, hε⟩ := exists_signs_abs_sum_le (k + 2) d M hM0 hd0 hdM
  let s : Finset (Coord k) := Finset.univ.filter (fun i => (e.symm i).2 = ε (e.symm i).1)
  have hscore : score w s = ∑ t : Fin (k + 2), if ε t then d t else -d t := by
    unfold score
    rw [← Fintype.sum_equiv e (fun x => if e x ∈ s then w (e x) else -w (e x))
      (fun i => if i ∈ s then w i else -w i) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    have hmem : ∀ b : Bool, e (t, b) ∈ s ↔ b = ε t := by
      intro b
      simp [s]
    cases hεt : ε t <;> simp [hmem, hεt, d] <;> ring
  have hmargin_le_M : margin w ≤ M := by
    calc margin w ≤ |score w s| := Finset.inf'_le _ (Finset.mem_univ s)
      _ = |∑ t : Fin (k + 2), if ε t then d t else -d t| := by rw [hscore]
      _ ≤ M := hε
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hlow : margin w ≤ w (e (t, false)) := margin_le_weight hw (e (t, false))
  refine ⟨e (t, true), ?_⟩
  have hdiff : margin w ≤ w (e (t, true)) - w (e (t, false)) := by
    have hM_eq : M = d t := ht
    rw [hM_eq] at hmargin_le_M
    exact hmargin_le_M
  linarith

private lemma upper_bound_and_uniqueness (k : ℕ) {w : Coord k → ℝ} (hw : admissible w) :
    margin w ≤ optimum k ∧ (margin w = optimum k ↔ ∃ j, w = profile j (optimum k)) := by
  obtain ⟨j, hj⟩ := exists_two_mul_margin_le k hw
  have hμ : 0 < margin w := hw.2.2.1
  have hr : 0 < optimum k := optimum_pos k
  have hwi : ∀ i, margin w ≤ w i := margin_le_weight hw
  have hsq_j : (2 * margin w) ^ 2 ≤ (w j) ^ 2 := by nlinarith
  have hsq_i : ∀ i ∈ Finset.univ.erase j, (margin w) ^ 2 ≤ (w i) ^ 2 := by
    intro i _
    have := hwi i
    nlinarith
  have hsum_w : (w j) ^ 2 + ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 = Fintype.card (Coord k) := by
    rw [Finset.add_sum_erase Finset.univ (fun i => (w i) ^ 2) (Finset.mem_univ j), hw.2.1]
  have hsum_lb : (2 * margin w) ^ 2 + ∑ i ∈ Finset.univ.erase j, (margin w) ^ 2 =
      ((Fintype.card (Coord k) : ℝ) + 3) * (margin w) ^ 2 := by
    have hcard : (Finset.univ.erase j).card = Fintype.card (Coord k) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    have hge : 1 ≤ Fintype.card (Coord k) := by rw [card_coord]; omega
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub hge, Nat.cast_one]
    ring
  have hsum_ge : ((Fintype.card (Coord k) : ℝ) + 3) * (margin w) ^ 2 ≤
      Fintype.card (Coord k) := by
    have h1 : (2 * margin w) ^ 2 + ∑ i ∈ Finset.univ.erase j, (margin w) ^ 2 ≤
        (w j) ^ 2 + ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 :=
      add_le_add hsq_j (Finset.sum_le_sum hsq_i)
    linarith
  have hle : margin w ≤ optimum k := by
    have hsq_le : (margin w) ^ 2 ≤ (optimum k) ^ 2 := by
      have hm3 : (0 : ℝ) < (Fintype.card (Coord k) : ℝ) + 3 := by positivity
      have hopt : ((Fintype.card (Coord k) : ℝ) + 3) * (optimum k) ^ 2 =
          Fintype.card (Coord k) := optimum_sq_mul k
      nlinarith
    nlinarith
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq
    refine ⟨j, ?_⟩
    have hsum_eq : (2 * margin w) ^ 2 + ∑ i ∈ Finset.univ.erase j, (margin w) ^ 2 =
        (w j) ^ 2 + ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 := by
      rw [hsum_w, hsum_lb, heq, optimum_sq_mul]
    have hsum_diff : ((w j) ^ 2 - (2 * margin w) ^ 2) +
        ∑ i ∈ Finset.univ.erase j, ((w i) ^ 2 - (margin w) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, ((w i) ^ 2 - (margin w) ^ 2) :=
      Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hsq_i i hi))
    have hwj_sq : (w j) ^ 2 = (2 * margin w) ^ 2 := by linarith
    have hrest_zero : ∑ i ∈ Finset.univ.erase j, ((w i) ^ 2 - (margin w) ^ 2) = 0 := by linarith
    have hwi_sq : ∀ i ∈ Finset.univ.erase j, (w i) ^ 2 = (margin w) ^ 2 := by
      intro i hi
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x hx =>
        sub_nonneg.mpr (hsq_i x hx))).mp hrest_zero i hi
      linarith
    funext i
    unfold profile
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hw0 : 0 ≤ w i := hw.1 i
      nlinarith
    · simp only [hij, ↓reduceIte]
      have hsq := hwi_sq i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have hw0 : 0 ≤ w i := hw.1 i
      nlinarith
  · rintro ⟨j', rfl⟩
    exact (profile_admissible_and_margin k j').2

theorem OMA.solution : type_of% @OMA.S_mo_498130.main := by
  intro k
  exact ⟨profile_admissible_and_margin k, fun w hw => upper_bound_and_uniqueness k hw⟩
