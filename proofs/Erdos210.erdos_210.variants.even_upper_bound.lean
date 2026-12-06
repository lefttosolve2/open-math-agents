import FormalConjectures.ErdosProblems.«210»

open Real Finset EuclideanGeometry Filter

theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.even_upper_bound := by
  classical
  filter_upwards [eventually_ge_atTop 6] with _ hn
  rintro ⟨m, rfl⟩
  letI : NeZero m := ⟨by omega⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let ang (c : ℝ) (i : Fin m) : ℝ := ((i : ℝ) + c) / m * π - π / 2
  have hang {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (i : Fin m) : ang c i ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    have hil : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    exact ⟨by dsimp [ang]; linarith [mul_pos (div_pos (by positivity : 0 < (i : ℝ) + c) hm) pi_pos],
      by dsimp [ang]; linarith [mul_lt_mul_of_pos_right ((div_lt_one hm).2 (by linarith : (i : ℝ) + c < m)) pi_pos]⟩
  have hinj {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : Function.Injective fun i => tan (ang c i) := fun i j he => by
    have e := strictMonoOn_tan.injOn (hang h0 h1 i) (hang h0 h1 j) he
    dsimp [ang] at e; apply Fin.ext
    exact_mod_cast add_right_cancel ((div_left_inj' hm.ne').1 ((mul_left_inj' pi_ne_zero).1 (sub_left_inj.1 e)))
  let t i := tan (ang (1 / 4) i)
  let w i := tan (ang (1 / 2) i)
  let P i : ℝ² := !₂[t i ^ 2, t i]
  let Q i : ℝ² := !₂[-1, w i]
  have pinj : Function.Injective P := fun i j e =>
    hinj (c := 1 / 4) (by norm_num) (by norm_num) (by simpa [P, t] using congrArg (· 1) e)
  have qinj : Function.Injective Q := fun i j e =>
    hinj (c := 1 / 2) (by norm_num) (by norm_num) (by simpa [Q, w] using congrArg (· 1) e)
  have pq_ne i j : P i ≠ Q j := fun e => by
    have : t i ^ 2 = -1 := by simpa [P, Q] using congrArg (· 0) e
    nlinarith [sq_nonneg (t i)]
  have hchord {i j : Fin m} (hij : i ≠ j) : Q (i + j) ∈ line[ℝ, P i, P j] := by
    have hsec : (t i + t j) * w (i + j) = t i * t j - 1 := by
      let a := ang (1 / 4) i; let b := ang (1 / 4) j; let s := ang (1 / 2) (i + j) + π / 2
      have ha : cos a ≠ 0 := (cos_pos_of_mem_Ioo (hang (by norm_num) (by norm_num) i)).ne'
      have hb : cos b ≠ 0 := (cos_pos_of_mem_Ioo (hang (by norm_num) (by norm_num) j)).ne'
      have hs : sin s ≠ 0 := by
        simpa [s, sin_add_pi_div_two] using (cos_pos_of_mem_Ioo (hang (c := 1 / 2) (by norm_num) (by norm_num) (i + j))).ne'
      have eq : a + b = s ∨ a + b = s - π := by
        dsimp [a, b, s, ang]; rw [Fin.val_add_eq_ite]; split_ifs with h
        · left; rw [Nat.cast_sub (by omega), Nat.cast_add]; field_simp; ring
        · right; push_cast; ring
      have htr : sin (a + b) * cos s = cos (a + b) * sin s := by
        rcases eq with h | h <;> rw [h] <;> simp [sin_sub_pi, cos_sub_pi, mul_comm]
      rw [sin_add a b, cos_add a b] at htr
      have hw : w (i + j) = -cos s / sin s := by
        change tan (ang (1 / 2) (i + j)) = _
        rw [show ang (1 / 2) (i + j) = s - π / 2 by dsimp [s]; ring, tan_eq_sin_div_cos, sin_sub_pi_div_two, cos_sub_pi_div_two]
      change (tan a + tan b) * w (i + j) = tan a * tan b - 1
      rw [hw, tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp; linear_combination -htr
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    have hne : t j - t i ≠ 0 := sub_ne_zero.2 fun e => hij (hinj (c := 1 / 4) (by norm_num) (by norm_num) e.symm)
    refine ⟨(w (i + j) - t i) / (t j - t i), ?_⟩
    ext k; fin_cases k <;> simp [AffineMap.lineMap_apply, P, Q] <;> field_simp
    · linear_combination (t j - t i) * hsec
    · ring
  let V := univ.image P; let W := univ.image Q; let S := V ∪ W
  let T := univ.image fun i => line[ℝ, P i, Q (i + i)]
  have cw : W.card = m := by simp [W, card_image_of_injective _ qinj]
  have cs : S.card = m + m := by
    rw [card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨i, _, rfl⟩ := mem_image.1 h1; obtain ⟨j, _, e⟩ := mem_image.1 h2; exact pq_ne i j e.symm)]
    simp [V, W, card_image_of_injective _ pinj, card_image_of_injective _ qinj]
  have hp i : P i ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hq i : Q i ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have nc : ¬ Collinear ℝ (S : Set ℝ²) := fun h => by
    let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun e => by have := congrArg Fin.val e; simp [i0, i1] at this
    obtain ⟨c, hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1
      (h.mem_affineSpan_of_mem_of_ne (hq i0) (hq i1) (hp i0) (qinj.ne h01))
    have e := congrArg (· 0) hc; simp [AffineMap.lineMap_apply, P, Q] at e; nlinarith [sq_nonneg (t i0)]
  have hle : Erdos210.f (m + m) ≤ m :=
    (Erdos210.f_le cs nc).trans <| (card_le_card (show ordinaryLines S ⊆ T from fun L hL => by
      obtain ⟨⟨a, ha, b, hb, hab, hlab⟩, hcard⟩ := mem_ordinaryLines.1 hL
      have hlim {a b c : ℝ²} (aS : a ∈ S) (bS : b ∈ S) (cS : c ∈ S)
          (aL : a ∈ L) (bL : b ∈ L) (cL : c ∈ L) (ab : a ≠ b) : c = a ∨ c = b := by
        have he : {a, b} = S.filter (· ∈ L) := eq_of_subset_of_card_le
          (by simp [insert_subset_iff, aS, aL, bS, bL]) (by simpa [hcard, ab])
        simpa [← he] using mem_filter.2 ⟨cS, cL⟩
      have mixed i j (he : line[ℝ, P i, Q j] = L) : L ∈ T := by
        by_cases ht : j = i + i
        · exact mem_image.2 ⟨i, mem_univ _, ht ▸ he⟩
        let k := j - i
        have hk : i + k = j := by dsimp [k]; abel
        have hki : i ≠ k := fun h => ht (by simpa [← h] using hk.symm)
        have hsame := affineSpan_pair_eq_of_mem_of_mem_of_ne
          (left_mem_affineSpan_pair ℝ (P i) (P k)) (hk ▸ hchord hki) (pq_ne i j)
        have hh := hlim (hp i) (hq j) (hp k) (he ▸ left_mem_affineSpan_pair _ _ _)
          (he ▸ right_mem_affineSpan_pair _ _ _) (by rw [← he, hsame]; exact right_mem_affineSpan_pair _ _ _) (pq_ne i j)
        exact (hh.elim (fun h => hki (pinj h.symm)) (pq_ne k j)).elim
      have param z (hz : z ∈ S) : (∃ i, P i = z) ∨ ∃ i, Q i = z := by simpa [S, V, W] using hz
      rcases param a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases param b hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · subst L
        exact ((hlim (hp i) (hp j) (hq (i + j)) (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _)
          (hchord fun e => hab (congrArg P e)) hab).elim (pq_ne _ _).symm (pq_ne _ _).symm).elim
      · exact mixed i j hlab
      · exact mixed j i (by rwa [AffineSubspace.affineSpan_pair_comm])
      · have hij : w j - w i ≠ 0 := sub_ne_zero.2 fun e => hab (congrArg Q (hinj (c := 1 / 2) (by norm_num) (by norm_num) e.symm))
        have hsub : W ⊆ S.filter (· ∈ L) := fun z hz => by
          obtain ⟨k, _, rfl⟩ := mem_image.1 hz
          refine mem_filter.2 ⟨hq k, hlab ▸ mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨(w k - w i) / (w j - w i), ?_⟩⟩
          ext r; fin_cases r <;> simp [AffineMap.lineMap_apply, Q] <;> field_simp <;> ring
        have := card_le_card hsub; rw [cw, hcard] at this; omega)).trans (card_image_le.trans (by simp))
  omega
