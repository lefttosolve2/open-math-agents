import FormalConjectures.ErdosProblems.«210»

open Real Finset EuclideanGeometry Filter
open scoped Topology
noncomputable section

private def an {m : ℕ} (c : ℝ) (i : Fin m) : ℝ := (i.1 + c) / m * π - π / 2

private lemma am {m : ℕ} {c : ℝ} (hc : 0 < c) (hc' : c < 1) (i : Fin m) :
    an c i ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt i.2
  have hil : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast i.2
  unfold an
  exact ⟨by linarith [mul_pos (div_pos (by positivity : 0 < (i.1 : ℝ) + c) hm) pi_pos],
    by linarith [mul_lt_mul_of_pos_right ((div_lt_one hm).2 (by linarith : (i.1 : ℝ) + c < m)) pi_pos]⟩

private def t {m : ℕ} (i : Fin m) := tan (an (1 / 4) i)
private def w {m : ℕ} (i : Fin m) := tan (an (1 / 2) i)
private def P {m : ℕ} (i : Fin m) : ℝ² := !₂[(t i) ^ 2, t i]
private def Q {m : ℕ} (i : Fin m) : ℝ² := !₂[(-1 : ℝ), w i]

private lemma pi {m : ℕ} {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Function.Injective (fun i : Fin m => tan (an c i)) := fun i j he => by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.2).ne'
  have e := strictMonoOn_tan.injOn (am hc hc' i) (am hc hc' j) he
  unfold an at e
  exact Fin.ext (by exact_mod_cast add_right_cancel ((div_left_inj' hm).1 ((mul_left_inj' pi_ne_zero).1 (sub_left_inj.1 e))))

private lemma pI {m : ℕ} : Function.Injective (P (m := m)) := fun _ _ e =>
  pi (c := 1 / 4) (by norm_num) (by norm_num) (by simpa [P, t] using congrArg (· 1) e)

private lemma qI {m : ℕ} : Function.Injective (Q (m := m)) := fun _ _ e =>
  pi (c := 1 / 2) (by norm_num) (by norm_num) (by simpa [Q, w] using congrArg (· 1) e)

private lemma pq {m : ℕ} (i j : Fin m) : P i ≠ Q j := fun e => by
  have : (t i) ^ 2 = -1 := by simpa [P, Q] using congrArg (· 0) e
  nlinarith [sq_nonneg (t i)]

private lemma se {m : ℕ} (i j : Fin m) : (t i + t j) * w (i + j) = t i * t j - 1 := by
  let a := an (1 / 4) i
  let b := an (1 / 4) j
  let s := an (1 / 2) (i + j) + π / 2
  have ha : cos a ≠ 0 := (cos_pos_of_mem_Ioo (am (by norm_num) (by norm_num) i)).ne'
  have hb : cos b ≠ 0 := (cos_pos_of_mem_Ioo (am (by norm_num) (by norm_num) j)).ne'
  have hs : sin s ≠ 0 := by
    simpa [s, sin_add_pi_div_two] using (cos_pos_of_mem_Ioo (am (c := 1 / 2) (by norm_num) (by norm_num) (i + j))).ne'
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.2).ne'
  have eq : a + b = s ∨ a + b = s - π := by
    dsimp [a, b, s, an]; rw [Fin.val_add_eq_ite]; split_ifs with h
    · left; rw [Nat.cast_sub (by omega), Nat.cast_add]; field_simp; ring
    · right; push_cast; ring
  have htr : sin (a + b) * cos s = cos (a + b) * sin s := by
    rcases eq with h | h <;> rw [h] <;> simp [sin_sub_pi, cos_sub_pi, mul_comm]
  rw [sin_add a b, cos_add a b] at htr
  have hw : w (i + j) = -cos s / sin s := by
    change tan (an (1 / 2) (i + j)) = _
    rw [show an (1 / 2) (i + j) = s - π / 2 by dsimp [s]; ring, tan_eq_sin_div_cos, sin_sub_pi_div_two, cos_sub_pi_div_two]
  change (tan a + tan b) * w (i + j) = tan a * tan b - 1
  rw [hw, tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp; linear_combination -htr

private def pt (a b y : ℝ) : ℝ² := !₂[a * y + b, y]

private lemma mg {a b u v : ℝ} (huv : u ≠ v) (z : ℝ²) :
    z ∈ line[ℝ, pt a b u, pt a b v] ↔ z 0 = a * z 1 + b := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨c, rfl⟩; simp [AffineMap.lineMap_apply, pt]; ring
  · intro he; refine ⟨(z 1 - u) / (v - u), ?_⟩
    have hn : v - u ≠ 0 := sub_ne_zero.2 huv.symm
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply, pt, he] <;> field_simp <;> ring

private lemma dc {m : ℕ} {i j : Fin m} (hij : i ≠ j) : Q (i + j) ∈ line[ℝ, P i, P j] := by
  have vc (a b : Fin m) : P a = pt (t a + t b) (-t a * t b) (t a) := by ext k; fin_cases k <;> simp [P, pt] <;> ring
  have hj := vc j i
  rw [add_comm (t j) (t i), show -t j * t i = -t i * t j by ring] at hj
  rw [vc i j, hj, mg (show t i ≠ t j from fun e => hij (pi (c := 1 / 4) (by norm_num) (by norm_num) e))]
  simp [Q]; linarith [se i j]

private lemma ax {m : ℕ} {i j : Fin m} (hij : i ≠ j) (z : ℝ²) : z ∈ line[ℝ, Q i, Q j] ↔ z 0 = -1 := by
  have hq (a : Fin m) : Q a = pt 0 (-1) (w a) := by simp [Q, pt]
  rw [hq, hq, mg (show w i ≠ w j from fun e => hij (pi (c := 1 / 2) (by norm_num) (by norm_num) e))]; simp

private lemma ct (m : ℕ) (hm : 3 ≤ m) : Erdos210.f (m + m) ≤ m := by
  classical
  letI : NeZero m := ⟨by omega⟩
  let V := (univ : Finset (Fin m)).image P
  let W := (univ : Finset (Fin m)).image Q
  let S := V ∪ W
  let T := (univ : Finset (Fin m)).image fun i => line[ℝ, P i, Q (i + i)]
  have cv : #V = m := by simp [V, card_image_of_injective _ pI]
  have cw : #W = m := by simp [W, card_image_of_injective _ qI]
  have dis : Disjoint V W := by
    simp only [disjoint_left, V, W, mem_image, mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩; exact pq i j he.symm
  have cs : #S = m + m := by rw [show S = V ∪ W from rfl, card_union_of_disjoint dis, cv, cw]
  have hp (i : Fin m) : P i ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hq (i : Fin m) : Q i ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have nc : ¬ Collinear ℝ (S : Set ℝ²) := fun h => by
    have e := (ax h01 (P i0)).1 (h.mem_affineSpan_of_mem_of_ne (hq i0) (hq i1) (hp i0) (qI.ne h01))
    simp [P] at e; nlinarith [sq_nonneg (t i0)]
  refine (Erdos210.f_le cs nc).trans ((card_le_card (show ordinaryLines S ⊆ T from fun L hL => ?_)).trans (card_image_le.trans (by simp)))
  obtain ⟨⟨a, ha, b, hb, hab, hlab⟩, hcard⟩ := mem_ordinaryLines.1 hL
  let U := S.filter (· ∈ L)
  have hlim {a b c : ℝ²} (aS : a ∈ S) (bS : b ∈ S) (cS : c ∈ S) (aL : a ∈ L) (bL : b ∈ L) (cL : c ∈ L) (ab : a ≠ b) : c = a ∨ c = b := by
    have he : {a, b} = U := eq_of_subset_of_card_le (by simp [U, insert_subset_iff, aS, aL, bS, bL]) (by simpa [U, hcard, ab])
    have hx : c ∈ U := mem_filter.2 ⟨cS, cL⟩; simpa [← he] using hx
  have mixed (i j : Fin m) (he : line[ℝ, P i, Q j] = L) : L ∈ T := by
    by_cases ht : j = i + i
    · exact mem_image.2 ⟨i, mem_univ _, ht ▸ he⟩
    let k := j - i
    have hk : i + k = j := by dsimp [k]; abel
    have hki : i ≠ k := fun h => ht (by simpa [← h] using hk.symm)
    have hsame := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ (P i) (P k)) (hk ▸ dc hki) (pq i j)
    have pk : P k ∈ L := by rw [← he, hsame]; exact right_mem_affineSpan_pair _ _ _
    have hh := hlim (hp i) (hq j) (hp k) (he ▸ left_mem_affineSpan_pair _ _ _) (he ▸ right_mem_affineSpan_pair _ _ _) pk (pq i j)
    exact (hh.elim (fun h => hki (pI h.symm)) (pq k j)).elim
  have param (z : ℝ²) (hz : z ∈ S) : (∃ i : Fin m, P i = z) ∨ ∃ i : Fin m, Q i = z := by simpa [S, V, W] using hz
  rcases param a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases param b hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · subst L
    exact ((hlim (hp i) (hp j) (hq (i + j)) (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _)
      (dc fun he => hab (congrArg P he)) hab).elim (pq _ _).symm (pq _ _).symm).elim
  · exact mixed i j hlab
  · exact mixed j i (by rwa [AffineSubspace.affineSpan_pair_comm])
  · have hle := card_le_card (show W ⊆ U from fun z hz => by
      obtain ⟨k, _, rfl⟩ := mem_image.1 hz
      exact mem_filter.2 ⟨hq k, hlab ▸ (ax (fun he => hab (congrArg Q he)) (Q k)).2 (by simp [Q])⟩)
    change #W ≤ #(S.filter _) at hle; rw [cw, hcard] at hle; omega

end

theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.even_upper_bound := by
  filter_upwards [Filter.eventually_ge_atTop 6] with n hn
  rintro ⟨m, rfl⟩
  have := ct m (by omega); omega
