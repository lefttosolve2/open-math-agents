import FormalConjectures.ErdosProblems.«210»

/-!
# Böröczky configurations in an affine chart

Points `P i = (t i², t i)` on a parabola and `Q i = (-1, w i)` on a line,
parameterized by equally spaced angles, satisfy `Q (i+j) ∈ line[ℝ, P i, P j]`
directly via `lineMap`. Thus every ordinary line is among the `m` tangent lines
`line[ℝ, P i, Q (i+i)]`.
-/

section
open Real Finset EuclideanGeometry Filter
open scoped Topology
noncomputable section

private def ang {m : ℕ} (c : ℝ) (i : Fin m) : ℝ := ((i.val : ℝ) + c) / m * π - π / 2

private lemma ang_mem {m : ℕ} {c : ℝ} (hc : 0 < c) (hc' : c < 1) (i : Fin m) :
    ang c i ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hil : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  exact ⟨by unfold ang; linarith [mul_pos (div_pos (by positivity : 0 < (i.val : ℝ) + c) hm) pi_pos],
    by unfold ang; linarith [mul_lt_mul_of_pos_right ((div_lt_one hm).mpr (by linarith : (i.val : ℝ) + c < m)) pi_pos]⟩

private def t {m : ℕ} (i : Fin m) := tan (ang (1 / 4) i)
private def w {m : ℕ} (i : Fin m) := tan (ang (1 / 2) i)
private def P {m : ℕ} (i : Fin m) : ℝ² := !₂[(t i) ^ 2, t i]
private def Q {m : ℕ} (i : Fin m) : ℝ² := !₂[(-1 : ℝ), w i]

private lemma param_inj {m : ℕ} {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Function.Injective (fun i : Fin m => tan (ang c i)) := fun i j he => by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have e := strictMonoOn_tan.injOn (ang_mem hc hc' i) (ang_mem hc hc' j) he
  unfold ang at e
  exact Fin.ext (by exact_mod_cast add_right_cancel ((div_left_inj' hm).mp ((mul_left_inj' pi_ne_zero).mp (sub_left_inj.mp e))))

private lemma pinj {m : ℕ} : Function.Injective (P (m := m)) := fun _ _ e =>
  param_inj (c := 1 / 4) (by norm_num) (by norm_num) (by simpa [P, t] using congrArg (· 1) e)

private lemma qinj {m : ℕ} : Function.Injective (Q (m := m)) := fun _ _ e =>
  param_inj (c := 1 / 2) (by norm_num) (by norm_num) (by simpa [Q, w] using congrArg (· 1) e)

private lemma pq_ne {m : ℕ} (i j : Fin m) : P i ≠ Q j := fun e => by
  have : (t i) ^ 2 = -1 := by simpa [P, Q] using congrArg (· 0) e
  nlinarith [sq_nonneg (t i)]

private lemma dir_on_chord {m : ℕ} {i j : Fin m} (hij : i ≠ j) : Q (i + j) ∈ line[ℝ, P i, P j] := by
  have hsec : (t i + t j) * w (i + j) = t i * t j - 1 := by
    let a := ang (1 / 4) i; let b := ang (1 / 4) j; let s := ang (1 / 2) (i + j) + π / 2
    have ha : cos a ≠ 0 := (cos_pos_of_mem_Ioo (ang_mem (by norm_num) (by norm_num) i)).ne'
    have hb : cos b ≠ 0 := (cos_pos_of_mem_Ioo (ang_mem (by norm_num) (by norm_num) j)).ne'
    have hs : sin s ≠ 0 := by
      simpa [s, sin_add_pi_div_two] using
        (cos_pos_of_mem_Ioo (ang_mem (c := 1 / 2) (by norm_num) (by norm_num) (i + j))).ne'
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    have eq : a + b = s ∨ a + b = s - π := by
      dsimp [a, b, s, ang]; rw [Fin.val_add_eq_ite]; split_ifs with h
      · left; rw [Nat.cast_sub (by omega), Nat.cast_add]; field_simp; ring
      · right; push_cast; ring
    have htr : sin (a + b) * cos s = cos (a + b) * sin s := by
      rcases eq with h | h <;> rw [h] <;> simp [sin_sub_pi, cos_sub_pi, mul_comm]
    rw [sin_add a b, cos_add a b] at htr
    have hw : w (i + j) = -cos s / sin s := by
      change tan (ang (1 / 2) (i + j)) = _
      rw [show ang (1 / 2) (i + j) = s - π / 2 by dsimp [s]; ring,
        tan_eq_sin_div_cos, sin_sub_pi_div_two, cos_sub_pi_div_two]
    change (tan a + tan b) * w (i + j) = tan a * tan b - 1
    rw [hw, tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp; linear_combination -htr
  have hne : t j - t i ≠ 0 := sub_ne_zero.mpr fun e => hij (param_inj (c := 1 / 4) (by norm_num) (by norm_num) e.symm)
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(w (i + j) - t i) / (t j - t i), ?_⟩
  ext k; fin_cases k <;> simp [AffineMap.lineMap_apply, P, Q] <;> field_simp
  · linear_combination (t j - t i) * hsec
  · ring

theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.even_upper_bound := by
  classical
  filter_upwards [Filter.eventually_ge_atTop 6] with n hn
  rintro ⟨m, rfl⟩
  have hm : 3 ≤ m := by omega
  let : NeZero m := ⟨by omega⟩
  let V := (univ : Finset (Fin m)).image P
  let W := (univ : Finset (Fin m)).image Q
  let S := V ∪ W
  let T := (univ : Finset (Fin m)).image fun i => line[ℝ, P i, Q (i + i)]
  have cv : V.card = m := by simp [V, card_image_of_injective _ pinj]
  have cw : W.card = m := by simp [W, card_image_of_injective _ qinj]
  have dis : Disjoint V W := by
    simp only [disjoint_left, V, W, mem_image, mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩; exact pq_ne i j he.symm
  have cs : S.card = m + m := by rw [card_union_of_disjoint dis, cv, cw]
  have hp (i : Fin m) : P i ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hq (i : Fin m) : Q i ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have nc : ¬ Collinear ℝ (S : Set ℝ²) := fun h => by
    obtain ⟨c, hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (h.mem_affineSpan_of_mem_of_ne (hq i0) (hq i1) (hp i0) (qinj.ne h01))
    have e : (t i0) ^ 2 = -1 := by
      have := congrArg (· 0) hc; simp [AffineMap.lineMap_apply, P, Q] at this; linarith
    nlinarith [sq_nonneg (t i0)]
  suffices h : Erdos210.f (m + m) ≤ m by omega
  refine (Erdos210.f_le cs nc).trans ((card_le_card (show ordinaryLines S ⊆ T from ?_)).trans (card_image_le.trans (by simp)))
  intro L hL
  obtain ⟨⟨a, ha, b, hb, hab, hlab⟩, hcard⟩ := mem_ordinaryLines.mp hL
  let U := S.filter (· ∈ L)
  have hlim {a b c : ℝ²} (aS : a ∈ S) (bS : b ∈ S) (cS : c ∈ S)
      (aL : a ∈ L) (bL : b ∈ L) (cL : c ∈ L) (ab : a ≠ b) : c = a ∨ c = b := by
    have he : {a, b} = U := eq_of_subset_of_card_le
      (by simp [U, insert_subset_iff, singleton_subset_iff, aS, aL, bS, bL]) (by simp [U, hcard, ab])
    have hx : c ∈ U := mem_filter.mpr ⟨cS, cL⟩
    simpa [← he] using hx
  have mixed (i j : Fin m) (he : line[ℝ, P i, Q j] = L) : L ∈ T := by
    by_cases ht : j = i + i
    · exact mem_image.mpr ⟨i, mem_univ _, ht ▸ he⟩
    let k := j - i
    have hk : i + k = j := by dsimp [k]; abel
    have hki : i ≠ k := fun h => ht (by simpa [← h] using hk.symm)
    have hsame := affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ (P i) (P k)) (hk ▸ dir_on_chord hki) (pq_ne i j)
    have pk : P k ∈ L := by rw [← he, hsame]; exact right_mem_affineSpan_pair _ _ _
    exact ((hlim (hp i) (hq j) (hp k) (he ▸ left_mem_affineSpan_pair _ _ _)
      (he ▸ right_mem_affineSpan_pair _ _ _) pk (pq_ne i j)).elim
      (fun h => hki (pinj h.symm)) (pq_ne k j)).elim
  have param (z : ℝ²) (hz : z ∈ S) : (∃ i : Fin m, P i = z) ∨ ∃ i : Fin m, Q i = z := by
    simpa [S, V, W] using hz
  rcases param a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases param b hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · subst L
    exact ((hlim (hp i) (hp j) (hq (i + j)) (left_mem_affineSpan_pair _ _ _)
      (right_mem_affineSpan_pair _ _ _) (dir_on_chord fun e => hab (congrArg P e)) hab).elim
      (pq_ne _ _).symm (pq_ne _ _).symm).elim
  · exact mixed i j hlab
  · exact mixed j i (by rwa [AffineSubspace.affineSpan_pair_comm])
  · have hij : i ≠ j := fun e => hab (congrArg Q e)
    have hne : w j - w i ≠ 0 := sub_ne_zero.mpr fun e => hij (param_inj (c := 1 / 2) (by norm_num) (by norm_num) e.symm)
    have hsub : W ⊆ U := fun z hz => by
      obtain ⟨k, _, rfl⟩ := mem_image.mp hz
      refine mem_filter.mpr ⟨hq k, hlab ▸ mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨(w k - w i) / (w j - w i), ?_⟩⟩
      ext r; fin_cases r <;> simp [AffineMap.lineMap_apply, Q] <;> field_simp <;> ring
    have hle := card_le_card hsub; change W.card ≤ (S.filter _).card at hle; rw [cw, hcard] at hle; omega

end
end
