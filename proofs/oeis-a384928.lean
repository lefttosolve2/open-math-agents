import OMAStatements.S_oeis_a384928

open OMA.S_oeis_a384928

private lemma even_sym : ∀ (L : ℕ) (p : ℕ → Bool),
    (∀ i < L, p (L - 1 - i) = p i) → (∀ i < L, 2 * i + 1 = L → p i = false) →
    Even ((List.range L).filter p).length
  | 0, _, _, _ => by simp
  | 1, p, _, h => by simp [List.range_succ, h 0 (by omega) rfl]
  | L + 2, p, hs, hm => by
    have h1 : List.range (L + 2) = 0 :: (List.range L).map (· + 1) ++ [L + 1] := by
      rw [List.range_succ, List.range_succ_eq_map]
    have h2 := even_sym L (p ∘ (· + 1))
      (fun i hi => by
        change p (L - 1 - i + 1) = p (i + 1)
        rw [show L - 1 - i + 1 = L + 2 - 1 - (i + 1) by omega]
        exact hs (i + 1) (by omega))
      (fun i hi h => hm (i + 1) (by omega) (by omega))
    have h3 : p (L + 1) = p 0 := by simpa using hs 0 (by omega)
    rw [h1, List.filter_append, List.length_append, List.filter_cons, List.filter_map]
    simp only [List.filter_cons, List.filter_nil, h3]
    cases p 0 <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a384928.main := by
  intro k
  set m := tri (2 * k + 1)
  have hm : m = (2 * k + 1) * (k + 1) := by
    change (2 * k + 1) * (2 * k + 1 + 1) / 2 = _
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, ← Nat.mul_assoc, Nat.mul_comm (2 * k + 1) 2,
      Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  have hm0 : 0 < m := hm ▸ Nat.mul_pos (by omega) (by omega)
  set ds := sortedDivisors m
  have hmem {d} : d ∈ ds ↔ d ∣ m := by simp [ds, sortedDivisors, Nat.mem_divisors, hm0.ne']
  have hpos {d} (h : d ∈ ds) : 0 < d := Nat.pos_of_dvd_of_pos (hmem.mp h) hm0
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hlt : ds.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨Finset.pairwise_sort _ _, hnd⟩).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
  have hrev : ds.reverse = ds.map (m / ·) := by
    have hdec : (ds.map (m / ·)).Pairwise (· > ·) :=
      List.pairwise_map.mpr <| hlt.imp_of_mem fun {a b} ha hb hab => by
        have h1 := Nat.mul_div_cancel' (hmem.mp ha)
        have h2 := Nat.mul_div_cancel' (hmem.mp hb)
        have h3 : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm0 (hmem.mp ha)) (hpos ha)
        by_contra h
        exact (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hab h3)
          (Nat.mul_le_mul_left b (Nat.not_lt.mp h))).ne (h1.trans h2.symm)
    have hperm : ds.reverse.Perm (ds.map (m / ·)) :=
      (List.perm_ext_iff_of_nodup (List.nodup_reverse.mpr hnd) (hdec.imp ne_of_gt)).mpr fun x => by
        simp only [List.mem_reverse, List.mem_map, hmem]
        exact ⟨fun hx => ⟨m / x, Nat.div_dvd_of_dvd hx, Nat.div_div_self hx hm0.ne'⟩,
          fun ⟨d, hd, hdx⟩ => hdx ▸ Nat.div_dvd_of_dvd hd⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim)
      (List.pairwise_reverse.mpr hlt) hdec
  have hmul {i j} (hi : i < ds.length) (hj : j < ds.length) (h : i + j + 1 = ds.length) :
      ds[i] * ds[j] = m := by
    have h1 : ds[j] = ds.reverse[i]'(by simp [hi]) := by
      simp [List.getElem_reverse, show ds.length - 1 - i = j by omega]
    simp only [h1, hrev, List.getElem_map]
    exact Nat.mul_div_cancel' (hmem.mp (List.getElem_mem hi))
  have hne : ds.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (List.length_pos_of_mem (hmem.mpr (one_dvd m))))
  change Odd (numTwoDenseSublists m)
  simp only [numTwoDenseSublists, show sortedDivisors m = ds from rfl, hne,
    Bool.false_eq_true, ↓reduceIte]
  suffices Even ((List.range (ds.length - 1)).filter
      (fun i => decide (2 * ds.getD i 0 < ds.getD (i + 1) 0))).length by
    obtain ⟨t, ht⟩ := this; exact ⟨t, by omega⟩
  refine even_sym (ds.length - 1) _ (fun i hi => ?_) (fun i hi hmid => ?_)
  · set j := ds.length - 1 - 1 - i
    have hj : j + 1 < ds.length := by omega
    have hi1 : i + 1 < ds.length := by omega
    simp only [List.getD_eq_getElem?_getD, show j < ds.length by omega, hj,
      show i < ds.length by omega, hi1, getElem?_pos, Option.getD_some, decide_eq_decide]
    have h1 := hmul (show i < ds.length by omega) hj (by omega)
    have h2 := hmul hi1 (show j < ds.length by omega) (by omega)
    have hf : ∀ {a b c d}, 0 < a → 0 < b → a * d = m → b * c = m → 2 * c < d → 2 * a < b :=
      fun {a b c d} ha hb h1 h2 h => Nat.lt_of_mul_lt_mul_left (a := m) <| by
        have h' := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hb) ha
        have hl : m * (2 * a) = 2 * c * b * a := by rw [← h2]; ac_rfl
        have hr : d * b * a = m * b := by rw [← h1]; ac_rfl
        omega
    exact ⟨hf (hpos (List.getElem_mem _)) (hpos (List.getElem_mem _)) h1 h2,
      hf (hpos (List.getElem_mem _)) (hpos (List.getElem_mem _))
        (by rw [Nat.mul_comm]; exact h2) (by rw [Nat.mul_comm]; exact h1)⟩
  · have hi1 : i + 1 < ds.length := by omega
    simp only [List.getD_eq_getElem?_getD, show i < ds.length by omega, hi1,
      getElem?_pos, Option.getD_some, decide_eq_false_iff_not]
    have hprod := hmul (show i < ds.length by omega) hi1 (by omega)
    obtain ⟨t, ht, hdt⟩ := List.getElem_of_mem (hmem.mpr (hm ▸ dvd_mul_left (k + 1) (2 * k + 1)))
    have hge : k + 1 ≤ ds[i] := by
      by_contra hlt'
      have hle1 : ds[i + 1] ≤ k + 1 := by
        have hti : i < t := by
          by_contra h; rcases eq_or_lt_of_le (show t ≤ i by omega) with rfl | h'
          · omega
          · have := List.pairwise_iff_getElem.mp hlt _ _ ht (by omega) h'; omega
        rw [← hdt]
        rcases eq_or_lt_of_le (show i + 1 ≤ t by omega) with rfl | h'
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hlt _ _ hi1 ht h').le
      have h1 := Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right (show ds[i] < k + 1 by omega) (hpos (List.getElem_mem hi1)))
        (Nat.mul_le_mul_left (k + 1) hle1)
      have h2 := Nat.mul_le_mul_right (k + 1) (show k + 1 ≤ 2 * k + 1 by omega)
      omega
    intro h
    have h3 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 * k + 1) hge)
      (Nat.mul_lt_mul_of_pos_left (show 2 * k + 1 < ds[i + 1] by omega) (by omega))
    rw [hprod, hm, Nat.mul_comm] at h3; omega
