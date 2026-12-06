import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1

private theorem density_bounds {n p T : ℕ} (hn : n ≤ p) (hd : T * p ^ 2 < n ^ 3) :
    T < n ∧ T * p < n ^ 2 := by
  constructor
  · have h : T * p ^ 2 < n * p ^ 2 := hd.trans_le (by
        calc n ^ 3 = n * n ^ 2 := by ring
             _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
    exact Nat.lt_of_mul_lt_mul_right h
  · have h : T * p * p < n ^ 2 * p := by
      calc T * p * p = T * p ^ 2 := by ring
           _ < n ^ 3 := hd
           _ = n ^ 2 * n := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ hn
    exact Nat.lt_of_mul_lt_mul_right h

private theorem popular_outside {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (f : ZMod p → ℕ) {n : ℕ} (hn : 6 ≤ n) (hf : ∀ h, f h ≤ n)
    (hloss : 3 * D.card * p < n ^ 2)
    (henergy : (n * (n - 1)) ^ 2 ≤ p * n * ∑ h, f h) :
    ∃ h ∉ D, n ^ 3 ≤ 3 * p ^ 2 * f h := by
  classical
  let G := Finset.univ \ D
  have hpart : (∑ h ∈ G, f h) + (∑ h ∈ D, f h) = ∑ h, f h :=
    Finset.sum_sdiff (Finset.subset_univ D)
  have hbad : ∑ h ∈ D, f h ≤ D.card * n := D.sum_le_card_nsmul f n (fun h _ => hf h)
  have hcancel : n * (n - 1) ^ 2 ≤ p * ∑ h, f h := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ (by omega)
    calc n * (n * (n - 1) ^ 2) = (n * (n - 1)) ^ 2 := by ring
         _ ≤ _ := henergy
         _ = _ := by ring
  have hsquare : 2 * n ^ 2 ≤ 3 * (n - 1) ^ 2 := by
    generalize he : n - 1 = v
    have hev : n = v + 1 := by omega
    rw [hev]
    have hv : 5 ≤ v := by omega
    nlinarith only [hv, Nat.mul_le_mul_left v hv]
  have htwice : 2 * n ^ 3 ≤ 3 * p * ∑ h, f h := by
    calc 2 * n ^ 3 = n * (2 * n ^ 2) := by ring
         _ ≤ n * (3 * (n - 1) ^ 2) := Nat.mul_le_mul_left _ hsquare
         _ = 3 * (n * (n - 1) ^ 2) := by ring
         _ ≤ 3 * (p * ∑ h, f h) := Nat.mul_le_mul_left _ hcancel
         _ = _ := by ring
  have hdiscard : 3 * p * (∑ h ∈ D, f h) < n ^ 3 := by
    calc _ ≤ 3 * p * (D.card * n) := Nat.mul_le_mul_left _ hbad
         _ = (3 * D.card * p) * n := by ring
         _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_right hloss (by omega)
         _ = _ := by ring
  rw [← hpart, Nat.mul_add] at htwice
  have hgood : n ^ 3 < 3 * p * ∑ h ∈ G, f h := by omega
  have hne : G.Nonempty := by
    by_contra! he
    simp [he] at hgood
  obtain ⟨h, hh, hmax⟩ := G.exists_max_image f hne
  have hcount : G.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ G
  have hsum : ∑ j ∈ G, f j ≤ p * f h :=
    (G.sum_le_card_nsmul f _ hmax).trans (Nat.mul_le_mul_right _ hcount)
  refine ⟨h, (Finset.mem_sdiff.mp hh).2, hgood.le.trans ?_⟩
  calc 3 * p * ∑ j ∈ G, f j ≤ 3 * p * (p * f h) := Nat.mul_le_mul_left _ hsum
       _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1.H1 := by
  classical
  intro k p inst hk hp B hd he
  have hBp : B.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ B
  obtain ⟨hB, hsq⟩ := density_bounds hBp hd
  refine ⟨hB.trans_le hBp, ?_⟩
  let D := (Finset.range k).image (fun j : ℕ => (j : ZMod p)) ∪
    (Finset.range k).image (fun j : ℕ => -(j : ZMod p))
  have hD : D.card ≤ k + k := by
    apply (Finset.card_union_le _ _).trans
    simpa using Nat.add_le_add
      (Finset.card_image_le (s := Finset.range k) (f := fun j : ℕ => (j : ZMod p)))
      (Finset.card_image_le (s := Finset.range k) (f := fun j : ℕ => -(j : ZMod p)))
  have hkpow : 8 * k ≤ (8 * k) ^ 3 := by
    calc 8 * k = (8 * k) ^ 1 := (pow_one _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : 3 * D.card ≤ (8 * k) ^ 3 := by omega
  let f := fun h : ZMod p => (B.filter (fun y => y + 1 ∈ B ∧ y + h ∈ B)).card
  obtain ⟨h, hDout, hpop⟩ := popular_outside D f (by omega : 6 ≤ B.card)
    (fun _ => Finset.card_filter_le _ _) ((Nat.mul_le_mul_right p ht).trans_lt hsq) he
  refine ⟨h, ?_, hpop⟩
  intro j hj
  constructor
  · rintro rfl
    exact hDout (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
  · rintro rfl
    exact hDout (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
