import OMAReductions.R_oeis_a345079_R1

open Polynomial OMA.S_oeis_a345079

namespace OMA.OeisA345079H1

private noncomputable def ofList (l : List ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i

private lemma list_sum_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma coeff_ofList (l : List ℤ) (k : ℕ) : (ofList l).coeff k = l.getD k 0 := by
  unfold ofList
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k < l.length
  · rw [Finset.sum_ite_eq (Finset.range l.length) k (fun i => l.getD i 0)]
    simp [hk]
  · rw [Finset.sum_eq_zero]
    · exact (List.getD_eq_default l 0 (by omega)).symm
    · intro i hi
      have hil : i < l.length := Finset.mem_range.mp hi
      simp [show k ≠ i by omega]

private def listEq (a b : List ℤ) : Bool :=
  (List.range (max a.length b.length)).all fun k => a.getD k 0 == b.getD k 0

private lemma ofList_eq_of_listEq {a b : List ℤ} (h : listEq a b = true) :
    ofList a = ofList b := by
  ext k
  rw [coeff_ofList, coeff_ofList]
  by_cases hk : k < max a.length b.length
  · unfold listEq at h
    rw [List.all_eq_true] at h
    have hk' := h k (List.mem_range.mpr hk)
    exact beq_iff_eq.mp hk'
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

private def polyMul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun k =>
    ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum

private lemma ofList_mul (a b : List ℤ) : ofList a * ofList b = ofList (polyMul a b) := by
  ext k
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (ofList a).coeff i * (ofList b).coeff j)]
  simp_rw [coeff_ofList]
  by_cases hk : k < a.length + b.length
  · have hget : (polyMul a b).getD k 0 =
        ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum := by
      unfold polyMul
      rw [List.getD_eq_getElem _ _ (by simp [hk])]
      simp
    rw [hget, list_sum_eq_finset_sum]
  · have hlen : (polyMul a b).length = a.length + b.length := by simp [polyMul]
    rw [List.getD_eq_default _ _ (by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases ha : i < a.length
    · have hb : b.length ≤ k - i := by omega
      rw [List.getD_eq_default b 0 hb, mul_zero]
    · rw [List.getD_eq_default a 0 (by omega), zero_mul]

private def polyExpand (p : ℕ) (a : List ℤ) : List ℤ :=
  (List.range (p * a.length)).map fun k =>
    if k % p = 0 then a.getD (k / p) 0 else 0

private lemma expand_ofList {p : ℕ} (hp : 0 < p) (a : List ℤ) :
    expand ℤ p (ofList a) = ofList (polyExpand p a) := by
  ext k
  rw [coeff_expand hp]
  simp_rw [coeff_ofList]
  by_cases hk : k < p * a.length
  · have hget : (polyExpand p a).getD k 0 =
        if k % p = 0 then a.getD (k / p) 0 else 0 := by
      unfold polyExpand
      rw [List.getD_eq_getElem _ _ (by simp [hk])]
      simp
    rw [hget]
    by_cases hd : p ∣ k
    · have hmod : k % p = 0 := Nat.mod_eq_zero_of_dvd hd
      simp [hd, hmod]
    · have hmod : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hd, hmod]
  · have hlen : (polyExpand p a).length = p * a.length := by simp [polyExpand]
    rw [List.getD_eq_default (polyExpand p a) 0 (by omega)]
    by_cases hd : p ∣ k
    · simp only [hd, ↓reduceIte]
      have hdiv : a.length ≤ k / p := by
        obtain ⟨q, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left q hp]
        exact le_of_not_gt fun hq => hk (Nat.mul_lt_mul_of_pos_left hq hp)
      exact List.getD_eq_default a 0 hdiv
    · simp [hd]

private lemma cyclotomic_step {n p : ℕ} {Ln Lnp : List ℤ}
    (hp : p.Prime) (hnd : ¬ p ∣ n)
    (hn : cyclotomic n ℤ = ofList Ln)
    (hchk : listEq (polyMul Lnp Ln) (polyExpand p Ln) = true) :
    cyclotomic (n * p) ℤ = ofList Lnp := by
  have hmul : cyclotomic (n * p) ℤ * cyclotomic n ℤ = ofList Lnp * cyclotomic n ℤ := by
    rw [← cyclotomic_expand_eq_cyclotomic_mul hp hnd ℤ, hn, expand_ofList hp.pos,
      ← ofList_eq_of_listEq hchk, ← ofList_mul]
  exact mul_right_cancel₀ (cyclotomic_ne_zero n ℤ) hmul

private def listInBounds (L : List ℤ) (d : ℕ) (mn mx : ℤ) : Bool :=
  (List.range (d + 1)).all fun i => decide (mn ≤ L.getD i 0) && decide (L.getD i 0 ≤ mx)

private lemma natDegree_of_ofList {L : List ℤ} {d : ℕ}
    (hlen : L.length = d + 1) (hlead : L.getD d 0 ≠ 0) :
    (ofList L).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_ofList, List.getD_eq_default _ _ (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [coeff_ofList]
    exact hlead

private lemma spread_of_ofList {n d iMin iMax : ℕ} {L : List ℤ} {mn mx : ℤ}
    (hcyc : cyclotomic n ℤ = ofList L)
    (hlen : L.length = d + 1) (hlead : L.getD d 0 ≠ 0)
    (hmin_le : iMin ≤ d) (hmax_le : iMax ≤ d)
    (hmin_eq : L.getD iMin 0 = mn) (hmax_eq : L.getD iMax 0 = mx)
    (hb : listInBounds L d mn mx = true) :
    a n = mx - mn := by
  have hdeg : (cyclotomic n ℤ).natDegree = d := by
    rw [hcyc]; exact natDegree_of_ofList hlen hlead
  have hbounds : ∀ i ∈ Finset.range (d + 1), mn ≤ (cyclotomic n ℤ).coeff i ∧ (cyclotomic n ℤ).coeff i ≤ mx := by
    intro i hi
    have hilt : i < d + 1 := Finset.mem_range.mp hi
    unfold listInBounds at hb
    rw [List.all_eq_true] at hb
    have hbi := hb i (List.mem_range.mpr hilt)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbi
    rw [hcyc, coeff_ofList]
    exact hbi
  have hne : (Finset.range ((cyclotomic n ℤ).natDegree + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hsup : (Finset.range ((cyclotomic n ℤ).natDegree + 1)).sup' hne
      (fun k => (cyclotomic n ℤ).coeff k) = mx := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i hi
      rw [hdeg] at hi
      exact (hbounds i hi).2
    · have hi : iMax ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1) := by
        rw [hdeg, Finset.mem_range]; omega
      have hval : (cyclotomic n ℤ).coeff iMax = mx := by rw [hcyc, coeff_ofList, hmax_eq]
      exact hval ▸ Finset.le_sup' (f := fun k => (cyclotomic n ℤ).coeff k) hi
  have hinf : (Finset.range ((cyclotomic n ℤ).natDegree + 1)).inf' hne
      (fun k => (cyclotomic n ℤ).coeff k) = mn := by
    apply le_antisymm
    · have hi : iMin ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1) := by
        rw [hdeg, Finset.mem_range]; omega
      have hval : (cyclotomic n ℤ).coeff iMin = mn := by rw [hcyc, coeff_ofList, hmin_eq]
      exact hval ▸ Finset.inf'_le (f := fun k => (cyclotomic n ℤ).coeff k) hi
    · rw [Finset.le_inf'_iff]
      intro i hi
      rw [hdeg] at hi
      exact (hbounds i hi).1
  unfold a
  rw [hsup, hinf]

private def L1 : List ℤ := [-1, 1]
private def L2 : List ℤ := [1, 1]
private def L3 : List ℤ := [1, 1, 1]
private def L4 : List ℤ := [1, 0, 1]
private def L15 : List ℤ := [1, -1, 0, 1, -1, 1, 0, -1, 1]
private def L30 : List ℤ := [1, 1, 0, -1, -1, -1, 0, 1, 1]
private def L105 : List ℤ :=
  [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1,
   0, -1, 0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]
private def L330 : List ℤ :=
  [1, -1, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, -1, 2, -2, 1, 0, -1, 1, -1, 0, 0,
   0, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 2,
   -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 2, -1, 0, 1, -1, 1, 0, 0, 0, 1,
   -1, 1, 0, 0, 1, -1, 1]

private lemma cyc1 : cyclotomic 1 ℤ = ofList L1 := by
  rw [cyclotomic_one]
  simp [ofList, L1, Finset.sum_range_succ]
  ring

private lemma cyc2 : cyclotomic 2 ℤ = ofList L2 := by
  rw [cyclotomic_two]
  simp [ofList, L2, Finset.sum_range_succ]
  ring

private lemma cyc3 : cyclotomic 3 ℤ = ofList L3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [cyclotomic_prime]
  simp [ofList, L3, Finset.sum_range_succ]

private lemma cyc4 : cyclotomic 4 ℤ = ofList L4 := by
  have h := cyclotomic_expand_eq_cyclotomic (p := 2) (n := 2) (by decide) (by decide) ℤ
  rw [show 2 * 2 = 4 by decide] at h
  rw [← h, cyc2, expand_ofList (by decide)]
  exact ofList_eq_of_listEq (by decide)

private lemma cyc15 : cyclotomic 15 ℤ = ofList L15 := by
  simpa using cyclotomic_step (n := 3) (p := 5) (Ln := L3) (Lnp := L15)
    (by decide) (by decide) cyc3 (by decide)

private lemma cyc30 : cyclotomic 30 ℤ = ofList L30 := by
  simpa using cyclotomic_step (n := 15) (p := 2) (Ln := L15) (Lnp := L30)
    (by decide) (by decide) cyc15 (by decide)

private lemma cyc105 : cyclotomic 105 ℤ = ofList L105 := by
  simpa using cyclotomic_step (n := 15) (p := 7) (Ln := L15) (Lnp := L105)
    (by decide) (by decide) cyc15 (by decide +kernel)

private lemma cyc330 : cyclotomic 330 ℤ = ofList L330 := by
  simpa using cyclotomic_step (n := 30) (p := 11) (Ln := L30) (Lnp := L330)
    (by decide) (by decide) cyc30 (by decide +kernel)

private lemma a_2 : a 2 = 0 :=
  (spread_of_ofList (d := 1) (iMin := 0) (iMax := 0) (mn := 1) (mx := 1)
    cyc2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (by decide)

private lemma a_4 : a 4 = 1 :=
  (spread_of_ofList (d := 2) (iMin := 1) (iMax := 0) (mn := 0) (mx := 1)
    cyc4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (by decide)

private lemma a_1 : a 1 = 2 :=
  (spread_of_ofList (d := 1) (iMin := 0) (iMax := 1) (mn := -1) (mx := 1)
    cyc1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (by decide)

private lemma a_105 : a 105 = 3 :=
  (spread_of_ofList (d := 48) (iMin := 7) (iMax := 0) (mn := -2) (mx := 1)
    cyc105 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans
    (by decide)

private lemma a_330 : a 330 = 4 :=
  (spread_of_ofList (d := 80) (iMin := 17) (iMax := 16) (mn := -2) (mx := 2)
    cyc330 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)).trans
    (by decide)

end OMA.OeisA345079H1

theorem OMA.solution : OMA.R_oeis_a345079_R1.H1 := by
  intro k hk
  interval_cases k
  · exact ⟨2, by decide, OMA.OeisA345079H1.a_2⟩
  · exact ⟨4, by decide, OMA.OeisA345079H1.a_4⟩
  · exact ⟨1, by decide, OMA.OeisA345079H1.a_1⟩
  · exact ⟨105, by decide, OMA.OeisA345079H1.a_105⟩
  · exact ⟨330, by decide, OMA.OeisA345079H1.a_330⟩
