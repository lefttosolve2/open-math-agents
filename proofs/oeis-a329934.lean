import OMAStatements.S_oeis_a329934

namespace OMA.S_oeis_a329934

def zseq (i : ℕ) : ℕ := term (i + 1)

def countIn (a : ℕ → ℕ) (n v : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => a i = v).card

lemma countIn_succ (a : ℕ → ℕ) (n v : ℕ) :
    countIn a (n + 1) v = countIn a n v + (if a n = v then 1 else 0) := by
  unfold countIn
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : a n = v
  · simp [h]
  · simp [h]

lemma reverseTerms_ne_nil (m : ℕ) : reverseTerms m ≠ [] := by
  cases m <;> simp [reverseTerms]

lemma headD_mem_nat {xs : List ℕ} (h : xs ≠ []) (d : ℕ) : xs.headD d ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons x xs => simp

lemma headD_eq_headD_of_ne_nil {xs : List ℕ} (h : xs ≠ []) (d e : ℕ) :
    xs.headD d = xs.headD e := by
  cases xs with
  | nil => contradiction
  | cons x xs => rfl

lemma nextValue_pos (xs : List ℕ) (h : xs ≠ []) : 0 < nextValue xs := by
  unfold nextValue
  have hc : 0 < xs.count (xs.headD 0) := by
    exact List.count_pos_iff.mpr (headD_mem_nat h 0)
  omega

lemma reverseTerms_pos_mem {m x : ℕ} (hx : x ∈ reverseTerms m) : 0 < x := by
  induction m generalizing x with
  | zero =>
      simp [reverseTerms] at hx
      omega
  | succ m ih =>
      simp [reverseTerms] at hx
      rcases hx with hxhead | hxtail
      · rw [hxhead]
        exact nextValue_pos (reverseTerms m) (reverseTerms_ne_nil m)
      · exact ih hxtail

lemma zseq_zero : zseq 0 = 1 := rfl

lemma zseq_one : zseq 1 = 1 := rfl

lemma zseq_pos (i : ℕ) : 0 < zseq i := by
  unfold zseq term
  exact reverseTerms_pos_mem (headD_mem_nat (reverseTerms_ne_nil _) 1)

lemma zseq_succ_eq_nextValue (m : ℕ) : zseq (m + 2) = nextValue (reverseTerms m) := by
  simp [zseq, term, reverseTerms]

lemma head_reverseTerms (m : ℕ) : (reverseTerms m).headD 0 = zseq (m + 1) := by
  have hne := reverseTerms_ne_nil m
  calc
    (reverseTerms m).headD 0 = (reverseTerms m).headD 1 :=
      headD_eq_headD_of_ne_nil hne 0 1
    _ = zseq (m + 1) := by
      simp [zseq, term]

lemma count_reverseTerms (m x : ℕ) :
    (reverseTerms m).count x = countIn zseq (m + 2) x := by
  induction m with
  | zero =>
      rw [show 0 + 2 = 1 + 1 by omega, countIn_succ, countIn_succ]
      simp only [zseq_zero, zseq_one]
      by_cases hx : 1 = x
      · subst x
        decide
      · simp [reverseTerms, countIn, hx]
  | succ m ih =>
      simp [reverseTerms, List.count_cons, ih, beq_iff_eq]
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, countIn_succ zseq (m + 2) x,
        zseq_succ_eq_nextValue m]

lemma zseq_succ_count (q : ℕ) :
    countIn zseq (q + 1) (zseq q) ≤ zseq (q + 1) := by
  cases q with
  | zero =>
      decide
  | succ r =>
      rw [zseq_succ_eq_nextValue r]
      unfold nextValue
      have hc : countIn zseq (r + 2) (zseq (r + 1)) =
          (reverseTerms r).count (zseq (r + 1)) :=
        (count_reverseTerms r (zseq (r + 1))).symm
      rw [hc]
      rw [← head_reverseTerms r]
      omega


lemma exists_large_sq (a : ℕ → ℕ) (hpos : ∀ i, 0 < a i)
    (hrec : ∀ q, countIn a (q + 1) (a q) ≤ a (q + 1))
    {n : ℕ} (hn : 0 < n) :
    ∃ p, p < n + 1 ∧ n ≤ (a p)^2 := by
  have hsne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) a hsne
  have hmaps : ∀ i ∈ Finset.range n, a i ∈ Finset.Icc 1 (a p) := by
    intro i hi
    have hilt : i < n := Finset.mem_range.mp hi
    have hiS : i ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    exact Finset.mem_Icc.mpr ⟨hpos i, hpmax i hiS⟩
  have hpge1 : 1 ≤ a p := by
    have h := hpos p
    omega
  have htne : (Finset.Icc 1 (a p)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hpge1⟩⟩
  obtain ⟨v, hvT, hvmax⟩ := Finset.exists_max_image (Finset.Icc 1 (a p))
    (fun v => countIn a n v) htne
  have hcard := Finset.card_le_mul_card_image_of_maps_to hmaps (countIn a n v) hvmax
  have hnKM : n ≤ countIn a n v * a p := by
    simpa [Nat.card_Icc] using hcard
  have hKpos : 0 < countIn a n v := by
    by_contra hnot
    have hK0 : countIn a n v = 0 := by omega
    rw [hK0, zero_mul] at hnKM
    omega
  let O : Finset ℕ := (Finset.range n).filter fun i => a i = v
  have hOne : O.Nonempty := by
    exact Finset.card_pos.mp (by simpa [O, countIn] using hKpos)
  let q : ℕ := O.max' hOne
  have hqmemO : q ∈ O := Finset.max'_mem O hOne
  have hqmemfilter : q ∈ (Finset.range n).filter (fun i => a i = v) := by
    simpa [O] using hqmemO
  rcases Finset.mem_filter.mp hqmemfilter with ⟨hqr, haq⟩
  have hqlt : q < n := Finset.mem_range.mp hqr
  have hqmax : ∀ x, x ∈ (Finset.range n).filter (fun i => a i = v) → x ≤ q := by
    intro x hx
    have hxO : x ∈ O := by simpa [O] using hx
    exact Finset.le_max' O x hxO
  have hOEq : (Finset.range (q + 1)).filter (fun i => a i = v) =
      (Finset.range n).filter (fun i => a i = v) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxr, hxa⟩
      have hxq : x < q + 1 := Finset.mem_range.mp hxr
      have hxn : x < n := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxn, hxa⟩
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxr, hxa⟩
      have hxq : x ≤ q := hqmax x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hxq), hxa⟩
  have hcard_eq : countIn a (q + 1) v = countIn a n v := by
    unfold countIn
    rw [hOEq]
  have hrecq := hrec q
  rw [haq] at hrecq
  have hKnext : countIn a n v ≤ a (q + 1) := by
    rw [← hcard_eq]
    exact hrecq
  have hq1mem : q + 1 ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]
    omega
  have hKleM : countIn a n v ≤ a p := hKnext.trans (hpmax (q + 1) hq1mem)
  have hnle : n ≤ (a p)^2 := by
    rw [sq]
    exact hnKM.trans (Nat.mul_le_mul_right (a p) hKleM)
  exact ⟨p, Finset.mem_range.mp hpS, hnle⟩

lemma zseq_large_sq {n : ℕ} (hn : 0 < n) :
    ∃ p, p < n + 1 ∧ n ≤ (zseq p)^2 :=
  exists_large_sq zseq zseq_pos zseq_succ_count hn

lemma log_two_pow_add_one_le (m : ℕ) (hm : 0 < m) :
    Nat.log 2 (2 ^ (4 * m) + 1) ≤ 4 * m := by
  have hexp : 1 ≤ 4 * m := by omega
  have hXge2 : 2 ≤ 2 ^ (4 * m) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
    simpa using h
  have hltpow : 2 ^ (4 * m) + 1 < 2 ^ (4 * m + 1) := by
    rw [pow_succ]
    omega
  have hloglt : Nat.log 2 (2 ^ (4 * m) + 1) < 4 * m + 1 := by
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hltpow
  exact Nat.lt_succ_iff.mp hloglt

lemma exists_power_bound (C B : ℕ) :
    ∃ n L, 0 < n ∧ B^2 < n ∧ Nat.log 2 (n + 1) ≤ L ∧ (C * L)^2 < n := by
  let D : ℕ := C + B + 1
  let m : ℕ := 16 * D^2
  have hDpos : 0 < D := by
    dsimp [D]
    omega
  have hmpos : 0 < m := by
    exact Nat.mul_pos (by decide : 0 < 16) (pow_pos hDpos 2)
  have hCD : C < D := by
    dsimp [D]
    omega
  have hC2D2 : C^2 < D^2 := Nat.pow_lt_pow_left hCD (by decide : 2 ≠ 0)
  have hC16 : 16 * C^2 < 16 * D^2 :=
    mul_lt_mul_of_pos_left hC2D2 (by decide : 0 < 16)
  have hC_lt_m : 16 * C^2 < m := by
    simpa [m] using hC16
  have hm2pos : 0 < m^2 := pow_pos hmpos 2
  have hstep : 16 * C^2 * m^2 < m * m^2 :=
    mul_lt_mul_of_pos_right hC_lt_m hm2pos
  have htarget : (C * (4 * m))^2 < 2 ^ (4 * m) := by
    calc
      (C * (4 * m))^2 = 16 * C^2 * m^2 := by ring
      _ < m * m^2 := hstep
      _ = m^3 := by ring
      _ < (2^m)^3 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide : 3 ≠ 0)
      _ ≤ (2^m)^4 := Nat.pow_le_pow_right (pow_pos (by decide : 0 < 2) m) (by decide : 3 ≤ 4)
      _ = 2 ^ (4 * m) := by
        rw [← pow_mul 2 m 4, Nat.mul_comm m 4]
  have hBD : B < D := by
    dsimp [D]
    omega
  have hB2D2 : B^2 < D^2 := Nat.pow_lt_pow_left hBD (by decide : 2 ≠ 0)
  have hD2pos : 0 < D^2 := pow_pos hDpos 2
  have hD2lt : D^2 < 16 * D^2 := by
    have h := mul_lt_mul_of_pos_right (by decide : 1 < 16) hD2pos
    simpa using h
  have hB2m : B^2 < m := lt_trans hB2D2 (by simpa [m] using hD2lt)
  have hpwle : 2^m ≤ 2^(4 * m) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hBltn : B^2 < 2^(4 * m) :=
    lt_of_lt_of_le (lt_trans hB2m Nat.lt_two_pow_self) hpwle
  exact ⟨2 ^ (4 * m), 4 * m, pow_pos (by decide : 0 < 2) _, hBltn,
    log_two_pow_add_one_le m hmpos, htarget⟩

end OMA.S_oeis_a329934

open OMA.S_oeis_a329934

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329934.main) := by
  intro hmain
  rcases hmain with ⟨C, N, hCpos, hbound⟩
  let B : ℕ := ∑ i ∈ Finset.range N, zseq i
  obtain ⟨n, L, hnpos, hBltn, hlogle, hCltn⟩ := exists_power_bound C B
  obtain ⟨p, hplt, hnle⟩ := zseq_large_sq hnpos
  have hpN : N ≤ p + 1 := by
    by_contra hnot
    have hlt : p + 1 < N := Nat.lt_of_not_ge hnot
    have hpmem : p ∈ Finset.range N := by
      rw [Finset.mem_range]
      omega
    have hzleB : zseq p ≤ B := by
      dsimp [B]
      exact Finset.single_le_sum (fun i hi => Nat.zero_le (zseq i)) hpmem
    have hsqle : (zseq p)^2 ≤ B^2 := Nat.pow_le_pow_left hzleB 2
    exact (not_lt_of_ge (hnle.trans hsqle)) hBltn
  have htermle := hbound (p + 1) hpN
  have hzlelog : zseq p ≤ C * Nat.log 2 (p + 1) := by
    simpa [zseq] using htermle
  have hp1le : p + 1 ≤ n + 1 := by omega
  have hlogmono : Nat.log 2 (p + 1) ≤ Nat.log 2 (n + 1) :=
    Nat.log_mono_right hp1le
  have hzleCL : zseq p ≤ C * L := by
    calc
      zseq p ≤ C * Nat.log 2 (p + 1) := hzlelog
      _ ≤ C * Nat.log 2 (n + 1) := Nat.mul_le_mul_left C hlogmono
      _ ≤ C * L := Nat.mul_le_mul_left C hlogle
  have hsqle : (zseq p)^2 ≤ (C * L)^2 := Nat.pow_le_pow_left hzleCL 2
  exact (not_lt_of_ge (hnle.trans hsqle)) hCltn
