import OMAStatements.S_mo_349248

private def notPowBin : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, m, S, lo, hi => hi < lo || (lo ^ m != S)
  | fuel + 1, m, S, lo, hi =>
    if hi < lo then true
    else
      let mid := (lo + hi) / 2
      let pm := mid ^ m
      if pm == S then false
      else if pm < S then notPowBin fuel m S (mid + 1) hi
      else notPowBin fuel m S lo (mid - 1)

private lemma notPowBin_sound (fuel m S lo hi : ℕ) (hfuel : hi - lo ≤ 2 ^ fuel - 1)
    (h : notPowBin fuel m S lo hi = true) :
    ∀ a, lo ≤ a → a ≤ hi → a ^ m ≠ S := by
  induction fuel generalizing lo hi with
  | zero =>
    intro a hlo hhi
    unfold notPowBin at h
    have hdiff : hi - lo ≤ 0 := by simpa using hfuel
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with hlt | hne
    · omega
    · have ha : a = lo := by omega
      subst ha; exact hne
  | succ fuel ih =>
    intro a hlo hhi
    unfold notPowBin at h
    have h2f : hi - lo ≤ 2 * 2 ^ fuel - 1 := by
      have hp : 1 ≤ 2 ^ fuel := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ'] at hfuel
      omega
    by_cases hlt : hi < lo
    · omega
    · rw [if_neg hlt] at h
      dsimp only at h
      let mid := (lo + hi) / 2
      let pm := mid ^ m
      by_cases heq : pm == S
      · rw [if_pos heq] at h; cases h
      · rw [if_neg heq] at h
        have hne : pm ≠ S := by simpa [beq_iff_eq] using heq
        have hmid_lo : lo + hi ≤ 2 * mid + 1 := by dsimp [mid]; omega
        have hmid_hi : 2 * mid ≤ lo + hi := by dsimp [mid]; omega
        by_cases hltS : pm < S
        · rw [if_pos hltS] at h
          have hf : hi - (mid + 1) ≤ 2 ^ fuel - 1 := by omega
          by_cases hlo' : mid + 1 ≤ a
          · exact ih (mid + 1) hi hf h a hlo' hhi
          · intro heqS
            have ham : a ≤ mid := by omega
            have hpow : a ^ m ≤ pm := Nat.pow_le_pow_left ham m
            omega
        · rw [if_neg hltS] at h
          have hgtS : S < pm := by omega
          have hf : (mid - 1) - lo ≤ 2 ^ fuel - 1 := by omega
          by_cases hhi' : a ≤ mid - 1
          · exact ih lo (mid - 1) hf h a hlo hhi'
          · intro heqS
            have ham : mid ≤ a := by omega
            have hpow : pm ≤ a ^ m := Nat.pow_le_pow_left ham m
            omega

private def goU (n d m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, u, prevSum =>
    let cur := prevSum + (n + u * d) ^ m
    if 100 ^ m < cur then true
    else notPowBin 7 m cur 1 100 && goU n d m rem (u + 1) cur

private lemma goU_sound (n d m rem u prevSum : ℕ)
    (h : goU n d m rem u prevSum = true) :
    ∀ u', u ≤ u' → u' < u + rem → ∀ a, 1 ≤ a → a ≤ 100 →
      prevSum + ∑ q ∈ Finset.Ico u (u' + 1), (n + q * d) ^ m ≠ a ^ m := by
  induction rem generalizing u prevSum with
  | zero => intro u' h1 h2; omega
  | succ rem ih =>
    intro u' hu1 hu2 a ha1 ha100
    unfold goU at h
    dsimp only at h
    set cur := prevSum + (n + u * d) ^ m
    have ha_le : a ^ m ≤ 100 ^ m := Nat.pow_le_pow_left ha100 m
    by_cases hbig : 100 ^ m < cur
    · have hsum_ge : cur ≤ prevSum + ∑ q ∈ Finset.Ico u (u' + 1), (n + q * d) ^ m := by
        have hmem : u ∈ Finset.Ico u (u' + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        have hterm : (n + u * d) ^ m ≤ ∑ q ∈ Finset.Ico u (u' + 1), (n + q * d) ^ m :=
          Finset.single_le_sum (f := fun q => (n + q * d) ^ m) (fun _ _ => Nat.zero_le _) hmem
        omega
      omega
    · rw [if_neg hbig] at h
      simp only [Bool.and_eq_true] at h
      by_cases hu_eq : u' = u
      · subst hu_eq
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
        exact (notPowBin_sound 7 m cur 1 100 (by decide) h.1 a ha1 ha100).symm
      · have hsplit : Finset.Ico u (u' + 1) = insert u (Finset.Ico (u + 1) (u' + 1)) := by
          ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ← add_assoc]
        exact ih (u + 1) cur h.2 u' (by omega) (by omega) a ha1 ha100

private def checkMBlock (m nLo nHi : ℕ) : Bool :=
  (List.range (nHi + 1 - nLo)).all fun i =>
    let n := nLo + i
    (List.range 20).all fun j =>
      let d := j + 1
      goU n d m 10 1 (n ^ m)

private lemma checkMBlock_sound {m nLo nHi : ℕ} (h : checkMBlock m nLo nHi = true) :
    ∀ n, nLo ≤ n → n ≤ nHi → ∀ u, 1 ≤ u → u ≤ 10 → ∀ d, 1 ≤ d → d ≤ 20 →
      ∀ a, 1 ≤ a → a ≤ 100 → ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m ≠ a ^ m := by
  intro n hn1 hn2 u hu1 hu10 d hd1 hd20 a ha1 ha100
  unfold checkMBlock at h
  rw [List.all_eq_true] at h
  have hn := h (n - nLo) (List.mem_range.mpr (by omega))
  dsimp only at hn
  rw [show nLo + (n - nLo) = n by omega, List.all_eq_true] at hn
  have hd := hn (d - 1) (List.mem_range.mpr (by omega))
  rw [show d - 1 + 1 = d by omega] at hd
  have hgo := goU_sound n d m 10 1 (n ^ m) hd u hu1 (by omega) a ha1 ha100
  have hsum : ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m =
      n ^ m + ∑ q ∈ Finset.Ico 1 (u + 1), (n + q * d) ^ m := by
    have hsplit : Finset.range (u + 1) = insert 0 (Finset.Ico 1 (u + 1)) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), zero_mul, add_zero]
  rw [hsum]
  exact hgo

private theorem c4_0 : checkMBlock 4 1 10 = true := by decide
private theorem c4_1 : checkMBlock 4 11 20 = true := by decide
private theorem c4_2 : checkMBlock 4 21 30 = true := by decide
private theorem c4_3 : checkMBlock 4 31 40 = true := by decide
private theorem c4_4 : checkMBlock 4 41 50 = true := by decide
private theorem c4_5 : checkMBlock 4 51 60 = true := by decide
private theorem c5_0 : checkMBlock 5 1 10 = true := by decide
private theorem c5_1 : checkMBlock 5 11 20 = true := by decide
private theorem c5_2 : checkMBlock 5 21 30 = true := by decide
private theorem c5_3 : checkMBlock 5 31 40 = true := by decide
private theorem c5_4 : checkMBlock 5 41 50 = true := by decide
private theorem c5_5 : checkMBlock 5 51 60 = true := by decide
private theorem c6_0 : checkMBlock 6 1 10 = true := by decide
private theorem c6_1 : checkMBlock 6 11 20 = true := by decide
private theorem c6_2 : checkMBlock 6 21 30 = true := by decide
private theorem c6_3 : checkMBlock 6 31 40 = true := by decide
private theorem c6_4 : checkMBlock 6 41 50 = true := by decide
private theorem c6_5 : checkMBlock 6 51 60 = true := by decide
private theorem c7_0 : checkMBlock 7 1 10 = true := by decide
private theorem c7_1 : checkMBlock 7 11 20 = true := by decide
private theorem c7_2 : checkMBlock 7 21 30 = true := by decide
private theorem c7_3 : checkMBlock 7 31 40 = true := by decide
private theorem c7_4 : checkMBlock 7 41 50 = true := by decide
private theorem c7_5 : checkMBlock 7 51 60 = true := by decide
private theorem c8_0 : checkMBlock 8 1 10 = true := by decide
private theorem c8_1 : checkMBlock 8 11 20 = true := by decide
private theorem c8_2 : checkMBlock 8 21 30 = true := by decide
private theorem c8_3 : checkMBlock 8 31 40 = true := by decide
private theorem c8_4 : checkMBlock 8 41 50 = true := by decide
private theorem c8_5 : checkMBlock 8 51 60 = true := by decide
private theorem c9_0 : checkMBlock 9 1 10 = true := by decide
private theorem c9_1 : checkMBlock 9 11 20 = true := by decide
private theorem c9_2 : checkMBlock 9 21 30 = true := by decide
private theorem c9_3 : checkMBlock 9 31 40 = true := by decide
private theorem c9_4 : checkMBlock 9 41 50 = true := by decide
private theorem c9_5 : checkMBlock 9 51 60 = true := by decide
private theorem c10_0 : checkMBlock 10 1 10 = true := by decide
private theorem c10_1 : checkMBlock 10 11 20 = true := by decide
private theorem c10_2 : checkMBlock 10 21 30 = true := by decide
private theorem c10_3 : checkMBlock 10 31 40 = true := by decide
private theorem c10_4 : checkMBlock 10 41 50 = true := by decide
private theorem c10_5 : checkMBlock 10 51 60 = true := by decide

private lemma checkM_all {m : ℕ} (h0 : checkMBlock m 1 10 = true)
    (h1 : checkMBlock m 11 20 = true) (h2 : checkMBlock m 21 30 = true)
    (h3 : checkMBlock m 31 40 = true) (h4 : checkMBlock m 41 50 = true)
    (h5 : checkMBlock m 51 60 = true) :
    ∀ n, 1 ≤ n → n ≤ 60 → ∀ u, 1 ≤ u → u ≤ 10 → ∀ d, 1 ≤ d → d ≤ 20 →
      ∀ a, 1 ≤ a → a ≤ 100 → ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m ≠ a ^ m := by
  intro n hn1 hn60
  by_cases c0 : n ≤ 10
  · exact checkMBlock_sound h0 n hn1 c0
  · by_cases c1 : n ≤ 20
    · exact checkMBlock_sound h1 n (by omega) c1
    · by_cases c2 : n ≤ 30
      · exact checkMBlock_sound h2 n (by omega) c2
      · by_cases c3 : n ≤ 40
        · exact checkMBlock_sound h3 n (by omega) c3
        · by_cases c4 : n ≤ 50
          · exact checkMBlock_sound h4 n (by omega) c4
          · exact checkMBlock_sound h5 n (by omega) hn60

theorem OMA.solution : type_of% @OMA.S_mo_349248.main := by
  intro n hn u hu d hd a ha m hm
  simp only [Finset.mem_Icc] at hn hu hd ha hm
  rcases hm with ⟨hm1, hm2⟩
  interval_cases m
  · exact checkM_all c4_0 c4_1 c4_2 c4_3 c4_4 c4_5 n hn.1 hn.2 u hu.1 hu.2 d hd.1 hd.2 a ha.1 ha.2
  · exact checkM_all c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 n hn.1 hn.2 u hu.1 hu.2 d hd.1 hd.2 a ha.1 ha.2
  · exact checkM_all c6_0 c6_1 c6_2 c6_3 c6_4 c6_5 n hn.1 hn.2 u hu.1 hu.2 d hd.1 hd.2 a ha.1 ha.2
  · exact checkM_all c7_0 c7_1 c7_2 c7_3 c7_4 c7_5 n hn.1 hn.2 u hu.1 hu.2 d hd.1 hd.2 a ha.1 ha.2
  · exact checkM_all c8_0 c8_1 c8_2 c8_3 c8_4 c8_5 n hn.1 hn.2 u hu.1 hu.2 d hd.1 hd.2 a ha.1 ha.2
  · exact checkM_all c9_0 c9_1 c9_2 c9_3 c9_4 c9_5 n hn.1 hn.2 u hu.1 hu.2 d hd.1 hd.2 a ha.1 ha.2
  · exact checkM_all c10_0 c10_1 c10_2 c10_3 c10_4 c10_5 n hn.1 hn.2 u hu.1 hu.2 d hd.1 hd.2 a ha.1 ha.2
