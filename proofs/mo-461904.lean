import OMAStatements.S_mo_461904

open Set

noncomputable section

private def stretch (x : ℚ) : ℚ :=
  if x ≤ 5/4 then x else if x ≤ 3/2 then 5/4 + (x - 5/4) / 2
    else 11/8 + (x - 3/2) * (5/4)

private def unstretch (x : ℚ) : ℚ :=
  if x ≤ 5/4 then x else if x ≤ 11/8 then 5/4 + (x - 5/4) * 2
    else 3/2 + (x - 11/8) * (4/5)

private lemma stretch_strict : StrictMono stretch := by
  intro x y h
  unfold stretch
  split_ifs <;> linarith

private lemma unstretch_strict : StrictMono unstretch := by
  intro x y h
  unfold unstretch
  split_ifs <;> linarith

private lemma stretch_inverse (x : ℚ) : unstretch (stretch x) = x := by
  unfold stretch unstretch
  split_ifs <;> linarith

private lemma stretch_surj_inverse (x : ℚ) : stretch (unstretch x) = x := by
  unfold stretch unstretch
  split_ifs <;> linarith

private lemma stretch_one : stretch 1 = 1 := by norm_num [stretch]
private lemma stretch_two : stretch 2 = 2 := by norm_num [stretch]
private lemma unstretch_one : unstretch 1 = 1 := by norm_num [unstretch]
private lemma unstretch_two : unstretch 2 = 2 := by norm_num [unstretch]

private lemma scale_unique {x : ℚ} {k l : ℤ}
    (hk : x ∈ Ico ((2 : ℚ) ^ k) ((2 : ℚ) ^ (k + 1)))
    (hl : x ∈ Ico ((2 : ℚ) ^ l) ((2 : ℚ) ^ (l + 1))) : k = l := by
  have hmono : StrictMono (fun e : ℤ => (2 : ℚ) ^ e) :=
    zpow_right_strictMono₀ (by norm_num)
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim ((hk.2.trans_le (hmono.monotone (by omega : k + 1 ≤ l))).not_ge hl.1)
  · exact h
  · exact False.elim ((hl.2.trans_le (hmono.monotone (by omega : l + 1 ≤ k))).not_ge hk.1)

private def exponent (x : ℚ) (hx : 0 < x) : ℤ :=
  (exists_mem_Ico_zpow hx (show (1 : ℚ) < 2 by norm_num)).choose

private lemma exponent_spec (x : ℚ) (hx : 0 < x) :
    x ∈ Ico ((2 : ℚ) ^ exponent x hx) ((2 : ℚ) ^ (exponent x hx + 1)) :=
  (exists_mem_Ico_zpow hx (show (1 : ℚ) < 2 by norm_num)).choose_spec

private def deform (s : ℚ → ℚ) (x : ℚ) : ℚ :=
  if hx : 0 < x then
    let d := (2 : ℚ) ^ exponent x hx
    d * s (x / d)
  else x

private lemma deform_formula {s : ℚ → ℚ} {x : ℚ} {k : ℤ}
    (hk : x ∈ Ico ((2 : ℚ) ^ k) ((2 : ℚ) ^ (k + 1))) :
    deform s x = (2 : ℚ) ^ k * s (x / (2 : ℚ) ^ k) := by
  have hx : 0 < x := (zpow_pos (by norm_num) k).trans_le hk.1
  rw [deform, dif_pos hx, scale_unique (exponent_spec _ _) hk]

private lemma deform_mem {s : ℚ → ℚ} (hs : StrictMono s) (h1 : s 1 = 1) (h2 : s 2 = 2)
    {x : ℚ} {k : ℤ} (h : x ∈ Ico ((2 : ℚ) ^ k) ((2 : ℚ) ^ (k + 1))) :
    deform s x ∈ Ico ((2 : ℚ) ^ k) ((2 : ℚ) ^ (k + 1)) := by
  have hd : 0 < (2 : ℚ) ^ k := zpow_pos (by norm_num) _
  have hn : (2 : ℚ) ^ (k + 1) = (2 : ℚ) ^ k * 2 := zpow_add_one₀ (by norm_num) _
  have hl : 1 ≤ x / (2 : ℚ) ^ k := (le_div_iff₀ hd).mpr (by simpa using h.1)
  have hu : x / (2 : ℚ) ^ k < 2 := (div_lt_iff₀ hd).mpr (by simpa [hn, mul_comm] using h.2)
  rw [deform_formula h, mem_Ico, hn]
  exact ⟨by have := mul_le_mul_of_nonneg_left (hs.monotone hl) hd.le; simpa [h1] using this,
    by simpa [h2] using mul_lt_mul_of_pos_left (hs hu) hd⟩

private lemma deform_strict {s : ℚ → ℚ} (hs : StrictMono s) (h1 : s 1 = 1) (h2 : s 2 = 2) :
    StrictMono (deform s) := by
  intro x y hxy
  by_cases hy : 0 < y
  · let l := exponent y hy
    have hl := exponent_spec y hy
    have hul := deform_mem hs h1 h2 hl
    by_cases hx : 0 < x
    · let k := exponent x hx
      have hk := exponent_spec x hx
      have huk := deform_mem hs h1 h2 hk
      have hmono : StrictMono (fun e : ℤ => (2 : ℚ) ^ e) :=
        zpow_right_strictMono₀ (by norm_num)
      rcases lt_trichotomy k l with h | h | h
      · exact huk.2.trans_le ((hmono.monotone (by omega : k + 1 ≤ l)).trans hul.1)
      · have hl' : y ∈ Ico ((2 : ℚ) ^ k) ((2 : ℚ) ^ (k + 1)) := h.symm ▸ hl
        rw [deform_formula hk, deform_formula hl']
        exact mul_lt_mul_of_pos_left (hs ((div_lt_div_iff_of_pos_right
          (zpow_pos (by norm_num) k)).mpr hxy)) (zpow_pos (by norm_num) _)
      · exact False.elim ((hl.2.trans_le ((hmono.monotone (by omega : l + 1 ≤ k)).trans hk.1)).not_ge hxy.le)
    · rw [deform, dif_neg hx]
      exact (le_of_not_gt hx).trans_lt ((zpow_pos (by norm_num) l).trans_le hul.1)
  · rw [deform, dif_neg (not_lt_of_ge (hxy.le.trans (le_of_not_gt hy))),
      deform, dif_neg hy]
    exact hxy

private lemma deform_comp {s t : ℚ → ℚ} (hs : StrictMono s) (h1 : s 1 = 1) (h2 : s 2 = 2)
    (hst : Function.LeftInverse t s) (x : ℚ) : deform t (deform s x) = x := by
  by_cases hx : 0 < x
  · have hk := exponent_spec x hx
    have hu := deform_mem hs h1 h2 hk
    have hd : (2 : ℚ) ^ exponent x hx ≠ 0 := zpow_ne_zero _ (by norm_num)
    rw [deform_formula hu, deform_formula hk]
    have hm (u : ℚ) : (2 : ℚ) ^ exponent x hx * u / (2 : ℚ) ^ exponent x hx = u := by
      field_simp
    rw [hm, hst, mul_div_cancel₀ _ hd]
  · simp [deform, hx]

private lemma deform_double {s : ℚ → ℚ} (x : ℚ) :
    deform s (2 * x) = 2 * deform s x := by
  by_cases hx : 0 < x
  · let k := exponent x hx
    have hk := exponent_spec x hx
    have h₁ : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ (by norm_num)]; ring
    have h₂ : (2 : ℚ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    have hk' : 2 * x ∈ Ico ((2 : ℚ) ^ (k + 1)) ((2 : ℚ) ^ (k + 1 + 1)) := by
      rw [mem_Ico, h₁, h₂, ← h₁]
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    rw [deform_formula hk, deform_formula hk', h₁, mul_div_mul_left _ _ (by norm_num), mul_assoc]
  · have hx' : ¬ 0 < (2 : ℚ) * x := by linarith [le_of_not_gt hx]
    simp [deform, hx, hx']

private def encode (x : ℚ) : ℚ := if x < 0 then -deform stretch (-x) else x
private def decode (x : ℚ) : ℚ := if x < 0 then -deform unstretch (-x) else x

private lemma encode_pos_branch {x : ℚ} (hx : 0 ≤ x) : encode x = x := if_neg (not_lt.mpr hx)

private lemma encode_neg {x : ℚ} (hx : x < 0) : encode x < 0 := by
  have hm := deform_strict stretch_strict stretch_one stretch_two (show 0 < -x by linarith)
  have hzero : deform stretch 0 = 0 := by simp [deform]
  rw [hzero] at hm
  unfold encode
  rw [if_pos hx]
  linarith

private lemma decode_encode (x : ℚ) : decode (encode x) = x := by
  by_cases h : x < 0
  · unfold decode
    rw [if_pos (encode_neg h)]
    unfold encode
    rw [if_pos h, neg_neg, deform_comp stretch_strict stretch_one stretch_two stretch_inverse, neg_neg]
  · simp [encode, decode, h]

private lemma encode_decode (x : ℚ) : encode (decode x) = x := by
  by_cases h : x < 0
  · have hm := deform_strict unstretch_strict unstretch_one unstretch_two (show 0 < -x by linarith)
    have hz : deform unstretch 0 = 0 := by simp [deform]
    rw [hz] at hm
    have hd : decode x < 0 := by simp only [decode, if_pos h]; linarith
    unfold encode
    rw [if_pos hd]
    unfold decode
    rw [if_pos h, neg_neg, deform_comp unstretch_strict unstretch_one unstretch_two stretch_surj_inverse,
      neg_neg]
  · simp [encode, decode, h]

private lemma encode_strict : StrictMono encode := by
  intro x y h
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · simp only [encode, if_pos hx, if_pos hy, neg_lt_neg_iff]
      exact deform_strict stretch_strict stretch_one stretch_two (by linarith)
    · rw [encode_pos_branch (le_of_not_gt hy)]
      exact (encode_neg hx).trans_le (le_of_not_gt hy)
  · rw [encode_pos_branch (le_of_not_gt hx), encode_pos_branch ((le_of_not_gt hx).trans h.le)]
    exact h

private lemma encode_double (x : ℚ) : encode (x + x) = encode x * encode 2 := by
  rw [encode_pos_branch (by norm_num : (0 : ℚ) ≤ 2)]
  by_cases hx : x < 0
  · have hh : x + x < 0 := add_neg hx hx
    simp only [encode, if_pos hh, if_pos hx]
    rw [show -(x + x) = 2 * -x by ring, deform_double]
    ring
  · rw [encode_pos_branch (le_of_not_gt hx), encode_pos_branch (add_nonneg (le_of_not_gt hx) (le_of_not_gt hx))]
    ring

private lemma fixed_multiple (a : ℕ) (ha : 0 < a) :
    ∃ j : ℕ, 0 < j ∧ encode (-(↑(a * j) : ℚ)) = -(↑(a * j) : ℚ) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * a) (show 1 < (2 : ℕ) by decide)
  let j := 2 ^ n / a + 1
  let m := a * j
  have hj : 0 < j := Nat.succ_pos _
  have hm₁ : 2 ^ n ≤ m := by
    have hn' := Nat.div_add_mod (2 ^ n) a
    have hf := Nat.mod_lt (2 ^ n) ha
    dsimp [m, j]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hm₂ : m ≤ 2 ^ n + a := by
    dsimp [m, j]
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hnQ : (4 : ℚ) * a < (2 : ℚ) ^ n := by exact_mod_cast hn
  have hmq₁ : (2 : ℚ) ^ n ≤ (m : ℚ) := by exact_mod_cast hm₁
  have hmq₂ : (m : ℚ) ≤ (2 : ℚ) ^ n + a := by exact_mod_cast hm₂
  have hd : 0 < (2 : ℚ) ^ n := by positivity
  have hmpos : 0 < (m : ℚ) := hd.trans_le hmq₁
  have hratio : (m : ℚ) / (2 : ℚ) ^ n ≤ 5/4 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have hmem : (m : ℚ) ∈ Ico ((2 : ℚ) ^ (n : ℤ)) ((2 : ℚ) ^ ((n : ℤ) + 1)) := by
    rw [zpow_add_one₀ (by norm_num), zpow_natCast]
    exact ⟨hmq₁, by linarith⟩
  refine ⟨j, hj, ?_⟩
  change encode (-(m : ℚ)) = -(m : ℚ)
  rw [encode, if_pos (neg_neg_of_pos hmpos), neg_neg, deform_formula hmem, zpow_natCast,
    stretch, if_pos hratio, mul_div_cancel₀ _ hd.ne']

theorem OMA.solution : type_of% @OMA.S_mo_461904.main := by
  let m (x y : ℚ) := decode (encode x * encode y)
  have he (x y : ℚ) : encode (m x y) = encode x * encode y := encode_decode _
  have hinj := encode_strict.injective
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply hinj
    rw [he, encode_pos_branch (by norm_num : (0 : ℚ) ≤ 1), mul_one]
  · intro x y
    apply hinj
    simp only [he, mul_comm]
  · intro x y z
    apply hinj
    simp only [he, mul_assoc]
  · intro a b
    refine ⟨a * b, hinj ?_⟩
    rw [he, encode_pos_branch (by positivity : 0 ≤ (a : ℚ)),
      encode_pos_branch (by positivity : 0 ≤ (b : ℚ)), encode_pos_branch (by positivity)]
    norm_cast
  · intro x
    exact hinj ((he x 2).trans (encode_double x).symm)
  · intro x
    exact ⟨x / 2, by ring⟩
  · intro x y z hxy hz
    apply encode_strict.lt_iff_lt.mp
    simpa only [he, encode_pos_branch hz.le] using mul_lt_mul_of_pos_right (encode_strict hxy) hz
  · intro x
    by_cases hx : 0 ≤ x
    · have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
      refine ⟨x.den, x.num.toNat, x.den_pos, Or.inl (hinj ?_)⟩
      rw [he, encode_pos_branch hx, encode_pos_branch (by positivity : 0 ≤ (x.den : ℚ)),
        encode_pos_branch (by positivity)]
      have hcast : (x.num.toNat : ℚ) = (x.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum
      rw [hcast]
      exact Rat.mul_den_eq_num x
    · let y := -encode x
      have hy : 0 < y := neg_pos.mpr (encode_neg (lt_of_not_ge hx))
      let a := y.num.toNat
      have hyNum : 0 < y.num := Rat.num_pos.mpr hy
      have ha : 0 < a := by dsimp [a]; omega
      obtain ⟨j, hj, hf⟩ := fixed_multiple a ha
      refine ⟨y.den * j, a * j, Nat.mul_pos y.den_pos hj, Or.inr ?_⟩
      apply (eq_neg_iff_add_eq_zero).mp
      apply hinj
      rw [he, hf, encode_pos_branch (x := ((y.den * j : ℕ) : ℚ)) (by positivity)]
      push_cast
      have hya : y * y.den = (a : ℚ) := by
        rw [show (a : ℚ) = (y.num : ℚ) by
          exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hy.le)]
        exact Rat.mul_den_eq_num y
      change -encode x * (y.den : ℚ) = (a : ℚ) at hya
      linear_combination - (j : ℚ) * hya
  · refine ⟨-1, ?_⟩
    intro h
    have hcalc : encode (-3 : ℚ) = -(11/4) := by
      have hm : (3 : ℚ) ∈ Ico ((2 : ℚ) ^ (1 : ℤ)) ((2 : ℚ) ^ (1 + 1 : ℤ)) := by norm_num
      norm_num [encode, deform_formula (s := stretch) hm, stretch]
    have h₁ : encode (-1 : ℚ) = -1 := by
      have hm : (1 : ℚ) ∈ Ico ((2 : ℚ) ^ (0 : ℤ)) ((2 : ℚ) ^ (0 + 1 : ℤ)) := by norm_num
      norm_num [encode, deform_formula (s := stretch) hm, stretch]
    have h' := congrArg encode h
    change encode (m (-1) 3) = encode ((-1 : ℚ) + -1 + -1) at h'
    rw [he, h₁, encode_pos_branch (by norm_num : (0 : ℚ) ≤ 3),
      show (-1 : ℚ) + -1 + -1 = -3 by norm_num, hcalc] at h'
    norm_num at h'
