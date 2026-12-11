import OMAReductions.R_oeis_a069748_R1_H2_R1

namespace OeisA069748H2

private lemma digits_getD_eq (i : ℕ) :
    ∀ m : ℕ, (Nat.digits 10 m).getD i 0 = (m / 10 ^ i) % 10 := by
  induction i with
  | zero =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]
      simp
  | succ i ih =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]
      change (Nat.digits 10 (m / 10)).getD i 0 = _
      rw [ih (m / 10), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simp at hi; omega)

private lemma getD_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.length_cons] at hi ⊢
      change (t ++ l₂).getD i 0 = l₂.getD (i + 1 - (t.length + 1)) 0
      rw [show i + 1 - (t.length + 1) = i - t.length by omega]
      exact ih (by omega)

private lemma getD_reverse (l : List ℕ) :
    ∀ j, j < l.length → l.reverse.getD j 0 = l.getD (l.length - 1 - j) 0 := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a t ih =>
    intro j hj
    simp only [List.reverse_cons, List.length_cons] at hj ⊢
    by_cases hjt : j < t.length
    · rw [getD_append_left (by simp; omega), ih j hjt]
      have hsub : t.length + 1 - 1 - j = (t.length - 1 - j) + 1 := by omega
      rw [hsub]; rfl
    · have hjeq : j = t.length := by omega
      subst hjeq
      rw [getD_append_right (by simp)]
      simp

private lemma digits_length_eq :
    ∀ L m : ℕ, 1 ≤ L → 10 ^ (L - 1) ≤ m → m < 10 ^ L → (Nat.digits 10 m).length = L := by
  intro L
  induction L with
  | zero => intro _ h1; omega
  | succ L ih =>
    intro m _ hlo hhi
    simp only [Nat.add_sub_cancel] at hlo
    have hm0 : 0 < m := by
      have : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
      omega
    rw [Nat.digits_def' (by decide) hm0, List.length_cons]
    cases L with
    | zero =>
      have hdiv0 : m / 10 = 0 := Nat.div_eq_of_lt (by simpa using hhi)
      rw [hdiv0]; simp
    | succ L' =>
      have hlo' : 10 ^ L' ≤ m / 10 := by rw [pow_succ] at hlo; omega
      have hhi' : m / 10 < 10 ^ (L' + 1) := by rw [pow_succ] at hhi; omega
      rw [ih (m / 10) (by omega) (by simpa using hlo') hhi']

private lemma not_pal_of_digit_ne {m L j : ℕ} (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ m) (hhi : m < 10 ^ L) (hj : j < L)
    (hne : (m / 10 ^ j) % 10 ≠ (m / 10 ^ (L - 1 - j)) % 10) :
    ¬ OMA.S_oeis_a069748.IsPalindrome10 m := by
  intro hpal
  have hlen : (Nat.digits 10 m).length = L := digits_length_eq L m hL hlo hhi
  have hget := congrArg (fun l : List ℕ => l.getD j 0) hpal
  rw [getD_reverse (Nat.digits 10 m) j (by omega), hlen, digits_getD_eq, digits_getD_eq] at hget
  exact hne hget.symm

private lemma pal_digit_eq {k L j : ℕ} (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ k) (hhi : k < 10 ^ L) (hj : j < L)
    (hpal : OMA.S_oeis_a069748.IsPalindrome10 k) :
    (k / 10 ^ (L - 1 - j)) % 10 = (k / 10 ^ j) % 10 := by
  have hlen : (Nat.digits 10 k).length = L := digits_length_eq L k hL hlo hhi
  have hget := congrArg (fun l : List ℕ => l.getD j 0) hpal
  rw [getD_reverse (Nat.digits 10 k) j (by omega), hlen, digits_getD_eq, digits_getD_eq] at hget
  exact hget

private def checkOneCube (k L j : ℕ) : Bool :=
  let m := k ^ 3
  decide (1 ≤ L) && decide (10 ^ (L - 1) ≤ m) && decide (m < 10 ^ L) &&
  decide (j < L) && ((m / 10 ^ j) % 10 != (m / 10 ^ (L - 1 - j)) % 10)

private lemma checkOneCube_sound {k L j : ℕ} (h : checkOneCube k L j = true) :
    ¬ OMA.S_oeis_a069748.IsPalindrome10 (k ^ 3) := by
  unfold checkOneCube at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact not_pal_of_digit_ne h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

private def checkCubeList : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, L, j) :: rest => checkOneCube k L j && checkCubeList rest

private def memNat (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: rest => (a == b) || memNat a rest

private lemma checkCubeList_sound :
    ∀ (ws : List (ℕ × ℕ × ℕ)), checkCubeList ws = true →
      ∀ k, memNat k (ws.map Prod.fst) = true → ¬ OMA.S_oeis_a069748.IsPalindrome10 (k ^ 3)
  | [], _, _, h => by simp [memNat] at h
  | (k0, L0, j0) :: rest, hchk, k, hmem => by
    simp only [checkCubeList, Bool.and_eq_true] at hchk
    simp only [List.map_cons, memNat, Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with rfl | htail
    · exact checkOneCube_sound hchk.1
    · exact checkCubeList_sound rest hchk.2 k htail

private def w4 : List (ℕ × ℕ × ℕ) := [(9009, 12, 0), (9119, 12, 0), (9229, 12, 0), (9339, 12, 0), (9449, 12, 0), (9559, 12, 0), (9669, 12, 3), (9779, 12, 2), (9889, 12, 2), (9999, 12, 3)]
private lemma chk4 : checkCubeList w4 = true := by decide +kernel

private def w5 : List (ℕ × ℕ × ℕ) := [(90009, 15, 0), (90109, 15, 0), (90209, 15, 0), (90309, 15, 0), (90409, 15, 0), (90509, 15, 0), (90609, 15, 0), (90709, 15, 0), (90809, 15, 0), (90909, 15, 0), (91019, 15, 0), (91119, 15, 0), (91219, 15, 0), (91319, 15, 0), (91419, 15, 0), (91519, 15, 0), (91619, 15, 0), (91719, 15, 0), (91819, 15, 0), (91919, 15, 0), (92029, 15, 0), (92129, 15, 0), (92229, 15, 0), (92329, 15, 0), (92429, 15, 0), (92529, 15, 0), (92629, 15, 0), (92729, 15, 0), (92829, 15, 0), (92929, 15, 0), (93039, 15, 0), (93139, 15, 0), (93239, 15, 0), (93339, 15, 0), (93439, 15, 0), (93539, 15, 0), (93639, 15, 0), (93739, 15, 0), (93839, 15, 0), (93939, 15, 0), (94049, 15, 0), (94149, 15, 0), (94249, 15, 0), (94349, 15, 0), (94449, 15, 0), (94549, 15, 0), (94649, 15, 0), (94749, 15, 0), (94849, 15, 0), (94949, 15, 0), (95059, 15, 0), (95159, 15, 0), (95259, 15, 0), (95359, 15, 0), (95459, 15, 0), (95559, 15, 0), (95659, 15, 0), (95759, 15, 0), (95859, 15, 0), (95959, 15, 0), (96069, 15, 0), (96169, 15, 0), (96269, 15, 0), (96369, 15, 0), (96469, 15, 0), (96569, 15, 3), (96669, 15, 3), (96769, 15, 3), (96869, 15, 2), (96969, 15, 1), (97079, 15, 1), (97179, 15, 1), (97279, 15, 1), (97379, 15, 1), (97479, 15, 1), (97579, 15, 1), (97679, 15, 2), (97779, 15, 2), (97879, 15, 2), (97979, 15, 1), (98089, 15, 1), (98189, 15, 1), (98289, 15, 1), (98389, 15, 1), (98489, 15, 1), (98589, 15, 1), (98689, 15, 2), (98789, 15, 2), (98889, 15, 2), (98989, 15, 2), (99099, 15, 1), (99199, 15, 1), (99299, 15, 1), (99399, 15, 1), (99499, 15, 1), (99599, 15, 1), (99699, 15, 4), (99799, 15, 4), (99899, 15, 4), (99999, 15, 4)]
private lemma chk5 : checkCubeList w5 = true := by decide +kernel

private def w6 : List (ℕ × ℕ × ℕ) := [(900009, 18, 0), (901109, 18, 0), (902209, 18, 0), (903309, 18, 0), (904409, 18, 0), (905509, 18, 0), (906609, 18, 0), (907709, 18, 0), (908809, 18, 0), (909909, 18, 0), (910019, 18, 0), (911119, 18, 0), (912219, 18, 0), (913319, 18, 0), (914419, 18, 0), (915519, 18, 0), (916619, 18, 0), (917719, 18, 0), (918819, 18, 0), (919919, 18, 0), (920029, 18, 0), (921129, 18, 0), (922229, 18, 0), (923329, 18, 0), (924429, 18, 0), (925529, 18, 0), (926629, 18, 0), (927729, 18, 0), (928829, 18, 0), (929929, 18, 0), (930039, 18, 0), (931139, 18, 0), (932239, 18, 0), (933339, 18, 0), (934439, 18, 0), (935539, 18, 0), (936639, 18, 0), (937739, 18, 0), (938839, 18, 0), (939939, 18, 0), (940049, 18, 0), (941149, 18, 0), (942249, 18, 0), (943349, 18, 0), (944449, 18, 0), (945549, 18, 0), (946649, 18, 0), (947749, 18, 0), (948849, 18, 0), (949949, 18, 0), (950059, 18, 0), (951159, 18, 0), (952259, 18, 0), (953359, 18, 0), (954459, 18, 0), (955559, 18, 0), (956659, 18, 0), (957759, 18, 0), (958859, 18, 0), (959959, 18, 0), (960069, 18, 0), (961169, 18, 0), (962269, 18, 0), (963369, 18, 0), (964469, 18, 0), (965569, 18, 3), (966669, 18, 3), (967769, 18, 3), (968869, 18, 3), (969969, 18, 1), (970079, 18, 1), (971179, 18, 1), (972279, 18, 1), (973379, 18, 1), (974479, 18, 1), (975579, 18, 1), (976679, 18, 2), (977779, 18, 2), (978879, 18, 2), (979979, 18, 1), (980089, 18, 1), (981189, 18, 1), (982289, 18, 1), (983389, 18, 1), (984489, 18, 1), (985589, 18, 1), (986689, 18, 2), (987789, 18, 2), (988889, 18, 2), (989989, 18, 1), (990099, 18, 1), (991199, 18, 1), (992299, 18, 1), (993399, 18, 1), (994499, 18, 1), (995599, 18, 1), (996699, 18, 3), (997799, 18, 3), (998899, 18, 3), (999999, 18, 5)]
private lemma chk6 : checkCubeList w6 = true := by decide +kernel

private lemma mem_w4 : ∀ b < 10, memNat (9009 + 110 * b) (w4.map Prod.fst) = true := by
  have h : (List.range 10).all (fun b => memNat (9009 + 110 * b) (w4.map Prod.fst)) = true := by
    decide +kernel
  intro b hb
  exact List.all_eq_true.mp h b (List.mem_range.mpr hb)

private lemma mem_w5 : ∀ b < 10, ∀ c < 10,
    memNat (90009 + 1010 * b + 100 * c) (w5.map Prod.fst) = true := by
  have h : (List.range 10).all (fun b =>
      (List.range 10).all (fun c => memNat (90009 + 1010 * b + 100 * c) (w5.map Prod.fst))) = true := by
    decide +kernel
  intro b hb c hc
  exact List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc)

private lemma mem_w6 : ∀ b < 10, ∀ c < 10,
    memNat (900009 + 10010 * b + 1100 * c) (w6.map Prod.fst) = true := by
  have h : (List.range 10).all (fun b =>
      (List.range 10).all (fun c => memNat (900009 + 10010 * b + 1100 * c) (w6.map Prod.fst))) = true := by
    decide +kernel
  intro b hb c hc
  exact List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc)

private theorem main_H2 : OMA.R_oeis_a069748_R1_H2_R1.H2 := by
  intro k d hk1000 hk106 hend _ _ hpal
  by_cases h4 : k < 10000
  · have h0 := pal_digit_eq (k := k) (L := 4) (j := 0) (by decide) (by omega) h4 (by decide) hpal
    have h1 := pal_digit_eq (k := k) (L := 4) (j := 1) (by decide) (by omega) h4 (by decide) hpal
    norm_num at h0 h1
    have hd1 : k / 100 = (k / 10) / 10 := by rw [Nat.div_div_eq_div_mul]
    have hd2 : k / 1000 = (k / 100) / 10 := by rw [Nat.div_div_eq_div_mul]
    set b := (k / 10) % 10
    have hb : b < 10 := Nat.mod_lt _ (by decide)
    have hkeq : k = 9009 + 110 * b := by omega
    rw [hkeq]
    exact checkCubeList_sound w4 chk4 _ (mem_w4 b hb)
  · by_cases h5 : k < 100000
    · have h0 := pal_digit_eq (k := k) (L := 5) (j := 0) (by decide) (by omega) h5 (by decide) hpal
      have h1 := pal_digit_eq (k := k) (L := 5) (j := 1) (by decide) (by omega) h5 (by decide) hpal
      norm_num at h0 h1
      have hd1 : k / 100 = (k / 10) / 10 := by rw [Nat.div_div_eq_div_mul]
      have hd2 : k / 1000 = (k / 100) / 10 := by rw [Nat.div_div_eq_div_mul]
      have hd3 : k / 10000 = (k / 1000) / 10 := by rw [Nat.div_div_eq_div_mul]
      set b := (k / 10) % 10
      set c := (k / 100) % 10
      have hb : b < 10 := Nat.mod_lt _ (by decide)
      have hc : c < 10 := Nat.mod_lt _ (by decide)
      have hkeq : k = 90009 + 1010 * b + 100 * c := by omega
      rw [hkeq]
      exact checkCubeList_sound w5 chk5 _ (mem_w5 b hb c hc)
    · have h0 := pal_digit_eq (k := k) (L := 6) (j := 0) (by decide) (by omega) hk106 (by decide) hpal
      have h1 := pal_digit_eq (k := k) (L := 6) (j := 1) (by decide) (by omega) hk106 (by decide) hpal
      have h2 := pal_digit_eq (k := k) (L := 6) (j := 2) (by decide) (by omega) hk106 (by decide) hpal
      norm_num at h0 h1 h2
      have hd1 : k / 100 = (k / 10) / 10 := by rw [Nat.div_div_eq_div_mul]
      have hd2 : k / 1000 = (k / 100) / 10 := by rw [Nat.div_div_eq_div_mul]
      have hd3 : k / 10000 = (k / 1000) / 10 := by rw [Nat.div_div_eq_div_mul]
      have hd4 : k / 100000 = (k / 10000) / 10 := by rw [Nat.div_div_eq_div_mul]
      set b := (k / 10) % 10
      set c := (k / 100) % 10
      have hb : b < 10 := Nat.mod_lt _ (by decide)
      have hc : c < 10 := Nat.mod_lt _ (by decide)
      have hkeq : k = 900009 + 10010 * b + 1100 * c := by omega
      rw [hkeq]
      exact checkCubeList_sound w6 chk6 _ (mem_w6 b hb c hc)

end OeisA069748H2

theorem OMA.solution : OMA.R_oeis_a069748_R1_H2_R1.H2 := OeisA069748H2.main_H2
