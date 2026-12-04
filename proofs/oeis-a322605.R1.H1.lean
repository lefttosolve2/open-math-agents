import OMAReductions.R_oeis_a322605_R1

namespace OMA.Proof_oeis_a322605_R1_H1

open OMA.S_oeis_a322605

private def memB (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (a == x) || memB a xs

private lemma memB_eq_true_iff (a : ℕ) (l : List ℕ) : memB a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons x xs ih =>
    simp [memB, ih]

private def repsB : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, p => (if decide (x ≤ p) && memB (p - x) xs then 1 else 0) + repsB xs p

private lemma reps_eq_repsB (l : List ℕ) (p : ℕ) (hpw : l.Pairwise (· > ·)) :
    reps l p = repsB l p := by
  induction l with
  | nil =>
    simp [reps, repsB]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hgt, hpw_xs⟩
    have hx_not_mem : x ∉ xs := fun hx => Nat.lt_irrefl x (hgt x hx)
    simp only [reps, repsB] at ih ⊢
    rw [← ih hpw_xs]
    set Sxs := (xs.toFinset ×ˢ xs.toFinset).filter fun q => q.1 < q.2 ∧ q.1 + q.2 = p
    set Sl := ((x :: xs).toFinset ×ˢ (x :: xs).toFinset).filter fun q => q.1 < q.2 ∧ q.1 + q.2 = p
    by_cases hcond : x ≤ p ∧ p - x ∈ xs
    · rcases hcond with ⟨hxp, hmem⟩
      have hcondB : (decide (x ≤ p) && memB (p - x) xs) = true := by
        simp [hxp, (memB_eq_true_iff (p - x) xs).mpr hmem]
      rw [if_pos hcondB]
      have hnot : (p - x, x) ∉ Sxs := by
        intro h
        simp only [Sxs, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at h
        exact hx_not_mem h.1.2
      have heq : Sl = insert (p - x, x) Sxs := by
        ext ⟨a, b⟩
        simp only [Sl, Sxs, Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
          List.mem_toFinset, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha | ha, hb | hb⟩, hab, hsum⟩
          · omega
          · exfalso
            have := hgt b hb
            omega
          · left
            omega
          · right
            exact ⟨⟨ha, hb⟩, hab, hsum⟩
        · rintro (⟨rfl, rfl⟩ | ⟨⟨ha, hb⟩, hab, hsum⟩)
          · refine ⟨⟨Or.inr hmem, Or.inl rfl⟩, hgt _ hmem, ?_⟩
            omega
          · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab, hsum⟩
      rw [heq, Finset.card_insert_of_notMem hnot]
      omega
    · have hcondB : (decide (x ≤ p) && memB (p - x) xs) = false := by
        cases h1 : decide (x ≤ p)
        · rfl
        · simp only [Bool.true_and]
          cases h2 : memB (p - x) xs
          · rfl
          · exfalso
            exact hcond ⟨of_decide_eq_true h1, (memB_eq_true_iff _ _).mp h2⟩
      rw [hcondB]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      congr 1
      ext ⟨a, b⟩
      simp only [Sl, Sxs, Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ⟨⟨ha | ha, hb | hb⟩, hab, hsum⟩
        · omega
        · exfalso
          have := hgt b hb
          omega
        · exfalso
          have hxp : x ≤ p := by omega
          have hax : a = p - x := by omega
          exact hcond ⟨hxp, hax ▸ ha⟩
        · exact ⟨⟨ha, hb⟩, hab, hsum⟩
      · rintro ⟨⟨ha, hb⟩, hab, hsum⟩
        exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab, hsum⟩

private def noRepBelow (l : List ℕ) (h : ℕ) : ℕ → Bool
  | 0 => true
  | p + 1 => (decide (p ≤ h) || (repsB l p != 1)) && noRepBelow l h p

private lemma noRepBelow_sound (l : List ℕ) (h c : ℕ) (hc : noRepBelow l h c = true) :
    ∀ p, h < p → p < c → repsB l p ≠ 1 := by
  induction c with
  | zero => intro p _ hp; omega
  | succ c ih =>
    simp only [noRepBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at hc
    intro p hhp hpc
    by_cases hpeq : p = c
    · subst hpeq
      rcases hc.1 with hle | hne
      · omega
      · exact hne
    · exact ih hc.2 p hhp (by omega)

private def isDec : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (b < a) && isDec (b :: t)

private lemma isDec_head_gt : ∀ (a : ℕ) (t : List ℕ), isDec (a :: t) = true → ∀ y ∈ t, y < a := by
  intro a t
  induction t generalizing a with
  | nil => intro _ y hy; cases hy
  | cons b t ih =>
    intro h y hy
    simp only [isDec, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hyt
    · exact h.1
    · exact lt_trans (ih b h.2 y hyt) h.1

private lemma isDec_sound (l : List ℕ) (h : isDec l = true) : l.Pairwise (· > ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons]
    refine ⟨isDec_head_gt a t h, ?_⟩
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [isDec, Bool.and_eq_true] at h
      exact ih h.2

private def checkNext (l : List ℕ) (c : ℕ) : Bool :=
  match l with
  | [] => false
  | h :: _ => isDec l && decide (h < c) && (repsB l c == 1) && noRepBelow l h c

private lemma next_eq_of_checkNext (l : List ℕ) (c : ℕ) (hchk : checkNext l c = true) :
    next l = c := by
  cases l with
  | nil => simp [checkNext] at hchk
  | cons h t =>
    simp only [checkNext, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hdec, hlt⟩, hrep⟩, hno⟩
    have hpw : (h :: t).Pairwise (· > ·) := isDec_sound (h :: t) hdec
    have hleast : IsLeast {p : ℕ | (h :: t).headD 0 < p ∧ reps (h :: t) p = 1} c := by
      refine ⟨⟨hlt, by rw [reps_eq_repsB _ _ hpw]; exact hrep⟩, ?_⟩
      intro p hp
      simp only [Set.mem_ofPred_eq, List.headD_cons] at hp
      by_contra hltp
      have hpc : p < c := by omega
      have hne := noRepBelow_sound (h :: t) h c hno p hp.1 hpc
      rw [reps_eq_repsB _ _ hpw] at hp
      exact hne hp.2
    exact hleast.csInf_eq

private lemma next_nonempty_of_inv (l : List ℕ) (a b : ℕ) (t : List ℕ)
    (hl : l = a :: b :: t) (hpw : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x) :
    {p : ℕ | l.headD 0 < p ∧ reps l p = 1}.Nonempty := by
  subst hl
  refine ⟨a + b, ?_, ?_⟩
  · simp only [List.headD_cons]
    have hb : 0 < b := hpos b (by simp)
    omega
  · rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hgt_a, hpw_bt⟩
    rw [List.pairwise_cons] at hpw_bt
    rcases hpw_bt with ⟨hgt_b, _⟩
    have hba : b < a := hgt_a b (by simp)
    unfold reps
    have hset : ((a :: b :: t).toFinset ×ˢ (a :: b :: t).toFinset).filter
        (fun q => q.1 < q.2 ∧ q.1 + q.2 = a + b) = {(b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
        have hya : y ≤ a := by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact le_of_lt (hgt_a y hy')
        have hxb : x ≤ b := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact le_rfl
            · exact le_of_lt (hgt_b x hx'')
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨by simp, by simp⟩, hba, by omega⟩
    rw [hset, Finset.card_singleton]

private lemma ulamL_inv : ∀ k : ℕ,
    (ulamL k).Pairwise (· > ·) ∧ (∃ a b t, ulamL k = a :: b :: t) ∧ ∀ x ∈ ulamL k, 0 < x := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [ulamL], ⟨2, 1, [], rfl⟩, ?_⟩
    intro x hx
    simp only [ulamL, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | succ k ih =>
    rcases ih with ⟨hpw, ⟨a, b, t, hl⟩, hpos⟩
    have hne := next_nonempty_of_inv (ulamL k) a b t hl hpw hpos
    have hmem := Nat.sInf_mem hne
    have hlt : (ulamL k).headD 0 < next (ulamL k) := hmem.1
    have hhead : (ulamL k).headD 0 = a := by rw [hl]; rfl
    rw [hhead] at hlt
    have hgt_all : ∀ x ∈ ulamL k, x < next (ulamL k) := by
      intro x hx
      rw [hl] at hx hpw
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact lt_trans (hpw.1 x hx') hlt
    have hnext_pos : 0 < next (ulamL k) := lt_trans (hpos a (by rw [hl]; simp)) hlt
    refine ⟨?_, ⟨next (ulamL k), a, b :: t, by simp [ulamL, hl]⟩, ?_⟩
    · simp only [ulamL]
      rw [List.pairwise_cons]
      exact ⟨hgt_all, hpw⟩
    · intro x hx
      simp only [ulamL, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hnext_pos
      · exact hpos x hx'

private lemma ulamL_head_lt (k : ℕ) : (ulamL k).headD 0 < (ulamL (k + 1)).headD 0 := by
  rcases ulamL_inv k with ⟨hpw, ⟨a, b, t, hl⟩, hpos⟩
  have hne := next_nonempty_of_inv (ulamL k) a b t hl hpw hpos
  have hmem := Nat.sInf_mem hne
  simpa [ulamL, next] using hmem.1

private lemma ulamL_mono {k1 k2 : ℕ} (hle : k1 ≤ k2) : ∀ x ∈ ulamL k1, x ∈ ulamL k2 := by
  induction hle with
  | refl => intro x hx; exact hx
  | step _ ih =>
    intro x hx
    simp only [ulamL, List.mem_cons]
    exact Or.inr (ih x hx)

private lemma ulamL_head_mono {k1 k2 : ℕ} (hle : k1 ≤ k2) :
    (ulamL k1).headD 0 ≤ (ulamL k2).headD 0 := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_of_lt (ulamL_head_lt _))

private def ulams13 : List ℕ := [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]

private def checkChain : List ℕ → Bool
  | [2, 1] => true
  | c :: rest => checkNext rest c && checkChain rest
  | _ => false

private lemma checkChain_ulams13 : checkChain ulams13 = true := by
  decide +kernel

private lemma ulamL_13 : ulamL 13 = ulams13 := by
  have h := checkChain_ulams13
  simp only [ulams13, checkChain, Bool.and_eq_true] at h
  rcases h with ⟨h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, _⟩
  have e0 : ulamL 0 = [2, 1] := rfl
  have e1 : ulamL 1 = [3, 2, 1] := by rw [ulamL, e0, next_eq_of_checkNext _ _ h1]
  have e2 : ulamL 2 = [4, 3, 2, 1] := by rw [ulamL, e1, next_eq_of_checkNext _ _ h2]
  have e3 : ulamL 3 = [6, 4, 3, 2, 1] := by rw [ulamL, e2, next_eq_of_checkNext _ _ h3]
  have e4 : ulamL 4 = [8, 6, 4, 3, 2, 1] := by rw [ulamL, e3, next_eq_of_checkNext _ _ h4]
  have e5 : ulamL 5 = [11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e4, next_eq_of_checkNext _ _ h5]
  have e6 : ulamL 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e5, next_eq_of_checkNext _ _ h6]
  have e7 : ulamL 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e6, next_eq_of_checkNext _ _ h7]
  have e8 : ulamL 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e7, next_eq_of_checkNext _ _ h8]
  have e9 : ulamL 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e8, next_eq_of_checkNext _ _ h9]
  have e10 : ulamL 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e9, next_eq_of_checkNext _ _ h10]
  have e11 : ulamL 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e10, next_eq_of_checkNext _ _ h11]
  have e12 : ulamL 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by rw [ulamL, e11, next_eq_of_checkNext _ _ h12]
  rw [ulamL, e12, next_eq_of_checkNext _ _ h13]
  rfl

private lemma ulamL_ge13_mem_le44 (m : ℕ) :
    ∀ x ∈ ulamL (13 + m), x ≤ 44 → x ∈ ulamL 13 := by
  induction m with
  | zero => intro x hx _; exact hx
  | succ m ih =>
    intro x hx hx44
    rw [show 13 + (m + 1) = (13 + m) + 1 by omega] at hx
    simp only [ulamL, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exfalso
      have h1 : 47 ≤ (ulamL (13 + m)).headD 0 := by
        have h13 : (ulamL 13).headD 0 = 47 := by rw [ulamL_13]; rfl
        rw [← h13]
        exact ulamL_head_mono (by omega)
      have h2 : (ulamL (13 + m)).headD 0 < next (ulamL (13 + m)) := by
        simpa [ulamL] using ulamL_head_lt (13 + m)
      omega
    · exact ih x hx' hx44

private lemma isUlam_iff_mem_ulams13 {x : ℕ} (hx : x ≤ 44) :
    IsUlam x ↔ memB x ulams13 = true := by
  rw [memB_eq_true_iff, ← ulamL_13]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hle : k ≤ 13
    · exact ulamL_mono hle x hk
    · have hkm : k = 13 + (k - 13) := by omega
      rw [hkm] at hk
      exact ulamL_ge13_mem_le44 (k - 13) x hk hx
  · intro hx13
    exact ⟨13, hx13⟩

private def checkP (k : ℕ) : Bool :=
  ulams13.any (fun u => decide (k ≤ 2 * u ∧ u < k)) &&
  ulams13.all (fun u => !(decide (k ≤ 2 * u ∧ u < k)) || memB (k - u) ulams13)

private lemma P_iff_checkP {k : ℕ} (hk : k ≤ 44) : P k ↔ checkP k = true := by
  simp only [P, checkP, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    refine ⟨⟨u, (memB_eq_true_iff u ulams13).mp ((isUlam_iff_mem_ulams13 (by omega)).mp hu), h1, h2⟩, ?_⟩
    intro u hu_mem
    by_cases hcond : k ≤ 2 * u ∧ u < k
    · right
      have hu_ulam : IsUlam u := (isUlam_iff_mem_ulams13 (by omega)).mpr ((memB_eq_true_iff _ _).mpr hu_mem)
      exact (isUlam_iff_mem_ulams13 (by omega)).mp (hall u hu_ulam hcond.1 hcond.2)
    · left
      exact hcond
  · rintro ⟨⟨u, hu_mem, h1, h2⟩, hall⟩
    refine ⟨⟨u, (isUlam_iff_mem_ulams13 (by omega)).mpr ((memB_eq_true_iff _ _).mpr hu_mem), h1, h2⟩, ?_⟩
    intro u hu h1 h2
    have hu_mem : u ∈ ulams13 := (memB_eq_true_iff _ _).mp ((isUlam_iff_mem_ulams13 (by omega)).mp hu)
    rcases hall u hu_mem with hnot | hsub
    · exact absurd ⟨h1, h2⟩ hnot
    · exact (isUlam_iff_mem_ulams13 (by omega)).mpr hsub

private def targetList : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44]

private def checkAll : ℕ → Bool
  | 0 => checkP 0 == memB 0 targetList
  | n + 1 => (checkP (n + 1) == memB (n + 1) targetList) && checkAll n

private lemma checkAll_44 : checkAll 44 = true := by
  decide +kernel

private lemma checkAll_sound (n : ℕ) (h : checkAll n = true) :
    ∀ k ≤ n, checkP k = memB k targetList := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simpa [checkAll] using h
  | succ n ih =>
    simp only [checkAll, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    by_cases heq : k = n + 1
    · subst heq
      exact h.1
    · exact ih h.2 k (by omega)

end OMA.Proof_oeis_a322605_R1_H1

theorem OMA.solution : OMA.R_oeis_a322605_R1.H1 := by
  intro k hk
  rw [OMA.Proof_oeis_a322605_R1_H1.P_iff_checkP hk]
  rw [OMA.Proof_oeis_a322605_R1_H1.checkAll_sound 44 OMA.Proof_oeis_a322605_R1_H1.checkAll_44 k hk]
  rw [OMA.Proof_oeis_a322605_R1_H1.memB_eq_true_iff]
  simp [OMA.Proof_oeis_a322605_R1_H1.targetList]
