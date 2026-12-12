import OMAStatements.S_mo_488075

namespace OMA.P_mo_488075

open OMA.S_mo_488075

/-! ### Section 1: Basic Sum & Arithmetic Helpers (Purely Constructive) -/

private theorem sumNat_congr (n : Nat) {f g : Nat → Nat} (h : ∀ k, k ≤ n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
      simp only [sumNat]
      rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private theorem sumNat_zero (n : Nat) {f : Nat → Nat} (h : ∀ k, k ≤ n → f k = 0) :
    sumNat n f = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
      simp only [sumNat, ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumNat, ih]
      omega

private theorem sumNat_succ_split (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = f 0 + sumNat n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumNat] at ih ⊢
      rw [ih]
      omega

private theorem sumNat_shift_zero (a M : Nat) (h : a ≤ M) (f : Nat → Nat) :
    sumNat M (fun q => if a ≤ q then f (q - a) else 0) = sumNat (M - a) f := by
  induction M with
  | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero h
      subst ha
      simp [sumNat]
  | succ m ih =>
      if hlt : a ≤ m then
        have hsub : m + 1 - a = (m - a) + 1 := by omega
        have hle : a ≤ m + 1 := Nat.le_succ_of_le hlt
        simp only [sumNat, hle, ↓reduceIte, hsub]
        rw [ih hlt]
      else
        have heq : a = m + 1 := Nat.le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_le hlt))
        subst heq
        simp only [sumNat, Nat.le_refl, ↓reduceIte, Nat.sub_self]
        have hz : sumNat m (fun q => if m + 1 ≤ q then f (q - (m + 1)) else 0) = 0 := by
          refine sumNat_zero m ?_
          intro k hk
          have hnot : ¬ (m + 1 ≤ k) := Nat.not_le_of_lt (Nat.lt_succ_of_le hk)
          simp [hnot]
        rw [hz, Nat.zero_add]

private theorem sumInt_congr (n : Nat) {f g : Nat → Int} (h : ∀ k, k ≤ n → f k = g k) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
      simp only [sumInt]
      rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private theorem sumInt_zero (n : Nat) {f : Nat → Int} (h : ∀ k, k ≤ n → f k = 0) :
    sumInt n f = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
      simp only [sumInt, ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]
      rfl

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumInt, ih]
      omega

private theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun k => f k - g k) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumInt, ih]
      omega

private theorem sumInt_succ_split (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumInt] at ih ⊢
      rw [ih]
      omega

private theorem sumInt_shift_eq (n a : Nat) (g : Nat → Int) :
    sumInt n (fun k => if a ≤ n - k then g k else 0) =
    sumInt n (fun j => if a ≤ j then g (j - a) else 0) := by
  if ha : a ≤ n then
    have h1 : ∀ m, m ≤ n →
        sumInt m (fun k => if a ≤ n - k then g k else 0) =
        if m ≤ n - a then sumInt m g else sumInt (n - a) g := by
      intro m
      induction m with
      | zero =>
          intro _
          have h0 : 0 ≤ n - a := Nat.zero_le _
          simp [sumInt, ha, h0]
      | succ k ih =>
          intro hkm
          simp only [sumInt]
          rw [ih (Nat.le_of_succ_le hkm)]
          if hk : k + 1 ≤ n - a then
            have hk1 : k ≤ n - a := Nat.le_of_succ_le hk
            have hk2 : a ≤ n - (k + 1) := by omega
            simp [hk, hk1, hk2]
          else
            have hnot : ¬ (a ≤ n - (k + 1)) := by omega
            if hk1 : k ≤ n - a then
              have heq : k = n - a := by omega
              subst heq
              simp [hk, hnot]
            else
              simp [hk, hk1, hnot]
    have h2 : ∀ m, a ≤ m →
        sumInt m (fun j => if a ≤ j then g (j - a) else 0) = sumInt (m - a) g := by
      intro m
      induction m with
      | zero =>
          intro h0
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero h0
          subst ha0
          simp [sumInt]
      | succ k ih =>
          intro hak
          if hlt : a ≤ k then
            have hle : a ≤ k + 1 := Nat.le_succ_of_le hlt
            have hsub : k + 1 - a = (k - a) + 1 := by omega
            simp only [sumInt, hle, ↓reduceIte, hsub]
            rw [ih hlt]
          else
            have heq : a = k + 1 := Nat.le_antisymm hak (Nat.succ_le_of_lt (Nat.lt_of_not_le hlt))
            subst heq
            simp only [sumInt, Nat.le_refl, ↓reduceIte, Nat.sub_self]
            have hz : sumInt k (fun j => if k + 1 ≤ j then g (j - (k + 1)) else 0) = 0 := by
              refine sumInt_zero k ?_
              intro j hj
              have hnot : ¬ (k + 1 ≤ j) := Nat.not_le_of_lt (Nat.lt_succ_of_le hj)
              simp [hnot]
            rw [hz, Int.zero_add]
    rw [h1 n (Nat.le_refl n), h2 n ha]
    if hle : n ≤ n - a then
      have heq : n = n - a := Nat.le_antisymm hle (Nat.sub_le n a)
      simp [← heq]
    else
      simp [hle]
  else
    have hz1 : sumInt n (fun k => if a ≤ n - k then g k else 0) = 0 := by
      refine sumInt_zero n ?_
      intro k _
      have hnot : ¬ (a ≤ n - k) := fun hc => ha (Nat.le_trans hc (Nat.sub_le n k))
      simp [hnot]
    have hz2 : sumInt n (fun j => if a ≤ j then g (j - a) else 0) = 0 := by
      refine sumInt_zero n ?_
      intro j hj
      have hnot : ¬ (a ≤ j) := fun hc => ha (Nat.le_trans hc hj)
      simp [hnot]
    rw [hz1, hz2]

/-! ### Section 2: Part 1 — Integral Weighted Koszul Complex & Exactness -/

private theorem koszulD_cons_false (n : Nat) (f : KoszulChain (n + 1)) (a : Nat)
    (m : Vec Nat n) (S : Vec Bool n) :
    koszulD (n + 1) f (.cons a m) (.cons false S) =
      (match a with | 0 => 0 | a' + 1 => f (.cons a' m) (.cons true S)) +
      koszulD n (fun m' S' => f (.cons a m') (.cons false S')) m S := rfl

private theorem koszulD_cons_true (n : Nat) (f : KoszulChain (n + 1)) (a : Nat)
    (m : Vec Nat n) (S : Vec Bool n) :
    koszulD (n + 1) f (.cons a m) (.cons true S) =
      -koszulD n (fun m' S' => f (.cons a m') (.cons true S')) m S := rfl

private theorem koszulD_zero_chain :
    ∀ (r : Nat) (m : Vec Nat r) (S : Vec Bool r), koszulD r (fun _ _ => 0) m S = 0
  | 0, .nil, .nil => rfl
  | n + 1, .cons a m, .cons false S => by
      rw [koszulD_cons_false, koszulD_zero_chain n m S]
      cases a <;> rfl
  | n + 1, .cons _ m, .cons true S => by
      rw [koszulD_cons_true, koszulD_zero_chain n m S]; rfl

private theorem koszulD_add :
    ∀ (r : Nat) (f g : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
      koszulD r (fun m' S' => f m' S' + g m' S') m S = koszulD r f m S + koszulD r g m S
  | 0, _, _, .nil, .nil => rfl
  | n + 1, f, g, .cons a m, .cons false S => by
      simp only [koszulD_cons_false]
      rw [koszulD_add n (fun m' S' => f (.cons a m') (.cons false S'))
        (fun m' S' => g (.cons a m') (.cons false S')) m S]
      cases a <;> (dsimp only; omega)
  | n + 1, f, g, .cons a m, .cons true S => by
      simp only [koszulD_cons_true]
      rw [koszulD_add n (fun m' S' => f (.cons a m') (.cons true S'))
        (fun m' S' => g (.cons a m') (.cons true S')) m S]
      omega

private theorem koszulD_neg :
    ∀ (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
      koszulD r (fun m' S' => -f m' S') m S = -koszulD r f m S
  | 0, _, .nil, .nil => rfl
  | n + 1, f, .cons a m, .cons false S => by
      simp only [koszulD_cons_false]
      rw [koszulD_neg n (fun m' S' => f (.cons a m') (.cons false S')) m S]
      cases a <;> (dsimp only; omega)
  | n + 1, f, .cons a m, .cons true S => by
      simp only [koszulD_cons_true]
      rw [koszulD_neg n (fun m' S' => f (.cons a m') (.cons true S')) m S]

private theorem koszulH_zero_chain :
    ∀ (r : Nat) (m : Vec Nat r) (S : Vec Bool r), koszulH r (fun _ _ => 0) m S = 0
  | 0, .nil, .nil => rfl
  | _ + 1, .cons _ _, .cons true _ => rfl
  | n + 1, .cons 0 m, .cons false S => koszulH_zero_chain n m S
  | _ + 1, .cons (_ + 1) _, .cons false _ => rfl

private theorem koszulD_sq :
    ∀ (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
      koszulD r (koszulD r f) m S = 0
  | 0, _, .nil, .nil => rfl
  | n + 1, f, .cons a m, .cons false S => by
      rw [koszulD_cons_false]
      cases a with
      | zero =>
          simp only [koszulD_cons_false, Int.zero_add]
          exact koszulD_sq n (fun m' S' => f (.cons 0 m') (.cons false S')) m S
      | succ a' =>
          simp only [koszulD_cons_true, koszulD_cons_false]
          rw [koszulD_add n (fun m' S' => f (.cons a' m') (.cons true S'))
            (fun m' S' => koszulD n (fun m'' S'' => f (.cons (a' + 1) m'') (.cons false S'')) m' S') m S]
          rw [koszulD_sq n (fun m'' S'' => f (.cons (a' + 1) m'') (.cons false S'')) m S]
          omega
  | n + 1, f, .cons a m, .cons true S => by
      simp only [koszulD_cons_true]
      rw [koszulD_neg n (fun m' S' => koszulD n (fun m'' S'' => f (.cons a m'') (.cons true S'')) m' S') m S]
      rw [koszulD_sq n (fun m'' S'' => f (.cons a m'') (.cons true S'')) m S]
      rfl

private theorem koszul_homotopy :
    ∀ (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
      koszulD r (koszulH r f) m S + koszulH r (koszulD r f) m S =
        if isZeroVec m && isFalseVec S then 0 else f m S
  | 0, _, .nil, .nil => rfl
  | n + 1, f, .cons a m, .cons true S => by
      simp only [koszulD, koszulH, isFalseVec, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      dsimp only [Nat.succ_eq_add_one]
      omega
  | n + 1, f, .cons (a + 1) m, .cons false S => by
      simp only [koszulD, koszulH, isZeroVec, Int.add_zero]
      have h0 : koszulD n (fun _ _ => 0) m S = 0 := koszulD_zero_chain n m S
      rw [h0, Int.add_zero]
      simp
  | n + 1, f, .cons 0 m, .cons false S => by
      simp only [koszulD, koszulH, isZeroVec, isFalseVec, beq_self_eq_true, Bool.true_and,
        Bool.not_false, Int.zero_add]
      exact koszul_homotopy n (fun m'' S'' => f (.cons 0 m'') (.cons false S'')) m S

private theorem eq_zeroVec_of_isZeroVec :
    ∀ {r : Nat} (m : Vec Nat r), isZeroVec m = true → m = zeroVec r
  | 0, .nil, _ => rfl
  | _ + 1, .cons a m, h => by
      simp only [isZeroVec, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, eq_zeroVec_of_isZeroVec m h.2]
      rfl

private theorem eq_falseVec_of_isFalseVec :
    ∀ {r : Nat} (S : Vec Bool r), isFalseVec S = true → S = falseVec r
  | 0, .nil, _ => rfl
  | _ + 1, .cons b S, h => by
      simp only [isFalseVec, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [h.1, eq_falseVec_of_isFalseVec S h.2]
      rfl

private theorem koszul_exact (r : Nat) (f : KoszulChain r)
    (hcyc : ∀ m S, koszulD r f m S = 0) (haug : f (zeroVec r) (falseVec r) = 0) :
    ∃ g : KoszulChain r, ∀ m S, koszulD r g m S = f m S := by
  refine ⟨koszulH r f, fun m S => ?_⟩
  have hh := koszul_homotopy r f m S
  have hd0 : koszulD r f = (fun _ _ => 0) := by funext m' S'; exact hcyc m' S'
  have hhd : koszulH r (koszulD r f) m S = 0 := by
    rw [hd0]
    exact koszulH_zero_chain r m S
  rw [hhd, Int.add_zero] at hh
  rw [hh]
  cases hzm : isZeroVec m
  · simp
  · cases hfs : isFalseVec S
    · simp
    · simp only [Bool.and_self, ↓reduceIte]
      rw [eq_zeroVec_of_isZeroVec m hzm, eq_falseVec_of_isFalseVec S hfs, haug]

private theorem koszulD_homog :
    ∀ (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r),
      IsHomog w (p + 1) q f → IsHomog w p q (koszulD r f)
  | 0, .nil, _, _, _, _, .nil, .nil, _ => rfl
  | n + 1, .cons a ws, p, q, f, hf, .cons k m, .cons false S, hcond => by
      rw [koszulD_cons_false]
      have hterm1 : (match k with | 0 => (0 : Int) | k' + 1 => f (.cons k' m) (.cons true S)) = 0 := by
        cases k with
        | zero => rfl
        | succ k' =>
            apply hf
            simp only [popcount, wtDeg, dotNat, dotBool, ↓reduceIte, Bool.false_eq_true] at hcond ⊢
            rcases hcond with hp | hq
            · exact Or.inl (by omega)
            · exact Or.inr (by
                have hmul : a * (k' + 1) = a * k' + a := Nat.mul_succ a k'
                omega)
      have hsub : IsHomog ws (p + 1) (q - a * k) (fun m' S' => f (.cons k m') (.cons false S')) := by
        intro m' S' hc
        apply hf
        simp only [popcount, wtDeg, dotNat, dotBool, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        rcases hc with hp | hq
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hterm2 : koszulD n (fun m' S' => f (.cons k m') (.cons false S')) m S = 0 := by
        if hle : a * k ≤ q then
          apply koszulD_homog n ws p (q - a * k) _ hsub
          simp only [popcount, wtDeg, dotNat, dotBool, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          rcases hcond with hp | hq
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        else
          have hfn0 : (fun m' S' => f (.cons k m') (.cons false S')) = (fun _ _ => 0) := by
            funext m' S'
            apply hf
            right
            simp only [wtDeg, dotNat, dotBool, Bool.false_eq_true, ↓reduceIte]
            omega
          rw [hfn0, koszulD_zero_chain]
      rw [hterm1, hterm2]; rfl
  | n + 1, .cons a ws, p, q, f, hf, .cons k m, .cons true S, hcond => by
      rw [koszulD_cons_true]
      cases p with
      | zero =>
          -- Every term in `koszulD n g m S` evaluates `g` at `S'` with `popcount S' = popcount S + 1`,
          -- wait: `f` has support only at `popcount (.cons true S') = 1`, i.e., `popcount S' = 0`!
          -- So `koszulD n g m S = 0` because `g` is zero whenever `popcount S' ≠ 0`!
          have hdeg0 : ∀ (r' : Nat) (g : KoszulChain r'),
              (∀ m' S', popcount S' ≠ 0 → g m' S' = 0) →
              ∀ m' S', koszulD r' g m' S' = 0 := by
            intro r'
            induction r' with
            | zero => intro _ _ m' S'; cases m'; cases S'; rfl
            | succ l ihl =>
                intro g hg m' S'
                cases m' with | cons b m'' =>
                cases S' with | cons c S'' =>
                cases c
                · rw [koszulD_cons_false]
                  have ht1 : (match b with | 0 => (0 : Int) | b' + 1 => g (.cons b' m'') (.cons true S'')) = 0 := by
                    cases b with
                    | zero => rfl
                    | succ b' =>
                        apply hg
                        simp [popcount]
                  have ht2 : koszulD l (fun m3 S3 => g (.cons b m3) (.cons false S3)) m'' S'' = 0 := by
                    apply ihl
                    intro m3 S3 hne
                    apply hg
                    simp [popcount, hne]
                  rw [ht1, ht2]; rfl
                · rw [koszulD_cons_true]
                  have ht : koszulD l (fun m3 S3 => g (.cons b m3) (.cons true S3)) m'' S'' = 0 := by
                    apply ihl
                    intro m3 S3 _
                    apply hg
                    simp [popcount]
                  rw [ht]; rfl
          have hg0 : ∀ m' S', popcount S' ≠ 0 → f (.cons k m') (.cons true S') = 0 := by
            intro m' S' hne
            apply hf
            left
            simp only [popcount, ↓reduceIte]
            omega
          rw [hdeg0 n _ hg0 m S]; rfl
      | succ p' =>
          if hle : a * k + a ≤ q then
            have hsub : IsHomog ws (p' + 1) (q - (a * k + a)) (fun m' S' => f (.cons k m') (.cons true S')) := by
              intro m' S' hc
              apply hf
              simp only [popcount, wtDeg, dotNat, dotBool, ↓reduceIte] at hc ⊢
              rcases hc with hp | hq
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)
            have hz : koszulD n (fun m' S' => f (.cons k m') (.cons true S')) m S = 0 := by
              apply koszulD_homog n ws p' (q - (a * k + a)) _ hsub
              simp only [popcount, wtDeg, dotNat, dotBool, ↓reduceIte] at hcond ⊢
              rcases hcond with hp | hq
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)
            rw [hz]; rfl
          else
            have hfn0 : (fun m' S' => f (.cons k m') (.cons true S')) = (fun _ _ => 0) := by
              funext m' S'
              apply hf
              right
              simp only [wtDeg, dotNat, dotBool, ↓reduceIte]
              omega
            rw [hfn0, koszulD_zero_chain]; rfl

private theorem koszulH_homog :
    ∀ (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r),
      IsHomog w p q f → IsHomog w (p + 1) q (koszulH r f)
  | 0, .nil, _, _, _, _, .nil, .nil, _ => rfl
  | _ + 1, .cons a ws, p, q, f, hf, .cons k m, .cons true S, hcond => by
      simp only [koszulH]
      apply hf
      simp only [popcount, wtDeg, dotNat, dotBool, ↓reduceIte, Bool.false_eq_true] at hcond ⊢
      rcases hcond with hp | hq
      · exact Or.inl (by omega)
      · exact Or.inr (by
          have hmul : a * (k + 1) = a * k + a := Nat.mul_succ a k
          omega)
  | n + 1, .cons a ws, p, q, f, hf, .cons 0 m, .cons false S, hcond => by
      simp only [koszulH]
      have hsub : IsHomog ws p q (fun m' S' => f (.cons 0 m') (.cons false S')) := by
        intro m' S' hc
        apply hf
        simp only [popcount, wtDeg, dotNat, dotBool, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero] at hc ⊢
        rcases hc with hp | hq
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      apply koszulH_homog n ws p q _ hsub
      simp only [popcount, wtDeg, dotNat, dotBool, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero] at hcond ⊢
      rcases hcond with hp | hq
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  | _ + 1, .cons _ _, _, _, _, _, .cons (_ + 1) _, .cons false _, _ => rfl

/-! ### Section 3: Part 2 — Bigraded Ext / Exterior Dual Structure -/

private theorem extRank_gt_p :
    ∀ {r : Nat} (w : Vec Nat r) (p q : Nat), r < p → extRank w p q = 0
  | 0, .nil, p, q, hlt => by
      simp only [extRank]
      have hne : ¬ (p = 0 ∧ q = 0) := fun ⟨hp, _⟩ => Nat.not_lt_zero 0 (hp ▸ hlt)
      simp [hne]
  | n + 1, .cons a ws, p, q, hlt => by
      simp only [extRank]
      have h1 : extRank ws p q = 0 := extRank_gt_p ws p q (Nat.lt_trans (Nat.lt_succ_self n) hlt)
      rw [h1, Nat.zero_add]
      if hc : 1 ≤ p ∧ a ≤ q then
        simp only [hc]
        exact extRank_gt_p ws (p - 1) (q - a) (by omega)
      else
        simp [hc]

private theorem extRank_gt_q :
    ∀ {r : Nat} (w : Vec Nat r) (p q : Nat), sumVec w < q → extRank w p q = 0
  | 0, .nil, p, q, hlt => by
      simp only [extRank]
      simp only [sumVec] at hlt
      have hne : ¬ (p = 0 ∧ q = 0) := fun ⟨_, hq⟩ => Nat.not_lt_zero 0 (hq ▸ hlt)
      simp [hne]
  | _ + 1, .cons a ws, p, q, hlt => by
      simp only [extRank]
      simp only [sumVec] at hlt
      have h1 : extRank ws p q = 0 := extRank_gt_q ws p q (by omega)
      rw [h1, Nat.zero_add]
      if hc : 1 ≤ p ∧ a ≤ q then
        simp only [hc]
        exact extRank_gt_q ws (p - 1) (q - a) (by omega)
      else
        simp [hc]

private theorem extEuler_eq_alt_sum :
    ∀ (r : Nat) (w : Vec Nat r) (n : Nat),
      extEuler w n = sumInt r (fun p => (if p % 2 = 0 then (1 : Int) else -1) * (extRank w p n : Int))
  | 0, .nil, n => by
      simp only [extEuler, sumInt, extRank, Nat.zero_mod, ↓reduceIte, Int.one_mul]
      if hn : n = 0 then
        simp [hn]
      else
        simp [hn]
  | m + 1, .cons a ws, n => by
      simp only [extEuler]
      rw [extEuler_eq_alt_sum m ws n]
      have h2 : (if a ≤ n then extEuler ws (n - a) else 0) =
          sumInt (m + 1) (fun p =>
            (if p % 2 = 0 then (1 : Int) else -1) *
            ((if 1 ≤ p ∧ a ≤ n then extRank ws (p - 1) (n - a) else 0 : Nat) : Int)) * (-1) := by
        rw [sumInt_succ_split m]
        have h0 : ¬ (1 ≤ 0 ∧ a ≤ n) := fun ⟨h, _⟩ => Nat.not_lt_zero 0 h
        simp only [h0, ↓reduceIte, Int.ofNat_zero, Int.mul_zero, Int.zero_add]
        if ha : a ≤ n then
          simp only [ha, ↓reduceIte]
          rw [extEuler_eq_alt_sum m ws (n - a)]
          have hmul : ∀ k (g : Nat → Int), sumInt k g * (-1) = sumInt k (fun p => g p * (-1)) := by
            intro k g
            induction k with
            | zero => rfl
            | succ j ih => simp only [sumInt, Int.add_mul, ih]
          rw [hmul]
          refine sumInt_congr m ?_
          intro p _
          have hge : 1 ≤ p + 1 := Nat.succ_le_succ (Nat.zero_le p)
          simp only [hge, and_self, ↓reduceIte, Nat.add_sub_cancel]
          if hp : p % 2 = 0 then
            have hp1 : (p + 1) % 2 ≠ 0 := by omega
            simp [hp, hp1]
          else
            have hp1 : (p + 1) % 2 = 0 := by omega
            simp [hp, hp1]
        else
          simp only [ha, ↓reduceIte]
          have hz : sumInt m (fun k =>
              (if (k + 1) % 2 = 0 then (1 : Int) else -1) *
              ((if 1 ≤ k + 1 ∧ False then extRank ws (k + 1 - 1) (n - a) else 0 : Nat) : Int)) = 0 := by
            refine sumInt_zero m ?_
            intro k _
            simp
          rw [hz]; rfl
      have h1 : sumInt m (fun p => (if p % 2 = 0 then (1 : Int) else -1) * (extRank ws p n : Int)) =
          sumInt (m + 1) (fun p => (if p % 2 = 0 then (1 : Int) else -1) * (extRank ws p n : Int)) := by
        simp only [sumInt, extRank_gt_p ws (m + 1) n (Nat.lt_succ_self m), Int.ofNat_zero,
          Int.mul_zero, Int.add_zero]
      rw [h1, h2]
      have hsub : ∀ (A B : Int), A - B * (-1) = A + B := fun A B => by omega
      rw [hsub, ← sumInt_add]
      refine sumInt_congr (m + 1) ?_
      intro p _
      simp only [extRank, Int.natCast_add, Int.mul_add]

private theorem extRank_ones_diag :
    ∀ (r p q : Nat), p ≠ q → extRank (onesVec r) p q = 0
  | 0, p, q, hne => by
      simp only [onesVec, extRank]
      have hnot : ¬ (p = 0 ∧ q = 0) := fun ⟨hp, hq⟩ => hne (hp.trans hq.symm)
      simp [hnot]
  | n + 1, p, q, hne => by
      simp only [onesVec, extRank]
      rw [extRank_ones_diag n p q hne, Nat.zero_add]
      if hc : 1 ≤ p ∧ 1 ≤ q then
        simp only [hc]
        have hne' : p - 1 ≠ q - 1 := by omega
        exact extRank_ones_diag n (p - 1) (q - 1) hne'
      else
        simp [hc]

private theorem allGeTwo_deg1_zero :
    ∀ (r : Nat) (w : Vec Nat r), AllGeTwo w → polyRank w 1 = 0 ∧ extRank w 1 1 = 0
  | 0, .nil, _ => ⟨rfl, rfl⟩
  | n + 1, .cons a ws, ⟨ha, hws⟩ => by
      obtain ⟨hp, he⟩ := allGeTwo_deg1_zero n ws hws
      refine ⟨?_, ?_⟩
      · simp only [polyRank]
        have ha0 : a ≠ 0 := by omega
        have hdiv : 1 / a = 0 := Nat.div_eq_of_lt (by omega)
        simp [ha0, hdiv, sumNat, hp]
      · simp only [extRank]
        have hnot : ¬ (a ≤ 1) := by omega
        simp [he, hnot]

private theorem extRank_total_sum_aux :
    ∀ (r : Nat) (w : Vec Nat r) (M : Nat), sumVec w ≤ M →
      sumNat r (fun p => sumNat M (fun q => extRank w p q)) = 2 ^ r
  | 0, .nil, M, _ => by
      simp only [sumNat, extRank, Nat.pow_zero]
      simp only [true_and]
      have h1 : ∀ k, sumNat k (fun q => if q = 0 then 1 else 0) = 1 := by
        intro k
        induction k with
        | zero => rfl
        | succ m ih => simp [sumNat, ih]
      exact h1 M
  | n + 1, .cons a ws, M, hM => by
      simp only [sumVec] at hM
      have hsplit : sumNat (n + 1) (fun p => sumNat M (fun q => extRank (.cons a ws) p q)) =
          sumNat (n + 1) (fun p => sumNat M (fun q => extRank ws p q)) +
          sumNat (n + 1) (fun p => sumNat M (fun q =>
            if 1 ≤ p ∧ a ≤ q then extRank ws (p - 1) (q - a) else 0)) := by
        rw [← sumNat_add]
        refine sumNat_congr (n + 1) ?_
        intro p _
        rw [← sumNat_add]
        refine sumNat_congr M ?_
        intro q _
        rfl
      rw [hsplit]
      have hpart1 : sumNat (n + 1) (fun p => sumNat M (fun q => extRank ws p q)) = 2 ^ n := by
        simp only [sumNat]
        have hlast : sumNat M (fun q => extRank ws (n + 1) q) = 0 :=
          sumNat_zero M (fun q _ => extRank_gt_p ws (n + 1) q (Nat.lt_succ_self n))
        rw [hlast, Nat.add_zero]
        exact extRank_total_sum_aux n ws M (by omega)
      have hpart2 : sumNat (n + 1) (fun p => sumNat M (fun q =>
          if 1 ≤ p ∧ a ≤ q then extRank ws (p - 1) (q - a) else 0)) = 2 ^ n := by
        rw [sumNat_succ_split n]
        have h0 : sumNat M (fun q => if 1 ≤ 0 ∧ a ≤ q then extRank ws (0 - 1) (q - a) else 0) = 0 :=
          sumNat_zero M (fun q _ => by simp)
        rw [h0, Nat.zero_add]
        have hcongr : sumNat n (fun k => sumNat M (fun q =>
            if 1 ≤ k + 1 ∧ a ≤ q then extRank ws (k + 1 - 1) (q - a) else 0)) =
            sumNat n (fun k => sumNat (M - a) (fun q => extRank ws k q)) := by
          refine sumNat_congr n ?_
          intro k _
          have hinner : sumNat M (fun q =>
              if 1 ≤ k + 1 ∧ a ≤ q then extRank ws (k + 1 - 1) (q - a) else 0) =
              sumNat M (fun q => if a ≤ q then extRank ws k (q - a) else 0) := by
            refine sumNat_congr M ?_
            intro q _
            have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
            simp [h1]
          rw [hinner]
          exact sumNat_shift_zero a M (by omega) (fun q => extRank ws k q)
        rw [hcongr]
        exact extRank_total_sum_aux n ws (M - a) (by omega)
      rw [hpart1, hpart2, Nat.pow_succ]
      omega

private theorem extRank_total_sum (r : Nat) (w : Vec Nat r) :
    sumNat r (fun p => sumNat (sumVec w) (fun q => extRank w p q)) = 2 ^ r :=
  extRank_total_sum_aux r w (sumVec w) (Nat.le_refl _)

/-! ### Section 4: Part 3 — Exact Weighted Koszul Hilbert–Poincaré Duality -/

private theorem polyRank_cons_rec {r : Nat} (a : Nat) (ha : 0 < a) (ws : Vec Nat r) (n : Nat) :
    (polyRank (.cons a ws) n : Int) - (if a ≤ n then (polyRank (.cons a ws) (n - a) : Int) else 0) =
    (polyRank ws n : Int) := by
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  if hle : a ≤ n then
    simp only [hle, ↓reduceIte, polyRank, ha0]
    have hdiv : n / a = (n - a) / a + 1 := by
      have h := Nat.div_eq_sub_div ha hle
      omega
    rw [hdiv, sumNat_succ_split ((n - a) / a)]
    have hcongr : sumNat ((n - a) / a) (fun k => polyRank ws (n - (k + 1) * a)) =
        sumNat ((n - a) / a) (fun k => polyRank ws (n - a - k * a)) := by
      refine sumNat_congr ((n - a) / a) ?_
      intro k _
      have hsub : n - (k + 1) * a = n - a - k * a := by
        have hmul : (k + 1) * a = k * a + a := Nat.succ_mul k a
        omega
      rw [hsub]
    rw [hcongr]
    simp only [Nat.zero_mul, Nat.sub_zero, Int.natCast_add]
    omega
  else
    simp only [hle, ↓reduceIte, polyRank, ha0, Int.sub_zero]
    have hdiv : n / a = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_le hle)
    simp [hdiv, sumNat]

private theorem weighted_koszul_hilbert_duality :
    ∀ (r : Nat) (w : Vec Nat r), AllPos w →
      ∀ n : Nat, sumInt n (fun k => (polyRank w k : Int) * extEuler w (n - k)) =
        if n = 0 then 1 else 0
  | 0, .nil, _, n => by
      cases n with
      | zero => rfl
      | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          refine sumInt_zero (m + 1) ?_
          intro k hk
          simp only [polyRank, extEuler]
          if hk0 : k = 0 then
            subst hk0
            simp
          else
            simp [hk0]
  | m + 1, .cons a ws, ⟨ha, hws⟩, n => by
      have h1 : sumInt n (fun k => (polyRank (.cons a ws) k : Int) * extEuler (.cons a ws) (n - k)) =
          sumInt n (fun k => (polyRank (.cons a ws) k : Int) * extEuler ws (n - k)) -
          sumInt n (fun k => if a ≤ n - k then (polyRank (.cons a ws) k : Int) * extEuler ws (n - k - a) else 0) := by
        rw [← sumInt_sub]
        refine sumInt_congr n ?_
        intro k _
        simp only [extEuler]
        if hle : a ≤ n - k then
          simp only [hle, ↓reduceIte]
          exact Int.mul_sub _ _ _
        else
          simp only [hle, ↓reduceIte, Int.sub_zero]
      rw [h1]
      have hshift :
          sumInt n (fun k => if a ≤ n - k then (polyRank (.cons a ws) k : Int) * extEuler ws (n - k - a) else 0) =
          sumInt n (fun j => if a ≤ j then (polyRank (.cons a ws) (j - a) : Int) * extEuler ws (n - j) else 0) := by
        have htmp := sumInt_shift_eq n a (fun k => (polyRank (.cons a ws) k : Int) * extEuler ws (n - k - a))
        rw [htmp]
        refine sumInt_congr n ?_
        intro j _
        if hle : a ≤ j then
          simp only [hle, ↓reduceIte]
          have hsub : n - (j - a) - a = n - j := by omega
          rw [hsub]
        else
          simp [hle]
      rw [hshift, ← sumInt_sub]
      have hcomb :
          sumInt n (fun j =>
            (polyRank (.cons a ws) j : Int) * extEuler ws (n - j) -
            (if a ≤ j then (polyRank (.cons a ws) (j - a) : Int) * extEuler ws (n - j) else 0)) =
          sumInt n (fun j => (polyRank ws j : Int) * extEuler ws (n - j)) := by
        refine sumInt_congr n ?_
        intro j _
        have hrec := polyRank_cons_rec a ha ws j
        if hle : a ≤ j then
          simp only [hle, ↓reduceIte] at hrec ⊢
          rw [← Int.sub_mul, hrec]
        else
          simp only [hle, ↓reduceIte, Int.sub_zero] at hrec ⊢
          rw [hrec]
      rw [hcomb]
      exact weighted_koszul_hilbert_duality m ws hws n

/-! ### Section 5: Part 4 — Concrete $G = \mathrm{GL}_2$ ($W = S_2$, weights $2, 4$) Witness -/

private theorem gl2_witness :
    AllPos gl2Weights ∧ AllGeTwo gl2Weights ∧
    polyRank gl2Weights 1 = 0 ∧
    polyRank gl2Weights 0 = 1 ∧ polyRank gl2Weights 2 = 1 ∧
    polyRank gl2Weights 4 = 2 ∧ polyRank gl2Weights 6 = 2 ∧
    extRank gl2Weights 1 2 = 1 ∧ extRank gl2Weights 1 4 = 1 ∧ extRank gl2Weights 2 6 = 1 ∧
    extEuler gl2Weights 0 = 1 ∧ extEuler gl2Weights 2 = -1 ∧
    extEuler gl2Weights 4 = -1 ∧ extEuler gl2Weights 6 = 1 :=
  ⟨⟨by decide, by decide, trivial⟩,
   ⟨by decide, by decide, trivial⟩,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Section 6: Assembly of Main Theorem -/

theorem main_proof : type_of% @OMA.S_mo_488075.main :=
  ⟨⟨koszulD_sq,
    koszul_homotopy,
    koszul_exact,
    koszulD_homog,
    koszulH_homog⟩,
   ⟨extEuler_eq_alt_sum,
    extRank_ones_diag,
    allGeTwo_deg1_zero,
    extRank_total_sum⟩,
   weighted_koszul_hilbert_duality,
   gl2_witness⟩

end OMA.P_mo_488075

theorem OMA.solution : type_of% @OMA.S_mo_488075.main :=
  OMA.P_mo_488075.main_proof
