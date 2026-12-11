import OMAStatements.S_mo_268585

namespace OMA.P_mo_268585

open OMA.S_mo_268585

/-! ### Part 1: Basic properties of `countBelow` and `sumNat` -/

private theorem countBelow_congr {b : Nat} {p q : Nat → Bool}
    (h : ∀ x, x < b → p x = q x) : countBelow b p = countBelow b q := by
  induction b with
  | zero => rfl
  | succ k ih =>
    simp only [countBelow]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]

private theorem countBelow_mono {b : Nat} {p q : Nat → Bool}
    (h : ∀ x, x < b → p x = true → q x = true) :
    countBelow b p ≤ countBelow b q := by
  induction b with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countBelow]
    have ih' := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans ih' (Nat.le_add_right _ _)
    · have hq := h k (Nat.lt_succ_self k) hp
      simp only [hq, ↓reduceIte]
      exact Nat.add_le_add_right ih' 1

private theorem countBelow_bound_le {a b : Nat} (hab : a ≤ b) (p : Nat → Bool) :
    countBelow a p ≤ countBelow b p := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [countBelow]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem countBelow_interval {b lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ b) :
    countBelow b (fun k => decide (lo ≤ k ∧ k < hi)) = hi - lo := by
  induction b generalizing lo hi with
  | zero =>
    have : lo = 0 := by omega
    have : hi = 0 := by omega
    simp [countBelow, *]
  | succ m ih =>
    simp only [countBelow]
    by_cases hm : hi ≤ m
    · have hfalse : ¬(lo ≤ m ∧ m < hi) := by omega
      simp only [decide_eq_false hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hlo hm
    · have hhi_eq : hi = m + 1 := by omega
      subst hhi_eq
      by_cases hlo_le : lo ≤ m
      · have htrue : lo ≤ m ∧ m < m + 1 := ⟨hlo_le, Nat.lt_succ_self m⟩
        simp only [decide_eq_true htrue, ↓reduceIte]
        have hcongr : countBelow m (fun k => decide (lo ≤ k ∧ k < m + 1)) =
            countBelow m (fun k => decide (lo ≤ k ∧ k < m)) := by
          apply countBelow_congr
          intro x hx
          have : x < m + 1 ↔ x < m := by omega
          simp [this]
        rw [hcongr, ih hlo_le (Nat.le_refl m)]
        omega
      · have hlo_eq : lo = m + 1 := by omega
        subst hlo_eq
        have hfalse : ¬(m + 1 ≤ m ∧ m < m + 1) := by omega
        simp only [decide_eq_false hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hzero : countBelow m (fun k => decide (m + 1 ≤ k ∧ k < m + 1)) =
            countBelow m (fun k => decide (m ≤ k ∧ k < m)) := by
          apply countBelow_congr
          intro x hx
          have h1 : ¬(m + 1 ≤ x ∧ x < m + 1) := by omega
          have h2 : ¬(m ≤ x ∧ x < m) := by omega
          simp [h1, h2]
        rw [hzero, ih (Nat.le_refl m) (Nat.le_refl m)]
        omega

private theorem countBelow_shift {n : Nat} (p q : Nat → Bool)
    (hpq : ∀ k, k + 1 < n → p k = true → q (k + 1) = true)
    (hlast : n = 0 ∨ p (n - 1) = false) :
    countBelow n p ≤ countBelow n q := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ m =>
    simp only [countBelow]
    have hp_last : p m = false := by
      rcases hlast with h | h
      · omega
      · simpa using h
    simp only [hp_last, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hstep : countBelow m p ≤ countBelow m (fun k => q (k + 1)) := by
      apply countBelow_mono
      intro k hk hpk
      exact hpq k (Nat.succ_lt_succ hk) hpk
    have hshift : ∀ a, countBelow a (fun k => q (k + 1)) ≤ countBelow (a + 1) q := by
      intro a
      induction a with
      | zero => simp [countBelow]
      | succ j ih =>
        have ih' : countBelow j (fun k => q (k + 1)) ≤ countBelow j q + if q j = true then 1 else 0 := ih
        simp only [countBelow]
        by_cases hq : q (j + 1) = true
        · simp only [hq, ↓reduceIte]
          omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
    exact Nat.le_trans hstep (hshift m)

private theorem countBelow_prefix {b t : Nat} (p : Nat → Bool)
    (ht : t ≤ b)
    (h1 : ∀ x, x < t → p x = true)
    (h2 : ∀ x, t ≤ x → x < b → p x = false) :
    countBelow b p = t := by
  have hcongr : countBelow b p = countBelow b (fun x => decide (0 ≤ x ∧ x < t)) := by
    apply countBelow_congr
    intro x hx
    by_cases hxt : x < t
    · simp [h1 x hxt, hxt]
    · have hle : t ≤ x := by omega
      simp [h2 x hle hx, hxt]
  rw [hcongr, countBelow_interval (Nat.zero_le t) ht]
  omega

private theorem countBelow_eq_diff {b : Nat} (p q : Nat → Bool)
    (hpq : ∀ x, x < b → p x = true → q x = true) :
    countBelow b (fun x => q x && !p x) = countBelow b q - countBelow b p := by
  induction b with
  | zero => simp [countBelow]
  | succ k ih =>
    have ih' := ih (fun x hx => hpq x (Nat.lt_succ_of_lt hx))
    have hle : countBelow k p ≤ countBelow k q :=
      countBelow_mono (fun x hx => hpq x (Nat.lt_succ_of_lt hx))
    simp only [countBelow]
    by_cases hp : p k = true
    · have hq := hpq k (Nat.lt_succ_self k) hp
      simp [hp, hq, ih']
    · by_cases hq : q k = true
      · simp [hp, hq, ih']
        omega
      · simp [hp, hq, ih']

private theorem sumNat_congr {m : Nat} {f g : Nat → Nat} (h : ∀ r, r ≤ m → f r = g r) :
    sumNat m f = sumNat m g := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun r hr => h r (Nat.le_succ_of_le hr)), h (k + 1) (Nat.le_refl _)]

private theorem sumNat_sub {m : Nat} (f g : Nat → Nat) (h : ∀ r, r ≤ m → g r ≤ f r) :
    sumNat m (fun r => f r - g r) = sumNat m f - sumNat m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hk : sumNat k g ≤ sumNat k f := by
      clear ih
      induction k with
      | zero => exact h 0 (Nat.zero_le _)
      | succ j ihj =>
        simp only [sumNat]
        exact Nat.add_le_add (ihj (fun r hr => h r (Nat.le_succ_of_le hr)))
          (h (j + 1) (Nat.le_succ_of_le (Nat.le_refl _)))
    simp only [sumNat, ih (fun r hr => h r (Nat.le_succ_of_le hr))]
    have hlast := h (k + 1) (Nat.le_refl _)
    omega

private theorem sumNat_split {m k : Nat} (hk : k ≤ m) (f : Nat → Nat)
    (hzero : ∀ r, k < r → r ≤ m → f r = 0) :
    sumNat m f = sumNat k f := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ j ih =>
    by_cases hkj : k ≤ j
    · simp only [sumNat]
      rw [ih hkj (fun r hr1 hr2 => hzero r hr1 (Nat.le_succ_of_le hr2)),
          hzero (j + 1) (by omega) (Nat.le_refl _), Nat.add_zero]
    · have : k = j + 1 := by omega
      subst this; rfl

/-! ### Part 2: Monotonicity and extensionality of GT patterns and SSYTs -/

private theorem gtPattern_ext {n : Nat} {lam : Partition n} {G₁ G₂ : GTPattern n lam}
    (h : ∀ k j, G₁.val k j = G₂.val k j) : G₁ = G₂ := by
  cases G₁ with | mk v₁ _ _ _ _ =>
  cases G₂ with | mk v₂ _ _ _ _ =>
  have hv : v₁ = v₂ := funext (fun k => funext (fun j => h k j))
  subst hv
  rfl

private theorem ssyt_ext {n : Nat} {lam : Partition n} {T₁ T₂ : SSYT n lam}
    (h : ∀ r c, T₁.entry r c = T₂.entry r c) : T₁ = T₂ := by
  cases T₁ with | mk e₁ _ _ _ _ =>
  cases T₂ with | mk e₂ _ _ _ _ =>
  have he : e₁ = e₂ := funext (fun r => funext (fun c => h r c))
  subst he
  rfl

private theorem gt_val_mono_col {n : Nat} {lam : Partition n} (G : GTPattern n lam)
    {k₁ k₂ j : Nat} (hjk : j ≤ k₁) (h12 : k₁ ≤ k₂) (hk2 : k₂ < n) :
    G.val k₁ j ≤ G.val k₂ j := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    by_cases h : k₁ ≤ m
    · exact Nat.le_trans (ih h (Nat.lt_of_succ_lt hk2)) (G.interlace_left m j hk2 (by omega))
    · have : k₁ = m + 1 := by omega
      subst this; exact Nat.le_refl _

private theorem gt_val_le_part {n : Nat} {lam : Partition n} (G : GTPattern n lam)
    {k j : Nat} (hjk : j ≤ k) (hk : k < n) :
    G.val k j ≤ lam.part j := by
  have htop := G.top_eq j (Nat.lt_of_le_of_lt hjk hk)
  rw [← htop]
  exact gt_val_mono_col G hjk (Nat.le_sub_one_of_lt hk) (by omega)

private theorem ssyt_entry_mono_row {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {r c₁ c₂ : Nat} (hr : r < n) (h12 : c₁ ≤ c₂) (hc₂ : c₂ < lam.part r) :
    T.entry r c₁ ≤ T.entry r c₂ := by
  induction h12 with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (ih (Nat.lt_of_succ_lt hc₂)) (T.row_weak r _ hr (by omega))

private theorem ssyt_entry_ge_row {n : Nat} {lam : Partition n} (T : SSYT n lam)
    {r c : Nat} (hr : r < n) (hc : c < lam.part r) :
    r + 1 ≤ T.entry r c := by
  induction r generalizing c with
  | zero => exact (T.in_range 0 c hr hc).1
  | succ m ih =>
    have hc_prev : c < lam.part m :=
      Nat.lt_of_lt_of_le hc (lam.antitone m (m + 1) (Nat.le_succ m) hr)
    have ihm := ih (Nat.lt_of_succ_lt hr) hc_prev
    have hstr := T.col_strict m c hr hc
    omega

/-! ### Part 3: Well-definedness of `gtToSsyt` and `ssytToGt` -/

private theorem gtToSsytEntry_lt_iff {n : Nat} {lam : Partition n} (G : GTPattern n lam)
    {r c k : Nat} (hr : r < n) (hc : c < lam.part r) (hk : k < n) (hrk : r ≤ k) :
    gtToSsytEntry G r c ≤ k + 1 ↔ c < G.val k r := by
  unfold gtToSsytEntry
  simp only [hr, hc, and_self, ↓reduceIte]
  have h1 : r + 1 + countBelow n (fun m => decide (r ≤ m ∧ G.val m r ≤ c)) ≤ k + 1 ↔
      countBelow n (fun m => decide (r ≤ m ∧ G.val m r ≤ c)) ≤ k - r := by omega
  rw [h1]
  constructor
  · intro hcnt
    by_cases hge : G.val k r ≤ c
    · have hlo : countBelow n (fun m => decide (r ≤ m ∧ m < k + 1)) ≤
          countBelow n (fun m => decide (r ≤ m ∧ G.val m r ≤ c)) := by
        apply countBelow_mono
        intro m _ hm
        simp only [decide_eq_true_eq] at hm ⊢
        exact ⟨hm.1, Nat.le_trans (gt_val_mono_col G hm.1 (Nat.le_of_lt_succ hm.2) hk) hge⟩
      rw [countBelow_interval (Nat.le_trans hrk (Nat.le_succ k)) hk] at hlo
      omega
    · omega
  · intro hlt
    have hhi : countBelow n (fun m => decide (r ≤ m ∧ G.val m r ≤ c)) ≤
        countBelow n (fun m => decide (r ≤ m ∧ m < k)) := by
      apply countBelow_mono
      intro m hm hpred
      simp only [decide_eq_true_eq] at hpred ⊢
      refine ⟨hpred.1, ?_⟩
      by_cases hkm : k ≤ m
      · have := gt_val_mono_col G hrk hkm hm
        omega
      · omega
    rw [countBelow_interval hrk (Nat.le_of_lt hk)] at hhi
    omega

private def gtToSsyt {n : Nat} (_hn : 1 ≤ n) {lam : Partition n} (G : GTPattern n lam) :
    SSYT n lam where
  entry := gtToSsytEntry G
  in_range r c hr hc := by
    unfold gtToSsytEntry
    simp only [hr, hc, and_self, ↓reduceIte]
    constructor
    · omega
    · have hle : countBelow n (fun k => decide (r ≤ k ∧ G.val k r ≤ c)) ≤
          countBelow n (fun k => decide (r ≤ k ∧ k < n - 1)) := by
        apply countBelow_mono
        intro k hk hpred
        simp only [decide_eq_true_eq] at hpred ⊢
        refine ⟨hpred.1, ?_⟩
        by_cases htop : k = n - 1
        · subst htop
          rw [G.top_eq r hr] at hpred
          omega
        · omega
      rw [countBelow_interval (Nat.le_sub_one_of_lt hr) (Nat.sub_le n 1)] at hle
      omega
  zero_outside r c h := by
    unfold gtToSsytEntry
    have hneg : ¬(r < n ∧ c < lam.part r) := by omega
    simp [hneg]
  row_weak r c hr hc := by
    have hc1 : c < lam.part r := Nat.lt_of_succ_lt hc
    unfold gtToSsytEntry
    simp only [hr, hc, hc1, and_self, ↓reduceIte]
    apply Nat.add_le_add_left
    apply countBelow_mono
    intro k _ hk
    simp only [decide_eq_true_eq] at hk ⊢
    exact ⟨hk.1, Nat.le_trans hk.2 (Nat.le_succ c)⟩
  col_strict r c hr hc := by
    have hcr : c < lam.part r := Nat.lt_of_lt_of_le hc (lam.antitone r (r + 1) (Nat.le_succ r) hr)
    unfold gtToSsytEntry
    simp only [hr, hc, hcr, Nat.lt_of_succ_lt hr, and_self, ↓reduceIte]
    have hle : countBelow n (fun k => decide (r ≤ k ∧ G.val k r ≤ c)) ≤
        countBelow n (fun k => decide (r + 1 ≤ k ∧ G.val k (r + 1) ≤ c)) := by
      apply countBelow_shift
      · intro k hk hpred
        simp only [decide_eq_true_eq] at hpred ⊢
        refine ⟨Nat.succ_le_succ hpred.1, ?_⟩
        exact Nat.le_trans (G.interlace_right k r hk hpred.1) hpred.2
      · right
        simp only [decide_eq_false_iff_not]
        intro hpred
        rw [G.top_eq r (Nat.lt_of_succ_lt hr)] at hpred
        omega
    omega

private def ssytToGt {n : Nat} {lam : Partition n} (T : SSYT n lam) : GTPattern n lam where
  val := ssytToGtVal T
  top_eq j hj := by
    unfold ssytToGtVal
    have h1 : n - 1 < n := by omega
    have h2 : j ≤ n - 1 := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub]
    apply countBelow_prefix (t := lam.part j) _ (Nat.le_refl _)
    · intro c hc
      simp only [decide_eq_true_eq]
      exact (T.in_range j c hj hc).2
    · intro c hc1 hc2
      omega
  interlace_left k j hk hjk := by
    unfold ssytToGtVal
    have hk1 : k < n := Nat.lt_of_succ_lt hk
    simp only [hk, hk1, hjk, Nat.le_succ_of_le hjk, and_self, ↓reduceIte]
    apply countBelow_mono
    intro c _ hc
    simp only [decide_eq_true_eq] at hc ⊢
    omega
  interlace_right k j hk hjk := by
    unfold ssytToGtVal
    have hk1 : k < n := Nat.lt_of_succ_lt hk
    have hj1 : j + 1 ≤ k + 1 := Nat.succ_le_succ hjk
    have hj1_n : j + 1 < n := by omega
    simp only [hk, hk1, hjk, hj1, and_self, ↓reduceIte]
    have hlam : lam.part (j + 1) ≤ lam.part j := lam.antitone j (j + 1) (Nat.le_succ j) hj1_n
    have hmono : countBelow (lam.part (j + 1)) (fun c => decide (T.entry (j + 1) c ≤ k + 1 + 1)) ≤
        countBelow (lam.part (j + 1)) (fun c => decide (T.entry j c ≤ k + 1)) := by
      apply countBelow_mono
      intro c hc hpred
      simp only [decide_eq_true_eq] at hpred ⊢
      have hstr := T.col_strict j c hj1_n hc
      omega
    exact Nat.le_trans hmono (countBelow_bound_le hlam _)
  zero_outside k j h := by
    unfold ssytToGtVal
    have hneg : ¬(k < n ∧ j ≤ k) := by omega
    simp [hneg]

/-! ### Part 4: Inverse proofs and weight preservation -/

private theorem ssytToGt_gtToSsyt {n : Nat} (hn : 1 ≤ n) {lam : Partition n} (G : GTPattern n lam) :
    ssytToGt (gtToSsyt hn G) = G := by
  apply gtPattern_ext
  intro k j
  show ssytToGtVal (gtToSsyt hn G) k j = G.val k j
  unfold ssytToGtVal
  by_cases hkj : k < n ∧ j ≤ k
  · simp only [hkj, and_self, ↓reduceIte]
    have hj : j < n := Nat.lt_of_le_of_lt hkj.2 hkj.1
    have hle : G.val k j ≤ lam.part j := gt_val_le_part G hkj.2 hkj.1
    apply countBelow_prefix (t := G.val k j) _ hle
    · intro c hc
      simp only [decide_eq_true_eq]
      exact (gtToSsytEntry_lt_iff G hj (Nat.lt_of_lt_of_le hc hle) hkj.1 hkj.2).mpr hc
    · intro c hc1 hc2
      simp only [decide_eq_false_iff_not]
      intro hle_e
      have hlt := (gtToSsytEntry_lt_iff G hj hc2 hkj.1 hkj.2).mp hle_e
      omega
  · have hneg : n ≤ k ∨ k < j := by omega
    simp [hkj, G.zero_outside k j hneg]

private theorem gtToSsyt_ssytToGt {n : Nat} (hn : 1 ≤ n) {lam : Partition n} (T : SSYT n lam) :
    gtToSsyt hn (ssytToGt T) = T := by
  apply ssyt_ext
  intro r c
  show gtToSsytEntry (ssytToGt T) r c = T.entry r c
  unfold gtToSsytEntry
  by_cases hrc : r < n ∧ c < lam.part r
  · simp only [hrc, and_self, ↓reduceIte]
    have hrange := T.in_range r c hrc.1 hrc.2
    have hge := ssyt_entry_ge_row T hrc.1 hrc.2
    have hcnt : countBelow n (fun k => decide (r ≤ k ∧ (ssytToGt T).val k r ≤ c)) =
        T.entry r c - 1 - r := by
      have hcongr : countBelow n (fun k => decide (r ≤ k ∧ (ssytToGt T).val k r ≤ c)) =
          countBelow n (fun k => decide (r ≤ k ∧ k < T.entry r c - 1)) := by
        apply countBelow_congr
        intro k hk
        by_cases hrk : r ≤ k
        · show decide (r ≤ k ∧ ssytToGtVal T k r ≤ c) =
              decide (r ≤ k ∧ k < T.entry r c - 1)
          unfold ssytToGtVal
          simp only [hk, hrk, and_self, ↓reduceIte, true_and, decide_eq_decide]
          constructor
          · intro hle
            by_contra hnot
            have hkge : T.entry r c ≤ k + 1 := by omega
            have hprefix : c + 1 ≤ countBelow (lam.part r) (fun c' => decide (T.entry r c' ≤ k + 1)) := by
              have h1 : countBelow (lam.part r) (fun c' => decide (0 ≤ c' ∧ c' < c + 1)) ≤
                  countBelow (lam.part r) (fun c' => decide (T.entry r c' ≤ k + 1)) := by
                apply countBelow_mono
                intro c' _ hc'
                simp only [decide_eq_true_eq] at hc' ⊢
                have hmono_c := ssyt_entry_mono_row T hrc.1 (by omega : c' ≤ c) hrc.2
                omega
              rw [countBelow_interval (Nat.zero_le (c + 1)) hrc.2] at h1
              omega
            omega
          · intro hklt
            have hupper : countBelow (lam.part r) (fun c' => decide (T.entry r c' ≤ k + 1)) ≤
                countBelow (lam.part r) (fun c' => decide (0 ≤ c' ∧ c' < c)) := by
              apply countBelow_mono
              intro c' hc' hpred
              simp only [decide_eq_true_eq] at hpred ⊢
              refine ⟨Nat.zero_le c', ?_⟩
              by_contra hnot
              have hmono_c := ssyt_entry_mono_row T hrc.1 (by omega : c ≤ c') hc'
              omega
            rw [countBelow_interval (Nat.zero_le c) (Nat.le_of_lt hrc.2)] at hupper
            omega
        · simp [hrk]
      rw [hcongr, countBelow_interval (by omega) (by omega)]
    rw [hcnt]
    omega
  · have hneg : n ≤ r ∨ lam.part r ≤ c := by omega
    simp [hrc, T.zero_outside r c hneg]

private theorem gtToSsyt_weight {n : Nat} (hn : 1 ≤ n) {lam : Partition n} (G : GTPattern n lam)
    (i : Nat) (hi : i < n) :
    ssytWeight (gtToSsyt hn G) i = gtWeight G i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold ssytWeight gtWeight
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    have h0 : sumNat m (fun r => countBelow (lam.part r) (fun c => decide ((gtToSsyt hn G).entry r c = 1))) =
        countBelow (lam.part 0) (fun c => decide ((gtToSsyt hn G).entry 0 c = 1)) := by
      rw [sumNat_split (Nat.zero_le m)]
      · rfl
      · intro r hr _
        apply countBelow_prefix (t := 0) _ (Nat.zero_le _)
        · intro _ hx; omega
        · intro c _ hc
          simp only [decide_eq_false_iff_not]
          have hge := ssyt_entry_ge_row (gtToSsyt hn G) (by omega) hc
          omega
    rw [h0]
    have hle0 : G.val 0 0 ≤ lam.part 0 := gt_val_le_part G (Nat.le_refl 0) hi
    apply countBelow_prefix (t := G.val 0 0) _ hle0
    · intro c hc
      simp only [decide_eq_true_eq]
      have h1 : gtToSsytEntry G 0 c ≤ 1 :=
        (gtToSsytEntry_lt_iff G hi (Nat.lt_of_lt_of_le hc hle0) hi (Nat.le_refl 0)).mpr hc
      have h2 := ssyt_entry_ge_row (gtToSsyt hn G) hi (Nat.lt_of_lt_of_le hc hle0)
      change gtToSsytEntry G 0 c ≥ 1 at h2
      change gtToSsytEntry G 0 c = 1
      omega
    · intro c hc1 hc2
      simp only [decide_eq_false_iff_not]
      intro heq
      change gtToSsytEntry G 0 c = 1 at heq
      have h1 := (gtToSsytEntry_lt_iff G hi hc2 hi (Nat.le_refl 0)).mp (by omega)
      omega
  · simp only [hi0, ↓reduceIte]
    have hsplit : sumNat m (fun r => countBelow (lam.part r) (fun c => decide ((gtToSsyt hn G).entry r c = i + 1))) =
        sumNat i (fun r => countBelow (lam.part r) (fun c => decide ((gtToSsyt hn G).entry r c = i + 1))) := by
      apply sumNat_split (by omega)
      intro r hr _
      apply countBelow_prefix (t := 0) _ (Nat.zero_le _)
      · intro _ hx; omega
      · intro c _ hc
        simp only [decide_eq_false_iff_not]
        have hge := ssyt_entry_ge_row (gtToSsyt hn G) (by omega) hc
        omega
    rw [hsplit]
    have hrow : ∀ r, r ≤ i →
        countBelow (lam.part r) (fun c => decide ((gtToSsyt hn G).entry r c = i + 1)) =
        G.val i r - G.val (i - 1) r := by
      intro r hr
      have hrn : r < m + 1 := by omega
      have hle_i : G.val i r ≤ lam.part r := gt_val_le_part G hr hi
      by_cases hri : r = i
      · subst hri
        have hzo : G.val (r - 1) r = 0 := G.zero_outside (r - 1) r (Or.inr (by omega))
        rw [hzo, Nat.sub_zero]
        apply countBelow_prefix (t := G.val r r) _ hle_i
        · intro c hc
          simp only [decide_eq_true_eq]
          have h1 := (gtToSsytEntry_lt_iff G hrn (Nat.lt_of_lt_of_le hc hle_i) hi (Nat.le_refl r)).mpr hc
          have h2 := ssyt_entry_ge_row (gtToSsyt hn G) hrn (Nat.lt_of_lt_of_le hc hle_i)
          change gtToSsytEntry G r c ≥ r + 1 at h2
          change gtToSsytEntry G r c = r + 1
          omega
        · intro c hc1 hc2
          simp only [decide_eq_false_iff_not]
          intro heq
          change gtToSsytEntry G r c = r + 1 at heq
          have h1 := (gtToSsytEntry_lt_iff G hrn hc2 hi (Nat.le_refl r)).mp (by omega)
          omega
      · have hri_lt : r ≤ i - 1 := by omega
        have hcongr : countBelow (lam.part r) (fun c => decide ((gtToSsyt hn G).entry r c = i + 1)) =
            countBelow (lam.part r) (fun c =>
              decide ((gtToSsyt hn G).entry r c ≤ i + 1) && !decide ((gtToSsyt hn G).entry r c ≤ i)) := by
          apply countBelow_congr
          intro c _
          by_cases h1 : (gtToSsyt hn G).entry r c ≤ i + 1 <;>
          by_cases h2 : (gtToSsyt hn G).entry r c ≤ i <;> simp [h1, h2] <;> omega
        rw [hcongr, countBelow_eq_diff]
        · have hc1 : countBelow (lam.part r) (fun c => decide ((gtToSsyt hn G).entry r c ≤ i + 1)) = G.val i r := by
            apply countBelow_prefix (t := G.val i r) _ hle_i
            · intro c hc
              simp only [decide_eq_true_eq]
              exact (gtToSsytEntry_lt_iff G hrn (Nat.lt_of_lt_of_le hc hle_i) hi hr).mpr hc
            · intro c hc1 hc2
              simp only [decide_eq_false_iff_not]
              intro hle_e
              have hlt := (gtToSsytEntry_lt_iff G hrn hc2 hi hr).mp hle_e
              omega
          have hle_im1 : G.val (i - 1) r ≤ lam.part r := gt_val_le_part G hri_lt (by omega)
          have hc2 : countBelow (lam.part r) (fun c => decide ((gtToSsyt hn G).entry r c ≤ i)) = G.val (i - 1) r := by
            have hi_eq : (i - 1) + 1 = i := by omega
            apply countBelow_prefix (t := G.val (i - 1) r) _ hle_im1
            · intro c hc
              simp only [decide_eq_true_eq]
              rw [← hi_eq]
              exact (gtToSsytEntry_lt_iff G hrn (Nat.lt_of_lt_of_le hc hle_im1) (by omega) hri_lt).mpr hc
            · intro c hc1 hc2
              simp only [decide_eq_false_iff_not]
              intro hle_e
              rw [← hi_eq] at hle_e
              have hlt := (gtToSsytEntry_lt_iff G hrn hc2 (by omega) hri_lt).mp hle_e
              omega
          rw [hc1, hc2]
        · intro c _ hc
          simp only [decide_eq_true_eq] at hc ⊢
          omega
    rw [sumNat_congr hrow, sumNat_sub]
    · have hsplit2 : sumNat i (fun r => G.val (i - 1) r) = sumNat (i - 1) (fun r => G.val (i - 1) r) := by
        apply sumNat_split (by omega)
        intro r hr _
        exact G.zero_outside (i - 1) r (Or.inr (by omega))
      rw [hsplit2]
    · intro r hr
      by_cases hri : r = i
      · subst hri
        rw [G.zero_outside (r - 1) r (Or.inr (by omega))]
        exact Nat.zero_le _
      · have hi_eq : (i - 1) + 1 = i := by omega
        have := G.interlace_left (i - 1) r (by omega) (by omega)
        rwa [hi_eq] at this

end OMA.P_mo_268585

theorem OMA.solution : type_of% @OMA.S_mo_268585.main := by
  refine ⟨?_, ?_⟩
  · intro n hn lam
    refine ⟨OMA.P_mo_268585.gtToSsyt hn, OMA.P_mo_268585.ssytToGt, ?_, ?_, ?_, ?_, ?_⟩
    · intro G r c; rfl
    · intro T k j; rfl
    · intro G; exact OMA.P_mo_268585.ssytToGt_gtToSsyt hn G
    · intro T; exact OMA.P_mo_268585.gtToSsyt_ssytToGt hn T
    · intro G i hi; exact OMA.P_mo_268585.gtToSsyt_weight hn G i hi
  · refine ⟨rfl, rfl, rfl, by decide, ?_⟩
    intro c hc
    have h1 := congrArg OMA.S_mo_268585.Weight111Vec.c1 hc
    have h2 := congrArg OMA.S_mo_268585.Weight111Vec.c2 hc
    simp [OMA.S_mo_268585.gl2CasimirAction, OMA.S_mo_268585.ssytVec1,
      OMA.S_mo_268585.Weight111Vec.smul] at h1 h2
