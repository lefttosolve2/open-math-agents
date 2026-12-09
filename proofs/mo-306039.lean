import OMAStatements.S_mo_306039

open OMA.S_mo_306039

private theorem int_abs_bounds (a : Int) : -(a.natAbs : Int) ≤ a ∧ a ≤ (a.natAbs : Int) := by
  cases a with
  | ofNat n => change -(n : Int) ≤ (n : Int) ∧ (n : Int) ≤ (n : Int); omega
  | negSucc n => change -((n + 1 : Nat) : Int) ≤ Int.negSucc n ∧ Int.negSucc n ≤ ((n + 1 : Nat) : Int); omega
private theorem natAbs_le_of_bounds {a : Int} {m : Nat} (h1 : -(m : Int) ≤ a) (h2 : a ≤ (m : Int)) : a.natAbs ≤ m := by
  cases a with | ofNat n => change (n : Int) ≤ (m : Int) at h2; change n ≤ m; omega | negSucc n => change n + 1 ≤ m; omega
private theorem bool_step {a1 a2 b1 b2 : Bool} (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) :
    (a1 = a2 → b1 = b2) ∧ (a1 ≠ a2 → b1 ≠ b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all
private theorem bool_not_ne {a b : Bool} (h : a ≠ b) : (!a) ≠ (!b) := by
  cases a <;> cases b <;> simp_all
private theorem adj_ne {n : Nat} {P : List (Fin n × Fin n)} {c : Fin n → Bool}
    (hc : ProperColoring P c) {u v : Fin n} (h : Adj P u v) : c u ≠ c v := by
  cases h with | inl h1 => exact hc (u, v) h1 | inr h2 => exact fun heq => hc (v, u) h2 heq.symm
private theorem path_agree_or_flip {n : Nat} {P : List (Fin n × Fin n)}
    {c₁ c₂ : Fin n → Bool} (h₁ : ProperColoring P c₁) (h₂ : ProperColoring P c₂)
    {u v : Fin n} (hp : Path P u v) : (c₁ u = c₂ u → c₁ v = c₂ v) ∧ (c₁ u ≠ c₂ u → c₁ v = !c₂ v) := by
  induction hp with
  | refl a => exact ⟨id, fun h => by cases h1 : c₁ a <;> cases h2 : c₂ a <;> simp_all⟩
  | step hadj _ ih =>
    have hs := bool_step (adj_ne h₁ hadj) (adj_ne h₂ hadj)
    exact ⟨fun h => ih.1 (hs.1 h), fun h => ih.2 (hs.2 h)⟩
private theorem countList_append {n : Nat} (l₁ l₂ : List (Fin n)) (c : Fin n → Bool) :
    countList (l₁ ++ l₂) c = countList l₁ c + countList l₂ c := by
  induction l₁ with | nil => simp [countList] | cons x xs ih => simp [countList, ih, Nat.add_assoc]
private theorem signedSumList_append {n : Nat} (w : Fin n → Int) (l₁ l₂ : List (Fin n)) (c : Fin n → Bool) :
    signedSumList w (l₁ ++ l₂) c = signedSumList w l₁ c + signedSumList w l₂ c := by
  induction l₁ with | nil => simp [signedSumList] | cons x xs ih => simp [signedSumList, ih, Int.add_assoc]
private theorem absSumList_append {n : Nat} (w : Fin n → Int) (l₁ l₂ : List (Fin n)) :
    absSumList w (l₁ ++ l₂) = absSumList w l₁ + absSumList w l₂ := by
  induction l₁ with | nil => simp [absSumList] | cons x xs ih => simp [absSumList, ih, Nat.add_assoc]
private theorem sumList_sub_compl {n : Nat} (w : Fin n → Int) (l : List (Fin n)) (c : Fin n → Bool) :
    sumList w l c - sumList w l (fun v => !c v) = signedSumList w l c := by
  induction l with | nil => simp [sumList, signedSumList] | cons x xs ih => dsimp [sumList, signedSumList]; cases Bool.eq_false_or_eq_true (c x) with | inl h => simp [h]; omega | inr h => simp [h]; omega
private theorem signedSumList_not {n : Nat} (w : Fin n → Int) (l : List (Fin n)) (c : Fin n → Bool) :
    signedSumList w l (fun v => !c v) = -signedSumList w l c := by
  induction l with | nil => simp [signedSumList] | cons x xs ih => dsimp [signedSumList]; cases Bool.eq_false_or_eq_true (c x) with | inl h => simp [h]; omega | inr h => simp [h]; omega
private theorem countList_congr {n : Nat} {l : List (Fin n)} {c₁ c₂ : Fin n → Bool}
    (h : ∀ v ∈ l, c₁ v = c₂ v) : countList l c₁ = countList l c₂ := by
  induction l with | nil => rfl | cons x xs ih => dsimp [countList]; rw [h x (List.Mem.head _), ih (fun v hv => h v (List.Mem.tail _ hv))]
private theorem signedSumList_congr {n : Nat} (w : Fin n → Int) {l : List (Fin n)} {c₁ c₂ : Fin n → Bool}
    (h : ∀ v ∈ l, c₁ v = c₂ v) : signedSumList w l c₁ = signedSumList w l c₂ := by
  induction l with | nil => rfl | cons x xs ih => dsimp [signedSumList]; rw [h x (List.Mem.head _), ih (fun v hv => h v (List.Mem.tail _ hv))]
private theorem countList_perm {n : Nat} {l₁ l₂ : List (Fin n)} {c : Fin n → Bool} (h : List.Perm l₁ l₂) :
    countList l₁ c = countList l₂ c := by
  induction h with | nil => rfl | cons _ _ ih => dsimp [countList]; omega | swap _ _ _ => dsimp [countList]; omega | trans _ _ ih1 ih2 => omega
private theorem signedSumList_perm {n : Nat} (w : Fin n → Int) {l₁ l₂ : List (Fin n)} {c : Fin n → Bool} (h : List.Perm l₁ l₂) :
    signedSumList w l₁ c = signedSumList w l₂ c := by
  induction h with | nil => rfl | cons _ _ ih => dsimp [signedSumList]; omega | swap _ _ _ => dsimp [signedSumList]; omega | trans _ _ ih1 ih2 => omega
private theorem absSumList_perm {n : Nat} (w : Fin n → Int) {l₁ l₂ : List (Fin n)} (h : List.Perm l₁ l₂) :
    absSumList w l₁ = absSumList w l₂ := by
  induction h with | nil => rfl | cons _ _ ih => dsimp [absSumList]; omega | swap _ _ _ => dsimp [absSumList]; omega | trans _ _ ih1 ih2 => omega
private theorem countList_le_length {n : Nat} (l : List (Fin n)) (c : Fin n → Bool) : countList l c ≤ l.length := by
  induction l with | nil => simp [countList] | cons x xs ih => dsimp [countList, List.length]; cases c x <;> dsimp <;> omega
private theorem signedSumList_bounds {n : Nat} (w : Fin n → Int) (l : List (Fin n)) (c : Fin n → Bool) :
    -(absSumList w l : Int) ≤ signedSumList w l c ∧ signedSumList w l c ≤ (absSumList w l : Int) := by
  induction l with | nil => simp [absSumList, signedSumList] | cons x xs ih => have hb := int_abs_bounds (w x); dsimp [absSumList, signedSumList]; cases c x <;> dsimp <;> omega
private theorem absSumList_le_length_mul_max {n : Nat} (w : Fin n → Int) (l : List (Fin n)) :
    absSumList w l ≤ l.length * maxAbsList w l := by
  induction l with
  | nil => simp [absSumList]
  | cons x xs ih =>
    dsimp [absSumList, maxAbsList, List.length]
    have h1 := Nat.le_max_left (w x).natAbs (maxAbsList w xs)
    have h2 := Nat.mul_le_mul_left xs.length (Nat.le_max_right (w x).natAbs (maxAbsList w xs))
    have h3 : (xs.length + 1) * max (w x).natAbs (maxAbsList w xs) = xs.length * max (w x).natAbs (maxAbsList w xs) + max (w x).natAbs (maxAbsList w xs) := Nat.succ_mul _ _; omega
private theorem mem_flatten_exists {α : Type} {x : α} : ∀ {ls : List (List α)}, x ∈ ls.flatten → ∃ l ∈ ls, x ∈ l
  | [], h => by simp at h
  | l :: ls, h => by
    dsimp [List.flatten] at h; rw [List.mem_append] at h
    cases h with
    | inl hl => exact ⟨l, List.Mem.head _, hl⟩
    | inr hls => cases mem_flatten_exists hls with | intro l' hl' => exact ⟨l', List.Mem.tail _ hl'.1, hl'.2⟩

private def orientColor {n : Nat} (ref : Fin n → Bool) : List (List (Fin n)) → List Bool → Fin n → Bool
  | C :: cs, b :: bs, v => if v ∈ C then (if b then !ref v else ref v) else orientColor ref cs bs v
  | _, _, v => ref v
private theorem orientColor_proper {n : Nat} {P : List (Fin n × Fin n)} {ref : Fin n → Bool}
    (href : ProperColoring P ref) :
    ∀ (comps : List (List (Fin n))) (flips : List Bool), flips.length = comps.length →
      (∀ C ∈ comps, ∀ u v, Adj P u v → u ∈ C → v ∈ C) →
      ∀ e ∈ P, e.1 ∈ comps.flatten → orientColor ref comps flips e.1 ≠ orientColor ref comps flips e.2
  | [], [], _, _, _, _, he => by simp at he
  | [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | C :: cs, b :: bs, hlen, hclosed, e, heP, hmem => by
    have hC := hclosed C (List.Mem.head _)
    by_cases h1 : e.1 ∈ C
    · have h2 : e.2 ∈ C := hC e.1 e.2 (Or.inl heP) h1
      dsimp [orientColor]; simp only [if_pos h1, if_pos h2]
      cases b <;> dsimp
      · exact href e heP
      · exact bool_not_ne (href e heP)
    · have h2 : e.2 ∉ C := fun hv => h1 (hC e.2 e.1 (Or.inr heP) hv)
      dsimp [orientColor]; simp only [if_neg h1, if_neg h2]
      dsimp [List.flatten] at hmem; rw [List.mem_append] at hmem
      cases hmem with
      | inl hc => exact False.elim (h1 hc)
      | inr hcs =>
        exact orientColor_proper href cs bs (by simp at hlen; exact hlen)
          (fun C' hC' => hclosed C' (List.Mem.tail _ hC')) e heP hcs

private theorem dpReach_sound {N : Nat} (w : Fin (2 * N) → Int) (ref : Fin (2 * N) → Bool) :
    ∀ (comps : List (List (Fin (2 * N)))) (k : Nat) (s : Int),
      List.Pairwise (fun C₁ C₂ => ∀ v, v ∈ C₁ → v ∉ C₂) comps →
      dpReach (compSummaries w ref comps) k s = true →
      ∃ flips : List Bool, flips.length = comps.length ∧
        countList comps.flatten (orientColor ref comps flips) = k ∧
        signedSumList w comps.flatten (orientColor ref comps flips) = s
  | [], k, s, _, hdp => by
    simp only [compSummaries, List.map_nil, dpReach, decide_eq_true_eq] at hdp
    exact ⟨[], rfl, by simp [countList, hdp.1], by simp [signedSumList, hdp.2]⟩
  | C :: cs, k, s, hdisj, hdp => by
    cases hdisj with
    | cons hhead htail =>
      have hnotC : ∀ v ∈ cs.flatten, v ∉ C := fun v hv hvC => by
        cases mem_flatten_exists hv with | intro C' hC' => exact hhead C' hC'.1 v hvC hC'.2
      simp only [compSummaries, List.map_cons, dpReach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdp
      cases hdp with
      | inl hL =>
        cases dpReach_sound w ref cs (k - (compSummary w ref C).cardL) (s - (compSummary w ref C).diff) htail hL.2 with
        | intro bs hbs =>
          refine ⟨false :: bs, by simp [hbs.1], ?_, ?_⟩
          · dsimp [List.flatten]
            have h1 := countList_congr (l := C) (c₁ := orientColor ref (C :: cs) (false :: bs)) (c₂ := ref) (fun v hv => by simp [orientColor, if_pos hv])
            have h2 := countList_congr (l := cs.flatten) (c₁ := orientColor ref (C :: cs) (false :: bs)) (c₂ := orientColor ref cs bs) (fun v hv => by simp [orientColor, if_neg (hnotC v hv)])
            rw [countList_append, h1, h2, hbs.2.1]; dsimp [compSummary] at hL ⊢; omega
          · dsimp [List.flatten]
            have h1 := signedSumList_congr w (l := C) (c₁ := orientColor ref (C :: cs) (false :: bs)) (c₂ := ref) (fun v hv => by simp [orientColor, if_pos hv])
            have h2 := signedSumList_congr w (l := cs.flatten) (c₁ := orientColor ref (C :: cs) (false :: bs)) (c₂ := orientColor ref cs bs) (fun v hv => by simp [orientColor, if_neg (hnotC v hv)])
            rw [signedSumList_append, h1, h2, hbs.2.2]; dsimp [compSummary] at hL ⊢; omega
      | inr hR =>
        cases dpReach_sound w ref cs (k - (compSummary w ref C).cardR) (s + (compSummary w ref C).diff) htail hR.2 with
        | intro bs hbs =>
          refine ⟨true :: bs, by simp [hbs.1], ?_, ?_⟩
          · dsimp [List.flatten]
            have h1 := countList_congr (l := C) (c₁ := orientColor ref (C :: cs) (true :: bs)) (c₂ := fun v => !ref v) (fun v hv => by simp [orientColor, if_pos hv])
            have h2 := countList_congr (l := cs.flatten) (c₁ := orientColor ref (C :: cs) (true :: bs)) (c₂ := orientColor ref cs bs) (fun v hv => by simp [orientColor, if_neg (hnotC v hv)])
            rw [countList_append, h1, h2, hbs.2.1]; dsimp [compSummary] at hR ⊢; omega
          · dsimp [List.flatten]
            have h1 := signedSumList_congr w (l := C) (c₁ := orientColor ref (C :: cs) (true :: bs)) (c₂ := fun v => !ref v) (fun v hv => by simp [orientColor, if_pos hv])
            have h2 := signedSumList_congr w (l := cs.flatten) (c₁ := orientColor ref (C :: cs) (true :: bs)) (c₂ := orientColor ref cs bs) (fun v hv => by simp [orientColor, if_neg (hnotC v hv)])
            rw [signedSumList_append, h1, h2, signedSumList_not, hbs.2.2]; dsimp [compSummary] at hR ⊢; omega

private theorem dpReach_complete {N : Nat} (w : Fin (2 * N) → Int)
    {P : List (Fin (2 * N) × Fin (2 * N))} {ref A : Fin (2 * N) → Bool}
    (href : ProperColoring P ref) (hA : ProperColoring P A) :
    ∀ (comps : List (List (Fin (2 * N)))), (∀ C ∈ comps, ∀ u ∈ C, ∀ v ∈ C, Path P u v) →
      dpReach (compSummaries w ref comps) (countList comps.flatten A) (signedSumList w comps.flatten A) = true
  | [], _ => by simp [compSummaries, dpReach, countList, signedSumList]
  | C :: cs, hconn => by
    have ih := dpReach_complete w href hA cs (fun C' hC' => hconn C' (List.Mem.tail _ hC'))
    simp only [compSummaries, List.map_cons, dpReach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    dsimp [List.flatten]; rw [countList_append, signedSumList_append]
    cases C with
    | nil => dsimp only [compSummaries] at ih; left; simp [compSummary, countList, signedSumList]; exact ih
    | cons u us =>
      have hC := hconn (u :: us) (List.Mem.head _)
      by_cases heq : A u = ref u
      · left
        have ha : ∀ v ∈ u :: us, A v = ref v := fun v hv => (path_agree_or_flip hA href (hC u (List.Mem.head _) v hv)).1 heq
        rw [countList_congr ha, signedSumList_congr w ha]; dsimp [compSummary]; refine ⟨Nat.le_add_right _ _, ?_⟩
        have hk : countList (u :: us) ref + countList cs.flatten A - countList (u :: us) ref = countList cs.flatten A := by omega
        have hd : signedSumList w (u :: us) ref + signedSumList w cs.flatten A - signedSumList w (u :: us) ref = signedSumList w cs.flatten A := by omega
        rw [hk, hd]; exact ih
      · right
        have hf : ∀ v ∈ u :: us, A v = !ref v := fun v hv => (path_agree_or_flip hA href (hC u (List.Mem.head _) v hv)).2 heq
        rw [countList_congr hf, signedSumList_congr w hf, signedSumList_not]; dsimp [compSummary]; refine ⟨Nat.le_add_right _ _, ?_⟩
        have hk : countList (u :: us) (fun v => !ref v) + countList cs.flatten A - countList (u :: us) (fun v => !ref v) = countList cs.flatten A := by omega
        have hd : -signedSumList w (u :: us) ref + signedSumList w cs.flatten A + signedSumList w (u :: us) ref = signedSumList w cs.flatten A := by omega
        rw [hk, hd]; exact ih

private def sumMaxCard : List CompSummary → Nat | [] => 0 | c :: cs => max c.cardL c.cardR + sumMaxCard cs
private def sumAbsDiff : List CompSummary → Nat | [] => 0 | c :: cs => c.diff.natAbs + sumAbsDiff cs

private theorem dpReach_bounds : ∀ (cs : List CompSummary) (k : Nat) (s : Int), dpReach cs k s = true →
    k ≤ sumMaxCard cs ∧ -(sumAbsDiff cs : Int) ≤ s ∧ s ≤ (sumAbsDiff cs : Int)
  | [], k, s, h => by simp only [dpReach, decide_eq_true_eq] at h; dsimp [sumMaxCard, sumAbsDiff]; omega
  | c :: cs, k, s, h => by
    simp only [dpReach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := int_abs_bounds c.diff; dsimp [sumMaxCard, sumAbsDiff]
    cases h with
    | inl hL => have ih := dpReach_bounds cs (k - c.cardL) (s - c.diff) hL.2; have hm := Nat.le_max_left c.cardL c.cardR; omega
    | inr hR => have ih := dpReach_bounds cs (k - c.cardR) (s + c.diff) hR.2; have hm := Nat.le_max_right c.cardL c.cardR; omega
private theorem sumMaxCard_compSummaries {N : Nat} (w : Fin (2 * N) → Int) (ref : Fin (2 * N) → Bool) :
    ∀ (comps : List (List (Fin (2 * N)))), sumMaxCard (compSummaries w ref comps) ≤ comps.flatten.length
  | [] => by simp [compSummaries, sumMaxCard]
  | C :: cs => by
    have ih := sumMaxCard_compSummaries w ref cs
    have hM := Nat.max_le.mpr ⟨countList_le_length C ref, countList_le_length C (fun v => !ref v)⟩
    dsimp [compSummaries, List.map, sumMaxCard, compSummary, List.flatten] at ih ⊢; rw [List.length_append]; omega
private theorem sumAbsDiff_compSummaries {N : Nat} (w : Fin (2 * N) → Int) (ref : Fin (2 * N) → Bool) :
    ∀ (comps : List (List (Fin (2 * N)))), sumAbsDiff (compSummaries w ref comps) ≤ absSumList w comps.flatten
  | [] => by simp [compSummaries, sumAbsDiff, absSumList]
  | C :: cs => by
    have ih := sumAbsDiff_compSummaries w ref cs
    have hb := signedSumList_bounds w C ref; have ha := natAbs_le_of_bounds hb.1 hb.2
    dsimp [compSummaries, List.map, sumAbsDiff, compSummary, List.flatten] at ih ⊢; rw [absSumList_append]; omega
private theorem sumMaxCard_drop_le : ∀ (cs : List CompSummary) (i : Nat), sumMaxCard (cs.drop i) ≤ sumMaxCard cs
  | [], _ => by simp [sumMaxCard] | _ :: _, 0 => Nat.le_refl _
  | _ :: cs, i + 1 => by have h := sumMaxCard_drop_le cs i; dsimp [List.drop, sumMaxCard]; omega
private theorem sumAbsDiff_drop_le : ∀ (cs : List CompSummary) (i : Nat), sumAbsDiff (cs.drop i) ≤ sumAbsDiff cs
  | [], _ => by simp [sumAbsDiff] | _ :: _, 0 => Nat.le_refl _
  | _ :: cs, i + 1 => by have h := sumAbsDiff_drop_le cs i; dsimp [List.drop, sumAbsDiff]; omega
private theorem compSummaries_drop {N : Nat} (w : Fin (2 * N) → Int) (ref : Fin (2 * N) → Bool) :
    ∀ (comps : List (List (Fin (2 * N)))) (i : Nat), compSummaries w ref (comps.drop i) = (compSummaries w ref comps).drop i
  | [], _ => by simp [compSummaries] | _ :: _, 0 => rfl | _ :: cs, i + 1 => compSummaries_drop w ref cs i

theorem OMA.solution : type_of% @OMA.S_mo_306039.main := by
  refine ⟨?_, ?_⟩
  · intro N w P hnb hex; cases hex with | intro A hA => exact hnb ⟨A, hA.2.2⟩
  · intro N w P D ref href
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hdp
        cases dpReach_sound w ref D.comps N 0 D.disjoint hdp with
        | intro flips hf =>
          refine ⟨orientColor ref D.comps flips, ?_, ?_, ?_⟩
          · rw [← countList_perm D.perm]; exact hf.2.1
          · have hsub := sumList_sub_compl w (List.finRange (2 * N)) (orientColor ref D.comps flips)
            rw [← signedSumList_perm w D.perm, hf.2.2] at hsub; omega
          · intro e heP; exact orientColor_proper href D.comps flips hf.1 D.closed e heP (D.perm.mem_iff.mpr (List.mem_finRange e.1))
      · intro hex
        cases hex with
        | intro A hA =>
          have hc : countList D.comps.flatten A = N := by rw [countList_perm D.perm]; exact hA.1
          have hs : signedSumList w D.comps.flatten A = 0 := by rw [signedSumList_perm w D.perm, ← sumList_sub_compl]; have heq := hA.2.1; omega
          have hcomp := dpReach_complete w href hA.2.2 D.comps D.connected; rw [hc, hs] at hcomp; exact hcomp
    · intro i k s hdp
      rw [compSummaries_drop] at hdp
      have hb := dpReach_bounds ((compSummaries w ref D.comps).drop i) k s hdp
      have h1 := sumMaxCard_drop_le (compSummaries w ref D.comps) i; have h2 := sumMaxCard_compSummaries w ref D.comps
      have hlen : D.comps.flatten.length = 2 * N := by rw [D.perm.length_eq, List.length_finRange]
      have h3 := sumAbsDiff_drop_le (compSummaries w ref D.comps) i; have h4 := sumAbsDiff_compSummaries w ref D.comps
      have h5 : absSumList w D.comps.flatten = totalAbsWeight w := absSumList_perm w D.perm; omega
    · have hw : totalAbsWeight w ≤ 2 * N * maxAbsWeight w := by
        have h := absSumList_le_length_mul_max w (List.finRange (2 * N)); rw [List.length_finRange] at h; exact h
      have h2 : 2 * (2 * N * maxAbsWeight w) = 4 * N * maxAbsWeight w := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left (2 * N + 1) (by omega)
