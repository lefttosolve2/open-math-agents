import OMAReductions.R_mo_506584_R3

/-! Greene’s theorem for the cover statistic in the Kostka reduction.
The row-insertion and Knuth-equivalence arguments are from the merged parent proof. -/

namespace CoverTransport

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L20-L21 (via LTS Wiki)
private def isCover {n r : ℕ} (word : Fin n → ℕ) (mark : Fin n → Option (Fin r)) : Prop :=
  ∀ i j color, i < j → mark i = some color → mark j = some color → word i ≤ word j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L23-L24 (via LTS Wiki)
private def selected {n r : ℕ} (mark : Fin n → Option (Fin r)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (mark i).isSome = true

end CoverTransport

/-! A local patch to a word can reconnect the prefixes and suffixes of a cover. -/

namespace KnuthCover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3719-L3719 (via LTS Wiki)
private def inside {n : ℕ} (a b : ℕ) (i : Fin n) : Prop := a ≤ i.val ∧ i.val < b

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3721-L3768 (via LTS Wiki)
private theorem patch_cover {n r a b : ℕ} {old new : Fin n → ℕ}
    {before after : Fin n → Option (Fin r)} {left right : Fin r → Fin r}
    (hbefore : CoverTransport.isCover old before)
    (hvalues : ∀ i, ¬inside a b i → new i = old i)
    (hleft : ∀ i c, i.val < a → after i = some c → before i = some (left c))
    (hright : ∀ i c, b ≤ i.val → after i = some c → before i = some (right c))
    (hlower : ∀ i c, inside a b i → after i = some c →
      ∃ p, inside a b p ∧ before p = some (left c) ∧ old p ≤ new i)
    (hupper : ∀ i c, inside a b i → after i = some c →
      ∃ p, inside a b p ∧ before p = some (right c) ∧ new i ≤ old p)
    (hconnect : ∀ c, left c = right c ∨ ∃ i, inside a b i ∧ after i = some c)
    (hmiddle : ∀ i j c, inside a b i → inside a b j → i < j →
      after i = some c → after j = some c → new i ≤ new j) :
    CoverTransport.isCover new after := by
  intro i j c hij hi hj
  have ho : i.val < j.val := hij
  by_cases hjleft : j.val < a
  · have hileft : i.val < a := by omega
    rw [hvalues i (fun h => by have := h.1; omega), hvalues j (fun h => by have := h.1; omega)]
    exact hbefore i j _ hij (hleft i c hileft hi) (hleft j c hjleft hj)
  by_cases hiright : b ≤ i.val
  · have hjright : b ≤ j.val := by omega
    rw [hvalues i (fun h => by have := h.2; omega), hvalues j (fun h => by have := h.2; omega)]
    exact hbefore i j _ hij (hright i c hiright hi) (hright j c hjright hj)
  by_cases hileft : i.val < a
  · have hiold := hleft i c hileft hi
    rw [hvalues i (fun h => by have := h.1; omega)]
    by_cases hjright : b ≤ j.val
    · have hjold := hright j c hjright hj
      rw [hvalues j (fun h => by have := h.2; omega)]
      rcases hconnect c with hc | ⟨k, hk, hkc⟩
      · exact hbefore i j _ hij hiold (hc.symm ▸ hjold)
      · obtain ⟨p, hp, hpc, hpk⟩ := hlower k c hk hkc
        obtain ⟨q, hq, hqc, hkq⟩ := hupper k c hk hkc
        have hip : i < p := by change i.val < p.val; have := hp.1; omega
        have hqj : q < j := by change q.val < j.val; have := hq.2; omega
        exact (hbefore i p _ hip hiold hpc).trans (hpk.trans (hkq.trans (hbefore q j _ hqj hqc hjold)))
    · have hjmid : inside a b j := ⟨by omega, by omega⟩
      obtain ⟨p, hp, hpc, hpj⟩ := hlower j c hjmid hj
      have hip : i < p := by change i.val < p.val; have := hp.1; omega
      exact (hbefore i p _ hip hiold hpc).trans hpj
  have himid : inside a b i := ⟨by omega, by omega⟩
  by_cases hjright : b ≤ j.val
  · obtain ⟨p, hp, hpc, hip⟩ := hupper i c himid hi
    have hpj : p < j := by change p.val < j.val; have := hp.2; omega
    rw [hvalues j (fun h => by have := h.2; omega)]
    exact hip.trans (hbefore p j _ hpj hpc (hright j c hjright hj))
  exact hmiddle i j c himid ⟨by omega, by omega⟩ hij hi hj

open CoverTransport (isCover selected)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3772-L3783 (via LTS Wiki)
private theorem selected_reindex {n r : ℕ} (before after : Fin n → Option (Fin r))
    (e : Equiv.Perm (Fin n)) (h : ∀ i, (after i).isSome = (before (e i)).isSome) :
    (selected after).card = (selected before).card := by
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and, ← h i] using hi
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa only [h, e.apply_symm_apply] using hj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3785-L3817 (via LTS Wiki)
private theorem adjacent_swap_inversion {n : ℕ} (a b : Fin n) (hab : b.val = a.val + 1)
    {i j : Fin n} (hij : i < j) :
    Equiv.swap a b i < Equiv.swap a b j ∨ i = a ∧ j = b := by
  change i.val < j.val at hij
  change (Equiv.swap a b i).val < (Equiv.swap a b j).val ∨ i = a ∧ j = b
  by_cases hi₁ : i = a
  · subst i
    by_cases hj₂ : j = b
    · exact Or.inr ⟨rfl, hj₂⟩
    · have hj₁ : j ≠ a := fun h => by subst j; omega
      have hjval : j.val ≠ b.val := fun h => hj₂ (Fin.ext h)
      left
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]
      omega
  by_cases hi₂ : i = b
  · subst i
    have hj₁ : j ≠ a := fun h => by subst j; omega
    have hj₂ : j ≠ b := fun h => by subst j; omega
    left
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]
    omega
  left
  rw [Equiv.swap_apply_of_ne_of_ne hi₁ hi₂]
  by_cases hj₁ : j = a
  · subst j
    rw [Equiv.swap_apply_left]
    omega
  by_cases hj₂ : j = b
  · subst j
    have hival : i.val ≠ a.val := fun h => hi₁ (Fin.ext h)
    rw [Equiv.swap_apply_right]
    omega
  rwa [Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3819-L3827 (via LTS Wiki)
private theorem swap_cover {n r : ℕ} {w : Fin n → ℕ} {mark : Fin n → Option (Fin r)}
    (hw : isCover w mark) (a b : Fin n) (hab : b.val = a.val + 1)
    (hcross : ∀ c, mark b = some c → mark a = some c → w b ≤ w a) :
    isCover (fun i => w (Equiv.swap a b i)) (fun i => mark (Equiv.swap a b i)) := by
  intro i j c hij hi hj
  rcases adjacent_swap_inversion a b hab hij with ordered | ⟨rfl, rfl⟩
  · exact hw _ _ c ordered hi hj
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hi hj ⊢
    exact hcross c hi hj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3829-L3834 (via LTS Wiki)
structure Triple (n : ℕ) where
  first : Fin n
  second : Fin n
  third : Fin n
  secondNext : second.val = first.val + 1
  thirdNext : third.val = second.val + 1

namespace Triple

variable {n r : ℕ} (T : Triple n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3840-L3843 (via LTS Wiki)
private theorem first_lt_second : T.first < T.second := by
  change T.first.val < T.second.val
  have := T.secondNext
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3845-L3848 (via LTS Wiki)
private theorem second_lt_third : T.second < T.third := by
  change T.second.val < T.third.val
  have := T.thirdNext
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3850-L3850 (via LTS Wiki)
private def window (i : Fin n) : Prop := inside T.first.val (T.third.val + 1) i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3852-L3856 (via LTS Wiki)
private theorem first_inside : T.window T.first := by
  change T.first.val ≤ T.first.val ∧ T.first.val < T.third.val + 1
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3858-L3862 (via LTS Wiki)
private theorem second_inside : T.window T.second := by
  change T.first.val ≤ T.second.val ∧ T.second.val < T.third.val + 1
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3864-L3868 (via LTS Wiki)
private theorem third_inside : T.window T.third := by
  change T.first.val ≤ T.third.val ∧ T.third.val < T.third.val + 1
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3870-L3876 (via LTS Wiki)
private theorem window_cases {i : Fin n} (hi : T.window i) :
    i = T.first ∨ i = T.second ∨ i = T.third := by
  have h₁ := T.secondNext
  have h₂ := T.thirdNext
  obtain ⟨hl, hu⟩ := hi
  simp only [Fin.ext_iff]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3878-L3883 (via LTS Wiki)
private def patch (mark : Fin n → Option (Fin r)) (x y z : Option (Fin r))
    (e : Equiv.Perm (Fin r)) (i : Fin n) : Option (Fin r) :=
  if i = T.first then x
  else if i = T.second then y
  else if i = T.third then z
  else if i.val < T.first.val then mark i else (mark i).map e.symm

@[simp] private theorem patch_first (mark : Fin n → Option (Fin r)) (x y z) (e) :
    T.patch mark x y z e T.first = x := by simp [patch]

@[simp] private theorem patch_second (mark : Fin n → Option (Fin r)) (x y z) (e) :
    T.patch mark x y z e T.second = y := by simp [patch, T.first_lt_second.ne']

@[simp] private theorem patch_third (mark : Fin n → Option (Fin r)) (x y z) (e) :
    T.patch mark x y z e T.third = z := by
  simp [patch, T.second_lt_third.ne', (T.first_lt_second.trans T.second_lt_third).ne']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3895-L3901 (via LTS Wiki)
private theorem patch_prefix (mark : Fin n → Option (Fin r)) (x y z) (e) (i : Fin n)
    (hi : i.val < T.first.val) : T.patch mark x y z e i = mark i := by
  have hout : ¬T.window i := fun h => by have := h.1; omega
  have ha : i ≠ T.first := fun h => hout (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hout (h.symm ▸ T.second_inside)
  have hc : i ≠ T.third := fun h => hout (h.symm ▸ T.third_inside)
  simp [patch, hi, ha, hb, hc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3903-L3913 (via LTS Wiki)
private theorem patch_suffix (mark : Fin n → Option (Fin r)) (x y z) (e) (i : Fin n)
    (hi : T.third.val + 1 ≤ i.val) : T.patch mark x y z e i = (mark i).map e.symm := by
  have hout : ¬T.window i := fun h => by have := h.2; omega
  have ha : i ≠ T.first := fun h => hout (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hout (h.symm ▸ T.second_inside)
  have hc : i ≠ T.third := fun h => hout (h.symm ▸ T.third_inside)
  have hnot : ¬i.val < T.first.val := by
    have h₁ := T.secondNext
    have h₂ := T.thirdNext
    omega
  simp [patch, hnot, ha, hb, hc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3915-L3919 (via LTS Wiki)
private theorem swap_outside (w : Fin n → ℕ) (i : Fin n) (hi : ¬ T.window i) :
    w (Equiv.swap T.first T.second i) = w i := by
  have ha : i ≠ T.first := fun h => hi (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hi (h.symm ▸ T.second_inside)
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

@[simp] private theorem swap_third :
    Equiv.swap T.first T.second T.third = T.third :=
  Equiv.swap_apply_of_ne_of_ne (T.first_lt_second.trans T.second_lt_third).ne' T.second_lt_third.ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3925-L3947 (via LTS Wiki)
private theorem patch_is_cover {w : Fin n → ℕ} {mark : Fin n → Option (Fin r)}
    (hmark : isCover w mark) (e : Equiv.Perm (Fin r))
    (x y z : Option (Fin r))
    (hlower : ∀ i c, T.window i → T.patch mark x y z e i = some c →
      ∃ p, T.window p ∧ mark p = some c ∧ w p ≤ w (Equiv.swap T.first T.second i))
    (hupper : ∀ i c, T.window i → T.patch mark x y z e i = some c →
      ∃ p, T.window p ∧ mark p = some (e c) ∧ w (Equiv.swap T.first T.second i) ≤ w p)
    (hconnect : ∀ c, c = e c ∨ ∃ i, T.window i ∧ T.patch mark x y z e i = some c)
    (hinside : ∀ i j c, T.window i → T.window j → i < j →
      T.patch mark x y z e i = some c → T.patch mark x y z e j = some c →
      w (Equiv.swap T.first T.second i) ≤ w (Equiv.swap T.first T.second j)) :
    isCover (fun i => w (Equiv.swap T.first T.second i)) (T.patch mark x y z e) := by
  refine patch_cover (a := T.first.val) (b := T.third.val + 1) (left := id) (right := e)
    hmark (T.swap_outside w) ?_ ?_ hlower hupper hconnect hinside
  · intro i c hi hc
    rwa [T.patch_prefix mark _ _ _ _ i hi] at hc
  · intro i c hi hc
    rw [T.patch_suffix mark _ _ _ _ i hi] at hc
    cases hm : mark i with
    | none => simp [hm] at hc
    | some d =>
      have hd : e.symm d = c := by simpa [hm] using hc
      simp [← hd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3949-L3970 (via LTS Wiki)
private theorem patch_count {mark : Fin n → Option (Fin r)} (e : Equiv.Perm (Fin r))
    (x y z : Option (Fin r)) (f : Equiv.Perm (Fin n))
    (hf : ∀ i, ¬ T.window i → f i = i)
    (hx : x.isSome = (mark (f T.first)).isSome)
    (hy : y.isSome = (mark (f T.second)).isSome)
    (hz : z.isSome = (mark (f T.third)).isSome) :
    (selected (T.patch mark x y z e)).card = (selected mark).card := by
  apply selected_reindex _ _ f
  intro i
  by_cases hi : T.window i
  · rcases T.window_cases hi with rfl | rfl | rfl
    · simpa using hx
    · simpa using hy
    · simpa using hz
  rw [hf i hi]
  by_cases hleft : i.val < T.first.val
  · rw [T.patch_prefix mark _ _ _ _ i hleft]
  have hright : T.third.val + 1 ≤ i.val := by
    by_contra! h
    exact hi ⟨by omega, h⟩
  rw [T.patch_suffix mark _ _ _ _ i hright]
  cases mark i <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3972-L3973 (via LTS Wiki)
private def moveThirdToFirst : Equiv.Perm (Fin n) :=
  (Equiv.swap T.first T.second).trans (Equiv.swap T.second T.third)

@[simp] private theorem cycle_first : T.moveThirdToFirst T.first = T.third := by
  simp [moveThirdToFirst]

@[simp] private theorem cycle_second : T.moveThirdToFirst T.second = T.first := by
  simp [moveThirdToFirst, Equiv.swap_apply_of_ne_of_ne T.first_lt_second.ne
    (T.first_lt_second.trans T.second_lt_third).ne]

@[simp] private theorem cycle_third : T.moveThirdToFirst T.third = T.second := by
  simp [moveThirdToFirst]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3985-L3989 (via LTS Wiki)
private theorem cycle_outside (i : Fin n) (hi : ¬ T.window i) : T.moveThirdToFirst i = i := by
  have ha : i ≠ T.first := fun h => hi (h.symm ▸ T.first_inside)
  have hb : i ≠ T.second := fun h => hi (h.symm ▸ T.second_inside)
  have hc : i ≠ T.third := fun h => hi (h.symm ▸ T.third_inside)
  simp [moveThirdToFirst, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hb hc]

end Triple

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L3993-L4032 (via LTS Wiki)
private theorem repair_empty_third {n r : ℕ} (T : Triple n) {w : Fin n → ℕ}
    {mark : Fin n → Option (Fin r)} (hmark : isCover w mark)
    (hx : w T.first ≤ w T.third) (hy : w T.third < w T.second) (color : Fin r)
    (ha : mark T.first = some color) (hb : mark T.second = some color) (hc : mark T.third = none) :
    ∃ next : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) next ∧
      (selected next).card = (selected mark).card := by
  let e := Equiv.refl (Fin r)
  let next := T.patch mark none (some color) (some color) e
  refine ⟨next, ?_, ?_⟩
  · apply T.patch_is_cover hmark
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simp⟩
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simpa using hx⟩
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
      · simp at hm
        exact ⟨T.second, T.second_inside, hb.trans (congrArg some hm), by simpa using hx.trans hy.le⟩
      · simp at hm
        exact ⟨T.second, T.second_inside, hb.trans (congrArg some hm), by simpa using hy.le⟩
    · exact fun k => Or.inl rfl
    · intro i j k hi hj hij hki hkj
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hki
      · rcases T.window_cases hj with rfl | rfl | rfl
        · exact (T.first_lt_second.asymm hij).elim
        · exact (lt_irrefl _ hij).elim
        · simpa using hx
      · rcases T.window_cases hj with rfl | rfl | rfl
        · exact ((T.first_lt_second.trans T.second_lt_third).asymm hij).elim
        · exact (T.second_lt_third.asymm hij).elim
        · exact (lt_irrefl _ hij).elim
  · apply T.patch_count e _ _ _ T.moveThirdToFirst T.cycle_outside
    · simp [hc]
    · simp [ha]
    · simp [hb]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4034-L4092 (via LTS Wiki)
private theorem repair_used_third {n r : ℕ} (T : Triple n) {w : Fin n → ℕ}
    {mark : Fin n → Option (Fin r)} (hmark : isCover w mark)
    (hx : w T.first ≤ w T.third) (hy : w T.third < w T.second) (color other : Fin r)
    (ha : mark T.first = some color) (hb : mark T.second = some color)
    (hc : mark T.third = some other) :
    ∃ next : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) next ∧
      (selected next).card = (selected mark).card := by
  have hne : color ≠ other := by
    rintro rfl
    exact hy.not_ge (hmark _ _ _ T.second_lt_third hb hc)
  let e := Equiv.swap color other
  let next := T.patch mark (some other) (some color) (some color) e
  refine ⟨next, ?_, ?_⟩
  · apply T.patch_is_cover hmark
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
        exact ⟨T.third, T.third_inside, hc.trans (congrArg some hm), by simpa using hy.le⟩
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simp⟩
      · simp at hm
        exact ⟨T.first, T.first_inside, ha.trans (congrArg some hm), by simpa using hx⟩
    · intro i k hi hm
      rcases T.window_cases hi with rfl | rfl | rfl
      · simp at hm
        subst k
        exact ⟨T.second, T.second_inside, by simpa [e] using hb, by simp⟩
      · simp at hm
        subst k
        exact ⟨T.third, T.third_inside, by simpa [e] using hc, by simpa using hx⟩
      · simp at hm
        subst k
        exact ⟨T.third, T.third_inside, by simpa [e] using hc, by simp⟩
    · intro k
      by_cases h₁ : k = color
      · subst k
        exact Or.inr ⟨T.second, T.second_inside, by simp⟩
      by_cases h₂ : k = other
      · subst k
        exact Or.inr ⟨T.first, T.first_inside, by simp⟩
      exact Or.inl (Equiv.swap_apply_of_ne_of_ne h₁ h₂).symm
    · intro i j k hi hj hij hki hkj
      rcases T.window_cases hi with rfl | rfl | rfl <;>
        rcases T.window_cases hj with rfl | rfl | rfl
      · exact (lt_irrefl _ hij).elim
      · simp at hki hkj
        exact (hne (hkj.trans hki.symm)).elim
      · simp at hki hkj
        exact (hne (hkj.trans hki.symm)).elim
      · exact (T.first_lt_second.asymm hij).elim
      · exact (lt_irrefl _ hij).elim
      · simpa using hx
      · exact ((T.first_lt_second.trans T.second_lt_third).asymm hij).elim
      · exact (T.second_lt_third.asymm hij).elim
      · exact (lt_irrefl _ hij).elim
  · apply T.patch_count e _ _ _ (Equiv.refl _) (fun _ _ => rfl)
    · simp [ha]
    · simp [hb]
    · simp [hc]

/-- The Knuth move from `x z y` to `z x y` preserves every cover size when `x ≤ y < z`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4095-L4121 (via LTS Wiki)
theorem first_knuth {n r : ℕ} (T : Triple n) (w : Fin n → ℕ)
    (hx : w T.first ≤ w T.third) (hy : w T.third < w T.second) (k : ℕ) :
    (∃ mark : Fin n → Option (Fin r), isCover w mark ∧ (selected mark).card = k) ↔
    (∃ mark : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) mark ∧
      (selected mark).card = k) := by
  constructor
  · rintro ⟨mark, good, count⟩
    by_cases collision : ∃ c, mark T.first = some c ∧ mark T.second = some c
    · obtain ⟨c, ha, hb⟩ := collision
      have repair : ∃ next : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.first T.second i)) next ∧
          (selected next).card = (selected mark).card := by
        cases hc : mark T.third with
        | none => exact repair_empty_third T good hx hy c ha hb hc
        | some d => exact repair_used_third T good hx hy c d ha hb hc
      obtain ⟨next, hnext, hnum⟩ := repair
      exact ⟨next, hnext, hnum.trans count⟩
    · let e := Equiv.swap T.first T.second
      refine ⟨fun i => mark (e i), swap_cover good T.first T.second T.secondNext ?_, ?_⟩
      · intro c hb ha
        exact (collision ⟨c, ha, hb⟩).elim
      · exact (selected_reindex mark _ e (fun _ => rfl)).trans count
  · rintro ⟨mark, good, count⟩
    let e := Equiv.swap T.first T.second
    have moved := swap_cover good T.first T.second T.secondNext
      (fun _ _ _ => by simpa using hx.trans hy.le)
    refine ⟨fun i => mark (e i), ?_, (selected_reindex mark _ e (fun _ => rfl)).trans count⟩
    simpa only [Equiv.swap_apply_self] using moved

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4123-L4123 (via LTS Wiki)
private def complementReverse {n : ℕ} (M : ℕ) (w : Fin n → ℕ) (i : Fin n) : ℕ := M - w i.rev

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4125-L4126 (via LTS Wiki)
private def hasSize {n : ℕ} (r k : ℕ) (w : Fin n → ℕ) : Prop :=
  ∃ mark : Fin n → Option (Fin r), isCover w mark ∧ (selected mark).card = k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4128-L4144 (via LTS Wiki)
private theorem reverse_sizes {n r k M : ℕ} (w : Fin n → ℕ) (hM : ∀ i, w i ≤ M) :
    hasSize r k w ↔ hasSize r k (complementReverse M w) := by
  have flip {v : Fin n → ℕ} : hasSize r k v → hasSize r k (complementReverse M v) := by
    rintro ⟨mark, hmark, hcard⟩
    refine ⟨fun i => mark i.rev, ?_, (selected_reindex mark _ Fin.revPerm (fun _ => rfl)).trans hcard⟩
    intro i j c hij hi hj
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hv := hmark j.rev i.rev c hrev hj hi
    change M - v i.rev ≤ M - v j.rev
    omega
  refine ⟨flip, fun h => ?_⟩
  have ht : complementReverse M (complementReverse M w) = w := by
    funext i
    simp only [complementReverse, Fin.rev_rev]
    have hi := hM i
    omega
  simpa only [ht] using flip h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4146-L4155 (via LTS Wiki)
private def Triple.reverse {n : ℕ} (T : Triple n) : Triple n :=
  ⟨T.third.rev, T.second.rev, T.first.rev, by
    have h := T.thirdNext
    have ht := T.third.isLt
    change n - (T.second.val + 1) = n - (T.third.val + 1) + 1
    omega, by
    have h := T.secondNext
    have ht := T.second.isLt
    change n - (T.first.val + 1) = n - (T.second.val + 1) + 1
    omega⟩

/-- The Knuth move from `y x z` to `y z x` preserves every cover size when `x < y ≤ z`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4158-L4182 (via LTS Wiki)
theorem second_knuth {n r : ℕ} (T : Triple n) (w : Fin n → ℕ)
    (hx : w T.second < w T.first) (hy : w T.first ≤ w T.third) (k : ℕ) :
    (∃ mark : Fin n → Option (Fin r), isCover w mark ∧ (selected mark).card = k) ↔
    (∃ mark : Fin n → Option (Fin r), isCover (fun i => w (Equiv.swap T.second T.third i)) mark ∧
      (selected mark).card = k) := by
  let M := Finset.univ.sup w
  have hM (i : Fin n) : w i ≤ M := Finset.le_sup (Finset.mem_univ i)
  let v := complementReverse M w
  have left : v T.reverse.first ≤ v T.reverse.third := by
    simpa [v, Triple.reverse, complementReverse] using (show M - w T.third ≤ M - w T.first by omega)
  have right : v T.reverse.third < v T.reverse.second := by
    have hbound := hM T.first
    simpa [v, Triple.reverse, complementReverse] using (show M - w T.first < M - w T.second by omega)
  let w' (i : Fin n) := w (Equiv.swap T.second T.third i)
  have hchange : (fun i => v (Equiv.swap T.reverse.first T.reverse.second i)) = complementReverse M w' := by
    funext i
    have conj := congrArg (fun e : Equiv.Perm (Fin n) => e i.rev)
      (Equiv.symm_trans_swap_trans T.third.rev T.second.rev Fin.revPerm)
    simp only [Equiv.trans_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev] at conj
    rw [Equiv.swap_comm T.third T.second] at conj
    simp only [v, complementReverse, Triple.reverse, w', conj]
  have step : hasSize r k v ↔ hasSize r k (fun i => v (Equiv.swap T.reverse.first T.reverse.second i)) :=
    first_knuth T.reverse v left right k
  rw [hchange] at step
  exact (reverse_sizes w hM).trans (step.trans (reverse_sizes w' (fun i => hM _)).symm)

end KnuthCover

/-! Knuth equivalence for words and the effect of inserting into one sorted row. -/

namespace KnuthRows

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4190-L4194 (via LTS Wiki)
inductive Move : List ℕ → List ℕ → Prop
  | first (before after : List ℕ) (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
      Move (before ++ [x, z, y] ++ after) (before ++ [z, x, y] ++ after)
  | second (before after : List ℕ) (x y z : ℕ) (hxy : x < y) (hyz : y ≤ z) :
      Move (before ++ [y, x, z] ++ after) (before ++ [y, z, x] ++ after)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4196-L4196 (via LTS Wiki)
abbrev Equivalent : List ℕ → List ℕ → Prop := Relation.EqvGen Move

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4198-L4211 (via LTS Wiki)
theorem context (before after : List ℕ) {u v : List ℕ} (h : Equivalent u v) :
    Equivalent (before ++ u ++ after) (before ++ v ++ after) := by
  induction h with
  | rel u v h =>
    cases h with
    | first p s x y z hxy hyz =>
      simpa only [List.append_assoc] using
        Relation.EqvGen.rel _ _ (Move.first (before ++ p) (s ++ after) x y z hxy hyz)
    | second p s x y z hxy hyz =>
      simpa only [List.append_assoc] using
        Relation.EqvGen.rel _ _ (Move.second (before ++ p) (s ++ after) x y z hxy hyz)
  | refl u => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4213-L4224 (via LTS Wiki)
private theorem slide_left_across_tail {x y : ℕ} (tail : List ℕ) (hxy : x < y)
    (hsorted : (y :: tail).Pairwise (· ≤ ·)) :
    Equivalent ((y :: tail) ++ [x]) (y :: x :: tail) := by
  induction tail generalizing y with
  | nil => exact Relation.EqvGen.refl _
  | cons z tail ih =>
    obtain ⟨head_le, htail⟩ := List.pairwise_cons.mp hsorted
    have hyz : y ≤ z := head_le _ (by simp)
    have moveA := context [y] [] (ih (hxy.trans_le hyz) htail)
    have moveB := Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Move.second [] tail x y z hxy hyz))
    exact Relation.EqvGen.trans _ _ _ (by simpa using moveA) (by simpa using moveB)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4226-L4243 (via LTS Wiki)
private theorem slide_right_across_prefix {x y : ℕ} (pre : List ℕ) (hxy : x < y)
    (hsorted : (pre ++ [x]).Pairwise (· ≤ ·)) :
    Equivalent (pre ++ [y, x]) (y :: (pre ++ [x])) := by
  induction pre with
  | nil => exact Relation.EqvGen.refl _
  | cons a pre ih =>
    have hsorted' : (a :: (pre ++ [x])).Pairwise (· ≤ ·) := hsorted
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hsorted'
    have moveA := context [a] [] (ih hp)
    have moveB : Equivalent (a :: y :: (pre ++ [x])) (y :: a :: (pre ++ [x])) := by
      cases pre with
      | nil =>
        simpa using Relation.EqvGen.rel _ _ (Move.first [] [] a x y (ha _ (by simp)) hxy)
      | cons b pre =>
        have hab : a ≤ b := ha _ (by simp)
        have hbx : b ≤ x := (List.pairwise_cons.mp hp).1 _ (by simp)
        simpa using Relation.EqvGen.rel _ _ (Move.first [] (pre ++ [x]) a b y hab (hbx.trans_lt hxy))
    exact Relation.EqvGen.trans _ _ _ (by simpa using moveA) moveB

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4245-L4251 (via LTS Wiki)
theorem bump {x y : ℕ} (pre tail : List ℕ) (hxy : x < y)
    (hpre : (pre ++ [x]).Pairwise (· ≤ ·)) (htail : (y :: tail).Pairwise (· ≤ ·)) :
    Equivalent ((pre ++ y :: tail) ++ [x]) (y :: (pre ++ x :: tail)) := by
  have left := context pre [] (slide_left_across_tail tail hxy htail)
  have right := context [] tail (slide_right_across_prefix pre hxy hpre)
  exact Relation.EqvGen.trans _ _ _ (by simpa [List.append_assoc] using left)
    (by simpa [List.append_assoc] using right)

end KnuthRows

/-! A Knuth-equivalence chain preserves all disjoint increasing-subsequence cover sizes. -/

namespace KnuthWordCover

open KnuthRows (Move Equivalent)
open CoverTransport (isCover selected)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4262-L4262 (via LTS Wiki)
def ofList {n : ℕ} (word : List ℕ) (i : Fin n) : ℕ := word.getD i.val 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4264-L4265 (via LTS Wiki)
def realizable {n : ℕ} (word : Fin n → ℕ) (r k : ℕ) : Prop :=
  ∃ mark : Fin n → Option (Fin r), isCover word mark ∧ (selected mark).card = k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4267-L4268 (via LTS Wiki)
private def triple (pre tail : List ℕ) : KnuthCover.Triple (pre.length + 3 + tail.length) :=
  ⟨⟨pre.length, by omega⟩, ⟨pre.length + 1, by omega⟩, ⟨pre.length + 2, by omega⟩, rfl, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4270-L4273 (via LTS Wiki)
private theorem middle (pre tail : List ℕ) (x y z j : ℕ) (hj : j < 3) :
    (pre ++ [x,y,z] ++ tail).getD (pre.length + j) 0 = [x,y,z].getD j 0 := by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4275-L4277 (via LTS Wiki)
private theorem start_value (pre tail : List ℕ) (x y z : ℕ) :
    ofList (pre ++ [x,y,z] ++ tail) (triple pre tail).first = x := by
  exact (middle pre tail x y z 0 (by decide)).trans rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4279-L4281 (via LTS Wiki)
private theorem second_value (pre tail : List ℕ) (x y z : ℕ) :
    ofList (pre ++ [x,y,z] ++ tail) (triple pre tail).second = y := by
  exact (middle pre tail x y z 1 (by decide)).trans rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4283-L4285 (via LTS Wiki)
private theorem third_value (pre tail : List ℕ) (x y z : ℕ) :
    ofList (pre ++ [x,y,z] ++ tail) (triple pre tail).third = z := by
  exact (middle pre tail x y z 2 (by decide)).trans rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4287-L4296 (via LTS Wiki)
private theorem outside_value (pre tail : List ℕ) (x y z x' y' z' : ℕ)
    (i : Fin (pre.length + 3 + tail.length)) (h : i.val < pre.length ∨ pre.length + 3 ≤ i.val) :
    ofList (pre ++ [x,y,z] ++ tail) i = ofList (pre ++ [x',y',z'] ++ tail) i := by
  unfold ofList
  rcases h with left | right
  · rw [List.getD_append (pre ++ [x,y,z]) _ _ _ (by simp; omega), List.getD_append pre _ _ _ left,
      List.getD_append (pre ++ [x',y',z']) _ _ _ (by simp; omega), List.getD_append pre _ _ _ left]
  · rw [List.getD_append_right (pre ++ [x,y,z]) _ _ _ (by simpa using right),
      List.getD_append_right (pre ++ [x',y',z']) _ _ _ (by simpa using right)]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4298-L4302 (via LTS Wiki)
private theorem positions (pre tail : List ℕ) (i : Fin (pre.length + 3 + tail.length)) :
    i = (triple pre tail).first ∨ i = (triple pre tail).second ∨ i = (triple pre tail).third ∨
      i.val < pre.length ∨ pre.length + 3 ≤ i.val := by
  simp only [Fin.ext_iff, triple]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4304-L4305 (via LTS Wiki)
private theorem first_second_ne (pre tail : List ℕ) : (triple pre tail).first ≠ (triple pre tail).second := by
  simp [Fin.ext_iff, triple]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4307-L4308 (via LTS Wiki)
private theorem first_third_ne (pre tail : List ℕ) : (triple pre tail).first ≠ (triple pre tail).third := by
  simp [Fin.ext_iff, triple]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4310-L4311 (via LTS Wiki)
private theorem second_third_ne (pre tail : List ℕ) : (triple pre tail).second ≠ (triple pre tail).third := by
  simp [Fin.ext_iff, triple]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4313-L4333 (via LTS Wiki)
private theorem first_toggle (pre tail : List ℕ) (x y z : ℕ) :
    (ofList (pre ++ [y,x,z] ++ tail) : Fin (pre.length + 3 + tail.length) → ℕ) =
      fun i => ofList (pre ++ [x,y,z] ++ tail) (Equiv.swap (triple pre tail).first (triple pre tail).second i) := by
  funext i
  rcases positions pre tail i with rfl | rfl | rfl | hout
  · simp only [Equiv.swap_apply_left, start_value, second_value]
  · simp only [Equiv.swap_apply_right, start_value, second_value]
  · simp only [Equiv.swap_apply_of_ne_of_ne (first_third_ne pre tail).symm (second_third_ne pre tail).symm,
      third_value]
  · have ha : i ≠ (triple pre tail).first := by
      intro h
      subst i
      change pre.length < pre.length ∨ pre.length + 3 ≤ pre.length at hout
      omega
    have hb : i ≠ (triple pre tail).second := by
      intro h
      subst i
      change pre.length + 1 < pre.length ∨ pre.length + 3 ≤ pre.length + 1 at hout
      omega
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact outside_value pre tail y x z x y z i hout

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4335-L4354 (via LTS Wiki)
private theorem second_toggle (pre tail : List ℕ) (x y z : ℕ) :
    (ofList (pre ++ [x,z,y] ++ tail) : Fin (pre.length + 3 + tail.length) → ℕ) =
      fun i => ofList (pre ++ [x,y,z] ++ tail) (Equiv.swap (triple pre tail).second (triple pre tail).third i) := by
  funext i
  rcases positions pre tail i with rfl | rfl | rfl | hout
  · simp only [Equiv.swap_apply_of_ne_of_ne (first_second_ne pre tail) (first_third_ne pre tail), start_value]
  · simp only [Equiv.swap_apply_left, second_value, third_value]
  · simp only [Equiv.swap_apply_right, second_value, third_value]
  · have hb : i ≠ (triple pre tail).second := by
      intro h
      subst i
      change pre.length + 1 < pre.length ∨ pre.length + 3 ≤ pre.length + 1 at hout
      omega
    have hc : i ≠ (triple pre tail).third := by
      intro h
      subst i
      change pre.length + 2 < pre.length ∨ pre.length + 3 ≤ pre.length + 2 at hout
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hb hc]
    exact outside_value pre tail x z y x y z i hout

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4356-L4361 (via LTS Wiki)
theorem length_eq {u v : List ℕ} (h : Equivalent u v) : u.length = v.length := by
  induction h with
  | rel _ _ h => cases h <;> simp
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4363-L4386 (via LTS Wiki)
theorem preserves {n : ℕ} {u v : List ℕ} (h : Equivalent u v) (hu : u.length = n) (r k : ℕ) :
    realizable (ofList u : Fin n → ℕ) r k ↔ realizable (ofList v : Fin n → ℕ) r k := by
  induction h with
  | rel u v h =>
    cases h with
    | first pre tail x y z hxy hyz =>
      have hn : n = pre.length + 3 + tail.length := by simp at hu; omega
      clear hu
      subst n
      rw [first_toggle pre tail x z y]
      exact KnuthCover.first_knuth (triple pre tail) _
        (by simpa only [start_value, third_value] using hxy)
        (by simpa only [third_value, second_value] using hyz) k
    | second pre tail x y z hxy hyz =>
      have hn : n = pre.length + 3 + tail.length := by simp at hu; omega
      clear hu
      subst n
      rw [second_toggle pre tail y x z]
      exact KnuthCover.second_knuth (triple pre tail) _
        (by simpa only [second_value, start_value] using hxy)
        (by simpa only [start_value, third_value] using hyz) k
  | refl u => rfl
  | symm u v h ih => exact (ih ((length_eq h).trans hu)).symm
  | trans u v w h₁ _ ih₁ ih₂ => exact (ih₁ hu).trans (ih₂ ((length_eq h₁).symm.trans hu))

end KnuthWordCover

/-! Row insertion preserves the Knuth class of the row reading with the new letter appended. -/

namespace RowInsertion

open KnuthRows (Equivalent context bump)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4396-L4400 (via LTS Wiki)
def insertRow (x : ℕ) : List ℕ → Option ℕ × List ℕ
  | [] => (none, [x])
  | a :: tail => if x < a then (some a, x :: tail) else
      let next := insertRow x tail
      (next.1, a :: next.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4402-L4430 (via LTS Wiki)
theorem row_split (x : ℕ) (R : List ℕ) :
    match insertRow x R with
    | (none, new) => new = R ++ [x] ∧ ∀ a ∈ R, a ≤ x
    | (some y, new) => ∃ pre tail, R = pre ++ y :: tail ∧ new = pre ++ x :: tail ∧
        x < y ∧ ∀ a ∈ pre, a ≤ x := by
  induction R with
  | nil => simp [insertRow]
  | cons a R ih =>
    by_cases hx : x < a
    · simp only [insertRow, if_pos hx]
      exact ⟨[], R, rfl, rfl, hx, by simp⟩
    simp only [insertRow, if_neg hx]
    generalize heq : insertRow x R = result at ih ⊢
    obtain ⟨b, new⟩ := result
    cases b with
    | none =>
      obtain ⟨he, hbound⟩ := ih
      refine ⟨congrArg (List.cons a) he, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_not_gt hx
      · exact hbound z hz
    | some y =>
      obtain ⟨pre, tail, hR, hnew, hxy, hbound⟩ := ih
      refine ⟨a :: pre, tail, congrArg (List.cons a) hR, congrArg (List.cons a) hnew, hxy, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_not_gt hx
      · exact hbound z hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4432-L4435 (via LTS Wiki)
private theorem sorted_append_singleton {R : List ℕ} {x : ℕ}
    (hR : R.Pairwise (· ≤ ·)) (hx : ∀ a ∈ R, a ≤ x) : (R ++ [x]).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  exact ⟨hR, by simp, by simpa using hx⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4437-L4458 (via LTS Wiki)
theorem row_sorted {x : ℕ} {R : List ℕ} (hR : R.Pairwise (· ≤ ·)) :
    (insertRow x R).2.Pairwise (· ≤ ·) := by
  have hs := row_split x R
  generalize heq : insertRow x R = result at hs ⊢
  obtain ⟨b, new⟩ := result
  cases b with
  | none =>
    obtain ⟨he, hbound⟩ := hs
    simpa only [he] using sorted_append_singleton hR hbound
  | some y =>
    obtain ⟨pre, tail, hr, hn, hxy, hbound⟩ := hs
    rw [hr, List.pairwise_append] at hR
    have tailSorted := (List.pairwise_cons.mp hR.2.1).2
    have hy := (List.pairwise_cons.mp hR.2.1).1
    change new.Pairwise (· ≤ ·)
    rw [hn, List.pairwise_append, List.pairwise_cons]
    refine ⟨hR.1, ⟨fun a ha => hxy.le.trans (hy a ha), tailSorted⟩, ?_⟩
    intro a ha b hb
    have hax := hbound a ha
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hax
    · exact hax.trans (hxy.le.trans (hy b hb))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4460-L4472 (via LTS Wiki)
theorem row_equiv {x : ℕ} {R : List ℕ} (hR : R.Pairwise (· ≤ ·)) :
    Equivalent (R ++ [x]) ((insertRow x R).1.toList ++ (insertRow x R).2) := by
  have hs := row_split x R
  generalize heq : insertRow x R = result at hs ⊢
  obtain ⟨b, new⟩ := result
  cases b with
  | none =>
    obtain ⟨he, _⟩ := hs
    simpa [he] using (show Equivalent (R ++ [x]) (R ++ [x]) from Relation.EqvGen.refl _)
  | some y =>
    obtain ⟨pre, tail, hr, hn, hxy, hbound⟩ := hs
    have hR' := List.pairwise_append.mp (hr ▸ hR)
    simpa [hr, hn] using bump pre tail hxy (sorted_append_singleton hR'.1 hbound) hR'.2.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4474-L4479 (via LTS Wiki)
def insert (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | R :: rest => let next := insertRow x R
      next.2 :: match next.1 with
      | none => rest
      | some y => insert y rest

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4481-L4481 (via LTS Wiki)
def reading (rows : List (List ℕ)) : List ℕ := rows.reverse.flatten

@[simp] theorem reading_cons (R : List ℕ) (rest : List (List ℕ)) :
    reading (R :: rest) = reading rest ++ R := by
  simp [reading]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4487-L4505 (via LTS Wiki)
theorem reading_equiv (x : ℕ) (rows : List (List ℕ)) (sorted : ∀ R ∈ rows, R.Pairwise (· ≤ ·)) :
    Equivalent (reading rows ++ [x]) (reading (insert x rows)) := by
  induction rows generalizing x with
  | nil =>
    simpa [reading, insert] using (show Equivalent [x] [x] from Relation.EqvGen.refl _)
  | cons row rest ih =>
    have hsorted := sorted row (by simp)
    have tail_sorted (R) (hR : R ∈ rest) := sorted R (List.mem_cons_of_mem row hR)
    have hmove := context (reading rest) [] (row_equiv (x := x) hsorted)
    cases h : insertRow x row with
    | mk choice new =>
      rw [h] at hmove
      cases choice with
      | none => simpa [insert, h, List.append_assoc] using hmove
      | some y =>
        have next := context [] new (ih y tail_sorted)
        apply Relation.EqvGen.trans _ (reading rest ++ [y] ++ new) _
        · simpa [List.append_assoc] using hmove
        · simpa [insert, h] using next

end RowInsertion

/-! Row insertion preserves the semistandard column inequalities and the Young shape. -/

namespace InsertionTableau

open RowInsertion (insertRow row_split row_sorted insert)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4515-L4516 (via LTS Wiki)
def Above (upper lower : List ℕ) : Prop :=
  lower.length ≤ upper.length ∧ ∀ j < lower.length, upper.getD j 0 < lower.getD j 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4518-L4518 (via LTS Wiki)
private theorem above_nil (row : List ℕ) : Above row [] := by simp [Above]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4520-L4524 (via LTS Wiki)
inductive Semistandard : List (List ℕ) → Prop
  | nil : Semistandard []
  | cons {row : List ℕ} {rest : List (List ℕ)} (hne : row ≠ [])
      (sorted : row.Pairwise (· ≤ ·)) (tail : Semistandard rest)
      (above : Above row (rest.headD [])) : Semistandard (row :: rest)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4526-L4527 (via LTS Wiki)
theorem getD_prefix (pre rest : List ℕ) {j : ℕ} (hj : j < pre.length) :
    (pre ++ rest).getD j 0 = pre.getD j 0 := List.getD_append _ _ _ _ hj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4529-L4532 (via LTS Wiki)
theorem getD_middle (pre rest : List ℕ) (y : ℕ) :
    (pre ++ y :: rest).getD pre.length 0 = y := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4534-L4540 (via LTS Wiki)
theorem getD_after (pre rest : List ℕ) (y : ℕ) {j : ℕ} (hj : pre.length < j) :
    (pre ++ y :: rest).getD j 0 = rest.getD (j - pre.length - 1) 0 := by
  rw [List.getD_append_right _ _ _ _ hj.le]
  have hpos : 0 < j - pre.length := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4542-L4544 (via LTS Wiki)
theorem getD_mem {row : List ℕ} {j : ℕ} (hj : j < row.length) : row.getD j 0 ∈ row := by
  rw [List.getD_eq_getElem row 0 hj]
  exact List.getElem_mem _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4546-L4550 (via LTS Wiki)
theorem replace_same (pre rest : List ℕ) (x y : ℕ) {j : ℕ} (hj : j ≠ pre.length) :
    (pre ++ x :: rest).getD j 0 = (pre ++ y :: rest).getD j 0 := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · rw [getD_prefix _ _ hlt, getD_prefix _ _ hlt]
  · rw [getD_after _ _ _ hgt, getD_after _ _ _ hgt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4552-L4557 (via LTS Wiki)
theorem replace_le (pre rest : List ℕ) {x y : ℕ} (hxy : x ≤ y) (j : ℕ) :
    (pre ++ x :: rest).getD j 0 ≤ (pre ++ y :: rest).getD j 0 := by
  by_cases hj : j = pre.length
  · rw [hj, getD_middle, getD_middle]
    exact hxy
  · rw [replace_same pre rest x y hj]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4559-L4564 (via LTS Wiki)
private theorem getD_patch_le (pre rest : List ℕ) {x : ℕ} (hpre : ∀ a ∈ pre, a ≤ x)
    {j : ℕ} (hj : j ≤ pre.length) : (pre ++ x :: rest).getD j 0 ≤ x := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · rw [getD_prefix _ _ hlt]
    exact hpre _ (getD_mem hlt)
  · rw [heq, getD_middle]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4566-L4572 (via LTS Wiki)
private theorem append_above {row lower : List ℕ} {x : ℕ} (left : Above row lower) :
    Above (row ++ [x]) lower := by
  obtain ⟨hlen, hlt⟩ := left
  refine ⟨by simpa using hlen.trans (Nat.le_succ row.length), ?_⟩
  intro j hj
  rw [getD_prefix _ _ (hj.trans_le hlen)]
  exact hlt j hj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4574-L4623 (via LTS Wiki)
theorem bump_above (pre tail lower : List ℕ) {x y : ℕ} (hxy : x < y)
    (hpre : ∀ a ∈ pre, a ≤ x) (old : Above (pre ++ y :: tail) lower) :
    Above (pre ++ x :: tail) (insertRow y lower).2 := by
  have crossing {j : ℕ} (hj : j = pre.length) (hjl : j < lower.length) :
      y < lower.getD j 0 := by
    subst j
    simpa only [getD_middle] using old.2 _ hjl
  have change_le j := replace_le pre tail hxy.le j
  have hsplit := row_split y lower
  generalize heq : insertRow y lower = result at hsplit ⊢
  obtain ⟨choice, new⟩ := result
  cases choice with
  | none =>
    obtain ⟨hnew, hall⟩ := hsplit
    have hlen : lower.length ≤ pre.length := by
      by_contra! above
      exact (crossing rfl above).not_ge (hall _ (getD_mem above))
    change Above (pre ++ x :: tail) new
    rw [hnew]
    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
    intro j hj
    have hj' : j < lower.length + 1 := by simpa using hj
    rcases lt_or_eq_of_le (show j ≤ lower.length by omega) with hlt | rfl
    · rw [getD_prefix _ _ hlt]
      exact (change_le j).trans_lt (old.2 j hlt)
    · have hpoint : (lower ++ [y]).getD lower.length 0 = y := getD_middle lower [] y
      rw [hpoint]
      exact (getD_patch_le pre tail hpre hlen).trans_lt hxy
  | some z =>
    obtain ⟨loPre, loTail, hold, hnew, _, hlow⟩ := hsplit
    have hloLen : loPre.length ≤ pre.length := by
      by_contra! habove
      have hk : pre.length < lower.length := by
        rw [hold]
        simp only [List.length_append, List.length_cons]
        omega
      have hlarge := crossing rfl hk
      rw [hold, getD_prefix _ _ habove] at hlarge
      exact hlarge.not_ge (hlow _ (getD_mem habove))
    change Above (pre ++ x :: tail) new
    have hsame : new.length = lower.length := by rw [hnew, hold]; simp
    refine ⟨hsame.trans_le (old.1.trans_eq (by simp)), ?_⟩
    intro j hj
    by_cases hj' : j = loPre.length
    · rw [hnew, hj', getD_middle]
      exact (getD_patch_le pre tail hpre hloLen).trans_lt hxy
    · have hget : new.getD j 0 = lower.getD j 0 := by
        rw [hnew, hold, replace_same loPre loTail y z hj']
      rw [hget]
      exact (change_le j).trans_lt (old.2 j (hsame ▸ hj))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4625-L4631 (via LTS Wiki)
private theorem row_nonempty (x : ℕ) (R : List ℕ) : (insertRow x R).2 ≠ [] := by
  have h := row_split x R
  generalize heq : insertRow x R = result at h ⊢
  rcases result with ⟨choice, new⟩
  cases choice with
  | none => obtain ⟨hnew, _⟩ := h; simp [hnew]
  | some y => obtain ⟨pre, tail, _, hnew, _⟩ := h; simp [hnew]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4633-L4635 (via LTS Wiki)
private theorem insert_head (x : ℕ) (rows : List (List ℕ)) :
    (insert x rows).headD [] = (insertRow x (rows.headD [])).2 := by
  cases rows <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4637-L4659 (via LTS Wiki)
theorem insertion {rows : List (List ℕ)} (good : Semistandard rows) (x : ℕ) :
    Semistandard (insert x rows) := by
  induction good generalizing x with
  | nil =>
    exact Semistandard.cons (by simp) (by simp) Semistandard.nil (above_nil _)
  | @cons row rest _ sorted tail hAbove ih =>
    have sortedNew := row_sorted (x := x) sorted
    have hnonempty := row_nonempty x row
    have hsplit := row_split x row
    cases heq : insertRow x row with
    | mk choice new =>
      rw [heq] at sortedNew hnonempty hsplit
      cases choice with
      | none =>
        obtain ⟨hnew, _⟩ := hsplit
        have hnewAbove : Above new (rest.headD []) := hnew.symm ▸ append_above hAbove
        simpa only [RowInsertion.insert, heq] using Semistandard.cons hnonempty sortedNew tail hnewAbove
      | some y =>
        obtain ⟨pre, remaining, hrow, hnew, hxy, hpre⟩ := hsplit
        have hnext : Above new ((insert y rest).headD []) := by
          rw [insert_head, hnew]
          exact bump_above pre remaining (rest.headD []) hxy hpre (hrow ▸ hAbove)
        simpa only [RowInsertion.insert, heq] using Semistandard.cons hnonempty sortedNew (ih y) hnext

end InsertionTableau

/-! The Greene cover sizes of a bottom-to-top row reading of a tableau. -/

namespace TableauCover

open scoped BigOperators
open OMA.S_mo_506584 (cells row)
open BenderKnuthRows (cells_downward)
open CoverTransport (isCover selected)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4672-L4673 (via LTS Wiki)
private def top {n : ℕ} (p : Nat.Partition n) (r : ℕ) : Finset (ℕ × ℕ) :=
  (cells p).filter (fun c => c.1 < r)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4675-L4677 (via LTS Wiki)
private theorem row_le {n : ℕ} (p : Nat.Partition n) (i : ℕ) : row p i ≤ n := by
  unfold row
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4679-L4694 (via LTS Wiki)
private theorem row_fiber {n r : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : i < r) (hr : r ≤ n) :
    ((top p r).filter (fun c => c.1 = i)).card = row p i := by
  rw [← Finset.card_range (row p i)]
  apply Finset.card_bij (fun c _ => c.2)
  · intro c hc
    have hbound := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    rw [(Finset.mem_filter.mp hc).2] at hbound
    exact Finset.mem_range.mpr hbound
  · intro c hc d hd h
    exact Prod.ext ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm) h
  · intro j hj
    have hjrow := Finset.mem_range.mp hj
    have hc : (i,j) ∈ cells p := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hi.trans_le hr),
        Finset.mem_range.mpr (hjrow.trans_le (row_le p i))⟩, hjrow⟩
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, hi⟩, rfl⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4696-L4708 (via LTS Wiki)
private theorem top_card {n r : ℕ} (p : Nat.Partition n) (hr : r ≤ n) :
    (top p r).card = ∑ i ∈ Finset.range r, row p i := by
  have hm : ((top p r : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range r) := by
    intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ top p r, (1 : ℕ) := by simp
    _ = ∑ i ∈ Finset.range r, ∑ x ∈ (top p r).filter (fun c => c.1 = i), (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to hm (fun _ => 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa using row_fiber p (Finset.mem_range.mp hi) hr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4710-L4712 (via LTS Wiki)
private theorem mark_iff {n r : ℕ} (mark : Fin n → Option (Fin r)) (i : Fin n) :
    i ∈ selected mark ↔ ∃ c : Fin r, mark i = some c := by
  cases h : mark i <;> simp [selected, h]

/-- The bottom-to-top, left-to-right row reading has the expected maximum cover sizes. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4715-L4819 (via LTS Wiki)
theorem row_word {n : ℕ} (p : Nat.Partition n) (T : (cells p) → ℕ)
    (hrow : ∀ c d : cells p, c.val.1 = d.val.1 → c.val.2 ≤ d.val.2 → T c ≤ T d)
    (hcol : ∀ c d : cells p, c.val.2 = d.val.2 → c.val.1 < d.val.1 → T c < T d)
    (read : Fin n ≃ (cells p))
    (hread : ∀ i j : Fin n, i < j →
      (read j).val.1 < (read i).val.1 ∨
        (read i).val.1 = (read j).val.1 ∧ (read i).val.2 < (read j).val.2)
    (r : ℕ) (hr : r ≤ n) :
    (∀ mark : Fin n → Option (Fin r), isCover (fun i => T (read i)) mark →
      (selected mark).card ≤ ∑ i ∈ Finset.range r, row p i) ∧
    ∃ mark : Fin n → Option (Fin r), isCover (fun i => T (read i)) mark ∧
      (selected mark).card = ∑ i ∈ Finset.range r, row p i := by
  classical
  let rowOf (i : Fin n) := (read i).val.1
  let colOf (i : Fin n) := (read i).val.2
  have coord_inj {i j : Fin n} (h₁ : rowOf i = rowOf j) (h₂ : colOf i = colOf j) : i = j :=
    read.injective (Subtype.ext (Prod.ext h₁ h₂))
  rw [← top_card p hr]
  constructor
  · intro mark hmark
    let S := selected mark
    let column (i : Fin n) := S.filter (fun j => colOf j = colOf i)
    let earlier (i : Fin n) := (column i).filter (fun j => rowOf j < rowOf i)
    have row_bound i : (earlier i).card ≤ rowOf i := by
      rw [← Finset.card_range (rowOf i)]
      apply Finset.card_le_card_of_injOn rowOf
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j hj k hk h
        exact coord_inj h ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.symm)
    have color_bound i : (column i).card ≤ r := by
      let colors : Finset (Option (Fin r)) := Finset.univ.image some
      have hc : colors.card = r := by
        simp [colors, Finset.card_image_of_injective _ (Option.some_injective (Fin r))]
      rw [← hc]
      apply Finset.card_le_card_of_injOn mark
      · intro j hj
        obtain ⟨c, hc⟩ := (mark_iff mark j).mp (Finset.mem_filter.mp hj).1
        exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc.symm⟩
      have increasing_conflict {j k : Fin n} (hjk : j < k)
          (hcolEq : colOf j = colOf k) (hsame : mark j = mark k) (hj : j ∈ S) : False := by
        obtain ⟨c, hc⟩ := (mark_iff mark j).mp hj
        have hvalues := hmark j k c hjk hc (hsame.symm.trans hc)
        rcases hread j k hjk with hdown | ⟨_, hle⟩
        · exact (hcol (read k) (read j) hcolEq.symm hdown).not_ge hvalues
        · change colOf j < colOf k at hle
          exact (hle.ne hcolEq).elim
      intro j hj k hk h
      have hcolEq := (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm
      rcases lt_trichotomy j k with hlt | heq | hgt
      · exact (increasing_conflict hlt hcolEq h (Finset.mem_filter.mp hj).1).elim
      · exact heq
      · exact (increasing_conflict hgt hcolEq.symm h.symm (Finset.mem_filter.mp hk).1).elim
    have earlier_lt {i : Fin n} (hi : i ∈ S) : (earlier i).card < r := by
      apply lt_of_lt_of_le _ (color_bound i)
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, fun hm => (Finset.mem_filter.mp hm).2.false⟩
    have rank_strict {i j : Fin n} (hi : i ∈ S) (hc : colOf i = colOf j)
        (hij : rowOf i < rowOf j) : (earlier i).card < (earlier j).card := by
      have hsubset : earlier i ⊆ earlier j := by
        intro k hk
        have ⟨hkcol, hkrow⟩ := Finset.mem_filter.mp hk
        have ⟨hkS, hkeq⟩ := Finset.mem_filter.mp hkcol
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkS, hkeq.trans hc⟩, hkrow.trans hij⟩
      apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsubset).mpr ?_)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hc⟩, hij⟩,
        fun hm => (Finset.mem_filter.mp hm).2.false⟩
    apply Finset.card_le_card_of_injOn (fun i => ((earlier i).card, colOf i))
    · intro i hi
      exact Finset.mem_filter.mpr
        ⟨cells_downward (read i).prop (row_bound i) le_rfl, earlier_lt hi⟩
    · intro i hi j hj h
      have he := congrArg Prod.fst h
      have hc := congrArg Prod.snd h
      rcases lt_trichotomy (rowOf i) (rowOf j) with hlt | heq | hgt
      · exact ((rank_strict hi hc hlt).ne he).elim
      · exact coord_inj heq hc
      · exact ((rank_strict hj hc.symm hgt).ne he.symm).elim
  · let mark (i : Fin n) : Option (Fin r) := if hi : rowOf i < r then some ⟨rowOf i, hi⟩ else none
    have marked {i : Fin n} {c : Fin r} (hi : mark i = some c) : rowOf i = c.val := by
      unfold mark at hi
      split at hi
      · exact congrArg Fin.val (Option.some.inj hi)
      · contradiction
    have marked_iff (i : Fin n) : i ∈ selected mark ↔ rowOf i < r := by
      rw [mark_iff]
      by_cases hi : rowOf i < r <;> simp [mark, hi]
    refine ⟨mark, ?_, ?_⟩
    · intro i j c hij hi hj
      have hsame := (marked hi).trans (marked hj).symm
      rcases hread i j hij with hdown | ⟨_, col_lt⟩
      · exact (hdown.ne hsame.symm).elim
      · exact hrow (read i) (read j) hsame col_lt.le
    · apply Finset.card_bij (fun i _ => (read i).val)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(read i).prop, (marked_iff i).mp hi⟩
      · intro i _ j _ hij
        exact read.injective (Subtype.ext hij)
      · intro c hc
        let d : cells p := ⟨c, (Finset.mem_filter.mp hc).1⟩
        refine ⟨read.symm d, (marked_iff _).mpr ?_, congrArg Subtype.val (read.apply_symm_apply d)⟩
        simp only [rowOf, read.apply_symm_apply]
        exact (Finset.mem_filter.mp hc).2

end TableauCover

/-! Identify the cells and row lengths of the list model of semistandard tableaux. -/

namespace TableauLayout

open RowInsertion (reading)
open InsertionTableau (Above Semistandard)
open OMA.S_mo_506584 (row cells)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4831-L4833 (via LTS Wiki)
private theorem above_trans {u v w : List ℕ} (uv : Above u v) (vw : Above v w) : Above u w := by
  refine ⟨vw.1.trans uv.1, fun j hj => ?_⟩
  exact (uv.2 j (hj.trans_le vw.1)).trans (vw.2 j hj)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4835-L4856 (via LTS Wiki)
theorem above_at {rows : List (List ℕ)} (good : Semistandard rows) {i j : ℕ}
    (hij : i < j) (hj : j < rows.length) : Above (rows.getD i []) (rows.getD j []) := by
  induction good generalizing i j with
  | nil => simp at hj
  | @cons R rest _ _ ht habove ih =>
    cases j with
    | zero => simp at hij
    | succ j =>
      have hJ : j < rest.length := by simpa using hj
      cases i with
      | zero =>
        change Above R (rest.getD j [])
        cases j with
        | zero =>
          cases rest <;> exact habove
        | succ j =>
          have htail := ih (i := 0) (j := j + 1) (by omega) hJ
          have head_eq : rest.headD [] = rest.getD 0 [] := by cases rest <;> rfl
          exact above_trans (head_eq ▸ habove) htail
      | succ i =>
        change Above (rest.getD i []) (rest.getD j [])
        exact ih (by omega) hJ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4858-L4865 (via LTS Wiki)
theorem row_nonempty {rows : List (List ℕ)} (good : Semistandard rows) {R : List ℕ}
    (hR : R ∈ rows) : R ≠ [] := by
  induction good with
  | nil => simp at hR
  | @cons row tail hne _ _ _ ih =>
    rcases List.mem_cons.mp hR with rfl | ht
    · exact hne
    · exact ih ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4867-L4874 (via LTS Wiki)
theorem rows_sorted {rows : List (List ℕ)} (good : Semistandard rows) {R : List ℕ}
    (hR : R ∈ rows) : R.Pairwise (· ≤ ·) := by
  induction good with
  | nil => simp at hR
  | @cons row tail _ hsort _ _ ih =>
    rcases List.mem_cons.mp hR with rfl | ht
    · exact hsort
    · exact ih ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4876-L4883 (via LTS Wiki)
theorem lengths_sorted {rows : List (List ℕ)} (good : Semistandard rows) :
    (rows.map List.length).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hj' : j < rows.length := by simpa using hj
  have h := (above_at good hij hj').1
  simpa only [List.getElem_map, List.getD_eq_getElem rows [] (hij.trans hj'),
    List.getD_eq_getElem rows [] hj'] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4885-L4890 (via LTS Wiki)
private theorem getD_le_all (L : List ℕ) {a : ℕ} (h : ∀ x ∈ L, x ≤ a) (i : ℕ) : L.getD i 0 ≤ a := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem L 0 hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default L 0 (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4892-L4916 (via LTS Wiki)
theorem threshold {L : List ℕ} (sorted : L.Pairwise (· ≥ ·)) {j : ℕ} (hj : 0 < j) (i : ℕ) :
    i < (L.filter (fun a => decide (j ≤ a))).length ↔ j ≤ L.getD i 0 := by
  induction L generalizing i with
  | nil => simp [hj.not_ge]
  | cons a L ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp sorted
    by_cases ha : j ≤ a
    · cases i with
      | zero => simp [ha]
      | succ i => simpa [ha] using ih htail i
    · have hn : L.filter (fun k => decide (j ≤ k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have hlt : b < j := (hhead b hb).trans_lt (Nat.lt_of_not_ge ha)
        simpa using hlt
      have hvalue : (a :: L).getD i 0 ≤ a := getD_le_all _ (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact hhead b hb) i
      have hv : ¬ j ≤ (a :: L).getD i 0 := fun h => ha (h.trans hvalue)
      have hfilter : (a :: L).filter (fun k => decide (j ≤ k)) = [] := by simp [ha, hn]
      rw [hfilter]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff]
      exact hv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4918-L4922 (via LTS Wiki)
private theorem reading_length (rows : List (List ℕ)) :
    (reading rows).length = (rows.map List.length).sum := by
  induction rows with
  | nil => rfl
  | cons R rest ih => simp [ih, Nat.add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4924-L4931 (via LTS Wiki)
def partition {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n) :
    Nat.Partition n where
  parts := ↑(rows.map List.length)
  parts_pos := by
    intro j hj
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp (by simpa using hj)
    exact List.length_pos_iff.mpr (row_nonempty good hR)
  parts_sum := by simpa using (reading_length rows).symm.trans size

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4933-L4962 (via LTS Wiki)
theorem row_eq {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (i : ℕ) : row (partition rows good size) i = (rows.map List.length).getD i 0 := by
  let p := partition rows good size
  let a := (rows.map List.length).getD i 0
  have hn : a ≤ n := by
    by_cases hi : i < (rows.map List.length).length
    · have hmem : a ∈ p.parts := by
        change (rows.map List.length).getD i 0 ∈ (↑(rows.map List.length) : Multiset ℕ)
        rw [Multiset.mem_coe, List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem _
      exact p.le_of_mem_parts hmem
    · change (rows.map List.length).getD i 0 ≤ n
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
      exact Nat.zero_le _
  have hshape : ((Finset.Icc 1 n).filter (fun j => i < (p.parts.filter (fun x => j ≤ x)).card)) =
      Finset.Icc 1 a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hcount : (p.parts.filter (fun x => j ≤ x)).card =
        ((rows.map List.length).filter (fun x => decide (j ≤ x))).length := by
      rfl
    rw [hcount]
    constructor
    · rintro ⟨⟨hj, _⟩, h⟩
      exact ⟨hj, (threshold (lengths_sorted good) hj i).mp h⟩
    · rintro ⟨hj, hja⟩
      exact ⟨⟨hj, hja.trans hn⟩, (threshold (lengths_sorted good) hj i).mpr hja⟩
  change (Finset.filter _ _).card = a
  rw [hshape]
  simp [Nat.card_Icc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4964-L4966 (via LTS Wiki)
def layout : List (List ℕ) → List (ℕ × ℕ)
  | [] => []
  | R :: rest => (layout rest).map (fun c => (c.1 + 1, c.2)) ++ (List.range R.length).map (fun j => (0, j))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4968-L4971 (via LTS Wiki)
theorem layout_length (rows : List (List ℕ)) : (layout rows).length = (reading rows).length := by
  induction rows with
  | nil => rfl
  | cons R rest ih => simp [layout, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4973-L4982 (via LTS Wiki)
theorem mem_layout (rows : List (List ℕ)) (i j : ℕ) :
    (i, j) ∈ layout rows ↔ j < (rows.map List.length).getD i 0 := by
  induction rows generalizing i with
  | nil => simp [layout]
  | cons R rest ih =>
    cases i with
    | zero =>
      simp [layout, List.mem_map]
    | succ i =>
      simp [layout, List.mem_map, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4984-L4984 (via LTS Wiki)
private def ReadsBefore (a b : ℕ × ℕ) : Prop := b.1 < a.1 ∨ a.1 = b.1 ∧ a.2 < b.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L4986-L4999 (via LTS Wiki)
private theorem layout_sorted (rows : List (List ℕ)) : (layout rows).Pairwise ReadsBefore := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons R rest ih =>
    rw [layout, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp (by intro a b h; simpa [ReadsBefore] using h)
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun h => Or.inr ⟨rfl, h⟩)
    · intro a ha b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      exact Or.inl (Nat.succ_pos _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5001-L5002 (via LTS Wiki)
theorem layout_nodup (rows : List (List ℕ)) : (layout rows).Nodup :=
  (layout_sorted rows).imp (fun h hEq => by subst hEq; simp [ReadsBefore] at h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5004-L5007 (via LTS Wiki)
theorem layout_before (rows : List (List ℕ)) {i j : Fin (layout rows).length} (h : i < j) :
    ((layout rows).get j).1 < ((layout rows).get i).1 ∨
      ((layout rows).get i).1 = ((layout rows).get j).1 ∧ ((layout rows).get i).2 < ((layout rows).get j).2 :=
  (List.pairwise_iff_get.mp (layout_sorted rows)) i j h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5009-L5010 (via LTS Wiki)
def entry (rows : List (List ℕ)) (c : ℕ × ℕ) : ℕ :=
  (rows.getD c.1 []).getD c.2 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5012-L5016 (via LTS Wiki)
private theorem all_entries (R : List ℕ) : (List.range R.length).map (fun j => R.getD j 0) = R := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem R 0 hj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5018-L5024 (via LTS Wiki)
theorem reading_entries (rows : List (List ℕ)) : (layout rows).map (entry rows) = reading rows := by
  induction rows with
  | nil => rfl
  | cons R rest ih =>
    have hleft : (entry (R :: rest)) ∘ (fun c : ℕ × ℕ => (c.1 + 1, c.2)) = entry rest := rfl
    have hright : (entry (R :: rest)) ∘ (fun j : ℕ => (0, j)) = fun j => R.getD j 0 := rfl
    simp only [layout, List.map_append, List.map_map, hleft, hright, ih, all_entries, RowInsertion.reading_cons]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5026-L5041 (via LTS Wiki)
theorem layout_cells {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (c : ℕ × ℕ) : c ∈ layout rows ↔ c ∈ cells (partition rows good size) := by
  rcases c with ⟨i,j⟩
  rw [mem_layout, ← row_eq rows good size]
  let p := partition rows good size
  refine ⟨fun h => ?_, fun h => (Finset.mem_filter.mp h).2⟩
  have hi : i < n := by
    by_contra! hni
    have hz := PartitionTransfers.row_zero p hni
    change j < row p i at h
    omega
  have hrow : row p i ≤ n := by
    unfold row
    exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr (h.trans_le hrow)⟩, h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5043-L5047 (via LTS Wiki)
def readOrder {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n) :
    Fin n ≃ cells (partition rows good size) :=
  (finCongr ((layout_length rows).trans size).symm).trans
    ((List.Nodup.getEquiv (layout rows) (layout_nodup rows)).trans
      (Equiv.subtypeEquivRight fun c => layout_cells rows good size c))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5049-L5051 (via LTS Wiki)
theorem readOrder_value {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (i : Fin n) :
    (readOrder rows good size i).val = (layout rows).get (finCongr ((layout_length rows).trans size).symm i) := rfl

end TableauLayout

/-! Greene's cover theorem for words in the exact Kostka catalogue statement. -/

namespace GreeneCover

open scoped BigOperators
open OMA.S_mo_506584 (cells row)
open RowInsertion (reading insert)
open InsertionTableau (Semistandard)
open KnuthRows (Equivalent context)
open KnuthWordCover (ofList realizable)
open TableauLayout (partition entry layout layout_length layout_cells readOrder readOrder_value)
open CoverTransport (isCover selected)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5068-L5077 (via LTS Wiki)
private theorem normal_form (suffix : List ℕ) (rows : List (List ℕ)) (good : Semistandard rows) :
    ∃ next : List (List ℕ), Semistandard next ∧ Equivalent (reading rows ++ suffix) (reading next) := by
  induction suffix generalizing rows with
  | nil => exact ⟨rows, good, by simpa only [List.append_nil] using Relation.EqvGen.refl (reading rows)⟩
  | cons x suffix ih =>
    have nextGood := InsertionTableau.insertion good x
    obtain ⟨next, hnext, he⟩ := ih (insert x rows) nextGood
    have one := RowInsertion.reading_equiv x rows (fun _ h => TableauLayout.rows_sorted good h)
    have first := context [] suffix one
    exact ⟨next, hnext, Relation.EqvGen.trans _ _ _ (by simpa [List.append_assoc] using first) he⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5079-L5087 (via LTS Wiki)
private theorem row_valid {rows : List (List ℕ)} {i j : ℕ} (h : (i,j) ∈ layout rows) :
    i < rows.length ∧ j < (rows.getD i []).length := by
  have hlen := (TableauLayout.mem_layout rows i j).mp h
  have hm : (rows.map List.length).getD i 0 = (rows.getD i []).length := List.getD_map rows [] List.length
  rw [hm] at hlen
  refine ⟨?_, hlen⟩
  by_contra! hnot
  rw [List.getD_eq_default _ _ hnot] at hlen
  simp at hlen

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5089-L5095 (via LTS Wiki)
private theorem row_order {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n)
    (i j : Fin n) (hij : i < j) :
    (readOrder rows good size j).val.1 < (readOrder rows good size i).val.1 ∨
      (readOrder rows good size i).val.1 = (readOrder rows good size j).val.1 ∧
        (readOrder rows good size i).val.2 < (readOrder rows good size j).val.2 := by
  simp only [readOrder_value]
  exact TableauLayout.layout_before rows hij

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5097-L5109 (via LTS Wiki)
theorem read_values {n : ℕ} (rows : List (List ℕ)) (good : Semistandard rows) (size : (reading rows).length = n) :
    (ofList (reading rows) : Fin n → ℕ) = fun i => entry rows (readOrder rows good size i).val := by
  funext i
  rw [readOrder_value]
  unfold ofList
  have h : i.val < ((layout rows).map (entry rows)).length := by
    simpa [TableauLayout.layout_length, size] using i.isLt
  calc
    _ = ((layout rows).map (entry rows)).getD i.val 0 :=
      congrArg (fun word : List ℕ => word.getD i.val 0) (TableauLayout.reading_entries rows).symm
    _ = _ := by
      rw [List.getD_eq_getElem _ _ h, List.getElem_map]
      rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5111-L5128 (via LTS Wiki)
theorem entry_mono_rows {n : ℕ} {rows : List (List ℕ)} {good : Semistandard rows}
    {size : (reading rows).length = n} (c d : cells (partition rows good size))
    (hsame : c.val.1 = d.val.1) (hcol : c.val.2 ≤ d.val.2) : entry rows c.val ≤ entry rows d.val := by
  have hd := row_valid ((layout_cells rows good size d.val).mpr d.prop)
  let R := rows.getD d.val.1 []
  have hmem : R ∈ rows := by
    change rows.getD d.val.1 [] ∈ rows
    rw [List.getD_eq_getElem _ _ hd.1]
    exact List.getElem_mem _
  have hsorted := TableauLayout.rows_sorted good hmem
  unfold entry
  rw [hsame]
  change R.getD c.val.2 0 ≤ R.getD d.val.2 0
  have hr : d.val.2 < R.length := hd.2
  rcases lt_or_eq_of_le hcol with hlt | heq
  · rw [List.getD_eq_getElem _ _ (hlt.trans hr), List.getD_eq_getElem _ _ hr]
    exact (List.pairwise_iff_getElem.mp hsorted) _ _ (hlt.trans hr) hr hlt
  · rw [heq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5130-L5136 (via LTS Wiki)
theorem entry_strict_columns {n : ℕ} {rows : List (List ℕ)} {good : Semistandard rows}
    {size : (reading rows).length = n} (c d : cells (partition rows good size))
    (hsame : c.val.2 = d.val.2) (hrow : c.val.1 < d.val.1) : entry rows c.val < entry rows d.val := by
  have hd := row_valid ((layout_cells rows good size d.val).mpr d.prop)
  unfold entry
  rw [hsame]
  exact (TableauLayout.above_at good hrow hd.1).2 _ hd.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5138-L5154 (via LTS Wiki)
theorem covers_of_model {n : ℕ} {raw : List ℕ} {rows : List (List ℕ)}
    (good : Semistandard rows) (heq : Equivalent raw (reading rows)) (hraw : raw.length = n)
    (size : (reading rows).length = n) (r : ℕ) (hr : r ≤ n) :
    (∀ mark : Fin n → Option (Fin r), isCover (ofList raw) mark →
      (selected mark).card ≤ ∑ i ∈ Finset.range r, row (partition rows good size) i) ∧
    ∃ mark : Fin n → Option (Fin r), isCover (ofList raw) mark ∧
      (selected mark).card = ∑ i ∈ Finset.range r, row (partition rows good size) i := by
  have shapes := TableauCover.row_word (partition rows good size) (fun c => entry rows c.val)
    entry_mono_rows entry_strict_columns (readOrder rows good size) (row_order rows good size) r hr
  have transfer (k : ℕ) := KnuthWordCover.preserves heq hraw r k
  simp only [read_values rows good size] at transfer
  refine ⟨?_, ?_⟩
  · intro mark hmark
    obtain ⟨next, hn, hc⟩ := (transfer (selected mark).card).mp ⟨mark, hmark, rfl⟩
    exact hc ▸ shapes.1 _ hn
  · obtain ⟨mark, hmark, hc⟩ := shapes.2
    exact (transfer _).mpr ⟨mark, hmark, hc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/mo-506584.lean#L5156-L5175 (via LTS Wiki)
theorem exists_shape (n : ℕ) (w : Fin n → Fin n) :
    ∃ p : Nat.Partition n, ∀ r ≤ n,
      (∀ mark : Fin n → Option (Fin r), isCover (fun i => (w i).val) mark →
        (selected mark).card ≤ ∑ i ∈ Finset.range r, row p i) ∧
      ∃ mark : Fin n → Option (Fin r), isCover (fun i => (w i).val) mark ∧
        (selected mark).card = ∑ i ∈ Finset.range r, row p i := by
  let raw := List.ofFn (fun i => (w i).val)
  have hraw : raw.length = n := List.length_ofFn
  obtain ⟨rows, good, eqv⟩ := normal_form raw [] Semistandard.nil
  have hsame : Equivalent raw (reading rows) := by simpa [reading] using eqv
  have hsize : (reading rows).length = n := (KnuthWordCover.length_eq hsame).symm.trans hraw
  have fromList : (ofList raw : Fin n → ℕ) = fun i => (w i).val := by
    funext i
    unfold ofList
    rw [List.getD_eq_getElem _ _ (by simpa [hraw] using i.isLt)]
    simp [raw]
  let p := partition rows good hsize
  refine ⟨p, ?_⟩
  intro r hr
  simpa only [fromList] using covers_of_model good hsame hraw hsize r hr

end GreeneCover

theorem OMA.solution : OMA.R_mo_506584_R3.H1 :=
  GreeneCover.exists_shape
