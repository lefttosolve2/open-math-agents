import OMAStatements.S_mo_82353
-- Credit: @hooplajoop (thanking @g-chauvel, @SantaDemolisher, @saphitv, @lukisp2, @perturbedmuffin)

open OMA.S_mo_82353

namespace MO82353

def stepR (s : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  ((rowInsert x s.1).1, s.2 ++ (rowInsert x s.1).2.toList)

def rowP (w : List ℕ) : List ℕ × List ℕ := w.foldl stepR ([], [])

lemma rowP_nil : rowP [] = ([], []) := rfl

lemma rowP_append (w : List ℕ) (x : ℕ) : rowP (w ++ [x]) = stepR (rowP w) x := by
  simp [rowP, List.foldl_append]

lemma ins_fold (w : List ℕ) : ∀ (r : List ℕ) (T : List (List ℕ)),
    w.foldl (fun T x => schenstedInsert x T) (r :: T) =
      (w.foldl stepR (r, [])).1 ::
        ((w.foldl stepR (r, [])).2.foldl (fun T x => schenstedInsert x T) T) := by
  induction w using List.reverseRecOn with
  | nil => intro r T; simp
  | append_singleton w x ih =>
    intro r T
    rw [List.foldl_append, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, stepR]
    rcases h : rowInsert x (w.foldl stepR (r, [])).1 with ⟨r', _ | y⟩
    · simp [schenstedInsert, h]
    · simp [schenstedInsert, h, List.foldl_append]

lemma P_eq (w : List ℕ) (hw : w ≠ []) :
    insertionTableau w = (rowP w).1 :: insertionTableau (rowP w).2 := by
  obtain ⟨x, w', rfl⟩ := List.exists_cons_of_ne_nil hw
  unfold insertionTableau rowP
  simp only [List.foldl_cons]
  have h1 : schenstedInsert x [] = [x] :: [] := rfl
  have h2 : stepR ([], []) x = ([x], []) := rfl
  rw [h1, h2, ins_fold]

lemma entry_one (w : List ℕ) (n : ℕ) :
    entry (insertionTableau w) 1 n = (rowP w).1.getD (n-1) 0 := by
  by_cases hw : w = []
  · subst hw; rfl
  · rw [P_eq w hw]; simp [entry]

lemma entry_succ (w : List ℕ) (m n : ℕ) (hm : 1 ≤ m) :
    entry (insertionTableau w) (m+1) n = entry (insertionTableau (rowP w).2) m n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  by_cases hw : w = []
  · subst hw; simp [entry, insertionTableau, rowP]
  · rw [P_eq w hw]; simp [entry]

/-! rowInsert basics -/

lemma rowInsert_perm (x : ℕ) : ∀ r : List ℕ,
    ((rowInsert x r).1 ++ (rowInsert x r).2.toList).Perm (x :: r)
  | [] => by simp [rowInsert]
  | y :: r => by
    by_cases h : x < y
    · simp only [rowInsert, h, if_true, Option.toList_some, List.cons_append]
      exact List.Perm.cons x (List.perm_append_singleton y r)
    · simp only [rowInsert, h, if_false, List.cons_append]
      exact ((rowInsert_perm x r).cons y).trans (List.Perm.swap x y r)

lemma rowInsert_none_eq (x : ℕ) : ∀ r : List ℕ, (rowInsert x r).2 = none →
    (rowInsert x r).1 = r ++ [x] ∧ ∀ y ∈ r, ¬ x < y
  | [] => by simp [rowInsert]
  | y :: r => by
    by_cases h : x < y
    · simp [rowInsert, h]
    · simp only [rowInsert, h, if_false]
      intro h2
      obtain ⟨h3, h4⟩ := rowInsert_none_eq x r h2
      refine ⟨by simp [h3], ?_⟩
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h
      · exact h4 a ha

lemma rowInsert_some_of (x : ℕ) : ∀ r : List ℕ, (∃ y ∈ r, x < y) →
    ∃ z, (rowInsert x r).2 = some z
  | [] => by simp
  | y :: r => by
    intro hex
    by_cases h : x < y
    · simp [rowInsert, h]
    · simp only [rowInsert, h, if_false]
      apply rowInsert_some_of x r
      obtain ⟨a, ha, hxa⟩ := hex
      rcases List.mem_cons.1 ha with rfl | ha
      · exact absurd hxa h
      · exact ⟨a, ha, hxa⟩

lemma rowInsert_some_spec (x z : ℕ) : ∀ r : List ℕ, (rowInsert x r).2 = some z →
    x < z ∧ z ∈ r ∧ (r.Pairwise (· < ·) → ∀ y ∈ r, x < y → z ≤ y)
  | [] => by simp [rowInsert]
  | y :: r => by
    by_cases h : x < y
    · simp only [rowInsert, h, if_true, Option.some.injEq]
      rintro rfl
      refine ⟨h, List.mem_cons_self .., ?_⟩
      intro hr a ha _
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_rfl
      · exact le_of_lt (List.rel_of_pairwise_cons hr ha)
    · simp only [rowInsert, h, if_false]
      intro h2
      obtain ⟨h3, h4, h5⟩ := rowInsert_some_spec x z r h2
      refine ⟨h3, List.mem_cons_of_mem _ h4, ?_⟩
      intro hr a ha hxa
      rcases List.mem_cons.1 ha with rfl | ha
      · exact absurd hxa h
      · exact h5 (List.pairwise_cons.1 hr).2 a ha hxa

lemma rowInsert_sorted (x : ℕ) : ∀ r : List ℕ, r.Pairwise (· < ·) → x ∉ r →
    (rowInsert x r).1.Pairwise (· < ·)
  | [] => fun _ _ => by simp [rowInsert]
  | y :: r => fun hr hx => by
    by_cases h : x < y
    · simp only [rowInsert, h, if_true]
      rw [List.pairwise_cons] at hr ⊢
      exact ⟨fun a ha => lt_trans h (hr.1 a ha), hr.2⟩
    · simp only [rowInsert, h, if_false]
      rw [List.pairwise_cons] at hr ⊢
      have hyx : y < x := by
        have : y ≠ x := fun e => hx (e ▸ List.mem_cons_self ..)
        omega
      refine ⟨?_, rowInsert_sorted x r hr.2 (fun h' => hx (List.mem_cons_of_mem _ h'))⟩
      intro a ha
      have := (rowInsert_perm x r).subset (List.mem_append_left _ ha)
      rcases List.mem_cons.1 this with rfl | h2
      · exact hyx
      · exact hr.1 a h2

lemma rowInsert_filter_gt (x d : ℕ) (hx : d < x) : ∀ r : List ℕ,
    (rowInsert x r).1.filter (· ≤ d) = r.filter (· ≤ d) ∧
      (rowInsert x r).2.toList.filter (· ≤ d) = []
  | [] => by simp [rowInsert]; omega
  | y :: r => by
    by_cases h : x < y
    · have hy : ¬ y ≤ d := by omega
      have hx' : ¬ x ≤ d := by omega
      simp only [rowInsert, h, if_true, Option.toList_some]
      simp [hy, hx']
    · simp only [rowInsert, h, if_false]
      obtain ⟨h1, h2⟩ := rowInsert_filter_gt x d hx r
      refine ⟨?_, h2⟩
      simp only [List.filter_cons, h1]

lemma filter_nil_of_gt (d : ℕ) (r : List ℕ) (h : ∀ a ∈ r, d < a) :
    r.filter (· ≤ d) = [] := by
  rw [List.filter_eq_nil_iff]
  intro a ha; have := h a ha; simp; omega

lemma rowInsert_filter_le (x d : ℕ) (hx : x ≤ d) : ∀ r : List ℕ, r.Pairwise (· < ·) →
    (rowInsert x r).1.filter (· ≤ d) = (rowInsert x (r.filter (· ≤ d))).1 ∧
      (rowInsert x r).2.toList.filter (· ≤ d) = (rowInsert x (r.filter (· ≤ d))).2.toList
  | [] => fun _ => by simp [rowInsert]; omega
  | y :: r => fun hr => by
    have hr' := List.pairwise_cons.1 hr
    by_cases h : x < y
    · by_cases hy : y ≤ d
      · simp [rowInsert, h, List.filter_cons, hy]; omega
      · have hf : r.filter (· ≤ d) = [] :=
          filter_nil_of_gt d r (fun a ha => by have := hr'.1 a ha; omega)
        simp [rowInsert, h, List.filter_cons, hy, hf]; omega
    · have hy : y ≤ d := by omega
      obtain ⟨h1, h2⟩ := rowInsert_filter_le x d hx r hr'.2
      simp [rowInsert, h, hy, h1, h2]

/-! rowP invariants -/

lemma rowP_perm (w : List ℕ) : ((rowP w).1 ++ (rowP w).2).Perm w := by
  induction w using List.reverseRecOn with
  | nil => simp [rowP]
  | append_singleton w x ih =>
    rw [rowP_append]
    have h1 := rowInsert_perm x (rowP w).1
    rw [List.perm_iff_count] at ih h1 ⊢
    intro a
    have e1 := ih a
    have e2 := h1 a
    simp only [stepR, List.count_append, List.count_cons, List.count_nil] at e1 e2 ⊢
    omega

lemma rowP_sub (w : List ℕ) {a : ℕ} : a ∈ (rowP w).1 ∨ a ∈ (rowP w).2 ↔ a ∈ w := by
  rw [← List.mem_append]; exact (rowP_perm w).mem_iff

lemma rowP_row_sub (w : List ℕ) {a : ℕ} (h : a ∈ (rowP w).1) : a ∈ w :=
  (rowP_sub w).1 (Or.inl h)

lemma rowP_b_sub (w : List ℕ) {a : ℕ} (h : a ∈ (rowP w).2) : a ∈ w :=
  (rowP_sub w).1 (Or.inr h)

lemma rowP_nodup (w : List ℕ) (hw : w.Nodup) : ((rowP w).1 ++ (rowP w).2).Nodup :=
  (rowP_perm w).nodup_iff.2 hw

lemma rowP_b_nodup (w : List ℕ) (hw : w.Nodup) : (rowP w).2.Nodup :=
  (List.nodup_append.1 (rowP_nodup w hw)).2.1

lemma rowP_sorted (w : List ℕ) (hw : w.Nodup) : (rowP w).1.Pairwise (· < ·) := by
  induction w using List.reverseRecOn with
  | nil => simp [rowP]
  | append_singleton w x ih =>
    rw [rowP_append]
    have hw' : w.Nodup := (List.nodup_append.1 hw).1
    have hx : x ∉ w := by
      intro h; have := (List.nodup_append.1 hw).2.2 x h x (List.mem_singleton_self x); simp at this
    exact rowInsert_sorted x _ (ih hw') (fun h => hx (rowP_row_sub w h))

lemma rowP_filter (w : List ℕ) (hw : w.Nodup) (d : ℕ) :
    rowP (w.filter (· ≤ d)) = ((rowP w).1.filter (· ≤ d), (rowP w).2.filter (· ≤ d)) := by
  induction w using List.reverseRecOn with
  | nil => simp [rowP]
  | append_singleton w x ih =>
    have hw' : w.Nodup := (List.nodup_append.1 hw).1
    rw [List.filter_append, rowP_append]
    by_cases hxd : x ≤ d
    · have : [x].filter (· ≤ d) = [x] := by simp [hxd]
      rw [this, rowP_append, ih hw']
      obtain ⟨h1, h2⟩ := rowInsert_filter_le x d hxd _ (rowP_sorted w hw')
      simp only [stepR, List.filter_append, h1, h2]
    · have : [x].filter (· ≤ d) = [] := by simp [hxd]
      rw [this, List.append_nil, ih hw']
      obtain ⟨h1, h2⟩ := rowInsert_filter_gt x d (by omega) (rowP w).1
      simp only [stepR, List.filter_append, h1, h2, List.append_nil]

lemma getD_filter (d : ℕ) : ∀ (r : List ℕ) (i : ℕ), r.Pairwise (· < ·) → (∀ a ∈ r, 0 < a) →
    ((1 ≤ r.getD i 0 ∧ r.getD i 0 ≤ d) ↔ (r.filter (· ≤ d)).getD i 0 ≠ 0)
  | [], i => by simp
  | a :: r, i => by
    intro hr hpos
    have hr' := List.pairwise_cons.1 hr
    by_cases had : a ≤ d
    · have hf : (a :: r).filter (· ≤ d) = a :: r.filter (· ≤ d) := by simp [had]
      rw [hf]
      cases i with
      | zero =>
        have := hpos a (List.mem_cons_self ..)
        simp; omega
      | succ k =>
        simp only [List.getD_cons_succ]
        exact getD_filter d r k hr'.2 (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
    · have hf : (a :: r).filter (· ≤ d) = [] :=
        filter_nil_of_gt d _ (fun b hb => by
          rcases List.mem_cons.1 hb with rfl | hb
          · omega
          · have := hr'.1 b hb; omega)
      rw [hf]
      simp only [List.getD_nil, ne_eq, not_true_eq_false, iff_false, not_and, not_le]
      intro h1
      by_cases hi : i < (a :: r).length
      · rw [List.getD_eq_getElem _ _ hi] at h1 ⊢
        have hm : (a :: r)[i] ∈ a :: r := List.getElem_mem hi
        rcases List.mem_cons.1 hm with h | h
        · rw [h]; omega
        · have := hr'.1 _ h; omega
      · rw [List.getD_eq_default _ _ (by omega)] at h1; omega

theorem EC : ∀ m : ℕ, 1 ≤ m → ∀ (w : List ℕ) (n d : ℕ), w.Nodup → (∀ a ∈ w, 0 < a) →
    ((1 ≤ entry (insertionTableau w) m n ∧ entry (insertionTableau w) m n ≤ d) ↔
      entry (insertionTableau (w.filter (· ≤ d))) m n ≠ 0) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro w n d hw hpos
    rw [entry_one, entry_one, rowP_filter w hw d]
    exact getD_filter d _ _ (rowP_sorted w hw) (fun a ha => hpos a (rowP_row_sub w ha))
  | succ m hm ih =>
    intro w n d hw hpos
    rw [entry_succ _ _ _ hm, entry_succ _ _ _ hm, rowP_filter w hw d]
    exact ih _ n d (rowP_b_nodup w hw) (fun a ha => hpos a (rowP_b_sub w ha))

theorem entry_mem : ∀ m : ℕ, 1 ≤ m → ∀ (w : List ℕ) (n : ℕ),
    entry (insertionTableau w) m n ≠ 0 → entry (insertionTableau w) m n ∈ w := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro w n h
    rw [entry_one] at h ⊢
    apply rowP_row_sub w
    by_cases hi : n - 1 < (rowP w).1.length
    · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    · rw [List.getD_eq_default _ _ (by omega)] at h; exact absurd rfl h
  | succ m hm ih =>
    intro w n h
    rw [entry_succ _ _ _ hm] at h ⊢
    exact rowP_b_sub w (ih _ n h)


/-! ## Part B : permutations as lists -/

def Ld (d : ℕ) : List ℕ := (List.range' 1 d).reverse

lemma Ld_succ (d : ℕ) : Ld (d+1) = (d+1) :: Ld d := by
  simp [Ld, List.range'_concat, Nat.add_comm]

lemma mem_Ld {d a : ℕ} : a ∈ Ld d ↔ 1 ≤ a ∧ a ≤ d := by
  simp only [Ld, List.mem_reverse, List.mem_range'_1]; constructor <;> intro h <;> omega

lemma Ld_nodup (d : ℕ) : (Ld d).Nodup := by
  simp [Ld, List.nodup_range']

lemma Ld_length (d : ℕ) : (Ld d).length = d := by simp [Ld]

def SL (d : ℕ) : List (List ℕ) := (Ld d).permutations'

def S (d : ℕ) : Finset (List ℕ) := (SL d).toFinset

lemma SL_nodup (d : ℕ) : (SL d).Nodup :=
  (List.permutations_perm_permutations' _).nodup_iff.1 (List.nodup_permutations _ (Ld_nodup d))

lemma mem_S {d : ℕ} {l : List ℕ} : l ∈ S d ↔ l.Perm (Ld d) := by
  simp [S, SL, List.mem_permutations']

lemma sum_S {β : Type*} [AddCommMonoid β] (d : ℕ) (f : List ℕ → β) :
    ∑ l ∈ S d, f l = ((SL d).map f).sum := List.sum_toFinset f (SL_nodup d)

lemma card_S (d : ℕ) : (S d).card = d.factorial := by
  rw [S, List.toFinset_card_of_nodup (SL_nodup d), SL,
    ← (List.permutations_perm_permutations' _).length_eq, List.length_permutations, Ld_length]

lemma S_nodup {d : ℕ} {l : List ℕ} (h : l ∈ S d) : l.Nodup :=
  (mem_S.1 h).nodup_iff.2 (Ld_nodup d)

lemma S_mem {d : ℕ} {l : List ℕ} (h : l ∈ S d) {a : ℕ} : a ∈ l ↔ 1 ≤ a ∧ a ≤ d := by
  rw [(mem_S.1 h).mem_iff, mem_Ld]

lemma S_length {d : ℕ} {l : List ℕ} (h : l ∈ S d) : l.length = d := by
  rw [(mem_S.1 h).length_eq, Ld_length]

lemma perm'Aux_eq (x : ℕ) (s : List ℕ) :
    List.permutations'Aux x s = (List.range (s.length + 1)).map (fun j => s.insertIdx j x) := by
  apply List.ext_getElem
  · simp [List.length_permutations'Aux]
  · intro n h1 h2
    rw [List.getElem_permutations'Aux]; simp

lemma list_sum_range {β : Type*} [AddCommMonoid β] (g : ℕ → β) (n : ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma list_sum_flatMap {β : Type*} [AddCommMonoid β] (L : List (List ℕ))
    (g : List ℕ → List (List ℕ)) (f : List ℕ → β) :
    ((L.flatMap g).map f).sum = (L.map (fun l => ((g l).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem GT {β : Type*} [AddCommMonoid β] (d : ℕ) (f : List ℕ → β) :
    ∑ l ∈ S (d+1), f l = ∑ l ∈ S d, ∑ j ∈ Finset.range (d+1), f (l.insertIdx j (d+1)) := by
  rw [sum_S, sum_S, SL, Ld_succ, List.permutations', list_sum_flatMap, ← SL]
  congr 1
  apply List.map_congr_left
  intro l hl
  have hlen : l.length = d := S_length (List.mem_toFinset.2 hl)
  rw [perm'Aux_eq, List.map_map, hlen]
  exact list_sum_range _ _

lemma insertIdx_filter (p : ℕ → Bool) (a : ℕ) (ha : p a = false) :
    ∀ (l : List ℕ) (j : ℕ), (l.insertIdx j a).filter p = l.filter p
  | l, 0 => by simp [List.insertIdx_zero, ha]
  | [], j+1 => by simp [List.insertIdx_succ_nil]
  | b :: l, j+1 => by
    rw [List.insertIdx_succ_cons, List.filter_cons, List.filter_cons, insertIdx_filter p a ha l j]

theorem proj {β : Type*} [AddCommMonoid β] (g : List ℕ → β) (d : ℕ) :
    ∀ N, d ≤ N → (d.factorial) • ∑ l ∈ S N, g (l.filter (· ≤ d)) =
      (N.factorial) • ∑ l ∈ S d, g l := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [List.filter_eq_self.2]
    intro a ha; have := (S_mem hl).1 ha; simp; omega
  | succ N hN ih =>
    rw [GT]
    have : ∀ l ∈ S N, ∑ j ∈ Finset.range (N+1), g ((l.insertIdx j (N+1)).filter (· ≤ d)) =
        (N+1) • g (l.filter (· ≤ d)) := by
      intro l _
      rw [Finset.sum_congr rfl (fun j _ => by rw [insertIdx_filter _ _ (by simp; omega)])]
      simp
    rw [Finset.sum_congr rfl this, ← Finset.smul_sum, smul_comm, ih, smul_smul, Nat.factorial_succ]

theorem perm_bridge {β : Type*} [AddCommMonoid β] (N : ℕ) (f : List ℕ → β) :
    ∑ σ : Equiv.Perm (Fin N), f (List.ofFn fun k => (σ k : ℕ) + 1) = ∑ l ∈ S N, f l := by
  apply Finset.sum_bij (fun σ _ => List.ofFn fun k => (σ k : ℕ) + 1)
  · intro σ _
    rw [mem_S, List.perm_ext_iff_of_nodup _ (Ld_nodup N)]
    · intro a
      rw [mem_Ld, List.mem_ofFn]
      constructor
      · rintro ⟨k, rfl⟩; have := (σ k).isLt; omega
      · intro ha
        refine ⟨σ.symm ⟨a - 1, by omega⟩, ?_⟩
        simp; omega
    · rw [List.nodup_ofFn]
      intro i j h
      simp only [add_left_inj] at h
      exact σ.injective (Fin.ext h)
  · intro σ₁ _ σ₂ _ h
    have h2 := List.ofFn_injective h
    ext k
    have := congrFun h2 k
    simp only [add_left_inj] at this
    exact this
  · intro l hl
    have hlen := S_length hl
    have hmem := fun k : Fin N => (S_mem hl).1 (List.getElem_mem (show k.1 < l.length by omega))
    let g : Fin N → Fin N := fun k => ⟨l[k.1]'(by omega) - 1, by have := hmem k; omega⟩
    have ginj : Function.Injective g := by
      intro i j h
      simp only [g, Fin.mk.injEq] at h
      have h1 := hmem i; have h2 := hmem j
      have : l[i.1]'(by omega) = l[j.1]'(by omega) := by omega
      exact Fin.ext ((S_nodup hl).getElem_inj_iff.1 this)
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Equiv.ofBijective_apply, g]
      have := hmem ⟨i, by simpa using h1⟩
      simp only at this
      omega
  · intro σ _; rfl

noncomputable def pAbs (m n : ℕ) (u : List ℕ) : ℝ :=
  if entry (insertionTableau u) m n = 0 then 1 else 0

noncomputable def p (m n d : ℕ) : ℝ := (∑ l ∈ S d, pAbs m n l) / (d.factorial : ℝ)

lemma pointwise (N m n : ℕ) (hm : 1 ≤ m) (l : List ℕ) (hl : l ∈ S N) :
    (entry (insertionTableau l) m n : ℝ) =
      (∑ d ∈ Finset.range N, pAbs m n (l.filter (· ≤ d))) - N * pAbs m n l := by
  set x := entry (insertionTableau l) m n with hx
  have hpos : ∀ a ∈ l, 0 < a := fun a ha => by have := (S_mem hl).1 ha; omega
  have key : ∀ d, pAbs m n (l.filter (· ≤ d)) = if 1 ≤ x ∧ x ≤ d then 0 else 1 := by
    intro d
    have := EC m hm l n d (S_nodup hl) hpos
    unfold pAbs
    by_cases h : 1 ≤ x ∧ x ≤ d
    · rw [if_pos h, if_neg (this.1 h)]
    · rw [if_neg h, if_pos (by by_contra h'; exact h (this.2 h'))]
  simp only [key]
  by_cases h0 : x = 0
  · simp [h0, pAbs, ← hx]
  · have hxN : x ≤ N := by
      have := entry_mem m hm l n h0
      rw [← hx] at this; exact ((S_mem hl).1 this).2
    have hp : pAbs m n l = 0 := by simp [pAbs, ← hx, h0]
    rw [hp, mul_zero, sub_zero, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range N).filter (fun d => ¬ (1 ≤ x ∧ x ≤ d)) = Finset.range x := by
      ext d; simp; omega
    rw [this, Finset.card_range]

theorem avgP_eq (N m n : ℕ) (hm : 1 ≤ m) :
    avgP N m n = (∑ d ∈ Finset.range N, p m n d) - N * p m n N := by
  unfold avgP tableauP
  rw [perm_bridge N (fun l => (entry (insertionTableau l) m n : ℝ))]
  rw [Finset.sum_congr rfl (fun l hl => pointwise N m n hm l hl)]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum]
  have hf : (N.factorial : ℝ) ≠ 0 := by positivity
  have hproj : ∀ d ∈ Finset.range N, ∑ l ∈ S N, pAbs m n (l.filter (· ≤ d)) =
      (N.factorial : ℝ) * p m n d := by
    intro d hd
    have h := proj (pAbs m n) d N (le_of_lt (Finset.mem_range.1 hd))
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    have hd' : (d.factorial : ℝ) ≠ 0 := by positivity
    unfold p
    field_simp
    linarith
  rw [Finset.sum_congr rfl hproj, ← Finset.mul_sum]
  unfold p
  field_simp


/-! ## Part C : Knuth moves, increasing and decreasing sublists -/

def Inc (l : List ℕ) (k : ℕ) : Prop := ∃ s : List ℕ, s.Sublist l ∧ s.length = k ∧ s.Pairwise (· < ·)

def Dec (l : List ℕ) (k : ℕ) : Prop := Inc l.reverse k

inductive KS : List ℕ → List ℕ → Prop
  | m1 (u v : List ℕ) {x y z : ℕ} : x < y → y < z →
      KS (u ++ y :: z :: x :: v) (u ++ y :: x :: z :: v)
  | m2 (u v : List ℕ) {a b c : ℕ} : a < b → b < c →
      KS (u ++ a :: c :: b :: v) (u ++ c :: a :: b :: v)

def KR : List ℕ → List ℕ → Prop := Relation.ReflTransGen KS

lemma KS.ctx {l l' : List ℕ} (h : KS l l') (p q : List ℕ) : KS (p ++ l ++ q) (p ++ l' ++ q) := by
  cases h with
  | m1 u v h1 h2 => have := KS.m1 (p ++ u) (v ++ q) h1 h2; simpa using this
  | m2 u v h1 h2 => have := KS.m2 (p ++ u) (v ++ q) h1 h2; simpa using this

lemma KR.ctx {l l' : List ℕ} (h : KR l l') (p q : List ℕ) : KR (p ++ l ++ q) (p ++ l' ++ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (h2.ctx p q)

lemma KS.rev {l l' : List ℕ} (h : KS l l') : KS l.reverse l'.reverse := by
  cases h with
  | m1 u v h1 h2 => have := KS.m2 v.reverse u.reverse h1 h2; simpa using this
  | m2 u v h1 h2 => have := KS.m1 v.reverse u.reverse h1 h2; simpa using this

lemma KR.rev {l l' : List ℕ} (h : KR l l') : KR l.reverse l'.reverse := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail h2.rev

lemma sub3 {p q r : ℕ} {s : List ℕ} (h : s.Sublist [p, q, r]) :
    s = [] ∨ s = [p] ∨ s = [q] ∨ s = [r] ∨ s = [p, q] ∨ s = [p, r] ∨ s = [q, r] ∨
      s = [p, q, r] := by
  have := List.mem_sublists.2 h
  simp [List.sublists] at this
  tauto

lemma win {u v t s : List ℕ} (h : s.Sublist (u ++ t ++ v)) :
    ∃ s1 s2 s3, s = s1 ++ s2 ++ s3 ∧ s1.Sublist u ∧ s2.Sublist t ∧ s3.Sublist v := by
  obtain ⟨a, s3, rfl, ha, h3⟩ := List.sublist_append_iff.1 h
  obtain ⟨s1, s2, rfl, h1, h2⟩ := List.sublist_append_iff.1 ha
  exact ⟨s1, s2, s3, rfl, h1, h2, h3⟩

lemma replace_mid {s1 s2 s2' s3 : List ℕ} (h : (s1 ++ s2 ++ s3).Pairwise (· < ·))
    (h2 : s2'.Pairwise (· < ·)) (hlo : ∀ e ∈ s2', ∃ e1 ∈ s2, e1 ≤ e)
    (hhi : ∀ e ∈ s2', ∃ e2 ∈ s2, e ≤ e2) : (s1 ++ s2' ++ s3).Pairwise (· < ·) := by
  simp only [List.pairwise_append, List.mem_append] at h ⊢
  obtain ⟨⟨h1, _, h12⟩, h3, h123⟩ := h
  refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro a ha e he
    obtain ⟨e1, he1, hle⟩ := hlo e he
    exact lt_of_lt_of_le (h12 a ha e1 he1) hle
  · rintro a (ha | ha) b hb
    · exact h123 a (Or.inl ha) b hb
    · obtain ⟨e2, he2, hle⟩ := hhi a ha
      exact lt_of_le_of_lt hle (h123 e2 (Or.inr he2) b hb)

lemma transfer {u v t t' : List ℕ} {k : ℕ}
    (H : ∀ s2 : List ℕ, s2.Sublist t → s2.Pairwise (· < ·) → ∃ s2' : List ℕ, s2'.Sublist t' ∧
      s2'.length = s2.length ∧ s2'.Pairwise (· < ·) ∧ (∀ e ∈ s2', ∃ e1 ∈ s2, e1 ≤ e) ∧
      (∀ e ∈ s2', ∃ e2 ∈ s2, e ≤ e2))
    (h : Inc (u ++ t ++ v) k) : Inc (u ++ t' ++ v) k := by
  obtain ⟨s, hs, hl, hp⟩ := h
  obtain ⟨s1, s2, s3, rfl, h1, h2, h3⟩ := win hs
  have hp2 : s2.Pairwise (· < ·) := by
    simp only [List.pairwise_append] at hp; exact hp.1.2.1
  obtain ⟨s2', h2', hl', hp', hlo, hhi⟩ := H s2 h2 hp2
  refine ⟨s1 ++ s2' ++ s3, (h1.append h2').append h3, ?_, replace_mid hp hp' hlo hhi⟩
  simp only [List.length_append] at hl ⊢; omega

lemma inc_KS {l l' : List ℕ} (h : KS l l') (k : ℕ) : Inc l k ↔ Inc l' k := by
  cases h with
  | @m1 u v x y z h1 h2 =>
    have e1 : u ++ y :: z :: x :: v = u ++ [y, z, x] ++ v := by simp
    have e2 : u ++ y :: x :: z :: v = u ++ [y, x, z] ++ v := by simp
    rw [e1, e2]
    constructor
    · apply transfer
      intro s2 hs hp
      rcases sub3 hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hp <;> (try omega)
      · exact ⟨[], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[y], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[z], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[x], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[y, z], by simp, rfl, by simp; omega, by simp, by simp⟩
    · apply transfer
      intro s2 hs hp
      rcases sub3 hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hp <;> (try omega)
      · exact ⟨[], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[y], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[x], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[z], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[y, z], by simp, rfl, by simp; omega, by simp, by simp⟩
      · exact ⟨[y, z], by simp, rfl, by simp; omega, by simp; omega, by simp; omega⟩
  | @m2 u v a b c h1 h2 =>
    have e1 : u ++ a :: c :: b :: v = u ++ [a, c, b] ++ v := by simp
    have e2 : u ++ c :: a :: b :: v = u ++ [c, a, b] ++ v := by simp
    rw [e1, e2]
    constructor
    · apply transfer
      intro s2 hs hp
      rcases sub3 hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hp <;> (try omega)
      · exact ⟨[], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[a], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[c], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[b], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[a, b], by simp, rfl, by simp; omega, by simp; omega, by simp; omega⟩
      · exact ⟨[a, b], by simp, rfl, by simp; omega, by simp, by simp⟩
    · apply transfer
      intro s2 hs hp
      rcases sub3 hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hp <;> (try omega)
      · exact ⟨[], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[c], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[a], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[b], by simp, rfl, by simp, by simp, by simp⟩
      · exact ⟨[a, b], by simp, rfl, by simp; omega, by simp, by simp⟩

lemma inc_KR {l l' : List ℕ} (h : KR l l') (k : ℕ) : Inc l k ↔ Inc l' k := by
  induction h with
  | refl => rfl
  | tail _ h2 ih => exact ih.trans (inc_KS h2 k)

lemma dec_KR {l l' : List ℕ} (h : KR l l') (k : ℕ) : Dec l k ↔ Dec l' k :=
  inc_KR h.rev k

/-! row lemma -/

lemma slide (x : ℕ) : ∀ (R : List ℕ) (r : ℕ), (r :: R).Pairwise (· < ·) → x < r →
    KR (r :: (R ++ [x])) (r :: x :: R)
  | [], r, _, _ => Relation.ReflTransGen.refl
  | s :: R, r, hp, hx => by
    have hp' := List.pairwise_cons.1 hp
    have hrs : r < s := hp'.1 s (List.mem_cons_self ..)
    have ih := slide x R s hp'.2 (lt_trans hx hrs)
    have h1 : KR (r :: s :: (R ++ [x])) (r :: s :: x :: R) := by
      have := ih.ctx [r] []; simpa using this
    refine h1.tail ?_
    have := KS.m1 [] R hx hrs
    simpa using this

lemma krow (x : ℕ) : ∀ R : List ℕ, R.Pairwise (· < ·) → x ∉ R →
    KR (R ++ [x]) ((rowInsert x R).2.toList ++ (rowInsert x R).1)
  | [], _, _ => by simp [rowInsert]; exact Relation.ReflTransGen.refl
  | r :: R, hp, hx => by
    have hp' := List.pairwise_cons.1 hp
    by_cases h : x < r
    · simp only [rowInsert, h, if_true, Option.toList_some, List.singleton_append]
      exact slide x R r hp h
    · have hrx : r < x := by
        have : r ≠ x := fun e => hx (e ▸ List.mem_cons_self ..)
        omega
      have hxR : x ∉ R := fun h' => hx (List.mem_cons_of_mem _ h')
      have ih := krow x R hp'.2 hxR
      simp only [rowInsert, h, if_false]
      have h1 : KR (r :: R ++ [x]) (r :: ((rowInsert x R).2.toList ++ (rowInsert x R).1)) := by
        have := ih.ctx [r] []; simpa using this
      rcases ht : (rowInsert x R).2 with _ | y
      · rw [ht] at h1; simpa using h1
      · rw [ht] at h1
        refine h1.tail ?_
        have hperm := rowInsert_perm x R
        rw [ht] at hperm
        have hsort := rowInsert_sorted x R hp'.2 hxR
        obtain ⟨hxy, hyR, _⟩ := rowInsert_some_spec x y R ht
        have hxmem : x ∈ (rowInsert x R).1 := by
          have : x ∈ (rowInsert x R).1 ++ [y] := hperm.symm.subset (List.mem_cons_self ..)
          rcases List.mem_append.1 this with h3 | h3
          · exact h3
          · simp at h3; omega
        rcases hR : (rowInsert x R).1 with _ | ⟨hd, R3⟩
        · rw [hR] at hxmem; simp at hxmem
        · rw [hR] at hsort hxmem hperm
          have hhd : hd ≤ x := by
            rcases List.mem_cons.1 hxmem with h3 | h3
            · omega
            · exact le_of_lt ((List.pairwise_cons.1 hsort).1 x h3)
          have hrhd : r < hd := by
            have : hd ∈ x :: R := hperm.subset (by simp)
            rcases List.mem_cons.1 this with h3 | h3
            · omega
            · exact hp'.1 hd h3
          have := KS.m2 [] R3 hrhd (lt_of_le_of_lt hhd hxy)
          simpa using this

lemma kword (w : List ℕ) (hw : w.Nodup) : KR w ((rowP w).2 ++ (rowP w).1) := by
  induction w using List.reverseRecOn with
  | nil => exact Relation.ReflTransGen.refl
  | append_singleton w x ih =>
    have hw' : w.Nodup := (List.nodup_append.1 hw).1
    have hx : x ∉ w := by
      intro h; have := (List.nodup_append.1 hw).2.2 x h x (List.mem_singleton_self x); simp at this
    rw [rowP_append]
    have h1 : KR (w ++ [x]) ((rowP w).2 ++ (rowP w).1 ++ [x]) := by
      have := (ih hw').ctx [] [x]; simpa using this
    have h2 := (krow x (rowP w).1 (rowP_sorted w hw') (fun h => hx (rowP_row_sub w h))).ctx
      (rowP w).2 []
    simp only [List.append_nil] at h2
    simp only [stepR, List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

/-! consequences -/

lemma Inc_mono {l : List ℕ} {k j : ℕ} (h : Inc l k) (hj : j ≤ k) : Inc l j := by
  obtain ⟨s, hs, hl, hp⟩ := h
  exact ⟨s.take j, (List.take_sublist _ _).trans hs, by simp; omega,
    hp.sublist (List.take_sublist _ _)⟩

lemma Inc_sub {l l' : List ℕ} {k : ℕ} (h : Inc l k) (hl : l.Sublist l') : Inc l' k := by
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs.trans hl, h1, h2⟩

lemma inc_R (w : List ℕ) (hw : w.Nodup) : Inc w (rowP w).1.length :=
  (inc_KR (kword w hw) _).2 ⟨_, List.sublist_append_right _ _, rfl, rowP_sorted w hw⟩

lemma cnt_rowInsert (x : ℕ) (R : List ℕ) (e : ℕ) :
    R.countP (· ≤ e) ≤ (rowInsert x R).1.countP (· ≤ e) ∧
      (x = e → (rowInsert x R).1.countP (· ≤ e) = R.countP (· ≤ e) + 1) := by
  have hperm := (rowInsert_perm x R).countP_eq (fun a => decide (a ≤ e))
  rw [List.countP_append, List.countP_cons] at hperm
  rcases ht : (rowInsert x R).2 with _ | y
  · rw [ht] at hperm
    simp at hperm
    constructor
    · omega
    · rintro rfl; simp at hperm; omega
  · rw [ht] at hperm
    have hxy := (rowInsert_some_spec x y R ht).1
    simp at hperm
    constructor
    · by_cases hy : y ≤ e
      · have : x ≤ e := by omega
        simp [hy, this] at hperm; omega
      · simp [hy] at hperm; split_ifs at hperm <;> omega
    · rintro rfl
      have : ¬ y ≤ x := by omega
      simp [this] at hperm; omega

lemma slot (w : List ℕ) (hw : w.Nodup) : ∀ (s : List ℕ) (e : ℕ), (s ++ [e]).Sublist w →
    (s ++ [e]).Pairwise (· < ·) → s.length + 1 ≤ (rowP w).1.countP (· ≤ e) := by
  induction w using List.reverseRecOn with
  | nil => intro s e h; simp at h
  | append_singleton w x ih =>
    have hw' : w.Nodup := (List.nodup_append.1 hw).1
    intro s e hs hp
    rw [rowP_append]
    simp only [stepR]
    obtain ⟨l1, l2, he, h1, h2⟩ := List.sublist_append_iff.1 hs
    rcases List.sublist_singleton.1 h2 with rfl | rfl
    · rw [List.append_nil] at he
      rw [← he] at h1
      exact le_trans (ih hw' s e h1 hp) (cnt_rowInsert x _ e).1
    · obtain ⟨rfl, hex⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, and_true] at hex
      subst e
      rw [(cnt_rowInsert x _ x).2 rfl]
      rcases List.eq_nil_or_concat s with rfl | ⟨s', e', rfl⟩ <;> try simp only [List.concat_eq_append] at *
      · simp
      · have hp' : (s' ++ [e']).Pairwise (· < ·) := hp.sublist (List.sublist_append_left _ _)
        have hlt : e' < x := by
          rw [List.pairwise_append] at hp
          exact hp.2.2 e' (by simp) x (by simp)
        have := ih hw' s' e' h1 hp'
        have hm : (rowP w).1.countP (· ≤ e') ≤ (rowP w).1.countP (· ≤ x) :=
          List.countP_mono_left (fun a _ h => by simp at h ⊢; omega)
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega

lemma inc_le (w : List ℕ) (hw : w.Nodup) {k : ℕ} (h : Inc w k) : k ≤ (rowP w).1.length := by
  obtain ⟨s, hs, rfl, hp⟩ := h
  rcases List.eq_nil_or_concat s with rfl | ⟨s', e, rfl⟩ <;> try simp only [List.concat_eq_append] at *
  · simp
  · have := slot w hw s' e hs hp
    have h2 := List.countP_le_length (p := fun a => decide (a ≤ e)) (l := (rowP w).1)
    simp only [List.length_append, List.length_singleton]; omega

lemma inc_iff (w : List ℕ) (hw : w.Nodup) (k : ℕ) : Inc w k ↔ k ≤ (rowP w).1.length :=
  ⟨inc_le w hw, fun h => Inc_mono (inc_R w hw) h⟩

lemma rowP_length (w : List ℕ) : w.length = (rowP w).1.length + (rowP w).2.length := by
  rw [← (rowP_perm w).length_eq, List.length_append]

lemma rowP_ne_nil (w : List ℕ) (hw : w.Nodup) (hne : w ≠ []) : 1 ≤ (rowP w).1.length := by
  obtain ⟨x, w', rfl⟩ := List.exists_cons_of_ne_nil hne
  exact inc_le _ hw ⟨[x], by simp, rfl, by simp⟩

lemma partition (w : List ℕ) (hw : w.Nodup) :
    (rowP (rowP w).2).1.length ≤ (rowP w).1.length := by
  apply inc_le w hw
  rw [inc_KR (kword w hw)]
  exact Inc_sub (inc_R _ (rowP_b_nodup w hw)) (List.sublist_append_left _ _)

lemma bump_gt (w : List ℕ) (hw : w.Nodup) : ∀ y ∈ (rowP w).2, ∃ r ∈ (rowP w).1, r < y := by
  induction w using List.reverseRecOn with
  | nil => simp [rowP]
  | append_singleton w x ih =>
    have hw' : w.Nodup := (List.nodup_append.1 hw).1
    rw [rowP_append]
    simp only [stepR]
    have hperm := rowInsert_perm x (rowP w).1
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨r, hr, hry⟩ := ih hw' y hy
      by_cases hr' : r ∈ (rowInsert x (rowP w).1).1
      · exact ⟨r, hr', hry⟩
      · have : r ∈ (rowInsert x (rowP w).1).1 ++ (rowInsert x (rowP w).1).2.toList :=
          hperm.symm.subset (List.mem_cons_of_mem _ hr)
        rcases List.mem_append.1 this with h | h
        · exact absurd h hr'
        · rcases ht : (rowInsert x (rowP w).1).2 with _ | z
          · rw [ht] at h; simp at h
          · rw [ht] at h hperm
            simp at h; subst h
            have hxr := (rowInsert_some_spec x r _ ht).1
            have : x ∈ (rowInsert x (rowP w).1).1 ++ [r] := hperm.symm.subset (by simp)
            rcases List.mem_append.1 this with h3 | h3
            · exact ⟨x, h3, lt_trans hxr hry⟩
            · simp at h3; omega
    · rcases ht : (rowInsert x (rowP w).1).2 with _ | z
      · rw [ht] at hy; simp at hy
      · rw [ht] at hy hperm
        simp at hy; subst hy
        have hxy := (rowInsert_some_spec x y _ ht).1
        have : x ∈ (rowInsert x (rowP w).1).1 ++ [y] := hperm.symm.subset (by simp)
        rcases List.mem_append.1 this with h3 | h3
        · exact ⟨x, h3, hxy⟩
        · simp at h3; omega

def rows (w : List ℕ) : ℕ := (insertionTableau w).length

lemma rows_cons (w : List ℕ) (hw : w ≠ []) : rows w = rows (rowP w).2 + 1 := by
  simp [rows, P_eq w hw]

lemma rows_nil : rows [] = 0 := rfl

lemma rows_b_le (w : List ℕ) : rows (rowP w).2 ≤ rows w := by
  by_cases hw : w = []
  · subst hw; rfl
  · rw [rows_cons w hw]; omega

lemma dec_rows : ∀ (n : ℕ) (w : List ℕ), w.length = n → w.Nodup → Dec w (rows w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    by_cases hne : w = []
    · subst hne; exact ⟨[], by simp, rfl, by simp⟩
    · have hb := rowP_b_nodup w hw
      have h1 := rowP_ne_nil w hw hne
      have hlen := rowP_length w
      have ihb := ih _ (by omega) (rowP w).2 rfl hb
      rw [rows_cons w hne, Dec, inc_KR (kword w hw).rev]
      obtain ⟨s, hs, hl, hp⟩ := ihb
      obtain ⟨hd, R3, hR⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h1)
      have hsortR := rowP_sorted w hw
      rw [hR] at hsortR
      refine ⟨hd :: s, ?_, by simp [hl], ?_⟩
      · rw [List.reverse_append]
        have : [hd].Sublist (rowP w).1.reverse := by rw [hR]; simp
        exact (this.append hs)
      · rw [List.pairwise_cons]
        refine ⟨?_, hp⟩
        intro a ha
        have ha' : a ∈ (rowP w).2 := List.mem_reverse.1 (hs.subset ha)
        obtain ⟨r, hr, hra⟩ := bump_gt w hw a ha'
        rw [hR] at hr
        rcases List.mem_cons.1 hr with h | h
        · omega
        · exact lt_trans ((List.pairwise_cons.1 hsortR).1 r h) hra

lemma len_le_one {s R : List ℕ} (hs : s.Sublist R.reverse) (hR : R.Pairwise (· < ·))
    (hp : s.Pairwise (· < ·)) : s.length ≤ 1 := by
  have h2 : s.Pairwise (fun a b => b < a) :=
    (List.pairwise_reverse.2 hR).sublist hs
  match s, hp, h2 with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hp, h2 =>
    have := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
    have := List.rel_of_pairwise_cons h2 (List.mem_cons_self ..)
    omega

lemma rows_of_dec : ∀ (n : ℕ) (w : List ℕ), w.length = n → w.Nodup → ∀ k, Dec w k →
    k ≤ rows w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw k hk
    by_cases hne : w = []
    · subst hne
      obtain ⟨s, hs, hl, _⟩ := hk
      simp at hs; subst hs; simp at hl; omega
    · have hb := rowP_b_nodup w hw
      have h1 := rowP_ne_nil w hw hne
      have hlen := rowP_length w
      rw [Dec, inc_KR (kword w hw).rev] at hk
      obtain ⟨s, hs, hl, hp⟩ := hk
      rw [List.reverse_append] at hs
      obtain ⟨s1, s2, rfl, h1', h2'⟩ := List.sublist_append_iff.1 hs
      rw [List.pairwise_append] at hp
      have hs1 := len_le_one h1' (rowP_sorted w hw) hp.1
      have hdec : Dec (rowP w).2 s2.length := ⟨s2, h2', rfl, hp.2.1⟩
      have := ih _ (by omega) (rowP w).2 rfl hb _ hdec
      rw [rows_cons w hne]
      simp only [List.length_append] at hl
      omega

lemma dec_iff (w : List ℕ) (hw : w.Nodup) (k : ℕ) : Dec w k ↔ k ≤ rows w :=
  ⟨rows_of_dec _ w rfl hw k, fun h => Inc_mono (dec_rows _ w rfl hw) h⟩

lemma len_le_r1_rows : ∀ (n : ℕ) (w : List ℕ), w.length = n → w.Nodup →
    w.length ≤ (rowP w).1.length * rows w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    by_cases hne : w = []
    · subst hne; simp
    · have hb := rowP_b_nodup w hw
      have h1 := rowP_ne_nil w hw hne
      have hlen := rowP_length w
      have ihb := ih _ (by omega) (rowP w).2 rfl hb
      have hpart := partition w hw
      rw [rows_cons w hne]
      have : (rowP (rowP w).2).1.length * rows (rowP w).2 ≤
          (rowP w).1.length * rows (rowP w).2 := Nat.mul_le_mul_right _ hpart
      rw [Nat.mul_succ]; omega

lemma getD_zero_len {R : List ℕ} (hpos : ∀ a ∈ R, 0 < a) {i : ℕ} (h : R.getD i 0 = 0) :
    R.length ≤ i := by
  by_contra hc
  rw [List.getD_eq_getElem _ _ (by omega)] at h
  have := hpos _ (List.getElem_mem (show i < R.length by omega))
  omega

theorem shape_bound : ∀ m : ℕ, 1 ≤ m → ∀ (w : List ℕ) (n : ℕ), 1 ≤ n → w.Nodup →
    (∀ a ∈ w, 0 < a) → entry (insertionTableau w) m n = 0 →
    w.length ≤ (m - 1) * (rowP w).1.length + (n - 1) * rows w := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro w n hn hw hpos h0
    rw [entry_one] at h0
    have h1 := getD_zero_len (fun a ha => hpos a (rowP_row_sub w ha)) h0
    have h2 := len_le_r1_rows _ w rfl hw
    have : (rowP w).1.length * rows w ≤ (n - 1) * rows w := Nat.mul_le_mul_right _ h1
    simp; omega
  | succ m hm ih =>
    intro w n hn hw hpos h0
    rw [entry_succ _ _ _ hm] at h0
    have hb := rowP_b_nodup w hw
    have := ih (rowP w).2 n hn hb (fun a ha => hpos a (rowP_b_sub w ha)) h0
    have hpart := partition w hw
    have hlen := rowP_length w
    have hr := rows_b_le w
    have e1 : (m - 1) * (rowP (rowP w).2).1.length ≤ (m - 1) * (rowP w).1.length :=
      Nat.mul_le_mul_left _ hpart
    have e2 : (n - 1) * rows (rowP w).2 ≤ (n - 1) * rows w := Nat.mul_le_mul_left _ hr
    have e3 : (m + 1 - 1) * (rowP w).1.length = (m - 1) * (rowP w).1.length + (rowP w).1.length := by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, Nat.succ_mul]
    rw [e3]; omega

theorem absent_inc_or_dec (m n q : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : List ℕ) (hw : w.Nodup)
    (hpos : ∀ a ∈ w, 0 < a) (hlen : w.length = (m + n) * q)
    (h0 : entry (insertionTableau w) m n = 0) : Inc w q ∨ Dec w q := by
  have hb := shape_bound m hm w n hn hw hpos h0
  rw [inc_iff w hw, dec_iff w hw]
  by_contra hc
  simp only [not_or, not_le] at hc
  have e1 : (m - 1) * (rowP w).1.length ≤ (m - 1) * q := Nat.mul_le_mul_left _ hc.1.le
  have e2 : (n - 1) * rows w ≤ (n - 1) * q := Nat.mul_le_mul_left _ hc.2.le
  have hq : 1 ≤ q := by omega
  have e3 : (m + n) * q = (m - 1) * q + (n - 1) * q + 2 * q := by
    rw [show m + n = (m - 1) + (n - 1) + 2 by omega, Nat.add_mul, Nat.add_mul]
  omega


/-! ## Part D : counting permutations with a long increasing sublist -/

def wσ {d : ℕ} (σ : Equiv.Perm (Fin d)) : List ℕ := List.ofFn fun k => (σ k : ℕ) + 1

def Good {d : ℕ} (V : Finset (Fin d)) (σ : Equiv.Perm (Fin d)) : Prop :=
  ∀ i j : Fin d, i < j → σ i ∈ V → σ j ∈ V → σ i < σ j

lemma filter_mem_sublist {s w : List ℕ} (h : s.Sublist w) (hw : w.Nodup) :
    w.filter (fun a => decide (a ∈ s)) = s := by
  induction h with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    have hw' := (List.nodup_cons.1 hw)
    have ha : a ∉ l₁ := fun h' => hw'.1 (h.subset h')
    rw [List.filter_cons, if_neg (by simpa using ha)]
    exact ih hw'.2
  | @cons_cons l₁ l₂ a h ih =>
    have hw' := (List.nodup_cons.1 hw)
    rw [List.filter_cons, if_pos (by simp)]
    congr 1
    refine Eq.trans ?_ (ih hw'.2)
    apply List.filter_congr
    intro b hb
    have : b ≠ a := fun e => hw'.1 (e ▸ hb)
    simp only [List.mem_cons, this, false_or]

lemma wσ_nodup {d : ℕ} (σ : Equiv.Perm (Fin d)) : (wσ σ).Nodup := by
  rw [wσ, List.nodup_ofFn]
  intro i j h
  simp only [add_left_inj] at h
  exact σ.injective (Fin.ext h)

lemma inc_good {d q : ℕ} (σ : Equiv.Perm (Fin d)) (h : Inc (wσ σ) q) :
    ∃ V ∈ (Finset.univ : Finset (Fin d)).powersetCard q, Good V σ := by
  obtain ⟨s, hs, hl, hp⟩ := h
  refine ⟨Finset.univ.filter (fun x : Fin d => (x : ℕ) + 1 ∈ s), ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hl, ← List.toFinset_card_of_nodup (hp.imp ne_of_lt),
      ← Finset.card_map ⟨fun x : Fin d => (x : ℕ) + 1, fun a b h => by
        simp only [add_left_inj] at h; exact Fin.ext h⟩]
    congr 1
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha
      have : a ∈ wσ σ := hs.subset ha
      rw [wσ, List.mem_ofFn] at this
      obtain ⟨k, rfl⟩ := this
      exact ⟨σ k, ha, rfl⟩
  · intro i j hij hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have h1 := filter_mem_sublist hs (wσ_nodup σ)
    have h2 : ((wσ σ).filter (fun a => decide (a ∈ s))).Pairwise (· < ·) := by rw [h1]; exact hp
    rw [List.pairwise_filter, wσ, List.pairwise_ofFn] at h2
    have := h2 hij (by simpa using hi) (by simpa using hj)
    rw [Fin.lt_def]; omega

def Wq (d q : ℕ) : Finset (Fin d) := Finset.univ.filter (fun x : Fin d => (x : ℕ) < q)

lemma Wq_card (d q : ℕ) (hq : q ≤ d) : (Wq d q).card = q := by
  rw [Wq, Fin.card_filter_val_lt]; omega

open Classical in
lemma good_le {d q : ℕ} (hq : q ≤ d) (V : Finset (Fin d)) (hV : V.card = q) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Good V σ)).card ≤
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Good (Wq d q) σ)).card := by
  let e : V ≃o (Wq d q) := (V.orderIsoOfFin hV).symm.trans ((Wq d q).orderIsoOfFin (Wq_card d q hq))
  let τ : Equiv.Perm (Fin d) := Equiv.extendSubtype (p := fun x => x ∈ V)
    (q := fun x => x ∈ Wq d q) e.toEquiv
  apply Finset.card_le_card_of_injOn (fun σ => τ * σ)
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i j hij hi hj
    simp only [Equiv.Perm.mul_apply] at hi hj ⊢
    have hi' : σ i ∈ V := by
      by_contra hc; exact Equiv.extendSubtype_not_mem (p := fun x => x ∈ V)
        (q := fun x => x ∈ Wq d q) e.toEquiv _ hc hi
    have hj' : σ j ∈ V := by
      by_contra hc; exact Equiv.extendSubtype_not_mem (p := fun x => x ∈ V)
        (q := fun x => x ∈ Wq d q) e.toEquiv _ hc hj
    have hlt := hσ i j hij hi' hj'
    simp only [τ]
    rw [Equiv.extendSubtype_apply_of_mem _ _ hi', Equiv.extendSubtype_apply_of_mem _ _ hj']
    have : e ⟨σ i, hi'⟩ < e ⟨σ j, hj'⟩ := e.strictMono (Subtype.mk_lt_mk.2 hlt)
    exact this
  · intro a _ b _ h
    exact mul_left_cancel h

lemma ofFn_rev {d : ℕ} (f : Fin d → ℕ) : (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext; simp [Fin.rev]; omega

lemma wσ_rev {d : ℕ} (σ : Equiv.Perm (Fin d)) : (wσ σ).reverse = wσ (σ * Fin.revPerm) := by
  rw [wσ, wσ, ofFn_rev]; rfl

lemma sorted_unique (q : ℕ) :
    ((S q).filter (fun l => l.Pairwise (· < ·))) = {List.range' 1 q} := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_singleton]
  have hr : (List.range' 1 q).Pairwise (· < ·) := List.pairwise_lt_range'
  have hrS : List.range' 1 q ∈ S q := by
    rw [mem_S, Ld]; exact (List.reverse_perm _).symm
  constructor
  · rintro ⟨hl, hp⟩
    have hperm : l.Perm (List.range' 1 q) := (mem_S.1 hl).trans (by rw [Ld]; exact List.reverse_perm _)
    exact hperm.eq_of_pairwise' (hp.imp le_of_lt) (hr.imp le_of_lt)
  · rintro rfl; exact ⟨hrS, hr⟩

open Classical in
lemma card_good_W (d q : ℕ) (hq : q ≤ d) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Good (Wq d q) σ)).card * q.factorial =
      d.factorial := by
  have key : ∀ σ : Equiv.Perm (Fin d),
      Good (Wq d q) σ ↔ ((wσ σ).filter (fun a => decide (a ≤ q))).Pairwise (· < ·) := by
    intro σ
    rw [List.pairwise_filter, wσ, List.pairwise_ofFn, Good]
    simp only [Wq, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Fin.lt_def]
    constructor
    · intro h i j hij h1 h2; have := h i j hij (by omega) (by omega); omega
    · intro h i j hij h1 h2; have := h hij (by omega) (by omega); omega
  let g : List ℕ → ℕ := fun l => if l.Pairwise (· < ·) then 1 else 0
  have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Good (Wq d q) σ)).card =
      ∑ l ∈ S d, g (l.filter (· ≤ q)) := by
    rw [Finset.card_filter, ← perm_bridge d (fun l => g (l.filter (· ≤ q)))]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [g]
    rw [← wσ]
    by_cases h : Good (Wq d q) σ
    · rw [if_pos h, if_pos ((key σ).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((key σ).2 h'))]
  have h2 := proj g q d hq
  have h3 : ∑ l ∈ S q, g l = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (S q) (fun l => l.Pairwise (· < ·))]
    rw [Finset.sum_congr rfl (fun l hl => if_pos (Finset.mem_filter.1 hl).2),
      Finset.sum_congr rfl (fun l hl => if_neg (Finset.mem_filter.1 hl).2)]
    simp [sorted_unique]
  rw [h3, smul_eq_mul, smul_eq_mul, mul_one] at h2
  rw [h1, mul_comm]; exact h2

open Classical in
theorem card_inc_le (d q : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Inc (wσ σ) q)).card * q.factorial ≤
      d.choose q * d.factorial := by
  by_cases hq : q ≤ d
  · have hsub : Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Inc (wσ σ) q) ⊆
        ((Finset.univ : Finset (Fin d)).powersetCard q).biUnion
          (fun V => Finset.univ.filter (fun σ => Good V σ)) := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨V, hV, hg⟩ := inc_good σ hσ
      exact Finset.mem_biUnion.2 ⟨V, hV, by simpa using hg⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ V ∈ (Finset.univ : Finset (Fin d)).powersetCard q,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Good V σ)).card ≤
        ∑ V ∈ (Finset.univ : Finset (Fin d)).powersetCard q,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Good (Wq d q) σ)).card := by
      apply Finset.sum_le_sum
      intro V hV
      exact good_le hq V (Finset.mem_powersetCard.1 hV).2
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    have h3 := card_good_W d q hq
    calc (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Inc (wσ σ) q)).card * q.factorial
        ≤ d.choose q * (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) =>
            Good (Wq d q) σ)).card * q.factorial := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = d.choose q * d.factorial := by rw [mul_assoc, h3]
  · have : Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Inc (wσ σ) q) = ∅ := by
      apply Finset.filter_false_of_mem
      intro σ _ h
      obtain ⟨s, hs, hl, _⟩ := h
      have := hs.length_le
      rw [wσ, List.length_ofFn] at this; omega
    rw [this]; simp

open Classical in
theorem card_dec_eq (d q : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Dec (wσ σ) q)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Inc (wσ σ) q)).card := by
  apply Finset.card_nbij' (fun σ => σ * Fin.revPerm) (fun σ => σ * Fin.revPerm)
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    unfold Dec at hσ
    rwa [wσ_rev] at hσ
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    unfold Dec
    rw [wσ_rev, mul_assoc]
    have : (Fin.revPerm : Equiv.Perm (Fin d)) * Fin.revPerm = 1 := by
      ext x; simp
    rwa [this, mul_one]
  · intro σ _
    simp only [mul_assoc]
    have : (Fin.revPerm : Equiv.Perm (Fin d)) * Fin.revPerm = 1 := by ext x; simp
    rw [this, mul_one]
  · intro σ _
    simp only [mul_assoc]
    have : (Fin.revPerm : Equiv.Perm (Fin d)) * Fin.revPerm = 1 := by ext x; simp
    rw [this, mul_one]


/-! ## Part E : decay of p and convergence -/

lemma pAbs_nonneg (m n : ℕ) (u : List ℕ) : 0 ≤ pAbs m n u := by
  unfold pAbs; split_ifs <;> norm_num

lemma p_nonneg (m n d : ℕ) : 0 ≤ p m n d := by
  unfold p
  apply div_nonneg (Finset.sum_nonneg (fun l _ => pAbs_nonneg m n l)) (by positivity)

lemma p_anti (m n d : ℕ) (hm : 1 ≤ m) : p m n (d + 1) ≤ p m n d := by
  have h := proj (pAbs m n) d (d + 1) (by omega)
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  have hle : ∑ l ∈ S (d + 1), pAbs m n l ≤ ∑ l ∈ S (d + 1), pAbs m n (l.filter (· ≤ d)) := by
    apply Finset.sum_le_sum
    intro l hl
    have hpos : ∀ a ∈ l, 0 < a := fun a ha => by have := (S_mem hl).1 ha; omega
    have hEC := EC m hm l n d (S_nodup hl) hpos
    unfold pAbs
    by_cases h0 : entry (insertionTableau l) m n = 0
    · have : entry (insertionTableau (l.filter (· ≤ d))) m n = 0 := by
        by_contra hc; have := hEC.2 hc; omega
      simp [h0, this]
    · rw [if_neg h0]; split_ifs <;> norm_num
  unfold p
  have hf1 : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have hf2 : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hf1 hf2]
  calc (∑ l ∈ S (d + 1), pAbs m n l) * (d.factorial : ℝ)
      ≤ (∑ l ∈ S (d + 1), pAbs m n (l.filter (· ≤ d))) * (d.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (∑ l ∈ S d, pAbs m n l) * ((d + 1).factorial : ℝ) := by rw [mul_comm, h, mul_comm]

lemma wσ_pos {d : ℕ} (σ : Equiv.Perm (Fin d)) : ∀ a ∈ wσ σ, 0 < a := by
  intro a ha
  rw [wσ, List.mem_ofFn] at ha
  obtain ⟨k, rfl⟩ := ha; omega

lemma wσ_length {d : ℕ} (σ : Equiv.Perm (Fin d)) : (wσ σ).length = d := by simp [wσ]

open Classical in
lemma p_bound (m n q : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    p m n ((m + n) * q) ≤ 2 * ((2 : ℝ) ^ (m + n)) ^ q / (q.factorial : ℝ) := by
  set d := (m + n) * q with hd
  have hsum : ∑ l ∈ S d, pAbs m n l = ∑ σ : Equiv.Perm (Fin d), pAbs m n (wσ σ) :=
    (perm_bridge d (pAbs m n)).symm
  have hcard : ∑ σ : Equiv.Perm (Fin d), pAbs m n (wσ σ) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin d) =>
        entry (insertionTableau (wσ σ)) m n = 0)).card : ℝ) := by
    rw [← Finset.sum_boole]; rfl
  have hsub : Finset.univ.filter (fun σ : Equiv.Perm (Fin d) =>
        entry (insertionTableau (wσ σ)) m n = 0) ⊆
      Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Inc (wσ σ) q) ∪
        Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Dec (wσ σ) q) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hσ ⊢
    exact absent_inc_or_dec m n q hm hn _ (wσ_nodup σ) (wσ_pos σ) (by rw [wσ_length]) hσ
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [card_dec_eq] at h1
  have h2 := card_inc_le d q
  have h3 := Nat.choose_le_two_pow d q
  have hq : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  have hdf : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  set A := (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) =>
        entry (insertionTableau (wσ σ)) m n = 0)).card
  set B := (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Inc (wσ σ) q)).card
  have hA : (A : ℝ) * q.factorial ≤ 2 * 2 ^ d * d.factorial := by
    have : A * q.factorial ≤ 2 * 2 ^ d * d.factorial := by
      calc A * q.factorial ≤ (B + B) * q.factorial := Nat.mul_le_mul_right _ h1
        _ = 2 * (B * q.factorial) := by ring
        _ ≤ 2 * (d.choose q * d.factorial) := Nat.mul_le_mul_left _ h2
        _ ≤ 2 * (2 ^ d * d.factorial) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
        _ = 2 * 2 ^ d * d.factorial := by ring
    exact_mod_cast this
  unfold p
  rw [hsum, hcard, div_le_div_iff₀ hdf hq, ← pow_mul, ← hd]
  nlinarith

lemma sum_blocks (g : ℕ → ℝ) (c : ℕ) (hc : 0 < c) (N : ℕ) :
    ∑ d ∈ Finset.range (c * N), g (d / c) = c * ∑ q ∈ Finset.range N, g q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_congr rfl (fun r hr => by
      rw [Nat.mul_add_div hc, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero])]
    simp

theorem decay (p : ℕ → ℝ) (hp0 : ∀ d, 0 ≤ p d) (hanti : ∀ d, p (d + 1) ≤ p d) (c : ℕ)
    (hc : 0 < c) (a : ℝ) (ha : 0 ≤ a)
    (hb : ∀ q, p (c * q) ≤ 2 * a ^ q / (q.factorial : ℝ)) :
    Summable p ∧ Filter.Tendsto (fun N : ℕ => (N : ℝ) * p N) Filter.atTop (nhds 0) := by
  have hA : Antitone p := antitone_nat_of_succ_le hanti
  set g : ℕ → ℝ := fun q => 2 * a ^ q / (q.factorial : ℝ) with hg
  have hg0 : ∀ q, 0 ≤ g q := fun q => by positivity
  have hgs : Summable g := by
    have := (Real.summable_pow_div_factorial a).mul_left 2
    refine this.congr (fun q => ?_); simp [hg]; ring
  have hpd : ∀ d, p d ≤ g (d / c) := fun d =>
    (hA (Nat.mul_div_le d c)).trans (hb (d / c))
  constructor
  · apply summable_of_sum_range_le hp0 (c := c * ∑' q, g q)
    intro N
    calc ∑ i ∈ Finset.range N, p i ≤ ∑ i ∈ Finset.range (c * N), p i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_subset_range.2 (Nat.le_mul_of_pos_left N hc)
          · intro i _ _; exact hp0 i
      _ ≤ ∑ i ∈ Finset.range (c * N), g (i / c) := Finset.sum_le_sum (fun i _ => hpd i)
      _ = c * ∑ q ∈ Finset.range N, g q := sum_blocks g c hc N
      _ ≤ c * ∑' q, g q := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hgs.sum_le_tsum _ (fun i _ => hg0 i)
  · have hhs : Filter.Tendsto (fun q : ℕ => ((2 : ℝ) * c) * ((2 * a) ^ q / (q.factorial : ℝ)))
        Filter.atTop (nhds 0) :=
      ((Real.summable_pow_div_factorial (2 * a)).mul_left ((2 : ℝ) * c)).tendsto_atTop_zero
    have hcomp : Filter.Tendsto (fun N : ℕ => ((2 : ℝ) * c) * ((2 * a) ^ (N / c) /
        ((N / c).factorial : ℝ))) Filter.atTop (nhds 0) :=
      hhs.comp (Nat.tendsto_div_const_atTop (by omega))
    apply squeeze_zero (fun N => mul_nonneg (by positivity) (hp0 N)) _ hcomp
    intro N
    have h1 : (N : ℝ) ≤ c * ((N / c : ℕ) + 1 : ℝ) := by
      have := Nat.lt_mul_div_succ N hc
      exact_mod_cast this.le
    have h2 : ((N / c : ℕ) : ℝ) + 1 ≤ 2 ^ (N / c) := by
      have := @Nat.lt_two_pow_self (N / c)
      exact_mod_cast this
    have hq : (0 : ℝ) < ((N / c).factorial : ℝ) := by positivity
    calc (N : ℝ) * p N ≤ (c * ((N / c : ℕ) + 1 : ℝ)) * g (N / c) :=
          mul_le_mul h1 (hpd N) (hp0 N) (by positivity)
      _ ≤ (c * 2 ^ (N / c)) * g (N / c) := by
          apply mul_le_mul_of_nonneg_right _ (hg0 _)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((2 : ℝ) * c) * ((2 * a) ^ (N / c) / ((N / c).factorial : ℝ)) := by
          simp only [hg, mul_pow]; field_simp

theorem conv_general (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Summable (p m n) ∧
      Filter.Tendsto (fun N => avgP N m n) Filter.atTop (nhds (∑' d, p m n d)) := by
  obtain ⟨hs, ht⟩ := decay (p m n) (p_nonneg m n) (fun d => p_anti m n d hm) (m + n)
    (by omega) ((2 : ℝ) ^ (m + n)) (by positivity) (fun q => p_bound m n q hm hn)
  refine ⟨hs, ?_⟩
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 := h1.sub ht
  rw [sub_zero] at h2
  refine h2.congr (fun N => ?_)
  rw [avgP_eq N m n hm]


/-! ## Part F : characterisations of absent cells and the easy counts -/

lemma not_inc2 (l : List ℕ) : ¬ Inc l 2 ↔ l.Pairwise (fun a b => b ≤ a) := by
  rw [List.pairwise_iff_forall_sublist]
  constructor
  · intro h a b hab
    by_contra hc
    exact h ⟨[a, b], hab, rfl, by simp; omega⟩
  · rintro h ⟨s, hs, hl, hp⟩
    match s, hl, hs, hp with
    | [a, b], _, hs, hp => have := h hs; simp at hp; omega

lemma entry1_iff (w : List ℕ) (hw : w.Nodup) (hpos : ∀ a ∈ w, 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    entry (insertionTableau w) 1 n = 0 ↔ ¬ Inc w n := by
  rw [entry_one, inc_iff w hw]
  constructor
  · intro h; have := getD_zero_len (fun a ha => hpos a (rowP_row_sub w ha)) h; omega
  · intro h; rw [List.getD_eq_default _ _ (by omega)]

lemma entry_col (m : ℕ) (hm : 1 ≤ m) : ∀ (w : List ℕ), w.Nodup → (∀ a ∈ w, 0 < a) →
    (entry (insertionTableau w) m 1 ≠ 0 ↔ m ≤ rows w) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro w hw hpos
    rw [entry_one]
    by_cases hne : w = []
    · subst hne; simp [rowP, rows_nil]
    · rw [rows_cons w hne]
      have h1 := rowP_ne_nil w hw hne
      obtain ⟨hd, R3, hR⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h1)
      have : 0 < hd := hpos hd (rowP_row_sub w (by rw [hR]; simp))
      rw [hR]; simp; omega
  | succ m hm ih =>
    intro w hw hpos
    rw [entry_succ _ _ _ hm, ih _ (rowP_b_nodup w hw) (fun a ha => hpos a (rowP_b_sub w ha))]
    by_cases hne : w = []
    · subst hne; simp [rowP, rows_nil]; omega
    · rw [rows_cons w hne]; omega

lemma entryCol_iff (w : List ℕ) (hw : w.Nodup) (hpos : ∀ a ∈ w, 0 < a) (m : ℕ) (hm : 1 ≤ m) :
    entry (insertionTableau w) m 1 = 0 ↔ ¬ Dec w m := by
  rw [dec_iff w hw, ← entry_col m hm w hw hpos, not_not]

lemma entry22_iff (w : List ℕ) (hw : w.Nodup) (hpos : ∀ a ∈ w, 0 < a) :
    entry (insertionTableau w) 2 2 = 0 ↔ (rowP w).2.Pairwise (fun a b => b ≤ a) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, entry_succ _ _ _ le_rfl,
    entry1_iff _ (rowP_b_nodup w hw) (fun a ha => hpos a (rowP_b_sub w ha)) 2 (by norm_num),
    not_inc2]

lemma S_pos {d : ℕ} {l : List ℕ} (hl : l ∈ S d) : ∀ a ∈ l, 0 < a :=
  fun a ha => by have := (S_mem hl).1 ha; omega

lemma sumP (m n d : ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (h : ∀ l ∈ S d, entry (insertionTableau l) m n = 0 ↔ P l) :
    ∑ l ∈ S d, pAbs m n l = (((S d).filter P).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro l hl
  unfold pAbs
  by_cases hP : P l
  · rw [if_pos ((h l hl).2 hP), if_pos hP]; simp
  · rw [if_neg (fun h' => hP ((h l hl).1 h')), if_neg hP]; simp

lemma card_S_rev (d : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((S d).filter (fun l => P l.reverse)).card = ((S d).filter P).card := by
  apply Finset.card_nbij' List.reverse List.reverse
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter] at hl ⊢
    exact ⟨mem_S.2 ((List.reverse_perm l).trans (mem_S.1 hl.1)), hl.2⟩
  · intro l hl
    simp only [Finset.mem_coe, Finset.mem_filter, List.reverse_reverse] at hl ⊢
    exact ⟨mem_S.2 ((List.reverse_perm l).trans (mem_S.1 hl.1)), hl.2⟩
  · intro l _; simp
  · intro l _; simp

lemma S_dec_unique (d : ℕ) :
    (S d).filter (fun l => l.Pairwise (fun a b => b ≤ a)) = {Ld d} := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_singleton]
  have hr : (List.range' 1 d).Pairwise (· ≤ ·) := List.pairwise_le_range' 1
  have hLd : (Ld d).Pairwise (fun a b => b ≤ a) := by
    rw [Ld, List.pairwise_reverse]; exact hr
  constructor
  · rintro ⟨hl, hp⟩
    have h1 : l.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.2 hp
    have h2 : l.reverse.Perm (List.range' 1 d) := by
      have := (List.reverse_perm l).trans (mem_S.1 hl)
      rw [Ld] at this
      exact this.trans (List.reverse_perm _)
    have := h2.eq_of_pairwise' h1 hr
    rw [Ld, ← this, List.reverse_reverse]
  · rintro rfl
    exact ⟨mem_S.2 (List.Perm.refl _), hLd⟩

lemma S_zero : S 0 = {[]} := by
  ext l; rw [mem_S]; simp [Ld]

theorem p11 (d : ℕ) : p 1 1 d = if d = 0 then 1 else 0 := by
  unfold p
  rw [sumP 1 1 d (fun l => l = []) (fun l hl => by
    rw [entry1_iff l (S_nodup hl) (S_pos hl) 1 le_rfl]
    constructor
    · intro h; by_contra hc
      obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hc
      exact h ⟨[x], by simp, rfl, by simp⟩
    · rintro rfl ⟨s, hs, hl, _⟩; simp at hs; subst hs; simp at hl)]
  rcases d with _ | d
  · simp [S_zero, Finset.filter_singleton]
  · have : (S (d + 1)).filter (fun l => l = []) = ∅ := by
      apply Finset.filter_false_of_mem
      intro l hl h; subst h; have := S_length hl; simp at this
    simp [this]

theorem p12 (d : ℕ) : p 1 2 d = 1 / (d.factorial : ℝ) := by
  unfold p
  rw [sumP 1 2 d (fun l => l.Pairwise (fun a b => b ≤ a)) (fun l hl => by
    rw [entry1_iff l (S_nodup hl) (S_pos hl) 2 (by norm_num), not_inc2])]
  rw [S_dec_unique]; simp

theorem p21 (d : ℕ) : p 2 1 d = 1 / (d.factorial : ℝ) := by
  unfold p
  rw [sumP 2 1 d (fun l => l.reverse.Pairwise (fun a b => b ≤ a)) (fun l hl => by
    rw [entryCol_iff l (S_nodup hl) (S_pos hl) 2 (by norm_num), Dec, not_inc2])]
  rw [card_S_rev d (fun l => l.Pairwise (fun a b => b ≤ a)), S_dec_unique]; simp

open Classical in
noncomputable def cat3 (d : ℕ) : ℕ := ((S d).filter (fun l => ¬ Inc l 3)).card

open Classical in
theorem p13 (d : ℕ) : p 1 3 d = (cat3 d : ℝ) / (d.factorial : ℝ) := by
  unfold p cat3
  rw [sumP 1 3 d (fun l => ¬ Inc l 3) (fun l hl => entry1_iff l (S_nodup hl) (S_pos hl) 3
    (by norm_num))]

open Classical in
theorem p31 (d : ℕ) : p 3 1 d = (cat3 d : ℝ) / (d.factorial : ℝ) := by
  unfold p cat3
  rw [sumP 3 1 d (fun l => ¬ Inc l.reverse 3) (fun l hl => by
    rw [entryCol_iff l (S_nodup hl) (S_pos hl) 3 (by norm_num), Dec])]
  rw [card_S_rev d (fun l => ¬ Inc l 3)]

def hook22 (d : ℕ) : ℕ := ((S d).filter (fun l => (rowP l).2.Pairwise (fun a b => b ≤ a))).card

theorem p22 (d : ℕ) : p 2 2 d = (hook22 d : ℝ) / (d.factorial : ℝ) := by
  unfold p hook22
  rw [sumP 2 2 d (fun l => (rowP l).2.Pairwise (fun a b => b ≤ a)) (fun l hl =>
    entry22_iff l (S_nodup hl) (S_pos hl))]


/-! ## Part G : counting `123`-avoiding permutations -/

lemma insertIdx_eq (M : ℕ) : ∀ (l : List ℕ) (j : ℕ), j ≤ l.length →
    l.insertIdx j M = l.take j ++ M :: l.drop j
  | l, 0, _ => by simp [List.insertIdx_zero]
  | [], j + 1, h => by simp at h
  | a :: l, j + 1, h => by
    rw [List.insertIdx_succ_cons, insertIdx_eq M l j (by simp at h; omega)]; simp

def dp : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: l => if b ≤ a then dp (b :: l) + 1 else 1

lemma dp_le : ∀ l : List ℕ, dp l ≤ l.length
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
    have := dp_le (b :: l)
    simp only [List.length_cons] at this ⊢
    simp only [dp]; split_ifs <;> omega

lemma dp_pos : ∀ l : List ℕ, l ≠ [] → 1 ≤ dp l
  | [], h => absurd rfl h
  | [_], _ => le_rfl
  | a :: b :: l, _ => by simp only [dp]; split_ifs <;> omega

lemma take_dec_iff : ∀ (l : List ℕ) (j : ℕ), j ≤ l.length →
    ((l.take j).Pairwise (fun a b => b ≤ a) ↔ j ≤ dp l)
  | l, 0, _ => by simp
  | [], j + 1, h => by simp at h
  | [a], j + 1, h => by simp at h; subst h; simp [dp]
  | a :: b :: l, 1, _ => by
    simp only [List.take_succ_cons, List.take_zero, List.pairwise_singleton, true_iff]
    exact dp_pos _ (by simp)
  | a :: b :: l, j + 2, h => by
    have ih := take_dec_iff (b :: l) (j + 1) (by simp at h ⊢; omega)
    rw [List.take_succ_cons, List.pairwise_cons]
    simp only [dp]
    by_cases hba : b ≤ a
    · have e : j + 2 ≤ dp (b :: l) + 1 ↔ j + 1 ≤ dp (b :: l) := by omega
      rw [if_pos hba, e, ← ih]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨fun x hx => ?_, h⟩
        rw [List.take_succ_cons] at hx h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hba
        · exact le_trans ((List.pairwise_cons.1 h).1 x hx) hba
    · rw [if_neg hba]
      simp only [List.take_succ_cons, List.mem_cons]
      constructor
      · intro h; exact absurd (h.1 b (Or.inl rfl)) hba
      · intro h; omega

lemma inc3_ins (M : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < M) (j : ℕ) (hj : j ≤ l.length) :
    Inc (l.insertIdx j M) 3 ↔ Inc l 3 ∨ Inc (l.take j) 2 := by
  rw [insertIdx_eq M l j hj]
  constructor
  · rintro ⟨s, hs, hlen, hp⟩
    obtain ⟨s1, s2, rfl, h1, h2⟩ := List.sublist_append_iff.1 hs
    rcases List.sublist_cons_iff.1 h2 with h2 | ⟨s3, rfl, h3⟩
    · left
      refine ⟨s1 ++ s2, ?_, hlen, hp⟩
      have := h1.append h2
      rwa [List.take_append_drop] at this
    · right
      rcases s3 with _ | ⟨c, s3⟩
      · refine ⟨s1, h1, by simp at hlen; omega, ?_⟩
        exact hp.sublist (List.sublist_append_left _ _)
      · exfalso
        have hc : c < M := hl c ((List.drop_sublist _ _).subset (h3.subset (List.mem_cons_self ..)))
        rw [List.pairwise_append] at hp
        have := List.rel_of_pairwise_cons hp.2.1 (List.mem_cons_self ..)
        omega
  · rintro (h | ⟨s, hs, hlen, hp⟩)
    · apply Inc_sub h
      have : l.Sublist (l.take j ++ l.drop j) := by rw [List.take_append_drop]
      exact this.trans ((List.Sublist.refl _).append (List.sublist_cons_self _ _))
    · refine ⟨s ++ [M], hs.append (by simp), by simp [hlen], ?_⟩
      rw [List.pairwise_append]
      refine ⟨hp, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb
      exact hl a ((List.take_sublist _ _).subset (hs.subset ha))

lemma dp_app (M : ℕ) (v : List ℕ) : ∀ u : List ℕ, u ≠ [] → u.Pairwise (fun a b => b ≤ a) →
    (∀ x ∈ u, x < M) → dp (u ++ M :: v) = u.length
  | [], h, _, _ => absurd rfl h
  | [a], _, _, hM => by
    have : ¬ M ≤ a := by have := hM a (by simp); omega
    simp [dp, this]
  | a :: b :: u, _, hp, hM => by
    have hba : b ≤ a := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
    have ih := dp_app M v (b :: u) (by simp) (List.pairwise_cons.1 hp).2
      (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, dp, if_pos hba] at ih ⊢
    rw [ih]; simp

lemma dp_ins (M : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < M) (j : ℕ) (hj : j ≤ dp l) :
    dp (l.insertIdx j M) = if j = 0 then dp l + 1 else j := by
  have hjl : j ≤ l.length := le_trans hj (dp_le l)
  rcases j with _ | j
  · simp only [List.insertIdx_zero, if_true]
    rcases l with _ | ⟨b, t⟩
    · simp [dp]
    · have : b ≤ M := le_of_lt (hl b (by simp))
      simp [dp, this]
  · rw [if_neg (by omega), insertIdx_eq M l _ hjl]
    have hne : l.take (j + 1) ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h
      · omega
      · subst h; simp at hjl
    rw [dp_app M _ _ hne ((take_dec_iff l (j + 1) hjl).2 hj)
      (fun x hx => hl x ((List.take_sublist _ _).subset hx))]
    simp; omega

open Classical in
noncomputable def Qc (d k : ℕ) : ℕ := ((S d).filter (fun l => ¬ Inc l 3 ∧ k ≤ dp l)).card

lemma sum_unique (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (huniq : ∀ i j, P i → P j → i = j)
    (j0 : ℕ) (hj0 : P j0) (hb : j0 < n) :
    (∑ j ∈ Finset.range n, if P j then (1 : ℕ) else 0) = 1 := by
  rw [Finset.sum_eq_single j0]
  · rw [if_pos hj0]
  · intro b _ hbj; rw [if_neg]; intro hb'; exact hbj (huniq b j0 hb' hj0)
  · intro hj'; exact absurd (Finset.mem_range.2 hb) hj'

lemma sum_none (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (h : ∀ j, ¬ P j) :
    (∑ j ∈ Finset.range n, if P j then (1 : ℕ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro j _; rw [if_neg (h j)]

lemma perl (d D k : ℕ) (hD : D ≤ d) (hk : 1 ≤ k) (A : Prop) [Decidable A] :
    (∑ j ∈ Finset.range (d + 1),
      if A ∧ j ≤ D ∧ k ≤ (if j = 0 then D + 1 else j) then (1 : ℕ) else 0) =
    (if A ∧ k - 1 ≤ D then 1 else 0) + ∑ j ∈ Finset.range (d + 1),
      if A ∧ j ≤ D ∧ k + 1 ≤ (if j = 0 then D + 1 else j) then (1 : ℕ) else 0 := by
  have hsplit : ∀ j, (if A ∧ j ≤ D ∧ k ≤ (if j = 0 then D + 1 else j) then (1 : ℕ) else 0) =
      (if A ∧ j ≤ D ∧ k + 1 ≤ (if j = 0 then D + 1 else j) then 1 else 0) +
      (if A ∧ j ≤ D ∧ (if j = 0 then D + 1 else j) = k then 1 else 0) := by
    intro j
    by_cases hA : A
    · simp only [hA, true_and]
      split_ifs <;> omega
    · simp [hA]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, add_comm]
  congr 1
  by_cases hA : A
  · simp only [hA, true_and]
    by_cases hkD : k - 1 ≤ D
    · rw [if_pos hkD]
      by_cases hkD' : k = D + 1
      · exact sum_unique _ _ (fun i j hi hj => by split_ifs at hi hj <;> omega) 0
          (by simp; omega) (by omega)
      · exact sum_unique _ _ (fun i j hi hj => by split_ifs at hi hj <;> omega) k
          (by split_ifs <;> omega) (by omega)
    · rw [if_neg hkD]
      exact sum_none _ _ (fun j hj => by split_ifs at hj <;> omega)
  · simp [hA]

open Classical in
lemma Qc_rec (d k : ℕ) (hk : 1 ≤ k) : Qc (d + 1) k = Qc d (k - 1) + Qc (d + 1) (k + 1) := by
  have key : ∀ k', Qc (d + 1) k' = ∑ l ∈ S d, ∑ j ∈ Finset.range (d + 1),
      if ¬ Inc l 3 ∧ j ≤ dp l ∧ k' ≤ (if j = 0 then dp l + 1 else j) then (1 : ℕ) else 0 := by
    intro k'
    rw [Qc, Finset.card_filter, GT]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : ∀ x ∈ l, x < d + 1 := fun x hx => by have := (S_mem hl).1 hx; omega
    have hjl : j ≤ l.length := by rw [S_length hl]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := inc3_ins (d + 1) l hlt j hjl
    have h2 : Inc (l.take j) 2 ↔ ¬ j ≤ dp l := by
      rw [← take_dec_iff l j hjl, ← not_inc2, not_not]
    by_cases hA : Inc l 3
    · rw [if_neg (fun h => h.1 (h1.2 (Or.inl hA))), if_neg (fun h => h.1 hA)]
    · by_cases hj' : j ≤ dp l
      · rw [dp_ins (d + 1) l hlt j hj']
        have : ¬ Inc (l.insertIdx j (d + 1)) 3 := by
          rw [h1]; push Not; exact ⟨hA, fun h => (h2.1 h) hj'⟩
        simp only [this, hA, hj', not_false_eq_true, true_and]
      · rw [if_neg (fun h => h.1 (h1.2 (Or.inr (h2.2 hj')))), if_neg (fun h => hj' h.2.1)]
  rw [key, key, Qc, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hD : dp l ≤ d := by have := dp_le l; rw [S_length hl] at this; exact this
  rw [perl d (dp l) k hD hk (¬ Inc l 3)]

open Classical in
lemma Qc_top (d : ℕ) : Qc d (d + 1) = 0 := by
  rw [Qc, Finset.card_eq_zero]
  apply Finset.filter_false_of_mem
  intro l hl h
  have := dp_le l; rw [S_length hl] at this; omega

open Classical in
lemma Qc_zero (d : ℕ) : Qc (d + 1) 0 = Qc (d + 1) 1 := by
  rw [Qc, Qc]
  congr 1
  apply Finset.filter_congr
  intro l hl
  have : l ≠ [] := by intro h; subst h; have := S_length hl; simp at this
  have := dp_pos l this
  constructor <;> intro h <;> exact ⟨h.1, by omega⟩

open Classical in
lemma Qc_zero_zero : Qc 0 0 = 1 := by
  rw [Qc, S_zero]
  have : ¬ Inc [] 3 := by rintro ⟨s, hs, hl, _⟩; simp at hs; subst hs; simp at hl
  simp [Finset.filter_singleton, this]

theorem Qc_closed : ∀ d k, k ≤ d → Qc d k + (2 * d - k).choose (d + 1) = (2 * d - k).choose d := by
  intro d
  induction d with
  | zero => intro k hk; have : k = 0 := by omega
            subst this; simp [Qc_zero_zero]
  | succ d ih =>
    have main : ∀ t k, d + 1 - k = t → 1 ≤ k → k ≤ d + 1 →
        Qc (d + 1) k + (2 * (d + 1) - k).choose (d + 1 + 1) =
          (2 * (d + 1) - k).choose (d + 1) := by
      intro t
      induction t with
      | zero =>
        intro k ht hk1 hk2
        have hk : k = d + 1 := by omega
        subst hk
        rw [Qc_rec d (d + 1) hk1, Qc_top (d + 1)]
        have := ih d le_rfl
        rw [show d + 1 - 1 = d by omega]
        rw [show 2 * d - d = d by omega, Nat.choose_self, Nat.choose_succ_self] at this
        rw [show 2 * (d + 1) - (d + 1) = d + 1 by omega, Nat.choose_self, Nat.choose_succ_self]
        omega
      | succ t iht =>
        intro k ht hk1 hk2
        rw [Qc_rec d k hk1]
        have h1 := ih (k - 1) (by omega)
        have h2 := iht (k + 1) (by omega) (by omega) (by omega)
        set n := 2 * d + 1 - k with hn
        have e1 : 2 * d - (k - 1) = n := by omega
        have e2 : 2 * (d + 1) - (k + 1) = n := by omega
        have e3 : 2 * (d + 1) - k = n + 1 := by omega
        rw [e1] at h1; rw [e2] at h2; rw [e3]
        have p1 : (n + 1).choose (d + 1 + 1) = n.choose (d + 1) + n.choose (d + 1 + 1) :=
          Nat.choose_succ_succ' n (d + 1)
        have p2 : (n + 1).choose (d + 1) = n.choose d + n.choose (d + 1) :=
          Nat.choose_succ_succ' n d
        rw [p1, p2]; omega
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h := main d 1 (by omega) le_rfl (by omega)
      rw [Qc_zero]
      have p1 : (2 * (d + 1)).choose (d + 1 + 1) =
          (2 * d + 1).choose (d + 1) + (2 * d + 1).choose (d + 1 + 1) := by
        rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring]; exact Nat.choose_succ_succ' _ _
      have p2 : (2 * (d + 1)).choose (d + 1) = (2 * d + 1).choose d + (2 * d + 1).choose (d + 1) := by
        rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring]; exact Nat.choose_succ_succ' _ _
      have p3 : (2 * d + 1).choose d = (2 * d + 1).choose (d + 1) := by
        rw [Nat.choose_symm_of_eq_add]; omega
      rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega] at h
      rw [Nat.sub_zero, p1, p2, p3]; omega
    · exact main _ k rfl hk1 hk

open Classical in
theorem cat3_eq (d : ℕ) : cat3 d + (2 * d).choose (d + 1) = (2 * d).choose d := by
  have h := Qc_closed d 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at h
  rw [← h, cat3, Qc]
  congr 2
  apply Finset.filter_congr
  intro l _; simp


/-! ## Part H : counting hook shapes -/

def flagsAux : List ℕ → List ℕ → List Bool
  | _, [] => []
  | R, x :: v => (rowInsert x R).2.isNone :: flagsAux (rowInsert x R).1 v

def flags (w : List ℕ) : List Bool := flagsAux [] w

def insB : List Bool → List ℕ → ℕ → List ℕ
  | [], bs, _ => bs
  | true :: _, bs, M => M :: bs
  | false :: f, [], M => insB f [] M
  | false :: f, b :: bs, M => b :: insB f bs M

def flipFirst : List Bool → List Bool
  | [] => []
  | true :: f => false :: f
  | false :: f => false :: flipFirst f

lemma foldl_B : ∀ (v R B : List ℕ), v.foldl stepR (R, B) =
    ((v.foldl stepR (R, [])).1, B ++ (v.foldl stepR (R, [])).2)
  | [], R, B => by simp
  | x :: v, R, B => by
    simp only [List.foldl_cons, stepR]
    rw [foldl_B v _ (B ++ _), foldl_B v _ ([] ++ _)]
    simp

lemma rowIns_M (x M : ℕ) (hx : x < M) : ∀ R : List ℕ, rowInsert x (R ++ [M]) =
    if (rowInsert x R).2 = none then (R ++ [x], some M)
    else ((rowInsert x R).1 ++ [M], (rowInsert x R).2)
  | [] => by simp [rowInsert, hx]
  | y :: R => by
    have ih := rowIns_M x M hx R
    by_cases h : x < y
    · simp [rowInsert, h]
    · simp only [List.cons_append, rowInsert, h, if_false]
      rw [ih]
      rcases h2 : (rowInsert x R).2 with _ | z <;> simp

lemma rowInsert_big (M : ℕ) : ∀ R : List ℕ, (∀ y ∈ R, y < M) → rowInsert M R = (R ++ [M], none)
  | [], _ => rfl
  | y :: R, h => by
    have hy : ¬ M < y := by have := h y (by simp); omega
    have ih := rowInsert_big M R (fun z hz => h z (by simp [hz]))
    simp [rowInsert, hy, ih]

lemma MI (M : ℕ) : ∀ (v R : List ℕ), (∀ x ∈ v, x < M) →
    v.foldl stepR (R ++ [M], []) =
      ((if true ∈ flagsAux R v then (v.foldl stepR (R, [])).1
        else (v.foldl stepR (R, [])).1 ++ [M]),
        insB (flagsAux R v) (v.foldl stepR (R, [])).2 M) ∧
    flagsAux (R ++ [M]) v = flipFirst (flagsAux R v)
  | [], R, _ => by simp [flagsAux, insB, flipFirst]
  | x :: v, R, hv => by
    have hx : x < M := hv x (by simp)
    have hv' : ∀ y ∈ v, y < M := fun y hy => hv y (by simp [hy])
    rcases ht : (rowInsert x R).2 with _ | y
    · have hR := (rowInsert_none_eq x R ht).1
      have h1 : rowInsert x (R ++ [M]) = (R ++ [x], some M) := by
        rw [rowIns_M x M hx R, if_pos ht]
      simp only [List.foldl_cons, stepR, flagsAux, h1, ht, hR, Option.isNone_none,
        Option.isNone_some, Option.toList_some, Option.toList_none, List.nil_append,
        List.append_nil]
      rw [foldl_B v (R ++ [x]) [M]]
      simp [insB, flipFirst]
    · have h1 : rowInsert x (R ++ [M]) = ((rowInsert x R).1 ++ [M], some y) := by
        rw [rowIns_M x M hx R, if_neg (by rw [ht]; simp), ht]
      obtain ⟨ih1, ih2⟩ := MI M v (rowInsert x R).1 hv'
      simp only [List.foldl_cons, stepR, flagsAux, h1, ht,
        Option.isNone_some, Option.toList_some, List.nil_append]
      rw [foldl_B v ((rowInsert x R).1 ++ [M]) [y], foldl_B v (rowInsert x R).1 [y], ih1, ih2]
      simp [insB, flipFirst]

lemma flags_append : ∀ (u R v : List ℕ),
    flagsAux R (u ++ v) = flagsAux R u ++ flagsAux (u.foldl stepR (R, [])).1 v
  | [], R, v => by simp [flagsAux]
  | x :: u, R, v => by
    simp only [List.cons_append, flagsAux, List.foldl_cons, stepR]
    rw [flags_append u _ v, foldl_B u (rowInsert x R).1 ([] ++ (rowInsert x R).2.toList)]

lemma len_flags : ∀ (v R : List ℕ), (flagsAux R v).length = v.length
  | [], _ => rfl
  | x :: v, R => by simp [flagsAux, len_flags v]

lemma count_false : ∀ (v R : List ℕ), (v.foldl stepR (R, [])).2.length = (flagsAux R v).count false
  | [], R => by simp [flagsAux]
  | x :: v, R => by
    simp only [List.foldl_cons, stepR, flagsAux, List.nil_append]
    rw [foldl_B, List.length_append, count_false v, List.count_cons]
    rcases (rowInsert x R).2 with _ | y <;> simp [Nat.add_comm]

lemma flipFirst_notrue : ∀ f : List Bool, true ∉ f → flipFirst f = f
  | [], _ => rfl
  | true :: f, h => by simp at h
  | false :: f, h => by
    simp only [List.mem_cons, Bool.true_eq_false, false_or] at h
    simp [flipFirst, flipFirst_notrue f h]

lemma insB_notrue (M : ℕ) : ∀ (f : List Bool) (bs : List ℕ), true ∉ f → insB f bs M = bs
  | [], bs, _ => rfl
  | true :: f, bs, h => by simp at h
  | false :: f, [], h => by
    simp only [List.mem_cons, Bool.true_eq_false, false_or] at h
    rw [insB]; exact insB_notrue M f [] h
  | false :: f, b :: bs, h => by
    simp only [List.mem_cons, Bool.true_eq_false, false_or] at h
    rw [insB, insB_notrue M f bs h]

def NI (l : List ℕ) : Prop := l.Pairwise (fun a b => b ≤ a)

lemma hookNI (M : ℕ) : ∀ (f : List Bool) (bs Bu : List ℕ), (∀ e ∈ Bu ++ bs, e < M) →
    bs.length = f.count false →
    (NI (Bu ++ insB f bs M) ↔ NI (Bu ++ bs) ∧ (true ∉ f ∨ (Bu = [] ∧ f.head? = some true)))
  | [], bs, Bu, _, _ => by simp [insB]
  | true :: f, bs, Bu, hM, _ => by
    simp only [insB, List.mem_cons, true_or, not_true_eq_false, List.head?_cons, false_or,
      and_true]
    constructor
    · intro h
      rcases Bu with _ | ⟨e, Bu⟩
      · refine ⟨(List.pairwise_cons.1 h).2, rfl⟩
      · exfalso
        have := List.rel_of_pairwise_cons h (show M ∈ Bu ++ M :: bs by simp)
        have := hM e (by simp); omega
    · rintro ⟨h, rfl⟩
      simp only [List.nil_append, NI] at h ⊢
      exact List.pairwise_cons.2 ⟨fun a ha => le_of_lt (hM a (by simp [ha])), h⟩
  | false :: f, [], Bu, _, hc => by simp at hc
  | false :: f, b :: bs, Bu, hM, hc => by
    simp only [List.count_cons_self, List.length_cons, Nat.add_right_cancel_iff] at hc
    simp only [insB, List.mem_cons, Bool.true_eq_false, false_or, List.head?_cons,
      Option.some.injEq, Bool.false_eq_true, and_false, or_false]
    have := hookNI M f bs (Bu ++ [b]) (by intro e he; apply hM; simpa using he) hc
    simp only [List.append_assoc, List.singleton_append, List.append_eq_nil_iff,
      List.cons_ne_nil, and_false, false_and, or_false] at this
    exact this

lemma flags_cons (x : ℕ) (v : List ℕ) : flags (x :: v) = true :: flagsAux [x] v := by
  simp [flags, flagsAux, rowInsert]

lemma rowP_eq_foldl (w : List ℕ) : rowP w = w.foldl stepR ([], []) := rfl

theorem hook_ins (M : ℕ) (u v : List ℕ) (hu : ∀ x ∈ u, x < M) (hv : ∀ x ∈ v, x < M) :
    (NI (rowP (u ++ M :: v)).2 ↔ NI (rowP (u ++ v)).2 ∧
       (true ∉ flagsAux (rowP u).1 v ∨
         (false ∉ flags u ∧ (flagsAux (rowP u).1 v).head? = some true))) ∧
    flags (u ++ M :: v) = flags u ++ true :: flipFirst (flagsAux (rowP u).1 v) ∧
    flags (u ++ v) = flags u ++ flagsAux (rowP u).1 v := by
  have hRu : ∀ y ∈ (rowP u).1, y < M := fun y hy => hu y (rowP_row_sub u hy)
  have hstep : stepR (rowP u) M = ((rowP u).1 ++ [M], (rowP u).2) := by
    simp [stepR, rowInsert_big M _ hRu]
  have e1 : rowP (u ++ M :: v) =
      ((v.foldl stepR ((rowP u).1 ++ [M], [])).1,
        (rowP u).2 ++ (v.foldl stepR ((rowP u).1 ++ [M], [])).2) := by
    rw [rowP_eq_foldl, List.foldl_append, ← rowP_eq_foldl, List.foldl_cons, hstep, foldl_B]
  have e2 : rowP (u ++ v) = ((v.foldl stepR ((rowP u).1, [])).1,
        (rowP u).2 ++ (v.foldl stepR ((rowP u).1, [])).2) := by
    rw [rowP_eq_foldl, List.foldl_append, ← rowP_eq_foldl]
    conv_lhs => rw [show rowP u = ((rowP u).1, (rowP u).2) from rfl]
    rw [foldl_B]
  obtain ⟨m1, m2⟩ := MI M v (rowP u).1 hv
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, m1]
    simp only
    have hlen := count_false v (rowP u).1
    have hBu : (rowP u).2 = [] ↔ false ∉ flags u := by
      have := count_false u []
      rw [← rowP_eq_foldl] at this
      rw [← List.length_eq_zero_iff, this, List.count_eq_zero]; rfl
    rw [hookNI M _ _ _ ?_ hlen, hBu]
    intro e he
    have : e ∈ (rowP (u ++ v)).2 := by rw [e2]; exact he
    have := rowP_b_sub _ this
    rcases List.mem_append.1 this with h | h
    · exact hu e h
    · exact hv e h
  · simp only [flags]
    rw [flags_append, ← rowP_eq_foldl]
    simp only [flagsAux, rowInsert_big M _ hRu, Option.isNone_none, m2]
  · simp only [flags]
    rw [flags_append, ← rowP_eq_foldl]


/-! ## Part H2 : the hook count -/

def HA (g' g : List Bool) : Prop := ∃ a z, true ∉ z ∧ g' = a ++ z ∧ g = a ++ true :: z

def HB (g' g : List Bool) : Prop :=
  ∃ a r, false ∉ a ∧ g' = a ++ true :: r ∧ g = a ++ true :: false :: r

lemma U1 : ∀ (a a' z z' : List Bool), true ∉ z → true ∉ z' →
    a ++ true :: z = a' ++ true :: z' → a = a'
  | [], [], _, _, _, _, _ => rfl
  | [], c :: a', z, z', hz, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exfalso; apply hz; rw [h.2]; simp
  | c :: a, [], z, z', _, hz', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exfalso; apply hz'; rw [← h.2]; simp
  | c :: a, c' :: a', z, z', hz, hz', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, U1 a a' z z' hz hz' h.2]

lemma U2 : ∀ (a a' r r' : List Bool), false ∉ a → false ∉ a' →
    a ++ true :: false :: r = a' ++ true :: false :: r' → a = a'
  | [], [], _, _, _, _, _ => rfl
  | [], c :: a', r, r', _, ha', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exfalso
    rcases a' with _ | ⟨c2, a'⟩
    · simp at h
    · simp only [List.cons_append, List.cons.injEq] at h
      apply ha'; rw [← h.2.1]; simp
  | c :: a, [], r, r', ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exfalso
    rcases a with _ | ⟨c2, a⟩
    · simp at h
    · simp only [List.cons_append, List.cons.injEq] at h
      apply ha; rw [h.2.1]; simp
  | c :: a, c' :: a', r, r', ha, ha', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, U2 a a' r r' (fun h' => ha (by simp [h'])) (fun h' => ha' (by simp [h'])) h.2]

lemma sum_unique' (P : ℕ → Prop) [DecidablePred P] (n : ℕ)
    (huniq : ∀ i j, i < n → j < n → P i → P j → i = j)
    (j0 : ℕ) (hj0 : P j0) (hb : j0 < n) :
    (∑ j ∈ Finset.range n, if P j then (1 : ℕ) else 0) = 1 := by
  rw [Finset.sum_eq_single j0]
  · rw [if_pos hj0]
  · intro b hb' hbj; rw [if_neg]; intro hP
    exact hbj (huniq b j0 (Finset.mem_range.1 hb') hb hP hj0)
  · intro hj'; exact absurd (Finset.mem_range.2 hb) hj'

lemma ite_split {X A B : Prop} [Decidable X] [Decidable A] [Decidable B] (h : X ↔ A ∨ B)
    (hd : ¬ (A ∧ B)) : (if X then (1 : ℕ) else 0) = (if A then 1 else 0) + (if B then 1 else 0) := by
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma flags_len (l : List ℕ) : (flags l).length = l.length := len_flags l []

open Classical in
lemma step_sum (d : ℕ) (l : List ℕ) (hl : l ∈ S d) (g : List Bool) (N : Prop) [Decidable N]
    (hN : N ↔ NI (rowP l).2) :
    (∑ j ∈ Finset.range (d + 1),
      if NI (rowP (l.insertIdx j (d + 1))).2 ∧ flags (l.insertIdx j (d + 1)) = g then (1 : ℕ)
      else 0) =
    (if N ∧ HA (flags l) g then 1 else 0) + (if N ∧ HB (flags l) g then 1 else 0) := by
  have hlt : ∀ x ∈ l, x < d + 1 := fun x hx => by have := (S_mem hl).1 hx; omega
  have hlen : l.length = d := S_length hl
  set g' := flags l with hg'
  have hg'len : g'.length = d := by rw [hg', flags_len, hlen]
  -- pointwise description
  have point : ∀ j, j < d + 1 →
      ((NI (rowP (l.insertIdx j (d + 1))).2 ∧ flags (l.insertIdx j (d + 1)) = g) ↔
        (N ∧ (true ∉ g'.drop j ∧ g = g'.take j ++ true :: g'.drop j)) ∨
        (N ∧ (false ∉ g'.take j ∧ (g'.drop j).head? = some true ∧
          g = g'.take j ++ true :: flipFirst (g'.drop j)))) := by
    intro j hj
    have hjl : j ≤ l.length := by omega
    rw [insertIdx_eq (d + 1) l j hjl]
    obtain ⟨h1, h2, h3⟩ := hook_ins (d + 1) (l.take j) (l.drop j)
      (fun x hx => hlt x ((List.take_sublist _ _).subset hx))
      (fun x hx => hlt x ((List.drop_sublist _ _).subset hx))
    rw [List.take_append_drop] at h1 h3
    have htk : g'.take j = flags (l.take j) := by
      rw [hg', h3, List.take_left' (by rw [flags_len]; simp; omega)]
    have hdr : g'.drop j = flagsAux (rowP (l.take j)).1 (l.drop j) := by
      rw [hg', h3, List.drop_left' (by rw [flags_len]; simp; omega)]
    rw [h1, h2, htk, hdr, ← hN]
    constructor
    · rintro ⟨⟨hN', hor⟩, hg⟩
      rcases hor with ht | ⟨hf, hh⟩
      · left; exact ⟨hN', ht, by rw [← hg, flipFirst_notrue _ ht]⟩
      · right; exact ⟨hN', hf, hh, hg.symm⟩
    · rintro (⟨hN', ht, hg⟩ | ⟨hN', hf, hh, hg⟩)
      · exact ⟨⟨hN', Or.inl ht⟩, by rw [hg, flipFirst_notrue _ ht]⟩
      · exact ⟨⟨hN', Or.inr ⟨hf, hh⟩⟩, hg.symm⟩
  have hdisj : ∀ j, ¬ ((N ∧ (true ∉ g'.drop j ∧ g = g'.take j ++ true :: g'.drop j)) ∧
      (N ∧ (false ∉ g'.take j ∧ (g'.drop j).head? = some true ∧
          g = g'.take j ++ true :: flipFirst (g'.drop j)))) := by
    rintro j ⟨⟨_, ht, _⟩, ⟨_, _, hh, _⟩⟩
    apply ht
    rcases hd : g'.drop j with _ | ⟨c, r⟩
    · rw [hd] at hh; simp at hh
    · rw [hd] at hh; simp at hh; simp [hh]
  rw [Finset.sum_congr rfl (fun j hj => ite_split (point j (Finset.mem_range.1 hj)) (hdisj j))]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hA : N ∧ HA g' g
    · rw [if_pos hA]
      obtain ⟨hN', a, z, hz, hga, hg⟩ := hA
      apply sum_unique' _ _ _ a.length
      · refine ⟨hN', ?_, ?_⟩
        · rw [hga, List.drop_left]; exact hz
        · rw [hga, List.take_left, List.drop_left]; exact hg
      · have : g'.length = a.length + z.length := by rw [hga]; simp
        omega
      · intro i j hi hj ⟨_, hi1, hi2⟩ ⟨_, hj1, hj2⟩
        have := U1 _ _ _ _ hi1 hj1 (hi2.symm.trans hj2)
        have e := congrArg List.length this
        simp only [List.length_take] at e; omega
    · rw [if_neg hA]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨hN', ht, hg⟩
      exact hA ⟨hN', g'.take j, g'.drop j, ht, (List.take_append_drop _ _).symm, hg⟩
  · by_cases hB : N ∧ HB g' g
    · rw [if_pos hB]
      obtain ⟨hN', a, r, ha, hga, hg⟩ := hB
      apply sum_unique' _ _ _ a.length
      · refine ⟨hN', ?_, ?_, ?_⟩
        · rw [hga, List.take_left]; exact ha
        · rw [hga, List.drop_left]; rfl
        · rw [hga, List.take_left, List.drop_left]; exact hg
      · have : g'.length = a.length + r.length + 1 := by rw [hga]; simp; omega
        omega
      · intro i j hi hj ⟨_, hi1, hi2, hi3⟩ ⟨_, hj1, hj2, hj3⟩
        rcases hdi : g'.drop i with _ | ⟨ci, ri⟩
        · rw [hdi] at hi2; simp at hi2
        rcases hdj : g'.drop j with _ | ⟨cj, rj⟩
        · rw [hdj] at hj2; simp at hj2
        rw [hdi] at hi2 hi3; rw [hdj] at hj2 hj3
        simp at hi2 hj2; subst hi2; subst hj2
        simp only [flipFirst] at hi3 hj3
        have := U2 _ _ _ _ hi1 hj1 (hi3.symm.trans hj3)
        have e := congrArg List.length this
        simp only [List.length_take] at e; omega
    · rw [if_neg hB]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨hN', hf, hh, hg⟩
      rcases hd : g'.drop j with _ | ⟨c, r⟩
      · rw [hd] at hh; simp at hh
      · rw [hd] at hh hg; simp at hh; subst hh
        simp only [flipFirst] at hg
        exact hB ⟨hN', g'.take j, r, hf, by rw [← hd, List.take_append_drop], hg⟩

open Classical in
noncomputable def Hd (d : ℕ) (g : List Bool) : ℕ :=
  ((S d).filter (fun l => NI (rowP l).2 ∧ flags l = g)).card

def Vd (d : ℕ) (g : List Bool) : ℕ :=
  if g.length = d ∧ (d = 0 ∨ g.head? = some true) then (d - 1).choose (g.count true - 1) else 0

lemma flags_valid {d : ℕ} {l : List ℕ} (hl : l ∈ S d) :
    (flags l).length = d ∧ (d = 0 ∨ (flags l).head? = some true) := by
  refine ⟨by rw [flags_len, S_length hl], ?_⟩
  rcases l with _ | ⟨x, v⟩
  · left; have := S_length hl; simp at this; omega
  · right; rw [flags_cons]; rfl

open Classical in
lemma Hd_rec (d : ℕ) (g : List Bool) :
    Hd (d + 1) g = ((S d).filter (fun l => NI (rowP l).2 ∧ HA (flags l) g)).card +
      ((S d).filter (fun l => NI (rowP l).2 ∧ HB (flags l) g)).card := by
  rw [Hd, Finset.card_filter, GT, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  exact step_sum d l hl g _ Iff.rfl

lemma D1 (g : List Bool) (h : true ∈ g) : ∃ a z, true ∉ z ∧ g = a ++ true :: z := by
  induction g using List.reverseRecOn with
  | nil => simp at h
  | append_singleton g c ih =>
    cases c
    · have : true ∈ g := by simpa using h
      obtain ⟨a, z, hz, rfl⟩ := ih this
      exact ⟨a, z ++ [false], by simpa using hz, by simp⟩
    · exact ⟨g, [], by simp, rfl⟩

lemma D2 : ∀ g : List Bool, g.head? = some true → false ∈ g →
    ∃ a r, false ∉ a ∧ g = a ++ true :: false :: r
  | [], h, _ => by simp at h
  | [c], h, hf => by simp at h hf; simp [h] at hf
  | c :: c' :: g, h, hf => by
    simp at h; subst h
    cases c'
    · exact ⟨[], g, by simp, rfl⟩
    · have hf' : false ∈ true :: g := by simpa using hf
      obtain ⟨a, r, ha, he⟩ := D2 (true :: g) rfl hf'
      exact ⟨true :: a, r, by simpa using ha, by rw [he]; rfl⟩

open Classical in
lemma filter_HA (d : ℕ) (a z : List Bool) (hz : true ∉ z) (N : List ℕ → Prop) [DecidablePred N] :
    (S d).filter (fun l => N l ∧ HA (flags l) (a ++ true :: z)) =
      (S d).filter (fun l => N l ∧ flags l = a ++ z) := by
  apply Finset.filter_congr
  intro l _
  constructor
  · rintro ⟨hN, a', z', hz', h1, h2⟩
    have := U1 a a' z z' hz hz' h2
    subst this
    simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h2
    subst h2; exact ⟨hN, h1⟩
  · rintro ⟨hN, h⟩; exact ⟨hN, a, z, hz, h, rfl⟩

open Classical in
lemma filter_HB (d : ℕ) (a r : List Bool) (ha : false ∉ a) (N : List ℕ → Prop)
    [DecidablePred N] :
    (S d).filter (fun l => N l ∧ HB (flags l) (a ++ true :: false :: r)) =
      (S d).filter (fun l => N l ∧ flags l = a ++ true :: r) := by
  apply Finset.filter_congr
  intro l _
  constructor
  · rintro ⟨hN, a', r', ha', h1, h2⟩
    have := U2 a a' r r' ha ha' h2
    subst this
    simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at h2
    subst h2; exact ⟨hN, h1⟩
  · rintro ⟨hN, h⟩; exact ⟨hN, a, r, ha, h, rfl⟩

open Classical in
lemma filter_HB_none (d : ℕ) (g : List Bool) (hg : false ∉ g) (N : List ℕ → Prop)
    [DecidablePred N] :
    (S d).filter (fun l => N l ∧ HB (flags l) g) = ∅ := by
  apply Finset.filter_false_of_mem
  rintro l _ ⟨_, a, r, _, _, h2⟩
  apply hg; rw [h2]; simp

lemma Vd_pos (d : ℕ) (g : List Bool) (hl : g.length = d) (hh : g.head? = some true) :
    Vd d g = (d - 1).choose (g.count true - 1) := by
  rw [Vd, if_pos ⟨hl, Or.inr hh⟩]

lemma Vd_neg (d : ℕ) (g : List Bool) (hd : 1 ≤ d) (hh : ¬ g.head? = some true) : Vd d g = 0 := by
  rw [Vd, if_neg]; rintro ⟨_, h | h⟩
  · omega
  · exact hh h

open Classical in
theorem Hd_eq : ∀ d g, Hd d g = Vd d g := by
  intro d
  induction d with
  | zero =>
    intro g
    rw [Hd, S_zero, Vd]
    have hfl : flags [] = [] := rfl
    have hN : NI (rowP []).2 := by simp [rowP, NI]
    by_cases hg : g = []
    · subst hg; simp [Finset.filter_singleton, hfl, hN]
    · have : g.length ≠ 0 := by simpa using hg
      rw [if_neg (by tauto), Finset.card_eq_zero]
      apply Finset.filter_false_of_mem
      intro l hl h; simp at hl; subst hl; exact hg (h.2 ▸ hfl)
  | succ d ih =>
    intro g
    by_cases hv : g.length = d + 1 ∧ g.head? = some true
    · obtain ⟨hlen, hhead⟩ := hv
      have htrue : true ∈ g := List.mem_of_mem_head? hhead
      rw [Vd_pos (d + 1) g hlen hhead, Nat.add_sub_cancel, Hd_rec]
      obtain ⟨a, z, hz, hg⟩ := D1 g htrue
      have hHA : ((S d).filter (fun l => NI (rowP l).2 ∧ HA (flags l) g)).card =
          Vd d (a ++ z) := by
        rw [hg, filter_HA d a z hz, ← Hd, ih]
      rw [hHA]
      have hcz : z.count true = 0 := List.count_eq_zero.2 hz
      have hct : g.count true = a.count true + 1 := by
        rw [hg]; simp [List.count_append, hcz]
      have hl2 : (a ++ z).length = d := by rw [hg] at hlen; simp at hlen ⊢; omega
      rw [hct, Nat.add_sub_cancel]
      by_cases hf : false ∈ g
      · obtain ⟨a3, r2, ha3, he⟩ := D2 g hhead hf
        have hl3 : (a3 ++ true :: r2).length = d := by
          have := congrArg List.length he; rw [hlen] at this; simp at this ⊢; omega
        have hd1 : 1 ≤ d := by simp at hl3; omega
        have hh3 : (a3 ++ true :: r2).head? = some true := by
          rcases a3 with _ | ⟨c, a3⟩
          · rfl
          · have := congrArg List.head? he; rw [hhead] at this; simp at this ⊢; exact this
        have hc3 : (a3 ++ true :: r2).count true = a.count true + 1 := by
          have := congrArg (List.count true) he
          rw [hct] at this; simp [List.count_append] at this ⊢; omega
        have hHB : ((S d).filter (fun l => NI (rowP l).2 ∧ HB (flags l) g)).card =
            (d - 1).choose (a.count true) := by
          rw [he, filter_HB d a3 r2 ha3, ← Hd, ih, Vd_pos d _ hl3 hh3, hc3, Nat.add_sub_cancel]
        rw [hHB]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        rcases a with _ | ⟨c, a⟩
        · simp only [List.nil_append] at hl2 ⊢
          have hzh : ¬ z.head? = some true := by
            rcases z with _ | ⟨c, z⟩
            · simp
            · simp at hz ⊢; exact hz.1
          rw [Vd_neg _ z (by omega) hzh]; simp
        · have hc : c = true := by rw [hg] at hhead; simpa using hhead
          subst hc
          rw [Vd_pos _ _ hl2 rfl, List.count_append, hcz, add_zero, Nat.add_sub_cancel]
          simp only [List.count_cons_self, Nat.add_sub_cancel]
          rw [Nat.choose_succ_succ' d' (a.count true)]
      · have hHB : ((S d).filter (fun l => NI (rowP l).2 ∧ HB (flags l) g)).card = 0 := by
          rw [filter_HB_none d g hf, Finset.card_empty]
        rw [hHB, add_zero]
        have hall : g.count true = g.length := by
          rw [List.count_eq_length]; intro b hb; cases b
          · exact absurd hb hf
          · rfl
        rw [hct, hlen] at hall
        have hca : a.count true = d := by omega
        rw [hca, Nat.choose_self]
        rcases a with _ | ⟨c, a⟩
        · simp at hca; subst hca
          simp at hl2; subst hl2; simp [Vd]
        · have hc : c = true := by rw [hg] at hhead; simpa using hhead
          subst hc
          have hd1 : 1 ≤ d := by simp at hl2; omega
          rw [Vd_pos _ _ hl2 rfl, List.count_append, hcz, add_zero, hca, Nat.choose_self]
    · rw [Vd, if_neg (by tauto), Hd, Finset.card_eq_zero]
      apply Finset.filter_false_of_mem
      intro l hl h
      obtain ⟨h1, h2⟩ := flags_valid hl
      rw [h.2] at h1 h2
      exact hv ⟨h1, h2.resolve_left (by omega)⟩

lemma count_ofFn_mem (d : ℕ) (s : Finset (Fin d)) :
    (List.ofFn (fun i : Fin d => decide (i ∈ s))).count true = s.card := by
  have h1 : s.card = ∑ i : Fin d, if i ∈ s then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [h1, Fin.sum_univ_def, List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  generalize List.finRange d = L
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : a ∈ s <;> simp [h, add_comm]

open Classical in
theorem hook22_succ (d : ℕ) : hook22 (d + 1) = (2 * d).choose d := by
  let G : Finset (List Bool) := (Finset.univ : Finset (Finset (Fin d))).image
    (fun s => true :: List.ofFn (fun i : Fin d => decide (i ∈ s)))
  have hmaps : Set.MapsTo flags ↑((S (d + 1)).filter (fun l => NI (rowP l).2)) ↑G := by
    intro l hl
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hl
    obtain ⟨h1, h2⟩ := flags_valid hl.1
    rcases hf : flags l with _ | ⟨c, g1⟩
    · rw [hf] at h1; simp at h1
    · rw [hf] at h1 h2
      simp at h2; subst h2
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, G]
      refine ⟨Finset.univ.filter (fun i : Fin d => g1[i.1]'(by simp at h1; omega) = true), ?_⟩
      simp only [List.cons.injEq, true_and]
      apply List.ext_getElem
      · simp at h1 ⊢; omega
      · intro n h3 h4
        simp
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hook22]
  have e1 : ((S (d + 1)).filter (fun l => (rowP l).2.Pairwise (fun a b => b ≤ a))) =
      ((S (d + 1)).filter (fun l => NI (rowP l).2)) := Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [e1, hcard]
  have e2 : ∀ g ∈ G, (((S (d + 1)).filter (fun l => NI (rowP l).2)).filter
      (fun l => flags l = g)).card = Vd (d + 1) g := by
    intro g _
    rw [Finset.filter_filter, ← Hd, Hd_eq]
  rw [Finset.sum_congr rfl e2, Finset.sum_image]
  · have e3 : ∀ s : Finset (Fin d), Vd (d + 1) (true :: List.ofFn (fun i : Fin d => decide (i ∈ s))) =
        d.choose s.card := by
      intro s
      rw [Vd, if_pos ⟨by simp, Or.inr rfl⟩, List.count_cons, count_ofFn_mem]
      simp
    rw [Finset.sum_congr rfl (fun s _ => e3 s)]
    have := Finset.sum_powerset_apply_card (fun m => d.choose m) (x := (Finset.univ : Finset (Fin d)))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
    rw [this, ← Nat.sum_range_choose_sq]
    apply Finset.sum_congr rfl
    intro m _; rw [smul_eq_mul, sq]
  · intro s1 _ s2 _ h
    simp only [List.cons.injEq, true_and] at h
    have h' := List.ofFn_injective h
    ext i
    have := congrFun h' i
    simpa using this

open Classical in
theorem hook22_zero : hook22 0 = 1 := by
  rw [hook22, S_zero]
  have : (rowP []).2.Pairwise (fun a b => b ≤ a) := by simp [rowP]
  simp [Finset.filter_singleton, this]

/-! ## Part B : the Bessel identity -/

def Ev (j : ℕ) : ℕ := if 2 ∣ j then j.choose (j / 2) else 0

def Od (j : ℕ) : ℕ := if 2 ∣ (j + 1) then j.choose ((j + 1) / 2) else 0

open Polynomial in
lemma trinom (m t : ℕ) :
    (2 * m).choose t = ∑ k ∈ Finset.range (m + 1),
      m.choose k * 2 ^ k *
        (if k ≤ t then (if 2 ∣ (t - k) then (m - k).choose ((t - k) / 2) else 0) else 0) := by
  have h1 : ((X + 1 : ℕ[X]) ^ (2 * m)).coeff t = (2 * m).choose t := coeff_X_add_one_pow ℕ _ _
  have h2 : (X + 1 : ℕ[X]) ^ (2 * m) = (C 2 * X + expand ℕ 2 (X + 1)) ^ m := by
    rw [pow_mul]; congr 1; simp only [map_add, expand_X, map_one]
    rw [show (C 2 : ℕ[X]) = 2 from rfl]; ring
  rw [← h1, h2, add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  have h3 : (C 2 * X) ^ k * (expand ℕ 2 (X + 1)) ^ (m - k) * (m.choose k : ℕ[X]) =
      C (m.choose k * 2 ^ k) * (X ^ k * expand ℕ 2 ((X + 1) ^ (m - k))) := by
    rw [map_pow (expand ℕ 2), map_mul, map_pow, mul_pow, ← C_eq_natCast]
    simp only [Nat.cast_id]; ring
  rw [h3, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hk hd
  · rw [coeff_expand (by norm_num), if_pos hd, coeff_X_add_one_pow, Nat.cast_id]
  · rw [coeff_expand (by norm_num), if_neg hd, mul_zero]
  · rw [mul_zero]

lemma trinom0 (m : ℕ) :
    (2 * m).choose m = ∑ k ∈ Finset.range (m + 1), m.choose k * 2 ^ k * Ev (m - k) := by
  rw [trinom m m]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by simp at hk; omega
  rw [if_pos hk', Ev]

lemma trinom1 (m : ℕ) :
    (2 * m).choose (m + 1) = ∑ k ∈ Finset.range (m + 1), m.choose k * 2 ^ k * Od (m - k) := by
  rw [trinom m (m + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by simp at hk; omega
  rw [if_pos (by omega), Od, show m + 1 - k = m - k + 1 by omega]

lemma fact_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by positivity

lemma inv_fact_sq_summable : Summable (fun k : ℕ => 1 / ((k.factorial : ℝ) * (k.factorial : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial 1)
  rw [one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  nlinarith [show (0 : ℝ) < k.factorial by positivity]

lemma inv_fact_mul_summable :
    Summable (fun k : ℕ => 1 / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) inv_fact_sq_summable
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_succ k)

lemma hasSum_Ev : HasSum (fun j => (Ev j : ℝ) / (j.factorial : ℝ)) (besselI 0 2) := by
  have h := HasSum.even_add_odd (f := fun j => (Ev j : ℝ) / (j.factorial : ℝ))
    (m := besselI 0 2) (m' := 0) ?_ ?_
  · simpa using h
  · have e : (fun k => (Ev (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) =
        fun k : ℕ => (2 / 2 : ℝ) ^ (2 * k + 0) / ((k.factorial : ℝ) * ((k + 0).factorial : ℝ)) := by
      funext k
      rw [Ev, if_pos (by omega), show 2 * k / 2 = k by omega]
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega] at this
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow, add_zero,
        div_eq_div_iff (fact_ne _) (by positivity)]
      rw [← this]; push_cast; ring
    rw [e]
    unfold besselI
    apply Summable.hasSum
    simpa using inv_fact_sq_summable
  · have e : (fun k => (Ev (2 * k + 1) : ℝ) / ((2 * k + 1).factorial : ℝ)) = fun _ => 0 := by
      funext k; rw [Ev, if_neg (by omega)]; simp
    rw [e]; exact hasSum_zero

lemma hasSum_Od : HasSum (fun j => (Od j : ℝ) / (j.factorial : ℝ)) (besselI 1 2) := by
  have h := HasSum.even_add_odd (f := fun j => (Od j : ℝ) / (j.factorial : ℝ))
    (m := 0) (m' := besselI 1 2) ?_ ?_
  · simpa using h
  · have e : (fun k => (Od (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) = fun _ => 0 := by
      funext k; rw [Od, if_neg (by omega)]; simp
    rw [e]; exact hasSum_zero
  · have e : (fun k => (Od (2 * k + 1) : ℝ) / ((2 * k + 1).factorial : ℝ)) =
        fun k : ℕ => (2 / 2 : ℝ) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
      funext k
      rw [Od, if_pos (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega]
      have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 1 by omega)
      rw [show 2 * k + 1 - (k + 1) = k by omega] at this
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow,
        div_eq_div_iff (fact_ne _) (by positivity)]
      rw [← this]; push_cast; ring
    rw [e]
    unfold besselI
    apply Summable.hasSum
    simpa using inv_fact_mul_summable

lemma hasSum_exp2 : HasSum (fun n => (2 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 2) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (2 : ℝ)

theorem bessel_id :
    Real.exp 2 * (besselI 0 2 - besselI 1 2) =
      ∑' n : ℕ, (((2 * n).choose n : ℝ) - ((2 * n).choose (n + 1) : ℝ)) / (n.factorial : ℝ) := by
  set γ : ℕ → ℝ := fun j => ((Ev j : ℝ) - (Od j : ℝ)) / (j.factorial : ℝ) with hγ
  have hg : HasSum γ (besselI 0 2 - besselI 1 2) := by
    have := hasSum_Ev.sub hasSum_Od
    refine this.congr_fun ?_
    intro j; simp only [hγ]; ring
  set a : ℕ → ℝ := fun n => (2 : ℝ) ^ n / (n.factorial : ℝ) with ha
  have hna : Summable (fun n => ‖a n‖) := by
    refine hasSum_exp2.summable.congr (fun n => ?_)
    simp only [ha, Real.norm_eq_abs]; rw [abs_of_nonneg (by positivity)]
  have hng : Summable (fun n => ‖γ n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (hasSum_Ev.summable.add hasSum_Od.summable)
    simp only [hγ, Real.norm_eq_abs, abs_div]
    rw [abs_of_pos (by positivity : (0 : ℝ) < n.factorial), ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (0 : ℝ) ≤ Ev n := by positivity
    have h2 : (0 : ℝ) ≤ Od n := by positivity
    rw [abs_le]; constructor <;> linarith
  rw [← hasSum_exp2.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hna hng]
  apply tsum_congr
  intro n
  rw [trinom0, trinom1]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simp at hk; omega
  have := Nat.choose_mul_factorial_mul_factorial hk'
  simp only [ha, hγ]
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (fact_ne _), ← this]
  push_cast; ring

/-! ## Part M : the main theorem -/

lemma tsum_inv_fact : ∑' d : ℕ, 1 / (d.factorial : ℝ) = Real.exp 1 := by
  have h : HasSum (fun n => (1 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  simp only [one_pow] at h
  exact h.tsum_eq

lemma cat3_real (d : ℕ) :
    (cat3 d : ℝ) = ((2 * d).choose d : ℝ) - ((2 * d).choose (d + 1) : ℝ) := by
  have h := cat3_eq d
  have h' : ((cat3 d : ℕ) : ℝ) + (((2 * d).choose (d + 1) : ℕ) : ℝ) = (((2 * d).choose d : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

lemma p22_succ (m : ℕ) : p 2 2 (m + 1) = p 1 3 m := by
  rw [p22, hook22_succ, p13, cat3_real, Nat.factorial_succ]
  have h := Nat.choose_succ_right_eq (2 * m) m
  rw [show 2 * m - m = m by omega] at h
  have hR : ((2 * m).choose (m + 1) : ℝ) * ((m : ℝ) + 1) = ((2 * m).choose m : ℝ) * (m : ℝ) := by
    exact_mod_cast h
  push_cast
  rw [div_eq_div_iff (by positivity) (fact_ne _)]
  linear_combination (m.factorial : ℝ) * hR

theorem final : ∃ F : ℕ → ℕ → ℝ,
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        Filter.Tendsto (fun N => avgP N m n) Filter.atTop (nhds (F m n))) ∧
      F 1 1 = 1 ∧ F 1 2 = Real.exp 1 ∧ F 2 1 = Real.exp 1 ∧
      F 2 2 = 1 + Real.exp 2 * (besselI 0 2 - besselI 1 2) ∧
      F 1 3 = F 2 2 - 1 ∧ F 3 1 = F 2 2 - 1 := by
  have h13 : ∑' d, p 1 3 d = Real.exp 2 * (besselI 0 2 - besselI 1 2) := by
    rw [bessel_id]; apply tsum_congr; intro d; rw [p13, cat3_real]
  have h22 : ∑' d, p 2 2 d = 1 + ∑' d, p 1 3 d := by
    rw [(conv_general 2 2 (by norm_num) (by norm_num)).1.tsum_eq_zero_add, p22 0, hook22_zero]
    simp only [p22_succ, Nat.factorial_zero, Nat.cast_one, div_one]
  have h31 : ∑' d, p 3 1 d = ∑' d, p 1 3 d := by
    apply tsum_congr; intro d; rw [p31, p13]
  refine ⟨fun m n => ∑' d, p m n d, fun m n hm hn => (conv_general m n hm hn).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p11]; exact tsum_ite_eq 0 (fun _ => (1 : ℝ))
  · simp only [p12]; exact tsum_inv_fact
  · simp only [p21]; exact tsum_inv_fact
  · simp only; rw [h22, h13]
  · simp only; rw [h22]; ring
  · simp only; rw [h31, h22]; ring

end MO82353

theorem OMA.solution : type_of% @OMA.S_mo_82353.main := MO82353.final
