import OMAReductions.R_mo_506164_R1

-- Credit: @Takagi-Keen

section
open OMA.S_mo_506164 Finset
open scoped Classical

namespace SpanningTreeFormulas

/-- The lengths of all lower-row prefixes of a two-row tableau. -/
def prefixCount {N : ℕ} (s : Finset (Fin N)) (m : ℕ) : ℕ :=
  (s.filter (fun x => x.val < m)).card

def Ballot {N : ℕ} (s : Finset (Fin N)) : Prop :=
  ∀ m, prefixCount s m ≤ prefixCount sᶜ m

abbrev TwoRowPath (N j : ℕ) := {s : SubsetOfSize N j // Ballot s.val}

private theorem prefix_mono {N : ℕ} (s : Finset (Fin N)) : Monotone (prefixCount s) := by
  intro a b hab
  apply card_le_card
  intro x hx
  obtain ⟨hs,hm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs, lt_of_lt_of_le hm hab⟩

private theorem prefix_le_card {N : ℕ} (s : Finset (Fin N)) (m : ℕ) : prefixCount s m ≤ s.card :=
  card_le_card (filter_subset ..)

/-- The i-th entry of an increasing enumeration precedes m exactly when the
prefix of length m already contains more than i elements. -/
theorem nth_label_lt_prefix {N l : ℕ} (s : Finset (Fin N)) (hc : s.card = l)
    (i : Fin l) (m : ℕ) : (s.orderEmbOfFin hc i).val < m ↔ i.val < prefixCount s m := by
  let e := s.orderEmbOfFin hc
  have range_e (x : Fin N) (hx : x ∈ s) : ∃ z, e z = x := by
    obtain ⟨z,hz⟩ := (s.orderIsoOfFin hc).surjective ⟨x,hx⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  have before : s.filter (fun x => x.val < (e i).val) = (Iio i).map e.toEmbedding := by
    ext x
    constructor
    · intro h
      obtain ⟨hs,hx⟩ := mem_filter.mp h
      obtain ⟨a,rfl⟩ := range_e x hs
      exact mem_map.mpr ⟨a, mem_Iio.mpr (e.lt_iff_lt.mp hx), rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨s.orderEmbOfFin_mem hc a, e.strictMono (mem_Iio.mp ha)⟩
  have through : s.filter (fun x => x.val < (e i).val + 1) = (Iic i).map e.toEmbedding := by
    ext x
    constructor
    · intro h
      obtain ⟨hs,hx⟩ := mem_filter.mp h
      obtain ⟨a,rfl⟩ := range_e x hs
      exact mem_map.mpr ⟨a, mem_Iic.mpr (e.le_iff_le.mp (Nat.le_of_lt_succ hx)), rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨s.orderEmbOfFin_mem hc a, Nat.lt_succ_of_le (e.monotone (mem_Iic.mp ha))⟩
  have h₀ : prefixCount s (e i).val = i.val := by
    rw [prefixCount, before, card_map, Fin.card_Iio]
  have h₁ : prefixCount s ((e i).val+1) = i.val+1 := by
    rw [prefixCount, through, card_map, Fin.card_Iic]
  change (e i).val < m ↔ _
  constructor
  · intro h
    have hm : prefixCount s ((e i).val+1) ≤ prefixCount s m := prefix_mono s (Nat.succ_le_of_lt h)
    rw [h₁] at hm
    exact hm
  · intro h
    by_contra! hn
    have := prefix_mono s hn
    omega

private def topIndex {N j : ℕ} (h : 2*j ≤ N) (i : Fin j) : Fin (N-j) :=
  ⟨i.val, by have := i.isLt; omega⟩

private theorem complement_card {N j : ℕ} (s : SubsetOfSize N j) : s.valᶜ.card = N-j := by
  rw [card_compl,Fintype.card_fin,s.property]

/-- The prefix (ballot) test is exactly the column inequality between the
increasing enumerations of the upper-row and lower-row labels. -/
theorem ballot_iff_column_order {N j : ℕ} (h : 2*j ≤ N) (s : SubsetOfSize N j) :
    Ballot s.val ↔ ∀ i : Fin j,
      (s.valᶜ.orderEmbOfFin (complement_card s)) (topIndex h i) <
        s.val.orderEmbOfFin s.property i := by
  let t := s.valᶜ.orderEmbOfFin (complement_card s)
  let b := s.val.orderEmbOfFin s.property
  constructor
  · intro hp i
    have hb := (nth_label_lt_prefix s.val s.property i ((b i).val+1)).mp (Nat.lt_succ_self _)
    have ht : (t (topIndex h i)).val < (b i).val + 1 :=
      (nth_label_lt_prefix _ _ _ _).mpr (lt_of_lt_of_le hb (hp _))
    have ne : t (topIndex h i) ≠ b i := by
      intro he
      have hm := s.valᶜ.orderEmbOfFin_mem (complement_card s) (topIndex h i)
      change t (topIndex h i) ∈ s.valᶜ at hm
      rw [he] at hm
      exact (mem_compl.mp hm) (s.val.orderEmbOfFin_mem s.property i)
    exact lt_of_le_of_ne (show t (topIndex h i) ≤ b i from Nat.le_of_lt_succ ht) ne
  · intro cols m
    by_cases zero : prefixCount s.val m = 0
    · simp [zero]
    have hb := prefix_le_card s.val m
    rw [s.property] at hb
    let i : Fin j := ⟨prefixCount s.val m - 1, by omega⟩
    have hi : i.val < prefixCount s.val m := by dsimp [i]; omega
    have hb' := (nth_label_lt_prefix s.val s.property i m).mpr hi
    have ht := (nth_label_lt_prefix s.valᶜ (complement_card s) (topIndex h i) m).mp
      (Nat.lt_trans (show (t (topIndex h i)).val < (b i).val from cols i) hb')
    change prefixCount s.val m-1 < prefixCount s.valᶜ m at ht
    omega

private def topCell {N j : ℕ} (i : Fin (N-j)) : Cell (twoRow N j) :=
  ⟨⟨0,by have := i.isLt; omega⟩, ⟨i.val, by
    simpa [twoRow, min_eq_left (Nat.sub_le N j)] using i.isLt⟩⟩

private def bottomCell {N j : ℕ} (h : 2*j ≤ N) (i : Fin j) : Cell (twoRow N j) :=
  ⟨⟨1,by have := i.isLt; omega⟩, ⟨i.val, by
    simpa [twoRow, min_eq_left (show j ≤ N by omega)] using i.isLt⟩⟩

private theorem cell_eq_of_row_col {N : ℕ} {w : Shape N} {c d : Cell w}
    (hr : c.1.val = d.1.val) (hc : c.2.val = d.2.val) : c = d := by
  rcases c with ⟨r,i⟩
  rcases d with ⟨s,j⟩
  obtain rfl : r = s := Fin.ext hr
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hc))

private theorem twoRow_cells {N j : ℕ} (h : 2*j ≤ N) (c : Cell (twoRow N j)) :
    (∃ i, c = topCell i) ∨ (∃ i, c = bottomCell h i) := by
  have hc := c.2.isLt
  by_cases hr : c.1.val = 0
  · left
    have lt : c.2.val < N-j := by simpa [twoRow, hr, min_eq_left (Nat.sub_le N j)] using hc
    exact ⟨⟨_,lt⟩,cell_eq_of_row_col hr rfl⟩
  by_cases hs : c.1.val = 1
  · right
    have lt : c.2.val < j := by simpa [twoRow, hr, hs, min_eq_left (show j ≤ N by omega)] using hc
    exact ⟨⟨_,lt⟩,cell_eq_of_row_col hs rfl⟩
  · simp [twoRow,hr,hs] at hc

private noncomputable def sumCells {N j : ℕ} (h : 2*j ≤ N) :
    Fin (N-j) ⊕ Fin j ≃ Cell (twoRow N j) := by
  let f : Fin (N-j) ⊕ Fin j → Cell (twoRow N j) := Sum.elim topCell (bottomCell h)
  apply Equiv.ofBijective f
  constructor
  · rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (Fin.ext (congrArg (fun c => c.2.val) he))
    · have hh := congrArg (fun c => c.1.val) he
      exact (Nat.zero_ne_one hh).elim
    · have hh := congrArg (fun c => c.1.val) he
      exact (Nat.zero_ne_one hh.symm).elim
    · exact congrArg Sum.inr (Fin.ext (congrArg (fun c => c.2.val) he))
  · intro c
    rcases twoRow_cells h c with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩

private def rowData {N j : ℕ} (e : Fin N ≃ Cell (twoRow N j)) (h : 2*j ≤ N) : Prop :=
  StrictMono (fun i => e.symm (topCell i)) ∧ StrictMono (fun i => e.symm (bottomCell h i)) ∧
    ∀ i, e.symm (topCell (topIndex h i)) < e.symm (bottomCell h i)

private theorem standard_iff_rows {N j : ℕ} (h : 2*j ≤ N) (e : Fin N ≃ Cell (twoRow N j)) :
    IsStandard e ↔ rowData e h := by
  constructor
  · rintro ⟨rows,cols⟩
    exact ⟨fun _ _ hab => rows _ _ (Fin.ext rfl) hab,
      fun _ _ hab => rows _ _ (Fin.ext rfl) hab, fun _ => cols _ _ Nat.zero_lt_one rfl⟩
  · rintro ⟨top,bot,col⟩
    constructor
    · intro c d hr hc
      rcases twoRow_cells h c with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
        rcases twoRow_cells h d with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact top hc
      · exact (Nat.zero_ne_one (congrArg Fin.val hr)).elim
      · exact (Nat.zero_ne_one (congrArg Fin.val hr.symm)).elim
      · exact bot hc
    · intro c d hr hc
      rcases twoRow_cells h c with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
        rcases twoRow_cells h d with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact (Nat.lt_irrefl 0 hr).elim
      · obtain rfl : i = topIndex h j := Fin.ext hc
        exact col j
      · exact (Nat.not_lt_zero 1 hr).elim
      · exact (Nat.lt_irrefl 1 hr).elim

private noncomputable def sortedLabels {N j : ℕ} (s : SubsetOfSize N j) :
    Fin (N-j) ⊕ Fin j ≃ Fin N := by
  let t := s.valᶜ.orderEmbOfFin (complement_card s)
  let b := s.val.orderEmbOfFin s.property
  let f : Fin (N-j) ⊕ Fin j → Fin N := Sum.elim t b
  apply Equiv.ofBijective f
  constructor
  · have ne (i : Fin (N-j)) (k : Fin j) : t i ≠ b k := by
      intro he
      have hm : t i ∈ s.valᶜ := s.valᶜ.orderEmbOfFin_mem _ _
      rw [he] at hm
      exact (mem_compl.mp hm) (s.val.orderEmbOfFin_mem _ _)
    rintro (a|a) (c|c) he
    · exact congrArg Sum.inl (t.injective he)
    · exact (ne a c he).elim
    · exact (ne c a he.symm).elim
    · exact congrArg Sum.inr (b.injective he)
  · intro x
    by_cases hx : x ∈ s.val
    · obtain ⟨a,ha⟩ := (s.val.orderIsoOfFin s.property).surjective ⟨x,hx⟩
      exact ⟨.inr a, congrArg Subtype.val ha⟩
    · obtain ⟨a,ha⟩ := (s.valᶜ.orderIsoOfFin (complement_card s)).surjective ⟨x,mem_compl.mpr hx⟩
      exact ⟨.inl a, congrArg Subtype.val ha⟩

private noncomputable def fillRows {N j : ℕ} (h : 2*j ≤ N) (s : SubsetOfSize N j) :
    Fin N ≃ Cell (twoRow N j) :=
  (sortedLabels s).symm.trans (sumCells h)

private theorem read_top {N j : ℕ} (h : 2*j ≤ N) (s : SubsetOfSize N j) (i : Fin (N-j)) :
    (fillRows h s).symm (topCell i) = s.valᶜ.orderEmbOfFin (complement_card s) i := by
  change sortedLabels s ((sumCells h).symm ((sumCells h) (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem read_bottom {N j : ℕ} (h : 2*j ≤ N) (s : SubsetOfSize N j) (i : Fin j) :
    (fillRows h s).symm (bottomCell h i) = s.val.orderEmbOfFin s.property i := by
  change sortedLabels s ((sumCells h).symm ((sumCells h) (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def tableauOfPath {N j : ℕ} (h : 2*j ≤ N) (p : TwoRowPath N j) :
    Tableau (twoRow N j) :=
  ⟨fillRows h p.val, (standard_iff_rows h _).mpr (by
    refine ⟨?_,?_,?_⟩
    · intro a b hab
      simpa only [read_top] using (p.val.valᶜ.orderEmbOfFin (complement_card p.val)).strictMono hab
    · intro a b hab
      simpa only [read_bottom] using (p.val.val.orderEmbOfFin p.val.property).strictMono hab
    · intro i
      rw [read_top, read_bottom]
      exact (ballot_iff_column_order h p.val).mp p.property i)⟩

/-- The lower labels of the original (zero-indexed) registered tableau. -/
noncomputable def lowerLabels {N j : ℕ} (h : 2*j ≤ N) (T : Tableau (twoRow N j)) :
    SubsetOfSize N j := by
  let f (i : Fin j) := T.val.symm (bottomCell h i)
  have inj : Function.Injective f := ((standard_iff_rows h T.val).mp T.property).2.1.injective
  exact ⟨univ.image f, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]⟩

private theorem ordered_rows {N j : ℕ} (h : 2*j ≤ N) (T : Tableau (twoRow N j)) :
    (fun i => T.val.symm (topCell i)) =
      (fun i => (lowerLabels h T).valᶜ.orderEmbOfFin (complement_card _) i) ∧
    (fun i => T.val.symm (bottomCell h i)) =
      (fun i => (lowerLabels h T).val.orderEmbOfFin (lowerLabels h T).property i) := by
  have hs := (standard_iff_rows h T.val).mp T.property
  constructor
  · refine Finset.orderEmbOfFin_unique _ ?_ hs.1
    intro i
    apply mem_compl.mpr
    intro hi
    obtain ⟨a,_,ha⟩ := mem_image.mp hi
    have eqc := T.val.symm.injective ha
    exact Nat.zero_ne_one (congrArg (fun c => c.1.val) eqc.symm)
  · refine Finset.orderEmbOfFin_unique _ ?_ hs.2.1
    intro i
    exact Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩

noncomputable def pathOfTableau {N j : ℕ} (h : 2*j ≤ N) (T : Tableau (twoRow N j)) :
    TwoRowPath N j :=
  ⟨lowerLabels h T, (ballot_iff_column_order h _).mpr (by
    intro i
    obtain ⟨ht,hb⟩ := ordered_rows h T
    rw [← congrFun ht (topIndex h i), ← congrFun hb i]
    exact ((standard_iff_rows h T.val).mp T.property).2.2 i)⟩

/-- Reading the bottom labels is a bijection from registered two-row standard
tableaux to binary words with exactly j lower steps and nonnegative prefix balances.
The equivalence includes the empty shape, one-row shapes and balanced shapes. -/
noncomputable def twoRowPathEquiv {N j : ℕ} (h : 2*j ≤ N) :
    Tableau (twoRow N j) ≃ TwoRowPath N j where
  toFun := pathOfTableau h
  invFun := tableauOfPath h
  left_inv T := by
    apply Subtype.ext
    suffices he : (tableauOfPath h (pathOfTableau h T)).val.symm = T.val.symm by
      exact congrArg Equiv.symm he
    apply Equiv.ext
    intro c
    obtain ⟨ht,hb⟩ := ordered_rows h T
    rcases twoRow_cells h c with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (read_top h (lowerLabels h T) i).trans (congrFun ht i).symm
    · exact (read_bottom h (lowerLabels h T) i).trans (congrFun hb i).symm
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change univ.image (fun i => (fillRows h p.val).symm (bottomCell h i)) = p.val.val
    simp only [read_bottom, Finset.image_orderEmbOfFin_univ]

private theorem prefix_rank_value {N l : ℕ} (s : Finset (Fin N)) (hc : s.card = l) (i : Fin l) :
    prefixCount s (s.orderEmbOfFin hc i).val = i.val := by
  let e := s.orderEmbOfFin hc
  have upper : prefixCount s (e i).val ≤ i.val :=
    le_of_not_gt (fun hi => (Nat.lt_irrefl _) ((nth_label_lt_prefix s hc i _).mpr hi))
  change prefixCount s (e i).val = i.val
  by_cases hz : i.val = 0
  · omega
  let p : Fin l := ⟨i.val-1,by have := i.isLt; omega⟩
  have hp : p < i := by change i.val-1 < i.val; omega
  have lower := (nth_label_lt_prefix s hc p (e i).val).mp (e.strictMono hp)
  change i.val-1 < prefixCount s (e i).val at lower
  omega

/-- Content of a label from its path alone. The column is the number of
earlier labels in the same row, and only the lower row subtracts one. -/
def pathContent {N j : ℕ} (p : TwoRowPath N j) (x : Fin N) : ℤ :=
  if x ∈ p.val.val then (prefixCount p.val.val x.val : ℤ) - 1
  else (prefixCount p.val.valᶜ x.val : ℤ)

theorem tableau_path_content {N j : ℕ} (h : 2*j ≤ N) (T : Tableau (twoRow N j)) (x : Fin N) :
    content T x = pathContent (twoRowPathEquiv h T) x := by
  let s := lowerLabels h T
  change content T x = if x ∈ s.val then (prefixCount s.val x.val : ℤ)-1
    else (prefixCount s.valᶜ x.val : ℤ)
  obtain ⟨ht,hb⟩ := ordered_rows h T
  rcases twoRow_cells h (T.val x) with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hx : s.valᶜ.orderEmbOfFin (complement_card s) i = x :=
      (congrFun ht i).symm.trans ((congrArg T.val.symm hi.symm).trans (T.val.symm_apply_apply x))
    have hm := s.valᶜ.orderEmbOfFin_mem (complement_card s) i
    have hr := prefix_rank_value _ (complement_card s) i
    rw [hx] at hm hr
    simp only [if_neg (mem_compl.mp hm), hr, content, hi, topCell, Nat.cast_zero, sub_zero]
    exact congrArg (fun c : Cell (twoRow N j) => (c.2.val : ℤ)) hi
  · have hx : s.val.orderEmbOfFin s.property i = x :=
      (congrFun hb i).symm.trans ((congrArg T.val.symm hi.symm).trans (T.val.symm_apply_apply x))
    have hm := s.val.orderEmbOfFin_mem s.property i
    have hr := prefix_rank_value _ s.property i
    rw [hx] at hm hr
    simp only [if_pos hm, hr, content, hi, bottomCell, Nat.cast_one]
    exact congrArg (fun c : Cell (twoRow N j) => (c.2.val : ℤ)-1) hi

private theorem prefix_step {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    prefixCount s (i.val+1) = prefixCount s i.val + if i ∈ s then 1 else 0 := by
  have test (x : Fin N) : x.val < i.val+1 ↔ x = i ∨ x.val < i.val := by
    constructor
    · intro hx
      by_cases he : x.val = i.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl|hlt) <;> omega
  by_cases hi : i ∈ s
  · have eq : s.filter (fun x => x.val < i.val+1) =
        insert i (s.filter (fun x => x.val < i.val)) := by
      ext x
      simp only [mem_filter, mem_insert, test]
      by_cases h : x = i
      · subst x
        simp [hi]
      · simp [h]
    rw [prefixCount, eq, card_insert_of_notMem (by simp), if_pos hi] <;> rfl
  · have eq : s.filter (fun x => x.val < i.val+1) = s.filter (fun x => x.val < i.val) := by
      ext x
      simp only [mem_filter, test]
      by_cases h : x = i
      · subst x
        simp [hi]
      · simp [h]
    rw [prefixCount, eq, if_neg hi, add_zero] <;> rfl

/-- The axial distance for any adjacent labels is read from the prefix balance.
Equal rows give +1. A change of row gives signed (upper minus lower plus one). -/
theorem tableau_adjacent_content_gap {n j : ℕ} (h : 2*j ≤ n+1) (T : Tableau (twoRow (n+1) j))
    (i : Fin n) :
    let s := (lowerLabels h T).val
    let g : ℤ := (prefixCount sᶜ i.val : ℤ) - (prefixCount s i.val : ℤ) + 1
    content T i.succ - content T i.castSucc =
      if i.castSucc ∈ s then (if i.succ ∈ s then 1 else g)
      else (if i.succ ∈ s then -g else 1) := by
  let s := (lowerLabels h T).val
  rw [tableau_path_content h T i.succ, tableau_path_content h T i.castSucc]
  change (if i.succ ∈ s then (prefixCount s (i.castSucc.val+1) : ℤ)-1
      else (prefixCount sᶜ (i.castSucc.val+1) : ℤ)) -
    (if i.castSucc ∈ s then (prefixCount s i.val : ℤ)-1 else (prefixCount sᶜ i.val : ℤ)) = _
  rw [prefix_step s i.castSucc, prefix_step sᶜ i.castSucc]
  by_cases ha : i.castSucc ∈ s <;> by_cases hb : i.succ ∈ s <;>
    simp [s] at ha hb ⊢ <;> simp [ha,hb] <;> ring

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Finset
open scoped Classical

namespace SpanningTreeFormulas

private theorem cell_ext_row_col {N} {w : Shape N} {a b : Cell w}
    (hr : a.1.val = b.1.val) (hc : a.2.val = b.2.val) : a = b := by
  obtain ⟨r,u⟩ := a
  obtain ⟨s,v⟩ := b
  obtain rfl : r = s := Fin.ext hr
  exact congrArg (Sigma.mk r) (Fin.ext hc)

private theorem two_row_bound {N j} (a : Cell (twoRow N j)) : a.1.val < 2 := by
  by_contra! h
  have ht := a.2.isLt
  simp [twoRow, show a.1.val ≠ 0 by omega, show a.1.val ≠ 1 by omega] at ht

theorem mem_lowerLabels_iff {N j} (h : 2*j ≤ N) (T : Tableau (twoRow N j)) (x : Fin N) :
    x ∈ (lowerLabels h T).val ↔ (T.val x).1.val = 1 := by
  constructor
  · intro hx
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
    subst x
    rw [T.val.apply_symm_apply]
    rfl
  · intro hr
    have hc := (T.val x).2.isLt
    simp [twoRow,hr] at hc
    let i : Fin j := ⟨(T.val x).2.val,by omega⟩
    refine Finset.mem_image.mpr ⟨i, mem_univ _, T.val.symm_apply_eq.mpr ?_⟩
    exact cell_ext_row_col hr.symm rfl

private theorem image_adjacent_mem {n} (i : Fin n) (s : Finset (Fin (n+1))) (x : Fin (n+1)) :
    x ∈ s.image (adjacentSwap i) ↔ adjacentSwap i x ∈ s := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    simpa only [adjacentSwap, Equiv.swap_apply_self] using hy
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, Equiv.swap_apply_self _ _ _⟩

private theorem adjacent_strict_off_pair {n} (i : Fin n) {x y : Fin (n+1)} (h : x < y)
    (hn : ¬(x = i.castSucc ∧ y = i.succ)) : adjacentSwap i x < adjacentSwap i y := by
  have bad : ¬(x.val = i.val ∧ y.val = i.val+1) := fun he => hn ⟨Fin.ext he.1,Fin.ext he.2⟩
  simp only [adjacentSwap, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

/-- On a row containing at most one moved label, exchanging two consecutive labels
keeps its labels in increasing order. Rows with equal sets of labels therefore agree entrywise. -/
private theorem positions_of_row_data {n} {w : Shape (n+1)} (i : Fin n) (T U : Tableau w)
    (hrow : ∀ x, (U.val x).1 = (T.val (adjacentSwap i x)).1)
    (separate : (T.val i.castSucc).1 ≠ (T.val i.succ).1) :
    ∀ x, U.val x = T.val (adjacentSwap i x) := by
  have rows (r : Fin (n+1)) :
      (fun a : Fin (w r).val => U.val.symm ⟨r,a⟩) =
      (fun a : Fin (w r).val => adjacentSwap i (T.val.symm ⟨r,a⟩)) := by
    let a (k : Fin (w r).val) := U.val.symm ⟨r,k⟩
    let b (k : Fin (w r).val) := adjacentSwap i (T.val.symm ⟨r,k⟩)
    let s := univ.image a
    have ha : StrictMono a := fun k l hk => U.property.1 _ _ rfl hk
    have hcard : s.card = (w r).val := by
      rw [Finset.card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin]
    have hb : StrictMono b := by
      intro k l hk
      apply adjacent_strict_off_pair i (T.property.1 ⟨r,k⟩ ⟨r,l⟩ rfl hk)
      rintro ⟨h₁,h₂⟩
      exact separate (by rw [← h₁, ← h₂, T.val.apply_symm_apply, T.val.apply_symm_apply])
    have ha' : ∀ k, a k ∈ s := fun k => Finset.mem_image.mpr ⟨k,mem_univ _,rfl⟩
    have hb' : ∀ k, b k ∈ s := by
      intro k
      have hr := hrow (b k)
      change (U.val (b k)).1 = (T.val (adjacentSwap i (adjacentSwap i (T.val.symm ⟨r,k⟩)))).1 at hr
      simp only [adjacentSwap, Equiv.swap_apply_self, Equiv.apply_symm_apply] at hr
      generalize he : U.val (b k) = cell at hr
      rcases cell with ⟨srow,l⟩
      change srow = r at hr
      subst srow
      exact Finset.mem_image.mpr ⟨l, mem_univ _, U.val.symm_apply_eq.mpr he.symm⟩
    exact (Finset.orderEmbOfFin_unique hcard ha' ha).trans
      (Finset.orderEmbOfFin_unique hcard hb' hb).symm
  intro x
  have ho (c : Cell w) : U.val.symm c = adjacentSwap i (T.val.symm c) :=
    congrFun (rows c.1) c.2
  have hc := congrArg (adjacentSwap i) (ho (U.val x))
  simp only [Equiv.symm_apply_apply, adjacentSwap, Equiv.swap_apply_self] at hc
  exact T.val.symm_apply_eq.mp hc.symm

/-- For distinct standard tableaux of a two-row shape, the swapped tableau is
identified exactly by swapping the two labels in its lower-row set. -/
theorem twoRow_tableau_swap_iff {n j} (h : 2*j ≤ n+1) (i : Fin n)
    (U T : Tableau (twoRow (n+1) j)) (hne : U ≠ T) :
    (∀ x, U.val x = T.val (adjacentSwap i x)) ↔
      (lowerLabels h U).val = (lowerLabels h T).val.image (adjacentSwap i) := by
  constructor
  · intro hc
    ext x
    rw [image_adjacent_mem, mem_lowerLabels_iff, mem_lowerLabels_iff, hc]
  · intro hs
    have hrow (x) : (U.val x).1 = (T.val (adjacentSwap i x)).1 := by
      have hm : x ∈ (lowerLabels h U).val ↔ adjacentSwap i x ∈ (lowerLabels h T).val := by
        rw [hs, image_adjacent_mem]
      rw [mem_lowerLabels_iff, mem_lowerLabels_iff] at hm
      have hu := two_row_bound (U.val x)
      have ht := two_row_bound (T.val (adjacentSwap i x))
      exact Fin.ext (by omega)
    apply positions_of_row_data i T U hrow
    intro he
    apply hne
    apply (twoRowPathEquiv h).injective
    apply Subtype.ext
    apply Subtype.ext
    change (lowerLabels h U).val = (lowerLabels h T).val
    ext x
    rw [mem_lowerLabels_iff, mem_lowerLabels_iff, hrow]
    by_cases ha : x = i.castSucc
    · subst x
      simp only [adjacentSwap, Equiv.swap_apply_left, he]
    by_cases hb : x = i.succ
    · subst x
      simp only [adjacentSwap, Equiv.swap_apply_right, he]
    · rw [adjacentSwap, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Every entry of the registered Young generator, expressed entirely by
lower-row sets, adjacent swaps, and the two prefix counts. -/
theorem twoRow_generator_entry {n j} (h : 2*j ≤ n+1) (i : Fin n)
    (U T : Tableau (twoRow (n+1) j)) :
    let s := (lowerLabels h T).val
    let g : ℤ := (prefixCount sᶜ i.val : ℤ) - (prefixCount s i.val : ℤ) + 1
    let d : ℤ := if i.castSucc ∈ s then (if i.succ ∈ s then 1 else g)
      else (if i.succ ∈ s then -g else 1)
    generator (twoRow (n+1) j) i U T =
      if U = T then (d : ℝ)⁻¹
      else if (lowerLabels h U).val = s.image (adjacentSwap i) then
        Real.sqrt (1-((d : ℝ)⁻¹)^2) else 0 := by
  dsimp only
  by_cases he : U = T
  · simp only [generator, if_pos he, tableau_adjacent_content_gap h T i]
  · simp only [generator, if_neg he, tableau_adjacent_content_gap h T i,
      twoRow_tableau_swap_iff h i U T he]

end SpanningTreeFormulas
end

section
open Finset OMA.S_mo_506164
open scoped BigOperators

namespace SpanningTreeFormulas

/-- The row indexed by a vertex records its image under one move. -/
noncomputable def moveMatrix {V : Type*} (f : V → V) : Matrix V V ℝ := by
  classical
  exact fun x y => if f x = y then 1 else 0

/-- Fixed points of a move contribute zero, and each moving edge is counted once. -/
theorem lapMatrix_of_moves {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : I → V → V)
    (adj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ i, f i x = y)
    (unique : ∀ x i j, f i x ≠ x → f i x = f j x → i = j) :
    G.lapMatrix ℝ = ∑ i, (1 - moveMatrix (f i)) := by
  classical
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst y
    have degree : (univ.filter (fun i => f i x ≠ x)).card = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun i _ => f i x)
      · intro i hi
        exact (G.mem_neighborFinset _ _).mpr ((adj _ _).mpr
          ⟨(mem_filter.mp hi).2.symm, i, rfl⟩)
      · intro i hi j _ hij
        exact unique x i j (mem_filter.mp hi).2 hij
      · intro y hy
        obtain ⟨hn, i, hi⟩ := (adj _ _).mp ((G.mem_neighborFinset _ _).mp hy)
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi ▸ hn.symm⟩, hi⟩
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, Matrix.one_apply_eq, moveMatrix]
    calc
      _ = ∑ i, if f i x ≠ x then (1 : ℝ) else 0 := by
        rw [if_neg (G.loopless.irrefl x), sub_zero, ← degree]
        exact Finset.natCast_card_filter _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by by_cases h : f i x = x <;> simp [h]
  · have fiber : (univ.filter (fun i => f i x = y)).card =
          (if G.Adj x y then 1 else 0) := by
      by_cases ha : G.Adj x y
      · obtain ⟨_, i, hi⟩ := (adj _ _).mp ha
        have one : univ.filter (fun j => f j x = y) = {i} := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hj
            exact unique x j i (hj ▸ Ne.symm hxy) (hj.trans hi.symm)
          · rintro rfl
            exact hi
        simp [one, ha]
      · have none : ∀ i, f i x ≠ y := fun i hi => ha ((adj _ _).mpr ⟨hxy, i, hi⟩)
        simp [none, ha]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hxy, SimpleGraph.adjMatrix_apply,
      Matrix.one_apply_ne hxy, zero_sub, moveMatrix, Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    calc
      _ = ((univ.filter (fun i => f i x = y)).card : ℝ) := by rw [fiber]; split <;> simp
      _ = ∑ i, (if f i x = y then (1 : ℝ) else 0) := Finset.natCast_card_filter _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by by_cases h : f i x = y <;> simp [h]

private theorem swap_fixed_before {n : ℕ} {i j : Fin n} (h : i < j) :
    adjacentSwap j i.castSucc = i.castSucc := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact fun he => (ne_of_lt h) (Fin.castSucc_injective _ he)
  · intro he
    have hv := congrArg Fin.val he
    change i.val = j.val + 1 at hv
    omega

private theorem adjacentSwap_injective {n : ℕ} :
    Function.Injective (adjacentSwap (n := n)) := by
  have different {i j : Fin n} (h : i < j) : adjacentSwap i ≠ adjacentSwap j := by
    intro he
    have hv := congrArg (fun p : Equiv.Perm (Fin (n+1)) => p i.castSucc) he
    change adjacentSwap i i.castSucc = adjacentSwap j i.castSucc at hv
    rw [swap_fixed_before h] at hv
    simp only [adjacentSwap, Equiv.swap_apply_left] at hv
    have heq := congrArg Fin.val hv
    change i.val + 1 = i.val at heq
    omega
  intro i j h
  exact le_antisymm (le_of_not_gt (fun hj => different hj h.symm))
    (le_of_not_gt (fun hi => different hi h))

open Classical in
theorem permutohedron_lapMatrix (n : ℕ) :
    (permutohedron n).lapMatrix ℝ =
      ∑ i : Fin n, (1 - moveMatrix (fun x => x * adjacentSwap i)) := by
  classical
  apply lapMatrix_of_moves
  · intro x y
    constructor
    · rintro ⟨hne, i, hi | hi⟩
      · exact ⟨hne, i, hi⟩
      · refine ⟨hne, i, ?_⟩
        rw [← hi, mul_assoc]
        simp [adjacentSwap]
    · rintro ⟨hne, i, hi⟩
      exact ⟨hne, i, Or.inl hi⟩
  · intro x i j _ h
    exact adjacentSwap_injective (mul_left_cancel h)

def subsetMove {n k : ℕ} (i : Fin n) (S : SubsetOfSize (n+1) k) :
    SubsetOfSize (n+1) k :=
  ⟨S.val.image (adjacentSwap i), (Finset.card_image_of_injective _ (adjacentSwap i).injective).trans
    S.property⟩

private theorem mem_subsetMove {n k : ℕ} (i : Fin n) (S : SubsetOfSize (n+1) k)
    (x : Fin (n+1)) : x ∈ (subsetMove i S).val ↔ adjacentSwap i x ∈ S.val := by
  change x ∈ S.val.image _ ↔ _
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa [adjacentSwap, Equiv.swap_apply_self] using hy
  · exact fun h => Finset.mem_image.mpr ⟨_, h, Equiv.swap_apply_self _ _ _⟩

private theorem subsetMove_twice {n k : ℕ} (i : Fin n) (S : SubsetOfSize (n+1) k) :
    subsetMove i (subsetMove i S) = S := by
  apply Subtype.ext
  ext x
  simp only [mem_subsetMove, adjacentSwap, Equiv.swap_apply_self]

private theorem subsetMove_fixed {n k : ℕ} (i : Fin n) (S : SubsetOfSize (n+1) k)
    (he : i.castSucc ∈ S.val ↔ i.succ ∈ S.val) : subsetMove i S = S := by
  apply Subtype.ext
  ext x
  rw [mem_subsetMove]
  by_cases h₁ : x = i.castSucc
  · simpa [h₁, adjacentSwap] using he.symm
  by_cases h₂ : x = i.succ
  · simpa [h₂, adjacentSwap] using he
  rw [adjacentSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem subsetMove_distinct {n k : ℕ} (S : SubsetOfSize (n+1) k)
    {i j : Fin n} (h : i < j) (hmove : subsetMove i S ≠ S) :
    subsetMove i S ≠ subsetMove j S := by
  intro he
  apply hmove
  apply subsetMove_fixed
  have hm : i.castSucc ∈ (subsetMove i S).val ↔ i.castSucc ∈ (subsetMove j S).val := by rw [he]
  rw [mem_subsetMove, mem_subsetMove, swap_fixed_before h] at hm
  simpa [adjacentSwap] using hm.symm

open Classical in
theorem adjacentSubsetGraph_lapMatrix (n k : ℕ) :
    (adjacentSubsetGraph n k).lapMatrix ℝ =
      ∑ i : Fin n, (1 - moveMatrix (subsetMove (k := k) i)) := by
  classical
  apply lapMatrix_of_moves
  · intro S T
    constructor
    · rintro ⟨hne, i, hi | hi⟩
      · exact ⟨hne, i, Subtype.ext hi⟩
      · have rev : subsetMove i T = S := Subtype.ext hi
        exact ⟨hne, i, rev ▸ subsetMove_twice i T⟩
    · rintro ⟨hne, i, hi⟩
      exact ⟨hne, i, Or.inl (congrArg Subtype.val hi)⟩
  · intro S i j hm he
    exact le_antisymm (le_of_not_gt (fun hj => subsetMove_distinct S hj (he ▸ hm) he.symm))
      (le_of_not_gt (fun hi => subsetMove_distinct S hi hm he))

private theorem tableau_swap_reverse {n : ℕ} {w : Shape (n+1)} (i : Fin n) {U T : Tableau w}
    (h : ∀ j, U.val j = T.val (adjacentSwap i j)) :
    ∀ j, T.val j = U.val (adjacentSwap i j) := by
  intro j
  simpa only [adjacentSwap, Equiv.swap_apply_self] using (h (adjacentSwap i j)).symm

/-- The normalized Young matrices in the registered problem are symmetric in the tableau basis. -/
theorem young_generator_symmetric {n : ℕ} (w : Shape (n+1)) (i : Fin n) :
    (generator w i).IsSymm := by
  classical
  ext U T
  change generator w i T U = generator w i U T
  by_cases he : U = T
  · subst T
    rfl
  by_cases hs : ∀ j, U.val j = T.val (adjacentSwap i j)
  · have ht := tableau_swap_reverse i hs
    have hc (j) : content U j = content T (adjacentSwap i j) := by
      unfold content
      rw [hs j]
    have hdiff : content U i.succ - content U i.castSucc =
        -(content T i.succ - content T i.castSucc) := by
      rw [hc, hc]
      simp [adjacentSwap]
    simp only [generator, if_neg he, if_neg (Ne.symm he), if_pos hs, if_pos ht, hdiff,
      Int.cast_neg, inv_neg, neg_sq]
  · have ht : ¬ ∀ j, T.val j = U.val (adjacentSwap i j) :=
      fun h => hs (tableau_swap_reverse i h)
    simp only [generator, if_neg he, if_neg (Ne.symm he), if_neg hs, if_neg ht]

end SpanningTreeFormulas
end

section
open Finset OMA.S_mo_506164

namespace SpanningTreeFormulas

/-- The removed and inserted labels are uniquely determined by a Johnson edge. -/
theorem johnson_adj_iff_unique_exchange {n k : ℕ} (S T : SubsetOfSize n k) :
    (johnson n k).Adj S T ↔
      ∃! e : Fin n × Fin n, S.val \ T.val = {e.1} ∧ T.val \ S.val = {e.2} := by
  change ((S.val \ T.val).card = 1 ∧ (T.val \ S.val).card = 1) ↔ _
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp ht
    refine ⟨(a, b), ⟨ha, hb⟩, ?_⟩
    rintro ⟨c, d⟩ ⟨hc, hd⟩
    exact Prod.ext (Finset.singleton_inj.mp (hc.symm.trans ha))
      (Finset.singleton_inj.mp (hd.symm.trans hb))
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, _⟩
    simp [ha, hb]

/-- The coordinate witness for the exchange recovers its target subset. -/
theorem exchange_target {n k : ℕ} (S T : SubsetOfSize n k) {a b : Fin n}
    (ha : S.val \ T.val = {a}) (hb : T.val \ S.val = {b}) :
    T.val = insert b (S.val.erase a) := by
  ext x
  have h₁ : (x ∈ S.val ∧ x ∉ T.val) ↔ x = a := by
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using
      (show x ∈ S.val \ T.val ↔ x ∈ ({a} : Finset _) by rw [ha])
  have h₂ : (x ∈ T.val ∧ x ∉ S.val) ↔ x = b := by
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using
      (show x ∈ T.val \ S.val ↔ x ∈ ({b} : Finset _) by rw [hb])
  simp only [Finset.mem_insert, Finset.mem_erase]
  tauto

theorem treeCount_single_vertex {V : Type*} [Subsingleton V] [Nonempty V]
    (G : SimpleGraph V) : treeCount G = 1 := by
  exact Nat.card_of_subsingleton
    (⟨G, le_rfl, SimpleGraph.IsTree.of_subsingleton⟩ :
      {T : SimpleGraph V // T ≤ G ∧ T.IsTree})

private theorem empty_subset_trees (n : ℕ) (G : SimpleGraph (SubsetOfSize n 0)) :
    treeCount G = 1 := by
  let : Nonempty (SubsetOfSize n 0) := ⟨⟨∅, Finset.card_empty⟩⟩
  let : Subsingleton (SubsetOfSize n 0) :=
    ⟨fun S T => Subtype.ext
      ((Finset.card_eq_zero.mp S.property).trans (Finset.card_eq_zero.mp T.property).symm)⟩
  exact treeCount_single_vertex G

private theorem full_subset_trees (n : ℕ) (G : SimpleGraph (SubsetOfSize n n)) :
    treeCount G = 1 := by
  let : Nonempty (SubsetOfSize n n) := ⟨⟨Finset.univ, by simp⟩⟩
  have full (S : SubsetOfSize n n) : S.val = Finset.univ :=
    Finset.eq_univ_of_card S.val (by simpa using S.property)
  let : Subsingleton (SubsetOfSize n n) :=
    ⟨fun S T => Subtype.ext ((full S).trans (full T).symm)⟩
  exact treeCount_single_vertex G

theorem subset_boundary_counts (n : ℕ) :
    treeCount (johnson n 0) = 1 ∧ treeCount (johnson n n) = 1 ∧
    treeCount (adjacentSubsetGraph n 0) = 1 ∧
    treeCount (adjacentSubsetGraph n (n + 1)) = 1 :=
  ⟨empty_subset_trees _ _, full_subset_trees _ _,
    empty_subset_trees _ _, full_subset_trees _ _⟩

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Polynomial
open scoped BigOperators Classical

namespace SpanningTreeFormulas

/-- Incidence between consecutive subset sizes. -/
def inclusionMatrix (n k : ℕ) : Matrix (SubsetOfSize n (k+1)) (SubsetOfSize n k) ℝ :=
  fun upper lower => if lower.val ⊆ upper.val then 1 else 0

private theorem layer_card (n k : ℕ) :
    Fintype.card (SubsetOfSize n k) = n.choose k := by simp [SubsetOfSize]

private def replaceLabel {n k : ℕ} (s : SubsetOfSize n k) (a : ↥s.val) (b : ↥s.valᶜ) :
    SubsetOfSize n k :=
  ⟨insert b.val (s.val.erase a.val), by
    have hb := Finset.mem_compl.mp b.property
    have hba : b.val ∉ s.val.erase a.val := fun h => hb (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hba]
    have hcard := Finset.card_erase_add_one a.property
    omega⟩

private theorem replacement_differences {n k : ℕ} (s : SubsetOfSize n k)
    (a : ↥s.val) (b : ↥s.valᶜ) :
    s.val \ (replaceLabel s a b).val = {a.val} ∧
      (replaceLabel s a b).val \ s.val = {b.val} := by
  have ha := a.property
  have hb := Finset.mem_compl.mp b.property
  constructor <;> ext x <;>
    simp only [replaceLabel, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_singleton] <;> grind

/-- A neighbor is specified uniquely by the present label removed and the
absent label inserted; in particular the degree is k(n-k). -/
theorem johnson_degree (n k : ℕ) (s : SubsetOfSize n k) :
    (johnson n k).degree s = k * (n-k) := by
  classical
  let f (p : ↥s.val × ↥s.valᶜ) : (johnson n k).neighborSet s :=
    ⟨replaceLabel s p.1 p.2, by
      obtain ⟨h₁,h₂⟩ := replacement_differences s p.1 p.2
      change (s.val \ _).card = 1 ∧ (_ \ s.val).card = 1
      simp [h₁,h₂]⟩
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : (replaceLabel s a b).val = (replaceLabel s c d).val :=
      congrArg Subtype.val (congrArg Subtype.val h)
    obtain ⟨ha,hb⟩ := replacement_differences s a b
    obtain ⟨hc,hd⟩ := replacement_differences s c d
    rw [he] at ha hb
    exact Prod.ext (Subtype.ext (Finset.singleton_inj.mp (ha.symm.trans hc)))
      (Subtype.ext (Finset.singleton_inj.mp (hb.symm.trans hd)))
  have surj : Function.Surjective f := by
    intro t
    obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, _⟩ := (johnson_adj_iff_unique_exchange s t.val).mp t.property
    have hmem₁ : a ∈ s.val \ t.val.val := by rw [ha]; exact Finset.mem_singleton_self _
    have hmem₂ : b ∈ t.val.val \ s.val := by rw [hb]; exact Finset.mem_singleton_self _
    refine ⟨(⟨a,(Finset.mem_sdiff.mp hmem₁).1⟩, ⟨b,Finset.mem_compl.mpr (Finset.mem_sdiff.mp hmem₂).2⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (exchange_target s t.val ha hb).symm
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  simpa only [Fintype.card_prod, Fintype.card_coe, Finset.card_compl, s.property,
    Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] using hcard.symm

private theorem subsets_contained (n k : ℕ) (a : Finset (Fin n)) :
    (∑ x : SubsetOfSize n k, if x.val ⊆ a then (1 : ℝ) else 0) = a.card.choose k := by
  let e : {x : SubsetOfSize n k // x.val ⊆ a} ≃ ↥(a.powersetCard k) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_powersetCard.mpr ⟨x.property, x.val.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩,
        (Finset.mem_powersetCard.mp x.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Finset.card_powersetCard, Fintype.card_subtype] at h
  rw [Finset.sum_boole, h]

/-- The rows indexed by two upper sets have one common contribution per
lower set contained in their intersection. -/
theorem upper_gram_entry (n k : ℕ) (s t : SubsetOfSize n (k+1)) :
    (inclusionMatrix n k * (inclusionMatrix n k).transpose) s t =
      ((s.val ∩ t.val).card.choose k : ℝ) := by
  rw [Matrix.mul_apply, ← subsets_contained n k (s.val ∩ t.val)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : x.val ⊆ s.val <;> by_cases ht : x.val ⊆ t.val <;>
    simp [inclusionMatrix, Matrix.transpose_apply, hs, ht, Finset.subset_inter_iff]

private theorem subsets_containing (n k : ℕ) (hk : k ≤ n) (a : Finset (Fin n)) :
    (∑ x : SubsetOfSize n k, if a ⊆ x.val then (1 : ℝ) else 0) =
      ((n-a.card).choose (n-k) : ℝ) := by
  let e : {x : SubsetOfSize n k // a ⊆ x.val} ≃ ↥(aᶜ.powersetCard (n-k)) :=
    { toFun := fun x => ⟨x.val.valᶜ, Finset.mem_powersetCard.mpr
        ⟨compl_le_compl x.property, by rw [Finset.card_compl, Fintype.card_fin, x.val.property]⟩⟩
      invFun := fun x => ⟨⟨x.valᶜ, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp x.property).2]
        omega⟩, by
        have h := compl_le_compl (Finset.mem_powersetCard.mp x.property).1
        simpa using h⟩
      left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; simp
      right_inv := fun x => by apply Subtype.ext; simp }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
    Fintype.card_subtype] at h
  rw [Finset.sum_boole, h]

/-- The columns indexed by two lower sets count the upper sets containing
their union, equivalently complements contained in the complement of the union. -/
theorem lower_gram_entry (n k : ℕ) (hk : k+1 ≤ n) (s t : SubsetOfSize n k) :
    ((inclusionMatrix n k).transpose * inclusionMatrix n k) s t =
      ((n - (s.val ∪ t.val).card).choose (n-(k+1)) : ℝ) := by
  rw [Matrix.mul_apply, ← subsets_containing n (k+1) hk (s.val ∪ t.val)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : s.val ⊆ x.val <;> by_cases ht : t.val ⊆ x.val <;>
    simp [inclusionMatrix, Matrix.transpose_apply, hs, ht, Finset.union_subset_iff]

private theorem intersection_lt {n k : ℕ} {s t : SubsetOfSize n k} (h : s ≠ t) :
    (s.val ∩ t.val).card < k := by
  by_contra! hn
  have hs := Finset.eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ s.val from Finset.inter_subset_left)
    (show s.val.card ≤ (s.val ∩ t.val).card by simpa only [s.property] using hn)
  have ht := Finset.eq_of_subset_of_card_le (show s.val ∩ t.val ⊆ t.val from Finset.inter_subset_right)
    (show t.val.card ≤ (s.val ∩ t.val).card by simpa only [t.property] using hn)
  exact h (Subtype.ext (hs.symm.trans ht))

private theorem adj_iff_inter_card {n k : ℕ} (s t : SubsetOfSize n k) :
    (johnson n k).Adj s t ↔ (s.val ∩ t.val).card + 1 = k := by
  have h₁ := Finset.card_sdiff_add_card_inter s.val t.val
  have h₂ := Finset.card_sdiff_add_card_inter t.val s.val
  rw [Finset.inter_comm t.val s.val] at h₂
  rw [s.property] at h₁
  rw [t.property] at h₂
  change ((s.val \ t.val).card = 1 ∧ (t.val \ s.val).card = 1) ↔ _
  omega

private theorem negative_lap_entry {n k : ℕ} (s t : SubsetOfSize n k) :
    (-((johnson n k).lapMatrix ℝ)) s t =
      (if (johnson n k).Adj s t then 1 else 0) -
        (if s = t then ((k * (n-k) : ℕ) : ℝ) else 0) := by
  by_cases h : s = t
  · subst t
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      johnson_degree]
  · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, h]

private theorem upper_shift (n k : ℕ) (hk : k+1 ≤ n) :
    -((johnson n (k+1)).lapMatrix ℝ) =
      inclusionMatrix n k * (inclusionMatrix n k).transpose -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ) := by
  ext s t
  rw [negative_lap_entry, Matrix.sub_apply, upper_gram_entry]
  by_cases h : s = t
  · subst t
    simp only [SimpleGraph.irrefl, if_false, if_true, Finset.inter_self, s.property,
      Nat.choose_succ_self_right, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    have hdiff : n - k = (n - (k+1)) + 1 := by omega
    rw [hdiff]; push_cast; ring
  · have hi := intersection_lt h
    by_cases ha : (johnson n (k+1)).Adj s t
    · have hc : (s.val ∩ t.val).card = k := by have := (adj_iff_inter_card s t).mp ha; omega
      simp [ha, h, hc, Matrix.scalar_apply]
    · have hlt : (s.val ∩ t.val).card < k := by
        have hh := (adj_iff_inter_card s t).not.mp ha
        omega
      simp [ha, h, Nat.choose_eq_zero_of_lt hlt, Matrix.scalar_apply]

private theorem lower_shift (n k : ℕ) (hk : k+1 ≤ n) :
    -((johnson n k).lapMatrix ℝ) =
      (inclusionMatrix n k).transpose * inclusionMatrix n k -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ) := by
  ext s t
  rw [negative_lap_entry, Matrix.sub_apply, lower_gram_entry n k hk]
  by_cases h : s = t
  · subst t
    have hdiff : n-(k+1) = (n-k)-1 := by omega
    simp only [SimpleGraph.irrefl, if_false, if_true, Finset.union_self, s.property, hdiff,
      Nat.choose_symm (show 1 ≤ n-k by omega), Nat.choose_one_right,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    push_cast; ring
  · have hi := intersection_lt h
    have hu := Finset.card_union_add_card_inter s.val t.val
    rw [s.property,t.property] at hu
    have hu' : (s.val ∪ t.val).card ≤ n := by
      simpa using (Finset.card_le_univ (s.val ∪ t.val))
    by_cases ha : (johnson n k).Adj s t
    · have hh := (adj_iff_inter_card s t).mp ha
      have hc : (s.val ∪ t.val).card = k+1 := by omega
      simp [ha, h, hc, Matrix.scalar_apply]
    · have hh := (adj_iff_inter_card s t).not.mp ha
      have hlt : n-(s.val ∪ t.val).card < n-(k+1) := by omega
      simp [ha, h, Nat.choose_eq_zero_of_lt hlt, Matrix.scalar_apply]

/-- If two operators are shifted rectangular Gram matrices, their characteristic
polynomials differ by the factor for the excess dimension. -/
private theorem shifted_gram_charpoly {U L : Type*} [Fintype U] [Fintype L]
    [DecidableEq U] [DecidableEq L] (B : Matrix U L ℝ) (mu : ℝ)
    (h : Fintype.card L ≤ Fintype.card U) :
    (B * B.transpose - scalar U mu).charpoly =
      (X + C mu) ^ (Fintype.card U - Fintype.card L) *
        (B.transpose * B - scalar L mu).charpoly := by
  rw [charpoly_sub_scalar, charpoly_sub_scalar, charpoly_mul_comm_of_le B B.transpose h]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]

/-- The multiplicity and new Johnson eigenvalue follow directly from the two
incidence identities. Each identity refers to the registered Johnson graph. -/
theorem johnson_layer_step (n k : ℕ) (hk : k < n / 2)
    (hu : -((johnson n (k+1)).lapMatrix ℝ) =
      inclusionMatrix n k * (inclusionMatrix n k).transpose -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ))
    (hl : -((johnson n k).lapMatrix ℝ) =
      (inclusionMatrix n k).transpose * inclusionMatrix n k -
        scalar _ (((k+1) * (n-k) : ℕ) : ℝ)) :
    (-((johnson n (k+1)).lapMatrix ℝ)).charpoly =
      (X + C (((k+1) * (n-k) : ℕ) : ℝ)) ^ (n.choose (k+1) - n.choose k) *
        (-((johnson n k).lapMatrix ℝ)).charpoly := by
  have hcard : Fintype.card (SubsetOfSize n k) ≤ Fintype.card (SubsetOfSize n (k+1)) := by
    rw [layer_card, layer_card]
    exact Nat.choose_le_succ_of_lt_half_left hk
  rw [hu, hl]
  simpa only [layer_card] using shifted_gram_charpoly (inclusionMatrix n k)
    (((k+1) * (n-k) : ℕ) : ℝ) hcard

/-- The recurrence determines the entire lower half, including the multiplicities
and the isolated zero eigenvalue. -/
theorem johnson_product_of_recurrence (n : ℕ) (P : ℕ → ℝ[X]) (hzero : P 0 = X)
    (step : ∀ k, k < n / 2 → P (k+1) =
      (X + C (((k+1) * (n-k) : ℕ) : ℝ)) ^ (n.choose (k+1) - n.choose k) * P k) :
    ∀ k, k ≤ n / 2 → P k = X * ∏ j ∈ Finset.Icc 1 k,
      (X + C ((j * (n+1-j) : ℕ) : ℝ)) ^ (n.choose j - n.choose (j-1)) := by
  intro k
  induction k with
  | zero => intro _; simpa using hzero
  | succ k ih =>
    intro hk
    rw [step k (by omega), ih (by omega), Finset.prod_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_add_right, Nat.add_sub_cancel]
    ring

private def complementLayer (n k : ℕ) (hk : k ≤ n) : SubsetOfSize n k ≃ SubsetOfSize n (n-k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]⟩
  invFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv s := Subtype.ext (compl_compl s.val)

private theorem complement_sdiff {n : ℕ} (s t : Finset (Fin n)) : sᶜ \ tᶜ = t \ s := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_compl]
  tauto

private theorem complement_charpoly (n k : ℕ) (hk : k ≤ n) :
    (-((johnson n k).lapMatrix ℝ)).charpoly =
    (-((johnson n (n-k)).lapMatrix ℝ)).charpoly := by
  let e := complementLayer n k hk
  have hadj (s t : SubsetOfSize n k) :
      (johnson n (n-k)).Adj (e s) (e t) ↔ (johnson n k).Adj s t := by
    change ((s.valᶜ \ t.valᶜ).card = 1 ∧ (t.valᶜ \ s.valᶜ).card = 1) ↔ _
    rw [complement_sdiff, complement_sdiff]
    exact and_comm
  have mat : Matrix.reindex e.symm e.symm (-((johnson n (n-k)).lapMatrix ℝ)) =
      -((johnson n k).lapMatrix ℝ) := by
    ext s t
    change (-((johnson n (n-k)).lapMatrix ℝ)) (e s) (e t) = _
    simp only [negative_lap_entry, hadj, e.injective.eq_iff, Nat.sub_sub_self hk,
      Nat.mul_comm (n-k) k]
  rw [← mat, Matrix.charpoly_reindex]

private theorem zero_layer (n : ℕ) : (-((johnson n 0).lapMatrix ℝ)).charpoly = X := by
  have hm : -((johnson n 0).lapMatrix ℝ) = 0 := by
    ext s t
    have h : s = t := Subtype.ext
      ((Finset.card_eq_zero.mp s.property).trans (Finset.card_eq_zero.mp t.property).symm)
    subst t
    change (-((johnson n 0).lapMatrix ℝ)) s s = 0
    rw [negative_lap_entry]
    simp
  rw [hm, Matrix.charpoly_zero, layer_card]
  simp

theorem johnson_spectrum (n k : ℕ) (hk : k ≤ n) :
    (-((johnson n k).lapMatrix ℝ)).charpoly =
      X * ∏ j ∈ Finset.Icc 1 (min k (n-k)),
        (X + C ((j * (n+1-j) : ℕ) : ℝ)) ^ (n.choose j - n.choose (j-1)) := by
  have lower := johnson_product_of_recurrence n
    (fun j => (-((johnson n j).lapMatrix ℝ)).charpoly) (zero_layer n)
    (fun j hj => johnson_layer_step n j hj (upper_shift n j (by omega)) (lower_shift n j (by omega)))
  by_cases h : k ≤ n / 2
  · rw [min_eq_left (by omega)]
    exact lower k h
  · rw [min_eq_right (by omega), complement_charpoly n k hk]
    exact lower (n-k) (by omega)

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Polynomial
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private theorem double_move {n k : ℕ} (i : Fin n) (s : SubsetOfSize (n+1) k) :
    subsetMove i (subsetMove i s) = s := by
  apply Subtype.ext
  change (s.val.image _).image _ = s.val
  simp [Finset.image_image, Function.comp_def, adjacentSwap, Equiv.swap_apply_self]

private theorem move_left_eq {n k : ℕ} (i : Fin n) (s t : SubsetOfSize (n+1) k) :
    subsetMove i s = t ↔ s = subsetMove i t := by
  constructor
  · rintro rfl
    exact (double_move i s).symm
  · rintro rfl
    exact double_move i t

/-- The inclusion of one slice into the next commutes with every adjacent transposition. -/
theorem slice_move_intertwines (n k : ℕ) (i : Fin n) :
    moveMatrix (subsetMove (k := k+1) i) * inclusionMatrix (n+1) k =
      inclusionMatrix (n+1) k * moveMatrix (subsetMove (k := k) i) := by
  ext s t
  simp only [Matrix.mul_apply, moveMatrix, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [move_left_eq i _ t]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, inclusionMatrix]
  congr 1
  apply propext
  have h := Finset.image_subset_image_iff (s := (subsetMove i t).val) (t := s.val)
    (adjacentSwap i).injective
  change (subsetMove i (subsetMove i t)).val ⊆ (subsetMove i s).val ↔ _ at h
  rwa [double_move] at h

/-- The adjacent-exchange Laplacians therefore intertwine on consecutive slices. -/
theorem slice_lap_intertwines (n k : ℕ) :
    (adjacentSubsetGraph n (k+1)).lapMatrix ℝ * inclusionMatrix (n+1) k =
      inclusionMatrix (n+1) k * (adjacentSubsetGraph n k).lapMatrix ℝ := by
  rw [adjacentSubsetGraph_lapMatrix, adjacentSubsetGraph_lapMatrix, Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, slice_move_intertwines]

theorem slice_gram_commutator_le (N k : ℕ) (hk : 2*(k+1) ≤ N) :
    (inclusionMatrix N (k+1)).transpose * inclusionMatrix N (k+1) =
      Matrix.diagonal (fun _ => ((N-2*(k+1) : ℕ) : ℝ)) +
        inclusionMatrix N k * (inclusionMatrix N k).transpose := by
  ext s t
  rw [lower_gram_entry N (k+1) (by omega), Matrix.add_apply, upper_gram_entry]
  by_cases he : s = t
  · subst t
    simp only [Finset.union_self, Finset.inter_self, Matrix.diagonal_apply_eq, s.property,
      Nat.choose_succ_self_right]
    have h : N-(k+1+1) = (N-(k+1))-1 := by omega
    rw [h, Nat.choose_symm (show 1 ≤ N-(k+1) by omega), Nat.choose_one_right]
    exact_mod_cast (show N-(k+1) = N-2*(k+1)+(k+1) by omega)
  · rw [Matrix.diagonal_apply_ne _ he, zero_add]
    have hu := Finset.card_union_add_card_inter s.val t.val
    rw [s.property, t.property] at hu
    have huN : (s.val ∪ t.val).card ≤ N := by
      simpa using Finset.card_le_univ (s.val ∪ t.val)
    have hi : (s.val ∩ t.val).card ≤ k := by
      by_contra! h
      have hs := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s.val) (s₂ := t.val))
        (show s.val.card ≤ (s.val ∩ t.val).card by rw [s.property]; omega)
      have ht := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s.val) (s₂ := t.val))
        (show t.val.card ≤ (s.val ∩ t.val).card by rw [t.property]; omega)
      exact he (Subtype.ext (hs.symm.trans ht))
    by_cases hj : (s.val ∩ t.val).card = k
    · have hc : (s.val ∪ t.val).card = k+1+1 := by omega
      simp [hj, hc]
    · rw [Nat.choose_eq_zero_of_lt (show N-(s.val ∪ t.val).card < N-(k+1+1) by omega),
        Nat.choose_eq_zero_of_lt (show (s.val ∩ t.val).card < k by omega)]

theorem slice_gram_commutator (N k : ℕ) (hk : 2*(k+1) < N) :
    (inclusionMatrix N (k+1)).transpose * inclusionMatrix N (k+1) =
      Matrix.diagonal (fun _ => ((N-2*(k+1) : ℕ) : ℝ)) +
        inclusionMatrix N k * (inclusionMatrix N k).transpose :=
  slice_gram_commutator_le N k hk.le

/-- Strictly below the middle level the up operator has nonsingular Gram matrix. -/
theorem slice_gram_posDef (N k : ℕ) (hk : 2*k < N) :
    ((inclusionMatrix N k).transpose * inclusionMatrix N k).PosDef := by
  cases k with
  | zero =>
    have gram : (inclusionMatrix N 0).transpose * inclusionMatrix N 0 =
        Matrix.diagonal (fun _ => (N : ℝ)) := by
      ext s t
      have he : s = t := Subtype.ext
        ((Finset.card_eq_zero.mp s.property).trans (Finset.card_eq_zero.mp t.property).symm)
      subst t
      rw [lower_gram_entry N 0 (by omega), Matrix.diagonal_apply_eq, Finset.union_self,
        s.property, Nat.sub_zero, Nat.choose_symm (show 1 ≤ N by omega), Nat.choose_one_right]
    rw [gram]
    exact Matrix.PosDef.diagonal fun _ => by exact_mod_cast (show 0 < N by omega)
  | succ j =>
    rw [slice_gram_commutator N j hk]
    apply Matrix.PosDef.add_posSemidef
    · exact Matrix.PosDef.diagonal fun _ => by exact_mod_cast (show 0 < N-2*(j+1) by omega)
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (inclusionMatrix N j)

private noncomputable def splitByKernel {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (u : E →ₗ[ℝ] F) (d : F →ₗ[ℝ] E)
    (h : Function.Bijective (d.comp u)) : (E × LinearMap.ker d) ≃ₗ[ℝ] F :=
  LinearEquiv.ofBijective (u.coprod (LinearMap.ker d).subtype) (by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ he
      change u x + a.val = u y + b.val at he
      have hd := congrArg d he
      have ha : d a.val = 0 := a.property
      have hb : d b.val = 0 := b.property
      rw [map_add, map_add, ha, hb, add_zero, add_zero] at hd
      have hxy : x = y := h.injective hd
      subst y
      exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
    · intro z
      obtain ⟨x, hx⟩ := h.surjective (d z)
      refine ⟨(x, ⟨z-u x, ?_⟩), ?_⟩
      · change d (z-u x) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hx.symm
      · change u x + (z-u x) = z
        abel)

/-- A left and right intertwiner split off the lower operator, with the action on
the kernel of the down operator as the remaining characteristic factor. -/
private theorem charpoly_split_by_kernel {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : E →ₗ[ℝ] F) (d : F →ₗ[ℝ] E) (A : Module.End ℝ E) (B : Module.End ℝ F)
    (h : Function.Bijective (d.comp u))
    (hu : ∀ x, B (u x) = u (A x))
    (hd : ∀ x ∈ LinearMap.ker d, B x ∈ LinearMap.ker d) :
    B.charpoly = A.charpoly * (B.restrict hd).charpoly := by
  let e := splitByKernel u d h
  have conj : e.conj (A.prodMap (B.restrict hd)) = B := by
    ext z
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change u (A x) + B y.val = B (u x + y.val)
    rw [map_add, hu]
  calc
    B.charpoly = (e.conj (A.prodMap (B.restrict hd))).charpoly := congrArg LinearMap.charpoly conj.symm
    _ = _ := by rw [LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]

private theorem down_up_bijective (N k : ℕ) (hk : 2*k < N) :
    Function.Bijective ((inclusionMatrix N k).transpose.mulVecLin.comp
      (inclusionMatrix N k).mulVecLin) := by
  rw [← Matrix.mulVecLin_mul]
  have h := Matrix.mulVec_injective_iff_isUnit.mpr (slice_gram_posDef N k hk).isUnit
  exact ⟨h, LinearMap.surjective_of_injective
    (f := ((inclusionMatrix N k).transpose * inclusionMatrix N k).mulVecLin) h⟩

/-- The harmonic slice consists of upper-level functions whose sums above each
fixed lower-level subset vanish. -/
abbrev harmonicSlice (n k : ℕ) :=
  LinearMap.ker (inclusionMatrix (n+1) k).transpose.mulVecLin

/-- A middle-level harmonic vector also lies in the kernel of the upward incidence map. -/
theorem harmonic_raised_of_middle (n k : ℕ) (h : 2*(k+1) = n+1) (v : harmonicSlice n k) :
    inclusionMatrix (n+1) (k+1) *ᵥ v.val = 0 := by
  apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp
  have down : (inclusionMatrix (n+1) k).transpose *ᵥ v.val = 0 := v.property
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, slice_gram_commutator_le _ _ h.le,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, down, Matrix.mulVec_zero, add_zero]
  ext s
  simp [h]

theorem harmonicSlice_invariant (n k : ℕ) :
    ∀ x ∈ harmonicSlice n k, (-((adjacentSubsetGraph n (k+1)).lapMatrix ℝ)).mulVecLin x ∈
      harmonicSlice n k := by
  intro x hx
  have inter := congrArg Matrix.transpose (slice_lap_intertwines n k)
  simp only [Matrix.transpose_mul, ((adjacentSubsetGraph n (k+1)).isSymm_lapMatrix ℝ).eq,
    ((adjacentSubsetGraph n k).isSymm_lapMatrix ℝ).eq] at inter
  change (inclusionMatrix (n+1) k).transpose *ᵥ x = 0 at hx
  change (inclusionMatrix (n+1) k).transpose *ᵥ (-_ *ᵥ x) = 0
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, inter,
    ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, neg_zero]

noncomputable def harmonicSliceOperator (n k : ℕ) : Module.End ℝ (harmonicSlice n k) :=
  (-((adjacentSubsetGraph n (k+1)).lapMatrix ℝ)).mulVecLin.restrict (harmonicSlice_invariant n k)

/-- Each new slice adds only the harmonic characteristic polynomial; its other
factor is the entire preceding adjacent-exchange spectrum. -/
theorem adjacent_slice_charpoly_step (n k : ℕ) (hk : 2*k < n+1) :
    (-((adjacentSubsetGraph n (k+1)).lapMatrix ℝ)).charpoly =
      (-((adjacentSubsetGraph n k).lapMatrix ℝ)).charpoly *
        (harmonicSliceOperator n k).charpoly := by
  have h := charpoly_split_by_kernel (inclusionMatrix (n+1) k).mulVecLin
    (inclusionMatrix (n+1) k).transpose.mulVecLin
    (-((adjacentSubsetGraph n k).lapMatrix ℝ)).mulVecLin
    (-((adjacentSubsetGraph n (k+1)).lapMatrix ℝ)).mulVecLin
    (down_up_bijective _ _ hk) (fun x => ?_) (harmonicSlice_invariant n k)
  · simpa only [Matrix.charpoly_mulVecLin, harmonicSliceOperator] using h
  · change (-((adjacentSubsetGraph n (k+1)).lapMatrix ℝ)) *ᵥ ((inclusionMatrix (n+1) k) *ᵥ x) =
      (inclusionMatrix (n+1) k) *ᵥ ((-((adjacentSubsetGraph n k).lapMatrix ℝ)) *ᵥ x)
    rw [Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, slice_lap_intertwines]

/-- The new harmonic space has exactly the two-row binomial-difference dimension. -/
theorem harmonicSlice_finrank (n k : ℕ) (hk : 2*k < n+1) :
    Module.finrank ℝ (harmonicSlice n k) = (n+1).choose (k+1) - (n+1).choose k := by
  let e := splitByKernel (inclusionMatrix (n+1) k).mulVecLin
    (inclusionMatrix (n+1) k).transpose.mulVecLin (down_up_bijective _ _ hk)
  have hd := e.finrank_eq
  change Module.finrank ℝ (((SubsetOfSize (n+1) k) → ℝ) × harmonicSlice n k) =
    Module.finrank ℝ ((SubsetOfSize (n+1) (k+1)) → ℝ) at hd
  have hc (j) : Fintype.card (SubsetOfSize (n+1) j) = (n+1).choose j := by simp [SubsetOfSize]
  simp only [Module.finrank_prod, Module.finrank_pi, hc] at hd
  omega

private def sliceComplement (N k : ℕ) (hk : k ≤ N) :
    SubsetOfSize N k ≃ SubsetOfSize N (N-k) where
  toFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]⟩
  invFun s := ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.property]; omega⟩
  left_inv s := Subtype.ext (compl_compl _)
  right_inv s := Subtype.ext (compl_compl _)

private theorem complement_move (n k : ℕ) (hk : k ≤ n+1) (i : Fin n)
    (s : SubsetOfSize (n+1) k) :
    sliceComplement (n+1) k hk (subsetMove i s) =
      subsetMove i (sliceComplement (n+1) k hk s) := by
  apply Subtype.ext
  ext x
  have mem_image (q : Finset (Fin (n+1))) :
      x ∈ q.image (adjacentSwap i) ↔ adjacentSwap i x ∈ q := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa [adjacentSwap, Equiv.swap_apply_self] using hy
    · intro hx
      exact Finset.mem_image.mpr ⟨_,hx,Equiv.swap_apply_self _ _ _⟩
  change x ∈ (s.val.image (adjacentSwap i))ᶜ ↔ x ∈ s.valᶜ.image (adjacentSwap i)
  rw [Finset.mem_compl, mem_image, mem_image, Finset.mem_compl]

theorem adjacent_slice_complement_charpoly (n k : ℕ) (hk : k ≤ n+1) :
    (-((adjacentSubsetGraph n k).lapMatrix ℝ)).charpoly =
      (-((adjacentSubsetGraph n (n+1-k)).lapMatrix ℝ)).charpoly := by
  let e := sliceComplement (n+1) k hk
  have mat : Matrix.reindex e.symm e.symm
      (-((adjacentSubsetGraph n (n+1-k)).lapMatrix ℝ)) =
      -((adjacentSubsetGraph n k).lapMatrix ℝ) := by
    ext s t
    change (-((adjacentSubsetGraph n (n+1-k)).lapMatrix ℝ)) (e s) (e t) = _
    rw [adjacentSubsetGraph_lapMatrix, adjacentSubsetGraph_lapMatrix]
    simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply,
      moveMatrix, e.injective.eq_iff, ← complement_move n k hk, e]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun i _ => by
      split_ifs <;> grind
  rw [← mat, Matrix.charpoly_reindex]

private theorem empty_slice_charpoly (n : ℕ) :
    (-((adjacentSubsetGraph n 0).lapMatrix ℝ)).charpoly = X := by
  have he (s t : SubsetOfSize (n+1) 0) : s = t := Subtype.ext
    ((Finset.card_eq_zero.mp s.property).trans (Finset.card_eq_zero.mp t.property).symm)
  have zero : (adjacentSubsetGraph n 0).lapMatrix ℝ = 0 := by
    rw [adjacentSubsetGraph_lapMatrix]
    apply Finset.sum_eq_zero
    intro i _
    ext s t
    obtain rfl := he s t
    simp [moveMatrix, he (subsetMove i s) s]
  rw [zero, neg_zero, Matrix.charpoly_zero]
  simp [SubsetOfSize]

/-- The full product on every slice, in terms of the successive harmonic operators. -/
theorem adjacent_slice_harmonic_product (n k : ℕ) (hk : k ≤ n+1) :
    (-((adjacentSubsetGraph n k).lapMatrix ℝ)).charpoly =
      X * ∏ j ∈ Finset.Icc 1 (min k (n+1-k)), (harmonicSliceOperator n (j-1)).charpoly := by
  have low : ∀ r, r ≤ (n+1)/2 →
        (-((adjacentSubsetGraph n r).lapMatrix ℝ)).charpoly =
        X * ∏ j ∈ Finset.Icc 1 r, (harmonicSliceOperator n (j-1)).charpoly := by
    intro r
    induction r with
    | zero => intro _; simpa using empty_slice_charpoly n
    | succ r ih =>
      intro hr
      rw [adjacent_slice_charpoly_step n r (by omega), ih (by omega),
        Finset.prod_Icc_succ_top (by omega), Nat.add_sub_cancel, mul_assoc]
  by_cases hl : k ≤ (n+1)/2
  · rw [min_eq_left (by omega)]
    exact low k hl
  · rw [min_eq_right (by omega), adjacent_slice_complement_charpoly n k hk]
    exact low _ (by omega)

/-- To obtain the registered adjacent-subset spectrum it remains to identify
one harmonic operator at each degree with the corresponding two-row Young block. -/
theorem adjacent_slice_spectrum_of_harmonic_blocks (n : ℕ)
    (blocks : ∀ j, 1 ≤ j → 2*j ≤ n+1 →
      (harmonicSliceOperator n (j-1)).charpoly =
        (-(∑ i : Fin n, (1 - generator (twoRow (n+1) j) i))).charpoly) :
    ∀ k, k ≤ n+1 → (-((adjacentSubsetGraph n k).lapMatrix ℝ)).charpoly =
      X * ∏ j ∈ Finset.Icc 1 (min k (n+1-k)),
        (-(∑ i : Fin n, (1 - generator (twoRow (n+1) j) i))).charpoly := by
  intro k hk
  rw [adjacent_slice_harmonic_product n k hk]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨low, high⟩ := Finset.mem_Icc.mp hj
  obtain ⟨left, right⟩ := le_min_iff.mp high
  exact blocks j low (by omega)

private def relabelSlice {N k : ℕ} (p : Equiv.Perm (Fin N)) :
    Equiv.Perm (SubsetOfSize N k) where
  toFun s := ⟨s.val.map p.toEmbedding, (Finset.card_map _).trans s.property⟩
  invFun s := ⟨s.val.map p.symm.toEmbedding, (Finset.card_map _).trans s.property⟩
  left_inv s := Subtype.ext (p.finsetCongr.left_inv s.val)
  right_inv s := Subtype.ext (p.finsetCongr.right_inv s.val)

private theorem mem_relabel_swap {N k : ℕ} (a b x : Fin N) (s : SubsetOfSize N k) :
    x ∈ (relabelSlice (Equiv.swap a b) s).val ↔ Equiv.swap a b x ∈ s.val := by
  change x ∈ s.val.map _ ↔ _
  rw [Finset.mem_map_equiv]
  rfl

/-- The product of column differences for a disjoint list of two-box columns.
On the degree slice these are the elementary two-row polytabloid vectors. -/
def columnVector {n k : ℕ} (q : (Fin (k+1) × Bool) ↪ Fin (n+1))
    (s : SubsetOfSize (n+1) (k+1)) : ℝ :=
  ∏ i, ((if q (i,false) ∈ s.val then (1 : ℝ) else 0) -
        (if q (i,true) ∈ s.val then 1 else 0))

private theorem columnVector_swap {n k : ℕ} (q : (Fin (k+1) × Bool) ↪ Fin (n+1))
    (i : Fin (k+1)) (s : SubsetOfSize (n+1) (k+1)) :
    columnVector q (relabelSlice (Equiv.swap (q (i,false)) (q (i,true))) s) =
      -columnVector q s := by
  unfold columnVector
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => ((if q (j,false) ∈ s.val then (1 : ℝ) else 0) -
      (if q (j,true) ∈ s.val then 1 else 0))) (Finset.mem_univ i)]
  simp only [mem_relabel_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have fixed (j : Fin (k+1)) (hj : j ≠ i) (c : Bool) :
      Equiv.swap (q (i,false)) (q (i,true)) (q (j,c)) = q (j,c) :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => hj (congrArg Prod.fst (q.injective h)))
      (fun h => hj (congrArg Prod.fst (q.injective h)))
  rw [Finset.prod_congr rfl (fun j hj => by
    rw [fixed j (Finset.mem_erase.mp hj).1 false, fixed j (Finset.mem_erase.mp hj).1 true])]
  ring

/-- Each elementary column vector is in the harmonic space. Above any lower
subset, one of the column pairs is absent. Swapping this pair cancels the sum. -/
theorem columnVector_mem_harmonic {n k : ℕ} (q : (Fin (k+1) × Bool) ↪ Fin (n+1)) :
    columnVector q ∈ harmonicSlice n k := by
  change (inclusionMatrix (n+1) k).transpose *ᵥ columnVector q = 0
  funext t
  have absent : ∃ i : Fin (k+1), q (i,false) ∉ t.val ∧ q (i,true) ∉ t.val := by
    by_contra! hn
    have chooseSide (i : Fin (k+1)) : ∃ c : Bool, q (i,c) ∈ t.val := by
      by_cases hi : q (i,false) ∈ t.val
      · exact ⟨false, hi⟩
      · exact ⟨true, hn i hi⟩
    choose c hc using chooseSide
    let f (i : Fin (k+1)) : ↥t.val := ⟨q (i,c i),hc i⟩
    have inj : Function.Injective f := fun i j h =>
      congrArg Prod.fst (q.injective (congrArg Subtype.val h))
    have hcard := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin, Fintype.card_coe, t.property] at hcard
    omega
  obtain ⟨i,ha,hb⟩ := absent
  let p := Equiv.swap (q (i,false)) (q (i,true))
  have fix_t (x) (hx : x ∈ t.val) : p x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))
  have superset (s : SubsetOfSize (n+1) (k+1)) :
      t.val ⊆ (relabelSlice p s).val ↔ t.val ⊆ s.val := by
    constructor <;> intro h x hx
    · have hmem := (mem_relabel_swap _ _ x s).mp (h hx)
      change p x ∈ s.val at hmem
      rwa [fix_t x hx] at hmem
    · apply (mem_relabel_swap _ _ x s).mpr
      change p x ∈ s.val
      rw [fix_t x hx]
      exact h hx
  let term (s : SubsetOfSize (n+1) (k+1)) :=
    (if t.val ⊆ s.val then (1 : ℝ) else 0) * columnVector q s
  have flip (s : SubsetOfSize (n+1) (k+1)) : term (relabelSlice p s) = -term s := by
    unfold term
    rw [if_congr (superset s) rfl rfl, columnVector_swap]
    ring
  have hz := Equiv.sum_comp (relabelSlice p) term
  simp_rw [flip] at hz
  rw [Finset.sum_neg_distrib] at hz
  change ∑ s, term s = 0
  linarith

/-- Reading both entries in each two-box column of the registered tableau supplies a disjoint
list of pairs, indexed by column number and by the upper/lower choice. -/
def twoRowColumnEntries {n k : ℕ} (hk : 2*(k+1) ≤ n+1)
    (T : Tableau (twoRow (n+1) (k+1))) : (Fin (k+1) × Bool) ↪ Fin (n+1) := by
  let w := twoRow (n+1) (k+1)
  let top : Fin (n+1) := 0
  let bottom : Fin (n+1) := ⟨1, by omega⟩
  have wtop : (w top).val = n+1-(k+1) := by simp [w,top,twoRow]; omega
  have wbottom : (w bottom).val = k+1 := by
    simp [w,bottom,twoRow, min_eq_left (show k+1 ≤ n+1 by omega)]
  let cell : Fin (k+1) × Bool → Cell w := fun (i, b) =>
    if b then ⟨bottom, ⟨i.val, by rw [wbottom]; exact i.isLt⟩⟩
    else ⟨top, ⟨i.val, by rw [wtop]; have := i.isLt; omega⟩⟩
  refine ⟨fun z => T.val.symm (cell z), fun x y h => ?_⟩
  have hc : cell x = cell y := T.val.symm.injective h
  have hrow := congrArg (fun z : Cell w => z.1.val) hc
  have hcol := congrArg (fun z : Cell w => z.2.val) hc
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  cases a <;> cases b <;> simp [cell,top,bottom] at hrow hcol ⊢ <;> exact Fin.ext hcol

theorem tableau_column_vector_harmonic {n k : ℕ} (hk : 2*(k+1) ≤ n+1)
    (T : Tableau (twoRow (n+1) (k+1))) :
    columnVector (twoRowColumnEntries hk T) ∈ harmonicSlice n k :=
  columnVector_mem_harmonic _

/-- On the subset consisting of the lower endpoints of all columns, every
factor is minus one. In particular no column vector vanishes on its slice. -/
theorem columnVector_ne_zero {n k : ℕ} (q : (Fin (k+1) × Bool) ↪ Fin (n+1)) :
    columnVector q ≠ 0 := by
  let lower : Fin (k+1) ↪ Fin (n+1) :=
    ⟨fun i => q (i,true), fun _ _ h => congrArg Prod.fst (q.injective h)⟩
  let s : SubsetOfSize (n+1) (k+1) := ⟨Finset.univ.map lower, by simp⟩
  have present (i : Fin (k+1)) : q (i,true) ∈ s.val :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have absent (i : Fin (k+1)) : q (i,false) ∉ s.val := by
    rintro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    change q (j,true) = q (i,false) at hj
    have hb := congrArg Prod.snd (q.injective hj)
    contradiction
  intro hz
  have h := congrFun hz s
  simp [columnVector, present, absent] at h

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private theorem last_not_in_map {N : ℕ} (s : Finset (Fin N)) :
    Fin.last N ∉ s.map Fin.castSuccEmb := by
  intro hx
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
  exact Fin.castSucc_ne_last i hi

private def omitLast {N k : ℕ} (s : SubsetOfSize N k) : SubsetOfSize (N+1) k :=
  ⟨s.val.map Fin.castSuccEmb, (Finset.card_map _).trans s.property⟩

private def takeLast {N k : ℕ} (s : SubsetOfSize N k) : SubsetOfSize (N+1) (k+1) :=
  ⟨insert (Fin.last N) (s.val.map Fin.castSuccEmb), by
    rw [Finset.card_insert_of_notMem (last_not_in_map _), Finset.card_map, s.property]⟩

/-- All upper subsets either omit the new largest label or consist of it and
one of the old lower subsets. -/
noncomputable def lastSliceEquiv (N k : ℕ) :
    (SubsetOfSize N (k+1) ⊕ SubsetOfSize N k) ≃ SubsetOfSize (N+1) (k+1) := by
  let f : SubsetOfSize N (k+1) ⊕ SubsetOfSize N k → SubsetOfSize (N+1) (k+1) :=
    Sum.elim omitLast takeLast
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · have disj (s : SubsetOfSize N (k+1)) (t : SubsetOfSize N k) :
        omitLast s ≠ takeLast t := by
      intro h
      apply last_not_in_map s.val
      change Fin.last N ∈ (omitLast s).val
      rw [h]
      exact Finset.mem_insert_self _ _
    rintro (s|s) (t|t) h
    · exact congrArg Sum.inl (Subtype.ext (Finset.map_injective Fin.castSuccEmb (congrArg Subtype.val h)))
    · exact (disj s t h).elim
    · exact (disj t s h.symm).elim
    · have he := congrArg (fun u : SubsetOfSize (N+1) (k+1) => u.val.erase (Fin.last N)) h
      change (insert _ (s.val.map Fin.castSuccEmb)).erase _ =
        (insert _ (t.val.map Fin.castSuccEmb)).erase _ at he
      simp only [Finset.erase_insert (last_not_in_map _)] at he
      exact congrArg Sum.inr (Subtype.ext (Finset.map_injective Fin.castSuccEmb he))
  · have hc (m j : ℕ) : Fintype.card (SubsetOfSize m j) = m.choose j := by simp [SubsetOfSize]
    simp only [Fintype.card_sum, hc, Nat.choose_succ_succ']
    exact Nat.add_comm _ _

private theorem omit_subset_take {N k l : ℕ} (s : SubsetOfSize N k) (t : SubsetOfSize N l) :
    (omitLast s).val ⊆ (takeLast t).val ↔ s.val ⊆ t.val := by
  constructor
  · intro h
    apply (Finset.map_subset_map (f := Fin.castSuccEmb)).mp
    intro x hx
    rcases Finset.mem_insert.mp (h hx) with rfl | ht
    · exact (last_not_in_map _ hx).elim
    · exact ht
  · intro h
    exact fun _ hx => Finset.mem_insert_of_mem (Finset.map_subset_map.mpr h hx)

/-- The down operator in coordinates indexed by the last occupancy bit is
the block matrix with diagonal the two old down operators and upper right identity. -/
theorem last_down_blocks (N k : ℕ) :
    (inclusionMatrix (N+1) (k+1)).transpose.submatrix (lastSliceEquiv N k)
        (lastSliceEquiv N (k+1)) =
      Matrix.fromBlocks (inclusionMatrix N (k+1)).transpose 1
        0 (inclusionMatrix N k).transpose := by
  ext s t
  rcases s with s|s <;> rcases t with t|t
  · change (if (omitLast s).val ⊆ (omitLast t).val then (1 : ℝ) else 0) =
      if s.val ⊆ t.val then 1 else 0
    simp only [omitLast, Finset.map_subset_map]
  · change (if (omitLast s).val ⊆ (takeLast t).val then (1 : ℝ) else 0) =
      (1 : Matrix _ _ ℝ) s t
    have he : s.val ⊆ t.val ↔ s = t := by
      constructor
      · intro h
        exact Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [s.property,t.property]))
      · rintro rfl
        exact fun _ hx => hx
    simp only [omit_subset_take, he, Matrix.one_apply]
  · change (if (takeLast s).val ⊆ (omitLast t).val then (1 : ℝ) else 0) = 0
    exact if_neg (fun h => last_not_in_map _ (h (Finset.mem_insert_self _ _)))
  · change (if (takeLast s).val ⊆ (takeLast t).val then (1 : ℝ) else 0) =
      if s.val ⊆ t.val then 1 else 0
    simp only [takeLast, Finset.insert_subset_insert_iff (last_not_in_map _), Finset.map_subset_map]

private theorem last_down_mulVec (N k : ℕ) (v : SubsetOfSize (N+1) (k+1+1) → ℝ) :
    (((inclusionMatrix (N+1) (k+1)).transpose *ᵥ v) ∘ lastSliceEquiv N k) =
      Sum.elim
        ((inclusionMatrix N (k+1)).transpose *ᵥ (v ∘ omitLast) + v ∘ takeLast)
        ((inclusionMatrix N k).transpose *ᵥ (v ∘ takeLast)) := by
  let e := lastSliceEquiv N (k+1)
  have h := Matrix.submatrix_mulVec_equiv (inclusionMatrix (N+1) (k+1)).transpose
    (v ∘ e) (lastSliceEquiv N k) e
  rw [show (v ∘ e) ∘ e.symm = v by ext x; simp, last_down_blocks,
    Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add] at h
  exact h.symm

private theorem last_harmonic_iff (n k : ℕ) (v : SubsetOfSize (n+1+1) (k+1+1) → ℝ) :
    v ∈ harmonicSlice (n+1) (k+1) ↔
      (inclusionMatrix (n+1) (k+1)).transpose *ᵥ (v ∘ omitLast) + v ∘ takeLast = 0 ∧
      (v ∘ takeLast) ∈ harmonicSlice n k := by
  let e := lastSliceEquiv (n+1) k
  change (inclusionMatrix (n+1+1) (k+1)).transpose *ᵥ v = 0 ↔
    (inclusionMatrix (n+1) (k+1)).transpose *ᵥ (v ∘ omitLast) + v ∘ takeLast = 0 ∧
      (inclusionMatrix (n+1) k).transpose *ᵥ (v ∘ takeLast) = 0
  have split := last_down_mulVec (n+1) k v
  constructor
  · intro hv
    rw [hv] at split
    constructor
    · funext x
      exact (congrFun split (.inl x)).symm
    · funext x
      exact (congrFun split (.inr x)).symm
  · rintro ⟨ha,hb⟩
    rw [ha,hb] at split
    funext x
    obtain ⟨z,rfl⟩ := e.surjective x
    cases z with
    | inl y => exact congrFun split (.inl y)
    | inr y => exact congrFun split (.inr y)

private noncomputable def splitKernelCoordinates {F U L : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup L] [Module ℝ L]
    (e : F ≃ₗ[ℝ] U × L) (d : U →ₗ[ℝ] L) (p : Submodule ℝ L)
    (s : Submodule ℝ F) (r : L →ₗ[ℝ] U) (hr : ∀ y, d (r y) = y)
    (hs : ∀ v, v ∈ s ↔ d (e v).1 + (e v).2 = 0 ∧ (e v).2 ∈ p) :
    s ≃ₗ[ℝ] (LinearMap.ker d) × p := by
  let a := ((LinearMap.fst ℝ U L).comp e.toLinearMap).comp s.subtype
  let b := ((LinearMap.snd ℝ U L).comp e.toLinearMap).comp s.subtype
  let f : s →ₗ[ℝ] (LinearMap.ker d) × p :=
    ((a+r.comp b).codRestrict (LinearMap.ker d) (fun v => by
      change d ((e v.val).1 + r (e v.val).2) = 0
      rw [map_add, hr]
      exact ((hs _).mp v.property).1)).prod
      (b.codRestrict p (fun v => ((hs _).mp v.property).2))
  apply LinearEquiv.ofBijective f
  constructor
  · intro v w he
    have hb : (e v.val).2 = (e w.val).2 := congrArg (fun z => z.2.val) he
    have ha : (e v.val).1 + r (e v.val).2 = (e w.val).1 + r (e w.val).2 :=
      congrArg (fun z => z.1.val) he
    rw [hb] at ha
    exact Subtype.ext (e.injective (Prod.ext (add_right_cancel ha) hb))
  · rintro ⟨x,y⟩
    let v := e.symm (x.val-r y.val, y.val)
    have hv : e v = (x.val-r y.val, y.val) := e.apply_symm_apply _
    have hin : v ∈ s := by
      apply (hs _).mpr
      rw [hv]
      constructor
      · have hx : d x.val = 0 := x.property
        simp only [map_sub, hx, hr, zero_sub, neg_add_cancel]
      · exact y.property
    refine ⟨⟨v,hin⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (e v).1 + r (e v).2 = x.val
      rw [hv]
      exact sub_add_cancel _ _
    · exact congrArg Prod.snd hv

/-- For degree at least two, successive harmonic spaces branch by deleting
the largest label from either row. The splitting uses a right inverse of the
old down operator, constructed from its positive definite Gram matrix. -/
noncomputable def harmonicLastBranch (n k : ℕ) (hk : 2*(k+2) ≤ n+2) :
    harmonicSlice (n+1) (k+1) ≃ₗ[ℝ] harmonicSlice n (k+1) × harmonicSlice n k := by
  let e := (LinearEquiv.funCongrLeft ℝ ℝ (lastSliceEquiv (n+1) (k+1))).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  let u := (inclusionMatrix (n+1) (k+1)).mulVecLin
  let d := (inclusionMatrix (n+1) (k+1)).transpose.mulVecLin
  have inj : Function.Injective (d.comp u) := by
    change Function.Injective ((inclusionMatrix (n+1) (k+1)).transpose.mulVecLin.comp
      (inclusionMatrix (n+1) (k+1)).mulVecLin)
    rw [← Matrix.mulVecLin_mul]
    exact Matrix.mulVec_injective_iff_isUnit.mpr (slice_gram_posDef _ _ (by omega)).isUnit
  let g := LinearEquiv.ofBijective (d.comp u) ⟨inj,LinearMap.surjective_of_injective inj⟩
  let r := u.comp g.symm.toLinearMap
  exact splitKernelCoordinates e d (harmonicSlice n k) (harmonicSlice (n+1) (k+1)) r
    (fun y => g.apply_symm_apply y) (last_harmonic_iff n k)

/-- The four coordinates are ordered 00, 10, 01, 11, where the two bits mark
membership of the two largest labels. -/
def swapLastBits (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 0, v 2, v 1, v 3]

private theorem lastSwap_old {n : ℕ} (i : Fin n) :
    adjacentSwap (Fin.last n) i.castSucc.castSucc = i.castSucc.castSucc := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro h
  · have hh := congrArg Fin.val h
    change i.val = n at hh
    omega
  · have hh := congrArg Fin.val h
    change i.val = n+1 at hh
    omega

private theorem lastSwap_map_old {n : ℕ} (s : Finset (Fin n)) :
    ((s.map Fin.castSuccEmb).map Fin.castSuccEmb).image (adjacentSwap (Fin.last n)) =
      (s.map Fin.castSuccEmb).map Fin.castSuccEmb := by
  simp only [Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr fun i _ => lastSwap_old i

private theorem lastSwap_mixed_fwd {n k : ℕ} (s : SubsetOfSize n k) :
    subsetMove (Fin.last n) (omitLast (takeLast s)) = takeLast (omitLast s) := by
  apply Subtype.ext
  change ((insert (Fin.last n) (s.val.map Fin.castSuccEmb)).map Fin.castSuccEmb).image _ =
    insert (Fin.last (n+1)) ((s.val.map Fin.castSuccEmb).map Fin.castSuccEmb)
  rw [Finset.map_insert, Finset.image_insert, lastSwap_map_old]
  congr 1
  exact Equiv.swap_apply_left _ _

private theorem lastSwap_mixed_bwd {n k : ℕ} (s : SubsetOfSize n k) :
    subsetMove (Fin.last n) (takeLast (omitLast s)) = omitLast (takeLast s) := by
  apply Subtype.ext
  change (insert (Fin.last (n+1)) ((s.val.map Fin.castSuccEmb).map Fin.castSuccEmb)).image
      (adjacentSwap (Fin.last n)) =
    (insert (Fin.last n) (s.val.map Fin.castSuccEmb)).map Fin.castSuccEmb
  rw [Finset.image_insert, Finset.map_insert, lastSwap_map_old]
  congr 1
  exact Equiv.swap_apply_right _ _

/-- Read a function on a fixed slice in its four last-bit sectors. The old
subset has one fewer label for each selected bit. -/
def lastBitsCoordinates {n k : ℕ} (f : SubsetOfSize (n+2) (k+2) → ℝ)
    (s : SubsetOfSize n (k+2)) (t : SubsetOfSize n (k+1)) (z : SubsetOfSize n k) :
    Fin 4 → ℝ :=
  ![f (omitLast (omitLast s)), f (omitLast (takeLast t)),
    f (takeLast (omitLast t)), f (takeLast (takeLast z))]

/-- The last adjacent exchange of the registered graph really is the swap of
the middle two coordinates, including the two fixed sectors. -/
theorem lastBitsCoordinates_adjacentSwap {n k : ℕ} (f : SubsetOfSize (n+2) (k+2) → ℝ)
    (s : SubsetOfSize n (k+2)) (t : SubsetOfSize n (k+1)) (z : SubsetOfSize n k) :
    lastBitsCoordinates (f ∘ subsetMove (Fin.last n)) s t z =
      swapLastBits (lastBitsCoordinates f s t z) := by
  have h₀ : subsetMove (Fin.last n) (omitLast (omitLast s)) = omitLast (omitLast s) :=
    Subtype.ext (lastSwap_map_old s.val)
  have h₃ : subsetMove (Fin.last n) (takeLast (takeLast z)) = takeLast (takeLast z) := by
    apply Subtype.ext
    change (insert (Fin.last (n+1))
      ((insert (Fin.last n) (z.val.map Fin.castSuccEmb)).map Fin.castSuccEmb)).image
        (adjacentSwap (Fin.last n)) =
      insert (Fin.last (n+1)) ((insert (Fin.last n) (z.val.map Fin.castSuccEmb)).map Fin.castSuccEmb)
    rw [Finset.map_insert, Finset.image_insert, Finset.image_insert, lastSwap_map_old]
    have h₁ : adjacentSwap (Fin.last n) ((Fin.last n).castSucc) = Fin.last (n+1) :=
      Equiv.swap_apply_left _ _
    have h₂ : adjacentSwap (Fin.last n) (Fin.last (n+1)) = (Fin.last n).castSucc :=
      Equiv.swap_apply_right _ _
    rw [h₂, Fin.castSuccEmb_apply, h₁, Finset.insert_comm]
  funext i
  fin_cases i <;> simp [lastBitsCoordinates,swapLastBits,h₀,h₃,lastSwap_mixed_fwd,lastSwap_mixed_bwd]

private theorem swapLastBits_smul (c : ℝ) (v : Fin 4 → ℝ) :
    swapLastBits (c • v) = c • swapLastBits v := by
  funext i
  fin_cases i <;> rfl

theorem swapLastBits_fixed (v : Fin 4 → ℝ) (h : v 1 = v 2) : swapLastBits v = v := by
  funext i
  fin_cases i <;> simp [swapLastBits, h]

/-- Top then bottom and bottom then top in two successive branchings. Here
`d=N-2j`, `x` is an old harmonic coordinate and `u` an old up-operator coordinate. -/
noncomputable def mixedTopBottom (d u x : ℝ) : Fin 4 → ℝ :=
  ![-u/(d+1), -x/(d+1), x, 0]

noncomputable def mixedBottomTop (d u x : ℝ) : Fin 4 → ℝ :=
  ![-u/d, x, 0, 0]

private theorem mixed_swap_rational {d : ℝ} (hd : 0 < d) (u x : ℝ) :
    swapLastBits (mixedTopBottom d u x) =
      (-(d+1)⁻¹) • mixedTopBottom d u x +
        (1-(d+1)⁻¹^2) • mixedBottomTop d u x ∧
    swapLastBits (mixedBottomTop d u x) =
      mixedTopBottom d u x + (d+1)⁻¹ • mixedBottomTop d u x := by
  have h₁ : d ≠ 0 := ne_of_gt hd
  have h₂ : d+1 ≠ 0 := by linarith
  constructor <;> funext i <;> fin_cases i <;>
    simp [swapLastBits,mixedTopBottom,mixedBottomTop] <;>
    field_simp [h₁,h₂] <;> ring

private theorem branch_sqrt_sq {d : ℝ} (hd : 0 < d) :
    (Real.sqrt (1-(d+1)⁻¹^2))^2 = 1-(d+1)⁻¹^2 := by
  apply Real.sq_sqrt
  have h₂ : d+1 ≠ 0 := by linarith
  have h : 1-(d+1)⁻¹^2 = d*(d+2)/(d+1)^2 := by field_simp [h₂]; ring
  rw [h]
  positivity

/-- After giving the two mixed basis vectors the same norm, swapping the two
last labels gives the Young orthogonal matrix with content gaps ±(d+1). -/
theorem mixed_swap_orthogonal {d : ℝ} (hd : 0 < d) (u x : ℝ) :
    let b := Real.sqrt (1-(d+1)⁻¹^2)
    let v := mixedTopBottom d u x
    let w := b • mixedBottomTop d u x
    swapLastBits v = (-(d+1)⁻¹) • v + b • w ∧
      swapLastBits w = b • v + (d+1)⁻¹ • w := by
  dsimp only
  obtain ⟨hv,hw⟩ := mixed_swap_rational hd u x
  constructor
  · rw [smul_smul, ← sq, branch_sqrt_sq hd]
    exact hv
  · rw [swapLastBits_smul, hw, smul_add, smul_smul, smul_smul,
      mul_comm (Real.sqrt _) ((d+1)⁻¹)]

/-- At the balanced boundary only the top-bottom mixed branch survives. -/
theorem mixed_swap_balanced (x : ℝ) :
    swapLastBits (mixedTopBottom 0 0 x) = -mixedTopBottom 0 0 x := by
  funext i
  fin_cases i <;> simp [swapLastBits,mixedTopBottom]

/-- The scale in the orthogonal matrix agrees with the two squared norm
multipliers from bottom branching, (d+2)/(d+1) and (d+1)/d. -/
theorem mixed_norm_ratio {d : ℝ} (hd : 0 < d) :
    (Real.sqrt (1-(d+1)⁻¹^2))^2 * ((d+1)/d) = (d+2)/(d+1) := by
  rw [branch_sqrt_sq hd]
  have h₂ : d+1 ≠ 0 := by linarith
  field_simp [ne_of_gt hd,h₂]
  ring

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Module Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas

def oneLabel {n : ℕ} (x : Fin (n+1)) : SubsetOfSize (n+1) 1 :=
  ⟨{x}, Finset.card_singleton _⟩

def beforePivot {n : ℕ} (b : Fin n) (a : Fin (b.val+1)) : Fin (n+1) :=
  ⟨a.val, by have := a.isLt; have := b.isLt; omega⟩

private theorem before_lt_pivot {n : ℕ} (b : Fin n) (a : Fin (b.val+1)) :
    beforePivot b a < b.succ := a.isLt

def singleColumn {n : ℕ} (b : Fin n) (a : Fin (b.val+1)) :
    Fin 1 × Bool ↪ Fin (n+1) where
  toFun z := if z.2 then beforePivot b a else b.succ
  inj' := by
    rintro ⟨i, c⟩ ⟨j, d⟩ he
    have hi : i = j := Subsingleton.elim _ _
    subst j
    cases c <;> cases d
    · rfl
    · exact ((before_lt_pivot b a).ne' he).elim
    · exact ((before_lt_pivot b a).ne he).elim
    · rfl

/-- The degree-one harmonic vector whose pivot is the birth label b+1. It
has value b+1 on the pivot, −1 on each earlier singleton, and zero above it. -/
noncomputable def firstHarmonicVector {n : ℕ} (b : Fin n) : harmonicSlice n 0 :=
  ⟨∑ a : Fin (b.val+1), columnVector (singleColumn b a), by
    apply Submodule.sum_mem
    exact fun _ _ => columnVector_mem_harmonic _⟩

theorem singleColumn_read {n : ℕ} (b : Fin n) (a : Fin (b.val+1)) (x : Fin (n+1)) :
    columnVector (singleColumn b a) (oneLabel x) =
      (if b.succ = x then (1 : ℝ) else 0) - (if beforePivot b a = x then 1 else 0) := by
  simp [columnVector, singleColumn, oneLabel]
  rfl

theorem firstHarmonicVector_pivot {n : ℕ} (b : Fin n) :
    (firstHarmonicVector b).val (oneLabel b.succ) = (b.val+1 : ℕ) := by
  change (∑ a : Fin (b.val+1), columnVector (singleColumn b a)) (oneLabel b.succ) = _
  simp [Finset.sum_apply, singleColumn_read, fun a => (before_lt_pivot b a).ne]

theorem firstHarmonicVector_above {n : ℕ} (b : Fin n) (x : Fin (n+1)) (h : b.succ < x) :
    (firstHarmonicVector b).val (oneLabel x) = 0 := by
  change (∑ a : Fin (b.val+1), columnVector (singleColumn b a)) (oneLabel x) = _
  simp [Finset.sum_apply, singleColumn_read, h.ne, fun a => (lt_trans (before_lt_pivot b a) h).ne]

private theorem independent_firstHarmonicVector (n : ℕ) :
    LinearIndependent ℝ (firstHarmonicVector (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hzero i
  by_contra hgi
  let support := univ.filter (fun b : Fin n => g b ≠ 0)
  have hne : support.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hgi⟩⟩
  let b := support.max' hne
  have gb : g b ≠ 0 := (mem_filter.mp (support.max'_mem hne)).2
  let ev : harmonicSlice n 0 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (oneLabel b.succ)).comp (harmonicSlice n 0).subtype
  have he := congrArg ev hzero
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
  rw [Finset.sum_eq_single b] at he
  · have hp : ev (firstHarmonicVector b) = ((b.val+1 : ℕ) : ℝ) := firstHarmonicVector_pivot b
    rw [hp] at he
    exact (mul_ne_zero gb (by positivity)) he
  · intro c _ hcb
    by_cases hgc : g c = 0
    · simp [hgc]
    · have hc : c ≤ b := support.le_max' c (mem_filter.mpr ⟨mem_univ _,hgc⟩)
      have hv : ev (firstHarmonicVector c) = 0 :=
        firstHarmonicVector_above _ _ (Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne hc hcb))
      simp [hv]
  · simp

noncomputable def firstHarmonicBasis (n : ℕ) : Basis (Fin n) ℝ (harmonicSlice n 0) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (independent_firstHarmonicVector n) (by
    rw [harmonicSlice_finrank n 0 (by omega)]
    simp)

/-- Recursive paths for the degree j=k+1 harmonic space of N=n+1 labels.
In degree one the index records the unique lower step. In higher degree the
two sum branches record whether the largest label belongs to the top or bottom row. -/
def HarmonicPaths : ℕ → ℕ → Type
  | n, 0 => Fin n
  | 0, _+1 => Empty
  | n+1, k+1 => if 2*(k+2) ≤ n+2 then
      HarmonicPaths n (k+1) ⊕ HarmonicPaths n k else Empty

theorem harmonicPaths_first (n : ℕ) : HarmonicPaths n 0 = Fin n := by
  cases n <;> simp [HarmonicPaths]

private theorem above_middle_subsingleton (n k : ℕ) (h : 2*(k+1) = n+2) :
    Subsingleton (harmonicSlice n k) := by
  have hd := harmonicSlice_finrank n k (by omega)
  have he := Nat.choose_symm (show k ≤ n+1 by omega)
  have hs : n+1-k = k+1 := by omega
  rw [hs] at he
  rw [he, Nat.sub_self] at hd
  exact (Module.finrank_eq_zero_iff_of_free ℝ (harmonicSlice n k)).mp hd

/-- A basis of the actual kernel, obtained by lifting the preceding bases
along the largest-label branching isomorphism. The additional half-step in
the bound covers the zero-dimensional old summand in a balanced partition. -/
noncomputable def recursiveHarmonicBasis :
    ∀ (n k : ℕ), 2*(k+1) ≤ n+2 → Basis (HarmonicPaths n k) ℝ (harmonicSlice n k)
  | n, 0, _ => (firstHarmonicBasis n).reindex (Equiv.cast (harmonicPaths_first n).symm)
  | 0, k+1, h => False.elim (by omega)
  | n+1, k+1, h => by
    by_cases legal : 2*(k+2) ≤ n+2
    · let oldTop := recursiveHarmonicBasis n (k+1) (by omega)
      let oldBottom := recursiveHarmonicBasis n k (by omega)
      have hit : HarmonicPaths (n+1) (k+1) = (HarmonicPaths n (k+1) ⊕ HarmonicPaths n k) := by
        simp only [HarmonicPaths, if_pos legal]
      exact ((oldTop.prod oldBottom).map (harmonicLastBranch n k legal).symm).reindex (Equiv.cast hit.symm)
    · have hz : 2*((k+1)+1) = (n+1)+2 := by omega
      letI : Subsingleton (harmonicSlice (n+1) (k+1)) := above_middle_subsingleton _ _ hz
      have hit : HarmonicPaths (n+1) (k+1) = Empty := by simp only [HarmonicPaths, if_neg legal]
      letI : IsEmpty (HarmonicPaths (n+1) (k+1)) := ⟨fun x => (Equiv.cast hit x).elim⟩
      exact Basis.empty _
termination_by n k _ => n

theorem prefix_all {N m : ℕ} (s : Finset (Fin N)) (h : N ≤ m) :
    prefixCount s m = s.card := by
  rw [prefixCount, filter_true_of_mem (fun x _ => lt_of_lt_of_le x.isLt h)]

theorem ballot_bound {N j : ℕ} (p : TwoRowPath N j) : 2*j ≤ N := by
  have h := p.property N
  rw [prefix_all _ le_rfl, prefix_all _ le_rfl, card_compl, Fintype.card_fin, p.val.property] at h
  have hle : j ≤ N := by simpa only [p.val.property, Fintype.card_fin] using card_le_univ p.val.val
  omega

private theorem ballot_upto {N : ℕ} (s : Finset (Fin N)) :
    Ballot s ↔ ∀ m, m ≤ N → prefixCount s m ≤ prefixCount sᶜ m := by
  refine ⟨fun h m _ => h m, fun h m => ?_⟩
  by_cases hm : m ≤ N
  · exact h m hm
  · have ha := h N le_rfl
    rwa [prefix_all s le_rfl, prefix_all sᶜ le_rfl, ← prefix_all s (le_of_not_ge hm),
      ← prefix_all sᶜ (le_of_not_ge hm)] at ha

def appendTopSet {N : ℕ} (s : Finset (Fin N)) := s.map Fin.castSuccEmb
def appendBottomSet {N : ℕ} (s : Finset (Fin N)) := insert (Fin.last N) (appendTopSet s)

theorem top_prefix {N : ℕ} (s : Finset (Fin N)) (m : ℕ) :
    prefixCount (appendTopSet s) m = prefixCount s m := by
  simp only [prefixCount, appendTopSet, filter_map, card_map]
  rfl

theorem not_last_top {N : ℕ} (s : Finset (Fin N)) : Fin.last N ∉ appendTopSet s := by
  intro hx
  obtain ⟨x,_,he⟩ := mem_map.mp hx
  exact Fin.castSucc_ne_last x he

theorem bottom_prefix {N : ℕ} (s : Finset (Fin N)) {m : ℕ} (hm : m ≤ N) :
    prefixCount (appendBottomSet s) m = prefixCount s m := by
  rw [← top_prefix s m]
  unfold prefixCount
  congr 1
  ext x
  simp only [appendBottomSet, mem_filter, mem_insert]
  constructor
  · rintro ⟨he|hx,ht⟩
    · subst x
      change N < m at ht
      omega
    · exact ⟨hx,ht⟩
  · exact fun ⟨hx,ht⟩ => ⟨Or.inr hx,ht⟩

theorem complement_top {N : ℕ} (s : Finset (Fin N)) :
    (appendTopSet s)ᶜ = appendBottomSet sᶜ := by
  ext x
  refine Fin.lastCases ?_ (fun a => ?_) x
  · simp [appendBottomSet, not_last_top]
  · have mem (u : Finset (Fin N)) : a.castSucc ∈ appendTopSet u ↔ a ∈ u :=
      Finset.mem_map' Fin.castSuccEmb
    simp only [mem_compl, appendBottomSet, mem_insert, Fin.castSucc_ne_last, false_or, mem]

theorem complement_bottom {N : ℕ} (s : Finset (Fin N)) :
    (appendBottomSet s)ᶜ = appendTopSet sᶜ := by
  have h := congrArg (fun u : Finset (Fin (N+1)) => uᶜ) (complement_top sᶜ)
  simpa only [compl_compl] using h.symm

theorem ballot_top {N : ℕ} (s : Finset (Fin N)) :
    Ballot (appendTopSet s) ↔ Ballot s := by
  constructor
  · intro h
    apply (ballot_upto s).mpr
    intro m hm
    simpa only [top_prefix, complement_top, bottom_prefix _ hm] using h m
  · intro h
    apply (ballot_upto _).mpr
    intro m hm
    by_cases hl : m ≤ N
    · simpa only [top_prefix, complement_top, bottom_prefix _ hl] using h m
    · have he : m = N+1 := by omega
      subst m
      rw [prefix_all _ le_rfl, prefix_all _ le_rfl, complement_top, appendBottomSet,
        card_insert_of_notMem (not_last_top _)]
      have hh := h N
      rw [prefix_all _ le_rfl, prefix_all _ le_rfl] at hh
      simpa only [appendTopSet, card_map] using Nat.le_succ_of_le hh

theorem ballot_bottom {N j : ℕ} (h : 2*(j+1) ≤ N+1) (s : SubsetOfSize N j) :
    Ballot (appendBottomSet s.val) ↔ Ballot s.val := by
  constructor
  · intro hs
    apply (ballot_upto _).mpr
    intro m hm
    simpa only [bottom_prefix _ hm, complement_bottom, top_prefix] using hs m
  · intro hs
    apply (ballot_upto _).mpr
    intro m hm
    by_cases hl : m ≤ N
    · simpa only [bottom_prefix _ hl, complement_bottom, top_prefix] using hs m
    · obtain rfl : m = N+1 := by omega
      rw [prefix_all _ le_rfl, prefix_all _ le_rfl, complement_bottom, appendBottomSet,
        card_insert_of_notMem (not_last_top _)]
      simp only [appendTopSet,card_map,card_compl,Fintype.card_fin,s.property]
      omega

/-- The two branches of the ballot path are exactly the two branches of the
actual subset bijection used to split the harmonic space. -/
noncomputable def lastBallotEquiv (N j : ℕ) (h : 2*(j+1) ≤ N+1) :
    TwoRowPath N (j+1) ⊕ TwoRowPath N j ≃ TwoRowPath (N+1) (j+1) := by
  let e := lastSliceEquiv N j
  let f : TwoRowPath N (j+1) ⊕ TwoRowPath N j → TwoRowPath (N+1) (j+1)
    | .inl p => ⟨e (.inl p.val), (ballot_top _).mpr p.property⟩
    | .inr p => ⟨e (.inr p.val), (ballot_bottom h _).mpr p.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro (p|p) (q|q) he <;> have he' := e.injective (congrArg Subtype.val he)
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he'))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he'))
  · intro p
    obtain ⟨t, ht⟩ := e.surjective p.val
    have hp : Ballot (e t).val := ht ▸ p.property
    cases t with
    | inl s => exact ⟨.inl ⟨s,(ballot_top _).mp hp⟩,Subtype.ext ht⟩
    | inr s => exact ⟨.inr ⟨s,(ballot_bottom h _).mp hp⟩,Subtype.ext ht⟩

private theorem ballot_singleton {n : ℕ} (x : Fin (n+1)) :
    Ballot {x} ↔ x ≠ 0 := by
  constructor
  · rintro hp rfl
    have h := hp 1
    have emp : (({0} : Finset (Fin (n+1)))ᶜ.filter (fun y => y.val < 1)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hn,ht⟩ := mem_filter.mp hy
      have hz : y = 0 := Fin.ext (by change y.val = 0; omega)
      simpa [hz] using hn
    change (({0} : Finset (Fin (n+1))).filter (fun y => y.val < 1)).card ≤
      (({0} : Finset (Fin (n+1)))ᶜ.filter (fun y => y.val < 1)).card at h
    rw [emp, filter_singleton] at h
    norm_num at h
  · intro hn m
    by_cases hx : x.val < m
    · have hm : (0 : Fin (n+1)).val < m := by change 0 < m; omega
      have hz : (0 : Fin (n+1)) ∈ ({x} : Finset _)ᶜ.filter (fun y => y.val < m) :=
        mem_filter.mpr ⟨mem_compl.mpr (by simpa using Ne.symm hn),hm⟩
      change (({x} : Finset _).filter _).card ≤ _
      rw [filter_singleton, if_pos hx, card_singleton]
      exact card_pos.mpr ⟨_,hz⟩
    · change (({x} : Finset _).filter _).card ≤ _
      rw [filter_singleton, if_neg hx, card_empty]
      exact Nat.zero_le _

noncomputable def degreeOnePath (n : ℕ) : Fin n ≃ TwoRowPath (n+1) 1 := by
  let f (i : Fin n) : TwoRowPath (n+1) 1 :=
    ⟨oneLabel i.succ, (ballot_singleton _).mpr (Fin.succ_ne_zero _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i t he
    have hs : ({i.succ} : Finset _) = {t.succ} := congrArg (fun z => z.val.val) he
    exact Fin.succ_injective _ (Finset.singleton_inj.mp hs)
  · intro p
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp p.val.property
    have hp := p.property
    rw [hx] at hp
    have hn := (ballot_singleton _).mp hp
    refine ⟨x.pred hn,Subtype.ext (Subtype.ext ?_)⟩
    change {(x.pred hn).succ} = _
    rw [Fin.succ_pred, hx]

/-- Decode each recursively constructed basis index as its actual set of
lower-row labels, preserving the choice at the largest label. -/
noncomputable def harmonicPathsToBallot : ∀ n k : ℕ, HarmonicPaths n k ≃ TwoRowPath (n+1) (k+1)
  | n, 0 => (Equiv.cast (harmonicPaths_first n)).trans (degreeOnePath n)
  | 0, k+1 => by
    letI : IsEmpty (TwoRowPath (0+1) ((k+1)+1)) := ⟨fun p => by have := ballot_bound p; omega⟩
    letI : IsEmpty (HarmonicPaths 0 (k+1)) := by simp only [HarmonicPaths]; infer_instance
    exact Equiv.equivOfIsEmpty _ _
  | n+1, k+1 => by
    by_cases h : 2*(k+2) ≤ n+2
    · have hit : HarmonicPaths (n+1) (k+1) = (HarmonicPaths n (k+1) ⊕ HarmonicPaths n k) := by
        simp only [HarmonicPaths, if_pos h]
      exact (Equiv.cast hit).trans (((harmonicPathsToBallot n (k+1)).sumCongr
        (harmonicPathsToBallot n k)).trans (lastBallotEquiv (n+1) (k+1) h))
    · have hit : HarmonicPaths (n+1) (k+1) = Empty := by simp only [HarmonicPaths, if_neg h]
      letI : IsEmpty (HarmonicPaths (n+1) (k+1)) := ⟨fun x => (Equiv.cast hit x).elim⟩
      letI : IsEmpty (TwoRowPath ((n+1)+1) ((k+1)+1)) := ⟨fun p => h (ballot_bound p)⟩
      exact Equiv.equivOfIsEmpty _ _
termination_by n k => n

/-- A recursive basis of the actual harmonic subspace indexed by the official
two-row standard tableaux, with the exact last-label paths on both sides. -/
noncomputable def tableauHarmonicBasis (n k : ℕ) (h : 2*(k+1) ≤ n+1) :
    Basis (Tableau (twoRow (n+1) (k+1))) ℝ (harmonicSlice n k) :=
  (recursiveHarmonicBasis n k (by omega)).reindex
    ((harmonicPathsToBallot n k).trans (twoRowPathEquiv h).symm)

def harmonicSquareNorm {n k : ℕ} (v : harmonicSlice n k) : ℝ :=
  ∑ s, (v.val s)^2

private theorem harmonicSquareNorm_pos {n k : ℕ} (v : harmonicSlice n k) (h : v ≠ 0) :
    0 < harmonicSquareNorm v := by
  have exists_coordinate : ∃ s, v.val s ≠ 0 := by
    by_contra! hz
    exact h (Subtype.ext (funext hz))
  obtain ⟨s,hs⟩ := exists_coordinate
  exact Finset.sum_pos' (fun i _ => sq_nonneg (v.val i)) ⟨s,mem_univ _,sq_pos_of_ne_zero hs⟩

/-- Normalize with counting measure on subsets. The positive scale preserves
the signs of the two mixed branches. -/
noncomputable def normalizedTableauHarmonicBasis (n k : ℕ) (h : 2*(k+1) ≤ n+1) :
    Basis (Tableau (twoRow (n+1) (k+1))) ℝ (harmonicSlice n k) := by
  let b := tableauHarmonicBasis n k h
  exact b.unitsSMul fun T => Units.mk0 (Real.sqrt (harmonicSquareNorm (b T)))⁻¹
    (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (harmonicSquareNorm_pos _ (b.ne_zero T)))))

theorem normalizedTableauHarmonicBasis_apply (n k : ℕ) (h : 2*(k+1) ≤ n+1)
    (T : Tableau (twoRow (n+1) (k+1))) :
    normalizedTableauHarmonicBasis n k h T =
      (Real.sqrt (harmonicSquareNorm (tableauHarmonicBasis n k h T)))⁻¹ • tableauHarmonicBasis n k h T := by
  rw [normalizedTableauHarmonicBasis, Basis.unitsSMul_apply]
  rfl

theorem normalizedTableauHarmonicBasis_squareNorm (n k : ℕ) (h : 2*(k+1) ≤ n+1)
    (T : Tableau (twoRow (n+1) (k+1))) :
    harmonicSquareNorm (normalizedTableauHarmonicBasis n k h T) = 1 := by
  let v := tableauHarmonicBasis n k h T
  have hp : 0 < harmonicSquareNorm v := harmonicSquareNorm_pos _ ((tableauHarmonicBasis n k h).ne_zero T)
  rw [normalizedTableauHarmonicBasis_apply]
  change (∑ s, ((Real.sqrt (harmonicSquareNorm v))⁻¹ * v.val s)^2) = 1
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  change (Real.sqrt (harmonicSquareNorm v))⁻¹^2 * harmonicSquareNorm v = 1
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-- On a harmonic vector the Gram matrix acts by the prefix balance. This
identifies the right inverse used by harmonicLastBranch with the explicit
division by N−2j on each old harmonic summand. -/
theorem harmonic_gram_action (n k : ℕ) (h : 2*(k+1) < n+1) (v : harmonicSlice n k) :
    (inclusionMatrix (n+1) (k+1)).transpose *ᵥ
      (inclusionMatrix (n+1) (k+1) *ᵥ v.val) =
      ((n+1-2*(k+1) : ℕ) : ℝ) • v.val := by
  have hv : (inclusionMatrix (n+1) k).transpose *ᵥ v.val = 0 := v.property
  rw [Matrix.mulVec_mulVec,slice_gram_commutator _ _ h,Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero,add_zero]
  funext s
  simp [Matrix.mulVec_diagonal]

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Finset
open scoped Classical

namespace SpanningTreeFormulas

/-- Append a label in the first row of a two-row tableau. -/
def ballotAppendTop {N j} (p : TwoRowPath N j) : TwoRowPath (N+1) j :=
  ⟨⟨appendTopSet p.val.val, (Finset.card_map _).trans p.val.property⟩, (ballot_top _).mpr p.property⟩

/-- Append a label in the second row whenever the longer path is admissible. -/
def ballotAppendBottom {N j} (h : 2*(j+1) ≤ N+1) (p : TwoRowPath N j) : TwoRowPath (N+1) (j+1) :=
  ⟨⟨appendBottomSet p.val.val, by
    rw [appendBottomSet, Finset.card_insert_of_notMem (not_last_top _)]
    simp [appendTopSet,p.val.property]⟩, (ballot_bottom h p.val).mpr p.property⟩

theorem lastBallotEquiv_top {N j} (h : 2*(j+1) ≤ N+1) (p : TwoRowPath N (j+1)) :
    lastBallotEquiv N j h (.inl p) = ballotAppendTop p := rfl

theorem lastBallotEquiv_bottom {N j} (h : 2*(j+1) ≤ N+1) (p : TwoRowPath N j) :
    lastBallotEquiv N j h (.inr p) = ballotAppendBottom h p := rfl

noncomputable def ballotGenerator {n j} (h : 2*j ≤ n+1) (i : Fin n) :
    Matrix (TwoRowPath (n+1) j) (TwoRowPath (n+1) j) ℝ :=
  fun u t => generator _ i ((twoRowPathEquiv h).symm u) ((twoRowPathEquiv h).symm t)

private def gap {n} (s : Finset (Fin (n+1))) (i : Fin n) : ℤ :=
  let g : ℤ := (prefixCount sᶜ i.val : ℤ) - (prefixCount s i.val : ℤ) + 1
  if i.castSucc ∈ s then (if i.succ ∈ s then 1 else g) else (if i.succ ∈ s then -g else 1)

private noncomputable def entry {n} (i : Fin n) (u s : Finset (Fin (n+1))) : ℝ :=
  if u = s then (gap s i : ℝ)⁻¹ else if u = s.image (adjacentSwap i) then
    Real.sqrt (1 - ((gap s i : ℝ)⁻¹)^2) else 0

private theorem path_entry {n j} (h : 2*j ≤ n+1) (i : Fin n) (u t : TwoRowPath (n+1) j) :
    ballotGenerator h i u t = entry i u.val.val t.val.val := by
  let e := twoRowPathEquiv h
  have labels (p : TwoRowPath (n+1) j) : (lowerLabels h (e.symm p)).val = p.val.val :=
    congrArg (fun q : TwoRowPath (n+1) j => q.val.val) (e.apply_symm_apply p)
  have eq : e.symm u = e.symm t ↔ u.val.val = t.val.val :=
    ⟨fun he => congrArg (fun q : TwoRowPath (n+1) j => q.val.val) (e.symm.injective he),
     fun he => congrArg e.symm (Subtype.ext (Subtype.ext he))⟩
  simpa only [ballotGenerator,entry,gap,labels,eq] using twoRow_generator_entry h i (e.symm u) (e.symm t)

private def extend {N} (bottom : Bool) (s : Finset (Fin N)) : Finset (Fin (N+1)) :=
  if bottom then appendBottomSet s else appendTopSet s

private theorem extend_cast {N} (b : Bool) (s : Finset (Fin N)) (x : Fin N) :
    x.castSucc ∈ extend b s ↔ x ∈ s := by
  have mem : x.castSucc ∈ appendTopSet s ↔ x ∈ s := Finset.mem_map' Fin.castSuccEmb
  cases b <;> simp [extend,appendBottomSet,Fin.castSucc_ne_last,mem]

private theorem extend_last {N} (b : Bool) (s : Finset (Fin N)) :
    Fin.last N ∈ extend b s ↔ b = true := by cases b <;> simp [extend,appendBottomSet,not_last_top]

private theorem extend_eq {N} {a b : Bool} {u s : Finset (Fin N)} :
    extend a u = extend b s ↔ a = b ∧ u = s := by
  constructor
  · intro h
    have last : (a = true) ↔ (b = true) := by rw [← extend_last a u, h, extend_last]
    refine ⟨by cases a <;> cases b <;> simp_all, ?_⟩
    ext x
    rw [← extend_cast a u x, h, extend_cast]
  · rintro ⟨rfl,rfl⟩; rfl

private theorem extend_prefix {N} (b : Bool) (s : Finset (Fin N)) {m : ℕ} (hm : m ≤ N) :
    prefixCount (extend b s) m = prefixCount s m := by
  cases b <;> simp [extend,top_prefix,bottom_prefix _ hm]

private theorem extend_compl {N} (b : Bool) (s : Finset (Fin N)) :
    (extend b s)ᶜ = extend (!b) sᶜ := by cases b <;> simp [extend,complement_top,complement_bottom]

private theorem mem_image_swap {n} (s : Finset (Fin (n+1))) (i : Fin n) (x : Fin (n+1)) :
    x ∈ s.image (adjacentSwap i) ↔ adjacentSwap i x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa only [adjacentSwap,Equiv.swap_apply_self] using hy
  · exact fun hx => Finset.mem_image.mpr ⟨_,hx,Equiv.swap_apply_self _ _ _⟩

private theorem old_swap_cast {n} (i : Fin n) (x : Fin (n+1)) :
    adjacentSwap i.castSucc x.castSucc = (adjacentSwap i x).castSucc := by
  by_cases h₁ : x = i.castSucc
  · subst x; simp [adjacentSwap]
  by_cases h₂ : x = i.succ
  · subst x
    change Equiv.swap i.castSucc.castSucc i.succ.castSucc i.succ.castSucc = _
    simp [adjacentSwap]
  have h₁' := fun he : x.castSucc = i.castSucc.castSucc => h₁ (Fin.castSucc_injective _ he)
  have h₂' := fun he : x.castSucc = i.succ.castSucc => h₂ (Fin.castSucc_injective _ he)
  calc
    _ = x.castSucc := Equiv.swap_apply_of_ne_of_ne h₁' h₂'
    _ = _ := (congrArg Fin.castSucc (Equiv.swap_apply_of_ne_of_ne h₁ h₂)).symm

private theorem old_swap_last {n} (i : Fin n) : adjacentSwap i.castSucc (Fin.last (n+1)) = Fin.last (n+1) :=
  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i.castSucc).symm (Fin.castSucc_ne_last i.succ).symm

private theorem old_image {n} (i : Fin n) (b : Bool) (s : Finset (Fin (n+1))) :
    (extend b s).image (adjacentSwap i.castSucc) = extend b (s.image (adjacentSwap i)) := by
  ext x
  refine Fin.lastCases ?_ (fun k => ?_) x
  · simp only [mem_image_swap,old_swap_last,extend_last]
  · simp only [mem_image_swap,old_swap_cast,extend_cast]

private theorem old_gap {n} (i : Fin n) (b : Bool) (s : Finset (Fin (n+1))) :
    gap (extend b s) i.castSucc = gap s i := by
  unfold gap
  have hm : i.val ≤ n+1 := by have := i.isLt; omega
  change (if i.castSucc.castSucc ∈ extend b s then
    (if i.succ.castSucc ∈ extend b s then 1 else _) else
    (if i.succ.castSucc ∈ extend b s then _ else 1)) = _
  simp only [extend_cast,extend_compl,Fin.val_castSucc,extend_prefix _ _ hm]

private theorem old_entry {n} (i : Fin n) (a b : Bool) (u s : Finset (Fin (n+1))) :
    entry i.castSucc (extend a u) (extend b s) = if a = b then entry i u s else 0 := by
  simp only [entry,old_gap,old_image,extend_eq]
  by_cases he : a = b <;> simp [he]

theorem ballotGenerator_top_top {n j} (h : 2*j ≤ n+1) (i : Fin n) (u t : TwoRowPath (n+1) j) :
    ballotGenerator (by omega) i.castSucc (ballotAppendTop u) (ballotAppendTop t) = ballotGenerator h i u t := by
  rw [path_entry,path_entry]
  exact old_entry i false false u.val.val t.val.val

theorem ballotGenerator_bottom_bottom {n j} (h : 2*(j+1) ≤ n+2) (i : Fin n) (u t : TwoRowPath (n+1) j) :
    ballotGenerator h i.castSucc (ballotAppendBottom h u) (ballotAppendBottom h t) =
      ballotGenerator (by omega) i u t := by
  rw [path_entry,path_entry]
  exact old_entry i true true u.val.val t.val.val

theorem ballotGenerator_top_bottom {n j} (h : 2*(j+1) ≤ n+2) (i : Fin n)
    (u : TwoRowPath (n+1) (j+1)) (t : TwoRowPath (n+1) j) :
    ballotGenerator h i.castSucc (ballotAppendTop u) (ballotAppendBottom h t) = 0 := by
  rw [path_entry]
  exact old_entry i false true u.val.val t.val.val

theorem ballotGenerator_bottom_top {n j} (h : 2*(j+1) ≤ n+2) (i : Fin n)
    (u : TwoRowPath (n+1) j) (t : TwoRowPath (n+1) (j+1)) :
    ballotGenerator h i.castSucc (ballotAppendBottom h u) (ballotAppendTop t) = 0 := by
  rw [path_entry]
  exact old_entry i true false u.val.val t.val.val

private theorem last_image {N} (a b : Bool) (s : Finset (Fin N)) :
    (extend b (extend a s)).image (adjacentSwap (Fin.last N)) = extend a (extend b s) := by
  have right : adjacentSwap (Fin.last N) (Fin.last (N+1)) = (Fin.last N).castSucc :=
    Equiv.swap_apply_right _ _
  have left : adjacentSwap (Fin.last N) (Fin.last N).castSucc = Fin.last (N+1) :=
    Equiv.swap_apply_left _ _
  ext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · simp only [mem_image_swap,right,extend_cast,extend_last]
  · refine Fin.lastCases ?_ (fun k => ?_) y
    · simp only [mem_image_swap,left,extend_cast,extend_last]
    · have h₁ : k.castSucc.castSucc ≠ (Fin.last N).castSucc := fun e =>
        Fin.castSucc_ne_last k (Fin.castSucc_injective _ e)
      have h₂ : k.castSucc.castSucc ≠ (Fin.last N).succ := Fin.castSucc_ne_last _
      have fixed : adjacentSwap (Fin.last N) k.castSucc.castSucc = k.castSucc.castSucc :=
        Equiv.swap_apply_of_ne_of_ne h₁ h₂
      rw [mem_image_swap,fixed]
      simp only [extend_cast]

/-- The absolute axial distance at a mixed final pair after a prefix with
length N and j lower-row labels. -/
def ballotAxial (N j : ℕ) : ℝ := ((N : ℤ) - 2*(j : ℤ) + 1 : ℤ)

private theorem last_gap {N} (a b : Bool) (s : Finset (Fin N)) :
    (gap (extend b (extend a s)) (Fin.last N) : ℝ) =
      if a then (if b then 1 else ballotAxial N s.card) else (if b then -ballotAxial N s.card else 1) := by
  have lo : (Fin.last N).castSucc ∈ extend b (extend a s) ↔ a = true := by
    rw [extend_cast,extend_last]
  have hi : (Fin.last N).succ ∈ extend b (extend a s) ↔ b = true := extend_last b _
  have card : s.card ≤ N := by simpa using Finset.card_le_univ s
  have g : (prefixCount (extend b (extend a s))ᶜ N : ℤ) - (prefixCount (extend b (extend a s)) N : ℤ) + 1 =
      (N : ℤ) - 2*(s.card : ℤ) + 1 := by
    simp only [extend_compl,extend_prefix _ _ (Nat.le_succ N),extend_prefix _ _ le_rfl,
      prefix_all _ le_rfl,Finset.card_compl,Fintype.card_fin]
    omega
  unfold gap
  simp only [Fin.val_last,lo,hi,g]
  cases a <;> cases b <;> simp [ballotAxial]

private theorem last_entry {N} (a b : Bool) (s : Finset (Fin N)) (u : Finset (Fin (N+2))) :
    let d : ℝ := if a then (if b then 1 else ballotAxial N s.card) else
      (if b then -ballotAxial N s.card else 1)
    entry (Fin.last N) u (extend b (extend a s)) =
      if u = extend b (extend a s) then d⁻¹ else if u = extend a (extend b s) then
        Real.sqrt (1 - (d⁻¹)^2) else 0 := by simp only [entry,last_image,last_gap]

private theorem path_set_eq {N j} (u t : TwoRowPath N j) :
    u.val.val = t.val.val ↔ u = t :=
  ⟨fun e => Subtype.ext (Subtype.ext e), fun e => congrArg (fun p : TwoRowPath N j => p.val.val) e⟩

theorem ballotGenerator_last_TT {N j} (h : 2*j ≤ N+2) (p : TwoRowPath N j)
    (u : TwoRowPath (N+2) j) :
    ballotGenerator h (Fin.last N) u (ballotAppendTop (ballotAppendTop p)) =
      if u = ballotAppendTop (ballotAppendTop p) then 1 else 0 := by
  rw [path_entry]
  simp only [← path_set_eq]
  change entry _ _ (extend false (extend false p.val.val)) =
    if u.val.val = extend false (extend false p.val.val) then 1 else 0
  rw [last_entry false false]
  simp

theorem ballotGenerator_last_BB {N j} (h : 2*(j+1) ≤ N+1) (h' : 2*(j+2) ≤ N+2)
    (p : TwoRowPath N j) (u : TwoRowPath (N+2) (j+2)) :
    ballotGenerator h' (Fin.last N) u (ballotAppendBottom h' (ballotAppendBottom h p)) =
      if u = ballotAppendBottom h' (ballotAppendBottom h p) then 1 else 0 := by
  rw [path_entry]
  simp only [← path_set_eq]
  change entry _ _ (extend true (extend true p.val.val)) =
    if u.val.val = extend true (extend true p.val.val) then 1 else 0
  rw [last_entry true true]
  simp

theorem ballotGenerator_last_BT {N j} (h : 2*(j+1) ≤ N+1) (p : TwoRowPath N j)
    (u : TwoRowPath (N+2) (j+1)) :
    ballotGenerator (by omega) (Fin.last N) u (ballotAppendTop (ballotAppendBottom h p)) =
      if u = ballotAppendTop (ballotAppendBottom h p) then (ballotAxial N j)⁻¹
      else if u = ballotAppendBottom (by omega) (ballotAppendTop p) then
        Real.sqrt (1-((ballotAxial N j)⁻¹)^2) else 0 := by
  rw [path_entry]
  simp only [← path_set_eq]
  change entry _ _ (extend false (extend true p.val.val)) =
    if u.val.val = extend false (extend true p.val.val) then (ballotAxial N j)⁻¹
    else if u.val.val = extend true (extend false p.val.val) then Real.sqrt (1-((ballotAxial N j)⁻¹)^2) else 0
  rw [last_entry true false]
  simp [p.val.property]

theorem ballotGenerator_last_TB {N j} (h : 2*(j+1) ≤ N+1) (p : TwoRowPath N j)
    (u : TwoRowPath (N+2) (j+1)) :
    ballotGenerator (by omega) (Fin.last N) u (ballotAppendBottom (by omega) (ballotAppendTop p)) =
      if u = ballotAppendBottom (by omega) (ballotAppendTop p) then -(ballotAxial N j)⁻¹
      else if u = ballotAppendTop (ballotAppendBottom h p) then
        Real.sqrt (1-((ballotAxial N j)⁻¹)^2) else 0 := by
  rw [path_entry]
  simp only [← path_set_eq]
  change entry _ _ (extend true (extend false p.val.val)) =
    if u.val.val = extend true (extend false p.val.val) then -(ballotAxial N j)⁻¹
    else if u.val.val = extend false (extend true p.val.val) then Real.sqrt (1-((ballotAxial N j)⁻¹)^2) else 0
  rw [last_entry false true]
  simp [p.val.property]

/-- At equal row lengths the lower-first path is unavailable and the
upper-then-lower path is an isolated eigenvector with eigenvalue -1. -/
theorem ballotGenerator_last_balanced {N j} (bal : 2*j = N) (p : TwoRowPath N j)
    (u : TwoRowPath (N+2) (j+1)) :
    ballotGenerator (by omega) (Fin.last N) u (ballotAppendBottom (by omega) (ballotAppendTop p)) =
      if u = ballotAppendBottom (by omega) (ballotAppendTop p) then -1 else 0 := by
  rw [path_entry]
  simp only [← path_set_eq]
  have hval : ballotAxial N j = 1 := by
    unfold ballotAxial
    exact_mod_cast (show (N : ℤ) - 2*(j : ℤ) + 1 = 1 by omega)
  change entry _ _ (extend true (extend false p.val.val)) =
    if u.val.val = extend true (extend false p.val.val) then -1 else 0
  rw [last_entry false true]
  simp [p.val.property,hval]

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Finset Module
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private noncomputable def singletonEquiv (n : ℕ) : Fin (n+1) ≃ SubsetOfSize (n+1) 1 :=
  Equiv.ofBijective oneLabel ⟨fun a b he => Finset.singleton_inj.mp (congrArg Subtype.val he),
    fun S => by obtain ⟨x,hx⟩ := Finset.card_eq_one.mp S.property; exact ⟨x,Subtype.ext hx.symm⟩⟩

/-- The unnormalized Helmert vector of positive pivot p on singleton labels. -/
noncomputable def helmert (p x : ℕ) : ℝ :=
  if p = x then p else if x < p then -1 else 0

noncomputable def helmertNorm (p : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ)*(p+1))

noncomputable def helmertUnit (p x : ℕ) : ℝ := (helmertNorm p)⁻¹ * helmert p x

theorem firstHarmonicVector_value {n : ℕ} (b : Fin n) (x : Fin (n+1)) :
    (firstHarmonicVector b).val (oneLabel x) = helmert (b.val+1) x.val := by
  by_cases he : b.succ = x
  · subst x
    simpa [helmert] using firstHarmonicVector_pivot b
  by_cases before : x < b.succ
  · let a : Fin (b.val+1) := ⟨x.val,before⟩
    have ha (k) : beforePivot b k = x ↔ k = a := by
      constructor
      · intro hk
        exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) hk)
      · rintro rfl
        exact Fin.ext rfl
    have hne : b.val+1 ≠ x.val := fun hz => he (Fin.ext hz)
    change (∑ k : Fin (b.val+1), columnVector (singleColumn b k)) (oneLabel x) = _
    simp only [Finset.sum_apply, singleColumn_read, if_neg he, ha, zero_sub, Finset.sum_neg_distrib]
    simp [helmert,hne,show x.val < b.val+1 from before]
  · have ht := lt_of_le_of_ne (le_of_not_gt before) he
    have hp := firstHarmonicVector_above b x ht
    simpa [helmert,show b.val+1 ≠ x.val from fun hz => he (Fin.ext hz),
      show ¬ x.val < b.val+1 from before] using hp

theorem firstHarmonicVector_squareNorm {n : ℕ} (b : Fin n) :
    harmonicSquareNorm (firstHarmonicVector b) = ((b.val+1 : ℕ) : ℝ) * ((b.val+1 : ℕ)+1) := by
  unfold harmonicSquareNorm
  rw [← (singletonEquiv n).sum_comp]
  change (∑ x : Fin (n+1), ((firstHarmonicVector b).val (oneLabel x))^2) = _
  simp only [firstHarmonicVector_value]
  calc
    _ = ∑ x : Fin (n+1), ((if x = b.succ then (((b.val+1 : ℕ) : ℝ)^2) else 0) +
      (if x ∈ Iio b.succ then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : x = b.succ
      · subst x; simp [helmert]
      · have hne : b.val+1 ≠ x.val := fun hz => he (Fin.ext hz.symm)
        by_cases hl : x < b.succ <;>
          simp [helmert,hne,he,hl,show (x.val < b.val+1) ↔ x < b.succ from Iff.rfl]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      have hf : (univ.filter (fun x : Fin (n+1) => x < b.succ)) = Iio b.succ := by
        ext x
        simp
      simp [hf,Fin.card_Iio]
      ring

noncomputable def firstTableauEquiv (n : ℕ) (h : 2 ≤ n+1) :
    Fin n ≃ Tableau (twoRow (n+1) 1) := (degreeOnePath n).trans (twoRowPathEquiv h).symm

theorem firstTableau_lowerLabels {n : ℕ} (h : 2 ≤ n+1) (b : Fin n) :
    (lowerLabels h (firstTableauEquiv n h b)).val = {b.succ} := by
  change ((twoRowPathEquiv h) ((twoRowPathEquiv h).symm (degreeOnePath n b))).val.val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem firstTableau_basis {n : ℕ} (h : 2 ≤ n+1) (b : Fin n) :
    tableauHarmonicBasis n 0 h (firstTableauEquiv n h b) = firstHarmonicVector b := by
  simp only [tableauHarmonicBasis, Basis.reindex_apply, firstTableauEquiv, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    recursiveHarmonicBasis, harmonicPathsToBallot, Equiv.symm_apply_apply]
  rw [Equiv.cast_symm (harmonicPaths_first n),Equiv.symm_symm,Equiv.apply_symm_apply]
  simp only [firstHarmonicBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem firstTableau_normalized_value {n : ℕ} (h : 2 ≤ n+1) (b : Fin n) (x : Fin (n+1)) :
    (normalizedTableauHarmonicBasis n 0 h (firstTableauEquiv n h b)).val (oneLabel x) =
      helmertUnit (b.val+1) x.val := by
  rw [normalizedTableauHarmonicBasis_apply, firstTableau_basis, firstHarmonicVector_squareNorm]
  change (Real.sqrt _ )⁻¹ * ((firstHarmonicVector b).val (oneLabel x)) = _
  rw [firstHarmonicVector_value]
  rfl

private def adjLabel (p x : ℕ) := if x = p then p+1 else if x = p+1 then p else x

private theorem adjLabel_val {n} (i : Fin n) (x : Fin (n+1)) :
    (adjacentSwap i x).val = adjLabel i.val x.val := by
  simp only [adjLabel, adjacentSwap, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> rfl

private theorem helmert_left (p x : ℕ) :
    helmert p (adjLabel p x) = ((p:ℝ)+1)⁻¹ * helmert p x +
      ((p:ℝ)/((p:ℝ)+1)) * helmert (p+1) x := by
  have hn : (p:ℝ)+1 ≠ 0 := by positivity
  by_cases h₀ : x < p
  · simp [helmert,adjLabel,show x ≠ p by omega,show p ≠ x by omega,show x ≠ p+1 by omega,
      show p+1 ≠ x by omega,h₀,show x < p+1 by omega]
    field_simp; ring
  by_cases h₁ : x = p
  · subst x
    simp [helmert,adjLabel]
    field_simp; ring
  by_cases h₂ : x = p+1
  · subst x
    simp [helmert,adjLabel]
    field_simp
  · simp [helmert,adjLabel,h₁,h₂,Ne.symm h₁,Ne.symm h₂,show ¬x < p by omega,
      show ¬x < p+1 by omega]

private theorem helmert_right (p x : ℕ) :
    helmert (p+1) (adjLabel p x) = -((p:ℝ)+1)⁻¹ * helmert (p+1) x +
      (((p:ℝ)+2)/((p:ℝ)+1)) * helmert p x := by
  have hn : (p:ℝ)+1 ≠ 0 := by positivity
  by_cases h₀ : x < p
  · simp [helmert,adjLabel,show x ≠ p by omega,show p ≠ x by omega,show x ≠ p+1 by omega,
      show p+1 ≠ x by omega,h₀,show x < p+1 by omega]
    field_simp; ring
  by_cases h₁ : x = p
  · subst x
    simp [helmert,adjLabel]
    field_simp; ring
  by_cases h₂ : x = p+1
  · subst x
    simp [helmert,adjLabel]
    field_simp
  · simp [helmert,adjLabel,h₁,h₂,Ne.symm h₁,Ne.symm h₂,show ¬x < p by omega,
      show ¬x < p+1 by omega]

private noncomputable def helmertAmp (p : ℕ) : ℝ := Real.sqrt (1-(((p:ℝ)+1)⁻¹)^2)

private theorem helmert_scales (p : ℕ) (hp : 0 < p) :
    (helmertNorm p)⁻¹ * ((p:ℝ)/((p:ℝ)+1)) = helmertAmp p * (helmertNorm (p+1))⁻¹ ∧
    (helmertNorm (p+1))⁻¹ * (((p:ℝ)+2)/((p:ℝ)+1)) = helmertAmp p * (helmertNorm p)⁻¹ := by
  let d : ℝ := p
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hp
  have hp1 : 0 < d+1 := by linarith
  have hr : 0 ≤ 1-((d+1)⁻¹)^2 := by
    have h : 1-((d+1)⁻¹)^2 = d*(d+2)/(d+1)^2 := by field_simp; ring
    rw [h]
    positivity
  have hs : (helmertAmp p)^2 = 1-((d+1)⁻¹)^2 := Real.sq_sqrt hr
  have hl : (helmertNorm p)^2 = d*(d+1) := Real.sq_sqrt (by positivity)
  have hu : (helmertNorm (p+1))^2 = (d+1)*(d+2) := by
    unfold helmertNorm
    rw [Real.sq_sqrt (by positivity)]
    dsimp [d]
    push_cast
    ring
  have hlp : 0 < helmertNorm p := Real.sqrt_pos.mpr (mul_pos hd hp1)
  have hup : 0 < helmertNorm (p+1) := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 ≤ helmertAmp p := Real.sqrt_nonneg _
  change _ * (d/(d+1)) = _ ∧ _ * ((d+2)/(d+1)) = _
  constructor
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, inv_pow, hl, mul_pow, inv_pow, hs, hu]
    field_simp
    ring
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, inv_pow, hu, mul_pow, inv_pow, hs, hl]
    field_simp
    ring

private theorem helmert_unit_left {p} (hp : 0 < p) (x) :
    helmertUnit p (adjLabel p x) = ((p:ℝ)+1)⁻¹ * helmertUnit p x +
      helmertAmp p * helmertUnit (p+1) x := by
  simp only [helmertUnit, helmert_left, mul_add]
  rw [← mul_assoc (helmertNorm p)⁻¹ ((p:ℝ)/((p:ℝ)+1)), (helmert_scales p hp).1]
  ring

private theorem helmert_unit_right {p} (hp : 0 < p) (x) :
    helmertUnit (p+1) (adjLabel p x) = -((p:ℝ)+1)⁻¹ * helmertUnit (p+1) x +
      helmertAmp p * helmertUnit p x := by
  simp only [helmertUnit, helmert_right, mul_add]
  rw [← mul_assoc (helmertNorm (p+1))⁻¹ (((p:ℝ)+2)/((p:ℝ)+1)), (helmert_scales p hp).2]
  ring

private theorem helmert_unit_fixed {p r} (hl : r ≠ p) (hr : r ≠ p+1) (x) :
    helmertUnit r (adjLabel p x) = helmertUnit r x := by
  unfold helmertUnit
  congr 1
  by_cases h₀ : x = p
  · subst x
    by_cases h : p < r <;> simp [helmert,adjLabel,hl,hr,h,show p+1 < r ↔ p < r by omega]
  by_cases h₁ : x = p+1
  · subst x
    by_cases h : p < r <;> simp [helmert,adjLabel,hl,hr,h,show p+1 < r ↔ p < r by omega]
  · simp [adjLabel,h₀,h₁]

private theorem helmert_unit_zero (x) : helmertUnit 1 (adjLabel 0 x) = -helmertUnit 1 x := by
  by_cases hx : x = 0
  · subst x; simp [helmertUnit,helmert,adjLabel]
  by_cases hy : x = 1
  · subst x; simp [helmertUnit,helmert,adjLabel]
  · simp [helmertUnit,helmert,adjLabel,hx,hy,Ne.symm hy,show ¬x < 1 by omega]

private noncomputable def firstGap (p r : ℕ) : ℝ :=
  if r+1 = p then (p:ℝ)+1 else if r = p then -((p:ℝ)+1) else 1

private noncomputable def firstCoeff (p u r : ℕ) : ℝ :=
  if u = r then (firstGap p r)⁻¹ else
    if u+1 = adjLabel p (r+1) then helmertAmp p else 0

private theorem prefix_before_single {n} (i r : Fin n) (h : i.val ≤ r.val+1) :
    prefixCount ({r.succ} : Finset (Fin (n+1))) i.val = 0 ∧
    prefixCount ({r.succ} : Finset (Fin (n+1)))ᶜ i.val = i.val := by
  constructor
  · simpa [prefixCount,Fin.val_succ] using h
  · let filt := ({r.succ} : Finset (Fin (n+1)))ᶜ.filter (fun x => x.val < i.val)
    have he : filt = Iio i.castSucc := by
      ext x
      simp only [filt, mem_filter, mem_compl, mem_singleton, mem_Iio]
      constructor
      · exact fun h => h.2
      · exact fun hx => ⟨fun he => by subst x; exact (not_lt_of_ge h) hx, hx⟩
    change filt.card = _
    rw [he,Fin.card_Iio]
    rfl

theorem firstTableau_generator {n} (h : 2 ≤ n+1) (i u r : Fin n) :
    generator (twoRow (n+1) 1) i (firstTableauEquiv n h u) (firstTableauEquiv n h r) =
      firstCoeff i.val u.val r.val := by
  rw [twoRow_generator_entry h]
  simp only [firstTableau_lowerLabels, Finset.image_singleton, Finset.singleton_inj,
    Finset.mem_singleton, (firstTableauEquiv n h).injective.eq_iff, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ, adjLabel_val]
  by_cases hl : r.val+1 = i.val
  · obtain ⟨hp,hc⟩ := prefix_before_single i r (by omega)
    simp [firstCoeff,firstGap,hl,hp,hc,helmertAmp]
  by_cases hr : r.val = i.val
  · obtain ⟨hp,hc⟩ := prefix_before_single i r (by omega)
    simp [firstCoeff,firstGap,hr,hp,hc,helmertAmp]
    ring_nf
  · have hself : adjLabel i.val (r.val+1) = r.val+1 := by simp [adjLabel,hl,hr]
    by_cases hu : u.val = r.val <;>
      simp [firstCoeff,firstGap,hl,Ne.symm hl,hr,Ne.symm hr,hself,hu]

private theorem twoSpikes {n} (r t : Fin n) (hne : r ≠ t) (a b : ℝ) (v : Fin n → ℝ) :
    (∑ u, (if u = r then a else if u = t then b else 0) * v u) = a * v r + b * v t := by
  calc
    _ = ∑ u, ((if u = r then a else 0)*v u + (if u = t then b else 0)*v u) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hr : u = r <;> by_cases ht : u = t <;> simp_all
    _ = _ := by simp [Finset.sum_add_distrib,ite_mul]

private theorem oneSpike {n} (r : Fin n) (a : ℝ) (v : Fin n → ℝ) :
    (∑ u, (if u = r then a else 0) * v u) = a * v r := by simp [ite_mul]

theorem first_helmert_action {n} (i r : Fin n) (x : ℕ) :
    helmertUnit (r.val+1) (adjLabel i.val x) =
      ∑ u : Fin n, firstCoeff i.val u.val r.val * helmertUnit (u.val+1) x := by
  let v (u : Fin n) := helmertUnit (u.val+1) x
  by_cases hl : r.val+1 = i.val
  · have hne : r ≠ i := fun he => by subst i; omega
    have hp : 0 < i.val := by omega
    have he (u : Fin n) : firstCoeff i.val u.val r.val =
        (if u = r then ((i.val:ℝ)+1)⁻¹ else if u = i then helmertAmp i.val else 0) := by
      simp [firstCoeff,firstGap,hl,adjLabel,Fin.ext_iff]
    simp_rw [he]
    rw [twoSpikes r i hne]
    simpa only [hl] using helmert_unit_left hp x
  by_cases hr : r = i
  · subst r
    by_cases hzero : i.val = 0
    · have he (u : Fin n) : firstCoeff i.val u.val i.val = if u = i then -1 else 0 := by
        simp [firstCoeff,firstGap,adjLabel,Fin.ext_iff,hzero]
      simp_rw [he]
      rw [oneSpike]
      simpa [hzero] using helmert_unit_zero x
    · let t : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      have ht : t.val+1 = i.val := by change i.val-1+1 = i.val; omega
      have hne : i ≠ t := fun hz => by have := congrArg Fin.val hz; omega
      have he (u : Fin n) : firstCoeff i.val u.val i.val =
          (if u = i then -((i.val:ℝ)+1)⁻¹ else if u = t then helmertAmp i.val else 0) := by
        have hit : u.val+1 = i.val ↔ u = t := by rw [← ht, Nat.add_right_cancel_iff,Fin.ext_iff]
        simp [firstCoeff,firstGap,adjLabel,Fin.ext_iff,hit]
        rw [show -1 + -(i.val : ℝ) = -((i.val:ℝ)+1) by ring,inv_neg]
      simp_rw [he]
      rw [twoSpikes i t hne]
      simpa only [ht] using helmert_unit_right (p := i.val) (by omega) x
  · have hv : r.val ≠ i.val := fun he => hr (Fin.ext he)
    have hd (u : Fin n) : firstCoeff i.val u.val r.val = if u = r then 1 else 0 := by
      by_cases hu : u.val = r.val <;> simp [firstCoeff,firstGap,adjLabel,hl,hv,Fin.ext_iff,hu]
    simp_rw [hd]
    rw [oneSpike,one_mul]
    exact helmert_unit_fixed hl (by omega) x

private theorem singleton_move_read {n} (i : Fin n) (f : SubsetOfSize (n+1) 1 → ℝ)
    (x : Fin (n+1)) :
    ((moveMatrix (subsetMove (k := 1) i)) *ᵥ f) (oneLabel x) = f (oneLabel (adjacentSwap i x)) := by
  calc
    _ = f (subsetMove i (oneLabel x)) := by simp [Matrix.mulVec,dotProduct,moveMatrix,ite_mul]
    _ = _ := by
      congr 1

/-- On the actual degree-one harmonic space, the positive-normalized tableau
basis intertwines every adjacent swap with the registered Young generator. -/
theorem normalized_firstSlice_action {n} (h : 2 ≤ n+1) (i : Fin n)
    (T : Tableau (twoRow (n+1) 1)) :
    let b := normalizedTableauHarmonicBasis n 0 h
    (moveMatrix (subsetMove (k := 1) i)) *ᵥ (b T).val =
      ∑ U, generator (twoRow (n+1) 1) i U T • (b U).val := by
  obtain ⟨r,rfl⟩ := (firstTableauEquiv n h).surjective T
  funext S
  obtain ⟨x,rfl⟩ := (singletonEquiv n).surjective S
  change ((moveMatrix (subsetMove i)) *ᵥ _) (oneLabel x) = _
  rw [singleton_move_read, ← (firstTableauEquiv n h).sum_comp]
  simp only [show (singletonEquiv n) x = oneLabel x from rfl, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, firstTableau_generator,
    firstTableau_normalized_value, adjLabel_val]
  exact first_helmert_action i r x.val

/-- Adding a new final label leaves every previous Helmert column unchanged
on the old singleton labels and gives it zero in the new coordinate. -/
theorem firstHarmonicVector_old_last {n : ℕ} (b : Fin n) :
    (∀ x : Fin (n+1), (firstHarmonicVector b.castSucc).val (oneLabel x.castSucc) =
      (firstHarmonicVector b).val (oneLabel x)) ∧
    (firstHarmonicVector b.castSucc).val (oneLabel (Fin.last (n+1))) = 0 := by
  constructor
  · intro x
    simp only [firstHarmonicVector_value,Fin.val_castSucc]
  · have h := b.isLt
    simp [firstHarmonicVector_value,helmert,h.ne,
      show ¬n+1 < b.val+1 by omega]

/-- The new Helmert column takes the value minus one on every old singleton
and the number of old labels on the newly added singleton. -/
theorem firstHarmonicVector_new_last (n : ℕ) :
    (∀ x : Fin (n+1), (firstHarmonicVector (Fin.last n)).val (oneLabel x.castSucc) = -1) ∧
    (firstHarmonicVector (Fin.last n)).val (oneLabel (Fin.last (n+1))) = (n:ℝ)+1 := by
  constructor
  · intro x
    simp [firstHarmonicVector_value,helmert,x.isLt.ne',x.isLt]
  · simp [firstHarmonicVector_value,helmert]

private theorem singleton_upper {n : ℕ} (x : Fin (n+1)) :
    lastSliceEquiv (n+1) 0 (.inl (oneLabel x)) = oneLabel x.castSucc := by
  apply Subtype.ext
  change ({x} : Finset (Fin (n+1))).map Fin.castSuccEmb = {x.castSucc}
  exact Finset.map_singleton _ _

private theorem singleton_lower {n : ℕ} (s : SubsetOfSize (n+1) 0) :
    lastSliceEquiv (n+1) 0 (.inr s) = oneLabel (Fin.last (n+1)) := by
  apply Subtype.ext
  change insert (Fin.last (n+1)) (s.val.map Fin.castSuccEmb) = _
  simp [Finset.card_eq_zero.mp s.property,oneLabel]

theorem firstHarmonicVector_old_branches {n : ℕ} (b : Fin n) :
    (fun s => (firstHarmonicVector b.castSucc).val (lastSliceEquiv (n+1) 0 (.inl s))) =
        (firstHarmonicVector b).val ∧
    (fun s => (firstHarmonicVector b.castSucc).val (lastSliceEquiv (n+1) 0 (.inr s))) = 0 := by
  constructor
  · funext s
    obtain ⟨x,rfl⟩ := (singletonEquiv n).surjective s
    change (firstHarmonicVector b.castSucc).val (lastSliceEquiv (n+1) 0 (.inl (oneLabel x))) = _
    rw [singleton_upper]
    exact (firstHarmonicVector_old_last b).1 x
  · funext s
    rw [singleton_lower]
    exact (firstHarmonicVector_old_last b).2

theorem firstHarmonicVector_new_branches (n : ℕ) :
    (fun s => (firstHarmonicVector (Fin.last n)).val (lastSliceEquiv (n+1) 0 (.inl s))) =
        (fun _ => -1) ∧
    (fun s => (firstHarmonicVector (Fin.last n)).val (lastSliceEquiv (n+1) 0 (.inr s))) =
        (fun _ => (n:ℝ)+1) := by
  constructor
  · funext s
    obtain ⟨x,rfl⟩ := (singletonEquiv n).surjective s
    change (firstHarmonicVector (Fin.last n)).val (lastSliceEquiv (n+1) 0 (.inl (oneLabel x))) = _
    rw [singleton_upper]
    exact (firstHarmonicVector_new_last n).1 x
  · funext s
    rw [singleton_lower]
    exact (firstHarmonicVector_new_last n).2

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Module Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private noncomputable def oldGramEquiv (n k : ℕ) (h : 2*(k+2) ≤ n+2) :
    (SubsetOfSize (n+1) (k+1) → ℝ) ≃ₗ[ℝ] (SubsetOfSize (n+1) (k+1) → ℝ) := by
  let u := (inclusionMatrix (n+1) (k+1)).mulVecLin
  let d := (inclusionMatrix (n+1) (k+1)).transpose.mulVecLin
  have hi : Function.Injective (d.comp u) := by
    change Function.Injective ((inclusionMatrix (n+1) (k+1)).transpose.mulVecLin.comp
      (inclusionMatrix (n+1) (k+1)).mulVecLin)
    rw [← Matrix.mulVecLin_mul]
    exact Matrix.mulVec_injective_iff_isUnit.mpr (slice_gram_posDef _ _ (by omega)).isUnit
  exact LinearEquiv.ofBijective (d.comp u) ⟨hi,LinearMap.surjective_of_injective hi⟩

private def balance (n k : ℕ) : ℝ := (n+1-2*(k+1) : ℕ)

private theorem balance_pos {n k : ℕ} (h : 2*(k+2) ≤ n+2) : 0 < balance n k := by
  unfold balance
  exact_mod_cast (show 0 < n+1-2*(k+1) by omega)

private theorem oldGram_inverse_on_harmonic (n k : ℕ) (h : 2*(k+2) ≤ n+2)
    (y : harmonicSlice n k) :
    (oldGramEquiv n k h).symm y.val = (balance n k)⁻¹ • y.val := by
  apply (oldGramEquiv n k h).injective
  rw [LinearEquiv.apply_symm_apply, map_smul]
  change y.val = (balance n k)⁻¹ •
    ((inclusionMatrix (n+1) (k+1)).transpose *ᵥ (inclusionMatrix (n+1) (k+1) *ᵥ y.val))
  rw [harmonic_gram_action _ _ (by omega), smul_smul]
  change y.val = ((balance n k)⁻¹ * balance n k) • y.val
  rw [inv_mul_cancel₀ (balance_pos h).ne', one_smul]

/-- Inverting the split gives the old bottom component exactly on subsets
that contain the new largest label. -/
theorem harmonicLift_contains (n k : ℕ) (h : 2*(k+2) ≤ n+2)
    (x : harmonicSlice n (k+1)) (y : harmonicSlice n k) :
    (fun s => ((harmonicLastBranch n k h).symm (x,y)).val
      (lastSliceEquiv (n+1) (k+1) (.inr s))) = y.val := by
  let e := harmonicLastBranch n k h
  exact congrArg (fun z => z.2.val) (e.apply_symm_apply (x,y))

/-- On subsets omitting the largest label the correction to the old top
component is the ordinary up operator divided by the prefix balance. -/
theorem harmonicLift_omits (n k : ℕ) (h : 2*(k+2) ≤ n+2)
    (x : harmonicSlice n (k+1)) (y : harmonicSlice n k) :
    (fun s => ((harmonicLastBranch n k h).symm (x,y)).val
      (lastSliceEquiv (n+1) (k+1) (.inl s))) =
        x.val - (balance n k)⁻¹ • ((inclusionMatrix (n+1) (k+1)) *ᵥ y.val) := by
  let e := harmonicLastBranch n k h
  let z := e.symm (x,y)
  let a := fun s => z.val (lastSliceEquiv (n+1) (k+1) (.inl s))
  let b := fun s => z.val (lastSliceEquiv (n+1) (k+1) (.inr s))
  have he := congrArg (fun z => z.1.val) (e.apply_symm_apply (x,y))
  change a + inclusionMatrix (n+1) (k+1) *ᵥ ((oldGramEquiv n k h).symm b) = x.val at he
  have hb : b = y.val := harmonicLift_contains n k h x y
  rw [hb, oldGram_inverse_on_harmonic, Matrix.mulVec_smul] at he
  exact eq_sub_iff_add_eq.mpr he

theorem norm_raised (n k : ℕ) (h : 2*(k+2) ≤ n+2) (y : harmonicSlice n k) :
    (∑ s, ((inclusionMatrix (n+1) (k+1) *ᵥ y.val) s)^2) =
      balance n k * harmonicSquareNorm y := by
  let u := inclusionMatrix (n+1) (k+1)
  have he := Matrix.dotProduct_transpose_mulVec u y.val (u *ᵥ y.val)
  change y.val ⬝ᵥ ((inclusionMatrix (n+1) (k+1)).transpose *ᵥ
    (inclusionMatrix (n+1) (k+1) *ᵥ y.val)) = _ at he
  rw [harmonic_gram_action n k (by omega), dotProduct_smul] at he
  simpa only [u, dotProduct, smul_eq_mul, ← sq, balance, harmonicSquareNorm] using he.symm

/-- Actual squared norm of each bottom lift. Along with the unchanged norm
of a top lift this determines the square-root normalization in every mixed pair. -/
theorem harmonicLift_bottom_squareNorm (n k : ℕ) (h : 2*(k+2) ≤ n+2) (y : harmonicSlice n k) :
    harmonicSquareNorm ((harmonicLastBranch n k h).symm (0,y)) =
      (1+(balance n k)⁻¹) * harmonicSquareNorm y := by
  let z := (harmonicLastBranch n k h).symm (0,y)
  let e := lastSliceEquiv (n+1) (k+1)
  have sums := Equiv.sum_comp e (fun s => (z.val s)^2)
  rw [Fintype.sum_sum_type] at sums
  have ha (s) : z.val (e (.inl s)) =
      -((balance n k)⁻¹ * ((inclusionMatrix (n+1) (k+1) *ᵥ y.val) s)) := by
    simpa using congrFun (harmonicLift_omits n k h 0 y) s
  have hb (s) : z.val (e (.inr s)) = y.val s := congrFun (harmonicLift_contains n k h 0 y) s
  change harmonicSquareNorm z = _
  rw [harmonicSquareNorm, ← sums]
  simp_rw [ha,hb,neg_sq,mul_pow]
  rw [← Finset.mul_sum, norm_raised n k h y]
  change (balance n k)⁻¹^2 * (balance n k * harmonicSquareNorm y) + harmonicSquareNorm y =
    (1+(balance n k)⁻¹) * harmonicSquareNorm y
  field_simp [(balance_pos h).ne']
  ring

theorem harmonicLift_top_squareNorm (n k : ℕ) (h : 2*(k+2) ≤ n+2) (x : harmonicSlice n (k+1)) :
    harmonicSquareNorm ((harmonicLastBranch n k h).symm (x,0)) = harmonicSquareNorm x := by
  let z := (harmonicLastBranch n k h).symm (x,0)
  let e := lastSliceEquiv (n+1) (k+1)
  have sums := Equiv.sum_comp e (fun s => (z.val s)^2)
  rw [Fintype.sum_sum_type] at sums
  have ha (s) : z.val (e (.inl s)) = x.val s := by
    simpa using congrFun (harmonicLift_omits n k h x 0) s
  have hb (s) : z.val (e (.inr s)) = 0 := congrFun (harmonicLift_contains n k h x 0) s
  change harmonicSquareNorm z = _
  rw [harmonicSquareNorm, ← sums]
  simp [ha,hb,harmonicSquareNorm]

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private theorem move_twice {n k : ℕ} (i : Fin n) (s : SubsetOfSize (n+1) k) :
    subsetMove i (subsetMove i s) = s := by
  apply Subtype.ext
  change (s.val.image _).image _ = s.val
  simp [Finset.image_image, Function.comp_def, adjacentSwap, Equiv.swap_apply_self]

private theorem singleMove_symmetric {n k : ℕ} (i : Fin n) :
    (moveMatrix (subsetMove (k := k) i)).IsSymm := by
  ext s t
  simp only [Matrix.transpose_apply,moveMatrix]
  have h : subsetMove i t = s ↔ subsetMove i s = t := by
    constructor <;> rintro rfl <;> exact move_twice i _
  by_cases he : subsetMove i s = t
  · simp [he, h.mpr he]
  · simp [he, h.not.mpr he]

theorem moveMatrix_mulVec_eq {V : Type*} [Fintype V] (f : V → V) (v : V → ℝ) :
    (moveMatrix f).mulVec v = v ∘ f := by
  funext x
  simp [Matrix.mulVec,dotProduct,moveMatrix,ite_mul]

/-- Each adjacent exchange of a harmonic vector is again harmonic. -/
noncomputable def harmonicSwap {n k : ℕ} (i : Fin n) (v : harmonicSlice n k) :
    harmonicSlice n k := by
  refine ⟨v.val ∘ subsetMove i, ?_⟩
  change (inclusionMatrix (n+1) k).transpose *ᵥ (v.val ∘ subsetMove i) = 0
  have hi := congrArg Matrix.transpose (slice_move_intertwines n k i)
  simp only [Matrix.transpose_mul, (singleMove_symmetric i).eq] at hi
  rw [← moveMatrix_mulVec_eq, Matrix.mulVec_mulVec, hi, ← Matrix.mulVec_mulVec,
    show (inclusionMatrix (n+1) k).transpose *ᵥ v.val = 0 from v.property, Matrix.mulVec_zero]

private theorem oldSwap_castSucc {n : ℕ} (i : Fin n) (x : Fin (n+1)) :
    adjacentSwap i.castSucc x.castSucc = (adjacentSwap i x).castSucc := by
  by_cases ha : x = i.castSucc
  · subst x
    simp [adjacentSwap]
  by_cases hb : x = i.succ
  · subst x
    change Equiv.swap i.castSucc.castSucc i.succ.castSucc i.succ.castSucc =
      (Equiv.swap i.castSucc i.succ i.succ).castSucc
    simp
  have ha' : x.castSucc ≠ i.castSucc.castSucc :=
    fun h => ha (Fin.castSucc_injective _ h)
  have hb' : x.castSucc ≠ i.castSucc.succ :=
    fun h => hb (Fin.castSucc_injective _ h)
  simp [adjacentSwap,Equiv.swap_apply_of_ne_of_ne ha hb,Equiv.swap_apply_of_ne_of_ne ha' hb']

private theorem oldSwap_last {n : ℕ} (i : Fin n) :
    adjacentSwap i.castSucc (Fin.last (n+1)) = Fin.last (n+1) := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro he
  · have hv := congrArg Fin.val he
    change n+1 = i.val at hv
    omega
  · have hv := congrArg Fin.val he
    change n+1 = i.val+1 at hv
    omega

private theorem oldSwap_map {n : ℕ} (i : Fin n) (s : Finset (Fin (n+1))) :
    (s.map Fin.castSuccEmb).image (adjacentSwap i.castSucc) =
      (s.image (adjacentSwap i)).map Fin.castSuccEmb := by
  simp only [Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr fun x _ => oldSwap_castSucc i x

private theorem liftedSwap_top {n k : ℕ} (i : Fin n) (s : SubsetOfSize (n+1) (k+1)) :
    subsetMove i.castSucc (lastSliceEquiv (n+1) k (.inl s)) =
      lastSliceEquiv (n+1) k (.inl (subsetMove i s)) :=
  Subtype.ext (oldSwap_map i s.val)

private theorem liftedSwap_bottom {n k : ℕ} (i : Fin n) (s : SubsetOfSize (n+1) k) :
    subsetMove i.castSucc (lastSliceEquiv (n+1) k (.inr s)) =
      lastSliceEquiv (n+1) k (.inr (subsetMove i s)) := by
  apply Subtype.ext
  change (insert (Fin.last (n+1)) (s.val.map Fin.castSuccEmb)).image (adjacentSwap i.castSucc) =
    insert (Fin.last (n+1)) ((s.val.image (adjacentSwap i)).map Fin.castSuccEmb)
  rw [Finset.image_insert,oldSwap_last,oldSwap_map]

private theorem up_comp_move {n k : ℕ} (i : Fin n) (v : SubsetOfSize (n+1) k → ℝ) :
    (inclusionMatrix (n+1) k *ᵥ v) ∘ subsetMove i =
      inclusionMatrix (n+1) k *ᵥ (v ∘ subsetMove i) := by
  rw [← moveMatrix_mulVec_eq, ← moveMatrix_mulVec_eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, slice_move_intertwines]

/-- Every exchange before the two final labels acts separately on the top
and bottom branches of the genuine harmonic vectors. -/
theorem harmonicSwap_old_lift (n k : ℕ) (h : 2*(k+2) ≤ n+2) (i : Fin n)
    (x : harmonicSlice n (k+1)) (y : harmonicSlice n k) :
    harmonicSwap i.castSucc ((harmonicLastBranch n k h).symm (x,y)) =
      (harmonicLastBranch n k h).symm (harmonicSwap i x,harmonicSwap i y) := by
  apply Subtype.ext
  funext t
  let rows := lastSliceEquiv (n+1) (k+1)
  obtain ⟨a,rfl⟩ := rows.surjective t
  cases a with
  | inl s =>
    change ((harmonicLastBranch n k h).symm (x,y)).val (subsetMove i.castSucc (rows (.inl s))) = _
    rw [liftedSwap_top]
    have lhs := congrFun (harmonicLift_omits n k h x y) (subsetMove i s)
    have rhs := congrFun (harmonicLift_omits n k h (harmonicSwap i x) (harmonicSwap i y)) s
    refine lhs.trans (Eq.trans ?_ rhs.symm)
    have hu := congrFun (up_comp_move i y.val) s
    change (inclusionMatrix (n+1) (k+1) *ᵥ y.val) (subsetMove i s) =
      (inclusionMatrix (n+1) (k+1) *ᵥ (harmonicSwap i y).val) s at hu
    simp only [Pi.sub_apply,Pi.smul_apply,hu]
    rfl
  | inr s =>
    change ((harmonicLastBranch n k h).symm (x,y)).val (subsetMove i.castSucc (rows (.inr s))) = _
    rw [liftedSwap_bottom]
    exact (congrFun (harmonicLift_contains n k h x y) (subsetMove i s)).trans
      (congrFun (harmonicLift_contains n k h (harmonicSwap i x) (harmonicSwap i y)) s).symm

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas

noncomputable def readUpper {N k : ℕ} (v : SubsetOfSize (N+1) (k+1) → ℝ) :
    SubsetOfSize N (k+1) → ℝ := fun s => v (lastSliceEquiv N k (.inl s))

noncomputable def readLower {N k : ℕ} (v : SubsetOfSize (N+1) (k+1) → ℝ) :
    SubsetOfSize N k → ℝ := fun s => v (lastSliceEquiv N k (.inr s))

theorem up_reads (N k : ℕ) (v : SubsetOfSize (N+1) (k+1) → ℝ) :
    readUpper (inclusionMatrix (N+1) (k+1) *ᵥ v) = inclusionMatrix N (k+1) *ᵥ readUpper v ∧
    readLower (inclusionMatrix (N+1) (k+1) *ᵥ v) = readUpper v + inclusionMatrix N k *ᵥ readLower v := by
  let e := lastSliceEquiv N k
  let e' := lastSliceEquiv N (k+1)
  have hu := congrArg Matrix.transpose (last_down_blocks N k)
  change (inclusionMatrix (N+1) (k+1)).submatrix e' e =
    (Matrix.fromBlocks (inclusionMatrix N (k+1)).transpose 1 0 (inclusionMatrix N k).transpose).transpose at hu
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one, Matrix.transpose_zero] at hu
  have hv := Matrix.submatrix_mulVec_equiv (inclusionMatrix (N+1) (k+1)) (v ∘ e) e' e
  rw [show (v ∘ e) ∘ e.symm = v by ext x; simp, hu, Matrix.fromBlocks_mulVec,
    Matrix.one_mulVec,Matrix.zero_mulVec,add_zero] at hv
  constructor
  · funext x
    exact (congrFun hv (.inl x)).symm
  · funext x
    exact (congrFun hv (.inr x)).symm

noncomputable def topLift (n k : ℕ) (h : 2*(k+2) ≤ n+2) (x : harmonicSlice n (k+1)) :
    harmonicSlice (n+1) (k+1) := (harmonicLastBranch n k h).symm (x,0)

noncomputable def bottomLift (n k : ℕ) (h : 2*(k+2) ≤ n+2) (y : harmonicSlice n k) :
    harmonicSlice (n+1) (k+1) := (harmonicLastBranch n k h).symm (0,y)

theorem top_upper (n k : ℕ) (h) (x : harmonicSlice n (k+1)) :
    readUpper (topLift n k h x).val = x.val := by
  funext s
  change ((harmonicLastBranch n k h).symm (x,0)).val (lastSliceEquiv (n+1) (k+1) (.inl s)) = x.val s
  simpa using congrFun (harmonicLift_omits n k h x 0) s

theorem top_lower (n k : ℕ) (h) (x : harmonicSlice n (k+1)) :
    readLower (topLift n k h x).val = 0 := harmonicLift_contains n k h x 0

theorem bottom_upper (n k : ℕ) (h) (y : harmonicSlice n k) :
    readUpper (bottomLift n k h y).val =
      -((n+1-2*(k+1) : ℕ) : ℝ)⁻¹ • (inclusionMatrix (n+1) (k+1) *ᵥ y.val) := by
  have he := harmonicLift_omits n k h 0 y
  change _ = 0 - ((n+1-2*(k+1) : ℕ) : ℝ)⁻¹ • _ at he
  funext s
  change ((harmonicLastBranch n k h).symm (0,y)).val (lastSliceEquiv (n+1) (k+1) (.inl s)) = _
  simpa only [zero_sub,neg_smul,Pi.neg_apply] using congrFun he s

theorem bottom_lower (n k : ℕ) (h) (y : harmonicSlice n k) :
    readLower (bottomLift n k h y).val = y.val := harmonicLift_contains n k h 0 y

private theorem lastBits_reads {N k : ℕ} (f : SubsetOfSize (N+2) (k+2) → ℝ)
    (s : SubsetOfSize N (k+2)) (t : SubsetOfSize N (k+1)) (z : SubsetOfSize N k) :
    lastBitsCoordinates f s t z =
      ![readUpper (readUpper f) s, readLower (readUpper f) t,
        readUpper (readLower f) t, readLower (readLower f) z] := rfl

private theorem readUpper_smul {N k : ℕ} (c : ℝ) (v : SubsetOfSize (N+1) (k+1) → ℝ) :
    readUpper (c • v) = c • readUpper v := rfl

theorem readLower_smul {N k : ℕ} (c : ℝ) (v : SubsetOfSize (N+1) (k+1) → ℝ) :
    readLower (c • v) = c • readLower v := rfl

/-- Plugging the actual old harmonic vector into the two recursive mixed
branches produces precisely the four scalar-sector vectors used in
`mixed_swap_orthogonal`. The old top continuation is characterized by its two restrictions. -/
theorem actual_mixed_sectors {n k : ℕ} (h : 2*(k+2) ≤ n+2) (x : harmonicSlice n k) (y : harmonicSlice (n+1) k)
    (hy : readUpper y.val = x.val) (hz : readLower y.val = 0)
    (s : SubsetOfSize (n+1) (k+2)) (t : SubsetOfSize (n+1) (k+1)) (z : SubsetOfSize (n+1) k) :
    let d : ℝ := (n+1-2*(k+1) : ℕ)
    let v := bottomLift (n+1) k (by omega) y
    let w := topLift (n+1) k (by omega) (bottomLift n k h x)
    let u := (inclusionMatrix (n+1) (k+1) *ᵥ x.val) s
    lastBitsCoordinates v.val s t z = mixedTopBottom d u (x.val t) ∧
    lastBitsCoordinates w.val s t z = mixedBottomTop d u (x.val t) := by
  dsimp only
  have hp : n+1+1 - 2*(k+1) = (n+1 - 2*(k+1)) + 1 := by omega
  constructor
  · rw [lastBits_reads,bottom_upper,bottom_lower,readUpper_smul,readLower_smul,
      (up_reads _ _ _).1,(up_reads _ _ _).2,hy,hz,Matrix.mulVec_zero,add_zero,hp]
    funext i
    fin_cases i <;> simp [mixedTopBottom,div_eq_mul_inv] <;> ring
  · rw [lastBits_reads,top_upper,top_lower,bottom_upper,bottom_lower]
    funext i
    fin_cases i <;> simp [mixedBottomTop,readUpper,readLower,div_eq_mul_inv] <;> ring

theorem lastBits_middle {N k : ℕ} (f : SubsetOfSize (N+2) (k+2) → ℝ)
    (s : SubsetOfSize N (k+2)) (t : SubsetOfSize N (k+1)) (z : SubsetOfSize N k) :
    (lastBitsCoordinates f s t z 1 = lastBitsCoordinates f s t z 2) ↔
    readLower (readUpper f) t = readUpper (readLower f) t := Iff.rfl

/-- The two central coordinates agree on two consecutive top lifts. -/
theorem actual_top_top_fixed {n k : ℕ} (h : 2*(k+2) ≤ n+2) (x : harmonicSlice n (k+1))
    (s : SubsetOfSize (n+1) (k+2)) (t : SubsetOfSize (n+1) (k+1)) (z : SubsetOfSize (n+1) k) :
    let v := topLift (n+1) k (by omega) (topLift n k h x)
    swapLastBits (lastBitsCoordinates v.val s t z) = lastBitsCoordinates v.val s t z := by
  dsimp only
  apply swapLastBits_fixed
  apply (lastBits_middle _ _ _ _).mpr
  rw [top_upper,top_lower,top_lower]
  rfl

/-- The same is true on two consecutive bottom lifts. The up operator
contributes the sum of the two old sectors to the lower central coordinate. -/
theorem actual_bottom_bottom_fixed {n k : ℕ} (h : 2*(k+3) ≤ n+3) (x : harmonicSlice n k)
    (s : SubsetOfSize (n+1) (k+3)) (t : SubsetOfSize (n+1) (k+2)) (z : SubsetOfSize (n+1) (k+1)) :
    let v := bottomLift (n+1) (k+1) h (bottomLift n k (by omega) x)
    swapLastBits (lastBitsCoordinates v.val s t z) = lastBitsCoordinates v.val s t z := by
  dsimp only
  apply swapLastBits_fixed
  apply (lastBits_middle _ _ _ _).mpr
  rw [bottom_upper,bottom_lower,readLower_smul,(up_reads _ _ _).2,bottom_upper,bottom_lower]
  let p : ℝ := (n+1-2*(k+1) : ℕ)
  have hp : 1 < p := by dsimp [p]; exact_mod_cast (show 1 < n+1-2*(k+1) by omega)
  have hr : ((n+1+1-2*(k+1+1) : ℕ) : ℝ) = p - 1 := by
    have ha : (n+1+1-2*(k+1+1))+1 = n+1-2*(k+1) := by omega
    have hc : ((n+1+1-2*(k+1+1) : ℕ) : ℝ) + 1 = p := by dsimp [p]; exact_mod_cast ha
    linarith
  rw [hr]
  change -(p-1)⁻¹ * (-(p⁻¹) * _ + _) = -(p⁻¹) * _
  field_simp [show p ≠ 0 by linarith, show p-1 ≠ 0 by linarith]
  ring

theorem fourSector_ext {N k : ℕ} (hk : k+2 ≤ N)
    {f g : SubsetOfSize (N+2) (k+2) → ℝ}
    (h : ∀ s t z, lastBitsCoordinates f s t z = lastBitsCoordinates g s t z) : f = g := by
  have nonempty (j : ℕ) (hj : j ≤ N) : Nonempty (SubsetOfSize N j) :=
    Fintype.card_pos_iff.mp (by simpa [SubsetOfSize] using Nat.choose_pos hj)
  let s₀ := Classical.choice (nonempty (k+2) hk)
  let t₀ := Classical.choice (nonempty (k+1) (by omega))
  let z₀ := Classical.choice (nonempty k (by omega))
  funext x
  obtain ⟨q,rfl⟩ := (lastSliceEquiv (N+1) (k+1)).surjective x
  cases q with
  | inl x =>
    obtain ⟨q,rfl⟩ := (lastSliceEquiv N (k+1)).surjective x
    cases q with
    | inl s => exact congrFun (h s t₀ z₀) 0
    | inr t => exact congrFun (h s₀ t z₀) 1
  | inr x =>
    obtain ⟨q,rfl⟩ := (lastSliceEquiv N k).surjective x
    cases q with
    | inl t => exact congrFun (h s₀ t z₀) 2
    | inr z => exact congrFun (h s₀ t₀ z) 3

private theorem lastBits_add {N k : ℕ} (f g : SubsetOfSize (N+2) (k+2) → ℝ) (s t z) :
    lastBitsCoordinates (f+g) s t z = lastBitsCoordinates f s t z + lastBitsCoordinates g s t z := by
  funext i
  fin_cases i <;> rfl

private theorem lastBits_smul {N k : ℕ} (c : ℝ) (f : SubsetOfSize (N+2) (k+2) → ℝ) (s t z) :
    lastBitsCoordinates (c • f) s t z = c • lastBitsCoordinates f s t z := by
  funext i
  fin_cases i <;> rfl

/-- The actual last adjacent move has Young's two by two action on the two
interior mixed lifts; the second vector is rescaled to the norm of the first. -/
theorem actual_mixed_lastSwap {n k : ℕ} (h : 2*(k+2) ≤ n+2) (x : harmonicSlice n k) (y : harmonicSlice (n+1) k)
    (hy : readUpper y.val = x.val) (hz : readLower y.val = 0) :
    let d : ℝ := (n+1-2*(k+1) : ℕ)
    let b := Real.sqrt (1-(d+1)⁻¹^2)
    let v := bottomLift (n+1) k (by omega) y
    let w := b • topLift (n+1) k (by omega) (bottomLift n k h x)
    harmonicSwap (Fin.last (n+1)) v = (-(d+1)⁻¹) • v + b • w ∧
    harmonicSwap (Fin.last (n+1)) w = b • v + (d+1)⁻¹ • w := by
  let d : ℝ := (n+1-2*(k+1) : ℕ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < n+1-2*(k+1) by omega)
  let b := Real.sqrt (1-(d+1)⁻¹^2)
  let v := bottomLift (n+1) k (by omega) y
  let u := topLift (n+1) k (by omega) (bottomLift n k h x)
  constructor
  · apply Subtype.ext
    change v.val ∘ subsetMove (Fin.last (n+1)) =
      (-(d+1)⁻¹) • v.val + b • (b • u.val)
    apply fourSector_ext (by omega)
    intro s t z
    obtain ⟨hv,hu⟩ := actual_mixed_sectors h x y hy hz s t z
    rw [lastBitsCoordinates_adjacentSwap,lastBits_add,lastBits_smul,lastBits_smul,lastBits_smul]
    change lastBitsCoordinates v.val s t z = _ at hv
    change lastBitsCoordinates u.val s t z = _ at hu
    rw [hv,hu]
    exact (mixed_swap_orthogonal hd _ _).1
  · apply Subtype.ext
    change (b • u.val) ∘ subsetMove (Fin.last (n+1)) =
      b • v.val + (d+1)⁻¹ • (b • u.val)
    apply fourSector_ext (by omega)
    intro s t z
    obtain ⟨hv,hu⟩ := actual_mixed_sectors h x y hy hz s t z
    simp only [lastBitsCoordinates_adjacentSwap,lastBits_add,lastBits_smul]
    change lastBitsCoordinates v.val s t z = _ at hv
    change lastBitsCoordinates u.val s t z = _ at hu
    rw [hv,hu]
    exact (mixed_swap_orthogonal hd _ _).2

noncomputable def normalizeHarmonic {n k : ℕ} (x : harmonicSlice n k) : harmonicSlice n k :=
  (Real.sqrt (harmonicSquareNorm x))⁻¹ • x

private theorem scalar_lastSwap {n k : ℕ} (i : Fin n) (c : ℝ) (x : harmonicSlice n k) :
    harmonicSwap i (c • x) = c • harmonicSwap i x := Subtype.ext rfl

theorem normalized_fixed {n k : ℕ} (i : Fin n) (x : harmonicSlice n k) (h : harmonicSwap i x = x) :
    harmonicSwap i (normalizeHarmonic x) = normalizeHarmonic x := by
  simp only [normalizeHarmonic,scalar_lastSwap,h]

theorem normalized_negated {n k : ℕ} (i : Fin n) (x : harmonicSlice n k) (h : harmonicSwap i x = -x) :
    harmonicSwap i (normalizeHarmonic x) = -normalizeHarmonic x := by
  simp only [normalizeHarmonic,scalar_lastSwap,h,smul_neg]

private theorem scale_mixed_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (S : V → V)
    (linear : ∀ (c : ℝ) x, S (c • x) = c • S x) (v w : V) (a b α β : ℝ)
    (scale : α*b = β) (cols : S v = -a • v + b • (b • w) ∧ S (b • w) = b • v + a • (b • w)) :
    S (α • v) = -a • (α • v) + b • (β • w) ∧
    S (β • w) = b • (α • v) + a • (β • w) := by
  rw [← scale]
  constructor
  · rw [linear,cols.1]
    simp only [smul_add,smul_smul,mul_comm,mul_left_comm]
  · rw [← smul_smul α b w,linear,cols.2]
    simp only [smul_add,smul_smul,mul_comm,mul_left_comm]

/-- The normalization appearing in the actual tableau-indexed basis gives the
positive Young off-diagonal coefficient at the last exchange on both mixed columns. -/
theorem normalized_actual_mixed_lastSwap {n k : ℕ} (h : 2*(k+2) ≤ n+2) (x : harmonicSlice n k) (y : harmonicSlice (n+1) k)
    (hy : readUpper y.val = x.val) (hz : readLower y.val = 0) (hyn : harmonicSquareNorm y = harmonicSquareNorm x) :
    let d : ℝ := (n+1-2*(k+1) : ℕ)
    let b := Real.sqrt (1-(d+1)⁻¹^2)
    let v := normalizeHarmonic (bottomLift (n+1) k (by omega) y)
    let w := normalizeHarmonic (topLift (n+1) k (by omega) (bottomLift n k h x))
    harmonicSwap (Fin.last (n+1)) v = (-(d+1)⁻¹) • v + b • w ∧
    harmonicSwap (Fin.last (n+1)) w = b • v + (d+1)⁻¹ • w := by
  let d : ℝ := (n+1-2*(k+1) : ℕ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < n+1-2*(k+1) by omega)
  let b := Real.sqrt (1-(d+1)⁻¹^2)
  let v := bottomLift (n+1) k (by omega) y
  let w := topLift (n+1) k (by omega) (bottomLift n k h x)
  have step : ((n+1+1-2*(k+1) : ℕ) : ℝ) = d+1 := by
    dsimp [d]
    exact_mod_cast (show n+1+1-2*(k+1) = n+1-2*(k+1)+1 by omega)
  have norm_v : harmonicSquareNorm v = (1+(d+1)⁻¹) * harmonicSquareNorm x := by
    change harmonicSquareNorm ((harmonicLastBranch _ _ _).symm (0, y)) = _
    rw [harmonicLift_bottom_squareNorm,hyn]
    change (1+((n+1+1-2*(k+1) : ℕ) : ℝ)⁻¹) * _ = _
    rw [step]
  have norm_w : harmonicSquareNorm w = (1+d⁻¹) * harmonicSquareNorm x := by
    change harmonicSquareNorm ((harmonicLastBranch _ _ _).symm ((harmonicLastBranch n k h).symm (0,x),0)) = _
    rw [harmonicLift_top_squareNorm,harmonicLift_bottom_squareNorm]
    rfl
  have h₁ : 1 + d⁻¹ = (d+1)/d := by field_simp [hd.ne']
  have h₂ : 1 + (d+1)⁻¹ = (d+2)/(d+1) := by field_simp [show d+1 ≠ 0 by linarith]; ring
  have ratio : b^2 * (1+d⁻¹) = 1+(d+1)⁻¹ := by rw [h₁,h₂]; exact mixed_norm_ratio hd
  have bn : b ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide),zero_mul] at ratio
    have : 0 < 1+(d+1)⁻¹ := by positivity
    linarith
  have hh : harmonicSquareNorm v = b^2 * harmonicSquareNorm w := by
    rw [norm_v,norm_w,← mul_assoc,ratio]
  have roots : Real.sqrt (harmonicSquareNorm v) = b * Real.sqrt (harmonicSquareNorm w) := by
    rw [hh,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.sqrt_nonneg _)]
  apply scale_mixed_pair (harmonicSwap (Fin.last (n+1))) (scalar_lastSwap _)
      v w (d+1)⁻¹ b (Real.sqrt (harmonicSquareNorm v))⁻¹ (Real.sqrt (harmonicSquareNorm w))⁻¹
  · rw [roots,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ bn,mul_one]
  · exact actual_mixed_lastSwap h x y hy hz

/-- At a balanced old prefix the only mixed continuation ends in top-bottom
and transposition acts by minus one because raising the old column gives zero. -/
theorem actual_balanced_lastSwap {n k : ℕ} (h : 2*(k+1) = n+1)
    (x : harmonicSlice n k) (y : harmonicSlice (n+1) k)
    (hy : readUpper y.val = x.val) (hz : readLower y.val = 0) :
    let v := bottomLift (n+1) k (by omega) y
    harmonicSwap (Fin.last (n+1)) v = -v := by
  let v := bottomLift (n+1) k (by omega) y
  have raised := harmonic_raised_of_middle n k h x
  apply Subtype.ext
  change v.val ∘ subsetMove (Fin.last (n+1)) = -v.val
  apply fourSector_ext (by omega)
  intro s t z
  have hp : n+1+1 - 2*(k+1) = 1 := by omega
  have hv : lastBitsCoordinates v.val s t z = mixedTopBottom 0 0 (x.val t) := by
    unfold v
    rw [lastBits_reads,bottom_upper,bottom_lower,readUpper_smul,readLower_smul,
      (up_reads _ _ _).1,(up_reads _ _ _).2,hy,hz,Matrix.mulVec_zero,add_zero,hp,raised]
    funext i
    fin_cases i <;> simp [mixedTopBottom]
  have hn : lastBitsCoordinates (-v.val) s t z = -lastBitsCoordinates v.val s t z := by
    funext i
    fin_cases i <;> rfl
  rw [lastBitsCoordinates_adjacentSwap,hn,hv]
  exact mixed_swap_balanced _

theorem harmonicSwap_top_top {n k : ℕ} (h : 2*(k+2) ≤ n+2) (x : harmonicSlice n (k+1)) :
    let v := topLift (n+1) k (by omega) (topLift n k h x)
    harmonicSwap (Fin.last (n+1)) v = v := by
  apply Subtype.ext
  apply fourSector_ext (by omega)
  intro s t z
  exact (lastBitsCoordinates_adjacentSwap _ s t z).trans (actual_top_top_fixed h x s t z)

theorem harmonicSwap_bottom_bottom {n k : ℕ} (h : 2*(k+3) ≤ n+3) (x : harmonicSlice n k) :
    let v := bottomLift (n+1) (k+1) h (bottomLift n k (by omega) x)
    harmonicSwap (Fin.last (n+1)) v = v := by
  apply Subtype.ext
  apply fourSector_ext (by omega)
  intro s t z
  exact (lastBitsCoordinates_adjacentSwap _ s t z).trans (actual_bottom_bottom_fixed h x s t z)

private theorem raise_constant_empty (N : ℕ) (c : ℝ) :
    inclusionMatrix N 0 *ᵥ (fun _ => c) = fun _ => c := by
  let empty : SubsetOfSize N 0 := ⟨∅, rfl⟩
  let _ : Unique (SubsetOfSize N 0) := ⟨⟨empty⟩,fun s => Subtype.ext (Finset.card_eq_zero.mp s.property)⟩
  funext s
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_unique]
  change (if (∅ : Finset (Fin N)) ⊆ s.val then (1 : ℝ) else 0) * c = c
  rw [if_pos (Finset.empty_subset _),one_mul]

/-- If the first lower-row label is the penultimate label, the next bottom
step gives a degree-two column fixed by their transposition. -/
theorem harmonicSwap_first_bottom_bottom {n : ℕ} (h : 4 ≤ n+3) (x : harmonicSlice (n+1) 0)
    (hu : readUpper x.val = fun _ => -1) (hl : readLower x.val = fun _ => (n:ℝ)+1) :
    let v := bottomLift (n+1) 0 (by omega) x
    harmonicSwap (Fin.last (n+1)) v = v := by
  apply Subtype.ext
  apply fourSector_ext (by omega)
  intro s t z
  apply (lastBitsCoordinates_adjacentSwap _ s t z).trans
  apply swapLastBits_fixed
  apply (lastBits_middle _ _ _ _).mpr
  rw [bottom_upper,bottom_lower,readLower_smul,(up_reads _ _ _).2,hu,hl,raise_constant_empty]
  have hp : n+1+1-2*(0+1) = n := by omega
  rw [hp]
  change -((n:ℝ)⁻¹) * (-1+((n:ℝ)+1)) = -1
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn]
  ring

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Module Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas

/-- Use the actual set of lower-row labels to address a recursive basis vector.
The half-step extension of the bound includes the empty balanced-top branch. -/
noncomputable def ballotHarmonicBasis (n k : ℕ) (h : 2*(k+1) ≤ n+2) :
    Basis (TwoRowPath (n+1) (k+1)) ℝ (harmonicSlice n k) :=
  (recursiveHarmonicBasis n k h).reindex (harmonicPathsToBallot n k)

theorem ballotHarmonicBasis_tableau (n k : ℕ) (h : 2*(k+1) ≤ n+1)
    (T : Tableau (twoRow (n+1) (k+1))) :
    tableauHarmonicBasis n k h T = ballotHarmonicBasis n k (by omega) (twoRowPathEquiv h T) := by
  simp only [tableauHarmonicBasis,ballotHarmonicBasis,Basis.reindex_apply,
    Equiv.symm_trans_apply,Equiv.symm_symm]

theorem ballotHarmonicBasis_first (n : ℕ) (b : Fin n) :
    ballotHarmonicBasis n 0 (by omega) (degreeOnePath n b) = firstHarmonicVector b := by
  rw [ballotHarmonicBasis, recursiveHarmonicBasis, harmonicPathsToBallot]
  simp only [Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  rw [Equiv.cast_symm (harmonicPaths_first n),Equiv.symm_symm,Equiv.apply_symm_apply]
  simp only [firstHarmonicBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Appending a top step is the actual inverse-branch lift of the preceding
vector in the first factor. -/
theorem ballotHarmonicBasis_inl (n k : ℕ) (h : 2*(k+2) ≤ n+2)
    (p : TwoRowPath (n+1) (k+2)) :
    ballotHarmonicBasis (n+1) (k+1) (by omega) (lastBallotEquiv (n+1) (k+1) h (.inl p)) =
    (harmonicLastBranch n k h).symm (ballotHarmonicBasis n (k+1) (by omega) p,0) := by
  unfold ballotHarmonicBasis
  rw [recursiveHarmonicBasis, harmonicPathsToBallot, dif_pos h, dif_pos h]
  simp [Basis.reindex_apply, Basis.map_apply, Basis.prod_apply]
  have hit : HarmonicPaths (n+1) (k+1) = (HarmonicPaths n (k+1) ⊕ HarmonicPaths n k) := by
    simp only [HarmonicPaths,if_pos h]
  rw [Equiv.cast_symm hit,Equiv.symm_symm,Equiv.apply_symm_apply]
  rfl

/-- Appending a bottom step is the inverse-branch lift in the second factor. -/
theorem ballotHarmonicBasis_inr (n k : ℕ) (h : 2*(k+2) ≤ n+2)
    (p : TwoRowPath (n+1) (k+1)) :
    ballotHarmonicBasis (n+1) (k+1) (by omega) (lastBallotEquiv (n+1) (k+1) h (.inr p)) =
    (harmonicLastBranch n k h).symm (0,ballotHarmonicBasis n k (by omega) p) := by
  unfold ballotHarmonicBasis
  rw [recursiveHarmonicBasis, harmonicPathsToBallot, dif_pos h, dif_pos h]
  simp [Basis.reindex_apply, Basis.map_apply, Basis.prod_apply]
  have hit : HarmonicPaths (n+1) (k+1) = (HarmonicPaths n (k+1) ⊕ HarmonicPaths n k) := by
    simp only [HarmonicPaths,if_pos h]
  rw [Equiv.cast_symm hit,Equiv.symm_symm,Equiv.apply_symm_apply]
  rfl

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Finset
open scoped BigOperators Classical

namespace SpanningTreeFormulas

noncomputable def rawBallotVector (n k : ℕ) (p : TwoRowPath (n+1) (k+1)) : harmonicSlice n k :=
  ballotHarmonicBasis n k (by have := ballot_bound p; omega) p

noncomputable def unitBallotVector (n k : ℕ) (p : TwoRowPath (n+1) (k+1)) : harmonicSlice n k :=
  normalizeHarmonic (rawBallotVector n k p)

theorem unitBallotVector_tableau (n k : ℕ) (h : 2*(k+1) ≤ n+1)
    (T : Tableau (twoRow (n+1) (k+1))) :
    normalizedTableauHarmonicBasis n k h T = unitBallotVector n k (twoRowPathEquiv h T) := by
  rw [normalizedTableauHarmonicBasis_apply,ballotHarmonicBasis_tableau]
  rfl

private theorem upper_first_path {n : ℕ} (b : Fin n) :
    lastBallotEquiv (n+1) 0 (by omega) (.inl (degreeOnePath n b)) =
      degreeOnePath (n+1) b.castSucc := by
  apply Subtype.ext
  apply Subtype.ext
  change ({b.succ} : Finset _).map Fin.castSuccEmb = {b.castSucc.succ}
  rw [Finset.map_singleton]
  rfl

/-- Restricting the continuation with a final top step recovers the original
column and zero on the two occupancy sectors, including in degree one. -/
theorem ballotTop_reads (n k : ℕ) (h : 2*(k+1) ≤ n+2) (p : TwoRowPath (n+1) (k+1)) :
    let x := rawBallotVector n k p
    let y := rawBallotVector (n+1) k (lastBallotEquiv (n+1) k h (.inl p))
    readUpper y.val = x.val ∧ readLower y.val = 0 ∧ harmonicSquareNorm y = harmonicSquareNorm x := by
  cases k with
  | zero =>
    obtain ⟨b,rfl⟩ := (degreeOnePath n).surjective p
    simp only [rawBallotVector,upper_first_path,ballotHarmonicBasis_first]
    exact ⟨(firstHarmonicVector_old_branches b).1,(firstHarmonicVector_old_branches b).2, by
      rw [firstHarmonicVector_squareNorm,firstHarmonicVector_squareNorm]; rfl⟩
  | succ k =>
    simp only [rawBallotVector,ballotHarmonicBasis_inl]
    exact ⟨top_upper _ _ h _,top_lower _ _ h _,harmonicLift_top_squareNorm _ _ h _⟩

/-- On both ballot words ending in different rows, the normalized subset
columns have the Young two-by-two matrix, uniformly down to degree two. -/
theorem unitBallotVector_mixed {n k : ℕ} (h : 2*(k+2) ≤ n+2) (p : TwoRowPath (n+1) (k+1)) :
    let T := lastBallotEquiv (n+1) k (by omega) (.inl p)
    let B := lastBallotEquiv (n+1) (k+1) h (.inr p)
    let v := unitBallotVector (n+2) (k+1) (lastBallotEquiv (n+2) (k+1) (by omega) (.inr T))
    let w := unitBallotVector (n+2) (k+1) (lastBallotEquiv (n+2) (k+1) (by omega) (.inl B))
    let d : ℝ := (n+1-2*(k+1) : ℕ)
    let b := Real.sqrt (1-(d+1)⁻¹^2)
    harmonicSwap (Fin.last (n+1)) v = (-(d+1)⁻¹) • v + b • w ∧
    harmonicSwap (Fin.last (n+1)) w = b • v + (d+1)⁻¹ • w := by
  let T := lastBallotEquiv (n+1) k (by omega) (.inl p)
  obtain ⟨hu,hl,hn⟩ := ballotTop_reads n k (by omega) p
  have hm := normalized_actual_mixed_lastSwap h (rawBallotVector n k p)
    (rawBallotVector (n+1) k T) hu hl hn
  simpa only [unitBallotVector,rawBallotVector,ballotHarmonicBasis_inl,
    ballotHarmonicBasis_inr,bottomLift,topLift,T] using hm

theorem unitBallotVector_balanced {n k : ℕ} (h : 2*(k+1)=n+1) (p : TwoRowPath (n+1) (k+1)) :
    let T := lastBallotEquiv (n+1) k (by omega) (.inl p)
    let v := unitBallotVector (n+2) (k+1) (lastBallotEquiv (n+2) (k+1) (by omega) (.inr T))
    harmonicSwap (Fin.last (n+1)) v = -v := by
  let T := lastBallotEquiv (n+1) k (by omega) (.inl p)
  obtain ⟨hu,hl,_⟩ := ballotTop_reads n k (by omega) p
  have hm := actual_balanced_lastSwap h (rawBallotVector n k p) (rawBallotVector (n+1) k T) hu hl
  apply normalized_negated
  simpa only [rawBallotVector,ballotHarmonicBasis_inr,bottomLift,T] using hm

theorem unitBallotVector_top_top {n k : ℕ} (h : 2*(k+2) ≤ n+2) (p : TwoRowPath (n+1) (k+2)) :
    let a := lastBallotEquiv (n+1) (k+1) h (.inl p)
    let v := unitBallotVector (n+2) (k+1) (lastBallotEquiv (n+2) (k+1) (by omega) (.inl a))
    harmonicSwap (Fin.last (n+1)) v = v := by
  apply normalized_fixed
  simpa only [rawBallotVector,ballotHarmonicBasis_inl,topLift] using
    harmonicSwap_top_top h (rawBallotVector n (k+1) p)

theorem unitBallotVector_bottom_bottom {n k : ℕ} (h : 2*(k+3) ≤ n+3) (p : TwoRowPath (n+1) (k+1)) :
    let a := lastBallotEquiv (n+1) (k+1) (by omega) (.inr p)
    let v := unitBallotVector (n+2) (k+2) (lastBallotEquiv (n+2) (k+2) h (.inr a))
    harmonicSwap (Fin.last (n+1)) v = v := by
  apply normalized_fixed
  simpa only [rawBallotVector,ballotHarmonicBasis_inr,bottomLift] using
    harmonicSwap_bottom_bottom h (rawBallotVector n k p)

theorem unitBallotVector_first_bottom_bottom {n : ℕ} (h : 4 ≤ n+3) (p : TwoRowPath (n+1) 0) :
    let a := lastBallotEquiv (n+1) 0 (by omega) (.inr p)
    let v := unitBallotVector (n+2) 1 (lastBallotEquiv (n+2) 1 h (.inr a))
    harmonicSwap (Fin.last (n+1)) v = v := by
  have hp : lastBallotEquiv (n+1) 0 (by omega) (.inr p) = degreeOnePath (n+1) (Fin.last n) := by
    apply Subtype.ext
    apply Subtype.ext
    change insert (Fin.last (n+1)) (p.val.val.map Fin.castSuccEmb) = {(Fin.last n).succ}
    rw [Finset.card_eq_zero.mp p.val.property]
    simp
  apply normalized_fixed
  simpa only [hp,rawBallotVector,ballotHarmonicBasis_inr,ballotHarmonicBasis_first,bottomLift] using
    harmonicSwap_first_bottom_bottom h _ (firstHarmonicVector_new_branches n).1
      (firstHarmonicVector_new_branches n).2

end SpanningTreeFormulas
end

section
open scoped BigOperators Classical

namespace SpanningTreeFormulas

/-- Summing a column supported at its single diagonal entry. -/
theorem sum_one_ballot_entry {P V : Type*} [Fintype P] [DecidableEq P] [AddCommMonoid V] [Module ℝ V]
    (w : P → V) (t : P) (a : ℝ) (c : P → ℝ)
    (hc : ∀ u, c u = if u = t then a else 0) :
    (∑ u, c u • w u) = a • w t := by
  simp [hc,ite_smul]

/-- The mixed column is supported at the given word and its switched word. -/
theorem sum_two_ballot_entries {P V : Type*} [Fintype P] [DecidableEq P] [AddCommMonoid V] [Module ℝ V]
    (w : P → V) (t s : P) (hn : t ≠ s) (a b : ℝ) (c : P → ℝ)
    (hc : ∀ u, c u = if u = t then a else if u = s then b else 0) :
    (∑ u, c u • w u) = a • w t + b • w s := by
  calc
    _ = ∑ u, ((if u = t then a • w u else 0) + (if u = s then b • w u else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hc]
      by_cases ht : u = t
      · subst u
        simp [hn]
      · by_cases hs : u = s <;> simp [ht,hs,Ne.symm hn]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped BigOperators Classical

namespace SpanningTreeFormulas

private theorem axial_eq_remaining (N j : ℕ) (h : 2*j ≤ N) :
    ballotAxial N j = ((N-2*j : ℕ) : ℝ)+1 := by
  unfold ballotAxial
  push_cast [Nat.cast_sub h]
  ring

private theorem distinct_mixed_paths {N j : ℕ} (h : 2*(j+1) ≤ N+1) (p : TwoRowPath N j) :
    ballotAppendBottom (by omega) (ballotAppendTop p) ≠ ballotAppendTop (ballotAppendBottom h p) := by
  intro he
  have mem : Fin.last (N+1) ∈ (ballotAppendBottom (by omega) (ballotAppendTop p)).val.val :=
    Finset.mem_insert_self _ _
  rw [he] at mem
  exact not_last_top _ mem

private def finalColumn (n k : ℕ) (h : 2*(k+2) ≤ n+3) (p : TwoRowPath (n+3) (k+2)) : Prop :=
  harmonicSwap (Fin.last (n+1)) (unitBallotVector (n+2) (k+1) p) =
    ∑ q, ballotGenerator h (Fin.last (n+1)) q p • unitBallotVector (n+2) (k+1) q

private theorem column_TT {n k : ℕ} (h : 2*(k+2) ≤ n+2) (p : TwoRowPath (n+1) (k+2)) :
    finalColumn n k (by omega) (ballotAppendTop (ballotAppendTop p)) := by
  unfold finalColumn
  rw [sum_one_ballot_entry _ _ 1 _ (ballotGenerator_last_TT _ p), one_smul]
  exact unitBallotVector_top_top h p

private theorem column_BB {n k : ℕ} (h : 2*(k+3) ≤ n+3) (p : TwoRowPath (n+1) (k+1)) :
    finalColumn n (k+1) h (ballotAppendBottom h (ballotAppendBottom (by omega) p)) := by
  unfold finalColumn
  rw [sum_one_ballot_entry _ _ 1 _ (ballotGenerator_last_BB _ _ p), one_smul]
  exact unitBallotVector_bottom_bottom h p

private theorem column_first_BB {n : ℕ} (h : 4 ≤ n+3) (p : TwoRowPath (n+1) 0) :
    finalColumn n 0 h (ballotAppendBottom h (ballotAppendBottom (by omega) p)) := by
  unfold finalColumn
  rw [sum_one_ballot_entry _ _ 1 _ (ballotGenerator_last_BB _ _ p), one_smul]
  exact unitBallotVector_first_bottom_bottom h p

private theorem column_mixed {n k : ℕ} (h : 2*(k+2) ≤ n+2) (p : TwoRowPath (n+1) (k+1)) :
    finalColumn n k (by omega) (ballotAppendBottom (by omega) (ballotAppendTop p)) ∧
    finalColumn n k (by omega) (ballotAppendTop (ballotAppendBottom h p)) := by
  have ne := distinct_mixed_paths h p
  have actual := unitBallotVector_mixed h p
  have axial := axial_eq_remaining (n+1) (k+1) (ballot_bound p)
  constructor
  · unfold finalColumn
    rw [sum_two_ballot_entries _ _ _ ne _ _ _ (ballotGenerator_last_TB h p), axial]
    exact actual.1
  · unfold finalColumn
    rw [sum_two_ballot_entries _ _ _ ne.symm _ _ _ (ballotGenerator_last_BT h p), axial]
    exact actual.2.trans (add_comm _ _)

private theorem column_balanced {n k : ℕ} (h : 2*(k+1) = n+1) (p : TwoRowPath (n+1) (k+1)) :
    finalColumn n k (by omega) (ballotAppendBottom (by omega) (ballotAppendTop p)) := by
  unfold finalColumn
  rw [sum_one_ballot_entry _ _ (-1) _ (ballotGenerator_last_balanced h p), neg_one_smul]
  exact unitBallotVector_balanced h p

/-- Every admissible choice of the last two rows is covered, including a shallow
lower row and a balanced prefix for which just one mixed continuation is admissible. -/
theorem final_ballot_column (n k : ℕ) (h : 2*(k+2) ≤ n+3) (p : TwoRowPath (n+3) (k+2)) :
    harmonicSwap (Fin.last (n+1)) (unitBallotVector (n+2) (k+1) p) =
      ∑ q, ballotGenerator h (Fin.last (n+1)) q p • unitBallotVector (n+2) (k+1) q := by
  change finalColumn n k h p
  obtain ⟨u, rfl⟩ := (lastBallotEquiv (n+2) (k+1) h).surjective p
  cases u with
  | inl u =>
    have hu := ballot_bound u
    obtain ⟨v, rfl⟩ := (lastBallotEquiv (n+1) (k+1) hu).surjective u
    cases v with
    | inl v => exact column_TT hu v
    | inr v => exact (column_mixed hu v).2
  | inr u =>
    have hu := ballot_bound u
    obtain ⟨v, rfl⟩ := (lastBallotEquiv (n+1) k hu).surjective u
    cases v with
    | inl v =>
      by_cases more : 2*(k+2) ≤ n+2
      · exact (column_mixed more v).1
      · have hv := ballot_bound v
        exact column_balanced (by omega) v
    | inr v =>
      cases k with
      | zero => exact column_first_BB h v
      | succ k => exact column_BB h v

end SpanningTreeFormulas
end

section
open scoped BigOperators Classical

namespace SpanningTreeFormulas

variable {A B C V W : Type*} [Fintype A] [Fintype B] [Fintype C]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- An old column supported on one branch stays a single branch after transport. -/
theorem sum_column_inl (e : A ⊕ B ≃ C) (L : V →ₗ[ℝ] W) (v : A → V) (w : C → W)
    (a : A → ℝ) (c : C → ℝ) (hv : ∀ x, w (e (.inl x)) = L (v x))
    (ha : ∀ x, c (e (.inl x)) = a x) (hz : ∀ y, c (e (.inr y)) = 0) :
    L (∑ x, a x • v x) = ∑ z, c z • w z := by
  rw [← e.sum_comp (fun z => c z • w z), Fintype.sum_sum_type]
  simp only [ha, hz, hv, zero_smul, Finset.sum_const_zero, add_zero, map_sum, map_smul]

theorem sum_column_inr (e : A ⊕ B ≃ C) (L : V →ₗ[ℝ] W) (v : B → V) (w : C → W)
    (a : B → ℝ) (c : C → ℝ) (hv : ∀ y, w (e (.inr y)) = L (v y))
    (hz : ∀ x, c (e (.inl x)) = 0) (ha : ∀ y, c (e (.inr y)) = a y) :
    L (∑ y, a y • v y) = ∑ z, c z • w z := by
  rw [← e.sum_comp (fun z => c z • w z), Fintype.sum_sum_type]
  simp only [ha, hz, hv, zero_smul, Finset.sum_const_zero, zero_add, map_sum, map_smul]

/-- A fixed squared-norm factor makes the lift of unit vectors linear on their span. -/
theorem norm_scale_linear (L : V →ₗ[ℝ] W) (q : V → ℝ) (r : W → ℝ)
    (d : ℝ) (hd : 0 ≤ d) (hscale : ∀ x, r (L x) = d * q x) (v : V) :
    (Real.sqrt (r (L v)))⁻¹ • L v =
      ((Real.sqrt d)⁻¹ • L) ((Real.sqrt (q v))⁻¹ • v) := by
  rw [hscale, Real.sqrt_mul hd, mul_inv_rev, LinearMap.smul_apply, map_smul, smul_smul, mul_comm]

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix
open scoped Classical BigOperators

namespace SpanningTreeFormulas

noncomputable def normalizedBallotVector (n k : ℕ) (h : 2*(k+1) ≤ n+2)
    (p : TwoRowPath (n+1) (k+1)) : harmonicSlice n k :=
  let v := ballotHarmonicBasis n k h p
  (Real.sqrt (harmonicSquareNorm v))⁻¹ • v

private noncomputable def upperBranchLinear (n k : ℕ) (h : 2*(k+2) ≤ n+2) :
    harmonicSlice n (k+1) →ₗ[ℝ] harmonicSlice (n+1) (k+1) :=
  (harmonicLastBranch n k h).symm.toLinearMap.comp (LinearMap.inl ℝ _ _)

private noncomputable def lowerBranchLinear (n k : ℕ) (h : 2*(k+2) ≤ n+2) :
    harmonicSlice n k →ₗ[ℝ] harmonicSlice (n+1) (k+1) :=
  (harmonicLastBranch n k h).symm.toLinearMap.comp (LinearMap.inr ℝ _ _)

private noncomputable def scaledLowerBranch (n k : ℕ) (h : 2*(k+2) ≤ n+2) :
    harmonicSlice n k →ₗ[ℝ] harmonicSlice (n+1) (k+1) :=
  (Real.sqrt (1+(((n+1-2*(k+1) : ℕ) : ℝ))⁻¹))⁻¹ • lowerBranchLinear n k h

private theorem normalize_inl (n k : ℕ) (h : 2*(k+2) ≤ n+2) (p : TwoRowPath (n+1) (k+2)) :
    normalizedBallotVector (n+1) (k+1) (by omega) (lastBallotEquiv (n+1) (k+1) h (.inl p)) =
      upperBranchLinear n k h (normalizedBallotVector n (k+1) (by omega) p) := by
  simp only [normalizedBallotVector, ballotHarmonicBasis_inl, harmonicLift_top_squareNorm, map_smul]
  rfl

private theorem normalize_inr (n k : ℕ) (h : 2*(k+2) ≤ n+2) (p : TwoRowPath (n+1) (k+1)) :
    normalizedBallotVector (n+1) (k+1) (by omega) (lastBallotEquiv (n+1) (k+1) h (.inr p)) =
      scaledLowerBranch n k h (normalizedBallotVector n k (by omega) p) := by
  simp only [normalizedBallotVector, ballotHarmonicBasis_inr]
  apply norm_scale_linear (lowerBranchLinear n k h) harmonicSquareNorm harmonicSquareNorm
    (1+(((n+1-2*(k+1) : ℕ) : ℝ))⁻¹) (by positivity)
  intro x
  exact harmonicLift_bottom_squareNorm n k h x

private theorem upperBranch_swap (n k : ℕ) (h : 2*(k+2) ≤ n+2) (i : Fin n)
    (v : harmonicSlice n (k+1)) :
    harmonicSwap i.castSucc (upperBranchLinear n k h v) = upperBranchLinear n k h (harmonicSwap i v) := by
  have hz : harmonicSwap i (0 : harmonicSlice n k) = 0 := Subtype.ext rfl
  simpa only [upperBranchLinear, LinearMap.comp_apply, LinearMap.inl_apply,
    LinearEquiv.coe_coe, hz] using harmonicSwap_old_lift n k h i v 0

private theorem lowerBranch_swap (n k : ℕ) (h : 2*(k+2) ≤ n+2) (i : Fin n)
    (v : harmonicSlice n k) :
    harmonicSwap i.castSucc (scaledLowerBranch n k h v) =
      scaledLowerBranch n k h (harmonicSwap i v) := by
  have hz : harmonicSwap i (0 : harmonicSlice n (k+1)) = 0 := Subtype.ext rfl
  have he : harmonicSwap i.castSucc (lowerBranchLinear n k h v) =
      lowerBranchLinear n k h (harmonicSwap i v) := by
    simpa only [lowerBranchLinear, LinearMap.comp_apply, LinearMap.inr_apply,
      LinearEquiv.coe_coe, hz] using harmonicSwap_old_lift n k h i 0 v
  have scalar (c : ℝ) (x : harmonicSlice (n+1) (k+1)) :
      harmonicSwap i.castSucc (c • x) = c • harmonicSwap i.castSucc x := Subtype.ext rfl
  simp only [scaledLowerBranch, LinearMap.smul_apply, scalar, he]

theorem old_column_inl (n k : ℕ) (h : 2*(k+2) ≤ n+2) (i : Fin n)
    (p : TwoRowPath (n+1) (k+2)) (a : TwoRowPath (n+1) (k+2) → ℝ)
    (c : TwoRowPath (n+2) (k+2) → ℝ)
    (ha : ∀ q, c (lastBallotEquiv (n+1) (k+1) h (.inl q)) = a q)
    (hz : ∀ q, c (lastBallotEquiv (n+1) (k+1) h (.inr q)) = 0)
    (old : harmonicSwap i (normalizedBallotVector n (k+1) (by omega) p) =
      ∑ q, a q • normalizedBallotVector n (k+1) (by omega) q) :
    harmonicSwap i.castSucc (normalizedBallotVector (n+1) (k+1) (by omega)
      (lastBallotEquiv (n+1) (k+1) h (.inl p))) =
        ∑ q, c q • normalizedBallotVector (n+1) (k+1) (by omega) q := by
  rw [normalize_inl, upperBranch_swap, old]
  exact sum_column_inl _ _ _ _ a c (normalize_inl n k h) ha hz

theorem old_column_inr (n k : ℕ) (h : 2*(k+2) ≤ n+2) (i : Fin n)
    (p : TwoRowPath (n+1) (k+1)) (a : TwoRowPath (n+1) (k+1) → ℝ)
    (c : TwoRowPath (n+2) (k+2) → ℝ)
    (hz : ∀ q, c (lastBallotEquiv (n+1) (k+1) h (.inl q)) = 0)
    (ha : ∀ q, c (lastBallotEquiv (n+1) (k+1) h (.inr q)) = a q)
    (old : harmonicSwap i (normalizedBallotVector n k (by omega) p) =
      ∑ q, a q • normalizedBallotVector n k (by omega) q) :
    harmonicSwap i.castSucc (normalizedBallotVector (n+1) (k+1) (by omega)
      (lastBallotEquiv (n+1) (k+1) h (.inr p))) =
        ∑ q, c q • normalizedBallotVector (n+1) (k+1) (by omega) q := by
  rw [normalize_inr, lowerBranch_swap, old]
  exact sum_column_inr _ _ _ _ a c (normalize_inr n k h) hz ha

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix Module
open scoped Classical BigOperators

namespace SpanningTreeFormulas

/-- An action on the basis columns of a single harmonic layer gives its Young block. -/
theorem harmonic_spectrum_of_columns {n k : ℕ} (w : Shape (n+1))
    (b : Basis (Tableau w) ℝ (harmonicSlice n k))
    (columns : ∀ (i : Fin n) (T : Tableau w),
      (moveMatrix (subsetMove (k := k+1) i)).mulVec (b T).val =
        ∑ U, generator w i U T • (b U).val) :
    (harmonicSliceOperator n k).charpoly = (-(∑ i : Fin n, (1 - generator w i))).charpoly := by
  let B := -(∑ i : Fin n, (1 - generator w i))
  have operator : harmonicSliceOperator n k = Matrix.toLinAlgEquiv b B := by
    apply b.ext
    intro T
    apply Subtype.ext
    change (-((adjacentSubsetGraph n (k+1)).lapMatrix ℝ)).mulVec (b T).val =
      ((Matrix.toLinAlgEquiv b B) (b T)).val
    rw [adjacentSubsetGraph_lapMatrix]
    simp only [B, Matrix.neg_mulVec, Matrix.sum_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      columns, map_neg, map_sum, map_sub, map_one, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.sub_apply, Module.End.one_apply, Matrix.toLinAlgEquiv_self,
      Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_sub, Submodule.coe_smul]
  rw [operator]
  exact Matrix.charpoly_toLin B b

/-- A basis for each new degree, on which every adjacent exchange has its prescribed
tableau columns, closes the registered statement for every subset size. -/
theorem slice_spectrum_of_harmonic_columns
    (basis : ∀ n k, 2*(k+1) ≤ n+1 →
      ∃ b : Basis (Tableau (twoRow (n+1) (k+1))) ℝ (harmonicSlice n k),
        ∀ (i : Fin n) T, (moveMatrix (subsetMove (k := k+1) i)).mulVec (b T).val =
          ∑ U, generator (twoRow (n+1) (k+1)) i U T • (b U).val) : OMA.R_mo_506164_R1.H4 := by
  intro n
  apply adjacent_slice_spectrum_of_harmonic_blocks
  intro j hj hbound
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨b,hb⟩ := basis n k hbound
  exact harmonic_spectrum_of_columns _ b hb

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164 Matrix
open scoped Classical BigOperators

namespace SpanningTreeFormulas

/-- All adjacent transpositions on one harmonic degree in the normalized
ballot-path basis, with the exact coefficients of Young's orthogonal form. -/
def BallotColumnFormula (n k : ℕ) (h : 2*(k+1) ≤ n+1) : Prop :=
  ∀ (i : Fin n) (p : TwoRowPath (n+1) (k+1)),
    harmonicSwap i (normalizedBallotVector n k (by omega) p) =
      ∑ q, ballotGenerator h i q p • normalizedBallotVector n k (by omega) q

theorem normalizedTableau_eq_ballot (n k : ℕ) (h : 2*(k+1) ≤ n+1)
    (T : Tableau (twoRow (n+1) (k+1))) :
    normalizedTableauHarmonicBasis n k h T =
      normalizedBallotVector n k (by omega) (twoRowPathEquiv h T) := by
  rw [normalizedTableauHarmonicBasis_apply, ballotHarmonicBasis_tableau]
  rfl

private theorem ballot_sum_reindex (n k : ℕ) (h : 2*(k+1) ≤ n+1) (i : Fin n)
    (T : Tableau (twoRow (n+1) (k+1))) :
    (∑ q, ballotGenerator h i q (twoRowPathEquiv h T) • normalizedBallotVector n k (by omega) q) =
      ∑ U, generator (twoRow (n+1) (k+1)) i U T • normalizedTableauHarmonicBasis n k h U := by
  rw [← (twoRowPathEquiv h).sum_comp]
  simp only [ballotGenerator, Equiv.symm_apply_apply, normalizedTableau_eq_ballot]

/-- The path column identity is equivalent to the matrix column identity in
the original tableau basis for every degree and every adjacent exchange. -/
theorem ballot_columns_iff_tableau_columns (n k : ℕ) (h : 2*(k+1) ≤ n+1) :
    BallotColumnFormula n k h ↔
      ∀ (i : Fin n) (T : Tableau (twoRow (n+1) (k+1))),
        (moveMatrix (subsetMove (k := k+1) i)) *ᵥ (normalizedTableauHarmonicBasis n k h T).val =
          ∑ U, generator (twoRow (n+1) (k+1)) i U T • (normalizedTableauHarmonicBasis n k h U).val := by
  constructor
  · intro hc i T
    have he := hc i (twoRowPathEquiv h T)
    rw [ballot_sum_reindex, ← normalizedTableau_eq_ballot] at he
    rw [moveMatrix_mulVec_eq]
    simpa only [harmonicSwap,Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val he
  · intro hc i p
    obtain ⟨T,rfl⟩ := (twoRowPathEquiv h).surjective p
    rw [ballot_sum_reindex, ← normalizedTableau_eq_ballot]
    apply Subtype.ext
    simpa only [harmonicSwap,moveMatrix_mulVec_eq,Submodule.coe_sum,Submodule.coe_smul] using hc i T

theorem first_ballot_columns (n : ℕ) (h : 2 ≤ n+1) : BallotColumnFormula n 0 h :=
  (ballot_columns_iff_tableau_columns n 0 h).mpr (normalized_firstSlice_action h)

/-- Establishing the ballot column formulas in every admissible degree closes
the registered spectral factorization of the adjacent subset graph. -/
theorem slice_spectrum_of_ballot_columns
    (columns : ∀ n k h, BallotColumnFormula n k h) : OMA.R_mo_506164_R1.H4 := by
  apply slice_spectrum_of_harmonic_columns
  intro n k h
  exact ⟨normalizedTableauHarmonicBasis n k h,
    (ballot_columns_iff_tableau_columns n k h).mp (columns n k h)⟩

end SpanningTreeFormulas
end

section
open OMA.S_mo_506164
open scoped BigOperators Classical

namespace SpanningTreeFormulas

/-- Restriction to the previous label set handles old exchanges, and the
last-two-row calculation handles the remaining exchange at every size. -/
theorem all_ballot_columns (n : ℕ) : ∀ k h, BallotColumnFormula n k h := by
  induction n with
  | zero =>
    intro k h i
    exact Fin.elim0 i
  | succ n ih =>
    intro k h
    cases k with
    | zero => exact first_ballot_columns _ h
    | succ k =>
      intro i p
      induction i using Fin.lastCases with
      | last =>
        cases n with
        | zero => omega
        | succ n => exact final_ballot_column n k h p
      | cast i =>
        obtain ⟨u, rfl⟩ := (lastBallotEquiv (n+1) (k+1) h).surjective p
        cases u with
        | inl p =>
          have hp := ballot_bound p
          apply old_column_inl n k h i p (fun q => ballotGenerator hp i q p)
          · exact fun q => ballotGenerator_top_top hp i q p
          · exact fun q => ballotGenerator_bottom_top h i q p
          · exact ih (k+1) hp i p
        | inr p =>
          have hp := ballot_bound p
          apply old_column_inr n k h i p (fun q => ballotGenerator hp i q p)
          · exact fun q => ballotGenerator_top_bottom h i q p
          · exact fun q => ballotGenerator_bottom_bottom h i q p
          · exact ih k hp i p

theorem complete_adjacent_subset_spectrum : OMA.R_mo_506164_R1.H4 :=
  slice_spectrum_of_ballot_columns all_ballot_columns

end SpanningTreeFormulas
end

theorem OMA.solution : OMA.R_mo_506164_R1.H4 :=
  SpanningTreeFormulas.complete_adjacent_subset_spectrum
