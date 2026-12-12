import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1

-- Credit: @dywsy21
-- uses note #2443107 by @para1lel
-- uses note #2443054 by @ordinarybob

/-
A rectangle with one longer row needs only two cases. If there are at least
as many lower rows as full columns, use the modified cyclic array for every
length of the overhang. Otherwise the ordinary cyclic array suffices.
-/

namespace LatinOverhang

open SimpleGraph BigOperators

/-- In a partition into cliques, suppose every part containing a late vertex
also contains every early color. Map a competing union into the early vertices.
Keep the entirely early parts fixed. In each other part, send a member of the
i-th independent set to the vertex of color i in that part. -/
theorem union_le_early {V : Type} [Fintype V] {G : SimpleGraph V}
    (C : G.Coloring ℕ) (k : ℕ) (p : V → ℕ)
    (clique : ∀ x y, p x = p y → x ≠ y → G.Adj x y)
    (sat : ∀ x, k ≤ C x → ∀ a, a < k → ∃ y, p y = p x ∧ C y = a)
    (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) :
    (⋃ i, f i).ncard ≤ {x | C x < k}.ncard := by
  classical
  let S := ⋃ i, f i
  let T := {x | C x < k}
  let late (b : ℕ) := ∃ z, p z = b ∧ k ≤ C z
  have pick (x : S) : ∃ y : T, p y.val = p x.val ∧
      (late (p x.val) → ∃ i : Fin k, x.val ∈ f i ∧ C y.val = i.val) ∧
      (¬ late (p x.val) → y.val = x.val) := by
    by_cases h : late (p x.val)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.property
      obtain ⟨z, hz, hzk⟩ := h
      obtain ⟨y, hy, hyi⟩ := sat z hzk i.val i.isLt
      exact ⟨⟨y, hyi.trans_lt i.isLt⟩, hy.trans hz, fun _ => ⟨i, hi, hyi⟩,
        fun hn => (hn ⟨z, hz, hzk⟩).elim⟩
    · have hx : C x.val < k := lt_of_not_ge fun hle => h ⟨x.val, rfl, hle⟩
      exact ⟨⟨x.val, hx⟩, rfl, fun hl => (h hl).elim, fun _ => rfl⟩
  choose g hg using pick
  apply Nat.card_le_card_of_injective g
  intro x y he
  apply Subtype.ext
  have hx := hg x
  have hy := hg y
  rw [he] at hx
  have hp := hx.1.symm.trans hy.1
  by_cases h : late (p x.val)
  · obtain ⟨i, hxi, hi⟩ := hx.2.1 h
    obtain ⟨j, hyj, hj⟩ := hy.2.1 (hp ▸ h)
    have hij : i = j := Fin.ext (hi.symm.trans hj)
    subst j
    by_contra hne
    exact hf i hxi hyj hne (clique _ _ hp hne)
  · exact (hx.2.2 h).symm.trans (hy.2.2 (hp ▸ h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.lean#L51-L138 (via LTS Wiki)
/-- The partition may change with the prefix length. -/
theorem cds_of_partitions {V : Type} [Fintype V] {G : SimpleGraph V}
    (C : G.Coloring ℕ)
    (parts : ∀ k : ℕ, ∃ p : V → ℕ,
      (∀ x y, p x = p y → x ≠ y → G.Adj x y) ∧
      ∀ x, k ≤ C x → ∀ a, a < k → ∃ y, p y = p x ∧ C y = a) :
    G.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  have early : (⋃ i : Fin k, C.colorClass i.val) = {x | C x < k} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact (show C x = i.val from hi).trans_lt i.isLt
    · exact fun hx => Set.mem_iUnion.mpr ⟨⟨C x, hx⟩, rfl⟩
  have hsum : {x | C x < k}.ncard = ∑ i < k, (C.colorClass i).ncard := by
    rw [← early, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  rw [← hsum, indepNumK]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _,
    congrArg Set.ncard early⟩, ?_⟩
  rintro n ⟨f, hf, rfl⟩
  obtain ⟨p, clique, sat⟩ := parts k
  exact union_le_early C k p clique sat f hf


/-- The diagram has n rows below the top, m full columns and t extra cells. -/
def Inside (n m t i j : ℕ) : Prop :=
  i ≤ n ∧ j < m + t ∧ (i = 0 ∨ j < m)

/-- A proper array with a certifying partition for each prefix. -/
structure Certificate (n m t : ℕ) (c : ℕ → ℕ → ℕ) : Prop where
  rows : ∀ i j l, Inside n m t i j → Inside n m t i l → c i j = c i l → j = l
  cols : ∀ i r j, Inside n m t i j → Inside n m t r j → c i j = c r j → i = r
  parts : ∀ k : ℕ, ∃ p : ℕ → ℕ → ℕ,
    (∀ i j r l, Inside n m t i j → Inside n m t r l → p i j = p r l → i = r ∨ j = l) ∧
    ∀ i j, Inside n m t i j → k ≤ c i j → ∀ a, a < k →
      ∃ r l, Inside n m t r l ∧ p r l = p i j ∧ c r l = a

variable {n m t : ℕ} {c : ℕ → ℕ → ℕ}

theorem Certificate.cds (h : Certificate n m t c) (μ : YoungDiagram)
    (shape : ∀ i j, (i, j) ∈ μ ↔ Inside n m t i j) : μ.toSimpleGraph.CDSColorable := by
  have adj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    grind
  have cell (x : μ.Cell) : Inside n m t x.val.1 x.val.2 := (shape _ _).mp x.property
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => c x.val.1 x.val.2) (by
    intro x y ha he
    obtain ⟨hne, hline⟩ := (adj x y).mp ha
    apply hne
    apply Subtype.ext
    have hx := cell x
    rcases hline with hr | hc
    · rw [hr] at hx he
      exact Prod.ext hr (h.rows _ _ _ hx (cell y) he)
    · rw [hc] at hx he
      exact Prod.ext (h.cols _ _ _ hx (cell y) he) hc)
  apply cds_of_partitions C
  intro k
  obtain ⟨p, line, sat⟩ := h.parts k
  refine ⟨fun x => p x.val.1 x.val.2, ?_, ?_⟩
  · intro x y hp hne
    exact (adj x y).mpr ⟨hne, line _ _ _ _ (cell x) (cell y) hp⟩
  · intro x hx a ha
    obtain ⟨r, l, hb, hp, hc⟩ := sat _ _ (cell x) hx a ha
    exact ⟨⟨(r, l), (shape _ _).mpr hb⟩, hp, hc⟩

/-- Addition of two residues below d, with at most one wrap. -/
def cyc (d a b : ℕ) : ℕ := if a + b < d then a + b else a + b - d

theorem cyc_lt {d a b : ℕ} (ha : a < d) (hb : b < d) : cyc d a b < d := by
  unfold cyc
  split <;> omega

theorem cyc_left {d a b x : ℕ} (ha : a < d) (hb : b < d)
    (he : cyc d x a = cyc d x b) : a = b := by
  unfold cyc at he
  split_ifs at he <;> omega

theorem cyc_right {d a b x : ℕ} (ha : a < d) (hb : b < d)
    (he : cyc d a x = cyc d b x) : a = b := by
  unfold cyc at he
  split_ifs at he <;> omega

theorem cyc_hit {d a x : ℕ} (ha : a < d) (hx : x < d) :
    ∃ b, b < d ∧ cyc d x b = a := by
  by_cases h : x ≤ a
  · refine ⟨a - x, by omega, ?_⟩
    unfold cyc
    split <;> omega
  · refine ⟨a + d - x, by omega, ?_⟩
    unfold cyc
    split <;> omega

theorem cyc_comm (d a b : ℕ) : cyc d a b = cyc d b a := by
  simp only [cyc, Nat.add_comm a b]

/-- List the even residues first and then the odd ones. This is doubling
modulo n for odd n, with a correction after halfway for even n. -/
def shift (n j : ℕ) : ℕ :=
  if j < (n + 1) / 2 then 2 * j else 2 * (j - (n + 1) / 2) + 1

theorem shift_lt {j : ℕ} (hj : j < n) : shift n j < n := by
  unfold shift
  split <;> omega

theorem shift_inj {j l : ℕ} (he : shift n j = shift n l) : j = l := by
  unfold shift at he
  split_ifs at he <;> omega

/-- Two collisions with top colors in a single row must be in the same column.
The positive tail excludes the last column of the n-square from a collision. -/
theorem collision {r j l : ℕ} (ht : 0 < t) (hr : r < n) (hj : j < n) (hl : l < n)
    (hj' : cyc n r (shift n j) = t + j) (hl' : cyc n r (shift n l) = t + l) : j = l := by
  have h₁ := cyc_lt hr (shift_lt hj)
  have h₂ := cyc_lt hr (shift_lt hl)
  rw [hj'] at h₁
  rw [hl'] at h₂
  unfold cyc shift at hj' hl'
  split_ifs at hj' hl' <;> omega


/-- When n < m, every row is a cyclic permutation of the first m colors
on its rectangular part. The tail continues the top row in order. -/
def wide (m i j : ℕ) : ℕ := if j < m then cyc m i j else j

theorem wide_cert (hn : n < m) : Certificate n m t (wide m) := by
  constructor
  · intro i j l hj _ he
    have hi := hj.1.trans_lt hn
    unfold wide at he
    split_ifs at he
    · exact cyc_left (by assumption) (by assumption) he
    · have := cyc_lt hi (show j < m by assumption)
      omega
    · have := cyc_lt hi (show l < m by assumption)
      omega
    · exact he
  · intro i r j hi hr he
    by_cases hj : j < m
    · simp only [wide, if_pos hj] at he
      exact cyc_right (hi.1.trans_lt hn) (hr.1.trans_lt hn) he
    · exact (hi.2.2.resolve_right hj).trans (hr.2.2.resolve_right hj).symm
  · intro k
    refine ⟨fun i _ => i, fun _ _ _ _ _ _ he => Or.inl he, ?_⟩
    intro i j h hk a ha
    have hi := h.1.trans_lt hn
    by_cases ham : a < m
    · obtain ⟨b, hb, he⟩ := cyc_hit ham hi
      exact ⟨i, b, ⟨h.1, by omega, Or.inr hb⟩, rfl, by simp [wide, hb, he]⟩
    · have hj : ¬ j < m := by
        intro hj
        rw [wide, if_pos hj] at hk
        exact ham (ha.trans (hk.trans_lt (cyc_lt hi hj)))
      rw [wide, if_neg hj] at hk
      exact ⟨i, a, ⟨h.1, ha.trans (hk.trans_lt h.2.1), Or.inl (h.2.2.resolve_right hj)⟩,
        rfl, if_neg ham⟩

/-- For m ≤ n, replace precisely the entries which would repeat the
top color in their column. The new color n was absent in the lower array. -/
def edit (n t r j : ℕ) : ℕ :=
  if cyc n r (shift n j) = t + j then n else cyc n r (shift n j)

theorem edit_le {r j : ℕ} (hr : r < n) (hj : j < n) : edit n t r j ≤ n := by
  have := cyc_lt hr (shift_lt hj)
  unfold edit
  split <;> omega

theorem edit_ne {r j : ℕ} (hr : r < n) (hj : j < n) : edit n t r j ≠ t + j := by
  have := cyc_lt hr (shift_lt hj)
  unfold edit
  split <;> omega

theorem edit_row {r j l : ℕ} (ht : 0 < t) (hr : r < n) (hj : j < n) (hl : l < n)
    (he : edit n t r j = edit n t r l) : j = l := by
  have h₁ := cyc_lt hr (shift_lt hj)
  have h₂ := cyc_lt hr (shift_lt hl)
  unfold edit at he
  split_ifs at he
  · exact collision ht hr hj hl (by assumption) (by assumption)
  · omega
  · omega
  · exact shift_inj (cyc_left (shift_lt hj) (shift_lt hl) he)

theorem edit_col {r s j : ℕ} (hr : r < n) (hs : s < n) (hj : j < n)
    (he : edit n t r j = edit n t s j) : r = s := by
  have h₁ := cyc_lt hr (shift_lt hj)
  have h₂ := cyc_lt hs (shift_lt hj)
  apply cyc_right (x := shift n j) hr hs
  unfold edit at he
  split_ifs at he <;> omega

def tall (n m t i j : ℕ) : ℕ :=
  if i = 0 then (if j < m then t + j else j - m) else edit n t (i - 1) j

theorem tall_row (hm : m ≤ n) (ht : 0 < t) (i j l : ℕ)
    (hj : Inside n m t i j) (hl : Inside n m t i l)
    (he : tall n m t i j = tall n m t i l) : j = l := by
  unfold Inside at hj hl
  by_cases hi : i = 0
  · simp only [tall, if_pos hi] at he
    split_ifs at he <;> omega
  · simp only [tall, if_neg hi] at he
    exact edit_row ht (by omega) (by omega) (by omega) he

theorem tall_col (hm : m ≤ n) (i r j : ℕ)
    (hi : Inside n m t i j) (hr : Inside n m t r j)
    (he : tall n m t i j = tall n m t r j) : i = r := by
  unfold Inside at hi hr
  by_cases hj : j < m
  · have hjn := hj.trans_le hm
    have hi' : i - 1 < n := by omega
    have hr' : r - 1 < n := by omega
    simp only [tall, if_pos hj] at he
    split_ifs at he
    · omega
    · exact (edit_ne hr' hjn he.symm).elim
    · exact (edit_ne hi' hjn he).elim
    · have := edit_col hi' hr' hjn he
      omega
  · omega


/-- Every full column still realizes all colors below n. A displaced
color occurs at the top of its column. -/
theorem tall_column_hit {j a : ℕ} (hm : m ≤ n) (hj : j < m) (ha : a < n) :
    ∃ i, Inside n m t i j ∧ tall n m t i j = a := by
  by_cases he : a = t + j
  · exact ⟨0, ⟨by omega, by omega, Or.inl rfl⟩, by simp [tall, hj, he]⟩
  · obtain ⟨r, hr, hr'⟩ := cyc_hit ha (shift_lt (hj.trans_le hm))
    rw [cyc_comm] at hr'
    exact ⟨r + 1, ⟨by omega, by omega, Or.inr hj⟩, by simp [tall, edit, hr', he]⟩

theorem tall_tail (n m t a : ℕ) : tall n m t 0 (m + a) = a := by
  simp [tall]

theorem tall_top_hit {a : ℕ} (ha : a < m + t) :
    ∃ j, Inside n m t 0 j ∧ tall n m t 0 j = a := by
  by_cases hat : a < t
  · exact ⟨m + a, ⟨by omega, by omega, Or.inl rfl⟩, tall_tail _ _ _ _⟩
  · refine ⟨a - t, ⟨by omega, by omega, Or.inl rfl⟩, ?_⟩
    rw [tall, if_pos rfl, if_pos (show a - t < m by omega)]
    omega

/-- Up through n colors use full columns and the tail. From n+1 on,
all lower rows are entirely early and the top row realizes each color below m+t. -/
theorem tall_cert (hm : m ≤ n) (ht : 0 < t) : Certificate n m t (tall n m t) := by
  refine ⟨tall_row hm ht, tall_col hm, ?_⟩
  intro k
  by_cases hk : k ≤ n
  · refine ⟨fun _ j => min j m, ?_, ?_⟩
    · intro i j r l hij hrl he
      unfold Inside at hij hrl
      change min j m = min l m at he
      omega
    · intro i j hij hlate a ha
      by_cases hj : j < m
      · obtain ⟨r, hr, hc⟩ := tall_column_hit (t := t) hm hj (ha.trans_le hk)
        exact ⟨r, j, hr, rfl, hc⟩
      · have hi := hij.2.2.resolve_right hj
        have hjt := hij.2.1
        simp only [tall, if_pos hi, if_neg hj] at hlate
        refine ⟨0, m + a, ⟨by omega, by omega, Or.inl rfl⟩, ?_, tall_tail _ _ _ _⟩
        change min (m + a) m = min j m
        omega
  · refine ⟨fun i _ => i, fun _ _ _ _ _ _ he => Or.inl he, ?_⟩
    intro i j hij hlate a ha
    unfold Inside at hij
    have hi : i = 0 := by
      by_contra hne
      rw [tall, if_neg hne] at hlate
      have := edit_le (t := t) (show i - 1 < n by omega) (show j < n by omega)
      omega
    subst i
    have hat : a < m + t := by
      rw [tall, if_pos rfl] at hlate
      split at hlate <;> omega
    obtain ⟨l, hl, hc⟩ := tall_top_hit (n := n) hat
    exact ⟨0, l, hl, rfl, hc⟩

end LatinOverhang

open LatinOverhang

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1.H1 := by
  intro μ hover flat
  obtain ⟨hm, hw, _⟩ := hover
  let n := μ.colLen 0 - 1
  let m := μ.rowLen 1
  let t := μ.rowLen 0 - m
  have hh : 1 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (show 0 < μ.rowLen 1 by omega))
  have hmt : m + t = μ.rowLen 0 := by unfold t m; omega
  have ht : 0 < t := by unfold t m; omega
  have shape : ∀ i j, (i, j) ∈ μ ↔ Inside n m t i j := by
    intro i j
    unfold Inside
    rw [hmt, show i ≤ n ↔ i < μ.colLen 0 by unfold n; omega]
    constructor
    · intro h
      have hi : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem (le_refl i) (Nat.zero_le j) h)
      have hj := YoungDiagram.mem_iff_lt_rowLen.mp h
      refine ⟨hi, hj.trans_le (μ.rowLen_anti 0 i (Nat.zero_le _)), ?_⟩
      by_cases hi0 : i = 0
      · exact Or.inl hi0
      · rw [flat i (by omega) hi] at hj
        exact Or.inr hj
    · rintro ⟨hi, hj, hshort⟩
      apply YoungDiagram.mem_iff_lt_rowLen.mpr
      by_cases hi0 : i = 0
      · rwa [hi0]
      · rw [flat i (by omega) hi]
        exact hshort.resolve_left hi0
  by_cases hn : n < m
  · exact (wide_cert hn).cds μ shape
  · exact (tall_cert (le_of_not_gt hn) ht).cds μ shape
