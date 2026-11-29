import OMAStatements.S_oeis_a163029

/-!
Proof of OEIS A163029 via an 8-state row-connectivity transfer matrix on n x 3 binary grids.
-/

namespace OMA.S_oeis_a163029

open SimpleGraph

private def stateMask (s : Fin 8) : Fin 8 :=
  if h : s = 7 then 5 else ⟨s.val + 1, by have := Fin.val_ne_of_ne h; have := s.isLt; omega⟩

private lemma stateMask_ne_zero (s : Fin 8) : stateMask s ≠ 0 := by
  fin_cases s <;> decide

private def initState (mask : Fin 8) : Option (Fin 8) :=
  if mask = 0 then none
  else if mask = 5 then some 7
  else some ⟨mask.val - 1, by omega⟩

private def stepState (s : Fin 8) (mask : Fin 8) : Option (Fin 8) :=
  if mask = 0 then none
  else if s = 7 then
    if mask = 5 then some 7
    else if mask = 7 then some 6
    else none
  else
    let ms := stateMask s
    if (ms.val &&& mask.val) == 0 then none
    else if mask = 5 then (if (ms.val &&& 5) == 5 then some 4 else some 7)
    else some ⟨mask.val - 1, by omega⟩

private lemma stepState_ne7_five_merged : ∀ s : Fin 8, s ≠ 7 → ((stateMask s).val &&& 5) = 5 →
    stepState s 5 = some 4 := by
  decide

private lemma stepState_ne7_five_split : ∀ s : Fin 8, s ≠ 7 →
    ((stateMask s).val &&& 5) ≠ 0 → ((stateMask s).val &&& 5) ≠ 5 →
    stepState s 5 = some 7 := by
  decide

private lemma stepState_ne7_other : ∀ s m : Fin 8, s ≠ 7 → m ≠ 0 → m ≠ 5 →
    ((stateMask s).val &&& m.val) ≠ 0 →
    stepState s m = some ⟨m.val - 1, by have := m.isLt; omega⟩ := by
  decide

private lemma stepState_eq_none_of_and_zero : ∀ s m : Fin 8, s ≠ 7 →
    ((stateMask s).val &&& m.val) = 0 → stepState s m = none := by
  decide

private lemma stepState_7_other : ∀ m : Fin 8, m ≠ 5 → m ≠ 7 → stepState 7 m = none := by
  decide

private def runFun : (k : ℕ) → (Fin (k + 1) → Fin 8) → Option (Fin 8)
  | 0, f => initState (f 0)
  | k + 1, f => (runFun k (Fin.init f)).bind (fun s => stepState s (f (Fin.last (k + 1))))

private def runPrefix {m : ℕ} (rows : Fin (m + 1) → Fin 8) : (r : ℕ) → r ≤ m → Option (Fin 8)
  | 0, _ => initState (rows ⟨0, Nat.zero_lt_succ m⟩)
  | r + 1, hr => (runPrefix rows r (by omega)).bind (fun s => stepState s (rows ⟨r + 1, by omega⟩))

private lemma runPrefix_eq_runFun {m : ℕ} (rows : Fin (m + 1) → Fin 8) :
    ∀ (r : ℕ) (hr : r ≤ m), runPrefix rows r hr = runFun r (fun i => rows ⟨i.val, by omega⟩)
  | 0, _ => rfl
  | r + 1, hr => by
    simp only [runPrefix, runFun, Fin.init_def, Fin.last]
    rw [runPrefix_eq_runFun rows r (by omega)]
    rfl

private def transMat (s t : Fin 8) : ℤ :=
  ((Finset.univ : Finset (Fin 8)).filter (fun mask => stepState s mask = some t)).card

private def initVec (s : Fin 8) : ℤ :=
  ((Finset.univ : Finset (Fin 8)).filter (fun mask => initState mask = some s)).card

private def dpVec : ℕ → Fin 8 → ℤ
  | 0 => initVec
  | k + 1 => fun t => ∑ s : Fin 8, dpVec k s * transMat s t

private def gridOfRows {m : ℕ} (rows : Fin (m + 1) → Fin 8) : Finset (Fin (m + 1) × Fin 3) :=
  Finset.univ.filter (fun p => (rows p.1).val.testBit p.2.val)

private def rowMask {m : ℕ} (S : Finset (Fin (m + 1) × Fin 3)) (r : Fin (m + 1)) : Fin 8 :=
  ⟨(if (r, (0 : Fin 3)) ∈ S then 1 else 0) +
    (if (r, (1 : Fin 3)) ∈ S then 2 else 0) +
    (if (r, (2 : Fin 3)) ∈ S then 4 else 0), by split_ifs <;> omega⟩

private lemma rowMask_gridOfRows {m : ℕ} (rows : Fin (m + 1) → Fin 8) (r : Fin (m + 1)) :
    rowMask (gridOfRows rows) r = rows r := by
  have h : ∀ x : Fin 8,
      (⟨(if x.val.testBit 0 then 1 else 0) +
        (if x.val.testBit 1 then 2 else 0) +
        (if x.val.testBit 2 then 4 else 0), by split_ifs <;> omega⟩ : Fin 8) = x := by
    decide
  simpa only [rowMask, gridOfRows, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
    Fin.val_one, Fin.val_two] using h (rows r)

private lemma testBit_pack_prop (P0 P1 P2 : Prop) [Decidable P0] [Decidable P1] [Decidable P2]
    (c : Fin 3) :
    ((if P0 then 1 else 0) + (if P1 then 2 else 0) + (if P2 then 4 else 0)).testBit c.val = true ↔
      match c with | 0 => P0 | 1 => P1 | 2 => P2 := by
  by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2 : P2 <;>
    fin_cases c <;> simp [h0, h1, h2] <;> decide

private lemma gridOfRows_rowMask {m : ℕ} (S : Finset (Fin (m + 1) × Fin 3)) :
    gridOfRows (rowMask S) = S := by
  apply Finset.ext
  rintro ⟨r, c⟩
  simp only [gridOfRows]
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  dsimp only [rowMask]
  rw [testBit_pack_prop]
  fin_cases c <;> rfl

private def prefSet {m : ℕ} (rows : Fin (m + 1) → Fin 8) (r : ℕ) : Set (Fin (m + 1) × Fin 3) :=
  {p | (rows p.1).val.testBit p.2.val = true ∧ p.1.val ≤ r}

private abbrev Gpref {m : ℕ} (rows : Fin (m + 1) → Fin 8) (r : ℕ) : SimpleGraph (prefSet rows r) :=
  (grid (m + 1)).induce (prefSet rows r)

private lemma prefSet_full {m : ℕ} (rows : Fin (m + 1) → Fin 8) :
    prefSet rows m = (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) := by
  ext p
  simp [prefSet, gridOfRows, Nat.lt_succ_iff.mp p.1.isLt]

private def prefHom {m : ℕ} (rows : Fin (m + 1) → Fin 8) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    Gpref rows r₁ →g Gpref rows r₂ where
  toFun u := ⟨u.1, u.2.1, le_trans u.2.2 h⟩
  map_rel' hadj := hadj

private lemma pref_reachable_mono {m : ℕ} (rows : Fin (m + 1) → Fin 8) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {u v : prefSet rows r₁} (huv : (Gpref rows r₁).Reachable u v) :
    (Gpref rows r₂).Reachable ⟨u.1, u.2.1, le_trans u.2.2 h⟩ ⟨v.1, v.2.1, le_trans v.2.2 h⟩ :=
  huv.map (prefHom rows h)

private lemma grid_adj_iff {n : ℕ} {u v : Fin n × Fin 3} :
    (grid n).Adj u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1) := by
  simp only [grid, boxProd_adj, pathGraph_adj]

private lemma ones_adj_iff {n : ℕ} {S : Finset (Fin n × Fin 3)} {u v : (S : Set (Fin n × Fin 3))} :
    (ones S).Adj u v ↔ (grid n).Adj u.1 v.1 := Iff.rfl

private lemma gpref_adj_iff {m : ℕ} {rows : Fin (m + 1) → Fin 8} {r : ℕ} {u v : prefSet rows r} :
    (Gpref rows r).Adj u v ↔ (grid (m + 1)).Adj u.1 v.1 := Iff.rfl

private lemma walk_cross {m : ℕ} (rows : Fin (m + 1) → Fin 8) {r : ℕ}
    {u v : (gridOfRows rows : Set (Fin (m + 1) × Fin 3))}
    (w : (ones (gridOfRows rows)).Walk u v) (hu : u.1.1.val ≤ r) (hv : r + 1 ≤ v.1.1.val) :
    ∃ y : prefSet rows r, ∃ z : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)),
      y.1.1.val = r ∧ z.1.1.val = r + 1 ∧ y.1.2 = z.1.2 ∧
        (Gpref rows r).Reachable ⟨u.1, by simpa [gridOfRows] using u.2, hu⟩ y := by
  induction w with
  | nil => omega
  | @cons a b c hadj w' ih =>
    have hadj' := grid_adj_iff.mp (ones_adj_iff.mp hadj)
    by_cases hb : b.1.1.val ≤ r
    · obtain ⟨y, z, hy, hz, hcol, hrec⟩ := ih hb hv
      have ha' : a.1 ∈ prefSet rows r := ⟨by simpa [gridOfRows] using a.2, hu⟩
      have hb' : b.1 ∈ prefSet rows r := ⟨by simpa [gridOfRows] using b.2, hb⟩
      have hadj_pref : (Gpref rows r).Adj ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ := gpref_adj_iff.mpr (ones_adj_iff.mp hadj)
      exact ⟨y, z, hy, hz, hcol, hadj_pref.reachable.trans hrec⟩
    · have ha_eq : a.1.1.val = r := by
        rcases hadj' with ⟨hrow, _⟩ | ⟨_, hrow⟩
        · omega
        · have := congrArg Fin.val hrow; omega
      have hb_eq : b.1.1.val = r + 1 := by
        rcases hadj' with ⟨hrow, _⟩ | ⟨_, hrow⟩
        · omega
        · have := congrArg Fin.val hrow; omega
      have hcol : a.1.2 = b.1.2 := by
        rcases hadj' with ⟨_, hcol⟩ | ⟨_, hrow⟩
        · exact hcol
        · have := congrArg Fin.val hrow; omega
      exact ⟨⟨a.1, by simpa [gridOfRows] using a.2, hu⟩, b, ha_eq, hb_eq, hcol, Reachable.refl _⟩

private lemma walk_hit_row {m : ℕ} (rows : Fin (m + 1) → Fin 8) (r : ℕ)
    {u v : (gridOfRows rows : Set (Fin (m + 1) × Fin 3))}
    (w : (ones (gridOfRows rows)).Walk u v) (hu : u.1.1.val ≤ r) (hv : r ≤ v.1.1.val) :
    ∃ x : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)), x.1.1.val = r := by
  by_cases hlt : r = 0
  · subst hlt
    exact ⟨u, Nat.eq_zero_of_le_zero hu⟩
  · by_cases hu' : u.1.1.val ≤ r - 1
    · obtain ⟨_, z, _, hz, _, _⟩ := walk_cross rows w hu' (by omega)
      exact ⟨z, by omega⟩
    · exact ⟨u, by omega⟩

private lemma mask_ne_zero_of_mem {x : Fin 8} {c : Fin 3} (hc : x.val.testBit c.val = true) :
    x ≠ 0 := by
  intro h; subst h; simp at hc

private lemma fin8_exists_testBit_of_ne_zero {x : Fin 8} (hx : x ≠ 0) :
    ∃ c : Fin 3, x.val.testBit c.val = true := by
  fin_cases x
  · contradiction
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

private lemma fin8_bit1_of_02 : ∀ x : Fin 8,
    x ≠ 5 → x.val.testBit (0 : Fin 3).val = true → x.val.testBit (2 : Fin 3).val = true →
      x.val.testBit (1 : Fin 3).val = true := by
  decide

private lemma fin8_five_bits : ∀ (x : Fin 8) (c : Fin 3),
    x = 5 → x.val.testBit c.val = true → c = 0 ∨ c = 2 := by
  decide

private lemma stateMask_mk_sub : ∀ x : Fin 8, x ≠ 0 → x ≠ 5 →
    stateMask ⟨x.val - 1, by have := x.isLt; omega⟩ = x ∧
    (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin 8) ≠ 7 := by
  decide

private lemma bit0_of_eq_five : ∀ x : Fin 8, x = 5 → x.val.testBit (0 : Fin 3).val = true := by
  decide

private lemma bit2_of_eq_five : ∀ x : Fin 8, x = 5 → x.val.testBit (2 : Fin 3).val = true := by
  decide

private lemma bit0_of_eq_seven : ∀ x : Fin 8, x = 7 → x.val.testBit (0 : Fin 3).val = true := by
  decide

private lemma bit1_of_eq_seven : ∀ x : Fin 8, x = 7 → x.val.testBit (1 : Fin 3).val = true := by
  decide

private lemma bit2_of_eq_seven : ∀ x : Fin 8, x = 7 → x.val.testBit (2 : Fin 3).val = true := by
  decide

private lemma bit0_bit2_of_and_five : ∀ x : Fin 8, (x.val &&& 5) = 5 →
    x.val.testBit (0 : Fin 3).val = true ∧ x.val.testBit (2 : Fin 3).val = true := by
  decide

private lemma split_one_bit_of_and_five : ∀ x : Fin 8,
    (x.val &&& 5) ≠ 0 → (x.val &&& 5) ≠ 5 →
    (x.val.testBit (0 : Fin 3).val = true ∧ x.val.testBit (2 : Fin 3).val = false) ∨
    (x.val.testBit (0 : Fin 3).val = false ∧ x.val.testBit (2 : Fin 3).val = true) := by
  decide

private lemma miss_bit_of_and_five_ne : ∀ x : Fin 8,
    (x.val &&& 5) ≠ 5 →
    x.val.testBit (0 : Fin 3).val = false ∨ x.val.testBit (2 : Fin 3).val = false := by
  decide

private lemma good_all_rows_nonzero {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    (hg : good (gridOfRows rows)) (r : Fin (m + 1)) : rows r ≠ 0 := by
  obtain ⟨_, p, q, hp0, hqm, hpq⟩ := hg
  obtain ⟨w⟩ := hpq
  have hqm' : r.val ≤ q.1.1.val := by
    rw [hqm, Nat.add_sub_cancel]
    exact Nat.lt_succ_iff.mp r.isLt
  obtain ⟨x, hx⟩ := walk_hit_row rows r.val w (by omega) hqm'
  have hxmem : (rows x.1.1).val.testBit x.1.2.val = true := by
    have hxm := x.2
    simpa [gridOfRows] using hxm
  have heq : x.1.1 = r := Fin.ext hx
  rw [heq] at hxmem
  exact mask_ne_zero_of_mem hxmem

private lemma testBit_and_ne_zero : ∀ (x y : Fin 8) (c : Fin 3),
    x.val.testBit c.val = true → y.val.testBit c.val = true → (x.val &&& y.val) ≠ 0 := by
  decide

private lemma fin8_and_ne_zero_exists : ∀ (x y : Fin 8),
    (x.val &&& y.val) ≠ 0 → ∃ c : Fin 3, x.val.testBit c.val = true ∧ y.val.testBit c.val = true := by
  decide

private lemma fin3_row_connected_of_ne_five {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    {r : ℕ} (hr : r ≤ m) (h5 : rows ⟨r, Nat.lt_succ_of_le hr⟩ ≠ 5)
    {c₁ c₂ : Fin 3}
    (hc₁ : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit c₁.val = true)
    (hc₂ : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit c₂.val = true) :
    (Gpref rows r).Reachable
      ⟨(⟨r, Nat.lt_succ_of_le hr⟩, c₁), ⟨hc₁, le_rfl⟩⟩
      ⟨(⟨r, Nat.lt_succ_of_le hr⟩, c₂), ⟨hc₂, le_rfl⟩⟩ := by
  have hmid_of_adj : ∀ {a b : Fin 3}, a.val + 1 = b.val →
      ∀ ha : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit a.val = true,
      ∀ hb : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit b.val = true,
      (Gpref rows r).Reachable
        ⟨(⟨r, Nat.lt_succ_of_le hr⟩, a), ⟨ha, le_rfl⟩⟩
        ⟨(⟨r, Nat.lt_succ_of_le hr⟩, b), ⟨hb, le_rfl⟩⟩ := by
    intro a b hab ha hb
    exact Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inr ⟨Or.inl hab, rfl⟩)))
  fin_cases c₁ <;> fin_cases c₂
  · exact Reachable.refl _
  · exact hmid_of_adj rfl hc₁ hc₂
  · have h1 := fin8_bit1_of_02 _ h5 hc₁ hc₂
    exact (hmid_of_adj (b := 1) rfl hc₁ h1).trans (hmid_of_adj (a := 1) rfl h1 hc₂)
  · exact (hmid_of_adj rfl hc₂ hc₁).symm
  · exact Reachable.refl _
  · exact hmid_of_adj rfl hc₁ hc₂
  · have h1 := fin8_bit1_of_02 _ h5 hc₂ hc₁
    exact (hmid_of_adj (b := 1) rfl hc₂ h1 |>.trans (hmid_of_adj (a := 1) rfl h1 hc₁)).symm
  · exact (hmid_of_adj rfl hc₂ hc₁).symm
  · exact Reachable.refl _

private lemma proj_split_reachable {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    {r : ℕ} (hr : r + 1 ≤ m)
    (hr5 : rows ⟨r, by omega⟩ = 5) (hr15 : rows ⟨r + 1, by omega⟩ = 5)
    (h10 : (rows ⟨r + 1, by omega⟩).val.testBit (0 : Fin 3).val = true)
    (h12 : (rows ⟨r + 1, by omega⟩).val.testBit (2 : Fin 3).val = true)
    (hab : (Gpref rows (r + 1)).Reachable
      ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩
      ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩) :
    (Gpref rows r).Reachable
      ⟨(⟨r, by omega⟩, 0), ⟨bit0_of_eq_five _ hr5, le_rfl⟩⟩
      ⟨(⟨r, by omega⟩, 2), ⟨bit2_of_eq_five _ hr5, le_rfl⟩⟩ := by
  let h0 := bit0_of_eq_five _ hr5
  let h2 := bit2_of_eq_five _ hr5
  let proj : prefSet rows (r + 1) → prefSet rows r := fun x =>
    if hx : x.1.1.val ≤ r then ⟨x.1, x.2.1, hx⟩
    else
      have hxeq : x.1.1 = ⟨r + 1, Nat.lt_succ_of_le hr⟩ :=
        Fin.ext (Nat.le_antisymm x.2.2 (Nat.lt_of_not_ge hx))
      have hc : x.1.2 = 0 ∨ x.1.2 = 2 := by
        have hxm := x.2.1; rw [hxeq] at hxm
        exact fin8_five_bits _ x.1.2 hr15 hxm
      ⟨(⟨r, by omega⟩, x.1.2), by rcases hc with h | h <;> rw [h]; exact h0; exact h2, le_rfl⟩
  have hwalk : ∀ {a b : prefSet rows (r + 1)}, (Gpref rows (r + 1)).Walk a b →
      (Gpref rows r).Reachable (proj a) (proj b) := by
    intro a b w
    induction w with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hstep : (Gpref rows r).Reachable (proj x) (proj y) := by
        have hadj := grid_adj_iff.mp (gpref_adj_iff.mp hxy)
        by_cases hx : x.1.1.val ≤ r <;> by_cases hy : y.1.1.val ≤ r
        · simp only [proj, dif_pos hx, dif_pos hy]
          exact Adj.reachable (gpref_adj_iff.mpr (gpref_adj_iff.mp hxy))
        · have hxeq : x.1.1.val = r := by
            rcases hadj with ⟨h1, _⟩ | ⟨_, h1⟩
            · omega
            · have := congrArg Fin.val h1; have := y.2.2; omega
          have hcol : x.1.2 = y.1.2 := by
            rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact h2
            · have := congrArg Fin.val h1; have := y.2.2; omega
          have hxfin : x.1.1 = ⟨r, by omega⟩ := Fin.ext hxeq
          have heq_proj : proj x = proj y := by
            apply Subtype.ext
            simp only [proj, dif_pos hx, dif_neg hy]
            exact Prod.ext hxfin hcol
          rw [heq_proj]
        · have hyeq : y.1.1.val = r := by
            rcases hadj with ⟨h1, _⟩ | ⟨_, h1⟩
            · omega
            · have := congrArg Fin.val h1; have := x.2.2; omega
          have hcol : x.1.2 = y.1.2 := by
            rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
            · exact h2
            · have := congrArg Fin.val h1; have := x.2.2; omega
          have hyfin : y.1.1 = ⟨r, by omega⟩ := Fin.ext hyeq
          have heq_proj : proj x = proj y := by
            apply Subtype.ext
            simp only [proj, dif_neg hx, dif_pos hy]
            exact Prod.ext hyfin.symm hcol
          rw [heq_proj]
        · have hxeq : x.1.1 = ⟨r + 1, Nat.lt_succ_of_le hr⟩ :=
            Fin.ext (Nat.le_antisymm x.2.2 (Nat.lt_of_not_ge hx))
          have hyeq : y.1.1 = ⟨r + 1, Nat.lt_succ_of_le hr⟩ :=
            Fin.ext (Nat.le_antisymm y.2.2 (Nat.lt_of_not_ge hy))
          have hxm := x.2.1; rw [hxeq] at hxm
          have hym := y.2.1; rw [hyeq] at hym
          have hxc := fin8_five_bits _ x.1.2 hr15 hxm
          have hyc := fin8_five_bits _ y.1.2 hr15 hym
          rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
          · have : x.1.1.val = y.1.1.val := by rw [hxeq, hyeq]
            omega
          · rcases hxc with h | h <;> rcases hyc with h' | h' <;> simp [h, h'] at h2
      exact hstep.trans ih
  have hmap : (Gpref rows r).Reachable
      (proj ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩)
      (proj ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩) := by
    obtain ⟨w⟩ := hab
    exact hwalk w
  have hp0 : proj ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩ =
      ⟨(⟨r, by omega⟩, 0), ⟨h0, le_rfl⟩⟩ := by
    apply Subtype.ext; simp [proj]
  have hp2 : proj ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ =
      ⟨(⟨r, by omega⟩, 2), ⟨h2, le_rfl⟩⟩ := by
    apply Subtype.ext; simp [proj]
  rwa [hp0, hp2] at hmap

private lemma no_adj_isolated_split {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    {r : ℕ} (hr : r + 1 ≤ m) (hr15 : rows ⟨r + 1, by omega⟩ = 5)
    {c : Fin 3} (hc02 : c = 0 ∨ c = 2)
    (hmiss : (rows ⟨r, by omega⟩).val.testBit c.val = false)
    (hc1 : (rows ⟨r + 1, by omega⟩).val.testBit c.val = true) :
    ∀ y : prefSet rows (r + 1), ¬ (Gpref rows (r + 1)).Adj ⟨(⟨r + 1, by omega⟩, c), ⟨hc1, le_rfl⟩⟩ y := by
  intro y hadj
  have hy_row : y.1.1.val ≤ r + 1 := y.2.2
  rcases grid_adj_iff.mp (gpref_adj_iff.mp hadj) with ⟨h1, hcol⟩ | ⟨h2, hrow⟩
  · have hyr : y.1.1.val = r := by dsimp at h1; omega
    have hyfin : y.1.1 = ⟨r, by omega⟩ := Fin.ext hyr
    have hym := y.2.1
    have hcol' : c = y.1.2 := hcol
    rw [hyfin, ← hcol'] at hym
    simp [hmiss] at hym
  · have hyr1 : y.1.1 = ⟨r + 1, by omega⟩ := hrow.symm
    have hym := y.2.1
    rw [hyr1, hr15] at hym
    dsimp at h2
    rcases hc02 with rfl | rfl <;>
      · have : y.1.2 = 1 := Fin.ext (by omega)
        rw [this] at hym
        simp [Nat.testBit] at hym

private lemma unreachable_of_no_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hiso : ∀ y, ¬ G.Adj u y) : ¬ G.Reachable u v := by
  rintro ⟨w⟩
  cases w with
  | nil => exact hne rfl
  | @cons _ b _ hadj _ => exact hiso b hadj

private lemma row0_isolated_five {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    (hr5 : rows ⟨0, Nat.zero_lt_succ m⟩ = 5)
    (h0 : (rows ⟨0, Nat.zero_lt_succ m⟩).val.testBit 0 = true)
    (h2 : (rows ⟨0, Nat.zero_lt_succ m⟩).val.testBit 2 = true) :
    ¬ (Gpref rows 0).Reachable
      ⟨(⟨0, Nat.zero_lt_succ m⟩, (0 : Fin 3)), ⟨h0, le_rfl⟩⟩
      ⟨(⟨0, Nat.zero_lt_succ m⟩, (2 : Fin 3)), ⟨h2, le_rfl⟩⟩ := by
  apply unreachable_of_no_adj
  · intro h; simp at h
  · intro y hadj
    have hy0 : y.1.1 = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (Nat.eq_zero_of_le_zero y.2.2)
    rcases grid_adj_iff.mp (gpref_adj_iff.mp hadj) with ⟨h1, _⟩ | ⟨h2', _⟩
    · dsimp at h1; rw [hy0] at h1; simp at h1
    · have hym := y.2.1; rw [hy0, hr5] at hym
      have : y.1.2 = 1 := Fin.ext (by dsimp at h2'; omega)
      rw [this] at hym
      simp [Nat.testBit] at hym

private lemma pref_connected_step_ne_five {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    {r : ℕ} (hr : r + 1 ≤ m) (hG : (Gpref rows r).Connected)
    (h5 : rows ⟨r + 1, by omega⟩ ≠ 5)
    {c : Fin 3}
    (hc0 : (rows ⟨r, by omega⟩).val.testBit c.val = true)
    (hc1 : (rows ⟨r + 1, by omega⟩).val.testBit c.val = true) :
    (Gpref rows (r + 1)).Connected := by
  let anchor : prefSet rows (r + 1) := ⟨(⟨r + 1, by omega⟩, c), ⟨hc1, le_rfl⟩⟩
  let prev : prefSet rows r := ⟨(⟨r, by omega⟩, c), ⟨hc0, le_rfl⟩⟩
  have hlink : (Gpref rows (r + 1)).Reachable
      ⟨prev.1, prev.2.1, Nat.le_trans prev.2.2 (Nat.le_succ r)⟩ anchor :=
    Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)))
  have hreach_anchor : ∀ u : prefSet rows (r + 1), (Gpref rows (r + 1)).Reachable u anchor := by
    intro u
    by_cases hu : u.1.1.val ≤ r
    · exact (pref_reachable_mono rows (Nat.le_succ r) (hG.preconnected ⟨u.1, u.2.1, hu⟩ prev)).trans hlink
    · have hu_le := u.2.2
      have hueq_val : u.1.1.val = r + 1 := Nat.le_antisymm hu_le (Nat.lt_of_not_ge hu)
      have hueq : u.1.1 = ⟨r + 1, by omega⟩ := Fin.ext hueq_val
      have hu' : (rows ⟨r + 1, by omega⟩).val.testBit u.1.2.val = true := by
        have hm := u.2.1; rwa [hueq] at hm
      have hrow := fin3_row_connected_of_ne_five rows hr h5 hu' hc1
      have hu_eq : u = ⟨(⟨r + 1, by omega⟩, u.1.2), ⟨hu', le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq rfl)
      rw [hu_eq]
      exact hrow
  exact { preconnected := fun u v => (hreach_anchor u).trans (hreach_anchor v).symm, nonempty := ⟨anchor⟩ }

private lemma pref_connected_step_five_merged {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    {r : ℕ} (hr : r + 1 ≤ m) (hG : (Gpref rows r).Connected)
    (hr15 : rows ⟨r + 1, by omega⟩ = 5)
    (h00 : (rows ⟨r, by omega⟩).val.testBit 0 = true)
    (h02 : (rows ⟨r, by omega⟩).val.testBit 2 = true) :
    (Gpref rows (r + 1)).Connected := by
  have h10 := bit0_of_eq_five _ hr15
  have h12 := bit2_of_eq_five _ hr15
  let anchor : prefSet rows (r + 1) := ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩
  let p0 : prefSet rows r := ⟨(⟨r, by omega⟩, 0), ⟨h00, le_rfl⟩⟩
  let p2 : prefSet rows r := ⟨(⟨r, by omega⟩, 2), ⟨h02, le_rfl⟩⟩
  have hl0 : (Gpref rows (r + 1)).Reachable
      ⟨p0.1, p0.2.1, Nat.le_trans p0.2.2 (Nat.le_succ r)⟩ anchor :=
    Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)))
  have hl2 : (Gpref rows (r + 1)).Reachable
      ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩
      ⟨p2.1, p2.2.1, Nat.le_trans p2.2.2 (Nat.le_succ r)⟩ :=
    Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)))
  have hp20 : (Gpref rows (r + 1)).Reachable
      ⟨p2.1, p2.2.1, Nat.le_trans p2.2.2 (Nat.le_succ r)⟩
      ⟨p0.1, p0.2.1, Nat.le_trans p0.2.2 (Nat.le_succ r)⟩ :=
    pref_reachable_mono rows (Nat.le_succ r) (hG.preconnected p2 p0)
  have hreach_anchor : ∀ u : prefSet rows (r + 1), (Gpref rows (r + 1)).Reachable u anchor := by
    intro u
    by_cases hu : u.1.1.val ≤ r
    · exact (pref_reachable_mono rows (Nat.le_succ r) (hG.preconnected ⟨u.1, u.2.1, hu⟩ p0)).trans hl0
    · have hu_le := u.2.2
      have hueq : u.1.1 = ⟨r + 1, by omega⟩ := Fin.ext (Nat.le_antisymm hu_le (Nat.lt_of_not_ge hu))
      have hum := u.2.1; rw [hueq] at hum
      have huc := fin8_five_bits _ u.1.2 hr15 hum
      rcases huc with h | h
      · have : u = anchor := Subtype.ext (Prod.ext hueq h)
        rw [this]
      · have : u = ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq h)
        rw [this]
        exact hl2.trans (hp20.trans hl0)
  exact { preconnected := fun u v => (hreach_anchor u).trans (hreach_anchor v).symm, nonempty := ⟨anchor⟩ }

private lemma pref_connected_of_split_seven {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    {r : ℕ} (hr : r + 1 ≤ m)
    (hr5 : rows ⟨r, by omega⟩ = 5) (hr17 : rows ⟨r + 1, by omega⟩ = 7)
    (hreach_prev : ∀ u : prefSet rows r,
      (Gpref rows r).Reachable u ⟨(⟨r, by omega⟩, 0), ⟨bit0_of_eq_five _ hr5, le_rfl⟩⟩ ∨
      (Gpref rows r).Reachable u ⟨(⟨r, by omega⟩, 2), ⟨bit2_of_eq_five _ hr5, le_rfl⟩⟩) :
    (Gpref rows (r + 1)).Connected := by
  have h10 := bit0_of_eq_seven _ hr17
  have h11 := bit1_of_eq_seven _ hr17
  have h12 := bit2_of_eq_seven _ hr17
  have hne5 : rows ⟨r + 1, by omega⟩ ≠ 5 := by rw [hr17]; decide
  let anchor : prefSet rows (r + 1) := ⟨(⟨r + 1, by omega⟩, 1), ⟨h11, le_rfl⟩⟩
  have hr_row : ∀ (c : Fin 3) (hc : (rows ⟨r + 1, by omega⟩).val.testBit c.val = true),
      (Gpref rows (r + 1)).Reachable ⟨(⟨r + 1, by omega⟩, c), ⟨hc, le_rfl⟩⟩ anchor := by
    intro c hc
    exact fin3_row_connected_of_ne_five rows hr hne5 hc h11
  have hadj0 : (Gpref rows (r + 1)).Adj
      ⟨(⟨r, by omega⟩, 0), ⟨bit0_of_eq_five _ hr5, Nat.le_succ r⟩⟩
      ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩ :=
    gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩))
  have hl0 : (Gpref rows (r + 1)).Reachable
      ⟨(⟨r, by omega⟩, 0), ⟨bit0_of_eq_five _ hr5, Nat.le_succ r⟩⟩ anchor :=
    hadj0.reachable.trans (hr_row 0 h10)
  have hadj2 : (Gpref rows (r + 1)).Adj
      ⟨(⟨r, by omega⟩, 2), ⟨bit2_of_eq_five _ hr5, Nat.le_succ r⟩⟩
      ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ :=
    gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩))
  have hl2 : (Gpref rows (r + 1)).Reachable
      ⟨(⟨r, by omega⟩, 2), ⟨bit2_of_eq_five _ hr5, Nat.le_succ r⟩⟩ anchor :=
    hadj2.reachable.trans (hr_row 2 h12)
  have hreach_anchor : ∀ u : prefSet rows (r + 1), (Gpref rows (r + 1)).Reachable u anchor := by
    intro u
    by_cases hu : u.1.1.val ≤ r
    · rcases hreach_prev ⟨u.1, u.2.1, hu⟩ with h | h
      · exact (pref_reachable_mono rows (Nat.le_succ r) h).trans hl0
      · exact (pref_reachable_mono rows (Nat.le_succ r) h).trans hl2
    · have hu_le := u.2.2
      have hueq : u.1.1 = ⟨r + 1, by omega⟩ := Fin.ext (Nat.le_antisymm hu_le (Nat.lt_of_not_ge hu))
      have hu' : (rows ⟨r + 1, by omega⟩).val.testBit u.1.2.val = true := by
        have hm := u.2.1; rwa [hueq] at hm
      have : u = ⟨(⟨r + 1, by omega⟩, u.1.2), ⟨hu', le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq rfl)
      rw [this]
      exact hr_row u.1.2 hu'
  exact { preconnected := fun u v => (hreach_anchor u).trans (hreach_anchor v).symm, nonempty := ⟨anchor⟩ }

private lemma good_to_runPrefix {m : ℕ} (rows : Fin (m + 1) → Fin 8)
    (hg : good (gridOfRows rows)) :
    ∀ r : ℕ, (hr : r ≤ m) → ∃ s : Fin 8, runPrefix rows r hr = some s ∧
      rows ⟨r, Nat.lt_succ_of_le hr⟩ = stateMask s ∧
      (s ≠ 7 → (Gpref rows r).Connected) ∧
      (s = 7 → ∀ (h0 : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit (0 : Fin 3).val = true)
          (h2 : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit (2 : Fin 3).val = true),
          ¬ (Gpref rows r).Reachable
            ⟨(⟨r, Nat.lt_succ_of_le hr⟩, 0), ⟨h0, le_rfl⟩⟩
            ⟨(⟨r, Nat.lt_succ_of_le hr⟩, 2), ⟨h2, le_rfl⟩⟩) := by
  have hnz := good_all_rows_nonzero rows hg
  obtain ⟨hconn, _, q, _, hqm, _⟩ := hg
  have hqm' : q.1.1.val = m := by rw [hqm, Nat.add_sub_cancel]
  intro r
  induction r with
  | zero =>
    intro hr
    have hm0 := hnz ⟨0, Nat.zero_lt_succ m⟩
    by_cases h5 : rows ⟨0, Nat.zero_lt_succ m⟩ = 5
    · refine ⟨7, ?_, ?_, fun h => absurd rfl h, ?_⟩
      · simp only [runPrefix, initState, if_neg hm0, if_pos h5]
      · change rows ⟨0, Nat.zero_lt_succ m⟩ = 5; exact h5
      · intro _ h0 h2; exact row0_isolated_five rows h5 h0 h2
    · obtain ⟨hmask, hsne7⟩ := stateMask_mk_sub _ hm0 h5
      refine ⟨⟨(rows ⟨0, Nat.zero_lt_succ m⟩).val - 1,
          by have := (rows ⟨0, Nat.zero_lt_succ m⟩).isLt; omega⟩, ?_, hmask.symm, ?_,
          fun h => absurd h hsne7⟩
      · simp only [runPrefix, initState, if_neg hm0, if_neg h5]
      · intro _
        obtain ⟨c₀, hc₀⟩ := fin8_exists_testBit_of_ne_zero hm0
        let anchor : prefSet rows 0 := ⟨(⟨0, Nat.zero_lt_succ m⟩, c₀), ⟨hc₀, le_rfl⟩⟩
        have hreach : ∀ u : prefSet rows 0, (Gpref rows 0).Reachable u anchor := by
          intro u
          have hu0 : u.1.1 = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (Nat.eq_zero_of_le_zero u.2.2)
          have hu' : (rows ⟨0, Nat.zero_lt_succ m⟩).val.testBit u.1.2.val = true := by
            have hm := u.2.1; rwa [hu0] at hm
          have : u = ⟨(⟨0, Nat.zero_lt_succ m⟩, u.1.2), ⟨hu', le_rfl⟩⟩ := Subtype.ext (Prod.ext hu0 rfl)
          rw [this]
          exact fin3_row_connected_of_ne_five rows hr h5 hu' hc₀
        exact { preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨anchor⟩ }
  | succ r ih =>
    intro hr
    obtain ⟨s, hs_eq, hmask_s, hG_ne7, hG_eq7⟩ := ih (by omega)
    let m₀ := rows ⟨r, by omega⟩
    let m₁ := rows ⟨r + 1, by omega⟩
    have hm₀_nz : m₀ ≠ 0 := hnz ⟨r, by omega⟩
    have hm₁_nz : m₁ ≠ 0 := hnz ⟨r + 1, by omega⟩
    by_cases hs7 : s = 7
    · subst hs7
      have hr5 : m₀ = 5 := by simpa [stateMask] using hmask_s
      have h00 := bit0_of_eq_five _ hr5
      have h02 := bit2_of_eq_five _ hr5
      have hnreach := hG_eq7 rfl h00 h02
      have walk_force : ∀ {c : Fin 3} (hc : m₀.val.testBit c.val = true),
          c = 0 ∨ c = 2 → m₁.val.testBit c.val = true := by
        intro c hc hc02
        let u₀ : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) :=
          ⟨(⟨r, by omega⟩, c), by rw [Finset.mem_coe, gridOfRows, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩⟩
        obtain ⟨w⟩ := hconn.preconnected u₀ q
        obtain ⟨y, z, hyr, hzr1, hcol, hrec⟩ := walk_cross rows w
          (show u₀.1.1.val ≤ r from le_rfl) (show r + 1 ≤ q.1.1.val by omega)
        have hy_fin : y.1.1 = ⟨r, by omega⟩ := Fin.ext hyr
        have hy_mem : m₀.val.testBit y.1.2.val = true := by
          have := y.2.1; rwa [hy_fin] at this
        have hyc := fin8_five_bits _ y.1.2 hr5 hy_mem
        have hy_eq_c : y.1.2 = c := by
          rcases hc02 with rfl | rfl <;> rcases hyc with h | h
          · exact h
          · exfalso; apply hnreach
            have hy_sub : y = ⟨(⟨r, by omega⟩, 2), ⟨h02, le_rfl⟩⟩ := Subtype.ext (Prod.ext hy_fin h)
            rw [hy_sub] at hrec; exact hrec
          · exfalso; apply hnreach
            have hy_sub : y = ⟨(⟨r, by omega⟩, 0), ⟨h00, le_rfl⟩⟩ := Subtype.ext (Prod.ext hy_fin h)
            rw [hy_sub] at hrec; exact hrec.symm
          · exact h
        have hz_fin : z.1.1 = ⟨r + 1, by omega⟩ := Fin.ext hzr1
        have hz_mem : m₁.val.testBit z.1.2.val = true := by
          have := z.2; simp only [Finset.mem_coe, gridOfRows, Finset.mem_filter, Finset.mem_univ, true_and] at this
          rwa [hz_fin] at this
        rwa [← hy_eq_c, hcol]
      have hm10 := walk_force h00 (Or.inl rfl)
      have hm12 := walk_force h02 (Or.inr rfl)
      have hm₁_cases : m₁ = 5 ∨ m₁ = 7 := by
        have h : ∀ x : Fin 8, x.val.testBit 0 = true → x.val.testBit 2 = true → x = 5 ∨ x = 7 := by decide
        exact h m₁ hm10 hm12
      rcases hm₁_cases with h15 | h17
      · refine ⟨7, ?_, ?_, fun h => absurd rfl h, ?_⟩
        · simp only [runPrefix, hs_eq, Option.bind_some]
          change stepState 7 m₁ = some 7
          rw [h15]; decide
        · change m₁ = 5; exact h15
        · intro _ h10 h12 hn
          exact hnreach (proj_split_reachable rows hr hr5 h15 h10 h12 hn)
      · have hreach_prev : ∀ u : prefSet rows r,
            (Gpref rows r).Reachable u ⟨(⟨r, by omega⟩, 0), ⟨h00, le_rfl⟩⟩ ∨
            (Gpref rows r).Reachable u ⟨(⟨r, by omega⟩, 2), ⟨h02, le_rfl⟩⟩ := by
          intro u
          let u₀ : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) :=
            ⟨u.1, by rw [Finset.mem_coe, gridOfRows, Finset.mem_filter]; exact ⟨Finset.mem_univ _, u.2.1⟩⟩
          obtain ⟨w⟩ := hconn.preconnected u₀ q
          obtain ⟨y, _, hyr, _, _, hrec⟩ := walk_cross rows w u.2.2 (show r + 1 ≤ q.1.1.val by omega)
          have hy_fin : y.1.1 = ⟨r, by omega⟩ := Fin.ext hyr
          have hy_mem : m₀.val.testBit y.1.2.val = true := by
            have := y.2.1; rwa [hy_fin] at this
          have hyc := fin8_five_bits _ y.1.2 hr5 hy_mem
          rcases hyc with h | h
          · left; have hy_sub : y = ⟨(⟨r, by omega⟩, 0), ⟨h00, le_rfl⟩⟩ := Subtype.ext (Prod.ext hy_fin h)
            rwa [← hy_sub]
          · right; have hy_sub : y = ⟨(⟨r, by omega⟩, 2), ⟨h02, le_rfl⟩⟩ := Subtype.ext (Prod.ext hy_fin h)
            rwa [← hy_sub]
        refine ⟨6, ?_, ?_, ?_, fun h => by omega⟩
        · simp only [runPrefix, hs_eq, Option.bind_some]
          change stepState 7 m₁ = some 6
          rw [h17]; decide
        · change m₁ = 7; exact h17
        · intro _; exact pref_connected_of_split_seven rows hr hr5 h17 hreach_prev
    · have hG := hG_ne7 hs7
      obtain ⟨c₀, hc₀⟩ := fin8_exists_testBit_of_ne_zero hm₀_nz
      let u₀ : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) :=
        ⟨(⟨r, by omega⟩, c₀), by rw [Finset.mem_coe, gridOfRows, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc₀⟩⟩
      obtain ⟨w⟩ := hconn.preconnected u₀ q
      obtain ⟨y, z, hyr, hzr1, hcol, _⟩ := walk_cross rows w
        (show u₀.1.1.val ≤ r from le_rfl) (show r + 1 ≤ q.1.1.val by omega)
      have hy_fin : y.1.1 = ⟨r, by omega⟩ := Fin.ext hyr
      have hz_fin : z.1.1 = ⟨r + 1, by omega⟩ := Fin.ext hzr1
      have hy_mem : m₀.val.testBit y.1.2.val = true := by
        have := y.2.1; rwa [hy_fin] at this
      have hz_mem : m₁.val.testBit y.1.2.val = true := by
        have := z.2; simp only [Finset.mem_coe, gridOfRows, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rwa [hz_fin, ← hcol] at this
      have hand : (m₀.val &&& m₁.val) ≠ 0 := testBit_and_ne_zero m₀ m₁ y.1.2 hy_mem hz_mem
      have hand_ms : (stateMask s).val &&& m₁.val ≠ 0 := by
        dsimp only [m₀] at hand; rw [← hmask_s]; exact hand
      by_cases h15 : m₁ = 5
      · by_cases hboth : (m₀.val &&& 5) = 5
        · refine ⟨4, ?_, ?_, ?_, fun h => by omega⟩
          · simp only [runPrefix, hs_eq, Option.bind_some]
            change stepState s m₁ = some 4
            rw [h15]
            have hboth' : ((stateMask s).val &&& 5) = 5 := by dsimp only [m₀] at hboth; rwa [← hmask_s]
            exact stepState_ne7_five_merged s hs7 hboth'
          · change m₁ = 5; exact h15
          · intro _
            obtain ⟨h00, h02⟩ := bit0_bit2_of_and_five _ hboth
            exact pref_connected_step_five_merged rows hr hG h15 h00 h02
        · refine ⟨7, ?_, ?_, fun h => absurd rfl h, ?_⟩
          · simp only [runPrefix, hs_eq, Option.bind_some]
            change stepState s m₁ = some 7
            rw [h15]
            have h5_nz : ((stateMask s).val &&& 5) ≠ 0 := by
              change (stateMask s).val &&& (5 : Fin 8).val ≠ 0
              rw [← h15]
              exact hand_ms
            have hboth' : ((stateMask s).val &&& 5) ≠ 5 := by dsimp only [m₀] at hboth; rwa [← hmask_s]
            exact stepState_ne7_five_split s hs7 h5_nz hboth'
          · change m₁ = 5; exact h15
          · intro _ h10 h12
            rcases miss_bit_of_and_five_ne _ hboth with hm | hm
            · exact unreachable_of_no_adj
                (by intro heq; have h02 : (0 : Fin 3) = 2 := congrArg (fun x => x.1.2) heq; exact absurd h02 (by decide))
                (no_adj_isolated_split rows hr h15 (Or.inl rfl) hm h10)
            · intro heq
              exact (unreachable_of_no_adj
                (by intro heq'; have h20 : (2 : Fin 3) = 0 := congrArg (fun x => x.1.2) heq'; exact absurd h20 (by decide))
                (no_adj_isolated_split rows hr h15 (Or.inr rfl) hm h12)) heq.symm
      · obtain ⟨hmask₁, hsne7⟩ := stateMask_mk_sub _ hm₁_nz h15
        refine ⟨⟨m₁.val - 1, by have := m₁.isLt; omega⟩, ?_, hmask₁.symm, ?_,
            fun h => absurd h hsne7⟩
        · simp only [runPrefix, hs_eq, Option.bind_some]
          exact stepState_ne7_other s m₁ hs7 hm₁_nz h15 hand_ms
        · intro _
          exact pref_connected_step_ne_five rows hr hG h15 hy_mem hz_mem

private lemma runPrefix_to_good {m : ℕ} (rows : Fin (m + 1) → Fin 8) :
    ∀ r : ℕ, (hr : r ≤ m) → ∀ s : Fin 8, runPrefix rows r hr = some s →
      rows ⟨r, Nat.lt_succ_of_le hr⟩ = stateMask s ∧
      rows ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 ∧
      (s ≠ 7 → (Gpref rows r).Connected) ∧
      (s = 7 → ∀ (h0 : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit (0 : Fin 3).val = true)
          (h2 : (rows ⟨r, Nat.lt_succ_of_le hr⟩).val.testBit (2 : Fin 3).val = true)
          (u : prefSet rows r),
          (Gpref rows r).Reachable u ⟨(⟨r, Nat.lt_succ_of_le hr⟩, 0), ⟨h0, le_rfl⟩⟩ ∨
          (Gpref rows r).Reachable u ⟨(⟨r, Nat.lt_succ_of_le hr⟩, 2), ⟨h2, le_rfl⟩⟩) := by
  intro r
  induction r with
  | zero =>
    intro hr s hs
    simp only [runPrefix, initState] at hs
    have hm0 : rows ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
      intro h0; rw [if_pos h0] at hs; simp at hs
    rw [if_neg hm0] at hs
    by_cases h5 : rows ⟨0, Nat.zero_lt_succ m⟩ = 5
    · rw [if_pos h5] at hs
      have hs7 : 7 = s := Option.some.inj hs
      subst hs7
      refine ⟨by change rows ⟨0, Nat.zero_lt_succ m⟩ = 5; exact h5, hm0, fun h => absurd rfl h, ?_⟩
      intro _ h0 h2 u
      have hu0 : u.1.1 = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (Nat.eq_zero_of_le_zero u.2.2)
      have hum := u.2.1; rw [hu0] at hum
      rcases fin8_five_bits _ u.1.2 h5 hum with h | h
      · left
        have hu_eq : u = ⟨(⟨0, Nat.zero_lt_succ m⟩, 0), ⟨h0, le_rfl⟩⟩ := Subtype.ext (Prod.ext hu0 h)
        rw [hu_eq]
      · right
        have hu_eq : u = ⟨(⟨0, Nat.zero_lt_succ m⟩, 2), ⟨h2, le_rfl⟩⟩ := Subtype.ext (Prod.ext hu0 h)
        rw [hu_eq]
    · rw [if_neg h5] at hs
      have hs_eq := Option.some.inj hs
      subst hs_eq
      obtain ⟨hmask, hsne7⟩ := stateMask_mk_sub _ hm0 h5
      refine ⟨hmask.symm, hm0, ?_, fun h => absurd h hsne7⟩
      intro _
      obtain ⟨c₀, hc₀⟩ := fin8_exists_testBit_of_ne_zero hm0
      let anchor : prefSet rows 0 := ⟨(⟨0, Nat.zero_lt_succ m⟩, c₀), ⟨hc₀, le_rfl⟩⟩
      have hreach : ∀ u : prefSet rows 0, (Gpref rows 0).Reachable u anchor := by
        intro u
        have hu0 : u.1.1 = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (Nat.eq_zero_of_le_zero u.2.2)
        have hu' : (rows ⟨0, Nat.zero_lt_succ m⟩).val.testBit u.1.2.val = true := by
          have hm := u.2.1; rwa [hu0] at hm
        have : u = ⟨(⟨0, Nat.zero_lt_succ m⟩, u.1.2), ⟨hu', le_rfl⟩⟩ := Subtype.ext (Prod.ext hu0 rfl)
        rw [this]
        exact fin3_row_connected_of_ne_five rows hr h5 hu' hc₀
      exact { preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨anchor⟩ }
  | succ r ih =>
    intro hr s hs
    simp only [runPrefix] at hs
    cases hprev : runPrefix rows r (by omega) with
    | none => rw [hprev, Option.bind_none] at hs; simp at hs
    | some s₀ =>
      rw [hprev, Option.bind_some] at hs
      obtain ⟨hmask₀, hm₀_nz, hG_ne7, hG_eq7⟩ := ih (by omega) s₀ hprev
      let m₀ := rows ⟨r, by omega⟩
      let m₁ := rows ⟨r + 1, by omega⟩
      have hm₁_nz : m₁ ≠ 0 := by
        intro h0
        change stepState s₀ m₁ = some s at hs
        simp only [stepState, if_pos h0] at hs
        simp at hs
      by_cases hs7 : s₀ = 7
      · subst hs7
        have hr5 : m₀ = 5 := by simpa [stateMask] using hmask₀
        have h00 := bit0_of_eq_five _ hr5
        have h02 := bit2_of_eq_five _ hr5
        have hreach_prev := hG_eq7 rfl h00 h02
        have hm₁_57 : m₁ = 5 ∨ m₁ = 7 := by
          by_contra h
          push Not at h
          have hnone := stepState_7_other m₁ h.1 h.2
          change stepState 7 m₁ = some s at hs
          rw [hnone] at hs
          simp at hs
        rcases hm₁_57 with h15 | h17
        · change stepState 7 m₁ = some s at hs
          rw [h15] at hs
          have hs7' : 7 = s := Option.some.inj (by simpa [stepState] using hs)
          subst hs7'
          refine ⟨by change m₁ = 5; exact h15, hm₀_nz, fun h => absurd rfl h, ?_⟩
          intro _ h10 h12 u
          have hl0 : (Gpref rows (r + 1)).Reachable
              ⟨(⟨r, by omega⟩, 0), ⟨h00, Nat.le_succ r⟩⟩ ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩ :=
            Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)))
          have hl2 : (Gpref rows (r + 1)).Reachable
              ⟨(⟨r, by omega⟩, 2), ⟨h02, Nat.le_succ r⟩⟩ ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ :=
            Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)))
          by_cases hu : u.1.1.val ≤ r
          · rcases hreach_prev ⟨u.1, u.2.1, hu⟩ with h | h
            · left; exact (pref_reachable_mono rows (Nat.le_succ r) h).trans hl0
            · right; exact (pref_reachable_mono rows (Nat.le_succ r) h).trans hl2
          · have hu_le := u.2.2
            have hueq : u.1.1 = ⟨r + 1, by omega⟩ := Fin.ext (Nat.le_antisymm hu_le (Nat.lt_of_not_ge hu))
            have hum := u.2.1; rw [hueq] at hum
            rcases fin8_five_bits _ u.1.2 h15 hum with h | h
            · left
              have hu_eq : u = ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq h)
              rw [hu_eq]
            · right
              have hu_eq : u = ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq h)
              rw [hu_eq]
        · change stepState 7 m₁ = some s at hs
          rw [h17] at hs
          have hs6 : 6 = s := Option.some.inj (by simpa [stepState] using hs)
          subst hs6
          refine ⟨by change m₁ = 7; exact h17, hm₀_nz, ?_, fun h => by omega⟩
          intro _
          exact pref_connected_of_split_seven rows hr hr5 h17 hreach_prev
      · have hG := hG_ne7 hs7
        have hand : (stateMask s₀).val &&& m₁.val ≠ 0 := by
          intro h0
          change stepState s₀ m₁ = some s at hs
          rw [stepState_eq_none_of_and_zero s₀ m₁ hs7 h0] at hs
          simp at hs
        have hand_m₀ : m₀.val &&& m₁.val ≠ 0 := by
          dsimp only [m₀]; rw [hmask₀]; exact hand
        by_cases h15 : m₁ = 5
        · by_cases hboth : (m₀.val &&& 5) = 5
          · have hboth' : ((stateMask s₀).val &&& 5) = 5 := by
              dsimp only [m₀] at hboth; rwa [← hmask₀]
            have hstep := stepState_ne7_five_merged s₀ hs7 hboth'
            change stepState s₀ m₁ = some s at hs
            rw [h15, hstep] at hs
            have hs4 : 4 = s := Option.some.inj hs
            subst hs4
            refine ⟨by change m₁ = 5; exact h15, hm₀_nz, ?_, fun h => by omega⟩
            intro _
            obtain ⟨h00, h02⟩ := bit0_bit2_of_and_five _ hboth
            exact pref_connected_step_five_merged rows hr hG h15 h00 h02
          · have h5_nz : ((stateMask s₀).val &&& 5) ≠ 0 := by
              change (stateMask s₀).val &&& (5 : Fin 8).val ≠ 0
              rw [← h15]
              exact hand
            have hboth' : ((stateMask s₀).val &&& 5) ≠ 5 := by
              dsimp only [m₀] at hboth; rwa [← hmask₀]
            have hstep := stepState_ne7_five_split s₀ hs7 h5_nz hboth'
            change stepState s₀ m₁ = some s at hs
            rw [h15, hstep] at hs
            have hs7' : 7 = s := Option.some.inj hs
            subst hs7'
            refine ⟨by change m₁ = 5; exact h15, hm₀_nz, fun h => absurd rfl h, ?_⟩
            intro _ h10 h12 u
            have hand5 : (m₀.val &&& 5) ≠ 0 := by
              change m₀.val &&& (5 : Fin 8).val ≠ 0
              dsimp only [m₁] at h15
              rw [← h15]
              exact hand_m₀
            rcases split_one_bit_of_and_five _ hand5 hboth with ⟨h00, _⟩ | ⟨_, h02⟩
            · let a₀ : prefSet rows r := ⟨(⟨r, by omega⟩, 0), ⟨h00, le_rfl⟩⟩
              have hl0 : (Gpref rows (r + 1)).Reachable
                  ⟨a₀.1, a₀.2.1, Nat.le_trans a₀.2.2 (Nat.le_succ r)⟩ ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩ :=
                Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)))
              by_cases hu : u.1.1.val ≤ r
              · left; exact (pref_reachable_mono rows (Nat.le_succ r) (hG.preconnected ⟨u.1, u.2.1, hu⟩ a₀)).trans hl0
              · have hu_le := u.2.2
                have hueq : u.1.1 = ⟨r + 1, by omega⟩ := Fin.ext (Nat.le_antisymm hu_le (Nat.lt_of_not_ge hu))
                have hum := u.2.1; rw [hueq] at hum
                rcases fin8_five_bits _ u.1.2 h15 hum with h | h
                · left
                  have hu_eq : u = ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq h)
                  rw [hu_eq]
                · right
                  have hu_eq : u = ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq h)
                  rw [hu_eq]
            · let a₂ : prefSet rows r := ⟨(⟨r, by omega⟩, 2), ⟨h02, le_rfl⟩⟩
              have hl2 : (Gpref rows (r + 1)).Reachable
                  ⟨a₂.1, a₂.2.1, Nat.le_trans a₂.2.2 (Nat.le_succ r)⟩ ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ :=
                Adj.reachable (gpref_adj_iff.mpr (grid_adj_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)))
              by_cases hu : u.1.1.val ≤ r
              · right; exact (pref_reachable_mono rows (Nat.le_succ r) (hG.preconnected ⟨u.1, u.2.1, hu⟩ a₂)).trans hl2
              · have hu_le := u.2.2
                have hueq : u.1.1 = ⟨r + 1, by omega⟩ := Fin.ext (Nat.le_antisymm hu_le (Nat.lt_of_not_ge hu))
                have hum := u.2.1; rw [hueq] at hum
                rcases fin8_five_bits _ u.1.2 h15 hum with h | h
                · left
                  have hu_eq : u = ⟨(⟨r + 1, by omega⟩, 0), ⟨h10, le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq h)
                  rw [hu_eq]
                · right
                  have hu_eq : u = ⟨(⟨r + 1, by omega⟩, 2), ⟨h12, le_rfl⟩⟩ := Subtype.ext (Prod.ext hueq h)
                  rw [hu_eq]
        · have hstep := stepState_ne7_other s₀ m₁ hs7 hm₁_nz h15 hand
          change stepState s₀ m₁ = some s at hs
          rw [hstep] at hs
          have hs_eq := Option.some.inj hs
          subst hs_eq
          obtain ⟨hmask₁, hsne7⟩ := stateMask_mk_sub _ hm₁_nz h15
          refine ⟨hmask₁.symm, hm₀_nz, ?_, fun h => absurd h hsne7⟩
          intro _
          obtain ⟨c, hc0, hc1⟩ := fin8_and_ne_zero_exists _ _ hand_m₀
          exact pref_connected_step_ne_five rows hr hG h15 hc0 hc1

private lemma good_iff_runFun {m : ℕ} (rows : Fin (m + 1) → Fin 8) :
    good (gridOfRows rows) ↔ ∃ s : Fin 8, s ≠ 7 ∧ runFun m rows = some s := by
  have hrf : runFun m rows = runPrefix rows m le_rfl := (runPrefix_eq_runFun rows m le_rfl).symm
  rw [hrf]
  constructor
  · intro hg
    obtain ⟨s, hs_eq, hmask, _, h7⟩ := good_to_runPrefix rows hg m le_rfl
    have hsne7 : s ≠ 7 := by
      intro hs7
      subst hs7
      have hm5 : rows ⟨m, Nat.lt_succ_self m⟩ = 5 := by simpa [stateMask] using hmask
      have h0 := bit0_of_eq_five _ hm5
      have h2 := bit2_of_eq_five _ hm5
      apply h7 rfl h0 h2
      have hfull : prefSet rows m = (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) := prefSet_full rows
      let u0 : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) :=
        ⟨(⟨m, Nat.lt_succ_self m⟩, 0), by rw [Finset.mem_coe, gridOfRows, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h0⟩⟩
      let u2 : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) :=
        ⟨(⟨m, Nat.lt_succ_self m⟩, 2), by rw [Finset.mem_coe, gridOfRows, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h2⟩⟩
      obtain ⟨w⟩ := hg.1.preconnected u0 u2
      let φ : ones (gridOfRows rows) →g Gpref rows m :=
        ⟨fun x => ⟨x.1, by rw [hfull]; exact x.2⟩, fun h => h⟩
      exact ⟨w.map φ⟩
    exact ⟨s, hsne7, hs_eq⟩
  · rintro ⟨s, hsne7, hs_eq⟩
    obtain ⟨hmask, hm0, hG_ne7, _⟩ := runPrefix_to_good rows m le_rfl s hs_eq
    have hG := hG_ne7 hsne7
    have hfull : prefSet rows m = (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) := prefSet_full rows
    obtain ⟨c0, hc0⟩ := fin8_exists_testBit_of_ne_zero hm0
    have hmm_nz : rows ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by rw [hmask]; exact stateMask_ne_zero s
    obtain ⟨cm, hcm⟩ := fin8_exists_testBit_of_ne_zero hmm_nz
    let p : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) :=
      ⟨(⟨0, Nat.zero_lt_succ m⟩, c0), by rw [Finset.mem_coe, gridOfRows, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc0⟩⟩
    let q : (gridOfRows rows : Set (Fin (m + 1) × Fin 3)) :=
      ⟨(⟨m, Nat.lt_succ_self m⟩, cm), by rw [Finset.mem_coe, gridOfRows, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcm⟩⟩
    have hconn : (ones (gridOfRows rows)).Connected := by
      refine { preconnected := fun u v => ?_, nonempty := ⟨p⟩ }
      obtain ⟨w⟩ := hG.preconnected ⟨u.1, by rw [hfull]; exact u.2⟩ ⟨v.1, by rw [hfull]; exact v.2⟩
      let ψ : Gpref rows m →g ones (gridOfRows rows) :=
        ⟨fun x => ⟨x.1, by rw [← hfull]; exact x.2⟩, fun h => h⟩
      exact ⟨w.map ψ⟩
    exact ⟨hconn, p, q, rfl, by simp [q], hconn.preconnected p q⟩

private lemma init_snoc' {k : ℕ} (f : Fin (k + 1) → Fin 8) (x : Fin 8) :
    Fin.init (@Fin.snoc (k + 1) (fun _ => Fin 8) f x) = f := by
  funext i
  simp [Fin.init_def, Fin.snoc]
  intro h
  omega

private lemma snoc_last' {k : ℕ} (f : Fin (k + 1) → Fin 8) (x : Fin 8) :
    @Fin.snoc (k + 1) (fun _ => Fin 8) f x (Fin.last (k + 1)) = x := by
  simp [Fin.snoc]

private def splitSnocEquiv (k : ℕ) : (Fin (k + 2) → Fin 8) ≃ (Fin (k + 1) → Fin 8) × Fin 8 where
  toFun f := (Fin.init f, f (Fin.last (k + 1)))
  invFun p := @Fin.snoc (k + 1) (fun _ => Fin 8) p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := by
    dsimp only
    exact Prod.ext (init_snoc' p.1 p.2) (snoc_last' p.1 p.2)

private lemma card_runFun (k : ℕ) (t : Fin 8) :
    (((Finset.univ : Finset (Fin (k + 1) → Fin 8)).filter
      (fun f => runFun k f = some t)).card : ℤ) = dpVec k t := by
  induction k generalizing t with
  | zero =>
    have hc : ((Finset.univ : Finset (Fin 1 → Fin 8)).filter (fun f => runFun 0 f = some t)).card =
        ((Finset.univ : Finset (Fin 8)).filter (fun mask => initState mask = some t)).card := by
      refine Finset.card_bij (fun f _ => f 0) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_univ _, hf.2⟩
      · intro f₁ _ f₂ _ h
        funext i; rw [Fin.eq_zero i]; exact h
      · intro mask hm
        rw [Finset.mem_filter] at hm
        refine ⟨fun _ => mask, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hm.2⟩
    simp only [dpVec, initVec, hc]
  | succ k ih =>
    have hsplit : ((Finset.univ : Finset (Fin (k + 2) → Fin 8)).filter
          (fun f => runFun (k + 1) f = some t)).card =
        ((Finset.univ : Finset ((Fin (k + 1) → Fin 8) × Fin 8)).filter
          (fun p => (runFun k p.1).bind (fun s => stepState s p.2) = some t)).card := by
      refine Finset.card_bij (fun f _ => splitSnocEquiv k f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_univ _, hf.2⟩
      · intro f₁ _ f₂ _ h
        exact (splitSnocEquiv k).injective h
      · intro p hp
        refine ⟨(splitSnocEquiv k).symm p, ?_, (splitSnocEquiv k).apply_symm_apply p⟩
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hpair := (splitSnocEquiv k).apply_symm_apply p
        have h1 : Fin.init ((splitSnocEquiv k).symm p) = p.1 := congrArg Prod.fst hpair
        have h2 : (splitSnocEquiv k).symm p (Fin.last (k + 1)) = p.2 := congrArg Prod.snd hpair
        dsimp only [runFun]
        rw [h1, h2]
        exact hp.2
    have hfib : ((Finset.univ : Finset ((Fin (k + 1) → Fin 8) × Fin 8)).filter
          (fun p => (runFun k p.1).bind (fun s => stepState s p.2) = some t)).card =
        ∑ s : Fin 8,
          ((Finset.univ : Finset (Fin (k + 1) → Fin 8)).filter (fun f => runFun k f = some s)).card *
          ((Finset.univ : Finset (Fin 8)).filter (fun mask => stepState s mask = some t)).card := by
      have hbi : ((Finset.univ : Finset ((Fin (k + 1) → Fin 8) × Fin 8)).filter
            (fun p => (runFun k p.1).bind (fun s => stepState s p.2) = some t)) =
          (Finset.univ : Finset (Fin 8)).biUnion (fun s =>
            ((Finset.univ : Finset (Fin (k + 1) → Fin 8)).filter (fun f => runFun k f = some s)) ×ˢ
            ((Finset.univ : Finset (Fin 8)).filter (fun mask => stepState s mask = some t))) := by
        ext ⟨f, mask⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
        constructor
        · intro h
          cases hrf : runFun k f with
          | none => simp [hrf] at h
          | some s =>
            rw [hrf, Option.bind_some] at h
            exact ⟨s, rfl, h⟩
        · rintro ⟨s, hs1, hs2⟩
          rw [hs1, Option.bind_some, hs2]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ => Finset.card_product _ _
      · intro s₁ _ s₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        rintro ⟨f, mask⟩ h₁ h₂
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have : some s₁ = some s₂ := h₁.1.symm.trans h₂.1
        exact hne (Option.some.inj this)
    rw [hsplit, hfib]
    push_cast
    simp only [dpVec, transMat]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ih s]

private lemma a_succ_eq_sum_dpVec (k : ℕ) :
    (a (k + 1) : ℤ) = ∑ s ∈ (Finset.univ : Finset (Fin 8)).filter (fun s => s ≠ 7), dpVec k s := by
  classical
  have ha : a (k + 1) =
      ((Finset.univ : Finset (Fin (k + 1) → Fin 8)).filter (fun f => good (gridOfRows f))).card := by
    unfold a
    refine Finset.card_bij (fun S _ => rowMask S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rwa [gridOfRows_rowMask]
    · intro S₁ _ S₂ _ h
      have := congrArg gridOfRows h
      rwa [gridOfRows_rowMask, gridOfRows_rowMask] at this
    · intro f hf
      refine ⟨gridOfRows f, ?_, funext (rowMask_gridOfRows f)⟩
      simpa using hf
  have hbi : (Finset.univ : Finset (Fin (k + 1) → Fin 8)).filter (fun f => good (gridOfRows f)) =
      ((Finset.univ : Finset (Fin 8)).filter (fun s => s ≠ 7)).biUnion
        (fun s => (Finset.univ : Finset (Fin (k + 1) → Fin 8)).filter (fun f => runFun k f = some s)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact good_iff_runFun f
  rw [ha, hbi, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun s _ => card_runFun k s
  · intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (Option.some.inj (h₁.symm.trans h₂))

private def krylov (k : ℕ) (t : Fin 8) : ℤ :=
  dpVec (k + 6) t - 7 * dpVec (k + 5) t + 11 * dpVec (k + 4) t -
    6 * dpVec (k + 3) t - dpVec (k + 2) t + 7 * dpVec (k + 1) t - dpVec k t

private lemma krylov_base : ∀ t : Fin 8, krylov 0 t = 0 := by
  decide

private lemma krylov_step (k : ℕ) (t : Fin 8) :
    krylov (k + 1) t = ∑ s : Fin 8, krylov k s * transMat s t := by
  symm
  simp only [krylov, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_assoc]
  rfl

private lemma krylov_eq_zero (k : ℕ) (t : Fin 8) : krylov k t = 0 := by
  induction k generalizing t with
  | zero => exact krylov_base t
  | succ k ih =>
    rw [krylov_step]
    simp [ih]

private theorem main_proved : type_of% @OMA.S_oeis_a163029.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have hk : ∀ s : Fin 8, dpVec (k + 6) s =
      7 * dpVec (k + 5) s - 11 * dpVec (k + 4) s + 6 * dpVec (k + 3) s +
        dpVec (k + 2) s - 7 * dpVec (k + 1) s + dpVec k s := by
    intro s
    have h0 := krylov_eq_zero k s
    unfold krylov at h0
    linarith
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
    show k + 7 - 5 = k + 2 by omega, show k + 7 - 6 = k + 1 by omega]
  rw [show k + 7 = (k + 6) + 1 by omega, a_succ_eq_sum_dpVec (k + 6),
    a_succ_eq_sum_dpVec (k + 5), a_succ_eq_sum_dpVec (k + 4),
    a_succ_eq_sum_dpVec (k + 3), a_succ_eq_sum_dpVec (k + 2),
    a_succ_eq_sum_dpVec (k + 1), a_succ_eq_sum_dpVec k]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact hk s

end OMA.S_oeis_a163029

theorem OMA.solution : type_of% @OMA.S_oeis_a163029.main := OMA.S_oeis_a163029.main_proved
