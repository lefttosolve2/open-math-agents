import OMAStatements.S_arxiv_2206_12979

namespace OMA.S_arxiv_2206_12979

def LexLt {b : ℕ} (x y : Fin b → ℤ) : Prop :=
  ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i

def LexLe {b : ℕ} (x y : Fin b → ℤ) : Prop :=
  x = y ∨ LexLt x y

theorem shiftSub {b : ℕ} (x y v : Fin b → ℤ) :
    LexLe x y → LexLe (x - v) (y - v) := by
  rintro (rfl | ⟨i, hbefore, hlt⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨i, fun j hj => by simp [hbefore j hj], by simpa using hlt⟩

theorem lexNotLe {b : ℕ} {x y : Fin b → ℤ} (hxy : LexLt x y) (hyx : LexLe y x) :
    False := by
  obtain ⟨i, hi, hi'⟩ := hxy
  rcases hyx with h | ⟨j, hj, hj'⟩
  · rw [h] at hi'
    exact (lt_irrefl _) hi'
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact (ne_of_lt hi') (hj i hij).symm
    · exact (lt_asymm hi' hj')
    · exact (ne_of_lt hj') (hi j hji).symm

private theorem positiveBefore {b : ℕ} {x y : Fin b → ℤ} {i : Fin b}
    (hx : ∀ j, j < i → x j = 0) (hy : LexLt 0 y) (hle : LexLe y x) :
    (∀ j, j < i → y j = 0) ∧ 0 ≤ y i ∧ y i ≤ x i := by
  obtain ⟨k, hbefore, hk⟩ := hy
  have hki : i ≤ k := by
    by_contra! h
    have hxy : LexLt x y := ⟨k, fun j hj => by
      rw [hx j (hj.trans h)]
      exact hbefore j hj, by simpa [hx k h] using hk⟩
    exact lexNotLe hxy hle
  have hzero : ∀ j, j < i → y j = 0 := fun j hj => (hbefore j (hj.trans_le hki)).symm
  refine ⟨hzero, ?_, ?_⟩
  · rcases eq_or_lt_of_le hki with rfl | h
    · exact le_of_lt hk
    · rw [← hbefore i h]
      exact le_refl 0
  · by_contra! h
    exact lexNotLe ⟨i, fun j hj => (hx j hj).trans (hzero j hj).symm, h⟩ hle

/-- The first differing coordinate rules out the alternating pattern. -/
theorem impossible {b : ℕ} (x y z : Fin b → ℤ) {s₀ s₁ s₂ : ℤ}
    (hs₀ : 0 < s₀) (hs₁ : s₀ < s₁) (hs₂ : s₁ < s₂)
    (xp : LexLt 0 x) (yp : LexLt 0 y) (zp : LexLt 0 z)
    (yx : LexLe y x) (zx : LexLe z x) (xyz : LexLe x (y + z))
    (xc : ∀ i, x i = -s₁ ∨ x i = 0 ∨ x i = s₁)
    (yc : ∀ i, y i = -s₀ ∨ y i = 0 ∨ y i = s₀)
    (zc : ∀ i, z i = -s₂ ∨ z i = 0 ∨ z i = s₂) :
    False := by
  obtain ⟨i, hbefore, hpos⟩ := xp
  have hx : ∀ j, j < i → x j = 0 := fun j hj => (hbefore j hj).symm
  change 0 < x i at hpos
  obtain ⟨hy, hy0, _⟩ := positiveBefore hx yp yx
  obtain ⟨hz, hz0, hzle⟩ := positiveBefore hx zp zx
  have hxi : x i = s₁ := by rcases xc i with h | h | h <;> omega
  have hyi : y i ≤ s₀ := by rcases yc i with h | h | h <;> omega
  have hzi : z i = 0 := by rcases zc i with h | h | h <;> omega
  apply lexNotLe _ xyz
  refine ⟨i, fun j hj => ?_, ?_⟩
  · simp [hx j hj, hy j hj, hz j hj]
  · change y i + z i < x i
    omega

private theorem lexOfDifference {b : ℕ} {x y u v : Fin b → ℤ}
    (hle : LexLe x y) (heq : ∀ i, y i - x i = v i - u i) : LexLe u v := by
  rcases hle with rfl | ⟨i, hbefore, hi⟩
  · left
    funext i
    specialize heq i
    omega
  · right
    refine ⟨i, fun j hj => ?_, ?_⟩
    · have h := heq j
      rw [hbefore j hj] at h
      omega
    · have h := heq i
      omega

private theorem subsetOfThree {b : ℕ} (c c' t t' r : Fin b → ℤ) (s : ℤ)
    (ht : ∀ i, t i = 0 ∨ t i = 1) (ht' : ∀ i, t' i = 0 ∨ t' i = 1)
    (hr : ∀ i, r i = c i + s * t i) (hr' : ∀ i, r i = c' i + s * t' i) :
    ∀ i, (c' - c) i = -s ∨ (c' - c) i = 0 ∨ (c' - c) i = s := by
  intro i
  change c' i - c i = -s ∨ c' i - c i = 0 ∨ c' i - c i = s
  have h := (hr i).symm.trans (hr' i)
  rcases ht i with hi | hi <;> rcases ht' i with hi' | hi' <;>
    simp only [hi, hi', mul_zero, mul_one, add_zero] at h <;> omega

private theorem vectorLt {b : ℕ} {c c' t t' r : Fin b → ℤ} {s : ℤ}
    (hs : 0 < s) (hcc' : LexLe c c') (hdistinct : (c, t) ≠ (c', t'))
    (hr : ∀ i, r i = c i + s * t i) (hr' : ∀ i, r i = c' i + s * t' i) :
    LexLt 0 (c' - c) := by
  rcases hcc' with rfl | ⟨i, hi, hi'⟩
  · exfalso
    apply hdistinct
    congr 1
    funext j
    apply mul_left_cancel₀ hs.ne'
    have h := (hr j).symm.trans (hr' j)
    omega
  · refine ⟨i, fun j hj => ?_, ?_⟩
    · change 0 = c' j - c j
      rw [hi j hj, sub_self]
    · change 0 < c' i - c i
      omega

/-- No copy of the six-edge pattern can respect both vertex orders. -/
theorem noOrderedIncidence {b : ℕ}
    (c₀ c₁ c₂ c₃ t₀ t₁ t₂ t₃ r₀ r₁ r₂ : Fin b → ℤ) {s₀ s₁ s₂ : ℤ}
    (hs₀ : 0 < s₀) (hs₁ : s₀ < s₁) (hs₂ : s₁ < s₂)
    (hc₀₁ : LexLe c₀ c₁) (hc₁₂ : LexLe c₁ c₂) (hc₂₃ : LexLe c₂ c₃)
    (hc₀₂ : LexLe c₀ c₂) (hc₀₃ : LexLe c₀ c₃) (hc₁₃ : LexLe c₁ c₃)
    (hd₀₂ : (c₀, t₀) ≠ (c₂, t₂)) (hd₀₃ : (c₀, t₀) ≠ (c₃, t₃))
    (hd₁₃ : (c₁, t₁) ≠ (c₃, t₃))
    (ht₀ : ∀ i, t₀ i = 0 ∨ t₀ i = 1) (ht₁ : ∀ i, t₁ i = 0 ∨ t₁ i = 1)
    (ht₂ : ∀ i, t₂ i = 0 ∨ t₂ i = 1) (ht₃ : ∀ i, t₃ i = 0 ∨ t₃ i = 1)
    (h₀₀ : ∀ i, r₀ i = c₀ i + s₀ * t₀ i) (h₀₂ : ∀ i, r₀ i = c₂ i + s₀ * t₂ i)
    (h₁₀ : ∀ i, r₁ i = c₀ i + s₁ * t₀ i) (h₁₃ : ∀ i, r₁ i = c₃ i + s₁ * t₃ i)
    (h₂₁ : ∀ i, r₂ i = c₁ i + s₂ * t₁ i) (h₂₃ : ∀ i, r₂ i = c₃ i + s₂ * t₃ i) :
    False := by
  apply impossible (c₃ - c₀) (c₂ - c₀) (c₃ - c₁) hs₀ hs₁ hs₂
  · exact vectorLt (hs₀.trans hs₁) hc₀₃ hd₀₃ h₁₀ h₁₃
  · exact vectorLt hs₀ hc₀₂ hd₀₂ h₀₀ h₀₂
  · exact vectorLt (hs₀.trans (hs₁.trans hs₂)) hc₁₃ hd₁₃ h₂₁ h₂₃
  · exact shiftSub c₂ c₃ c₀ hc₂₃
  · apply lexOfDifference hc₀₁
    intro i
    simp only [Pi.sub_apply]
    ring
  · apply lexOfDifference hc₁₂
    intro i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · exact subsetOfThree c₀ c₃ t₀ t₃ r₁ s₁ ht₀ ht₃ h₁₀ h₁₃
  · exact subsetOfThree c₀ c₂ t₀ t₂ r₀ s₀ ht₀ ht₂ h₀₀ h₀₂
  · exact subsetOfThree c₁ c₃ t₁ t₃ r₂ s₂ ht₁ ht₃ h₂₁ h₂₃

open Filter Asymptotics in
/-- The edge density lower bound outgrows every fixed power of the logarithm
of the host vertex count, using an upper bound of `5 * b^2` for that logarithm. -/
theorem exponentialBeatsPolylog (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ b : ℕ, 0 < b ∧ C * (5 * (b : ℝ) ^ 2) ^ k < 2 ^ b / 3 := by
  let D : ℝ := 6 * C * 5 ^ k
  have hD : 0 < D := by dsimp [D]; positivity
  have he := (isLittleO_pow_exp_pos_mul_atTop (2 * k)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).bound (inv_pos.mpr hD)
  have heN : ∀ᶠ b : ℕ in atTop,
      ‖(b : ℝ) ^ (2 * k)‖ ≤ D⁻¹ * ‖Real.exp (Real.log 2 * b)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually he
  have hbN : ∀ᶠ b : ℕ in atTop, 0 < b := eventually_gt_atTop 0
  obtain ⟨b, hle, hb⟩ := (heN.and hbN).exists
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm (Real.log 2), Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← div_eq_inv_mul, le_div_iff₀ hD] at hle
  have hcost : D * (b : ℝ) ^ (2 * k) = 6 * (C * (5 * (b : ℝ) ^ 2) ^ k) := by
    rw [mul_pow, pow_mul]
    dsimp [D]
    ring
  rw [mul_comm] at hle
  rw [hcost] at hle
  have hc : 0 < C * (5 * (b : ℝ) ^ 2) ^ k := by positivity
  exact ⟨b, hb, by linarith⟩

private def patternEdge (i : Fin 6) : Sym2 (Fin 7) :=
  ![s(1, 2), s(2, 3), s(5, 6), s(0, 1), s(3, 4), s(4, 5)] i

private def pattern : OrderedGraph (Fin 7) (Fin 6) where
  edge := patternEdge
  injective_edge := by decide
  no_loops := by decide

private lemma pattern_graph : pattern.graph = SimpleGraph.pathGraph 7 := by
  ext u v
  rw [OrderedGraph.graph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.pathGraph_adj]
  change (∃ i : Fin 6, patternEdge i = s(u, v)) ∧ u ≠ v ↔ _
  revert u v
  decide

private lemma pattern_acyclic : pattern.graph.IsAcyclic := by
  have h : pattern.graph.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨pattern_graph ▸ ?_, ?_⟩
    · exact SimpleGraph.pathGraph_connected 6
    · have he : pattern.graph.edgeSet = Set.range pattern.edge := by
        rw [OrderedGraph.graph, SimpleGraph.edgeSet_fromEdgeSet]
        ext x
        constructor
        · exact fun hx => hx.1
        · rintro ⟨i, rfl⟩
          exact ⟨⟨i, rfl⟩, pattern.no_loops i⟩
      rw [he, Nat.card_congr (Equiv.ofInjective _ pattern.injective_edge).symm]
      simp
  exact h.isAcyclic

private def evenVertex (v : Fin 7) : Bool := decide (v.val % 2 = 0)

private lemma pattern_close : pattern.CloseColorClass := by
  refine ⟨evenVertex, ?_, ?_⟩
  · rw [pattern_graph]
    change ∀ u v : Fin 7, (SimpleGraph.pathGraph 7).Adj u v → _
    simp only [SimpleGraph.pathGraph_adj]
    decide
  · change ∀ v : Fin 7, evenVertex v = true →
      ∀ e f g : Fin 6, e < f → f < g →
        v ∈ patternEdge e → v ∈ patternEdge g → v ∈ patternEdge f
    decide

private abbrev Row (b m M : ℕ) := Fin m × (Fin b → Fin (M + m))
private abbrev Column (b M : ℕ) := Lex ((Lex (Fin b → Fin M)) × (Lex (Fin b → Fin 2)))
private abbrev HostEdge (b m M : ℕ) := Lex (Column b M × Fin m)

private abbrev columnOf {b m M : ℕ} (e : HostEdge b m M) : Column b M := (ofLex e).1
private abbrev stepOf {b m M : ℕ} (e : HostEdge b m M) : Fin m := (ofLex e).2
private abbrev coords {b M : ℕ} (c : Column b M) : Fin b → Fin M := ofLex (ofLex c).1
private abbrev bits {b M : ℕ} (c : Column b M) : Fin b → Fin 2 := ofLex (ofLex c).2
private abbrev step {m : ℕ} (s : Fin m) : ℕ := s.val + 1

private def rowOf {b m M : ℕ} (e : HostEdge b m M) : Row b m M :=
  (stepOf e, fun i =>
    ⟨(coords (columnOf e) i).val + step (stepOf e) * (bits (columnOf e) i).val, by
      have h := (coords (columnOf e) i).isLt
      have h' := (stepOf e).isLt
      have hbit := (bits (columnOf e) i).isLt
      rcases (show (bits (columnOf e) i).val = 0 ∨ (bits (columnOf e) i).val = 1 by omega)
        with h0 | h1
      · rw [h0, mul_zero, add_zero]
        omega
      · rw [h1, mul_one]
        dsimp only [step]
        omega⟩)

private def host (b m M : ℕ) :
    OrderedGraph (Row b m M ⊕ Column b M) (HostEdge b m M) where
  edge e := s(Sum.inl (rowOf e), Sum.inr (columnOf e))
  injective_edge := by
    intro e f h
    change s(Sum.inl (rowOf e), Sum.inr (columnOf e)) =
      s(Sum.inl (rowOf f), Sum.inr (columnOf f)) at h
    rcases Sym2.eq_iff.mp h with ⟨hrow, hcol⟩ | ⟨h, _⟩
    · apply ofLex_inj.mp
      exact Prod.ext (Sum.inr.inj hcol) (congrArg Prod.fst (Sum.inl.inj hrow))
    · cases h
  no_loops e := by simp [Sym2.mk_isDiag_iff]

private lemma host_mem {b m M : ℕ} {v : Row b m M ⊕ Column b M} {e : HostEdge b m M} :
    v ∈ (host b m M).edge e ↔ v = Sum.inl (rowOf e) ∨ v = Sum.inr (columnOf e) :=
  Sym2.mem_iff

private lemma column_mono {b m M : ℕ} :
    Monotone (columnOf : HostEdge b m M → Column b M) :=
  Prod.Lex.monotone_fst_ofLex

private lemma column_close {b m M : ℕ} (c : Column b M) :
    (host b m M).Close (Sum.inr c) := by
  intro e f g hef hfg he hg
  have he' : c = columnOf e := by simpa [host_mem] using he
  have hg' : c = columnOf g := by simpa [host_mem] using hg
  rw [host_mem]
  exact Or.inr (congrArg Sum.inr (le_antisymm
    (hg' ▸ column_mono hfg.le) (he' ▸ column_mono hef.le))).symm

private lemma map_mem {V W : Type} (v : V → W) {x : V} {e : Sym2 V}
    (h : x ∈ e) : v x ∈ e.map v := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at *
    exact h.imp (congrArg v) (congrArg v)

private lemma cols_lex {b M : ℕ} {c d : Column b M} (h : c ≤ d) :
    LexLe (fun i => ((coords c i).val : ℤ)) (fun i => ((coords d i).val : ℤ)) := by
  have h' := Prod.Lex.monotone_fst_ofLex h
  rcases eq_or_lt_of_le h' with he | hl
  · exact Or.inl (congrArg (fun q : Lex (Fin b → Fin M) => fun i => ((ofLex q i).val : ℤ)) he)
  · obtain ⟨i, hbefore, hi⟩ := hl
    refine Or.inr ⟨i, fun j hj => ?_, ?_⟩
    · exact congrArg (fun x : Fin M => (x.val : ℤ)) (hbefore j hj)
    · change (coords c i).val < (coords d i).val at hi
      change ((coords c i).val : ℤ) < (coords d i).val
      exact_mod_cast hi

private lemma cols_bits_injective {b M : ℕ} : Function.Injective
    (fun c : Column b M =>
      ((fun i => ((coords c i).val : ℤ)), (fun i => ((bits c i).val : ℤ)))) := by
  intro c d h
  apply ofLex_inj.mp
  apply Prod.ext
  · apply ofLex_inj.mp
    funext i
    apply Fin.ext
    have hi : ((coords c i).val : ℤ) = (coords d i).val := congrFun (congrArg Prod.fst h) i
    exact_mod_cast hi
  · apply ofLex_inj.mp
    funext i
    apply Fin.ext
    have hi : ((bits c i).val : ℤ) = (bits d i).val := congrFun (congrArg Prod.snd h) i
    exact_mod_cast hi

private lemma host_avoids (b m M : ℕ) : ¬ (host b m M).Contains pattern := by
  rintro ⟨v, e, he, hedge⟩
  have hm (i : Fin 6) (j : Fin 7) (h : j ∈ pattern.edge i) :
      v j ∈ (host b m M).edge (e i) := hedge i ▸ map_mem v h
  have hnot : v 1 ∉ (host b m M).edge (e 1) := by
    rw [← hedge]
    change v 1 ∉ (s((2 : Fin 7), (3 : Fin 7))).map v
    simp [Sym2.mem_iff, v.injective.eq_iff]
  have hnotclose : ¬ (host b m M).Close (v 1) :=
    fun hc => hnot (hc (he (by decide : (0 : Fin 6) < 1))
      (he (by decide : (1 : Fin 6) < 3)) (hm 0 1 (by decide)) (hm 3 1 (by decide)))
  have hr0 : v 1 = Sum.inl (rowOf (e 0)) := by
    rcases host_mem.mp (hm 0 1 (by decide)) with h | h
    · exact h
    · exact False.elim (hnotclose (h ▸ column_close (columnOf (e 0))))
  have other_col {i : Fin 6} {u w : Fin 7} {r : Row b m M}
      (hu : v u = Sum.inl r) (huw : u ≠ w)
      (hu' : u ∈ pattern.edge i) (hw' : w ∈ pattern.edge i) :
      v w = Sum.inr (columnOf (e i)) := by
    have hh := host_mem.mp (hm i u hu')
    have hr : r = rowOf (e i) := by simpa [hu] using hh
    rcases host_mem.mp (hm i w hw') with h | h
    · exact False.elim (huw (v.injective (hu.trans (hr ▸ h.symm))))
    · exact h
  have other_row {i : Fin 6} {u w : Fin 7} {c : Column b M}
      (hu : v u = Sum.inr c) (huw : u ≠ w)
      (hu' : u ∈ pattern.edge i) (hw' : w ∈ pattern.edge i) :
      v w = Sum.inl (rowOf (e i)) := by
    have hh := host_mem.mp (hm i u hu')
    have hc : c = columnOf (e i) := by simpa [hu] using hh
    rcases host_mem.mp (hm i w hw') with h | h
    · exact h
    · exact False.elim (huw (v.injective (hu.trans (hc ▸ h.symm))))
  have hc0 := other_col hr0 (by decide : (1 : Fin 7) ≠ 2)
    (by decide : (1 : Fin 7) ∈ pattern.edge 0) (by decide)
  have hr1 := other_row hc0 (by decide : (2 : Fin 7) ≠ 3)
    (by decide : (2 : Fin 7) ∈ pattern.edge 1) (by decide)
  have hc3 := other_col hr1 (by decide : (3 : Fin 7) ≠ 4)
    (by decide : (3 : Fin 7) ∈ pattern.edge 4) (by decide)
  have hr2 := other_row hc3 (by decide : (4 : Fin 7) ≠ 5)
    (by decide : (4 : Fin 7) ∈ pattern.edge 5) (by decide)
  have hc1 := other_col hr2 (by decide : (5 : Fin 7) ≠ 6)
    (by decide : (5 : Fin 7) ∈ pattern.edge 2) (by decide)
  have hc2 := other_col hr0 (by decide : (1 : Fin 7) ≠ 0)
    (by decide : (1 : Fin 7) ∈ pattern.edge 3) (by decide)
  have row_eq {i : Fin 6} {u : Fin 7} {r : Row b m M}
      (hu : v u = Sum.inl r) (hu' : u ∈ pattern.edge i) : r = rowOf (e i) := by
    simpa [hu, host_mem] using hm i u hu'
  have col_eq {i : Fin 6} {u : Fin 7} {c : Column b M}
      (hu : v u = Sum.inr c) (hu' : u ∈ pattern.edge i) : c = columnOf (e i) := by
    simpa [hu, host_mem] using hm i u hu'
  have hcol01 := col_eq hc0 (by decide : (2 : Fin 7) ∈ pattern.edge 1)
  have hcol45 := col_eq hc3 (by decide : (4 : Fin 7) ∈ pattern.edge 5)
  have hrow03 := row_eq hr0 (by decide : (1 : Fin 7) ∈ pattern.edge 3)
  have hrow14 := row_eq hr1 (by decide : (3 : Fin 7) ∈ pattern.edge 4)
  have hrow52 := row_eq hr2 (by decide : (5 : Fin 7) ∈ pattern.edge 2)
  have hs01 := (Prod.Lex.lt_iff'.mp (he (by decide : (0 : Fin 6) < 1))).2 hcol01
  have hs12 := (Prod.Lex.lt_iff'.mp (he (by decide : (4 : Fin 6) < 5))).2 hcol45
  have hstep14 := congrArg Prod.fst hrow14
  change stepOf (e 1) = stepOf (e 4) at hstep14
  have hne {a a' : Fin 7} {c c' : Column b M}
      (ha : v a = Sum.inr c) (ha' : v a' = Sum.inr c') (hd : a ≠ a') :
      c ≠ c' := fun hh => hd (v.injective (ha.trans (hh ▸ ha'.symm)))
  have eq_at (f : HostEdge b m M) (i : Fin b) :
      ((rowOf f).2 i).val = (coords (columnOf f) i).val +
        step (rowOf f).1 * (bits (columnOf f) i).val := rfl
  have incidence {c : Column b M} {r : Row b m M} {f : HostEdge b m M}
      (hc : c = columnOf f) (hr : r = rowOf f) (i : Fin b) :
      ((r.2 i).val : ℤ) = (coords c i).val + (step r.1 : ℤ) * (bits c i).val := by
    subst c r
    exact_mod_cast eq_at f i
  have bit (c : Column b M) (i : Fin b) :
      ((bits c i).val : ℤ) = 0 ∨ ((bits c i).val : ℤ) = 1 := by
    have hh := (bits c i).isLt
    omega
  apply noOrderedIncidence
    (fun i => ((coords (columnOf (e 0)) i).val : ℤ))
    (fun i => ((coords (columnOf (e 2)) i).val : ℤ))
    (fun i => ((coords (columnOf (e 3)) i).val : ℤ))
    (fun i => ((coords (columnOf (e 4)) i).val : ℤ))
    (fun i => ((bits (columnOf (e 0)) i).val : ℤ))
    (fun i => ((bits (columnOf (e 2)) i).val : ℤ))
    (fun i => ((bits (columnOf (e 3)) i).val : ℤ))
    (fun i => ((bits (columnOf (e 4)) i).val : ℤ))
    (fun i => (((rowOf (e 0)).2 i).val : ℤ))
    (fun i => (((rowOf (e 1)).2 i).val : ℤ))
    (fun i => (((rowOf (e 5)).2 i).val : ℤ))
    (s₀ := step (stepOf (e 0))) (s₁ := step (stepOf (e 1))) (s₂ := step (stepOf (e 5)))
  · simp [step]
  · exact_mod_cast Nat.succ_lt_succ hs01
  · rw [hstep14]
    exact_mod_cast Nat.succ_lt_succ hs12
  · exact cols_lex (column_mono (he (by decide : (0 : Fin 6) < 2)).le)
  · exact cols_lex (column_mono (he (by decide : (2 : Fin 6) < 3)).le)
  · exact cols_lex (column_mono (he (by decide : (3 : Fin 6) < 4)).le)
  · exact cols_lex (column_mono (he (by decide : (0 : Fin 6) < 3)).le)
  · exact cols_lex (column_mono (he (by decide : (0 : Fin 6) < 4)).le)
  · exact cols_lex (column_mono (he (by decide : (2 : Fin 6) < 4)).le)
  · exact fun h => hne hc0 hc2 (by decide) (cols_bits_injective h)
  · exact fun h => hne hc0 hc3 (by decide) (cols_bits_injective h)
  · exact fun h => hne hc1 hc3 (by decide) (cols_bits_injective h)
  · exact bit _
  · exact bit _
  · exact bit _
  · exact bit _
  · exact incidence rfl rfl
  · exact incidence rfl hrow03
  · exact incidence hcol01 rfl
  · exact incidence rfl hrow14
  · exact incidence rfl hrow52
  · exact incidence hcol45 rfl

private lemma two_mul_le_pow_two (b : ℕ) : 2 * b ≤ 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases h : b = 0
    · simp [h]
    · rw [pow_succ]
      omega

private lemma bound_power (b : ℕ) (m : ℝ) (hm : 0 < m) (hb : 2 * (b : ℝ) ≤ m) :
    (m ^ 2 + m) ^ b ≤ 2 * (m ^ 2) ^ b := by
  have hpos : 0 < 1 + m⁻¹ := by positivity
  have hlog : Real.log (1 + m⁻¹) ≤ m⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hb' : (b : ℝ) * m⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hm]
    linarith
  have hp : (1 + m⁻¹) ^ b ≤ 2 := by
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_le_exp]
    calc
      (b : ℝ) * Real.log (1 + m⁻¹) ≤ (b : ℝ) * m⁻¹ :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ 1 / 2 := hb'
      _ ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hid : m ^ 2 + m = (1 + m⁻¹) * m ^ 2 := by
    field_simp
  rw [hid, mul_pow]
  gcongr

private lemma card_host_vertices (b m M : ℕ) :
    Fintype.card (Row b m M ⊕ Column b M) = m * (M + m) ^ b + M ^ b * 2 ^ b := by
  simp [Row, Column]

private lemma card_host_edges (b m M : ℕ) :
    Fintype.card (HostEdge b m M) = M ^ b * 2 ^ b * m := by
  simp [HostEdge, Column]

private lemma host_growth (b : ℕ) (hb : 0 < b) :
    let m := 2 ^ b
    let M := m ^ 2
    let n := Fintype.card (Row b m M ⊕ Column b M)
    let e := Fintype.card (HostEdge b m M)
    2 ≤ n ∧ Real.log (n : ℝ) ≤ 5 * (b : ℝ) ^ 2 ∧ (n : ℝ) * 2 ^ b / 3 ≤ e := by
  dsimp only
  rw [card_host_vertices, card_host_edges]
  let m : ℕ := 2 ^ b
  change (2 ≤ m * (m ^ 2 + m) ^ b + (m ^ 2) ^ b * m) ∧
    Real.log ((m * (m ^ 2 + m) ^ b + (m ^ 2) ^ b * m : ℕ) : ℝ) ≤ 5 * (b : ℝ) ^ 2 ∧
    ((m * (m ^ 2 + m) ^ b + (m ^ 2) ^ b * m : ℕ) : ℝ) * 2 ^ b / 3 ≤
      (((m ^ 2) ^ b * m * m : ℕ) : ℝ)
  have hm : 2 ≤ m := by
    dsimp [m]
    exact (show 2 ^ 1 ≤ 2 ^ b by gcongr <;> omega)
  have hMb : 1 ≤ (m ^ 2) ^ b := Nat.one_le_pow _ _ (by positivity)
  have hn : 2 ≤ m * (m ^ 2 + m) ^ b + (m ^ 2) ^ b * m :=
    hm.trans ((Nat.le_mul_of_pos_left m (by omega : 0 < (m ^ 2) ^ b)).trans (Nat.le_add_left _ _))
  have hmr : 0 < (m : ℝ) := by positivity
  have hbR : 2 * (b : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast two_mul_le_pow_two b
  have hBound := bound_power b (m : ℝ) hmr hbR
  have hsum : (m : ℝ) * ((m : ℝ) ^ 2 + m) ^ b + ((m : ℝ) ^ 2) ^ b * m ≤
      3 * (m : ℝ) * ((m : ℝ) ^ 2) ^ b := by
    nlinarith only [mul_le_mul_of_nonneg_left hBound hmr.le]
  refine ⟨hn, ?_, ?_⟩
  all_goals push_cast
  · calc
      Real.log _ ≤ Real.log (3 * (m : ℝ) * ((m : ℝ) ^ 2) ^ b) :=
        Real.log_le_log (by positivity) hsum
      _ = Real.log 3 + (b + 2 * (b : ℝ)^2) * Real.log 2 := by
        have hmcast : (m : ℝ) = 2 ^ b := by simp [m]
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, hmcast, Real.log_pow]
        ring
      _ ≤ 5 * (b : ℝ) ^ 2 := by
        have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast hb
        have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_three_lt_d9]
        have hlogterm := mul_le_mul_of_nonneg_left hlog
          (by positivity : 0 ≤ (b : ℝ) + 2 * (b : ℝ)^2)
        nlinarith
  · have hmr : (m : ℝ) = 2 ^ b := by simp [m]
    rw [← hmr, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith only [mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (m : ℝ))]

/-- The six-edge path refutes Conjecture 2. -/
theorem arxiv_2206_12979 : ¬ PolylogForestBound := by
  intro conjecture
  obtain ⟨C, hC, k, hbound⟩ := conjecture pattern ⟨0⟩ pattern_acyclic pattern_close
  obtain ⟨b, hb, hgrowth⟩ := exponentialBeatsPolylog C hC k
  let m := 2 ^ b
  let M := m ^ 2
  let n := Fintype.card (Row b m M ⊕ Column b M)
  let e := Fintype.card (HostEdge b m M)
  obtain ⟨hn, hlog, hdensity⟩ := host_growth b hb
  have hsize : (e : ℝ) ≤ C * n * Real.log (n : ℝ) ^ k :=
    hbound (host b m M) hn (host_avoids b m M)
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hlog0 : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn))
  have hpow := pow_le_pow_left₀ hlog0 hlog k
  have hineq := mul_le_mul_of_nonneg_left hpow hC.le
  have hgt := mul_lt_mul_of_pos_right (hineq.trans_lt hgrowth) hpos
  change (n : ℝ) * 2 ^ b / 3 ≤ (e : ℝ) at hdensity
  linarith [mul_comm (C * Real.log (n : ℝ) ^ k) (n : ℝ)]

end OMA.S_arxiv_2206_12979

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_12979.main) := by
  exact OMA.S_arxiv_2206_12979.arxiv_2206_12979
