import OMAStatements.S_arxiv_2304_08346

open scoped BigOperators

noncomputable section

namespace OMA.S_arxiv_2304_08346

section
variable {ι : Type*}

private def equalExcept (k : ι → ℝ) : Prop :=
  ∃ i : ι, ∃ c : ℝ, ∀ j : ι, j ≠ i → k j = c

private def edge (k : ι → ℝ) (i j : ι) : ℝ := (k i - k j)^2

private theorem edge_symm (k : ι → ℝ) (i j : ι) : edge k i j = edge k j i := by
  unfold edge
  ring

@[simp] private theorem edge_self (k : ι → ℝ) (i : ι) : edge k i i = 0 := by
  simp [edge]

variable [Fintype ι] [DecidableEq ι]

private def rowSum (k : ι → ℝ) (i : ι) : ℝ := ∑ j, edge k i j

private def disjointSum (k : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, edge k i j *
    (∑ a ∈ (Finset.univ.erase i).erase j,
      ∑ b ∈ (Finset.univ.erase i).erase j, edge k a b)

private theorem disjointSum_nonneg (k : ι → ℝ) : 0 ≤ disjointSum k := by
  unfold disjointSum edge
  positivity

private theorem of_disjointSum_zero (k : ι → ℝ) (hz : disjointSum k = 0)
    (i j a b : ι) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    (hij : k i ≠ k j) : k a = k b := by
  have houter := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => show 0 ≤ edge k i j *
      (∑ a ∈ (Finset.univ.erase i).erase j,
        ∑ b ∈ (Finset.univ.erase i).erase j, edge k a b) by unfold edge; positivity))).1 hz
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => show 0 ≤ edge k i j *
      (∑ a ∈ (Finset.univ.erase i).erase j,
        ∑ b ∈ (Finset.univ.erase i).erase j, edge k a b) by unfold edge; positivity)).1
      (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hremaining := (mul_eq_zero.mp hj).resolve_left (by
    unfold edge
    exact pow_ne_zero _ (sub_ne_zero.mpr hij))
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (k a - k b)))).1
    hremaining a (by simp [hai, haj])
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (k a - k b))).1
    ha b (by simp [hbi, hbj])
  exact sub_eq_zero.mp (by nlinarith [hb])

private theorem disjointSum_zero_iff (k : ι → ℝ) (hcard : 4 ≤ Fintype.card ι) :
    disjointSum k = 0 ↔ equalExcept k := by
  classical
  constructor
  · intro hz
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    by_cases h : ∃ i j, k i ≠ k j
    · obtain ⟨i, j, hij⟩ := h
      have hij' : j ≠ i := fun he => hij (congrArg k he.symm)
      let s := (Finset.univ.erase i).erase j
      have hjs : j ∈ Finset.univ.erase i := by simp [hij']
      have hs : 1 < s.card := by
        dsimp [s]
        rw [Finset.card_erase_of_mem hjs, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simpa using (show 1 < Fintype.card ι - 1 - 1 by omega)
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
      have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      have hrest : ∀ x, x ≠ i → x ≠ j → k x = k a := fun x hxi hxj =>
        of_disjointSum_zero k hz i j x a hxi hxj hai haj hij
      by_cases hia : k i = k a
      · refine ⟨j, k a, fun x hxj => ?_⟩
        by_cases hxi : x = i
        · subst x; exact hia
        · exact hrest x hxi hxj
      · have hja : k j = k a :=
          (of_disjointSum_zero k hz i a j b hij' haj.symm hbi hab.symm hia).trans
            (hrest b hbi hbj)
        refine ⟨i, k a, fun x hxi => ?_⟩
        by_cases hxj : x = j
        · subst x; exact hja
        · exact hrest x hxi hxj
    · obtain ⟨i⟩ := hne
      exact ⟨i, k i, fun j _ => by by_contra hj; exact h ⟨j, i, hj⟩⟩
  · rintro ⟨t, c, ht⟩
    unfold disjointSum
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : i = t
    · subst i
      apply mul_eq_zero.mpr; right
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      rw [edge, ht a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1,
        ht b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1, sub_self, zero_pow (by decide)]
    · by_cases hj : j = t
      · subst j
        apply mul_eq_zero.mpr; right
        apply Finset.sum_eq_zero
        intro a ha
        apply Finset.sum_eq_zero
        intro b hb
        rw [edge, ht a (Finset.mem_erase.mp ha).1, ht b (Finset.mem_erase.mp hb).1,
          sub_self, zero_pow (by decide)]
      · apply mul_eq_zero.mpr; left
        simp [edge, ht i hi, ht j hj]


private theorem sum_erase_two {i j : ι} (h : j ≠ i) (f : ι → ℝ) :
    (∑ a ∈ (Finset.univ.erase i).erase j, f a) = (∑ a, f a) - f i - f j := by
  have hj : j ∈ Finset.univ.erase i := by simp [h]
  rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub (Finset.mem_univ i)]

omit [DecidableEq ι] in
private theorem sum_edge_column (k : ι → ℝ) (i : ι) :
    (∑ a, edge k a i) = rowSum k i := by
  exact Finset.sum_congr rfl (fun a _ => edge_symm k a i)

private theorem remaining_edges (k : ι → ℝ) {i j : ι} (h : j ≠ i) :
    (∑ a ∈ (Finset.univ.erase i).erase j,
      ∑ b ∈ (Finset.univ.erase i).erase j, edge k a b) =
      (∑ a, rowSum k a) - 2 * rowSum k i - 2 * rowSum k j + 2 * edge k i j := by
  simp_rw [sum_erase_two h (fun b => edge k _ b)]
  change (∑ a ∈ (Finset.univ.erase i).erase j, (rowSum k a - edge k a i - edge k a j)) = _
  rw [sum_erase_two h]
  simp only [Finset.sum_sub_distrib, sum_edge_column, edge_self, edge_symm k j i]
  ring

private theorem disjointSum_expand (k : ι → ℝ) :
    disjointSum k = (∑ i, rowSum k i)^2 - 4 * (∑ i, (rowSum k i)^2) +
      2 * (∑ i, ∑ j, (edge k i j)^2) := by
  have hsplit :
      disjointSum k = ∑ i, ∑ j,
        (edge k i j * (∑ a, rowSum k a) - 2 * (edge k i j * rowSum k i) -
          2 * (edge k i j * rowSum k j) + 2 * (edge k i j)^2) := by
    unfold disjointSum
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp
    · rw [remaining_edges k h]
      ring
  have hi (i : ι) : (∑ j, edge k i j * rowSum k i) = (rowSum k i)^2 := by
    rw [← Finset.sum_mul]
    change rowSum k i * rowSum k i = _
    ring
  have hj : (∑ i, ∑ j, edge k i j * rowSum k j) = ∑ j, (rowSum k j)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, sum_edge_column]
    ring
  rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hi, hj]
  change (∑ i, rowSum k i) * (∑ i, rowSum k i) -
    2 * (∑ i, (rowSum k i)^2) - 2 * (∑ i, (rowSum k i)^2) +
    2 * (∑ i, ∑ j, (edge k i j)^2) = _
  ring

omit [DecidableEq ι] in
private theorem rowSum_trace_zero (k : ι → ℝ) (hz : ∑ i, k i = 0) (i : ι) :
    rowSum k i = (Fintype.card ι : ℝ) * (k i)^2 + ∑ j, (k j)^2 := by
  unfold rowSum edge
  calc
    _ = ∑ j : ι, ((k i)^2 - (2 * k i) * k j + (k j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]

omit [DecidableEq ι] in
private theorem rowSquares_trace_zero (k : ι → ℝ) (hz : ∑ i, k i = 0) :
    (∑ i, (rowSum k i)^2) =
      (Fintype.card ι : ℝ)^2 * (∑ i, (k i)^4) +
        3 * (Fintype.card ι : ℝ) * (∑ i, (k i)^2)^2 := by
  let d : ℝ := Fintype.card ι
  let s : ℝ := ∑ i, (k i)^2
  calc
    _ = ∑ i, (d^2 * (k i)^4 + (2 * d * s) * (k i)^2 + s^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rowSum_trace_zero k hz i]
      change (d * (k i)^2 + s)^2 = _
      ring
    _ = d^2 * (∑ i, (k i)^4) + (2 * d * s) * s + d * s^2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    _ = _ := by
      change _ = d^2 * (∑ i, (k i)^4) + 3 * d * s^2
      ring

omit [DecidableEq ι] in
private theorem rowTotal_trace_zero (k : ι → ℝ) (hz : ∑ i, k i = 0) :
    (∑ i, rowSum k i) = 2 * (Fintype.card ι : ℝ) * (∑ i, (k i)^2) := by
  simp only [rowSum_trace_zero k hz, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem edgeSquares_trace_zero (k : ι → ℝ) (hz : ∑ i, k i = 0) :
    (∑ i, ∑ j, (edge k i j)^2) =
      2 * (Fintype.card ι : ℝ) * (∑ i, (k i)^4) + 6 * (∑ i, (k i)^2)^2 := by
  let d : ℝ := Fintype.card ι
  let s : ℝ := ∑ i, (k i)^2
  let f : ℝ := ∑ i, (k i)^4
  have hrow (i : ι) : (∑ j, (edge k i j)^2) =
      d * (k i)^4 + (6 * s) * (k i)^2 - (4 * (∑ j, (k j)^3)) * k i + f := by
    calc
      _ = ∑ j, ((k i)^4 - (4 * (k i)^3) * k j + (6 * (k i)^2) * (k j)^2 -
          (4 * k i) * (k j)^3 + (k j)^4) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold edge
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hz, mul_zero, sub_zero]
        change d * (k i)^4 + (6 * (k i)^2) * s - (4 * k i) * (∑ j, (k j)^3) + f = _
        ring
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hz, mul_zero, sub_zero]
  change d * f + (6 * s) * s + d * f = 2 * d * f + 6 * s^2
  ring

private theorem disjointSum_trace_zero (k : ι → ℝ) (hz : ∑ i, k i = 0) :
    disjointSum k =
      4 * (((Fintype.card ι : ℝ)^2 - 3 * Fintype.card ι + 3) * (∑ i, (k i)^2)^2 -
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (∑ i, (k i)^4)) := by
  rw [disjointSum_expand, rowTotal_trace_zero k hz, rowSquares_trace_zero k hz,
    edgeSquares_trace_zero k hz]
  ring

end

private theorem triple_zero_iff (k : Fin 3 → ℝ) :
    (∑ i, ∑ j, ∑ l, (k i - k j)^2 * (k j - k l)^2 * (k l - k i)^2) = 0 ↔
       equalExcept k := by
  constructor
  · intro hz
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg
        (fun l _ => show 0 ≤ (k i - k j)^2 * (k j - k l)^2 * (k l - k i)^2 by
          positivity)))).1 hz 0 (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg
        (fun l _ => show 0 ≤ (k 0 - k j)^2 * (k j - k l)^2 * (k l - k 0)^2 by
          positivity))).1 hi 1 (Finset.mem_univ _)
    have hl := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => show 0 ≤ (k 0 - k 1)^2 * (k 1 - k l)^2 * (k l - k 0)^2 by
        positivity)).1 hj 2 (Finset.mem_univ _)
    have he : k 0 = k 1 ∨ k 1 = k 2 ∨ k 2 = k 0 := by
      rcases mul_eq_zero.mp hl with h | h
      · rcases mul_eq_zero.mp h with hh | hh
        · exact Or.inl (by nlinarith [sq_nonneg (k 0 - k 1)])
        · exact Or.inr (Or.inl (by nlinarith [sq_nonneg (k 1 - k 2)]))
      · exact Or.inr (Or.inr (by nlinarith [sq_nonneg (k 2 - k 0)]))
    rcases he with h | h | h
    · refine ⟨2, k 1, fun j hj => ?_⟩
      fin_cases j <;> first | exact (hj rfl).elim | exact h | rfl
    · refine ⟨0, k 2, fun j hj => ?_⟩
      fin_cases j <;> first | exact (hj rfl).elim | exact h | rfl
    · refine ⟨1, k 0, fun j hj => ?_⟩
      fin_cases j <;> first | exact (hj rfl).elim | exact h | rfl
  · rintro ⟨t, c, ht⟩
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro l _
    fin_cases t
    · have h1 := ht 1 (by decide)
      have h2 := ht 2 (by decide)
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [h1, h2]
    · have h0 := ht 0 (by decide)
      have h2 := ht 2 (by decide)
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [h0, h2]
    · have h0 := ht 0 (by decide)
      have h1 := ht 1 (by decide)
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [h0, h1]

private theorem rigidity_three (k : Fin 3 → ℝ) :
    invariant k ≤ 0 ∧ (invariant k = 0 ↔ equalExcept k) := by
  rw [invariant, if_pos (show (3 : ℕ) = 3 from rfl), neg_eq_zero]
  exact ⟨neg_nonpos.mpr (by positivity), triple_zero_iff k⟩

private theorem rigidity_higher (n : ℕ) (hn : 4 ≤ n) (k : Fin n → ℝ) (hz : ∑ i, k i = 0) :
    invariant k ≤ 0 ∧ (invariant k = 0 ↔ equalExcept k) := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnpred : 0 < (n : ℝ) - 1 := by linarith
  have hd := mul_pos hnpos hnpred
  have hid : disjointSum k = -4 * ((n : ℝ) * ((n : ℝ) - 1)) * invariant k := by
    rw [disjointSum_trace_zero k hz]
    simp only [Fintype.card_fin, invariant, if_neg (show n ≠ 3 by omega)]
    field_simp [hnpos.ne', hnpred.ne']
    ring
  have hpos := disjointSum_nonneg k
  rw [hid] at hpos
  refine ⟨?_, ?_⟩
  · by_contra h
    have hp : 0 < invariant k := lt_of_not_ge h
    nlinarith [mul_pos hd hp]
  · rw [← disjointSum_zero_iff k (by simpa)]
    rw [hid]
    exact ⟨fun h => by rw [h, mul_zero],
      fun h => (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hd.ne')⟩

end OMA.S_arxiv_2304_08346

open OMA.S_arxiv_2304_08346

/-- With four or more curvatures the quartic defect is a positive multiple
of the sum over disjoint pairs of squared curvature differences. In
dimension three the squared discriminant detects a repeated curvature. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn k hz
  by_cases h : n = 3
  · subst n
    exact rigidity_three k
  · exact rigidity_higher n (by omega) k hz

