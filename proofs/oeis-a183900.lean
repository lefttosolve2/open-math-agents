import OMAStatements.S_oeis_a183900

/-!
Proof of Barker's conjectures for A183900 (nondecreasing arrangements of n+3 numbers in 0..5 with
each number being the sum mod 6 of three others).

* Whether the condition holds at a position `i` depends only on the value `f i` and on the
  counts `cnt f w = #{k | f k = w}`: three other positions exist iff some values `x, y, z` with
  `x + y + z ≡ f i (mod 6)` fit into the counts together with `f i` (`E_iff`). In explicit form
  this is membership of a threshold vector in the table `tab` (`Qg_iff`), so
  `Good f ↔ Monotone f ∧ P' (cnt f)` (`good_iff`).
* A nondecreasing arrangement is determined by its counts, so the good arrangements of length `N`
  are in bijection with the count vectors `c : Fin 6 → ℕ` of sum `N` that satisfy `P'`
  (`card_good`). There are `C(N + 5, 5)` count vectors in all (`card_anti`).
* `P'` only sees each count capped at 4. The bad vectors are sorted by their capped pattern
  (`bad_card`); a bad pattern has at most three entries equal to 4 (`bad_facts`, a finite check),
  and then the number of vectors of sum `N` with that pattern is explicit (`fibK`). Summing up
  gives twice the number of bad vectors as `6 N^2 + 236 N + 2232 - 138 N - 2368` for `N ≥ 8`
  (`bd_eq`), hence the closed form `a_closedZ` for `n ≥ 5`; the earlier values are computed
  directly.
* The recurrence and the generating function follow by comparing coefficients.

Controls proved from the definition: `a(1) = 3`, `a(2) = 24`, `a(3) = 130`, `a(4) = 364`, `a(5) = 771`, `a(6) = 1386`, `a(7) = 2281`, `a(8) = 3534`, `a(9) = 5236`, `a(10) = 7492`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a183900 Finset

/-- Indicator of `v = w`. -/
def ind (v w : Fin 6) : ℕ := if v = w then 1 else 0

/-- The number of positions holding `w`. -/
def cnt {N : ℕ} (f : Fin N → Fin 6) (w : Fin 6) : ℕ := #{k | f k = w}

/-- The existential of the definition, at the position `i`. -/
def E {N : ℕ} (x : Fin N → Fin 6) (i : Fin N) : Prop :=
  ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
    ((x j₁ : ℕ) + (x j₂ : ℕ) + (x j₃ : ℕ)) % 6 = (x i : ℕ)

theorem good_iff_E {N : ℕ} (x : Fin N → Fin 6) : Good x ↔ Monotone x ∧ ∀ i, E x i := Iff.rfl

theorem finC : ∀ v : Fin 6, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by decide

/-- Four distinct positions: the values there are counted with multiplicity. -/
theorem cnt_ge {N : ℕ} (f : Fin N → Fin 6) (i j₁ j₂ j₃ : Fin N) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i)
    (h3 : j₃ ≠ i) (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) (w : Fin 6) :
    ind (f i) w + ind (f j₁) w + ind (f j₂) w + ind (f j₃) w ≤ #{k | f k = w} := by
  have hsub : ({i, j₁, j₂, j₃} : Finset (Fin N)).filter (fun k => f k = w) ⊆
      univ.filter (fun k => f k = w) := filter_subset_filter _ (subset_univ _)
  refine le_trans (le_of_eq ?_) (card_le_card hsub)
  rw [card_filter, sum_insert, sum_insert, sum_insert, sum_singleton]
  · simp only [ind, add_assoc]
  · simpa using h23
  · simp [h12, h13]
  · simp [h1.symm, h2.symm, h3.symm]

/-- Erasing a position from a set of positions holding `w` loses at most one element, and only
when that position holds `w`. -/
theorem card_erase_ge {N : ℕ} (f : Fin N → Fin 6) (w : Fin 6) (s : Finset (Fin N))
    (hs : ∀ k ∈ s, f k = w) (a : Fin N) : #s ≤ #(s.erase a) + ind (f a) w := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h, ind, if_pos (hs a h)]
    have := card_pos.2 ⟨a, h⟩
    omega
  · rw [erase_eq_of_notMem h]
    omega

/-- Picking three other positions holding `x, y, z`, when the counts allow it. -/
theorem pick {N : ℕ} (f : Fin N → Fin 6) (i : Fin N) (x y z : Fin 6)
    (hs : ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 6 = (f i : ℕ))
    (hx : 1 + ind (f i) x ≤ #{k | f k = x})
    (hy : 1 + ind (f i) y + ind x y ≤ #{k | f k = y})
    (hz : 1 + ind (f i) z + ind x z + ind y z ≤ #{k | f k = z}) : E f i := by
  have hX := card_erase_ge f x (univ.filter (fun k => f k = x)) (by simp) i
  obtain ⟨j₁, hj₁⟩ := card_pos.1 (show 0 < #((univ.filter (fun k => f k = x)).erase i) by omega)
  rw [mem_erase, mem_filter] at hj₁
  obtain ⟨h1, -, hf1⟩ := hj₁
  have hY1 := card_erase_ge f y (univ.filter (fun k => f k = y)) (by simp) i
  have hY2 := card_erase_ge f y ((univ.filter (fun k => f k = y)).erase i)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2) j₁
  rw [hf1] at hY2
  obtain ⟨j₂, hj₂⟩ := card_pos.1
    (show 0 < #(((univ.filter (fun k => f k = y)).erase i).erase j₁) by omega)
  rw [mem_erase, mem_erase, mem_filter] at hj₂
  obtain ⟨h12, h2, -, hf2⟩ := hj₂
  have hZ1 := card_erase_ge f z (univ.filter (fun k => f k = z)) (by simp) i
  have hZ2 := card_erase_ge f z ((univ.filter (fun k => f k = z)).erase i)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2) j₁
  have hZ3 := card_erase_ge f z (((univ.filter (fun k => f k = z)).erase i).erase j₁)
    (fun k hk => by simp only [mem_erase, mem_filter] at hk; exact hk.2.2.2) j₂
  rw [hf1] at hZ2
  rw [hf2] at hZ3
  obtain ⟨j₃, hj₃⟩ := card_pos.1
    (show 0 < #((((univ.filter (fun k => f k = z)).erase i).erase j₁).erase j₂) by omega)
  rw [mem_erase, mem_erase, mem_erase, mem_filter] at hj₃
  obtain ⟨h23, h13, h3, -, hf3⟩ := hj₃
  refine ⟨j₁, j₂, j₃, h1, h2, h3, fun h => h12 h.symm, fun h => h13 h.symm,
    fun h => h23 h.symm, ?_⟩
  rw [hf1, hf2, hf3]
  exact hs

/-- The condition at a position holding `v`, in terms of the count function: three values with the
right sum that fit into the counts together with `v`. -/
def Qg (v : Fin 6) (c : Fin 6 → ℕ) : Prop :=
  ∃ x y z : Fin 6, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 6 = (v : ℕ) ∧
    ∀ w : Fin 6, ind v w + ind x w + ind y w + ind z w ≤ c w

/-- The existential at `i` holds iff the counts satisfy the condition for `f i`. -/
theorem E_iff {N : ℕ} (f : Fin N → Fin 6) (i : Fin N) : E f i ↔ Qg (f i) (cnt f) := by
  constructor
  · rintro ⟨j₁, j₂, j₃, h1, h2, h3, h12, h13, h23, hs⟩
    exact ⟨f j₁, f j₂, f j₃, hs, fun w => cnt_ge f i j₁ j₂ j₃ h1 h2 h3 h12 h13 h23 w⟩
  · rintro ⟨x, y, z, hs, hw⟩
    have hx := hw x
    have hy := hw y
    have hz := hw z
    have e1 : ind x x = 1 := if_pos rfl
    have e2 : ind y y = 1 := if_pos rfl
    have e3 : ind z z = 1 := if_pos rfl
    unfold cnt at hx hy hz
    exact pick f i x y z hs (by omega) (by omega) (by omega)

theorem all_iff {N : ℕ} (f : Fin N → Fin 6) :
    (∀ i, Qg (f i) (cnt f)) ↔ ∀ v : Fin 6, 1 ≤ cnt f v → Qg v (cnt f) := by
  constructor
  · intro h v hv
    unfold cnt at hv
    obtain ⟨k, hk⟩ := card_pos.1 (show 0 < #{k | f k = v} by omega)
    rw [mem_filter] at hk
    have := h k
    rw [hk.2] at this
    exact this
  · intro h i
    have h1 : 0 < #{k | f k = f i} := card_pos.2 ⟨i, by rw [mem_filter]; exact ⟨mem_univ _, rfl⟩⟩
    have h2 : 1 ≤ cnt f (f i) := by
      unfold cnt
      omega
    exact h (f i) h2

/-- For the value `v`: the count vectors of the multisets `{v, x, y, z}` with `x + y + z ≡ v`
modulo 6. -/
def tab : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0 => [(4, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 1), (2, 0, 1, 0, 1, 0), (2, 0, 0, 2, 0, 0),
      (1, 2, 0, 0, 1, 0), (1, 1, 1, 1, 0, 0), (1, 0, 3, 0, 0, 0), (1, 0, 1, 0, 0, 2),
      (1, 0, 0, 1, 1, 1), (1, 0, 0, 0, 3, 0)]
  | 1 => [(2, 2, 0, 0, 0, 0), (1, 1, 1, 0, 0, 1), (1, 1, 0, 1, 1, 0), (0, 3, 0, 0, 0, 1),
      (0, 2, 1, 0, 1, 0), (0, 2, 0, 2, 0, 0), (0, 1, 2, 1, 0, 0), (0, 1, 0, 1, 0, 2),
      (0, 1, 0, 0, 2, 1)]
  | 2 => [(2, 0, 2, 0, 0, 0), (1, 2, 1, 0, 0, 0), (1, 0, 1, 1, 0, 1), (1, 0, 1, 0, 2, 0),
      (0, 1, 2, 0, 0, 1), (0, 1, 1, 1, 1, 0), (0, 0, 3, 0, 1, 0), (0, 0, 2, 2, 0, 0),
      (0, 0, 1, 0, 1, 2)]
  | 3 => [(2, 0, 0, 2, 0, 0), (1, 1, 1, 1, 0, 0), (1, 0, 0, 1, 1, 1), (0, 3, 0, 1, 0, 0),
      (0, 1, 0, 2, 0, 1), (0, 1, 0, 1, 2, 0), (0, 0, 2, 1, 0, 1), (0, 0, 1, 2, 1, 0),
      (0, 0, 0, 4, 0, 0), (0, 0, 0, 1, 0, 3)]
  | 4 => [(2, 0, 0, 0, 2, 0), (1, 1, 0, 1, 1, 0), (1, 0, 2, 0, 1, 0), (1, 0, 0, 0, 1, 2),
      (0, 2, 1, 0, 1, 0), (0, 1, 0, 0, 2, 1), (0, 0, 1, 1, 1, 1), (0, 0, 1, 0, 3, 0),
      (0, 0, 0, 2, 2, 0)]
  | _ => [(2, 0, 0, 0, 0, 2), (1, 1, 0, 0, 1, 1), (1, 0, 1, 1, 0, 1), (0, 2, 0, 1, 0, 1),
      (0, 1, 2, 0, 0, 1), (0, 1, 0, 0, 0, 3), (0, 0, 1, 0, 1, 2), (0, 0, 0, 2, 0, 2),
      (0, 0, 0, 1, 2, 1)]

/-- The condition at a position holding `v`, in terms of the counts. -/
def Qe (v y0 y1 y2 y3 y4 y5 : ℕ) : Prop :=
  ∃ t ∈ tab v, t.1 ≤ y0 ∧ t.2.1 ≤ y1 ∧ t.2.2.1 ≤ y2 ∧ t.2.2.2.1 ≤ y3 ∧ t.2.2.2.2.1 ≤ y4 ∧ t.2.2.2.2.2 ≤ y5

instance (v y0 y1 y2 y3 y4 y5 : ℕ) : Decidable (Qe v y0 y1 y2 y3 y4 y5) :=
  inferInstanceAs (Decidable (∃ t ∈ tab v, t.1 ≤ y0 ∧ t.2.1 ≤ y1 ∧ t.2.2.1 ≤ y2 ∧ t.2.2.2.1 ≤ y3 ∧ t.2.2.2.2.1 ≤ y4 ∧ t.2.2.2.2.2 ≤ y5))

/-- The whole arrangement is good when the condition holds for every value that occurs. -/
def P (y0 y1 y2 y3 y4 y5 : ℕ) : Prop :=
  (1 ≤ y0 → Qe 0 y0 y1 y2 y3 y4 y5) ∧
    (1 ≤ y1 → Qe 1 y0 y1 y2 y3 y4 y5) ∧
    (1 ≤ y2 → Qe 2 y0 y1 y2 y3 y4 y5) ∧
    (1 ≤ y3 → Qe 3 y0 y1 y2 y3 y4 y5) ∧
    (1 ≤ y4 → Qe 4 y0 y1 y2 y3 y4 y5) ∧
    (1 ≤ y5 → Qe 5 y0 y1 y2 y3 y4 y5)

instance (y0 y1 y2 y3 y4 y5 : ℕ) : Decidable (P y0 y1 y2 y3 y4 y5) := inferInstanceAs (Decidable (_ ∧ _))

/-- The count vector of the multiset `{v, x, y, z}`. -/
def needT (v x y z : Fin 6) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (ind v 0 + ind x 0 + ind y 0 + ind z 0,
    ind v 1 + ind x 1 + ind y 1 + ind z 1,
    ind v 2 + ind x 2 + ind y 2 + ind z 2,
    ind v 3 + ind x 3 + ind y 3 + ind z 3,
    ind v 4 + ind x 4 + ind y 4 + ind z 4,
    ind v 5 + ind x 5 + ind y 5 + ind z 5)

theorem key_fin : ∀ v x y z : Fin 6, ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 6 = (v : ℕ) →
    needT v x y z ∈ tab (v : ℕ) := by
  decide +kernel

theorem tab_sound : ∀ v : Fin 6, ∀ t ∈ tab (v : ℕ), ∃ x y z : Fin 6,
    ((x : ℕ) + (y : ℕ) + (z : ℕ)) % 6 = (v : ℕ) ∧ needT v x y z = t := by
  decide +kernel

theorem Qg_iff (v : Fin 6) (c : Fin 6 → ℕ) :
    Qg v c ↔ Qe (v : ℕ) (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  constructor
  · rintro ⟨x, y, z, hs, hw⟩
    exact ⟨needT v x y z, key_fin v x y z hs, hw 0, hw 1, hw 2, hw 3, hw 4, hw 5⟩
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5⟩
    obtain ⟨x, y, z, hs, rfl⟩ := tab_sound v t ht
    refine ⟨x, y, z, hs, fun w => ?_⟩
    rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5]

/-- `P` for a count function. -/
def P' (c : Fin 6 → ℕ) : Prop := P (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)

instance (c : Fin 6 → ℕ) : Decidable (P' c) := inferInstanceAs (Decidable (P _ _ _ _ _ _))

theorem P'_iff (c : Fin 6 → ℕ) : (∀ v : Fin 6, 1 ≤ c v → Qg v c) ↔ P' c := by
  unfold P' P
  constructor
  · intro h
    exact ⟨fun h0 => (Qg_iff 0 c).1 (h 0 h0), fun h1 => (Qg_iff 1 c).1 (h 1 h1), fun h2 => (Qg_iff 2 c).1 (h 2 h2), fun h3 => (Qg_iff 3 c).1 (h 3 h3), fun h4 => (Qg_iff 4 c).1 (h 4 h4), fun h5 => (Qg_iff 5 c).1 (h 5 h5)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ v hv
    rw [Qg_iff]
    rcases finC v with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0 hv, h1 hv, h2 hv, h3 hv, h4 hv, h5 hv]

/-- Whether an arrangement is good depends only on monotonicity and on the counts. -/
theorem good_iff {N : ℕ} (f : Fin N → Fin 6) : Good f ↔ Monotone f ∧ P' (cnt f) := by
  rw [good_iff_E]
  exact and_congr Iff.rfl
    ((forall_congr' fun i => E_iff f i).trans ((all_iff f).trans (P'_iff (cnt f))))

theorem fin_le0 : ∀ v : Fin 6, v ≤ 0 ↔ v = 0 := by decide
theorem fin_le1 : ∀ v : Fin 6, v ≤ 1 ↔ v ≤ 0 ∨ v = 1 := by decide
theorem fin_le2 : ∀ v : Fin 6, v ≤ 2 ↔ v ≤ 1 ∨ v = 2 := by decide
theorem fin_le3 : ∀ v : Fin 6, v ≤ 3 ↔ v ≤ 2 ∨ v = 3 := by decide
theorem fin_le4 : ∀ v : Fin 6, v ≤ 4 ↔ v ≤ 3 ∨ v = 4 := by decide
theorem fin_not_le : ∀ v : Fin 6, v = 5 ↔ ¬ v ≤ 4 := by decide
theorem fin_ite : ∀ v : Fin 6,
    (if v ≤ 0 then 0 else if v ≤ 1 then 1 else if v ≤ 2 then 2 else if v ≤ 3 then 3 else if v ≤ 4 then 4 else 5) = v := by
  decide

theorem card_le_step {N : ℕ} (f : Fin N → Fin 6) (u v : Fin 6)
    (h : ∀ x : Fin 6, x ≤ v ↔ x ≤ u ∨ x = v) (hn : ¬ v ≤ u) :
    #{k | f k ≤ v} = #{k | f k ≤ u} + #{k | f k = v} := by
  rw [filter_congr (fun k _ => h (f k)), filter_or, card_union_of_disjoint]
  rw [disjoint_filter]
  intro k _ h1 h2
  rw [h2] at h1
  exact hn h1

/-- The cumulative counts in terms of the counts. -/
theorem cum {N : ℕ} (f : Fin N → Fin 6) :
    #{k | f k ≤ 0} = cnt f 0 ∧
      #{k | f k ≤ 1} = cnt f 0 + cnt f 1 ∧
      #{k | f k ≤ 2} = cnt f 0 + cnt f 1 + cnt f 2 ∧
      #{k | f k ≤ 3} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 ∧
      #{k | f k ≤ 4} = cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 ∧
      cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 + cnt f 4 + cnt f 5 = N := by
  have h0 : #{k | f k ≤ 0} = #{k | f k = 0} := by rw [filter_congr (fun k _ => fin_le0 (f k))]
  have h1 := card_le_step f 0 1 fin_le1 (by decide)
  have h2 := card_le_step f 1 2 fin_le2 (by decide)
  have h3 := card_le_step f 2 3 fin_le3 (by decide)
  have h4 := card_le_step f 3 4 fin_le4 (by decide)
  have hlast : #{k | f k ≤ 4} + #{k | f k = 5} = N := by
    rw [filter_congr (fun k _ => fin_not_le (f k)), card_filter_add_card_filter_not, card_univ,
      Fintype.card_fin]
  unfold cnt
  omega

/-- The arrangement with `c 0` zeros, then `c 1` ones, and so on. -/
def g (N : ℕ) (c : Fin 6 → ℕ) : Fin N → Fin 6 := fun k =>
  if (k : ℕ) < c 0 then 0
  else if (k : ℕ) < c 0 + c 1 then 1
  else if (k : ℕ) < c 0 + c 1 + c 2 then 2
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 then 3
  else if (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4 then 4
  else 5

theorem g_le (N : ℕ) (c : Fin 6 → ℕ) (k : Fin N) :
    (g N c k ≤ 0 ↔ (k : ℕ) < c 0) ∧
      (g N c k ≤ 1 ↔ (k : ℕ) < c 0 + c 1) ∧
      (g N c k ≤ 2 ↔ (k : ℕ) < c 0 + c 1 + c 2) ∧
      (g N c k ≤ 3 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3) ∧
      (g N c k ≤ 4 ↔ (k : ℕ) < c 0 + c 1 + c 2 + c 3 + c 4) := by
  unfold g
  split_ifs
  all_goals
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    all_goals omega

theorem g_mono (N : ℕ) (c : Fin 6 → ℕ) : Monotone (g N c) := by
  intro k l hkl
  have hkl' : (k : ℕ) ≤ l := hkl
  unfold g
  split_ifs <;> first | decide | (exfalso; omega)

theorem card_g {N : ℕ} (c : Fin 6 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = N) :
    #{k | g N c k ≤ 0} = c 0 ∧
      #{k | g N c k ≤ 1} = c 0 + c 1 ∧
      #{k | g N c k ≤ 2} = c 0 + c 1 + c 2 ∧
      #{k | g N c k ≤ 3} = c 0 + c 1 + c 2 + c 3 ∧
      #{k | g N c k ≤ 4} = c 0 + c 1 + c 2 + c 3 + c 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [filter_congr (fun k _ => (g_le N c k).1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.1), Fin.card_filter_val_lt]
    omega
  · rw [filter_congr (fun k _ => (g_le N c k).2.2.2.2), Fin.card_filter_val_lt]
    omega

theorem cnt_g {N : ℕ} (c : Fin 6 → ℕ) (hc : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = N) :
    cnt (g N c) = c := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := card_g c hc
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := cum (g N c)
  funext w
  rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem g_inv {N : ℕ} (f : Fin N → Fin 6) (hf : Monotone f) : g N (cnt f) = f := by
  obtain ⟨b0, b1, b2, b3, b4, -⟩ := cum f
  funext k
  have h0 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (0 : Fin 6)) hf
  have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (1 : Fin 6)) hf
  have h2 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (2 : Fin 6)) hf
  have h3 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (3 : Fin 6)) hf
  have h4 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := k) (a := (4 : Fin 6)) hf
  unfold g
  rw [← b4, ← b3, ← b2, ← b1, ← b0]
  simp only [h0, h1, h2, h3, h4]
  exact fin_ite (f k)

/-- The count vectors of the good arrangements of length `N`. -/
def T (N : ℕ) : Finset (Fin 6 → ℕ) := (Finset.Nat.antidiagonalTuple 6 N).filter (fun c => P' c)

/-- The count vectors of sum `N` that fail the condition. -/
def Bd (N : ℕ) : Finset (Fin 6 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 6 N).filter (fun c => ¬ P' c)

theorem mem_T (N : ℕ) (c : Fin 6 → ℕ) :
    c ∈ T N ↔ c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = N ∧ P' c := by
  rw [T, mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_six]

theorem card_good (N : ℕ) [DecidablePred (fun f : Fin N → Fin 6 => Good f)] :
    #(univ.filter (fun f : Fin N → Fin 6 => Good f)) = #(T N) := by
  apply card_nbij' (cnt (N := N)) (g N)
  · intro f hf
    rw [mem_coe, mem_filter] at hf
    obtain ⟨-, hP⟩ := (good_iff f).1 hf.2
    obtain ⟨-, -, -, -, -, blast⟩ := cum f
    rw [mem_coe, mem_T]
    exact ⟨blast, hP⟩
  · intro c hc
    rw [mem_coe, mem_T] at hc
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, (good_iff _).2 ⟨g_mono N c, ?_⟩⟩
    rw [cnt_g c hc.1]
    exact hc.2
  · intro f hf
    rw [mem_coe, mem_filter] at hf
    exact g_inv f ((good_iff f).1 hf.2).1
  · intro c hc
    rw [mem_coe, mem_T] at hc
    exact cnt_g c hc.1

theorem a_eq (n : ℕ) : a n = #(T (n + 3)) := by
  classical
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, card_good]

/-- Stars and bars: the number of count vectors of sum `N`. -/
theorem card_anti (N : ℕ) : #(Finset.Nat.antidiagonalTuple 6 N) = (N + 5).choose 5 := by
  rw [← Finset.piAntidiag_univ_fin_eq_antidiagonalTuple N 6, ← Finset.map_sym_eq_piAntidiag,
    card_map, sym_univ, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  have e : 6 + N - 1 = N + 5 := by omega
  rw [e]
  exact Nat.choose_symm_add

theorem T_add_Bd (N : ℕ) : #(T N) + #(Bd N) = (N + 5).choose 5 := by
  have h := card_filter_add_card_filter_not (s := Finset.Nat.antidiagonalTuple 6 N)
    (fun c : Fin 6 → ℕ => P' c)
  rw [card_anti] at h
  exact h

theorem choose2 (N : ℕ) : 2 * (N + 2).choose 2 = (N + 1) * (N + 2) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 3).choose 2 = (N + 2).choose 1 + (N + 2).choose 2 :=
      Nat.choose_succ_succ' (N + 2) 1
    have h1 : (N + 2).choose 1 = N + 2 := by simp
    show 2 * (N + 3).choose 2 = (N + 2) * (N + 3)
    rw [h, h1]
    linarith

theorem choose3 (N : ℕ) : 6 * (N + 3).choose 3 = (N + 1) * (N + 2) * (N + 3) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 4).choose 3 = (N + 3).choose 2 + (N + 3).choose 3 :=
      Nat.choose_succ_succ' (N + 3) 2
    have h1 : 2 * (N + 3).choose 2 = (N + 2) * (N + 3) := choose2 (N + 1)
    show 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4)
    rw [h]
    linarith

theorem choose4 (N : ℕ) : 24 * (N + 4).choose 4 = (N + 1) * (N + 2) * (N + 3) * (N + 4) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 5).choose 4 = (N + 4).choose 3 + (N + 4).choose 4 :=
      Nat.choose_succ_succ' (N + 4) 3
    have h1 : 6 * (N + 4).choose 3 = (N + 2) * (N + 3) * (N + 4) := choose3 (N + 1)
    show 24 * (N + 5).choose 4 = (N + 2) * (N + 3) * (N + 4) * (N + 5)
    rw [h]
    linarith

theorem choose5 (N : ℕ) : 120 * (N + 5).choose 5 = (N + 1) * (N + 2) * (N + 3) * (N + 4) * (N + 5) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have h : (N + 6).choose 5 = (N + 5).choose 4 + (N + 5).choose 5 :=
      Nat.choose_succ_succ' (N + 5) 4
    have h1 : 24 * (N + 5).choose 4 = (N + 2) * (N + 3) * (N + 4) * (N + 5) := choose4 (N + 1)
    show 120 * (N + 6).choose 5 = (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6)
    rw [h]
    linarith

/-- The count vectors of sum `N` whose counts capped at 4 are `t`. -/
def Fib (t : Fin 6 → ℕ) (N : ℕ) : Finset (Fin 6 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 6 N).filter (fun c => ∀ w, min (c w) 4 = t w)

theorem mem_Fib (t : Fin 6 → ℕ) (N : ℕ) (c : Fin 6 → ℕ) :
    c ∈ Fib t N ↔ ∑ w, c w = N ∧ ∀ w, min (c w) 4 = t w := by
  rw [Fib, mem_filter, Finset.Nat.mem_antidiagonalTuple]

theorem sum1 (c : Fin 6 → ℕ) (i : Fin 6) : ∑ w, c w = c i + ∑ w ∈ univ.erase i, c w :=
  (add_sum_erase univ c (mem_univ i)).symm

theorem sum2 (c : Fin 6 → ℕ) (i j : Fin 6) (hij : i ≠ j) :
    ∑ w, c w = c i + c j + ∑ w ∈ (univ.erase i).erase j, c w := by
  have h1 := add_sum_erase univ c (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) c (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  omega

theorem sum3 (c : Fin 6 → ℕ) (i j l : Fin 6) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∑ w, c w = c i + c j + c l + ∑ w ∈ ((univ.erase i).erase j).erase l, c w := by
  have h1 := add_sum_erase univ c (mem_univ i)
  have h2 := add_sum_erase (univ.erase i) c (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  have h3 := add_sum_erase ((univ.erase i).erase j) c
    (mem_erase.2 ⟨hjl.symm, mem_erase.2 ⟨hil.symm, mem_univ l⟩⟩)
  omega

theorem rest1_congr (c t : Fin 6 → ℕ) (i : Fin 6) (h : ∀ w, w ≠ i → c w = t w) :
    ∑ w ∈ univ.erase i, c w = ∑ w ∈ univ.erase i, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 hw).1)

theorem rest2_congr (c t : Fin 6 → ℕ) (i j : Fin 6) (h : ∀ w, w ≠ i → w ≠ j → c w = t w) :
    ∑ w ∈ (univ.erase i).erase j, c w = ∑ w ∈ (univ.erase i).erase j, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 (mem_erase.1 hw).2).1 (mem_erase.1 hw).1)

theorem rest3_congr (c t : Fin 6 → ℕ) (i j l : Fin 6)
    (h : ∀ w, w ≠ i → w ≠ j → w ≠ l → c w = t w) :
    ∑ w ∈ ((univ.erase i).erase j).erase l, c w = ∑ w ∈ ((univ.erase i).erase j).erase l, t w :=
  sum_congr rfl (fun w hw => h w (mem_erase.1 (mem_erase.1 (mem_erase.1 hw).2).2).1
    (mem_erase.1 (mem_erase.1 hw).2).1 (mem_erase.1 hw).1)

/-- No count reaches 4: the pattern is the vector itself. -/
theorem fib0 (t : Fin 6 → ℕ) (N : ℕ) (h : ∀ w, t w < 4) :
    #(Fib t N) = if ∑ w, t w = N then 1 else 0 := by
  split_ifs with hN
  · rw [card_eq_one]
    refine ⟨t, ?_⟩
    ext c
    rw [mem_Fib, mem_singleton]
    constructor
    · rintro ⟨-, hc⟩
      funext w
      have := hc w
      have := h w
      omega
    · intro hct
      rw [hct]
      exact ⟨hN, fun w => by have := h w; omega⟩
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    apply hN
    rw [← hc]
    exact sum_congr rfl (fun w _ => by have := hcap w; have := h w; omega)

/-- The vector with pattern `t` and sum `N` when only the count at `i` is capped. -/
def cand1 (t : Fin 6 → ℕ) (i : Fin 6) (N : ℕ) : Fin 6 → ℕ :=
  fun w => if w = i then N + 4 - (∑ w, t w) else t w

/-- Exactly one count is capped: it is determined by the sum. -/
theorem fib1 (t : Fin 6 → ℕ) (N : ℕ) (i : Fin 6) (hi : t i = 4) (h : ∀ w, w ≠ i → t w < 4) :
    #(Fib t N) = if ∑ w, t w ≤ N then 1 else 0 := by
  have hst := sum1 t i
  have ci : cand1 t i N i = N + 4 - (∑ w, t w) := by simp [cand1]
  have cn : ∀ w, w ≠ i → cand1 t i N w = t w := fun w hw => by simp [cand1, hw]
  split_ifs with hN
  · rw [card_eq_one]
    refine ⟨cand1 t i N, ?_⟩
    ext c
    rw [mem_Fib, mem_singleton]
    constructor
    · rintro ⟨hs, hc⟩
      have hsc := sum1 c i
      have hr := rest1_congr c t i (fun w hw => by have := hc w; have := h w hw; omega)
      have hci := hc i
      funext w
      by_cases hw : w = i
      · rw [hw, ci]
        omega
      · rw [cn w hw]
        have := hc w
        have := h w hw
        omega
    · intro hcc
      rw [hcc]
      refine ⟨?_, fun w => ?_⟩
      · have e := sum1 (cand1 t i N) i
        have hr := rest1_congr (cand1 t i N) t i cn
        omega
      · by_cases hw : w = i
        · rw [hw, ci]
          omega
        · rw [cn w hw]
          have := h w hw
          omega
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    have hsc := sum1 c i
    have hr := rest1_congr c t i (fun w hw => by have := hcap w; have := h w hw; omega)
    have hci := hcap i
    omega

/-- The vectors with pattern `t` and sum `N` when the counts at `i` and `j` are capped. -/
def cand2 (t : Fin 6 → ℕ) (i j : Fin 6) (N u : ℕ) : Fin 6 → ℕ :=
  fun w => if w = i then 4 + u else if w = j then N + 4 - (∑ w, t w) - u else t w

/-- Exactly two counts are capped: one of them is free. -/
theorem fib2 (t : Fin 6 → ℕ) (N : ℕ) (i j : Fin 6) (hij : i ≠ j) (hi : t i = 4) (hj : t j = 4)
    (h : ∀ w, w ≠ i → w ≠ j → t w < 4) : #(Fib t N) = N + 1 - ∑ w, t w := by
  have hst := sum2 t i j hij
  have ci : ∀ u, cand2 t i j N u i = 4 + u := fun u => by simp [cand2]
  have cj : ∀ u, cand2 t i j N u j = N + 4 - (∑ w, t w) - u := fun u => by
    simp [cand2, hij.symm]
  have cn : ∀ u w, w ≠ i → w ≠ j → cand2 t i j N u w = t w := fun u w h1 h2 => by
    simp [cand2, h1, h2]
  rw [← card_range (N + 1 - ∑ w, t w)]
  apply card_nbij' (fun c => c i - 4) (cand2 t i j N)
  · intro c hc
    rw [mem_coe, mem_Fib] at hc
    obtain ⟨hs, hc⟩ := hc
    have hsc := sum2 c i j hij
    have hr := rest2_congr c t i j (fun w h1 h2 => by have := hc w; have := h w h1 h2; omega)
    have hci := hc i
    have hcj := hc j
    show c i - 4 ∈ range (N + 1 - ∑ w, t w)
    rw [mem_range]
    omega
  · intro u hu
    rw [mem_coe, mem_range] at hu
    rw [mem_coe, mem_Fib]
    refine ⟨?_, fun w => ?_⟩
    · have e := sum2 (cand2 t i j N u) i j hij
      have hr := rest2_congr (cand2 t i j N u) t i j (cn u)
      have e1 := ci u
      have e2 := cj u
      omega
    · by_cases h1 : w = i
      · rw [h1, ci]
        omega
      · by_cases h2 : w = j
        · rw [h2, cj]
          omega
        · rw [cn u w h1 h2]
          have := h w h1 h2
          omega
  · intro c hc
    rw [mem_coe, mem_Fib] at hc
    obtain ⟨hs, hc⟩ := hc
    have hsc := sum2 c i j hij
    have hr := rest2_congr c t i j (fun w h1 h2 => by have := hc w; have := h w h1 h2; omega)
    have hci := hc i
    have hcj := hc j
    show cand2 t i j N (c i - 4) = c
    funext w
    by_cases h1 : w = i
    · rw [h1, ci]
      omega
    · by_cases h2 : w = j
      · rw [h2, cj]
        omega
      · rw [cn _ w h1 h2]
        have := hc w
        have := h w h1 h2
        omega
  · intro u hu
    show cand2 t i j N u i - 4 = u
    rw [ci]
    omega

/-- Pairs `p ≤ q ≤ M`. -/
def V (M : ℕ) : Finset (ℕ × ℕ) := ((range (M + 1)) ×ˢ (range (M + 1))).filter (fun x => x.1 ≤ x.2)

theorem card_V (M : ℕ) : 2 * #(V M) = (M + 1) * (M + 2) := by
  induction M with
  | zero => decide
  | succ M ih =>
    have h : V (M + 1) = V M ∪ (range (M + 2)) ×ˢ {M + 1} := by
      ext ⟨p, q⟩
      simp only [V, mem_filter, mem_product, mem_range, mem_union, mem_singleton]
      omega
    have hd : Disjoint (V M) ((range (M + 2)) ×ˢ {M + 1}) := by
      rw [disjoint_left]
      rintro ⟨p, q⟩ h1 h2
      simp only [V, mem_filter, mem_product, mem_range, mem_singleton] at h1 h2
      omega
    rw [h, card_union_of_disjoint hd, card_product, card_range, card_singleton, mul_add, ih]
    ring

/-- The triangular numbers `(M + 1)(M + 2)/2`. -/
def tri : ℕ → ℕ
  | 0 => 1
  | (M + 1) => tri M + (M + 2)

theorem two_tri (M : ℕ) : 2 * tri M = (M + 1) * (M + 2) := by
  induction M with
  | zero => decide
  | succ M ih =>
    show 2 * (tri M + (M + 2)) = (M + 1 + 1) * (M + 1 + 2)
    linarith

theorem card_V_tri (M : ℕ) : #(V M) = tri M := by
  have h1 := card_V M
  have h2 := two_tri M
  omega

/-- The vectors with pattern `t` and sum `N` when the counts at `i`, `j` and `l` are capped. -/
def cand3 (t : Fin 6 → ℕ) (i j l : Fin 6) (N : ℕ) (x : ℕ × ℕ) : Fin 6 → ℕ :=
  fun w => if w = i then 4 + x.1 else if w = j then 4 + (x.2 - x.1)
    else if w = l then N + 4 - (∑ w, t w) - x.2 else t w

/-- Exactly three counts are capped: two of them are free. -/
theorem fib3 (t : Fin 6 → ℕ) (N : ℕ) (i j l : Fin 6) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : t i = 4) (hj : t j = 4) (hl : t l = 4) (h : ∀ w, w ≠ i → w ≠ j → w ≠ l → t w < 4) :
    #(Fib t N) = if ∑ w, t w ≤ N then tri (N - ∑ w, t w) else 0 := by
  have hst := sum3 t i j l hij hil hjl
  split_ifs with hN
  · rw [← card_V_tri]
    have ci : ∀ x, cand3 t i j l N x i = 4 + x.1 := fun x => by simp [cand3]
    have cj : ∀ x, cand3 t i j l N x j = 4 + (x.2 - x.1) := fun x => by simp [cand3, hij.symm]
    have cl : ∀ x, cand3 t i j l N x l = N + 4 - (∑ w, t w) - x.2 := fun x => by
      simp [cand3, hil.symm, hjl.symm]
    have cn : ∀ x w, w ≠ i → w ≠ j → w ≠ l → cand3 t i j l N x w = t w :=
      fun x w h1 h2 h3 => by simp [cand3, h1, h2, h3]
    apply card_nbij' (fun c => (c i - 4, c i - 4 + (c j - 4))) (cand3 t i j l N)
    · intro c hc
      rw [mem_coe, mem_Fib] at hc
      obtain ⟨hs, hc⟩ := hc
      have hsc := sum3 c i j l hij hil hjl
      have hr := rest3_congr c t i j l
        (fun w h1 h2 h3 => by have := hc w; have := h w h1 h2 h3; omega)
      have hci := hc i
      have hcj := hc j
      have hcl := hc l
      show (c i - 4, c i - 4 + (c j - 4)) ∈ V (N - ∑ w, t w)
      simp only [V, mem_filter, mem_product, mem_range]
      omega
    · intro x hx
      have hx' : x ∈ V (N - ∑ w, t w) := hx
      simp only [V, mem_filter, mem_product, mem_range] at hx'
      rw [mem_coe, mem_Fib]
      refine ⟨?_, fun w => ?_⟩
      · have e := sum3 (cand3 t i j l N x) i j l hij hil hjl
        have hr := rest3_congr (cand3 t i j l N x) t i j l (cn x)
        have e1 := ci x
        have e2 := cj x
        have e3 := cl x
        omega
      · by_cases h1 : w = i
        · rw [h1, ci]
          omega
        · by_cases h2 : w = j
          · rw [h2, cj]
            omega
          · by_cases h3 : w = l
            · rw [h3, cl]
              omega
            · rw [cn x w h1 h2 h3]
              have := h w h1 h2 h3
              omega
    · intro c hc
      rw [mem_coe, mem_Fib] at hc
      obtain ⟨hs, hc⟩ := hc
      have hsc := sum3 c i j l hij hil hjl
      have hr := rest3_congr c t i j l
        (fun w h1 h2 h3 => by have := hc w; have := h w h1 h2 h3; omega)
      have hci := hc i
      have hcj := hc j
      have hcl := hc l
      show cand3 t i j l N (c i - 4, c i - 4 + (c j - 4)) = c
      funext w
      by_cases h1 : w = i
      · rw [h1, ci]
        show 4 + (c i - 4) = c i
        omega
      · by_cases h2 : w = j
        · rw [h2, cj]
          show 4 + (c i - 4 + (c j - 4) - (c i - 4)) = c j
          omega
        · by_cases h3 : w = l
          · rw [h3, cl]
            show N + 4 - (∑ w, t w) - (c i - 4 + (c j - 4)) = c l
            omega
          · rw [cn _ w h1 h2 h3]
            have := hc w
            have := h w h1 h2 h3
            omega
    · intro x hx
      have hx' : x ∈ V (N - ∑ w, t w) := hx
      simp only [V, mem_filter, mem_product, mem_range] at hx'
      show (cand3 t i j l N x i - 4, cand3 t i j l N x i - 4 + (cand3 t i j l N x j - 4)) = x
      rw [ci, cj]
      refine Prod.ext ?_ ?_
      · show 4 + x.1 - 4 = x.1
        omega
      · show 4 + x.1 - 4 + (4 + (x.2 - x.1) - 4) = x.2
        omega
  · unfold Fib
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    have hsc := sum3 c i j l hij hil hjl
    have hr := rest3_congr c t i j l
      (fun w h1 h2 h3 => by have := hcap w; have := h w h1 h2 h3; omega)
    have hci := hcap i
    have hcj := hcap j
    have hcl := hcap l
    omega

/-- The number of capped counts of a pattern. -/
def kf (t : Fin 6 → ℕ) : ℕ := #(univ.filter (fun w : Fin 6 => t w = 4))

/-- The number of vectors of sum `N` with pattern `t`, when at most three counts are capped. -/
def Fv (t : Fin 6 → ℕ) (N : ℕ) : ℕ :=
  if kf t = 0 then (if ∑ w, t w = N then 1 else 0)
  else if kf t = 1 then (if ∑ w, t w ≤ N then 1 else 0)
  else if kf t = 2 then N + 1 - ∑ w, t w
  else (if ∑ w, t w ≤ N then tri (N - ∑ w, t w) else 0)

theorem fibK (t : Fin 6 → ℕ) (N : ℕ) (h4 : ∀ w, t w ≤ 4) (hk : kf t ≤ 3) :
    #(Fib t N) = Fv t N := by
  have ne4 : ∀ w, t w ≠ 4 → t w < 4 := fun w hw => by have := h4 w; omega
  unfold Fv
  obtain h | h | h | h : kf t = 0 ∨ kf t = 1 ∨ kf t = 2 ∨ kf t = 3 := by omega
  · rw [if_pos h]
    have h' : #(univ.filter (fun w : Fin 6 => t w = 4)) = 0 := h
    have h0 := filter_eq_empty_iff.1 (card_eq_zero.1 h')
    exact fib0 t N (fun w => ne4 w (h0 (mem_univ w)))
  · rw [if_neg (show ¬ kf t = 0 by omega), if_pos h]
    have h' : #(univ.filter (fun w : Fin 6 => t w = 4)) = 1 := h
    obtain ⟨i, hi⟩ := card_eq_one.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 6 => t w = 4) := by
      rw [hi]
      exact mem_singleton_self i
    refine fib1 t N i (mem_filter.1 hi').2 (fun w hw => ne4 w (fun hw4 => hw ?_))
    have hm : w ∈ univ.filter (fun w : Fin 6 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hi, mem_singleton] at hm
    exact hm
  · rw [if_neg (show ¬ kf t = 0 by omega), if_neg (show ¬ kf t = 1 by omega), if_pos h]
    have h' : #(univ.filter (fun w : Fin 6 => t w = 4)) = 2 := h
    obtain ⟨i, j, hij, hB⟩ := card_eq_two.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 6 => t w = 4) := by
      rw [hB]
      exact mem_insert_self i _
    have hj' : j ∈ univ.filter (fun w : Fin 6 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_singleton_self j)
    refine fib2 t N i j hij (mem_filter.1 hi').2 (mem_filter.1 hj').2
      (fun w h1 h2 => ne4 w (fun hw4 => ?_))
    have hm : w ∈ univ.filter (fun w : Fin 6 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hB, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm
    · exact h1 hm
    · exact h2 hm
  · rw [if_neg (show ¬ kf t = 0 by omega), if_neg (show ¬ kf t = 1 by omega),
      if_neg (show ¬ kf t = 2 by omega)]
    have h' : #(univ.filter (fun w : Fin 6 => t w = 4)) = 3 := h
    obtain ⟨i, j, l, hij, hil, hjl, hB⟩ := card_eq_three.1 h'
    have hi' : i ∈ univ.filter (fun w : Fin 6 => t w = 4) := by
      rw [hB]
      exact mem_insert_self i _
    have hj' : j ∈ univ.filter (fun w : Fin 6 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_insert_self j _)
    have hl' : l ∈ univ.filter (fun w : Fin 6 => t w = 4) := by
      rw [hB]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self l))
    refine fib3 t N i j l hij hil hjl (mem_filter.1 hi').2 (mem_filter.1 hj').2
      (mem_filter.1 hl').2 (fun w h1 h2 h3 => ne4 w (fun hw4 => ?_))
    have hm : w ∈ univ.filter (fun w : Fin 6 => t w = 4) := mem_filter.2 ⟨mem_univ w, hw4⟩
    rw [hB, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact h1 hm
    · exact h2 hm
    · exact h3 hm

/-- The pattern of a count vector: every count capped at 4. -/
def capT (c : Fin 6 → ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (min (c 0) 4, min (c 1) 4, min (c 2) 4, min (c 3) 4, min (c 4) 4, min (c 5) 4)

/-- All patterns of the last counts. -/
def R' : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) := range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5

/-- All patterns. -/
def R : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := range 5 ×ˢ R'

/-- A pattern as a function. -/
def vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 6 → ℕ := fun w =>
  if w = 0 then x.1 else if w = 1 then x.2.1 else if w = 2 then x.2.2.1 else if w = 3 then x.2.2.2.1 else if w = 4 then x.2.2.2.2.1
  else x.2.2.2.2.2

/-- `P` for a pattern. -/
def Pt (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (Pt x) := inferInstanceAs (Decidable (P _ _ _ _ _ _))

/-- The number of capped counts of a pattern. -/
def kT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (if x.1 = 4 then 1 else 0) +
    (if x.2.1 = 4 then 1 else 0) +
    (if x.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.1 = 4 then 1 else 0) +
    (if x.2.2.2.2.2 = 4 then 1 else 0)

/-- The sum of a pattern. -/
def sT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2

/-- The number of vectors of sum `N` with the pattern `x`. -/
def FT (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  if kT x = 0 then (if sT x = N then 1 else 0)
  else if kT x = 1 then (if sT x ≤ N then 1 else 0)
  else if kT x = 2 then N + 1 - sT x
  else (if sT x ≤ N then tri (N - sT x) else 0)

theorem kf_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : kf (vec x) = kT x := by
  unfold kf kT
  rw [card_filter, Fin.sum_univ_six]
  rfl

theorem sum_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ∑ w, vec x w = sT x := by
  rw [Fin.sum_univ_six]
  rfl

theorem Fv_vec (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (N : ℕ) : Fv (vec x) N = FT x N := by
  unfold Fv FT
  rw [kf_vec, sum_vec]

theorem vec_le (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (w : Fin 6) : vec x w ≤ 4 := by
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := x
  simp only [R, R', mem_product, mem_range] at hx
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hx
  rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl
  · show x0 ≤ 4
    omega
  · show x1 ≤ 4
    omega
  · show x2 ≤ 4
    omega
  · show x3 ≤ 4
    omega
  · show x4 ≤ 4
    omega
  · show x5 ≤ 4
    omega

theorem capT_eq_iff (c : Fin 6 → ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    capT c = x ↔ ∀ w, min (c w) 4 = vec x w := by
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := x
  constructor
  · intro h
    simp only [capT, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    intro w
    rcases finC w with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5]
  · intro h
    simp only [capT, Prod.mk.injEq]
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

theorem tab_le : ∀ v < 6, ∀ t ∈ tab v,
    t.1 ≤ 4 ∧ t.2.1 ≤ 4 ∧ t.2.2.1 ≤ 4 ∧ t.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.1 ≤ 4 ∧ t.2.2.2.2.2 ≤ 4 := by
  decide +kernel

theorem Qe_cap (v : ℕ) (hv : v < 6) (y0 y1 y2 y3 y4 y5 : ℕ) :
    Qe v (min y0 4) (min y1 4) (min y2 4) (min y3 4) (min y4 4) (min y5 4) ↔ Qe v y0 y1 y2 y3 y4 y5 := by
  constructor
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5⟩
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨t, ht, h0, h1, h2, h3, h4, h5⟩
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := tab_le v hv t ht
    exact ⟨t, ht, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The condition only sees the counts capped at 4. -/
theorem P_cap (y0 y1 y2 y3 y4 y5 : ℕ) :
    P (min y0 4) (min y1 4) (min y2 4) (min y3 4) (min y4 4) (min y5 4) ↔ P y0 y1 y2 y3 y4 y5 := by
  have e1 : ∀ x : ℕ, 1 ≤ min x 4 ↔ 1 ≤ x := fun x => by omega
  unfold P
  rw [Qe_cap 0 (by norm_num), Qe_cap 1 (by norm_num), Qe_cap 2 (by norm_num), Qe_cap 3 (by norm_num), Qe_cap 4 (by norm_num), Qe_cap 5 (by norm_num),
    e1 y0, e1 y1, e1 y2, e1 y3, e1 y4, e1 y5]

/-- Coefficient of `N * N` in twice the number of vectors with a bad pattern, for large `N`. -/
def q2 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 3 then 1 else 0

/-- Coefficient of `N`. -/
def q1 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then 2 else 0

/-- Constant term. -/
def q0 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if kT x = 1 then 2 else if kT x = 2 then 2 else if kT x = 3 then (sT x - 1) * (sT x - 2) else 0

/-- Coefficient of `N` in what is subtracted. -/
def r1 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 3 then 2 * sT x - 3 else 0

/-- Constant term of what is subtracted. -/
def r0 (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := if kT x = 2 then 2 * sT x else 0

/-- What a bad pattern satisfies: at most three capped counts, and a small sum. -/
def BF (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  ¬ Pt x → kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 13 ∧ (1 ≤ kT x ∨ sT x < 13)

instance (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (BF x) :=
  inferInstanceAs (Decidable (¬ Pt x → kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 13 ∧
    (1 ≤ kT x ∨ sT x < 13)))

/-- A sum over `0..n-1` by structural recursion, cheap for the kernel. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | (n + 1), f => sumTo n f + f n

theorem sum_range_eq (n : ℕ) (f : ℕ → ℕ) : ∑ k ∈ range n, f k = sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sum_range_succ, ih]
    rfl

/-- The sum over all patterns of the last counts, as nested structural sums. -/
def nsum' (G : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x1 => sumTo 5 (fun x2 => sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => G (x1, x2, x3, x4, x5))))))

theorem sumR' (G : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ∑ y ∈ R', G y = nsum' G := by
  unfold R' nsum'
  simp only [sum_product, sum_range_eq]

/-- The sum over all patterns, cut by the first count. -/
theorem sumR (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : ∑ x ∈ R, F x = nsum' (fun y => F (0, y)) + nsum' (fun y => F (1, y)) + nsum' (fun y => F (2, y)) + nsum' (fun y => F (3, y)) + nsum' (fun y => F (4, y)) := by
  unfold R
  rw [sum_product]
  simp only [sumR']
  simp only [sum_range_succ, sum_range_zero, zero_add]

/-- The sum over all patterns from the five sums cut by the first count. Stated with the five
values as variables, so that no closed term has to be evaluated when it is used. -/
theorem sumR5 (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (v0 v1 v2 v3 v4 : ℕ)
    (h0 : nsum' (fun y => F (0, y)) = v0) (h1 : nsum' (fun y => F (1, y)) = v1)
    (h2 : nsum' (fun y => F (2, y)) = v2) (h3 : nsum' (fun y => F (3, y)) = v3)
    (h4 : nsum' (fun y => F (4, y)) = v4) : ∑ x ∈ R, F x = v0 + v1 + v2 + v3 + v4 := by
  rw [sumR, h0, h1, h2, h3, h4]

/-- The sum over the patterns of all counts but the first two, as nested structural sums. -/
def nsum'' (H : ℕ × ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sumTo 5 (fun x2 => sumTo 5 (fun x3 => sumTo 5 (fun x4 => sumTo 5 (fun x5 => H (x2, x3, x4, x5)))))

theorem sumTo5 (f : ℕ → ℕ) : sumTo 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h : sumTo 5 f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 := rfl
  rw [h, zero_add]

theorem nsum'_cut (G : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) : nsum' G = nsum'' (fun z => G (0, z)) + nsum'' (fun z => G (1, z)) + nsum'' (fun z => G (2, z)) + nsum'' (fun z => G (3, z)) + nsum'' (fun z => G (4, z)) := by
  have h : nsum' G = sumTo 5 (fun x1 => nsum'' (fun z => G (x1, z))) := rfl
  exact h.trans (sumTo5 _)

/-- The sum over all patterns from the twenty-five sums cut by the first two counts. Stated with
the values as variables, so that no closed term has to be evaluated when it is used. -/
theorem sumR25 (F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ) (v00 v01 v02 v03 v04 v10 v11 v12 v13 v14 v20 v21 v22 v23 v24 v30 v31 v32 v33 v34 v40 v41 v42 v43 v44 : ℕ)
    (h00 : nsum'' (fun z => F (0, 0, z)) = v00) (h01 : nsum'' (fun z => F (0, 1, z)) = v01) (h02 : nsum'' (fun z => F (0, 2, z)) = v02) (h03 : nsum'' (fun z => F (0, 3, z)) = v03) (h04 : nsum'' (fun z => F (0, 4, z)) = v04)
    (h10 : nsum'' (fun z => F (1, 0, z)) = v10) (h11 : nsum'' (fun z => F (1, 1, z)) = v11) (h12 : nsum'' (fun z => F (1, 2, z)) = v12) (h13 : nsum'' (fun z => F (1, 3, z)) = v13) (h14 : nsum'' (fun z => F (1, 4, z)) = v14)
    (h20 : nsum'' (fun z => F (2, 0, z)) = v20) (h21 : nsum'' (fun z => F (2, 1, z)) = v21) (h22 : nsum'' (fun z => F (2, 2, z)) = v22) (h23 : nsum'' (fun z => F (2, 3, z)) = v23) (h24 : nsum'' (fun z => F (2, 4, z)) = v24)
    (h30 : nsum'' (fun z => F (3, 0, z)) = v30) (h31 : nsum'' (fun z => F (3, 1, z)) = v31) (h32 : nsum'' (fun z => F (3, 2, z)) = v32) (h33 : nsum'' (fun z => F (3, 3, z)) = v33) (h34 : nsum'' (fun z => F (3, 4, z)) = v34)
    (h40 : nsum'' (fun z => F (4, 0, z)) = v40) (h41 : nsum'' (fun z => F (4, 1, z)) = v41) (h42 : nsum'' (fun z => F (4, 2, z)) = v42) (h43 : nsum'' (fun z => F (4, 3, z)) = v43) (h44 : nsum'' (fun z => F (4, 4, z)) = v44) :
    ∑ x ∈ R, F x = (v00 + v01 + v02 + v03 + v04) + (v10 + v11 + v12 + v13 + v14) + (v20 + v21 + v22 + v23 + v24) + (v30 + v31 + v32 + v33 + v34) + (v40 + v41 + v42 + v43 + v44) := by
  rw [sumR, nsum'_cut, nsum'_cut, nsum'_cut, nsum'_cut, nsum'_cut, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, h40, h41, h42, h43, h44]

/-- All the finite checks for the patterns whose first two counts are 0 and 0, in one
pass. -/
theorem slice00 :
    nsum'' (fun z => if BF (0, 0, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 4) = 34 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 5) = 54 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 6) = 71 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 7) = 87 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 8) = 102 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 9) = 117 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 10) = 132 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 11) = 147 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else FT (0, 0, z) 12) = 162 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else q2 (0, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else q1 (0, 0, z)) = 30 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else q0 (0, 0, z)) = 236 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else r1 (0, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 0, z) then 0 else r0 (0, 0, z)) = 272 := by
  decide +kernel

theorem bad_count00 : nsum'' (fun z => if BF (0, 0, z) then 0 else 1) = 0 := slice00.1

/-- All the finite checks for the patterns whose first two counts are 0 and 1, in one
pass. -/
theorem slice01 :
    nsum'' (fun z => if BF (0, 1, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 4) = 20 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 5) = 31 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 6) = 42 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 7) = 49 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 8) = 57 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 9) = 65 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 10) = 73 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 11) = 81 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else FT (0, 1, z) 12) = 89 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else q2 (0, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else q1 (0, 1, z)) = 16 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else q0 (0, 1, z)) = 140 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else r1 (0, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 1, z) then 0 else r0 (0, 1, z)) = 154 := by
  decide +kernel

theorem bad_count01 : nsum'' (fun z => if BF (0, 1, z) then 0 else 1) = 0 := slice01.1

/-- All the finite checks for the patterns whose first two counts are 0 and 2, in one
pass. -/
theorem slice02 :
    nsum'' (fun z => if BF (0, 2, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 4) = 10 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 5) = 19 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 6) = 23 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 7) = 27 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 8) = 29 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 9) = 32 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 10) = 35 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 11) = 38 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else FT (0, 2, z) 12) = 41 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else q2 (0, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else q1 (0, 2, z)) = 6 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else q0 (0, 2, z)) = 74 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else r1 (0, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 2, z) then 0 else r0 (0, 2, z)) = 64 := by
  decide +kernel

theorem bad_count02 : nsum'' (fun z => if BF (0, 2, z) then 0 else 1) = 0 := slice02.1

/-- All the finite checks for the patterns whose first two counts are 0 and 3, in one
pass. -/
theorem slice03 :
    nsum'' (fun z => if BF (0, 3, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 4) = 4 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 5) = 8 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 6) = 14 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 7) = 17 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 8) = 19 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 9) = 21 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 10) = 23 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 11) = 25 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else FT (0, 3, z) 12) = 27 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else q2 (0, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else q1 (0, 3, z)) = 4 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else q0 (0, 3, z)) = 54 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else r1 (0, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (0, 3, z) then 0 else r0 (0, 3, z)) = 48 := by
  decide +kernel

theorem bad_count03 : nsum'' (fun z => if BF (0, 3, z) then 0 else 1) = 0 := slice03.1

/-- All the finite checks for the patterns whose first two counts are 0 and 4, in one
pass. -/
theorem slice04 :
    nsum'' (fun z => if BF (0, 4, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 4) = 1 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 5) = 5 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 6) = 13 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 7) = 27 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 8) = 44 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 9) = 63 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 10) = 84 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 11) = 107 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else FT (0, 4, z) 12) = 132 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else q2 (0, 4, z)) = 2 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else q1 (0, 4, z)) = 50 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else q0 (0, 4, z)) = 428 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else r1 (0, 4, z)) = 46 ∧
    nsum'' (fun z => if Pt (0, 4, z) then 0 else r0 (0, 4, z)) = 500 := by
  decide +kernel

theorem bad_count04 : nsum'' (fun z => if BF (0, 4, z) then 0 else 1) = 0 := slice04.1

/-- All the finite checks for the patterns whose first two counts are 1 and 0, in one
pass. -/
theorem slice10 :
    nsum'' (fun z => if BF (1, 0, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 4) = 20 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 5) = 31 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 6) = 39 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 7) = 47 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 8) = 51 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 9) = 56 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 10) = 61 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 11) = 66 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else FT (1, 0, z) 12) = 71 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else q2 (1, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else q1 (1, 0, z)) = 10 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else q0 (1, 0, z)) = 116 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else r1 (1, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 0, z) then 0 else r0 (1, 0, z)) = 94 := by
  decide +kernel

theorem bad_count10 : nsum'' (fun z => if BF (1, 0, z) then 0 else 1) = 0 := slice10.1

/-- All the finite checks for the patterns whose first two counts are 1 and 1, in one
pass. -/
theorem slice11 :
    nsum'' (fun z => if BF (1, 1, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 4) = 10 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 5) = 17 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 6) = 19 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 7) = 20 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 8) = 21 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 9) = 23 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 10) = 25 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 11) = 27 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else FT (1, 1, z) 12) = 29 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else q2 (1, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else q1 (1, 1, z)) = 4 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else q0 (1, 1, z)) = 50 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else r1 (1, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 1, z) then 0 else r0 (1, 1, z)) = 40 := by
  decide +kernel

theorem bad_count11 : nsum'' (fun z => if BF (1, 1, z) then 0 else 1) = 0 := slice11.1

/-- All the finite checks for the patterns whose first two counts are 1 and 2, in one
pass. -/
theorem slice12 :
    nsum'' (fun z => if BF (1, 2, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 4) = 4 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 5) = 9 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 6) = 10 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 7) = 9 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 8) = 9 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 9) = 10 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 10) = 11 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 11) = 12 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else FT (1, 2, z) 12) = 13 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else q2 (1, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else q1 (1, 2, z)) = 2 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else q0 (1, 2, z)) = 24 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else r1 (1, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 2, z) then 0 else r0 (1, 2, z)) = 22 := by
  decide +kernel

theorem bad_count12 : nsum'' (fun z => if BF (1, 2, z) then 0 else 1) = 0 := slice12.1

/-- All the finite checks for the patterns whose first two counts are 1 and 3, in one
pass. -/
theorem slice13 :
    nsum'' (fun z => if BF (1, 3, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 4) = 1 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 5) = 4 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 6) = 8 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 7) = 8 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 8) = 7 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 9) = 8 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 10) = 9 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 11) = 10 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else FT (1, 3, z) 12) = 11 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else q2 (1, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else q1 (1, 3, z)) = 2 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else q0 (1, 3, z)) = 22 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else r1 (1, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (1, 3, z) then 0 else r0 (1, 3, z)) = 24 := by
  decide +kernel

theorem bad_count13 : nsum'' (fun z => if BF (1, 3, z) then 0 else 1) = 0 := slice13.1

/-- All the finite checks for the patterns whose first two counts are 1 and 4, in one
pass. -/
theorem slice14 :
    nsum'' (fun z => if BF (1, 4, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 5) = 1 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 6) = 5 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 7) = 13 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 8) = 21 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 9) = 28 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 10) = 36 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 11) = 45 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else FT (1, 4, z) 12) = 55 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else q2 (1, 4, z)) = 1 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else q1 (1, 4, z)) = 20 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else q0 (1, 4, z)) = 206 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else r1 (1, 4, z)) = 23 ∧
    nsum'' (fun z => if Pt (1, 4, z) then 0 else r0 (1, 4, z)) = 204 := by
  decide +kernel

theorem bad_count14 : nsum'' (fun z => if BF (1, 4, z) then 0 else 1) = 0 := slice14.1

/-- All the finite checks for the patterns whose first two counts are 2 and 0, in one
pass. -/
theorem slice20 :
    nsum'' (fun z => if BF (2, 0, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 4) = 9 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 5) = 15 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 6) = 20 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 7) = 20 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 8) = 22 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 9) = 24 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 10) = 26 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 11) = 28 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else FT (2, 0, z) 12) = 30 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else q2 (2, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else q1 (2, 0, z)) = 4 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else q0 (2, 0, z)) = 56 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else r1 (2, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 0, z) then 0 else r0 (2, 0, z)) = 44 := by
  decide +kernel

theorem bad_count20 : nsum'' (fun z => if BF (2, 0, z) then 0 else 1) = 0 := slice20.1

/-- All the finite checks for the patterns whose first two counts are 2 and 1, in one
pass. -/
theorem slice21 :
    nsum'' (fun z => if BF (2, 1, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 4) = 4 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 5) = 10 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 6) = 13 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 7) = 11 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 8) = 12 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 9) = 13 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 10) = 14 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 11) = 15 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else FT (2, 1, z) 12) = 16 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else q2 (2, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else q1 (2, 1, z)) = 2 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else q0 (2, 1, z)) = 30 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else r1 (2, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 1, z) then 0 else r0 (2, 1, z)) = 22 := by
  decide +kernel

theorem bad_count21 : nsum'' (fun z => if BF (2, 1, z) then 0 else 1) = 0 := slice21.1

/-- All the finite checks for the patterns whose first two counts are 2 and 2, in one
pass. -/
theorem slice22 :
    nsum'' (fun z => if BF (2, 2, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 4) = 1 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 5) = 4 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 6) = 5 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 7) = 1 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 8) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 9) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 10) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 11) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else FT (2, 2, z) 12) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else q2 (2, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else q1 (2, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else q0 (2, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else r1 (2, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 2, z) then 0 else r0 (2, 2, z)) = 0 := by
  decide +kernel

theorem bad_count22 : nsum'' (fun z => if BF (2, 2, z) then 0 else 1) = 0 := slice22.1

/-- All the finite checks for the patterns whose first two counts are 2 and 3, in one
pass. -/
theorem slice23 :
    nsum'' (fun z => if BF (2, 3, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 5) = 1 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 6) = 4 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 7) = 3 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 8) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 9) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 10) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 11) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else FT (2, 3, z) 12) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else q2 (2, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else q1 (2, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else q0 (2, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else r1 (2, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 3, z) then 0 else r0 (2, 3, z)) = 0 := by
  decide +kernel

theorem bad_count23 : nsum'' (fun z => if BF (2, 3, z) then 0 else 1) = 0 := slice23.1

/-- All the finite checks for the patterns whose first two counts are 2 and 4, in one
pass. -/
theorem slice24 :
    nsum'' (fun z => if BF (2, 4, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 5) = 0 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 6) = 1 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 7) = 5 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 8) = 8 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 9) = 8 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 10) = 8 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 11) = 8 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else FT (2, 4, z) 12) = 8 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else q2 (2, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else q1 (2, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else q0 (2, 4, z)) = 16 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else r1 (2, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (2, 4, z) then 0 else r0 (2, 4, z)) = 0 := by
  decide +kernel

theorem bad_count24 : nsum'' (fun z => if BF (2, 4, z) then 0 else 1) = 0 := slice24.1

/-- All the finite checks for the patterns whose first two counts are 3 and 0, in one
pass. -/
theorem slice30 :
    nsum'' (fun z => if BF (3, 0, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 4) = 4 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 5) = 9 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 6) = 15 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 7) = 20 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 8) = 20 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 9) = 22 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 10) = 24 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 11) = 26 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else FT (3, 0, z) 12) = 28 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else q2 (3, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else q1 (3, 0, z)) = 4 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else q0 (3, 0, z)) = 56 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else r1 (3, 0, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 0, z) then 0 else r0 (3, 0, z)) = 48 := by
  decide +kernel

theorem bad_count30 : nsum'' (fun z => if BF (3, 0, z) then 0 else 1) = 0 := slice30.1

/-- All the finite checks for the patterns whose first two counts are 3 and 1, in one
pass. -/
theorem slice31 :
    nsum'' (fun z => if BF (3, 1, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 4) = 1 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 5) = 4 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 6) = 10 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 7) = 13 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 8) = 11 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 9) = 12 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 10) = 13 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 11) = 14 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else FT (3, 1, z) 12) = 15 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else q2 (3, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else q1 (3, 1, z)) = 2 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else q0 (3, 1, z)) = 30 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else r1 (3, 1, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 1, z) then 0 else r0 (3, 1, z)) = 24 := by
  decide +kernel

theorem bad_count31 : nsum'' (fun z => if BF (3, 1, z) then 0 else 1) = 0 := slice31.1

/-- All the finite checks for the patterns whose first two counts are 3 and 2, in one
pass. -/
theorem slice32 :
    nsum'' (fun z => if BF (3, 2, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 5) = 1 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 6) = 4 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 7) = 5 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 8) = 1 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 9) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 10) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 11) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else FT (3, 2, z) 12) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else q2 (3, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else q1 (3, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else q0 (3, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else r1 (3, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 2, z) then 0 else r0 (3, 2, z)) = 0 := by
  decide +kernel

theorem bad_count32 : nsum'' (fun z => if BF (3, 2, z) then 0 else 1) = 0 := slice32.1

/-- All the finite checks for the patterns whose first two counts are 3 and 3, in one
pass. -/
theorem slice33 :
    nsum'' (fun z => if BF (3, 3, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 5) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 6) = 1 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 7) = 4 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 8) = 3 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 9) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 10) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 11) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else FT (3, 3, z) 12) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else q2 (3, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else q1 (3, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else q0 (3, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else r1 (3, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 3, z) then 0 else r0 (3, 3, z)) = 0 := by
  decide +kernel

theorem bad_count33 : nsum'' (fun z => if BF (3, 3, z) then 0 else 1) = 0 := slice33.1

/-- All the finite checks for the patterns whose first two counts are 3 and 4, in one
pass. -/
theorem slice34 :
    nsum'' (fun z => if BF (3, 4, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 5) = 0 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 6) = 0 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 7) = 1 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 8) = 5 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 9) = 8 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 10) = 8 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 11) = 8 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else FT (3, 4, z) 12) = 8 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else q2 (3, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else q1 (3, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else q0 (3, 4, z)) = 16 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else r1 (3, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (3, 4, z) then 0 else r0 (3, 4, z)) = 0 := by
  decide +kernel

theorem bad_count34 : nsum'' (fun z => if BF (3, 4, z) then 0 else 1) = 0 := slice34.1

/-- All the finite checks for the patterns whose first two counts are 4 and 0, in one
pass. -/
theorem slice40 :
    nsum'' (fun z => if BF (4, 0, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 5) = 4 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 6) = 10 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 7) = 23 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 8) = 38 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 9) = 54 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 10) = 72 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 11) = 92 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else FT (4, 0, z) 12) = 114 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else q2 (4, 0, z)) = 2 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else q1 (4, 0, z)) = 44 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else q0 (4, 0, z)) = 412 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else r1 (4, 0, z)) = 46 ∧
    nsum'' (fun z => if Pt (4, 0, z) then 0 else r0 (4, 0, z)) = 448 := by
  decide +kernel

theorem bad_count40 : nsum'' (fun z => if BF (4, 0, z) then 0 else 1) = 0 := slice40.1

/-- All the finite checks for the patterns whose first two counts are 4 and 1, in one
pass. -/
theorem slice41 :
    nsum'' (fun z => if BF (4, 1, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 5) = 1 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 6) = 5 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 7) = 15 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 8) = 27 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 9) = 38 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 10) = 50 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 11) = 63 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else FT (4, 1, z) 12) = 77 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else q2 (4, 1, z)) = 1 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else q1 (4, 1, z)) = 28 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else q0 (4, 1, z)) = 234 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else r1 (4, 1, z)) = 23 ∧
    nsum'' (fun z => if Pt (4, 1, z) then 0 else r0 (4, 1, z)) = 284 := by
  decide +kernel

theorem bad_count41 : nsum'' (fun z => if BF (4, 1, z) then 0 else 1) = 0 := slice41.1

/-- All the finite checks for the patterns whose first two counts are 4 and 2, in one
pass. -/
theorem slice42 :
    nsum'' (fun z => if BF (4, 2, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 5) = 0 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 6) = 0 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 7) = 3 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 8) = 7 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 9) = 8 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 10) = 8 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 11) = 8 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else FT (4, 2, z) 12) = 8 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else q2 (4, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else q1 (4, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else q0 (4, 2, z)) = 16 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else r1 (4, 2, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 2, z) then 0 else r0 (4, 2, z)) = 0 := by
  decide +kernel

theorem bad_count42 : nsum'' (fun z => if BF (4, 2, z) then 0 else 1) = 0 := slice42.1

/-- All the finite checks for the patterns whose first two counts are 4 and 3, in one
pass. -/
theorem slice43 :
    nsum'' (fun z => if BF (4, 3, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 5) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 6) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 7) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 8) = 2 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 9) = 4 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 10) = 4 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 11) = 4 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else FT (4, 3, z) 12) = 4 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else q2 (4, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else q1 (4, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else q0 (4, 3, z)) = 8 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else r1 (4, 3, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 3, z) then 0 else r0 (4, 3, z)) = 0 := by
  decide +kernel

theorem bad_count43 : nsum'' (fun z => if BF (4, 3, z) then 0 else 1) = 0 := slice43.1

/-- All the finite checks for the patterns whose first two counts are 4 and 4, in one
pass. -/
theorem slice44 :
    nsum'' (fun z => if BF (4, 4, z) then 0 else 1) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 4) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 5) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 6) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 7) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 8) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 9) = 2 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 10) = 6 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 11) = 10 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else FT (4, 4, z) 12) = 14 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else q2 (4, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else q1 (4, 4, z)) = 8 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else q0 (4, 4, z)) = 8 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else r1 (4, 4, z)) = 0 ∧
    nsum'' (fun z => if Pt (4, 4, z) then 0 else r0 (4, 4, z)) = 76 := by
  decide +kernel

theorem bad_count44 : nsum'' (fun z => if BF (4, 4, z) then 0 else 1) = 0 := slice44.1


theorem bad_facts : ∀ x ∈ R, BF x := by
  have h : (∑ x ∈ R, if BF x then 0 else 1) = (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) :=
    sumR25 (fun x => if BF x then 0 else 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
      bad_count00 bad_count01 bad_count02 bad_count03 bad_count04 bad_count10 bad_count11 bad_count12 bad_count13 bad_count14 bad_count20 bad_count21 bad_count22 bad_count23 bad_count24 bad_count30 bad_count31 bad_count32 bad_count33 bad_count34 bad_count40 bad_count41 bad_count42 bad_count43 bad_count44
  have h2 : (∑ x ∈ R, if BF x then 0 else 1) = 0 := h
  intro x hx
  have h0 : (if BF x then 0 else 1) = 0 := (sum_eq_zero_iff.1 h2) x hx
  by_contra hB
  rw [if_neg hB] at h0
  exact absurd h0 (by decide)

theorem bad_facts' (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (hP : ¬ Pt x) :
    kT x ≤ 3 ∧ 4 * kT x ≤ sT x ∧ sT x ≤ 13 ∧ (1 ≤ kT x ∨ sT x < 13) :=
  bad_facts x hx hP

/-- The bad count vectors of sum `N`, sorted by pattern. -/
theorem bad_card (N : ℕ) : #(Bd N) = ∑ x ∈ R, if Pt x then 0 else FT x N := by
  have hmaps : ∀ c ∈ Bd N, capT c ∈ R := by
    intro c _
    simp only [R, R', capT, mem_product, mem_range]
    omega
  rw [card_eq_sum_card_fiberwise (f := capT) (s := Bd N) (t := R)
    (fun c hc => mem_coe.2 (hmaps c (mem_coe.1 hc)))]
  refine sum_congr rfl (fun x hx => ?_)
  split_ifs with hP
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hcap
    rw [Bd, mem_filter] at hc
    apply hc.2
    subst hcap
    have hP2 : P (min (c 0) 4) (min (c 1) 4) (min (c 2) 4) (min (c 3) 4) (min (c 4) 4) (min (c 5) 4) := hP
    exact (P_cap _ _ _ _ _ _).1 hP2
  · have hb := bad_facts' x hx hP
    rw [← Fv_vec, ← fibK (vec x) N (vec_le x hx) (by rw [kf_vec]; exact hb.1)]
    congr 1
    ext c
    rw [mem_filter, Bd, mem_filter, mem_Fib, Finset.Nat.mem_antidiagonalTuple, capT_eq_iff]
    constructor
    · rintro ⟨⟨hs, -⟩, hcap⟩
      exact ⟨hs, hcap⟩
    · rintro ⟨hs, hcap⟩
      refine ⟨⟨hs, fun hP' => hP ?_⟩, hcap⟩
      have hx' := (capT_eq_iff c x).2 hcap
      rw [← hx']
      exact (P_cap (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)).2 hP'

theorem lin3 (N s : ℕ) (hs : 2 ≤ s) (hN : s ≤ N) :
    2 * tri (N - s) + (2 * s - 3) * N = N * N + (s - 1) * (s - 2) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + s := ⟨N - s, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  have h := two_tri M
  have e1 : M + (r + 2) - (r + 2) = M := by omega
  have e2 : 2 * (r + 2) - 3 = 2 * r + 1 := by omega
  have e3 : r + 2 - 1 = r + 1 := by omega
  have e4 : r + 2 - 2 = r := by omega
  rw [e1, e2, e3, e4]
  linarith

theorem lin (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ R) (hP : ¬ Pt x) (N : ℕ) (hN : 13 ≤ N) :
    2 * FT x N + r1 x * N + r0 x = q2 x * (N * N) + q1 x * N + q0 x := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := bad_facts' x hx hP
  have h3 : kT x ≠ 3 ∨
      2 * tri (N - sT x) + (2 * sT x - 3) * N = N * N + (sT x - 1) * (sT x - 2) := by
    by_cases hk : kT x = 3
    · exact Or.inr (lin3 N (sT x) (by omega) (by omega))
    · exact Or.inl hk
  unfold FT q2 q1 q0 r1 r0
  split_ifs <;> omega

theorem S4 : (∑ x ∈ R, if Pt x then 0 else FT x 4) =
    (34 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) :=
  sumR25 (fun x => if Pt x then 0 else FT x 4) 34 20 10 4 1 20 10 4 1 0 9 4 1 0 0 4 1 0 0 0 0 0 0 0 0
    slice00.2.1 slice01.2.1 slice02.2.1 slice03.2.1 slice04.2.1 slice10.2.1 slice11.2.1 slice12.2.1 slice13.2.1 slice14.2.1 slice20.2.1 slice21.2.1 slice22.2.1 slice23.2.1 slice24.2.1 slice30.2.1 slice31.2.1 slice32.2.1 slice33.2.1 slice34.2.1 slice40.2.1 slice41.2.1 slice42.2.1 slice43.2.1 slice44.2.1

theorem S5 : (∑ x ∈ R, if Pt x then 0 else FT x 5) =
    (54 + 31 + 19 + 8 + 5) + (31 + 17 + 9 + 4 + 1) + (15 + 10 + 4 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) :=
  sumR25 (fun x => if Pt x then 0 else FT x 5) 54 31 19 8 5 31 17 9 4 1 15 10 4 1 0 9 4 1 0 0 4 1 0 0 0
    slice00.2.2.1 slice01.2.2.1 slice02.2.2.1 slice03.2.2.1 slice04.2.2.1 slice10.2.2.1 slice11.2.2.1 slice12.2.2.1 slice13.2.2.1 slice14.2.2.1 slice20.2.2.1 slice21.2.2.1 slice22.2.2.1 slice23.2.2.1 slice24.2.2.1 slice30.2.2.1 slice31.2.2.1 slice32.2.2.1 slice33.2.2.1 slice34.2.2.1 slice40.2.2.1 slice41.2.2.1 slice42.2.2.1 slice43.2.2.1 slice44.2.2.1

theorem S6 : (∑ x ∈ R, if Pt x then 0 else FT x 6) =
    (71 + 42 + 23 + 14 + 13) + (39 + 19 + 10 + 8 + 5) + (20 + 13 + 5 + 4 + 1) + (15 + 10 + 4 + 1 + 0) + (10 + 5 + 0 + 0 + 0) :=
  sumR25 (fun x => if Pt x then 0 else FT x 6) 71 42 23 14 13 39 19 10 8 5 20 13 5 4 1 15 10 4 1 0 10 5 0 0 0
    slice00.2.2.2.1 slice01.2.2.2.1 slice02.2.2.2.1 slice03.2.2.2.1 slice04.2.2.2.1 slice10.2.2.2.1 slice11.2.2.2.1 slice12.2.2.2.1 slice13.2.2.2.1 slice14.2.2.2.1 slice20.2.2.2.1 slice21.2.2.2.1 slice22.2.2.2.1 slice23.2.2.2.1 slice24.2.2.2.1 slice30.2.2.2.1 slice31.2.2.2.1 slice32.2.2.2.1 slice33.2.2.2.1 slice34.2.2.2.1 slice40.2.2.2.1 slice41.2.2.2.1 slice42.2.2.2.1 slice43.2.2.2.1 slice44.2.2.2.1

theorem S7 : (∑ x ∈ R, if Pt x then 0 else FT x 7) =
    (87 + 49 + 27 + 17 + 27) + (47 + 20 + 9 + 8 + 13) + (20 + 11 + 1 + 3 + 5) + (20 + 13 + 5 + 4 + 1) + (23 + 15 + 3 + 0 + 0) :=
  sumR25 (fun x => if Pt x then 0 else FT x 7) 87 49 27 17 27 47 20 9 8 13 20 11 1 3 5 20 13 5 4 1 23 15 3 0 0
    slice00.2.2.2.2.1 slice01.2.2.2.2.1 slice02.2.2.2.2.1 slice03.2.2.2.2.1 slice04.2.2.2.2.1 slice10.2.2.2.2.1 slice11.2.2.2.2.1 slice12.2.2.2.2.1 slice13.2.2.2.2.1 slice14.2.2.2.2.1 slice20.2.2.2.2.1 slice21.2.2.2.2.1 slice22.2.2.2.2.1 slice23.2.2.2.2.1 slice24.2.2.2.2.1 slice30.2.2.2.2.1 slice31.2.2.2.2.1 slice32.2.2.2.2.1 slice33.2.2.2.2.1 slice34.2.2.2.2.1 slice40.2.2.2.2.1 slice41.2.2.2.2.1 slice42.2.2.2.2.1 slice43.2.2.2.2.1 slice44.2.2.2.2.1

theorem S8 : (∑ x ∈ R, if Pt x then 0 else FT x 8) =
    (102 + 57 + 29 + 19 + 44) + (51 + 21 + 9 + 7 + 21) + (22 + 12 + 0 + 0 + 8) + (20 + 11 + 1 + 3 + 5) + (38 + 27 + 7 + 2 + 0) :=
  sumR25 (fun x => if Pt x then 0 else FT x 8) 102 57 29 19 44 51 21 9 7 21 22 12 0 0 8 20 11 1 3 5 38 27 7 2 0
    slice00.2.2.2.2.2.1 slice01.2.2.2.2.2.1 slice02.2.2.2.2.2.1 slice03.2.2.2.2.2.1 slice04.2.2.2.2.2.1 slice10.2.2.2.2.2.1 slice11.2.2.2.2.2.1 slice12.2.2.2.2.2.1 slice13.2.2.2.2.2.1 slice14.2.2.2.2.2.1 slice20.2.2.2.2.2.1 slice21.2.2.2.2.2.1 slice22.2.2.2.2.2.1 slice23.2.2.2.2.2.1 slice24.2.2.2.2.2.1 slice30.2.2.2.2.2.1 slice31.2.2.2.2.2.1 slice32.2.2.2.2.2.1 slice33.2.2.2.2.2.1 slice34.2.2.2.2.2.1 slice40.2.2.2.2.2.1 slice41.2.2.2.2.2.1 slice42.2.2.2.2.2.1 slice43.2.2.2.2.2.1 slice44.2.2.2.2.2.1

theorem S9 : (∑ x ∈ R, if Pt x then 0 else FT x 9) =
    (117 + 65 + 32 + 21 + 63) + (56 + 23 + 10 + 8 + 28) + (24 + 13 + 0 + 0 + 8) + (22 + 12 + 0 + 0 + 8) + (54 + 38 + 8 + 4 + 2) :=
  sumR25 (fun x => if Pt x then 0 else FT x 9) 117 65 32 21 63 56 23 10 8 28 24 13 0 0 8 22 12 0 0 8 54 38 8 4 2
    slice00.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.1

theorem S10 : (∑ x ∈ R, if Pt x then 0 else FT x 10) =
    (132 + 73 + 35 + 23 + 84) + (61 + 25 + 11 + 9 + 36) + (26 + 14 + 0 + 0 + 8) + (24 + 13 + 0 + 0 + 8) + (72 + 50 + 8 + 4 + 6) :=
  sumR25 (fun x => if Pt x then 0 else FT x 10) 132 73 35 23 84 61 25 11 9 36 26 14 0 0 8 24 13 0 0 8 72 50 8 4 6
    slice00.2.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.2.1

theorem S11 : (∑ x ∈ R, if Pt x then 0 else FT x 11) =
    (147 + 81 + 38 + 25 + 107) + (66 + 27 + 12 + 10 + 45) + (28 + 15 + 0 + 0 + 8) + (26 + 14 + 0 + 0 + 8) + (92 + 63 + 8 + 4 + 10) :=
  sumR25 (fun x => if Pt x then 0 else FT x 11) 147 81 38 25 107 66 27 12 10 45 28 15 0 0 8 26 14 0 0 8 92 63 8 4 10
    slice00.2.2.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.2.2.1

theorem S12 : (∑ x ∈ R, if Pt x then 0 else FT x 12) =
    (162 + 89 + 41 + 27 + 132) + (71 + 29 + 13 + 11 + 55) + (30 + 16 + 0 + 0 + 8) + (28 + 15 + 0 + 0 + 8) + (114 + 77 + 8 + 4 + 14) :=
  sumR25 (fun x => if Pt x then 0 else FT x 12) 162 89 41 27 132 71 29 13 11 55 30 16 0 0 8 28 15 0 0 8 114 77 8 4 14
    slice00.2.2.2.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.2.2.2.1

theorem Sq2 : (∑ x ∈ R, if Pt x then 0 else q2 x) =
    (0 + 0 + 0 + 0 + 2) + (0 + 0 + 0 + 0 + 1) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (2 + 1 + 0 + 0 + 0) :=
  sumR25 (fun x => if Pt x then 0 else q2 x) 0 0 0 0 2 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 2 1 0 0 0
    slice00.2.2.2.2.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.2.2.2.2.1

theorem Sq1 : (∑ x ∈ R, if Pt x then 0 else q1 x) =
    (30 + 16 + 6 + 4 + 50) + (10 + 4 + 2 + 2 + 20) + (4 + 2 + 0 + 0 + 0) + (4 + 2 + 0 + 0 + 0) + (44 + 28 + 0 + 0 + 8) :=
  sumR25 (fun x => if Pt x then 0 else q1 x) 30 16 6 4 50 10 4 2 2 20 4 2 0 0 0 4 2 0 0 0 44 28 0 0 8
    slice00.2.2.2.2.2.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.2.2.2.2.2.1

theorem Sq0 : (∑ x ∈ R, if Pt x then 0 else q0 x) =
    (236 + 140 + 74 + 54 + 428) + (116 + 50 + 24 + 22 + 206) + (56 + 30 + 0 + 0 + 16) + (56 + 30 + 0 + 0 + 16) + (412 + 234 + 16 + 8 + 8) :=
  sumR25 (fun x => if Pt x then 0 else q0 x) 236 140 74 54 428 116 50 24 22 206 56 30 0 0 16 56 30 0 0 16 412 234 16 8 8
    slice00.2.2.2.2.2.2.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Sr1 : (∑ x ∈ R, if Pt x then 0 else r1 x) =
    (0 + 0 + 0 + 0 + 46) + (0 + 0 + 0 + 0 + 23) + (0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0) + (46 + 23 + 0 + 0 + 0) :=
  sumR25 (fun x => if Pt x then 0 else r1 x) 0 0 0 0 46 0 0 0 0 23 0 0 0 0 0 0 0 0 0 0 46 23 0 0 0
    slice00.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice01.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice02.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice03.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice04.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice10.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice11.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice12.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice13.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice14.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice20.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice21.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice22.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice23.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice24.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice30.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice31.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice32.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice33.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice34.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice40.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice41.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice42.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice43.2.2.2.2.2.2.2.2.2.2.2.2.2.1 slice44.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Sr0 : (∑ x ∈ R, if Pt x then 0 else r0 x) =
    (272 + 154 + 64 + 48 + 500) + (94 + 40 + 22 + 24 + 204) + (44 + 22 + 0 + 0 + 0) + (48 + 24 + 0 + 0 + 0) + (448 + 284 + 0 + 0 + 76) :=
  sumR25 (fun x => if Pt x then 0 else r0 x) 272 154 64 48 500 94 40 22 24 204 44 22 0 0 0 48 24 0 0 0 448 284 0 0 76
    slice00.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice01.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice02.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice03.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice04.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice10.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice11.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice12.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice13.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice14.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice20.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice21.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice22.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice23.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice24.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice30.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice31.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice32.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice33.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice34.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice40.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice41.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice42.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice43.2.2.2.2.2.2.2.2.2.2.2.2.2.2 slice44.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- From the six pointwise identities to the identity between the sums, for any finite set. -/
theorem sum_lin {α : Type} (s : Finset α) (f r1' r0' q2' q1' q0' : α → ℕ) (N : ℕ)
    (hpt : ∀ x ∈ s, 2 * f x + r1' x * N + r0' x = q2' x * (N * N) + q1' x * N + q0' x) :
    2 * ∑ x ∈ s, f x + (∑ x ∈ s, r1' x) * N + ∑ x ∈ s, r0' x =
      (∑ x ∈ s, q2' x) * (N * N) + (∑ x ∈ s, q1' x) * N + ∑ x ∈ s, q0' x := by
  have key := sum_congr rfl hpt
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at key
  exact key

theorem bd_small (N S : ℕ) (hS : (∑ x ∈ R, if Pt x then 0 else FT x N) = S) : #(Bd N) = S :=
  (bad_card N).trans hS

/-- Twice the number of bad count vectors of sum `N`, for `N ≥ 8`. -/
theorem bd_eq (N : ℕ) (hN : 8 ≤ N) :
    2 * #(Bd N) + 138 * N + 2368 = 6 * (N * N) + 236 * N + 2232 := by
  obtain h | h | h | h | h | h : N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ 13 ≤ N := by omega
  · have h' := bd_small 8 _ S8
    rw [← h] at h'
    have hNN : N * N = 64 := by
      subst h
      norm_num
    omega
  · have h' := bd_small 9 _ S9
    rw [← h] at h'
    have hNN : N * N = 81 := by
      subst h
      norm_num
    omega
  · have h' := bd_small 10 _ S10
    rw [← h] at h'
    have hNN : N * N = 100 := by
      subst h
      norm_num
    omega
  · have h' := bd_small 11 _ S11
    rw [← h] at h'
    have hNN : N * N = 121 := by
      subst h
      norm_num
    omega
  · have h' := bd_small 12 _ S12
    rw [← h] at h'
    have hNN : N * N = 144 := by
      subst h
      norm_num
    omega
  · have hpt : ∀ x ∈ R, 2 * (if Pt x then 0 else FT x N) + (if Pt x then 0 else r1 x) * N +
        (if Pt x then 0 else r0 x) = (if Pt x then 0 else q2 x) * (N * N) +
        (if Pt x then 0 else q1 x) * N + (if Pt x then 0 else q0 x) := by
      intro x hx
      split_ifs with hP
      · omega
      · exact lin x hx hP N h
    have key := sum_lin R (fun x => if Pt x then 0 else FT x N) (fun x => if Pt x then 0 else r1 x)
      (fun x => if Pt x then 0 else r0 x) (fun x => if Pt x then 0 else q2 x)
      (fun x => if Pt x then 0 else q1 x) (fun x => if Pt x then 0 else q0 x) N hpt
    rw [Sq2, Sq1, Sq0, Sr1, Sr0] at key
    have hbc := bad_card N
    omega

/-- A value of the sequence from the number of bad count vectors of that sum. -/
theorem a_small (N C S : ℕ) (hC : (N + 5).choose 5 = C)
    (hS : (∑ x ∈ R, if Pt x then 0 else FT x N) = S) (n : ℕ) (hn : n + 3 = N) : a n + S = C := by
  subst hn
  have h1 := a_eq n
  have h2 := T_add_Bd (n + 3)
  have h3 := bd_small (n + 3) S hS
  omega

theorem av1 : (a 1 : ℤ) = 3 := by
  have hC : (4 + 5).choose 5 = 126 := by
    have hc := choose5 4
    omega
  have h := a_small 4 126 _ hC S4 1 rfl
  clear hC
  have h5 : a 1 = 3 :=
    Nat.add_right_cancel (h.trans (show (126 : ℕ) = 3 + ((34 + 20 + 10 + 4 + 1) + (20 + 10 + 4 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0)) by norm_num))
  exact_mod_cast h5

theorem av2 : (a 2 : ℤ) = 24 := by
  have hC : (5 + 5).choose 5 = 252 := by
    have hc := choose5 5
    omega
  have h := a_small 5 252 _ hC S5 2 rfl
  clear hC
  have h5 : a 2 = 24 :=
    Nat.add_right_cancel (h.trans (show (252 : ℕ) = 24 + ((54 + 31 + 19 + 8 + 5) + (31 + 17 + 9 + 4 + 1) + (15 + 10 + 4 + 1 + 0) + (9 + 4 + 1 + 0 + 0) + (4 + 1 + 0 + 0 + 0)) by norm_num))
  exact_mod_cast h5

theorem av3 : (a 3 : ℤ) = 130 := by
  have hC : (6 + 5).choose 5 = 462 := by
    have hc := choose5 6
    omega
  have h := a_small 6 462 _ hC S6 3 rfl
  clear hC
  have h5 : a 3 = 130 :=
    Nat.add_right_cancel (h.trans (show (462 : ℕ) = 130 + ((71 + 42 + 23 + 14 + 13) + (39 + 19 + 10 + 8 + 5) + (20 + 13 + 5 + 4 + 1) + (15 + 10 + 4 + 1 + 0) + (10 + 5 + 0 + 0 + 0)) by norm_num))
  exact_mod_cast h5

theorem av4 : (a 4 : ℤ) = 364 := by
  have hC : (7 + 5).choose 5 = 792 := by
    have hc := choose5 7
    omega
  have h := a_small 7 792 _ hC S7 4 rfl
  clear hC
  have h5 : a 4 = 364 :=
    Nat.add_right_cancel (h.trans (show (792 : ℕ) = 364 + ((87 + 49 + 27 + 17 + 27) + (47 + 20 + 9 + 8 + 13) + (20 + 11 + 1 + 3 + 5) + (20 + 13 + 5 + 4 + 1) + (23 + 15 + 3 + 0 + 0)) by norm_num))
  exact_mod_cast h5

/-- The closed form for `n ≥ 5`. -/
theorem a_closedZ (n : ℕ) (hn : 5 ≤ n) :
    120 * (a n : ℤ) =
      (n : ℤ) ^ 5 + 30 * (n : ℤ) ^ 4 + 355 * (n : ℤ) ^ 3 + 1710 * (n : ℤ) ^ 2 - 2096 * (n : ℤ) - 6000 := by
  have h1 := a_eq n
  have h2 := T_add_Bd (n + 3)
  have h3 := bd_eq (n + 3) (by omega)
  have h4 := choose5 (n + 3)
  have h1z : (a n : ℤ) = ((#(T (n + 3)) : ℕ) : ℤ) := by exact_mod_cast h1
  have h2z : ((#(T (n + 3)) : ℕ) : ℤ) + ((#(Bd (n + 3)) : ℕ) : ℤ) =
      (((n + 3 + 5).choose 5 : ℕ) : ℤ) := by exact_mod_cast h2
  have h3z : 2 * ((#(Bd (n + 3)) : ℕ) : ℤ) + 138 * ((n : ℤ) + 3) + 2368 =
      6 * (((n : ℤ) + 3) * ((n : ℤ) + 3)) + 236 * ((n : ℤ) + 3) + 2232 := by exact_mod_cast h3
  have h4z : 120 * (((n + 3 + 5).choose 5 : ℕ) : ℤ) =
      ((n : ℤ) + 3 + 1) * ((n : ℤ) + 3 + 2) * ((n : ℤ) + 3 + 3) * ((n : ℤ) + 3 + 4) * ((n : ℤ) + 3 + 5) := by exact_mod_cast h4
  linear_combination 120 * h1z + 120 * h2z + h4z - 60 * h3z

theorem av5 : (a 5 : ℤ) = 771 := by
  have := a_closedZ 5 (by norm_num)
  push_cast at this
  linarith

theorem av6 : (a 6 : ℤ) = 1386 := by
  have := a_closedZ 6 (by norm_num)
  push_cast at this
  linarith

theorem av7 : (a 7 : ℤ) = 2281 := by
  have := a_closedZ 7 (by norm_num)
  push_cast at this
  linarith

theorem av8 : (a 8 : ℤ) = 3534 := by
  have := a_closedZ 8 (by norm_num)
  push_cast at this
  linarith

theorem av9 : (a 9 : ℤ) = 5236 := by
  have := a_closedZ 9 (by norm_num)
  push_cast at this
  linarith

theorem av10 : (a 10 : ℤ) = 7492 := by
  have := a_closedZ 10 (by norm_num)
  push_cast at this
  linarith

theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 15 * (a (n - 2) : ℤ) + 20 * (a (n - 3) : ℤ) - 15 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - (a (n - 6) : ℤ) := by
  have h0 := a_closedZ n (by omega)
  have h1 := a_closedZ (n - 1) (by omega)
  have h2 := a_closedZ (n - 2) (by omega)
  have h3 := a_closedZ (n - 3) (by omega)
  have h4 := a_closedZ (n - 4) (by omega)
  have h5 := a_closedZ (n - 5) (by omega)
  have h6 := a_closedZ (n - 6) (by omega)
  push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega] at h1 h2 h3 h4 h5 h6
  linarith

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 6 : PowerSeries ℤ) =
      X * (3 + 6 * X + 31 * X ^ 2 - 116 * X ^ 3 + 102 * X ^ 4 - 38 * X ^ 5 + 59 * X ^ 6 - 78 * X ^ 7 + 38 * X ^ 8 - 6 * X ^ 9) := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
    with hA
  have hl : A * ((1 : PowerSeries ℤ) - X) ^ 6 =
      A - C (6 : ℤ) * (A * X ^ 1) + C (15 : ℤ) * (A * X ^ 2) - C (20 : ℤ) * (A * X ^ 3) + C (15 : ℤ) * (A * X ^ 4) - C (6 : ℤ) * (A * X ^ 5) + A * X ^ 6 := by
    simp only [map_ofNat]
    ring
  have hrhs : (X : PowerSeries ℤ) * (3 + 6 * X + 31 * X ^ 2 - 116 * X ^ 3 + 102 * X ^ 4 - 38 * X ^ 5 + 59 * X ^ 6 - 78 * X ^ 7 + 38 * X ^ 8 - 6 * X ^ 9) =
      C (3 : ℤ) * X ^ 1 + C (6 : ℤ) * X ^ 2 + C (31 : ℤ) * X ^ 3 - C (116 : ℤ) * X ^ 4 + C (102 : ℤ) * X ^ 5 - C (38 : ℤ) * X ^ 6 + C (59 : ℤ) * X ^ 7 - C (78 : ℤ) * X ^ 8 + C (38 : ℤ) * X ^ 9 - C (6 : ℤ) * X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [hl, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp
  · norm_num [av1]
  · norm_num [av1, av2]
  · norm_num [av1, av2, av3]
  · norm_num [av1, av2, av3, av4]
  · norm_num [av1, av2, av3, av4, av5]
  · norm_num [av1, av2, av3, av4, av5, av6]
  · norm_num [av1, av2, av3, av4, av5, av6, av7]
  · norm_num [av2, av3, av4, av5, av6, av7, av8]
  · norm_num [av3, av4, av5, av6, av7, av8, av9]
  · norm_num [av4, av5, av6, av7, av8, av9, av10]
  · simp only [show ¬ (j + 11 = 0) by omega, show 1 ≤ j + 11 by omega, show 2 ≤ j + 11 by omega,
      show 3 ≤ j + 11 by omega, show 4 ≤ j + 11 by omega, show 5 ≤ j + 11 by omega,
      show 6 ≤ j + 11 by omega, show j + 11 - 1 = j + 10 by omega,
      show j + 11 - 2 = j + 9 by omega, show j + 11 - 3 = j + 8 by omega,
      show j + 11 - 4 = j + 7 by omega, show j + 11 - 5 = j + 6 by omega,
      show j + 11 - 6 = j + 5 by omega, show ¬ (j + 10 = 0) by omega,
      show ¬ (j + 9 = 0) by omega, show ¬ (j + 8 = 0) by omega,
      show ¬ (j + 7 = 0) by omega, show ¬ (j + 6 = 0) by omega,
      show ¬ (j + 5 = 0) by omega, show ¬ (j + 11 = 1) by omega,
      show ¬ (j + 11 = 2) by omega, show ¬ (j + 11 = 3) by omega,
      show ¬ (j + 11 = 4) by omega, show ¬ (j + 11 = 5) by omega,
      show ¬ (j + 11 = 6) by omega, show ¬ (j + 11 = 7) by omega,
      show ¬ (j + 11 = 8) by omega, show ¬ (j + 11 = 9) by omega,
      show ¬ (j + 11 = 10) by omega, if_true, if_false]
    have h0 := a_closedZ (j + 11) (by omega)
    have h1 := a_closedZ (j + 10) (by omega)
    have h2 := a_closedZ (j + 9) (by omega)
    have h3 := a_closedZ (j + 8) (by omega)
    have h4 := a_closedZ (j + 7) (by omega)
    have h5 := a_closedZ (j + 6) (by omega)
    have h6 := a_closedZ (j + 5) (by omega)
    push_cast at h0 h1 h2 h3 h4 h5 h6
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a183900.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
