import OMAReductions.R_oeis_a379399_R1

/-! 455 has exactly four representations as a sum of at most nine positive cubes:
`125 + 5 * 64 + 8 + 1 + 1`, `3 * 125 + 64 + 8 + 8`, `343 + 4 * 27 + 4 * 1`, `343 + 64 + 6 * 8`. -/

namespace OMA.A379399

/-- A positive cube that is a part of a multiset with sum 455 is one of seven values. -/
lemma cube_small {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) (hsum : s.sum = 455)
    (hcube : ∀ x ∈ s, ∃ k : ℕ, x = k ^ 3) {x : ℕ} (hx : x ∈ s) :
    x = 1 ∨ x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 216 ∨ x = 343 := by
  obtain ⟨k, rfl⟩ := hcube x hx
  have hle : k ^ 3 ≤ s.sum := Multiset.le_sum_of_mem hx
  rw [hsum] at hle
  have h0 : 0 < k ^ 3 := hpos _ hx
  have hk8 : k < 8 := by
    by_contra h
    have h8 : 8 ≤ k := by omega
    have h512 : 8 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left h8 3
    exact absurd (le_trans h512 hle) (by norm_num)
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · norm_num at h0
    · exact h
  interval_cases k <;> norm_num

lemma cube_of_small {x : ℕ}
    (h : x = 1 ∨ x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 216 ∨ x = 343) : ∃ k : ℕ, x = k ^ 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩,
    ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩]

/-- Two multisets over the seven cubes with the same seven counts are equal. -/
lemma eq_of_counts (s t : Multiset ℕ)
    (hs : ∀ x ∈ s, x = 1 ∨ x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 216 ∨ x = 343)
    (ht : ∀ x ∈ t, x = 1 ∨ x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 216 ∨ x = 343)
    (h1 : s.count 1 = t.count 1) (h8 : s.count 8 = t.count 8) (h27 : s.count 27 = t.count 27)
    (h64 : s.count 64 = t.count 64) (h125 : s.count 125 = t.count 125)
    (h216 : s.count 216 = t.count 216) (h343 : s.count 343 = t.count 343) : s = t := by
  refine Multiset.ext' (fun a => ?_)
  by_cases ha : a = 1 ∨ a = 8 ∨ a = 27 ∨ a = 64 ∨ a = 125 ∨ a = 216 ∨ a = 343
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Multiset.count_eq_zero.mpr (fun h => ha (hs a h)),
      Multiset.count_eq_zero.mpr (fun h => ha (ht a h))]

/-- The finite search: the only count vectors with weighted sum 455 and at most nine parts. -/
lemma arith : ∀ c343 < 2, ∀ c216 < 3, ∀ c125 < 4, ∀ c64 < 8, ∀ c27 < 10, ∀ c8 < 10, ∀ c1 < 10,
    c1 + c8 * 8 + c27 * 27 + c64 * 64 + c125 * 125 + c216 * 216 + c343 * 343 = 455 →
    c1 + c8 + c27 + c64 + c125 + c216 + c343 ≤ 9 →
    (c1 = 2 ∧ c8 = 1 ∧ c27 = 0 ∧ c64 = 5 ∧ c125 = 1 ∧ c216 = 0 ∧ c343 = 0) ∨
    (c1 = 0 ∧ c8 = 2 ∧ c27 = 0 ∧ c64 = 1 ∧ c125 = 3 ∧ c216 = 0 ∧ c343 = 0) ∨
    (c1 = 4 ∧ c8 = 0 ∧ c27 = 4 ∧ c64 = 0 ∧ c125 = 0 ∧ c216 = 0 ∧ c343 = 1) ∨
    (c1 = 0 ∧ c8 = 6 ∧ c27 = 0 ∧ c64 = 1 ∧ c125 = 0 ∧ c216 = 0 ∧ c343 = 1) := by
  decide +kernel

/-- A multiset of at most nine positive cubes with sum 455 is one of four. -/
lemma key (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x) (hsum : s.sum = 455) (hcard : s.card ≤ 9)
    (hcube : ∀ x ∈ s, ∃ k : ℕ, x = k ^ 3) :
    s = {125, 64, 64, 64, 64, 64, 8, 1, 1} ∨ s = {125, 125, 125, 64, 8, 8} ∨
    s = {343, 27, 27, 27, 27, 1, 1, 1, 1} ∨ s = {343, 64, 8, 8, 8, 8, 8, 8} := by
  have hV : ∀ x ∈ s, x = 1 ∨ x = 8 ∨ x = 27 ∨ x = 64 ∨ x = 125 ∨ x = 216 ∨ x = 343 :=
    fun x hx => cube_small hpos hsum hcube hx
  have hsub : s.toFinset ⊆ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ) := by
    intro x hx
    have h := hV x (Multiset.mem_toFinset.mp hx)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact h
  have e1 : s.sum = ∑ i ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ), s.count i • i :=
    Finset.sum_multiset_count_of_subset s _ hsub
  have e2 : ∑ i ∈ ({1, 8, 27, 64, 125, 216, 343} : Finset ℕ), s.count i = s.card := by
    rw [← Multiset.toFinset_sum_count_eq s]
    exact (Finset.sum_subset hsub (fun x _ hx =>
      Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h)))).symm
  rw [Finset.sum_insert (show (1 : ℕ) ∉ ({8, 27, 64, 125, 216, 343} : Finset ℕ) by decide),
    Finset.sum_insert (show (8 : ℕ) ∉ ({27, 64, 125, 216, 343} : Finset ℕ) by decide),
    Finset.sum_insert (show (27 : ℕ) ∉ ({64, 125, 216, 343} : Finset ℕ) by decide),
    Finset.sum_insert (show (64 : ℕ) ∉ ({125, 216, 343} : Finset ℕ) by decide),
    Finset.sum_insert (show (125 : ℕ) ∉ ({216, 343} : Finset ℕ) by decide),
    Finset.sum_insert (show (216 : ℕ) ∉ ({343} : Finset ℕ) by decide),
    Finset.sum_singleton] at e1 e2
  simp only [smul_eq_mul] at e1
  have hT := arith (s.count 343) (by omega) (s.count 216) (by omega) (s.count 125) (by omega)
    (s.count 64) (by omega) (s.count 27) (by omega) (s.count 8) (by omega) (s.count 1) (by omega)
    (by omega) (by omega)
  rcases hT with ⟨a1, a8, a27, a64, a125, a216, a343⟩ | ⟨a1, a8, a27, a64, a125, a216, a343⟩ |
    ⟨a1, a8, a27, a64, a125, a216, a343⟩ | ⟨a1, a8, a27, a64, a125, a216, a343⟩
  · refine Or.inl (eq_of_counts s _ hV ?_ (a1.trans (by decide)) (a8.trans (by decide))
      (a27.trans (by decide)) (a64.trans (by decide)) (a125.trans (by decide))
      (a216.trans (by decide)) (a343.trans (by decide)))
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    omega
  · refine Or.inr (Or.inl (eq_of_counts s _ hV ?_ (a1.trans (by decide)) (a8.trans (by decide))
      (a27.trans (by decide)) (a64.trans (by decide)) (a125.trans (by decide))
      (a216.trans (by decide)) (a343.trans (by decide))))
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    omega
  · refine Or.inr (Or.inr (Or.inl (eq_of_counts s _ hV ?_ (a1.trans (by decide))
      (a8.trans (by decide)) (a27.trans (by decide)) (a64.trans (by decide))
      (a125.trans (by decide)) (a216.trans (by decide)) (a343.trans (by decide)))))
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    omega
  · refine Or.inr (Or.inr (Or.inr (eq_of_counts s _ hV ?_ (a1.trans (by decide))
      (a8.trans (by decide)) (a27.trans (by decide)) (a64.trans (by decide))
      (a125.trans (by decide)) (a216.trans (by decide)) (a343.trans (by decide)))))
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    omega

def p1 : Nat.Partition 455 where
  parts := {125, 64, 64, 64, 64, 64, 8, 1, 1}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := by decide

def p2 : Nat.Partition 455 where
  parts := {125, 125, 125, 64, 8, 8}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := by decide

def p3 : Nat.Partition 455 where
  parts := {343, 27, 27, 27, 27, 1, 1, 1, 1}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := by decide

def p4 : Nat.Partition 455 where
  parts := {343, 64, 8, 8, 8, 8, 8, 8}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := by decide

lemma set_eq :
    {π : Nat.Partition 455 | π.parts.card ≤ 9 ∧ ∀ x ∈ π.parts, ∃ k : ℕ, x = k ^ 3} =
      (({p1, p2, p3, p4} : Finset (Nat.Partition 455)) : Set (Nat.Partition 455)) := by
  ext π
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hk⟩
    rcases key π.parts (fun x hx => π.parts_pos hx) π.parts_sum hc hk with h | h | h | h
    · exact Or.inl (Nat.Partition.ext h)
    · exact Or.inr (Or.inl (Nat.Partition.ext h))
    · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Nat.Partition.ext h)))
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨by decide, fun x hx => cube_of_small ?_⟩
      simp only [p1, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      omega
    · refine ⟨by decide, fun x hx => cube_of_small ?_⟩
      simp only [p2, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      omega
    · refine ⟨by decide, fun x hx => cube_of_small ?_⟩
      simp only [p3, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      omega
    · refine ⟨by decide, fun x hx => cube_of_small ?_⟩
      simp only [p4, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      omega

lemma card_four : ({p1, p2, p3, p4} : Finset (Nat.Partition 455)).card = 4 := by decide

end OMA.A379399

theorem OMA.solution : OMA.R_oeis_a379399_R1.H1 := by
  show OMA.S_oeis_a379399.ways 455 = 4
  exact (congrArg Set.ncard OMA.A379399.set_eq).trans
    ((Set.ncard_coe_finset _).trans OMA.A379399.card_four)
