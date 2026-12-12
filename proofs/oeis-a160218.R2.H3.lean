import OMAReductions.R_oeis_a160218_R2

/-!
# Freshness and the two starting positions of A160256

Source: https://oeis.org/A160218
Credit: @tyagishubham177

A multiple of the penultimate value larger than the whole prefix sum
witnesses nonemptiness at every step. All earlier lookups agree with
the corresponding lookups in any longer prefix.
-/

open OMA.S_oeis_a160218

namespace A160218Prefixes

lemma bound_entry (l : List ℕ) (m : ℕ) (h : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

lemma valid (x y : ℕ) (l : List ℕ) (hy : 1 ≤ y) :
    1 ≤ OMA.S_oeis_a160218.next (x :: y :: l) ∧
    OMA.S_oeis_a160218.next (x :: y :: l) ∉ (x :: y :: l) := by
  let L := x :: y :: l
  let s := {m : ℕ | 1 ≤ m ∧ m ∉ L ∧ y ∣ m * x}
  have hs : s.Nonempty := by
    let z := L.sum + 1
    have hle : z ≤ y * z := by
      simpa only [one_mul] using Nat.mul_le_mul_right z hy
    have hlarge : L.sum < y * z := hle
    refine ⟨y * z, by omega, ?_, ⟨z * x, mul_assoc y z x⟩⟩
    intro hm
    exact (not_le_of_gt hlarge) (bound_entry L (y * z) hm)
  have hm : 1 ≤ sInf s ∧ sInf s ∉ L ∧ y ∣ sInf s * x := Nat.sInf_mem hs
  exact ⟨hm.1, hm.2.1⟩

lemma shape (n : ℕ) : ∃ x y : ℕ, ∃ l : List ℕ,
    terms n = x :: y :: l ∧ 1 ≤ x ∧ 1 ≤ y ∧ (terms n).Nodup := by
  induction n with
  | zero => exact ⟨2, 1, [], rfl, by decide, by decide, by change [2, 1].Nodup; decide⟩
  | succ n ih =>
    obtain ⟨x, y, l, h, hx, hy, hd⟩ := ih
    obtain ⟨hp, hf⟩ := valid x y l hy
    rw [h] at hd
    rw [terms, h]
    exact ⟨_, x, y :: l, rfl, hp, hx, List.nodup_cons.mpr ⟨hf, hd⟩⟩

lemma len (n : ℕ) : (terms n).reverse.length = n + 2 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terms, List.length_cons, ih] <;> omega

lemma lookup {i n : ℕ} (h : i ≤ n) :
    (terms n).reverse.getD (i - 1) 0 = b i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases he : i = n + 1
    · subst i
      rfl
    rw [terms, List.reverse_cons, List.getD_append (terms n).reverse _ 0 (i - 1)
      (by rw [len]; omega)]
    exact ih (by omega)

lemma fresh (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : b i ≠ b j := by
  intro he
  obtain ⟨_, _, _, _, _, _, hd⟩ := shape j
  have hrev := List.nodup_reverse.mpr hd
  have h₁ : i - 1 < (terms j).reverse.length := by rw [len]; omega
  have h₂ : j - 1 < (terms j).reverse.length := by rw [len]; omega
  have heq := (lookup (le_of_lt hij)).trans (he.trans (lookup (le_refl j)).symm)
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at heq
  have := hrev.getElem_inj_iff.mp heq
  omega

lemma fourth : b 4 = 4 := by
  have h3 : OMA.S_oeis_a160218.next [2, 1] = 3 := by
    unfold OMA.S_oeis_a160218.next
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · change 1 ≤ (3 : ℕ) ∧ 3 ∉ ([2, 1] : List ℕ) ∧ (1 : ℕ) ∣ 3 * 2
      decide
    intro m hm
    have hpos := hm.1
    have hnot := hm.2.1
    simp at hnot
    omega
  change OMA.S_oeis_a160218.next (OMA.S_oeis_a160218.next [2, 1] :: [2, 1]) = 4
  rw [h3]
  unfold OMA.S_oeis_a160218.next
  apply IsLeast.csInf_eq
  refine ⟨?_, ?_⟩
  · change 1 ≤ (4 : ℕ) ∧ 4 ∉ ([3, 2, 1] : List ℕ) ∧ (2 : ℕ) ∣ 4 * 3
    decide
  intro m hm
  have hpos := hm.1
  have hnot := hm.2.1
  simp at hnot
  omega

end A160218Prefixes

theorem OMA.solution : OMA.R_oeis_a160218_R2.H3 := by
  exact ⟨rfl, A160218Prefixes.fourth, A160218Prefixes.fresh⟩
