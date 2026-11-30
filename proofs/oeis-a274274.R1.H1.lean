import OMAReductions.R_oeis_a274274_R1
import Mathlib

/-!
Up to 200 every representation uses x ≤ 5 and y, z ≤ 14, so each of the five clauses becomes a
finite Boolean search. The kernel evaluates the conjunction of all clauses for n = 0, ..., 200,
and the Boolean searches are translated back into the counting function and the predicate rep.
-/

namespace A274274Bounded

open OMA.S_oeis_a274274

private def pa (n : ℕ) : Bool :=
  (List.range 6).any fun x => (List.range 15).any fun y => (List.range 15).any fun z =>
    (x ^ 3 + y ^ 2 + z ^ 2 == n) && decide (y ≤ z)

private def pr (c n : ℕ) : Bool :=
  (List.range 6).any fun x => (List.range 15).any fun y => (List.range 15).any fun z =>
    x ^ 3 + y ^ 2 + c * z ^ 2 == n

private def isForm (n : ℕ) : Bool :=
  (List.range 8).any fun k => (n % 2 ^ k == 0) && ((n / 2 ^ k) % 4 == 1)

private theorem pa_spec {n : ℕ} (h : pa n = true) : 0 < a n := by
  simp only [pa, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨x, -, y, -, z, -, h, hyz⟩ := h
  unfold a
  refine Finset.card_pos.mpr ⟨(x, y, z), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, ?_, ?_⟩, h, hyz⟩
  · have := Nat.le_self_pow (by omega : 3 ≠ 0) x
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) y
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) z
    omega

private theorem pr_spec {c n : ℕ} (h : pr c n = true) : rep c n := by
  simp only [pr, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨x, -, y, -, z, -, h⟩ := h
  exact ⟨x, y, z, h⟩

private theorem form_spec (n k m : ℕ) (he : n = 2 ^ k * (4 * m + 1)) (hn : n ≤ 200) :
    isForm n = true := by
  have hk : k < 8 := by
    by_contra hk
    have h1 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ k ≤ 2 ^ k * (4 * m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  simp only [isForm, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  refine ⟨k, hk, ?_, ?_⟩
  · rw [he, Nat.mul_mod_right]
  · rw [he, Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num))]
    omega

private def chkN (n : ℕ) : Bool :=
  (pa n || (decide (2 ≤ n) && pa (n - 2))) &&
  (pa n || (decide (6 ≤ n) && pa (n - 6))) &&
  (!isForm n || pa n) &&
  (pr 3 n || (decide (3 ≤ n) && pr 3 (n - 3))) &&
  [4, 5, 11, 12].all fun d => pr 2 n || (decide (d ≤ n) && pr 2 (n - d))

private theorem all_ok : (List.range 201).all chkN = true := by decide +kernel

end A274274Bounded

open A274274Bounded OMA.S_oeis_a274274 in
theorem OMA.solution : OMA.R_oeis_a274274_R1.H1 := by
  intro n hn
  have h := List.all_eq_true.mp all_ok n (List.mem_range.mpr (by omega))
  simp only [chkN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases h1 with h | ⟨hle, h⟩
    · exact Or.inl (pa_spec h)
    · exact Or.inr ⟨hle, pa_spec h⟩
  · rcases h2 with h | ⟨hle, h⟩
    · exact Or.inl (pa_spec h)
    · exact Or.inr ⟨hle, pa_spec h⟩
  · intro k m he _ _ _ _
    rcases h3 with h | h
    · rw [form_spec n k m he hn] at h
      exact Bool.noConfusion h
    · exact pa_spec h
  · rcases h4 with h | ⟨hle, h⟩
    · exact Or.inl (pr_spec h)
    · exact Or.inr ⟨hle, pr_spec h⟩
  · intro d hd
    rcases h5 d (by simpa using hd) with h | ⟨hle, h⟩
    · exact Or.inl (pr_spec h)
    · exact Or.inr ⟨hle, pr_spec h⟩
