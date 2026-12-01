import OMAStatements.S_arxiv_2503_19696

/-!
An independent formal proof of the known Fibonacci–Beatty splitting theorem.
Two scalar floor-composition identities and Mathlib's Rayleigh partition
are transported through a strictly increasing Fibonacci-weighted map.

Known result: Barcena-Petisco, Martinez, Merino, Montoya, Vera-Lopez,
Fibonacci-like partitions and their associated piecewise-defined permutations,
arXiv:2503.19696, Theorem 2.3 (preprint version checked).
Formal statement: @marcusbuffett, PR #86492.
Rayleigh/Beatty partition ingredient: Jason Yuen, Mathlib (Apache-2.0).
-/


open scoped goldenRatio symmDiff
open Real OMA.S_arxiv_2503_19696

namespace WythoffSplit
noncomputable section

lemma fractional_bounds {n : ℤ} (hn : 0 < n) :
    0 < (n : ℝ) * φ - lower n ∧ (n : ℝ) * φ - lower n < 1 := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hi := (goldenRatio_irrational.intCast_mul hn0).ne_int (lower n)
  have hle : (lower n : ℝ) ≤ (n : ℝ) * φ := Int.floor_le _
  have hlt : (n : ℝ) * φ < (lower n : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · exact sub_pos.mpr (hle.lt_of_ne (fun h => hi h.symm))
  · linarith

lemma lower_lower {n : ℤ} (hn : 0 < n) : lower (lower n) = lower n + n - 1 := by
  have hf := fractional_bounds hn
  have hp : 0 < φ - 1 := by linarith [one_lt_goldenRatio]
  have hq : φ - 1 < 1 := by linarith [goldenRatio_lt_two]
  have hprod0 := mul_pos hp hf.1
  have hprod1 : (φ - 1) * ((n : ℝ) * φ - lower n) < 1 :=
    (mul_lt_mul_of_pos_left hf.2 hp).trans (by linarith)
  have hphi : (φ - 1) * φ = 1 := by nlinarith [goldenRatio_sq]
  have hid : (lower n : ℝ) * φ = (lower n : ℝ) + n -
      (φ - 1) * ((n : ℝ) * φ - lower n) := by
    linear_combination (n : ℝ) * hphi
  change ⌊(lower n : ℝ) * φ⌋ = lower n + n - 1
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

lemma lower_upper {n : ℤ} (hn : 0 < n) : lower (lower n + n) = 2 * lower n + n := by
  have hf := fractional_bounds hn
  have hp : 0 < 2 - φ := by linarith [goldenRatio_lt_two]
  have hq : 2 - φ < 1 := by linarith [one_lt_goldenRatio]
  have hprod0 := mul_pos hp hf.1
  have hprod1 : (2 - φ) * ((n : ℝ) * φ - lower n) < 1 :=
    (mul_lt_mul_of_pos_left hf.2 hp).trans (by linarith)
  have hphi : (φ - 1) * φ = 1 := by nlinarith [goldenRatio_sq]
  have hid : ((lower n : ℝ) + n) * φ = 2 * lower n + n +
      (2 - φ) * ((n : ℝ) * φ - lower n) := by
    linear_combination (n : ℝ) * hphi
  change ⌊((lower n + n : ℤ) : ℝ) * φ⌋ = 2 * lower n + n
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

lemma lower_strict : StrictMono lower := by
  intro n m hnm
  have hnm1 : n + 1 ≤ m := by omega
  have hc : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm1
  have hphi := one_lt_goldenRatio
  have hlo : (lower n : ℝ) ≤ (n : ℝ) * φ := Int.floor_le _
  apply Int.add_one_le_iff.mp
  change lower n + 1 ≤ ⌊(m : ℝ) * φ⌋
  apply Int.le_floor.mpr
  push_cast
  nlinarith

lemma lower_pos {n : ℤ} (hn : 0 < n) : 0 < lower n := by
  have h := lower_strict hn
  simpa [lower, beattySeq] using h

lemma upper_eq (n : ℤ) : beattySeq (φ ^ 2) n = lower n + n := by
  simp only [beattySeq, goldenRatio_sq, mul_add, mul_one, Int.floor_add_intCast, lower]

lemma holder : Real.HolderConjugate φ (φ ^ 2) := by
  apply Real.holderConjugate_iff.mpr
  refine ⟨one_lt_goldenRatio, ?_⟩
  field_simp [goldenRatio_ne_zero] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

lemma positive_cover {k : ℤ} (hk : 0 < k) :
    (∃ n : ℤ, 0 < n ∧ lower n = k) ∨
      (∃ n : ℤ, 0 < n ∧ lower n + n = k) := by
  have hp := Irrational.beattySeq_symmDiff_beattySeq_pos holder goldenRatio_irrational
  have hm : k ∈ {beattySeq φ n | n > 0} ∆ {beattySeq (φ ^ 2) n | n > 0} := by
    rw [hp]
    exact hk
  rcases hm with h | h
  · exact Or.inl h.1
  · rcases h.1 with ⟨n, hn, he⟩
    exact Or.inr ⟨n, hn, (upper_eq n).symm.trans he⟩

lemma no_collision {n m : ℤ} (hn : 0 < n) (hm : 0 < m) :
    lower n ≠ lower m + m := by
  intro he
  have hp := Irrational.beattySeq_symmDiff_beattySeq_pos holder goldenRatio_irrational
  have ha : lower n ∈ {beattySeq φ k | k > 0} := ⟨n, hn, rfl⟩
  have hb : lower n ∈ {beattySeq (φ ^ 2) k | k > 0} :=
    ⟨m, hm, (upper_eq m).trans he.symm⟩
  have hx : lower n ∈ {beattySeq φ k | k > 0} ∆
      {beattySeq (φ ^ 2) k | k > 0} := by rw [hp]; exact lower_pos hn
  rcases hx with h | h
  · exact h.2 hb
  · exact h.2 ha


lemma term_lower (i : ℕ) (j n : ℤ) (hn : 0 < n) :
    term i j (lower n) = term (i+1) ((Nat.fib (i+1) : ℤ)+j) n := by
  simp only [term, lower_lower hn, Nat.add_assoc, Nat.reduceAdd,
    Nat.fib_add_two, Nat.cast_add]
  ring

lemma term_upper (i : ℕ) (j n : ℤ) (hn : 0 < n) :
    term i j (lower n+n) = term (i+2) j n := by
  simp only [term, lower_upper hn, Nat.add_assoc, Nat.reduceAdd,
    Nat.fib_add_two, Nat.cast_add]
  ring

lemma term_strict (i : ℕ) (j : ℤ) : StrictMono (term i j) := by
  intro n m hnm
  have hf : (0 : ℤ) < Nat.fib (i+1) := by
    exact_mod_cast (Nat.fib_pos.mpr (show 0 < i+1 by omega))
  have hg : (0 : ℤ) ≤ Nat.fib i := Int.natCast_nonneg _
  exact sub_lt_sub_right (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (lower_strict hnm) hf)
    (mul_le_mul_of_nonneg_left hnm.le hg)) j

lemma complete : ∀ (i : ℕ) (j : ℤ),
    part i j = part (i+1) ((Nat.fib (i+1) : ℤ)+j) ∪ part (i+2) j ∧
      Disjoint (part (i+1) ((Nat.fib (i+1) : ℤ)+j)) (part (i+2) j) := by
  intro i j
  constructor
  · ext z
    change (∃ n : ℤ, 0 < n ∧ term i j n = z) ↔
      (∃ n : ℤ, 0 < n ∧ term (i+1) ((Nat.fib (i+1) : ℤ)+j) n = z) ∨
      (∃ n : ℤ, 0 < n ∧ term (i+2) j n = z)
    constructor
    · rintro ⟨n, hn, hz⟩
      rcases positive_cover hn with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
      · left
        refine ⟨k,hk,?_⟩
        rw [← term_lower i j k hk, he]
        exact hz
      · right
        refine ⟨k,hk,?_⟩
        rw [← term_upper i j k hk, he]
        exact hz
    · rintro (⟨n, hn, hz⟩ | ⟨n, hn, hz⟩)
      · refine ⟨lower n, lower_pos hn, ?_⟩
        rw [term_lower i j n hn]
        exact hz
      · refine ⟨lower n+n, add_pos (lower_pos hn) hn, ?_⟩
        rw [term_upper i j n hn]
        exact hz
  · apply Set.disjoint_left.mpr
    intro z ha hb
    rcases ha with ⟨n,hn,ha⟩
    rcases hb with ⟨m,hm,hb⟩
    have he : term i j (lower n) = term i j (lower m+m) := by
      rw [term_lower i j n hn, term_upper i j m hm]
      exact ha.trans hb.symm
    exact no_collision hn hm ((term_strict i j).injective he)

end
end WythoffSplit


theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19696.main :=
  WythoffSplit.complete
