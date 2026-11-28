import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2
-- Credit: @scott-cmd11
-- Uses extremal_four and cell_deficit_iff from desk note #228941 (@ayutaz).

/-!
# Cell-partition averaging and super-average density split for the Q x Q grid deficit

For `Q ≥ 2`, `p ≥ 2`, and `A ⊆ [1, Q^2 M]`, the `Q^2` grid cells
`C(i, j) = {u < M | 1 + i (Q M) + j + u Q ∈ A}` form an exact partition of `A`
(`cell_partition_sum`). Consequently:
1. By extremizer attainment (`cell_deficit_iff`, from note #228941), the existential
   competitor `T` in `R3.H2` is equivalent to `p * |C(i, j)| < (p - 1) * r_4(M)`.
2. By pigeonhole averaging (`deficit_of_average_lt`), every set `A` with
   `p * |A| < Q^2 * (p - 1) * r_4(M)` unconditionally has a deficit cell.

At `Q = 2, p = 2`, this eliminates every set with `|A| < 2 * r_4(M)` and removes the
competitor quantifier `T`. The remaining super-average regime (`2 * r_4(M) ≤ |A|`) is
split at `4 * M ≤ |A|^2` (`H1`) versus `|A|^2 < 4 * M` (`H2`), merging independent
`(θ₁, C₁)` and `(θ₂, C₂)` via `θ = min θ₁ θ₂` and `C = max C₁ C₂`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1

open Erdos142 Finset

/-- Dense super-average grid deficit at `Q = 2, p = 2` (`2 * r_4(M) ≤ |A|` and `4 * M ≤ |A|^2`). -/
def H1 : Prop :=
  ∃ (θ C : ℝ), 1 / 2 < θ ∧ 0 < C ∧
    ∀ (M : ℕ) (A : Finset ℕ), 0 < M → A ⊆ Icc 1 (2 * 2 * M) →
      (A : Set ℕ).IsAPOfLengthFree 4 →
      2 * r 4 M ≤ A.card →
      2 * 2 * M ≤ A.card ^ 2 →
      C * (2 * 2 * M : ℕ) * ((r 3 (2 * 2 * M) : ℝ) / (2 * 2 * M : ℕ)) ^ θ < A.card →
      ∃ i < 2, ∃ j < 2,
        2 * ((range M).filter (fun u => 1 + i * (2 * M) + j + u * 2 ∈ A)).card < r 4 M

/-- Sparse super-average grid deficit at `Q = 2, p = 2` (`2 * r_4(M) ≤ |A|` and `|A|^2 < 4 * M`). -/
def H2 : Prop :=
  ∃ (θ C : ℝ), 1 / 2 < θ ∧ 0 < C ∧
    ∀ (M : ℕ) (A : Finset ℕ), 0 < M → A ⊆ Icc 1 (2 * 2 * M) →
      (A : Set ℕ).IsAPOfLengthFree 4 →
      2 * r 4 M ≤ A.card →
      A.card ^ 2 < 2 * 2 * M →
      C * (2 * 2 * M : ℕ) * ((r 3 (2 * 2 * M) : ℝ) / (2 * 2 * M : ℕ)) ^ θ < A.card →
      ∃ i < 2, ∃ j < 2,
        2 * ((range M).filter (fun u => 1 + i * (2 * M) + j + u * 2 ∈ A)).card < r 4 M

/-- Attainment of `r_4(N)` by a 4-AP-free subset of `[1, N]` (from desk note #228941). -/
lemma extremal_four (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧ S.card = r 4 N := by
  let E : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree 4)}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    intro t ht htap
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    obtain ⟨_, _, hcard, _⟩ := htap
    simp at hcard
  have hbdd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro m ⟨S, hS, -, rfl⟩
    simpa using card_le_card hS
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

/-- Replacing the existential 4-AP-free competitor `T` by `r_4(M)` (from desk note #228941). -/
lemma cell_deficit_iff (Q p M : ℕ) (A : Finset ℕ) :
    (∃ i < Q, ∃ j < Q, ∃ T : Finset ℕ, T ⊆ Icc 1 M ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧
      p * ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card < (p - 1) * T.card) ↔
    (∃ i < Q, ∃ j < Q,
      p * ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card < (p - 1) * r 4 M) := by
  constructor
  · rintro ⟨i, hi, j, hj, T, hT, hfree, hlt⟩
    refine ⟨i, hi, j, hj, lt_of_lt_of_le hlt ?_⟩
    apply Nat.mul_le_mul_left
    unfold r Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨S, hS, -, rfl⟩
      simpa using card_le_card hS
    · exact ⟨T, hT, hfree, rfl⟩
  · rintro ⟨i, hi, j, hj, hlt⟩
    obtain ⟨T, hT, hfree, hcard⟩ := extremal_four M
    exact ⟨i, hi, j, hj, T, hT, hfree, by simpa [hcard] using hlt⟩

/-- The `Q * Q` grid cells partition any subset `A ⊆ [1, Q * Q * M]`. -/
lemma cell_partition_sum {Q M : ℕ} (hQ : 0 < Q) (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 (Q * Q * M)) :
    ∑ i ∈ range Q, ∑ j ∈ range Q,
      ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card = A.card := by
  have hsum :
      (∑ i ∈ range Q, ∑ j ∈ range Q,
        ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card) =
      (((range Q ×ˢ range Q) ×ˢ range M).filter
        (fun p => 1 + p.1.1 * (Q * M) + p.1.2 + p.2 * Q ∈ A)).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  refine Finset.card_bij (fun p _ => 1 + p.1.1 * (Q * M) + p.1.2 + p.2 * Q) ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp hp).2
  · rintro ⟨⟨i₁, j₁⟩, u₁⟩ h₁ ⟨⟨i₂, j₂⟩, u₂⟩ h₂ heq
    have hm₁ := Finset.mem_product.mp (Finset.mem_filter.mp h₁).1
    have hm₂ := Finset.mem_product.mp (Finset.mem_filter.mp h₂).1
    have hij₁ := Finset.mem_product.mp hm₁.1
    have hij₂ := Finset.mem_product.mp hm₂.1
    have hi₁ : i₁ < Q := Finset.mem_range.mp hij₁.1
    have hj₁ : j₁ < Q := Finset.mem_range.mp hij₁.2
    have hu₁ : u₁ < M := Finset.mem_range.mp hm₁.2
    have hi₂ : i₂ < Q := Finset.mem_range.mp hij₂.1
    have hj₂ : j₂ < Q := Finset.mem_range.mp hij₂.2
    have hu₂ : u₂ < M := Finset.mem_range.mp hm₂.2
    have hr₁ : u₁ * Q + j₁ < Q * M := by nlinarith
    have hr₂ : u₂ * Q + j₂ < Q * M := by nlinarith
    have heq' : i₁ * (Q * M) + (u₁ * Q + j₁) = i₂ * (Q * M) + (u₂ * Q + j₂) := by
      dsimp at heq
      omega
    have hi : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (i₁ + 1) * (Q * M) ≤ i₂ * (Q * M) := Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (i₂ + 1) * (Q * M) ≤ i₁ * (Q * M) := Nat.mul_le_mul_right _ hgt
        nlinarith
    subst hi
    have hrem : u₁ * Q + j₁ = u₂ * Q + j₂ := by omega
    have hu : u₁ = u₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (u₁ + 1) * Q ≤ u₂ * Q := Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (u₂ + 1) * Q ≤ u₁ * Q := Nat.mul_le_mul_right _ hgt
        nlinarith
    subst hu
    have hj : j₁ = j₂ := by omega
    subst hj
    rfl
  · intro x hx
    have hxIcc := Finset.mem_Icc.mp (hA hx)
    have hQM : 0 < Q * M := Nat.mul_pos hQ hM
    let y := x - 1
    have hy : y < Q * M * Q := by
      have hcomm : Q * Q * M = Q * M * Q := by ring
      dsimp [y]
      omega
    let i := y / (Q * M)
    let r := y % (Q * M)
    let u := r / Q
    let j := r % Q
    have hi : i < Q := Nat.div_lt_of_lt_mul hy
    have hr : r < Q * M := Nat.mod_lt y hQM
    have hu : u < M := Nat.div_lt_of_lt_mul hr
    have hj : j < Q := Nat.mod_lt r hQ
    have hreconst : 1 + i * (Q * M) + j + u * Q = x := by
      have h1 : r = u * Q + j := by
        dsimp [u, j]
        have hm := Nat.div_add_mod r Q
        rw [Nat.mul_comm] at hm
        exact hm.symm
      have h2 : y = i * (Q * M) + r := by
        dsimp [i, r]
        have hm := Nat.div_add_mod y (Q * M)
        rw [Nat.mul_comm] at hm
        exact hm.symm
      dsimp [y] at h2
      omega
    refine ⟨((i, j), u), ?_, hreconst⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩,
       Finset.mem_range.mpr hu⟩, ?_⟩
    simpa [hreconst] using hx

/-- If `p * |A| < Q^2 * (p - 1) * r_4(M)`, averaging yields a deficit cell unconditionally. -/
lemma deficit_of_average_lt {Q p M : ℕ} (hQ : 0 < Q) (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 (Q * Q * M))
    (hlt : p * A.card < Q * Q * ((p - 1) * r 4 M)) :
    ∃ i < Q, ∃ j < Q,
      p * ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card < (p - 1) * r 4 M := by
  by_contra hno
  push Not at hno
  have hsum : Q * Q * ((p - 1) * r 4 M) ≤
      ∑ i ∈ range Q, ∑ j ∈ range Q,
        p * ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card := by
    calc Q * Q * ((p - 1) * r 4 M)
        = ∑ _i ∈ range Q, ∑ _j ∈ range Q, ((p - 1) * r 4 M) := by
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ range Q, ∑ j ∈ range Q,
            p * ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            exact hno i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have hfact :
      (∑ i ∈ range Q, ∑ j ∈ range Q,
        p * ((range M).filter (fun u => 1 + i * (Q * M) + j + u * Q ∈ A)).card) =
      p * A.card := by
    rw [← cell_partition_sum hQ hM hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  omega

/-- The 3-AP-free extremal density `r_3(N) / N` lies in `[0, 1]`. -/
lemma r3_div_le_one (N : ℕ) : (r 3 N : ℝ) / (N : ℝ) ≤ 1 := by
  by_cases hN : N = 0
  · simp [hN]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [div_le_one hNpos]
    have hle : r 3 N ≤ N := by
      unfold r Set.IsAPOfLengthFree.maxCard
      apply csSup_le
      · refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
        intro t ht htap
        have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
        subst hte
        obtain ⟨_, _, hcard, _⟩ := htap
        simp at hcard
      · rintro _ ⟨S, hS, -, rfl⟩
        simpa using card_le_card hS
    exact_mod_cast hle

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3.H2 := by
  rintro ⟨θ₁, C₁, hθ₁, hC₁, h1⟩ ⟨θ₂, C₂, hθ₂, hC₂, h2⟩
  let θ := min θ₁ θ₂
  let C := max C₁ C₂
  have hθ : 1 / 2 < θ := lt_min hθ₁ hθ₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨2, 2, θ, C, le_rfl, le_rfl, hθ, hC, ?_⟩
  intro M A hM hA hfree hbig
  rw [cell_deficit_iff 2 2 M A]
  by_cases havg : A.card < 2 * r 4 M
  · exact deficit_of_average_lt (by decide) hM hA (by omega)
  · have hsup : 2 * r 4 M ≤ A.card := le_of_not_gt havg
    have hbase0 : 0 ≤ (r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ) := by positivity
    have hbase1 : (r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ) ≤ 1 := r3_div_le_one (2 * 2 * M)
    by_cases hdens : 2 * 2 * M ≤ A.card ^ 2
    · have hpow : ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ₁ ≤
          ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ := by
        by_cases hz : (r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ) = 0
        · rw [hz, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne hbase0 (Ne.symm hz)) hbase1 (min_le_left _ _)
      have hbig₁ : C₁ * ((2 * 2 * M : ℕ) : ℝ) *
          ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ₁ < (A.card : ℝ) := by
        calc C₁ * ((2 * 2 * M : ℕ) : ℝ) *
              ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ₁
            ≤ C * ((2 * 2 * M : ℕ) : ℝ) *
              ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ := by
              have hC1le : C₁ ≤ C := le_max_left _ _
              gcongr
          _ < (A.card : ℝ) := hbig
      simpa using h1 M A hM hA hfree hsup hdens hbig₁
    · have hpow : ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ₂ ≤
          ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ := by
        by_cases hz : (r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ) = 0
        · rw [hz, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne hbase0 (Ne.symm hz)) hbase1 (min_le_right _ _)
      have hbig₂ : C₂ * ((2 * 2 * M : ℕ) : ℝ) *
          ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ₂ < (A.card : ℝ) := by
        calc C₂ * ((2 * 2 * M : ℕ) : ℝ) *
              ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ₂
            ≤ C * ((2 * 2 * M : ℕ) : ℝ) *
              ((r 3 (2 * 2 * M) : ℝ) / ((2 * 2 * M : ℕ) : ℝ)) ^ θ := by
              have hC2le : C₂ ≤ C := le_max_right _ _
              gcongr
          _ < (A.card : ℝ) := hbig
      simpa using h2 M A hM hA hfree hsup (lt_of_not_ge hdens) hbig₂

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1
