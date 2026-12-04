import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1

/-!
# Step `Erdos417.erdos_417.parts.ii.R1.H3.R1.H1`

PROVES, verbatim, `def H1` of the merged reduction `Erdos417.erdos_417.parts.ii.R1.H3.R1`
(credit: @Oceanswave): the pure natural-number Finset density bound

  `((Icc 1 n).image totient).card ≤
     M * ((((Icc 1 (2 * n)).image totient) \ ((Icc 1 n).image totient)).filter
       (fun k => n < 2 * k ∧ k ≤ n)).card`

along arbitrarily large `n` implies the real frequent-event statement

  `∃ δ > 0, ∃ᶠ x in atTop, δ ≤ (((W x \ D x) ∩ {k | x/2 < k}).ncard : ℝ) / (D x).ncard`

for `D x = totient '' {m | 1 ≤ m ∧ m ≤ x}` and `W x = {k | k ≤ x} ∩ D (2x)`.

The proof evaluates the real statement at the integer points `x = n`. There
`D n` is exactly `↑((Icc 1 n).image totient)`, while `W n \ D n` intersected with
the upper half `{k | n/2 < k}` is exactly the filtered Finset difference of the
hypothesis: the real inequalities `k ≤ n` and `n/2 < k` are the casts of
`k ≤ n` and `n < 2 * k`. `Set.ncard_coe_finset` turns both `Set.ncard`s into
`Finset.card`s, so the hypothesis gives `|D n| ≤ M · |numerator|`.

Since `1 ∈ D n`, the denominator is positive. With `C = |numerator|` and
`A = |D n|` the hypothesis yields `A ≤ M·C ≤ (M+1)·C`, hence
`1/(M+1) ≤ C/A`. Taking `δ = 1/(M+1)` (positive because `M ≥ 1`) and using
that the naturals are cofinal in `ℝ` for the `atTop`-frequent quantifier
finishes the argument.
-/

namespace E417H3Bridge

open Nat Set Filter
open scoped Topology Classical

/-- At a natural number `n`, the totient-image set `D n` is the coercion of the
corresponding Finset image over `Icc 1 n`. -/
private lemma image_Icc_eq (n : ℕ) :
    totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (n : ℝ)} =
      ↑((Finset.Icc 1 n).image totient) := by
  ext k
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_image, Finset.mem_coe,
    Finset.mem_Icc, Nat.cast_le]

/-- The real upper-half inequality at `x = n` is the cast of `n < 2 * k`. -/
private lemma half_lt_iff (n k : ℕ) : (n : ℝ) / 2 < (k : ℝ) ↔ n < 2 * k := by
  constructor
  · intro h
    have h' : (n : ℝ) < 2 * (k : ℝ) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast h
    linarith

/-- The real numerator set at `x = n` is exactly the filtered Finset difference
appearing in the discrete hypothesis. -/
private lemma num_set_eq (n : ℕ) :
    ((({k : ℕ | (k : ℝ) ≤ (n : ℝ)} ∩
        totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * (n : ℝ)}) \
        totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (n : ℝ)}) ∩
        {k : ℕ | (n : ℝ) / 2 < (k : ℝ)}) =
      ↑((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)) := by
  have h2 : (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h2, image_Icc_eq, image_Icc_eq]
  ext k
  simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_setOf_eq, Finset.coe_filter,
    Finset.mem_coe, Finset.mem_image, Finset.mem_Icc, Finset.mem_sdiff, Nat.cast_le]
  constructor
  · rintro ⟨⟨⟨hkn, hkB⟩, hkA⟩, hkhalf⟩
    exact ⟨⟨hkB, hkA⟩, (half_lt_iff n k).mp hkhalf, hkn⟩
  · rintro ⟨⟨hkB, hkA⟩, hkhalf, hkn⟩
    exact ⟨⟨⟨hkn, hkB⟩, hkA⟩, (half_lt_iff n k).mpr hkhalf⟩

private lemma den_ncard (n : ℕ) :
    (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (n : ℝ)}).ncard =
      ((Finset.Icc 1 n).image totient).card := by
  rw [image_Icc_eq, Set.ncard_coe_finset]

private lemma num_ncard (n : ℕ) :
    ((({k : ℕ | (k : ℝ) ≤ (n : ℝ)} ∩
        totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * (n : ℝ)}) \
        totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ (n : ℝ)}) ∩
        {k : ℕ | (n : ℝ) / 2 < (k : ℝ)}).ncard =
      ((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)).card := by
  rw [num_set_eq, Set.ncard_coe_finset]

private lemma one_le_card (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ ((Finset.Icc 1 n).image totient).card := by
  apply Finset.card_pos.mpr
  exact ⟨totient 1, Finset.mem_image.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, rfl⟩⟩

theorem bridge : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := by
  intro hbound
  obtain ⟨M, hM1, hN⟩ := hbound
  dsimp only
  refine ⟨1 / ((M : ℝ) + 1), ?_, ?_⟩
  · have hMpos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM1)
    positivity
  · rw [Filter.frequently_atTop]
    intro X
    obtain ⟨N, hNX⟩ := exists_nat_gt X
    obtain ⟨n, hnN, hn1, hineq⟩ := hN N
    refine ⟨(n : ℝ), ?_, ?_⟩
    · have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      linarith
    · rw [num_ncard, den_ncard]
      have hA : (0 : ℝ) < (((Finset.Icc 1 n).image totient).card : ℝ) := by
        exact_mod_cast (one_le_card n hn1)
      have hMpos : (0 : ℝ) < (M : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM1)
      have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
      have hAC : (((Finset.Icc 1 n).image totient).card : ℝ) ≤
          (M : ℝ) * (((((Finset.Icc 1 (2 * n)).image totient) \
            ((Finset.Icc 1 n).image totient)).filter
              (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by
        exact_mod_cast hineq
      have hC0 : (0 : ℝ) ≤ (((((Finset.Icc 1 (2 * n)).image totient) \
          ((Finset.Icc 1 n).image totient)).filter
            (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by positivity
      have hAle : (((Finset.Icc 1 n).image totient).card : ℝ) ≤
          ((M : ℝ) + 1) * (((((Finset.Icc 1 (2 * n)).image totient) \
            ((Finset.Icc 1 n).image totient)).filter
              (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by
        have hstep : (M : ℝ) * (((((Finset.Icc 1 (2 * n)).image totient) \
            ((Finset.Icc 1 n).image totient)).filter
              (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) ≤
            ((M : ℝ) + 1) * (((((Finset.Icc 1 (2 * n)).image totient) \
              ((Finset.Icc 1 n).image totient)).filter
                (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by
          nlinarith
        linarith
      rw [le_div_iff₀ hA]
      calc (1 / ((M : ℝ) + 1)) * (((Finset.Icc 1 n).image totient).card : ℝ)
          ≤ (1 / ((M : ℝ) + 1)) * (((M : ℝ) + 1) *
              (((((Finset.Icc 1 (2 * n)).image totient) \
                ((Finset.Icc 1 n).image totient)).filter
                  (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hAle (by positivity)
        _ = (((((Finset.Icc 1 (2 * n)).image totient) \
              ((Finset.Icc 1 n).image totient)).filter
                (fun k => n < 2 * k ∧ k ≤ n)).card : ℝ) := by
            field_simp

end E417H3Bridge

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H1 := E417H3Bridge.bridge