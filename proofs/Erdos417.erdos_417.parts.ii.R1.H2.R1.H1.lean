import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H2_R1

/-!
# Step `Erdos417.erdos_417.parts.ii.R1.H2.R1.H1`

Proves, verbatim, `def H1` of the merged reduction `Erdos417.erdos_417.parts.ii.R1.H2.R1`
(@Oceanswave): the transfer from the pure-`ℕ` Finset totient-density bound

  `∀ m ≥ 1, ∃ N ≥ 1, ∀ n ≥ N, m * |(range (n+1)).filter (· ∈ range totient)
        \ (Icc 1 (2n)).image totient| ≤ |(Icc 1 n).image totient|`

to the real limit statement `Tendsto (fun x ↦ ((V x \ W x).ncard : ℝ) / (D x).ncard) atTop (𝓝 0)`,
where `D x = totient '' {m | 1 ≤ m ∧ m ≤ x}`, `W x = {k | k ≤ x} ∩ D (2x)`, `V x = {k ∈ range totient | k ≤ x}`.

The content is the monotone discretisation: with `n = ⌊x⌋₊`,
* `D x` is exactly `↑((Icc 1 n).image totient)` (`Nat.le_floor_iff`, `Nat.floor_le`),
* `V x` is exactly the Finset `(range (n+1)).filter (· ∈ range totient)`,
* `W x ⊇ ↑((Icc 1 (2n)).image totient)` because `⌊2x⌋₊ ≥ 2⌊x⌋₊`, hence
  `V x \ W x ⊆` the Finset difference and `ncard` transfers to `card`;
* conversely nothing is lost on the denominator, so `m * |V x \ W x| ≤ |D x|` at every `x ≥ N`,
  giving the ratio bound `≤ 1/m`, and `m` is chosen with `1/m < ε`.
-/

namespace E417Bridge

open Nat Set Filter
open scoped Topology Classical

private lemma floor_le_iff {x : ℝ} (hx : 0 ≤ x) {m : ℕ} : m ≤ ⌊x⌋₊ ↔ (m : ℝ) ≤ x := by
  rw [Nat.le_floor_iff hx]

/-- For `x ≥ 0` with `n = ⌊x⌋₊`: the totient-denominator set `D x` is the image of `Icc 1 n`. -/
private lemma D_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : n = ⌊x⌋₊) :
    totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x} = ↑((Finset.Icc 1 n).image totient) := by
  subst hn
  ext k
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_image, Finset.mem_coe, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm1, hmx⟩, rfl⟩
    exact ⟨m, ⟨hm1, (Nat.le_floor_iff hx).mpr hmx⟩, rfl⟩
  · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
    exact ⟨m, ⟨hm1, (Nat.le_floor_iff hx).mp hmn⟩, rfl⟩

private lemma V_eq {x : ℝ} (hx : 0 ≤ x) :
    {k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x} =
      ↑((Finset.range (⌊x⌋₊ + 1)).filter (fun k => k ∈ range totient)) := by
  ext k
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hk, hkx⟩
    exact ⟨by have := (Nat.le_floor_iff hx).mpr hkx; omega, hk⟩
  · rintro ⟨hlt, hk⟩
    exact ⟨hk, (Nat.le_floor_iff hx).mp (by omega)⟩

/-- The key inclusion: the real `V \ W` is contained in its integer counterpart at `n = ⌊x⌋₊`. -/
private lemma VW_subset {x : ℝ} (hx : 0 ≤ x) :
    (let D (y : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ y}
     let W (y : ℝ) := {k : ℕ | (k : ℝ) ≤ y} ∩ D (2 * y)
     let V (y : ℝ) := {k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ y}
     V x \ W x) ⊆
    ↑((Finset.range (⌊x⌋₊ + 1)).filter (fun k => k ∈ range totient) \
      ((Finset.Icc 1 (2 * ⌊x⌋₊)).image totient)) := by
  intro k hk
  obtain ⟨hkV, hkW⟩ := hk
  simp only [Set.mem_diff, Set.mem_setOf_eq] at hkV hkW
  obtain ⟨hktot, hkx⟩ := hkV
  have hkn : k ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hkx
  simp only [Finset.coe_sdiff, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
    Finset.mem_image, Finset.mem_Icc, Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_image]
  refine ⟨⟨by omega, hktot⟩, ?_⟩
  intro hcontra
  apply hkW
  refine ⟨hkx, ?_⟩
  obtain ⟨m, ⟨hm1, hm2n⟩, hmeq⟩ := hcontra
  refine ⟨m, ⟨hm1, ?_⟩, hmeq⟩
  have h2n : (2 * ⌊x⌋₊ : ℝ) ≤ 2 * x := by
    have : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx
    push_cast
    linarith
  have : (m : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hm2n
  linarith

private lemma D_card_pos {x : ℝ} (hx : 0 ≤ x) (hn1 : 1 ≤ ⌊x⌋₊) :
    0 < (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard := by
  rw [D_eq hx ⌊x⌋₊ rfl]
  rw [Set.ncard_coe_finset]
  have : 0 < ((Finset.Icc 1 ⌊x⌋₊).image totient).card := by
    apply Finset.card_pos.mpr
    exact ⟨totient 1, Finset.mem_image.mpr ⟨1, by simp [hn1], rfl⟩⟩
  exact this

theorem bridge : OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1 := by
  intro hbound
  dsimp only
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- pick `m ≥ 1` with `1/m < ε`
  obtain ⟨m, hm1, hmε⟩ : ∃ m : ℕ, 1 ≤ m ∧ (1 : ℝ) / m < ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ⟨max m 1, le_max_right _ _, ?_⟩
    have hmpos : (0 : ℝ) < max m 1 := by
      have h : (0 : ℕ) < max m 1 := by positivity
      exact_mod_cast h
    have hlt : (1 : ℝ) / ε < max m 1 := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
    rw [div_lt_iff₀ hε] at hlt
    rw [div_lt_iff₀ hmpos]
    linarith
  obtain ⟨N, hN1, hN⟩ := hbound m hm1
  refine ⟨(N : ℝ), fun x hxN => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := le_trans (by positivity : (0 : ℝ) ≤ N) hxN
  have hxn : N ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hxN
  have hn1 : 1 ≤ ⌊x⌋₊ := le_trans hN1 hxn
  have hint := hN ⌊x⌋₊ hxn
  have hsub := VW_subset (x := x) hx0
  -- integer counterpart
  have hle1 : ((({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x} \
      ({k : ℕ | (k : ℝ) ≤ x} ∩ totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * x})).ncard : ℕ))
      ≤ (((Finset.range (⌊x⌋₊ + 1)).filter (fun k => k ∈ range totient)) \
        ((Finset.Icc 1 (2 * ⌊x⌋₊)).image totient)).card := by
    calc (({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x} \
        ({k : ℕ | (k : ℝ) ≤ x} ∩ totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * x})).ncard)
        ≤ (↑(((Finset.range (⌊x⌋₊ + 1)).filter (fun k => k ∈ range totient)) \
          ((Finset.Icc 1 (2 * ⌊x⌋₊)).image totient)) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
  have hDcard : (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard =
      ((Finset.Icc 1 ⌊x⌋₊).image totient).card := by
    rw [D_eq hx0 ⌊x⌋₊ rfl, Set.ncard_coe_finset]
  have hDpos : (0 : ℝ) < (totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard := by
    have := D_card_pos hx0 hn1
    exact_mod_cast this
  have hnn : (0 : ℝ) ≤ (({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x} \
      ({k : ℕ | (k : ℝ) ≤ x} ∩ totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * x})).ncard : ℝ) := by
    exact_mod_cast Nat.zero_le _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn (le_of_lt hDpos))]
  have hmain : (({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x} \
      ({k : ℕ | (k : ℝ) ≤ x} ∩ totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * x})).ncard : ℝ) /
      ((totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard : ℝ) ≤ 1 / (m : ℝ) := by
    set A : ℝ := (({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x} \
      ({k : ℕ | (k : ℝ) ≤ x} ∩ totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ 2 * x})).ncard : ℝ) with hA
    set S : ℝ := ((((Finset.range (⌊x⌋₊ + 1)).filter (fun k => k ∈ range totient)) \
      ((Finset.Icc 1 (2 * ⌊x⌋₊)).image totient)).card : ℝ) with hS
    set B : ℝ := ((totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}).ncard : ℝ) with hB
    have h1 : A ≤ S := by rw [hA, hS]; exact_mod_cast hle1
    have h2 : (m : ℝ) * S ≤ B := by
      rw [hS, hB, hDcard]; exact_mod_cast hint
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    rw [div_le_iff₀ hDpos]
    change A ≤ (1 / (m : ℝ)) * B
    have hcalc : (1 / (m : ℝ)) * ((m : ℝ) * S) = S := by field_simp
    have hB : S ≤ (1 / (m : ℝ)) * B := by
      calc S = (1 / (m : ℝ)) * ((m : ℝ) * S) := hcalc.symm
        _ ≤ (1 / (m : ℝ)) * B := by
            apply mul_le_mul_of_nonneg_left h2
            positivity
    linarith
  exact lt_of_le_of_lt hmain hmε

end E417Bridge

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1 := E417Bridge.bridge

