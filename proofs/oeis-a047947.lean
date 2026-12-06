import OMAStatements.S_oeis_a047947
import Mathlib

/-!
# Proof of OEIS A047947 Finiteness (`OMA.S_oeis_a047947.main`)

Proves that for every `n > 0`, the set `widthsWithMaximum n` of positive widths `k`
with `widthMaximum k = n` is finite, uniquely determining `a(n) = (widthsWithMaximum n).ncard`.

For any `n ≥ 1`, let `M = (n + 1)!` and consider the `(n + 1)`-element set
`S = {0, M, 2M, ..., nM}`.
- Every prime `p ≤ n + 1` divides `M`, hence divides every element of `S`, so `1 < p` is omitted
  modulo `p`.
- Every prime `p > n + 1` satisfies `S.card = n + 1 < p`, so by pigeonhole some `r < p` is
  omitted modulo `p`.
Thus `S` is admissible, contains `0`, and lies in `Finset.range k` for all `k > n * (n + 1)!`,
forcing `widthMaximum k ≥ n + 1 > n`. Consequently `widthsWithMaximum n ⊆ Set.Icc 1 (n * (n + 1)!)`.
-/

namespace OMA.P_oeis_a047947

open OMA.S_oeis_a047947
open scoped Classical

private lemma admissible_witness (n : ℕ) :
    let S := (Finset.range (n + 1)).image (fun j => j * (n + 1).factorial)
    0 ∈ S ∧ S.card = n + 1 ∧ IsAdmissible S := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), by simp⟩
  · rw [Finset.card_image_of_injective _ (fun a b hab =>
      Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n + 1)) hab), Finset.card_range]
  · intro p hp
    by_cases hle : p ≤ n + 1
    · refine ⟨1, hp.one_lt, fun a ha => ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      have hdvd : p ∣ (n + 1).factorial := Nat.dvd_factorial hp.pos hle
      have hda : p ∣ j * (n + 1).factorial := dvd_mul_of_dvd_right hdvd j
      rw [Nat.dvd_iff_mod_eq_zero.mp hda]
      exact Nat.zero_ne_one
    · have hlt : n + 1 < p := Nat.lt_of_not_le hle
      have hcard : S.card = n + 1 := by
        rw [Finset.card_image_of_injective _ (fun a b hab =>
          Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n + 1)) hab), Finset.card_range]
      have himg_sub : S.image (· % p) ⊆ Finset.range p := by
        intro r hr
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_range.mpr (Nat.mod_lt a hp.pos)
      have himg_lt : (S.image (· % p)).card < (Finset.range p).card := by
        calc
          (S.image (· % p)).card ≤ S.card := Finset.card_image_le
          _ = n + 1 := hcard
          _ < p := hlt
          _ = (Finset.range p).card := (Finset.card_range p).symm
      obtain ⟨r, hr_mem, hr_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
      refine ⟨r, Finset.mem_range.mp hr_mem, fun a ha hmod => hr_nmem ?_⟩
      exact Finset.mem_image.mpr ⟨a, ha, hmod⟩

private lemma widthsWithMaximum_finite (n : ℕ) : (widthsWithMaximum n).Finite := by
  refine (Set.finite_Icc 1 (n * (n + 1).factorial)).subset ?_
  intro k hk
  refine ⟨hk.1, ?_⟩
  by_contra hgt
  push Not at hgt
  let S := (Finset.range (n + 1)).image (fun j => j * (n + 1).factorial)
  obtain ⟨h0, hcard, hadm⟩ := admissible_witness n
  have hsub : S ⊆ Finset.range k := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul_le : j * (n + 1).factorial ≤ n * (n + 1).factorial :=
      Nat.mul_le_mul_right _ hj_le
    exact Finset.mem_range.mpr (lt_of_le_of_lt hmul_le hgt)
  have hle : n + 1 ≤ widthMaximum k := by
    rw [← hcard]
    unfold widthMaximum
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h0, hadm⟩)
  have heq : widthMaximum k = n := hk.2
  omega

end OMA.P_oeis_a047947

/-- Existence and uniqueness of `A047947`, deduced from the finiteness of `widthsWithMaximum n`
for every `n : ℕ`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  let a : {n : ℕ // 0 < n} → ℕ :=
    fun n => (OMA.P_oeis_a047947.widthsWithMaximum_finite n.1).toFinset.card
  refine ⟨a, ?_, ?_⟩
  · intro n
    exact ⟨OMA.P_oeis_a047947.widthsWithMaximum_finite n.1, rfl⟩
  · intro a' ha'
    funext n
    obtain ⟨h', ha'_eq⟩ := ha' n
    rw [ha'_eq]
