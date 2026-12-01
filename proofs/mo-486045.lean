import OMAStatements.S_mo_486045
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary prefix frequencies of transposition omission

Source: https://mathoverflow.net/questions/486045
Credit: @sachii-z

Allow one of the two signs of every nonzero square as the constant coefficient.
The negative sign gives two rational roots. For the positive sign, complex
conjugation interchanges the roots. Blocks of indices with alternately chosen
signs give a fixed coefficient set for which the proportions fail to converge.
-/

namespace SignedSquareFamilies

open OMA.S_mo_486045 Filter Polynomial
open scoped Topology Classical

theorem omit_negative (v : ℕ) : Omits (-((v : ℤ) ^ 2)) := by
  have factorization : quadratic (-((v : ℤ) ^ 2)) =
      (X - C (v : ℚ)) * (X - C (-(v : ℚ))) := by
    simp only [quadratic, Int.cast_neg, Int.cast_pow, Int.cast_natCast, map_neg, map_pow]
    ring
  have hs : (quadratic (-((v : ℤ) ^ 2))).Splits := by
    rw [factorization]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  intro g z
  have hg := (Polynomial.Gal.uniqueGalOfSplits _ hs).uniq g
  rw [hg]
  rfl

theorem not_omit_positive (v : ℕ) (hv : 0 < v) : ¬ Omits ((v : ℤ) ^ 2) := by
  intro h
  let p := quadratic ((v : ℤ) ^ 2)
  have unique (g : p.Gal) : g = 1 := by
    apply Polynomial.Gal.ext p
    intro x hx
    exact h g ⟨x, hx⟩
  let _ : Subsingleton p.Gal := ⟨fun a b => (unique a).trans (unique b).symm⟩
  have hdeg : p.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hirr : Irreducible p := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by norm_num [hdeg])
    intro x hr
    have hv' : 0 < (v : ℚ) := by exact_mod_cast hv
    have hs : 0 < (v : ℚ)^2 := sq_pos_of_pos hv'
    simp [p, quadratic, Polynomial.IsRoot] at hr
    nlinarith [sq_nonneg x]
  have hd := Polynomial.Gal.prime_degree_dvd_card hirr (by rw [hdeg]; decide)
  rw [hdeg, Nat.card_unique] at hd
  omega

noncomputable def signedSquare (A : Set ℕ) (k : ℕ) : ℤ := by
  classical
  exact if k ∈ A then -(((k + 1 : ℕ) : ℤ) ^ 2) else (((k + 1 : ℕ) : ℤ) ^ 2)

theorem abs_signed (A : Set ℕ) (k : ℕ) :
    |signedSquare A k| = (((k + 1) ^ 2 : ℕ) : ℤ) := by
  classical
  unfold signedSquare
  split <;> simp [abs_of_nonneg, sq_nonneg]

theorem signed_injective (A : Set ℕ) : Function.Injective (signedSquare A) := by
  intro i j hij
  have hh := congrArg (fun a : ℤ => |a|) hij
  simp only [abs_signed] at hh
  have hsq : (i+1)^2 = (j+1)^2 := by exact_mod_cast hh
  have h₁ := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq.le
  have h₂ := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq.ge
  omega

theorem signed_in_box (A : Set ℕ) (k N : ℕ) :
    signedSquare A k ∈ Finset.Icc (-((N ^ 2 : ℕ) : ℤ)) (((N ^ 2 : ℕ) : ℤ)) ↔ k < N := by
  rw [Finset.mem_Icc, ← abs_le, abs_signed]
  norm_cast
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).trans Nat.succ_le_iff

theorem omit_signed (A : Set ℕ) (k : ℕ) : Omits (signedSquare A k) ↔ k ∈ A := by
  classical
  by_cases hk : k ∈ A
  · simpa [signedSquare, hk] using omit_negative (k+1)
  · simpa [signedSquare, hk] using not_omit_positive (k+1) (by omega)

theorem box_image (A : Set ℕ) (N : ℕ) :
    box (Set.range (signedSquare A)) (N ^ 2) = (Finset.range N).image (signedSquare A) := by
  classical
  ext a
  simp only [box, Finset.mem_filter, Set.mem_range, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hx, k, rfl⟩
    exact ⟨k, (signed_in_box A k N).mp hx, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(signed_in_box A k N).mpr hk, k, rfl⟩

theorem omitted_image (A : Set ℕ) (N : ℕ) :
    omitted (Set.range (signedSquare A)) (N ^ 2) =
      ((Finset.range N).filter fun k => k ∈ A).image (signedSquare A) := by
  classical
  ext a
  simp only [omitted, Finset.mem_filter, box_image, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, ho⟩
    exact ⟨k, ⟨hk, (omit_signed A k).mp ho⟩, rfl⟩
  · rintro ⟨k, ⟨hk, ho⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, (omit_signed A k).mpr ho⟩

theorem counts (A : Set ℕ) (N : ℕ) :
    (box (Set.range (signedSquare A)) (N ^ 2)).card = N ∧
    (omitted (Set.range (signedSquare A)) (N ^ 2)).card = prefixCount A N := by
  classical
  simp [box_image, omitted_image, Finset.card_image_of_injective _ (signed_injective A), prefixCount]

def blocks : Set ℕ := {k | ∃ t : ℕ, 4^t ≤ k ∧ k < 2 * 4^t}

theorem count_interval (A : Set ℕ) (M N : ℕ) (hmn : M ≤ N) :
    prefixCount A N = prefixCount A M +
      ((Finset.Ico M N).filter (fun k => k ∈ A)).card := by
  classical
  have hu : Finset.range N = Finset.range M ∪ Finset.Ico M N := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hd : Disjoint ((Finset.range M).filter fun k => k ∈ A)
      ((Finset.Ico M N).filter fun k => k ∈ A) := by
    apply Finset.disjoint_left.mpr
    intro k h1 h2
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have hle := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  simp only [prefixCount, hu, Finset.filter_union, Finset.card_union_of_disjoint hd]

theorem block_counts (t : ℕ) :
    let N := 4 ^ t
    N ≤ prefixCount blocks (2*N) ∧ prefixCount blocks (4*N) = prefixCount blocks (2*N) := by
  let N := 4 ^ t
  change N ≤ prefixCount blocks (2*N) ∧ prefixCount blocks (4*N) = prefixCount blocks (2*N)
  classical
  have yes : ((Finset.Ico N (2*N)).filter fun k => k ∈ blocks) = Finset.Ico N (2*N) := by
    apply Finset.filter_eq_self.mpr
    intro k hk
    exact ⟨t, Finset.mem_Ico.mp hk⟩
  have no : ((Finset.Ico (2*N) (4*N)).filter fun k => k ∈ blocks) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro k hk hm
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hk
    obtain ⟨u, hu1, hu2⟩ := hm
    by_cases hut : u ≤ t
    · have h : 4^u ≤ N := Nat.pow_le_pow_right (by decide) hut
      omega
    · have h : 4^(t+1) ≤ 4^u := Nat.pow_le_pow_right (by decide) (by omega)
      change k < 4 * 4^t at hhi
      rw [pow_succ] at h
      omega
  constructor
  · rw [count_interval blocks N (2*N) (by omega), yes, Nat.card_Ico]
    omega
  · rw [count_interval blocks (2*N) (4*N) (by omega), no]
    simp

theorem square_ratio (A : Set ℕ) (N : ℕ) :
    ratio (Set.range (signedSquare A)) (N ^ 2) = (prefixCount A N : ℝ) / N := by
  rw [ratio, (counts A N).1, (counts A N).2]

theorem oscillates : ¬ ∃ L : ℝ, Tendsto (ratio (Set.range (signedSquare blocks))) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hL (1/16) (by norm_num)
  let N := 4 ^ T
  have hN : 0 < N := pow_pos (by decide) _
  have hlarge : T ≤ N := by
    exact (Nat.lt_two_pow_self (n := T)).le.trans (Nat.pow_le_pow_left (by decide) T)
  have hr2 := hT ((2*N)^2) (by nlinarith)
  have hr4 := hT ((4*N)^2) (by nlinarith)
  rw [Real.dist_eq, square_ratio] at hr2 hr4
  obtain ⟨hcount, heq⟩ := block_counts T
  change N ≤ prefixCount blocks (2*N) at hcount
  change prefixCount blocks (4*N) = prefixCount blocks (2*N) at heq
  rw [heq] at hr4
  push_cast at hr2 hr4
  let x : ℝ := prefixCount blocks (2*N)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx : (N : ℝ) ≤ x := by
    dsimp [x]
    exact_mod_cast hcount
  have hhalf : (1/2 : ℝ) ≤ x / (2*N) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have htwice : 2 * (x / (4*N)) = x / (2*N) := by field_simp; ring
  change |x / (2*(N:ℝ)) - L| < 1/16 at hr2
  change |x / (4*(N:ℝ)) - L| < 1/16 at hr4
  obtain ⟨ha,hb⟩ := abs_lt.mp hr2
  obtain ⟨hc,hd⟩ := abs_lt.mp hr4
  linarith

end SignedSquareFamilies

open SignedSquareFamilies

theorem OMA.solution : type_of% @OMA.S_mo_486045.main :=
  ⟨fun A => ⟨Set.range (signedSquare A), counts A⟩,
    Set.range (signedSquare blocks), Set.infinite_range_of_injective (signed_injective blocks),
    oscillates⟩
