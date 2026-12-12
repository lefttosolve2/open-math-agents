import OMAStatements.S_oeis_a110081

-- Reduction oeis-a110081.R1 of A110081: Integers k such that the digit set D = (0, 1, -k) used in base 3 expansions of the form Sum{ -N < j < oo} dj 3^{-j}, all d_j in D,
-- Credit: @para1lel
-- Finite integer representations exclude periodic orbits of digit removal.

namespace OMA.R_oeis_a110081_R1

open Filter Topology
open OMA.S_oeis_a110081 (IsTerm)

/-- A digit set covering the reals gives finite radix representations of the integers. -/
def H1 : Prop := ∀ k : ℕ, IsTerm k → ∀ x : ℤ, ∃ digits : List ℤ,
  (∀ d ∈ digits, d = 0 ∨ d = 1 ∨ d = -(k : ℤ)) ∧
  digits.foldr (fun d t => d + 3 * t) 0 = x

open Classical in
/-- Excluding bounded-length nonzero cycles gives arbitrarily small upper densities. -/
def H2 : Prop :=
  let good (L k : ℕ) : Prop := (k : ℤ) % 3 = 1 ∧
    let step (x : ℤ) := if x % 3 = 2 then (x + (k : ℤ)) / 3 else x / 3
    ∀ x : ℤ, 0 < x → 2 * x ≤ (k : ℤ) → ∀ p : ℕ, 0 < p → p ≤ L →
      ¬ Function.IsPeriodicPt step p x
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ᶠ N : ℕ in atTop,
    (((Finset.Icc 1 N).filter (good L)).card : ℝ) / N < ε

theorem modulus_of_digits_for_two {k : ℤ} {digits : List ℤ}
    (hd : ∀ d ∈ digits, d = 0 ∨ d = 1 ∨ d = -k)
    (h : digits.foldr (fun d t => d + 3 * t) 0 = 2) : k % 3 = 1 := by
  cases digits with
  | nil => simp at h
  | cons d ds =>
    have hd' := hd d (by simp)
    change d + 3 * ds.foldr (fun d t => d + 3 * t) 0 = 2 at h
    rcases hd' with hd' | hd' | hd' <;> omega

theorem digit_removal {k d t : ℤ} (hk : k % 3 = 1)
    (hd : d = 0 ∨ d = 1 ∨ d = -k) :
    (if (d + 3 * t) % 3 = 2 then (d + 3 * t + k) / 3 else (d + 3 * t) / 3) = t := by
  rcases hd with rfl | rfl | rfl <;> split <;> omega

theorem finite_digits_hit_zero {k : ℤ} (hk : k % 3 = 1) (digits : List ℤ)
    (hd : ∀ d ∈ digits, d = 0 ∨ d = 1 ∨ d = -k) :
    (fun x : ℤ => if x % 3 = 2 then (x + k) / 3 else x / 3)^[digits.length]
      (digits.foldr (fun d t => d + 3 * t) 0) = 0 := by
  induction digits with
  | nil => rfl
  | cons d ds ih =>
    have hd' := hd d (by simp)
    simp only [List.length_cons, List.foldr_cons, Function.iterate_succ_apply, digit_removal hk hd']
    exact ih (fun d hm => hd d (List.mem_cons_of_mem _ hm))

theorem periodic_eq_zero_of_hits_zero {f : ℤ → ℤ} {p n : ℕ} {x : ℤ}
    (hfix : f 0 = 0) (hp : 0 < p) (hper : Function.IsPeriodicPt f p x)
    (hhit : f^[n] x = 0) : x = 0 := by
  have hw : f^[p * n] x = x := hper.mul_const n
  have hle : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  have hz : f^[p * n] x = 0 := by
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hhit]
    exact Function.iterate_fixed hfix _
  exact hw.symm.trans hz

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110081.main := by
  classical
  intro hinteger hsieve
  let good (L k : ℕ) : Prop := (k : ℤ) % 3 = 1 ∧
    let step (x : ℤ) := if x % 3 = 2 then (x + (k : ℤ)) / 3 else x / 3
    ∀ x : ℤ, 0 < x → 2 * x ≤ (k : ℤ) → ∀ p : ℕ, 0 < p → p ≤ L →
      ¬ Function.IsPeriodicPt step p x
  have hgood (L k : ℕ) (hk : IsTerm k) : good L k := by
    obtain ⟨d, hd, htwo⟩ := hinteger k hk 2
    have hmod := modulus_of_digits_for_two hd htwo
    refine ⟨hmod, ?_⟩
    dsimp only
    intro x hx _ p hp _ hper
    obtain ⟨ds, hds, hval⟩ := hinteger k hk x
    have hhit := finite_digits_hit_zero hmod ds hds
    rw [hval] at hhit
    exact hx.ne' (periodic_eq_zero_of_hits_zero (by norm_num) hp hper hhit)
  change (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ᶠ N : ℕ in atTop,
    (((Finset.Icc 1 N).filter (good L)).card : ℝ) / N < ε) at hsieve
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨L, hL⟩ := hsieve ε hε
  filter_upwards [hL] with N hN
  have hcard : ((Finset.Icc 1 N).filter IsTerm).card ≤
      ((Finset.Icc 1 N).filter (good L)).card := by
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hgood L k (Finset.mem_filter.mp hk).2⟩
  have hle := div_le_div_of_nonneg_right (by exact_mod_cast hcard :
    (((Finset.Icc 1 N).filter IsTerm).card : ℝ) ≤ ((Finset.Icc 1 N).filter (good L)).card)
    (Nat.cast_nonneg N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hle.trans_lt hN

end OMA.R_oeis_a110081_R1
