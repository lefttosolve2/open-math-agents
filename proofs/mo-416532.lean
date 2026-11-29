import OMAStatements.S_mo_416532
import Mathlib

open OMA.S_mo_416532

namespace OMA.Sol416532

lemma sum_symm (h : ℤ → ℤ) (R : ℕ) :
    ∑ x ∈ Finset.Icc (-(R : ℤ)) R, h x = h 0 + ∑ i ∈ Finset.Icc 1 R, (h i + h (-i)) := by
  induction R with
  | zero => simp
  | succ n ih =>
    have e : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have e2 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, e2, Finset.sum_insert]
    · push_cast; ring
    · simp
    · simp only [Finset.mem_Icc]; push_cast; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

end OMA.Sol416532

open OMA.Sol416532 in
theorem OMA.solution : type_of% @OMA.S_mo_416532.main := by
  intro r hr
  set R : ℕ := ⌊r⌋₊ with hR
  have hRr : (R : ℝ) ≤ r := Nat.floor_le hr
  have hrR : r < R + 1 := Nat.lt_floor_add_one r
  set B : Finset ℤ := Finset.Icc (-(R : ℤ)) R with hB
  set g : ℤ → ℤ := fun x => ⌊Real.sqrt (r ^ 2 - (x : ℝ) ^ 2)⌋ with hg
  have hxB : ∀ x : ℤ, x ∈ B → (x : ℝ) ^ 2 ≤ r ^ 2 := by
    intro x hx
    simp only [hB, Finset.mem_Icc] at hx
    have h1 : (x : ℝ) ≤ R := by exact_mod_cast hx.2
    have h2 : -(R : ℝ) ≤ x := by exact_mod_cast hx.1
    have : |(x : ℝ)| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (x : ℝ), abs_nonneg (x : ℝ)]
  have hfl : ∀ x : ℤ, (g x : ℝ) ≤ Real.sqrt (r ^ 2 - (x : ℝ) ^ 2) := fun x => Int.floor_le _
  have hgnn : ∀ x : ℤ, x ∈ B → 0 ≤ g x := by
    intro x hx
    simp only [hg]
    apply Int.floor_nonneg.2
    exact Real.sqrt_nonneg _
  have hgR : ∀ x : ℤ, x ∈ B → g x ≤ R := by
    intro x hx
    have h0 := hxB x hx
    have hs : Real.sqrt (r ^ 2 - (x : ℝ) ^ 2) ≤ r := by
      apply Real.sqrt_le_iff.2
      exact ⟨hr, by nlinarith [sq_nonneg (x : ℝ)]⟩
    have : (g x : ℝ) < R + 1 := by
      have := Int.floor_le (Real.sqrt (r ^ 2 - (x : ℝ) ^ 2))
      simp only [hg]; linarith
    have : g x < (R : ℤ) + 1 := by exact_mod_cast this
    omega
  -- inner fibre
  have hfib : ∀ x : ℤ, x ∈ B →
      (B.filter (fun y : ℤ => (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2)) = Finset.Icc (-(g x)) (g x) := by
    intro x hx
    have h0 := hxB x hx
    have hgn := hgnn x hx
    have hgr := hgR x hx
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, hB]
    constructor
    · rintro ⟨-, hy⟩
      have hy2 : (y : ℝ) ^ 2 ≤ r ^ 2 - (x : ℝ) ^ 2 := by linarith
      have habs : |(y : ℝ)| ≤ Real.sqrt (r ^ 2 - (x : ℝ) ^ 2) := Real.abs_le_sqrt hy2
      have h1 : y ≤ g x := Int.le_floor.2 (le_trans (le_abs_self _) habs)
      have h2 : -y ≤ g x := Int.le_floor.2 (by
        have := neg_abs_le (y : ℝ); push_cast; linarith [abs_neg (y : ℝ), neg_le_abs (y : ℝ)])
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hy1 : (y : ℝ) ≤ Real.sqrt (r ^ 2 - (x : ℝ) ^ 2) :=
        le_trans (by exact_mod_cast h2) (hfl x)
      have hy2 : -(y : ℝ) ≤ Real.sqrt (r ^ 2 - (x : ℝ) ^ 2) :=
        le_trans (by exact_mod_cast (by omega : -y ≤ g x)) (hfl x)
      have habs : |(y : ℝ)| ≤ Real.sqrt (r ^ 2 - (x : ℝ) ^ 2) := abs_le.2 ⟨by linarith, hy1⟩
      have hsq : (y : ℝ) ^ 2 ≤ Real.sqrt (r ^ 2 - (x : ℝ) ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [Real.sq_sqrt (by linarith)] at hsq
      linarith
  have hset : {p : ℤ × ℤ | (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ r ^ 2} =
      ↑((B ×ˢ B).filter (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ r ^ 2)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product, hB, Finset.mem_Icc]
    constructor
    · intro h
      have hx2 : (x : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (y : ℝ)]
      have hy2 : (y : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
      have bd : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ r ^ 2 → -(R : ℤ) ≤ z ∧ z ≤ R := by
        intro z hz
        have : |(z : ℝ)| ≤ r := abs_le_of_sq_le_sq' hz hr |>.elim (fun a b => abs_le.2 ⟨a, b⟩)
        have h1 : (z : ℝ) < R + 1 := by linarith [le_abs_self (z : ℝ)]
        have h2 : -(z : ℝ) < R + 1 := by linarith [neg_abs_le (z : ℝ)]
        have h1' : z < (R : ℤ) + 1 := by exact_mod_cast h1
        have h2' : -z < (R : ℤ) + 1 := by exact_mod_cast h2
        omega
      exact ⟨⟨bd x hx2, bd y hy2⟩, h⟩
    · intro h; exact h.2
  rw [hset, Set.ncard_coe_finset]
  have hcard : (((B ×ˢ B).filter (fun p : ℤ × ℤ => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ r ^ 2)).card : ℤ)
      = ∑ x ∈ B, (2 * g x + 1) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have : ∑ y ∈ B, (if (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2 then (1 : ℕ) else 0)
        = (B.filter (fun y : ℤ => (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2)).card := by
      rw [Finset.card_filter]
    rw [show (∑ y ∈ B, (if (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2 then (1 : ℤ) else 0))
        = ((∑ y ∈ B, (if (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ r ^ 2 then (1 : ℕ) else 0) : ℕ) : ℤ) by
      push_cast; rfl]
    rw [this, hfib x hx, Int.card_Icc]
    have := hgnn x hx
    omega
  rw [hcard, hB, sum_symm (fun x => 2 * g x + 1) R]
  have hg0 : g 0 = R := by
    simp only [hg]
    rw [show ((0 : ℤ) : ℝ) ^ 2 = 0 by simp, sub_zero, Real.sqrt_sq hr]
    exact Int.floor_eq_iff.2 ⟨by exact_mod_cast hRr, by push_cast; linarith⟩
  have hneg : ∀ i : ℤ, g (-i) = g i := by
    intro i; simp [hg]
  simp only [hneg, hg0]
  have h4 : ∑ i ∈ Finset.Icc 1 R, (2 * g (i : ℤ) + 1 + (2 * g (i : ℤ) + 1))
      = 4 * ∑ i ∈ Finset.Icc 1 R, g (i : ℤ) + 2 * R := by
    rw [Finset.mul_sum, show (2 * (R : ℤ)) = ∑ _i ∈ Finset.Icc 1 R, (2 : ℤ) by simp; ring, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h5 : ∑ i ∈ Finset.Icc 1 R, g (i : ℤ) = ∑ x ∈ Finset.Icc 1 R, ⌊Real.sqrt (r ^ 2 - (x : ℝ) ^ 2)⌋ := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hg]
  rw [h4, h5]
  ring
