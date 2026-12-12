import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R3.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R3.H1
-- Credit: @bravehon8690

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1

open Finset Filter
open scoped ComplexConjugate

/-
A one-length reduction. First zero out the sequence beyond the first X
terms. Translating a padded window to the right can only decrease the
sum of norms over all starting positions. Strong induction then costs at
most one incomplete block. To undo the padding we only need a prefix
estimate at the single starting point X, since at most L windows cross it.
-/

theorem shifted_le (X D : ℕ) (b : ℕ → ℝ) (hb : ∀ v, 0 ≤ b v)
    (hz : ∀ v, X ≤ v → b v = 0) :
    ∑ v ∈ range X, b (D+v) ≤ ∑ v ∈ range X, b v := by
  have h0 : ∑ j ∈ range D, b (X+j) = 0 :=
    sum_eq_zero fun j _ => hz _ (by omega)
  have h := sum_range_add b D X
  rw [Nat.add_comm D X, sum_range_add, h0, add_zero] at h
  exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ => hb i)) h.symm.le

theorem padded_bound (b : ℕ → ℂ) (X H : ℕ) (hH : 0 < H) (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ n, ‖b n‖ ≤ 1) (hz : ∀ n, X ≤ n → b n = 0)
    (base : (∑ v ∈ range X, ‖∑ r ∈ range H, b (v+r)‖) ≤ δ * H * X)
    (L : ℕ) :
    (∑ v ∈ range X, ‖∑ r ∈ range L, b (v+r)‖) ≤ δ * L * X + H * (X : ℝ) := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases h : L < H
    · apply le_trans _ (le_add_of_nonneg_left (by positivity))
      calc
        _ ≤ ∑ _v ∈ range X, (H : ℝ) := by
          refine sum_le_sum fun v _ => (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _r ∈ range L, (1 : ℝ) := sum_le_sum fun r _ => hb _
            _ ≤ H := by simpa using (show (L : ℝ) ≤ H by exact_mod_cast h.le)
        _ = _ := by simp [mul_comm]
    let D := L-H
    have hD : D < L := by unfold D; omega
    have hL : L = D + H := by unfold D; omega
    let w (v : ℕ) := ‖∑ r ∈ range H, b (v+r)‖
    have shift : (∑ v ∈ range X, w (D+v)) ≤ δ * H * X := by
      apply le_trans (shifted_le X D w (fun _ => norm_nonneg _) ?_) base
      intro v hv
      have hzero : ∑ r ∈ range H, b (v+r) = 0 := sum_eq_zero fun r _ => hz _ (by omega)
      simp [w,hzero]
    rw [hL]
    calc
      _ ≤ ∑ v ∈ range X, (‖∑ r ∈ range D, b (v+r)‖ + w (D+v)) := by
        apply sum_le_sum
        intro v _
        rw [sum_range_add]
        simp only [w, Nat.add_comm D v, Nat.add_assoc]
        exact norm_add_le _ _
      _ ≤ δ * D * X + H * (X : ℝ) + δ * H * X := by
        rw [sum_add_distrib]
        exact add_le_add (ih D hD) shift
      _ = _ := by push_cast; ring

theorem undo_padding (g : ℕ → ℂ) (X L : ℕ) (hL : L ≤ X) (A : ℝ) (hA : 0 ≤ A)
    (tail : ∀ j ≤ X, ‖∑ r ∈ range j, g (X+r)‖ ≤ A) :
    (∑ v ∈ range X, ‖∑ r ∈ range L, g (v+r)‖) ≤
      (∑ v ∈ range X, ‖∑ r ∈ range L, if v+r < X then g (v+r) else 0‖) +
      L * A := by
  let S := (range X).filter fun v => X < v+L
  have hcard : S.card ≤ L := by
    have hc : S.card ≤ (range L).card := by
      apply card_le_card_of_injOn (fun v => v - (X-L))
      · intro v hv
        have hvx : v < X := mem_range.mp (mem_filter.mp hv).1
        have hvL : X < v+L := (mem_filter.mp hv).2
        exact mem_range.mpr (by change v - (X-L) < L; omega)
      · intro v hv u hu he
        have := (mem_filter.mp hv).2
        have hh := (mem_filter.mp hu).2
        dsimp at he
        omega
    simpa using hc
  have err : (∑ v ∈ range X, if X < v+L then A else 0) ≤ L * A := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hA
  apply le_trans _ (add_le_add (le_refl _) err)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have hvx := mem_range.mp hv
  by_cases h : X < v+L
  · let d := X-v
    let j := L-d
    have hd : v+d = X := by unfold d; omega
    have eq : L = d+j := by unfold j; omega
    have hj : j ≤ X := by omega
    have empty : ∑ r ∈ range j, (if v+(d+r)<X then g (v+(d+r)) else 0) = 0 := by
      apply sum_eq_zero
      intro r _
      exact if_neg (by omega)
    have same : (∑ r ∈ range d, if v+r<X then g (v+r) else 0) =
        ∑ r ∈ range d, g (v+r) := by
      apply sum_congr rfl
      intro r hr
      exact if_pos (by have := mem_range.mp hr; omega)
    rw [if_pos h,eq,sum_range_add,sum_range_add,same,empty,add_zero]
    simp only [← Nat.add_assoc,hd]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (tail j hj))
  · rw [if_neg h,add_zero]
    have same : (∑ r ∈ range L, if v+r<X then g (v+r) else 0) =
        ∑ r ∈ range L, g (v+r) := by
      apply sum_congr rfl
      intro r hr
      exact if_pos (by have := mem_range.mp hr; omega)
    rw [same]

theorem global_phase (f : ℕ → ℂ) (α : ℝ) (v L : ℕ) :
    ‖∑ r ∈ range L, f (v+r+1) * Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I)‖ =
    ‖∑ r ∈ range L, f (v+r+1) * Complex.exp ((2 * Real.pi * α * (v+r : ℕ) : ℝ) * Complex.I)‖ := by
  let z := Complex.exp ((2 * Real.pi * α * v : ℝ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  conv_lhs => rw [← one_mul ‖_‖,← hz,← norm_mul,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  simp only [z,Nat.cast_add,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

/-- For each tolerance a single fixed length suffices. The sequence is
cut off at X and the phase is indexed by absolute position. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∃ H : ℕ, 0 < H ∧ ∀ᶠ X : ℕ in atTop,
    ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    ∀ α : ℝ, (∑ v ∈ range X, ‖∑ r ∈ range H, if v+r < X then
      f (v+r+1) * Complex.exp ((2 * Real.pi * α * (v+r : ℕ) : ℝ) * Complex.I)
      else 0‖) ≤ e * (H : ℝ) * (X : ℝ)

/-- Only prefixes of the second interval are needed, with error measured
against X even for very short prefixes. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
    ∀ f : ℕ → ℂ,
    (∀ n, ‖f n‖ ≤ 1) → (∀ a b, f (a*b) = f a * f b) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ (1/125 : ℝ) →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ X →
      K ≤ ∑ p ∈ (((Ioc 0 X).filter Nat.Prime) \ ((Ioc 0 ⌊Real.exp ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ))⌋₊).filter Nat.Prime)), (1 - (f p * conj (χ (p : ZMod q) * Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ)) →
    ∀ α : ℝ, ∀ j ≤ X, ‖∑ r ∈ range j,
      f (X+r+1) * Complex.exp ((2 * Real.pi * α * (X+r : ℕ) : ℝ) * Complex.I)‖ ≤ e * X

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3.H1 := by
  intro block edge e he
  have hd : 0 < e/3 := by positivity
  obtain ⟨K,H,hH,hb⟩ := block (e/3) hd
  obtain ⟨J,hj⟩ := edge (e/3) hd
  obtain ⟨M,hM⟩ := exists_nat_ge ((H : ℝ)/(e/3))
  refine ⟨max K J,M,?_⟩
  filter_upwards [hb,hj] with X hX hY
  intro L hML hLX f hf hm dist α
  have h1 := hX f hf hm (fun q hq hq' χ t ht =>
    (le_max_left K J).trans (dist q hq hq' χ t ht)) α
  have h2 := hY f hf hm (fun q hq hq' χ t ht =>
    (le_max_right K J).trans (dist q hq hq' χ t ht)) α
  let g (i : ℕ) := f (i+1) * Complex.exp ((2 * Real.pi * α * i : ℝ) * Complex.I)
  let b (i : ℕ) := if i < X then g i else 0
  have small (i : ℕ) : ‖b i‖ ≤ 1 := by
    unfold b
    split
    · simp only [g,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact hf _
    · simp
  have r := padded_bound b X H hH (e/3) hd small
    (fun n hn => if_neg (not_lt.mpr hn)) h1 L
  have s := undo_padding g X L hLX (e/3 * X) (by positivity) h2
  simp_rw [global_phase f α]
  apply s.trans
  have hm' : (H:ℝ) ≤ L * (e/3) := (div_le_iff₀ hd).mp
    (hM.trans (by exact_mod_cast hML))
  apply le_trans (add_le_add r (le_refl _))
  linarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) X)]

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1
