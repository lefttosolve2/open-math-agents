import Research.ManyFactorsAtBoundedBases
import Research.SquareValuePeriod

/-! Simultaneous large prime factors in rectangular arrays of bases and exponent offsets. -/

namespace RectangularPrimeFactors
open Finset ManyFactorsAtBoundedBases

private theorem common_step (R : Finset (ℕ × ℕ)) (h : ℕ)
    (hR : ∀ x ∈ R, 2 ≤ x.1) (hh : 2 ≤ h) :
    ∃ T > 0, ∀ x ∈ R, ∀ t, value (h+t*T+x.2) x.1 ≡ value (h+x.2) x.1
      [MOD (value (h+x.2) x.1)^2] := by
  classical
  let per (x : ℕ × ℕ) := if ha : 2 ≤ x.1 then
    (SquareValuePeriod.value_period x.1 (h+x.2) ha (by omega)).choose else 1
  have spec (x : ℕ × ℕ) (hx : x ∈ R) : 0 < per x ∧
      ∀ t, value (h+x.2+t*per x) x.1 ≡ value (h+x.2) x.1 [MOD (value (h+x.2) x.1)^2] := by
    simpa only [per,dif_pos (hR x hx),value] using (SquareValuePeriod.value_period x.1 (h+x.2) (hR x hx) (by omega)).choose_spec
  let T := ∏ x ∈ R, per x
  refine ⟨T,prod_pos (fun x hx => (spec x hx).1),fun x hx t => ?_⟩
  obtain ⟨u,hu⟩ : per x ∣ T := dvd_prod_of_mem per hx
  have eqn : h+t*T+x.2 = h+x.2+(t*u)*per x := by rw [hu]; ring
  rw [eqn]
  exact (spec x hx).2 _

private theorem anchor (R : Finset (ℕ × ℕ)) (hR : ∀ x ∈ R, 2 ≤ x.1)
    (k lower : ℕ) : ∃ h ≥ max 2 lower, ∀ x ∈ R, k ≤ (value (h+x.2) x.1).primeFactors.card := by
  induction k with
  | zero => exact ⟨_,le_rfl,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨h,hh,hgood⟩ := ih
    have h2 : 2 ≤ h := (le_max_left _ _).trans hh
    obtain ⟨T,hT,hs⟩ := common_step R h hR h2
    refine ⟨h+T,by omega,fun x hx => ?_⟩
    have he := hs x hx 1
    rw [one_mul] at he
    have hlt : value (h+x.2) x.1 < value (h+T+x.2) x.1 :=
      BoundedBaseObstruction.value_strict_exp (hR x hx) (by omega) (by omega)
    exact Nat.succ_le_of_lt ((hgood x hx).trans_lt (factor_gain (Nat.succ_pos _) hlt he))

private theorem large_factors {s : Finset ℕ} {B k : ℕ} (h : k+(B+1) ≤ s.card) :
    k ≤ (s.filter (fun q => B<q)).card := by
  have hs := s.card_filter_add_card_filter_not (fun q => B < q)
  have sub : (s.filter (fun q => ¬ B<q)) ⊆ range (B+1) := by
    intro q hq
    exact mem_range.mpr (by have := (mem_filter.mp hq).2; omega)
  have hc := Finset.card_le_card sub
  rw [card_range] at hc
  omega

/-- Along one progression of starting exponents, every selected pair of a base
and an offset has at least k distinct prime factors exceeding B. -/
theorem finite_patterns (R : Finset (ℕ × ℕ)) (k B lower : ℕ)
    (hR : ∀ x ∈ R, 2 ≤ x.1) :
    ∃ h ≥ lower, ∃ T > 0, ∀ t : ℕ, ∀ x ∈ R,
      k ≤ ((value (h+t*T+x.2) x.1).primeFactors.filter (fun q => B<q)).card := by
  obtain ⟨h,hh,hgood⟩ := anchor R hR (k+(B+1)) lower
  obtain ⟨T,hT,hs⟩ := common_step R h hR ((le_max_left _ _).trans hh)
  refine ⟨h,(le_max_right _ _).trans hh,T,hT,fun t x hx => large_factors ?_⟩
  have hd := ((hs x hx t).dvd_iff (dvd_pow_self (value (h+x.2) x.1) (by decide : 2 ≠ 0))).mpr dvd_rfl
  exact (hgood x hx).trans (card_le_card (Nat.primeFactors_mono hd (Nat.succ_ne_zero _)))

/-- Arbitrarily far out there are periodically recurring runs of length L in
which all bases from two to A yield values with k distinct prime factors above B. -/
theorem runs (A L k B lower : ℕ) :
    ∃ h ≥ lower, ∃ T > 0, ∀ t j : ℕ, j < L → ∀ a, 2 ≤ a → a ≤ A →
      k ≤ (((h+t*T+j)*(a^(h+t*T+j)-1)+1).primeFactors.filter (fun q => B<q)).card := by
  let R := (Icc 2 A) ×ˢ range L
  obtain ⟨h,hl,T,hT,hf⟩ := finite_patterns R k B lower
    (fun _ hx => (mem_Icc.mp (mem_product.mp hx).1).1)
  exact ⟨h,hl,T,hT,fun t j hj a ha hA =>
    hf t (a,j) (mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hA⟩,mem_range.mpr hj⟩)⟩

#print axioms finite_patterns
#print axioms runs
end RectangularPrimeFactors
