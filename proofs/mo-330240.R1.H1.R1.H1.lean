import OMAReductions.R_mo_330240_R1_H1_R1

/-!
Frobenius maps the row A(n) to A(4n+1) after multiplication by X^5,
as observed by @davidNbreslauer in Left to Solve desk notes #824289
and #824661. We use this row identity to transfer the forward-gap test
to every iterated base-four section of an annihilating functional.
-/
namespace MonskySupportGap
open Polynomial OMA.S_mo_330240 OMA.R_mo_330240_R1_H1_R1

private lemma coeff_triangular (j : ℕ) :
    (A (2*j+2)).coeff j = 1 ∧ ∀ k < j, (A (2*j+2)).coeff k = 0 := by
  obtain ⟨u,_,h,_⟩ := triangular j
  rw [h]
  constructor
  · simp [coeff_X_pow_mul']
  · intro k hk
    simp [coeff_X_pow_mul', Nat.not_le.mpr hk]

/-- If a coefficient functional vanishes on the even-indexed sequence,
every nonzero entry forces a second one within the next factor of two. -/
theorem annihilator_gap {b : ℕ → ZMod 2}
    (hb : ∀ j, (A (2*j+2)).sum (fun k a => a*b k) = 0)
    {j : ℕ} (nonzero : b j ≠ 0) :
    ∃ k, j < k ∧ k ≤ 2*j ∧ b k ≠ 0 := by
  classical
  by_contra! gap
  obtain ⟨pivot,below⟩ := coeff_triangular j
  have supp : j ∈ (A (2*j+2)).support := mem_support_iff.mpr (by simp [pivot])
  have test := hb j
  change ∑ k ∈ (A (2*j+2)).support, (A (2*j+2)).coeff k * b k = 0 at test
  rw [Finset.sum_eq_single j] at test
  · exact nonzero (by simpa [pivot] using test)
  · intro k hk ne
    rcases lt_or_gt_of_ne ne with h|h
    · simp [below k h]
    · have up := (le_natDegree_of_mem_supp _ hk).trans (degree_bound (2*j))
      simp [gap _ h up]
  · exact fun h => False.elim (h supp)

private lemma double_step (f : ℕ → (ZMod 2)[X]) (a b c : (ZMod 2)[X]) (h : ℕ)
    (rec : ∀ n, f (n+4*h) = a*f n + b*f (n+h) + c*f (n+2*h)) (n : ℕ) :
    f (n+8*h) = a^2*f n + b^2*f (n+2*h) + c^2*f (n+4*h) := by
  calc
    f (n+8*h) = a*f (n+4*h) + b*f ((n+h)+4*h) + c*f ((n+2*h)+4*h) := by
      simpa only [show n+4*h+4*h=n+8*h by omega,show n+4*h+h=(n+h)+4*h by omega,
        show n+4*h+2*h=(n+2*h)+4*h by omega] using rec (n+4*h)
    _ = _ := by
      conv_lhs => rw [rec n,rec (n+h),rec (n+2*h)]
      ring_nf
      simp [show (2 : (ZMod 2)[X])=0 from CharP.cast_eq_zero _ 2]

private lemma row_four (n : ℕ) : A (4*n+1) = X^5*(A n)^4 := by
  have rec₁ (i : ℕ) : A (i+4*1) = X^4*A i+X^2*A (i+1)+X*A (i+2*1) := by rfl
  have rec₂ (i : ℕ) : A (i+4*2) = X^8*A i+X^4*A (i+2)+X^2*A (i+2*2) := by
    simpa only [← pow_mul] using double_step A _ _ _ 1 rec₁ i
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      have two : (2 : (ZMod 2)[X])=0 := CharP.cast_eq_zero _ 2
      norm_num [A] <;> ring_nf <;> grind only
    | n+4 =>
      have h := double_step A _ _ _ 2 rec₂ (4*n+1)
      rw [show 4*(n+4)+1=(4*n+1)+8*2 by omega,h,
        show 4*n+1+2*2=4*(n+1)+1 by omega,show 4*n+1+4*2=4*(n+2)+1 by omega,
        ih n (by omega),ih (n+1) (by omega),ih (n+2) (by omega),A]
      rw [show 4=2*2 by decide]
      simp only [pow_mul,add_pow_char,mul_pow]
      ring

private noncomputable def frobeniusShift : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun p := X^5 * p^4
  map_add' p q := by
    rw [show 4=2*2 by decide]
    simp only [pow_mul,add_pow_char,mul_add]
  map_smul' a p := by
    have h : a=0 ∨ a=1 := by revert a; decide
    rcases h with rfl|rfl <;> simp

private noncomputable def sectionDual (L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2) :
    ℕ → ((ZMod 2)[X] →ₗ[ZMod 2] ZMod 2)
  | 0 => L
  | s+1 => (sectionDual L s).comp frobeniusShift

private theorem section_power (L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2) (s j : ℕ) :
    sectionDual L s (X^j) = L (X^((fun k : ℕ => 4*k+5)^[s] j)) := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
    change sectionDual L s (X^5*(X^j)^4) = _
    rw [←pow_mul,←pow_add,show 5+j*4=4*j+5 by omega,ih]
    rfl

private theorem section_vanish {L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2}
    (hL : ∀ n, L (A n)=0) (s n : ℕ) : sectionDual L s (A n)=0 := by
  induction s generalizing n with
  | zero => exact hL n
  | succ s ih =>
    change sectionDual L s (X^5*(A n)^4)=0
    rw [←row_four,ih]

/-- The no-gap restriction persists after any number of affine base-four
decimations. Each witness lies in the same prescribed residue class. -/
theorem decimated_gap {L : (ZMod 2)[X] →ₗ[ZMod 2] ZMod 2} (hL : ∀ n, L (A n)=0)
    (s j : ℕ) (nz : L (X^((fun k : ℕ => 4*k+5)^[s] j)) ≠ 0) :
    ∃ k, j < k ∧ k ≤ 2*j ∧ L (X^((fun k : ℕ => 4*k+5)^[s] k)) ≠ 0 := by
  have v (i : ℕ) : (A (2*i+2)).sum (fun k a => a*sectionDual L s (X^k))=0 := by
    rw [←coeff_pairing,section_vanish hL]
  simpa only [section_power] using annihilator_gap v (j:=j) (by simpa [section_power] using nz)

end MonskySupportGap

theorem OMA.solution : OMA.R_mo_330240_R1_H1_R1.H1 :=
  fun _ vanish s j nz => MonskySupportGap.decimated_gap vanish s j nz
