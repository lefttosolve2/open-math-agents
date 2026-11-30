import OMAStatements.S_mo_118478
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

-- Problem: spectra of D U for the cyclic permutation U and diagonal unitary D (MathOverflow 118478)
-- Credit: @yhay81
-- (D U v)_i = d_i v_(i-1). Going once around the cycle, an eigenvalue mu satisfies
-- mu^(n+1) = prod d; conversely v_k = (d_1 ... d_k) / mu^k is an eigenvector. So spec(DU) is the
-- set of (n+1)-th roots of prod d, i.e. {w^k a} with a^(n+1) = prod d and w primitive.

namespace OMA.P118478

open OMA.S_mo_118478 Fin.NatCast

theorem mulVec_apply {n : ℕ} (d v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((Matrix.diagonal d * cyc n).mulVec v) i = d i * v (i - 1) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  congr 1
  simp only [Matrix.mulVec, dotProduct, cyc, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have : ∀ j : Fin (n + 1), (i = j + 1) ↔ (j = i - 1) := by
    intro j; constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem zero_sub_one (n : ℕ) : ((0 : Fin (n + 1)) - 1).val = n := by
  rcases n with _ | n
  · rfl
  · simp [Fin.sub_def]

theorem prod_shift {n : ℕ} (d : Fin (n + 1) → ℂ) :
    (∏ t ∈ Finset.range n, d ((t + 1 : ℕ) : Fin (n + 1))) * d 0 = ∏ i, d i := by
  rw [show ∏ i, d i = ∏ i : Fin (n + 1), d ((i : ℕ) : Fin (n + 1)) by simp,
    Fin.prod_univ_eq_prod_range (fun t => d (t : Fin (n + 1))) (n + 1),
    Finset.prod_range_succ' (fun t => d (t : Fin (n + 1))) n]
  simp

theorem prod_sub {n : ℕ} (d : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∏ t ∈ Finset.range (n + 1), d (i - (t : Fin (n + 1))) = ∏ j, d j := by
  rw [← Fin.prod_univ_eq_prod_range (fun t => d (i - (t : Fin (n + 1)))) (n + 1)]
  simp only [Fin.cast_val_eq_self]
  exact Fintype.prod_equiv (Equiv.subLeft i) _ _ (fun _ => rfl)

theorem spec_eq {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) :
    spec (Matrix.diagonal d * cyc n) = {μ | μ ^ (n + 1) = ∏ i, d i} := by
  have hP : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hd i)
  ext μ
  constructor
  · rintro ⟨v, hv0, hv⟩
    have he : ∀ i, μ * v i = d i * v (i - 1) := by
      intro i
      have := congrFun hv i
      rw [mulVec_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    have key : ∀ k : ℕ, ∀ i, μ ^ k * v i =
        (∏ t ∈ Finset.range k, d (i - (t : Fin (n + 1)))) * v (i - (k : Fin (n + 1))) := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [pow_succ', mul_assoc, ih i, Finset.prod_range_succ, mul_left_comm, he,
          Nat.cast_succ, sub_add_eq_sub_sub]
        ring
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    have := key (n + 1) i
    rw [prod_sub, Fin.natCast_self, sub_zero] at this
    exact mul_right_cancel₀ hi this
  · intro hμ
    change μ ^ (n + 1) = _ at hμ
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hμ
      exact hP hμ.symm
    let w : ℕ → ℂ := fun k => (∏ t ∈ Finset.range k, d ((t + 1 : ℕ) : Fin (n + 1))) / μ ^ k
    refine ⟨fun i => w i.val, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp [w] at this
    · funext i
      rw [mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi
        rw [zero_sub_one]
        have hs := prod_shift d
        simp only [w, Fin.val_zero, Finset.range_zero, Finset.prod_empty, pow_zero, div_one,
          mul_one]
        field_simp
        linear_combination hs - hμ
      · rw [Fin.val_sub_one_of_ne_zero hi]
        obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by
          have := Fin.val_ne_zero_iff.2 hi
          omega⟩
        have hik : ((k + 1 : ℕ) : Fin (n + 1)) = i := by
          rw [← hk, Fin.cast_val_eq_self]
        rw [hk, Nat.add_sub_cancel]
        simp only [w, Finset.prod_range_succ, hik]
        field_simp
        ring

theorem roots_eq {n : ℕ} (a w : ℂ) (ha : a ≠ 0) (hw : IsPrimitiveRoot w (n + 1)) :
    {μ : ℂ | μ ^ (n + 1) = a ^ (n + 1)} = {z | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} := by
  ext z
  constructor
  · intro h
    have h1 : (z / a) ^ (n + 1) = 1 := by
      rw [div_pow, Set.mem_setOf_eq.mp h, div_self (pow_ne_zero _ ha)]
    obtain ⟨i, hi, hwi⟩ := hw.eq_pow_of_pow_eq_one h1
    have hz : z = w ^ i * a := by rw [hwi]; field_simp
    by_cases h0 : i = 0
    · refine ⟨n + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, ?_⟩
      rw [hw.pow_eq_one, hz, h0, pow_zero]
    · exact ⟨i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hz⟩
  · rintro ⟨k, -, rfl⟩
    show (w ^ k * a) ^ (n + 1) = a ^ (n + 1)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hw.pow_eq_one, one_pow, one_mul]

end OMA.P118478

open OMA.S_mo_118478 OMA.P118478 in
theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  ext s
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
    have hP : ‖∏ i, d i‖ = 1 := by rw [norm_prod]; simp [hd]
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, d i) (Nat.succ_pos n)
    have ha1 : ‖a‖ = 1 := by
      have : ‖a‖ ^ (n + 1) = 1 := by rw [← norm_pow, ha, hP]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by omega)).1 this
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha1
    refine ⟨a, _, ha1, Complex.isPrimitiveRoot_exp (n + 1) (by omega), ?_⟩
    rw [spec_eq d hd0, ← ha]
    exact roots_eq a _ ha0 (Complex.isPrimitiveRoot_exp (n + 1) (by omega))
  · rintro ⟨a, w, ha, hw, rfl⟩
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    classical
    let d : Fin (n + 1) → ℂ := Function.update (fun _ => 1) 0 (a ^ (n + 1))
    have hd : ∀ i, ‖d i‖ = 1 := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [d, ha]
      · simp [d, Function.update_of_ne hi]
    refine ⟨d, hd, ?_⟩
    have hprod : ∏ i, d i = a ^ (n + 1) := by
      simp only [d]
      rw [Finset.prod_update_of_mem (Finset.mem_univ 0)]
      simp
    rw [spec_eq d (fun i h => by simpa [h] using hd i), hprod]
    exact (roots_eq a w ha0 hw).symm
