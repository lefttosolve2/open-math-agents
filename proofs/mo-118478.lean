import OMAStatements.S_mo_118478
import Mathlib

open Fin.NatCast Fin.CommRing

theorem OMA.aux_mulVec (n : ℕ) (d v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (Matrix.diagonal d * OMA.S_mo_118478.cyc n).mulVec v i = d i * v (i - 1) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  congr 1
  have h : ∀ j : Fin (n + 1), (i = j + 1) ↔ (j = i - 1) := fun j => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp [OMA.S_mo_118478.cyc, Matrix.mulVec, dotProduct, h]

theorem OMA.aux_spec (n : ℕ) (d : Fin (n + 1) → ℂ) (hd : ∀ i, d i ≠ 0) :
    OMA.S_mo_118478.spec (Matrix.diagonal d * OMA.S_mo_118478.cyc n) =
      {μ : ℂ | μ ^ (n + 1) = ∏ i, d i} := by
  ext μ
  simp only [OMA.S_mo_118478.spec, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hM⟩
    have hE : ∀ i, d i * v (i - 1) = μ * v i := fun i => by
      have := congrFun hM i
      rw [OMA.aux_mulVec] at this
      simpa using this
    have hstep : ∀ i, v (i - 1) ≠ 0 → v i ≠ 0 := by
      intro i h1 h2
      have := hE i
      rw [h2, mul_zero] at this
      exact (mul_ne_zero (hd i) h1) this
    obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have hall : ∀ k : ℕ, v (i0 + (k : Fin (n + 1))) ≠ 0 := by
      intro k
      induction k with
      | zero => simpa using hi0
      | succ k ih =>
        apply hstep
        have : i0 + ((k + 1 : ℕ) : Fin (n + 1)) - 1 = i0 + (k : Fin (n + 1)) := by
          push_cast; ring
        rw [this]; exact ih
    have hall' : ∀ j, v j ≠ 0 := by
      intro j
      have := hall (j - i0).val
      rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
    have hprod : ∏ i, (d i * v (i - 1)) = ∏ i, (μ * v i) :=
      Finset.prod_congr rfl (fun i _ => hE i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hprod
    have hre : ∏ i, v (i - 1) = ∏ i, v i := Equiv.prod_comp (Equiv.subRight 1) v
    rw [hre] at hprod
    have hne : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hall' i)
    exact (mul_right_cancel₀ hne hprod).symm
  · intro hμ
    have hP : ∏ i, d i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_pow (Nat.succ_ne_zero n)] at hμ
      exact hP hμ.symm
    have hw : ∃ w : ℕ → ℂ, w 0 = d 0 / μ ∧
        (∀ k, w (k + 1) = d ((k + 1 : ℕ) : Fin (n + 1)) / μ * w k) ∧ w n = 1 := by
      refine ⟨fun k => (∏ j ∈ Finset.range (k + 1), d (j : Fin (n + 1))) / μ ^ (k + 1), ?_, ?_, ?_⟩
      · simp
      · intro k
        simp only
        rw [Finset.prod_range_succ _ (k + 1), pow_succ _ (k + 1)]
        field_simp
      · simp only
        rw [hμ, ← Fin.prod_univ_eq_prod_range (fun j => d (j : Fin (n + 1))) (n + 1)]
        simp only [Fin.cast_val_eq_self]
        exact div_self hP
    obtain ⟨w, hw0, hwsucc, hwn⟩ := hw
    refine ⟨fun i => w i.val, ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp [hw0, hd 0, hμ0] at this
    · funext i
      rw [OMA.aux_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Fin.coe_sub_one]
      split_ifs with hi
      · subst hi
        simp only [Fin.val_zero, hwn, hw0]
        field_simp
      · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 :=
          Nat.exists_eq_succ_of_ne_zero (fun h => hi (Fin.ext h))
        rw [hk, Nat.add_sub_cancel, hwsucc]
        have : ((k + 1 : ℕ) : Fin (n + 1)) = i := by
          rw [← hk]; exact Fin.cast_val_eq_self i
        rw [this]; field_simp

theorem OMA.aux_roots (n : ℕ) (a w : ℂ) (ha : a ≠ 0) (hw : IsPrimitiveRoot w (n + 1)) :
    {z : ℂ | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a} =
      {μ : ℂ | μ ^ (n + 1) = a ^ (n + 1)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨k, -, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hw.pow_eq_one, one_pow, one_mul]
  · intro hz
    have h1 : (z / a) ^ (n + 1) = 1 := by
      rw [div_pow, hz, div_self (pow_ne_zero _ ha)]
    obtain ⟨i, hi, hi2⟩ := hw.eq_pow_of_pow_eq_one h1
    have hza : z = w ^ i * a := by
      rw [hi2]; field_simp
    by_cases h0 : i = 0
    · subst h0
      refine ⟨n + 1, ⟨by omega, le_refl _⟩, ?_⟩
      rw [hw.pow_eq_one, hza, pow_zero]
    · exact ⟨i, ⟨by omega, by omega⟩, hza⟩

theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, d i) (Nat.succ_pos n)
    have hna : ‖a‖ = 1 := by
      have : ‖a‖ ^ (n + 1) = 1 := by
        rw [← norm_pow, ha, norm_prod]
        simp [hd]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) (Nat.succ_ne_zero n)).mp this
    have ha0 : a ≠ 0 := fun h => by simp [h] at hna
    have hw := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
    refine ⟨a, _, hna, hw, ?_⟩
    rw [OMA.aux_spec n d hd0, OMA.aux_roots n a _ ha0 hw, ha]
  · rintro ⟨a, w, ha, hw, rfl⟩
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    refine ⟨fun _ => a, fun _ => ha, ?_⟩
    rw [OMA.aux_spec n _ (fun _ => ha0), OMA.aux_roots n a w ha0 hw]
    simp
