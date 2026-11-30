import OMAStatements.S_mo_412908
import Mathlib

open OMA.S_mo_412908

namespace OMA.S18_412908
open Matrix MeasureTheory

lemma odd_root {n : ℕ} (hn : Odd n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ a b : ℝ, (a, b) ≠ (0, 0) ∧ (a • A + b • B).det = 0 := by
  let g : ℝ → ℝ := fun t => (Real.cos t • A + Real.sin t • B).det
  have hg : Continuous g := by
    apply Continuous.matrix_det
    fun_prop
  have h0 : g Real.pi = - g 0 := by
    simp only [g, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, neg_smul, one_smul,
      zero_smul, add_zero, det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  have hmem : (0 : ℝ) ∈ Set.uIcc (g 0) (g Real.pi) := by
    rw [h0, Set.mem_uIcc]
    rcases le_total 0 (g 0) with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := Real.pi) hg.continuousOn hmem
  refine ⟨Real.cos t, Real.sin t, ?_, ht⟩
  intro h
  simp only [Prod.mk.injEq] at h
  have := Real.cos_sq_add_sin_sq t
  rw [h.1, h.2] at this
  norm_num at this

lemma even_ex (k : ℕ) : ∃ A B : Matrix (Fin (k + k)) (Fin (k + k)) ℝ, AllInvertible A B := by
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  let J0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := fromBlocks 0 (-1) 1 0
  have hJ0 : J0 * J0 = -1 := by
    simp only [J0, fromBlocks_multiply]
    simp [fromBlocks_neg, ← fromBlocks_one]
  let J := Matrix.reindexAlgEquiv ℝ ℝ e J0
  have hJ : J * J = -1 := by
    simp only [J, ← map_mul, hJ0, map_neg, map_one]
  refine ⟨1, J, ?_⟩
  intro a b hab
  have hprod : (a • (1 : Matrix _ _ ℝ) + b • J) * (a • 1 - b • J) = (a ^ 2 + b ^ 2) • 1 := by
    simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hJ, smul_neg, smul_one_mul,
      mul_smul_comm]
    rw [smul_mul_assoc, hJ]
    module
  have hpos : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    apply hab
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [ha, hb]
  intro hdet
  have := congrArg Matrix.det hprod
  rw [det_mul, hdet, zero_mul, det_smul, det_one, mul_one] at this
  exact pow_ne_zero _ hpos this.symm

lemma part1 (n : ℕ) : (∃ A B : Matrix (Fin n) (Fin n) ℝ, AllInvertible A B) ↔ Even n := by
  constructor
  · rintro ⟨A, B, h⟩
    by_contra hn
    rw [Nat.not_even_iff_odd] at hn
    obtain ⟨a, b, hab, hd⟩ := odd_root hn A B
    exact h a b hab hd
  · rintro ⟨k, rfl⟩
    exact even_ex k

lemma cont0 (n : ℕ) : Continuous fun p : Fin 2 → Fin n → Fin n → ℝ =>
    (Matrix.of (p 0) : Matrix (Fin n) (Fin n) ℝ) := continuous_apply 0

lemma cont1 (n : ℕ) : Continuous fun p : Fin 2 → Fin n → Fin n → ℝ =>
    (Matrix.of (p 1) : Matrix (Fin n) (Fin n) ℝ) := continuous_apply 1

lemma openpos (n : ℕ) : (volume : Measure (Fin 2 → Fin n → Fin n → ℝ)).IsOpenPosMeasure := by
  haveI h1 : (volume : Measure (Fin n → ℝ)).IsOpenPosMeasure := by
    rw [volume_pi]; infer_instance
  haveI h2 : (volume : Measure (Fin n → Fin n → ℝ)).IsOpenPosMeasure := by
    rw [volume_pi]; infer_instance
  rw [volume_pi]; infer_instance

lemma part3 (n : ℕ) (hn : 1 ≤ n) :
    0 < volume {p : Fin 2 → Fin n → Fin n → ℝ |
        ¬ AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
  let T : Set (Fin 2 → Fin n → Fin n → ℝ) :=
    {p | (Matrix.of (p 0)).det * (Matrix.of (p 1)).det < 0}
  have hT : IsOpen T := by
    apply isOpen_lt _ continuous_const
    exact ((cont0 n).matrix_det).mul ((cont1 n).matrix_det)
  have hsub : T ⊆ {p : Fin 2 → Fin n → Fin n → ℝ |
        ¬ AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
    intro p hp h
    set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (p 0)
    set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (p 1)
    let g : ℝ → ℝ := fun t => ((1 - t) • A + t • B).det
    have hg : Continuous g := by
      apply Continuous.matrix_det
      fun_prop
    have g0 : g 0 = A.det := by simp [g]
    have g1 : g 1 = B.det := by simp [g]
    have hmem : (0 : ℝ) ∈ Set.uIcc (g 0) (g 1) := by
      rw [g0, g1, Set.mem_uIcc]
      have hp' : A.det * B.det < 0 := hp
      rcases lt_or_ge 0 A.det with h1 | h1
      · right
        constructor
        · by_contra h2; push_neg at h2; nlinarith
        · exact h1.le
      · left
        constructor
        · exact h1
        · by_contra h2; push_neg at h2; nlinarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := 1) hg.continuousOn hmem
    apply h (1 - t) t _ ht
    intro h0
    simp only [Prod.mk.injEq] at h0
    linarith [h0.1, h0.2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let d : Fin (m + 1) → ℝ := fun i => if i = 0 then -1 else 1
  let p : Fin 2 → Fin (m + 1) → Fin (m + 1) → ℝ :=
    ![(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), Matrix.diagonal d]
  have hp : p ∈ T := by
    show (Matrix.of (p 0)).det * (Matrix.of (p 1)).det < 0
    rw [show Matrix.of (p 0) = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) from rfl,
      show Matrix.of (p 1) = Matrix.diagonal d from rfl, det_one, det_diagonal,
      Fin.prod_univ_succ]
    simp [d]
  haveI := openpos (m + 1)
  exact lt_of_lt_of_le (hT.measure_pos volume ⟨p, hp⟩) (measure_mono hsub)

lemma part2 (n : ℕ) (hn : Even n) :
    0 < volume {p : Fin 2 → Fin n → Fin n → ℝ |
        AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
  let F : (Fin 2 → Fin n → Fin n → ℝ) × Metric.sphere (0 : ℝ × ℝ) 1 → ℝ := fun q =>
    ((q.2.1.1) • (Matrix.of (q.1 0)) + (q.2.1.2) • (Matrix.of (q.1 1))).det
  have hF : Continuous F := by
    apply Continuous.matrix_det
    apply Continuous.add
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).smul
        ((cont0 n).comp continuous_fst)
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).smul
        ((cont1 n).comp continuous_fst)
  let U : Set (Fin 2 → Fin n → Fin n → ℝ) := {p | ∀ v : Metric.sphere (0 : ℝ × ℝ) 1, F (p, v) ≠ 0}
  have hU : IsOpen U := by
    have hc : IsClosed (Prod.fst '' {q | F q = 0}) :=
      isClosedMap_fst_of_compactSpace _ (isClosed_eq hF continuous_const)
    have : U = (Prod.fst '' {q | F q = 0})ᶜ := by
      ext p
      simp only [U, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, Prod.exists,
        exists_and_right, exists_eq_right, not_exists]
    rw [this]
    exact hc.isOpen_compl
  have hsub : U ⊆ {p : Fin 2 → Fin n → Fin n → ℝ |
        AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
    intro p hp a b hab
    have hr : 0 < ‖(a, b)‖ := norm_pos_iff.mpr hab
    set r := ‖(a, b)‖
    have hv : ‖r⁻¹ • (a, b)‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    have h1 := hp ⟨r⁻¹ • (a, b), by simpa using hv⟩
    simp only [F, Prod.smul_mk, smul_eq_mul] at h1
    have : a • Matrix.of (p 0) + b • Matrix.of (p 1) =
        r • ((r⁻¹ * a) • Matrix.of (p 0) + (r⁻¹ * b) • Matrix.of (p 1)) := by
      rw [smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr.ne',
        one_mul, one_mul]
    rw [this, det_smul]
    exact mul_ne_zero (pow_ne_zero _ hr.ne') h1
  obtain ⟨A, B, hAB⟩ := (part1 n).mpr hn
  let p : Fin 2 → Fin n → Fin n → ℝ := ![A, B]
  have hp : p ∈ U := by
    intro v
    apply hAB v.1.1 v.1.2
    intro h0
    have hv := v.2
    rw [mem_sphere_zero_iff_norm] at hv
    have : v.1 = 0 := Prod.ext (by simpa using congrArg Prod.fst h0)
      (by simpa using congrArg Prod.snd h0)
    rw [this, norm_zero] at hv
    exact zero_ne_one hv
  haveI := openpos n
  exact lt_of_lt_of_le (hU.measure_pos volume ⟨p, hp⟩) (measure_mono hsub)

end OMA.S18_412908

theorem OMA.solution : type_of% @OMA.S_mo_412908.main := by
  exact ⟨OMA.S18_412908.part1, OMA.S18_412908.part2, OMA.S18_412908.part3⟩
