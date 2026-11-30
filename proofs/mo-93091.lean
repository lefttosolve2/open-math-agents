import OMAStatements.S_mo_93091
import Mathlib

open Matrix
open scoped BigOperators

namespace OMA_mo_93091

inductive BlockIdx (n : ℕ) where
  | off (j i : Fin (n + 1)) (h : i < j) : BlockIdx n
  | diag (k : Fin (n + 1)) : BlockIdx n
  | last : BlockIdx n
  deriving DecidableEq

/-- Embed `BlockIdx n` into `ℕ ×ₗ (ℕ ×ₗ ℕ)` to induce a clean `LinearOrder` and `Fintype`. -/
private def idxKey {n : ℕ} : BlockIdx n → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | .off j i _ => toLex (0, toLex (n - j.val, i.val))
  | .diag k => toLex (1, toLex (k.val, 0))
  | .last => toLex (2, toLex (0, 0))

private lemma idxKey_injective (n : ℕ) : Function.Injective (@idxKey n) := by
  intro a b h
  cases a with
  | off j₁ i₁ h₁ =>
    cases b with
    | off j₂ i₂ h₂ =>
      simp only [idxKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      have hj₁ := j₁.isLt
      have hj₂ := j₂.isLt
      have hj : j₁ = j₂ := Fin.ext (by omega)
      have hi : i₁ = i₂ := Fin.ext h.2.2
      subst hj; subst hi; rfl
    | diag _ => simp [idxKey] at h
    | last => simp [idxKey] at h
  | diag k₁ =>
    cases b with
    | off _ _ _ => simp [idxKey] at h
    | diag k₂ =>
      simp only [idxKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      exact congrArg BlockIdx.diag (Fin.ext h.2.1)
    | last => simp [idxKey] at h
  | last =>
    cases b with
    | off _ _ _ => simp [idxKey] at h
    | diag _ => simp [idxKey] at h
    | last => rfl

private instance (n : ℕ) : LinearOrder (BlockIdx n) :=
  LinearOrder.lift' idxKey (idxKey_injective n)

private instance (n : ℕ) : OrderTop (BlockIdx n) where
  top := .last
  le_top x := by
    change idxKey x ≤ idxKey BlockIdx.last
    cases x <;> simp [idxKey, Prod.Lex.le_iff]

private def equivSum (n : ℕ) :
    BlockIdx n ≃ ({p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1} ⊕ Fin (n + 1)) ⊕ Unit where
  toFun
    | .off j i h => Sum.inl (Sum.inl ⟨(j, i), h⟩)
    | .diag k => Sum.inl (Sum.inr k)
    | .last => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl ⟨(j, i), h⟩) => .off j i h
    | Sum.inl (Sum.inr k) => .diag k
    | Sum.inr () => .last
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨⟨j, i⟩, h⟩ | k) | ⟨⟩ <;> rfl

private instance (n : ℕ) : Fintype (BlockIdx n) :=
  Fintype.ofEquiv _ (equivSum n).symm

private lemma lt_off_off {n : ℕ} {j₁ i₁ j₂ i₂ : Fin (n + 1)} {h₁ : i₁ < j₁} {h₂ : i₂ < j₂} :
    BlockIdx.off j₁ i₁ h₁ < BlockIdx.off j₂ i₂ h₂ ↔ j₂ < j₁ ∨ (j₁ = j₂ ∧ i₁ < i₂) := by
  change idxKey (BlockIdx.off j₁ i₁ h₁) < idxKey (BlockIdx.off j₂ i₂ h₂) ↔ _
  simp only [idxKey, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, false_or, true_and]
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; exact Fin.lt_def.mpr (by omega)
    · right; exact ⟨Fin.ext (by omega), Fin.lt_def.mpr h2⟩
  · rintro (h | ⟨rfl, h⟩)
    · left; have := Fin.lt_def.mp h; omega
    · right; exact ⟨rfl, Fin.lt_def.mp h⟩

private lemma off_lt_diag {n : ℕ} (j i : Fin (n + 1)) (h : i < j) (k : Fin (n + 1)) :
    BlockIdx.off j i h < BlockIdx.diag k := by
  change idxKey (BlockIdx.off j i h) < idxKey (BlockIdx.diag k)
  simp only [idxKey, Prod.Lex.lt_iff, ofLex_toLex]
  left; omega

private lemma lt_diag_diag {n : ℕ} {k₁ k₂ : Fin (n + 1)} :
    BlockIdx.diag k₁ < BlockIdx.diag k₂ ↔ k₁ < k₂ := by
  change idxKey (BlockIdx.diag k₁) < idxKey (BlockIdx.diag k₂) ↔ _
  simp only [idxKey, Prod.Lex.lt_iff, ofLex_toLex, lt_self_iff_false, false_or, true_and,
    and_false, or_false, Fin.lt_def]

private lemma lt_last_of_ne {n : ℕ} {x : BlockIdx n} (hx : x ≠ .last) : x < .last :=
  lt_of_le_of_ne le_top hx

private noncomputable def embedMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (BlockIdx n) (BlockIdx n) ℝ
  | .off j₁ i₁ _, .off j₂ i₂ _ => if j₁ = j₂ then (A j₁ j₁)⁻¹ * A i₁ i₂ else 0
  | .off j i _, .last => (A j j)⁻¹ * A i j
  | .diag k₁, .diag k₂ => if k₁ = k₂ then 1 else 0
  | .diag k, .last => Real.log (A k k)
  | .last, .last => 1
  | _, _ => 0

private lemma embedMat_one (n : ℕ) : embedMat (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
  ext x y
  cases x with
  | off j₁ i₁ h₁ =>
    cases y with
    | off j₂ i₂ h₂ =>
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hi : i₁ = i₂
        · subst hi; simp [embedMat]
        · simp [embedMat, Matrix.one_apply, hi]
      · simp [embedMat, Matrix.one_apply, hj]
    | diag _ => simp [embedMat, Matrix.one_apply]
    | last => simp [embedMat, Matrix.one_apply, ne_of_lt h₁]
  | diag k₁ =>
    cases y with
    | off _ _ _ => simp [embedMat, Matrix.one_apply]
    | diag k₂ =>
      by_cases hk : k₁ = k₂
      · subst hk; simp [embedMat]
      · simp [embedMat, Matrix.one_apply, hk]
    | last => simp [embedMat, Matrix.one_apply]
  | last =>
    cases y with
    | off _ _ _ => simp [embedMat, Matrix.one_apply]
    | diag _ => simp [embedMat, Matrix.one_apply]
    | last => simp [embedMat]

private lemma posUpper_mul_diag {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : OMA.S_mo_93091.PositiveUpper A) (hB : OMA.S_mo_93091.PositiveUpper B)
    (j : Fin (n + 1)) : (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with h | h
    · rw [hA.1 j k h, zero_mul]
    · rw [hB.1 k j h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma sum_blockIdx {n : ℕ} (g : BlockIdx n → ℝ) :
    ∑ z : BlockIdx n, g z =
      (∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1}, g (.off p.1.1 p.1.2 p.2)) +
      (∑ k : Fin (n + 1), g (.diag k)) + g .last := by
  rw [Fintype.sum_equiv (equivSum n) g (fun x => g ((equivSum n).symm x)) (fun x => by simp)]
  simp [Fintype.sum_sum_type, equivSum]

private lemma sum_off_eq {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → ℝ) :
    ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1},
        (if p.1.1 = j then g p.1.2 else 0) =
      ∑ k ∈ Finset.univ.filter (· < j), g k := by
  classical
  have h1 :
      ∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1}, (if p.1.1 = j then g p.1.2 else 0) =
      ∑ p ∈ (Finset.univ : Finset {p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1}).filter
        (fun p => p.1.1 = j), g p.1.2 := by
    rw [Finset.sum_filter]
  rw [h1]
  refine Finset.sum_nbij (fun p => p.1.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hp]; exact p.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    apply Subtype.ext
    exact Prod.ext (hp₁.trans hp₂.symm) heq
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨(j, k), hk⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩), rfl⟩
  · intro _ _; rfl

private lemma embedMat_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : OMA.S_mo_93091.PositiveUpper A) (hB : OMA.S_mo_93091.PositiveUpper B) :
    embedMat (A * B) = embedMat A * embedMat B := by
  ext x y
  rw [Matrix.mul_apply, sum_blockIdx]
  cases x with
  | off j₁ i₁ h₁ =>
    cases y with
    | off j₂ i₂ h₂ =>
      simp only [embedMat, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hj : j₁ = j₂
      · subst hj
        have hsum :
            (∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1},
              (if j₁ = p.1.1 then (A j₁ j₁)⁻¹ * A i₁ p.1.2 else 0) *
              (if p.1.1 = j₁ then (B p.1.1 p.1.1)⁻¹ * B p.1.2 i₂ else 0)) =
            ∑ k ∈ Finset.univ.filter (· < j₁), ((A j₁ j₁)⁻¹ * A i₁ k) * ((B j₁ j₁)⁻¹ * B k i₂) := by
          rw [← sum_off_eq j₁]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p.1.1 = j₁
          · simp [hp]
          · simp [hp, Ne.symm hp]
        rw [hsum, if_pos rfl, posUpper_mul_diag hA hB j₁, mul_inv, Matrix.mul_apply]
        have hlt : ∑ k : Fin (n + 1), A i₁ k * B k i₂ =
            ∑ k ∈ Finset.univ.filter (· < j₁), A i₁ k * B k i₂ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro k _ hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
          rw [hB.1 k i₂ (lt_of_lt_of_le h₂ hk), mul_zero]
        rw [hlt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · rw [if_neg hj]
        symm
        apply Finset.sum_eq_zero
        intro p _
        by_cases hp : p.1.1 = j₁
        · rw [hp, if_neg hj, mul_zero]
        · rw [if_neg (Ne.symm hp), zero_mul]
    | diag _ =>
      simp only [embedMat, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    | last =>
      simp only [embedMat, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_one]
      have hsum :
          (∑ p : {p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1},
            (if j₁ = p.1.1 then (A j₁ j₁)⁻¹ * A i₁ p.1.2 else 0) *
            ((B p.1.1 p.1.1)⁻¹ * B p.1.2 p.1.1)) =
          ∑ k ∈ Finset.univ.filter (· < j₁), ((A j₁ j₁)⁻¹ * A i₁ k) * ((B j₁ j₁)⁻¹ * B k j₁) := by
        rw [← sum_off_eq j₁]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1.1 = j₁
        · simp [hp]
        · simp [hp, Ne.symm hp]
      rw [hsum, posUpper_mul_diag hA hB j₁, mul_inv, Matrix.mul_apply]
      have hsplit : ∑ k : Fin (n + 1), A i₁ k * B k j₁ =
          (∑ k ∈ Finset.univ.filter (· < j₁), A i₁ k * B k j₁) + A i₁ j₁ * B j₁ j₁ := by
        have hsub : ∑ k : Fin (n + 1), A i₁ k * B k j₁ =
            ∑ k ∈ insert j₁ (Finset.univ.filter (· < j₁)), A i₁ k * B k j₁ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
            not_lt] at hk
          rw [hB.1 k j₁ (lt_of_le_of_ne hk.2 (Ne.symm hk.1)), mul_zero]
        rw [hsub, Finset.sum_insert (by simp), add_comm]
      rw [hsplit, mul_add, Finset.mul_sum]
      have hBne : B j₁ j₁ ≠ 0 := (hB.2 j₁).ne'
      have hterm : (A j₁ j₁)⁻¹ * (B j₁ j₁)⁻¹ * (A i₁ j₁ * B j₁ j₁) = (A j₁ j₁)⁻¹ * A i₁ j₁ := by
        field_simp [hBne]
      rw [hterm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
  | diag k₁ =>
    cases y with
    | off _ _ _ => simp [embedMat]
    | diag k₂ =>
      simp only [embedMat, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    | last =>
      simp only [embedMat, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
      rw [Finset.sum_eq_single k₁]
      · rw [if_pos rfl, one_mul, posUpper_mul_diag hA hB k₁,
          Real.log_mul (hA.2 k₁).ne' (hB.2 k₁).ne', add_comm]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ k₁) h
  | last =>
    cases y with
    | off _ _ _ => simp [embedMat]
    | diag _ => simp [embedMat]
    | last => simp [embedMat]

private lemma embedMat_posUpper {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : OMA.S_mo_93091.PositiveUpper A) : OMA.S_mo_93091.PositiveUpper (embedMat A) := by
  constructor
  · intro x y hyx
    cases x with
    | off j₁ i₁ h₁ =>
      cases y with
      | off j₂ i₂ h₂ =>
        rw [lt_off_off] at hyx
        rcases hyx with hlt | ⟨rfl, hlt⟩
        · simp [embedMat, ne_of_lt hlt]
        · simp [embedMat, hA.1 i₁ i₂ hlt]
      | diag k => exact absurd (lt_trans hyx (off_lt_diag j₁ i₁ h₁ k)) (lt_irrefl _)
      | last => exact absurd hyx (not_lt_of_ge le_top)
    | diag k₁ =>
      cases y with
      | off _ _ _ => simp [embedMat]
      | diag k₂ =>
        rw [lt_diag_diag] at hyx
        simp [embedMat, ne_of_gt hyx]
      | last => exact absurd hyx (not_lt_of_ge le_top)
    | last =>
      cases y with
      | off _ _ _ => simp [embedMat]
      | diag _ => simp [embedMat]
      | last => exact absurd hyx (lt_irrefl _)
  · intro x
    cases x with
    | off j i _ =>
      simp only [embedMat, if_pos rfl]
      exact mul_pos (inv_pos.mpr (hA.2 j)) (hA.2 i)
    | diag k => simp [embedMat]
    | last => simp [embedMat]

private lemma embedMat_injOn (n : ℕ) :
    Set.InjOn (@embedMat n) {A | OMA.S_mo_93091.PositiveUpper A} := by
  intro A hA B hB hEq
  have hdiag : ∀ k : Fin (n + 1), A k k = B k k := by
    intro k
    have hlog : Real.log (A k k) = Real.log (B k k) := by
      have := congr_fun (congr_fun hEq (.diag k)) .last
      simpa [embedMat] using this
    have := congrArg Real.exp hlog
    rwa [Real.exp_log (hA.2 k), Real.exp_log (hB.2 k)] at this
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hcol : (A j j)⁻¹ * A i j = (B j j)⁻¹ * B i j := by
      have := congr_fun (congr_fun hEq (.off j i hij)) .last
      simpa [embedMat] using this
    rw [hdiag j] at hcol
    exact mul_left_cancel₀ (inv_ne_zero (hB.2 j).ne') hcol
  · exact hdiag i
  · rw [hA.1 i j hji, hB.1 i j hji]

private lemma embedMat_admissible {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : OMA.S_mo_93091.PositiveUpper A) :
    OMA.S_mo_93091.Admissible (BlockIdx.last : BlockIdx n) (embedMat A) := by
  classical
  by_cases hA1 : A = 1
  · left; rw [hA1]; exact embedMat_one n
  · right
    by_cases hdiag : ∃ k : Fin (n + 1), A k k ≠ 1
    · let S := Finset.univ.filter (fun k : Fin (n + 1) => A k k ≠ 1)
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := hdiag
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let k₀ := S.max' hSne
      have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hSne
      have hk₀_ne : A k₀ k₀ ≠ 1 := (Finset.mem_filter.mp hk₀_mem).2
      refine ⟨.diag k₀, ?_, ?_⟩
      · simp only [embedMat, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        intro hlog
        have := congrArg Real.exp hlog
        rw [Real.exp_log (hA.2 k₀), Real.exp_zero] at this
        exact hk₀_ne this
      · intro x y hxy
        cases x with
        | off j i h => left; exact off_lt_diag j i h k₀
        | diag k =>
          cases y with
          | off _ _ _ => simp [embedMat, Matrix.one_apply] at hxy
          | diag k' =>
            by_cases hkk : k = k'
            · subst hkk; simp [embedMat] at hxy
            · simp [embedMat, Matrix.one_apply, hkk] at hxy
          | last =>
            have hk_ne : A k k ≠ 1 := by
              intro h1
              simp [embedMat, Matrix.one_apply, h1] at hxy
            have hkle : k ≤ k₀ := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩)
            rcases lt_or_eq_of_le hkle with hlt | rfl
            · left; exact lt_diag_diag.mpr hlt
            · right; exact ⟨rfl, rfl⟩
        | last =>
          cases y with
          | off _ _ _ => simp [embedMat, Matrix.one_apply] at hxy
          | diag _ => simp [embedMat, Matrix.one_apply] at hxy
          | last => simp [embedMat] at hxy
    · push_neg at hdiag
      have hoff : ∃ j : Fin (n + 1), ∃ i : Fin (n + 1), i < j ∧ A i j ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        apply hA1
        ext i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [Matrix.one_apply, ne_of_lt hij, hnone j i hij]
        · simp [Matrix.one_apply, hdiag i]
        · simp [Matrix.one_apply, ne_of_gt hji, hA.1 i j hji]
      let J := Finset.univ.filter (fun j : Fin (n + 1) => ∃ i : Fin (n + 1), i < j ∧ A i j ≠ 0)
      have hJne : J.Nonempty := by
        obtain ⟨j, hj⟩ := hoff
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := J.min' hJne
      have hj₀_mem : j₀ ∈ J := Finset.min'_mem J hJne
      have hj₀_ex : ∃ i, i < j₀ ∧ A i j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
      let Iset := Finset.univ.filter (fun i : Fin (n + 1) => i < j₀ ∧ A i j₀ ≠ 0)
      have hIne : Iset.Nonempty := by
        obtain ⟨i, hi⟩ := hj₀_ex
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := Iset.max' hIne
      have hi₀_mem : i₀ ∈ Iset := Finset.max'_mem Iset hIne
      have hi₀_lt : i₀ < j₀ := (Finset.mem_filter.mp hi₀_mem).2.1
      have hi₀_ne : A i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2.2
      have hsmall : ∀ i j : Fin (n + 1), i < j → j < j₀ → A i j = 0 := by
        intro i j hij hjj
        by_contra hne
        have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hij, hne⟩
        exact not_lt_of_ge (Finset.min'_le J j hmem) hjj
      refine ⟨.off j₀ i₀ hi₀_lt, ?_, ?_⟩
      · simp only [embedMat, Matrix.one_apply, reduceCtorEq, ↓reduceIte, hdiag j₀, inv_one, one_mul]
        exact hi₀_ne
      · intro x y hxy
        cases x with
        | off j₁ i₁ h₁ =>
          by_cases hjlt : j₀ < j₁
          · left; exact lt_off_off.mpr (Or.inl hjlt)
          · have hjle : j₁ ≤ j₀ := le_of_not_gt hjlt
            rcases lt_or_eq_of_le hjle with hjgt | rfl
            · -- j₁ < j₀: entire row is identity!
              exfalso
              cases y with
              | off j₂ i₂ h₂ =>
                by_cases hj : j₁ = j₂
                · subst hj
                  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
                  · simp [embedMat, Matrix.one_apply, ne_of_lt hi,
                      hsmall i₁ i₂ hi (lt_trans h₂ hjgt)] at hxy
                  · simp [embedMat, hdiag j₁, hdiag i₁] at hxy
                  · simp [embedMat, Matrix.one_apply, ne_of_gt hi, hA.1 i₁ i₂ hi] at hxy
                · simp [embedMat, Matrix.one_apply, hj] at hxy
              | diag _ => simp [embedMat, Matrix.one_apply] at hxy
              | last =>
                simp [embedMat, Matrix.one_apply, hsmall i₁ j₁ h₁ hjgt] at hxy
            · -- j₁ = j₀
              cases y with
              | off j₂ i₂ h₂ =>
                exfalso
                by_cases hj : j₀ = j₂
                · subst hj
                  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
                  · simp [embedMat, Matrix.one_apply, ne_of_lt hi,
                      hsmall i₁ i₂ hi h₂] at hxy
                  · simp [embedMat, hdiag j₀, hdiag i₁] at hxy
                  · simp [embedMat, Matrix.one_apply, ne_of_gt hi, hA.1 i₁ i₂ hi] at hxy
                · simp [embedMat, Matrix.one_apply, hj] at hxy
              | diag _ => simp [embedMat, Matrix.one_apply] at hxy
              | last =>
                have hi₁_ne : A i₁ j₀ ≠ 0 := by
                  intro h0; simp [embedMat, Matrix.one_apply, h0] at hxy
                have hi₁_le : i₁ ≤ i₀ :=
                  Finset.le_max' Iset i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, h₁, hi₁_ne⟩)
                rcases lt_or_eq_of_le hi₁_le with hlt | rfl
                · left; exact lt_off_off.mpr (Or.inr ⟨rfl, hlt⟩)
                · right; exact ⟨rfl, rfl⟩
        | diag k =>
          exfalso
          cases y with
          | off _ _ _ => simp [embedMat, Matrix.one_apply] at hxy
          | diag k' =>
            by_cases hkk : k = k'
            · subst hkk; simp [embedMat] at hxy
            · simp [embedMat, Matrix.one_apply, hkk] at hxy
          | last => simp [embedMat, Matrix.one_apply, hdiag k] at hxy
        | last =>
          exfalso
          cases y with
          | off _ _ _ => simp [embedMat, Matrix.one_apply] at hxy
          | diag _ => simp [embedMat, Matrix.one_apply] at hxy
          | last => simp [embedMat] at hxy

private lemma not_conj_diagonal_of_admissible {m : ℕ}
    {M U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {d : Fin (m + 1) → ℝ}
    (hM_pu : OMA.S_mo_93091.PositiveUpper M)
    (hM_last : M (Fin.last m) (Fin.last m) = 1)
    (hM_adm : OMA.S_mo_93091.Admissible (Fin.last m) M)
    (hM_ne : M ≠ 1)
    (hU_pu : OMA.S_mo_93091.PositiveUpper U)
    (hU_last : U (Fin.last m) (Fin.last m) = 1) :
    M * U ≠ U * Matrix.diagonal d := by
  intro heq
  rcases hM_adm with rfl | ⟨r, hr_ne, hr_all⟩
  · exact hM_ne rfl
  have hr_ne_last : r ≠ Fin.last m := by
    intro h
    subst h
    simp [hM_last] at hr_ne
  have hM_rlast_ne : M r (Fin.last m) ≠ 0 := by
    simpa [Matrix.one_apply, hr_ne_last] using hr_ne
  have hM_rr : M r r = 1 := by
    by_contra hne
    have h1 : M r r ≠ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) r r := by simpa using hne
    rcases hr_all r r h1 with hlt | ⟨_, heq_r⟩
    · exact lt_irrefl r hlt
    · exact hr_ne_last heq_r
  have hM_rk : ∀ k : Fin (m + 1), k ≠ r → k ≠ Fin.last m → M r k = 0 := by
    intro k hkr hkl
    by_contra hne
    have h1 : M r k ≠ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) r k := by
      simpa [Matrix.one_apply, hkr.symm] using hne
    rcases hr_all r k h1 with hlt | ⟨_, heq_k⟩
    · exact lt_irrefl r hlt
    · exact hkl heq_k
  -- From (M * U) last last = (U * diag d) last last, we get d last = 1
  have hd_last : d (Fin.last m) = 1 := by
    have h1 := congr_fun (congr_fun heq (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1
    rw [Finset.sum_eq_single (Fin.last m)] at h1
    · rw [hM_last, hU_last, one_mul, one_mul] at h1
      exact h1.symm
    · intro k _ hk
      have hklt : k < Fin.last m := lt_of_le_of_ne (Fin.le_last k) hk
      rw [hM_pu.1 (Fin.last m) k hklt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- From (M * U) r last = (U * diag d) r last, we get U r last + M r last = U r last
  have h2 := congr_fun (congr_fun heq r) (Fin.last m)
  rw [Matrix.mul_apply, Matrix.mul_diagonal, hd_last, mul_one] at h2
  have hsum : ∑ k : Fin (m + 1), M r k * U k (Fin.last m) =
      M r r * U r (Fin.last m) + M r (Fin.last m) * U (Fin.last m) (Fin.last m) := by
    rw [← Finset.sum_subset (s₁ := {r, Fin.last m}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hr_ne_last]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hM_rk k hk.1 hk.2, zero_mul]
  rw [hsum, hM_rr, hU_last, one_mul, mul_one] at h2
  have h0 : M r (Fin.last m) = 0 := by linarith
  exact hM_rlast_ne h0

private lemma embedsAdmissibly_posUpper (n : ℕ) :
    OMA.S_mo_93091.EmbedsAdmissibly (n + 1) {A | OMA.S_mo_93091.PositiveUpper A} := by
  have hcard_pos : 0 < Fintype.card (BlockIdx n) := Fintype.card_pos_iff.mpr ⟨.last⟩
  let m : ℕ := Fintype.card (BlockIdx n) - 1
  have hcard : Fintype.card (BlockIdx n) = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let e : BlockIdx n ≃o Fin (m + 1) := (Fintype.orderIsoFinOfCardEq (BlockIdx n) hcard).symm
  have he_last : e .last = Fin.last m := by
    change e ⊤ = ⊤
    exact e.map_top
  let f : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun A => Matrix.reindex e.toEquiv e.toEquiv (embedMat A)
  have hre_one : Matrix.reindex e.toEquiv e.toEquiv (1 : Matrix (BlockIdx n) (BlockIdx n) ℝ) = 1 := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  have hre_mul : ∀ M N : Matrix (BlockIdx n) (BlockIdx n) ℝ,
      Matrix.reindex e.toEquiv e.toEquiv (M * N) =
        Matrix.reindex e.toEquiv e.toEquiv M * Matrix.reindex e.toEquiv e.toEquiv N := by
    intro M N
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e.toEquiv _ _ (fun x => by simp)
  refine ⟨m, f, ?_, ?_, ?_, ?_⟩
  · intro A hA B hB hEq
    apply embedMat_injOn n hA hB
    exact (Matrix.reindex e.toEquiv e.toEquiv).injective hEq
  · dsimp only [f]; rw [embedMat_one, hre_one]
  · intro A hA B hB
    dsimp only [f]; rw [embedMat_mul hA hB, hre_mul]
  · intro A hA
    have hpu : OMA.S_mo_93091.PositiveUpper (f A) := by
      have hpu0 := embedMat_posUpper hA
      constructor
      · intro i j hij
        simp only [f, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact hpu0.1 _ _ (e.symm.strictMono hij)
      · intro i
        simp only [f, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact hpu0.2 _
    have hlast : f A (Fin.last m) (Fin.last m) = 1 := by
      simp [f, ← he_last, embedMat]
    have hadm : OMA.S_mo_93091.Admissible (Fin.last m) (f A) := by
      rcases embedMat_admissible hA with h1 | ⟨r, hr_ne, hr_all⟩
      · left; dsimp only [f]; rw [h1, hre_one]
      · right
        refine ⟨e r, ?_, ?_⟩
        · intro heq
          apply hr_ne
          simp only [f, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
            ← he_last] at heq
          simp only [Matrix.one_apply]
          simpa [e.injective.eq_iff] using heq
        · intro i j hij
          simp only [f, Matrix.reindex_apply, Matrix.submatrix_apply] at hij
          have hij' : embedMat A (e.symm i) (e.symm j) ≠
              (1 : Matrix (BlockIdx n) (BlockIdx n) ℝ) (e.symm i) (e.symm j) := by
            simpa [Matrix.one_apply, e.symm.injective.eq_iff] using hij
          rcases hr_all (e.symm i) (e.symm j) hij' with hlt | ⟨hi, hj⟩
          · left
            have := e.strictMono hlt
            simpa using this
          · right
            constructor
            · have := congrArg e hi; simpa using this
            · have := congrArg e hj; simpa [he_last] using this
    refine ⟨hpu, hlast, hadm, ?_⟩
    intro hAne U hU_pu hU_last d
    have hfne : f A ≠ 1 := by
      intro h1
      have h1' : f A = f 1 := by
        rw [h1]
        dsimp only [f]
        rw [embedMat_one, hre_one]
      have h1_pu : OMA.S_mo_93091.PositiveUpper (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
        ⟨fun i j h => by simp [ne_of_gt h], fun i => by simp⟩
      exact hAne ((embedMat_injOn n hA h1_pu) ((Matrix.reindex e.toEquiv e.toEquiv).injective h1'))
    exact not_conj_diagonal_of_admissible hpu hlast hadm hfne hU_pu hU_last

end OMA_mo_93091

theorem OMA.solution : type_of% @OMA.S_mo_93091.main := by
  constructor
  · intro n
    obtain ⟨m, f, hinj, h1, hmul, hall⟩ := OMA_mo_93091.embedsAdmissibly_posUpper n
    exact ⟨m, f, hinj.mono (fun _ h => h.1), h1,
      fun A hA B hB => hmul A hA.1 B hB.1, fun A hA => hall A hA.1⟩
  · exact OMA_mo_93091.embedsAdmissibly_posUpper
