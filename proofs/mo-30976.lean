import OMAStatements.S_mo_30976
import Mathlib

/-!
# mo-30976: condition number of the ellipsoid-method shape matrix

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/30976

Proof. Write `c = n² / (n² - 1)`, `t = 2 / (n + 1)`, `r = 1 - t = (n - 1) / (n + 1)` and
`q_S(x) = xᵀ S x`. For the central-cut update `S'` of a positive definite `S`,
`q_{S'}(x) = c (q_S(x) - t (aᵀ S x)² / (aᵀ S a))`, so by Cauchy-Schwarz for the form `q_S`,
`c r q_S(x) ≤ q_{S'}(x) ≤ c q_S(x)`. With `m ≤ M` the extreme eigenvalues of `S` (Rayleigh:
`m |x|² ≤ q_S(x) ≤ M |x|²`), every eigenvalue of `S'` lies in `[c r m, c M]`, `S'` is positive
definite, and `κ(S') ≤ κ(S) / r`. Part 1 follows by induction.

Part 2. Starting from the identity with a fixed normal `a`, induction gives
`S_k = c^k (1 - (1 - r^k) a aᵀ / |a|²)`. Its quadratic form lies between `c^k r^k |x|²` and
`c^k |x|²`; `a` is an eigenvector for `c^k r^k`, and any nonzero vector orthogonal to `a`
(one exists since `n ≥ 2`) is an eigenvector for `c^k`. So `κ(S_k) = r^(-k)`.
-/

open Matrix
open OMA.S_mo_30976

namespace OMA.P30976

variable {n : ℕ}

lemma mem_spec (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  exact eq_comm

lemma dot_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  calc 0 < v i * v i := mul_self_pos.mpr hi'
    _ ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

lemma spec_ge (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (h : ∀ x : Fin n → ℝ, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    α ≤ μ := by
  obtain ⟨v, hv, hAv⟩ := (mem_spec A μ).mp hμ
  have h1 := h v
  rw [hAv, dotProduct_smul, smul_eq_mul] at h1
  exact le_of_mul_le_mul_right h1 (dot_pos hv)

lemma spec_le (A : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (h : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ β * (x ⬝ᵥ x)) {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    μ ≤ β := by
  obtain ⟨v, hv, hAv⟩ := (mem_spec A μ).mp hμ
  have h1 := h v
  rw [hAv, dotProduct_smul, smul_eq_mul] at h1
  exact le_of_mul_le_mul_right h1 (dot_pos hv)

lemma sym {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, hS.eq,
    dotProduct_comm]

lemma pd_pos {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (S *ᵥ x) := by
  have := hS.dotProduct_mulVec_pos hx
  rwa [star_trivial] at this

lemma spec_finite {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (spectrum ℝ A).Finite := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact Set.finite_range _

lemma spec_nonempty (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (spectrum ℝ A).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

lemma rayleigh_lower {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (x : Fin n → ℝ) :
    sInf (spectrum ℝ A) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hB : (A - sInf (spectrum ℝ A) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq,
        star_trivial]
    · intro μ hμ
      obtain ⟨v, hv, hBv⟩ := (mem_spec _ μ).mp hμ
      have hmem : (μ + sInf (spectrum ℝ A)) ∈ spectrum ℝ A := (mem_spec A _).mpr ⟨v, hv, by
        rw [sub_mulVec, smul_mulVec, one_mulVec] at hBv
        rw [add_smul, ← hBv]; abel⟩
      have := csInf_le (spec_finite hA).bddBelow hmem
      show 0 ≤ μ
      linarith
  have := hB.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  linarith

lemma rayleigh_upper {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ sSup (spectrum ℝ A) * (x ⬝ᵥ x) := by
  have hB : (sSup (spectrum ℝ A) • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq,
        star_trivial]
    · intro μ hμ
      obtain ⟨v, hv, hBv⟩ := (mem_spec _ μ).mp hμ
      have hmem : (sSup (spectrum ℝ A) - μ) ∈ spectrum ℝ A := (mem_spec A _).mpr ⟨v, hv, by
        rw [sub_mulVec, smul_mulVec, one_mulVec] at hBv
        rw [sub_smul, ← hBv]; abel⟩
      have := le_csSup (spec_finite hA).bddAbove hmem
      show 0 ≤ μ
      linarith
  have := hB.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at this
  linarith

/-- Cauchy-Schwarz for the form of a positive definite matrix. -/
lemma cs {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (a x : Fin n → ℝ) :
    (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ (a ⬝ᵥ (S *ᵥ a)) * (x ⬝ᵥ (S *ᵥ x)) := by
  by_cases ha : a = 0
  · subst ha; simp
  have hA := pd_pos hS ha
  have h := hS.posSemidef.dotProduct_mulVec_nonneg
    ((a ⬝ᵥ (S *ᵥ a)) • x - (a ⬝ᵥ (S *ᵥ x)) • a)
  rw [star_trivial] at h
  have e : ((a ⬝ᵥ (S *ᵥ a)) • x - (a ⬝ᵥ (S *ᵥ x)) • a) ⬝ᵥ
      (S *ᵥ ((a ⬝ᵥ (S *ᵥ a)) • x - (a ⬝ᵥ (S *ᵥ x)) • a)) =
      (a ⬝ᵥ (S *ᵥ a)) * ((a ⬝ᵥ (S *ᵥ a)) * (x ⬝ᵥ (S *ᵥ x)) - (a ⬝ᵥ (S *ᵥ x)) ^ 2) := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [sym hS.1 x a]
    ring
  rw [e] at h
  have := nonneg_of_mul_nonneg_right h hA
  linarith

lemma vmv_mulVec (a b x : Fin n → ℝ) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma quad_cut {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (a x : Fin n → ℝ) :
    x ⬝ᵥ (cutUpdate S a *ᵥ x) = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
      (x ⬝ᵥ (S *ᵥ x) - (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) * (a ⬝ᵥ (S *ᵥ x)) ^ 2) := by
  unfold cutUpdate
  simp only [smul_mulVec, sub_mulVec, ← mulVec_mulVec, vmv_mulVec, mulVec_smul, dotProduct_smul,
    dotProduct_sub, smul_eq_mul]
  rw [sym hS x a]
  ring

lemma cut_bounds (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {a : Fin n → ℝ}
    (ha : a ≠ 0) (x : Fin n → ℝ) :
    ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (x ⬝ᵥ (S *ᵥ x)) ≤
        x ⬝ᵥ (cutUpdate S a *ᵥ x) ∧
      x ⬝ᵥ (cutUpdate S a *ᵥ x) ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (x ⬝ᵥ (S *ᵥ x)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hA := pd_pos hS ha
  have hcs := cs hS a x
  have hw0 : 0 ≤ (a ⬝ᵥ (S *ᵥ x)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)) := div_nonneg (sq_nonneg _) hA.le
  have hw1 : (a ⬝ᵥ (S *ᵥ x)) ^ 2 / (a ⬝ᵥ (S *ᵥ a)) ≤ x ⬝ᵥ (S *ᵥ x) := by
    rw [div_le_iff₀ hA]; linarith
  have ht : 2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a)) * (a ⬝ᵥ (S *ᵥ x)) ^ 2 =
      (2 / ((n : ℝ) + 1)) * ((a ⬝ᵥ (S *ᵥ x)) ^ 2 / (a ⬝ᵥ (S *ᵥ a))) := by ring
  have ht0 : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hr : ((n : ℝ) - 1) / ((n : ℝ) + 1) = 1 - 2 / ((n : ℝ) + 1) := by
    field_simp; ring
  rw [quad_cut hS.1, ht, hr]
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith [mul_le_mul_of_nonneg_left hw1 ht0]
  · apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith [mul_nonneg ht0 hw0]

lemma herm_cut {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (a : Fin n → ℝ) :
    (cutUpdate S a).IsHermitian := by
  have hV : (vecMulVec a a)ᴴ = vecMulVec a a := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  unfold cutUpdate
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_mul, hV, hS.eq, star_trivial, star_trivial, Matrix.mul_assoc]

lemma spec_pos {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ S) : 0 < μ := by
  obtain ⟨v, hv, hSv⟩ := (mem_spec S μ).mp hμ
  have h1 := pd_pos hS hv
  rw [hSv, dotProduct_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 (dot_pos hv).le

lemma step (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {a : Fin n → ℝ}
    (ha : a ≠ 0) :
    (cutUpdate S a).PosDef ∧
      condNum (cutUpdate S a) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * condNum S := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hr : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  have hH := herm_cut hS.1 a
  have hmmem : sInf (spectrum ℝ S) ∈ spectrum ℝ S :=
    (spec_nonempty hn hS.1).csInf_mem (spec_finite hS.1)
  have hm := spec_pos hS hmmem
  have hmM : sInf (spectrum ℝ S) ≤ sSup (spectrum ℝ S) :=
    le_csSup (spec_finite hS.1).bddAbove hmmem
  have hlow : ∀ x : Fin n → ℝ,
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
        sInf (spectrum ℝ S) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (cutUpdate S a *ᵥ x) := by
    intro x
    refine le_trans ?_ (cut_bounds hn hS ha x).1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rayleigh_lower hS.1 x) (mul_pos hc hr).le
  have hup : ∀ x : Fin n → ℝ, x ⬝ᵥ (cutUpdate S a *ᵥ x) ≤
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * sSup (spectrum ℝ S) * (x ⬝ᵥ x) := by
    intro x
    refine le_trans (cut_bounds hn hS ha x).2 ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rayleigh_upper hS.1 x) hc.le
  have hne := spec_nonempty hn hH
  have hsup : sSup (spectrum ℝ (cutUpdate S a)) ≤
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * sSup (spectrum ℝ S) :=
    csSup_le hne fun μ hμ => spec_le _ _ hup hμ
  have hinf : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) *
      sInf (spectrum ℝ S) ≤ sInf (spectrum ℝ (cutUpdate S a)) :=
    le_csInf hne fun μ hμ => spec_ge _ _ hlow hμ
  refine ⟨?_, ?_⟩
  · refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos (mul_pos hc hr) (pd_pos hS hx)) (cut_bounds hn hS ha x).1
  · unfold condNum
    have hM : 0 < sSup (spectrum ℝ S) := lt_of_lt_of_le hm hmM
    have h1 := div_le_div₀ (mul_pos hc hM).le hsup (mul_pos (mul_pos hc hr) hm) hinf
    refine le_trans h1 (le_of_eq ?_)
    have h2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (n : ℝ) + 1 ≠ 0 := by linarith
    have h5 : (n : ℝ) ≠ 0 := by linarith
    field_simp

lemma part1 (hn : 2 ≤ n) (S₀ : Matrix (Fin n) (Fin n) ℝ) (h0 : S₀.PosDef) (a : ℕ → Fin n → ℝ)
    (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    (shape S₀ a k).PosDef ∧
      condNum (shape S₀ a k) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ : (0 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    apply div_nonneg <;> linarith
  induction k with
  | zero => exact ⟨h0, by simp [shape]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := step hn h1 (ha k)
    rw [shape]
    refine ⟨h3, ?_⟩
    calc condNum (cutUpdate (shape S₀ a k) (a k))
        ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) * condNum (shape S₀ a k) := h4
      _ ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
          ((((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀) :=
        mul_le_mul_of_nonneg_left h2 hρ
      _ = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ (k + 1) * condNum S₀ := by ring

/-! ### Part 2 -/

/-- The matrix `α (1 - β a aᵀ / |a|²)`. -/
noncomputable def T (a : Fin n → ℝ) (α β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • ((1 : Matrix (Fin n) (Fin n) ℝ) - (β / (a ⬝ᵥ a)) • vecMulVec a a)

lemma T_mulVec (a : Fin n → ℝ) (α β : ℝ) (x : Fin n → ℝ) :
    T a α β *ᵥ x = α • (x - (β / (a ⬝ᵥ a)) • (a ⬝ᵥ x) • a) := by
  unfold T
  rw [smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vmv_mulVec]

lemma T_mulVec_self {a : Fin n → ℝ} (ha : a ≠ 0) (α β : ℝ) :
    T a α β *ᵥ a = (α * (1 - β)) • a := by
  have hd := (dot_pos ha).ne'
  rw [T_mulVec]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp

lemma T_transpose (a : Fin n → ℝ) (α β : ℝ) : (T a α β)ᵀ = T a α β := by
  ext i j
  simp only [T, transpose_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
    Matrix.one_apply, eq_comm (a := j) (b := i)]
  ring

lemma T_sandwich {a : Fin n → ℝ} (ha : a ≠ 0) (α β : ℝ) :
    T a α β * vecMulVec a a * T a α β = (α * (1 - β)) ^ 2 • vecMulVec a a := by
  have h1 : a ᵥ* T a α β = (α * (1 - β)) • a := by
    rw [← mulVec_transpose, T_transpose, T_mulVec_self ha]
  rw [mul_vecMulVec, vecMulVec_mul, h1, T_mulVec_self ha, smul_vecMulVec, vecMulVec_smul,
    smul_smul, sq]

lemma cut_T (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 1) :
    cutUpdate (T a α β) a =
      T a (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * α)
        (1 - (1 - β) * (((n : ℝ) - 1) / ((n : ℝ) + 1))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := (dot_pos ha).ne'
  have h2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h6 : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  unfold cutUpdate
  rw [T_sandwich ha, T_mulVec_self ha, dotProduct_smul, smul_eq_mul]
  unfold T
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

lemma shape_ball (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) (k : ℕ) :
    shape 1 (fun _ => a) k =
      T a (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ k) (1 - (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hr : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  induction k with
  | zero => simp [shape, T]
  | succ k ih =>
    rw [shape, ih, cut_T hn ha _ _ (pow_pos hc k).ne' (by
      have := pow_pos hr k
      intro h; linarith)]
    congr 1
    · rw [pow_succ]; ring
    · rw [pow_succ]; ring

lemma exists_perp (hn : 2 ≤ n) (a : Fin n → ℝ) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ a ⬝ᵥ v = 0 := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  by_cases hi : a ⟨0, by omega⟩ = 0
  · refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this
    · simp [dotProduct_single, hi]
  · refine ⟨Pi.single ⟨0, by omega⟩ (a ⟨1, by omega⟩) - Pi.single ⟨1, by omega⟩ (a ⟨0, by omega⟩),
      ?_, ?_⟩
    · intro h
      have := congrFun h ⟨1, by omega⟩
      simp [Fin.ext_iff] at this
      exact hi this
    · simp only [dotProduct_sub, dotProduct_single]
      ring

lemma ball_cond (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) (α β : ℝ) (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : condNum (T a α β) = 1 / (1 - β) := by
  have hd := dot_pos ha
  have hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ (T a α β *ᵥ x) =
      α * (x ⬝ᵥ x - β * ((a ⬝ᵥ x) ^ 2 / (a ⬝ᵥ a))) := by
    intro x
    rw [T_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_comm x a]
    simp only [smul_eq_mul]
    ring
  have hcs : ∀ x : Fin n → ℝ, (a ⬝ᵥ x) ^ 2 / (a ⬝ᵥ a) ≤ x ⬝ᵥ x := by
    intro x
    have := cs (PosDef.one (n := Fin n) (R := ℝ)) a x
    simp only [one_mulVec] at this
    rw [div_le_iff₀ hd]; linarith
  have hw0 : ∀ x : Fin n → ℝ, 0 ≤ (a ⬝ᵥ x) ^ 2 / (a ⬝ᵥ a) :=
    fun x => div_nonneg (sq_nonneg _) hd.le
  have hup : ∀ x : Fin n → ℝ, x ⬝ᵥ (T a α β *ᵥ x) ≤ α * (x ⬝ᵥ x) := by
    intro x
    rw [hquad]
    apply mul_le_mul_of_nonneg_left _ hα.le
    nlinarith [mul_nonneg hβ0 (hw0 x)]
  have hlow : ∀ x : Fin n → ℝ, α * (1 - β) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (T a α β *ᵥ x) := by
    intro x
    rw [hquad, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hα.le
    nlinarith [mul_le_mul_of_nonneg_left (hcs x) hβ0]
  have hmem_low : α * (1 - β) ∈ spectrum ℝ (T a α β) :=
    (mem_spec _ _).mpr ⟨a, ha, T_mulVec_self ha α β⟩
  obtain ⟨v, hv, hav⟩ := exists_perp hn a
  have hmem_up : α ∈ spectrum ℝ (T a α β) :=
    (mem_spec _ _).mpr ⟨v, hv, by rw [T_mulVec, hav]; simp⟩
  have hsup : sSup (spectrum ℝ (T a α β)) = α :=
    le_antisymm (csSup_le ⟨α, hmem_up⟩ fun μ hμ => spec_le _ _ hup hμ)
      (le_csSup ⟨α, fun μ hμ => spec_le _ _ hup hμ⟩ hmem_up)
  have hinf : sInf (spectrum ℝ (T a α β)) = α * (1 - β) :=
    le_antisymm (csInf_le ⟨α * (1 - β), fun μ hμ => spec_ge _ _ hlow hμ⟩ hmem_low)
      (le_csInf ⟨α, hmem_up⟩ fun μ hμ => spec_ge _ _ hlow hμ)
  unfold condNum
  rw [hsup, hinf]
  have h6 : 1 - β ≠ 0 := by linarith
  field_simp

lemma part2 (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) (k : ℕ) :
    condNum (shape 1 (fun _ => a) k) = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hr : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    apply div_pos <;> linarith
  have hr1 : ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hrk := pow_pos hr k
  have hrk1 : (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ k ≤ 1 := pow_le_one₀ hr.le hr1
  rw [shape_ball hn ha, ball_cond hn ha _ _ (pow_pos hc k) (by linarith) (by linarith)]
  rw [sub_sub_cancel, one_div, ← inv_pow, inv_div]

end OMA.P30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  exact ⟨fun S₀ h0 a ha k => (OMA.P30976.part1 hn S₀ h0 a ha k).2,
    fun a₀ ha k => OMA.P30976.part2 hn ha k⟩
