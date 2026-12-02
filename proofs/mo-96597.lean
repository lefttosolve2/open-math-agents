import OMAStatements.S_mo_96597
import Mathlib

namespace OMA.P96597

open Matrix

lemma exists_w {n k : ℕ} (hk : k + 2 ≤ n) (q : Fin k → Fin n → ℝ) :
    ∃ w : Fin n → ℝ, (∀ t, q t ⬝ᵥ w = 0) ∧ ∃ a b, a ≠ b ∧ w a ≠ 0 ∧ w b ≠ 0 := by
  set K := LinearMap.ker (Matrix.mulVecLin (Matrix.of q)) with hK
  have hmem : ∀ v, v ∈ K ↔ ∀ t, q t ⬝ᵥ v = 0 := by
    intro v
    rw [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
    rfl
  have hdim : 2 ≤ Module.finrank ℝ K := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.of q))
    have h2 := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (Matrix.of q)))
    rw [← hK] at h1
    simp only [Module.finrank_fin_fun] at h1 h2
    omega
  have hne : K ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  by_cases hx2 : ∃ q', q' ≠ p ∧ x q' ≠ 0
  · obtain ⟨q', hq', hxq⟩ := hx2
    exact ⟨x, (hmem x).1 hxK, p, q', hq'.symm, hp, hxq⟩
  push Not at hx2
  have hnot : ¬ K ≤ Submodule.span ℝ {Pi.single p (1 : ℝ)} := by
    intro hle
    have := Submodule.finrank_mono hle
    have h3 := finrank_span_le_card (R := ℝ) ({Pi.single p (1 : ℝ)} : Set (Fin n → ℝ))
    simp at h3
    omega
  obtain ⟨y, hyK, hyS⟩ := Set.not_subset.mp hnot
  obtain ⟨q', hq', hyq⟩ : ∃ q', q' ≠ p ∧ y q' ≠ 0 := by
    by_contra h; push Not at h
    apply hyS
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨y p, funext fun i => ?_⟩
    by_cases hi : i = p
    · subst hi; simp
    · simp [hi, h i hi]
  by_cases hyp : y p ≠ 0
  · exact ⟨y, (hmem y).1 hyK, p, q', hq'.symm, hyp, hyq⟩
  push Not at hyp
  refine ⟨x + y, (hmem _).1 (K.add_mem hxK hyK), p, q', hq'.symm, ?_, ?_⟩
  · simp [hyp, hp]
  · simp [hx2 q' hq', hyq]


noncomputable def refl {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

lemma refl_apply {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) :
    refl w i j = (if i = j then 1 else 0) - 2 / (w ⬝ᵥ w) * (w i * w j) := by
  simp [refl, Matrix.one_apply, vecMulVec_apply]

lemma refl_symm {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : refl w i j = refl w j i := by
  rw [refl_apply, refl_apply, mul_comm (w i)]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma refl_sq {n : ℕ} (w : Fin n → ℝ) (hw : w ⬝ᵥ w ≠ 0) : refl w * refl w = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [refl_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul,
    zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hM : ∑ x, 2 / (w ⬝ᵥ w) * (w i * w x) * (2 / (w ⬝ᵥ w) * (w x * w j))
      = 4 / (w ⬝ᵥ w) * (w i * w j) := by
    have : ∀ x, 2 / (w ⬝ᵥ w) * (w i * w x) * (2 / (w ⬝ᵥ w) * (w x * w j))
        = (4 / (w ⬝ᵥ w) ^ 2 * (w i * w j)) * (w x * w x) := by intro x; ring
    simp only [this, ← Finset.mul_sum]
    rw [show ∑ x, w x * w x = w ⬝ᵥ w from rfl]
    field_simp
  rw [hM, Matrix.one_apply]
  ring

lemma refl_mulVec {n : ℕ} (w v : Fin n → ℝ) (h : v ⬝ᵥ w = 0) : (refl w) *ᵥ v = v := by
  funext i
  have : (refl w *ᵥ v) i = v i - 2 / (w ⬝ᵥ w) * w i * (v ⬝ᵥ w) := by
    simp only [Matrix.mulVec, dotProduct, refl_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [this, h]; ring


lemma refl_mem {n : ℕ} (w : Fin n → ℝ) (hw : w ⬝ᵥ w ≠ 0) :
    refl w ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have : (refl w)ᵀ = refl w := by
    ext i j
    rw [Matrix.transpose_apply, refl_symm]
  rw [this, refl_sq w hw]

lemma lower {n : ℕ} (σ : Fin n → ℝ) (hσ : Function.Injective (fun i => σ i ^ 2)) (k : ℕ)
    (hk : k + 2 ≤ n) (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ))
    (output : List (Fin n → ℝ) → Fin n → ℝ) : ¬ OMA.S_mo_96597.Computes σ k step output := by
  intro hC
  obtain ⟨w, hw, a, b, hab, ha, hb⟩ :=
    exists_w hk (fun t => (step (OMA.S_mo_96597.transcript 1 step t)).2)
  have hs : 0 < w ⬝ᵥ w := by
    have h1 : w a * w a ≤ w ⬝ᵥ w :=
      Finset.single_le_sum (f := fun x => w x * w x) (fun x _ => mul_self_nonneg (w x))
        (Finset.mem_univ a)
    have h2 : 0 < w a * w a := mul_self_pos.mpr ha
    linarith
  have hs0 : w ⬝ᵥ w ≠ 0 := hs.ne'
  have htr : ∀ t, t ≤ k → OMA.S_mo_96597.transcript (refl w) step t
      = OMA.S_mo_96597.transcript 1 step t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [OMA.S_mo_96597.transcript]
      rw [ih (by omega)]
      congr 2
      have hq := hw ⟨t, by omega⟩
      simp only at hq
      unfold OMA.S_mo_96597.answer
      have hT : (refl w).transpose = refl w := by
        ext i j; rw [Matrix.transpose_apply, refl_symm]
      split_ifs <;> simp [hT, refl_mulVec w _ hq]
  have heq : OMA.S_mo_96597.colNorms σ (refl w) = OMA.S_mo_96597.colNorms σ 1 := by
    rw [← hC _ (refl_mem w hs0), ← hC 1 (one_mem _), htr k le_rfl]
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.univ.filter (fun j => w j ≠ 0))
    (fun j => σ j ^ 2) ⟨a, by simp [ha]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi himax
  obtain ⟨j0, hj0i, hj0⟩ : ∃ j0, j0 ≠ i ∧ w j0 ≠ 0 := by
    by_cases hai : a = i
    · exact ⟨b, fun h => hab (hai.trans h.symm), hb⟩
    · exact ⟨a, hai, ha⟩
  have hcol : ∑ j, refl w j i ^ 2 = 1 := by
    have := congrFun (congrFun (refl_sq w hs0) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [refl_symm w i j]; ring
  have hlt : ∑ j, (σ j * refl w j i) ^ 2 < σ i ^ 2 := by
    calc ∑ j, (σ j * refl w j i) ^ 2 < ∑ j, σ i ^ 2 * refl w j i ^ 2 := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩
          · rw [mul_pow]
            by_cases hji : j = i
            · subst hji; rfl
            by_cases hwj : w j = 0
            · have : refl w j i = 0 := by rw [refl_apply, if_neg hji, hwj]; ring
              rw [this]; ring_nf; rfl
            · exact mul_le_mul_of_nonneg_right (himax j hwj) (sq_nonneg _)
          · rw [mul_pow]
            have hle := himax j0 hj0
            have hne : σ j0 ^ 2 ≠ σ i ^ 2 := fun h => hj0i (hσ h)
            have hpos : 0 < refl w j0 i ^ 2 := by
              have : refl w j0 i = -(2 / (w ⬝ᵥ w) * (w j0 * w i)) := by
                rw [refl_apply, if_neg hj0i]; ring
              rw [this]
              have : 2 / (w ⬝ᵥ w) * (w j0 * w i) ≠ 0 := by
                exact mul_ne_zero (div_ne_zero two_ne_zero hs0) (mul_ne_zero hj0 hi)
              exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (neg_ne_zero.mpr this)))
            exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hle hne) hpos
      _ = σ i ^ 2 := by rw [← Finset.mul_sum, hcol, mul_one]
  have hi1 := congrFun heq i
  simp only [OMA.S_mo_96597.colNorms, Matrix.diagonal_mul] at hi1
  have h1 : ∑ j, (σ j * (1 : Matrix (Fin n) (Fin n) ℝ) j i) ^ 2 = σ i ^ 2 := by
    simp [Matrix.one_apply]
  rw [h1] at hi1
  have := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _)) hlt
  linarith


def e (n m : ℕ) : Fin n → ℝ := fun i => if (i : ℕ) = m then 1 else 0

def stepU (n : ℕ) : List (Fin n → ℝ) → Bool × (Fin n → ℝ) := fun l => (true, e n l.length)

noncomputable def outU {n : ℕ} (σ : Fin n → ℝ) (L : List (Fin n → ℝ)) : Fin n → ℝ :=
  fun i => Real.sqrt (∑ j : Fin n, σ j ^ 2 *
    (if (j : ℕ) < n - 1 then (L.getD j 0 i) ^ 2 else
      1 - ∑ j' : Fin n, if (j' : ℕ) < n - 1 then (L.getD j' 0 i) ^ 2 else 0))

lemma tr_eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    OMA.S_mo_96597.transcript W (stepU n) t = List.ofFn (fun j : Fin t => Wᵀ *ᵥ e n j.val) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [OMA.S_mo_96597.transcript, ih, List.ofFn_succ', List.concat_eq_append]
    simp [OMA.S_mo_96597.answer, stepU]

lemma mulVec_e {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    (Wᵀ *ᵥ e n j.val) i = W j i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, e, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
  · simp

lemma upper {n : ℕ} (σ : Fin n → ℝ) :
    OMA.S_mo_96597.Computes σ (n - 1) (stepU n) (outU σ) := by
  intro W hW
  funext i
  have hg : ∀ j : Fin n, (j : ℕ) < n - 1 →
      (OMA.S_mo_96597.transcript W (stepU n) (n - 1)).getD j 0 i = W j i := by
    intro j hj
    rw [tr_eq]
    simp [List.getD_eq_getElem?_getD, hj, mulVec_e]
  have hcol : ∑ j, W j i ^ 2 = 1 := by
    rw [Matrix.mem_orthogonalGroup_iff'] at hW
    have := congrFun (congrFun hW i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [sq]
  have hr : ∀ j : Fin n, (if (j : ℕ) < n - 1 then
      ((OMA.S_mo_96597.transcript W (stepU n) (n - 1)).getD j 0 i) ^ 2 else
      1 - ∑ j' : Fin n, if (j' : ℕ) < n - 1 then
        ((OMA.S_mo_96597.transcript W (stepU n) (n - 1)).getD j' 0 i) ^ 2 else 0) = W j i ^ 2 := by
    intro j
    split_ifs with hj
    · rw [hg j hj]
    · have hjv : (j : ℕ) = n - 1 := by have := j.isLt; omega
      have hs : (∑ j' : Fin n, if (j' : ℕ) < n - 1 then
          ((OMA.S_mo_96597.transcript W (stepU n) (n - 1)).getD j' 0 i) ^ 2 else 0)
          = ∑ j', W j' i ^ 2 - W j i ^ 2 := by
        conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_right]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), if_neg hj, add_zero]
        refine Finset.sum_congr rfl (fun j' hj' => ?_)
        have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
        have hlt : (j' : ℕ) < n - 1 := by
          have := j'.isLt; have : (j' : ℕ) ≠ j := fun h => hne (Fin.ext h); omega
        rw [if_pos hlt, hg j' hlt]
      rw [hs, hcol]; ring
  simp only [outU, OMA.S_mo_96597.colNorms, Matrix.diagonal_mul, hr, mul_pow]

end OMA.P96597

theorem OMA.solution : type_of% @OMA.S_mo_96597.main := by
  intro n σ hσ
  exact ⟨⟨_, _, OMA.P96597.upper σ⟩, fun k hk step output => OMA.P96597.lower σ hσ k hk step output⟩

