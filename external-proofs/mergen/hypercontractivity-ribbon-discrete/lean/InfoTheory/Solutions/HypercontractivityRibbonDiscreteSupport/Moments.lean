import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Channel
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.LocalBound

open scoped BigOperators
open Filter
open InfoTheory.Problems.HypercontractivityRibbonDiscrete

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

variable {m : ℕ}

noncomputable def atomMean (f : Fin m → ℝ) : ℝ := (∑ i, f i) / (m : ℝ)

noncomputable def atomMoment (p : ℝ) (f : Fin m → ℝ) : ℝ := atomMean (fun i => (f i) ^ p)

theorem atomMoment_nonneg (p : ℝ) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ atomMoment p f :=
  div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) (Nat.cast_nonneg m)

theorem uniformNorm_eq [Nonempty (Fin m)] (p : ℝ) (f : Fin m → ℝ) :
    uniformNorm p f = (atomMoment p f) ^ (1 / p) := by
  simp only [uniformNorm, atomMoment, atomMean, ProbDist.uniform, Fintype.card_fin]
  rw [← Finset.mul_sum]
  congr 1
  ring

theorem root_le_iff {A B p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 < p) (hq : 0 < q) :
    B ^ (1 / q) ≤ A ^ (1 / p) ↔ B ≤ A ^ (q / p) := by
  constructor
  · intro h
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg hB (1 / q)) h hq.le
    rwa [← Real.rpow_mul hB, ← Real.rpow_mul hA, div_mul_cancel₀ _ hq.ne',
      Real.rpow_one, show (1 / p) * q = q / p by ring] at h'
  · intro h
    have h' := Real.rpow_le_rpow hB h (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul hA, show q / p * (1 / q) = 1 / p by field_simp] at h'

noncomputable def eigenvalue (m : ℕ) (α : ℝ) : ℝ := 1 - α - α / ((m : ℝ) - 1)

theorem alphabetSize_pos (hm : 2 ≤ m) : 0 < (m : ℝ) := by
  exact_mod_cast (show 0 < m by omega)

theorem restSize_pos (hm : 2 ≤ m) : 0 < (m : ℝ) - 1 := by
  exact sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))

theorem eigenvalue_bounds (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    -1 / ((m : ℝ) - 1) ≤ eigenvalue m α ∧ eigenvalue m α ≤ 1 := by
  have hM := restSize_pos hm
  constructor
  · unfold eigenvalue
    rw [neg_div]
    linarith [div_le_div_of_nonneg_right h1 hM.le]
  · unfold eigenvalue
    linarith [div_nonneg h0 hM.le]

theorem qscApply_affine (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (f : Fin m → ℝ) (i : Fin m) :
    qscApply hm h0 h1 f i = atomMean f + eigenvalue m α * (f i - atomMean f) := by
  rw [qscApply_eq]
  unfold atomMean eigenvalue
  have hm0 := (alphabetSize_pos hm).ne'
  have hM0 := (restSize_pos hm).ne'
  field_simp
  ring

theorem output_nonneg {M lam z : ℝ} (hM : 0 < M)
    (hl : -1 / M ≤ lam) (hu : lam ≤ 1) (hzl : -1 ≤ z) (hzu : z ≤ M) :
    0 ≤ 1 + lam * z := by
  by_cases hz : 0 ≤ z
  · have hb : -(1 : ℝ) ≤ (-1 / M) * z := by
      calc
        _ = (-1 / M) * M := (div_mul_cancel₀ (-1 : ℝ) hM.ne').symm
        _ ≤ _ := mul_le_mul_of_nonpos_left hzu (div_nonpos_of_nonpos_of_nonneg (by norm_num) hM.le)
    linarith [mul_le_mul_of_nonneg_right hl hz]
  · have hb := mul_le_mul_of_nonpos_right hu (le_of_not_ge hz)
    linarith

noncomputable def singletonInput (i : Fin m) (t : ℝ) : Fin m → ℝ :=
  fun j => if j = i then 1 + t else 1 + (-1 / ((m : ℝ) - 1)) * t

theorem fin_sum_singleton (hm : 2 ≤ m) (i : Fin m) (a b : ℝ) :
    (∑ j : Fin m, if j = i then a else b) = a + ((m : ℝ) - 1) * b := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  have hrest : (∑ j ∈ Finset.univ.erase i, if j = i then a else b) =
      ∑ _ ∈ Finset.univ.erase i, b :=
    Finset.sum_congr rfl fun j hj => by simp only [Finset.ne_of_mem_erase hj, ite_false]
  rw [hrest]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]

theorem singletonInput_nonneg (hm : 2 ≤ m) (i : Fin m) {t : ℝ}
    (htl : -1 ≤ t) (htu : t ≤ (m : ℝ) - 1) : ∀ j, 0 ≤ singletonInput i t j := by
  intro j
  unfold singletonInput
  split
  · linarith
  · have hm0 := restSize_pos hm
    have hle : -1 / ((m : ℝ) - 1) ≤ 1 :=
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm0.le).trans zero_le_one
    exact output_nonneg hm0 le_rfl hle htl htu

theorem singletonInput_twoValued (i : Fin m) (t : ℝ) : IsTwoValued (singletonInput i t) := by
  refine ⟨1 + t, 1 + (-1 / ((m : ℝ) - 1)) * t, ?_⟩
  intro j
  unfold singletonInput
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem singletonInput_mean (hm : 2 ≤ m) (i : Fin m) (t : ℝ) :
    atomMean (singletonInput i t) = 1 := by
  unfold atomMean singletonInput
  rw [fin_sum_singleton hm, div_eq_iff (alphabetSize_pos hm).ne']
  field_simp [(restSize_pos hm).ne']
  ring

theorem singletonInput_affine_moment (hm : 2 ≤ m) (i : Fin m) (p lam t : ℝ) :
    atomMoment p (fun j => 1 + lam * (singletonInput i t j - 1)) =
      oneOutlierMoment ((m : ℝ) - 1) p lam t := by
  have hpoint (j : Fin m) :
      (1 + lam * (singletonInput i t j - 1)) ^ p =
        if j = i then (1 + lam * t) ^ p
        else (1 + (-lam / ((m : ℝ) - 1)) * t) ^ p := by
    by_cases h : j = i
    · simp only [singletonInput, h, ite_true]
      congr 1
      ring
    · simp only [singletonInput, h, ite_false]
      congr 1
      ring
  unfold atomMoment atomMean oneOutlierMoment
  simp_rw [hpoint]
  rw [fin_sum_singleton hm, show (1 : ℝ) + ((m : ℝ) - 1) = (m : ℝ) by ring]

/-- The normalized singleton norm comparison is independent of the exceptional symbol. -/
theorem singleton_contraction_iff [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (i : Fin m) {p q t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hl : -1 ≤ t) (hu : t ≤ (m : ℝ) - 1) :
    uniformNorm q (qscApply hm h0 h1 (singletonInput i t)) ≤ uniformNorm p (singletonInput i t) ↔
      oneOutlierMoment ((m : ℝ) - 1) q (eigenvalue m α) t ≤
        (oneOutlierMoment ((m : ℝ) - 1) p 1 t) ^ (q / p) := by
  let f := singletonInput i t
  have hf := singletonInput_nonneg hm i hl hu
  have hout : qscApply hm h0 h1 f = fun j => 1 + eigenvalue m α * (f j - 1) := by
    funext j
    rw [qscApply_affine, singletonInput_mean hm i t]
  have hin : f = fun j => 1 + (1 : ℝ) * (singletonInput i t j - 1) := by
    funext j
    dsimp [f]
    ring
  change uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f ↔ _
  rw [uniformNorm_eq, uniformNorm_eq, root_le_iff (atomMoment_nonneg p f hf)
    (atomMoment_nonneg q _ (qscApply_nonneg hm h0 h1 f hf)) hp hq,
    hout, singletonInput_affine_moment hm, hin, singletonInput_affine_moment hm]

theorem spectral_of_singleton [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (htest : ∀ (i : Fin m) (t : ℝ), -1 ≤ t → t ≤ (m : ℝ) - 1 →
      uniformNorm q (qscApply hm h0 h1 (singletonInput i t)) ≤ uniformNorm p (singletonInput i t)) :
    (eigenvalue m α)^2 * (q - 1) ≤ p - 1 := by
  let i : Fin m := ⟨0, by omega⟩
  have hm' := restSize_pos hm
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  apply localBound_of_oneOutlier hm' hp hpq
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) hm'] with t ht
  exact (singleton_contraction_iff hm h0 h1 i hp0 hq0 ht.1.le ht.2.le).mp (htest i t ht.1.le ht.2.le)

theorem spectral_of_twoValued [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (htest : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f →
        uniformNorm q (qscApply hm h0 h1 f) ≤ uniformNorm p f) :
    (eigenvalue m α)^2 * (q - 1) ≤ p - 1 := by
  apply spectral_of_singleton hm h0 h1 hp hpq
  exact fun i t hl hu => htest _ (singletonInput_nonneg hm i hl hu) (singletonInput_twoValued i t)

end InfoTheory.HypercontractivityRibbonDiscreteSupport
