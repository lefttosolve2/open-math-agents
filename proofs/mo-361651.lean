import OMAStatements.S_mo_361651
import Mathlib

open MeasureTheory Set OMA.S_mo_361651
open scoped ENNReal

private noncomputable def w (n : ℕ) (a b : ℝ) := (n : ℝ) * max 0 (min (1 / (n : ℝ)) b - a)

private lemma wpos (n : ℕ) (a b : ℝ) : 0 ≤ w n a b := by unfold w; positivity

private lemma intervalProb {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) :
    unif n (Ioo a b) = ENNReal.ofReal (w n a b) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [unif, ProbabilityTheory.cond_apply measurableSet_Ioo, Ioo_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sup_eq_right.mpr ha, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  simp only [one_div, inv_inv]
  rw [← ENNReal.ofReal_mul hn'.le]
  unfold w
  by_cases h : 0 ≤ min (n : ℝ)⁻¹ b - a
  · rw [one_div, max_eq_right h]
  · rw [one_div, max_eq_left (le_of_not_ge h), mul_zero, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn'.le (le_of_not_ge h))]

private lemma cert (N : Set ℕ) (j k : ℕ) (a b c d f g t : ℝ)
    (hp : ∀ n ∈ N, 0 < n) (hj : j ∈ N) (hk : k ∈ N)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdf : d ≤ f) (hfg : f ≤ g) (hg : g ≤ 1)
    (hcut : 1 / ((k : ℝ) + 1) ≤ a) (ht : 0 ≤ t)
    (hsmall : ∀ n : ℕ, 0 < n → n ≤ k → w n a b + w n c d ≤ t ∧ w n a b + w n f g ≤ t)
    (hstrict : t + t < (w j a b + w j c d + w j f g) + w k a b) : FailsCondition5 N := by
  let C := Ioo a b
  let D := Ioo c d
  let F := Ioo f g
  have mC : MeasurableSet C := measurableSet_Ioo
  have mD : MeasurableSet D := measurableSet_Ioo
  have mF : MeasurableSet F := measurableSet_Ioo
  have hCD : Disjoint C D := by apply Set.disjoint_left.mpr; intro x hx hy; exact (hx.2.trans_le hbc).not_gt hy.1
  have hCF : Disjoint C F := by apply Set.disjoint_left.mpr; intro x hx hy; exact (hx.2.trans_le (by linarith : b ≤ f)).not_gt hy.1
  have hDF : Disjoint D F := by apply Set.disjoint_left.mpr; intro x hx hy; exact (hx.2.trans_le hdf).not_gt hy.1
  have pC (n) (hn : 0 < n) : unif n C = ENNReal.ofReal (w n a b) := intervalProb hn ha
  have pD (n) (hn : 0 < n) : unif n D = ENNReal.ofReal (w n c d) := intervalProb hn (by linarith)
  have pF (n) (hn : 0 < n) : unif n F = ENNReal.ofReal (w n f g) := intervalProb hn (by linarith)
  have bounds (n) (hn : n ∈ N) : w n a b + w n c d ≤ t ∧ w n a b + w n f g ≤ t := by
    by_cases h : n ≤ k
    · exact hsmall n (hp n hn) h
    have h' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
    have h'' := (one_div_le_one_div_of_le (by positivity : 0 < (k : ℝ) + 1) h').trans hcut
    have z {x y : ℝ} (hx : a ≤ x) : w n x y = 0 := by unfold w; rw [max_eq_left (by linarith [min_le_left (1 / (n : ℝ)) y]), mul_zero]
    simpa only [z (le_refl a), z (by linarith : a ≤ c), z (by linarith : a ≤ f), add_zero, and_self] using ht
  have bd : upper N (C ∪ D) ≤ ENNReal.ofReal t := by
    apply iSup_le; intro n; apply iSup_le; intro hn
    rw [measure_union hCD mD, pC n (hp n hn), pD n (hp n hn), ← ENNReal.ofReal_add (wpos ..) (wpos ..)]
    exact ENNReal.ofReal_le_ofReal (bounds n hn).1
  have bf : upper N (C ∪ F) ≤ ENNReal.ofReal t := by
    apply iSup_le; intro n; apply iSup_le; intro hn
    rw [measure_union hCF mF, pC n (hp n hn), pF n (hp n hn), ← ENNReal.ofReal_add (wpos ..) (wpos ..)]
    exact ENNReal.ofReal_le_ofReal (bounds n hn).2
  refine ⟨C ∪ D, C ∪ F, mC.union mD, mC.union mF, ?_, ?_, ?_⟩
  · intro x hx; rcases hx with hx | hx <;> obtain ⟨h1,h2⟩ := hx <;> constructor <;> linarith
  · intro x hx; rcases hx with hx | hx <;> obtain ⟨h1,h2⟩ := hx <;> constructor <;> linarith
  · have low (n) (hn : n ∈ N) (S : Set ℝ) : unif n S ≤ upper N S := le_iSup_of_le n (le_iSup_of_le hn le_rfl)
    have u : (C ∪ D) ∪ (C ∪ F) = (C ∪ D) ∪ F := by ext; simp; tauto
    have i : C ⊆ (C ∪ D) ∩ (C ∪ F) := by intro x hx; exact ⟨Or.inl hx, Or.inl hx⟩
    apply lt_of_le_of_lt (add_le_add bd bf)
    apply lt_of_lt_of_le _ (add_le_add (low j hj _) ((measure_mono (μ := unif k) i).trans (low k hk _)))
    rw [u, measure_union (disjoint_union_left.mpr ⟨hCF,hDF⟩) mF, measure_union hCD mD, pC j (hp j hj), pD j (hp j hj), pF j (hp j hj), pC k (hp k hk)]
    rw [← ENNReal.ofReal_add ht ht, ← ENNReal.ofReal_add (wpos ..) (wpos ..), ← ENNReal.ofReal_add (add_nonneg (wpos ..) (wpos ..)) (wpos ..), ← ENNReal.ofReal_add (add_nonneg (add_nonneg (wpos ..) (wpos ..)) (wpos ..)) (wpos ..)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hstrict

theorem OMA.solution : type_of% @OMA.S_mo_361651.main := by
  have oddCase (N : Set ℕ) (hp : ∀ n ∈ N, 0 < n) (hj : 1 ∈ N) (hk : 3 ∈ N) : FailsCondition5 N := by
    apply cert N 1 3 (30/100) (31/100) (60/100) (62/100) (62/100) (64/100) (3/100) hp hj hk <;> try norm_num [w, min_def, max_def]
    intro n hn hle; interval_cases n <;> norm_num [w, min_def, max_def]
  refine ⟨oddCase _ ?_ (by decide) (by decide), ?_, oddCase _ (by simp) (by decide) (by decide)⟩
  · intro n hn; obtain ⟨m,hm⟩ := hn; omega
  · apply cert _ 2 4 (22/100) (23/100) (40/100) (41/100) (41/100) (42/100) (4/100) (fun n hn => hn.1) (by decide) (by decide) <;> try norm_num [w, min_def, max_def]
    intro n hn hle; interval_cases n <;> norm_num [w, min_def, max_def]
