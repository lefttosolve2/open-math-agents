import OMAStatements.S_mo_143115
import Mathlib


namespace OMA.S_mo_143115

private def src (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨0, by omega⟩
private def dst (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩
private def e0 (n : ℕ) (hn : 3 ≤ n) : Edge n :=
  ⟨(src n hn, dst n hn), by simp [src, dst, Fin.lt_iff_val_lt_val]⟩

private noncomputable def oneGraph (n : ℕ) (hn : 3 ≤ n) (b : Bool) : Edge n → Bool := by
  classical
  exact fun e => if e = e0 n hn then b else false

lemma walkLevel_one {n : ℕ} (G : Edge n → Bool) (j : Fin n)
    (hn : 3 ≤ n) :
    walkLevel G 1 j =
      if j.val = 0 then 0 else if adj G (src n hn) j then 1 else 0 := by
  classical
  by_cases hz : j.val = 0
  · simp [walkLevel, hz]
  · simp only [walkLevel, if_neg hz]
    have hzero : ∀ i : Fin n, (i.val = 0) ↔ (i = src n hn) := by
      intro i
      simp [Fin.ext_iff, src]
    simp only [ite_mul, one_mul, zero_mul]
    simp_rw [hzero]
    simp [Finset.sum_ite_eq]

end OMA.S_mo_143115

namespace OMA.S_mo_143115

private lemma adj_src_oneGraph (n : ℕ) (hn : 3 ≤ n) (b : Bool)
    (j : Fin n) :
    adj (oneGraph n hn b) (src n hn) j =
      if j = dst n hn then b else false := by
  classical
  by_cases hj : j = dst n hn
  · subst j
    have hlt : src n hn < dst n hn := by simp [src, dst, Fin.lt_def]
    simp only [adj, dif_pos hlt]
    change (if (⟨(src n hn, dst n hn), hlt⟩ : Edge n) = e0 n hn
      then b else false) = b
    have he : (⟨(src n hn, dst n hn), hlt⟩ : Edge n) = e0 n hn := by
      apply Subtype.ext
      rfl
    simp only [if_pos he]
  · by_cases hlt : src n hn < j
    · have hneq : ∀ h : src n hn < j,
          (⟨(src n hn, j), h⟩ : Edge n) ≠ e0 n hn := by
        intro h he
        have hh := congrArg (fun e : Edge n => e.val.2) he
        exact hj (by simpa [e0] using hh)
      simp only [adj, dif_pos hlt, if_neg hj]
      change (if (⟨(src n hn, j), hlt⟩ : Edge n) = e0 n hn
        then b else false) = false
      simp only [if_neg (hneq hlt)]
    · have hrev : ¬ j < src n hn := by
        simp [src, Fin.lt_def]
      simp [adj, hlt, hrev, hj]

end OMA.S_mo_143115

namespace OMA.S_mo_143115

private lemma Hd_one (n : ℕ) (hn : 3 ≤ n) (G : Edge n → Bool) :
    Hd G 1 = ∑ j : Fin n,
      if j.val = 0 then (0 : ℝ)
      else if adj G (src n hn) j then 1 else 0 := by
  classical
  simp only [Hd, Finset.Icc_self, Finset.sum_singleton]
  apply Finset.sum_congr rfl
  intro j hj
  exact walkLevel_one G j hn

private lemma Hd_one_oneGraph (n : ℕ) (hn : 3 ≤ n) (b : Bool) :
    Hd (oneGraph n hn b) 1 = if b then (1 : ℝ) else 0 := by
  classical
  rw [Hd_one n hn]
  simp_rw [adj_src_oneGraph]
  have hs : ∀ j : Fin n,
      (if j.val = 0 then (0 : ℝ)
        else if (if j = dst n hn then b else false) then 1 else 0) =
      (if j = dst n hn then (if b then 1 else 0) else 0) := by
    intro j
    by_cases hj : j = dst n hn
    · subst j
      simp [dst]
    · simp [hj]
  simp_rw [hs]
  simp

end OMA.S_mo_143115

namespace OMA.S_mo_143115

private def oneWeights (t : ℝ) (b : Bool) : ℝ :=
  if b then t else 1 - t

private noncomputable def oneProbs (n : ℕ) (hn : 3 ≤ n) (t : ℝ)
    (e : Edge n) : ℝ := by
  classical
  exact if e = e0 n hn then t else 0

private lemma oneLaw (n : ℕ) (hn : 3 ≤ n) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsIndependentBernoulliLaw Bool (oneWeights t)
      (oneGraph n hn) (oneProbs n hn t) := by
  classical
  unfold IsIndependentBernoulliLaw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    cases b <;> simp [oneWeights] <;> linarith
  · simp [oneWeights, Fintype.sum_bool]
  · intro e
    by_cases he : e = e0 n hn
    · simp [oneProbs, he, ht0, ht1]
    · simp [oneProbs, he]
  · intro S
    by_cases hsub : S ⊆ {e0 n hn}
    · rcases Finset.subset_singleton_iff.mp hsub with hnone | hone
      · subst S
        simp [oneWeights, oneGraph, oneProbs, Fintype.sum_bool]
      · subst S
        simp [oneWeights, oneGraph, oneProbs, Fintype.sum_bool]
    · have hex : ∃ e ∈ S, e ≠ e0 n hn := by
        by_contra h
        push_neg at h
        apply hsub
        intro e he
        simp [h e he]
      obtain ⟨e, hes, hne⟩ := hex
      have hprod : (∏ ee ∈ S, oneProbs n hn t ee) = 0 :=
        Finset.prod_eq_zero hes (by simp [oneProbs, hne])
      rw [hprod]
      apply Finset.sum_eq_zero
      intro b hb
      have hnot : ¬ (∀ ee ∈ S, oneGraph n hn b ee = true) := by
        intro hall
        have hbad := hall e hes
        simp [oneGraph, hne] at hbad
      simp [hnot]

end OMA.S_mo_143115

namespace OMA.S_mo_143115

private lemma meanOne (n : ℕ) (hn : 3 ≤ n) (t : ℝ) :
    MeanHd Bool (oneWeights t) (oneGraph n hn) 1 = t := by
  classical
  unfold MeanHd
  rw [Fintype.sum_bool]
  simp [oneWeights, Hd_one_oneGraph]

private lemma tailOne (n : ℕ) (hn : 3 ≤ n) (t c : ℝ)
    (ht : 0 ≤ t) (hc : 0 < c) (hlog : 1 ≤ Real.log (n : ℝ))
    (hsmall : c * t * Real.log (n : ℝ) < 1) :
    TailHd Bool (oneWeights t) (oneGraph n hn) 1 c = t := by
  classical
  have hzero : 0 ≤ c * t * Real.log (n : ℝ) := by
    apply mul_nonneg
    · exact mul_nonneg (le_of_lt hc) ht
    · linarith
  unfold TailHd
  rw [meanOne n hn t]
  rw [Fintype.sum_bool]
  have hfalse : ¬ c * t * Real.log (n : ℝ) <
      Hd (oneGraph n hn false) 1 := by
    rw [Hd_one_oneGraph]
    simpa using hzero
  have htrue : c * t * Real.log (n : ℝ) <
      Hd (oneGraph n hn true) 1 := by
    simpa [Hd_one_oneGraph] using hsmall
  simp [hfalse, htrue, oneWeights]

end OMA.S_mo_143115


private theorem counterexample_parameters (c cp : ℝ) (hc : 0 < c) (hcp : 0 < cp) :
    ∃ n : ℕ, 3 ≤ n ∧
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
        (1 : ℝ) ≤ Real.log (n : ℝ) ∧
        c * p * Real.log (n : ℝ) < 1 ∧
        cp / (n : ℝ) < p := by
  let K : ℝ := cp + 1
  have hK : 0 < K := by dsimp [K]; linarith
  have hcK : 0 < c * K := mul_pos hc hK
  have hδ : 0 < (c * K)⁻¹ := inv_pos.mpr hcK
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hratio : Filter.Tendsto (fun n : ℕ =>
      Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hcast
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      3 ≤ n ∧ K ≤ (n : ℝ) ∧ 1 ≤ Real.log (n : ℝ) ∧
        Real.log (n : ℝ) / (n : ℝ) < (c * K)⁻¹ :=
    (Filter.eventually_ge_atTop 3).and
      ((hcast.eventually (Filter.eventually_ge_atTop K)).and
        ((hlog.eventually (Filter.eventually_ge_atTop 1)).and
          (hratio.eventually (eventually_lt_nhds hδ))))
  obtain ⟨n, hn3, hnK, hnlog, hsmall⟩ := hev.exists
  have hnpositive : (0 : ℝ) < (n : ℝ) := by
    have hnpositiveNat : 0 < n := by omega
    exact_mod_cast hnpositiveNat
  refine ⟨n, hn3, K / (n : ℝ), div_nonneg (le_of_lt hK) (le_of_lt hnpositive), ?_, hnlog, ?_, ?_⟩
  · exact (div_le_one hnpositive).2 hnK
  · calc
      c * (K / (n : ℝ)) * Real.log (n : ℝ) =
          (c * K) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
      _ < (c * K) * (c * K)⁻¹ := mul_lt_mul_of_pos_left hsmall hcK
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hcK)
  · have hcpK : cp < K := by dsimp [K]; linarith
    exact div_lt_div_of_pos_right hcpK hnpositive

open OMA.S_mo_143115

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143115.main) := by
  intro h
  rcases h with ⟨c, cp, hc, hcp, hbound⟩
  obtain ⟨n, hn, t, ht0, ht1, hlog, hsmall, hgt⟩ :=
    counterexample_parameters c cp hc hcp
  have hlaw : IsIndependentBernoulliLaw Bool (oneWeights t)
      (oneGraph n hn) (oneProbs n hn t) :=
    oneLaw n hn t ht0 ht1
  have hb := hbound n hn 1 (by omega) (by simpa using hlog)
      Bool (oneWeights t) (oneGraph n hn) (oneProbs n hn t) hlaw
  rw [tailOne n hn t c ht0 hc hlog hsmall] at hb
  exact (not_le_of_gt hgt) hb
