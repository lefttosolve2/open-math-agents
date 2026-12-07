import OMAStatements.S_mo_467738

open Set

namespace OMA.S_mo_467738_Proof

private lemma hasDerivAt_comp_pair {F : ℝ × ℝ → ℝ} {D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hF : ∀ p, HasFDerivAt F (D p) p)
    {x v : ℝ → ℝ} {t : ℝ} (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s => F (x s, s)) (OMA.S_mo_467738.residualDefect D x v t) t := by
  have hpair : HasDerivAt (fun s => (x s, s)) (v t, (1 : ℝ)) t :=
    hx.prodMk (hasDerivAt_id t)
  exact HasFDerivAt.comp_hasDerivAt t (hF (x t, t)) hpair

private lemma hasDerivAt_horiz {F : ℝ × ℝ → ℝ} {D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    (hF : ∀ p, HasFDerivAt F (D p) p) (z T : ℝ) :
    HasDerivAt (fun s => F (s, T)) (OMA.S_mo_467738.horizontalSlope D z T) z := by
  have hpair : HasDerivAt (fun s => (s, T)) ((1 : ℝ), (0 : ℝ)) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z T)
  exact (hF (z, T)).comp_hasDerivAt z hpair

private theorem main_proof :
    ∀ (F : ℝ × ℝ → ℝ) (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)),
      (∀ p, HasFDerivAt F (D p) p) →
      ∀ (x v y w : ℝ → ℝ) (T ε m : ℝ),
        0 ≤ T → 0 ≤ ε → 0 < m →
        (∀ t ∈ Icc 0 T, HasDerivAt x (v t) t) →
        (∀ t ∈ Icc 0 T, HasDerivAt y (w t) t) →
        (∀ t ∈ Icc 0 T, OMA.S_mo_467738.residualDefect D x v t = 0) →
        (∀ t ∈ Icc 0 T, |OMA.S_mo_467738.residualDefect D y w t| ≤ ε) →
        (∀ z ∈ uIcc (x T) (y T), m ≤ |OMA.S_mo_467738.horizontalSlope D z T|) →
        m * |y T - x T| ≤ |F (y 0, 0) - F (x 0, 0)| + ε * T := by
  intro F D hF x v y w T ε m hT hε hm hx hy hrx hry hslope
  -- Step 1: F(x T, T) = F(x 0, 0)
  have hFx_const : F (x T, T) = F (x 0, 0) := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · rfl
    · have hcont : ContinuousOn (fun s => F (x s, s)) (Icc 0 T) :=
        fun t ht => (hasDerivAt_comp_pair hF (hx t ht)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => F (x s, s)) 0 t := by
        intro t ht
        have ht' : t ∈ Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        rw [← hrx t ht']
        exact hasDerivAt_comp_pair hF (hx t ht')
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => F (x s, s)) (fun _ => 0)
        hTpos hcont hdiff
      have hne : T - 0 ≠ 0 := by linarith
      have hzero : (F (x T, T) - F (x 0, 0)) / (T - 0) = 0 := hc.symm
      rw [div_eq_zero_iff] at hzero
      rcases hzero with hsub | hT0
      · linarith
      · exact (hne hT0).elim
  -- Step 2: |F(y T, T) - F(y 0, 0)| ≤ ε * T
  have hFy_bound : |F (y T, T) - F (y 0, 0)| ≤ ε * T := by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · have hcont : ContinuousOn (fun s => F (y s, s)) (Icc 0 T) :=
        fun t ht => (hasDerivAt_comp_pair hF (hy t ht)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s => F (y s, s)) (OMA.S_mo_467738.residualDefect D y w t) t :=
        fun t ht => hasDerivAt_comp_pair hF (hy t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun s => F (y s, s))
        (OMA.S_mo_467738.residualDefect D y w) hTpos hcont hdiff
      have hne : T ≠ 0 := ne_of_gt hTpos
      have hdiff_eq : F (y T, T) - F (y 0, 0) = OMA.S_mo_467738.residualDefect D y w c * T := by
        rw [sub_zero] at hc
        exact ((eq_div_iff hne).mp hc).symm
      rw [hdiff_eq, abs_mul, abs_of_pos hTpos]
      exact mul_le_mul_of_nonneg_right (hry c ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩) (le_of_lt hTpos)
  -- Step 3: m * |y T - x T| ≤ |F(y T, T) - F(x T, T)|
  have hhoriz_bound : m * |y T - x T| ≤ |F (y T, T) - F (x T, T)| := by
    rcases lt_trichotomy (x T) (y T) with hlt | heq | hgt
    · have hcont : ContinuousOn (fun s => F (s, T)) (Icc (x T) (y T)) :=
        fun z _ => (hasDerivAt_horiz hF z T).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo (x T) (y T),
          HasDerivAt (fun s => F (s, T)) (OMA.S_mo_467738.horizontalSlope D z T) z :=
        fun z _ => hasDerivAt_horiz hF z T
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (fun s => F (s, T))
        (fun z => OMA.S_mo_467738.horizontalSlope D z T) hlt hcont hdiff
      have hne : y T - x T ≠ 0 := by linarith
      have hfeq : F (y T, T) - F (x T, T) =
          OMA.S_mo_467738.horizontalSlope D ξ T * (y T - x T) :=
        ((eq_div_iff hne).mp hξ).symm
      rw [hfeq, abs_mul]
      have hξ_uicc : ξ ∈ uIcc (x T) (y T) := by
        rw [uIcc_of_le (le_of_lt hlt)]
        exact ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
      exact mul_le_mul_of_nonneg_right (hslope ξ hξ_uicc) (abs_nonneg _)
    · rw [heq, sub_self, abs_zero, mul_zero]
      exact abs_nonneg _
    · have hcont : ContinuousOn (fun s => F (s, T)) (Icc (y T) (x T)) :=
        fun z _ => (hasDerivAt_horiz hF z T).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo (y T) (x T),
          HasDerivAt (fun s => F (s, T)) (OMA.S_mo_467738.horizontalSlope D z T) z :=
        fun z _ => hasDerivAt_horiz hF z T
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (fun s => F (s, T))
        (fun z => OMA.S_mo_467738.horizontalSlope D z T) hgt hcont hdiff
      have hne : x T - y T ≠ 0 := by linarith
      have hfeq : F (x T, T) - F (y T, T) =
          OMA.S_mo_467738.horizontalSlope D ξ T * (x T - y T) :=
        ((eq_div_iff hne).mp hξ).symm
      have habs_eq : |F (y T, T) - F (x T, T)| = |F (x T, T) - F (y T, T)| := abs_sub_comm _ _
      have habs_xy : |y T - x T| = |x T - y T| := abs_sub_comm _ _
      rw [habs_eq, habs_xy, hfeq, abs_mul]
      have hξ_uicc : ξ ∈ uIcc (x T) (y T) := by
        rw [uIcc_of_ge (le_of_lt hgt)]
        exact ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
      exact mul_le_mul_of_nonneg_right (hslope ξ hξ_uicc) (abs_nonneg _)
  -- Step 4: Triangle inequality
  have htri : |F (y T, T) - F (x T, T)| ≤ |F (y 0, 0) - F (x 0, 0)| + |F (y T, T) - F (y 0, 0)| := by
    rw [hFx_const]
    have hsplit : F (y T, T) - F (x 0, 0) =
        (F (y 0, 0) - F (x 0, 0)) + (F (y T, T) - F (y 0, 0)) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith

end OMA.S_mo_467738_Proof

theorem OMA.solution : type_of% @OMA.S_mo_467738.main :=
  OMA.S_mo_467738_Proof.main_proof
