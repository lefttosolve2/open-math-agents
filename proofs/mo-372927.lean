import OMAStatements.S_mo_372927
import Mathlib

namespace OMA.MO372927
open MeasureTheory OMA.S_mo_372927 Set

noncomputable def g : ℝ → ℝ := fun x => Real.exp (-1 * x ^ 2)

theorem g_pos (x : ℝ) : 0 < g x := Real.exp_pos _

theorem g_meas : Measurable g := by
  unfold g; fun_prop

theorem g_int : Integrable g volume := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)

theorem not_new (s : ℝ) : ¬ IsNewIntegral (volume : Measure ℝ) g s := by
  intro hs
  obtain ⟨𝒜, ⟨hcount, hmem, hdisj, hE⟩, hall⟩ := hs (Ioo (s - 1) (s + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
  set E := ⋃₀ 𝒜 with hEdef
  -- a point outside E
  have hEne : E ≠ univ := by
    intro h
    have := hE.2
    rw [h, Real.volume_univ] at this
    exact this rfl
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ ∉ E := by
    by_contra hcon
    push Not at hcon
    exact hEne (eq_univ_of_forall hcon)
  set δ := g c₀ with hδ
  have hδpos : 0 < δ := g_pos c₀
  set e := (volume E).toReal with he
  set M := (|s| + 2) / δ with hM
  set R := (M + e) / 2 + 1 with hR
  set C : Set ℝ := insert c₀ (Icc (-R) R \ E) with hC
  have hCmeas : MeasurableSet C := (measurableSet_Icc.diff hE.1).insert c₀
  have hCfin : volume C ≠ ⊤ := by
    have : volume C ≤ volume (insert c₀ (Icc (-R) R)) := by
      apply measure_mono
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr hx.1
    refine ne_top_of_le_ne_top ?_ this
    rw [Set.insert_eq]
    refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    rw [measure_singleton, zero_add]
    exact measure_Icc_lt_top.ne
  have hCE : Disjoint C E := by
    rw [Set.disjoint_left]
    intro x hx hxE
    rcases hx with hx | hx
    · exact hc₀ (hx ▸ hxE)
    · exact hx.2 hxE
  have hCnotin : C ∉ 𝒜 := by
    intro h
    have : C ⊆ E := subset_sUnion_of_mem h
    exact hc₀ (this (mem_insert c₀ _))
  -- the measure of C is large
  have hEfin : volume E ≠ ⊤ := hE.2
  have hCbig : M ≤ (volume C).toReal := by
    have h1 : volume (Icc (-R) R) - volume E ≤ volume (Icc (-R) R \ E) := le_measure_sdiff
    have h2 : volume (Icc (-R) R \ E) ≤ volume C := measure_mono (subset_insert _ _)
    have h3 : volume (Icc (-R) R) = ENNReal.ofReal (R - -R) := Real.volume_Icc
    have hEeq : volume E = ENNReal.ofReal e := (ENNReal.ofReal_toReal hEfin).symm
    have h4 : ENNReal.ofReal (R - -R - e) ≤ volume C := by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ← h3, ← hEeq]
      exact h1.trans h2
    have h5 : R - -R - e ≤ (volume C).toReal := (ENNReal.ofReal_le_iff_le_toReal hCfin).mp h4
    have : R - -R - e = M + 2 := by rw [hR]; ring
    linarith
  -- the family B
  set 𝓑 : Set (Set ℝ) := insert C 𝒜 with h𝓑
  have hB : Omega volume 𝓑 := by
    refine ⟨hcount.insert C, ?_, ?_, ?_⟩
    · intro B hB
      rcases hB with hB | hB
      · subst hB; exact ⟨⟨hCmeas, hCfin⟩, ⟨c₀, mem_insert _ _⟩⟩
      · exact hmem B hB
    · refine hdisj.insert ?_
      intro j hj _
      exact hCE.mono_right (subset_sUnion_of_mem hj)
    · rw [sUnion_insert]
      refine ⟨hCmeas.union hE.1, ?_⟩
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hCfin, hEfin⟩) (measure_union_le _ _)
  have hRef : Refines 𝒜 𝓑 := by
    intro A hA
    exact ⟨{A}, singleton_subset_iff.mpr (mem_insert_of_mem _ hA), (sUnion_singleton A).symm⟩
  have hne : ∀ B : 𝓑, (B : Set ℝ).Nonempty := by
    intro B
    rcases B.2 with hB | hB
    · rw [hB]; exact ⟨c₀, mem_insert _ _⟩
    · exact (hmem _ hB).2
  classical
  let b : 𝓑 → ℝ := fun B => if (B : Set ℝ) = C then c₀ else (hne B).some
  have hb : ∀ B : 𝓑, b B ∈ (B : Set ℝ) := by
    intro B
    by_cases h : (B : Set ℝ) = C
    · simp only [b, h]; exact mem_insert _ _
    · simp only [b, h, if_false]; exact (hne B).some_mem
  obtain ⟨t, ht, hsum⟩ := hall 𝓑 hB hRef b hb
  let Cb : 𝓑 := ⟨C, mem_insert _ _⟩
  have hle := le_hasSum hsum Cb (fun j _ => mul_nonneg (g_pos _).le ENNReal.toReal_nonneg)
  have hbC : b Cb = c₀ := by simp [b, Cb]
  rw [hbC] at hle
  have hprod : |s| + 2 ≤ g c₀ * (volume (Cb : Set ℝ)).toReal := by
    have : δ * M = |s| + 2 := by rw [hM]; field_simp
    calc |s| + 2 = δ * M := this.symm
      _ ≤ δ * (volume C).toReal := mul_le_mul_of_nonneg_left hCbig hδpos.le
  have := ht.2
  have hs : s ≤ |s| := le_abs_self s
  linarith

end OMA.MO372927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372927.main) := by
  intro h
  have h1 := (h ℝ MeasureTheory.volume OMA.MO372927.g OMA.MO372927.g_meas
    (fun x => (OMA.MO372927.g_pos x).le)).mp OMA.MO372927.g_int
  obtain ⟨s, hs⟩ := h1
  exact OMA.MO372927.not_new s hs
