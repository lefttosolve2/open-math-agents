import OMAStatements.S_arxiv_2406_17619

open Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2406_17619

private lemma measurable_endpoint (S : ℕ → ℝ) : Measurable (endpoint S) := by
  classical
  refine measurable_to_countable' fun k => ?_
  cases k with
  | zero =>
    have hpre : endpoint S ⁻¹' {0} = ⋂ j : ℕ, (Ico (S j) (S (j + 1)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff]
      unfold endpoint
      split_ifs with h
      · simp only [Nat.succ_ne_zero, false_iff, not_forall, not_not]
        exact h
      · simp only [true_iff]
        intro j hj
        exact h ⟨j, hj⟩
    rw [hpre]
    exact MeasurableSet.iInter fun _ => measurableSet_Ico.compl
  | succ m =>
    have hpre : endpoint S ⁻¹' {m + 1} =
        Ico (S m) (S (m + 1)) ∩ ⋂ j ∈ Finset.range m, (Ico (S j) (S (j + 1)))ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_compl_iff]
      unfold endpoint
      split_ifs with h
      · simp only [Nat.add_right_cancel_iff, Nat.find_eq_iff]
      · simp only [Nat.zero_ne_add_one, false_iff, not_and]
        intro hm
        exact absurd ⟨m, hm⟩ h
    rw [hpre]
    exact measurableSet_Ico.inter (MeasurableSet.biInter (Finset.countable_toSet _)
      fun _ _ => measurableSet_Ico.compl)

private lemma tailMass_zero {ψ : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T) (hψ1 : ψ 1 = 1) :
    tailMass ψ T 0 = 0 := by
  unfold tailMass
  refine Finset.prod_eq_zero (i := 1) ?_ ?_
  · simp [Finset.mem_Ioc]; omega
  · simp [hψ1]

private lemma tailMass_pos {ψ : ℕ → ℝ} {T : ℕ}
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) {v : ℕ} (hv1 : 1 ≤ v) (hvT : v ≤ T) :
    0 < tailMass ψ T v := by
  unfold tailMass
  refine Finset.prod_pos fun i hi => ?_
  rw [Finset.mem_Ioc] at hi
  linarith [(hψ i (by omega) hi.2).2]

private lemma tailMass_step {ψ : ℕ → ℝ} {T v : ℕ} (hv1 : 1 ≤ v) (hvT : v ≤ T) :
    tailMass ψ T (v - 1) = (1 - ψ v) * tailMass ψ T v := by
  unfold tailMass
  have hins : Finset.Ioc (v - 1) T = insert v (Finset.Ioc v T) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot : v ∉ Finset.Ioc v T := by simp [Finset.mem_Ioc]
  rw [hins, Finset.prod_insert hnot]

private lemma tailMass_lt_succ {ψ : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T) (hψ1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) {v : ℕ} (hv1 : 1 ≤ v) (hvT : v ≤ T) :
    tailMass ψ T (v - 1) < tailMass ψ T v := by
  rw [tailMass_step hv1 hvT]
  have hpos := tailMass_pos hψ hv1 hvT
  by_cases hv : v = 1
  · subst hv; rw [hψ1]; linarith
  · have hψpos : 0 < ψ v := (hψ v (by omega) hvT).1
    nlinarith

private lemma tailMass_mono {ψ : ℕ → ℝ} {T : ℕ} (hT : 2 ≤ T) (hψ1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ T → tailMass ψ T a ≤ tailMass ψ T b := by
  intro a b hab
  induction b with
  | zero =>
    intro _; have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    intro hbT
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := tailMass_lt_succ hT hψ1 hψ (by omega : 1 ≤ b + 1) hbT
      simp only [Nat.add_sub_cancel] at h2
      linarith

private lemma tailMass_ge_eq_one {ψ : ℕ → ℝ} {T i : ℕ} (hi : T ≤ i) :
    tailMass ψ T i = 1 := by
  unfold tailMass
  have hemp : Finset.Ioc i T = ∅ := by
    ext j; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.prod_empty]

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619.main := by
  intro Ω _ P _ T m hT hm ψ hψ1 hψ U hU hIndep hmap
  refine ⟨hIndep.comp (fun _ => endpoint (tailMass ψ T)) (fun _ => measurable_endpoint _), ?_⟩
  intro e v hv0 hvt
  have hvT : v ≤ T := le_trans (le_of_lt hvt) e.1.2.2
  have ht1_ge : 1 ≤ e.1.val - 1 := by have := e.1.2.1; omega
  have ht1_le : e.1.val - 1 ≤ T := by have := e.1.2.2; omega
  have hv_le_t1 : v ≤ e.1.val - 1 := by omega
  let S := tailMass ψ T
  have hpre : endpoint S ⁻¹' {v} = Ico (S (v - 1)) (S v) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    unfold endpoint
    constructor
    · intro h
      split_ifs at h with hex
      · have hfind : Nat.find hex = v - 1 := by omega
        have hspec := Nat.find_spec hex
        rw [hfind, Nat.sub_add_cancel (by omega : 1 ≤ v)] at hspec
        exact hspec
      · omega
    · intro hx
      have hex : ∃ i : ℕ, x ∈ Ico (S i) (S (i + 1)) :=
        ⟨v - 1, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ v)]⟩
      rw [dif_pos hex]
      have hfind : Nat.find hex = v - 1 := by
        rw [Nat.find_eq_iff]
        refine ⟨by rwa [Nat.sub_add_cancel (by omega : 1 ≤ v)], ?_⟩
        intro j hj hx'
        have hj1 : j + 1 ≤ v - 1 := by omega
        have hle := tailMass_mono hT hψ1 hψ hj1 (by omega : v - 1 ≤ T)
        linarith [hx.1, hx'.2]
      omega
  have hcomp_pre : (endpoint S ∘ U e) ⁻¹' {v} = U e ⁻¹' Ico (S (v - 1)) (S v) := by
    rw [Set.preimage_comp, hpre]
  rw [hcomp_pre, ← Measure.map_apply (hU e) measurableSet_Ico, hmap e]
  rw [ProbabilityTheory.cond_apply measurableSet_Ico]
  have hS0 : S 0 = 0 := tailMass_zero hT hψ1
  have hSv1_nn : 0 ≤ S (v - 1) := by
    rw [← hS0]
    exact tailMass_mono hT hψ1 hψ (Nat.zero_le _) (by omega)
  have hSv_le : S v ≤ S (e.1.val - 1) := tailMass_mono hT hψ1 hψ hv_le_t1 ht1_le
  have hinter : Ico 0 (S (e.1.val - 1)) ∩ Ico (S (v - 1)) (S v) = Ico (S (v - 1)) (S v) := by
    ext x
    simp only [mem_inter_iff, mem_Ico]
    constructor
    · exact fun h => h.2
    · intro hx
      exact ⟨⟨le_trans hSv1_nn hx.1, lt_of_lt_of_le hx.2 hSv_le⟩, hx⟩
  rw [hinter, Real.volume_Ico, Real.volume_Ico, sub_zero]
  have hdiff : S v - S (v - 1) = ψ v * S v := by
    have hs := tailMass_step (ψ := ψ) (T := T) (by omega : 1 ≤ v) hvT
    change S (v - 1) = (1 - ψ v) * S v at hs
    linarith
  have hSt1_pos : 0 < S (e.1.val - 1) := tailMass_pos hψ ht1_ge ht1_le
  have hdiff_nn : 0 ≤ S v - S (v - 1) := by
    have := tailMass_lt_succ hT hψ1 hψ (by omega : 1 ≤ v) hvT
    linarith
  rw [hdiff, ← ENNReal.ofReal_inv_of_pos hSt1_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hSt1_pos.le)]
  congr 1
  ring
