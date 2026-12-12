import OMAStatements.S_mo_435157

open TopologicalSpace Metric Set
open scoped BigOperators

namespace OMA.S_mo_435157_Proof

private abbrev T3 : Type :=
  { v : Fin 3 → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i : Fin 3, v i ≤ 1 }

private lemma T3_compact : CompactSpace T3 := by
  rw [← isCompact_univ_iff]
  have hsub : IsCompact { v : Fin 3 → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i : Fin 3, v i ≤ 1 } := by
    have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hclosed : IsClosed { v : Fin 3 → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i : Fin 3, v i ≤ 1 } := by
      have h1 : IsClosed { v : Fin 3 → ℝ | ∀ i, 0 ≤ v i } := by
        have : { v : Fin 3 → ℝ | ∀ i, 0 ≤ v i } = ⋂ i : Fin 3, { v : Fin 3 → ℝ | 0 ≤ v i } := by
          ext v; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { v : Fin 3 → ℝ | ∑ i : Fin 3, v i ≤ 1 } :=
        isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    refine hbox.of_isClosed_subset hclosed fun v hv => ?_
    intro i _
    refine ⟨hv.1 i, ?_⟩
    have hle : v i ≤ ∑ j : Fin 3, v j :=
      Finset.single_le_sum (f := fun j => v j) (fun j _ => hv.1 j) (Finset.mem_univ i)
    linarith [hv.2]
  exact isCompact_iff_compactSpace.mp hsub |>.isCompact_univ

private lemma T3_geodesic : OMA.S_mo_435157.geodesic T3 := by
  intro x y
  let γ : Set.Icc (0 : ℝ) 1 → T3 := fun t =>
    ⟨fun i => (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i,
      ⟨fun i => by
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
          nlinarith [x.2.1 i, y.2.1 i],
        by
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
          have hsum : ∑ i : Fin 3, ((1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i) =
              (1 - (t : ℝ)) * ∑ i : Fin 3, x.1 i + (t : ℝ) * ∑ i : Fin 3, y.1 i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hsum]
          nlinarith [x.2.2, y.2.2]⟩⟩
  refine ⟨γ, ?_, ?_, ?_⟩
  · ext i; simp [γ]
  · ext i; simp [γ]
  · intro s t
    change dist (γ s).1 (γ t).1 = |(s : ℝ) - (t : ℝ)| * dist x.1 y.1
    have hcoeff : ∀ i : Fin 3,
        dist ((γ s).1 i) ((γ t).1 i) = |(s : ℝ) - (t : ℝ)| * dist (x.1 i) (y.1 i) := by
      intro i
      rw [Real.dist_eq, Real.dist_eq]
      have hsub : (γ s).1 i - (γ t).1 i = ((s : ℝ) - (t : ℝ)) * (y.1 i - x.1 i) := by
        simp [γ]; ring
      rw [hsub, abs_mul, abs_sub_comm (y.1 i) (x.1 i)]
    apply le_antisymm
    · rw [dist_pi_le_iff (mul_nonneg (abs_nonneg _) dist_nonneg)]
      intro i
      rw [hcoeff i]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x.1 y.1 i) (abs_nonneg _)
    · have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin 3 => nndist (x.1 j) (y.1 j))
      have hdist_eq : dist x.1 y.1 = dist (x.1 i) (y.1 i) := by
        apply le_antisymm
        · rw [dist_pi_le_iff dist_nonneg]
          intro j
          rw [← coe_nndist, ← coe_nndist, NNReal.coe_le_coe, ← hi]
          exact Finset.le_sup (f := fun k : Fin 3 => nndist (x.1 k) (y.1 k)) (Finset.mem_univ j)
        · exact dist_le_pi_dist x.1 y.1 i
      rw [hdist_eq, ← hcoeff i]
      exact dist_le_pi_dist (γ s).1 (γ t).1 i

private noncomputable def pSel (A : NonemptyCompacts T3) : T3 :=
  ⟨fun i => sInf ((fun v : T3 => v.1 i) '' (A : Set T3)),
    ⟨fun i => by
        apply Real.sInf_nonneg
        rintro _ ⟨v, _, rfl⟩
        exact v.2.1 i,
      by
        obtain ⟨a₀, ha₀⟩ := A.nonempty
        have hle : ∀ i : Fin 3, sInf ((fun v : T3 => v.1 i) '' (A : Set T3)) ≤ a₀.1 i := by
          intro i
          apply csInf_le
          · exact ⟨0, by rintro _ ⟨v, _, rfl⟩; exact v.2.1 i⟩
          · exact ⟨a₀, ha₀, rfl⟩
        calc ∑ i : Fin 3, sInf ((fun v : T3 => v.1 i) '' (A : Set T3))
            ≤ ∑ i : Fin 3, a₀.1 i := Finset.sum_le_sum fun i _ => hle i
          _ ≤ 1 := a₀.2.2⟩⟩

private lemma T3_nice : OMA.S_mo_435157.nice T3 := by
  refine ⟨pSel, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro A B
    rw [NNReal.coe_one, one_mul]
    have hcoord : ∀ (C D : NonemptyCompacts T3) (i : Fin 3),
        (pSel C).1 i ≤ (pSel D).1 i + dist C D := by
      intro C D i
      have hbddC : BddBelow ((fun v : T3 => v.1 i) '' (C : Set T3)) :=
        ⟨0, by rintro _ ⟨v, _, rfl⟩; exact v.2.1 i⟩
      have hneD : ((fun v : T3 => v.1 i) '' (D : Set T3)).Nonempty := D.nonempty.image _
      have hle_all : ∀ d ∈ (D : Set T3), (pSel C).1 i - dist C D ≤ d.1 i := by
        intro d hd
        obtain ⟨c, hc, hcd⟩ := C.isCompact.exists_infDist_eq_dist C.nonempty d
        have hinf : Metric.infDist d (C : Set T3) ≤ dist C D := by
          rw [dist_comm]
          exact Metric.infDist_le_hausdorffDist_of_mem hd
            (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded D.nonempty C.nonempty
              D.isCompact.isBounded C.isCompact.isBounded)
        have hdist_dc : dist d c ≤ dist C D := hcd.symm ▸ hinf
        have hci : |d.1 i - c.1 i| ≤ dist C D :=
          (Real.dist_eq (d.1 i) (c.1 i) ▸ dist_le_pi_dist d.1 c.1 i).trans hdist_dc
        have hpc : (pSel C).1 i ≤ c.1 i := csInf_le hbddC ⟨c, hc, rfl⟩
        linarith [(abs_le.mp hci).1]
      have hle_inf : (pSel C).1 i - dist C D ≤ (pSel D).1 i := by
        apply le_csInf hneD
        rintro _ ⟨d, hd, rfl⟩
        exact hle_all d hd
      linarith
    change dist (pSel A).1 (pSel B).1 ≤ dist A B
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    rw [Real.dist_eq, abs_le]
    have h1 := hcoord A B i
    have h2 := hcoord B A i
    rw [dist_comm B A] at h2
    exact ⟨by linarith, by linarith⟩
  · intro x A hA
    ext i
    simp [pSel, hA]

private noncomputable def starDist (a b : Fin 4) : ℝ :=
  if a = b then 0 else if a = 3 ∨ b = 3 then 1 / 2 else 1

private structure Star4 where
  val : Fin 4

private noncomputable instance : MetricSpace Star4 where
  dist a b := starDist a.val b.val
  dist_self a := by simp [starDist]
  dist_comm a b := by
    unfold starDist
    by_cases h : a.val = b.val
    · rw [h]
    · have h' : b.val ≠ a.val := Ne.symm h
      simp [h, h', or_comm]
  dist_triangle a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> (simp [starDist]; try norm_num)
  eq_of_dist_eq_zero {a b} h := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    congr 1
    by_contra hne
    fin_cases a <;> fin_cases b <;> (simp [starDist] at h; try exact hne rfl)

private lemma T3_not_injective : ¬ OMA.S_mo_435157.metricInjective T3 := by
  intro hinj
  let S : Set Star4 := {⟨0⟩, ⟨1⟩, ⟨2⟩}
  let v0 : T3 := ⟨![1, 0, 0], ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩⟩
  let v1 : T3 := ⟨![0, 1, 0], ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩⟩
  let v2 : T3 := ⟨![0, 0, 1], ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩⟩
  let f : S → T3 := fun a =>
    if a.1.val = 0 then v0 else if a.1.val = 1 then v1 else v2
  have hf : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩
    rw [NNReal.coe_one, one_mul]
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by
      simp only [S, mem_insert_iff, mem_singleton_iff, Star4.mk.injEq] at ha
      exact ha
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by
      simp only [S, mem_insert_iff, mem_singleton_iff, Star4.mk.injEq] at hb
      exact hb
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      change dist _ _ ≤ starDist _ _ <;>
      simp only [f, starDist, Fin.reduceEq, ↓reduceIte, or_self]
    · simp
    · change dist v0.1 v1.1 ≤ 1; rw [dist_pi_le_iff (by norm_num)]; intro i; fin_cases i <;> simp [v0, v1]
    · change dist v0.1 v2.1 ≤ 1; rw [dist_pi_le_iff (by norm_num)]; intro i; fin_cases i <;> simp [v0, v2]
    · change dist v1.1 v0.1 ≤ 1; rw [dist_pi_le_iff (by norm_num)]; intro i; fin_cases i <;> simp [v1, v0]
    · simp
    · change dist v1.1 v2.1 ≤ 1; rw [dist_pi_le_iff (by norm_num)]; intro i; fin_cases i <;> simp [v1, v2]
    · change dist v2.1 v0.1 ≤ 1; rw [dist_pi_le_iff (by norm_num)]; intro i; fin_cases i <;> simp [v2, v0]
    · change dist v2.1 v1.1 ≤ 1; rw [dist_pi_le_iff (by norm_num)]; intro i; fin_cases i <;> simp [v2, v1]
    · simp
  obtain ⟨g, hg, hgf⟩ := hinj Star4 S f hf
  rw [lipschitzWith_iff_dist_le_mul] at hg
  have h0 : dist (g ⟨3⟩) v0 ≤ 1 / 2 := by
    have h := hg ⟨3⟩ ⟨0⟩
    have hval : g ⟨0⟩ = v0 := hgf ⟨⟨0⟩, by simp [S]⟩
    rw [hval, NNReal.coe_one, one_mul] at h
    change dist (g ⟨3⟩) v0 ≤ starDist 3 0 at h
    simpa [starDist] using h
  have h1 : dist (g ⟨3⟩) v1 ≤ 1 / 2 := by
    have h := hg ⟨3⟩ ⟨1⟩
    have hval : g ⟨1⟩ = v1 := hgf ⟨⟨1⟩, by simp [S]⟩
    rw [hval, NNReal.coe_one, one_mul] at h
    change dist (g ⟨3⟩) v1 ≤ starDist 3 1 at h
    simpa [starDist] using h
  have h2 : dist (g ⟨3⟩) v2 ≤ 1 / 2 := by
    have h := hg ⟨3⟩ ⟨2⟩
    have hval : g ⟨2⟩ = v2 := hgf ⟨⟨2⟩, by simp [S]⟩
    rw [hval, NNReal.coe_one, one_mul] at h
    change dist (g ⟨3⟩) v2 ≤ starDist 3 2 at h
    simpa [starDist] using h
  have hx0 : 1 / 2 ≤ (g ⟨3⟩).1 0 := by
    have h := (dist_le_pi_dist (g ⟨3⟩).1 v0.1 0).trans h0
    rw [Real.dist_eq, abs_le] at h
    have hv : v0.1 0 = 1 := rfl
    linarith [h.1]
  have hx1 : 1 / 2 ≤ (g ⟨3⟩).1 1 := by
    have h := (dist_le_pi_dist (g ⟨3⟩).1 v1.1 1).trans h1
    rw [Real.dist_eq, abs_le] at h
    have hv : v1.1 1 = 1 := rfl
    linarith [h.1]
  have hx2 : 1 / 2 ≤ (g ⟨3⟩).1 2 := by
    have h := (dist_le_pi_dist (g ⟨3⟩).1 v2.1 2).trans h2
    rw [Real.dist_eq, abs_le] at h
    have hv : v2.1 2 = 1 := rfl
    linarith [h.1]
  have hsum : ∑ i : Fin 3, (g ⟨3⟩).1 i ≤ 1 := (g ⟨3⟩).2.2
  rw [Fin.sum_univ_three] at hsum
  linarith

private lemma main_proof : ∃ (X : Type) (m : MetricSpace X),
    letI : MetricSpace X := m
    OMA.S_mo_435157.nice X ∧ CompactSpace X ∧ OMA.S_mo_435157.geodesic X ∧
      ¬ OMA.S_mo_435157.metricInjective X :=
  ⟨T3, inferInstance, T3_nice, T3_compact, T3_geodesic, T3_not_injective⟩

end OMA.S_mo_435157_Proof

theorem OMA.solution : type_of% @OMA.S_mo_435157.main :=
  OMA.S_mo_435157_Proof.main_proof
