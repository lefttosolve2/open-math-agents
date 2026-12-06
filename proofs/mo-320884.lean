import OMAStatements.S_mo_320884

open Filter Topology MeasureTheory
open scoped ENNReal

private def cyl (N : ℕ) (E : Set (Fin N → ZMod 2)) : Set (ℕ → ZMod 2) :=
  {x | (fun i : Fin N => x i.val) ∈ E}

private def ptCyl (N : ℕ) (f : Fin N → ZMod 2) : Set (ℕ → ZMod 2) :=
  cyl N {f}

private lemma isOpen_ptCyl (N : ℕ) (f : Fin N → ZMod 2) : IsOpen (ptCyl N f) := by
  have heq : ptCyl N f = ⋂ i : Fin N, {x : ℕ → ZMod 2 | x i.val = f i} := by
    ext x
    simp [ptCyl, cyl, funext_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_discrete ({f i} : Set (ZMod 2))).preimage
    (continuous_apply (i.val : ℕ) : Continuous fun x : ℕ → ZMod 2 => x i.val)

private lemma isOpen_cyl (N : ℕ) (E : Set (Fin N → ZMod 2)) : IsOpen (cyl N E) := by
  have heq : cyl N E = ⋃ f ∈ E, ptCyl N f := by
    ext x
    simp [cyl, ptCyl, Set.mem_iUnion]
  rw [heq]
  exact isOpen_biUnion fun f _ => isOpen_ptCyl N f

private lemma open_eq_iUnion_ptCyl (W : Set (ℕ → ZMod 2)) (hW : IsOpen W) :
    W = ⋃ p ∈ {p : Σ N : ℕ, Fin N → ZMod 2 | ptCyl p.1 p.2 ⊆ W}, ptCyl p.1 p.2 := by
  ext x
  constructor
  · intro hx
    rw [isOpen_pi_iff] at hW
    obtain ⟨I, w, hw, hIsub⟩ := hW x hx
    let N : ℕ := I.sup id + 1
    let f : Fin N → ZMod 2 := fun i => x i.val
    refine Set.mem_biUnion (show (⟨N, f⟩ : Σ N : ℕ, Fin N → ZMod 2) ∈ _ from ?_) ?_
    · intro y hy
      apply hIsub
      intro i hi
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have hyi : y i = x i := congrFun hy ⟨i, hiN⟩
      rw [hyi]
      exact (hw i hi).2
    · rfl
  · rintro ⟨_, ⟨p, rfl⟩, ⟨_, ⟨hp, rfl⟩, hxp⟩⟩
    exact hp hxp

private lemma free_ultrafilter_nonborel (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ¬ @MeasurableSet (ℕ → ZMod 2) (borel (ℕ → ZMod 2))
      {x : ℕ → ZMod 2 | {k : ℕ | x k = 0} ∈ U} := by
  let : MeasurableSpace (ℕ → ZMod 2) := borel (ℕ → ZMod 2)
  have : BorelSpace (ℕ → ZMod 2) := ⟨rfl⟩
  let μ : Measure (ℕ → ZMod 2) :=
    Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ℕ → ZMod 2))
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  let S : Set (ℕ → ZMod 2) := {x | {k : ℕ | x k = 0} ∈ U}
  intro hS
  have hone : ∀ x : ℕ → ZMod 2, (x + fun _ : ℕ => (1 : ZMod 2)) ∈ S ↔ x ∉ S := by
    intro x
    have hx01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have heq : {k : ℕ | (x + fun _ : ℕ => (1 : ZMod 2)) k = 0} = {k : ℕ | x k = 0}ᶜ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      have hk : (x + fun _ : ℕ => (1 : ZMod 2)) k = x k + 1 := rfl
      rw [hk]
      rcases hx01 (x k) with h | h <;> (rw [h]; decide)
    change {k : ℕ | (x + fun _ : ℕ => (1 : ZMod 2)) k = 0} ∈ U ↔ {k : ℕ | x k = 0} ∉ U
    rw [heq]
    exact U.compl_mem_iff_notMem
  have hshift1 : (fun x : ℕ → ZMod 2 => x + fun _ : ℕ => (1 : ZMod 2)) ⁻¹' S = Sᶜ := by
    ext x; exact hone x
  have hmeas_one : μ S = μ Sᶜ := by
    have hpre := MeasureTheory.measure_preimage_add_right μ (fun _ : ℕ => (1 : ZMod 2)) S
    rw [hshift1] at hpre
    exact hpre.symm
  have hadd_meas : μ S + μ Sᶜ = 1 := by
    have hle1 : μ S ≤ 1 := (measure_mono (Set.subset_univ S)).trans measure_univ.le
    rw [measure_compl hS (measure_ne_top μ S), measure_univ]
    exact add_tsub_cancel_of_le hle1
  have hμS : μ S = 1 / 2 := by
    rw [← hmeas_one] at hadd_meas
    have h2 : (2 : ℝ≥0∞) * μ S = 1 := by
      calc (2 : ℝ≥0∞) * μ S = μ S + μ S := two_mul _
        _ = 1 := hadd_meas
    have h2' : (2 : ℝ≥0∞) * μ S = (2 : ℝ≥0∞) * (1 / 2) := by
      rw [h2, two_mul, ENNReal.add_halves]
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2'
  have hfin_inv : ∀ (c : ℕ → ZMod 2) (N : ℕ), (∀ k, N ≤ k → c k = 0) →
      (fun x : ℕ → ZMod 2 => x + c) ⁻¹' S = S := by
    intro c N hc
    ext x
    change {k : ℕ | x k + c k = 0} ∈ U ↔ {k : ℕ | x k = 0} ∈ U
    have hici : Set.Ici N ∈ (U : Filter ℕ) := hU (mem_atTop N)
    constructor
    · intro h
      exact U.mem_of_superset (U.inter_mem h hici) fun k ⟨hk1, hk2⟩ => by
        rw [Set.mem_ofPred_eq, hc k hk2, add_zero] at hk1; exact hk1
    · intro h
      exact U.mem_of_superset (U.inter_mem h hici) fun k ⟨hk1, hk2⟩ => by
        show x k + c k = 0
        rw [hc k hk2, add_zero]; exact hk1
  let approxSet (A : Set (ℕ → ZMod 2)) : Prop :=
    MeasurableSet A ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∃ E : Set (Fin N → ZMod 2), μ (symmDiff A (cyl N E)) < ε
  have h_cyl_mono : ∀ {N M : ℕ} (hNM : N ≤ M) (E : Set (Fin N → ZMod 2)),
      ∃ E' : Set (Fin M → ZMod 2), cyl N E = cyl M E' := by
    intro N M hNM E
    refine ⟨{g | (fun i : Fin N => g ⟨i.val, lt_of_lt_of_le i.isLt hNM⟩) ∈ E}, ?_⟩
    ext x; rfl
  have h_approx_cyl : ∀ N (E : Set (Fin N → ZMod 2)), approxSet (cyl N E) := by
    intro N E
    refine ⟨(isOpen_cyl N E).measurableSet, fun ε hε => ?_⟩
    exact ⟨N, E, by simpa only [symmDiff_self, Set.bot_eq_empty, measure_empty] using hε⟩
  have h_approx_empty : approxSet ∅ := by
    simpa [cyl] using h_approx_cyl 0 ∅
  have h_approx_compl : ∀ A, approxSet A → approxSet Aᶜ := by
    intro A ⟨hAm, hAa⟩
    refine ⟨hAm.compl, fun ε hε => ?_⟩
    obtain ⟨N, E, h⟩ := hAa ε hε
    refine ⟨N, Eᶜ, ?_⟩
    have hcomp : symmDiff Aᶜ (cyl N Eᶜ) = symmDiff A (cyl N E) := by
      change symmDiff Aᶜ (cyl N E)ᶜ = symmDiff A (cyl N E)
      ext x
      simp only [Set.mem_symmDiff, Set.mem_compl_iff]
      tauto
    rwa [hcomp]
  have h_approx_union2 : ∀ A B, approxSet A → approxSet B → approxSet (A ∪ B) := by
    intro A B ⟨hAm, hAa⟩ ⟨hBm, hBa⟩
    refine ⟨hAm.union hBm, fun ε hε => ?_⟩
    have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨N1, E1, h1⟩ := hAa (ε / 2) hε2
    obtain ⟨N2, E2, h2⟩ := hBa (ε / 2) hε2
    let N := max N1 N2
    obtain ⟨E1', hE1'⟩ := h_cyl_mono (le_max_left N1 N2) E1
    obtain ⟨E2', hE2'⟩ := h_cyl_mono (le_max_right N1 N2) E2
    refine ⟨N, E1' ∪ E2', ?_⟩
    have hsub : symmDiff (A ∪ B) (cyl N (E1' ∪ E2')) ⊆
        symmDiff A (cyl N1 E1) ∪ symmDiff B (cyl N2 E2) := by
      rw [show cyl N (E1' ∪ E2') = cyl N E1' ∪ cyl N E2' by rfl, ← hE1', ← hE2']
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
      tauto
    calc μ (symmDiff (A ∪ B) (cyl N (E1' ∪ E2')))
        ≤ μ (symmDiff A (cyl N1 E1) ∪ symmDiff B (cyl N2 E2)) := measure_mono hsub
      _ ≤ μ (symmDiff A (cyl N1 E1)) + μ (symmDiff B (cyl N2 E2)) := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h1 h2
      _ = ε := ENNReal.add_halves ε
  have h_approx_biUnion_fin : ∀ (M : ℕ) (f : ℕ → Set (ℕ → ZMod 2)),
      (∀ n < M, approxSet (f n)) → approxSet (⋃ n ∈ Finset.range M, f n) := by
    intro M
    induction M with
    | zero =>
        intro f _; simpa using h_approx_empty
    | succ M ih =>
        intro f hf
        have hsplit : (⋃ n ∈ Finset.range (M + 1), f n) =
            (⋃ n ∈ Finset.range M, f n) ∪ f M := by
          ext x
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
          constructor
          · rintro ⟨n, hn, hxn⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
            · exact Or.inl ⟨n, hlt, hxn⟩
            · exact Or.inr hxn
          · rintro (⟨n, hn, hxn⟩ | hxM)
            · exact ⟨n, Nat.lt_succ_of_lt hn, hxn⟩
            · exact ⟨M, Nat.lt_succ_self M, hxM⟩
        rw [hsplit]
        exact h_approx_union2 _ _ (ih f fun n hn => hf n (Nat.lt_succ_of_lt hn)) (hf M (Nat.lt_succ_self M))
  have h_approx_iUnion : ∀ f : ℕ → Set (ℕ → ZMod 2), (∀ n, approxSet (f n)) →
      approxSet (⋃ n, f n) := by
    intro f hf
    have hUm : MeasurableSet (⋃ n, f n) := MeasurableSet.iUnion fun n => (hf n).1
    refine ⟨hUm, fun ε hε => ?_⟩
    by_cases htop : ε = ⊤
    · subst htop
      refine ⟨0, ∅, ?_⟩
      calc μ (symmDiff (⋃ n, f n) (cyl 0 ∅)) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ < ⊤ := by norm_num
    have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    have hM : ∃ M : ℕ, μ ((⋃ n, f n) \ ⋃ n ∈ Finset.range M, f n) < ε / 2 := by
      let g : ℕ → Set (ℕ → ZMod 2) := fun M => ⋃ n ∈ Finset.range M, f n
      have hbi : (⋃ n, f n) = ⋃ M : ℕ, g M := by
        ext x; simp only [g, Set.mem_iUnion, Finset.mem_range]
        constructor <;> rintro ⟨n, hn⟩
        · exact ⟨n + 1, n, Nat.lt_succ_self n, hn⟩
        · obtain ⟨k, _, hxk⟩ := hn
          exact ⟨k, hxk⟩
      have hmono : Monotone g := by
        intro a b hab x hx
        simp only [g, Set.mem_iUnion, Finset.mem_range] at hx ⊢
        obtain ⟨n, hn, hxn⟩ := hx
        exact ⟨n, lt_of_lt_of_le hn hab, hxn⟩
      have htm := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [← hbi] at htm
      by_cases h0 : μ (⋃ n, f n) = 0
      · refine ⟨0, ?_⟩
        calc μ ((⋃ n, f n) \ g 0) ≤ μ (⋃ n, f n) := measure_mono Set.sdiff_subset
          _ = 0 := h0
          _ < ε / 2 := hε2
      · have hlt : μ (⋃ n, f n) - ε / 2 < μ (⋃ n, f n) :=
          ENNReal.sub_lt_self (measure_ne_top μ _) h0 hε2.ne'
        have hev : ∀ᶠ M in atTop, μ (⋃ n, f n) - ε / 2 < μ (g M) := htm (Ioi_mem_nhds hlt)
        obtain ⟨M, hM'⟩ := hev.exists
        refine ⟨M, ?_⟩
        have hgm : MeasurableSet (g M) :=
          MeasurableSet.biUnion (Finset.countable_toSet _) fun n _ => (hf n).1
        have hsub : g M ⊆ ⋃ n, f n := by
          intro x hx
          simp only [g, Set.mem_iUnion, Finset.mem_range] at hx ⊢
          exact ⟨_, hx.choose_spec.2⟩
        rw [measure_sdiff hsub hgm.nullMeasurableSet (measure_ne_top μ _)]
        have hε2_ne : ε / 2 ≠ ⊤ := ENNReal.div_ne_top htop (by norm_num)
        have hlt_add : μ (⋃ n, f n) < μ (g M) + ε / 2 := by
          by_contra! hle
          exact absurd (ENNReal.le_sub_of_add_le_right hε2_ne hle) (not_le_of_gt hM')
        exact ENNReal.sub_lt_of_lt_add (measure_mono hsub) (add_comm (μ (g M)) (ε / 2) ▸ hlt_add)
    obtain ⟨M, hM⟩ := hM
    have hgm_approx : approxSet (⋃ n ∈ Finset.range M, f n) :=
      h_approx_biUnion_fin M f fun n _ => hf n
    obtain ⟨N, E, hE⟩ := hgm_approx.2 (ε / 2) hε2
    refine ⟨N, E, ?_⟩
    have hdiff_sub : symmDiff (⋃ n, f n) (cyl N E) ⊆
        ((⋃ n, f n) \ ⋃ n ∈ Finset.range M, f n) ∪
          symmDiff (⋃ n ∈ Finset.range M, f n) (cyl N E) := by
      intro x hx
      rw [Set.mem_union, Set.mem_sdiff]
      simp only [Set.mem_symmDiff] at hx ⊢
      by_cases hxM : x ∈ ⋃ n ∈ Finset.range M, f n
      · rcases hx with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨hxM, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, fun h => h2 (Set.iUnion₂_subset (fun n _ => Set.subset_iUnion f n) h)⟩)
      · rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl ⟨h1, hxM⟩
        · exact Or.inr (Or.inr ⟨h1, hxM⟩)
    calc μ (symmDiff (⋃ n, f n) (cyl N E))
        ≤ μ (((⋃ n, f n) \ ⋃ n ∈ Finset.range M, f n) ∪
            symmDiff (⋃ n ∈ Finset.range M, f n) (cyl N E)) := measure_mono hdiff_sub
      _ ≤ μ ((⋃ n, f n) \ ⋃ n ∈ Finset.range M, f n) +
            μ (symmDiff (⋃ n ∈ Finset.range M, f n) (cyl N E)) := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hM hE
      _ = ε := ENNReal.add_halves ε
  have h_approx_open : ∀ W : Set (ℕ → ZMod 2), IsOpen W → approxSet W := by
    intro W hW
    have hW_eq := open_eq_iUnion_ptCyl W hW
    let P := {p : Σ N : ℕ, Fin N → ZMod 2 | ptCyl p.1 p.2 ⊆ W}
    have : Countable P := inferInstance
    rcases Set.eq_empty_or_nonempty P with hPe | hPne
    · have hPe' : {p : Σ N : ℕ, Fin N → ZMod 2 | ptCyl p.1 p.2 ⊆ W} = ∅ := hPe
      have hWe : W = ∅ := by rw [hW_eq, hPe']; simp
      rw [hWe]; exact h_approx_empty
    · have : Nonempty P := hPne.to_subtype
      obtain ⟨e, he⟩ := exists_surjective_nat P
      have hW_seq : W = ⋃ n : ℕ, ptCyl (e n).1.1 (e n).1.2 := by
        rw [hW_eq]
        ext x
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨p, hp, hxp⟩
          obtain ⟨n, hn⟩ := he ⟨p, hp⟩
          have hpn : (e n).1 = p := congrArg Subtype.val hn
          exact ⟨n, by rwa [hpn]⟩
        · rintro ⟨n, hxn⟩
          exact ⟨(e n).1, (e n).2, hxn⟩
      rw [hW_seq]
      exact h_approx_iUnion _ fun n => h_approx_cyl (e n).1.1 {(e n).1.2}
  have hS_approx : approxSet S := by
    let M_approx : MeasurableSpace (ℕ → ZMod 2) :=
      { MeasurableSet' := approxSet
        measurableSet_empty := h_approx_empty
        measurableSet_compl := fun s hs => h_approx_compl s hs
        measurableSet_iUnion := fun f hf => h_approx_iUnion f hf }
    have h_borel_le : borel (ℕ → ZMod 2) ≤ M_approx :=
      MeasurableSpace.generateFrom_le fun W hW => h_approx_open W hW
    exact h_borel_le S hS
  obtain ⟨N, E, hSE⟩ := hS_approx.2 (1 / 8) (by norm_num)
  let : Fintype (Fin N → ZMod 2) := inferInstance
  have h_pt_eq : ∀ f g : Fin N → ZMod 2,
      μ (S ∩ ptCyl N f) = μ (S ∩ ptCyl N g) ∧ μ (ptCyl N f) = μ (ptCyl N g) := by
    intro f g
    let c : ℕ → ZMod 2 := fun k => if hk : k < N then g ⟨k, hk⟩ - f ⟨k, hk⟩ else 0
    have hc_fin : ∀ k, N ≤ k → c k = 0 := fun k hk => dif_neg (by omega)
    have hSc := hfin_inv c N hc_fin
    have hPc : (fun x : ℕ → ZMod 2 => x + c) ⁻¹' ptCyl N g = ptCyl N f := by
      ext x
      simp only [Set.mem_preimage, ptCyl, cyl, Set.mem_singleton_iff, funext_iff]
      constructor
      · intro hx i
        have hi := hx i
        simp only [Pi.add_apply, c, dif_pos i.isLt, Fin.eta] at hi
        linear_combination hi
      · intro hx i
        simp only [Pi.add_apply, c, dif_pos i.isLt, Fin.eta, hx i]
        ring
    have hSPc : (fun x : ℕ → ZMod 2 => x + c) ⁻¹' (S ∩ ptCyl N g) = S ∩ ptCyl N f := by
      rw [Set.preimage_inter, hSc, hPc]
    constructor
    · have h1 := MeasureTheory.measure_preimage_add_right μ c (S ∩ ptCyl N g)
      rw [hSPc] at h1
      exact h1
    · have h2 := MeasureTheory.measure_preimage_add_right μ c (ptCyl N g)
      rw [hPc] at h2
      exact h2
  have hpart_all : ∀ s : Set (ℕ → ZMod 2), MeasurableSet s →
      μ s = ∑ f : Fin N → ZMod 2, μ (s ∩ ptCyl N f) := by
    intro s hs
    have huniv : s = ⋃ f : Fin N → ZMod 2, s ∩ ptCyl N f := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, ptCyl, cyl, Set.mem_singleton_iff]
      constructor
      · intro hx; exact ⟨fun i => x i.val, hx, rfl⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hdisj : Pairwise (Function.onFun Disjoint fun f : Fin N → ZMod 2 => s ∩ ptCyl N f) := by
      intro f g hfg
      change Disjoint (s ∩ ptCyl N f) (s ∩ ptCyl N g)
      rw [Set.disjoint_left]
      rintro x ⟨_, hxf⟩ ⟨_, hxg⟩
      apply hfg
      ext i
      exact (congrFun hxf i).symm.trans (congrFun hxg i)
    conv_lhs => rw [huniv]
    exact (measure_iUnion hdisj fun f => hs.inter (isOpen_ptCyl N f).measurableSet).trans
      (tsum_fintype _)
  let f0 : Fin N → ZMod 2 := fun _ => 0
  have hS_sum : μ S = (2 ^ N : ℝ≥0∞) * μ (S ∩ ptCyl N f0) := by
    rw [hpart_all S hS]
    have hcon : ∀ f : Fin N → ZMod 2, μ (S ∩ ptCyl N f) = μ (S ∩ ptCyl N f0) :=
      fun f => (h_pt_eq f f0).1
    simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hU_sum : (1 : ℝ≥0∞) = (2 ^ N : ℝ≥0∞) * μ (ptCyl N f0) := by
    rw [← measure_univ (μ := μ), hpart_all Set.univ MeasurableSet.univ]
    have hcon : ∀ f : Fin N → ZMod 2, μ (Set.univ ∩ ptCyl N f) = μ (ptCyl N f0) := by
      intro f; rw [Set.univ_inter]; exact (h_pt_eq f f0).2
    simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  let : DecidablePred (· ∈ E) := Classical.decPred _
  let FE := Finset.univ.filter (fun f : Fin N → ZMod 2 => f ∈ E)
  have hcyl_eq : cyl N E = ⋃ f ∈ FE, ptCyl N f := by
    ext x
    simp only [cyl, Set.mem_iUnion, FE, Finset.mem_filter, Finset.mem_univ,
      true_and, ptCyl, Set.mem_singleton_iff]
    constructor
    · intro hx; exact ⟨fun i => x i.val, hx, rfl⟩
    · rintro ⟨f, hfE, heq⟩
      change (fun i : Fin N => x i.val) = f at heq
      show (fun i : Fin N => x i.val) ∈ E
      rw [heq]; exact hfE
  have hdisj_cyl : Set.PairwiseDisjoint (FE : Set (Fin N → ZMod 2)) (fun f => ptCyl N f) := by
    intro f _ g _ hfg
    change Disjoint (ptCyl N f) (ptCyl N g)
    rw [Set.disjoint_left]
    intro x hxf hxg
    apply hfg
    ext i
    exact (congrFun hxf i).symm.trans (congrFun hxg i)
  have hμE : μ (cyl N E) = (FE.card : ℝ≥0∞) * μ (ptCyl N f0) := by
    rw [hcyl_eq, measure_biUnion_finset hdisj_cyl fun f _ => (isOpen_ptCyl N f).measurableSet]
    have hcon : ∀ f ∈ FE, μ (ptCyl N f) = μ (ptCyl N f0) := fun f _ => (h_pt_eq f f0).2
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
  have hμSE : μ (S ∩ cyl N E) = (FE.card : ℝ≥0∞) * μ (S ∩ ptCyl N f0) := by
    have heq : S ∩ cyl N E = ⋃ f ∈ FE, S ∩ ptCyl N f := by
      rw [hcyl_eq, Set.inter_iUnion₂]
    have hdisj_SE : Set.PairwiseDisjoint (FE : Set (Fin N → ZMod 2)) (fun f => S ∩ ptCyl N f) := by
      intro f _ g _ hfg
      exact (hdisj_cyl (Finset.mem_coe.mpr ‹_›) (Finset.mem_coe.mpr ‹_›) hfg).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [heq, measure_biUnion_finset hdisj_SE fun f _ => hS.inter (isOpen_ptCyl N f).measurableSet]
    have hcon : ∀ f ∈ FE, μ (S ∩ ptCyl N f) = μ (S ∩ ptCyl N f0) := fun f _ => (h_pt_eq f f0).1
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
  have hindep : μ (S ∩ cyl N E) = μ S * μ (cyl N E) := by
    have hp2 : (2 ^ N : ℝ≥0∞) ≠ 0 := by positivity
    have hp2_top : (2 ^ N : ℝ≥0∞) ≠ ⊤ := by simp
    have h1 : (2 ^ N : ℝ≥0∞) * μ (S ∩ cyl N E) = (2 ^ N : ℝ≥0∞) * (μ S * μ (cyl N E)) := by
      calc (2 ^ N : ℝ≥0∞) * μ (S ∩ cyl N E)
          = (FE.card : ℝ≥0∞) * ((2 ^ N : ℝ≥0∞) * μ (S ∩ ptCyl N f0)) := by rw [hμSE]; ring
        _ = (FE.card : ℝ≥0∞) * μ S := by rw [← hS_sum]
        _ = μ S * ((FE.card : ℝ≥0∞) * 1) := by ring
        _ = μ S * ((FE.card : ℝ≥0∞) * ((2 ^ N : ℝ≥0∞) * μ (ptCyl N f0))) := by rw [← hU_sum]
        _ = (2 ^ N : ℝ≥0∞) * (μ S * μ (cyl N E)) := by rw [hμE]; ring
    exact (ENNReal.mul_right_inj hp2 hp2_top).mp h1
  have hle_diff1 : (μ (S \ cyl N E)).toReal < 1 / 8 := by
    have hlt := ENNReal.toReal_strict_mono (by norm_num : (1 / 8 : ℝ≥0∞) ≠ ⊤)
      (lt_of_le_of_lt (measure_mono Set.subset_union_left) hSE)
    simpa using hlt
  have hle_diff2 : (μ (cyl N E \ S)).toReal < 1 / 8 := by
    have hlt := ENNReal.toReal_strict_mono (by norm_num : (1 / 8 : ℝ≥0∞) ≠ ⊤)
      (lt_of_le_of_lt (measure_mono Set.subset_union_right) hSE)
    simpa using hlt
  have hS_real : (μ S).toReal = 1 / 2 := by rw [hμS]; norm_num
  have hE_ub : (μ (cyl N E)).toReal ≤ (μ S).toReal + (μ (cyl N E \ S)).toReal := by
    have hle : μ (cyl N E) ≤ μ S + μ (cyl N E \ S) :=
      calc μ (cyl N E) ≤ μ (S ∪ (cyl N E \ S)) := measure_mono fun x hx => by
            by_cases hxS : x ∈ S <;> simp_all
        _ ≤ μ S + μ (cyl N E \ S) := measure_union_le _ _
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
  have hS_ub : (μ S).toReal ≤ (μ (S ∩ cyl N E)).toReal + (μ (S \ cyl N E)).toReal := by
    have hle : μ S ≤ μ (S ∩ cyl N E) + μ (S \ cyl N E) :=
      calc μ S ≤ μ ((S ∩ cyl N E) ∪ (S \ cyl N E)) := measure_mono fun x hx => by
            by_cases hxE : x ∈ cyl N E <;> simp_all
        _ ≤ μ (S ∩ cyl N E) + μ (S \ cyl N E) := measure_union_le _ _
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
  have hindep_real : (μ (S ∩ cyl N E)).toReal = (μ S).toReal * (μ (cyl N E)).toReal := by
    rw [hindep, ENNReal.toReal_mul]
  rw [hS_real] at hE_ub hS_ub hindep_real
  linarith

private noncomputable def seqU (k : ℕ) : ℕ := (k + 2).factorial

private lemma seqU_strictMono : StrictMono seqU := by
  intro a b hab
  exact Nat.factorial_lt_of_lt (by omega) (by omega)

private lemma seqU_ratio_tendsto :
    Tendsto (fun k : ℕ => (seqU k : ℝ) / (seqU (k + 1) : ℝ)) atTop (𝓝 0) := by
  have heq : (fun k : ℕ => (seqU k : ℝ) / (seqU (k + 1) : ℝ)) =
      fun k : ℕ => 1 / ((k : ℝ) + 3) := by
    ext k
    have hfac : seqU (k + 1) = (k + 3) * seqU k := by
      simp only [seqU, show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ]
    rw [hfac]
    push_cast
    have hf : (seqU k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k + 2)).ne'
    field_simp [hf]
  rw [heq]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def blockIdx (s j : ℕ) : ℕ :=
  sInf {k : ℕ | j < seqU (2 * k + s + 2)}

theorem OMA.solution : type_of% @OMA.S_mo_320884.main := by
  classical
  intro F hF hmeas
  let E0 : Set ℕ := ⋃ k : ℕ, Set.Ico (seqU (2 * k)) (seqU (2 * k + 1))
  let E1 : Set ℕ := ⋃ k : ℕ, Set.Ico (seqU (2 * k + 1)) (seqU (2 * k + 2))
  have hcov : Set.Ici (seqU 0) ⊆ E0 ∪ E1 := by
    intro n hn
    have hex : ∃ m, n < seqU m := by
      refine ⟨n + 1, ?_⟩
      unfold seqU
      rw [show n + 1 + 2 = n + 3 by omega]
      calc n < n + 3 := by omega
        _ ≤ (n + 3).factorial := Nat.self_le_factorial _
    let m := Nat.find hex
    have hm_lt : n < seqU m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_lt
      exact absurd hm_lt (not_lt_of_ge hn)
    have hm_ge : seqU (m - 1) ≤ n := by
      by_contra hlt
      exact Nat.find_min hex (by omega : m - 1 < m) (not_le.mp hlt)
    rw [show m = (m - 1) + 1 by omega] at hm_lt
    rcases Nat.even_or_odd (m - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      have h2k : m - 1 = 2 * k := by omega
      rw [h2k] at hm_ge hm_lt
      exact ⟨hm_ge, hm_lt⟩
    · right
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [hk] at hm_ge hm_lt
      exact ⟨hm_ge, hm_lt⟩
  have hIci : Set.Ici (seqU 0) ∈ (F : Filter ℕ) := hF (mem_atTop (seqU 0))
  have hE01 : E0 ∈ F ∨ E1 ∈ F := F.union_mem_iff.mp (F.mem_of_superset hIci hcov)
  let s : ℕ := if E1 ∈ F then 0 else 1
  let H : Set ℕ := ⋃ k : ℕ, Set.Ico (seqU (2 * k + s + 1)) (seqU (2 * k + s + 2))
  have hH_mem : H ∈ (F : Filter ℕ) := by
    by_cases h1 : E1 ∈ F
    · have hs0 : s = 0 := if_pos h1
      have hHeq : H = E1 := by ext n; simp [H, E1, hs0]
      rwa [hHeq]
    · have hs1 : s = 1 := if_neg h1
      have h0 : E0 ∈ F := hE01.elim id (fun h => absurd h h1)
      have htail : Set.Ici (seqU 1) ∈ (F : Filter ℕ) := hF (mem_atTop (seqU 1))
      refine F.mem_of_superset (F.inter_mem h0 htail) ?_
      intro n ⟨hn0, hn1⟩
      simp only [E0, Set.mem_iUnion, Set.mem_Ico] at hn0
      obtain ⟨k, hlo, hhi⟩ := hn0
      have hkpos : 1 ≤ k := by
        by_contra h0k
        have hk0 : k = 0 := by omega
        rw [hk0] at hhi
        exact absurd hn1 (not_le_of_gt hhi)
      refine Set.mem_iUnion.mpr ⟨k - 1, ?_⟩
      rw [hs1, show 2 * (k - 1) + 1 + 1 = 2 * k by omega,
        show 2 * (k - 1) + 1 + 2 = 2 * k + 1 by omega]
      exact ⟨hlo, hhi⟩
  have hblock_spec : ∀ k n : ℕ, n ∈ Set.Ico (seqU (2 * k + s)) (seqU (2 * k + s + 2)) →
      blockIdx s n = k := by
    intro k n ⟨hlo, hhi⟩
    refine le_antisymm (Nat.sInf_le hhi) (le_csInf ⟨k, hhi⟩ fun k' hk' => ?_)
    by_contra hlt
    have hle : 2 * k' + s + 2 ≤ 2 * k + s := by omega
    exact absurd hk' (not_lt_of_ge ((seqU_strictMono.monotone hle).trans hlo))
  let Φ : (ℕ → ZMod 2) → (ℕ → Fin 2) := fun x j => x (blockIdx s j)
  have hΦ_cont : Continuous Φ := continuous_pi fun j => continuous_apply (blockIdx s j)
  have hΦ_meas : @Measurable (ℕ → ZMod 2) (ℕ → Fin 2) (borel (ℕ → ZMod 2)) (borel (ℕ → Fin 2)) Φ := by
    let : MeasurableSpace (ℕ → ZMod 2) := borel (ℕ → ZMod 2)
    let : MeasurableSpace (ℕ → Fin 2) := borel (ℕ → Fin 2)
    have : OpensMeasurableSpace (ℕ → ZMod 2) := ⟨le_rfl⟩
    have : BorelSpace (ℕ → Fin 2) := ⟨rfl⟩
    exact hΦ_cont.measurable
  let U : Ultrafilter ℕ := F.map (blockIdx s)
  have hU_free : (U : Filter ℕ) ≤ atTop := by
    intro A hA
    rw [Filter.mem_atTop_sets] at hA
    obtain ⟨K, hK⟩ := hA
    change (blockIdx s) ⁻¹' A ∈ (F : Filter ℕ)
    have hIciK : Set.Ici (seqU (2 * K + s + 1)) ∈ (F : Filter ℕ) := hF (mem_atTop _)
    refine F.mem_of_superset (F.inter_mem hH_mem hIciK) ?_
    intro n ⟨hnH, hnI⟩
    simp only [H, Set.mem_iUnion, Set.mem_Ico] at hnH
    obtain ⟨k, hlo, hhi⟩ := hnH
    have hkK : K ≤ k := by
      by_contra hlt
      have hle : 2 * k + s + 2 ≤ 2 * K + s + 1 := by omega
      exact absurd hhi (not_lt_of_ge ((seqU_strictMono.monotone hle).trans hnI))
    have hbk : blockIdx s n = k :=
      hblock_spec k n ⟨(seqU_strictMono.monotone (by omega)).trans hlo, hhi⟩
    show blockIdx s n ∈ A
    rw [hbk]
    exact hK k hkK
  have hpre_eq : Φ ⁻¹' {a : ℕ → Fin 2 | Tendsto
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ))
      (F : Filter ℕ) (nhds (0 : ℝ))} =
      {x : ℕ → ZMod 2 | {k : ℕ | x k = 0} ∈ U} := by
    ext x
    change Tendsto (fun n : ℕ =>
        (((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℝ) / (n : ℝ))
      (F : Filter ℕ) (nhds (0 : ℝ)) ↔ {k : ℕ | x k = 0} ∈ U
    have hbound : ∀ k n : ℕ, n ∈ Set.Ico (seqU (2 * k + s + 1)) (seqU (2 * k + s + 2)) →
        |(((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℝ) / (n : ℝ) -
          if x k = 0 then 0 else 1| ≤
          (seqU (2 * k + s) : ℝ) / (seqU (2 * k + s + 1) : ℝ) := by
      intro k n ⟨hlo, hhi⟩
      let u0 := seqU (2 * k + s)
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.factorial_pos _) hlo
      have hu0_pos : 1 ≤ u0 := Nat.factorial_pos _
      have hu0_le_n : u0 ≤ n := (seqU_strictMono.monotone (by omega : 2 * k + s ≤ 2 * k + s + 1)).trans hlo
      have hsub_part : Finset.Icc 1 n =
          Finset.Ico 1 u0 ∪ Finset.Icc u0 n := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico 1 u0) (Finset.Icc u0 n) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
      have htail_val : ∀ j ∈ Finset.Icc u0 n, Φ x j = x k := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        change x (blockIdx s j) = x k
        rw [hblock_spec k j ⟨hj.1, lt_of_le_of_lt hj.2 hhi⟩]
      have hcard_hi : ((Finset.Icc u0 n).filter (fun j => Φ x j = 1)).card =
          if x k = 0 then 0 else (Finset.Icc u0 n).card := by
        by_cases hxk : x k = 0
        · rw [if_pos hxk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          rw [htail_val j hj, hxk]
          decide
        · have hx01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          have hxk1 : x k = 1 := (hx01 (x k)).resolve_left hxk
          rw [if_neg hxk, Finset.filter_true_of_mem]
          intro j hj
          rw [htail_val j hj, hxk1]
          rfl
      have hcard_split : ((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card =
          ((Finset.Ico 1 u0).filter (fun j => Φ x j = 1)).card +
            if x k = 0 then 0 else (Finset.Icc u0 n).card := by
        rw [hsub_part, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hcard_hi]
      have hsmall_le : ((Finset.Ico 1 u0).filter (fun j => Φ x j = 1)).card ≤ u0 := by
        calc ((Finset.Ico 1 u0).filter _).card ≤ (Finset.Ico 1 u0).card := Finset.card_filter_le _ _
          _ = u0 - 1 := Nat.card_Ico 1 u0
          _ ≤ u0 := Nat.sub_le _ _
      have hdiff_nat : Int.natAbs ((((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℤ) -
          if x k = 0 then 0 else (n : ℤ)) ≤ u0 := by
        rw [hcard_split]
        have hicc : (Finset.Icc u0 n).card = n + 1 - u0 := Nat.card_Icc u0 n
        by_cases hxk : x k = 0 <;> simp only [hxk, ↓reduceIte, sub_zero, hicc] <;> omega
      have hdiffR : |(((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℝ) -
          (if x k = 0 then 0 else (n : ℝ))| ≤ (u0 : ℝ) := by
        have h1 : |(((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℤ) -
            if x k = 0 then 0 else (n : ℤ)| ≤ (u0 : ℤ) := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast hdiff_nat
        have h2 : (|(((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℤ) -
            if x k = 0 then 0 else (n : ℤ)| : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast h1
        by_cases hxk : x k = 0 <;>
          simp only [hxk, ↓reduceIte, Int.cast_natCast, Int.cast_zero] at h2 ⊢ <;> exact h2
      have hnR_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
      have hu0_den : (u0 : ℝ) / (n : ℝ) ≤ (seqU (2 * k + s) : ℝ) / (seqU (2 * k + s + 1) : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos _)
        exact_mod_cast hlo
      calc |(((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℝ) / (n : ℝ) -
            if x k = 0 then 0 else 1|
          = |(((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℝ) -
              if x k = 0 then 0 else (n : ℝ)| / |(n : ℝ)| := by
            rw [← abs_div]
            congr 1
            split_ifs <;> (field_simp [hnR_pos.ne']; try ring)
        _ = |(((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℝ) -
              if x k = 0 then 0 else (n : ℝ)| / (n : ℝ) := by rw [abs_of_pos hnR_pos]
        _ ≤ (u0 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hdiffR hnR_pos.le
        _ ≤ (seqU (2 * k + s) : ℝ) / (seqU (2 * k + s + 1) : ℝ) := hu0_den
    have herr_tend : Tendsto (fun n : ℕ =>
        (((Finset.Icc 1 n).filter (fun j => Φ x j = 1)).card : ℝ) / (n : ℝ) -
          if x (blockIdx s n) = 0 then 0 else 1) (F : Filter ℕ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hr : Tendsto (fun k : ℕ => (seqU (2 * k + s) : ℝ) / (seqU (2 * k + s + 1) : ℝ))
          atTop (𝓝 0) :=
        seqU_ratio_tendsto.comp (tendsto_atTop_mono (fun k : ℕ => show id k ≤ 2 * k + s by change k ≤ 2 * k + s; omega) tendsto_id)
      obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp hr ε hε).exists_forall_of_atTop
      have hIciK : Set.Ici (seqU (2 * K + s + 1)) ∈ (F : Filter ℕ) := hF (mem_atTop _)
      filter_upwards [F.inter_mem hH_mem hIciK] with n ⟨hnH, hnI⟩
      simp only [H, Set.mem_iUnion, Set.mem_Ico] at hnH
      obtain ⟨k, hlo, hhi⟩ := hnH
      have hkK : K ≤ k := by
        by_contra hlt
        have hle : 2 * k + s + 2 ≤ 2 * K + s + 1 := by omega
        exact absurd hhi (not_lt_of_ge ((seqU_strictMono.monotone hle).trans hnI))
      have hbk : blockIdx s n = k :=
        hblock_spec k n ⟨(seqU_strictMono.monotone (by omega)).trans hlo, hhi⟩
      rw [hbk, Real.dist_eq, sub_zero]
      have hb := hbound k n ⟨hlo, hhi⟩
      have hKk := hK k hkK
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hKk
      exact lt_of_le_of_lt hb hKk
    constructor
    · intro ht
      have hsub := ht.sub herr_tend
      simp only [sub_sub_cancel, sub_zero] at hsub
      have hhalf : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
      have hmem : {n : ℕ | (if x (blockIdx s n) = 0 then (0 : ℝ) else 1) < 1 / 2} ∈ (F : Filter ℕ) :=
        hsub hhalf
      change {k : ℕ | x k = 0} ∈ (F.map (blockIdx s) : Filter ℕ)
      refine F.mem_of_superset hmem fun n hn => ?_
      change (if x (blockIdx s n) = 0 then (0 : ℝ) else 1) < 1 / 2 at hn
      change x (blockIdx s n) = 0
      by_contra hne
      rw [if_neg hne] at hn
      norm_num at hn
    · intro hxU
      have h0 : Tendsto (fun n : ℕ => if x (blockIdx s n) = 0 then (0 : ℝ) else 1)
          (F : Filter ℕ) (𝓝 0) := by
        refine tendsto_nhds_of_eventually_eq ?_
        have hpre : (blockIdx s) ⁻¹' {k : ℕ | x k = 0} ∈ (F : Filter ℕ) := hxU
        filter_upwards [hpre] with n hn
        change x (blockIdx s n) = 0 at hn
        simp [hn]
      simpa using h0.add herr_tend
  have hpre_meas : @MeasurableSet (ℕ → ZMod 2) (borel (ℕ → ZMod 2))
      {x : ℕ → ZMod 2 | {k : ℕ | x k = 0} ∈ U} := by
    rw [← hpre_eq]
    exact hΦ_meas hmeas
  exact free_ultrafilter_nonborel U hU_free hpre_meas
