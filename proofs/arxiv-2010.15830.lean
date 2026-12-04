import OMAStatements.S_arxiv_2010_15830

open MeasureTheory OMA.S_arxiv_2010_15830

private def lastExit {d : ℕ} (A : Finset (Site d)) (n : ℕ) (x : Site d) : Set (Path d) :=
  {p | p n = x ∧ (fun j => p (n + j)) ∈ escape A}

private lemma measurableSet_atSite {d : ℕ} (n : ℕ) (x : Site d) :
    MeasurableSet (atSite n x) := by
  change MeasurableSet ((fun p : Path d => p n) ⁻¹' {x})
  exact (measurable_pi_apply n) (MeasurableSet.of_discrete)

private lemma measurableSet_escape {d : ℕ} (A : Finset (Site d)) :
    MeasurableSet (escape A) := by
  have heq : escape A = ⋂ n : ℕ, (fun p : Path d => p (n + 1)) ⁻¹' ((A : Set (Site d))ᶜ) := by
    ext p
    simp [escape]
  rw [heq]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply (n + 1)) MeasurableSet.of_discrete

private lemma measurableSet_lastExit {d : ℕ} (A : Finset (Site d)) (n : ℕ) (x : Site d) :
    MeasurableSet (lastExit A n x) := by
  have heq : lastExit A n x = atSite n x ∩
      (fun p : Path d => fun j : ℕ => p (n + j)) ⁻¹' escape A := rfl
  rw [heq]
  refine (measurableSet_atSite n x).inter ?_
  have hshift : Measurable (fun p : Path d => fun j : ℕ => p (n + j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (n + j)
  exact hshift (measurableSet_escape A)

private lemma last_exit_decomp {d : ℕ} (X : Walk d)
    (hsym : ∀ x y, green X x y = green X y x)
    (A : Finset (Site d)) (y : Site d) :
    ∑ x ∈ A, X.law x (escape A) * green X x y = X.law y (hit A) := by
  classical
  have hdisj_time : ∀ x : Site d, x ∈ A →
      Pairwise (fun n₁ n₂ : ℕ => Disjoint (lastExit A n₁ x) (lastExit A n₂ x)) := by
    intro x hx n₁ n₂ hne
    rw [Set.disjoint_left]
    intro p h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot := h1.2 (n₂ - n₁ - 1)
      dsimp only at hnot
      have heq : n₁ + (n₂ - n₁ - 1 + 1) = n₂ := by omega
      rw [heq, h2.1] at hnot
      exact hnot hx
    · have hnot := h2.2 (n₁ - n₂ - 1)
      dsimp only at hnot
      have heq : n₂ + (n₁ - n₂ - 1 + 1) = n₁ := by omega
      rw [heq, h1.1] at hnot
      exact hnot hx
  have hdisj_site : Set.PairwiseDisjoint (A : Set (Site d))
      (fun x => ⋃ n : ℕ, lastExit A n x) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p h1 h2
    rcases Set.mem_iUnion.mp h1 with ⟨n₁, hn₁⟩
    rcases Set.mem_iUnion.mp h2 with ⟨n₂, hn₂⟩
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have hnot := hn₁.2 (n₂ - n₁ - 1)
      dsimp only at hnot
      have heq : n₁ + (n₂ - n₁ - 1 + 1) = n₂ := by omega
      rw [heq, hn₂.1] at hnot
      exact hnot (Finset.mem_coe.mp hx₂)
    · exact hne (hn₁.1.symm.trans hn₂.1)
    · have hnot := hn₂.2 (n₁ - n₂ - 1)
      dsimp only at hnot
      have heq : n₂ + (n₁ - n₂ - 1 + 1) = n₁ := by omega
      rw [heq, hn₁.1] at hnot
      exact hnot (Finset.mem_coe.mp hx₁)
  have hUnion_ae : (⋃ x ∈ A, ⋃ n : ℕ, lastExit A n x : Set (Path d)) =ᵐ[X.law y] hit A := by
    filter_upwards [X.transient y A] with p hp
    change (p ∈ ⋃ x ∈ A, ⋃ n : ℕ, lastExit A n x) = (p ∈ hit A)
    apply propext
    constructor
    · intro hmem
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨x, hx, n, hpn, _⟩
      exact ⟨n, hpn.symm ▸ hx⟩
    · rintro ⟨n₀, hn₀⟩
      rcases hp with ⟨N, hN⟩
      let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k => p k ∈ A)
      have hSne : S.Nonempty := by
        have hn₀_le : n₀ ≤ N := by
          by_contra hgt
          exact hN n₀ (by omega) hn₀
        exact ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn₀⟩⟩
      let n : ℕ := S.max' hSne
      have hn_mem : n ∈ S := Finset.max'_mem S hSne
      have hpnA : p n ∈ A := (Finset.mem_filter.mp hn_mem).2
      simp only [Set.mem_iUnion]
      refine ⟨p n, hpnA, n, rfl, ?_⟩
      intro j hj
      by_cases hle : n + (j + 1) ≤ N
      · have hmemS : n + (j + 1) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩
        have hle_max := Finset.le_max' S (n + (j + 1)) hmemS
        omega
      · exact hN (n + (j + 1)) (by omega) hj
  have hmeas_eq : X.law y (hit A) = X.law y (⋃ x ∈ A, ⋃ n : ℕ, lastExit A n x) :=
    (measure_congr hUnion_ae).symm
  rw [hmeas_eq, measure_biUnion_finset hdisj_site
    (fun x _ => MeasurableSet.iUnion fun n => measurableSet_lastExit A n x)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [measure_iUnion (hdisj_time x hx) (fun n => measurableSet_lastExit A n x)]
  have hterm : ∀ n : ℕ, X.law y (lastExit A n x) = X.law y (atSite n x) * X.law x (escape A) :=
    fun n => X.markov y x n (escape A) (measurableSet_escape A)
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, mul_comm, hsym x y]
  rfl

private lemma crossTerm_eq_hit_sum {d : ℕ} (X : Walk d)
    (hsym : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ENNReal)) * ∑ y ∈ B, X.law y (hit A) * X.law y (escape B) := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, last_exit_decomp X hsym A y]

private lemma crossTerm_symm {d : ℕ} (X : Walk d)
    (hsym : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) :
    crossTerm X A B = crossTerm X B A := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hsym x y]
  ring

private lemma crossTerm_mono_left {d : ℕ} (X : Walk d)
    (hsym : ∀ x y, green X x y = green X y x)
    {A A' : Finset (Site d)} (hA : A ⊆ A') (B : Finset (Site d)) :
    crossTerm X A B ≤ crossTerm X A' B := by
  rw [crossTerm_eq_hit_sum X hsym A B, crossTerm_eq_hit_sum X hsym A' B]
  gcongr with y _
  rintro p ⟨n, hn⟩
  exact ⟨n, hA hn⟩

private lemma crossTerm_ne_top {d : ℕ} (X : Walk d)
    (hfin : ∀ x y, green X x y ≠ ⊤)
    (A B : Finset (Site d)) :
    crossTerm X A B ≠ ⊤ := by
  unfold crossTerm
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top d)) ?_
  refine ENNReal.sum_ne_top.mpr fun x _ => ENNReal.sum_ne_top.mpr fun y _ => ?_
  haveI := X.probability x
  haveI := X.probability y
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (hfin x y)) (measure_ne_top _ _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hsym hfin A A' B B' hA hB
  have hle : crossTerm X A B ≤ crossTerm X A' B' :=
    calc crossTerm X A B ≤ crossTerm X A' B := crossTerm_mono_left X hsym hA B
      _ = crossTerm X B A' := crossTerm_symm X hsym A' B
      _ ≤ crossTerm X B' A' := crossTerm_mono_left X hsym hB A'
      _ = crossTerm X A' B' := crossTerm_symm X hsym B' A'
  exact ENNReal.toReal_mono (crossTerm_ne_top X hfin A' B') hle
