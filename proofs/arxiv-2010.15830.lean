import OMAStatements.S_arxiv_2010_15830

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2010_15830

private def lastExit {d : ℕ} (B : Finset (Site d)) (y : Site d) (n : ℕ) : Set (Path d) :=
  {p | p n = y ∧ (fun j => p (n + j)) ∈ escape B}

private lemma measurableSet_atSite {d : ℕ} (n : ℕ) (y : Site d) :
    MeasurableSet (atSite n y) := by
  have heq : atSite n y = (fun p : Path d => p n) ⁻¹' {y} := rfl
  rw [heq]
  exact (measurable_pi_apply n) (MeasurableSet.singleton y)

private lemma measurableSet_escape {d : ℕ} (B : Finset (Site d)) :
    MeasurableSet (escape B) := by
  have heq : escape B = ⋂ n : ℕ, (fun p : Path d => p (n + 1)) ⁻¹' (B : Set (Site d))ᶜ := by
    ext p
    simp [escape]
  rw [heq]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply (n + 1)) B.measurableSet.compl

private lemma measurableSet_lastExit {d : ℕ} (B : Finset (Site d)) (y : Site d) (n : ℕ) :
    MeasurableSet (lastExit B y n) := by
  have heq : lastExit B y n =
      atSite n y ∩ (fun p : Path d => fun j : ℕ => p (n + j)) ⁻¹' escape B := rfl
  rw [heq]
  refine (measurableSet_atSite n y).inter ?_
  have hshift : Measurable (fun p : Path d => fun j : ℕ => p (n + j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (n + j)
  exact hshift (measurableSet_escape B)

private lemma lastExit_disjoint {d : ℕ} (B : Finset (Site d))
    {y₁ y₂ : Site d} (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) {n₁ n₂ : ℕ}
    (hne : (y₁, n₁) ≠ (y₂, n₂)) :
    Disjoint (lastExit B y₁ n₁) (lastExit B y₂ n₂) := by
  rw [Set.disjoint_left]
  intro p h₁ h₂
  rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · have hstep : p (n₁ + ((n₂ - n₁ - 1) + 1)) ∉ B := h₁.2 (n₂ - n₁ - 1)
    have hidx : n₁ + ((n₂ - n₁ - 1) + 1) = n₂ := by omega
    rw [hidx, h₂.1] at hstep
    exact hstep hy₂
  · subst heq
    apply hne
    exact Prod.ext (h₁.1.symm.trans h₂.1) rfl
  · have hstep : p (n₂ + ((n₁ - n₂ - 1) + 1)) ∉ B := h₂.2 (n₁ - n₂ - 1)
    have hidx : n₂ + ((n₁ - n₂ - 1) + 1) = n₁ := by omega
    rw [hidx, h₁.1] at hstep
    exact hstep hy₁

private lemma lastExit_decomp {d : ℕ} (X : Walk d) (x : Site d) (B : Finset (Site d)) :
    X.law x (hit B) = ∑ y ∈ B, green X x y * X.law y (escape B) := by
  have hae : (hit B : Set (Path d)) =ᵐ[X.law x] ⋃ y ∈ B, ⋃ n : ℕ, lastExit B y n := by
    filter_upwards [X.transient x B] with p hp
    apply propext
    constructor
    · rintro ⟨m, hm⟩
      rcases hp with ⟨N, hN⟩
      let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k => p k ∈ B)
      have hmS : m ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hm⟩
        by_contra hgt
        exact hN m (by omega) hm
      have hSne : S.Nonempty := ⟨m, hmS⟩
      let n : ℕ := S.max' hSne
      have hnS : n ∈ S := Finset.max'_mem S hSne
      have hnB : p n ∈ B := (Finset.mem_filter.mp hnS).2
      refine Set.mem_iUnion₂.mpr ⟨p n, hnB, Set.mem_iUnion.mpr ⟨n, rfl, ?_⟩⟩
      intro j hmem
      have hleN : n + (j + 1) ≤ N := by
        by_contra hgt
        exact hN (n + (j + 1)) (by omega) hmem
      have hkS : n + (j + 1) ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hmem⟩
      have hle := Finset.le_max' S (n + (j + 1)) hkS
      omega
    · intro hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyB, hmem'⟩
      rcases Set.mem_iUnion.mp hmem' with ⟨n, hpn, _⟩
      exact ⟨n, hpn.symm ▸ hyB⟩
  rw [measure_congr hae]
  have hdisjB : Set.PairwiseDisjoint (B : Set (Site d))
      (fun y => ⋃ n : ℕ, lastExit B y n) := by
    intro y₁ hy₁ y₂ hy₂ hne
    change Disjoint (⋃ n : ℕ, lastExit B y₁ n) (⋃ n : ℕ, lastExit B y₂ n)
    rw [Set.disjoint_iUnion_left]
    intro n₁
    rw [Set.disjoint_iUnion_right]
    intro n₂
    exact lastExit_disjoint B hy₁ hy₂ fun h => hne (congrArg Prod.fst h)
  rw [measure_biUnion_finset hdisjB fun y _ =>
    MeasurableSet.iUnion fun n => measurableSet_lastExit B y n]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hdisjN : Pairwise (Function.onFun Disjoint fun n : ℕ => lastExit B y n) := by
    intro n₁ n₂ hne
    exact lastExit_disjoint B hy hy fun h => hne (congrArg Prod.snd h)
  rw [measure_iUnion hdisjN fun n => measurableSet_lastExit B y n]
  simp only [lastExit, green]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  exact X.markov x y n (escape B) (measurableSet_escape B)

private lemma crossTerm_eq_hit {d : ℕ} (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B =
      (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  unfold crossTerm
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lastExit_decomp X x B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc]

private lemma crossTerm_mono_right {d : ℕ} (X : Walk d) (A : Finset (Site d))
    {B B' : Finset (Site d)} (hB : B ⊆ B') :
    crossTerm X A B ≤ crossTerm X A B' := by
  rw [crossTerm_eq_hit, crossTerm_eq_hit]
  refine mul_le_mul' le_rfl ?_
  refine Finset.sum_le_sum fun x _ => ?_
  refine mul_le_mul' le_rfl ?_
  refine measure_mono ?_
  rintro p ⟨n, hn⟩
  exact ⟨n, hB hn⟩

private lemma crossTerm_comm {d : ℕ} (X : Walk d)
    (hsym : ∀ x y, green X x y = green X y x) (A B : Finset (Site d)) :
    crossTerm X A B = crossTerm X B A := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hsym x y]
  ac_rfl

private lemma crossTerm_ne_top {d : ℕ} (X : Walk d)
    (hfin : ∀ x y, green X x y ≠ ⊤) (A B : Finset (Site d)) :
    crossTerm X A B ≠ ⊤ := by
  unfold crossTerm
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top d)) ?_
  refine (ENNReal.sum_lt_top.mpr fun x _ => ?_).ne
  refine ENNReal.sum_lt_top.mpr fun y _ => ?_
  have hx : X.law x (escape A) ≠ ⊤ := by
    let _ := X.probability x
    exact measure_ne_top (X.law x) (escape A)
  have hy : X.law y (escape B) ≠ ⊤ := by
    let _ := X.probability y
    exact measure_ne_top (X.law y) (escape B)
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hx (hfin x y)) hy)

end OMA.S_arxiv_2010_15830

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hsym hfin A A' B B' hA hB
  have hle : OMA.S_arxiv_2010_15830.crossTerm X A B ≤
      OMA.S_arxiv_2010_15830.crossTerm X A' B' :=
    calc OMA.S_arxiv_2010_15830.crossTerm X A B
        ≤ OMA.S_arxiv_2010_15830.crossTerm X A B' :=
          OMA.S_arxiv_2010_15830.crossTerm_mono_right X A hB
      _ = OMA.S_arxiv_2010_15830.crossTerm X B' A :=
          OMA.S_arxiv_2010_15830.crossTerm_comm X hsym A B'
      _ ≤ OMA.S_arxiv_2010_15830.crossTerm X B' A' :=
          OMA.S_arxiv_2010_15830.crossTerm_mono_right X B' hA
      _ = OMA.S_arxiv_2010_15830.crossTerm X A' B' :=
          OMA.S_arxiv_2010_15830.crossTerm_comm X hsym B' A'
  exact ENNReal.toReal_mono (OMA.S_arxiv_2010_15830.crossTerm_ne_top X hfin A' B') hle
