import OMAStatements.S_mo_93151
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ShrinkingLemma

noncomputable section

open Set Filter Topology OMA.S_mo_93151

namespace MO93151

private def HasDimLe1 (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : OpenCover X, ∃ (M : ℕ) (W : Fin M → Set X) (r : Fin M → U.Idx),
    (∀ i : Fin M, IsOpen (W i)) ∧
      (∀ x : X, ∃ i : Fin M, x ∈ W i) ∧
      (∀ i : Fin M, W i ⊆ U.set (r i)) ∧
      ∀ i j l : Fin M, (W i ∩ W j ∩ W l).Nonempty → i = j ∨ i = l ∨ j = l

private lemma cechDiff1_apply {I : Type} (b : (Fin 2 → I) → ℚ) (i j l : I) :
    cechDiff b ![i, j, l] = b ![j, l] - b ![i, l] + b ![i, j] := by
  have h0 : (![i, j, l] ∘ (0 : Fin 3).succAbove) = ![j, l] := by
    ext t; fin_cases t <;> rfl
  have h1 : (![i, j, l] ∘ (1 : Fin 3).succAbove) = ![i, l] := by
    ext t; fin_cases t <;> rfl
  have h2 : (![i, j, l] ∘ (2 : Fin 3).succAbove) = ![i, j] := by
    ext t; fin_cases t <;> rfl
  dsimp only [cechDiff]
  rw [Fin.sum_univ_three, h0, h1, h2]
  norm_num; ring

private lemma cechDiff2_apply {I : Type} (z : (Fin 3 → I) → ℚ) (i j l m : I) :
    cechDiff z ![i, j, l, m] =
      z ![j, l, m] - z ![i, l, m] + z ![i, j, m] - z ![i, j, l] := by
  have h0 : (![i, j, l, m] ∘ (0 : Fin 4).succAbove) = ![j, l, m] := by
    ext t; fin_cases t <;> rfl
  have h1 : (![i, j, l, m] ∘ (1 : Fin 4).succAbove) = ![i, l, m] := by
    ext t; fin_cases t <;> rfl
  have h2 : (![i, j, l, m] ∘ (2 : Fin 4).succAbove) = ![i, j, m] := by
    ext t; fin_cases t <;> rfl
  have h3 : (![i, j, l, m] ∘ (3 : Fin 4).succAbove) = ![i, j, l] := by
    ext t; fin_cases t <;> rfl
  dsimp only [cechDiff]
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num; ring

private lemma cechZero2_of_hasDimLe1 {X : Type} [TopologicalSpace X] (hd : HasDimLe1 X)
    (c : CechCocycle2 X) : IsCechZero2 c := by
  obtain ⟨M, W, r, hopen, hcov, href, hord⟩ := hd c.cover
  refine ⟨⟨Fin M, W, hopen, hcov⟩, r, href, ?_⟩
  let z : (Fin 3 → Fin M) → ℚ := fun σ => c.val (r ∘ σ)
  have hz : ∀ i j l m : Fin M, (W i ∩ W j ∩ W l ∩ W m).Nonempty →
      z ![j, l, m] - z ![i, l, m] + z ![i, j, m] - z ![i, j, l] = 0 := by
    intro i j l m ⟨x, hx⟩
    have hne : SimplexNonempty c.cover (r ∘ ![i, j, l, m]) := by
      refine ⟨x, mem_iInter.mpr fun a => href (![i, j, l, m] a) ?_⟩
      fin_cases a
      · exact hx.1.1.1
      · exact hx.1.1.2
      · exact hx.1.2
      · exact hx.2
    have hc := c.isCocycle (r ∘ ![i, j, l, m]) hne
    have hcd : cechDiff c.val (r ∘ ![i, j, l, m]) = cechDiff z ![i, j, l, m] := rfl
    rw [hcd, cechDiff2_apply] at hc
    exact hc
  let b : (Fin 2 → Fin M) → ℚ := fun τ =>
    if τ 0 = τ 1 then z ![τ 0, τ 0, τ 0]
    else if τ 0 < τ 1 then 0
    else z ![τ 0, τ 1, τ 0] + z ![τ 0, τ 0, τ 0]
  refine ⟨b, fun σ ⟨x, hx⟩ => ?_⟩
  have h0 : x ∈ W (σ 0) := mem_iInter.mp hx 0
  have h1 : x ∈ W (σ 1) := mem_iInter.mp hx 1
  have h2 : x ∈ W (σ 2) := mem_iInter.mp hx 2
  have hσ : σ = ![σ 0, σ 1, σ 2] := by ext t; fin_cases t <;> rfl
  change z σ = cechDiff b σ
  rw [hσ, cechDiff1_apply]
  rcases hord (σ 0) (σ 1) (σ 2) ⟨x, ⟨h0, h1⟩, h2⟩ with hij | hil | hjl
  · rw [hij]
    have e1 := hz (σ 1) (σ 1) (σ 1) (σ 2) ⟨x, ⟨⟨h1, h1⟩, h1⟩, h2⟩
    have hb : b ![σ 1, σ 1] = z ![σ 1, σ 1, σ 1] := by simp [b]
    linarith
  · rw [← hil]
    by_cases h01 : σ 0 = σ 1
    · rw [h01]; simp [b]
    · rcases lt_or_gt_of_ne h01 with hlt | hgt
      · have e1 := hz (σ 0) (σ 0) (σ 0) (σ 1) ⟨x, ⟨⟨h0, h0⟩, h0⟩, h1⟩
        have e2 := hz (σ 0) (σ 1) (σ 1) (σ 1) ⟨x, ⟨⟨h0, h1⟩, h1⟩, h1⟩
        have e3 := hz (σ 0) (σ 1) (σ 0) (σ 1) ⟨x, ⟨⟨h0, h1⟩, h0⟩, h1⟩
        have b00 : b ![σ 0, σ 0] = z ![σ 0, σ 0, σ 0] := by simp [b]
        have b01 : b ![σ 0, σ 1] = 0 := by simp [b, h01, hlt]
        have b10 : b ![σ 1, σ 0] = z ![σ 1, σ 0, σ 1] + z ![σ 1, σ 1, σ 1] := by
          simp [b, Ne.symm h01, not_lt.mpr hlt.le]
        linarith
      · have b00 : b ![σ 0, σ 0] = z ![σ 0, σ 0, σ 0] := by simp [b]
        have b10 : b ![σ 1, σ 0] = 0 := by simp [b, Ne.symm h01, hgt]
        have b01 : b ![σ 0, σ 1] = z ![σ 0, σ 1, σ 0] + z ![σ 0, σ 0, σ 0] := by
          simp [b, h01, not_lt.mpr hgt.le]
        linarith
  · rw [← hjl]
    have e1 := hz (σ 0) (σ 1) (σ 1) (σ 1) ⟨x, ⟨⟨h0, h1⟩, h1⟩, h1⟩
    have hb : b ![σ 1, σ 1] = z ![σ 1, σ 1, σ 1] := by simp [b]
    linarith

private lemma hasDimLe1_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hY : HasDimLe1 Y) : HasDimLe1 X := by
  intro U
  let UY : OpenCover Y :=
    { Idx := U.Idx
      set := fun a => e.symm ⁻¹' U.set a
      isOpen := fun a => (U.isOpen a).preimage e.symm.continuous
      covers := fun y => U.covers (e.symm y) }
  obtain ⟨M, W, r, hopen, hcov, href, hord⟩ := hY UY
  refine ⟨M, fun i => e ⁻¹' W i, r, fun i => (hopen i).preimage e.continuous,
    fun x => hcov (e x), fun i x hx => ?_, fun i j l ⟨x, hx⟩ => hord i j l ⟨e x, hx⟩⟩
  have h1 : e x ∈ e.symm ⁻¹' U.set (r i) := href i hx
  simpa using h1

private lemma hasDimLe1_of_isClosed {X : Type} [TopologicalSpace X] (hX : HasDimLe1 X)
    {S : Set X} (hS : IsClosed S) : HasDimLe1 S := by
  classical
  intro U
  choose O hOopen hOeq using fun a : U.Idx => isOpen_induced_iff.mp (U.isOpen a)
  let UX : OpenCover X :=
    { Idx := Option U.Idx
      set := fun oa => Option.casesOn oa Sᶜ O
      isOpen := fun oa => Option.casesOn oa hS.isOpen_compl hOopen
      covers := fun x => by
        by_cases hx : x ∈ S
        · obtain ⟨a, ha⟩ := U.covers ⟨x, hx⟩
          rw [← hOeq a] at ha
          exact ⟨some a, ha⟩
        · exact ⟨none, hx⟩ }
  obtain ⟨M, W, r, hopen, hcov, href, hord⟩ := hX UX
  let good : Finset (Fin M) := Finset.univ.filter fun i => (r i).isSome
  let e : Fin good.card ≃ {i : Fin M // i ∈ good} := (Finset.equivFin good).symm
  choose rS hrS using fun t : Fin good.card =>
    Option.isSome_iff_exists.mp (Finset.mem_filter.mp (e t).2).2
  refine ⟨good.card, fun t => Subtype.val ⁻¹' W (e t).1, rS,
    fun t => (hopen (e t).1).preimage continuous_subtype_val,
    fun x => ?_, fun t x hx => ?_, fun t₁ t₂ t₃ ⟨x, hx⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := hcov x.1
    have hri : (r i).isSome := by
      cases h : r i with
      | none =>
        have hxc : x.1 ∈ Sᶜ := by simpa [UX, h] using href i hi
        exact False.elim (hxc x.2)
      | some _ => rfl
    refine ⟨e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩⟩, ?_⟩
    simpa using hi
  · have h1 : x.1 ∈ UX.set (r (e t).1) := href (e t).1 hx
    rw [hrS t] at h1
    rw [← hOeq (rS t)]
    exact h1
  · rcases hord (e t₁).1 (e t₂).1 (e t₃).1 ⟨x.1, hx⟩ with h | h | h
    · exact Or.inl (e.injective (Subtype.ext h))
    · exact Or.inr (Or.inl (e.injective (Subtype.ext h)))
    · exact Or.inr (Or.inr (e.injective (Subtype.ext h)))

private lemma hasDimLe1_compact_real {C : Set ℝ} (hC : IsCompact C) : HasDimLe1 C := by
  classical
  intro U
  by_cases hne : C.Nonempty
  · have hrad : ∀ x : C, ∃ r : ℝ, 0 < r ∧ ∃ a : U.Idx, Metric.ball x (2 * r) ⊆ U.set a := by
      intro x
      obtain ⟨a, ha⟩ := U.covers x
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (U.isOpen a) x ha
      refine ⟨ε / 2, half_pos hε, a, ?_⟩
      simpa [mul_div_cancel₀ ε (two_ne_zero' ℝ)] using hsub
    choose rad hrad_pos hrad_sub using hrad
    have hK : IsCompact (univ : Set C) := isCompact_iff_isCompact_univ.mp hC
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x => Metric.ball x (rad x))
      (fun _ => Metric.isOpen_ball)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩)
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y₁, hy₁, _⟩ := mem_iUnion₂.mp (hs (mem_univ ⟨x₀, hx₀⟩))
    obtain ⟨y₀, _, hmin⟩ := s.exists_min_image rad ⟨y₁, hy₁⟩
    have hδ : 0 < rad y₀ := hrad_pos y₀
    have hleb : ∀ x : C, ∃ a : U.Idx, Metric.ball x (rad y₀) ⊆ U.set a := by
      intro x
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      obtain ⟨a, ha⟩ := hrad_sub y
      refine ⟨a, fun z hz => ha ?_⟩
      rw [Metric.mem_ball] at hxy hz ⊢
      linarith [hmin y hy, dist_triangle z x y]
    set h : ℝ := rad y₀ / 2
    have hh : 0 < h := half_pos hδ
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    obtain ⟨B, hB⟩ := exists_nat_ge (max R 0 / h)
    let J : ℤ → Set C := fun m =>
      Subtype.val ⁻¹' Ioo (((m : ℝ) - 3 / 5) * h) (((m : ℝ) + 3 / 5) * h)
    let idxSet : Finset ℤ :=
      (Finset.Icc (-(B : ℤ) - 1) ((B : ℤ) + 1)).filter fun m => (J m).Nonempty
    let e : Fin idxSet.card ≃ {m : ℤ // m ∈ idxSet} := (Finset.equivFin idxSet).symm
    have href_ex : ∀ t : Fin idxSet.card, ∃ a : U.Idx, J (e t).1 ⊆ U.set a := by
      intro t
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (e t).2).2
      obtain ⟨a, ha⟩ := hleb x
      refine ⟨a, fun z hz => ha ?_⟩
      change |z.1 - x.1| < rad y₀
      have hx1 : (((e t).1 : ℝ) - 3 / 5) * h < x.1 := hx.1
      have hx2 : x.1 < (((e t).1 : ℝ) + 3 / 5) * h := hx.2
      have hz1 : (((e t).1 : ℝ) - 3 / 5) * h < z.1 := hz.1
      have hz2 : z.1 < (((e t).1 : ℝ) + 3 / 5) * h := hz.2
      have hhd : rad y₀ = 2 * h := by ring
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    choose r hr using href_ex
    refine ⟨idxSet.card, fun t => J (e t).1, r,
      fun _ => isOpen_Ioo.preimage continuous_subtype_val,
      fun x => ?_, hr, fun t₁ t₂ t₃ ⟨x, hx⟩ => ?_⟩
    · let m : ℤ := Int.floor (x.1 / h + 1 / 2)
      have hm1 : (m : ℝ) ≤ x.1 / h + 1 / 2 := Int.floor_le _
      have hm2 : x.1 / h + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hxJ : x ∈ J m :=
        ⟨(lt_div_iff₀ hh).mp (by linarith), (div_lt_iff₀ hh).mp (by linarith)⟩
      have hxb : |x.1| ≤ max R 0 :=
        (by simpa [Real.dist_eq] using hR x.2 : |x.1| ≤ R).trans (le_max_left R 0)
      have hdiv : |x.1| / h ≤ (B : ℝ) :=
        (div_le_iff₀ hh).mpr (hxb.trans ((div_le_iff₀ hh).mp hB))
      have hxr : -(B : ℝ) ≤ x.1 / h ∧ x.1 / h ≤ (B : ℝ) := by
        have h1 : |x.1 / h| ≤ (B : ℝ) := by rwa [abs_div, abs_of_pos hh]
        exact abs_le.mp h1
      have hm_lo : -(B : ℤ) - 1 ≤ m := by
        have hlt : ((-(B : ℤ) - 2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
        have hltz : -(B : ℤ) - 2 < m := by exact_mod_cast hlt
        omega
      have hm_hi : m ≤ (B : ℤ) + 1 := by
        have hlt : (m : ℝ) < (((B : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
        have hltz : m < (B : ℤ) + 2 := by exact_mod_cast hlt
        omega
      have hmi : m ∈ idxSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, ⟨x, hxJ⟩⟩
      refine ⟨e.symm ⟨m, hmi⟩, ?_⟩
      simpa using hxJ
    · by_contra hno
      have h12 : (e t₁).1 ≠ (e t₂).1 := fun h => hno (Or.inl (e.injective (Subtype.ext h)))
      have h13 : (e t₁).1 ≠ (e t₃).1 :=
        fun h => hno (Or.inr (Or.inl (e.injective (Subtype.ext h))))
      have h23 : (e t₂).1 ≠ (e t₃).1 :=
        fun h => hno (Or.inr (Or.inr (e.injective (Subtype.ext h))))
      have hlt2 : ∀ a b : ℤ, x ∈ J a → x ∈ J b → a - b ≤ 1 := by
        intro a b ha hb
        have ha1 : ((a : ℝ) - 3 / 5) * h < x.1 := ha.1
        have hb2 : x.1 < ((b : ℝ) + 3 / 5) * h := hb.2
        have h1 : (a : ℝ) - (b : ℝ) < 6 / 5 :=
          lt_of_mul_lt_mul_right (by linarith : ((a : ℝ) - (b : ℝ)) * h < 6 / 5 * h) hh.le
        have h2 : (a - b : ℤ) < (2 : ℤ) := by
          exact_mod_cast (show ((a - b : ℤ) : ℝ) < 2 by push_cast; linarith)
        omega
      have d12 := hlt2 (e t₁).1 (e t₂).1 hx.1.1 hx.1.2
      have d21 := hlt2 (e t₂).1 (e t₁).1 hx.1.2 hx.1.1
      have d13 := hlt2 (e t₁).1 (e t₃).1 hx.1.1 hx.2
      have d31 := hlt2 (e t₃).1 (e t₁).1 hx.2 hx.1.1
      have d23 := hlt2 (e t₂).1 (e t₃).1 hx.1.2 hx.2
      have d32 := hlt2 (e t₃).1 (e t₂).1 hx.2 hx.1.2
      omega
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      fun x => False.elim (hne ⟨x.1, x.2⟩), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private lemma hasDimLe1_of_inj_real {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {f : X → ℝ} (hf : Continuous f) (hinj : Function.Injective f) :
    HasDimLe1 X := by
  have hC : IsCompact (range f) := isCompact_range hf
  have he : X ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hinj) hf.rangeFactorization
  exact hasDimLe1_of_homeomorph he (hasDimLe1_compact_real hC)

private lemma disjoint_thickening_triple {X : Type} [MetricSpace X] [CompactSpace X]
    {F₁ F₂ F₃ : Set X} (h1 : IsClosed F₁) (h2 : IsClosed F₂) (h3 : IsClosed F₃)
    (hdisj : F₁ ∩ F₂ ∩ F₃ = ∅) :
    ∃ η : ℝ, 0 < η ∧
      Metric.thickening η F₁ ∩ Metric.thickening η F₂ ∩ Metric.thickening η F₃ = ∅ := by
  by_contra hall
  have hseq : ∀ m : ℕ, ∃ x : X,
      x ∈ Metric.thickening (1 / ((m : ℝ) + 1)) F₁ ∧
      x ∈ Metric.thickening (1 / ((m : ℝ) + 1)) F₂ ∧
      x ∈ Metric.thickening (1 / ((m : ℝ) + 1)) F₃ := by
    intro m
    by_contra hno
    exact hall ⟨1 / ((m : ℝ) + 1), by positivity,
      eq_empty_iff_forall_notMem.mpr fun x hx => hno ⟨x, hx.1.1, hx.1.2, hx.2⟩⟩
  choose x hx1 hx2 hx3 using hseq
  obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun m => mem_univ (x m))
  have hmem : ∀ {F : Set X}, IsClosed F →
      (∀ m : ℕ, x m ∈ Metric.thickening (1 / ((m : ℝ) + 1)) F) → x₀ ∈ F := by
    intro F hF hxm
    choose z hzF hzd using fun m : ℕ => Metric.mem_thickening_iff.mp (hxm (φ m))
    have hlim0 : Tendsto (fun m : ℕ => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have hzlim : Tendsto z atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop] at hφ_lim hlim0 ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hφ_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hlim0 (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun m hm => ?_⟩
      have d1 := hN₁ m (le_trans (le_max_left _ _) hm)
      have d2 := hN₂ m (le_trans (le_max_right _ _) hm)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at d2
      have d1' : dist (x (φ m)) x₀ < ε / 2 := d1
      have d3' : dist (x (φ m)) (z m) < 1 / ((φ m : ℝ) + 1) := hzd m
      have htri : dist (z m) x₀ ≤ dist (x (φ m)) (z m) + dist (x (φ m)) x₀ := by
        rw [dist_comm (x (φ m)) (z m)]
        exact dist_triangle (z m) (x (φ m)) x₀
      linarith
    exact hF.mem_of_tendsto hzlim (Eventually.of_forall hzF)
  have h123 : x₀ ∈ F₁ ∩ F₂ ∩ F₃ := ⟨⟨hmem h1 hx1, hmem h2 hx2⟩, hmem h3 hx3⟩
  rw [hdisj] at h123
  exact h123

private lemma kill_triples_on_closed {X : Type} [MetricSpace X] [CompactSpace X]
    {m : ℕ} {U : Fin m → Set X} (hUo : ∀ a, IsOpen (U a)) (hUc : ∀ x, ∃ a, x ∈ U a)
    {A : Set X} (hAc : IsClosed A) (hAd : HasDimLe1 A) :
    ∃ U' : Fin m → Set X, (∀ a, IsOpen (U' a)) ∧ (∀ a, U' a ⊆ U a) ∧ (∀ x, ∃ a, x ∈ U' a) ∧
      ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → A ∩ (U' a ∩ U' b ∩ U' c) = ∅ := by
  let UA : OpenCover A :=
    ⟨Fin m, fun a => Subtype.val ⁻¹' U a, fun a => (hUo a).preimage continuous_subtype_val,
      fun x => hUc x.1⟩
  obtain ⟨p, V, α, hVo, hVc, hVr, hVord⟩ := hAd UA
  obtain ⟨V₀, hV₀c, _, hV₀cl⟩ := exists_subset_iUnion_closure_subset isClosed_univ hVo
    (fun _ _ => Set.toFinite _) (fun x _ => mem_iUnion.mpr (hVc x))
  let F : Fin p → Set X := fun i => Subtype.val '' closure (V₀ i)
  have hFc : ∀ i : Fin p, IsClosed (F i) := fun i => by
    have hK : IsCompact (closure (V₀ i)) :=
      (isCompact_iff_isCompact_univ.mp hAc.isCompact).of_isClosed_subset isClosed_closure
        (subset_univ _)
    exact (hK.image continuous_subtype_val).isClosed
  have hFsub : ∀ i : Fin p, F i ⊆ U (α i) := by
    rintro i _ ⟨x, hx, rfl⟩; exact hVr i (hV₀cl i hx)
  have hFdisj : ∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → F i ∩ F j ∩ F l = ∅ := by
    intro i j l hij hil hjl
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨x₁, hx₁, e1⟩ := hz.1.1
    obtain ⟨x₂, hx₂, e2⟩ := hz.1.2
    obtain ⟨x₃, hx₃, e3⟩ := hz.2
    rw [show x₂ = x₁ from Subtype.ext (e2.trans e1.symm)] at hx₂
    rw [show x₃ = x₁ from Subtype.ext (e3.trans e1.symm)] at hx₃
    rcases hVord i j l ⟨x₁, ⟨hV₀cl i hx₁, hV₀cl j hx₂⟩, hV₀cl l hx₃⟩ with h | h | h
    · exact hij h
    · exact hil h
    · exact hjl h
  let triples : Finset (Fin p × Fin p × Fin p) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hη_ex : ∀ t : Fin p × Fin p × Fin p, ∃ η : ℝ, 0 < η ∧
      (t ∈ triples → Metric.thickening η (F t.1) ∩ Metric.thickening η (F t.2.1) ∩
        Metric.thickening η (F t.2.2) = ∅) := by
    intro t
    by_cases ht : t ∈ triples
    · have hne := (Finset.mem_filter.mp ht).2
      obtain ⟨η, hη, hd⟩ := disjoint_thickening_triple (hFc t.1) (hFc t.2.1) (hFc t.2.2)
        (hFdisj t.1 t.2.1 t.2.2 hne.1 hne.2.1 hne.2.2)
      exact ⟨η, hη, fun _ => hd⟩
    · exact ⟨1, one_pos, fun h => False.elim (ht h)⟩
  choose η hη_pos hη_disj using hη_ex
  have hη₀_ex : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ t ∈ triples, η₀ ≤ η t := by
    by_cases hne : triples.Nonempty
    · obtain ⟨t₀, _, hmin⟩ := triples.exists_min_image η hne
      exact ⟨η t₀, hη_pos t₀, hmin⟩
    · exact ⟨1, one_pos, fun t ht => False.elim (hne ⟨t, ht⟩)⟩
  obtain ⟨η₀, hη₀, hη₀_le⟩ := hη₀_ex
  let G : Fin p → Set X := fun i => U (α i) ∩ Metric.thickening η₀ (F i)
  let U' : Fin m → Set X := fun a => (⋃ (i : Fin p) (_ : α i = a), G i) ∪ (U a \ A)
  refine ⟨U', fun a => ?_, fun a x hx => ?_, fun x => ?_, fun a b c hab hac hbc => ?_⟩
  · exact (isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      (hUo (α i)).inter Metric.isOpen_thickening).union ((hUo a).sdiff hAc)
  · rcases hx with hG | hU
    · rw [mem_iUnion] at hG
      obtain ⟨i, hi⟩ := hG
      rw [mem_iUnion] at hi
      obtain ⟨hia, hxi⟩ := hi
      rw [← hia]; exact hxi.1
    · exact hU.1
  · by_cases hxA : x ∈ A
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hV₀c (mem_univ ⟨x, hxA⟩))
      have hxF : x ∈ F i := ⟨⟨x, hxA⟩, subset_closure hi, rfl⟩
      exact ⟨α i, Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨rfl,
        hFsub i hxF, Metric.self_subset_thickening hη₀ (F i) hxF⟩⟩)⟩
    · obtain ⟨a, ha⟩ := hUc x
      exact ⟨a, Or.inr ⟨ha, hxA⟩⟩
  · refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, ⟨hxa, hxb⟩, hxc⟩ => ?_
    have extract : ∀ d : Fin m, x ∈ U' d →
        ∃ i : Fin p, α i = d ∧ x ∈ Metric.thickening η₀ (F i) := by
      intro d hxd
      rcases hxd with hG | hU
      · rw [mem_iUnion] at hG
        obtain ⟨i, hi⟩ := hG
        rw [mem_iUnion] at hi
        exact ⟨i, hi.1, hi.2.2⟩
      · exact False.elim (hU.2 hxA)
    obtain ⟨i, hi, hxi⟩ := extract a hxa
    obtain ⟨j, hj, hxj⟩ := extract b hxb
    obtain ⟨l, hl, hxl⟩ := extract c hxc
    have hij : i ≠ j := fun h => hab (hi.symm.trans ((congrArg α h).trans hj))
    have hil : i ≠ l := fun h => hac (hi.symm.trans ((congrArg α h).trans hl))
    have hjl : j ≠ l := fun h => hbc (hj.symm.trans ((congrArg α h).trans hl))
    have ht : (i, j, l) ∈ triples :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hil, hjl⟩
    have hle := hη₀_le (i, j, l) ht
    have hmem : x ∈ Metric.thickening (η (i, j, l)) (F i) ∩
        Metric.thickening (η (i, j, l)) (F j) ∩ Metric.thickening (η (i, j, l)) (F l) :=
      ⟨⟨Metric.thickening_mono hle (F i) hxi, Metric.thickening_mono hle (F j) hxj⟩,
        Metric.thickening_mono hle (F l) hxl⟩
    rw [hη_disj (i, j, l) ht] at hmem
    exact hmem

private lemma hasDimLe1_union_closed {X : Type} [MetricSpace X] [CompactSpace X]
    {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B) (hAB : A ∪ B = univ)
    (hAd : HasDimLe1 A) (hBd : HasDimLe1 B) : HasDimLe1 X := by
  classical
  let _ := hBc
  intro U
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U.set U.isOpen
    (fun x _ => mem_iUnion.mpr (U.covers x))
  let e : Fin s.card ≃ {a : U.Idx // a ∈ s} := (Finset.equivFin s).symm
  let U₀ : Fin s.card → Set X := fun i => U.set (e i).1
  have hU₀o : ∀ i, IsOpen (U₀ i) := fun i => U.isOpen (e i).1
  have hU₀c : ∀ x : X, ∃ i : Fin s.card, x ∈ U₀ i := by
    intro x
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    refine ⟨e.symm ⟨a, ha⟩, ?_⟩
    change x ∈ U.set (e (e.symm ⟨a, ha⟩)).1
    simpa using hxa
  obtain ⟨U', hU'o, hU'sub, hU'c, hU'A⟩ := kill_triples_on_closed hU₀o hU₀c hAc hAd
  obtain ⟨W, hWc, hWo, hWcl⟩ := exists_subset_iUnion_closure_subset isClosed_univ hU'o
    (fun _ _ => Set.toFinite _) (fun x _ => mem_iUnion.mpr (hU'c x))
  let ts : Finset (Fin s.card × Fin s.card × Fin s.card) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let B₀ : Set X := ⋃ t ∈ ts, closure (W t.1) ∩ closure (W t.2.1) ∩ closure (W t.2.2)
  have hB₀c : IsClosed B₀ := ts.finite_toSet.isClosed_biUnion fun _ _ =>
    (isClosed_closure.inter isClosed_closure).inter isClosed_closure
  have hB₀_subB : B₀ ⊆ B := by
    intro x hx
    have hnotA : x ∉ A := by
      intro hxA
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
      have hne := (Finset.mem_filter.mp ht).2
      have hm : x ∈ A ∩ (U' t.1 ∩ U' t.2.1 ∩ U' t.2.2) :=
        ⟨hxA, ⟨hWcl t.1 hxt.1.1, hWcl t.2.1 hxt.1.2⟩, hWcl t.2.2 hxt.2⟩
      rw [hU'A t.1 t.2.1 t.2.2 hne.1 hne.2.1 hne.2.2] at hm
      exact hm
    exact (hAB.symm ▸ mem_univ x : x ∈ A ∪ B).resolve_left hnotA
  have hB₀d : HasDimLe1 B₀ := by
    let B₀inB : Set B := Subtype.val ⁻¹' B₀
    have hd1 : HasDimLe1 B₀inB :=
      hasDimLe1_of_isClosed hBd (hB₀c.preimage continuous_subtype_val)
    let hEq : B₀ ≃ₜ B₀inB :=
      { toFun := fun x => ⟨⟨x.1, hB₀_subB x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _
        continuous_invFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _ }
    exact hasDimLe1_of_homeomorph hEq hd1
  obtain ⟨W', hW'o, hW'sub, hW'c, hW'B⟩ :=
    kill_triples_on_closed hWo (fun x => mem_iUnion.mp (hWc (mem_univ x))) hB₀c hB₀d
  refine ⟨s.card, W', fun i => (e i).1, hW'o, hW'c,
    fun i => (hW'sub i).trans (subset_closure.trans ((hWcl i).trans (hU'sub i))),
    fun a b c ⟨x, hx⟩ => ?_⟩
  by_contra hno
  have hab : a ≠ b := fun h => hno (Or.inl h)
  have hac : a ≠ c := fun h => hno (Or.inr (Or.inl h))
  have hbc : b ≠ c := fun h => hno (Or.inr (Or.inr h))
  have hxB₀ : x ∈ B₀ := mem_iUnion₂.mpr
    ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hac, hbc⟩,
      ⟨subset_closure (hW'sub a hx.1.1), subset_closure (hW'sub b hx.1.2)⟩,
      subset_closure (hW'sub c hx.2)⟩
  have hm : x ∈ B₀ ∩ (W' a ∩ W' b ∩ W' c) := ⟨hxB₀, hx⟩
  rw [hW'B a b c hab hac hbc] at hm
  exact hm

private lemma hasDimLe1_of_closed_cover {X : Type} [MetricSpace X] [CompactSpace X]
    {ι : Type} (s : Finset ι) (C : ι → Set X) (hCc : ∀ i ∈ s, IsClosed (C i))
    (hCd : ∀ i ∈ s, HasDimLe1 (C i)) :
    IsClosed (⋃ i ∈ s, C i) ∧ HasDimLe1 (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨by simp, fun _ => ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      fun x => False.elim (by simpa using x.2), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | insert a s _ ih =>
    obtain ⟨hUc, hUd⟩ := ih (fun i hi => hCc i (Finset.mem_insert_of_mem hi))
      (fun i hi => hCd i (Finset.mem_insert_of_mem hi))
    have hAc : IsClosed (C a) := hCc a (Finset.mem_insert_self a s)
    have hAd : HasDimLe1 (C a) := hCd a (Finset.mem_insert_self a s)
    let S : Set X := ⋃ i ∈ insert a s, C i
    have hSeq : S = C a ∪ ⋃ i ∈ s, C i := by simp [S]
    have hSc : IsClosed S := hSeq ▸ hAc.union hUc
    refine ⟨hSc, ?_⟩
    have hScmp : CompactSpace S := isCompact_iff_compactSpace.mp hSc.isCompact
    let A' : Set S := Subtype.val ⁻¹' C a
    let B' : Set S := Subtype.val ⁻¹' (⋃ i ∈ s, C i)
    have hAB' : A' ∪ B' = univ :=
      eq_univ_of_forall fun x => (hSeq ▸ x.2 : x.1 ∈ C a ∪ ⋃ i ∈ s, C i)
    let eA : A' ≃ₜ C a :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hSeq.symm ▸ Or.inl y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _ }
    let eB : B' ≃ₜ (⋃ i ∈ s, C i) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hSeq.symm ▸ Or.inr y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _ }
    exact @hasDimLe1_union_closed S _ hScmp A' B'
      (hAc.preimage continuous_subtype_val) (hUc.preimage continuous_subtype_val) hAB'
      (hasDimLe1_of_homeomorph eA hAd) (hasDimLe1_of_homeomorph eB hUd)

private lemma hasDimLe1_of_locally_inj_real {X : Type} [MetricSpace X] [CompactSpace X]
    (hloc : ∀ x : X, ∃ (V : Set X) (f : X → ℝ),
      IsOpen V ∧ x ∈ V ∧ ContinuousOn f V ∧ InjOn f V) :
    HasDimLe1 X := by
  have hball : ∀ x : X, ∃ (ρ : ℝ) (f : X → ℝ),
      0 < ρ ∧ ContinuousOn f (Metric.closedBall x ρ) ∧ InjOn f (Metric.closedBall x ρ) := by
    intro x
    obtain ⟨V, f, hVo, hxV, hfc, hfi⟩ := hloc x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hVo x hxV
    have hcb : Metric.closedBall x (ε / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub
    exact ⟨ε / 2, f, half_pos hε, hfc.mono hcb, hfi.mono hcb⟩
  choose ρ f hρ hfc hfi using hball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => Metric.ball x (ρ x))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hρ x)⟩)
  let C : X → Set X := fun x => Metric.closedBall x (ρ x)
  have hCd : ∀ x ∈ s, HasDimLe1 (C x) := by
    intro x _
    have hcmp : CompactSpace (C x) :=
      isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
    exact @hasDimLe1_of_inj_real (C x) _ hcmp _ (fun z : C x => f x z.1)
      (hfc x).domRestrict (fun z₁ z₂ h => Subtype.ext (hfi x z₁.2 z₂.2 h))
  obtain ⟨_, hUd⟩ :=
    hasDimLe1_of_closed_cover s C (fun _ _ => Metric.isClosed_closedBall) hCd
  have hUeq : (⋃ x ∈ s, C x) = univ :=
    eq_univ_of_forall fun y => by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hs (mem_univ y))
      exact mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_closedBall hyx⟩
  let e : X ≃ₜ (⋃ x ∈ s, C x) :=
    { toFun := fun x => ⟨x, hUeq.symm ▸ mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_id _
      continuous_invFun := continuous_subtype_val }
  exact hasDimLe1_of_homeomorph e hUd

private lemma exists_max_linIndep {m n : ℕ} (v : Fin m → Fin n → ℝ) :
    ∃ s : Finset (Fin m), LinearIndependent ℝ (fun i : s => v i.1) ∧
      ∀ j : Fin m, v j ∈ Submodule.span ℝ (v '' (s : Set (Fin m))) := by
  classical
  let P : Finset (Fin m) → Prop := fun s => LinearIndependent ℝ (fun i : s => v i.1)
  let good : Finset (Finset (Fin m)) := Finset.univ.filter P
  have h0 : (∅ : Finset (Fin m)) ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, linearIndependent_empty_type⟩
  obtain ⟨s, hs, hmax⟩ := good.exists_max_image Finset.card ⟨∅, h0⟩
  have hsP : P s := (Finset.mem_filter.mp hs).2
  refine ⟨s, hsP, fun j => ?_⟩
  by_cases hjs : j ∈ s
  · exact Submodule.subset_span ⟨j, hjs, rfl⟩
  · by_contra hjnot
    have hins : P (insert j s) := by
      have splitSum : ∀ (g : ↥(insert j s) → ℝ) (k : Fin n),
          (∑ x : ↥(insert j s), g x * v x.1 k) =
            g ⟨j, Finset.mem_insert_self j s⟩ * v j k +
            ∑ i : ↥s, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * v i.1 k := fun g k => by
        let f0 : Fin m → ℝ := fun a =>
          if ha : a ∈ insert j s then g ⟨a, ha⟩ * v a k else 0
        have h1 : (∑ x : ↥(insert j s), g x * v x.1 k) =
            ∑ a ∈ insert j s, f0 a := by
          change ∑ x ∈ (insert j s).attach, g x * v x.1 k = ∑ a ∈ insert j s, f0 a
          refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.sum_attach (insert j s) f0)
          exact (dif_pos (t := fun ha => g ⟨x.1, ha⟩ * v x.1 k) x.2).symm
        have h2 : (∑ i : ↥s, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * v i.1 k) =
            ∑ a ∈ s, f0 a := by
          change ∑ i ∈ s.attach, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * v i.1 k = ∑ a ∈ s, f0 a
          refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_attach s f0)
          exact (dif_pos (t := fun ha => g ⟨i.1, ha⟩ * v i.1 k)
            (Finset.mem_insert_of_mem i.2)).symm
        rw [h1, h2, Finset.sum_insert hjs]
        simp [f0]
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have hj0 : g ⟨j, Finset.mem_insert_self j s⟩ = 0 := by
        by_contra hne
        apply hjnot
        have heq : v j = ∑ i : s, (-(g ⟨j, Finset.mem_insert_self j s⟩)⁻¹ *
            g ⟨i.1, Finset.mem_insert_of_mem i.2⟩) • v i.1 := by
          ext k
          have hk := congrFun hg k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            splitSum g k] at hk ⊢
          have hvjk : v j k = -(g ⟨j, Finset.mem_insert_self j s⟩)⁻¹ *
              ∑ i : s, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ * v i.1 k := by
            field_simp [hne]; linarith
          rw [hvjk, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
      have hs0 : ∑ i : s, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • v i.1 = 0 := by
        ext k
        have hk := congrFun hg k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          splitSum g k, hj0, zero_mul, zero_add] at hk ⊢
        exact hk
      have hgi := Fintype.linearIndependent_iff.mp hsP _ hs0
      intro x
      by_cases hxj : x.1 = j
      · rw [show x = ⟨j, Finset.mem_insert_self j s⟩ from Subtype.ext hxj]; exact hj0
      · exact hgi ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxj⟩
    have hle : (insert j s).card ≤ s.card :=
      hmax (insert j s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hjs] at hle
    omega

private lemma exists_full_submatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ (r : ℕ) (α β : Fin r → Fin m),
      r = M.rank ∧ Function.Injective α ∧ Function.Injective β ∧
      IsUnit (M.submatrix α β).det ∧
      ∀ i j : Fin m, M i j =
        ∑ p : Fin r, ∑ q : Fin r, M i (β q) * (M.submatrix α β)⁻¹ q p * M (α p) j := by
  classical
  obtain ⟨s, hs_li, hs_sp⟩ := exists_max_linIndep (fun i : Fin m => M i)
  set r : ℕ := s.card
  let eα : Fin r ≃ s := (Finset.equivFin s).symm
  let α : Fin r → Fin m := fun p => (eα p).1
  have hα : Function.Injective α := fun _ _ h => eα.injective (Subtype.ext h)
  have hα_li : LinearIndependent ℝ (fun p : Fin r => M (α p)) :=
    hs_li.comp eα eα.injective
  have hrange_eq : range (fun p : Fin r => M (α p)) = (fun i => M i) '' (s : Set (Fin m)) := by
    ext x
    exact ⟨fun ⟨p, hp⟩ => ⟨α p, (eα p).2, hp⟩,
      fun ⟨i, hi, hx⟩ => ⟨eα.symm ⟨i, hi⟩, by simpa [α] using hx⟩⟩
  have hspan_rows : ∀ i : Fin m, M i ∈ Submodule.span ℝ (range fun p : Fin r => M (α p)) := by
    intro i; rw [hrange_eq]; exact hs_sp i
  have hrange_lin : LinearMap.range M.transpose.mulVecLin =
      Submodule.span ℝ (range fun p : Fin r => M (α p)) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hmv : M.transpose.mulVec c = ∑ i : Fin m, c i • M i := by
        ext j; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      change M.transpose.mulVec c ∈ _
      rw [hmv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hspan_rows i)
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single (α p) 1, ?_⟩
      ext j; simp
  have hrank : r = M.rank := by
    rw [← Matrix.rank_transpose, Matrix.rank, hrange_lin, finrank_span_eq_card hα_li,
      Fintype.card_fin]
  let N : Matrix (Fin r) (Fin m) ℝ := fun p j => M (α p) j
  have hN_rank : N.rank = r := by
    rw [← Matrix.rank_transpose, Matrix.rank]
    have hNr : LinearMap.range N.transpose.mulVecLin =
        Submodule.span ℝ (range fun p : Fin r => M (α p)) := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have hmv : N.transpose.mulVec c = ∑ p : Fin r, c p • M (α p) := by
          ext j
          change ∑ p : Fin r, M (α p) j * c p = (∑ p : Fin r, c p • M (α p)) j
          simp [Finset.sum_apply, mul_comm]
        change N.transpose.mulVec c ∈ _
        rw [hmv]
        exact Submodule.sum_mem _ fun p _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        refine ⟨Pi.single p 1, ?_⟩
        ext j
        change ∑ q : Fin r, M (α q) j * (Pi.single p (1 : ℝ) : Fin r → ℝ) q = M (α p) j
        simp [Pi.single_apply]
    rw [hNr, finrank_span_eq_card hα_li, Fintype.card_fin]
  obtain ⟨t, ht_li, ht_sp⟩ := exists_max_linIndep (fun j : Fin m => fun p : Fin r => N p j)
  let eβ : Fin t.card ≃ t := (Finset.equivFin t).symm
  have ht_card : t.card = r := by
    have hcol : LinearMap.range N.mulVecLin =
        Submodule.span ℝ ((fun j : Fin m => fun p : Fin r => N p j) '' (t : Set (Fin m))) := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have hmv : N.mulVec c = ∑ j : Fin m, c j • (fun p : Fin r => N p j) := by
          ext p; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        change N.mulVec c ∈ _
        rw [hmv]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ht_sp j)
      · rw [Submodule.span_le]
        rintro _ ⟨j, _, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        ext p; simp [Matrix.mulVec_single]
    have hβ0 : LinearIndependent ℝ (fun q : Fin t.card => fun p : Fin r => N p (eβ q).1) :=
      ht_li.comp eβ eβ.injective
    have hrg : range (fun q : Fin t.card => fun p : Fin r => N p (eβ q).1) =
        (fun j : Fin m => fun p : Fin r => N p j) '' (t : Set (Fin m)) := by
      ext x
      exact ⟨fun ⟨q, hq⟩ => ⟨(eβ q).1, (eβ q).2, hq⟩,
        fun ⟨j, hj, hx⟩ => ⟨eβ.symm ⟨j, hj⟩, by simpa using hx⟩⟩
    have hrk : N.rank = t.card := by
      rw [Matrix.rank, hcol, ← hrg, finrank_span_eq_card hβ0, Fintype.card_fin]
    omega
  let eβ' : Fin r ≃ t := (finCongr ht_card.symm).trans eβ
  let β : Fin r → Fin m := fun q => (eβ' q).1
  have hβ : Function.Injective β := fun _ _ h => eβ'.injective (Subtype.ext h)
  have hβ_li : LinearIndependent ℝ (fun q : Fin r => fun p : Fin r => M (α p) (β q)) :=
    ht_li.comp eβ' eβ'.injective
  let A : Matrix (Fin r) (Fin r) ℝ := M.submatrix α β
  have hA_unit : IsUnit A.det := by
    have hinj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hsum : ∑ q : Fin r, c q • (fun p : Fin r => M (α p) (β q)) = 0 := by
        ext p
        simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          mul_comm] using congrFun hc p
      exact funext (Fintype.linearIndependent_iff.mp hβ_li c hsum)
    have hsurj : Function.Surjective A.mulVecLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    choose Bcol hBcol using fun q : Fin r => hsurj (Pi.single q 1)
    let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun p q => Bcol q p
    have hAB : A * B = 1 := by
      ext p q
      simpa [B, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hBcol q) p
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hd := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  refine ⟨r, α, β, hrank, hα, hβ, hA_unit, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan_rows i)
  have hcA : A.vecMul c = fun q : Fin r => M i (β q) := by
    ext q
    simpa [A, Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hc (β q)
  have hceq : c = A⁻¹.vecMul (fun q : Fin r => M i (β q)) := by
    rw [← hcA, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA_unit, Matrix.vecMul_one]
  rw [(congrFun hc j).symm, hceq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
    Finset.sum_mul, A]

private lemma corank_ge_two_schur {m : ℕ} (hm : 2 ≤ m) {M : Matrix (Fin m) (Fin m) ℝ}
    (hrk : M.rank ≤ m - 2) :
    ∃ (r : Fin (m - 1)) (α β : Fin r.1 → Fin m) (i₀ i₁ j₀ j₁ : Fin m),
      Function.Injective α ∧ Function.Injective β ∧
      i₀ ≠ i₁ ∧ i₀ ∉ range α ∧ i₁ ∉ range α ∧
      j₀ ≠ j₁ ∧ j₀ ∉ range β ∧ j₁ ∉ range β ∧
      (M.submatrix α β).det ≠ 0 ∧
      ∀ a b : Fin 2, M (![i₀, i₁] a) (![j₀, j₁] b) =
        ∑ p : Fin r.1, ∑ q : Fin r.1,
          M (![i₀, i₁] a) (β q) * (M.submatrix α β)⁻¹ q p * M (α p) (![j₀, j₁] b) := by
  classical
  obtain ⟨r, α, β, hr, hα, hβ, hunit, hschur⟩ := exists_full_submatrix M
  have hrlt : r < m - 1 := by omega
  have two_compl : ∀ f : Fin r → Fin m, Function.Injective f →
      ∃ u₀ u₁ : Fin m, u₀ ≠ u₁ ∧ u₀ ∉ range f ∧ u₁ ∉ range f := by
    intro f hf
    let sf : Finset (Fin m) := Finset.univ.image f
    have hc : 1 < (Finset.univ \ sf).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ sf), Finset.card_fin,
        Finset.card_image_of_injective _ hf, Finset.card_fin]
      omega
    obtain ⟨u₀, hu₀, u₁, hu₁, hne⟩ := Finset.one_lt_card.mp hc
    exact ⟨u₀, u₁, hne,
      fun ⟨p, hp⟩ => (Finset.mem_sdiff.mp hu₀).2 (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩),
      fun ⟨p, hp⟩ => (Finset.mem_sdiff.mp hu₁).2 (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)⟩
  obtain ⟨i₀, i₁, hi_ne, hi₀, hi₁⟩ := two_compl α hα
  obtain ⟨j₀, j₁, hj_ne, hj₀, hj₁⟩ := two_compl β hβ
  exact ⟨⟨r, hrlt⟩, α, β, i₀, i₁, j₀, j₁, hα, hβ, hi_ne, hi₀, hi₁, hj_ne, hj₀, hj₁,
    hunit.ne_zero, fun a b => hschur (![i₀, i₁] a) (![j₀, j₁] b)⟩

private lemma rank_ge_sub_one_iff {m : ℕ} (hm : 1 ≤ m) (M : Matrix (Fin m) (Fin m) ℝ) :
    m - 1 ≤ M.rank ↔
      ∃ α β : Fin (m - 1) → Fin m,
        Function.Injective α ∧ Function.Injective β ∧ (M.submatrix α β).det ≠ 0 := by
  constructor
  · intro hle
    obtain ⟨r, α, β, hr, hα, hβ, hunit, _⟩ := exists_full_submatrix M
    by_cases heq : r = m - 1
    · subst heq
      exact ⟨α, β, hα, hβ, hunit.ne_zero⟩
    · have hrm' : r = m := by
        have hle_m : M.rank ≤ m := Matrix.rank_le_width M
        omega
      have hdetM : M.det ≠ 0 := by
        let eα : Fin m ≃ Fin m :=
          Equiv.ofBijective (α ∘ finCongr hrm'.symm)
            (Finite.injective_iff_bijective.mp (hα.comp (finCongr hrm'.symm).injective))
        let eβ : Fin m ≃ Fin m :=
          Equiv.ofBijective (β ∘ finCongr hrm'.symm)
            (Finite.injective_iff_bijective.mp (hβ.comp (finCongr hrm'.symm).injective))
        have hmul : M.submatrix eα eβ =
            (Matrix.of fun i j : Fin m => if eα i = j then (1 : ℝ) else 0) * M *
            (Matrix.of fun i j : Fin m => if i = eβ j then (1 : ℝ) else 0) := by
          ext i j; simp [Matrix.mul_apply, Matrix.submatrix_apply]
        have hsame_det : (M.submatrix eα eβ).det = (M.submatrix α β).det :=
          Matrix.det_reindex_self (finCongr hrm') (M.submatrix α β)
        intro h0
        apply hunit.ne_zero
        rw [← hsame_det, hmul, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
      let fc : Fin (m - 1 + 1) ≃ Fin m := finCongr (by omega)
      let M' : Matrix (Fin (m - 1 + 1)) (Fin (m - 1 + 1)) ℝ := M.submatrix fc fc
      have hlap := Matrix.det_succ_row_zero (n := m - 1) M'
      have hne_sub : ∃ j : Fin (m - 1 + 1), (M'.submatrix Fin.succ j.succAbove).det ≠ 0 := by
        by_contra hall
        apply hdetM
        have hsame : M'.det = M.det := Matrix.det_reindex_self fc.symm M
        rw [← hsame, hlap]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : (M'.submatrix Fin.succ j.succAbove).det = 0 :=
          Classical.not_not.mp fun h => hall ⟨j, h⟩
        simp [h0]
      obtain ⟨j, hj⟩ := hne_sub
      exact ⟨fc ∘ Fin.succ, fc ∘ j.succAbove,
        fc.injective.comp (Fin.succ_injective _),
        fc.injective.comp Fin.succAbove_right_injective, hj⟩
  · rintro ⟨α, β, _, _, hdet⟩
    have h1 : (M.submatrix α β).rank = m - 1 := by
      have hrg : LinearMap.range (M.submatrix α β).mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr fun y =>
          ⟨(M.submatrix α β)⁻¹.mulVec y, by
            simp [Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]⟩
      rw [Matrix.rank, hrg, finrank_top, Module.finrank_pi, Fintype.card_fin]
    have h2 : (M.submatrix α β).rank ≤ M.rank := by
      have hfac : M.submatrix α β =
          (Matrix.of fun (p : Fin (m - 1)) (i : Fin m) => if α p = i then (1 : ℝ) else 0) * M *
          (Matrix.of fun (i : Fin m) (q : Fin (m - 1)) => if i = β q then (1 : ℝ) else 0) := by
        ext p q; simp [Matrix.mul_apply, Matrix.submatrix_apply]
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    omega

private lemma volume_closedBall_pi {N : ℕ} (c : Fin N → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (Metric.closedBall c R) = ENNReal.ofReal ((2 * R) ^ N) := by
  have heq : Metric.closedBall c R = Set.pi univ fun a : Fin N => Icc (c a - R) (c a + R) := by
    ext x
    simp only [Metric.mem_closedBall, dist_pi_le_iff hR, mem_univ_pi, Real.dist_eq, abs_le,
      mem_Icc]
    exact forall_congr' fun _ => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [heq, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp only [Real.volume_Icc, show ∀ a : Fin N, c a + R - (c a - R) = 2 * R from fun _ => by ring,
    Finset.prod_const, Finset.card_fin]
  rw [ENNReal.ofReal_pow (by linarith)]

private lemma lipschitz_image_null_of_lt {p N : ℕ} (hpN : p < N) {C : NNReal}
    {y₀ : Fin p → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {f : (Fin p → ℝ) → (Fin N → ℝ)}
    (hf : LipschitzOnWith C f (Metric.closedBall y₀ ρ)) :
    MeasureTheory.volume (f '' Metric.closedBall y₀ ρ) = 0 := by
  set K : ℝ := (4 * ((C : ℝ) + 1) * ρ) ^ N
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ M : ℕ, 1 ≤ M →
      MeasureTheory.volume (f '' Metric.closedBall y₀ ρ) ≤ ENNReal.ofReal (K / (M : ℝ)) := by
    intro M hM
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    set r : ℝ := ρ / (M : ℝ)
    have hr : 0 < r := div_pos hρ hMp
    let ctr : (Fin p → Fin M) → (Fin p → ℝ) := fun t a =>
      y₀ a - ρ + (2 * ((t a : ℕ) : ℝ) + 1) * r
    let piece : (Fin p → Fin M) → Set (Fin p → ℝ) := fun t =>
      Metric.closedBall y₀ ρ ∩ Metric.closedBall (ctr t) r
    have hcov : Metric.closedBall y₀ ρ ⊆ ⋃ t : Fin p → Fin M, piece t := by
      intro y hy
      have hcoord : ∀ a : Fin p,
          ∃ k : Fin M, |y a - (y₀ a - ρ + (2 * ((k : ℕ) : ℝ) + 1) * r)| ≤ r := by
        intro a
        have hya : |y a - y₀ a| ≤ ρ := by
          simpa [Real.dist_eq] using (dist_pi_le_iff hρ.le).mp hy a
        have hya1 : 0 ≤ (y a - (y₀ a - ρ)) / (2 * r) :=
          div_nonneg (by linarith [(abs_le.mp hya).1]) (by linarith)
        have hya2 : (y a - (y₀ a - ρ)) / (2 * r) ≤ (M : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          have h2rM : (M : ℝ) * (2 * r) = 2 * ρ := by dsimp [r]; field_simp
          linarith [(abs_le.mp hya).2]
        let k0 : ℕ := min (Nat.floor ((y a - (y₀ a - ρ)) / (2 * r))) (M - 1)
        refine ⟨⟨k0, by omega⟩, abs_le.mpr ?_⟩
        by_cases hfl : Nat.floor ((y a - (y₀ a - ρ)) / (2 * r)) ≤ M - 1
        · have hk0 : k0 = Nat.floor ((y a - (y₀ a - ρ)) / (2 * r)) := min_eq_left hfl
          have h1 := Nat.floor_le hya1
          have h2 := (Nat.lt_floor_add_one ((y a - (y₀ a - ρ)) / (2 * r))).le
          rw [← hk0] at h1 h2
          have h1' := (le_div_iff₀ (by linarith : 0 < 2 * r)).mp h1
          have h2' := (div_le_iff₀ (by linarith : 0 < 2 * r)).mp h2
          exact ⟨by dsimp; linarith, by dsimp; linarith⟩
        · have hge : M ≤ Nat.floor ((y a - (y₀ a - ρ)) / (2 * r)) := by omega
          have h1 : (M : ℝ) ≤ (y a - (y₀ a - ρ)) / (2 * r) :=
            le_trans (by exact_mod_cast hge) (Nat.floor_le hya1)
          have heq_y : y a - (y₀ a - ρ) = (M : ℝ) * (2 * r) :=
            (div_eq_iff (by linarith : (2 * r) ≠ 0)).mp (le_antisymm hya2 h1)
          have hk0 : (k0 : ℝ) = (M : ℝ) - 1 := by
            rw [show k0 = M - 1 from min_eq_right (by omega), Nat.cast_sub hM, Nat.cast_one]
          exact ⟨by dsimp; rw [hk0]; linarith, by dsimp; rw [hk0]; linarith⟩
      choose t ht using hcoord
      exact mem_iUnion.mpr ⟨t, hy,
        (dist_pi_le_iff hr.le).mpr fun a => by simpa [Real.dist_eq, ctr] using ht a⟩
    set R' : ℝ := ((C : ℝ) + 1) * (2 * r)
    have hR' : 0 ≤ R' := by positivity
    have hpiece : ∀ t : Fin p → Fin M,
        MeasureTheory.volume (f '' piece t) ≤ ENNReal.ofReal ((2 * R') ^ N) := by
      intro t
      by_cases hne : (piece t).Nonempty
      · obtain ⟨z, hz⟩ := hne
        have hsub : f '' piece t ⊆ Metric.closedBall (f z) R' := by
          rintro _ ⟨y, hy, rfl⟩
          rw [Metric.mem_closedBall]
          have hd : dist y z ≤ 2 * r := by
            have h1 := dist_triangle y (ctr t) z
            rw [dist_comm (ctr t) z] at h1
            have hy2 : dist y (ctr t) ≤ r := hy.2
            have hz2 : dist z (ctr t) ≤ r := hz.2
            linarith
          have hlip : dist (f y) (f z) ≤ (C : ℝ) * dist y z := hf.dist_le_mul y hy.1 z hz.1
          have hle1 : (C : ℝ) * dist y z ≤ (C : ℝ) * (2 * r) :=
            mul_le_mul_of_nonneg_left hd C.coe_nonneg
          dsimp [R']
          nlinarith
        exact (MeasureTheory.measure_mono hsub).trans (volume_closedBall_pi (f z) hR').le
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, MeasureTheory.measure_empty]
        exact bot_le
    calc MeasureTheory.volume (f '' Metric.closedBall y₀ ρ)
        ≤ MeasureTheory.volume (⋃ t : Fin p → Fin M, f '' piece t) := by
          rw [← image_iUnion]; exact MeasureTheory.measure_mono (image_mono hcov)
      _ ≤ ∑ t : Fin p → Fin M, MeasureTheory.volume (f '' piece t) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ _t : Fin p → Fin M, ENNReal.ofReal ((2 * R') ^ N) :=
          Finset.sum_le_sum fun t _ => hpiece t
      _ = ENNReal.ofReal ((M : ℝ) ^ p * (2 * R') ^ N) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          rw [Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg M),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (K / (M : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h2R' : (2 * R') ^ N = K / (M : ℝ) ^ N := by
            simp only [R', r, K]
            rw [show 2 * (((C : ℝ) + 1) * (2 * (ρ / (M : ℝ)))) =
              4 * ((C : ℝ) + 1) * ρ / (M : ℝ) by ring, div_pow]
          rw [h2R', mul_div_assoc', div_le_div_iff₀ (pow_pos hMp N) hMp]
          have hpow : (M : ℝ) ^ p * (M : ℝ) ≤ (M : ℝ) ^ N := by
            rw [← pow_succ]
            exact pow_le_pow_right₀ (by exact_mod_cast hM) hpN
          calc (M : ℝ) ^ p * K * (M : ℝ) = K * ((M : ℝ) ^ p * (M : ℝ)) := by ring
            _ ≤ K * (M : ℝ) ^ N := mul_le_mul_of_nonneg_left hpow hK
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨M, hM⟩ := exists_nat_gt (K / ((ε : ℝ) / 2))
  have hM1 : 1 ≤ max M 1 := le_max_right M 1
  have hMp : (0 : ℝ) < ((max M 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < max M 1 by omega)
  have hlt : K / ((max M 1 : ℕ) : ℝ) ≤ (ε : ℝ) := by
    have h1 : K / ((ε : ℝ) / 2) < ((max M 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
    have h3 : K / ((max M 1 : ℕ) : ℝ) < (ε : ℝ) / 2 := (div_lt_iff₀ hMp).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ (half_pos hεr)).mp h1)
    linarith
  calc MeasureTheory.volume (f '' Metric.closedBall y₀ ρ)
      ≤ ENNReal.ofReal (K / ((max M 1 : ℕ) : ℝ)) := hbound (max M 1) hM1
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hlt
    _ = 0 + (ε : ENNReal) := by simp [ENNReal.ofReal_coe_nnreal]

private lemma param_transversality_null {N d q : ℕ} (hdq : d < q)
    {U : Set ((Fin N → ℝ) × (Fin d → ℝ))} (hUo : IsOpen U)
    {G : (Fin N → ℝ) × (Fin d → ℝ) → (Fin q → ℝ)} (hG : ContDiffOn ℝ 1 G U)
    (hsurj : ∀ p ∈ U, G p = 0 →
      Function.Surjective (fun v : Fin N → ℝ => fderiv ℝ G p (v, 0))) :
    MeasureTheory.volume {θ : Fin N → ℝ | ∃ x : Fin d → ℝ, (θ, x) ∈ U ∧ G (θ, x) = 0} = 0 := by
  let Z : Set ((Fin N → ℝ) × (Fin d → ℝ)) := {p ∈ U | G p = 0}
  have hloc : ∀ z : Z, ∃ O : Set ((Fin N → ℝ) × (Fin d → ℝ)),
      IsOpen O ∧ z.1 ∈ O ∧ MeasureTheory.volume (Prod.fst '' (Z ∩ O)) = 0 := by
    rintro ⟨⟨θ₀, x₀⟩, hzU, hz0⟩
    let L₀ : (Fin N → ℝ) →L[ℝ] (Fin q → ℝ) :=
      (fderiv ℝ G (θ₀, x₀)).comp (ContinuousLinearMap.inl ℝ (Fin N → ℝ) (Fin d → ℝ))
    have hL₀ : Function.Surjective L₀ := hsurj (θ₀, x₀) hzU hz0
    have hqN : q ≤ N := by
      have h := LinearMap.finrank_range_le L₀.toLinearMap
      rw [LinearMap.range_eq_top.mpr hL₀, finrank_top, Module.finrank_pi, Fintype.card_fin,
        Module.finrank_pi, Fintype.card_fin] at h
      exact h
    obtain ⟨Rlin, hRlin⟩ := L₀.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hL₀)
    let Ksub : Submodule ℝ (Fin N → ℝ) := LinearMap.ker L₀.toLinearMap
    have hKdim : Module.finrank ℝ Ksub = N - q := by
      have hrr := LinearMap.finrank_range_add_finrank_ker L₀.toLinearMap
      rw [LinearMap.range_eq_top.mpr hL₀, finrank_top, Module.finrank_pi, Fintype.card_fin,
        Module.finrank_pi, Fintype.card_fin] at hrr
      have hrr' : q + Module.finrank ℝ Ksub = N := hrr
      omega
    let eK : (Fin (N - q) → ℝ) ≃ₗ[ℝ] Ksub :=
      LinearEquiv.ofFinrankEq (Fin (N - q) → ℝ) Ksub
        (by rw [Module.finrank_pi, Fintype.card_fin, hKdim])
    let Elin : ((Fin q → ℝ) × (Fin (N - q) → ℝ)) →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun uw => Rlin uw.1 + (eK uw.2).1
        map_add' := fun _ _ => by
          simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
        map_smul' := fun _ _ => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
            Submodule.coe_smul_of_tower, smul_add] }
    have hE_L : ∀ uw, L₀ (Elin uw) = uw.1 := by
      intro ⟨u, w⟩
      have h1 : L₀.toLinearMap (Rlin u) = u := LinearMap.congr_fun hRlin u
      have h2 : L₀.toLinearMap (eK w).1 = 0 := (eK w).2
      change L₀.toLinearMap (Rlin u + (eK w).1) = u
      rw [map_add, h1, h2, add_zero]
    have hE_inj : Function.Injective Elin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨u, w⟩ h
      have hu : u = 0 := by
        have hlu := hE_L (u, w)
        change L₀ (Elin (u, w)) = u at hlu
        rw [h, map_zero] at hlu
        exact hlu.symm
      subst hu
      exact Prod.ext rfl (eK.injective (Subtype.ext (by simpa [Elin] using h)))
    have hdimE : Module.finrank ℝ ((Fin q → ℝ) × (Fin (N - q) → ℝ)) =
        Module.finrank ℝ (Fin N → ℝ) := by
      simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
    let E : ((Fin q → ℝ) × (Fin (N - q) → ℝ)) ≃L[ℝ] (Fin N → ℝ) :=
      (LinearEquiv.ofBijective Elin
        ⟨hE_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimE).mp hE_inj⟩
      ).toContinuousLinearEquiv
    let Wtype := (Fin q → ℝ) × ((Fin (N - q) → ℝ) × (Fin d → ℝ))
    let toDom : Wtype → (Fin N → ℝ) × (Fin d → ℝ) := fun ⟨u, w, x⟩ => (θ₀ + E (u, w), x)
    have htoDom_cd : ContDiff ℝ 1 toDom :=
      (contDiff_const.add (E.toContinuousLinearMap.contDiff.comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))).prodMk
        (contDiff_snd.comp contDiff_snd)
    let p₀ : Wtype := (0, (0, x₀))
    have hp₀ : toDom p₀ = (θ₀, x₀) := by simp [toDom, p₀]
    let H : Wtype → Wtype := fun p => (G (toDom p), p.2)
    have hH_cd : ContDiffAt ℝ 1 H p₀ :=
      ((hG.contDiffAt (hUo.mem_nhds (hp₀.symm ▸ hzU))).comp p₀ htoDom_cd.contDiffAt).prodMk
        contDiffAt_snd
    let Ax : (Fin d → ℝ) →L[ℝ] (Fin q → ℝ) :=
      (fderiv ℝ G (θ₀, x₀)).comp (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin d → ℝ))
    let H'lin : Wtype →L[ℝ] Wtype :=
      (ContinuousLinearMap.fst ℝ (Fin q → ℝ) _ +
        Ax.comp ((ContinuousLinearMap.snd ℝ (Fin (N - q) → ℝ) (Fin d → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin q → ℝ) _))).prod
        (ContinuousLinearMap.snd ℝ (Fin q → ℝ) _)
    let H'inv : Wtype →L[ℝ] Wtype :=
      (ContinuousLinearMap.fst ℝ (Fin q → ℝ) _ -
        Ax.comp ((ContinuousLinearMap.snd ℝ (Fin (N - q) → ℝ) (Fin d → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin q → ℝ) _))).prod
        (ContinuousLinearMap.snd ℝ (Fin q → ℝ) _)
    let H' : Wtype ≃L[ℝ] Wtype := ContinuousLinearEquiv.equivOfInverse H'lin H'inv
      (fun ⟨u, _, x⟩ => Prod.ext (by change (u + Ax x) - Ax x = u; abel) rfl)
      (fun ⟨u, _, x⟩ => Prod.ext (by change (u - Ax x) + Ax x = u; abel) rfl)
    have hG_fd : HasFDerivAt G (fderiv ℝ G (θ₀, x₀)) (toDom p₀) := by
      rw [hp₀]
      exact ((hG.contDiffAt (hUo.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
    have htoDom_fd :=
      ((E.toContinuousLinearMap.hasFDerivAt.comp p₀
        (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp p₀ hasFDerivAt_snd))).const_add θ₀).prodMk
        (hasFDerivAt_snd.comp p₀ hasFDerivAt_snd)
    have hH_fd : HasFDerivAt H (H' : Wtype →L[ℝ] Wtype) p₀ := by
      refine ((hG_fd.comp p₀ htoDom_fd).prodMk hasFDerivAt_snd).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨u, w, x⟩ => Prod.ext ?_ (Prod.ext rfl rfl))
      change fderiv ℝ G (θ₀, x₀) (E (u, w), x) = u + Ax x
      have hdecomp : (E (u, w), x) = (E (u, w), (0 : Fin d → ℝ)) + (0, x) := by simp
      rw [hdecomp, map_add]
      exact congrArg₂ (· + ·) (hE_L (u, w)) rfl
    let eH := hH_cd.toOpenPartialHomeomorph H hH_fd one_ne_zero
    have hp₀_src : p₀ ∈ eH.source := hH_cd.mem_toOpenPartialHomeomorph_source hH_fd one_ne_zero
    have hHp₀ : H p₀ = (0, (0, x₀)) := by simp [H, p₀, hp₀, hz0]
    have h0_tgt : ((0 : Fin q → ℝ), ((0 : Fin (N - q) → ℝ), x₀)) ∈ eH.target := by
      rw [← hHp₀]; exact hH_cd.image_mem_toOpenPartialHomeomorph_target hH_fd one_ne_zero
    have hinv_cd : ContDiffAt ℝ 1 (hH_cd.localInverse hH_fd one_ne_zero) (H p₀) :=
      hH_cd.to_localInverse hH_fd one_ne_zero
    rw [hHp₀] at hinv_cd
    let flatEquiv : (Fin ((N - q) + d) → ℝ) ≃L[ℝ] ((Fin (N - q) → ℝ) × (Fin d → ℝ)) :=
      { toLinearEquiv :=
          { toFun := fun y => (y ∘ Fin.castAdd d, y ∘ Fin.natAdd (N - q))
            invFun := fun wx => Fin.addCases wx.1 wx.2
            left_inv := fun y => by
              ext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
            right_inv := fun ⟨_, _⟩ => by ext i <;> simp
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        continuous_toFun :=
          (continuous_pi fun _ => continuous_apply _).prodMk
            (continuous_pi fun _ => continuous_apply _)
        continuous_invFun := continuous_pi fun i => by
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [Fin.addCases_left]; exact (continuous_apply a).comp continuous_fst
          · simp only [Fin.addCases_right]; exact (continuous_apply b).comp continuous_snd }
    let y₀ : Fin ((N - q) + d) → ℝ := flatEquiv.symm (0, x₀)
    let emb : (Fin ((N - q) + d) → ℝ) → Wtype := fun y => (0, flatEquiv y)
    have hemb_cd : ContDiff ℝ 1 emb := contDiff_const.prodMk flatEquiv.contDiff
    let ψ : (Fin ((N - q) + d) → ℝ) → (Fin N → ℝ) := fun y =>
      (toDom (hH_cd.localInverse hH_fd one_ne_zero (emb y))).1
    have hemb_y₀ : emb y₀ = (0, (0, x₀)) := by simp [emb, y₀]
    have hψ_cd : ContDiffAt ℝ 1 ψ y₀ :=
      (contDiff_fst.contDiffAt.comp _ htoDom_cd.contDiffAt).comp y₀
        ((hemb_y₀.symm ▸ hinv_cd).comp y₀ hemb_cd.contDiffAt)
    have hψ_c1 : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ ψ y ∧ ContinuousAt (fderiv ℝ ψ) y := by
      obtain ⟨V₁, hV₁_nhds, hV₁_cd⟩ := hψ_cd.contDiffOn (m := 1) (le_refl 1) (by simp)
      obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.mem_nhds_iff.mp hV₁_nhds
      filter_upwards [Metric.ball_mem_nhds y₀ hr₁] with y hy
      have hcdy : ContDiffAt ℝ 1 ψ y :=
        (hV₁_cd.mono hbr₁).contDiffAt (Metric.isOpen_ball.mem_nhds hy)
      have hfc := (hV₁_cd.mono hbr₁).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (le_refl 1)
      exact ⟨hcdy.differentiableAt one_ne_zero,
        hfc.continuousAt (Metric.isOpen_ball.mem_nhds hy)⟩
    have htgt_nhds : ∀ᶠ y in 𝓝 y₀, emb y ∈ eH.target :=
      hemb_cd.continuous.continuousAt.tendsto (hemb_y₀.symm ▸ eH.open_target.mem_nhds h0_tgt)
    obtain ⟨ρ₀, hρ₀, hball_ok⟩ := Metric.mem_nhds_iff.mp (hψ_c1.and htgt_nhds)
    set ρ : ℝ := ρ₀ / 2
    have hρ : 0 < ρ := half_pos hρ₀
    have hcb_sub : Metric.closedBall y₀ ρ ⊆ Metric.ball y₀ ρ₀ :=
      Metric.closedBall_subset_ball (half_lt_self hρ₀)
    have hfd_cont : ContinuousOn (fun y => ‖fderiv ℝ ψ y‖) (Metric.closedBall y₀ ρ) :=
      fun y hy => ((hball_ok (hcb_sub hy)).1.2.norm).continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_closedBall y₀ ρ).exists_bound_of_continuousOn hfd_cont
    let Cnn : NNReal := ⟨max C 0, le_max_right C 0⟩
    have hlip : LipschitzOnWith Cnn ψ (Metric.closedBall y₀ ρ) :=
      (convex_closedBall y₀ ρ).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun y hy => (hball_ok (hcb_sub hy)).1.1)
        (fun y hy => by
          change ‖fderiv ℝ ψ y‖ ≤ max C 0
          exact (le_trans (le_abs_self _) (hC y hy)).trans (le_max_left C 0))
    have hnull : MeasureTheory.volume (ψ '' Metric.closedBall y₀ ρ) = 0 :=
      lipschitz_image_null_of_lt (by omega : (N - q) + d < N) hρ hlip
    let toDomHomeo : Wtype ≃ₜ ((Fin N → ℝ) × (Fin d → ℝ)) :=
      { toFun := toDom
        invFun := fun ⟨θ, x⟩ => ((E.symm (θ - θ₀)).1, ((E.symm (θ - θ₀)).2, x))
        left_inv := fun ⟨_, _, _⟩ => by simp [toDom]
        right_inv := fun ⟨θ, _⟩ => Prod.ext (by change θ₀ + E (E.symm (θ - θ₀)) = θ; simp) rfl
        continuous_toFun := htoDom_cd.continuous
        continuous_invFun := by
          have hc : Continuous (fun p : (Fin N → ℝ) × (Fin d → ℝ) => E.symm (p.1 - θ₀)) :=
            E.symm.continuous.comp (continuous_fst.sub continuous_const)
          exact (continuous_fst.comp hc).prodMk
            ((continuous_snd.comp hc).prodMk continuous_snd) }
    let O₀ : Set Wtype := eH.source ∩ (fun p : Wtype => flatEquiv.symm p.2) ⁻¹' Metric.ball y₀ ρ
    have hO₀_open : IsOpen O₀ :=
      eH.open_source.inter (Metric.isOpen_ball.preimage
        (flatEquiv.symm.continuous.comp continuous_snd))
    let O : Set ((Fin N → ℝ) × (Fin d → ℝ)) := toDomHomeo.symm ⁻¹' O₀
    refine ⟨O, hO₀_open.preimage toDomHomeo.symm.continuous, ?_, ?_⟩
    · change toDomHomeo.symm (θ₀, x₀) ∈ O₀
      have hsym : toDomHomeo.symm (θ₀, x₀) = p₀ := toDomHomeo.injective
        ((toDomHomeo.apply_symm_apply (θ₀, x₀)).trans hp₀.symm)
      rw [hsym]
      exact ⟨hp₀_src, by dsimp only [p₀, y₀]; exact Metric.mem_ball_self hρ⟩
    · refine MeasureTheory.measure_mono_null ?_ hnull
      rintro _ ⟨⟨θ, x⟩, ⟨⟨_, hG0⟩, hO⟩, rfl⟩
      let p : Wtype := toDomHomeo.symm (θ, x)
      have hp_to : toDom p = (θ, x) := toDomHomeo.apply_symm_apply (θ, x)
      refine ⟨flatEquiv.symm p.2, Metric.ball_subset_closedBall hO.2, ?_⟩
      have hHp : H p = emb (flatEquiv.symm p.2) := by simp [H, emb, hp_to, hG0]
      have hlinv : hH_cd.localInverse hH_fd one_ne_zero (H p) = p := eH.left_inv hO.1
      change (toDom (hH_cd.localInverse hH_fd one_ne_zero (emb (flatEquiv.symm p.2)))).1 = θ
      rw [← hHp, hlinv, hp_to]
  choose O hOo hzO hOnull using hloc
  obtain ⟨T, hTc, hTeq⟩ := TopologicalSpace.isOpen_iUnion_countable O hOo
  have hsub : {θ : Fin N → ℝ | ∃ x : Fin d → ℝ, (θ, x) ∈ U ∧ G (θ, x) = 0} ⊆
      ⋃ z ∈ T, Prod.fst '' (Z ∩ O z) := by
    rintro θ ⟨x, hxU, hx0⟩
    have hz : (θ, x) ∈ Z := ⟨hxU, hx0⟩
    have h1 : (θ, x) ∈ ⋃ w : Z, O w := mem_iUnion.mpr ⟨⟨(θ, x), hz⟩, hzO ⟨(θ, x), hz⟩⟩
    rw [← hTeq] at h1
    obtain ⟨w, hwT, hxw⟩ := mem_iUnion₂.mp h1
    exact mem_iUnion₂.mpr ⟨w, hwT, ⟨(θ, x), ⟨hz, hxw⟩, rfl⟩⟩
  exact MeasureTheory.measure_mono_null hsub
    ((MeasureTheory.measure_biUnion_null_iff hTc).mpr fun w _ => hOnull w)

private def jacMat {k m : ℕ} (φ : (Fin k → ℝ) × (Fin m → ℝ) → (Fin m → ℝ))
    (sx : (Fin k → ℝ) × (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => fderiv ℝ φ sx (0, Pi.single j 1) i

private def jetFlat (m : ℕ) :
    (Fin (m + m * m) → ℝ) ≃L[ℝ] ((Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ) :=
  let e1 : (Fin (m * m) → ℝ) ≃ (Fin m × Fin m → ℝ) :=
    Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl ℝ)
  { toLinearEquiv :=
      { toFun := fun v => (v ∘ Fin.castAdd (m * m), fun i j => e1 (v ∘ Fin.natAdd m) (i, j))
        invFun := fun ⟨b, L⟩ => Fin.addCases b (e1.symm fun ij => L ij.1 ij.2)
        left_inv := fun v => by
          ext t
          refine Fin.addCases (fun _ => by simp) (fun b => ?_) t
          simpa [e1] using congrArg (fun a => v (Fin.natAdd m a))
            (finProdFinEquiv.apply_symm_apply b)
        right_inv := fun ⟨_, _⟩ => by ext i j <;> simp [e1]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    continuous_toFun :=
      (continuous_pi fun _ => continuous_apply _).prodMk
        (continuous_pi fun _ => continuous_pi fun _ => continuous_apply _)
    continuous_invFun := continuous_pi fun t => by
      refine Fin.addCases (fun a => ?_) (fun a => ?_) t
      · simp only [Fin.addCases_left]; exact (continuous_apply a).comp continuous_fst
      · have hc : Continuous (fun p : (Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ =>
            p.2 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) :=
          (continuous_apply (finProdFinEquiv.symm a).2).comp
            ((continuous_apply (finProdFinEquiv.symm a).1).comp continuous_snd)
        simpa [e1] using hc }

private lemma schur_jet_null {k m : ℕ} (hk : k ≤ 3) (hm : 2 ≤ m)
    {V : Set ((Fin k → ℝ) × (Fin m → ℝ))} (hVo : IsOpen V)
    {φ : (Fin k → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)} (hφ : ContDiffOn ℝ 2 φ V)
    (hinv : ∀ sx ∈ V, IsUnit (jacMat φ sx).det) :
    MeasureTheory.volume {v : Fin (m + m * m) → ℝ |
      let b := (jetFlat m v).1
      let L := (jetFlat m v).2
      ∃ sx ∈ V,
        φ sx + b + L.mulVec (φ sx) = sx.2 ∧
        ((1 + L) * jacMat φ sx - 1).rank ≤ m - 2} = 0 := by
  let N : ℕ := m + m * m
  let d : ℕ := k + m
  let q : ℕ := m + 4
  let domFlat : (Fin d → ℝ) ≃L[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)) :=
    { toLinearEquiv :=
        { toFun := fun z => (z ∘ Fin.castAdd m, z ∘ Fin.natAdd k)
          invFun := fun sx => Fin.addCases sx.1 sx.2
          left_inv := fun z => by
            ext t; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) t
          right_inv := fun ⟨_, _⟩ => by ext t <;> simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      continuous_toFun :=
        (continuous_pi fun _ => continuous_apply _).prodMk
          (continuous_pi fun _ => continuous_apply _)
      continuous_invFun := continuous_pi fun t => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) t
        · simp only [Fin.addCases_left]; exact (continuous_apply a).comp continuous_fst
        · simp only [Fin.addCases_right]; exact (continuous_apply b).comp continuous_snd }
  let Mmat : (Fin N → ℝ) × (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun ⟨v, z⟩ =>
    (1 + (jetFlat m v).2) * jacMat φ (domFlat z) - 1
  have hprod_cd : ∀ {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {S : Set E} (I : Finset ι) (g : ι → E → ℝ),
      (∀ t ∈ I, ContDiffOn ℝ 1 (g t) S) → ContDiffOn ℝ 1 (fun x => ∏ t ∈ I, g t x) S := by
    classical
    intro ι E _ _ S I g hg
    induction I using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
    | @insert a I ha ih =>
      have h1 := hg a (Finset.mem_insert_self a I)
      have h2 := ih fun t ht => hg t (Finset.mem_insert_of_mem ht)
      exact (h1.mul h2).congr fun x _ => Finset.prod_insert ha
  have hjac_cd : ∀ i j : Fin m, ContDiffOn ℝ 1 (fun sx => jacMat φ sx i j) V := by
    intro i j
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ φ) V :=
      hφ.fderiv_of_isOpen hVo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp_contDiffOn
      (hf1.clm_apply contDiffOn_const)
  let V' : Set (Fin d → ℝ) := domFlat ⁻¹' V
  have hV'o : IsOpen V' := hVo.preimage domFlat.continuous
  have hM_cd : ∀ i j : Fin m, ContDiffOn ℝ 1 (fun p => Mmat p i j) (univ ×ˢ V') := by
    intro i j
    have h1 : ∀ a b : Fin m, ContDiffOn ℝ 1
        (fun p : (Fin N → ℝ) × (Fin d → ℝ) => (1 + (jetFlat m p.1).2) a b) (univ ×ˢ V') := by
      intro a b
      have hL : ContDiff ℝ 1
          (fun p : (Fin N → ℝ) × (Fin d → ℝ) => (jetFlat m p.1).2 a b) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
          (Fin.natAdd m (finProdFinEquiv (a, b)))).contDiff.comp contDiff_fst
      exact (contDiff_const.add hL).contDiffOn
    have h2 : ∀ a b : Fin m, ContDiffOn ℝ 1
        (fun p : (Fin N → ℝ) × (Fin d → ℝ) => jacMat φ (domFlat p.2) a b) (univ ×ˢ V') := by
      intro a b
      exact (hjac_cd a b).comp (domFlat.contDiff.comp contDiff_snd).contDiffOn fun _ hp => hp.2
    have hsum : ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin d → ℝ) =>
        (∑ l : Fin m, (1 + (jetFlat m p.1).2) i l * jacMat φ (domFlat p.2) l j) -
          (1 : Matrix (Fin m) (Fin m) ℝ) i j) (univ ×ˢ V') :=
      (ContDiffOn.sum fun l _ => (h1 i l).mul (h2 l j)).sub contDiffOn_const
    exact hsum
  have stratumNull : ∀ (r : Fin (m - 1)) (α β : Fin r.1 → Fin m) (i₀ i₁ j₀ j₁ : Fin m),
      i₀ ≠ i₁ → i₀ ∉ range α → i₁ ∉ range α →
      j₀ ≠ j₁ → j₀ ∉ range β → j₁ ∉ range β →
      MeasureTheory.volume {v : Fin N → ℝ | ∃ z ∈ V',
        φ (domFlat z) + (jetFlat m v).1 + (jetFlat m v).2.mulVec (φ (domFlat z)) =
          (domFlat z).2 ∧
        ((Mmat (v, z)).submatrix α β).det ≠ 0 ∧
        ∀ a b : Fin 2, Mmat (v, z) (![i₀, i₁] a) (![j₀, j₁] b) =
          ∑ s1 : Fin r.1, ∑ s2 : Fin r.1,
            Mmat (v, z) (![i₀, i₁] a) (β s2) * ((Mmat (v, z)).submatrix α β)⁻¹ s2 s1 *
              Mmat (v, z) (α s1) (![j₀, j₁] b)} = 0 := by
    intro r α β i₀ i₁ j₀ j₁ hi_ne hi₀ hi₁ hj_ne hj₀ hj₁
    let subA : (Fin N → ℝ) × (Fin d → ℝ) → Matrix (Fin r.1) (Fin r.1) ℝ :=
      fun p => (Mmat p).submatrix α β
    have hdet_cd : ContDiffOn ℝ 1 (fun p => (subA p).det) (univ ×ˢ V') := by
      have hfn : (fun p => (subA p).det) = fun p =>
          ∑ σ : Equiv.Perm (Fin r.1), (Equiv.Perm.sign σ : ℝ) *
            ∏ t : Fin r.1, Mmat p (α (σ t)) (β t) := by
        ext p; simp [Matrix.det_apply', subA]
      rw [hfn]
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
        (hprod_cd Finset.univ _ fun t _ => hM_cd (α (σ t)) (β t))
    let U : Set ((Fin N → ℝ) × (Fin d → ℝ)) := {p ∈ univ ×ˢ V' | (subA p).det ≠ 0}
    have hUo : IsOpen U :=
      hdet_cd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hV'o) isOpen_compl_singleton
    have hinvA_cd : ∀ s2 s1 : Fin r.1, ContDiffOn ℝ 1 (fun p => (subA p)⁻¹ s2 s1) U := by
      intro s2 s1
      have hadj : ContDiffOn ℝ 1 (fun p => (subA p).adjugate s2 s1) (univ ×ˢ V') := by
        have hfn : (fun p => (subA p).adjugate s2 s1) = fun p =>
            ∑ σ : Equiv.Perm (Fin r.1), (Equiv.Perm.sign σ : ℝ) *
              ∏ t : Fin r.1, if σ t = s1 then (Pi.single s2 (1 : ℝ) : Fin r.1 → ℝ) t
                else Mmat p (α (σ t)) (β t) := by
          ext p
          rw [Matrix.adjugate_apply, Matrix.det_apply']
          simp [Matrix.updateRow_apply, subA]
        rw [hfn]
        refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul
          (hprod_cd Finset.univ _ fun t _ => ?_)
        by_cases hst : σ t = s1
        · simp only [hst, ↓reduceIte]; exact contDiffOn_const
        · simp only [hst, ↓reduceIte]; exact hM_cd (α (σ t)) (β t)
      refine ((ContDiffOn.inv (hdet_cd.mono fun _ hp => hp.1) (fun _ hp => hp.2)).mul
        (hadj.mono fun _ hp => hp.1)).congr fun p _ => by simp [Matrix.inv_def]
    let idx4 : Fin 4 → Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
    let schurEntry : (Fin N → ℝ) × (Fin d → ℝ) → Fin 4 → ℝ := fun p c =>
      let a := (idx4 c).1
      let b := (idx4 c).2
      Mmat p (![i₀, i₁] a) (![j₀, j₁] b) -
        ∑ s1 : Fin r.1, ∑ s2 : Fin r.1,
          Mmat p (![i₀, i₁] a) (β s2) * (subA p)⁻¹ s2 s1 * Mmat p (α s1) (![j₀, j₁] b)
    let dispEntry : (Fin N → ℝ) × (Fin d → ℝ) → (Fin m → ℝ) := fun ⟨v, z⟩ =>
      φ (domFlat z) + (jetFlat m v).1 + (jetFlat m v).2.mulVec (φ (domFlat z)) - (domFlat z).2
    let G : (Fin N → ℝ) × (Fin d → ℝ) → (Fin q → ℝ) := fun p =>
      Fin.addCases (dispEntry p) (schurEntry p)
    have hdisp_cd : ContDiffOn ℝ 1 dispEntry U := by
      have hφ1 : ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin d → ℝ) => φ (domFlat p.2)) U :=
        (hφ.of_le one_le_two).comp (domFlat.contDiff.comp contDiff_snd).contDiffOn
          (fun _ hp => hp.1.2)
      have hb1 : ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin d → ℝ) => (jetFlat m p.1).1) U :=
        contDiffOn_pi.mpr fun i =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
            (Fin.castAdd (m * m) i)).contDiff.comp contDiff_fst).contDiffOn
      have hmv1 : ContDiffOn ℝ 1
          (fun p : (Fin N → ℝ) × (Fin d → ℝ) =>
            (jetFlat m p.1).2.mulVec (φ (domFlat p.2))) U :=
        contDiffOn_pi.mpr fun i => by
          have hs : ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin d → ℝ) =>
              ∑ j : Fin m, p.1 (Fin.natAdd m (finProdFinEquiv (i, j))) * φ (domFlat p.2) j) U :=
            ContDiffOn.sum fun j _ =>
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
                (Fin.natAdd m (finProdFinEquiv (i, j)))).contDiff.comp
                contDiff_fst).contDiffOn).mul
                ((ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin m => ℝ) j).contDiff.comp_contDiffOn hφ1)
          simpa [jetFlat, Matrix.mulVec, dotProduct] using hs
      have hx1 : ContDiffOn ℝ 1 (fun p : (Fin N → ℝ) × (Fin d → ℝ) => (domFlat p.2).2) U :=
        (contDiff_snd.comp (domFlat.contDiff.comp contDiff_snd)).contDiffOn
      exact ((hφ1.add hb1).add hmv1).sub hx1
    have hschur_cd : ContDiffOn ℝ 1 schurEntry U :=
      contDiffOn_pi.mpr fun _ =>
        ((hM_cd _ _).mono fun _ hp => hp.1).sub
          (ContDiffOn.sum fun s1 _ => ContDiffOn.sum fun s2 _ =>
            (((hM_cd _ _).mono fun _ hp => hp.1).mul (hinvA_cd s2 s1)).mul
              ((hM_cd _ _).mono fun _ hp => hp.1))
    have hG_cd : ContDiffOn ℝ 1 G U :=
      contDiffOn_pi.mpr fun t => by
        refine Fin.addCases (fun a => ?_) (fun c => ?_) t
        · simp only [G, Fin.addCases_left]
          exact (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin m => ℝ) a).contDiff.comp_contDiffOn hdisp_cd
        · simp only [G, Fin.addCases_right]
          exact (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 4 => ℝ) c).contDiff.comp_contDiffOn hschur_cd
    have hG_surj : ∀ p ∈ U, G p = 0 →
        Function.Surjective (fun dv : Fin N → ℝ => fderiv ℝ G p (dv, 0)) := by
      rintro ⟨v, z⟩ hpU _ w
      let ξ : Fin m → ℝ := w ∘ Fin.castAdd 4
      let η : Fin 4 → ℝ := w ∘ Fin.natAdd m
      let dM : Matrix (Fin m) (Fin m) ℝ := fun i j =>
        if i = i₀ then (if j = j₀ then η (finProdFinEquiv (m := 2) (n := 2) (0, 0))
          else if j = j₁ then η (finProdFinEquiv (m := 2) (n := 2) (0, 1)) else 0)
        else if i = i₁ then (if j = j₀ then η (finProdFinEquiv (m := 2) (n := 2) (1, 0))
          else if j = j₁ then η (finProdFinEquiv (m := 2) (n := 2) (1, 1)) else 0)
        else 0
      have hdM_α : ∀ (s1 : Fin r.1) (j : Fin m), dM (α s1) j = 0 := fun s1 j => by
        simp [dM, show α s1 ≠ i₀ from fun h => hi₀ ⟨s1, h⟩,
          show α s1 ≠ i₁ from fun h => hi₁ ⟨s1, h⟩]
      have hdM_β : ∀ (i : Fin m) (s2 : Fin r.1), dM i (β s2) = 0 := fun i s2 => by
        simp [dM, show β s2 ≠ j₀ from fun h => hj₀ ⟨s2, h⟩,
          show β s2 ≠ j₁ from fun h => hj₁ ⟨s2, h⟩]
      have hdM_ab : ∀ a b : Fin 2,
          dM (![i₀, i₁] a) (![j₀, j₁] b) = η (finProdFinEquiv (a, b)) := fun a b => by
        fin_cases a <;> fin_cases b <;> simp [dM, hi_ne.symm, hj_ne.symm]
      let J : Matrix (Fin m) (Fin m) ℝ := jacMat φ (domFlat z)
      let dL : Matrix (Fin m) (Fin m) ℝ := dM * J⁻¹
      have hdLJ : dL * J = dM := by
        simp [dL, Matrix.mul_assoc, Matrix.nonsing_inv_mul J (hinv (domFlat z) hpU.1.2)]
      let db : Fin m → ℝ := ξ - dL.mulVec (φ (domFlat z))
      let dv : Fin N → ℝ := (jetFlat m).symm (db, dL)
      refine ⟨dv, ?_⟩
      have hGd : HasFDerivAt G (fderiv ℝ G (v, z)) (v, z) :=
        ((hG_cd.contDiffAt (hUo.mem_nhds hpU)).differentiableAt one_ne_zero).hasFDerivAt
      have hcurve : HasDerivAt (fun t : ℝ => G (v + t • dv, z)) (fderiv ℝ G (v, z) (dv, 0)) 0 := by
        have hv1 : HasDerivAt (fun t : ℝ => v + t • dv) dv 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add v
        have hc : HasDerivAt (fun t : ℝ => (v + t • dv, z)) (dv, 0) 0 := by
          simpa using (hv1.hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) z).hasFDerivAt).hasDerivAt
        have hGd' : HasFDerivAt G (fderiv ℝ G (v, z)) (v + (0 : ℝ) • dv, z) := by
          simpa using hGd
        exact hGd'.comp_hasDerivAt (0 : ℝ) hc
      have hMline : ∀ t : ℝ, Mmat (v + t • dv, z) = Mmat (v, z) + t • dM := fun t => by
        have hjf : (jetFlat m (v + t • dv)).2 = (jetFlat m v).2 + t • dL := by
          simp [map_add, map_smul, dv]
        calc Mmat (v + t • dv, z)
            = (1 + ((jetFlat m v).2 + t • dL)) * J - 1 := by
              change (1 + (jetFlat m (v + t • dv)).2) * J - 1 = _; rw [hjf]
          _ = ((1 + (jetFlat m v).2) * J - 1) + t • (dL * J) := by
              rw [← add_assoc, Matrix.add_mul, Matrix.smul_mul, add_sub_right_comm]
          _ = Mmat (v, z) + t • dM := by rw [hdLJ]
      have hsub_const : ∀ t : ℝ, subA (v + t • dv, z) = subA (v, z) := fun t => by
        ext s1 s2; simp [subA, hMline t, hdM_α s1 (β s2)]
      have hGline : ∀ t : ℝ, G (v + t • dv, z) = G (v, z) + t • w := fun t => by
        ext idx
        refine Fin.addCases (fun a => ?_) (fun c => ?_) idx
        · have hj1 : (jetFlat m (v + t • dv)).1 = (jetFlat m v).1 + t • db := by
            simp [map_add, map_smul, dv]
          have hj2 : (jetFlat m (v + t • dv)).2 = (jetFlat m v).2 + t • dL := by
            simp [map_add, map_smul, dv]
          simp only [G, Fin.addCases_left, dispEntry, hj1, hj2, Matrix.add_mulVec,
            Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, db, ξ]
          dsimp only [Function.comp_apply]
          ring
        · simp only [G, Fin.addCases_right, schurEntry, hsub_const t, hMline t,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hdM_β, hdM_α, mul_zero, add_zero,
            Pi.add_apply, Pi.smul_apply, hdM_ab, idx4, η, Function.comp_apply]
          rw [(finProdFinEquiv (m := 2) (n := 2)).apply_symm_apply]
          ring
      have hcurve2 : HasDerivAt (fun t : ℝ => G (v + t • dv, z)) w 0 := by
        simp_rw [hGline]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (G (v, z))
      exact hcurve.unique hcurve2
    refine MeasureTheory.measure_mono_null ?_
      (param_transversality_null (by omega : d < q) hUo hG_cd hG_surj)
    rintro v ⟨z, hzV', hdisp, hdet, hsch⟩
    refine ⟨z, ⟨⟨mem_univ v, hzV'⟩, hdet⟩, ?_⟩
    ext idx
    refine Fin.addCases (fun _ => by simp [G, dispEntry, hdisp])
      (fun _ => by simp [G, schurEntry, subA, hsch]) idx
  classical
  let piece (r : Fin (m - 1)) (α β : Fin r.1 → Fin m) (i₀ i₁ j₀ j₁ : Fin m) : Set (Fin N → ℝ) :=
    if i₀ ≠ i₁ ∧ i₀ ∉ range α ∧ i₁ ∉ range α ∧ j₀ ≠ j₁ ∧ j₀ ∉ range β ∧ j₁ ∉ range β then
      {v : Fin N → ℝ | ∃ z ∈ V',
        φ (domFlat z) + (jetFlat m v).1 + (jetFlat m v).2.mulVec (φ (domFlat z)) =
          (domFlat z).2 ∧
        ((Mmat (v, z)).submatrix α β).det ≠ 0 ∧
        ∀ a b : Fin 2, Mmat (v, z) (![i₀, i₁] a) (![j₀, j₁] b) =
          ∑ s1 : Fin r.1, ∑ s2 : Fin r.1,
            Mmat (v, z) (![i₀, i₁] a) (β s2) * ((Mmat (v, z)).submatrix α β)⁻¹ s2 s1 *
              Mmat (v, z) (α s1) (![j₀, j₁] b)}
    else ∅
  refine MeasureTheory.measure_mono_null (t :=
    ⋃ (r : Fin (m - 1)) (α : Fin r.1 → Fin m) (β : Fin r.1 → Fin m)
      (i₀ : Fin m) (i₁ : Fin m) (j₀ : Fin m) (j₁ : Fin m), piece r α β i₀ i₁ j₀ j₁) ?_ ?_
  · rintro v ⟨sx, hsxV, hdisp, hrk⟩
    let z : Fin d → ℝ := domFlat.symm sx
    have hz : domFlat z = sx := domFlat.apply_symm_apply sx
    have hzV' : z ∈ V' := by change domFlat z ∈ V; rw [hz]; exact hsxV
    rw [← hz] at hrk hdisp
    obtain ⟨r, α, β, i₀, i₁, j₀, j₁, _, _, hi_ne, hi₀, hi₁, hj_ne, hj₀, hj₁, hdet, hsch⟩ :=
      corank_ge_two_schur hm hrk
    refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨α, mem_iUnion.mpr ⟨β, mem_iUnion.mpr
      ⟨i₀, mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨j₀, mem_iUnion.mpr ⟨j₁, ?_⟩⟩⟩⟩⟩⟩⟩
    dsimp only [piece]
    rw [if_pos ⟨hi_ne, hi₀, hi₁, hj_ne, hj₀, hj₁⟩]
    exact ⟨z, hzV', hdisp, hdet, hsch⟩
  · refine MeasureTheory.measure_iUnion_null fun r =>
      MeasureTheory.measure_iUnion_null fun α =>
      MeasureTheory.measure_iUnion_null fun β =>
      MeasureTheory.measure_iUnion_null fun i₀ =>
      MeasureTheory.measure_iUnion_null fun i₁ =>
      MeasureTheory.measure_iUnion_null fun j₀ =>
      MeasureTheory.measure_iUnion_null fun j₁ => ?_
    dsimp only [piece]
    split_ifs with h
    · exact stratumNull r α β i₀ i₁ j₀ j₁ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    · exact MeasureTheory.measure_empty

private def cEquiv (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] (Fin (2 * n) → ℝ) :=
  let ep : Fin n × Fin 2 ≃ Fin (2 * n) :=
    (Equiv.prodComm (Fin n) (Fin 2)).trans finProdFinEquiv
  { toLinearEquiv :=
      { toFun := fun w t =>
          if (ep.symm t).2 = 0 then (w (ep.symm t).1).re else (w (ep.symm t).1).im
        invFun := fun x k => ⟨x (ep (k, 0)), x (ep (k, 1))⟩
        left_inv := fun w => by ext k; simp
        right_inv := fun x => by
          ext t
          rcases h : ep.symm t with ⟨k, b⟩
          have ht : t = ep (k, b) := by rw [← h, Equiv.apply_symm_apply]
          fin_cases b <;> simp [ht]
        map_add' := fun _ _ => by ext t; by_cases hb : (ep.symm t).2 = 0 <;> simp [hb]
        map_smul' := fun _ _ => by ext t; by_cases hb : (ep.symm t).2 = 0 <;> simp [hb] }
    continuous_toFun := continuous_pi fun t => by
      by_cases hb : (ep.symm t).2 = 0
      · simp only [hb, ↓reduceIte]; exact Complex.continuous_re.comp (continuous_apply _)
      · simp only [hb, ↓reduceIte]; exact Complex.continuous_im.comp (continuous_apply _)
    continuous_invFun := continuous_pi fun k => by
      have heq : (fun x : Fin (2 * n) → ℝ => (⟨x (ep (k, 0)), x (ep (k, 1))⟩ : ℂ)) =
          fun x => (x (ep (k, 0)) : ℂ) + (x (ep (k, 1)) : ℂ) * Complex.I := by
        ext x; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp (continuous_apply _)).add
        ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const) }

private lemma cp_isCompact (n : ℕ) : IsCompact (univ : Set (CP n)) := by
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  have hne : ∀ z : S, z.1 ≠ 0 := by
    rintro ⟨z, hz⟩ h0
    dsimp only at h0
    have h1 : ‖z‖ = 1 := by simpa [S] using hz
    rw [h0, norm_zero] at h1; exact zero_ne_one h1
  let f : S → CP n := fun z => Quotient.mk (cpSetoid n) ⟨z.1, hne z⟩
  have hf_cont : Continuous f :=
    continuous_quot_mk.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hf_surj : range f = univ := eq_univ_of_forall fun p =>
    Quotient.inductionOn p fun z => by
      have hzn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
      let c : ℂ := ((‖z.1‖ : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hzn
      have huS : c⁻¹ • z.1 ∈ S := by
        simp [S, norm_smul, c, inv_mul_cancel₀ hzn]
      exact ⟨⟨c⁻¹ • z.1, huS⟩, Quotient.sound ⟨c⁻¹, inv_ne_zero hc, rfl⟩⟩
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  rw [← hf_surj]
  exact isCompact_range hf_cont

private def cpNormSq {n : ℕ} (z : Fin (n + 1) → ℂ) : ℝ :=
  ∑ a : Fin (n + 1), ‖z a‖ ^ 2

private lemma cpNormSq_pos {n : ℕ} (z : CPNonzero n) : 0 < cpNormSq z.1 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp z.2
  exact Finset.sum_pos' (fun b _ => sq_nonneg ‖z.1 b‖)
    ⟨a, Finset.mem_univ a, sq_pos_of_pos (norm_pos_iff.mpr ha)⟩

private def cpProj (n : ℕ) (p : CP n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Quotient.liftOn p
    (fun z a b => z.1 a * starRingEnd ℂ (z.1 b) / (cpNormSq z.1 : ℂ))
    (fun z₁ z₂ ⟨c, hc, h⟩ => by
      have hsq : cpNormSq z₁.1 = ‖c‖ ^ 2 * cpNormSq z₂.1 := by
        simp only [cpNormSq, h, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      have hcc : c * starRingEnd ℂ c = (‖c‖ ^ 2 : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj c
      have hcn : (‖c‖ ^ 2 : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
      ext a b
      rw [hsq, Complex.ofReal_mul]
      simp only [h, Pi.smul_apply, smul_eq_mul, map_mul]
      calc c * z₂.1 a * (starRingEnd ℂ c * starRingEnd ℂ (z₂.1 b)) /
            ((↑(‖c‖ ^ 2) : ℂ) * ↑(cpNormSq z₂.1))
          = (c * starRingEnd ℂ c) * (z₂.1 a * starRingEnd ℂ (z₂.1 b)) /
            ((↑(‖c‖ ^ 2) : ℂ) * ↑(cpNormSq z₂.1)) := by ring
        _ = z₂.1 a * starRingEnd ℂ (z₂.1 b) / ↑(cpNormSq z₂.1) := by
            push_cast at hcn ⊢; rw [hcc, mul_div_mul_left _ _ hcn])

private lemma cpProj_continuous (n : ℕ) : Continuous (cpProj n) := by
  refine continuous_quot_lift _ (continuous_pi fun a => continuous_pi fun b => ?_)
  have hnum : Continuous (fun z : CPNonzero n => z.1 a * starRingEnd ℂ (z.1 b)) :=
    ((continuous_apply a).comp continuous_subtype_val).mul
      (Complex.continuous_conj.comp ((continuous_apply b).comp continuous_subtype_val))
  have hden : Continuous (fun z : CPNonzero n => (cpNormSq z.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun d _ =>
      ((continuous_apply d).comp continuous_subtype_val).norm.pow 2)
  exact hnum.div hden fun z => Complex.ofReal_ne_zero.mpr (cpNormSq_pos z).ne'

private lemma cpProj_injective (n : ℕ) : Function.Injective (cpProj n) := by
  intro p₁ p₂ h
  refine Quotient.inductionOn₂ p₁ p₂ (fun z₁ z₂ h => ?_) h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp z₂.2
  have hbb : z₁.1 b * starRingEnd ℂ (z₁.1 b) / (cpNormSq z₁.1 : ℂ) =
      z₂.1 b * starRingEnd ℂ (z₂.1 b) / (cpNormSq z₂.1 : ℂ) :=
    congrFun (congrFun h b) b
  have hconj_ne : ∀ {u : ℂ}, u ≠ 0 → starRingEnd ℂ u ≠ 0 :=
    fun hu h0 => hu ((starRingEnd ℂ).injective (h0.trans (map_zero _).symm))
  have hz₁b : z₁.1 b ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_div] at hbb
    exact div_ne_zero (mul_ne_zero hb (hconj_ne hb))
      (Complex.ofReal_ne_zero.mpr (cpNormSq_pos z₂).ne') hbb.symm
  have hs1 : (cpNormSq z₁.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cpNormSq_pos z₁).ne'
  have hs2 : (cpNormSq z₂.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cpNormSq_pos z₂).ne'
  have hcb1 : starRingEnd ℂ (z₁.1 b) ≠ 0 := hconj_ne hz₁b
  let c : ℂ := ((cpNormSq z₁.1 : ℂ) / (cpNormSq z₂.1 : ℂ)) *
    (starRingEnd ℂ (z₂.1 b) / starRingEnd ℂ (z₁.1 b))
  refine Quotient.sound ⟨c,
    mul_ne_zero (div_ne_zero hs1 hs2) (div_ne_zero (hconj_ne hb) hcb1), ?_⟩
  ext a
  have hab : z₁.1 a * starRingEnd ℂ (z₁.1 b) / (cpNormSq z₁.1 : ℂ) =
      z₂.1 a * starRingEnd ℂ (z₂.1 b) / (cpNormSq z₂.1 : ℂ) :=
    congrFun (congrFun h a) b
  simp only [Pi.smul_apply, smul_eq_mul, c]
  field_simp [hs1, hs2, hcb1] at hab ⊢
  linear_combination hab

private lemma cp_isClosed_of_isCompact {n : ℕ} {K : Set (CP n)} (hK : IsCompact K) :
    IsClosed K := by
  rw [(preimage_image_eq K (cpProj_injective n)).symm]
  exact (hK.image (cpProj_continuous n)).isClosed.preimage (cpProj_continuous n)

private lemma mem_cpChartDom_mk {n : ℕ} {j : Fin (n + 1)} {z : CPNonzero n} :
    Quotient.mk (cpSetoid n) z ∈ cpChartDom n j ↔ z.1 j ≠ 0 :=
  ⟨fun h => h z rfl, fun hnz _ hz' => by
    obtain ⟨c, hc, heq⟩ := Quotient.exact hz'
    rw [heq]; exact mul_ne_zero hc hnz⟩

private lemma cpChartDom_isOpen (n : ℕ) (j : Fin (n + 1)) : IsOpen (cpChartDom n j) := by
  change IsOpen (Quotient.mk (cpSetoid n) ⁻¹' cpChartDom n j)
  have heq : Quotient.mk (cpSetoid n) ⁻¹' cpChartDom n j =
      (fun z : CPNonzero n => z.1 j) ⁻¹' {0}ᶜ := by ext z; exact mem_cpChartDom_mk
  rw [heq]
  exact isOpen_compl_singleton.preimage ((continuous_apply j).comp continuous_subtype_val)

private lemma cpChartInv_mem (n : ℕ) (j : Fin (n + 1)) (w : Fin n → ℂ) :
    cpChartInv n j w ∈ cpChartDom n j := by
  rw [cpChartInv, mem_cpChartDom_mk]; simp

private lemma cpChart_inv (n : ℕ) (j : Fin (n + 1)) (w : Fin n → ℂ) :
    cpChart n j (cpChartInv n j w) = w := by
  ext k
  change (j.insertNth (α := fun _ => ℂ) (1 : ℂ) w) (j.succAbove k) /
    (j.insertNth (α := fun _ => ℂ) (1 : ℂ) w) j = w k
  simp

private lemma cpChartInv_chart (n : ℕ) (j : Fin (n + 1)) {p : CP n} (hp : p ∈ cpChartDom n j) :
    cpChartInv n j (cpChart n j p) = p := by
  refine Quotient.inductionOn p (fun z hz => ?_) hp
  have hzj : z.1 j ≠ 0 := mem_cpChartDom_mk.mp hz
  refine Quotient.sound ⟨(z.1 j)⁻¹, inv_ne_zero hzj, ?_⟩
  ext a
  by_cases haj : a = j
  · subst haj; simp [inv_mul_cancel₀ hzj]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq haj
    change (j.insertNth (α := fun _ => ℂ) (1 : ℂ)
      (fun k => z.1 (j.succAbove k) / z.1 j)) (j.succAbove k) =
      (z.1 j)⁻¹ * z.1 (j.succAbove k)
    simp [div_eq_inv_mul]

private lemma cpChartInv_continuous (n : ℕ) (j : Fin (n + 1)) : Continuous (cpChartInv n j) := by
  refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun a => ?_) _)
  by_cases haj : a = j
  · subst haj; simpa using (continuous_const : Continuous fun _ : Fin n → ℂ => (1 : ℂ))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq haj
    simpa using (continuous_apply k : Continuous fun w : Fin n → ℂ => w k)

private lemma cpChart_continuousOn (n : ℕ) (j : Fin (n + 1)) :
    ContinuousOn (cpChart n j) (cpChartDom n j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let U : Set (CPNonzero n) := Quotient.mk (cpSetoid n) ⁻¹' cpChartDom n j
  have hquot : Topology.IsQuotientMap
      (fun z : U => (⟨Quotient.mk (cpSetoid n) z.1, z.2⟩ : cpChartDom n j)) :=
    Topology.IsQuotientMap.restrictPreimage_isOpen isQuotientMap_quot_mk (cpChartDom_isOpen n j)
  rw [hquot.continuous_iff]
  refine continuous_pi fun k => ?_
  have hnum : Continuous (fun z : U => z.1.1 (j.succAbove k)) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hden : Continuous (fun z : U => z.1.1 j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact hnum.div hden fun z => mem_cpChartDom_mk.mp z.2

private lemma cpChartInv_isOpenMap (n : ℕ) (j : Fin (n + 1)) : IsOpenMap (cpChartInv n j) := by
  intro V hVo
  have heq : cpChartInv n j '' V = cpChartDom n j ∩ cpChart n j ⁻¹' V := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨cpChartInv_mem n j w, by simpa [cpChart_inv] using hw⟩
    · exact fun ⟨hp, hcp⟩ => ⟨cpChart n j p, hcp, cpChartInv_chart n j hp⟩
  rw [heq]
  exact (cpChart_continuousOn n j).isOpen_inter_preimage (cpChartDom_isOpen n j) hVo

private lemma cpTransition_contDiffAt (n : ℕ) (i j : Fin (n + 1)) {w : Fin n → ℂ}
    (hw : cpChartInv n i w ∈ cpChartDom n j) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w' => cpChart n j (cpChartInv n i w')) w := by
  have hins_cd : ∀ a : Fin (n + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun w' : Fin n → ℂ => (i.insertNth (α := fun _ => ℂ) (1 : ℂ) w') a) :=
    fun a => by
      by_cases hai : a = i
      · rw [hai]; simp only [Fin.insertNth_apply_same]; exact contDiff_const
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hai
        simp only [Fin.insertNth_apply_succAbove]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).contDiff
  refine contDiffAt_pi.mpr fun k => ?_
  change ContDiffAt ℝ (⊤ : ℕ∞)
    (fun w' : Fin n → ℂ => (i.insertNth (α := fun _ => ℂ) (1 : ℂ) w') (j.succAbove k) /
      (i.insertNth (α := fun _ => ℂ) (1 : ℂ) w') j) w
  have hm := (hins_cd (j.succAbove k)).contDiffAt (x := w)
  have hi := ((hins_cd j).contDiffAt (x := w)).inv (mem_cpChartDom_mk.mp hw)
  exact (hm.mul hi).congr_of_eventuallyEq (Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)

private lemma cp_covered_by_unit_balls (n : ℕ) (p : CP n) :
    ∃ i : Fin (n + 1), p ∈ cpChartDom n i ∧ ‖cpChart n i p‖ ≤ 1 := by
  refine Quotient.inductionOn p fun z => ?_
  obtain ⟨i, _, himax⟩ := Finset.univ.exists_max_image (fun a : Fin (n + 1) => ‖z.1 a‖)
    Finset.univ_nonempty
  have hzi : 0 < ‖z.1 i‖ := by
    obtain ⟨b, hb⟩ := Function.ne_iff.mp z.2
    exact lt_of_lt_of_le (norm_pos_iff.mpr hb) (himax b (Finset.mem_univ b))
  refine ⟨i, mem_cpChartDom_mk.mpr (norm_pos_iff.mp hzi),
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_⟩
  change ‖z.1 (i.succAbove k) / z.1 i‖ ≤ 1
  rw [norm_div, div_le_one hzi]
  exact himax (i.succAbove k) (Finset.mem_univ _)

private lemma diffeo_jac_isUnit {n k : ℕ} (Φ : SmoothDiffFamily n k) (i : Fin (n + 1))
    {s : Fin k → ℝ} {w : Fin n → ℂ}
    (hw : (Φ.fam s).toFun (cpChartInv n i w) ∈ cpChartDom n i) :
    IsUnit (jacMat (fun sx : (Fin k → ℝ) × (Fin (2 * n) → ℝ) =>
      cEquiv n (localCoordRep (fun s' => (Φ.fam s').toFun) i i
        (sx.1, (cEquiv n).symm sx.2))) (s, cEquiv n w)).det := by
  let φ := Φ.fam s
  let f : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) := fun x =>
    cEquiv n (cpChart n i (φ.toFun (cpChartInv n i ((cEquiv n).symm x))))
  let g : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) := fun y =>
    cEquiv n (cpChart n i (φ.invFun (cpChartInv n i ((cEquiv n).symm y))))
  set x₀ : Fin (2 * n) → ℝ := cEquiv n w
  have hx₀ : (cEquiv n).symm x₀ = w := (cEquiv n).symm_apply_apply w
  have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x₀ := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w' => cpChart n i (φ.toFun (cpChartInv n i w')))
        ((cEquiv n).symm x₀) := by rw [hx₀]; exact φ.smooth_toFun.2 i i w hw
    exact (cEquiv n).contDiff.contDiffAt.comp x₀ (h1.comp x₀ (cEquiv n).symm.contDiff.contDiffAt)
  set w₁ : Fin n → ℂ := cpChart n i (φ.toFun (cpChartInv n i w))
  have hgw₁ : φ.invFun (cpChartInv n i w₁) ∈ cpChartDom n i := by
    rw [cpChartInv_chart n i hw, φ.left_inv]; exact cpChartInv_mem n i w
  have hfx₀ : f x₀ = cEquiv n w₁ := by simp [f, hx₀, w₁]
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g (f x₀) := by
    rw [hfx₀]
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y' => cpChart n i (φ.invFun (cpChartInv n i y')))
        ((cEquiv n).symm (cEquiv n w₁)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact φ.smooth_invFun.2 i i w₁ hgw₁
    exact (cEquiv n).contDiff.contDiffAt.comp (cEquiv n w₁)
      (h1.comp (cEquiv n w₁) (cEquiv n).symm.contDiff.contDiffAt)
  have hgf_ev : g ∘ f =ᶠ[𝓝 x₀] id := by
    have hopen : IsOpen ((fun x => φ.toFun (cpChartInv n i ((cEquiv n).symm x))) ⁻¹'
        cpChartDom n i) :=
      (cpChartDom_isOpen n i).preimage
        (φ.smooth_toFun.1.comp ((cpChartInv_continuous n i).comp (cEquiv n).symm.continuous))
    filter_upwards [hopen.mem_nhds (by simpa [hx₀] using hw)] with x hx
    simp only [Function.comp_apply, f, g, ContinuousLinearEquiv.symm_apply_apply, id_eq]
    rw [cpChartInv_chart n i hx, φ.left_inv, cpChart_inv,
      ContinuousLinearEquiv.apply_symm_apply]
  have hcomp : (fderiv ℝ g (f x₀)).comp (fderiv ℝ f x₀) = ContinuousLinearMap.id ℝ _ :=
    (((hg_cd.differentiableAt (by simp)).hasFDerivAt.comp x₀
      (hf_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hgf_ev.symm).unique
      (hasFDerivAt_id x₀)
  let F : (Fin k → ℝ) × (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) := fun sx =>
    cEquiv n (localCoordRep (fun s' => (Φ.fam s').toFun) i i (sx.1, (cEquiv n).symm sx.2))
  have hF_cd : ContDiffAt ℝ (⊤ : ℕ∞) F (s, x₀) := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (localCoordRep (fun s' => (Φ.fam s').toFun) i i)
        (s, (cEquiv n).symm x₀) := by rw [hx₀]; exact Φ.smooth_toFun.2 i i s w hw
    have harg : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun sx : (Fin k → ℝ) × (Fin (2 * n) → ℝ) => (sx.1, (cEquiv n).symm sx.2)) (s, x₀) :=
      contDiffAt_fst.prodMk ((cEquiv n).symm.contDiff.contDiffAt.comp (s, x₀) contDiffAt_snd)
    exact (cEquiv n).contDiff.contDiffAt.comp (s, x₀)
      (ContDiffAt.comp (g := localCoordRep (fun s' => (Φ.fam s').toFun) i i) (s, x₀) h1 harg)
  have hJeq : ∀ v : Fin (2 * n) → ℝ, (jacMat F (s, x₀)).mulVec v = fderiv ℝ f x₀ v := fun v => by
    have hfd_f : fderiv ℝ f x₀ =
        (fderiv ℝ F (s, x₀)).comp (ContinuousLinearMap.inr ℝ _ _) :=
      (((hF_cd.differentiableAt (by simp)).hasFDerivAt.comp x₀
        ((hasFDerivAt_const s x₀).prodMk (hasFDerivAt_id x₀)))).fderiv
    have hv : v = ∑ b : Fin (2 * n), v b • Pi.single b (1 : ℝ) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    have hfv : fderiv ℝ f x₀ v =
        ∑ b : Fin (2 * n), v b • fderiv ℝ F (s, x₀) (0, Pi.single b 1) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, hfd_f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    ext a
    rw [hfv]
    simp [Finset.sum_apply, jacMat, Matrix.mulVec, dotProduct, mul_comm]
  have hinj : Function.Injective (jacMat F (s, x₀)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    change (jacMat F (s, x₀)).mulVec v = 0 at hv
    rw [hJeq] at hv
    have h0 := congrArg (fderiv ℝ g (f x₀)) hv
    rwa [map_zero, ← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply] at h0
  have hsurj : Function.Surjective (jacMat F (s, x₀)).mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  choose Bcol hBcol using fun q : Fin (2 * n) => hsurj (Pi.single q 1)
  let B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.of fun p q => Bcol q p
  have hAB : jacMat F (s, x₀) * B = 1 := by
    ext p q
    simpa [B, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hBcol q) p
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  have hd := congrArg Matrix.det hAB
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

private def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 4
  rOut := 9
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cpBump (n : ℕ) (w : Fin n → ℂ) : ℝ :=
  bump1D ((∑ k : Fin n, ((w k).re ^ 2 + (w k).im ^ 2)) / ((n : ℝ) + 1))

private lemma cpBump_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cpBump n) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : Fin n → ℂ => (∑ k : Fin n, ((w k).re ^ 2 + (w k).im ^ 2)) / ((n : ℝ) + 1)) := by
    refine (ContDiff.sum fun k _ => ?_).div_const _
    have hk : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin n → ℂ => w k) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).contDiff
    exact ((Complex.reCLM.contDiff.comp hk).pow 2).add ((Complex.imCLM.contDiff.comp hk).pow 2)
  exact bump1D.contDiff.comp hsq

private lemma cpBump_one {n : ℕ} {w : Fin n → ℂ} (hw : ‖w‖ ≤ 2) : cpBump n w = 1 := by
  apply bump1D.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))]
  change _ ≤ (4 : ℝ)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hterm : ∀ k : Fin n, (w k).re ^ 2 + (w k).im ^ 2 ≤ 4 := fun k => by
    have hwk : ‖w k‖ ≤ 2 := (norm_le_pi_norm w k).trans hw
    have hns : (w k).re ^ 2 + (w k).im ^ 2 = ‖w k‖ ^ 2 := by
      have h1 := Complex.normSq_eq_norm_sq (w k)
      simp only [Complex.normSq_apply, sq] at h1 ⊢; linarith
    rw [hns]; nlinarith [norm_nonneg (w k)]
  calc ∑ k : Fin n, ((w k).re ^ 2 + (w k).im ^ 2)
      ≤ ∑ _k : Fin n, (4 : ℝ) := Finset.sum_le_sum fun k _ => hterm k
    _ = 4 * (n : ℝ) := by simp [mul_comm]
    _ ≤ 4 * ((n : ℝ) + 1) := by linarith

private lemma cpBump_zero {n : ℕ} {w : Fin n → ℂ} (hw : 3 * ((n : ℝ) + 1) ≤ ‖w‖) :
    cpBump n w = 0 := by
  apply bump1D.zero_of_le_dist
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))]
  change (9 : ℝ) ≤ _
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hw0 : ‖w‖ = 0 := by simp [Subsingleton.elim w 0]
    linarith
  obtain ⟨k₀, _, hkmax⟩ := Finset.univ.exists_max_image (fun k : Fin n => ‖w k‖)
    ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  have hle : 3 * ((n : ℝ) + 1) ≤ ‖w k₀‖ := hw.trans
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (w k₀))).mpr fun k => hkmax k (Finset.mem_univ k))
  have hsq : 9 * ((n : ℝ) + 1) ^ 2 ≤ (w k₀).re ^ 2 + (w k₀).im ^ 2 := by
    have hns : (w k₀).re ^ 2 + (w k₀).im ^ 2 = ‖w k₀‖ ^ 2 := by
      have h1 := Complex.normSq_eq_norm_sq (w k₀)
      simp only [Complex.normSq_apply, sq] at h1 ⊢; linarith
    rw [hns]; nlinarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hsum : (w k₀).re ^ 2 + (w k₀).im ^ 2 ≤ ∑ k : Fin n, ((w k).re ^ 2 + (w k).im ^ 2) :=
    Finset.single_le_sum (f := fun k : Fin n => (w k).re ^ 2 + (w k).im ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ k₀)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

private def jetPerturb (n : ℕ) (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ) (w : Fin n → ℂ) :
    Fin n → ℂ :=
  let bL := jetFlat (2 * n) v
  cpBump n w • (cEquiv n).symm (bL.1 + bL.2.mulVec (cEquiv n w))

private def jetMap (n : ℕ) (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ) (w : Fin n → ℂ) :
    Fin n → ℂ :=
  w + jetPerturb n v w

private lemma jetPerturb_contDiff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun vw : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × (Fin n → ℂ) =>
        jetPerturb n vw.1 vw.2) := by
  have hb : ContDiff ℝ (⊤ : ℕ∞)
      (fun vw : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × (Fin n → ℂ) =>
        (jetFlat (2 * n) vw.1).1) :=
    contDiff_pi.mpr fun a =>
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (2 * n + 2 * n * (2 * n)) => ℝ)
        (Fin.castAdd (2 * n * (2 * n)) a)).contDiff.comp contDiff_fst
  have hxw : ContDiff ℝ (⊤ : ℕ∞)
      (fun vw : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × (Fin n → ℂ) => cEquiv n vw.2) :=
    (cEquiv n).contDiff.comp contDiff_snd
  have hmv : ContDiff ℝ (⊤ : ℕ∞)
      (fun vw : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × (Fin n → ℂ) =>
        (jetFlat (2 * n) vw.1).2.mulVec (cEquiv n vw.2)) :=
    contDiff_pi.mpr fun a => by
      have hs : ContDiff ℝ (⊤ : ℕ∞)
          (fun vw : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × (Fin n → ℂ) =>
            ∑ b : Fin (2 * n), vw.1 (Fin.natAdd (2 * n) (finProdFinEquiv (a, b))) *
              cEquiv n vw.2 b) :=
        ContDiff.sum fun b _ =>
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (2 * n + 2 * n * (2 * n)) => ℝ)
            (Fin.natAdd (2 * n) (finProdFinEquiv (a, b)))).contDiff.comp contDiff_fst).mul
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin (2 * n) => ℝ) b).contDiff.comp hxw)
      simpa [jetFlat, Matrix.mulVec, dotProduct] using hs
  exact ((cpBump_contDiff n).comp contDiff_snd).smul
    ((cEquiv n).symm.contDiff.comp (hb.add hmv))

private lemma jetPerturb_fderiv_bound (n : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ v : Fin (2 * n + 2 * n * (2 * n)) → ℝ, ‖v‖ < δ₀ →
        ∀ w : Fin n → ℂ, ‖fderiv ℝ (jetPerturb n v) w‖ ≤ (1 / 2 : ℝ) := by
  set R : ℝ := 3 * ((n : ℝ) + 1) + 1
  have hR : 0 < R := by positivity
  let linPart : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    fun v => (cEquiv n).symm.toContinuousLinearMap.comp
      ((Matrix.toLin' (jetFlat (2 * n) v).2).toContinuousLinearMap.comp
        (cEquiv n).toContinuousLinearMap)
  let linLM : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) →ₗ[ℝ] ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :=
    { toFun := linPart
      map_add' := fun _ _ => ContinuousLinearMap.ext fun w => by simp [linPart, map_add]
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun w => by simp [linPart, map_smul] }
  let linCLM : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :=
    linLM.toContinuousLinearMap
  let cstLM : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun v => (cEquiv n).symm (jetFlat (2 * n) v).1
      map_add' := fun _ _ => by simp [map_add]
      map_smul' := fun _ _ => by simp [map_smul] }
  let cstCLM : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) →L[ℝ] (Fin n → ℂ) :=
    cstLM.toContinuousLinearMap
  have hjp_eq : ∀ v w, jetPerturb n v w = cpBump n w • (cstCLM v + linCLM v w) := fun v w => by
    simp [jetPerturb, cstCLM, cstLM, linCLM, linLM, linPart, Matrix.toLin'_apply]
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : Fin n → ℂ) R).exists_bound_of_continuousOn
    (((cpBump_contDiff n).continuous_fderiv (by simp)).norm).continuousOn
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Fin n → ℂ) R).exists_bound_of_continuousOn
    (cpBump_contDiff n).continuous.norm.continuousOn
  set M1 : ℝ := (max Cb 0 * (1 + R) + max C0 0) * (‖cstCLM‖ + ‖linCLM‖ + 1) + 1
  have hM1 : 0 < M1 := by positivity
  refine ⟨1 / (2 * M1), by positivity, fun v hv w => ?_⟩
  by_cases hwR : ‖w‖ ≤ R
  · have hw_cb : w ∈ Metric.closedBall (0 : Fin n → ℂ) R := by simpa using hwR
    have hfd : HasFDerivAt (jetPerturb n v)
        ((fderiv ℝ (cpBump n) w).smulRight (cstCLM v + linCLM v w) +
          cpBump n w • linCLM v) w := by
      have h1 := ((cpBump_contDiff n).differentiable (by simp) w).hasFDerivAt
      have h2 : HasFDerivAt (fun u => cstCLM v + linCLM v u) (linCLM v) w := by
        simpa using (linCLM v).hasFDerivAt.const_add (cstCLM v)
      exact ((h1.smul h2).congr_fderiv (add_comm _ _)).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hjp_eq v u).symm)
    rw [hfd.fderiv]
    have hfb : ‖fderiv ℝ (cpBump n) w‖ ≤ max Cb 0 :=
      (le_trans (le_abs_self _) (hCb w hw_cb)).trans (le_max_left Cb 0)
    have hf0 : ‖cpBump n w‖ ≤ max C0 0 :=
      (le_trans (le_abs_self _) (hC0 w hw_cb)).trans (le_max_left C0 0)
    have hval : ‖cstCLM v + linCLM v w‖ ≤ (1 + R) * (‖cstCLM‖ + ‖linCLM‖) * ‖v‖ := by
      have hc1 : ‖cstCLM v‖ ≤ ‖cstCLM‖ * ‖v‖ := cstCLM.le_opNorm v
      have hc2 : ‖linCLM v w‖ ≤ ‖linCLM‖ * ‖v‖ * R :=
        ((linCLM v).le_opNorm w).trans
          (mul_le_mul (linCLM.le_opNorm v) hwR (norm_nonneg w) (by positivity))
      have hsum := (norm_add_le (cstCLM v) (linCLM v w)).trans (add_le_add hc1 hc2)
      have hd : 0 ≤ (R * ‖cstCLM‖ + ‖linCLM‖) * ‖v‖ := by positivity
      linarith
    have hsm : ‖(fderiv ℝ (cpBump n) w).smulRight (cstCLM v + linCLM v w)‖ ≤
        max Cb 0 * ((1 + R) * (‖cstCLM‖ + ‖linCLM‖) * ‖v‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖fderiv ℝ (cpBump n) w u‖ * ‖cstCLM v + linCLM v w‖
          ≤ (‖fderiv ℝ (cpBump n) w‖ * ‖u‖) * ‖cstCLM v + linCLM v w‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (cpBump n) w).le_opNorm u) (norm_nonneg _)
        _ = ‖fderiv ℝ (cpBump n) w‖ * ‖cstCLM v + linCLM v w‖ * ‖u‖ := by ring
        _ ≤ max Cb 0 * ((1 + R) * (‖cstCLM‖ + ‖linCLM‖) * ‖v‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hfb hval (norm_nonneg _) (le_max_right Cb 0)) (norm_nonneg u)
    have htm2 : ‖cpBump n w • linCLM v‖ ≤ max C0 0 * (‖linCLM‖ * ‖v‖) := by
      rw [norm_smul]
      exact mul_le_mul hf0 (linCLM.le_opNorm v) (norm_nonneg _) (le_max_right C0 0)
    have htot := (norm_add_le _ _).trans (add_le_add hsm htm2)
    have hle1 : max Cb 0 * ((1 + R) * (‖cstCLM‖ + ‖linCLM‖) * ‖v‖) +
        max C0 0 * (‖linCLM‖ * ‖v‖) ≤ M1 * ‖v‖ := by
      have hd1 : max C0 0 * (‖linCLM‖ * ‖v‖) ≤ max C0 0 * ((‖cstCLM‖ + ‖linCLM‖ + 1) * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg cstCLM]) (norm_nonneg v))
          (le_max_right C0 0)
      have hd2 : max Cb 0 * ((1 + R) * (‖cstCLM‖ + ‖linCLM‖) * ‖v‖) ≤
          max Cb 0 * ((1 + R) * (‖cstCLM‖ + ‖linCLM‖ + 1) * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (norm_nonneg v))
          (le_max_right Cb 0)
      have hd3 : 0 ≤ ‖v‖ := norm_nonneg v
      dsimp [M1]; linarith
    have hle2 : M1 * ‖v‖ ≤ 1 / 2 := by
      have heq : M1 * (1 / (2 * M1)) = 1 / 2 := by field_simp
      nlinarith
    exact (htot.trans hle1).trans hle2
  · have hgt : 3 * ((n : ℝ) + 1) < ‖w‖ := by dsimp [R] at hwR; linarith
    have hev : jetPerturb n v =ᶠ[𝓝 w] fun _ => (0 : Fin n → ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with u hu
      simp [jetPerturb, cpBump_zero (le_of_lt hu)]
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    norm_num

private lemma clm_id_add_equiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hA : ‖A‖ ≤ (1 / 2 : ℝ)) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + A := by
  let u : Units (E →L[ℝ] E) := Units.oneSub (-A) (by rw [norm_neg]; linarith)
  have hu : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + A := by
    change (1 : E →L[ℝ] E) - (-A) = ContinuousLinearMap.id ℝ E + A
    rw [sub_neg_eq_add]; rfl
  exact ⟨ContinuousLinearEquiv.equivOfInverse (u : E →L[ℝ] E) (↑u⁻¹ : E →L[ℝ] E)
    (fun x => congrArg (fun T : E →L[ℝ] E => T x) u.inv_mul)
    (fun x => congrArg (fun T : E →L[ℝ] E => T x) u.mul_inv), hu⟩

private lemma jetMap_bijective {n : ℕ} {v : Fin (2 * n + 2 * n * (2 * n)) → ℝ}
    (hbd : ∀ w : Fin n → ℂ, ‖fderiv ℝ (jetPerturb n v) w‖ ≤ (1 / 2 : ℝ)) :
    Function.Bijective (jetMap n v) := by
  have hdiff : Differentiable ℝ (jetPerturb n v) := fun w =>
    ((jetPerturb_contDiff n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w
  have hlip : LipschitzWith ⟨1 / 2, by norm_num⟩ (jetPerturb n v) :=
    lipschitzWith_of_nnnorm_fderiv_le hdiff fun w => hbd w
  refine ⟨fun w₁ w₂ heq => ?_, fun y => ?_⟩
  · have hsub : w₁ - w₂ = jetPerturb n v w₂ - jetPerturb n v w₁ := by
      dsimp [jetMap] at heq
      calc w₁ - w₂ = (w₁ + jetPerturb n v w₁) - (w₂ + jetPerturb n v w₁) := by abel
        _ = (w₂ + jetPerturb n v w₂) - (w₂ + jetPerturb n v w₁) := by rw [heq]
        _ = jetPerturb n v w₂ - jetPerturb n v w₁ := by abel
    have hn : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
      calc ‖w₁ - w₂‖ = dist (jetPerturb n v w₂) (jetPerturb n v w₁) := by rw [hsub, dist_eq_norm]
        _ ≤ (1 / 2 : ℝ) * dist w₂ w₁ := hlip.dist_le_mul w₂ w₁
        _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by rw [dist_comm, dist_eq_norm]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (w₁ - w₂)]))
  · let T : (Fin n → ℂ) → (Fin n → ℂ) := fun w => y - jetPerturb n v w
    have hT : ContractingWith ⟨1 / 2, by norm_num⟩ T :=
      ⟨by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num), fun w₁ w₂ => by
        have hd : edist (T w₁) (T w₂) = edist (jetPerturb n v w₁) (jetPerturb n v w₂) := by
          simp only [T, edist_dist, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
        rw [hd]; exact hlip.edist_le_mul w₁ w₂⟩
    refine ⟨hT.fixedPoint T, ?_⟩
    have hfp : y - jetPerturb n v (hT.fixedPoint T) = hT.fixedPoint T := hT.fixedPoint_isFixedPt
    dsimp [jetMap]
    calc hT.fixedPoint T + jetPerturb n v (hT.fixedPoint T)
        = (y - jetPerturb n v (hT.fixedPoint T)) + jetPerturb n v (hT.fixedPoint T) := by
          nth_rw 1 [← hfp]
      _ = y := sub_add_cancel _ _

open Classical in
private def jetMapInv (n : ℕ) (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ) (y : Fin n → ℂ) :
    Fin n → ℂ :=
  if h : Function.Bijective (jetMap n v) then (Equiv.ofBijective (jetMap n v) h).symm y else y

private lemma jetMapInv_props (n : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      (∀ v, ‖v‖ < δ₀ → Function.LeftInverse (jetMapInv n v) (jetMap n v)) ∧
      (∀ v, ‖v‖ < δ₀ → Function.RightInverse (jetMapInv n v) (jetMap n v)) ∧
      (∀ v, ‖v‖ < δ₀ → ∀ w, 3 * ((n : ℝ) + 1) ≤ ‖w‖ →
        jetMap n v w = w ∧ jetMapInv n v w = w) ∧
      (∀ v, ‖v‖ < δ₀ → ∀ w, ‖w‖ ≤ 2 →
        jetMap n v w =
          w + (cEquiv n).symm ((jetFlat (2 * n) v).1 +
            (jetFlat (2 * n) v).2.mulVec (cEquiv n w))) ∧
      (∀ w, jetMap n 0 w = w ∧ jetMapInv n 0 w = w) ∧
      (∀ v, ‖v‖ < δ₀ → ∀ y,
        ContDiffAt ℝ (⊤ : ℕ∞) (fun vy => jetMapInv n vy.1 vy.2) (v, y)) := by
  obtain ⟨δ₀, hδ₀, hbd⟩ := jetPerturb_fderiv_bound n
  have hbij : ∀ v, ‖v‖ < δ₀ → Function.Bijective (jetMap n v) :=
    fun v hv => jetMap_bijective (hbd v hv)
  have hlinv : ∀ v, ‖v‖ < δ₀ → Function.LeftInverse (jetMapInv n v) (jetMap n v) :=
    fun v hv w => by simp [jetMapInv, dif_pos (hbij v hv)]
  have hrinv : ∀ v, ‖v‖ < δ₀ → Function.RightInverse (jetMapInv n v) (jetMap n v) :=
    fun v hv y => by
      simp only [jetMapInv, dif_pos (hbij v hv)]
      exact (Equiv.ofBijective (jetMap n v) (hbij v hv)).apply_symm_apply y
  have hout : ∀ v, ‖v‖ < δ₀ → ∀ w, 3 * ((n : ℝ) + 1) ≤ ‖w‖ →
      jetMap n v w = w ∧ jetMapInv n v w = w := fun v hv w hw => by
    have hm : jetMap n v w = w := by simp [jetMap, jetPerturb, cpBump_zero hw]
    exact ⟨hm, by have h1 := hlinv v hv w; rwa [hm] at h1⟩
  have hin : ∀ v, ‖v‖ < δ₀ → ∀ w, ‖w‖ ≤ 2 →
      jetMap n v w = w + (cEquiv n).symm
        ((jetFlat (2 * n) v).1 + (jetFlat (2 * n) v).2.mulVec (cEquiv n w)) :=
    fun _ _ w hw => by simp [jetMap, jetPerturb, cpBump_one hw]
  have hzero : ∀ w, jetMap n 0 w = w ∧ jetMapInv n 0 w = w := fun w => by
    have hm : jetMap n 0 w = w := by simp [jetMap, jetPerturb, map_zero]
    have hv0 : ‖(0 : Fin (2 * n + 2 * n * (2 * n)) → ℝ)‖ < δ₀ := by simpa using hδ₀
    exact ⟨hm, by have h1 := hlinv 0 hv0 w; rwa [hm] at h1⟩
  refine ⟨δ₀, hδ₀, hlinv, hrinv, hout, hin, hzero, fun v₀ hv₀ y₀ => ?_⟩
  let Ptype := (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × (Fin n → ℂ)
  let F : Ptype → Ptype := fun vw => (vw.1, jetMap n vw.1 vw.2)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_fst.prodMk (contDiff_snd.add (jetPerturb_contDiff n))
  let w₀ : Fin n → ℂ := jetMapInv n v₀ y₀
  have hFw₀ : F (v₀, w₀) = (v₀, y₀) := Prod.ext rfl (hrinv v₀ hv₀ y₀)
  let jp : Ptype → (Fin n → ℂ) := fun vw => jetPerturb n vw.1 vw.2
  let Av := (fderiv ℝ jp (v₀, w₀)).comp (ContinuousLinearMap.inl ℝ _ _)
  let Aw : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := fderiv ℝ (jetPerturb n v₀) w₀
  have hAw_eq : Aw = (fderiv ℝ jp (v₀, w₀)).comp (ContinuousLinearMap.inr ℝ _ _) :=
    ((((jetPerturb_contDiff n).differentiable (by simp) (v₀, w₀)).hasFDerivAt).comp w₀
      ((hasFDerivAt_const v₀ w₀).prodMk (hasFDerivAt_id w₀))).fderiv
  obtain ⟨ew, hew⟩ := clm_id_add_equiv (hbd v₀ hv₀ w₀)
  let Flin : Ptype →L[ℝ] Ptype :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (Av.comp (ContinuousLinearMap.fst ℝ _ _) +
        ew.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _))
  let Finv : Ptype →L[ℝ] Ptype :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ew.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ _ _ - Av.comp (ContinuousLinearMap.fst ℝ _ _)))
  let Feq : Ptype ≃L[ℝ] Ptype := ContinuousLinearEquiv.equivOfInverse Flin Finv
    (fun ⟨dv, dw⟩ => Prod.ext rfl (by change ew.symm ((Av dv + ew dw) - Av dv) = dw; simp))
    (fun ⟨dv, dw⟩ => Prod.ext rfl (by change Av dv + ew (ew.symm (dw - Av dv)) = dw; simp))
  have hF_fd : HasFDerivAt F (Feq : Ptype →L[ℝ] Ptype) (v₀, w₀) := by
    have hjp_fd := ((jetPerturb_contDiff n).differentiable (by simp) (v₀, w₀)).hasFDerivAt
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hjp_fd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dv, dw⟩ => Prod.ext rfl ?_)
    change dw + fderiv ℝ jp (v₀, w₀) (dv, dw) = Av dv + ew dw
    have hsp : (dv, dw) = (dv, (0 : Fin n → ℂ)) + (0, dw) := by simp
    have hew' : ew dw = dw + Aw dw := by
      change (ew : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) dw = _; rw [hew]; rfl
    rw [hsp, map_add, hew', hAw_eq]
    change dw + (Av dv + (fderiv ℝ jp (v₀, w₀)) (0, dw)) =
      Av dv + (dw + (fderiv ℝ jp (v₀, w₀)) (0, dw))
    abel
  have hne0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hloc_cd := hF_cd.contDiffAt.to_localInverse hF_fd hne0
  let eF := hF_cd.contDiffAt.toOpenPartialHomeomorph F hF_fd hne0
  have htgt : (v₀, y₀) ∈ eF.target := by
    rw [← hFw₀]; exact hF_cd.contDiffAt.image_mem_toOpenPartialHomeomorph_target hF_fd hne0
  rw [hFw₀] at hloc_cd
  have hev : (fun vy : Ptype => jetMapInv n vy.1 vy.2) =ᶠ[𝓝 (v₀, y₀)]
      (fun vy : Ptype => (hF_cd.contDiffAt.localInverse hF_fd hne0 vy).2) := by
    have hvo : IsOpen {vy : Ptype | ‖vy.1‖ < δ₀} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    filter_upwards [eF.open_target.mem_nhds htgt, hvo.mem_nhds hv₀] with ⟨v, y⟩ hyt hvn
    set u := hF_cd.contDiffAt.localInverse hF_fd hne0 (v, y)
    have hr : F u = (v, y) := eF.right_inv hyt
    have hu1 : u.1 = v := congrArg Prod.fst hr
    have hu2 : jetMap n v u.2 = y := by simpa [F, hu1] using congrArg Prod.snd hr
    change jetMapInv n v y = u.2
    rw [← hu2, hlinv v hvn u.2]
  exact (contDiffAt_snd.comp (v₀, y₀) hloc_cd).congr_of_eventuallyEq hev

open Classical in
private def liftChartMap (n : ℕ) (i : Fin (n + 1)) (g : (Fin n → ℂ) → (Fin n → ℂ))
    (p : CP n) : CP n :=
  if p ∈ cpChartDom n i then cpChartInv n i (g (cpChart n i p)) else p

private lemma liftChartMap_smooth_family {n : ℕ} (i : Fin (n + 1)) {δ₀ : ℝ}
    {g : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) → (Fin n → ℂ) → (Fin n → ℂ)}
    (hg_cd : ∀ v, ‖v‖ < δ₀ → ∀ w,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun vw => g vw.1 vw.2) (v, w))
    (hg_out : ∀ v, ‖v‖ < δ₀ → ∀ w, 3 * ((n : ℝ) + 1) ≤ ‖w‖ → g v w = w) :
    ContinuousOn (fun vp : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × CP n =>
        liftChartMap n i (g vp.1) vp.2) ({v | ‖v‖ < δ₀} ×ˢ univ) ∧
      ∀ (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ), ‖v‖ < δ₀ →
        ∀ (a b : Fin (n + 1)) (w : Fin n → ℂ),
          liftChartMap n i (g v) (cpChartInv n a w) ∈ cpChartDom n b →
            ContDiffAt ℝ (⊤ : ℕ∞)
              (fun vw => cpChart n b (liftChartMap n i (g vw.1) (cpChartInv n a vw.2)))
              (v, w) := by
  let V₀ : Set (Fin (2 * n + 2 * n * (2 * n)) → ℝ) := {v | ‖v‖ < δ₀}
  set R : ℝ := 3 * ((n : ℝ) + 1)
  let K : Set (CP n) := cpChartInv n i '' Metric.closedBall 0 R
  have hKc : IsClosed K :=
    cp_isClosed_of_isCompact ((isCompact_closedBall 0 R).image (cpChartInv_continuous n i))
  have hKsub : K ⊆ cpChartDom n i := by rintro _ ⟨w, _, rfl⟩; exact cpChartInv_mem n i w
  have hid_Kc : ∀ v, ‖v‖ < δ₀ → ∀ p ∈ Kᶜ, liftChartMap n i (g v) p = p := fun v hv p hpK => by
    by_cases hpi : p ∈ cpChartDom n i
    · simp only [liftChartMap, hpi, ↓reduceIte]
      have hgt : R ≤ ‖cpChart n i p‖ := by
        by_contra hlt
        exact hpK ⟨cpChart n i p, by simpa using le_of_not_ge hlt, cpChartInv_chart n i hpi⟩
      rw [hg_out v hv _ hgt, cpChartInv_chart n i hpi]
    · simp [liftChartMap, hpi]
  have hV₀o : IsOpen V₀ := isOpen_lt continuous_norm continuous_const
  refine ⟨fun ⟨v, p⟩ ⟨hv, _⟩ => ?_, fun v hv a b w hdst => ?_⟩
  · by_cases hpi : p ∈ cpChartDom n i
    · have hca : ContinuousAt (fun vp : _ × CP n => cpChartInv n i (g vp.1 (cpChart n i vp.2)))
          (v, p) := by
        have hc1 : ContinuousAt (fun vp : _ × CP n => cpChart n i vp.2) (v, p) :=
          ((cpChart_continuousOn n i).continuousAt
            ((cpChartDom_isOpen n i).mem_nhds hpi)).comp (x := (v, p)) continuousAt_snd
        have hc2 : ContinuousAt (fun vp : _ × CP n => g vp.1 (cpChart n i vp.2)) (v, p) :=
          ContinuousAt.comp (g := fun vw : _ × (Fin n → ℂ) => g vw.1 vw.2)
            (f := fun vp : _ × CP n => (vp.1, cpChart n i vp.2)) (x := (v, p))
            (hg_cd v hv (cpChart n i p)).continuousAt (continuousAt_fst.prodMk hc1)
        exact (cpChartInv_continuous n i).continuousAt.comp (x := (v, p)) hc2
      have hev : (fun vp : _ × CP n => cpChartInv n i (g vp.1 (cpChart n i vp.2))) =ᶠ[𝓝 (v, p)]
          (fun vp : _ × CP n => liftChartMap n i (g vp.1) vp.2) := by
        filter_upwards [(hV₀o.prod (cpChartDom_isOpen n i)).mem_nhds ⟨hv, hpi⟩]
          with ⟨_, p'⟩ ⟨_, hp'⟩
        simp [liftChartMap, hp']
      exact (hca.congr_of_eventuallyEq hev.symm).continuousWithinAt
    · have hpKc : p ∈ Kᶜ := fun hK => hpi (hKsub hK)
      have hev : (Prod.snd : _ × CP n → CP n) =ᶠ[𝓝 (v, p)]
          (fun vp : _ × CP n => liftChartMap n i (g vp.1) vp.2) := by
        filter_upwards [(hV₀o.prod hKc.isOpen_compl).mem_nhds ⟨hv, hpKc⟩]
          with ⟨v', p'⟩ ⟨hv', hp'⟩
        exact (hid_Kc v' hv' p' hp').symm
      exact (continuousAt_snd.congr_of_eventuallyEq hev.symm).continuousWithinAt
  · by_cases hpi : cpChartInv n a w ∈ cpChartDom n i
    · have htr1 := cpTransition_contDiffAt n a i hpi
      set u₀ := g v (cpChart n i (cpChartInv n a w))
      have hu₀ : cpChartInv n i u₀ ∈ cpChartDom n b := by
        simpa [liftChartMap, hpi, u₀] using hdst
      have hcomp := (cpTransition_contDiffAt n i b hu₀).comp (v, w)
        ((hg_cd v hv _).comp (v, w) (contDiffAt_fst.prodMk (htr1.comp (v, w) contDiffAt_snd)))
      have ho := (cpChartDom_isOpen n i).preimage (cpChartInv_continuous n a)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(hV₀o.prod ho).mem_nhds ⟨hv, hpi⟩] with ⟨_, w'⟩ ⟨_, hw'⟩
      have hw'' : cpChartInv n a w' ∈ cpChartDom n i := hw'
      dsimp only [localCoordRep, Function.comp_apply]; rw [liftChartMap, if_pos hw'']
    · have hpKc : cpChartInv n a w ∈ Kᶜ := fun hK => hpi (hKsub hK)
      have hwb : cpChartInv n a w ∈ cpChartDom n b := by rwa [hid_Kc v hv _ hpKc] at hdst
      have ho := hKc.isOpen_compl.preimage (cpChartInv_continuous n a)
      refine ((cpTransition_contDiffAt n a b hwb).comp (v, w) contDiffAt_snd).congr_of_eventuallyEq
        ?_
      filter_upwards [(hV₀o.prod ho).mem_nhds ⟨hv, hpKc⟩] with ⟨v', w'⟩ ⟨hv', hw'⟩
      simp [hid_Kc v' hv' _ hw']

private lemma liftChartMap_comp {n : ℕ} (i : Fin (n + 1))
    {g₁ g₂ : (Fin n → ℂ) → (Fin n → ℂ)} (h : Function.LeftInverse g₁ g₂) (p : CP n) :
    liftChartMap n i g₁ (liftChartMap n i g₂ p) = p := by
  by_cases hp : p ∈ cpChartDom n i
  · simp [liftChartMap, hp, cpChartInv_mem, cpChart_inv, h (cpChart n i p),
      cpChartInv_chart n i hp]
  · simp [liftChartMap, hp]

private def bumpDiff (n : ℕ) (i : Fin (n + 1)) {δ₀ : ℝ}
    (hlinv : ∀ v, ‖v‖ < δ₀ → Function.LeftInverse (jetMapInv n v) (jetMap n v))
    (hrinv : ∀ v, ‖v‖ < δ₀ → Function.RightInverse (jetMapInv n v) (jetMap n v))
    (hout : ∀ v, ‖v‖ < δ₀ → ∀ w, 3 * ((n : ℝ) + 1) ≤ ‖w‖ →
      jetMap n v w = w ∧ jetMapInv n v w = w)
    (hinv_cd : ∀ v, ‖v‖ < δ₀ → ∀ y,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun vy => jetMapInv n vy.1 vy.2) (v, y))
    (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ) (hv : ‖v‖ < δ₀) : DiffCP n :=
  let hf := liftChartMap_smooth_family i
    (fun v' _ w' => (contDiff_snd.add (jetPerturb_contDiff n)).contDiffAt (x := (v', w')))
    (fun v' hv' w' hw' => (hout v' hv' w' hw').1)
  let hg := liftChartMap_smooth_family i hinv_cd (fun v' hv' w' hw' => (hout v' hv' w' hw').2)
  have hvo : IsOpen ({u : Fin (2 * n + 2 * n * (2 * n)) → ℝ | ‖u‖ < δ₀} ×ˢ (univ : Set (CP n))) :=
    (isOpen_lt continuous_norm continuous_const).prod isOpen_univ
  { toFun := liftChartMap n i (jetMap n v)
    invFun := liftChartMap n i (jetMapInv n v)
    left_inv := liftChartMap_comp i (hlinv v hv)
    right_inv := liftChartMap_comp i (hrinv v hv)
    smooth_toFun :=
      ⟨continuous_iff_continuousAt.mpr fun q => by
          have hmem : (v, q) ∈
              {u : Fin (2 * n + 2 * n * (2 * n)) → ℝ | ‖u‖ < δ₀} ×ˢ (univ : Set (CP n)) :=
            ⟨hv, mem_univ q⟩
          exact (hf.1.continuousAt (hvo.mem_nhds hmem)).comp (x := q)
            (continuousAt_const.prodMk continuousAt_id),
       fun a b w hdst => (hf.2 v hv a b w hdst).comp w (contDiffAt_const.prodMk contDiffAt_id)⟩
    smooth_invFun :=
      ⟨continuous_iff_continuousAt.mpr fun q => by
          have hmem : (v, q) ∈
              {u : Fin (2 * n + 2 * n * (2 * n)) → ℝ | ‖u‖ < δ₀} ×ˢ (univ : Set (CP n)) :=
            ⟨hv, mem_univ q⟩
          exact (hg.1.continuousAt (hvo.mem_nhds hmem)).comp (x := q)
            (continuousAt_const.prodMk continuousAt_id),
       fun a b w hdst => (hg.2 v hv a b w hdst).comp w (contDiffAt_const.prodMk contDiffAt_id)⟩ }

private def compDiffCP {n : ℕ} (ψ φ : DiffCP n) : DiffCP n where
  toFun := ψ.toFun ∘ φ.toFun
  invFun := φ.invFun ∘ ψ.invFun
  left_inv p := by simp [ψ.left_inv (φ.toFun p), φ.left_inv p]
  right_inv p := by simp [φ.right_inv (ψ.invFun p), ψ.right_inv p]
  smooth_toFun := by
    refine ⟨ψ.smooth_toFun.1.comp φ.smooth_toFun.1, fun a b w hdst => ?_⟩
    obtain ⟨l, hl, _⟩ := cp_covered_by_unit_balls n (φ.toFun (cpChartInv n a w))
    set u₀ := cpChart n l (φ.toFun (cpChartInv n a w))
    have hu₀ : ψ.toFun (cpChartInv n l u₀) ∈ cpChartDom n b := by
      dsimp [u₀]; rw [cpChartInv_chart n l hl]; exact hdst
    refine ((ψ.smooth_toFun.2 l b u₀ hu₀).comp w (φ.smooth_toFun.2 a l w hl)).congr_of_eventuallyEq
      ?_
    have ho := (cpChartDom_isOpen n l).preimage (φ.smooth_toFun.1.comp (cpChartInv_continuous n a))
    filter_upwards [ho.mem_nhds hl] with w' hw'
    have hw'' : φ.toFun (cpChartInv n a w') ∈ cpChartDom n l := hw'
    dsimp only [Function.comp_apply]; rw [cpChartInv_chart n l hw'']
  smooth_invFun := by
    refine ⟨φ.smooth_invFun.1.comp ψ.smooth_invFun.1, fun a b w hdst => ?_⟩
    obtain ⟨l, hl, _⟩ := cp_covered_by_unit_balls n (ψ.invFun (cpChartInv n a w))
    set u₀ := cpChart n l (ψ.invFun (cpChartInv n a w))
    have hu₀ : φ.invFun (cpChartInv n l u₀) ∈ cpChartDom n b := by
      dsimp [u₀]; rw [cpChartInv_chart n l hl]; exact hdst
    refine ((φ.smooth_invFun.2 l b u₀ hu₀).comp w
      (ψ.smooth_invFun.2 a l w hl)).congr_of_eventuallyEq ?_
    have ho :=
      (cpChartDom_isOpen n l).preimage (ψ.smooth_invFun.1.comp (cpChartInv_continuous n a))
    filter_upwards [ho.mem_nhds hl] with w' hw'
    have hw'' : ψ.invFun (cpChartInv n a w') ∈ cpChartDom n l := hw'
    dsimp only [Function.comp_apply]; rw [cpChartInv_chart n l hw'']

private def compDiffFamily {n k : ℕ} (ψ : DiffCP n) (Φ : SmoothDiffFamily n k) :
    SmoothDiffFamily n k where
  fam s := compDiffCP ψ (Φ.fam s)
  smooth_toFun := by
    refine ⟨ψ.smooth_toFun.1.comp Φ.smooth_toFun.1, fun a b s w hdst => ?_⟩
    obtain ⟨l, hl, _⟩ := cp_covered_by_unit_balls n ((Φ.fam s).toFun (cpChartInv n a w))
    set u₀ := localCoordRep (fun s' => (Φ.fam s').toFun) a l (s, w)
    have hu₀ : ψ.toFun (cpChartInv n l u₀) ∈ cpChartDom n b := by
      dsimp [u₀, localCoordRep]; rw [cpChartInv_chart n l hl]; exact hdst
    refine ((ψ.smooth_toFun.2 l b u₀ hu₀).comp (s, w)
      (Φ.smooth_toFun.2 a l s w hl)).congr_of_eventuallyEq ?_
    have ho : IsOpen ((fun sw : (Fin k → ℝ) × (Fin n → ℂ) =>
        (Φ.fam sw.1).toFun (cpChartInv n a sw.2)) ⁻¹' cpChartDom n l) :=
      (cpChartDom_isOpen n l).preimage (Φ.smooth_toFun.1.comp
        (continuous_fst.prodMk ((cpChartInv_continuous n a).comp continuous_snd)))
    filter_upwards [ho.mem_nhds hl] with ⟨s', w'⟩ hw'
    dsimp only [localCoordRep, compDiffCP, Function.comp_apply]
    rw [cpChartInv_chart n l hw']
  smooth_invFun := by
    refine ⟨Φ.smooth_invFun.1.comp
      (continuous_fst.prodMk (ψ.smooth_invFun.1.comp continuous_snd)), fun a b s w hdst => ?_⟩
    obtain ⟨l, hl, _⟩ := cp_covered_by_unit_balls n (ψ.invFun (cpChartInv n a w))
    set u₀ := cpChart n l (ψ.invFun (cpChartInv n a w))
    have hu₀ : (Φ.fam s).invFun (cpChartInv n l u₀) ∈ cpChartDom n b := by
      dsimp [u₀]; rw [cpChartInv_chart n l hl]; exact hdst
    have h1 := (ψ.smooth_invFun.2 a l w hl).comp (s, w) contDiffAt_snd
    refine ((Φ.smooth_invFun.2 l b s u₀ hu₀).comp (s, w)
      (contDiffAt_fst.prodMk h1)).congr_of_eventuallyEq ?_
    have ho : IsOpen ((fun sw : (Fin k → ℝ) × (Fin n → ℂ) =>
        ψ.invFun (cpChartInv n a sw.2)) ⁻¹' cpChartDom n l) :=
      (cpChartDom_isOpen n l).preimage
        (ψ.smooth_invFun.1.comp ((cpChartInv_continuous n a).comp continuous_snd))
    filter_upwards [ho.mem_nhds hl] with ⟨s', w'⟩ hw'
    dsimp only [localCoordRep, compDiffCP, Function.comp_apply]
    rw [cpChartInv_chart n l hw']

private lemma paramCube_isCompact (k : ℕ) : IsCompact (paramCube k) := by
  have heq : paramCube k = Set.pi univ (fun _ : Fin k => Icc (0 : ℝ) 1) := by
    ext s; simp only [paramCube, Set.mem_pi, mem_Icc]
    exact ⟨fun h a _ => h a, fun h a => h a trivial⟩
  rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma joint_box_close {n k N : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {H : (Fin N → ℝ) → (Fin k → ℝ) → CP n → CP n}
    (hH_cont : ContinuousOn (fun vsp : (Fin N → ℝ) × (Fin k → ℝ) × CP n =>
        H vsp.1 vsp.2.1 vsp.2.2) ({v | ‖v‖ < δ₀} ×ˢ univ))
    (hH_cd : ∀ v, ‖v‖ < δ₀ → ∀ (a b : Fin (n + 1)) (s : Fin k → ℝ) (w : Fin n → ℂ),
        H v s (cpChartInv n a w) ∈ cpChartDom n b →
          ContDiffAt ℝ (⊤ : ℕ∞)
            (fun vsw : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) =>
              localCoordRep (H vsw.1) a b vsw.2) (v, (s, w)))
    (B : ChartBox n k) (r : ℕ) {ε : ℝ} (hε : 0 < ε) (hB : BoxMapsInto (H 0) B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ v : Fin N → ℝ, ‖v‖ < δ → BoxCrClose (H 0) (H v) B r ε := by
  let KB : Set ((Fin k → ℝ) × (Fin n → ℂ)) :=
    (paramCube k ∩ Metric.closedBall B.sCenter B.radius) ×ˢ
      Metric.closedBall B.wCenter B.radius
  have hKB : IsCompact KB :=
    ((paramCube_isCompact k).inter (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  let V₀ : Set (Fin N → ℝ) := {v | ‖v‖ < δ₀}
  have hV₀o : IsOpen V₀ := isOpen_lt continuous_norm continuous_const
  have hv0 : (0 : Fin N → ℝ) ∈ V₀ := by simpa [V₀] using hδ₀
  let mapIn : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) → CP n :=
    fun vsw => H vsw.1 vsw.2.1 (cpChartInv n B.srcChart vsw.2.2)
  have hmap_cont : ContinuousOn mapIn (V₀ ×ˢ univ) :=
    hH_cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((cpChartInv_continuous n B.srcChart).comp
        (continuous_snd.comp continuous_snd)))).continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  let good : Set ((Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ))) :=
    (V₀ ×ˢ univ) ∩ mapIn ⁻¹' cpChartDom n B.dstChart
  have hgood_o : IsOpen good :=
    hmap_cont.isOpen_inter_preimage (hV₀o.prod isOpen_univ) (cpChartDom_isOpen n B.dstChart)
  let D := {vsw ∈ good | (0, vsw.2) ∈ good}
  have hDo : IsOpen D :=
    hgood_o.inter (hgood_o.preimage (continuous_const.prodMk continuous_snd))
  have hdiff_cont : ∀ m : ℕ, ContinuousOn
      (fun vsw : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) =>
        ‖iteratedFDeriv ℝ m (fun sw => localCoordRep (H vsw.1) B.srcChart B.dstChart sw -
          localCoordRep (H 0) B.srcChart B.dstChart sw) vsw.2‖) D := by
    intro m
    let G : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) → (Fin n → ℂ) := fun p =>
      localCoordRep (H p.1) B.srcChart B.dstChart p.2 -
        localCoordRep (H 0) B.srcChart B.dstChart p.2
    have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G D := by
      rintro ⟨v, s, w⟩ ⟨hp1, hp0⟩
      have h1 := hH_cd v hp1.1.1 B.srcChart B.dstChart s w hp1.2
      have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) =>
            localCoordRep (H 0) B.srcChart B.dstChart p.2) (v, (s, w)) :=
        ContDiffAt.comp
          (g := fun p : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) =>
            localCoordRep (H p.1) B.srcChart B.dstChart p.2)
          (f := fun p : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) => ((0 : Fin N → ℝ), p.2))
          (v, (s, w)) (hH_cd 0 hv0 B.srcChart B.dstChart s w hp0.2)
          (contDiffAt_const.prodMk contDiffAt_snd)
      exact (h1.sub h2).contDiffWithinAt
    let inr2 : ((Fin k → ℝ) × (Fin n → ℂ)) →L[ℝ]
        ((Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ))) := ContinuousLinearMap.inr ℝ _ _
    have hit_eq : ∀ p ∈ D,
        iteratedFDeriv ℝ m (fun sw => G (p.1, sw)) p.2 =
          (iteratedFDeriv ℝ m G p).compContinuousLinearMap fun _ => inr2 := fun p hp => by
      have heq_fn : (fun sw => G (p.1, sw)) = (fun q => G ((p.1, 0) + q)) ∘ inr2 := by
        ext sw; simp [inr2]
      have hpt : (p.1, (0 : (Fin k → ℝ) × (Fin n → ℂ))) + inr2 p.2 = p := by simp [inr2]
      let S := (fun q => (p.1, (0 : (Fin k → ℝ) × (Fin n → ℂ))) + q) ⁻¹' D
      have hSo : IsOpen S := hDo.preimage (continuous_const.add continuous_id)
      have hSo' : IsOpen (inr2 ⁻¹' S) := hSo.preimage inr2.continuous
      have hmemS : inr2 p.2 ∈ S := by change (p.1, 0) + inr2 p.2 ∈ D; rwa [hpt]
      have hGS : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G ((p.1, 0) + q)) S :=
        hG_cd.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hq => hq
      have hmle : ((m : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
      rw [heq_fn, ← iteratedFDerivWithin_of_isOpen m hSo' hmemS,
        inr2.iteratedFDerivWithin_comp_right hGS hSo.uniqueDiffOn hSo'.uniqueDiffOn hmemS hmle,
        iteratedFDerivWithin_of_isOpen m hSo hmemS, iteratedFDeriv_comp_add_left, hpt]
    have hc1 : ContinuousOn (iteratedFDeriv ℝ m G) D :=
      (hG_cd.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top)
        hDo.uniqueDiffOn).congr fun p hp => (iteratedFDerivWithin_of_isOpen m hDo hp).symm
    let compLM : ContinuousMultilinearMap ℝ
        (fun _ : Fin m => (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ))) (Fin n → ℂ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => (Fin k → ℝ) × (Fin n → ℂ)) (Fin n → ℂ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inr2)
    exact ((compLM.continuous.comp_continuousOn hc1).norm).congr fun p hp => by
      change ‖iteratedFDeriv ℝ m (fun sw => G (p.1, sw)) p.2‖ =
        ‖(iteratedFDeriv ℝ m G p).compContinuousLinearMap fun _ => inr2‖
      exact congrArg norm (hit_eq p hp)
  let allGood : Set ((Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ))) :=
    {vsw ∈ D | ∀ m : ℕ, m ≤ r →
      ‖iteratedFDeriv ℝ m (fun sw => localCoordRep (H vsw.1) B.srcChart B.dstChart sw -
        localCoordRep (H 0) B.srcChart B.dstChart sw) vsw.2‖ < ε}
  have hallGood_o : IsOpen allGood := by
    have heq : allGood = ⋂ m ∈ Finset.range (r + 1),
        D ∩ (fun vsw => ‖iteratedFDeriv ℝ m (fun sw =>
          localCoordRep (H vsw.1) B.srcChart B.dstChart sw -
            localCoordRep (H 0) B.srcChart B.dstChart sw) vsw.2‖) ⁻¹' Iio ε := by
      ext vsw
      simp only [Finset.mem_range, Nat.lt_succ_iff, mem_iInter, mem_inter_iff,
        mem_preimage, mem_Iio]
      exact ⟨fun h m hm => ⟨h.1, h.2 m hm⟩,
        fun h => ⟨(h 0 (Nat.zero_le r)).1, fun m hm => (h m hm).2⟩⟩
    rw [heq]
    exact isOpen_biInter_finset fun m _ => (hdiff_cont m).isOpen_inter_preimage hDo isOpen_Iio
  by_cases hKne : KB.Nonempty
  · have hrad : ∀ sw : KB, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ₀ ∧
        Metric.ball (0 : Fin N → ℝ) ρ ×ˢ Metric.ball sw.1 ρ ⊆ allGood := by
      intro ⟨sw, hsw⟩
      have hg0 : ((0 : Fin N → ℝ), sw) ∈ good :=
        ⟨⟨hv0, mem_univ sw⟩, hB sw.1 hsw.1.1 hsw.1.2 sw.2 hsw.2⟩
      have h0in : ((0 : Fin N → ℝ), sw) ∈ allGood :=
        ⟨⟨hg0, hg0⟩, fun _ _ => by simp [sub_self, iteratedFDeriv_fun_zero, hε]⟩
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hallGood_o (0, sw) h0in
      refine ⟨min ρ δ₀, lt_min hρ hδ₀, min_le_right ρ δ₀, fun ⟨v, sw'⟩ ⟨hv, hsw'⟩ => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hv (min_le_left ρ δ₀))
        (lt_of_lt_of_le hsw' (min_le_left ρ δ₀))
    choose ρ hρ_pos hρ_le hρ_sub using hrad
    obtain ⟨sf, hsf⟩ := (isCompact_iff_isCompact_univ.mp hKB).elim_finite_subcover
      (fun x : KB => Subtype.val ⁻¹' Metric.ball x.1 (ρ x))
      (fun _ => Metric.isOpen_ball.preimage continuous_subtype_val)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hρ_pos x)⟩)
    obtain ⟨sw₀, hsw₀⟩ := hKne
    obtain ⟨x₁, hx₁, _⟩ := mem_iUnion₂.mp (hsf (mem_univ ⟨sw₀, hsw₀⟩))
    obtain ⟨x₀, _, hmin⟩ := sf.exists_min_image ρ ⟨x₁, hx₁⟩
    refine ⟨ρ x₀, hρ_pos x₀, hρ_le x₀, fun v hv => ⟨?_, ?_⟩⟩
    · intro s hs hsd w hwd
      obtain ⟨x, hx, hswx⟩ := mem_iUnion₂.mp (hsf (mem_univ ⟨(s, w), ⟨⟨hs, hsd⟩, hwd⟩⟩))
      have hvx : v ∈ Metric.ball (0 : Fin N → ℝ) (ρ x) := by
        simpa using lt_of_lt_of_le hv (hmin x hx)
      have hswx' : (s, w) ∈ Metric.ball x.1 (ρ x) := hswx
      have hmem : (v, (s, w)) ∈ Metric.ball (0 : Fin N → ℝ) (ρ x) ×ˢ Metric.ball x.1 (ρ x) :=
        ⟨hvx, hswx'⟩
      exact (hρ_sub x hmem).1.1.2
    · intro s hs hsd w hwd m hm
      obtain ⟨x, hx, hswx⟩ := mem_iUnion₂.mp (hsf (mem_univ ⟨(s, w), ⟨⟨hs, hsd⟩, hwd⟩⟩))
      have hvx : v ∈ Metric.ball (0 : Fin N → ℝ) (ρ x) := by
        simpa using lt_of_lt_of_le hv (hmin x hx)
      have hswx' : (s, w) ∈ Metric.ball x.1 (ρ x) := hswx
      have hmem : (v, (s, w)) ∈ Metric.ball (0 : Fin N → ℝ) (ρ x) ×ˢ Metric.ball x.1 (ρ x) :=
        ⟨hvx, hswx'⟩
      exact (hρ_sub x hmem).2 m hm
  · exact ⟨δ₀, hδ₀, le_refl δ₀, fun _ _ =>
      ⟨fun s hs hsd w hwd => False.elim (hKne ⟨(s, w), ⟨⟨hs, hsd⟩, hwd⟩⟩),
       fun s hs hsd w hwd _ _ => False.elim (hKne ⟨(s, w), ⟨⟨hs, hsd⟩, hwd⟩⟩)⟩⟩

private lemma list_boxes_close {n k N : ℕ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {H : (Fin N → ℝ) → (Fin k → ℝ) → CP n → CP n}
    (hH_cont : ContinuousOn (fun vsp : (Fin N → ℝ) × (Fin k → ℝ) × CP n =>
        H vsp.1 vsp.2.1 vsp.2.2) ({v | ‖v‖ < δ₀} ×ˢ univ))
    (hH_cd : ∀ v, ‖v‖ < δ₀ → ∀ (a b : Fin (n + 1)) (s : Fin k → ℝ) (w : Fin n → ℂ),
        H v s (cpChartInv n a w) ∈ cpChartDom n b →
          ContDiffAt ℝ (⊤ : ℕ∞)
            (fun vsw : (Fin N → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) =>
              localCoordRep (H vsw.1) a b vsw.2) (v, (s, w)))
    (boxes : List (ChartBox n k)) (r : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hB : ∀ B ∈ boxes, BoxMapsInto (H 0) B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ v : Fin N → ℝ, ‖v‖ < δ →
      ∀ B ∈ boxes, BoxCrClose (H 0) (H v) B r ε := by
  induction boxes with
  | nil => exact ⟨δ₀, hδ₀, le_refl δ₀, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons B bs ih =>
    obtain ⟨δ₁, hδ₁, hle₁, h1⟩ := joint_box_close hδ₀ hH_cont hH_cd B r hε
      (hB B List.mem_cons_self)
    obtain ⟨δ₂, hδ₂, _, h2⟩ := ih (fun B' hB' => hB B' (List.mem_cons_of_mem B hB'))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hle₁, fun v hv B' hB' => ?_⟩
    rcases List.mem_cons.mp hB' with rfl | hbs
    · exact h1 v (lt_of_lt_of_le hv (min_le_left _ _))
    · exact h2 v (lt_of_lt_of_le hv (min_le_right _ _)) B' hbs

private lemma bump_perturbation_exists (n k : ℕ) (i : Fin (n + 1)) :
    ∃ (δ₀ : ℝ) (P : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) →
        SmoothDiffFamily n k → SmoothDiffFamily n k),
      0 < δ₀ ∧
      (∀ (Φ : SmoothDiffFamily n k) (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ), ‖v‖ < δ₀ →
        ∀ (s : Fin k → ℝ) (p : CP n),
          ((P v Φ).fam s).toFun p = liftChartMap n i (jetMap n v) ((Φ.fam s).toFun p)) ∧
      (∀ (Φ : SmoothDiffFamily n k) (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ), ‖v‖ < δ₀ →
        ∀ (s : Fin k → ℝ) (w : Fin n → ℂ),
          ((P v Φ).fam s).toFun (cpChartInv n i w) = cpChartInv n i w →
            (Φ.fam s).toFun (cpChartInv n i w) = cpChartInv n i (jetMapInv n v w)) ∧
      (∀ (v : Fin (2 * n + 2 * n * (2 * n)) → ℝ), ‖v‖ < δ₀ →
        ∀ w : Fin n → ℂ, ‖w‖ ≤ 2 →
          jetMap n v w = w + (cEquiv n).symm
            ((jetFlat (2 * n) v).1 + (jetFlat (2 * n) v).2.mulVec (cEquiv n w))) ∧
      (∃ δ_mv : ℝ, 0 < δ_mv ∧ δ_mv ≤ δ₀ ∧
        ∀ v, ‖v‖ < δ_mv → ∀ w : Fin n → ℂ, ‖w‖ ≤ 1 → ‖jetMapInv n v w‖ < 2) ∧
      (∀ (Φ : SmoothDiffFamily n k) (r : ℕ) (ε : ℝ) (fwdBoxes invBoxes : List (ChartBox n k)),
        0 < ε →
        (∀ B ∈ fwdBoxes, BoxMapsInto (fun s => (Φ.fam s).toFun) B) →
        (∀ B ∈ invBoxes, BoxMapsInto (fun s => (Φ.fam s).invFun) B) →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
          ∀ v, ‖v‖ < δ → InCInftyNhds Φ (P v Φ) r ε fwdBoxes invBoxes) := by
  obtain ⟨δ₀, hδ₀, hlinv, hrinv, hout, hin, hzero, hinv_cd⟩ := jetMapInv_props n
  let P : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) → SmoothDiffFamily n k → SmoothDiffFamily n k :=
    fun v Φ => if hv : ‖v‖ < δ₀ then
      compDiffFamily (bumpDiff n i hlinv hrinv hout hinv_cd v hv) Φ
    else Φ
  have hf_sm := liftChartMap_smooth_family i
    (fun v' _ w' => (contDiff_snd.add (jetPerturb_contDiff n)).contDiffAt (x := (v', w')))
    (fun v' hv' w' hw' => (hout v' hv' w' hw').1)
  have hg_sm := liftChartMap_smooth_family i hinv_cd
    (fun v' hv' w' hw' => (hout v' hv' w' hw').2)
  refine ⟨δ₀, P, hδ₀, ?_, ?_, hin, ?_, ?_⟩
  · intro Φ v hv s p
    simp [P, dif_pos hv, compDiffFamily, compDiffCP, bumpDiff]
  · intro Φ v hv s w hfix
    have h1 : liftChartMap n i (jetMap n v) ((Φ.fam s).toFun (cpChartInv n i w)) =
        cpChartInv n i w := by
      simpa [P, dif_pos hv, compDiffFamily, compDiffCP, bumpDiff] using hfix
    have h2 := congrArg (liftChartMap n i (jetMapInv n v)) h1
    rw [liftChartMap_comp i (hlinv v hv)] at h2
    simpa [liftChartMap, cpChartInv_mem, cpChart_inv] using h2
  · let V₀ := {v : Fin (2 * n + 2 * n * (2 * n)) → ℝ | ‖v‖ < δ₀}
    have hV₀o : IsOpen V₀ := isOpen_lt continuous_norm continuous_const
    let ok : Set (_ × (Fin n → ℂ)) := {vw ∈ V₀ ×ˢ univ | ‖jetMapInv n vw.1 vw.2‖ < 2}
    have hoko : IsOpen ok := by
      have hc : ContinuousOn (fun vw : _ × (Fin n → ℂ) => ‖jetMapInv n vw.1 vw.2‖)
          (V₀ ×ˢ univ) := fun vw hvw =>
        (hinv_cd vw.1 hvw.1 vw.2).continuousAt.norm.continuousWithinAt
      exact hc.isOpen_inter_preimage (hV₀o.prod isOpen_univ) isOpen_Iio
    have hrad : ∀ w : Metric.closedBall (0 : Fin n → ℂ) 1, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ₀ ∧
        Metric.ball (0 : _) ρ ×ˢ Metric.ball w.1 ρ ⊆ ok := by
      intro ⟨w, hw⟩
      have hw1 : ‖w‖ ≤ 1 := by simpa using hw
      have h0in : ((0 : _), w) ∈ ok :=
        ⟨⟨by simpa [V₀] using hδ₀, mem_univ w⟩, by rw [(hzero w).2]; linarith⟩
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hoko (0, w) h0in
      refine ⟨min ρ δ₀, lt_min hρ hδ₀, min_le_right ρ δ₀, fun ⟨v, w'⟩ ⟨hv, hw'⟩ => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hv (min_le_left ρ δ₀))
        (lt_of_lt_of_le hw' (min_le_left ρ δ₀))
    choose ρ hρ hρle hρsub using hrad
    obtain ⟨sf, hsf⟩ := (isCompact_iff_isCompact_univ.mp
        (isCompact_closedBall (0 : Fin n → ℂ) 1)).elim_finite_subcover
      (fun x => Subtype.val ⁻¹' Metric.ball x.1 (ρ x))
      (fun _ => Metric.isOpen_ball.preimage continuous_subtype_val)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hρ x)⟩)
    obtain ⟨x₁, hx₁, _⟩ := mem_iUnion₂.mp
      (hsf (mem_univ ⟨0, Metric.mem_closedBall_self zero_le_one⟩))
    obtain ⟨x₀, _, hmin⟩ := sf.exists_min_image ρ ⟨x₁, hx₁⟩
    refine ⟨ρ x₀, hρ x₀, hρle x₀, fun v hv w hw => ?_⟩
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.mp (hsf (mem_univ ⟨w, by simpa using hw⟩))
    have hvx : v ∈ Metric.ball (0 : _) (ρ x) := by simpa using lt_of_lt_of_le hv (hmin x hx)
    have hwx' : w ∈ Metric.ball x.1 (ρ x) := hwx
    have hmem : (v, w) ∈ Metric.ball (0 : _) (ρ x) ×ˢ Metric.ball x.1 (ρ x) := ⟨hvx, hwx'⟩
    exact (hρsub x hmem).2
  · intro Φ r ε fwdBoxes invBoxes hε hfwd hinv
    let Hfwd : _ → (Fin k → ℝ) → CP n → CP n :=
      fun v s p => liftChartMap n i (jetMap n v) ((Φ.fam s).toFun p)
    let Hinv : _ → (Fin k → ℝ) → CP n → CP n :=
      fun v s p => (Φ.fam s).invFun (liftChartMap n i (jetMapInv n v) p)
    have hHf0 : Hfwd 0 = fun s => (Φ.fam s).toFun := by
      ext s p
      by_cases hp : (Φ.fam s).toFun p ∈ cpChartDom n i
      · simp [Hfwd, liftChartMap, hp, (hzero _).1, cpChartInv_chart n i hp]
      · simp [Hfwd, liftChartMap, hp]
    have hHi0 : Hinv 0 = fun s => (Φ.fam s).invFun := by
      ext s p
      have h0p : liftChartMap n i (jetMapInv n 0) p = p := by
        by_cases hp : p ∈ cpChartDom n i
        · simp [liftChartMap, hp, (hzero _).2, cpChartInv_chart n i hp]
        · simp [liftChartMap, hp]
      simp [Hinv, h0p]
    let V₀ := {v : Fin (2 * n + 2 * n * (2 * n)) → ℝ | ‖v‖ < δ₀}
    have hHf_cont : ContinuousOn (fun vsp : _ × (Fin k → ℝ) × CP n =>
        Hfwd vsp.1 vsp.2.1 vsp.2.2) (V₀ ×ˢ univ) :=
      hf_sm.1.comp (continuous_fst.prodMk (Φ.smooth_toFun.1.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hHf_cd : ∀ v, ‖v‖ < δ₀ → ∀ (a b : Fin (n + 1)) (s : Fin k → ℝ) (w : Fin n → ℂ),
        Hfwd v s (cpChartInv n a w) ∈ cpChartDom n b →
          ContDiffAt ℝ (⊤ : ℕ∞)
            (fun vsw : _ × ((Fin k → ℝ) × (Fin n → ℂ)) =>
              localCoordRep (Hfwd vsw.1) a b vsw.2) (v, (s, w)) := by
      intro v hv a b s w hdst
      obtain ⟨l, hl, _⟩ := cp_covered_by_unit_balls n ((Φ.fam s).toFun (cpChartInv n a w))
      set u₀ := localCoordRep (fun s' => (Φ.fam s').toFun) a l (s, w)
      have hu₀ : liftChartMap n i (jetMap n v) (cpChartInv n l u₀) ∈ cpChartDom n b := by
        dsimp [u₀, localCoordRep]; rw [cpChartInv_chart n l hl]; exact hdst
      have h1 := (Φ.smooth_toFun.2 a l s w hl).comp (v, (s, w)) contDiffAt_snd
      refine ((hf_sm.2 v hv l b u₀ hu₀).comp (v, (s, w))
        (contDiffAt_fst.prodMk h1)).congr_of_eventuallyEq ?_
      have ho : IsOpen
          ((fun vsw : (Fin (2 * n + 2 * n * (2 * n)) → ℝ) × ((Fin k → ℝ) × (Fin n → ℂ)) =>
          (Φ.fam vsw.2.1).toFun (cpChartInv n a vsw.2.2)) ⁻¹' cpChartDom n l) :=
        (cpChartDom_isOpen n l).preimage (Φ.smooth_toFun.1.comp
          ((continuous_fst.comp continuous_snd).prodMk
            ((cpChartInv_continuous n a).comp (continuous_snd.comp continuous_snd))))
      filter_upwards [ho.mem_nhds hl] with ⟨v', s', w'⟩ hw'
      dsimp only [localCoordRep, Hfwd, Function.comp_apply]
      rw [cpChartInv_chart n l hw']
    have hHi_cont : ContinuousOn (fun vsp : _ × (Fin k → ℝ) × CP n =>
        Hinv vsp.1 vsp.2.1 vsp.2.2) (V₀ ×ˢ univ) :=
      Φ.smooth_invFun.1.continuousOn.comp
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk
          (hg_sm.1.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
            (fun p hp => ⟨hp.1, mem_univ _⟩)))
        (fun _ _ => mem_univ _)
    have hHi_cd : ∀ v, ‖v‖ < δ₀ → ∀ (a b : Fin (n + 1)) (s : Fin k → ℝ) (w : Fin n → ℂ),
        Hinv v s (cpChartInv n a w) ∈ cpChartDom n b →
          ContDiffAt ℝ (⊤ : ℕ∞)
            (fun vsw : _ × ((Fin k → ℝ) × (Fin n → ℂ)) =>
              localCoordRep (Hinv vsw.1) a b vsw.2) (v, (s, w)) := by
      intro v hv a b s w hdst
      obtain ⟨l, hl, _⟩ := cp_covered_by_unit_balls n
        (liftChartMap n i (jetMapInv n v) (cpChartInv n a w))
      set u₀ := cpChart n l (liftChartMap n i (jetMapInv n v) (cpChartInv n a w))
      have hu₀ : (Φ.fam s).invFun (cpChartInv n l u₀) ∈ cpChartDom n b := by
        dsimp [u₀]; rw [cpChartInv_chart n l hl]; exact hdst
      have h1 := (hg_sm.2 v hv a l w hl).comp (v, (s, w))
        (contDiffAt_fst.prodMk (contDiffAt_snd.comp (v, (s, w)) contDiffAt_snd))
      refine ((Φ.smooth_invFun.2 l b s u₀ hu₀).comp (v, (s, w))
        ((contDiffAt_fst.comp (v, (s, w)) contDiffAt_snd).prodMk h1)).congr_of_eventuallyEq ?_
      have hV₀o : IsOpen V₀ := isOpen_lt continuous_norm continuous_const
      have hmap_c : ContinuousOn (fun vsw : _ × ((Fin k → ℝ) × (Fin n → ℂ)) =>
          liftChartMap n i (jetMapInv n vsw.1) (cpChartInv n a vsw.2.2)) (V₀ ×ˢ univ) :=
        hg_sm.1.comp (continuous_fst.prodMk
          ((cpChartInv_continuous n a).comp (continuous_snd.comp continuous_snd))).continuousOn
          (fun p hp => ⟨hp.1, mem_univ _⟩)
      have ho := hmap_c.isOpen_inter_preimage (hV₀o.prod isOpen_univ) (cpChartDom_isOpen n l)
      filter_upwards [ho.mem_nhds ⟨⟨hv, mem_univ _⟩, hl⟩] with ⟨v', s', w'⟩ ⟨_, hw'⟩
      dsimp only [localCoordRep, Hinv, Function.comp_apply]
      rw [cpChartInv_chart n l hw']
    obtain ⟨δ₁, hδ₁, hle₁, hc1⟩ := list_boxes_close hδ₀ hHf_cont hHf_cd fwdBoxes r hε
      (by rwa [hHf0])
    obtain ⟨δ₂, hδ₂, _, hc2⟩ := list_boxes_close hδ₀ hHi_cont hHi_cd invBoxes r hε
      (by rwa [hHi0])
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hle₁, fun v hv => ?_⟩
    have hv₀ : ‖v‖ < δ₀ := lt_of_lt_of_le (lt_of_lt_of_le hv (min_le_left _ _)) hle₁
    have hPf : (fun s => ((P v Φ).fam s).toFun) = Hfwd v := by
      ext s p; simp [P, dif_pos hv₀, compDiffFamily, compDiffCP, bumpDiff, Hfwd]
    have hPi : (fun s => ((P v Φ).fam s).invFun) = Hinv v := by
      ext s p; simp [P, dif_pos hv₀, compDiffFamily, compDiffCP, bumpDiff, Hinv]
    exact ⟨fun B hB => by
        have h1 := hc1 v (lt_of_lt_of_le hv (min_le_left _ _)) B hB; rwa [hHf0, ← hPf] at h1,
      fun B hB => by
        have h2 := hc2 v (lt_of_lt_of_le hv (min_le_right _ _)) B hB; rwa [hHi0, ← hPi] at h2⟩

private lemma inCInftyNhds_triangle {n k : ℕ} {Φ₁ Φ₂ Φ₃ : SmoothDiffFamily n k}
    {r : ℕ} {ε₁ ε₂ : ℝ} {fwdBoxes invBoxes : List (ChartBox n k)}
    (hfwd : ∀ B ∈ fwdBoxes, BoxMapsInto (fun s => (Φ₁.fam s).toFun) B)
    (hinv : ∀ B ∈ invBoxes, BoxMapsInto (fun s => (Φ₁.fam s).invFun) B)
    (h12 : InCInftyNhds Φ₁ Φ₂ r ε₁ fwdBoxes invBoxes)
    (h23 : InCInftyNhds Φ₂ Φ₃ r ε₂ fwdBoxes invBoxes) :
    InCInftyNhds Φ₁ Φ₃ r (ε₁ + ε₂) fwdBoxes invBoxes := by
  have step : ∀ {F₁ F₂ F₃ : (Fin k → ℝ) → CP n → CP n} {B : ChartBox n k},
      BoxMapsInto F₁ B → BoxCrClose F₁ F₂ B r ε₁ → BoxCrClose F₂ F₃ B r ε₂ →
      IsSmoothCPFamily n k F₁ → IsSmoothCPFamily n k F₂ → IsSmoothCPFamily n k F₃ →
      BoxCrClose F₁ F₃ B r (ε₁ + ε₂) := by
    intro F₁ F₂ F₃ B hB1 c12 c23 sm1 sm2 sm3
    refine ⟨c23.1, fun s hs hsd w hwd m hm => ?_⟩
    let g12 := fun sw => localCoordRep F₂ B.srcChart B.dstChart sw -
      localCoordRep F₁ B.srcChart B.dstChart sw
    let g23 := fun sw => localCoordRep F₃ B.srcChart B.dstChart sw -
      localCoordRep F₂ B.srcChart B.dstChart sw
    have hg12 : ContDiffAt ℝ m g12 (s, w) :=
      ((sm2.2 _ _ s w (c12.1 s hs hsd w hwd)).sub
        (sm1.2 _ _ s w (hB1 s hs hsd w hwd))).of_le (by exact_mod_cast le_top)
    have hg23 : ContDiffAt ℝ m g23 (s, w) :=
      ((sm3.2 _ _ s w (c23.1 s hs hsd w hwd)).sub
        (sm2.2 _ _ s w (c12.1 s hs hsd w hwd))).of_le (by exact_mod_cast le_top)
    have hsum : (fun sw => localCoordRep F₃ B.srcChart B.dstChart sw -
        localCoordRep F₁ B.srcChart B.dstChart sw) = g23 + g12 := by ext sw; simp [g12, g23]
    rw [hsum, iteratedFDeriv_add_apply hg23 hg12]
    calc ‖iteratedFDeriv ℝ m g23 (s, w) + iteratedFDeriv ℝ m g12 (s, w)‖
        ≤ ‖iteratedFDeriv ℝ m g23 (s, w)‖ + ‖iteratedFDeriv ℝ m g12 (s, w)‖ := norm_add_le _ _
      _ < ε₂ + ε₁ := add_lt_add (c23.2 s hs hsd w hwd m hm) (c12.2 s hs hsd w hwd m hm)
      _ = ε₁ + ε₂ := add_comm _ _
  exact ⟨fun B hB => step (hfwd B hB) (h12.1 B hB) (h23.1 B hB)
      Φ₁.smooth_toFun Φ₂.smooth_toFun Φ₃.smooth_toFun,
    fun B hB => step (hinv B hB) (h12.2 B hB) (h23.2 B hB)
      Φ₁.smooth_invFun Φ₂.smooth_invFun Φ₃.smooth_invFun⟩

private lemma inCInftyNhds_refl {n k : ℕ} (Φ : SmoothDiffFamily n k) (r : ℕ) {ε : ℝ} (hε : 0 < ε)
    {fwdBoxes invBoxes : List (ChartBox n k)}
    (hfwd : ∀ B ∈ fwdBoxes, BoxMapsInto (fun s => (Φ.fam s).toFun) B)
    (hinv : ∀ B ∈ invBoxes, BoxMapsInto (fun s => (Φ.fam s).invFun) B) :
    InCInftyNhds Φ Φ r ε fwdBoxes invBoxes :=
  ⟨fun B hB => ⟨hfwd B hB, fun _ _ _ _ _ _ _ => by simp [sub_self, iteratedFDeriv_fun_zero, hε]⟩,
   fun B hB => ⟨hinv B hB, fun _ _ _ _ _ _ _ => by simp [sub_self, iteratedFDeriv_fun_zero, hε]⟩⟩

private lemma inCInftyNhds_mono {n k : ℕ} {Φ Ψ : SmoothDiffFamily n k}
    {r₁ r₂ : ℕ} {ε₁ ε₂ : ℝ} {f₁ f₂ i₁ i₂ : List (ChartBox n k)}
    (hr : r₁ ≤ r₂) (hε : ε₂ ≤ ε₁) (hf : ∀ B ∈ f₁, B ∈ f₂) (hi : ∀ B ∈ i₁, B ∈ i₂)
    (h : InCInftyNhds Φ Ψ r₂ ε₂ f₂ i₂) : InCInftyNhds Φ Ψ r₁ ε₁ f₁ i₁ :=
  ⟨fun B hB => ⟨(h.1 B (hf B hB)).1, fun s hs hsd w hwd m hm =>
      lt_of_lt_of_le ((h.1 B (hf B hB)).2 s hs hsd w hwd m (hm.trans hr)) hε⟩,
   fun B hB => ⟨(h.2 B (hi B hB)).1, fun s hs hsd w hwd m hm =>
      lt_of_lt_of_le ((h.2 B (hi B hB)).2 s hs hsd w hwd m (hm.trans hr)) hε⟩⟩

private def chartRealRep {n k : ℕ} (Φ : SmoothDiffFamily n k) (i : Fin (n + 1))
    (sx : (Fin k → ℝ) × (Fin (2 * n) → ℝ)) : Fin (2 * n) → ℝ :=
  cEquiv n (localCoordRep (fun s => (Φ.fam s).toFun) i i (sx.1, (cEquiv n).symm sx.2))

private def dispMat {n k : ℕ} (Φ : SmoothDiffFamily n k) (i : Fin (n + 1))
    (s : Fin k → ℝ) (w : Fin n → ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  jacMat (chartRealRep Φ i) (s, cEquiv n w) - 1

private def ChartGoodOn (n k : ℕ) (i : Fin (n + 1)) (Φ : SmoothDiffFamily n k) : Prop :=
  ∀ s ∈ paramCube k, ∀ w : Fin n → ℂ, ‖w‖ ≤ 1 →
    (Φ.fam s).toFun (cpChartInv n i w) = cpChartInv n i w →
      2 * n - 1 ≤ (dispMat Φ i s w).rank

private def goodFamilies (n k : ℕ) : Set (SmoothDiffFamily n k) :=
  {Φ | ∀ i : Fin (n + 1), ChartGoodOn n k i Φ}

private lemma dispMat_entry_sub_bound {n k : ℕ} (Φ Ψ : SmoothDiffFamily n k)
    (i : Fin (n + 1)) (s : Fin k → ℝ) (w : Fin n → ℂ) (a b : Fin (2 * n))
    (hΦ : (Φ.fam s).toFun (cpChartInv n i w) ∈ cpChartDom n i)
    (hΨ : (Ψ.fam s).toFun (cpChartInv n i w) ∈ cpChartDom n i) :
    |dispMat Ψ i s w a b - dispMat Φ i s w a b| ≤
      ‖(cEquiv n).toContinuousLinearMap‖ * ‖(cEquiv n).symm.toContinuousLinearMap‖ *
        ‖iteratedFDeriv ℝ 1
          (fun sw => localCoordRep (fun s' => (Ψ.fam s').toFun) i i sw -
            localCoordRep (fun s' => (Φ.fam s').toFun) i i sw) (s, w)‖ := by
  let g₁ := localCoordRep (fun s' => (Φ.fam s').toFun) i i
  let g₂ := localCoordRep (fun s' => (Ψ.fam s').toFun) i i
  let dg := fun sw => g₂ sw - g₁ sw
  let ub : Fin n → ℂ := (cEquiv n).symm (Pi.single b 1)
  have h1 : HasFDerivAt (chartRealRep Φ i)
      ((cEquiv n).toContinuousLinearMap.comp ((fderiv ℝ g₁ (s, w)).comp
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((cEquiv n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)))))
      (s, cEquiv n w) := by
    have hg1 : HasFDerivAt g₁ (fderiv ℝ g₁ (s, w)) (s, (cEquiv n).symm (cEquiv n w)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ((Φ.smooth_toFun.2 i i s w hΦ).differentiableAt (by simp)).hasFDerivAt
    have harg : HasFDerivAt
        (fun sx : (Fin k → ℝ) × (Fin (2 * n) → ℝ) => (sx.1, (cEquiv n).symm sx.2))
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((cEquiv n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)))
        (s, cEquiv n w) :=
      hasFDerivAt_fst.prodMk
        ((cEquiv n).symm.toContinuousLinearMap.hasFDerivAt.comp (s, cEquiv n w) hasFDerivAt_snd)
    exact (cEquiv n).toContinuousLinearMap.hasFDerivAt.comp (s, cEquiv n w)
      (HasFDerivAt.comp (g := g₁) (s, cEquiv n w) hg1 harg)
  have h2 : HasFDerivAt (chartRealRep Ψ i)
      ((cEquiv n).toContinuousLinearMap.comp ((fderiv ℝ g₂ (s, w)).comp
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((cEquiv n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)))))
      (s, cEquiv n w) := by
    have hg2 : HasFDerivAt g₂ (fderiv ℝ g₂ (s, w)) (s, (cEquiv n).symm (cEquiv n w)) := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ((Ψ.smooth_toFun.2 i i s w hΨ).differentiableAt (by simp)).hasFDerivAt
    have harg : HasFDerivAt
        (fun sx : (Fin k → ℝ) × (Fin (2 * n) → ℝ) => (sx.1, (cEquiv n).symm sx.2))
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((cEquiv n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)))
        (s, cEquiv n w) :=
      hasFDerivAt_fst.prodMk
        ((cEquiv n).symm.toContinuousLinearMap.hasFDerivAt.comp (s, cEquiv n w) hasFDerivAt_snd)
    exact (cEquiv n).toContinuousLinearMap.hasFDerivAt.comp (s, cEquiv n w)
      (HasFDerivAt.comp (g := g₂) (s, cEquiv n w) hg2 harg)
  have hdg : fderiv ℝ dg (s, w) = fderiv ℝ g₂ (s, w) - fderiv ℝ g₁ (s, w) :=
    (((Ψ.smooth_toFun.2 i i s w hΨ).differentiableAt (by simp)).hasFDerivAt.sub
      ((Φ.smooth_toFun.2 i i s w hΦ).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hentry : dispMat Ψ i s w a b - dispMat Φ i s w a b =
      (cEquiv n (fderiv ℝ dg (s, w) (0, ub))) a := by
    dsimp only [dispMat, Matrix.sub_apply, jacMat]
    rw [sub_sub_sub_cancel_right, h1.fderiv, h2.fderiv, hdg]
    simp [ub, map_sub]
  rw [hentry]
  have hsb : ‖(Pi.single b (1 : ℝ) : Fin (2 * n) → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun c => by by_cases hcb : c = b <;> simp [hcb]
  have hub : ‖((0 : Fin k → ℝ), ub)‖ ≤ ‖(cEquiv n).symm.toContinuousLinearMap‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((cEquiv n).symm.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hsb (norm_nonneg _)).trans (mul_one _).le)
  calc |(cEquiv n (fderiv ℝ dg (s, w) (0, ub))) a|
      ≤ ‖cEquiv n (fderiv ℝ dg (s, w) (0, ub))‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ a
    _ ≤ ‖(cEquiv n).toContinuousLinearMap‖ * ‖fderiv ℝ dg (s, w) (0, ub)‖ :=
        (cEquiv n).toContinuousLinearMap.le_opNorm _
    _ ≤ ‖(cEquiv n).toContinuousLinearMap‖ * (‖fderiv ℝ dg (s, w)‖ * ‖((0 : Fin k → ℝ), ub)‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ dg (s, w)).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖(cEquiv n).toContinuousLinearMap‖ *
          (‖fderiv ℝ dg (s, w)‖ * ‖(cEquiv n).symm.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [← norm_iteratedFDeriv_one]; dsimp only [dg, g₂, g₁]; ring

private lemma chartGoodOn_isCInftyOpen {n k : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    IsCInftyOpen n k {Φ | ChartGoodOn n k i Φ} := by
  intro Φ hΦ
  have hm1 : 1 ≤ 2 * n := by omega
  let K : Set ((Fin k → ℝ) × (Fin n → ℂ)) :=
    paramCube k ×ˢ Metric.closedBall (0 : Fin n → ℂ) 1
  have hKc : IsCompact K := (paramCube_isCompact k).prod (isCompact_closedBall 0 1)
  have hlocal : ∀ sw : K, ∃ (B : ChartBox n k) (ε : ℝ),
      0 < B.radius ∧ 0 < ε ∧ BoxMapsInto (fun s => (Φ.fam s).toFun) B ∧
      ∀ Ψ : SmoothDiffFamily n k,
        BoxCrClose (fun s => (Φ.fam s).toFun) (fun s => (Ψ.fam s).toFun) B 1 ε →
        ∀ s ∈ paramCube k, dist s sw.1.1 ≤ B.radius →
          ∀ w : Fin n → ℂ, ‖w‖ ≤ 1 → dist w sw.1.2 ≤ B.radius →
            (Ψ.fam s).toFun (cpChartInv n i w) = cpChartInv n i w →
              2 * n - 1 ≤ (dispMat Ψ i s w).rank := by
    rintro ⟨⟨s₀, w₀⟩, hs₀, hw₀⟩
    have hw₀1 : ‖w₀‖ ≤ 1 := by simpa using hw₀
    by_cases hdom : (Φ.fam s₀).toFun (cpChartInv n i w₀) ∈ cpChartDom n i
    · by_cases hfix : (Φ.fam s₀).toFun (cpChartInv n i w₀) = cpChartInv n i w₀
      · obtain ⟨α, β, hα, hβ, hdet0⟩ :=
          (rank_ge_sub_one_iff hm1 (dispMat Φ i s₀ w₀)).mp (hΦ s₀ hs₀ w₀ hw₀1 hfix)
        set Ceq : ℝ :=
          ‖(cEquiv n).toContinuousLinearMap‖ * ‖(cEquiv n).symm.toContinuousLinearMap‖ + 1
        have hCeq : 0 < Ceq := by positivity
        let detSub : (Fin (2 * n) → Fin (2 * n) → ℝ) → ℝ :=
          fun M => ((Matrix.of M).submatrix α β).det
        have hdet_cont : Continuous detSub := by
          have hfn : detSub = fun M =>
              ∑ σ : Equiv.Perm (Fin (2 * n - 1)), (Equiv.Perm.sign σ : ℝ) *
                ∏ t : Fin (2 * n - 1), M (α (σ t)) (β t) := by
            ext M; simp [detSub, Matrix.det_apply']
          rw [hfn]
          exact continuous_finsetSum _ fun σ _ => continuous_const.mul
            (continuous_finsetProd _ fun t _ =>
              (continuous_apply (β t)).comp (continuous_apply (α (σ t))))
        let rawDisp : (Fin k → ℝ) × (Fin n → ℂ) → (Fin (2 * n) → Fin (2 * n) → ℝ) :=
          fun sw a b => dispMat Φ i sw.1 sw.2 a b
        set M₀ : Fin (2 * n) → Fin (2 * n) → ℝ := rawDisp (s₀, w₀)
        obtain ⟨η, hη, hη_sub⟩ :=
          Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage hdet_cont) M₀ hdet0
        let domO : Set ((Fin k → ℝ) × (Fin n → ℂ)) :=
          (fun sw => (Φ.fam sw.1).toFun (cpChartInv n i sw.2)) ⁻¹' cpChartDom n i
        have hdomO : IsOpen domO :=
          (cpChartDom_isOpen n i).preimage (Φ.smooth_toFun.1.comp
            (continuous_fst.prodMk ((cpChartInv_continuous n i).comp continuous_snd)))
        have hdisp_ca : ContinuousAt rawDisp (s₀, w₀) := by
          refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => ?_
          have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (chartRealRep Φ i) (s₀, cEquiv n w₀) := by
            have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (localCoordRep (fun s => (Φ.fam s).toFun) i i)
                (s₀, (cEquiv n).symm (cEquiv n w₀)) := by
              rw [ContinuousLinearEquiv.symm_apply_apply]; exact Φ.smooth_toFun.2 i i s₀ w₀ hdom
            have harg : ContDiffAt ℝ (⊤ : ℕ∞)
                (fun sx : (Fin k → ℝ) × (Fin (2 * n) → ℝ) => (sx.1, (cEquiv n).symm sx.2))
                (s₀, cEquiv n w₀) :=
              contDiffAt_fst.prodMk
                ((cEquiv n).symm.contDiff.contDiffAt.comp (s₀, cEquiv n w₀) contDiffAt_snd)
            exact (cEquiv n).contDiff.contDiffAt.comp (s₀, cEquiv n w₀)
              (ContDiffAt.comp (g := localCoordRep (fun s => (Φ.fam s).toFun) i i)
                (s₀, cEquiv n w₀) h1 harg)
          have h1le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
          obtain ⟨V₁, hV₁n, hV₁cd⟩ := hcd.contDiffOn h1le (by simp)
          obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.mem_nhds_iff.mp hV₁n
          have hfc :=
            (hV₁cd.mono hbr₁).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (le_refl 1)
          have hfdc : ContinuousAt (fderiv ℝ (chartRealRep Φ i)) (s₀, cEquiv n w₀) :=
            hfc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
          have hemb : Continuous (fun sw : (Fin k → ℝ) × (Fin n → ℂ) => (sw.1, cEquiv n sw.2)) :=
            continuous_fst.prodMk ((cEquiv n).continuous.comp continuous_snd)
          exact ((continuous_apply a).continuousAt.comp
            ((ContinuousAt.comp (g := fderiv ℝ (chartRealRep Φ i)) (x := (s₀, w₀)) hfdc
              hemb.continuousAt).clm_apply continuousAt_const)).sub continuousAt_const
        obtain ⟨ρ₀, hρ₀, hρ_ok⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (hdomO.mem_nhds (show (s₀, w₀) ∈ domO from hdom))
            (hdisp_ca.tendsto (Metric.ball_mem_nhds M₀ (half_pos hη))))
        have hbox : ∀ s, dist s s₀ ≤ ρ₀ / 2 → ∀ w, dist w w₀ ≤ ρ₀ / 2 →
            (s, w) ∈ Metric.ball (s₀, w₀) ρ₀ := fun _ hs _ hw =>
          by
            rw [Metric.mem_ball, Prod.dist_eq]
            exact max_lt (lt_of_le_of_lt hs (half_lt_self hρ₀))
              (lt_of_le_of_lt hw (half_lt_self hρ₀))
        refine ⟨⟨s₀, w₀, ρ₀ / 2, i, i⟩, η / (2 * Ceq), half_pos hρ₀, div_pos hη (by positivity),
          fun s _ hs w hw => (hρ_ok (hbox s hs w hw)).1,
          fun Ψ hcl s hs hsd w _ hwd _ => ?_⟩
        have hsw_b := hbox s hsd w hwd
        let rawΨ : Fin (2 * n) → Fin (2 * n) → ℝ := fun a b => dispMat Ψ i s w a b
        have hd1 : dist rawΨ (rawDisp (s, w)) < η / 2 := by
          rw [dist_pi_lt_iff (half_pos hη)]; intro a
          rw [dist_pi_lt_iff (half_pos hη)]; intro b
          rw [Real.dist_eq]
          have hbd := dispMat_entry_sub_bound Φ Ψ i s w a b
            (hρ_ok hsw_b).1 (hcl.1 s hs hsd w hwd)
          have hlt := mul_lt_mul_of_pos_left (hcl.2 s hs hsd w hwd 1 (le_refl 1)) hCeq
          rw [show Ceq * (η / (2 * Ceq)) = η / 2 by field_simp] at hlt
          have hle_c : ‖(cEquiv n).toContinuousLinearMap‖ *
              ‖(cEquiv n).symm.toContinuousLinearMap‖ ≤ Ceq := by dsimp [Ceq]; linarith
          exact lt_of_le_of_lt
            (hbd.trans (mul_le_mul_of_nonneg_right hle_c (norm_nonneg _))) hlt
        exact (rank_ge_sub_one_iff hm1 _).mpr ⟨α, β, hα, hβ,
          hη_sub (lt_of_le_of_lt (dist_triangle rawΨ (rawDisp (s, w)) M₀)
            (by have h2 : dist (rawDisp (s, w)) M₀ < η / 2 := (hρ_ok hsw_b).2; linarith))⟩
      · set η : ℝ := ‖localCoordRep (fun s => (Φ.fam s).toFun) i i (s₀, w₀) - w₀‖
        have hη : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hfix (by
          dsimp [localCoordRep] at h; rw [← cpChartInv_chart n i hdom, h]))
        let domO : Set ((Fin k → ℝ) × (Fin n → ℂ)) :=
          (fun sw => (Φ.fam sw.1).toFun (cpChartInv n i sw.2)) ⁻¹' cpChartDom n i
        have hdomO : IsOpen domO :=
          (cpChartDom_isOpen n i).preimage (Φ.smooth_toFun.1.comp
            (continuous_fst.prodMk ((cpChartInv_continuous n i).comp continuous_snd)))
        have hca :=
          ((Φ.smooth_toFun.2 i i s₀ w₀ hdom).continuousAt.sub continuousAt_snd).norm
        obtain ⟨ρ₀, hρ₀, hρ_ok⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (hdomO.mem_nhds (show (s₀, w₀) ∈ domO from hdom))
            (hca.tendsto (Ioi_mem_nhds (half_lt_self hη))))
        have hbox : ∀ s, dist s s₀ ≤ ρ₀ / 2 → ∀ w, dist w w₀ ≤ ρ₀ / 2 →
            (s, w) ∈ Metric.ball (s₀, w₀) ρ₀ := fun _ hs _ hw =>
          by
            rw [Metric.mem_ball, Prod.dist_eq]
            exact max_lt (lt_of_le_of_lt hs (half_lt_self hρ₀))
              (lt_of_le_of_lt hw (half_lt_self hρ₀))
        refine ⟨⟨s₀, w₀, ρ₀ / 2, i, i⟩, η / 2, half_pos hρ₀, half_pos hη,
          fun s _ hs w hw => (hρ_ok (hbox s hs w hw)).1,
          fun Ψ hcl s hs hsd w _ hwd hΨfix => False.elim ?_⟩
        have h0 := hcl.2 s hs hsd w hwd 0 (Nat.zero_le 1)
        rw [norm_iteratedFDeriv_zero,
          show localCoordRep (fun s' => (Ψ.fam s').toFun) i i (s, w) = w by
            simp [localCoordRep, hΨfix, cpChart_inv], norm_sub_rev] at h0
        have h2 : η / 2 < ‖localCoordRep (fun s' => (Φ.fam s').toFun) i i (s, w) - w‖ :=
          (hρ_ok (hbox s hsd w hwd)).2
        dsimp only at h0; linarith
    · obtain ⟨j, hj, _⟩ := cp_covered_by_unit_balls n ((Φ.fam s₀).toFun (cpChartInv n i w₀))
      have hij : i ≠ j := fun h => hdom (h ▸ hj)
      obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hij
      have hcoord0 : localCoordRep (fun s => (Φ.fam s).toFun) i j (s₀, w₀) k₀ = 0 := by
        dsimp only [localCoordRep]
        exact Quotient.inductionOn ((Φ.fam s₀).toFun (cpChartInv n i w₀))
          (fun z hq0 => by
            have hzi : z.1 i = 0 := Classical.not_not.mp fun h => hq0 (mem_cpChartDom_mk.mpr h)
            change z.1 (j.succAbove k₀) / z.1 j = 0
            rw [hk₀, hzi, zero_div]) hdom
      let domO : Set ((Fin k → ℝ) × (Fin n → ℂ)) :=
        (fun sw => (Φ.fam sw.1).toFun (cpChartInv n i sw.2)) ⁻¹' cpChartDom n j
      have hdomO : IsOpen domO :=
        (cpChartDom_isOpen n j).preimage (Φ.smooth_toFun.1.comp
          (continuous_fst.prodMk ((cpChartInv_continuous n i).comp continuous_snd)))
      have hca := ((continuous_apply k₀).continuousAt.comp
        (Φ.smooth_toFun.2 i j s₀ w₀ hj).continuousAt).norm
      obtain ⟨ρ₀, hρ₀, hρ_ok⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (hdomO.mem_nhds (show (s₀, w₀) ∈ domO from hj)) (hca.tendsto (by
          change _ ∈ 𝓝 ‖localCoordRep (fun s => (Φ.fam s).toFun) i j (s₀, w₀) k₀‖
          rw [hcoord0, norm_zero]; exact Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
      have hbox : ∀ s, dist s s₀ ≤ ρ₀ / 2 → ∀ w, dist w w₀ ≤ ρ₀ / 2 →
          (s, w) ∈ Metric.ball (s₀, w₀) ρ₀ := fun _ hs _ hw =>
        by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (lt_of_le_of_lt hs (half_lt_self hρ₀))
            (lt_of_le_of_lt hw (half_lt_self hρ₀))
      refine ⟨⟨s₀, w₀, ρ₀ / 2, i, j⟩, 1 / 4, half_pos hρ₀, by norm_num,
        fun s _ hs w hw => (hρ_ok (hbox s hs w hw)).1,
        fun Ψ hcl s hs hsd w hw1 hwd hΨfix => False.elim ?_⟩
      have h0 := hcl.2 s hs hsd w hwd 0 (Nat.zero_le 1)
      rw [norm_iteratedFDeriv_zero] at h0
      have hk_diff := lt_of_le_of_lt (norm_le_pi_norm _ k₀) h0
      have htri := norm_add_le
        (localCoordRep (fun s' => (Ψ.fam s').toFun) i j (s, w) k₀ -
          localCoordRep (fun s' => (Φ.fam s').toFun) i j (s, w) k₀)
        (localCoordRep (fun s' => (Φ.fam s').toFun) i j (s, w) k₀)
      rw [sub_add_cancel] at htri
      have hk_lt : ‖localCoordRep (fun s' => (Ψ.fam s').toFun) i j (s, w) k₀‖ < (1 / 2 : ℝ) := by
        have h2 : ‖localCoordRep (fun s' => (Φ.fam s').toFun) i j (s, w) k₀‖ < 1 / 4 :=
          (hρ_ok (hbox s hsd w hwd)).2
        have hd' : ‖localCoordRep (fun s' => (Ψ.fam s').toFun) i j (s, w) k₀ -
            localCoordRep (fun s' => (Φ.fam s').toFun) i j (s, w) k₀‖ < 1 / 4 := hk_diff
        linarith
      have hdomj : cpChartInv n i w ∈ cpChartDom n j := by
        rw [← hΨfix]; exact hcl.1 s hs hsd w hwd
      have hval : localCoordRep (fun s' => (Ψ.fam s').toFun) i j (s, w) k₀ =
          ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) w) j)⁻¹ := by
        simp only [localCoordRep, hΨfix]
        change (i.insertNth (α := fun _ => ℂ) (1 : ℂ) w) (j.succAbove k₀) /
          (i.insertNth (α := fun _ => ℂ) (1 : ℂ) w) j = _
        rw [hk₀, Fin.insertNth_apply_same, one_div]
      obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hij.symm
      have hnj : ‖(i.insertNth (α := fun _ => ℂ) (1 : ℂ) w) j‖ ≤ 1 := by
        rw [← hk₁, Fin.insertNth_apply_succAbove]
        exact (norm_le_pi_norm w k₁).trans hw1
      have hge1 : (1 : ℝ) ≤ ‖localCoordRep (fun s' => (Ψ.fam s').toFun) i j (s, w) k₀‖ := by
        rw [hval, norm_inv]
        exact (one_le_inv₀ (norm_pos_iff.mpr (mem_cpChartDom_mk.mp hdomj))).mpr hnj
      linarith
  choose B ε hBr hε hBmap hBok using hlocal
  obtain ⟨sf, hsf⟩ := (isCompact_iff_isCompact_univ.mp hKc).elim_finite_subcover
    (fun x : K => Subtype.val ⁻¹' Metric.ball x.1 (B x).radius)
    (fun _ => Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hBr x)⟩)
  let pt0 : K := ⟨(fun _ => 0, 0), fun _ => ⟨le_refl 0, zero_le_one⟩,
    Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨x₁, hx₁, _⟩ := mem_iUnion₂.mp (hsf (mem_univ pt0))
  obtain ⟨x₀, _, hmin⟩ := sf.exists_min_image ε ⟨x₁, hx₁⟩
  let fwd : List (ChartBox n k) := sf.toList.map B
  refine ⟨1, ε x₀, fwd, [], hε x₀, fun B' hB' => ?_,
    fun _ h => False.elim (List.not_mem_nil h), fun Ψ hnhds s hs w hw1 hfix => ?_⟩
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB'; exact hBmap x
  · obtain ⟨x, hx, hswx⟩ := mem_iUnion₂.mp (hsf (mem_univ ⟨(s, w), hs, by simpa using hw1⟩))
    have hcl0 := hnhds.1 (B x) (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
    have hcl : BoxCrClose (fun s' => (Φ.fam s').toFun) (fun s' => (Ψ.fam s').toFun)
        (B x) 1 (ε x) :=
      ⟨hcl0.1, fun s' hs' hsd' w' hwd' m hm =>
        lt_of_lt_of_le (hcl0.2 s' hs' hsd' w' hwd' m hm) (hmin x hx)⟩
    have hd : max (dist s x.1.1) (dist w x.1.2) < (B x).radius := by
      have h1 : dist (s, w) x.1 < (B x).radius := hswx
      rwa [Prod.dist_eq] at h1
    exact hBok x Ψ hcl s hs (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hd))
      w hw1 (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hd)) hfix

private lemma isCInftyOpen_inter {n k : ℕ} {G₁ G₂ : Set (SmoothDiffFamily n k)}
    (h1 : IsCInftyOpen n k G₁) (h2 : IsCInftyOpen n k G₂) :
    IsCInftyOpen n k (G₁ ∩ G₂) := by
  rintro Φ ⟨hΦ1, hΦ2⟩
  obtain ⟨r₁, ε₁, f₁, i₁, hε₁, hf₁, hi₁, hsub₁⟩ := h1 Φ hΦ1
  obtain ⟨r₂, ε₂, f₂, i₂, hε₂, hf₂, hi₂, hsub₂⟩ := h2 Φ hΦ2
  exact ⟨max r₁ r₂, min ε₁ ε₂, f₁ ++ f₂, i₁ ++ i₂, lt_min hε₁ hε₂,
    fun B hB => (List.mem_append.mp hB).elim (hf₁ B) (hf₂ B),
    fun B hB => (List.mem_append.mp hB).elim (hi₁ B) (hi₂ B),
    fun Ψ hΨ =>
      ⟨hsub₁ Ψ (inCInftyNhds_mono (le_max_left _ _) (min_le_left _ _)
        (fun _ h => List.mem_append_left f₂ h) (fun _ h => List.mem_append_left i₂ h) hΨ),
       hsub₂ Ψ (inCInftyNhds_mono (le_max_right _ _) (min_le_right _ _)
        (fun _ h => List.mem_append_right f₁ h) (fun _ h => List.mem_append_right i₁ h) hΨ)⟩⟩

private lemma prefixGood_isCInftyOpen {n k : ℕ} (hn : 1 ≤ n) :
    ∀ t : ℕ, IsCInftyOpen n k {Φ | ∀ i : Fin (n + 1), (i : ℕ) < t → ChartGoodOn n k i Φ}
  | 0 => fun _ _ => ⟨0, 1, [], [], one_pos,
      fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h),
      fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | t + 1 => by
    by_cases ht : t < n + 1
    · have heq : {Φ | ∀ i : Fin (n + 1), (i : ℕ) < t + 1 → ChartGoodOn n k i Φ} =
          {Φ | ∀ i : Fin (n + 1), (i : ℕ) < t → ChartGoodOn n k i Φ} ∩
          {Φ | ChartGoodOn n k ⟨t, ht⟩ Φ} := by
        ext Φ
        refine ⟨fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨t, ht⟩ (Nat.lt_succ_self t)⟩,
          fun ⟨h1, h2⟩ i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq'
        · exact h1 i hlt
        · rwa [show i = ⟨t, ht⟩ from Fin.ext heq']
      rw [heq]
      exact isCInftyOpen_inter (prefixGood_isCInftyOpen hn t)
        (chartGoodOn_isCInftyOpen hn ⟨t, ht⟩)
    · have heq : {Φ | ∀ i : Fin (n + 1), (i : ℕ) < t + 1 → ChartGoodOn n k i Φ} =
          {Φ | ∀ i : Fin (n + 1), (i : ℕ) < t → ChartGoodOn n k i Φ} := by
        ext Φ
        exact ⟨fun h i hi => h i (Nat.lt_succ_of_lt hi),
          fun h i _ => h i (lt_of_lt_of_le i.2 (by omega))⟩
      rw [heq]
      exact prefixGood_isCInftyOpen hn t

private lemma goodFamilies_isCInftyOpen {n k : ℕ} (hn : 1 ≤ n) :
    IsCInftyOpen n k (goodFamilies n k) := by
  have heq : goodFamilies n k =
      {Φ | ∀ i : Fin (n + 1), (i : ℕ) < n + 1 → ChartGoodOn n k i Φ} := by
    ext Φ; exact ⟨fun h i _ => h i, fun h i => h i i.2⟩
  rw [heq]
  exact prefixGood_isCInftyOpen hn (n + 1)

private lemma goodFamilies_isCInftyDense {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 3) :
    IsCInftyDense n k (goodFamilies n k) := by
  intro Φ r ε fwdBoxes invBoxes hε hfwd hinv
  have hm2 : 2 ≤ 2 * n := by omega
  set η : ℝ := ε / ((n : ℝ) + 3)
  have hη : 0 < η := div_pos hε (by positivity)
  have hstep : ∀ t : ℕ, t ≤ n + 1 →
      ∃ Ψ : SmoothDiffFamily n k,
        (∀ i : Fin (n + 1), (i : ℕ) < t → ChartGoodOn n k i Ψ) ∧
        InCInftyNhds Φ Ψ r (((t : ℝ) + 1) * η) fwdBoxes invBoxes := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨Φ, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
        by simpa using inCInftyNhds_refl Φ r hη hfwd hinv⟩
    | succ t ih =>
      obtain ⟨Ψ, hΨprev, hΨnhds⟩ := ih (by omega)
      let i : Fin (n + 1) := ⟨t, by omega⟩
      obtain ⟨δ₀, P, _, hP_to, hP_fix, hP_in, ⟨δ₃, hδ₃, _, hmv₃⟩, hP_nhds⟩ :=
        bump_perturbation_exists n k i
      obtain ⟨δ₁, hδ₁, hle₁, hclose₁⟩ := hP_nhds Ψ r η fwdBoxes invBoxes hη
        (fun B hB => (hΨnhds.1 B hB).1) (fun B hB => (hΨnhds.2 B hB).1)
      obtain ⟨r_p, ε_p, f_p, i_p, hε_p, hf_p, hi_p, hopen_p⟩ :=
        prefixGood_isCInftyOpen hn t Ψ hΨprev
      obtain ⟨δ₂, hδ₂, _, hclose₂⟩ := hP_nhds Ψ r_p ε_p f_p i_p hε_p hf_p hi_p
      set δ : ℝ := min δ₁ (min δ₂ δ₃)
      have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
      let V : Set ((Fin k → ℝ) × (Fin (2 * n) → ℝ)) :=
        {sx | (Ψ.fam sx.1).toFun (cpChartInv n i ((cEquiv n).symm sx.2)) ∈ cpChartDom n i ∧
          ‖localCoordRep (fun s => (Ψ.fam s).toFun) i i (sx.1, (cEquiv n).symm sx.2)‖ < 2}
      have hVo : IsOpen V := by
        let D : Set ((Fin k → ℝ) × (Fin (2 * n) → ℝ)) :=
          (fun sx => (Ψ.fam sx.1).toFun (cpChartInv n i ((cEquiv n).symm sx.2))) ⁻¹'
            cpChartDom n i
        have hDo : IsOpen D :=
          (cpChartDom_isOpen n i).preimage (Ψ.smooth_toFun.1.comp (continuous_fst.prodMk
            ((cpChartInv_continuous n i).comp ((cEquiv n).symm.continuous.comp continuous_snd))))
        have hc : ContinuousOn
            (fun sx : (Fin k → ℝ) × (Fin (2 * n) → ℝ) =>
              ‖localCoordRep (fun s => (Ψ.fam s).toFun) i i (sx.1, (cEquiv n).symm sx.2)‖) D :=
          fun sx hsx => ((ContinuousAt.comp
            (f := fun sx' : (Fin k → ℝ) × (Fin (2 * n) → ℝ) => (sx'.1, (cEquiv n).symm sx'.2))
            (x := sx) (Ψ.smooth_toFun.2 i i sx.1 ((cEquiv n).symm sx.2) hsx).continuousAt
            (continuousAt_fst.prodMk ((cEquiv n).symm.continuous.continuousAt.comp (x := sx)
              continuousAt_snd))).norm).continuousWithinAt
        exact hc.isOpen_inter_preimage hDo isOpen_Iio
      have hφ_cd : ContDiffOn ℝ 2 (chartRealRep Ψ i) V := fun sx hsx => by
        have harg : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun sx' : (Fin k → ℝ) × (Fin (2 * n) → ℝ) => (sx'.1, (cEquiv n).symm sx'.2)) sx :=
          contDiffAt_fst.prodMk ((cEquiv n).symm.contDiff.contDiffAt.comp sx contDiffAt_snd)
        exact (((cEquiv n).contDiff.contDiffAt.comp sx
          (ContDiffAt.comp sx (Ψ.smooth_toFun.2 i i sx.1 ((cEquiv n).symm sx.2) hsx.1)
            harg)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
      have hφ_inv : ∀ sx ∈ V, IsUnit (jacMat (chartRealRep Ψ i) sx).det := fun ⟨s, x⟩ hsx => by
        have hu := diffeo_jac_isUnit Ψ i (s := s) (w := (cEquiv n).symm x) hsx.1
        rwa [ContinuousLinearEquiv.apply_symm_apply] at hu
      let bad := {v : Fin (2 * n + 2 * n * (2 * n)) → ℝ |
        let b := (jetFlat (2 * n) v).1
        let L := (jetFlat (2 * n) v).2
        ∃ sx ∈ V,
          chartRealRep Ψ i sx + b + L.mulVec (chartRealRep Ψ i sx) = sx.2 ∧
          ((1 + L) * jacMat (chartRealRep Ψ i) sx - 1).rank ≤ 2 * n - 2}
      have hbad_null : MeasureTheory.volume bad = 0 :=
        schur_jet_null hk hm2 hVo hφ_cd hφ_inv
      have hball_pos : 0 < MeasureTheory.volume
          (Metric.ball (0 : Fin (2 * n + 2 * n * (2 * n)) → ℝ) δ) :=
        Metric.measure_ball_pos MeasureTheory.volume 0 hδ
      have hdiff_ne : (Metric.ball (0 : _) δ \ bad).Nonempty := by
        by_contra hem
        exact hball_pos.ne' (MeasureTheory.measure_mono_null
          (fun v hv => Classical.not_not.mp fun hnb => hem ⟨v, hv, hnb⟩) hbad_null)
      obtain ⟨v, hv_ball, hv_good⟩ := hdiff_ne
      have hvn : ‖v‖ < δ := by simpa using hv_ball
      have hv₁ : ‖v‖ < δ₁ := lt_of_lt_of_le hvn (min_le_left _ _)
      have hv₀ : ‖v‖ < δ₀ := lt_of_lt_of_le hv₁ hle₁
      have hv₂ : ‖v‖ < δ₂ := lt_of_lt_of_le hvn ((min_le_right _ _).trans (min_le_left _ _))
      have hv₃ : ‖v‖ < δ₃ := lt_of_lt_of_le hvn ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨P v Ψ, fun j hj => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq'
        · exact hopen_p (P v Ψ) (hclose₂ v hv₂) j hlt'
        · rw [show j = i from Fin.ext heq']
          intro s hs w hw1 hfix
          have hpre := hP_fix Ψ v hv₀ s w hfix
          have hsxV : (s, cEquiv n w) ∈ V :=
            ⟨by simp only [ContinuousLinearEquiv.symm_apply_apply, hpre]
                exact cpChartInv_mem n i _,
             by simp only [localCoordRep, ContinuousLinearEquiv.symm_apply_apply, hpre,
                  cpChart_inv, hmv₃ v hv₃ w hw1]⟩
          have hrep_ev : chartRealRep (P v Ψ) i =ᶠ[𝓝 (s, cEquiv n w)]
              (fun sx => chartRealRep Ψ i sx + (jetFlat (2 * n) v).1 +
                (jetFlat (2 * n) v).2.mulVec (chartRealRep Ψ i sx)) := by
            filter_upwards [hVo.mem_nhds hsxV] with ⟨s', x'⟩ ⟨hdom', hlt'⟩
            have hdom'' : (Ψ.fam s').toFun (cpChartInv n i ((cEquiv n).symm x')) ∈
                cpChartDom n i := hdom'
            have hlt'' : ‖cpChart n i
                ((Ψ.fam s').toFun (cpChartInv n i ((cEquiv n).symm x')))‖ ≤ 2 := le_of_lt hlt'
            dsimp only [chartRealRep, localCoordRep]
            rw [hP_to Ψ v hv₀, liftChartMap, if_pos hdom'', cpChart_inv,
              hP_in v hv₀ _ hlt'', map_add, ContinuousLinearEquiv.apply_symm_apply]
            abel
          have hdisp_eq : chartRealRep Ψ i (s, cEquiv n w) + (jetFlat (2 * n) v).1 +
              (jetFlat (2 * n) v).2.mulVec (chartRealRep Ψ i (s, cEquiv n w)) = cEquiv n w :=
            hrep_ev.self_of_nhds.symm.trans (by
              simp [chartRealRep, localCoordRep, hfix, cpChart_inv])
          have hjac_eq : jacMat (chartRealRep (P v Ψ) i) (s, cEquiv n w) =
              (1 + (jetFlat (2 * n) v).2) * jacMat (chartRealRep Ψ i) (s, cEquiv n w) := by
            set b := (jetFlat (2 * n) v).1
            set L := (jetFlat (2 * n) v).2
            let T : (Fin (2 * n) → ℝ) →L[ℝ] (Fin (2 * n) → ℝ) :=
              (Matrix.toLin' (1 + L)).toContinuousLinearMap
            have hfn_eq : (fun sx => chartRealRep Ψ i sx + b + L.mulVec (chartRealRep Ψ i sx)) =
                (fun sx => b + T (chartRealRep Ψ i sx)) := by
              ext sx a; simp [T, Matrix.toLin'_apply]; ring
            have hfdΨ :=
              ((hφ_cd.contDiffAt (hVo.mem_nhds hsxV)).differentiableAt (by simp)).hasFDerivAt
            have h1 : HasFDerivAt (fun sx => b + T (chartRealRep Ψ i sx))
                (T.comp (fderiv ℝ (chartRealRep Ψ i) (s, cEquiv n w))) (s, cEquiv n w) :=
              (T.hasFDerivAt.comp _ hfdΨ).const_add b
            rw [← hfn_eq] at h1
            have hfdP := h1.congr_of_eventuallyEq hrep_ev
            ext a c
            simp only [jacMat, hfdP.fderiv, ContinuousLinearMap.comp_apply, T,
              LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
              dotProduct, Matrix.mul_apply]
          have hnot_le : ¬ (dispMat (P v Ψ) i s w).rank ≤ 2 * n - 2 := fun hle =>
            hv_good ⟨(s, cEquiv n w), hsxV, hdisp_eq, by simpa [dispMat, hjac_eq] using hle⟩
          omega
      · have htri := inCInftyNhds_triangle hfwd hinv hΨnhds (hclose₁ v hv₁)
        rwa [show ((t : ℝ) + 1) * η + η = (((t + 1 : ℕ) : ℝ) + 1) * η by push_cast; ring] at htri
  obtain ⟨Ψ, hΨgood, hΨnhds⟩ := hstep (n + 1) (le_refl _)
  have hlt_ε : (((n + 1 : ℕ) : ℝ) + 1) * η ≤ ε := by
    rw [show (((n + 1 : ℕ) : ℝ) + 1) * η =
      (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 3) * ε by dsimp [η]; ring]
    have h1 : (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    simpa using mul_le_mul_of_nonneg_right h1 hε.le
  exact ⟨Ψ, fun i => hΨgood i i.2,
    inCInftyNhds_mono (le_refl r) hlt_ε (fun _ h => h) (fun _ h => h) hΨnhds⟩

private lemma fixSet_locally_inj_real {n k : ℕ} (hn : 1 ≤ n) {Φ : SmoothDiffFamily n k}
    (hΦ : Φ ∈ goodFamilies n k) {s : Fin k → ℝ} (hs : s ∈ paramCube k)
    (p₀ : fixedPointSet n (Φ.fam s)) :
    ∃ (V : Set (fixedPointSet n (Φ.fam s))) (f : fixedPointSet n (Φ.fam s) → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ ContinuousOn f V ∧ InjOn f V := by
  classical
  set m : ℕ := 2 * n
  have hm1 : 1 ≤ m := by omega
  obtain ⟨i, hp₀i, hw₀1⟩ := cp_covered_by_unit_balls n p₀.1
  set w₀ : Fin n → ℂ := cpChart n i p₀.1
  have hw₀_eq : cpChartInv n i w₀ = p₀.1 := cpChartInv_chart n i hp₀i
  have hfix : (Φ.fam s).toFun (cpChartInv n i w₀) = cpChartInv n i w₀ := by
    rw [hw₀_eq]; exact p₀.2
  obtain ⟨α, β, _, hβ, hdet⟩ :=
    (rank_ge_sub_one_iff hm1 (dispMat Φ i s w₀)).mp (hΦ i s hs w₀ hw₀1 hfix)
  let sb : Finset (Fin m) := Finset.univ.image β
  have hsb_card : sb.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hβ, Finset.card_fin]
  obtain ⟨jStar, hj⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ sb).card by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ sb), Finset.card_fin, hsb_card]; omega)
  have hjStar : jStar ∉ sb := (Finset.mem_sdiff.mp hj).2
  have hbeta_cover : ∀ b : Fin m, b ≠ jStar → b ∈ range β := fun b hbj => by
    have hall : insert jStar sb = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_insert_of_notMem hjStar, hsb_card, Fintype.card_fin]; omega)
    rcases Finset.mem_insert.mp (hall.symm ▸ Finset.mem_univ b) with rfl | hbs
    · exact False.elim (hbj rfl)
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hbs; exact ⟨q, hq⟩
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun x => chartRealRep Φ i (s, x) - x
  set x₀ : Fin m → ℝ := cEquiv n w₀
  have hdom : (Φ.fam s).toFun (cpChartInv n i ((cEquiv n).symm x₀)) ∈ cpChartDom n i := by
    rw [ContinuousLinearEquiv.symm_apply_apply, hfix]; exact cpChartInv_mem n i w₀
  have hg_cd : ContDiffAt ℝ 1 g x₀ := by
    have harg : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x : Fin m → ℝ => (s, (cEquiv n).symm x)) x₀ :=
      contDiffAt_const.prodMk ((cEquiv n).symm.contDiff.contDiffAt.comp x₀ contDiffAt_id)
    exact (((cEquiv n).contDiff.contDiffAt.comp x₀
      (ContDiffAt.comp x₀ (Φ.smooth_toFun.2 i i s ((cEquiv n).symm x₀) hdom) harg)).of_le
      (WithTop.coe_le_coe.mpr le_top)).sub contDiffAt_id
  let H : (Fin m → ℝ) → (Fin (m - 1) → ℝ) × ℝ := fun x => (fun t => g x (α t), x jStar)
  have hH_cd : ContDiffAt ℝ 1 H x₀ := by
    have h1 : ContDiffAt ℝ 1 (fun x : Fin m → ℝ => fun t : Fin (m - 1) => g x (α t)) x₀ :=
      contDiffAt_pi.mpr fun t =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ)
          (α t)).contDiff.contDiffAt.comp x₀ hg_cd
    have h2 : ContDiffAt ℝ 1 (fun x : Fin m → ℝ => x jStar) x₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) jStar).contDiff.contDiffAt
    exact h1.prodMk h2
  let M₀ : Matrix (Fin m) (Fin m) ℝ := dispMat Φ i s w₀
  have hg_fderiv : ∀ v : Fin m → ℝ, fderiv ℝ g x₀ v = M₀.mulVec v := fun v => by
    have hF : ContDiffAt ℝ (⊤ : ℕ∞) (chartRealRep Φ i) (s, x₀) := by
      have harg : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun sx : (Fin k → ℝ) × (Fin m → ℝ) => (sx.1, (cEquiv n).symm sx.2)) (s, x₀) :=
        contDiffAt_fst.prodMk ((cEquiv n).symm.contDiff.contDiffAt.comp (s, x₀) contDiffAt_snd)
      exact (cEquiv n).contDiff.contDiffAt.comp (s, x₀)
        (ContDiffAt.comp (g := localCoordRep (fun s' => (Φ.fam s').toFun) i i) (s, x₀)
          (Φ.smooth_toFun.2 i i s ((cEquiv n).symm x₀) hdom) harg)
    have hfd_g : fderiv ℝ g x₀ =
        (fderiv ℝ (chartRealRep Φ i) (s, x₀)).comp (ContinuousLinearMap.inr ℝ _ _) -
          ContinuousLinearMap.id ℝ _ :=
      ((((hF.differentiableAt (by simp)).hasFDerivAt).comp x₀
        ((hasFDerivAt_const s x₀).prodMk (hasFDerivAt_id x₀))).sub (hasFDerivAt_id x₀)).fderiv
    have hv : v = ∑ b : Fin m, v b • Pi.single b (1 : ℝ) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    have hgv : fderiv ℝ g x₀ v =
        (∑ b : Fin m, v b • fderiv ℝ (chartRealRep Φ i) (s, x₀) (0, Pi.single b 1)) - v := by
      rw [hfd_g]
      change (fderiv ℝ (chartRealRep Φ i) (s, x₀)).comp (ContinuousLinearMap.inr ℝ _ _) v - v = _
      refine congrArg (· - v) ?_
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by
        rw [map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    ext a
    rw [hgv, Pi.sub_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M₀, dispMat, jacMat,
      Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul]
    rw [Finset.sum_sub_distrib]
    exact congrArg₂ Sub.sub (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (by simp)
  let Hlin : (Fin m → ℝ) →L[ℝ] (Fin (m - 1) → ℝ) × ℝ := fderiv ℝ H x₀
  have hHlin_apply : ∀ v : Fin m → ℝ, Hlin v = (fun t => (M₀.mulVec v) (α t), v jStar) :=
    fun v => by
      have hfd1 : HasFDerivAt H
          ((ContinuousLinearMap.pi fun t : Fin (m - 1) =>
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (α t)).comp
              (fderiv ℝ g x₀)).prod
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) jStar)) x₀ :=
        (hasFDerivAt_pi.mpr fun t =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (α t)).hasFDerivAt.comp x₀
            (hg_cd.differentiableAt one_ne_zero).hasFDerivAt).prodMk
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) jStar).hasFDerivAt
      change fderiv ℝ H x₀ v = _
      rw [hfd1.fderiv]
      exact Prod.ext (funext fun t => by simp [hg_fderiv]) rfl
  have hHlin_inj : Function.Injective Hlin.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : (fun t => (M₀.mulVec v) (α t), v jStar) = (0, 0) := (hHlin_apply v).symm.trans hv
    have hvj : v jStar = 0 := congrArg Prod.snd hv'
    let u : Fin (m - 1) → ℝ := fun q => v (β q)
    have hAu : (M₀.submatrix α β).mulVec u = 0 := by
      ext t
      have ht : ∑ b : Fin m, M₀ (α t) b * v b = 0 := congrFun (congrArg Prod.fst hv') t
      have hsplit : ∑ b : Fin m, M₀ (α t) b * v b =
          ∑ q : Fin (m - 1), M₀ (α t) (β q) * v (β q) := by
        rw [(Finset.sum_image (f := fun b => M₀ (α t) b * v b) fun _ _ _ _ h => hβ h).symm]
        refine (Finset.sum_subset (Finset.subset_univ sb) fun b _ hnb => ?_).symm
        by_cases hbj : b = jStar
        · rw [hbj, hvj, mul_zero]
        · obtain ⟨q, rfl⟩ := hbeta_cover b hbj
          exact False.elim (hnb (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩))
      rw [hsplit] at ht
      exact ht
    have hu0 : u = 0 := by
      have h1 := congrArg (M₀.submatrix α β)⁻¹.mulVec hAu
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec] at h1
    ext b
    by_cases hbj : b = jStar
    · rw [hbj, hvj]; rfl
    · obtain ⟨q, rfl⟩ := hbeta_cover b hbj
      exact congrFun hu0 q
  have hdim : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ ((Fin (m - 1) → ℝ) × ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]
    omega
  let Heq : (Fin m → ℝ) ≃L[ℝ] ((Fin (m - 1) → ℝ) × ℝ) :=
    (LinearEquiv.ofBijective Hlin.toLinearMap
      ⟨hHlin_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hHlin_inj⟩
    ).toContinuousLinearEquiv
  have hH_fd : HasFDerivAt H (Heq : (Fin m → ℝ) →L[ℝ] _) x₀ :=
    (hH_cd.differentiableAt one_ne_zero).hasFDerivAt
  let eH := hH_cd.toOpenPartialHomeomorph H hH_fd one_ne_zero
  let Ocp : Set (CP n) := cpChartInv n i '' (cEquiv n ⁻¹' eH.source)
  let V : Set (fixedPointSet n (Φ.fam s)) := Subtype.val ⁻¹' Ocp
  let f : fixedPointSet n (Φ.fam s) → ℝ := fun p => cEquiv n (cpChart n i p.1) jStar
  refine ⟨V, f,
    (cpChartInv_isOpenMap n i _ (eH.open_source.preimage (cEquiv n).continuous)).preimage
      continuous_subtype_val,
    ⟨w₀, hH_cd.mem_toOpenPartialHomeomorph_source hH_fd one_ne_zero, hw₀_eq⟩, ?_, ?_⟩
  · have hcp_c : ContinuousOn (fun p : fixedPointSet n (Φ.fam s) => cpChart n i p.1) V :=
      (cpChart_continuousOn n i).comp continuous_subtype_val.continuousOn
        (fun _ ⟨w, _, heq⟩ => heq ▸ cpChartInv_mem n i w)
    exact ((continuous_apply jStar).comp (cEquiv n).continuous).comp_continuousOn hcp_c
  · rintro p₁ ⟨w₁, hw₁, ep₁⟩ p₂ ⟨w₂, hw₂, ep₂⟩ hf_eq
    have hg1 : g (cEquiv n w₁) = 0 := by
      have hf1 : (Φ.fam s).toFun (cpChartInv n i w₁) = cpChartInv n i w₁ := ep₁.symm ▸ p₁.2
      simp [g, chartRealRep, localCoordRep, hf1, cpChart_inv]
    have hg2 : g (cEquiv n w₂) = 0 := by
      have hf2 : (Φ.fam s).toFun (cpChartInv n i w₂) = cpChartInv n i w₂ := ep₂.symm ▸ p₂.2
      simp [g, chartRealRep, localCoordRep, hf2, cpChart_inv]
    have hj12 : cEquiv n w₁ jStar = cEquiv n w₂ jStar := by
      simpa [f, ← ep₁, ← ep₂, cpChart_inv] using hf_eq
    have hHeq : eH (cEquiv n w₁) = eH (cEquiv n w₂) := by
      change H (cEquiv n w₁) = H (cEquiv n w₂); simp [H, hg1, hg2, hj12]
    have hw12 : w₁ = w₂ := (cEquiv n).injective (eH.injOn hw₁ hw₂ hHeq)
    exact Subtype.ext (ep₁.symm.trans (hw12 ▸ ep₂))

private lemma goodFamilies_subset_avoids {n k : ℕ} (hn : 1 ≤ n) (u : CechCocycle2 (CP n)) :
    goodFamilies n k ⊆ familyAvoids n k (fixedPointLineSet n u) := by
  intro Φ hΦ s hs hmem
  apply hmem
  let F : Set (CP n) := fixedPointSet n (Φ.fam s)
  have hFc : IsClosed F := by
    have heq : F = {p : CP n | cpProj n ((Φ.fam s).toFun p) = cpProj n p} := by
      ext p; exact ⟨fun h => congrArg (cpProj n) h, fun h => cpProj_injective n h⟩
    rw [heq]
    exact isClosed_eq ((cpProj_continuous n).comp (Φ.fam s).smooth_toFun.1) (cpProj_continuous n)
  have hFcmp : CompactSpace F :=
    isCompact_iff_compactSpace.mp ((cp_isCompact n).of_isClosed_subset hFc (subset_univ F))
  let projF : F → (Fin (n + 1) → Fin (n + 1) → ℂ) := fun p a b => cpProj n p.1 a b
  have hpf_cont : Continuous projF := (cpProj_continuous n).comp continuous_subtype_val
  have hpf_inj : Function.Injective projF := fun _ _ h =>
    Subtype.ext (cpProj_injective n (Matrix.ext fun a b => congrFun (congrFun h a) b))
  let Y := range projF
  have hYcmp : CompactSpace Y :=
    isCompact_iff_compactSpace.mp (@isCompact_range F _ _ _ hFcmp projF hpf_cont)
  let e : F ≃ₜ Y := @Continuous.homeoOfEquivCompactToT2 F Y _ _ hFcmp _
    (Equiv.ofInjective projF hpf_inj) hpf_cont.rangeFactorization
  have hYloc : ∀ y : Y, ∃ (V : Set Y) (f : Y → ℝ),
      IsOpen V ∧ y ∈ V ∧ ContinuousOn f V ∧ InjOn f V := fun y => by
    obtain ⟨V, f, hVo, hxV, hfc, hfi⟩ := fixSet_locally_inj_real hn hΦ hs (e.symm y)
    exact ⟨e.symm ⁻¹' V, f ∘ e.symm, hVo.preimage e.symm.continuous, hxV,
      hfc.comp e.symm.continuous.continuousOn (fun _ h => h),
      fun _ hy₁ _ hy₂ h => e.symm.injective (hfi hy₁ hy₂ h)⟩
  exact cechZero2_of_hasDimLe1
    (hasDimLe1_of_homeomorph e (@hasDimLe1_of_locally_inj_real Y _ hYcmp hYloc))
    (cechRestrict2 F u)

end MO93151

theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  intro n hn u _
  exact ⟨4, by norm_num, fun k hk =>
    ⟨MO93151.goodFamilies n k,
     MO93151.goodFamilies_subset_avoids hn u,
     MO93151.goodFamilies_isCInftyOpen hn,
     MO93151.goodFamilies_isCInftyDense hn (by omega)⟩⟩
