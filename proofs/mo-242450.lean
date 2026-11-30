import OMAStatements.S_mo_242450

namespace ZetaAux242450

open Set Filter
open scoped Topology BoundedContinuousFunction
open OMA.S_mo_242450

universe u

variable {X : Type u} [TopologicalSpace X]

lemma correction [NormalSpace X] {l u : X → ℝ} {r : ℝ}
    (hl : UpperSemicontinuous l) (hu : LowerSemicontinuous u)
    (hlu : ∀ x, l x ≤ u x) (hr : 0 < r)
    (hb : ∀ x, l x ≤ r ∧ -r ≤ u x) :
    ∃ h : X →ᵇ ℝ, ‖h‖ ≤ r / 4 ∧
      ∀ x, l x ≤ h x + 3 * r / 4 ∧ h x - 3 * r / 4 ≤ u x := by
  let A : Set X := u ⁻¹' Iic (-r / 4)
  let B : Set X := l ⁻¹' Ici (r / 4)
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    change u x ≤ -r / 4 at hxA
    change r / 4 ≤ l x at hxB
    linarith [hlu x]
  obtain ⟨f, hfA, hfB, hf⟩ :=
    exists_continuous_zero_one_of_isClosed (hu.isClosed_preimage _) (hl.isClosed_preimage _) hAB
  let q (x : X) := r / 2 * (f x - 1 / 2)
  have hq (x) : ‖q x‖ ≤ r / 4 := by
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h₀, h₁⟩ := hf x
    dsimp [q]
    constructor <;> nlinarith
  let h := BoundedContinuousFunction.ofNormedAddCommGroup q (by dsimp [q]; fun_prop) _ hq
  refine ⟨h, BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hq, ?_⟩
  intro x
  change l x ≤ q x + 3 * r / 4 ∧ q x - 3 * r / 4 ≤ u x
  have habs := abs_le.mp (by simpa only [Real.norm_eq_abs] using hq x)
  constructor
  · by_cases hx : x ∈ B
    · have he := hfB hx
      change f x = 1 at he
      dsimp [q]
      rw [he]
      linarith [(hb x).1]
    · change ¬ r / 4 ≤ l x at hx
      linarith [habs.1, lt_of_not_ge hx]
  · by_cases hx : x ∈ A
    · have he := hfA hx
      change f x = 0 at he
      dsimp [q]
      rw [he]
      linarith [(hb x).2]
    · change ¬ u x ≤ -r / 4 at hx
      linarith [habs.2, lt_of_not_ge hx]

lemma boundedInsertion [NormalSpace X] {l u : X → ℝ} {R : ℝ}
    (hl : UpperSemicontinuous l) (hu : LowerSemicontinuous u)
    (hlu : ∀ x, l x ≤ u x) (hR : 0 < R)
    (hb : ∀ x, l x ≤ R ∧ -R ≤ u x) :
    ∃ f : C(X, ℝ), ∀ x, l x ≤ f x ∧ f x ≤ u x := by
  let r (n : ℕ) := R * (3 / 4 : ℝ) ^ n
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  have hs (n : ℕ) : r (n + 1) = 3 * r n / 4 := by dsimp [r]; rw [pow_succ]; ring
  let State (n : ℕ) := {g : X →ᵇ ℝ // ∀ x, l x ≤ g x + r n ∧ g x - r n ≤ u x}
  have hstep (n : ℕ) (g : State n) :
      ∃ k : State (n + 1), dist g.1 k.1 ≤ r n / 4 := by
    have hcneg : Continuous (fun x => -g.1 x) := g.1.continuous.neg
    obtain ⟨h, hnorm, hh⟩ := correction
      (show UpperSemicontinuous (fun x => l x - g.1 x) by
        simpa only [sub_eq_add_neg] using hl.add hcneg.upperSemicontinuous)
      (show LowerSemicontinuous (fun x => u x - g.1 x) by
        simpa only [sub_eq_add_neg] using hu.add hcneg.lowerSemicontinuous)
      (fun x => sub_le_sub_right (hlu x) _) (hr n) (fun x => by
        obtain ⟨h₁, h₂⟩ := g.2 x
        constructor <;> linarith)
    refine ⟨⟨g.1 + h, ?_⟩, ?_⟩
    · intro x
      obtain ⟨h₁, h₂⟩ := hh x
      rw [hs]
      change l x ≤ g.1 x + h x + _ ∧ g.1 x + h x - _ ≤ u x
      constructor <;> linarith
    · rw [dist_eq_norm', add_sub_cancel_left]
      exact hnorm
  let start : State 0 := ⟨0, fun x => by simpa [r] using hb x⟩
  let g : ∀ n, State n := Nat.rec start (fun n s => Classical.choose (hstep n s))
  let v (n : ℕ) := (g n).1
  have hv (n : ℕ) : dist (v n) (v (n + 1)) ≤ (R / 4) * (3 / 4 : ℝ) ^ n := by
    calc
      _ ≤ r n / 4 := Classical.choose_spec (hstep n (g n))
      _ = _ := by dsimp [r]; ring
  have hc : CauchySeq v := cauchySeq_of_le_geometric _ _ (by norm_num) hv
  let f := limUnder atTop v
  have hf : Tendsto v atTop (𝓝 f) := hc.tendsto_limUnder
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (3 / 4 : ℝ) by norm_num) (by norm_num))
  refine ⟨f.toContinuousMap, fun x => ?_⟩
  have hfx : Tendsto (fun n => v n x) atTop (𝓝 (f x)) :=
    ((continuous_eval_const x).tendsto f).comp hf
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hfx.add hr0)
      (fun n => ((g n).2 x).1),
    le_of_tendsto_of_tendsto' (by simpa using hfx.sub hr0) tendsto_const_nhds
      (fun n => ((g n).2 x).2)⟩

lemma select [NormalSpace X] (F : X → Set ℝ) (hF : LowerSemicontinuousSet F)
    (hne : ∀ x, (F x).Nonempty) (hc : ∀ x, IsCompact (F x))
    (hv : ∀ x, Convex ℝ (F x)) :
    ∃ f : C(X, ℝ), ∀ x, f x ∈ F x := by
  let G (x : X) := Real.arctan '' F x
  have hG : LowerSemicontinuousSet G := by
    intro W hW
    have he : {x | (G x ∩ W).Nonempty} =
        {x | (F x ∩ (Real.arctan ⁻¹' W)).Nonempty} := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hW⟩
        exact ⟨y, hy, hW⟩
      · rintro ⟨y, hy, hW⟩
        exact ⟨Real.arctan y, ⟨y, hy, rfl⟩, hW⟩
    rw [he]
    exact hF _ (hW.preimage Real.continuous_arctan)
  have hg (x) : IsCompact (G x) := (hc x).image Real.continuous_arctan
  have hgn (x) : (G x).Nonempty := (hne x).image _
  let l x := sInf (G x)
  let u x := sSup (G x)
  have hl (x) : IsLeast (G x) (l x) := (hg x).isLeast_sInf (hgn x)
  have hu (x) : IsGreatest (G x) (u x) := (hg x).isGreatest_sSup (hgn x)
  have hlsc : UpperSemicontinuous l := by
    rw [upperSemicontinuous_iff_isOpen_preimage]
    intro a
    convert hG _ (isOpen_Iio (a := a)) using 1
    ext x
    exact ⟨fun hx => ⟨l x, (hl x).1, hx⟩,
      fun ⟨y, hy, hya⟩ => ((hl x).2 hy).trans_lt hya⟩
  have husc : LowerSemicontinuous u := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    convert hG _ (isOpen_Ioi (a := a)) using 1
    ext x
    exact ⟨fun hx => ⟨u x, (hu x).1, hx⟩,
      fun ⟨y, hy, hay⟩ => hay.trans_le ((hu x).2 hy)⟩
  have hGsub (x) : G x ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro _ ⟨y, _, rfl⟩
    exact Real.arctan_mem_Ioo y
  obtain ⟨f, hf⟩ := boundedInsertion hlsc husc (fun x => (hl x).2 (hu x).1)
    (show 0 < Real.pi / 2 by positivity) (fun x =>
      ⟨(hGsub x (hl x).1).2.le, (hGsub x (hu x).1).1.le⟩)
  have hfi (x) : f x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(hGsub x (hl x).1).1.trans_le (hf x).1, (hf x).2.trans_lt (hGsub x (hu x).1).2⟩
  have ht : Continuous (fun x => Real.tan (f x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo (hfi x)).ne').comp
      f.continuous.continuousAt
  refine ⟨⟨_, ht⟩, ?_⟩
  intro x
  obtain ⟨a, ha, hal⟩ := (hl x).1
  obtain ⟨b, hb, hbu⟩ := (hu x).1
  apply (hv x).ordConnected.out ha hb
  have hm := Real.strictMonoOn_tan.monotoneOn
  have ha' := hm (hGsub x (hl x).1) (hfi x) (hf x).1
  have hb' := hm (hfi x) (hGsub x (hu x).1) (hf x).2
  change a ≤ Real.tan (f x) ∧ Real.tan (f x) ≤ b
  rw [← hal, Real.tan_arctan] at ha'
  rw [← hbu, Real.tan_arctan] at hb'
  exact ⟨ha', hb'⟩

lemma normalOfSelections
    (h : ∀ F : X → Set ℝ, LowerSemicontinuousSet F →
      (∀ x, (F x).Nonempty) → (∀ x, IsCompact (F x)) → (∀ x, Convex ℝ (F x)) →
      ∃ f : C(X, ℝ), ∀ x, f x ∈ F x) : NormalSpace X := by
  classical
  constructor
  intro A B hA hB hAB
  let F (x : X) : Set ℝ := if x ∈ A then {0} else if x ∈ B then {1} else Icc 0 1
  have hn (x : X) : (F x).Nonempty := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [F, ha, hb, nonempty_Icc]
  have hc (x : X) : IsCompact (F x) := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [F, ha, hb, isCompact_Icc]
  have hv (x : X) : Convex ℝ (F x) := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [F, ha, hb, convex_Icc, convex_singleton]
  have hhit (r : ℝ) : IsOpen {x | r ∈ F x} := by
    by_cases h0 : r = 0
    · subst r
      have he : {x | (0 : ℝ) ∈ F x} = Bᶜ := by
        ext x
        by_cases ha : x ∈ A
        · have hb : x ∉ B := fun hb => disjoint_left.mp hAB ha hb
          simp [F, ha, hb]
        · by_cases hb : x ∈ B <;> simp [F, ha, hb]
      rw [he]
      exact hB.isOpen_compl
    by_cases h1 : r = 1
    · subst r
      have he : {x | (1 : ℝ) ∈ F x} = Aᶜ := by
        ext x
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [F, ha, hb]
      rw [he]
      exact hA.isOpen_compl
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · have he : {x | r ∈ F x} = (A ∪ B)ᶜ := by
        ext x
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [F, ha, hb, h0, h1, hr]
      rw [he]
      exact (hA.union hB).isOpen_compl
    · have he : {x | r ∈ F x} = ∅ := by
        ext x
        by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [F, ha, hb, h0, h1, hr]
      rw [he]
      exact isOpen_empty
  have hlsc : LowerSemicontinuousSet F := by
    intro G _
    have he : {x | (F x ∩ G).Nonempty} = ⋃ r ∈ G, {x | r ∈ F x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion₂]
      exact ⟨fun ⟨r, h₁, h₂⟩ => ⟨r, h₂, h₁⟩, fun ⟨r, h₁, h₂⟩ => ⟨r, h₂, h₁⟩⟩
    rw [he]
    exact isOpen_iUnion fun r => isOpen_iUnion fun _ => hhit r
  obtain ⟨f, hf⟩ := h F hlsc hn hc hv
  refine ⟨f ⁻¹' Iio (1 / 2), f ⁻¹' Ioi (1 / 2),
    isOpen_Iio.preimage f.continuous, isOpen_Ioi.preimage f.continuous, ?_, ?_, ?_⟩
  · intro x hx
    have he : f x = 0 := by simpa [F, hx] using hf x
    change f x < 1 / 2
    rw [he]
    norm_num
  · intro x hx
    have ha : x ∉ A := fun ha => disjoint_left.mp hAB ha hx
    have he : f x = 1 := by simpa [F, ha, hx] using hf x
    change 1 / 2 < f x
    rw [he]
    norm_num
  · apply disjoint_left.mpr
    intro x h₁ h₂
    change f x < (1 : ℝ) / 2 at h₁
    change (1 : ℝ) / 2 < f x at h₂
    exact lt_asymm h₁ h₂

end ZetaAux242450

open Set ZetaAux242450

theorem OMA.solution : type_of% @OMA.S_mo_242450.main := by
  intro X _
  constructor
  · intro h
    let : NormalSpace X := h
    exact select
  · exact normalOfSelections
