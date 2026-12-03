import OMAStatements.S_mse_2580732

open MeasureTheory Cardinal

namespace OMA.S_mse_2580732

private inductive BorelTree : Type
  | leaf (n : ℕ) : BorelTree
  | compl (t : BorelTree) : BorelTree
  | iUnion (f : ℕ → BorelTree) : BorelTree

private def encodeTree : BorelTree → List ℕ → ℕ
  | BorelTree.leaf n, [] => n + 2
  | BorelTree.leaf _, _ :: _ => 0
  | BorelTree.compl _, [] => 1
  | BorelTree.compl t, 0 :: w => encodeTree t w
  | BorelTree.compl _, _ :: _ => 0
  | BorelTree.iUnion _, [] => 0
  | BorelTree.iUnion f, k :: w => encodeTree (f k) w

private lemma encodeTree_injective : Function.Injective encodeTree := by
  intro t₁
  induction t₁ with
  | leaf n₁ =>
    intro t₂ h
    cases t₂ with
    | leaf n₂ =>
      have h0 := congrFun h []
      simp [encodeTree] at h0
      rw [h0]
    | compl _ =>
      have h0 := congrFun h []
      simp [encodeTree] at h0
    | iUnion _ =>
      have h0 := congrFun h []
      simp [encodeTree] at h0
  | compl t₁ ih =>
    intro t₂ h
    cases t₂ with
    | leaf _ =>
      have h0 := congrFun h []
      simp [encodeTree] at h0
    | compl t₂ =>
      congr 1
      apply ih
      funext w
      exact congrFun h (0 :: w)
    | iUnion _ =>
      have h0 := congrFun h []
      simp [encodeTree] at h0
  | iUnion f₁ ih =>
    intro t₂ h
    cases t₂ with
    | leaf _ =>
      have h0 := congrFun h []
      simp [encodeTree] at h0
    | compl _ =>
      have h0 := congrFun h []
      simp [encodeTree] at h0
    | iUnion f₂ =>
      congr 1
      funext k
      apply ih k
      funext w
      exact congrFun h (k :: w)

private lemma mk_borelTree_le : #BorelTree ≤ continuum := by
  have h1 : #BorelTree ≤ #(List ℕ → ℕ) := Cardinal.mk_le_of_injective encodeTree_injective
  have h2 : #(List ℕ → ℕ) = continuum := by
    rw [Cardinal.mk_arrow, Cardinal.mk_denumerable (List ℕ), Cardinal.mk_denumerable ℕ]
    simp only [Cardinal.lift_id', Cardinal.aleph0_power_aleph0]
  exact h1.trans_eq h2

private def evalTree {α : Type} (b : ℕ → Set α) : BorelTree → Set α
  | BorelTree.leaf n => b n
  | BorelTree.compl t => (evalTree b t)ᶜ
  | BorelTree.iUnion f => ⋃ k, evalTree b (f k)

private lemma measurableSet_mem_range_eval {α : Type} [TopologicalSpace α]
    [SecondCountableTopology α] [m : MeasurableSpace α] [BorelSpace α] [Nonempty α] :
    ∃ b : ℕ → Set α, ∀ s : Set α, MeasurableSet s → s ∈ Set.range (evalTree b) := by
  obtain ⟨B, hBc, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis α
  have hBne' : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    obtain ⟨t, htB, ht⟩ := hBbasis.open_iff_eq_sUnion.mp isOpen_univ
    have ht_empty : t = ∅ := Set.subset_empty_iff.mp (h ▸ htB)
    rw [ht_empty, Set.sUnion_empty] at ht
    exact Set.univ_nonempty.ne_empty ht
  obtain ⟨b, hb⟩ := hBc.exists_eq_range hBne'
  refine ⟨b, fun s hs => ?_⟩
  have hgen : m = MeasurableSpace.generateFrom (Set.range b) := by
    rw [BorelSpace.measurable_eq (α := α), ← hb]
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      intro u hu
      obtain ⟨t, htB, rfl⟩ := hBbasis.open_iff_eq_sUnion.mp hu
      have htc : t.Countable := hBc.mono htB
      rw [Set.sUnion_eq_biUnion]
      exact MeasurableSet.biUnion htc fun v hv =>
        MeasurableSpace.measurableSet_generateFrom (htB hv)
    · apply MeasurableSpace.generateFrom_le
      intro u hu
      exact MeasurableSpace.measurableSet_generateFrom (hBbasis.isOpen hu)
  have hs' : MeasurableSet[MeasurableSpace.generateFrom (Set.range b)] s := hgen ▸ hs
  clear hs
  induction hs' with
  | basic u hu =>
    rcases hu with ⟨n, rfl⟩
    exact ⟨BorelTree.leaf n, rfl⟩
  | empty =>
    refine ⟨BorelTree.compl (BorelTree.iUnion fun k =>
      if k = 0 then BorelTree.leaf 0 else BorelTree.compl (BorelTree.leaf 0)), ?_⟩
    ext x
    simp only [evalTree, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
      not_not]
    by_cases hx : x ∈ b 0
    · exact ⟨0, by simpa [evalTree] using hx⟩
    · exact ⟨1, by simpa [evalTree] using hx⟩
  | compl _ _ ih =>
    rcases ih with ⟨t, rfl⟩
    exact ⟨BorelTree.compl t, rfl⟩
  | iUnion _ _ ih =>
    choose g hg using ih
    exact ⟨BorelTree.iUnion g, by simp [evalTree, hg]⟩

private lemma volume_cantorSet : volume (cantorSet : Set ℝ) = 0 := by
  have hfin : volume (cantorSet : Set ℝ) ≠ ⊤ := by
    have hle : volume (cantorSet : Set ℝ) ≤ volume (Set.Icc (0 : ℝ) 1) :=
      measure_mono cantorSet_subset_unitInterval
    rw [Real.volume_Icc] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h1 : volume ((· / (3 : ℝ)) '' cantorSet) = ENNReal.ofReal |(3 : ℝ)⁻¹| * volume cantorSet := by
    have hset : ((· / (3 : ℝ)) '' cantorSet) = (fun y : ℝ => (3 : ℝ) * y) ⁻¹' cantorSet := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [mul_div_cancel₀] using hx
      · intro hy
        refine ⟨3 * y, hy, ?_⟩
        ring
    rw [hset, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
  have h2 : volume ((fun x : ℝ => (2 + x) / 3) '' cantorSet) =
      ENNReal.ofReal |(3 : ℝ)⁻¹| * volume cantorSet := by
    have hset : ((fun x : ℝ => (2 + x) / 3) '' cantorSet) =
        (fun y : ℝ => (3 : ℝ) * y) ⁻¹' ((fun z : ℝ => z + (-2 : ℝ)) ⁻¹' cantorSet) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have : (3 : ℝ) * ((2 + x) / 3) + (-2) = x := by ring
        rw [this]
        exact hx
      · intro hy
        refine ⟨3 * y + (-2), hy, ?_⟩
        ring
    rw [hset, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
      measure_preimage_add_right volume (-2 : ℝ) cantorSet]
  have hle : volume (cantorSet : Set ℝ) ≤
      (ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3)) * volume cantorSet := by
    calc
      volume (cantorSet : Set ℝ)
          = volume ((· / (3 : ℝ)) '' cantorSet ∪ (fun x : ℝ => (2 + x) / 3) '' cantorSet) := by
            rw [← cantorSet_eq_union_halves]
      _ ≤ volume ((· / (3 : ℝ)) '' cantorSet) + volume ((fun x : ℝ => (2 + x) / 3) '' cantorSet) :=
            measure_union_le _ _
      _ = ENNReal.ofReal |(3 : ℝ)⁻¹| * volume cantorSet +
            ENNReal.ofReal |(3 : ℝ)⁻¹| * volume cantorSet := by rw [h1, h2]
      _ = (ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3)) * volume cantorSet := by
            have habs : |(3 : ℝ)⁻¹| = 1 / 3 := by norm_num
            rw [habs, add_mul]
  have htwo3 : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) = ENNReal.ofReal (2 / 3) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [htwo3] at hle
  by_contra hne0
  have hlt : volume (cantorSet : Set ℝ) * ENNReal.ofReal (2 / 3) <
      volume (cantorSet : Set ℝ) * 1 := by
    apply ENNReal.mul_lt_mul_right hne0 hfin
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  rw [mul_one, mul_comm] at hlt
  exact not_lt_of_ge hle hlt

private lemma exists_null_continuum (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : Set (Fin n → ℝ), volume N = 0 ∧ continuum ≤ #N := by
  let i0 : Fin n := ⟨0, by omega⟩
  let N : Set (Fin n → ℝ) := Set.univ.pi (fun i : Fin n => if i = i0 then cantorSet else {0})
  have hvol : volume N = 0 := by
    rw [volume_pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ i0)
    simp [volume_cantorSet]
  refine ⟨N, hvol, ?_⟩
  let emb : cantorSet → N := fun x =>
    ⟨fun i => if i = i0 then x.1 else 0, by
      intro i _
      by_cases hi : i = i0
      · simp [hi, x.2]
      · simp [hi]⟩
  have hemb_inj : Function.Injective emb := by
    intro x y h
    have h0 := congrFun (congrArg Subtype.val h) i0
    simp [emb] at h0
    exact Subtype.ext h0
  have hcantor : continuum ≤ #cantorSet := by
    have h1 : #(ℕ → Bool) = continuum := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_denumerable ℕ]
      simp only [Cardinal.lift_id', Cardinal.two_power_aleph0]
    rw [← h1]
    exact le_of_eq (Cardinal.mk_congr cantorSetHomeomorphNatToBool.toEquiv).symm
  exact hcantor.trans (Cardinal.mk_le_of_injective hemb_inj)

end OMA.S_mse_2580732

theorem OMA.solution : type_of% @OMA.S_mse_2580732.main := by
  intro M _ _ _ hne n hn hMan
  rcases hMan with ⟨_, hSC, hCharts⟩
  have : SecondCountableTopology M := hSC
  obtain ⟨p⟩ := hne
  obtain ⟨U, _, hpU, φ, hφbij, hφmeas⟩ := hCharts p
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  have : BorelSpace U := Subtype.borelSpace U
  obtain ⟨b, hb⟩ := OMA.S_mse_2580732.measurableSet_mem_range_eval (α := U)
  obtain ⟨N, hNvol, hNcard⟩ := OMA.S_mse_2580732.exists_null_continuum n hn
  let f : Set N → {A : Set U // MeasurableSet A} := fun S =>
    ⟨φ ⁻¹' (Subtype.val '' S), by
      apply hφmeas
      apply NullMeasurableSet.of_null
      exact measure_mono_null (Subtype.coe_image_subset N S) hNvol⟩
  have hf_inj : Function.Injective f := by
    intro S₁ S₂ h
    have hpre : φ ⁻¹' (Subtype.val '' S₁) = φ ⁻¹' (Subtype.val '' S₂) := congrArg Subtype.val h
    have himg : Subtype.val '' S₁ = Subtype.val '' S₂ :=
      hφbij.2.preimage_injective hpre
    exact Set.image_injective.mpr Subtype.val_injective himg
  have hle1 : #(Set N) ≤ #{A : Set U // MeasurableSet A} := Cardinal.mk_le_of_injective hf_inj
  have hle2 : #{A : Set U // MeasurableSet A} ≤ #OMA.S_mse_2580732.BorelTree := by
    have hsurj : ∀ A : {A : Set U // MeasurableSet A},
        ∃ t : OMA.S_mse_2580732.BorelTree, OMA.S_mse_2580732.evalTree b t = A.1 :=
      fun A => hb A.1 A.2
    choose g hg using hsurj
    apply Cardinal.mk_le_of_injective (f := g)
    intro A₁ A₂ heq
    apply Subtype.ext
    rw [← hg A₁, ← hg A₂, heq]
  have hle3 : (2 : Cardinal) ^ continuum ≤ continuum := by
    calc
      (2 : Cardinal) ^ continuum ≤ (2 : Cardinal) ^ (#N) :=
        Cardinal.power_le_power_left (by norm_num) hNcard
      _ = #(Set N) := (Cardinal.mk_set (α := N)).symm
      _ ≤ #{A : Set U // MeasurableSet A} := hle1
      _ ≤ #OMA.S_mse_2580732.BorelTree := hle2
      _ ≤ continuum := OMA.S_mse_2580732.mk_borelTree_le
  exact not_lt_of_ge hle3 (Cardinal.cantor continuum)
