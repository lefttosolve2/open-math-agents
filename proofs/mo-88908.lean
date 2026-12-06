import OMAStatements.S_mo_88908

open Set Function MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA.S_mo_88908

variable {X : Type*} [MeasurableSpace X]

private theorem undo (T : X ≃ᵐ X) (i : ℕ) (x : X) :
    (T.symm : X → X)^[i] ((T : X → X)^[i] x) = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply, iterate_succ_apply' (f := (T : X → X)),
      T.symm_apply_apply, ih]

private theorem redo (T : X ≃ᵐ X) (i : ℕ) (x : X) :
    (T : X → X)^[i] ((T.symm : X → X)^[i] x) = x :=
  undo T.symm i x

private def Last (T : X ≃ᵐ X) (A : Set X) (d : ℕ) (x : X) : Prop :=
  (T.symm : X → X)^[d] x ∈ A ∧
    ∀ j < d, (T.symm : X → X)^[j] x ∉ A

private theorem last_meas (T : X ≃ᵐ X) {A : Set X} (hA : MeasurableSet A) (d : ℕ) :
    MeasurableSet {x | Last T A d x} := by
  have heq : {x | Last T A d x} =
      ((T.symm : X → X)^[d] ⁻¹' A) ∩ ⋂ j : Fin d, ((T.symm : X → X)^[j.val] ⁻¹' A)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, Last, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff]
    exact and_congr_right fun _ => ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j,hj⟩⟩
  rw [heq]
  exact ((T.symm.measurable.iterate d) hA).inter
    (MeasurableSet.iInter fun j => ((T.symm.measurable.iterate j.val) hA).compl)

private theorem last_unique {T : X ≃ᵐ X} {A : Set X} {i j : ℕ} {x : X}
    (hi : Last T A i x) (hj : Last T A j x) : i = j :=
  le_antisymm (le_of_not_gt fun h => hi.2 j h hj.1)
    (le_of_not_gt fun h => hj.2 i h hi.1)

private theorem last_step (T : X ≃ᵐ X) (A : Set X) (d : ℕ) (x : X) :
    Last T A (d + 1) (T x) ↔ Last T A d x ∧ T x ∉ A := by
  unfold Last
  rw [iterate_succ_apply, T.symm_apply_apply]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, fun j hj => ?_⟩, h 0 (by omega)⟩
    simpa only [iterate_succ_apply, T.symm_apply_apply] using h (j + 1) (by omega)
  · rintro ⟨⟨hd, h⟩, hx⟩
    refine ⟨hd, fun j hj => ?_⟩
    cases j with
    | zero => exact hx
    | succ j =>
      simpa only [iterate_succ_apply, T.symm_apply_apply] using h j (by omega)

private theorem last_add (T : X ≃ᵐ X) (A : Set X) (d k : ℕ) (x : X) :
    Last T A (d + k) ((T : X → X)^[k] x) ↔
      Last T A d x ∧ ∀ j < k, (T : X → X)^[j + 1] x ∉ A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, iterate_succ_apply', last_step, ih]
    constructor
    · rintro ⟨⟨hd, h⟩, hk⟩
      refine ⟨hd, fun j hj => ?_⟩
      by_cases hj' : j < k
      · exact h j hj'
      · obtain rfl : j = k := by omega
        simpa only [iterate_succ_apply'] using hk
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, fun j hj => h j (by omega)⟩,
        by simpa only [iterate_succ_apply'] using h k (by omega)⟩

private theorem last_ae (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X)
    (hT : Ergodic T μ) {A : Set X} (hA : MeasurableSet A) (hpos : 0 < μ A) :
    ∀ᵐ x ∂μ, ∃ d, Last T A d x := by
  classical
  let S : Set X := ⋃ d : ℕ, ((T.symm : X → X)^[d] ⁻¹' A)
  have hS : MeasurableSet S :=
    MeasurableSet.iUnion fun d => (T.symm.measurable.iterate d) hA
  have hAS : A ⊆ S := fun x hx => mem_iUnion.2 ⟨0, hx⟩
  have hsub : (T.symm : X → X) ⁻¹' S ⊆ S := by
    intro x hx
    obtain ⟨d, hd⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨d + 1, hd⟩
  rcases hT.symm.ae_empty_or_univ_of_preimage_ae_le hS.nullMeasurableSet
      (Eventually.of_forall hsub) with h | h
  · have he := h.measure_eq
    rw [measure_empty] at he
    exact False.elim ((not_lt_of_ge ((measure_mono hAS).trans he.le)) hpos)
  · filter_upwards [h] with x hx
    have hex : ∃ d, (T.symm : X → X)^[d] x ∈ A := mem_iUnion.1 (hx.mpr (mem_univ x))
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩

private theorem small_set (μ : Measure X) [IsProbabilityMeasure μ] (hμ : Atomless μ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧ μ A ≤ ε := by
  have halve {A : Set X} (hA : MeasurableSet A) (hp : 0 < μ A) :
      ∃ B : Set X, MeasurableSet B ∧ 0 < μ B ∧ μ B + μ B ≤ μ A := by
    obtain ⟨B, hBA, hB, hpB, hlt⟩ := hμ A hA hp
    have hset : (A \ B) ∪ B = A := by
      ext x
      have h := @hBA x
      simp only [mem_union, Set.mem_sdiff]
      tauto
    have hsplit : μ B + μ (A \ B) = μ A := by
      rw [add_comm, ← measure_union disjoint_sdiff_left hB, hset]
    rcases le_total (μ B) (μ (A \ B)) with h | h
    · exact ⟨B, hB, hpB, (add_le_add_right h (μ B)).trans hsplit.le⟩
    · refine ⟨A \ B, hA.diff hB, ?_, (add_le_add_left h _).trans hsplit.le⟩
      by_contra! hn
      rw [nonpos_iff_eq_zero.mp hn, add_zero] at hsplit
      exact hlt.ne hsplit
  have hex (m : ℕ) :
      ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧ ((m + 1 : ℕ) : ℝ≥0∞) * μ A ≤ 1 := by
    induction m with
    | zero => exact ⟨univ, MeasurableSet.univ, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨A, hA, hp, hbound⟩ := ih
      obtain ⟨B, hB, hpB, hhalf⟩ := halve hA hp
      refine ⟨B, hB, hpB, ?_⟩
      calc
        _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * (μ B + μ B) := by
          rw [mul_add, ← add_mul]
          gcongr
          exact_mod_cast (show m + 1 + 1 ≤ (m + 1) + (m + 1) by omega)
        _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * μ A := by gcongr
        _ ≤ 1 := hbound
  obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.1 ENNReal.tendsto_inv_nat_nhds_zero _ hε
  obtain ⟨A, hA, hp, hbound⟩ := hex m
  refine ⟨A, hA, hp, le_trans ?_ (hm (m+1) (by omega))⟩
  exact ENNReal.le_inv_iff_mul_le.2 (by simpa [mul_comm] using hbound)

private def level (T : X ≃ᵐ X) (B : Set X) (i : ℕ) : Set X :=
  (T : X → X)^[i] '' B

private theorem level_eq (T : X ≃ᵐ X) (B : Set X) (i : ℕ) :
    level T B i = (T.symm : X → X)^[i] ⁻¹' B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, undo] using hy
  · intro hx
    exact ⟨_, hx, redo T i x⟩

private theorem build_tower (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : Ergodic T μ) (n : ℕ)
    {A : Set X} (hA : MeasurableSet A) (hp : 0 < μ A) :
    ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun i : Fin (n + 1) => level T B i) ∧
      μ (⋃ i : Fin (n + 1), level T B i)ᶜ ≤ (n : ℝ≥0∞) * μ A := by
  -- Number the levels from the last marker, retaining only complete blocks.
  let B : Set X := (T : X → X)^[n] ⁻¹'
    (⋃ q : ℕ, {x | Last T A (q * (n + 1) + n) x})
  refine ⟨B, (T.measurable.iterate n) (MeasurableSet.iUnion fun q => last_meas T hA _), ?_, ?_⟩
  · have age (i : Fin (n + 1)) {x : X} (hx : x ∈ level T B i) :
        ∃ q, Last T A (q * (n + 1) + (i : ℕ)) x := by
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨q, hq⟩ := mem_iUnion.1 hy
      have hi : (i : ℕ) ≤ n := by omega
      have hdecomp : n - (i : ℕ) + (i : ℕ) = n := Nat.sub_add_cancel hi
      refine ⟨q, ((last_add T A _ (n - (i : ℕ)) _).1 ?_).1⟩
      rw [← iterate_add_apply, hdecomp, Nat.add_assoc, Nat.add_sub_of_le hi]
      exact hq
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    obtain ⟨p, hp'⟩ := age i hi
    obtain ⟨q, hq'⟩ := age j hj
    have he := congrArg (· % (n + 1)) (last_unique hp' hq')
    apply Fin.ext
    simpa [Nat.add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he
  · let E : Fin n → Set X := fun j => (T : X → X)^[j.val + 1] ⁻¹' A
    have hcover : ∀ᵐ x ∂μ, x ∈ (⋃ i : Fin (n + 1), level T B i)ᶜ →
        x ∈ ⋃ j, E j := by
      filter_upwards [last_ae μ T hT hA hp] with x hx
      intro hxnot
      by_contra havoid
      apply hxnot
      obtain ⟨d, hd⟩ := hx
      let r : Fin (n + 1) := ⟨d % (n + 1), Nat.mod_lt _ (by omega)⟩
      have hr : (r : ℕ) ≤ n := by omega
      have hd' : d + (n - (r : ℕ)) = d / (n + 1) * (n + 1) + n := by
        have he : (r : ℕ) + (n + 1) * (d / (n + 1)) = d := Nat.mod_add_div d (n + 1)
        rw [Nat.mul_comm (n + 1)] at he
        omega
      have hlast := (last_add T A d (n - (r : ℕ)) x).2
        ⟨hd, fun j hj hmem => havoid (mem_iUnion.2 ⟨⟨j, by omega⟩, hmem⟩)⟩
      rw [hd'] at hlast
      refine mem_iUnion.2 ⟨r, show x ∈ level T B r from ⟨_, ?_, redo T r x⟩⟩
      have hf : (T : X → X)^[n] ((T.symm : X → X)^[r.val] x) =
          (T : X → X)^[n - r.val] x := by
        calc
          _ = (T : X → X)^[n - r.val + r.val] ((T.symm : X → X)^[r.val] x) :=
            congrArg (fun m => (T : X → X)^[m] ((T.symm : X → X)^[r.val] x))
              (Nat.sub_add_cancel hr).symm
          _ = _ := by rw [iterate_add_apply, redo]
      change (T : X → X)^[n] ((T.symm : X → X)^[r.val] x) ∈
        ⋃ q : ℕ, {x | Last T A (q * (n + 1) + n) x}
      rw [hf]
      exact mem_iUnion.2 ⟨_, hlast⟩
    refine (measure_mono_ae hcover).trans ((measure_iUnion_le E).trans ?_)
    have hE (j : Fin n) : μ (E j) = μ A :=
      (hT.toMeasurePreserving.iterate _).measure_preimage hA.nullMeasurableSet
    simp [hE]

private theorem measure_image_cycle {ι : Type*} [Countable ι] (μ : Measure X)
    (P : X ≃ᵐ X) (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (hc : ⋃ i, C i = univ)
    (hlocal : ∀ i (s : Set X), MeasurableSet s → s ⊆ C i → μ (P '' s) = μ s) :
    MeasurePreserving P μ μ := by
  have himg (s : Set X) (hs : MeasurableSet s) : μ (P '' s) = μ s := by
    have he : (⋃ i, s ∩ C i) = s := by rw [← inter_iUnion, hc, inter_univ]
    have hds : Pairwise (Disjoint on fun i => s ∩ C i) := fun i j hij =>
      (hd hij).mono inter_subset_right inter_subset_right
    have hdP : Pairwise (Disjoint on fun i => P '' (s ∩ C i)) := fun i j hij =>
      disjoint_left.mpr fun x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ => by
        have heq := P.injective (hyx.trans hzx.symm)
        exact disjoint_left.mp (hds hij) hy (heq.symm ▸ hz)
    calc
      μ (P '' s) = μ (⋃ i, P '' (s ∩ C i)) := by rw [← image_iUnion, he]
      _ = ∑' i, μ (P '' (s ∩ C i)) :=
        measure_iUnion hdP (fun i => (P.measurableSet_image).2 (hs.inter (hC i)))
      _ = ∑' i, μ (s ∩ C i) :=
        tsum_congr fun i => hlocal i _ (hs.inter (hC i)) inter_subset_right
      _ = μ s := by rw [← measure_iUnion hds (fun i => hs.inter (hC i)), he]
  refine ⟨P.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply P.measurable hs, ← himg _ (P.measurable hs)]
  simp

private theorem close_tower (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (n : ℕ)
    (B : Set X) (hB : MeasurableSet B)
    (hd : Pairwise (Disjoint on fun i : Fin (n + 1) => level T B i)) :
    ∃ P : X ≃ᵐ X, MeasurePreserving P μ μ ∧
      (∀ x, minimalPeriod P x = 1 ∨ minimalPeriod P x = n + 1) ∧
      μ {x | P x ≠ T x} ≤
        μ (⋃ i : Fin (n + 1), level T B i)ᶜ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let L := level T B
  let U : Set X := ⋃ i : Fin (n + 1), L i
  let V : Set X := ⋃ i : Fin n, L i
  have hL (i : ℕ) : MeasurableSet (L i) := by
    dsimp [L]
    rw [level_eq]
    exact (T.symm.measurable.iterate i) hB
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => hL _
  have hV : MeasurableSet V := MeasurableSet.iUnion fun _ => hL _
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨i, by omega⟩, hi⟩
  have hnU : L n ⊆ U := fun _ hx => mem_iUnion.2 ⟨⟨n, by omega⟩, hx⟩
  have hVn : Disjoint V (L n) := by
    refine disjoint_left.mpr fun x hx hnx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact disjoint_left.mp
      (hd (i := ⟨i, by omega⟩) (j := ⟨n, by omega⟩)
        (fun h => (ne_of_lt i.isLt) (congrArg Fin.val h))) hi hnx
  -- Follow T below the top; send the top back to the base and fix the complement.
  let f : X → X := V.piecewise T ((L n).piecewise ((T.symm : X → X)^[n]) id)
  have hfm : Measurable f :=
    T.measurable.piecewise hV ((T.symm.measurable.iterate n).piecewise (hL n) measurable_id)
  have hfV {x : X} (hx : x ∈ V) : f x = T x := piecewise_eq_of_mem _ _ _ hx
  have hfn {x : X} (hx : x ∈ L n) : f x = (T.symm : X → X)^[n] x := by
    have hv : x ∉ V := fun hv => disjoint_left.mp hVn hv hx
    simp [f, hv, hx]
  have hfout {x : X} (hx : x ∉ U) : f x = x := by
    simp [f, show x ∉ V from fun hv => hx (hVU hv), show x ∉ L n from fun hn => hx (hnU hn)]
  have hfpre {y : X} (hy : y ∈ B) (i : ℕ) (hi : i ≤ n) :
      f^[i] y = (T : X → X)^[i] y := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), iterate_succ_apply']
      exact hfV (mem_iUnion.2 ⟨⟨i, by omega⟩, ⟨y, hy, rfl⟩⟩)
  have hfbase {y : X} (hy : y ∈ B) : IsPeriodicPt f (n + 1) y := by
    change f^[n+1] y = y
    rw [iterate_succ_apply', hfpre hy n le_rfl, hfn (show _ ∈ L n from ⟨y, hy, rfl⟩), undo]
  have hcall (x : X) : IsPeriodicPt f (n + 1) x := by
    by_cases hx : x ∈ U
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      rw [← hfpre hy i (by omega)]
      exact (hfbase hy).apply_iterate _
    · exact (show IsFixedPt f x from hfout hx).isPeriodicPt _
  let P : X ≃ᵐ X :=
    { toFun := f
      invFun := f^[n]
      left_inv := fun x => hcall x
      right_inv := fun x => (iterate_succ_apply' (f := f) n x).symm.trans (hcall x)
      measurable_toFun := hfm
      measurable_invFun := hfm.iterate n }
  refine ⟨P, ?_, ?_, ?_⟩
  · let C : Option (Fin (n + 1)) → Set X
      | none => Uᶜ
      | some i => L i
    refine measure_image_cycle μ P C (fun i => by cases i <;> first | exact hU.compl | exact hL _)
      ?_ ?_ ?_
    · intro i j hij
      cases i with
      | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact disjoint_left.mpr fun x hx hy => hx (mem_iUnion.2 ⟨j,hy⟩)
      | some i =>
        cases j with
        | none => exact disjoint_left.mpr fun x hx hy => hy (mem_iUnion.2 ⟨i,hx⟩)
        | some j => exact hd (fun h => hij (congrArg some h))
    · ext x
      simp only [mem_univ, iff_true]
      by_cases hx : x ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨some i, hi⟩
      · exact mem_iUnion.2 ⟨none, hx⟩
    · intro i s hs hsub
      cases i with
      | none =>
        have he : P '' s = s := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            change f y ∈ s
            rwa [hfout (hsub hy)]
          · intro hx
            exact ⟨x, hx, hfout (hsub hx)⟩
        rw [he]
      | some i =>
        by_cases hi : (i : ℕ) < n
        · have he : P '' s = level T s 1 := by
            apply image_congr
            intro x hx
            exact hfV (mem_iUnion.2 ⟨⟨i,hi⟩, hsub hx⟩)
          rw [he, level_eq]
          exact (hT.symm.iterate 1).measure_preimage hs.nullMeasurableSet
        · have hie : (i : ℕ) = n := by omega
          have he : P '' s = level T.symm s n := by
            apply image_congr
            intro x hx
            exact hfn (hie ▸ hsub hx)
          rw [he, level_eq]
          exact (hT.iterate n).measure_preimage hs.nullMeasurableSet
  · intro x
    change minimalPeriod f x = 1 ∨ minimalPeriod f x = n + 1
    by_cases hx : x ∈ U
    · right
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      have hny := hfbase hy
      have hn : 0 < n + 1 := by omega
      rw [← hfpre hy i (by omega), minimalPeriod_apply_iterate (mk_mem_periodicPts hn hny)]
      have hlo := hny.minimalPeriod_pos hn
      have hhi := hny.minimalPeriod_le hn
      by_contra! hneq
      let j : Fin (n + 1) := ⟨minimalPeriod f y, by omega⟩
      have hj : (T : X → X)^[j.val] y = y :=
        (hfpre hy j (by omega)).symm.trans (isPeriodicPt_minimalPeriod f y).eq
      exact disjoint_left.mp (hd (i := j) (j := 0) (by
        intro hh
        have hz : minimalPeriod f y = 0 := congrArg Fin.val hh
        omega))
        (show y ∈ L j from ⟨y, hy, hj⟩)
        (show y ∈ L (0 : Fin (n + 1)).val from ⟨y, hy, rfl⟩)
    · exact Or.inl (minimalPeriod_eq_one_iff_isFixedPt.2 (hfout hx))
  · have hLm (i : ℕ) : μ (L i) = μ B := by
      dsimp [L]
      rw [level_eq]
      exact (hT.symm.iterate i).measure_preimage hB.nullMeasurableSet
    have htop : μ (L n) ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      have hu : μ U ≤ 1 := by simpa using (measure_mono (μ := μ) (subset_univ U))
      rw [show μ U = ∑' i : Fin (n + 1), μ (L i) from
        measure_iUnion hd (fun i => hL i)] at hu
      simp [hLm] at hu
      rw [hLm]
      exact ENNReal.le_inv_iff_mul_le.2 (by simpa [mul_comm] using hu)
    have hsub : {x | P x ≠ T x} ⊆ Uᶜ ∪ L n := by
      intro x hx
      by_cases hu : x ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        by_cases hlt : (i : ℕ) < n
        · exact (hx (hfV (mem_iUnion.2 ⟨⟨i,hlt⟩,hi⟩))).elim
        · have he : (i : ℕ) = n := by omega
          exact Or.inr (he ▸ hi)
      · exact Or.inl hu
    exact (measure_mono hsub).trans (measure_union_le _ _ |>.trans (add_le_add_right htop _))

private theorem solve {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ : Atomless μ) (T : X ≃ᵐ X) (hT : Ergodic T μ) :
    ∃ P : ℕ → X ≃ᵐ X,
      (∀ n, MeasurePreserving (P n) μ μ) ∧
      (∀ n x, ∃ k : ℕ, k ≤ n + 1 ∧ minimalPeriod (P n) x = Nat.choose (n + 1) k) ∧
      Tendsto (fun n => μ {x | P n x ≠ T x}) atTop (𝓝 0) := by
  have approx (n : ℕ) :
      ∃ P : X ≃ᵐ X, MeasurePreserving P μ μ ∧
        (∀ x, minimalPeriod P x = 1 ∨ minimalPeriod P x = n + 1) ∧
        μ {x | P x ≠ T x} ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    let N : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)
    obtain ⟨A, hA, hp, hsmall⟩ := small_set μ hμ (ε := (((n + 1) * (n + 1) : ℕ) : ℝ≥0∞)⁻¹)
      (ENNReal.inv_pos.mpr (by finiteness))
    obtain ⟨B, hB, hd, hmiss⟩ := build_tower μ T hT n hA hp
    obtain ⟨P, hP, hpP, herr⟩ := close_tower μ T hT.toMeasurePreserving n B hB hd
    have hbound : μ A * (N * N) ≤ 1 := ENNReal.le_inv_iff_mul_le.1 (by
      simpa only [N, Nat.cast_mul] using hsmall)
    refine ⟨P, hP, hpP, herr.trans (add_le_add_left (hmiss.trans ?_) _)⟩
    have hN : (n : ℝ≥0∞) ≤ N := by
      dsimp [N]
      exact_mod_cast (show n ≤ n + 1 by omega)
    calc
      (n : ℝ≥0∞) * μ A ≤ N * μ A := by gcongr
      _ ≤ N⁻¹ := ENNReal.le_inv_iff_mul_le.2 (by
        calc
          N * μ A * N = μ A * (N * N) := by ac_rfl
          _ ≤ 1 := hbound)
  choose P hP hp he using approx
  refine ⟨P, hP, ?_, ?_⟩
  · intro n x
    rcases hp n x with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · exact ⟨1, by omega, by simpa using h⟩
  · have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_atTop_mono (fun n => show n ≤ n + 1 by omega)
        tendsto_id)
    have hsum := hinv.add hinv
    rw [add_zero] at hsum
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε =>
      (ENNReal.tendsto_nhds_zero.1 hsum ε hε).mono fun n hn => (he n).trans hn

local instance : MeasurableSpace Bool := ⊤

private theorem two_univ : twoMeasure univ = 1 := by
  simp only [twoMeasure, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem
    (mem_univ _), smul_eq_mul, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem flip_ergodic : Ergodic flip twoMeasure := by
  have hmp : MeasurePreserving flip twoMeasure twoMeasure := by
    refine ⟨flip.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply flip.measurable hs]
    classical
    simp only [twoMeasure, Measure.smul_apply, Measure.add_apply]
    rw [Measure.dirac_apply' false (flip.measurable hs),
      Measure.dirac_apply' true (flip.measurable hs), Measure.dirac_apply' false hs,
      Measure.dirac_apply' true hs]
    simp only [indicator_apply, mem_preimage, Pi.one_apply]
    change 2⁻¹ • ((if true ∈ s then 1 else 0) + if false ∈ s then 1 else 0) =
      2⁻¹ • ((if false ∈ s then 1 else 0) + if true ∈ s then 1 else 0)
    rw [add_comm]
  refine ⟨hmp, ⟨fun s _ hs => ?_⟩⟩
  have he : true ∈ s ↔ false ∈ s := Set.ext_iff.mp hs false
  have hconst : (fun x => x ∈ s) = fun _ : Bool => false ∈ s := by
    funext x
    cases x
    · rfl
    · exact propext he
  change EventuallyConst (fun x => x ∈ s) (ae twoMeasure)
  rw [hconst]
  exact EventuallyConst.const _

private theorem prime_period_gt_two {p : ℕ} (hp : p.Prime) (hgt : 2 < p)
    {k : ℕ} (hk : k ≤ p) : p.choose k ≠ 2 := by
  intro he
  by_cases hk0 : k = 0
  · simp [hk0] at he
  by_cases hkp : k = p
  · simp [hkp] at he
  have hdvd := hp.dvd_choose_self hk0 (lt_of_le_of_ne hk hkp)
  rw [he] at hdvd
  exact (not_le_of_gt hgt) (Nat.le_of_dvd (by omega) hdvd)

private theorem no_flip_approx :
    ¬ ∃ P : ℕ → Bool ≃ᵐ Bool,
      (∀ n, MeasurePreserving (P n) twoMeasure twoMeasure) ∧
        PascalPeriods P ∧ StrongConvergence twoMeasure P flip := by
  rintro ⟨P, _, hperiod, hconv⟩
  obtain ⟨m, hm⟩ := ENNReal.tendsto_atTop_zero.1 (hconv {false} trivial)
    (1 / 2) (by norm_num)
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (max (m + 1) 3)
  have hp3 : 2 < p := (le_max_right (m + 1) 3).trans hpm
  have hpm' : m ≤ p - 1 := by
    have h := (le_max_left (m + 1) 3).trans hpm
    omega
  have hs : p - 1 + 1 = p := by omega
  have hfix (x : Bool) : P (p - 1) x = x := by
    let f : Bool ≃ᵐ Bool := P (p - 1)
    change f x = x
    by_contra hn
    have hsq : IsPeriodicPt f 2 x := by
      change f (f x) = x
      by_contra hne
      have same (a b c : Bool) (hb : b ≠ a) (hc : c ≠ a) : b = c := by
        cases a <;> cases b <;> cases c <;> simp_all
      exact hn (f.injective (same x (f (f x)) (f x) hne hn))
    have htwo : minimalPeriod f x = 2 := by
      have hlo := hsq.minimalPeriod_pos (by omega)
      have hhi := hsq.minimalPeriod_le (by omega)
      have hnot : minimalPeriod f x ≠ 1 :=
        fun he => hn (minimalPeriod_eq_one_iff_isFixedPt.1 he)
      omega
    obtain ⟨k, hk, he⟩ := hperiod (p - 1) x
    rw [hs] at hk he
    change minimalPeriod f x = _ at he
    exact prime_period_gt_two hp hp3 hk (he.symm.trans htwo)
  have he : {x | ¬ (P (p - 1) x ∈ ({false} : Set Bool) ↔ flip x ∈ ({false} : Set Bool))} = univ := by
    ext x
    simp only [mem_ofPred_eq, hfix, mem_singleton_iff, mem_univ, iff_true]
    cases x <;> decide
  have hbound := hm (p - 1) hpm'
  rw [he, two_univ] at hbound
  exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 1 / 2) hbound

end OMA.S_mo_88908

open OMA.S_mo_88908 in
theorem OMA.solution : type_of% @OMA.S_mo_88908.main := by
  constructor
  · intro X _ μ _ hμ T hT
    obtain ⟨P, hP, hpp, hconv⟩ := solve μ hμ T hT
    refine ⟨P, hP, hpp, hconv, fun s _ => ?_⟩
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε =>
      (ENNReal.tendsto_nhds_zero.1 hconv ε hε).mono fun n hn => ?_
    have hsub : {x | ¬ (P n x ∈ s ↔ T x ∈ s)} ⊆ {x | P n x ≠ T x} := by
      intro x hx he
      exact hx (by rw [he])
    exact (measure_mono hsub).trans hn
  · exact ⟨⟨two_univ⟩, flip_ergodic, no_flip_approx⟩
