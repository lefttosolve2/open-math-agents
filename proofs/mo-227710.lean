import OMAStatements.S_mo_227710

open MeasureTheory Set
open scoped symmDiff ENNReal

namespace OMA.Generator227710

abbrev G := Finset ℕ

lemma zero_points {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X → X)
    (hinv : ∀ g, Function.Involutive (T g))
    (hp : ∀ g, MeasurePreserving (T g) μ μ)
    (hf : ∀ᵐ x ∂μ, Function.Injective (fun g => T g x)) :
    ∀ x : X, μ {x} = 0 := by
  intro x
  by_contra hx
  have hfx : Function.Injective (fun g => T g x) := by
    by_contra hn
    exact hx (measure_mono_null (by simpa using hn) (ae_iff.mp hf))
  let f : ℕ → X := fun n => T {n} x
  have hi : Function.Injective f := by
    intro i j h
    simpa using hfx h
  have hd : Pairwise (fun i j => Disjoint ({f i} : Set X) {f j}) := by
    intro i j hij
    exact Set.disjoint_left.mpr (by simpa using fun h : f i = f j => hij (hi h))
  have he (n : ℕ) : μ ({f n} : Set X) = μ {x} := by
    convert (hp {n}).measure_preimage (measurableSet_singleton x).nullMeasurableSet using 2
    ext y
    change y = T {n} x ↔ T {n} y = x
    constructor
    · rintro rfl
      exact hinv {n} x
    · intro h
      rw [← h, hinv {n} y]
  have ht : μ (⋃ n, ({f n} : Set X)) = ⊤ := by
    rw [measure_iUnion hd (fun n => measurableSet_singleton (f n))]
    simp_rw [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hx
  exact (measure_ne_top μ _) ht

lemma split_pos {X : Type} [MeasurableSpace X]
    (μ : Measure X) (hz : ∀ x : X, μ {x} = 0)
    (f : X → ℕ → Bool) (hm : Measurable f) (hi : Function.Injective f)
    (A : Set X) (hA : MeasurableSet A) (hpos : μ A ≠ 0) :
    ∃ B : Set X, B ⊆ A ∧ MeasurableSet B ∧ μ B ≠ 0 ∧ μ (A \ B) ≠ 0 := by
  classical
  by_contra h
  have hb (n : ℕ) : ∃ b : Bool, ∀ᵐ x ∂μ, x ∈ A → f x n = b := by
    let B := A ∩ {x | f x n = true}
    have hmB : MeasurableSet B := hA.inter (((measurable_pi_apply n).comp hm) (measurableSet_singleton true))
    by_cases hn : μ B = 0
    · refine ⟨false, ae_iff.mpr ?_⟩
      have he : {x | ¬(x ∈ A → f x n = false)} = B := by
        ext x
        cases hf : f x n <;> simp [B, hf]
      rwa [he]
    · have hn' : μ (A \ B) = 0 := by
        by_contra hc
        exact h ⟨B, inter_subset_left, hmB, hn, hc⟩
      refine ⟨true, ae_iff.mpr ?_⟩
      have he : {x | ¬(x ∈ A → f x n = true)} = A \ B := by
        ext x
        by_cases ha : x ∈ A <;> simp [B, ha]
      rwa [he]
  choose b hb using hb
  have hall : ∀ᵐ x ∂μ, ∀ n, x ∈ A → f x n = b n := ae_all_iff.mpr hb
  have hzero : μ {x | f x = b} = 0 := by
    by_cases hn : ∃ x, f x = b
    · obtain ⟨y, hy⟩ := hn
      apply measure_mono_null _ (hz y)
      intro x hx
      exact Set.mem_singleton_iff.mpr (hi ((show f x = b from hx).trans hy.symm))
    · have he : {x | f x = b} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hn ⟨x, hx⟩)
      simp [he]
  have havoid : ∀ᵐ x ∂μ, ¬ f x = b := ae_iff.mpr (by simpa only [not_not] using hzero)
  apply hpos
  have hout : ∀ᵐ x ∂μ, x ∉ A := by
    filter_upwards [hall, havoid] with x hx hy
    exact fun ha => hy (funext fun n => hx n ha)
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hout

lemma disjoint_pos {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : ∀ A : Set X, MeasurableSet A → μ A ≠ 0 →
      ∃ B : Set X, B ⊆ A ∧ MeasurableSet B ∧ μ B ≠ 0 ∧ μ (A \ B) ≠ 0) :
    ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ (∀ n, μ (A n) ≠ 0) ∧
      Pairwise (fun n m => Disjoint (A n) (A m)) := by
  let U := {A : Set X // MeasurableSet A ∧ μ A ≠ 0}
  have h (V : U) := hs V.1 V.2.1 V.2.2
  choose B hsub hm hp hd using h
  let W : ℕ → U := Nat.rec ⟨univ, MeasurableSet.univ, by simp⟩
    (fun _ V => ⟨V.1 \ B V, V.2.1.diff (hm V), hd V⟩)
  have hw : Antitone (fun n => (W n).1) := by
    apply antitone_nat_of_succ_le
    intro n
    exact sdiff_subset
  refine ⟨fun n => B (W n), fun n => hm (W n), fun n => hp (W n), ?_⟩
  have hh (n m : ℕ) (hlt : n < m) : Disjoint (B (W n)) (B (W m)) := by
    apply Set.disjoint_left.mpr
    intro x hxn hxm
    exact (hw (Nat.succ_le_of_lt hlt) (hsub (W m) hxm)).2 hxn
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with hlt | hlt
  · exact hh n m hlt
  · exact (hh m n hlt).symm

lemma allocate {X : Type} [MeasurableSpace X] (D : ℕ → Set X)
    (hm : ∀ j, MeasurableSet (D j)) :
    ∃ R : ℕ → Set X, (∀ j, MeasurableSet (R j)) ∧
      (∀ j, R j ⊆ D j) ∧ Pairwise (fun j k => Disjoint (R j) (R k)) ∧
      (∀ x, (∃ j, x ∈ D j) → ∃ j, x ∈ R j) := by
  classical
  let R := fun j : ℕ => D j \ ⋃ k : Fin j, D k
  refine ⟨R, fun j => (hm j).diff (MeasurableSet.iUnion fun k => hm k), fun _ => sdiff_subset, ?_, ?_⟩
  · have hd (j k : ℕ) (hjk : j < k) : Disjoint (R j) (R k) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hy.2 (Set.mem_iUnion.mpr ⟨⟨j, hjk⟩, hx.1⟩)
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hd j k h
    · exact (hd k j h).symm
  · intro x hx
    refine ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
    intro hh
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hh
    exact (Nat.find_min hx k.isLt) hk

lemma encode_sets {X I : Type} [MeasurableSpace X] [Countable I]
    (C : X → Set I) (hm : ∀ i, MeasurableSet {x | i ∈ C x}) :
    ∃ P : X → ℕ, Measurable P ∧
      ∀ x y, (C x).Finite → (C y).Finite → P x = P y → C x = C y := by
  classical
  have he (D : Finset I) : MeasurableSet {x | C x = (D : Set I)} := by
    have h : {x | C x = (D : Set I)} = ⋂ i : I, {x | i ∈ C x ↔ i ∈ D} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact Set.ext_iff
    rw [h]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ D
    · simpa [hi] using hm i
    · convert (hm i).compl using 1
      ext x
      simp [hi]
  have hf : MeasurableSet {x | (C x).Finite} := by
    have h : {x | (C x).Finite} = ⋃ D : Finset I, {x | C x = (D : Set I)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        exact ⟨h.toFinset, h.coe_toFinset.symm⟩
      · rintro ⟨D, h⟩
        rw [h]
        exact D.finite_toSet
    rw [h]
    exact MeasurableSet.iUnion he
  obtain ⟨e, hei⟩ := Countable.exists_injective_nat (Finset I)
  let F : X → Finset I := fun x => if h : (C x).Finite then h.toFinset else ∅
  have hF (x : X) (h : (C x).Finite) : (F x : Set I) = C x := by
    dsimp only [F]
    rw [dif_pos h, h.coe_toFinset]
  refine ⟨e ∘ F, measurable_to_countable' ?_, ?_⟩
  · intro n
    have hh : (e ∘ F) ⁻¹' {n} = (⋃ D : Finset I, ⋃ _ : e D = n, {x | C x = (D : Set I)}) ∪
        (⋃ _ : e ∅ = n, {x | (C x).Finite}ᶜ) := by
      ext x
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_union, mem_iUnion, mem_ofPred_eq, mem_compl_iff]
      by_cases hx : (C x).Finite
      · simp only [hx, not_true_eq_false, exists_false, or_false]
        constructor
        · intro h
          exact ⟨F x, h, (hF x hx).symm⟩
        · rintro ⟨D, hD, hD'⟩
          have hEq : F x = D := Finset.coe_injective ((hF x hx).trans hD')
          rwa [hEq]
      · have hnone : ¬ ∃ D : Finset I, e D = n ∧ C x = (D : Set I) := by
          rintro ⟨D, _, hD⟩
          exact hx (hD.symm ▸ D.finite_toSet)
        simp [hx, hnone, F]
    rw [hh]
    exact (MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun _ => he D).union
      (MeasurableSet.iUnion fun _ => hf.compl)
  · intro x y hx hy h
    rw [← hF x hx, ← hF y hy, hei h]

end OMA.Generator227710

open OMA.Generator227710 in
theorem OMA.solution : type_of% @OMA.S_mo_227710.main := by
  classical
  intro X _ _ μ _ T h0 hmul hp hfree herg
  have hinv (g : G) : Function.Involutive (T g) := by
    intro x
    rw [← hmul, symmDiff_self]
    exact h0 x
  obtain ⟨f, hfm, hfi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  obtain ⟨A, hAm, hAp, hAd⟩ := disjoint_pos μ
    (split_pos μ (zero_points μ T hinv hp hfree) f hfm hfi)
  let e : ℕ → G := fun j => (Encodable.decode j).getD ∅
  have hes : Function.Surjective e := by
    intro g
    exact ⟨Encodable.encode g, by simp [e, Encodable.encodek]⟩
  have hhit (n : ℕ) : ∀ᵐ x ∂μ, ∃ j, T (e j) x ∈ A n := by
    let U := ⋃ g, T g ⁻¹' A n
    have hmU : MeasurableSet U := MeasurableSet.iUnion fun g => (hp g).measurable (hAm n)
    have hU (g : G) : T g ⁻¹' U = U := by
      ext x
      change T g x ∈ U ↔ x ∈ U
      simp only [U, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k ∆ g, by rwa [hmul]⟩
      · rintro ⟨k, hk⟩
        exact ⟨k ∆ g, by rwa [← hmul, symmDiff_assoc, symmDiff_self, symmDiff_bot]⟩
    have h1 : μ U = 1 := by
      rcases herg U hmU (fun g => (hU g).eventuallyEq) with hz | h1
      · exfalso
        apply hAp n
        apply measure_mono_null _ hz
        intro x hx
        exact mem_iUnion.mpr ⟨∅, by simpa only [mem_preimage, h0] using hx⟩
      · exact h1
    have hh : ∀ᵐ x ∂μ, x ∈ U := mem_ae_iff.mpr (show μ Uᶜ = 0 by
      rw [measure_compl hmU (measure_ne_top μ _), measure_univ, h1, tsub_self])
    filter_upwards [hh] with x hx
    obtain ⟨g, hg⟩ := mem_iUnion.mp hx
    obtain ⟨j, rfl⟩ := hes g
    exact ⟨j, hg⟩
  have halloc (n : ℕ) := allocate (fun j => T (e j) ⁻¹' A n) (fun j => (hp (e j)).measurable (hAm n))
  choose R hRm hRs hRd hRc using halloc
  let V : ℕ → ℕ → Set X := fun n j => T (e j) ⁻¹' R n j
  have hVm (n j : ℕ) : MeasurableSet (V n j) := (hp (e j)).measurable (hRm n j)
  have hVs (n j : ℕ) : V n j ⊆ A n := by
    intro x hx
    have h := hRs n j hx
    change T (e j) (T (e j) x) ∈ A n at h
    rwa [hinv (e j) x] at h
  have hfin (n : ℕ) : ∀ᵐ x ∂μ, {j | x ∈ V n j}.Finite := by
    apply ae_finite_setOfPred_mem
    have heq (j : ℕ) : μ (V n j) = μ (R n j) :=
      (hp (e j)).measure_preimage (hRm n j).nullMeasurableSet
    simp_rw [heq, ← measure_iUnion (hRd n) (hRm n)]
    exact measure_ne_top μ _
  let C : X → Set (ℕ × ℕ) := fun x => {p | x ∈ V p.1 p.2 ∧ f (T (e p.2) x) p.1 = true}
  have hCm (p : ℕ × ℕ) : MeasurableSet {x | p ∈ C x} :=
    (hVm p.1 p.2).inter (((measurable_pi_apply p.1).comp (hfm.comp (hp (e p.2)).measurable)) (measurableSet_singleton true))
  have hCf : ∀ᵐ x ∂μ, (C x).Finite := by
    have hh : ∀ᵐ x ∂μ, ∀ n, {j | x ∈ V n j}.Finite := ae_all_iff.mpr hfin
    filter_upwards [hh] with x hx
    by_cases h : ∃ p, p ∈ C x
    · obtain ⟨p, hp'⟩ := h
      apply ((hx p.1).image (fun j => (p.1, j))).subset
      intro q hq
      change x ∈ V q.1 q.2 ∧ _ at hq
      have he : q.1 = p.1 := by
        by_contra hn
        exact Set.disjoint_left.mp (hAd hn) (hVs _ _ hq.1) (hVs _ _ hp'.1)
      exact ⟨q.2, he ▸ hq.1, Prod.ext he.symm rfl⟩
    · have he : C x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp' => h ⟨p, hp'⟩
      simp [he]
  obtain ⟨P, hPm, hPi⟩ := encode_sets C hCm
  have hok : ∀ᵐ x ∂μ, (∀ n, ∃ j, T (e j) x ∈ A n) ∧ (∀ g, (C (T g x)).Finite) :=
    (ae_all_iff.mpr hhit).and (ae_all_iff.mpr fun g => (hp g).quasiMeasurePreserving.ae hCf)
  obtain ⟨N, hNsub, hNm, hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hok)
  refine ⟨P, hPm, Nᶜ, hNm.compl, by simpa, ?_⟩
  intro x hx y hy hxy
  have good (z : X) (hz : z ∈ Nᶜ) : (∀ n, ∃ j, T (e j) z ∈ A n) ∧ (∀ g, (C (T g z)).Finite) := by
    by_contra h
    exact hz (hNsub h)
  have same (g : G) : C (T g x) = C (T g y) :=
    hPi _ _ ((good x hx).2 g) ((good y hy).2 g) (congrFun hxy g)
  apply hfi
  funext n
  have detect (z : X) (hz : z ∈ Nᶜ) : f z n = true ↔ ∃ j, (n, j) ∈ C (T (e j) z) := by
    constructor
    · intro hf
      obtain ⟨j, hj⟩ := hRc n z ((good z hz).1 n)
      exact ⟨j, by simpa only [C, mem_ofPred_eq, V, mem_preimage, hinv (e j) z] using And.intro hj hf⟩
    · rintro ⟨j, hj⟩
      have hh : f (T (e j) (T (e j) z)) n = true := hj.2
      simpa only [hinv (e j) z] using hh
  have hiff : f x n = true ↔ f y n = true := by
    rw [detect x hx, detect y hy]
    simp_rw [same]
  cases hx' : f x n <;> cases hy' : f y n <;> simp_all
