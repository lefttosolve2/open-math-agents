import OMAStatements.S_mo_351214

open ProbabilityTheory MeasureTheory Set
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace OMA.S_mo_351214
universe u

section
variable {X Y Z W : Type u}

theorem first_meas [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] :
    Measurable (first : (X × Y) × Z → _) := measurable_fst

theorem second_meas [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] :
    Measurable (second : (X × Y) × Z → _) := (measurable_snd.comp measurable_fst).prodMk measurable_snd

theorem first_lip [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] :
    LipschitzWith 1 (first : (X × Y) × Z → _) :=
  LipschitzWith.of_dist_le_mul fun x y => by simp only [NNReal.coe_one,one_mul,Prod.dist_eq,first]; exact le_max_left _ _

theorem second_lip [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] :
    LipschitzWith 1 (second : (X × Y) × Z → _) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [second,NNReal.coe_one,one_mul,Prod.dist_eq]
    exact max_le_max (le_max_right _ _) le_rfl

theorem unique_law_iff [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [PseudoMetricSpace Z] [MeasurableSpace Z]
    (L : Measure (X × Y)) (R : Measure (Y × Z)) (m : Measure ((X × Y) × Z)) :
    universal L R m ↔ ∀ other : Measure ((X × Y) × Z), IsProbabilityMeasure other → joins L R other → other = m := by
  constructor
  · intro hu ρ hρ hj
    obtain ⟨k,hk,_⟩ := hu ((X × Y) × Z) ρ first second ⟨first_lip,first_meas,hj.1⟩
      ⟨second_lip,second_meas,hj.2⟩ (fun _ => rfl)
    have he : k = id := by
      funext z;exact Prod.ext (hk.2.1 z) (congrArg (Prod.snd : Y × Z → Z) (hk.2.2 z))
    simpa [he] using hk.1.2.map_eq
  · intro law V _ _ ρ _ f g hf hg hc
    let k := fun v => (f v,(g v).2)
    have hm : Measurable k := hf.2.measurable.prodMk (measurable_snd.comp hg.2.measurable)
    have hkf : first ∘ k = f := rfl
    have hkg : second ∘ k = g := by funext v;exact Prod.ext (hc v) rfl
    have hl : LipschitzWith 1 k := LipschitzWith.of_dist_le_mul (fun x y => by
      simp only [NNReal.coe_one,one_mul,k,Prod.dist_eq]
      exact max_le (by simpa only [NNReal.coe_one,one_mul,Prod.dist_eq] using hf.1.dist_le_mul x y)
        (by have h := hg.1.dist_le_mul x y; rw [Prod.dist_eq,NNReal.coe_one,one_mul] at h;exact (le_max_right _ _).trans h))
    have hj : joins L R (ρ.map k) := ⟨by rw [Measure.map_map first_meas hm,hkf,hf.2.map_eq],
      by rw [Measure.map_map second_meas hm,hkg,hg.2.map_eq]⟩
    refine ⟨k,⟨⟨hl,hm,law _ (Measure.isProbabilityMeasure_map hm.aemeasurable) hj⟩,fun _ => rfl,congrFun hkg⟩,?_⟩
    intro k' h;funext v;exact Prod.ext (h.2.1 v) (congrArg (Prod.snd : Y × Z → Z) (h.2.2 v))
end

section
variable {X Y Z : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def chain (μ : Measure X) (P : Kernel X Y) (Q : Kernel Y Z) :=
  (μ ⊗ₘ P) ⊗ₘ Q.prodMkLeft X

theorem chain_laws (μ : Measure X) [IsProbabilityMeasure μ] (P : Kernel X Y) (Q : Kernel Y Z)
    [IsMarkovKernel P] [IsMarkovKernel Q] :
    joins (μ ⊗ₘ P) ((P ∘ₘ μ) ⊗ₘ Q) (chain μ P Q) ∧
      (chain μ P Q).map outer = μ ⊗ₘ (Q ∘ₖ P) := by
  have hr : (chain μ P Q).map second = (P ∘ₘ μ) ⊗ₘ Q := by
    ext s hs
    rw [Measure.map_apply second_meas hs,chain,Measure.compProd_apply (second_meas hs),Measure.compProd_apply hs]
    change (∫⁻ xy : X × Y, Q xy.2 (Prod.mk xy.2 ⁻¹' s) ∂μ ⊗ₘ P) = _
    rw [← Measure.snd_compProd]
    exact (lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd).symm
  refine ⟨⟨Measure.fst_compProd _ _,hr⟩,?_⟩
  have hm : Measurable (outer : (X × Y) × Z → X × Z) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hm hs,chain,Measure.compProd_apply (hm hs),Measure.compProd_apply hs]
  rw [Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hm hs))]
  apply lintegral_congr;intro x
  exact (Kernel.comp_apply' Q P x (measurable_prodMk_left hs)).symm

theorem markov_glue [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    (L : Measure (X × Y)) (R : Measure (Y × Z)) [IsProbabilityMeasure L] [IsProbabilityMeasure R]
    (shared : L.snd = R.fst) : let m := L ⊗ₘ R.condKernel.prodMkLeft X
    IsProbabilityMeasure m ∧ joins L R m ∧
      m.map outer = L.fst ⊗ₘ (R.condKernel ∘ₖ L.condKernel) := by
  dsimp only
  have h := chain_laws L.fst L.condKernel R.condKernel
  have hL := L.disintegrate L.condKernel
  have hR := R.disintegrate R.condKernel
  have hy : L.condKernel ∘ₘ L.fst = R.fst := by rw [← Measure.snd_compProd,hL,shared]
  unfold chain at h
  rw [hy,hL,hR] at h
  exact ⟨inferInstance,h⟩
end

section
variable {X Y Z : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [PseudoMetricSpace Z] [MeasurableSpace Z]

theorem graph_meas (a : Y → X) (ha : Measurable a) : Measurable (graphLift (Z:=Z) a) :=
  ((ha.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd

theorem graph_universal [MeasurableEq X] (R : Measure (Y × Z)) [IsProbabilityMeasure R]
    (a : Y → X) (ha : Measurable a) :
    let L := R.fst.map (fun y => (a y,y))
    let m := R.map (graphLift a)
    joins L R m ∧ universal L R m := by
  dsimp only
  let F := graphLift (Z:=Z) a
  have hg : Measurable (fun y : Y => (a y,y)) := ha.prodMk measurable_id
  have hf : Measurable F := graph_meas a ha
  have p : (first : (X × Y) × Z → _) ∘ F = (fun y => (a y,y)) ∘ Prod.fst := rfl
  have q : (second : (X × Y) × Z → _) ∘ F = id := rfl
  constructor
  · constructor
    · change (R.map F).map first = (R.map Prod.fst).map _
      rw [Measure.map_map first_meas hf,Measure.map_map hg measurable_fst,p]
    · change (R.map F).map second = R
      rw [Measure.map_map second_meas hf,q,Measure.map_id]
  · apply (unique_law_iff _ _ _).mpr
    intro m _ hj
    have hL : ∀ᵐ xy ∂(R.fst.map (fun y => (a y,y))), xy.1 = a xy.2 :=
      (ae_map_iff hg.aemeasurable (measurableSet_eq_fun measurable_fst (ha.comp measurable_snd))).mpr (.of_forall (fun _ => rfl))
    rw [← hj.1] at hL
    have he := ae_of_ae_map first_meas.aemeasurable hL
    change m = R.map F
    rw [← hj.2,Measure.map_map hf second_meas]
    conv_lhs => rw [← Measure.map_id (μ:=m)]
    apply Measure.map_congr
    filter_upwards [he] with w hw
    exact Prod.ext (Prod.ext hw rfl) rfl
end

section
variable {X Y Z : Type u} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [PseudoMetricSpace Z] [MeasurableSpace Z]

theorem factor_forces_law {V : Type*} [MeasurableSpace V] {ν : Measure V}
    (l : V → X × Y) (r : V → Y × Z) (hl : Measurable l) (hr : Measurable r)
    {m : Measure ((X × Y) × Z)} (k : (X × Y) × Z → V) (hk : MeasurePreserving k m ν)
    (hkf : ∀ w, l (k w) = first w) (hkg : ∀ w, r (k w) = second w) :
    ν.map (fun v => (l v,(r v).2)) = m := by
  have hm : Measurable (fun v => (l v,(r v).2)) := hl.prodMk (measurable_snd.comp hr)
  rw [← hk.map_eq,Measure.map_map hm hk.measurable]
  have eq : (fun v => (l v,(r v).2)) ∘ k = id := by
    funext w;dsimp; rw [hkf,hkg];rfl
  rw [eq,Measure.map_id]

theorem coin_probability {A : Type*} [MeasurableSpace A] (x y : A) : IsProbabilityMeasure (coin x y) := by
  constructor
  simp [coin,← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem map_coin {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {f : A → B} (hm : Measurable f)
    (x y : A) : (coin x y).map f = coin (f x) (f y) := by
  simp [coin,Measure.map_smul,Measure.map_add _ _ hm,Measure.map_dirac' hm]

theorem coins_join : joins leftCoin rightCoin diagonal ∧ joins leftCoin rightCoin opposite := by
  constructor <;> constructor
  · exact map_coin first_meas _ _
  · exact map_coin second_meas _ _
  · exact map_coin first_meas _ _
  · change (coin _ _).map second = _
    rw [map_coin second_meas];unfold second rightCoin coin;rw [add_comm]

theorem different_coins : diagonal ≠ opposite := by
  intro h
  have e := congrArg (fun m : Measure ((UnitInterval × Unit) × UnitInterval) => m {((0,()),(0:UnitInterval))}) h
  norm_num [diagonal,opposite,coin,Measure.dirac_apply_of_mem,Measure.dirac_apply',measurableSet_singleton] at e
end

section
theorem no_common_lifts (V : Type u) [PseudoMetricSpace V] [MeasurableSpace V] (ν : Measure V)
    (l : V → UnitInterval × Unit) (r : V → Unit × UnitInterval) (hl : Measurable l) (hr : Measurable r) :
    ¬ (admitsPair ν l r diagonal ∧ admitsPair ν l r opposite) := by
  rintro ⟨⟨k,hk,hk1,hk2⟩,⟨g,hg,hg1,hg2⟩⟩
  exact different_coins ((factor_forces_law l r hl hr k hk.2 hk1 hk2).symm.trans
    (factor_forces_law l r hl hr g hg.2 hg1 hg2))

theorem cone_coins (m : Measure ((UnitInterval × Unit) × UnitInterval)) (hm : joins leftCoin rightCoin m) :
    arrow first m leftCoin ∧ arrow second m rightCoin := ⟨⟨first_lip,first_meas,hm.1⟩,
      ⟨second_lip,second_meas,hm.2⟩⟩
end

section
variable {X Y Z V : Type u} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace V]

theorem independent_iff (L : Measure (X × Y)) [IsProbabilityMeasure L] (Q : Kernel Y Z) [IsMarkovKernel Q]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (f : V → X × Y) (g : V → Y × Z) (hf : Measurable f) (hg : Measurable g) :
    independentCone L Q ρ f g ↔
      MeasurePreserving (fun v => (f v,(g v).2)) ρ (L ⊗ₘ Q.prodMkLeft X) := by
  have hm : Measurable (fun v => (f v,(g v).2)) := hf.prodMk (measurable_snd.comp hg)
  have rect (A : Set (X × Y)) (hA : MeasurableSet A) (B : Set Z) (hB : MeasurableSet B) :
      (ρ.map (fun v => (f v,(g v).2))) (A ×ˢ B) = ρ ((f ⁻¹' A) ∩ ((fun v => (g v).2) ⁻¹' B)) :=
    Measure.map_apply hm (hA.prod hB)
  constructor
  · intro h
    haveI := Measure.isProbabilityMeasure_map (μ:=ρ) hm.aemeasurable
    refine ⟨hm,Measure.ext_prod (fun hA hB => ?_)⟩
    rw [rect _ hA _ hB,Measure.compProd_apply_prod hA hB]
    exact h _ hA _ hB
  · intro h A hA B hB
    rw [← rect A hA B hB,h.map_eq,Measure.compProd_apply_prod hA hB];rfl

theorem independent_lift [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] [PseudoMetricSpace V]
    (L : Measure (X × Y)) [IsProbabilityMeasure L] (Q : Kernel Y Z) [IsMarkovKernel Q]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (f : V → X × Y) (g : V → Y × Z)
    (hf : arrow f ρ L) (hg : arrow g ρ (L.snd ⊗ₘ Q)) (hc : ∀ v, (f v).2 = (g v).1) :
    independentCone L Q ρ f g ↔ ∃! k : V → (X × Y) × Z,
      arrow k ρ (L ⊗ₘ Q.prodMkLeft X) ∧ (∀ v, first (k v) = f v) ∧ (∀ v, second (k v) = g v) := by
  rw [independent_iff L Q ρ f g hf.2.measurable hg.2.measurable]
  let k := fun v => (f v,(g v).2)
  have uniq (k' : V → (X × Y) × Z) (h1 : ∀ v, first (k' v) = f v) (h2 : ∀ v, second (k' v) = g v) :
      k'=k := by funext v;exact Prod.ext (h1 v) (congrArg (Prod.snd : Y × Z → Z) (h2 v))
  constructor
  · intro h
    have hl : LipschitzWith 1 k := LipschitzWith.of_dist_le_mul (fun x y => by
      simp only [NNReal.coe_one,one_mul,k,Prod.dist_eq]
      exact max_le (by simpa only [NNReal.coe_one,one_mul,Prod.dist_eq] using hf.1.dist_le_mul x y)
        (by have h := hg.1.dist_le_mul x y; rw [Prod.dist_eq,NNReal.coe_one,one_mul] at h;exact (le_max_right _ _).trans h))
    exact ⟨k,⟨⟨hl,h⟩,fun _ => rfl,fun v => Prod.ext (hc v) rfl⟩,fun k' hk => uniq k' hk.2.1 hk.2.2⟩
  · rintro ⟨k',hk,_⟩
    have e := uniq k' hk.2.1 hk.2.2
    change MeasurePreserving k _ _
    rw [← e];exact hk.1.2
end

section
theorem full :
    (∀ (X Y : Type u) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → Y), Measurable f →
      (μ.map f ≤ ν ↔ MeasurePreserving f μ ν)) ∧
    (∀ (X Y Z : Type u) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      (L : Measure (X × Y)) (R : Measure (Y × Z)) (m : Measure ((X × Y) × Z)),
      universal L R m ↔ ∀ other : Measure ((X × Y) × Z), IsProbabilityMeasure other → joins L R other → other=m) ∧
    (∀ (X Y Z : Type u) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
      (L : Measure (X × Y)) (R : Measure (Y × Z)) [IsProbabilityMeasure L] [IsProbabilityMeasure R],
      L.snd = R.fst → let m := L ⊗ₘ R.condKernel.prodMkLeft X
        IsProbabilityMeasure m ∧ joins L R m ∧
        m.map outer = L.fst ⊗ₘ (R.condKernel ∘ₖ L.condKernel)) ∧
    (∀ (X Y Z V : Type u) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] [PseudoMetricSpace V]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V]
      (L : Measure (X × Y)) [IsProbabilityMeasure L] (Q : Kernel Y Z) [IsMarkovKernel Q] (ρ : Measure V)
      [IsProbabilityMeasure ρ] (f : V → X × Y) (g : V → Y × Z), arrow f ρ L → arrow g ρ (L.snd ⊗ₘ Q) →
      (∀ v, (f v).2 = (g v).1) →
      (independentCone L Q ρ f g ↔ ∃! k : V → (X × Y) × Z, arrow k ρ (L ⊗ₘ Q.prodMkLeft X) ∧
        (∀ v, first (k v) = f v) ∧ (∀ v, second (k v) = g v))) ∧
    (∀ (X Y Z : Type u) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
      [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq X]
      (R : Measure (Y × Z)) [IsProbabilityMeasure R] (a : Y → X), Measurable a →
      let L := R.fst.map (fun y => (a y,y))
      let m := R.map (graphLift a)
      joins L R m ∧ universal L R m) ∧
    (IsProbabilityMeasure diagonal ∧ IsProbabilityMeasure opposite ∧ diagonal ≠ opposite ∧
      (arrow first diagonal leftCoin ∧ arrow second diagonal rightCoin) ∧
      (arrow first opposite leftCoin ∧ arrow second opposite rightCoin) ∧
      ∀ (V : Type u) [PseudoMetricSpace V] [MeasurableSpace V] (ν : Measure V)
      (l : V → UnitInterval × Unit) (r : V → Unit × UnitInterval), Measurable l → Measurable r →
        ¬ (admitsPair ν l r diagonal ∧ admitsPair ν l r opposite)) := by
  refine ⟨?_,fun _ _ _ _ _ _ _ _ _ => unique_law_iff,fun _ _ _ _ _ _ _ _ _ _ => markov_glue,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => independent_lift,fun _ _ _ _ _ _ _ _ _ _ => graph_universal,?_⟩
  · intro X Y _ _ μ ν _ _ f hf
    haveI := Measure.isProbabilityMeasure_map (μ:=μ) hf.aemeasurable
    exact ⟨fun h => ⟨hf,Measure.eq_of_le_of_measure_univ_eq h (by simp)⟩,fun h => h.map_eq.le⟩
  · exact ⟨coin_probability _ _,coin_probability _ _,different_coins,cone_coins _ coins_join.1,
      cone_coins _ coins_join.2,fun V _ _ => no_common_lifts V⟩
end

end OMA.S_mo_351214

theorem OMA.solution : type_of% @OMA.S_mo_351214.main := by
  exact OMA.S_mo_351214.full
