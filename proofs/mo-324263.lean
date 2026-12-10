import OMAStatements.S_mo_324263

open OMA.S_mo_324263

section OrderComplexMaps

private noncomputable def vertexPoint {P : Type*} [Fintype P] [PartialOrder P] (p₀ : P) :
    OrderComplex P :=
  open Classical in
  ⟨fun q => if q = p₀ then 1 else 0, by
    refine ⟨fun q => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · dsimp only; rw [Finset.sum_eq_single p₀ (fun _ _ h => if_neg h) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · intro a ha b hb _
      have ha' : a = p₀ := by
        by_contra hne
        simp [hne] at ha
      have hb' : b = p₀ := by
        by_contra hne
        simp [hne] at hb
      subst ha'; subst hb'
      exact Or.inl le_rfl⟩

private lemma orderComplexFun_mem {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : P →o Q) (x : OrderComplex P) :
    orderComplexFun f x.1 ∈ OrderComplex Q := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro q
    exact Finset.sum_nonneg fun p _ => x.2.1 p
  · unfold orderComplexFun
    have hfib : ∑ q : Q, ∑ p ∈ Finset.univ.filter (fun p => f p = q), x.1 p =
        ∑ p : P, x.1 p :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hfib, x.2.2.1]
  · intro q₁ hq₁ q₂ hq₂ _
    have hex : ∀ q, orderComplexFun f x.1 q ≠ 0 → ∃ p : P, f p = q ∧ x.1 p ≠ 0 := by
      intro q hq
      unfold orderComplexFun at hq
      obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      exact ⟨p, (Finset.mem_filter.mp hp_mem).2, hp_ne⟩
    obtain ⟨p₁, rfl, hp₁⟩ := hex q₁ hq₁
    obtain ⟨p₂, rfl, hp₂⟩ := hex q₂ hq₂
    by_cases hp : p₁ = p₂
    · subst hp; exact Or.inl le_rfl
    · rcases x.2.2.2 hp₁ hp₂ hp with hle | hle
      · exact Or.inl (f.monotone hle)
      · exact Or.inr (f.monotone hle)

private noncomputable def orderComplexMap {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : P →o Q) : C(OrderComplex P, OrderComplex Q) where
  toFun x := ⟨orderComplexFun f x.1, orderComplexFun_mem f x⟩
  continuous_toFun := by
    classical
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun q => ?_
    unfold orderComplexFun
    refine continuous_finsetSum _ fun p _ => ?_
    exact (continuous_apply p).comp continuous_subtype_val

private lemma orderComplexMap_id {P : Type*} [Fintype P] [PartialOrder P] :
    orderComplexMap (OrderHom.id : P →o P) = ContinuousMap.id (OrderComplex P) := by
  classical
  ext x q
  change (∑ p ∈ Finset.univ.filter (fun p => p = q), x.1 p) = x.1 q
  rw [Finset.sum_eq_single q]
  · intro p hp hne
    exfalso
    exact hne (Finset.mem_filter.mp hp).2
  · intro h
    exfalso
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private lemma orderComplexMap_comp {P Q R : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] [Fintype R] [PartialOrder R]
    (g : Q →o R) (f : P →o Q) :
    orderComplexMap (g.comp f) = (orderComplexMap g).comp (orderComplexMap f) := by
  classical
  ext x r
  change (∑ p ∈ Finset.univ.filter (fun p => g (f p) = r), x.1 p) =
    ∑ q ∈ Finset.univ.filter (fun q => g q = r),
      ∑ p ∈ Finset.univ.filter (fun p => f p = q), x.1 p
  rw [← Finset.sum_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨f p, h, rfl⟩, fun ⟨q, hq, hp⟩ => by rw [hp, hq]⟩
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

private lemma orderComplexMap_const {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (q₀ : Q) :
    orderComplexMap (OrderHom.const P q₀) = ContinuousMap.const (OrderComplex P) (vertexPoint q₀) := by
  classical
  ext x q
  change (∑ p ∈ Finset.univ.filter (fun _ : P => q₀ = q), x.1 p) =
    if q = q₀ then 1 else 0
  by_cases hq : q = q₀
  · subst hq
    simp [x.2.2.1]
  · have hne : q₀ ≠ q := Ne.symm hq
    simp [hq, hne]

end OrderComplexMaps

section OrderHomotopy

private noncomputable def cumLT {P : Type*} [Fintype P] [PartialOrder P]
    (x : P → ℝ) (p : P) : ℝ :=
  open Classical in
  ∑ r ∈ Finset.univ.filter (fun r => r < p), x r

private noncomputable def cumLE {P : Type*} [Fintype P] [PartialOrder P]
    (x : P → ℝ) (p : P) : ℝ :=
  open Classical in
  ∑ r ∈ Finset.univ.filter (fun r => r ≤ p), x r

private lemma cumLE_eq_cumLT_add {P : Type*} [Fintype P] [PartialOrder P]
    (x : P → ℝ) (p : P) :
    cumLE x p = cumLT x p + x p := by
  classical
  unfold cumLE cumLT
  have hset : Finset.univ.filter (fun r => r ≤ p) =
      insert p (Finset.univ.filter (fun r => r < p)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma cumLT_nonneg {P : Type*} [Fintype P] [PartialOrder P]
    (x : OrderComplex P) (p : P) : 0 ≤ cumLT x.1 p := by
  classical
  exact Finset.sum_nonneg fun r _ => x.2.1 r

private lemma cumLE_le_one {P : Type*} [Fintype P] [PartialOrder P]
    (x : OrderComplex P) (p : P) : cumLE x.1 p ≤ 1 := by
  classical
  calc
    cumLE x.1 p ≤ ∑ r : P, x.1 r :=
      Finset.sum_le_univ_sum_of_nonneg x.2.1
    _ = 1 := x.2.2.1

private lemma cumLE_le_cumLT_of_lt {P : Type*} [Fintype P] [PartialOrder P]
    (x : OrderComplex P) {p₁ p₂ : P} (hlt : p₁ < p₂) :
    cumLE x.1 p₁ ≤ cumLT x.1 p₂ := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => x.2.1 r)
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact lt_of_le_of_lt hr hlt

private noncomputable def splitA {P : Type*} [Fintype P] [PartialOrder P]
    (t : ℝ) (x : P → ℝ) (p : P) : ℝ :=
  max 0 (min (cumLE x p) t - cumLT x p)

private noncomputable def splitB {P : Type*} [Fintype P] [PartialOrder P]
    (t : ℝ) (x : P → ℝ) (p : P) : ℝ :=
  max 0 (cumLE x p - max (cumLT x p) t)

private lemma splitA_add_splitB {P : Type*} [Fintype P] [PartialOrder P]
    (t : ℝ) (x : OrderComplex P) (p : P) :
    splitA t x.1 p + splitB t x.1 p = x.1 p := by
  unfold splitA splitB
  have hR : cumLE x.1 p = cumLT x.1 p + x.1 p := cumLE_eq_cumLT_add x.1 p
  have hx : 0 ≤ x.1 p := x.2.1 p
  rw [hR]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma splitA_zero {P : Type*} [Fintype P] [PartialOrder P]
    (x : OrderComplex P) (p : P) : splitA 0 x.1 p = 0 := by
  unfold splitA
  have hL : 0 ≤ cumLT x.1 p := cumLT_nonneg x p
  have hR : cumLE x.1 p = cumLT x.1 p + x.1 p := cumLE_eq_cumLT_add x.1 p
  have hx : 0 ≤ x.1 p := x.2.1 p
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma splitB_one {P : Type*} [Fintype P] [PartialOrder P]
    (x : OrderComplex P) (p : P) : splitB 1 x.1 p = 0 := by
  unfold splitB
  have hR1 : cumLE x.1 p ≤ 1 := cumLE_le_one x p
  simp only [max_def]
  split_ifs <;> linarith

private lemma orderComplexMap_homotopic_of_le {P Q : Type*}
    [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]
    {f g : P →o Q} (hfg : f ≤ g) :
    ContinuousMap.Homotopic (orderComplexMap f) (orderComplexMap g) := by
  classical
  let Hfun : unitInterval × OrderComplex P → Q → ℝ :=
    fun tx q =>
      (∑ p ∈ Finset.univ.filter (fun p => f p = q), splitA tx.1.1 tx.2.1 p) +
      (∑ p ∈ Finset.univ.filter (fun p => g p = q), splitB tx.1.1 tx.2.1 p)
  have hHmem : ∀ tx : unitInterval × OrderComplex P, Hfun tx ∈ OrderComplex Q := by
    rintro ⟨t, x⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q
      exact add_nonneg (Finset.sum_nonneg fun p _ => le_max_left _ _)
        (Finset.sum_nonneg fun p _ => le_max_left _ _)
    · dsimp only [Hfun]
      rw [Finset.sum_add_distrib]
      have hfibA : (∑ q : Q, ∑ p ∈ Finset.univ.filter (fun p => f p = q), splitA t.1 x.1 p) =
          ∑ p : P, splitA t.1 x.1 p :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      have hfibB : (∑ q : Q, ∑ p ∈ Finset.univ.filter (fun p => g p = q), splitB t.1 x.1 p) =
          ∑ p : P, splitB t.1 x.1 p :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hfibA, hfibB, ← Finset.sum_add_distrib]
      have hsum : ∑ p : P, (splitA t.1 x.1 p + splitB t.1 x.1 p) = ∑ p : P, x.1 p :=
        Finset.sum_congr rfl fun p _ => splitA_add_splitB t.1 x p
      rw [hsum, x.2.2.1]
    · intro q₁ hq₁ q₂ hq₂ _
      have hdecomp : ∀ q, Hfun (t, x) q ≠ 0 →
          (∃ p : P, f p = q ∧ 0 < splitA t.1 x.1 p) ∨
          (∃ p : P, g p = q ∧ 0 < splitB t.1 x.1 p) := by
        intro q hq
        have hpos : 0 < Hfun (t, x) q :=
          lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg fun p _ => le_max_left _ _)
            (Finset.sum_nonneg fun p _ => le_max_left _ _)) (Ne.symm hq)
        have hsumA_nn : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p => f p = q), splitA t.1 x.1 p :=
          Finset.sum_nonneg fun p _ => le_max_left _ _
        have hsumB_nn : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p => g p = q), splitB t.1 x.1 p :=
          Finset.sum_nonneg fun p _ => le_max_left _ _
        by_cases hA : (∑ p ∈ Finset.univ.filter (fun p => f p = q), splitA t.1 x.1 p) = 0
        · right
          have hBne : (∑ p ∈ Finset.univ.filter (fun p => g p = q), splitB t.1 x.1 p) ≠ 0 := by
            intro hB; dsimp only [Hfun] at hq; rw [hA, hB, add_zero] at hq; exact hq rfl
          obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBne
          exact ⟨p, (Finset.mem_filter.mp hp_mem).2, lt_of_le_of_ne (le_max_left _ _) (Ne.symm hp_ne)⟩
        · left
          obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
          exact ⟨p, (Finset.mem_filter.mp hp_mem).2, lt_of_le_of_ne (le_max_left _ _) (Ne.symm hp_ne)⟩
      have hA_info : ∀ p, 0 < splitA t.1 x.1 p → x.1 p ≠ 0 ∧ cumLT x.1 p < t.1 := by
        intro p hp
        unfold splitA at hp
        have hlt : 0 < min (cumLE x.1 p) t.1 - cumLT x.1 p := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hp; exact lt_irrefl 0 hp
        have hR : cumLE x.1 p = cumLT x.1 p + x.1 p := cumLE_eq_cumLT_add x.1 p
        have hmin1 : cumLT x.1 p < cumLE x.1 p := by
          have := lt_of_lt_of_le (sub_pos.mp hlt) (min_le_left _ _); exact this
        have hmin2 : cumLT x.1 p < t.1 := lt_of_lt_of_le (sub_pos.mp hlt) (min_le_right _ _)
        exact ⟨by linarith, hmin2⟩
      have hB_info : ∀ p, 0 < splitB t.1 x.1 p → x.1 p ≠ 0 ∧ t.1 < cumLE x.1 p := by
        intro p hp
        unfold splitB at hp
        have hlt : 0 < cumLE x.1 p - max (cumLT x.1 p) t.1 := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hp; exact lt_irrefl 0 hp
        have hR : cumLE x.1 p = cumLT x.1 p + x.1 p := cumLE_eq_cumLT_add x.1 p
        have hmax1 : cumLT x.1 p < cumLE x.1 p := lt_of_le_of_lt (le_max_left _ _) (sub_pos.mp hlt)
        have hmax2 : t.1 < cumLE x.1 p := lt_of_le_of_lt (le_max_right _ _) (sub_pos.mp hlt)
        exact ⟨by linarith, hmax2⟩
      have hAB : ∀ p₁ p₂, 0 < splitA t.1 x.1 p₁ → 0 < splitB t.1 x.1 p₂ → f p₁ ≤ g p₂ := by
        intro p₁ p₂ h1 h2
        obtain ⟨hx1, hlt1⟩ := hA_info p₁ h1
        obtain ⟨hx2, hlt2⟩ := hB_info p₂ h2
        have hp12 : p₁ ≤ p₂ := by
          by_cases heq : p₁ = p₂
          · subst heq; exact le_rfl
          · rcases x.2.2.2 hx1 hx2 heq with hle | hle
            · exact hle
            · exfalso
              have hlt : p₂ < p₁ := lt_of_le_of_ne hle (Ne.symm heq)
              have hcum := cumLE_le_cumLT_of_lt x hlt
              linarith
        exact (f.monotone hp12).trans (hfg p₂)
      rcases hdecomp q₁ hq₁ with ⟨p₁, rfl, h1⟩ | ⟨p₁, rfl, h1⟩ <;>
      rcases hdecomp q₂ hq₂ with ⟨p₂, rfl, h2⟩ | ⟨p₂, rfl, h2⟩
      · by_cases heq : p₁ = p₂
        · subst heq; exact Or.inl le_rfl
        · rcases x.2.2.2 (hA_info p₁ h1).1 (hA_info p₂ h2).1 heq with hle | hle
          · exact Or.inl (f.monotone hle)
          · exact Or.inr (f.monotone hle)
      · exact Or.inl (hAB p₁ p₂ h1 h2)
      · exact Or.inr (hAB p₂ p₁ h2 h1)
      · by_cases heq : p₁ = p₂
        · subst heq; exact Or.inl le_rfl
        · rcases x.2.2.2 (hB_info p₁ h1).1 (hB_info p₂ h2).1 heq with hle | hle
          · exact Or.inl (g.monotone hle)
          · exact Or.inr (g.monotone hle)
  have hHcont : Continuous Hfun := by
    refine continuous_pi fun q => Continuous.add ?_ ?_
    · refine continuous_finsetSum _ fun p _ => ?_
      have hcL : Continuous (fun tx : unitInterval × OrderComplex P => cumLT tx.2.1 p) :=
        continuous_finsetSum _ fun r _ => (continuous_apply r).comp (continuous_subtype_val.comp continuous_snd)
      have hcR : Continuous (fun tx : unitInterval × OrderComplex P => cumLE tx.2.1 p) :=
        continuous_finsetSum _ fun r _ => (continuous_apply r).comp (continuous_subtype_val.comp continuous_snd)
      have hct : Continuous (fun tx : unitInterval × OrderComplex P => tx.1.1) :=
        continuous_subtype_val.comp continuous_fst
      exact continuous_const.max ((hcR.min hct).sub hcL)
    · refine continuous_finsetSum _ fun p _ => ?_
      have hcL : Continuous (fun tx : unitInterval × OrderComplex P => cumLT tx.2.1 p) :=
        continuous_finsetSum _ fun r _ => (continuous_apply r).comp (continuous_subtype_val.comp continuous_snd)
      have hcR : Continuous (fun tx : unitInterval × OrderComplex P => cumLE tx.2.1 p) :=
        continuous_finsetSum _ fun r _ => (continuous_apply r).comp (continuous_subtype_val.comp continuous_snd)
      have hct : Continuous (fun tx : unitInterval × OrderComplex P => tx.1.1) :=
        continuous_subtype_val.comp continuous_fst
      exact continuous_const.max (hcR.sub (hcL.max hct))
  let H : ContinuousMap.Homotopy (orderComplexMap g) (orderComplexMap f) :=
    { toFun := fun tx => ⟨Hfun tx, hHmem tx⟩
      continuous_toFun := hHcont.subtype_mk _
      map_zero_left := fun x => by
        ext q
        change (∑ p ∈ Finset.univ.filter (fun p => f p = q), splitA 0 x.1 p) +
          (∑ p ∈ Finset.univ.filter (fun p => g p = q), splitB 0 x.1 p) =
          ∑ p ∈ Finset.univ.filter (fun p => g p = q), x.1 p
        have hA0 : ∀ p, splitA 0 x.1 p = 0 := splitA_zero x
        have hB0 : ∀ p, splitB 0 x.1 p = x.1 p := fun p => by
          have := splitA_add_splitB 0 x p; rw [hA0 p, zero_add] at this; exact this
        simp [hA0, hB0]
      map_one_left := fun x => by
        ext q
        change (∑ p ∈ Finset.univ.filter (fun p => f p = q), splitA 1 x.1 p) +
          (∑ p ∈ Finset.univ.filter (fun p => g p = q), splitB 1 x.1 p) =
          ∑ p ∈ Finset.univ.filter (fun p => f p = q), x.1 p
        have hB1 : ∀ p, splitB 1 x.1 p = 0 := splitB_one x
        have hA1 : ∀ p, splitA 1 x.1 p = x.1 p := fun p => by
          have := splitA_add_splitB 1 x p; rw [hB1 p, add_zero] at this; exact this
        simp [hA1, hB1] }
  exact ContinuousMap.Homotopic.symm ⟨H⟩

end OrderHomotopy

section Criteria

private lemma contractible_of_conical {P : Type*} [Fintype P] [PartialOrder P]
    (f : P →o P) (p₀ : P)
    (h : (∀ x, x ≤ f x ∧ p₀ ≤ f x) ∨ (∀ x, f x ≤ x ∧ f x ≤ p₀)) :
    ContractibleSpace (OrderComplex P) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨vertexPoint p₀, ?_⟩
  rw [← orderComplexMap_id, ← orderComplexMap_const p₀]
  rcases h with hup | hdn
  · have h1 : ContinuousMap.Homotopic (orderComplexMap (OrderHom.id : P →o P)) (orderComplexMap f) :=
      orderComplexMap_homotopic_of_le (fun x => (hup x).1)
    have h2 : ContinuousMap.Homotopic (orderComplexMap (OrderHom.const P p₀)) (orderComplexMap f) :=
      orderComplexMap_homotopic_of_le (fun x => (hup x).2)
    exact h1.trans h2.symm
  · have h1 : ContinuousMap.Homotopic (orderComplexMap f) (orderComplexMap (OrderHom.id : P →o P)) :=
      orderComplexMap_homotopic_of_le (fun x => (hdn x).1)
    have h2 : ContinuousMap.Homotopic (orderComplexMap f) (orderComplexMap (OrderHom.const P p₀)) :=
      orderComplexMap_homotopic_of_le (fun x => (hdn x).2)
    exact h1.symm.trans h2

private lemma contractible_of_bounded {P : Type*} [Fintype P] [PartialOrder P]
    (h : (∃ t : P, ∀ x, x ≤ t) ∨ (∃ b : P, ∀ x, b ≤ x)) :
    ContractibleSpace (OrderComplex P) := by
  rcases h with ⟨t, ht⟩ | ⟨b, hb⟩
  · exact contractible_of_conical (OrderHom.const P t) t (Or.inl fun x => ⟨ht x, le_rfl⟩)
  · exact contractible_of_conical (OrderHom.const P b) b (Or.inr fun x => ⟨hb x, le_rfl⟩)

private lemma homotopyEquiv_of_isBeatPoint {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (x : P) (hx : IsBeatPoint x) :
    Nonempty (ContinuousMap.HomotopyEquiv (OrderComplex P) (OrderComplex {y : P // y ≠ x})) := by
  let ι : {y : P // y ≠ x} →o P := ⟨Subtype.val, fun _ _ h => h⟩
  rcases hx with ⟨m, hxm, hmin⟩ | ⟨m, hmx, hmax⟩
  · have hmx_ne : m ≠ x := ne_of_gt hxm
    let r : P →o {y : P // y ≠ x} :=
      { toFun := fun y => if hy : y = x then ⟨m, hmx_ne⟩ else ⟨y, hy⟩
        monotone' := fun y₁ y₂ hle => by
          by_cases h1 : y₁ = x <;> by_cases h2 : y₂ = x
          · simp [h1, h2]
          · simp only [h1, h2, dite_true, dite_false]
            exact hmin y₂ (lt_of_le_of_ne (h1 ▸ hle) (Ne.symm h2))
          · simp only [h1, h2, dite_true, dite_false]
            exact show y₁ ≤ m from le_of_lt (lt_of_le_of_lt (h2 ▸ hle) hxm)
          · simp only [h1, h2, dite_false]
            exact hle }
    have hri : r.comp ι = OrderHom.id := by
      ext ⟨y, hy⟩
      change (if h : y = x then (⟨m, hmx_ne⟩ : {y : P // y ≠ x}) else ⟨y, h⟩).val = y
      simp [hy]
    have hir : (OrderHom.id : P →o P) ≤ ι.comp r := by
      intro y
      change y ≤ (if h : y = x then (⟨m, hmx_ne⟩ : {y : P // y ≠ x}) else ⟨y, h⟩).val
      by_cases hy : y = x
      · subst hy; simp [le_of_lt hxm]
      · simp [hy]
    refine ⟨{
      toFun := orderComplexMap r
      invFun := orderComplexMap ι
      left_inv := by
        rw [← orderComplexMap_comp, ← orderComplexMap_id]
        exact (orderComplexMap_homotopic_of_le hir).symm
      right_inv := by
        rw [← orderComplexMap_comp, hri, orderComplexMap_id] }⟩
  · have hmx_ne : m ≠ x := ne_of_lt hmx
    let r : P →o {y : P // y ≠ x} :=
      { toFun := fun y => if hy : y = x then ⟨m, hmx_ne⟩ else ⟨y, hy⟩
        monotone' := fun y₁ y₂ hle => by
          by_cases h1 : y₁ = x <;> by_cases h2 : y₂ = x
          · simp [h1, h2]
          · simp only [h1, h2, dite_true, dite_false]
            exact show m ≤ y₂ from le_of_lt (lt_of_lt_of_le hmx (h1 ▸ hle))
          · simp only [h1, h2, dite_true, dite_false]
            exact hmax y₁ (lt_of_le_of_ne (h2 ▸ hle) h1)
          · simp only [h1, h2, dite_false]
            exact hle }
    have hri : r.comp ι = OrderHom.id := by
      ext ⟨y, hy⟩
      change (if h : y = x then (⟨m, hmx_ne⟩ : {y : P // y ≠ x}) else ⟨y, h⟩).val = y
      simp [hy]
    have hir : ι.comp r ≤ (OrderHom.id : P →o P) := by
      intro y
      change (if h : y = x then (⟨m, hmx_ne⟩ : {y : P // y ≠ x}) else ⟨y, h⟩).val ≤ y
      by_cases hy : y = x
      · subst hy; simp [le_of_lt hmx]
      · simp [hy]
    refine ⟨{
      toFun := orderComplexMap r
      invFun := orderComplexMap ι
      left_inv := by
        rw [← orderComplexMap_comp, ← orderComplexMap_id]
        exact orderComplexMap_homotopic_of_le hir
      right_inv := by
        rw [← orderComplexMap_comp, hri, orderComplexMap_id] }⟩

private lemma contractible_of_isConeSubcomplex {P : Type*} [Fintype P] [PartialOrder P]
    (K : Set (P → ℝ)) (hK : IsConeSubcomplex K) : ContractibleSpace K := by
  classical
  rcases hK with ⟨_, p₀, hp₀, hconv⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨fun q => if q = p₀ then 1 else 0, hp₀⟩, ⟨{
    toFun := fun tx =>
      ⟨fun q => (1 - tx.1.1) * tx.2.1 q + tx.1.1 * (if q = p₀ then 1 else 0),
        hconv tx.2.1 tx.2.2 tx.1.1 tx.1.2.1 tx.1.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun q => ?_
      have hct : Continuous (fun tx : unitInterval × K => tx.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have hcx : Continuous (fun tx : unitInterval × K => tx.2.1 q) :=
        (continuous_apply q).comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub hct).mul hcx).add (hct.mul continuous_const)
    map_zero_left := fun x => by
      ext q; simp
    map_one_left := fun x => by
      ext q; simp }⟩⟩

private structure TwoAntichain where
  val : Bool
  deriving DecidableEq

private instance : Fintype TwoAntichain :=
  Fintype.ofEquiv Bool
    { toFun := TwoAntichain.mk
      invFun := TwoAntichain.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

private instance : PartialOrder TwoAntichain where
  le := Eq
  lt := fun _ _ => False
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h
  lt_iff_le_not_ge := fun a b => by
    constructor
    · intro h; exact h.elim
    · rintro ⟨rfl, h⟩; exact h rfl

private lemma not_contractible_twoAntichain :
    ∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P),
      Fintype.card P = 2 ∧ ¬ ContractibleSpace (OrderComplex P) := by
  refine ⟨TwoAntichain, inferInstance, inferInstance, ?_, ?_⟩
  · exact Fintype.card_congr
      { toFun := TwoAntichain.val
        invFun := TwoAntichain.mk
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun _ => rfl }
  · intro hcontr
    have hconn : IsPreconnected (Set.univ : Set (OrderComplex TwoAntichain)) :=
      isPreconnected_univ
    let π : OrderComplex TwoAntichain → ℝ := fun x => x.1 ⟨true⟩
    have hπ_cont : Continuous π := (continuous_apply (⟨true⟩ : TwoAntichain)).comp continuous_subtype_val
    have himg_conn : IsPreconnected (π '' Set.univ) :=
      hconn.image π hπ_cont.continuousOn
    have h0_mem : (0 : ℝ) ∈ π '' Set.univ := by
      refine ⟨vertexPoint ⟨false⟩, Set.mem_univ _, ?_⟩
      simp [π, vertexPoint]
    have h1_mem : (1 : ℝ) ∈ π '' Set.univ := by
      refine ⟨vertexPoint ⟨true⟩, Set.mem_univ _, ?_⟩
      simp [π, vertexPoint]
    have hhalf_mem : (1 / 2 : ℝ) ∈ π '' Set.univ :=
      himg_conn.ordConnected.out h0_mem h1_mem ⟨by norm_num, by norm_num⟩
    obtain ⟨x, _, hx⟩ := hhalf_mem
    have hsum : x.1 ⟨true⟩ + x.1 ⟨false⟩ = 1 := by
      have hu : (Finset.univ : Finset TwoAntichain) = {⟨true⟩, ⟨false⟩} := by
        ext ⟨b⟩; cases b <;> simp
      have h1 := x.2.2.1
      rw [hu, Finset.sum_pair (by decide)] at h1
      exact h1
    have hne_t : x.1 ⟨true⟩ ≠ 0 := by
      dsimp only [π] at hx; rw [hx]; norm_num
    have hne_f : x.1 ⟨false⟩ ≠ 0 := by
      dsimp only [π] at hx; linarith
    have hchain := x.2.2.2 hne_t hne_f (by decide : (⟨true⟩ : TwoAntichain) ≠ ⟨false⟩)
    rcases hchain with h | h <;> exact absurd (congrArg TwoAntichain.val h) (by decide)

end Criteria

theorem OMA.solution : type_of% @OMA.S_mo_324263.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q _ _ _ _ f g hfg
    exact ⟨orderComplexMap f, orderComplexMap g, fun _ => rfl, fun _ => rfl,
      orderComplexMap_homotopic_of_le hfg⟩
  · intro P _ _ f p₀ h
    exact contractible_of_conical f p₀ h
  · intro P _ _ h
    exact contractible_of_bounded h
  · intro P _ _ _ x hx
    exact homotopyEquiv_of_isBeatPoint x hx
  · intro P _ _ K hK
    exact contractible_of_isConeSubcomplex K hK
  · exact not_contractible_twoAntichain
