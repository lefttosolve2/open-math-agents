import OMAStatements.S_arxiv_1804_10183

/-!
# Proof of arxiv-1804.10183

Proves Lemma 11, equation (9) of Kortchemski and Richier: for an i.i.d. sequence `x : ℕ → Ω → ℤ`
and `j ≤ n`, `lastLadder` factors as `μ record * μ firstLadderAfter` and equals
`μ survives * μ firstLadderAfter`.

Because `Fin m → ℤ` is countable, every finite-dimensional cylinder event `{ω | (fun i => x (f i) ω) ∈ E}`
decomposes as a countable disjoint union of single-trajectory cylinders `⋂ i, x (f i) ⁻¹' {a i}`.
Using `iIndepFun.measure_inter_preimage_eq_mul` and `IdentDistrib`, the measure of any such event
depends only on `E` whenever `f` is injective, and disjoint injective index maps yield product
measures via `ENNReal.tsum_prod'` / `ENNReal.tsum_mul_left` / `ENNReal.tsum_mul_right`.
-/

namespace OMA.P_arxiv_1804_10183

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

private noncomputable def cyl {Ω : Type} (x : ℕ → Ω → ℤ) {m : ℕ}
    (f : Fin m → ℕ) (a : Fin m → ℤ) : Set Ω :=
  ⋂ i : Fin m, x (f i) ⁻¹' {a i}

private def event {Ω : Type} (x : ℕ → Ω → ℤ) {m : ℕ}
    (f : Fin m → ℕ) (E : Set (Fin m → ℤ)) : Set Ω :=
  {ω : Ω | (fun i : Fin m => x (f i) ω) ∈ E}

private lemma measurableSet_cyl {Ω : Type} [MeasurableSpace Ω] (x : ℕ → Ω → ℤ)
    (hx_meas : ∀ i, Measurable (x i)) {m : ℕ} (f : Fin m → ℕ) (a : Fin m → ℤ) :
    MeasurableSet (cyl x f a) := by
  refine MeasurableSet.iInter fun i => ?_
  exact hx_meas (f i) (measurableSet_singleton (a i))

private lemma event_eq_iUnion_cyl {Ω : Type} (x : ℕ → Ω → ℤ) {m : ℕ}
    (f : Fin m → ℕ) (E : Set (Fin m → ℤ)) :
    event x f E = ⋃ a : {a : Fin m → ℤ // a ∈ E}, cyl x f a.1 := by
  ext ω
  simp only [event, cyl, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, mem_singleton_iff,
    Subtype.exists]
  constructor
  · intro hω
    exact ⟨fun i => x (f i) ω, hω, fun _ => rfl⟩
  · rintro ⟨a, haE, hω⟩
    have heq : (fun i => x (f i) ω) = a := funext hω
    simpa [heq] using haE

private lemma pairwise_disjoint_cyl {Ω : Type} (x : ℕ → Ω → ℤ) {m : ℕ}
    (f : Fin m → ℕ) (E : Set (Fin m → ℤ)) :
    Pairwise fun a b : {a : Fin m → ℤ // a ∈ E} => Disjoint (cyl x f a.1) (cyl x f b.1) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro ω hωa hωb
  apply hab
  apply Subtype.ext
  funext i
  simp only [cyl, mem_iInter, mem_preimage, mem_singleton_iff] at hωa hωb
  exact (hωa i).symm.trans (hωb i)

private lemma measure_cyl_eq_prod {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : ℕ → Ω → ℤ) (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x μ)
    (hx_ident : ∀ i, IdentDistrib (x i) (x 0) μ μ)
    {m : ℕ} (f : Fin m → ℕ) (hf : Function.Injective f) (a : Fin m → ℤ) :
    μ (cyl x f a) = ∏ i : Fin m, μ (x 0 ⁻¹' {a i}) := by
  classical
  let S : Finset ℕ := Finset.univ.image f
  let b : ℕ → ℤ := fun k => if hk : ∃ i : Fin m, f i = k then a hk.choose else 0
  have hb : ∀ i : Fin m, b (f i) = a i := by
    intro i
    have hk : ∃ r : Fin m, f r = f i := ⟨i, rfl⟩
    have hi : hk.choose = i := hf hk.choose_spec
    simp [b, hk, hi]
  have hset : cyl x f a = ⋂ k ∈ S, x k ⁻¹' {b k} := by
    ext ω
    simp only [cyl, S, mem_iInter, mem_preimage, mem_singleton_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hω k
      rintro ⟨i, hik⟩
      subst hik
      simpa [hb i] using hω i
    · intro hω i
      have h := hω (f i) ⟨i, rfl⟩
      simpa [hb i] using h
  rw [hset]
  rw [hx_indep.measure_inter_preimage_eq_mul S (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_image (fun i _ j _ hij => hf hij)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hb i]
  rw [← Measure.map_apply (hx_meas (f i)) (measurableSet_singleton (a i)),
    (hx_ident (f i)).map_eq,
    Measure.map_apply (hx_meas 0) (measurableSet_singleton (a i))]

private lemma measure_event_eq_tsum {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : ℕ → Ω → ℤ) (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x μ)
    (hx_ident : ∀ i, IdentDistrib (x i) (x 0) μ μ)
    {m : ℕ} (f : Fin m → ℕ) (hf : Function.Injective f) (E : Set (Fin m → ℤ)) :
    μ (event x f E) = ∑' (a : {a : Fin m → ℤ // a ∈ E}), ∏ i : Fin m, μ (x 0 ⁻¹' {a.1 i}) := by
  rw [event_eq_iUnion_cyl, measure_iUnion (pairwise_disjoint_cyl x f E)
    (fun a => measurableSet_cyl x hx_meas f a.1)]
  refine tsum_congr fun a => ?_
  exact measure_cyl_eq_prod μ x hx_meas hx_indep hx_ident f hf a.1

private lemma measure_event_congr {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : ℕ → Ω → ℤ) (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x μ)
    (hx_ident : ∀ i, IdentDistrib (x i) (x 0) μ μ)
    {m : ℕ} (f g : Fin m → ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (E : Set (Fin m → ℤ)) :
    μ (event x f E) = μ (event x g E) := by
  rw [measure_event_eq_tsum μ x hx_meas hx_indep hx_ident f hf E,
    measure_event_eq_tsum μ x hx_meas hx_indep hx_ident g hg E]

private lemma measure_cyl_inter_cyl {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : ℕ → Ω → ℤ) (hx_indep : iIndepFun x μ)
    {m₁ m₂ : ℕ} (f₁ : Fin m₁ → ℕ) (f₂ : Fin m₂ → ℕ)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : ∀ i j, f₁ i ≠ f₂ j)
    (a : Fin m₁ → ℤ) (b : Fin m₂ → ℤ) :
    μ (cyl x f₁ a ∩ cyl x f₂ b) =
      (∏ i : Fin m₁, μ (x (f₁ i) ⁻¹' {a i})) * (∏ j : Fin m₂, μ (x (f₂ j) ⁻¹' {b j})) := by
  classical
  let S₁ : Finset ℕ := Finset.univ.image f₁
  let S₂ : Finset ℕ := Finset.univ.image f₂
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hk₁ hk₂
    obtain ⟨i, hi⟩ := hk₁
    obtain ⟨j, hj⟩ := hk₂
    exact hdisj i j (hi.trans hj.symm)
  let c : ℕ → ℤ := fun k =>
    if hk₁ : ∃ i : Fin m₁, f₁ i = k then a hk₁.choose
    else if hk₂ : ∃ j : Fin m₂, f₂ j = k then b hk₂.choose else 0
  have hc₁ : ∀ i : Fin m₁, c (f₁ i) = a i := by
    intro i
    have hk₁ : ∃ r : Fin m₁, f₁ r = f₁ i := ⟨i, rfl⟩
    have hi : hk₁.choose = i := hf₁ hk₁.choose_spec
    simp [c, hk₁, hi]
  have hc₂ : ∀ j : Fin m₂, c (f₂ j) = b j := by
    intro j
    have hnot : ¬ ∃ i : Fin m₁, f₁ i = f₂ j := fun ⟨i, hi⟩ => hdisj i j hi
    have hk₂ : ∃ r : Fin m₂, f₂ r = f₂ j := ⟨j, rfl⟩
    have hj : hk₂.choose = j := hf₂ hk₂.choose_spec
    simp [c, hnot, hk₂, hj]
  have hset : cyl x f₁ a ∩ cyl x f₂ b = ⋂ k ∈ (S₁ ∪ S₂), x k ⁻¹' {c k} := by
    ext ω
    simp only [cyl, S₁, S₂, mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h₁, h₂⟩ k (⟨i, hi⟩ | ⟨j, hj⟩)
      · subst hi; simpa [hc₁ i] using h₁ i
      · subst hj; simpa [hc₂ j] using h₂ j
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simpa [hc₁ i] using h (f₁ i) (Or.inl ⟨i, rfl⟩)
      · simpa [hc₂ j] using h (f₂ j) (Or.inr ⟨j, rfl⟩)
  rw [hset]
  rw [hx_indep.measure_inter_preimage_eq_mul (S₁ ∪ S₂) (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_union hS_disj]
  congr 1
  · rw [Finset.prod_image (fun i _ j _ hij => hf₁ hij)]
    exact Finset.prod_congr rfl fun i _ => by rw [hc₁ i]
  · rw [Finset.prod_image (fun i _ j _ hij => hf₂ hij)]
    exact Finset.prod_congr rfl fun j _ => by rw [hc₂ j]

private lemma measure_event_inter_event {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : ℕ → Ω → ℤ) (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x μ)
    {m₁ m₂ : ℕ} (f₁ : Fin m₁ → ℕ) (f₂ : Fin m₂ → ℕ)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : ∀ i j, f₁ i ≠ f₂ j)
    (E₁ : Set (Fin m₁ → ℤ)) (E₂ : Set (Fin m₂ → ℤ)) :
    μ (event x f₁ E₁ ∩ event x f₂ E₂) = μ (event x f₁ E₁) * μ (event x f₂ E₂) := by
  have hunion₁ : event x f₁ E₁ = ⋃ a : {a : Fin m₁ → ℤ // a ∈ E₁}, cyl x f₁ a.1 :=
    event_eq_iUnion_cyl x f₁ E₁
  have hunion₂ : event x f₂ E₂ = ⋃ b : {b : Fin m₂ → ℤ // b ∈ E₂}, cyl x f₂ b.1 :=
    event_eq_iUnion_cyl x f₂ E₂
  have hinter : event x f₁ E₁ ∩ event x f₂ E₂ =
      ⋃ p : {a : Fin m₁ → ℤ // a ∈ E₁} × {b : Fin m₂ → ℤ // b ∈ E₂},
        cyl x f₁ p.1.1 ∩ cyl x f₂ p.2.1 := by
    ext ω
    simp only [hunion₁, hunion₂, mem_inter_iff, mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a, b, ha, hb⟩
    · rintro ⟨a, b, ha, hb⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hpwd : Pairwise fun p q : {a : Fin m₁ → ℤ // a ∈ E₁} × {b : Fin m₂ → ℤ // b ∈ E₂} =>
      Disjoint (cyl x f₁ p.1.1 ∩ cyl x f₂ p.2.1) (cyl x f₁ q.1.1 ∩ cyl x f₂ q.2.1) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro ω ⟨hω₁p, hω₂p⟩ ⟨hω₁q, hω₂q⟩
    apply hpq
    ext i
    · simp only [cyl, mem_iInter, mem_preimage, mem_singleton_iff] at hω₁p hω₁q
      exact (hω₁p i).symm.trans (hω₁q i)
    · simp only [cyl, mem_iInter, mem_preimage, mem_singleton_iff] at hω₂p hω₂q
      exact (hω₂p i).symm.trans (hω₂q i)
  have hmeas_p : ∀ p : {a : Fin m₁ → ℤ // a ∈ E₁} × {b : Fin m₂ → ℤ // b ∈ E₂},
      MeasurableSet (cyl x f₁ p.1.1 ∩ cyl x f₂ p.2.1) := fun p =>
    (measurableSet_cyl x hx_meas f₁ p.1.1).inter (measurableSet_cyl x hx_meas f₂ p.2.1)
  have hlhs : μ (event x f₁ E₁ ∩ event x f₂ E₂) =
      ∑' p : {a : Fin m₁ → ℤ // a ∈ E₁} × {b : Fin m₂ → ℤ // b ∈ E₂},
        μ (cyl x f₁ p.1.1) * μ (cyl x f₂ p.2.1) := by
    rw [hinter, measure_iUnion hpwd hmeas_p]
    refine tsum_congr fun p => ?_
    rw [measure_cyl_inter_cyl μ x hx_indep f₁ f₂ hf₁ hf₂ hdisj p.1.1 p.2.1]
    have hm₁ : μ (cyl x f₁ p.1.1) = ∏ i : Fin m₁, μ (x (f₁ i) ⁻¹' {p.1.1 i}) := by
      classical
      let S₁ : Finset ℕ := Finset.univ.image f₁
      let c₁ : ℕ → ℤ := fun k => if hk : ∃ i : Fin m₁, f₁ i = k then p.1.1 hk.choose else 0
      have hc₁ : ∀ i : Fin m₁, c₁ (f₁ i) = p.1.1 i := fun i => by
        have hk : ∃ r : Fin m₁, f₁ r = f₁ i := ⟨i, rfl⟩
        simp [c₁, hk, hf₁ hk.choose_spec]
      have hset₁ : cyl x f₁ p.1.1 = ⋂ k ∈ S₁, x k ⁻¹' {c₁ k} := by
        ext ω
        simp only [cyl, S₁, mem_iInter, mem_preimage, mem_singleton_iff, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨fun h k ⟨i, hi⟩ => hi ▸ by simpa [hc₁ i] using h i,
          fun h i => by simpa [hc₁ i] using h (f₁ i) ⟨i, rfl⟩⟩
      rw [hset₁, hx_indep.measure_inter_preimage_eq_mul S₁ (fun _ _ => measurableSet_singleton _),
        Finset.prod_image (fun i _ j _ hij => hf₁ hij)]
      exact Finset.prod_congr rfl fun i _ => by rw [hc₁ i]
    have hm₂ : μ (cyl x f₂ p.2.1) = ∏ j : Fin m₂, μ (x (f₂ j) ⁻¹' {p.2.1 j}) := by
      classical
      let S₂ : Finset ℕ := Finset.univ.image f₂
      let c₂ : ℕ → ℤ := fun k => if hk : ∃ j : Fin m₂, f₂ j = k then p.2.1 hk.choose else 0
      have hc₂ : ∀ j : Fin m₂, c₂ (f₂ j) = p.2.1 j := fun j => by
        have hk : ∃ r : Fin m₂, f₂ r = f₂ j := ⟨j, rfl⟩
        simp [c₂, hk, hf₂ hk.choose_spec]
      have hset₂ : cyl x f₂ p.2.1 = ⋂ k ∈ S₂, x k ⁻¹' {c₂ k} := by
        ext ω
        simp only [cyl, S₂, mem_iInter, mem_preimage, mem_singleton_iff, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact ⟨fun h k ⟨j, hj⟩ => hj ▸ by simpa [hc₂ j] using h j,
          fun h j => by simpa [hc₂ j] using h (f₂ j) ⟨j, rfl⟩⟩
      rw [hset₂, hx_indep.measure_inter_preimage_eq_mul S₂ (fun _ _ => measurableSet_singleton _),
        Finset.prod_image (fun i _ j _ hij => hf₂ hij)]
      exact Finset.prod_congr rfl fun j _ => by rw [hc₂ j]
    rw [hm₁, hm₂]
  have hrhs₁ : μ (event x f₁ E₁) = ∑' a : {a : Fin m₁ → ℤ // a ∈ E₁}, μ (cyl x f₁ a.1) := by
    rw [hunion₁, measure_iUnion (pairwise_disjoint_cyl x f₁ E₁)
      (fun a => measurableSet_cyl x hx_meas f₁ a.1)]
  have hrhs₂ : μ (event x f₂ E₂) = ∑' b : {b : Fin m₂ → ℤ // b ∈ E₂}, μ (cyl x f₂ b.1) := by
    rw [hunion₂, measure_iUnion (pairwise_disjoint_cyl x f₂ E₂)
      (fun b => measurableSet_cyl x hx_meas f₂ b.1)]
  rw [hlhs, hrhs₁, hrhs₂, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

end OMA.P_arxiv_1804_10183

open OMA.S_arxiv_1804_10183 OMA.P_arxiv_1804_10183 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hx_meas hx_indep hx_ident j n hjn
  let fRev : Fin j → ℕ := fun i => i.rev.val
  let fId : Fin j → ℕ := fun i => i.val
  let gId : Fin (n - j) → ℕ := fun i => i.val
  let gShift : Fin (n - j) → ℕ := fun i => j + i.val
  have hfRev_inj : Function.Injective fRev := by
    intro a b hab
    exact Fin.rev_injective (Fin.ext hab)
  have hfId_inj : Function.Injective fId := Fin.val_injective
  have hgId_inj : Function.Injective gId := Fin.val_injective
  have hgShift_inj : Function.Injective gShift := by
    intro a b hab
    ext
    dsimp [gShift] at hab
    omega
  have hdisj : ∀ (i : Fin j) (k : Fin (n - j)), fRev i ≠ gShift k := by
    intro i k
    have hi : i.rev.val < j := i.rev.isLt
    dsimp [fRev, gShift]
    omega
  let E_surv : Set (Fin j → ℤ) := {a : Fin j → ℤ | ∀ k : Fin j, 0 ≤ prefixSum a k}
  let E_neg : Set (Fin (n - j) → ℤ) := {b : Fin (n - j) → ℤ | ∀ k : Fin (n - j), prefixSum b k < 0}
  have hfact :
      μ (event x fRev E_surv ∩ event x gShift E_neg) =
        μ (event x fRev E_surv) * μ (event x gShift E_neg) :=
    measure_event_inter_event μ x hx_meas hx_indep fRev gShift hfRev_inj hgShift_inj hdisj
      E_surv E_neg
  have hright : μ (event x gShift E_neg) = μ (event x gId E_neg) :=
    measure_event_congr μ x hx_meas hx_indep hx_ident gShift gId hgShift_inj hgId_inj E_neg
  have hrec : μ (event x fRev E_surv) = μ (event x fId E_surv) :=
    measure_event_congr μ x hx_meas hx_indep hx_ident fRev fId hfRev_inj hfId_inj E_surv
  change μ (event x fRev E_surv ∩ event x gShift E_neg) =
      μ (event x fRev E_surv) * μ (event x gId E_neg) ∧
    μ (event x fRev E_surv) * μ (event x gId E_neg) =
      μ (event x fId E_surv) * μ (event x gId E_neg)
  refine ⟨?_, ?_⟩
  · rw [hfact, hright]
  · rw [hrec]
