import OMAStatements.S_mo_198533

-- Crux
-- ∀ {k : Type u} {K : Type v} {L : Type w}
--   [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
--   [Algebra K L] [IsScalarTower k K L]
--   (Z : OMA.S_mo_198533.CurveField k K) (X : OMA.S_mo_198533.CurveField k L)
--   (π : OMA.S_mo_198533.DoubleCover k K L) (F : OMA.S_mo_198533.RankTwoBundle k K),
--   F.degree = -1 → F.Stable → π.bundleSections F 0 = ⊥

namespace OMA.S_mo_198533

open Matrix

universe u v w

variable {k : Type u} {K : Type v} {L : Type w}
variable [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
variable [Algebra K L] [IsScalarTower k K L]

private theorem fixed_descends (π : DoubleCover k K L) {a : L}
    (ha : π.involution a = a) : ∃ b : K, algebraMap K L b = a := by
  let A := π.involution.toAlgHom.equalizer (AlgHom.id K L)
  let := Subalgebra.isSimpleOrder_of_finrank π.degree
  have hA : a ∈ A := (AlgHom.mem_equalizer _ _ _).mpr ha
  rcases eq_bot_or_eq_top A with hbot | htop
  · rw [hbot] at hA
    change a ∈ Set.range (algebraMap K L) at hA
    exact hA
  · exfalso
    apply π.nontrivial_involution
    ext x
    have hx : x ∈ A := by rw [htop]; trivial
    exact (AlgHom.mem_equalizer _ _ _).mp hx

private theorem regular_iff (π : DoubleCover k K L) (F : RankTwoBundle k K)
    (s : Fin 2 → L) : s ∈ π.bundleSections F 0 ↔
      ∀ (p : Place k L) (j : Fin 2), (0 : WithTop ℤ) ≤
        p.valuation ((π.pullbackCoordinates F p *ᵥ s) j) := by
  simp only [DoubleCover.bundleSections, Submodule.mem_iInf, Submodule.mem_comap,
    Submodule.mem_pi, Set.mem_univ, true_implies]
  change (∀ p j, ((-(0 : Place k L → ℤ) p : ℤ) : WithTop ℤ) ≤
    p.valuation ((π.pullbackCoordinates F p *ᵥ s) j)) ↔ _
  simp only [Pi.zero_apply, neg_zero, WithTop.coe_zero]

private theorem base_regular (π : DoubleCover k K L) (p : Place k L) (a : K)
    (ha : (0 : WithTop ℤ) ≤ p.valuation (algebraMap K L a)) :
    (0 : WithTop ℤ) ≤ (π.below p).valuation a := by
  rw [π.valuation_pullback] at ha
  have he : 0 < π.ramification p := by
    rcases π.ramification_index p with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  cases h : (π.below p).valuation a with
  | top => simp
  | coe n =>
    rw [h, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_le_coe] at ha
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]
    rw [nsmul_eq_mul] at ha
    exact nonneg_of_mul_nonneg_right ha (by exact_mod_cast he)

private def coordVal (p : Place k K) (v : Fin 2 → K) : WithTop ℤ :=
  min (p.valuation (v 0)) (p.valuation (v 1))

private theorem coordVal_ne_top (p : Place k K) {v : Fin 2 → K} (hv : v ≠ 0) :
    coordVal p v ≠ ⊤ := by
  intro h
  obtain ⟨h0, h1⟩ := min_eq_top.mp h
  apply hv
  funext j
  fin_cases j
  · exact p.valuation.top_iff.mp h0
  · exact p.valuation.top_iff.mp h1

private theorem local_nonzero (F : RankTwoBundle k K) (p : Place k K)
    {v : Fin 2 → K} (hv : v ≠ 0) :
    (F.coordinates p : Matrix (Fin 2) (Fin 2) K) *ᵥ v ≠ 0 := by
  have hinj : Function.Injective (F.coordinates p : Matrix (Fin 2) (Fin 2) K).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (F.coordinates p).isUnit
  intro h
  apply hv
  apply hinj
  simpa only [Matrix.mulVec_zero] using h

private theorem coordVal_coe (p : Place k K) {v : Fin 2 → K} (hv : v ≠ 0) :
    ↑((coordVal p v).untopD (0 : ℤ)) = coordVal p v := by
  cases h : coordVal p v with
  | top => exact (coordVal_ne_top p hv h).elim
  | coe n => rfl

private theorem trace_zero (π : DoubleCover k K L) (F : RankTwoBundle k K)
    (hdegree : F.degree = -1) (hstable : F.Stable) {s : Fin 2 → L}
    (hs : s ∈ π.bundleSections F 0) (j : Fin 2) :
    s j + π.involution (s j) = 0 := by
  classical
  let σ := π.involution
  let t : Fin 2 → L := s + σ ∘ s
  have hfixed (i : Fin 2) : σ (t i) = t i := by
    change σ (s i + σ (s i)) = s i + σ (s i)
    rw [map_add, π.involutive (s i), add_comm]
  choose v hv using fun i => fixed_descends π (hfixed i)
  have hvmap : (algebraMap K L) ∘ v = t := funext hv
  have hreg := (regular_iff π F s).mp hs
  -- The trace is regular at every place of the base.
  have hbase (q : Place k K) (i : Fin 2) :
      (0 : WithTop ℤ) ≤ q.valuation (((F.coordinates q : Matrix (Fin 2) (Fin 2) K) *ᵥ v) i) := by
    obtain ⟨p, hp⟩ := π.surjective_below q
    have hbelow : π.below (p.conjugate σ) = π.below p :=
      ((π.fiber p (p.conjugate σ)).mpr (Or.inr rfl)).symm
    have hc : π.pullbackCoordinates F (p.conjugate σ) = π.pullbackCoordinates F p := by
      simp only [DoubleCover.pullbackCoordinates, hbelow]
    have hreg' := hreg (p.conjugate σ) i
    change (0 : WithTop ℤ) ≤ p.valuation (σ
      ((π.pullbackCoordinates F (p.conjugate σ) *ᵥ s) i)) at hreg'
    rw [hc] at hreg'
    have hmap : (π.pullbackCoordinates F p).map σ = π.pullbackCoordinates F p := by
      ext a b
      exact σ.commutes ((F.coordinates (π.below p) : Matrix (Fin 2) (Fin 2) K) a b)
    have hσ : σ ((π.pullbackCoordinates F p *ᵥ s) i) =
        (π.pullbackCoordinates F p *ᵥ (σ ∘ s)) i := by
      have h := σ.toRingHom.map_mulVec (π.pullbackCoordinates F p) s i
      change σ ((π.pullbackCoordinates F p *ᵥ s) i) =
        ((π.pullbackCoordinates F p).map σ *ᵥ (σ ∘ s)) i at h
      rwa [hmap] at h
    have ht : (0 : WithTop ℤ) ≤ p.valuation ((π.pullbackCoordinates F p *ᵥ t) i) := by
      change (0 : WithTop ℤ) ≤ p.valuation ((π.pullbackCoordinates F p *ᵥ (s + σ ∘ s)) i)
      rw [Matrix.mulVec_add, Pi.add_apply, ← hσ]
      exact p.valuation.map_le_add (hreg p i) hreg'
    rw [← hp]
    apply base_regular π p
    rw [(algebraMap K L).map_mulVec, hvmap]
    exact ht
  have hvzero : v = 0 := by
    by_contra hvne
    have hn : 0 ≤ F.lineDegree v := by
      apply finsum_nonneg
      intro p
      let w := (F.coordinates p : Matrix (Fin 2) (Fin 2) K) *ᵥ v
      have h : (0 : WithTop ℤ) ≤ coordVal p w := le_min (hbase p 0) (hbase p 1)
      change 0 ≤ (coordVal p w).untopD 0
      rw [← WithTop.coe_zero, ← coordVal_coe p (local_nonzero F p hvne),
        WithTop.coe_le_coe] at h
      exact h
    have h := hstable v hvne
    omega
  rw [hvzero] at hv
  simpa [t, σ, Function.comp_apply] using (hv j).symm

private theorem line_order_finite (Z : CurveField k K) (F : RankTwoBundle k K)
    (v : Fin 2 → K) :
    Function.HasFiniteSupport (fun p =>
      (coordVal p ((F.coordinates p : Matrix (Fin 2) (Fin 2) K) *ᵥ v)).untopD 0) := by
  apply ((F.finite_changes.union (Z.finite_divisor (v 0))).union
    (Z.finite_divisor (v 1))).subset
  intro p hp
  by_contra h
  have hF : F.coordinates p = 1 := by
    by_contra hF
    exact h (Or.inl (Or.inl hF))
  have h0 : p.order (v 0) = 0 := by
    by_contra h0
    exact h (Or.inl (Or.inr h0))
  have h1 : p.order (v 1) = 0 := by
    by_contra h1
    exact h (Or.inr h1)
  apply hp
  change (coordVal p ((F.coordinates p : Matrix (Fin 2) (Fin 2) K) *ᵥ v)).untopD 0 = 0
  rw [hF, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  change (min (p.valuation (v 0)) (p.valuation (v 1))).untopD 0 = 0
  rcases WithTop.untopD_eq_iff.mp h0 with h0 | ⟨h0, _⟩ <;>
    rcases WithTop.untopD_eq_iff.mp h1 with h1 | ⟨h1, _⟩ <;>
    simp [h0, h1]

private theorem fiber_eq_pair (π : DoubleCover k K L) (p : Place k L) :
    π.below ⁻¹' {π.below p} = {p, p.conjugate π.involution} := by
  ext q
  change π.below q = π.below p ↔ q ∈ ({p, p.conjugate π.involution} : Set (Place k L))
  rw [eq_comm, π.fiber]
  simp

private theorem lifted_orders_finite (π : DoubleCover k K L) (d : Place k K → ℤ)
    (hd : Function.HasFiniteSupport d) :
    (π.below ⁻¹' Function.support d).Finite := by
  refine hd.preimage' ?_
  intro q _
  obtain ⟨p, hp⟩ := π.surjective_below q
  rw [← hp, fiber_eq_pair]
  exact (Set.finite_singleton _).insert _

open scoped BigOperators in
private theorem sum_lifted_orders (π : DoubleCover k K L) (d : Place k K → ℤ)
    (hd : Function.HasFiniteSupport d) :
    (∑ᶠ p : Place k L, d (π.below p) * (π.ramification p : ℤ)) =
      (∑ᶠ q : Place k K, d q) * 2 := by
  classical
  let S := hd.toFinset
  let T := (lifted_orders_finite π d hd).toFinset
  have hST (p : Place k L) : p ∈ T ↔ π.below p ∈ S :=
    (lifted_orders_finite π d hd).mem_toFinset.trans hd.mem_toFinset.symm
  have hS : Function.support d ⊆ ↑S := fun _ h => hd.mem_toFinset.mpr h
  let g : Place k L → ℤ := fun p => d (π.below p) * (π.ramification p : ℤ)
  have hT : Function.support g ⊆ ↑T := by
    intro p hp
    apply Finset.mem_coe.mpr
    rw [hST]
    apply hd.mem_toFinset.mpr
    intro h
    exact hp (show g p = 0 by simp [g, h])
  change (∑ᶠ p, g p) = _
  rw [finsum_eq_sum_of_support_subset g hT, finsum_eq_sum_of_support_subset d hS,
    Finset.sum_mul, ← Finset.sum_fiberwise_of_maps_to (fun p hp => (hST p).mp hp) g]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨p, hp⟩ := π.surjective_below q
  let r := p.conjugate π.involution
  have hr : π.below r = q := ((π.fiber p r).mpr (Or.inr rfl)).symm.trans hp
  have hf : T.filter (fun a => π.below a = q) = {p, r} := by
    ext a
    rw [Finset.mem_filter, hST]
    have he : π.below a = q ↔ a = p ∨ a = r := by
      rw [← hp, eq_comm, π.fiber]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => he.mp h.2, fun h => ⟨(he.mpr h).symm ▸ hq, he.mpr h⟩⟩
  -- A split fiber contributes two terms of weight one. A ramified fiber has weight two.
  rw [hf]
  rcases π.ramification_index p with ⟨he, hne⟩ | ⟨he, hsame⟩
  · have her : π.ramification r = 1 := by
      rcases π.ramification_index r with ⟨h, _⟩ | ⟨_, hfix⟩
      · exact h
      · rcases (π.fiber r p).mp (hr.trans hp.symm) with h | h
        · exact (hne h.symm).elim
        · exact (hne (h.trans hfix).symm).elim
    rw [Finset.sum_pair (Ne.symm hne)]
    change g p + g r = d q * 2
    rw [show g p = d q by simp [g, hp, he], show g r = d q by simp [g, hr, her], mul_two]
  · change r = p at hsame
    simp [hsame, g, hp, he]

private theorem pullback_sections_eq_bot
    (Z : CurveField k K) (X : CurveField k L) (π : DoubleCover k K L)
    (F : RankTwoBundle k K) (hdegree : F.degree = -1) (hstable : F.Stable) :
    π.bundleSections F 0 = ⊥ := by
  classical
  apply (Submodule.eq_bot_iff _).mpr
  intro s hs
  by_contra hsz
  have hex : ∃ i, s i ≠ 0 := by
    by_contra! h
    exact hsz (funext h)
  obtain ⟨i, hi⟩ := hex
  let a := s i
  have hσ (j : Fin 2) : π.involution (s j) = -s j := by
    rw [← add_eq_zero_iff_eq_neg, add_comm]
    exact trace_zero π F hdegree hstable hs j
  -- The ratios with a nonzero coordinate are fixed by the deck involution.
  have hratio (j : Fin 2) : π.involution (s j / a) = s j / a := by
    change π.involution (s j / s i) = s j / s i
    calc
      _ = π.involution (s j) / π.involution (s i) := map_div₀ π.involution _ _
      _ = _ := by rw [hσ j, hσ i, neg_div_neg_eq]
  choose v hv using fun j => fixed_descends π (hratio j)
  have hscaled : s = a • ((algebraMap K L) ∘ v) := by
    funext j
    change s j = a * algebraMap K L (v j)
    rw [hv j, mul_comm, div_mul_cancel₀ _ hi]
  have hvne : v ≠ 0 := by
    intro hvz
    apply hsz
    rw [hscaled, hvz]
    ext j
    simp
  let w (q : Place k K) : Fin 2 → K := (F.coordinates q : Matrix (Fin 2) (Fin 2) K) *ᵥ v
  let d (q : Place k K) : ℤ := (coordVal q (w q)).untopD 0
  let g (p : Place k L) : ℤ := d (π.below p) * (π.ramification p : ℤ)
  have hd : Function.HasFiniteSupport d := line_order_finite Z F v
  have hg : Function.HasFiniteSupport g := by
    apply (lifted_orders_finite π d hd).subset
    intro p hp
    change d (π.below p) ≠ 0
    intro h
    exact hp (show g p = 0 by simp [g, h])
  have horder (p : Place k L) : (p.order a : WithTop ℤ) = p.valuation a := by
    cases h : p.valuation a with
    | top => exact (hi (p.valuation.top_iff.mp h)).elim
    | coe n => simp [Place.order, h]
  have hregular := (regular_iff π F s).mp hs
  have hnonneg (p : Place k L) : 0 ≤ p.order a + g p := by
    have h : (0 : WithTop ℤ) ≤ coordVal p (π.pullbackCoordinates F p *ᵥ s) :=
      le_min (hregular p 0) (hregular p 1)
    have hcoords : π.pullbackCoordinates F p *ᵥ ((algebraMap K L) ∘ v) =
        (algebraMap K L) ∘ w (π.below p) := by
      funext j
      exact ((algebraMap K L).map_mulVec
        (F.coordinates (π.below p) : Matrix (Fin 2) (Fin 2) K) v j).symm
    have hlift : coordVal p (π.pullbackCoordinates F p *ᵥ s) =
        p.valuation a + π.ramification p • coordVal (π.below p) (w (π.below p)) := by
      rw [hscaled, Matrix.mulVec_smul, hcoords]
      simp only [coordVal, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        p.valuation.map_mul, π.valuation_pullback, min_add_add_left]
      have hm : Monotone (fun x : WithTop ℤ => π.ramification p • x) :=
        fun _ _ h => nsmul_le_nsmul_right h _
      rw [hm.map_min]
    have hcoe : (d (π.below p) : WithTop ℤ) = coordVal (π.below p) (w (π.below p)) :=
      coordVal_coe _ (local_nonzero F _ hvne)
    rw [hlift, ← horder p, ← hcoe, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      ← WithTop.coe_zero, WithTop.coe_le_coe, Int.nsmul_eq_mul, mul_comm] at h
    exact h
  -- Rescaling by a contributes its principal divisor, whose degree is zero.
  have hsum := finsum_nonneg hnonneg
  rw [finsum_add_distrib (X.finite_divisor a) hg, X.principal_degree a, zero_add,
    sum_lifted_orders π d hd] at hsum
  change 0 ≤ F.lineDegree v * 2 at hsum
  have h := hstable v hvne
  omega

end OMA.S_mo_198533

theorem OMA.solution : type_of% @OMA.S_mo_198533.main := by
  intro k K L _ _ _ _ _ _ _ _ Z X _ _ π F hdegree hstable _ s _
  have hs : (s : Fin 2 → L) = 0 := by
    exact (Submodule.eq_bot_iff _).mp
      (OMA.S_mo_198533.pullback_sections_eq_bot Z X π F hdegree hstable) _ s.property
  change ∀ j, π.involution ((s : Fin 2 → L) j) = (s : Fin 2 → L) j
  rw [hs]
  simp
