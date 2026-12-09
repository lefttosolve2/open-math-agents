import OMAStatements.S_mo_391091
import Mathlib

open MvPolynomial

namespace OMA.Aux391091



theorem dim_le_of_integral {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.IsIntegral B A] : ringKrullDim A ≤ ringKrullDim B :=
  Order.krullDim_le_of_strictMono (fun I => (⟨Ideal.comap (algebraMap B A) I.asIdeal, inferInstance⟩ :
      PrimeSpectrum B))
    (fun I J h => by
      show (⟨_, _⟩ : PrimeSpectrum B) < ⟨_, _⟩
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      exact Ideal.IsIntegral.comap_lt_comap (R := B) (I := I.asIdeal) (J := J.asIdeal) h)

theorem lift_chain {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.IsIntegral B A] (hinj : Function.Injective (algebraMap B A))
    (l : LTSeries (PrimeSpectrum B)) : ∀ m : ℕ, (hm : m ≤ l.length) →
      ∃ l' : LTSeries (PrimeSpectrum A), l'.length = m ∧
        Ideal.comap (algebraMap B A) l'.last.asIdeal = (l ⟨m, by omega⟩).asIdeal := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hk : Ideal.comap (algebraMap B A) ⊥ ≤ (l ⟨0, by omega⟩).asIdeal := by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le
    obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (l ⟨0, by omega⟩).asIdeal (⊥ : Ideal A) hk
    exact ⟨RelSeries.singleton _ ⟨Q, hQ⟩, rfl, hQc⟩
  | succ m ih =>
    intro hm
    obtain ⟨l', hl', hc⟩ := ih (by omega)
    have hle : (l ⟨m, by omega⟩) < (l ⟨m+1, by omega⟩) := by
      have := l.step ⟨m, by omega⟩
      simpa using this
    have hk : Ideal.comap (algebraMap B A) l'.last.asIdeal ≤ (l ⟨m+1, by omega⟩).asIdeal := by
      rw [hc]; exact le_of_lt hle
    obtain ⟨Q, hQge, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (l ⟨m+1, by omega⟩).asIdeal l'.last.asIdeal hk
    have hlt : l'.last < ⟨Q, hQ⟩ := by
      refine lt_of_le_of_ne hQge ?_
      intro h
      have : (l ⟨m, by omega⟩).asIdeal = (l ⟨m+1, by omega⟩).asIdeal := by
        rw [← hc, ← hQc]; rw [show Q = l'.last.asIdeal from congrArg PrimeSpectrum.asIdeal h.symm]
      exact (ne_of_lt hle) (PrimeSpectrum.ext this)
    exact ⟨l'.snoc ⟨Q, hQ⟩ hlt, by simp [hl'], by simpa using hQc⟩

theorem dim_ge_of_integral {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.IsIntegral B A] (hinj : Function.Injective (algebraMap B A)) (n : ℕ)
    (h : (n : WithBot ℕ∞) ≤ ringKrullDim B) : (n : WithBot ℕ∞) ≤ ringKrullDim A := by
  unfold ringKrullDim at *
  rw [Order.le_krullDim_iff] at *
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl', -⟩ := lift_chain hinj l n (by omega)
  exact ⟨l', hl'⟩

theorem dim_mvpoly (s : ℕ) : ringKrullDim (MvPolynomial (Fin s) ℂ) = s := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp


theorem key_dim {ι : Type} (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (gens : ι → A)
    (hgen : Algebra.adjoin ℂ (Set.range gens) = ⊤) (n : ℕ) :
    ((n : WithBot ℕ∞) ≤ ringKrullDim A) ↔
      ∃ S : Fin n → ι, AlgebraicIndependent ℂ (gens ∘ S) := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  letI : Algebra (MvPolynomial (Fin s) ℂ) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) A := ⟨fun x => hint x⟩
  have hdim : ringKrullDim A = s := by
    apply le_antisymm
    · rw [← dim_mvpoly s]; exact dim_le_of_integral
    · exact dim_ge_of_integral (B := MvPolynomial (Fin s) ℂ) hinj s (dim_mvpoly s).ge
  have hy : AlgebraicIndependent ℂ (g ∘ (X : Fin s → MvPolynomial (Fin s) ℂ)) :=
    (MvPolynomial.algebraicIndependent_X (Fin s) ℂ).map' hinj
  have hL : ∀ b, g b ∈ Algebra.adjoin ℂ (Set.range (g ∘ (X : Fin s → MvPolynomial (Fin s) ℂ))) := by
    intro b
    rw [Set.range_comp, Algebra.adjoin_image, MvPolynomial.adjoin_range_X]
    exact ⟨b, trivial, rfl⟩
  have hbasis : IsTranscendenceBasis ℂ (g ∘ (X : Fin s → MvPolynomial (Fin s) ℂ)) := by
    rw [hy.isTranscendenceBasis_iff_isAlgebraic]
    refine ⟨fun a => ?_⟩
    apply IsIntegral.isAlgebraic
    obtain ⟨p, hpm, hp⟩ := hint a
    set L := Algebra.adjoin ℂ (Set.range (g ∘ (X : Fin s → MvPolynomial (Fin s) ℂ)))
    let g' : MvPolynomial (Fin s) ℂ →+* L :=
      { toFun := fun b => ⟨g b, hL b⟩
        map_one' := by ext; simp
        map_mul' := by intro a b; ext; simp
        map_zero' := by ext; simp
        map_add' := by intro a b; ext; simp }
    refine ⟨p.map g', hpm.map g', ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap L A).comp g' = g.toRingHom := RingHom.ext fun b => rfl
    rw [hc]; exact hp
  have htr : Algebra.trdeg ℂ A = s := by
    rw [← hbasis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  rw [hdim]
  constructor
  · intro hn
    have hn' : n ≤ s := by exact_mod_cast hn
    haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range gens)) A := by
      refine ⟨fun a => ?_⟩
      have ha : a ∈ Algebra.adjoin ℂ (Set.range gens) := by rw [hgen]; trivial
      have : a = algebraMap (Algebra.adjoin ℂ (Set.range gens)) A ⟨a, ha⟩ := rfl
      rw [this]; exact isAlgebraic_algebraMap _
    obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range gens)
    have hct : Cardinal.mk t = s := by rw [ht.cardinalMk_eq_trdeg, htr]
    have : (n : Cardinal) ≤ Cardinal.mk t := by rw [hct]; exact_mod_cast hn'
    obtain ⟨p, hpt, hp⟩ := Cardinal.le_mk_iff_exists_subset.1 this
    have he : Nonempty (Fin n ≃ p) := by
      rw [← Cardinal.eq, Cardinal.mk_fin, hp]
    obtain ⟨e⟩ := he
    have hmem : ∀ i : Fin n, ((e i : A)) ∈ Set.range gens := fun i => hts (hpt (e i).2)
    refine ⟨fun i => Classical.choose (hmem i), ?_⟩
    have hfun : gens ∘ (fun i => Classical.choose (hmem i)) =
        ((↑) : t → A) ∘ (fun i => (⟨(e i : A), hpt (e i).2⟩ : t)) := by
      funext i; exact Classical.choose_spec (hmem i)
    rw [hfun]
    refine ht.1.comp _ ?_
    intro i j hij
    apply e.injective
    apply Subtype.ext
    have := congrArg Subtype.val hij
    exact this
  · rintro ⟨S, hS⟩
    have := hS.cardinalMk_le_trdeg
    rw [htr, Cardinal.mk_fin] at this
    exact_mod_cast this


section


variable {P : Type} [Fintype P] [DecidableEq P]

theorem chain {n : ℕ} (D : Derivation ℂ (MvPolynomial P ℂ) (MvPolynomial P ℂ))
    (F : Fin n → MvPolynomial P ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    D (aeval F Q) = ∑ i, aeval F (pderiv i Q) * D (F i) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [map_add, map_add, add_mul]
  | mul_X p j hp =>
    have e1 : ∀ i, aeval F (pderiv i (p * X j)) * D (F i) =
        F j * (aeval F (pderiv i p) * D (F i)) + (if i = j then aeval F p * D (F j) else 0) := by
      intro i
      rw [Derivation.leibniz, pderiv_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [Pi.single_apply, hij]; ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.mul_sum, ← hp]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem totalDegree_pderiv_lt {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (i : Fin n)
    (h : pderiv i Q ≠ 0) : (pderiv i Q).totalDegree < Q.totalDegree := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (pderiv i Q).support
    (fun m => m.sum fun _ e => e) (by simpa [Finset.nonempty_iff_ne_empty] using h)
  have hdeg : (pderiv i Q).totalDegree = m.sum fun _ e => e := by
    apply le_antisymm
    · exact Finset.sup_le fun b hb => hmax b hb
    · exact le_totalDegree hm
  rw [hdeg]
  have hc : coeff (m + Finsupp.single i 1) Q ≠ 0 := by
    intro h0
    rw [MvPolynomial.mem_support_iff, coeff_pderiv, h0, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree (mem_support_iff.2 hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at this
  simp at this
  omega

theorem exists_pderiv_ne {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (hQ : ∀ c, Q ≠ C c) :
    ∃ i, pderiv i Q ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hQ (coeff 0 Q)
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · have : ∃ i, m i ≠ 0 := by
      by_contra h; push_neg at h; exact hm (by ext i; simp [h i])
    obtain ⟨i, hi⟩ := this
    have hmeq : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    have := congrArg (coeff (m - Finsupp.single i 1)) (hall i)
    rw [coeff_pderiv, coeff_zero, ← hmeq] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exfalso; norm_cast at h

theorem jac_indep {n : ℕ} (F : Fin n → MvPolynomial P ℂ) (T : Fin n → P)
    (hdet : (Matrix.of fun a b => pderiv (T b) (F a)).det ≠ 0) :
    AlgebraicIndependent ℂ F := by
  rw [algebraicIndependent_iff]
  by_contra hne
  push_neg at hne
  have hex : ∃ d, ∃ Q : MvPolynomial (Fin n) ℂ, aeval F Q = 0 ∧ Q ≠ 0 ∧ Q.totalDegree = d := by
    obtain ⟨Q, h1, h2⟩ := hne; exact ⟨_, Q, h1, h2, rfl⟩
  classical
  let d := Nat.find hex
  obtain ⟨Q, hQ0, hQne, hQd⟩ := Nat.find_spec hex
  have hmin : ∀ R : MvPolynomial (Fin n) ℂ, aeval F R = 0 → R ≠ 0 → Q.totalDegree ≤ R.totalDegree := by
    intro R h1 h2; rw [hQd]; exact Nat.find_min' hex ⟨R, h1, h2, rfl⟩
  have hnc : ∀ c, Q ≠ C c := by
    intro c hc
    rw [hc, aeval_C] at hQ0
    have : c = 0 := by
      have := congrArg (MvPolynomial.coeff 0) hQ0
      simpa using this
    exact hQne (by rw [hc, this, C_0])
  obtain ⟨i, hi⟩ := exists_pderiv_ne Q hnc
  have hci : aeval F (pderiv i Q) ≠ 0 := by
    intro h
    have := hmin _ h hi
    have := totalDegree_pderiv_lt Q i hi
    omega
  apply hdet
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun a => aeval F (pderiv a Q), fun h => hci (congrFun h i), ?_⟩
  funext b
  have := chain (pderiv (T b)) F Q
  rw [hQ0, map_zero] at this
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  exact this.symm




theorem deriv_kill_alg (L : Subalgebra ℂ (MvPolynomial P ℂ))
    (D : Derivation ℂ (MvPolynomial P ℂ) (MvPolynomial P ℂ))
    (hD : ∀ l ∈ L, D l = 0) (x : MvPolynomial P ℂ) (hx : IsAlgebraic L x) : D x = 0 := by
  let D' : Derivation L (MvPolynomial P ℂ) (MvPolynomial P ℂ) :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := by
        intro l f
        simp only [RingHom.id_apply]
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, D.leibniz, hD l l.2, smul_zero,
          add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have hex : ∃ d, ∃ Q : Polynomial L, Q ≠ 0 ∧ Polynomial.aeval x Q = 0 ∧ Q.natDegree = d := by
    obtain ⟨Q, h1, h2⟩ := hx; exact ⟨_, Q, h1, h2, rfl⟩
  classical
  obtain ⟨Q, hQne, hQ0, hQd⟩ := Nat.find_spec hex
  have hmin : ∀ R : Polynomial L, R ≠ 0 → Polynomial.aeval x R = 0 → Q.natDegree ≤ R.natDegree := by
    intro R h1 h2; rw [hQd]; exact Nat.find_min' hex ⟨R, h1, h2, rfl⟩
  have hdeg : Q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hQ0 hQne
    rw [Polynomial.aeval_C] at hQ0
    apply hQne
    have : Q.coeff 0 = 0 := by
      apply Subtype.ext
      exact hQ0
    rw [this, map_zero]
  have hd : Polynomial.derivative Q ≠ 0 := by
    intro h; exact hdeg (Polynomial.derivative_eq_zero.1 h)
  have hd2 : Polynomial.aeval x (Polynomial.derivative Q) ≠ 0 := by
    intro h
    have := hmin _ hd h
    have := Polynomial.natDegree_derivative_lt hdeg
    omega
  have := Derivation.map_aeval D' Q x
  rw [hQ0, map_zero, smul_eq_mul] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact absurd h hd2
  · exact h


theorem indep_jac {n : ℕ} (F : Fin n → MvPolynomial P ℂ) (hF : AlgebraicIndependent ℂ F) :
    ∃ T : Fin n → P, (Matrix.of fun a b => pderiv (T b) (F a)).det ≠ 0 := by
  classical
  have hFi : Function.Injective F := hF.injective
  have hs : AlgebraicIndepOn ℂ id (Set.range F) := hF.to_subtype_range
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range F ∪ Set.range X))
      (MvPolynomial P ℂ) := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin ℂ (Set.range F ∪ Set.range (X : P → MvPolynomial P ℂ)) := by
      have : Algebra.adjoin ℂ (Set.range (X : P → MvPolynomial P ℂ)) ≤
          Algebra.adjoin ℂ (Set.range F ∪ Set.range X) :=
        Algebra.adjoin_mono Set.subset_union_right
      rw [MvPolynomial.adjoin_range_X] at this
      exact this trivial
    have : a = algebraMap (Algebra.adjoin ℂ (Set.range F ∪ Set.range X)) _ ⟨a, ha⟩ := rfl
    rw [this]; exact isAlgebraic_algebraMap _
  obtain ⟨u, hsu, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℂ) (Set.range F)
    (Set.range F ∪ Set.range X) Set.subset_union_left hs
  have hcu : Cardinal.mk u = Fintype.card P := by
    rw [hu.cardinalMk_eq_trdeg, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id,
      Cardinal.mk_fintype]
  obtain ⟨U, hU, hUc⟩ := Cardinal.mk_set_eq_nat_iff_finset.1 hcu
  let T' : Finset P := Finset.univ.filter (fun j => X j ∈ U ∧ X j ∉ Set.range F)
  let Tc : Finset P := Finset.univ.filter (fun j => ¬ (X j ∈ U ∧ X j ∉ Set.range F))
  have hUeq : U = Finset.univ.image F ∪ T'.image X := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, T',
      Finset.mem_filter]
    constructor
    · intro hw
      have hw' : w ∈ u := by rw [← hU]; exact hw
      rcases hut hw' with h | ⟨j, rfl⟩
      · left; exact h
      · by_cases hj : X j ∈ Set.range F
        · left; exact hj
        · right; exact ⟨j, ⟨hw, hj⟩, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩)
      · have : F i ∈ u := hsu ⟨i, rfl⟩
        rw [← hU] at this; exact this
      · exact hj
  have hdisj : Disjoint (Finset.univ.image F) (T'.image X) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_univ, true_and, T', Finset.mem_filter] at hw1 hw2
    obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hw2
    exact hj hw1
  have hcard1 : U.card = n + T'.card := by
    rw [hUeq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hFi,
      Finset.card_image_of_injective _ (MvPolynomial.X_injective), Finset.card_univ,
      Fintype.card_fin]
  have hcard2 : T'.card + Tc.card = Fintype.card P :=
    Finset.card_filter_add_card_filter_not _
  have hTc : Tc.card = n := by omega
  let e := Finset.equivFinOfCardEq hTc
  refine ⟨fun b => (e.symm b).1, ?_⟩
  have hTinj : Function.Injective (fun b => (e.symm b).1) := by
    intro b1 b2 h; exact e.symm.injective (Subtype.ext h)
  have hTmem : ∀ b, (e.symm b).1 ∈ Tc := fun b => (e.symm b).2
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨v, hv0, hv⟩ := hdet
  let D : Derivation ℂ (MvPolynomial P ℂ) (MvPolynomial P ℂ) :=
    ∑ b, v b • pderiv (e.symm b).1
  have hDapp : ∀ f, D f = ∑ b, v b * pderiv (e.symm b).1 f := by
    intro f
    show Derivation.coeFnAddMonoidHom (∑ b, v b • pderiv (e.symm b).1) f = _
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro b _
    rw [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
  have hDu : ∀ w ∈ u, D w = 0 := by
    intro w hw
    rcases hut hw with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · rw [hDapp]
      have := congrFun hv a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]; apply Finset.sum_congr rfl; intro b _; ring
    · by_cases hj : X j ∈ Set.range F
      · obtain ⟨a, ha⟩ := hj
        rw [← ha, hDapp]
        have := congrFun hv a
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
        rw [← this]; apply Finset.sum_congr rfl; intro b _; ring
      · rw [hDapp]
        apply Finset.sum_eq_zero
        intro b _
        have hjU : X j ∈ U := by rw [← Finset.mem_coe, hU]; exact hw
        have hne : j ≠ (e.symm b).1 := by
          intro hjb
          have := hTmem b
          simp only [Tc, Finset.mem_filter, Finset.mem_univ, true_and] at this
          rw [← hjb] at this
          exact this ⟨hjU, hj⟩
        rw [pderiv_X_of_ne hne, mul_zero]
  have hDL : ∀ l ∈ Algebra.adjoin ℂ u, D l = 0 := by
    intro l hl
    have := Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (s := u)
      (fun w hw => by rw [hDu w hw]; rfl) hl
    rw [this]; rfl
  apply hv0
  funext b
  have halg := hu.isAlgebraic
  rw [Subtype.range_coe] at halg
  have hx := deriv_kill_alg (Algebra.adjoin ℂ u) D hDL (X (e.symm b).1)
    (halg.isAlgebraic _)
  rw [hDapp, Finset.sum_eq_single b] at hx
  · simpa using hx
  · intro b' _ hb'
    rw [pderiv_X_of_ne (fun h => hb' (hTinj h).symm), mul_zero]
  · simp

end

theorem core {σ P : Type} [Fintype σ] [Fintype P] [DecidableEq P]
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial P ℂ) (n : ℕ) :
    ((n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℂ ⧸ RingHom.ker φ)) ↔
      ∃ S : Fin n → σ, ∃ T : Fin n → P,
        (Matrix.of fun a b => pderiv (T b) (φ (X (S a)))).det ≠ 0 := by
  have e := Ideal.quotientKerAlgEquivOfSurjective φ.rangeRestrict_surjective
  rw [← ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (AlgHom.ker_rangeRestrict φ)),
    ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  haveI : Algebra.FiniteType ℂ φ.range :=
    Algebra.FiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hgen : Algebra.adjoin ℂ (Set.range (fun i => φ.rangeRestrict (X i))) = ⊤ := by
    rw [show (fun i => φ.rangeRestrict (X i)) = φ.rangeRestrict ∘ X from rfl, Set.range_comp,
      Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top,
      AlgHom.range_eq_top]
    exact φ.rangeRestrict_surjective
  rw [key_dim φ.range _ hgen n]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, ?_⟩
    have := hS.map' (f := φ.range.val) Subtype.val_injective
    exact indep_jac _ this
  · rintro ⟨S, T, hT⟩
    refine ⟨S, ?_⟩
    apply AlgebraicIndependent.of_comp φ.range.val
    exact jac_indep _ T hT



open OMA.S_mo_391091

abbrev Par (x y z a b c : ℕ) := (Fin a × Fin x) ⊕ (Fin b × Fin y) ⊕ (Fin c × Fin z)

abbrev Qar (x y z : ℕ) := (Fin x × Fin x) ⊕ (Fin y × Fin y) ⊕ (Fin z × Fin z)

def box {x y z : ℕ} (a b c : ℕ) (i : TensorIndex x y z) : Prop :=
  (i.1 : ℕ) < a ∧ (i.2.1 : ℕ) < b ∧ (i.2.2 : ℕ) < c

instance {x y z : ℕ} (a b c : ℕ) (i : TensorIndex x y z) : Decidable (box a b c i) := by
  unfold box; infer_instance

noncomputable def genF {R : Type} [CommRing R] {x y z : ℕ} (a b c : ℕ)
    (coef : TensorIndex x y z → R) (i : TensorIndex x y z) : MvPolynomial (Par x y z a b c) R :=
  if h : box a b c i then
    ∑ j : TensorIndex x y z, X (Sum.inl (⟨i.1, h.1⟩, j.1)) * X (Sum.inr (Sum.inl (⟨i.2.1, h.2.1⟩, j.2.1)))
      * X (Sum.inr (Sum.inr (⟨i.2.2, h.2.2⟩, j.2.2))) * C (coef j)
  else 0

noncomputable def genH {x y z : ℕ} (v : Tensor x y z) (i : TensorIndex x y z) :
    MvPolynomial (Qar x y z) ℂ :=
  ∑ j : TensorIndex x y z, X (Sum.inl (i.1, j.1)) * X (Sum.inr (Sum.inl (i.2.1, j.2.1)))
      * X (Sum.inr (Sum.inr (i.2.2, j.2.2))) * C (v j)

theorem eval_genF {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) (r : Par x y z a b c → ℂ)
    (i : TensorIndex x y z) :
    eval r (genF a b c v i) = if h : box a b c i then
      ∑ j : TensorIndex x y z, r (Sum.inl (⟨i.1, h.1⟩, j.1)) * r (Sum.inr (Sum.inl (⟨i.2.1, h.2.1⟩, j.2.1)))
      * r (Sum.inr (Sum.inr (⟨i.2.2, h.2.2⟩, j.2.2))) * v j
    else 0 := by
  unfold genF
  split_ifs <;> simp

theorem eval_genH {x y z : ℕ} (v : Tensor x y z) (s : Qar x y z → ℂ) (i : TensorIndex x y z) :
    eval s (genH v i) = ∑ j : TensorIndex x y z, s (Sum.inl (i.1, j.1)) *
      s (Sum.inr (Sum.inl (i.2.1, j.2.1))) * s (Sum.inr (Sum.inr (i.2.2, j.2.2))) * v j := by
  unfold genH; simp

theorem genF_map {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) (i : TensorIndex x y z) :
    MvPolynomial.map (eval v) (genF a b c (X : TensorIndex x y z → MvPolynomial (TensorIndex x y z) ℂ) i)
      = genF a b c v i := by
  unfold genF
  split_ifs <;> simp


theorem eval_det_of {m : Type} [Fintype m] [DecidableEq m] {Q : Type}
    (g : m → m → Q) (s : Q → ℂ) :
    eval s (Matrix.of fun i j => (X (g i j) : MvPolynomial Q ℂ)).det =
      (Matrix.of fun i j => s (g i j)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem det_X_ne_zero {m : Type} [Fintype m] [DecidableEq m] {Q : Type}
    (g : m → m → Q) (hg : Function.Injective (fun p : m × m => g p.1 p.2)) :
    (Matrix.of fun i j => (X (g i j) : MvPolynomial Q ℂ)).det ≠ 0 := by
  classical
  intro h
  have := congrArg (eval (fun q => if ∃ i, g i i = q then (1 : ℂ) else 0)) h
  rw [eval_det_of, map_zero] at this
  have hm : (Matrix.of fun i j => if ∃ k, g k k = g i j then (1 : ℂ) else 0) = 1 := by
    ext i j
    rw [Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg]
      rintro ⟨k, hk⟩
      have := hg (a₁ := (k, k)) (a₂ := (i, j)) hk
      simp only [Prod.mk.injEq] at this
      exact hij (this.1.symm.trans this.2)
  rw [hm, Matrix.det_one] at this
  exact one_ne_zero this

theorem orbit_poly_zero {x y z : ℕ} (v : Tensor x y z) (f : MvPolynomial (TensorIndex x y z) ℂ)
    (hf : f ∈ MvPolynomial.vanishingIdeal ℂ (orbit v)) : bind₁ (genH v) f = 0 := by
  classical
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hf
  let dA := (Matrix.of fun i j : Fin x => (X (Sum.inl (i, j)) : MvPolynomial (Qar x y z) ℂ)).det
  let dB := (Matrix.of fun i j : Fin y => (X (Sum.inr (Sum.inl (i, j))) : MvPolynomial (Qar x y z) ℂ)).det
  let dC := (Matrix.of fun i j : Fin z => (X (Sum.inr (Sum.inr (i, j))) : MvPolynomial (Qar x y z) ℂ)).det
  have hA0 : dA ≠ 0 := det_X_ne_zero _ (fun p q h => by
    simp only [X_inj, Sum.inl.injEq] at h; exact h)
  have hB0 : dB ≠ 0 := det_X_ne_zero _ (fun p q h => by
    simp only [X_inj, Sum.inr.injEq, Sum.inl.injEq] at h; exact h)
  have hC0 : dC ≠ 0 := det_X_ne_zero _ (fun p q h => by
    simp only [X_inj, Sum.inr.injEq] at h; exact h)
  have hprod : bind₁ (genH v) f * dA * dB * dC = 0 := by
    apply MvPolynomial.funext
    intro s
    simp only [map_mul, map_zero, dA, dB, dC, eval_det_of]
    by_cases ha : (Matrix.of fun i j : Fin x => s (Sum.inl (i, j))).det = 0
    · rw [ha]; ring
    by_cases hb : (Matrix.of fun i j : Fin y => s (Sum.inr (Sum.inl (i, j)))).det = 0
    · rw [hb]; ring
    by_cases hc : (Matrix.of fun i j : Fin z => s (Sum.inr (Sum.inr (i, j)))).det = 0
    · rw [hc]; ring
    have uA := ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit ha))
    have uB := ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hb))
    have uC := ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hc))
    have hmem : (fun i => eval s (genH v i)) ∈ orbit v := by
      refine ⟨uA.unit, uB.unit, uC.unit, fun i => ?_⟩
      show eval s (genH v i) = _
      rw [eval_genH]
      simp [IsUnit.unit_spec]
    have h1 := hf _ hmem
    have h2 : eval s (bind₁ (genH v) f) = 0 := by
      have h3 := aeval_bind₁ s (genH v) f
      rw [show eval s (bind₁ (genH v) f) = aeval s (bind₁ (genH v) f) from rfl, h3]
      exact h1
    rw [h2]; ring
  rcases mul_eq_zero.1 hprod with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hA0
    · exact absurd h hB0
  · exact absurd h hC0


theorem aeval_bind_eval {σ τ : Type} (r : τ → ℂ) (G : σ → MvPolynomial τ ℂ) (p : MvPolynomial σ ℂ) :
    eval r (bind₁ G p) = eval (fun i => eval r (G i)) p := by
  have h3 := aeval_bind₁ r G p
  exact h3

noncomputable def padR {x y z : ℕ} (a b c : ℕ) (r : Par x y z a b c → ℂ) : Qar x y z → ℂ
  | Sum.inl (i, j) => if h : (i : ℕ) < a then r (Sum.inl (⟨i, h⟩, j)) else 0
  | Sum.inr (Sum.inl (i, j)) => if h : (i : ℕ) < b then r (Sum.inr (Sum.inl (⟨i, h⟩, j))) else 0
  | Sum.inr (Sum.inr (i, j)) => if h : (i : ℕ) < c then r (Sum.inr (Sum.inr (⟨i, h⟩, j))) else 0

theorem genH_pad {x y z : ℕ} (a b c : ℕ) (v : Tensor x y z) (r : Par x y z a b c → ℂ)
    (i : TensorIndex x y z) : eval (padR a b c r) (genH v i) = eval r (genF a b c v i) := by
  rw [eval_genH, eval_genF]
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro j _
    simp [padR, h.1, h.2.1, h.2.2]
  · apply Finset.sum_eq_zero
    intro j _
    unfold box at h
    by_cases h1 : (i.1 : ℕ) < a
    · by_cases h2 : (i.2.1 : ℕ) < b
      · have h3 : ¬ (i.2.2 : ℕ) < c := fun h3 => h ⟨h1, h2, h3⟩
        simp [padR, h3]
      · simp [padR, h2]
    · simp [padR, h1]

theorem vanish_eq {x y z : ℕ} (a b c : ℕ) (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z)
    (v : Tensor x y z) :
    MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (orbit v))
      ∩ tensorSubspace a b c) = RingHom.ker (bind₁ (genF a b c v)) := by
  classical
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro hp
    apply MvPolynomial.funext
    intro r
    rw [map_zero, aeval_bind_eval]
    apply hp
    constructor
    · rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      have H0 := orbit_poly_zero v f hf
      have := congrArg (eval (padR a b c r)) H0
      rw [aeval_bind_eval, map_zero] at this
      simp only [genH_pad] at this
      exact this
    · intro i hi
      show eval r (genF a b c v i) = 0
      rw [eval_genF, dif_neg]
      intro hb'
      unfold box at hb'
      omega
  · rintro hp w ⟨hw1, hw2⟩
    let g := bind₁ (fun i => if box a b c i then (X i : MvPolynomial (TensorIndex x y z) ℂ) else 0) p
    have hwbox : (fun i => if box a b c i then w i else 0) = w := by
      funext i
      split_ifs with h
      · rfl
      · symm; apply hw2; unfold box at h; omega
    have hg : g ∈ MvPolynomial.vanishingIdeal ℂ (orbit v) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro u ⟨A, B, C, hu⟩
      let rA : Par x y z a b c → ℂ := fun q => match q with
        | Sum.inl (i, j) => A.val ⟨i, lt_of_lt_of_le i.2 ha⟩ j
        | Sum.inr (Sum.inl (i, j)) => B.val ⟨i, lt_of_lt_of_le i.2 hb⟩ j
        | Sum.inr (Sum.inr (i, j)) => C.val ⟨i, lt_of_lt_of_le i.2 hc⟩ j
      have h1 : (fun i => eval u (if box a b c i then (X i : MvPolynomial (TensorIndex x y z) ℂ) else 0))
          = fun i => eval rA (genF a b c v i) := by
        funext i
        rw [eval_genF]
        split_ifs with h
        · rw [eval_X, hu i]
        · rw [map_zero]
      show eval u g = 0
      simp only [g]
      rw [aeval_bind_eval, h1, ← aeval_bind_eval, hp, map_zero]
    have := hw1 g hg
    simp only [g] at this
    rw [show aeval w (bind₁ (fun i => if box a b c i then (X i : MvPolynomial (TensorIndex x y z) ℂ)
      else 0) p) = eval w (bind₁ (fun i => if box a b c i then (X i : MvPolynomial (TensorIndex x y z) ℂ)
      else 0) p) from rfl, aeval_bind_eval] at this
    have h2 : (fun i => eval w (if box a b c i then (X i : MvPolynomial (TensorIndex x y z) ℂ) else 0))
        = (fun i => if box a b c i then w i else 0) := by
      funext i; split_ifs <;> simp
    rw [h2, hwbox] at this
    exact this


noncomputable def Mpoly {x y z : ℕ} (a b c : ℕ) {n : ℕ} (S : Fin n → TensorIndex x y z)
    (T : Fin n → Par x y z a b c) (q : Par x y z a b c → ℂ) : MvPolynomial (TensorIndex x y z) ℂ :=
  eval (fun p => C (q p)) (Matrix.of fun i j => pderiv (T j)
    (genF a b c (X : TensorIndex x y z → MvPolynomial (TensorIndex x y z) ℂ) (S i))).det

theorem eval_eval_comm {σ τ : Type} (v : σ → ℂ) (q : τ → ℂ) (D : MvPolynomial τ (MvPolynomial σ ℂ)) :
    eval v (eval (fun p => C (q p)) D) = eval q (MvPolynomial.map (eval v) D) := by
  have : (eval v).comp (eval (fun p => C (q p))) = (eval q).comp (MvPolynomial.map (eval v)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact congrArg (fun f => f D) this

theorem eval_Mpoly {x y z : ℕ} (a b c : ℕ) {n : ℕ} (S : Fin n → TensorIndex x y z)
    (T : Fin n → Par x y z a b c) (q : Par x y z a b c → ℂ) (v : Tensor x y z) :
    eval v (Mpoly a b c S T q) =
      eval q (Matrix.of fun i j => pderiv (T j) (bind₁ (genF a b c v) (X (S i)))).det := by
  unfold Mpoly
  rw [eval_eval_comm, RingHom.map_det]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, bind₁_X_right]
  rw [← genF_map, pderiv_map]

theorem le_iff_not_succ (d : WithBot ℕ∞) (l : ℕ) :
    d ≤ ((l : ℕ∞) : WithBot ℕ∞) ↔ ¬ (((l + 1 : ℕ) : WithBot ℕ∞) ≤ d) := by
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      simp only [WithBot.coe_le_coe, top_le_iff, ENat.natCast_ne_top, false_iff, not_not]
      exact WithBot.coe_le_coe.2 le_top
    | coe m =>
      have : (((l + 1 : ℕ) : WithBot ℕ∞)) = (((l + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
      rw [this, WithBot.coe_le_coe, WithBot.coe_le_coe, Nat.cast_le, Nat.cast_le]
      omega

end OMA.Aux391091

open OMA.Aux391091 in
theorem OMA.solution : type_of% @OMA.S_mo_391091.main := by
  intro x y z a b c ℓ ha hb hc
  classical
  refine ⟨Ideal.span (Set.range fun t : (Fin (ℓ + 1) → OMA.S_mo_391091.TensorIndex x y z) ×
      (Fin (ℓ + 1) → Par x y z a b c) × (Par x y z a b c → ℂ) => Mpoly a b c t.1 t.2.1 t.2.2), ?_⟩
  ext v
  rw [Set.mem_setOf_eq, vanish_eq a b c ha hb hc v, le_iff_not_succ, core,
    MvPolynomial.mem_zeroLocus_iff]
  constructor
  · rintro h ⟨S, T, hdet⟩
    apply hdet
    apply MvPolynomial.funext
    intro q
    rw [map_zero, ← eval_Mpoly]
    exact h _ (Ideal.subset_span ⟨(S, T, q), rfl⟩)
  · intro h p hp
    have hle : Ideal.span (Set.range fun t : (Fin (ℓ + 1) → OMA.S_mo_391091.TensorIndex x y z) ×
        (Fin (ℓ + 1) → Par x y z a b c) × (Par x y z a b c → ℂ) => Mpoly a b c t.1 t.2.1 t.2.2) ≤
        RingHom.ker (aeval v) := by
      rw [Ideal.span_le]
      rintro _ ⟨⟨S, T, q⟩, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      show eval v (Mpoly a b c S T q) = 0
      rw [eval_Mpoly]
      by_contra hne
      apply h
      refine ⟨S, T, ?_⟩
      intro hd
      rw [hd, map_zero] at hne
      exact hne rfl
    exact hle hp
