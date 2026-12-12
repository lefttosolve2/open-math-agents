import OMAStatements.S_mo_446138
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_446138 MvPolynomial AlgebraicGeometry CategoryTheory

namespace OMA.X169w5C

theorem affineIdeal_top {A : Type} [CommRing A] (I : Ideal A) :
    (affineIdeal I).ideal ⟨⊤, isAffineOpen_top _⟩ =
      I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by
  simp only [affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
  have : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  exact Ideal.map_id _

theorem affine_le_iff {A : Type} [CommRing A] (I : Ideal A)
    (K : (Spec (CommRingCat.of A)).IdealSheafData) :
    affineIdeal I ≤ K ↔
      I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom ≤ K.ideal ⟨⊤, isAffineOpen_top _⟩ := by
  constructor
  · intro h
    rw [← affineIdeal_top]
    exact h _
  · intro h
    apply Scheme.IdealSheafData.le_of_isAffine
    rw [affineIdeal_top]
    exact h

theorem comap_affine {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A) :
    (affineIdeal I).comap (Spec.map (CommRingCat.ofHom φ)) = affineIdeal (I.map φ) := by
  have key : ∀ K : (Spec (CommRingCat.of B)).IdealSheafData,
      affineIdeal I ≤ K.map (Spec.map (CommRingCat.ofHom φ)) ↔ affineIdeal (I.map φ) ≤ K := by
    intro K
    rw [affine_le_iff, affine_le_iff, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      Ideal.comap_comap, Ideal.comap_comap]
    have e := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
    have e3 : ∀ a : A, (Spec.map (CommRingCat.ofHom φ)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv (φ a) :=
      fun a => (congrArg (fun g => g.hom a) e).symm
    constructor
    · intro h a ha
      have := h ha
      simp only [Ideal.mem_comap, RingHom.comp_apply] at this ⊢
      rw [← e3]
      exact this
    · intro h a ha
      have := h ha
      simp only [Ideal.mem_comap, RingHom.comp_apply] at this ⊢
      rw [← e3] at this
      exact this
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.le_map_iff_comap_le, key]
  · rw [← key]
    exact Scheme.IdealSheafData.le_map_comap _ _

theorem stalk_affine {A : Type} [CommRing A] (I : Ideal A) (x : PrimeSpectrum A) :
    (affineStalk (affineIdeal I) x).map (Spec.stalkIso _ x).hom.hom =
      I.map (algebraMap A (Localization.AtPrime x.asIdeal)) := by
  simp only [affineStalk]
  rw [affineIdeal_top, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp]
  rw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
  rfl


/-! Generic algebra -/

theorem charMap_single {S ι k R : Type} [AddCommMonoid S] [CommRing k]
    [CommRing R] [Algebra k R] (e : S →+ (ι →₀ ℕ)) (u : Multiplicative S →* Rˣ) (m : S) :
    characterMap (k := k) e u (AddMonoidAlgebra.single m 1) =
      monomial (e m) ((u (Multiplicative.ofAdd m) : Rˣ) : R) := by
  simp only [characterMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem span_unit_monomials {ι R : Type} [CommRing R] (E : Set (ι →₀ ℕ)) {T : Type}
    (s : Set T) (e : T → ι →₀ ℕ) (v : T → Rˣ) (hE : E = e '' s) :
    Ideal.span ((fun m => monomial (e m) ((v m : Rˣ) : R)) '' s) = monomialIdeal E := by
  subst hE
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have : monomial (e m) ((v m : Rˣ) : R) = C ((v m : Rˣ) : R) * monomial (e m) 1 := by
      rw [C_mul_monomial, mul_one]
    simp only [SetLike.mem_coe]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨e m, ⟨m, hm, rfl⟩, rfl⟩)
  · rw [monomialIdeal, Ideal.span_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    have : monomial (e m) (1 : R) = C (((v m)⁻¹ : Rˣ) : R) * monomial (e m) ((v m : Rˣ) : R) := by
      rw [C_mul_monomial, Units.inv_mul]
    simp only [SetLike.mem_coe]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, hm, rfl⟩)

theorem map_divisor {S ι k R : Type} [AddCommMonoid S] [CommRing k]
    [CommRing R] [Algebra k R] (d : S →+ ℕ) (e : S →+ (ι →₀ ℕ)) (u : Multiplicative S →* Rˣ) :
    (divisorIdeal (k := k) d).map (characterMap (k := k) e u) =
      monomialIdeal (e '' positiveDegree d) := by
  rw [divisorIdeal, Ideal.map_span, Set.image_image]
  simp only [charMap_single]
  exact span_unit_monomials _ _ (fun m => e m) (fun m => u (Multiplicative.ofAdd m)) rfl

theorem monomial_mem_span_X_pow {ι R : Type} [CommRing R] [Nontrivial R] (a : ι →₀ ℕ) (i : ι)
    (n : ℕ) : monomial a (1 : R) ∈ Ideal.span {(X i : MvPolynomial ι R) ^ n} ↔ n ≤ a i := by
  rw [Ideal.mem_span_singleton, X_pow_eq_monomial, monomial_one_dvd_monomial_one,
    Finsupp.single_le_iff]

theorem le_rayOrder_iff {ι : Type} (E : Set (ι →₀ ℕ)) (hE : E.Nonempty) (i : ι) (n : ℕ) :
    n ≤ rayOrder E i ↔ ∀ a ∈ E, n ≤ a i := by
  unfold rayOrder
  constructor
  · intro h a ha
    exact h.trans (Nat.sInf_le ⟨a, ha, rfl⟩)
  · intro h
    obtain ⟨a, ha⟩ := hE
    have hne : ((fun a : ι →₀ ℕ => a i) '' E).Nonempty := ⟨_, a, ha, rfl⟩
    obtain ⟨b, hb, hbe⟩ := Nat.sInf_mem hne
    rw [← hbe]
    exact h b hb

theorem monomialIdeal_le_iff {ι R : Type} [CommRing R] [Nontrivial R] (E : Set (ι →₀ ℕ))
    (hE : E.Nonempty) (i : ι) (n : ℕ) :
    monomialIdeal (R := R) E ≤ Ideal.span {X i ^ n} ↔ n ≤ rayOrder E i := by
  rw [le_rayOrder_iff E hE, monomialIdeal, Ideal.span_le]
  constructor
  · intro h a ha
    exact (monomial_mem_span_X_pow (R := R) a i n).1 (h ⟨a, ha, rfl⟩)
  · rintro h _ ⟨a, ha, rfl⟩
    exact (monomial_mem_span_X_pow (R := R) a i n).2 (h a ha)

theorem comap_map_span_X_pow {ι R : Type} [CommRing R] [IsDomain R] (i : ι) (n : ℕ) :
    Ideal.comap (algebraMap (MvPolynomial ι R) (RayLocal R i))
      ((Ideal.span {(X i : MvPolynomial ι R) ^ n}).map
        (algebraMap (MvPolynomial ι R) (RayLocal R i))) ≤ Ideal.span {X i ^ n} := by
  intro y hy
  rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff
    (rayPrime (R := R) i).primeCompl] at hy
  obtain ⟨⟨a, s⟩, h⟩ := hy
  simp only at h
  rw [← map_mul] at h
  have hinj := IsLocalization.injective (RayLocal R i)
    (le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 (Ideal.zero_mem _)) :
      (rayPrime (R := R) i).primeCompl ≤ nonZeroDivisors _)
  have h2 := hinj h
  have ha := a.2
  rw [← h2, Ideal.mem_span_singleton] at ha
  rw [Ideal.mem_span_singleton]
  have hs : ¬ (X i : MvPolynomial ι R) ∣ (s : MvPolynomial ι R) := by
    have := s.2
    rw [Ideal.mem_primeCompl_iff] at this
    simpa only [rayPrime, Ideal.mem_span_singleton] using this
  exact X_prime.pow_dvd_of_dvd_mul_right n hs ha

theorem stalk_le_iff {ι R : Type} [CommRing R] [IsDomain R] (I : Ideal (MvPolynomial ι R))
    (i : ι) (n : ℕ) :
    rayStalkIdeal I i ≤ IsLocalRing.maximalIdeal (RayLocal R i) ^ n ↔
      I ≤ Ideal.span {X i ^ n} := by
  have hm : IsLocalRing.maximalIdeal (RayLocal R i) ^ n =
      (Ideal.span {(X i : MvPolynomial ι R) ^ n}).map
        (algebraMap (MvPolynomial ι R) (RayLocal R i)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    congr 1
    simp only [rayPrime, Ideal.span_singleton_pow]
  rw [hm, rayStalkIdeal]
  constructor
  · intro h
    rw [Ideal.map_le_iff_le_comap] at h
    exact h.trans (comap_map_span_X_pow i n)
  · intro h
    exact Ideal.map_mono h


theorem fsum_sub_single {ι : Type} (c : ι →₀ ℕ) (j : ι) (hj : c j ≠ 0) :
    (c - Finsupp.single j 1).sum (fun _ e => e) + 1 = c.sum (fun _ e => e) := by
  have hc : c = (c - Finsupp.single j 1) + Finsupp.single j 1 := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases h : l = j
    · subst h; simp; omega
    · simp [Finsupp.single_apply, Ne.symm h]
  conv_rhs => rw [hc]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem dvd_monomial_struct {ι R : Type} [CommRing R] [IsDomain R] :
    ∀ (n : ℕ) (c : ι →₀ ℕ), c.sum (fun _ e => e) = n → ∀ f : MvPolynomial ι R,
      f ∣ monomial c 1 → ∃ b u, f = monomial b u := by
  intro n
  induction n with
  | zero =>
    intro c hc f hf
    have c0 : c = 0 := by
      ext l
      show c l = 0
      by_contra hl
      have : c l ≤ c.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun l => c l) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.2 hl)
      omega
    subst c0
    rw [← C_apply, map_one] at hf
    obtain ⟨r, _, hr⟩ := (isUnit_iff_eq_C_of_isReduced (P := f)).1 (isUnit_of_dvd_one hf)
    exact ⟨0, r, by rw [hr, C_apply]⟩
  | succ n ih =>
    intro c hc f hf
    have : c ≠ 0 := by rintro rfl; rw [Finsupp.sum_zero_index] at hc; omega
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      push Not at h
      exact this (Finsupp.ext h)
    have hs := fsum_sub_single c j hj
    have hsum : (c - Finsupp.single j 1).sum (fun _ e => e) = n := by omega
    have hcX : monomial c (1 : R) = X j * monomial (c - Finsupp.single j 1) 1 := by
      rw [X, monomial_mul, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))]
    by_cases hXf : (X j : MvPolynomial ι R) ∣ f
    · obtain ⟨f', rfl⟩ := hXf
      rw [hcX] at hf
      have hf' := (mul_dvd_mul_iff_left (X_ne_zero j)).1 hf
      obtain ⟨b, u, rfl⟩ := ih _ hsum f' hf'
      exact ⟨Finsupp.single j 1 + b, u, by rw [X, monomial_mul, one_mul]⟩
    · obtain ⟨h, hh⟩ := hf
      rw [hcX] at hh
      have : (X j : MvPolynomial ι R) ∣ f * h := ⟨_, hh.symm⟩
      rcases X_prime.dvd_or_dvd this with h1 | ⟨h', rfl⟩
      · exact absurd h1 hXf
      · rw [mul_left_comm] at hh
        have := mul_left_cancel₀ (X_ne_zero j) hh
        exact ih _ hsum f ⟨h', this⟩

theorem principal_iff {ι R : Type} [CommRing R] [IsDomain R] (E : Set (ι →₀ ℕ))
    (hE : E.Nonempty) :
    (monomialIdeal (R := R) E).IsPrincipal ↔ ∃ a ∈ E, ∀ b ∈ E, a ≤ b := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a0, ha0⟩ := hE
    have hdvd : ∀ b ∈ E, f ∣ monomial b (1 : R) := by
      intro b hb
      have : monomial b (1 : R) ∈ monomialIdeal (R := R) E := Ideal.subset_span ⟨b, hb, rfl⟩
      rw [hf, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at this
      exact this
    obtain ⟨b, u, rfl⟩ := dvd_monomial_struct _ a0 rfl f (hdvd a0 ha0)
    have hu : u ≠ 0 := by
      rintro rfl
      have := hdvd a0 ha0
      rw [monomial_zero, zero_dvd_iff] at this
      exact one_ne_zero ((monomial_eq_zero).1 this)
    have hmem : monomial b u ∈ monomialIdeal (R := R) E := by
      rw [hf]; exact Submodule.mem_span_singleton_self _
    rw [monomialIdeal, mem_ideal_span_monomial_image] at hmem
    obtain ⟨a, ha, hab⟩ := hmem b (by rw [support_monomial, if_neg hu]; simp)
    refine ⟨a, ha, fun b' hb' => hab.trans ?_⟩
    have := hdvd b' hb'
    rw [monomial_dvd_monomial] at this
    rcases this.1 with h | h
    · exact absurd h one_ne_zero
    · exact h
  · rintro ⟨a, ha, hmin⟩
    refine ⟨monomial a 1, ?_⟩
    rw [Ideal.submodule_span_eq]
    apply le_antisymm
    · rw [monomialIdeal, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, monomial_one_dvd_monomial_one]
      exact hmin b hb
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span ⟨a, ha, rfl⟩


theorem chart_general (S ι k R : Type) [AddCommMonoid S] [CommRing k] [CommRing R]
    [IsDomain R] [Algebra k R] (d : S →+ ℕ) (e : S →+ (ι →₀ ℕ))
    (u : Multiplicative S →* Rˣ) (hne : (positiveDegree d).Nonempty) :
    ChartConclusion S ι k R d e u := by
  have hI := map_divisor (k := k) (R := R) d e u
  have hEne : (e '' positiveDegree d).Nonempty := hne.image _
  unfold ChartConclusion
  dsimp only
  refine ⟨hI, comap_affine _ _, fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [comap_affine]; exact stalk_affine _ _
  · intro n; rw [stalk_le_iff, hI, monomialIdeal_le_iff _ hEne]
  · rw [hI]; exact principal_iff _ hEne

theorem dz_coeff {S k : Type} [AddCommMonoid S] [CommRing k] (d : S →+ ℕ)
    (f : AddMonoidAlgebra k S) (m : S) :
    (degreeZeroMap (k := k) d f).coeff m = if d m = 0 then f.coeff m else 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | single a b =>
    simp only [degreeZeroMap, AddMonoidAlgebra.lift_single]
    change (b • (if d a = 0 then AddMonoidAlgebra.single a (1 : k) else 0)).coeff m = _
    by_cases ha : d a = 0
    · rw [if_pos ha, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1 h2 <;> simp_all
    · rw [if_neg ha, smul_zero, AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs with h1 h2 <;> simp_all

theorem part_one : ∀ (S k : Type) [AddCommMonoid S] [CommRing k] (d : S →+ ℕ),
      divisorIdeal (k := k) d = RingHom.ker (degreeZeroMap (k := k) d).toRingHom ∧
      (IsDomain (AddMonoidAlgebra k S) → (divisorIdeal (k := k) d).IsPrime) := by
  intro S k _ _ d
  have heq : divisorIdeal (k := k) d = RingHom.ker (degreeZeroMap (k := k) d).toRingHom := by
    apply le_antisymm
    · rw [divisorIdeal, Ideal.span_le]
      rintro _ ⟨m, hm, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      simp only [degreeZeroMap, AddMonoidAlgebra.lift_single]
      change (1 : k) • (if d m = 0 then AddMonoidAlgebra.single m (1 : k) else 0) = 0
      rw [if_neg (Nat.pos_iff_ne_zero.1 hm), smul_zero]
    · intro f hf
      rw [RingHom.mem_ker] at hf
      rw [divisorIdeal]
      have : (fun m => AddMonoidAlgebra.single m (1 : k)) '' positiveDegree d =
          AddMonoidAlgebra.of' k S '' positiveDegree d := rfl
      rw [this, AddMonoidAlgebra.mem_ideal_span_of'_image]
      intro m hm
      refine ⟨m, ?_, 0, (zero_add m).symm⟩
      have hc := congrArg (fun g => AddMonoidAlgebra.coeff g m) hf
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dz_coeff,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      rw [Finsupp.mem_support_iff] at hm
      show 0 < d m
      by_contra h0
      rw [if_pos (by omega)] at hc
      exact hm hc
  refine ⟨heq, fun hD => ?_⟩
  rw [heq]
  exact RingHom.ker_isPrime _


theorem monomialIdeal_eq_of_min {ι R : Type} [CommRing R] [Nontrivial R] (E : Set (ι →₀ ℕ))
    (a : ι →₀ ℕ) (ha : a ∈ E) (hmin : ∀ b ∈ E, a ≤ b) :
    monomialIdeal (R := R) E = Ideal.span {monomial a 1} := by
  apply le_antisymm
  · rw [monomialIdeal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, monomial_one_dvd_monomial_one]
    exact hmin b hb
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨a, ha, rfl⟩

theorem mem_span_sqfree {σ R : Type} [CommRing R] [Nontrivial R] (T : σ →₀ ℕ)
    (hT : ∀ i, T i ≤ 1) (g : MvPolynomial σ R) :
    g ∈ Ideal.span {monomial T (1 : R)} ↔ ∀ i, T i = 1 → (X i : MvPolynomial σ R) ∣ g := by
  constructor
  · intro h i hi
    rw [Ideal.mem_span_singleton] at h
    refine dvd_trans ?_ h
    rw [X_dvd_monomial]
    right; omega
  · intro h
    rw [← Set.image_singleton (f := fun s => monomial s (1 : R)), mem_ideal_span_monomial_image]
    intro m hm
    refine ⟨T, rfl, ?_⟩
    intro i
    have hTi := hT i
    by_cases h0 : T i = 0
    · rw [h0]; exact Nat.zero_le _
    · have hd := h i (by omega)
      rw [← Ideal.mem_span_singleton, ← Set.image_singleton, mem_ideal_span_X_image] at hd
      obtain ⟨i', hi', hne⟩ := hd m hm
      rw [Set.mem_singleton_iff] at hi'
      subst hi'
      omega

theorem sqfree_radical {σ R : Type} [CommRing R] [IsDomain R] (T : σ →₀ ℕ)
    (hT : ∀ i, T i ≤ 1) : (Ideal.span {monomial T (1 : R)}).IsRadical := by
  rintro f ⟨n, hn⟩
  rw [mem_span_sqfree T hT] at hn ⊢
  intro i hi
  exact X_prime.dvd_of_dvd_pow (hn i hi)

theorem div_pos_of_dvd {N r : ℕ} (hr : 0 < r) (hd : r ∣ N) (hN : 0 < N) : 1 ≤ N / r :=
  (Nat.le_div_iff_mul_le hr).2 (by rw [one_mul]; exact Nat.le_of_dvd hN hd)


/-! Surface -/

theorem fin2_ext (a b : Fin 2 →₀ ℕ) (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext l; fin_cases l
  · exact h0
  · exact h1

theorem se_val0 (r i : ℕ) (hi : i < r) (m : surfaceMonoid r) :
    surfaceExponents r i hi m 0 = (i * m.1 0 + (r - i) * m.1 1) / r := rfl

theorem se_val1 (r i : ℕ) (hi : i < r) (m : surfaceMonoid r) :
    surfaceExponents r i hi m 1 = ((i + 1) * m.1 0 + (r - (i + 1)) * m.1 1) / r := rfl

theorem ss_val0 (i : ℕ) : surfaceSupport i 0 = if i = 0 then 0 else 1 := rfl
theorem ss_val1 (i : ℕ) : surfaceSupport i 1 = 1 := rfl

theorem be_val0 (j : Fin 2) (a : Fin 2 →₀ ℕ) : blowupExponents j a 0 = a 0 + a 1 := rfl
theorem be_val1 (j : Fin 2) (a : Fin 2 →₀ ℕ) : blowupExponents j a 1 = a j := rfl

theorem deg_ge_one (r i : ℕ) (hi : i ≤ r) (hr : 0 < r) (hi0 : 0 < i) (m : surfaceMonoid r)
    (hm : 0 < m.1 0) : 1 ≤ (i * m.1 0 + (r - i) * m.1 1) / r := by
  apply div_pos_of_dvd hr (surfaceIntegralNumerator r i hi m).2
  have : 0 < i * m.1 0 := Nat.mul_pos hi0 hm
  show 0 < i * m.1 0 + (r - i) * m.1 1
  omega

theorem surf_min (r i : ℕ) (hi : i < r) :
    surfaceSupport i ∈ surfaceExponents r i hi '' surfacePositive r ∧
    ∀ b ∈ surfaceExponents r i hi '' surfacePositive r, surfaceSupport i ≤ b := by
  have hr : 0 < r := by omega
  constructor
  · by_cases h0 : i = 0
    · subst h0
      have hmem : (![r, 0] : Fin 2 → ℕ) ∈ surfaceMonoid r := by
        show (![r, 0] : Fin 2 → ℕ) 0 % r = (![r, 0] : Fin 2 → ℕ) 1 % r
        simp
      refine ⟨⟨_, hmem⟩, (show 0 < r from hr), fin2_ext _ _ ?_ ?_⟩
      · rw [se_val0, ss_val0]; simp
      · rw [se_val1, ss_val1]; simp [Nat.div_self hr]
    · have hmem : (![1, 1] : Fin 2 → ℕ) ∈ surfaceMonoid r := rfl
      refine ⟨⟨_, hmem⟩, (show (0 : ℕ) < 1 from Nat.one_pos), fin2_ext _ _ ?_ ?_⟩
      · rw [se_val0, ss_val0, if_neg h0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        rw [show i + (r - i) = r by omega, Nat.div_self hr]
      · rw [se_val1, ss_val1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        rw [show i + 1 + (r - (i + 1)) = r by omega, Nat.div_self hr]
  · rintro _ ⟨m, hm, rfl⟩
    have hm' : 0 < m.1 0 := hm
    rw [Finsupp.le_def]
    intro l
    fin_cases l
    · show surfaceSupport i 0 ≤ surfaceExponents r i hi m 0
      rw [ss_val0, se_val0]
      split_ifs with h0
      · exact Nat.zero_le _
      · exact deg_ge_one r i hi.le hr (Nat.pos_of_ne_zero h0) m hm'
    · show surfaceSupport i 1 ≤ surfaceExponents r i hi m 1
      rw [ss_val1, se_val1]
      exact deg_ge_one r (i + 1) hi hr (Nat.succ_pos i) m hm'

theorem surf_ge (r i : ℕ) (hi : i < r) (h0 : 0 < i) (m : surfaceMonoid r)
    (hm : m ∈ surfacePositive r) :
    1 ≤ surfaceExponents r i hi m 0 ∧ 1 ≤ surfaceExponents r i hi m 1 := by
  have h := (surf_min r i hi).2 _ ⟨m, hm, rfl⟩
  rw [Finsupp.le_def] at h
  have a := h 0
  have b := h 1
  rw [ss_val0, if_neg (by omega)] at a
  rw [ss_val1] at b
  exact ⟨a, b⟩

theorem blow_min (r i : ℕ) (hi : i < r) (h0 : 0 < i) (j : Fin 2) :
    (Finsupp.equivFunOnFinite.symm ![2, 1] : Fin 2 →₀ ℕ) ∈
      ((blowupExponents j).comp (surfaceExponents r i hi)) '' surfacePositive r ∧
    ∀ b ∈ ((blowupExponents j).comp (surfaceExponents r i hi)) '' surfacePositive r,
      (Finsupp.equivFunOnFinite.symm ![2, 1] : Fin 2 →₀ ℕ) ≤ b := by
  have hr : 0 < r := by omega
  constructor
  · have hmem : (![1, 1] : Fin 2 → ℕ) ∈ surfaceMonoid r := rfl
    have e0 : surfaceExponents r i hi ⟨_, hmem⟩ 0 = 1 := by
      rw [se_val0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [show i + (r - i) = r by omega, Nat.div_self hr]
    have e1 : surfaceExponents r i hi ⟨_, hmem⟩ 1 = 1 := by
      rw [se_val1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [show i + 1 + (r - (i + 1)) = r by omega, Nat.div_self hr]
    refine ⟨⟨_, hmem⟩, (show (0 : ℕ) < 1 from Nat.one_pos), fin2_ext _ _ ?_ ?_⟩
    · rw [AddMonoidHom.comp_apply, be_val0, e0, e1]; rfl
    · rw [AddMonoidHom.comp_apply, be_val1]
      fin_cases j
      · exact e0
      · exact e1
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨a, b⟩ := surf_ge r i hi h0 m hm
    rw [Finsupp.le_def]
    intro l
    fin_cases l
    · show 2 ≤ blowupExponents j (surfaceExponents r i hi m) 0
      rw [be_val0]; omega
    · show 1 ≤ blowupExponents j (surfaceExponents r i hi m) 1
      rw [be_val1]
      fin_cases j
      · exact a
      · exact b

theorem X_eq_single {σ k : Type} [CommRing k] (l : σ) :
    (X l : MvPolynomial σ k) = AddMonoidAlgebra.single (Finsupp.single l 1) 1 := rfl

theorem map_monomialIdeal {k : Type} [CommRing k] (E : Set (Fin 2 →₀ ℕ))
    (e : (Fin 2 →₀ ℕ) →+ (Fin 2 →₀ ℕ)) :
    (monomialIdeal (R := k) E).map (characterMap (k := k) (R := k) e 1) =
      monomialIdeal (e '' E) := by
  rw [monomialIdeal, Ideal.map_span, Set.image_image]
  have : ∀ a : Fin 2 →₀ ℕ, characterMap (k := k) (R := k) e 1 (monomial a 1) =
      monomial (e a) (((1 : Multiplicative (Fin 2 →₀ ℕ) →* kˣ) (Multiplicative.ofAdd a) : kˣ) : k) :=
    fun a => charMap_single e 1 a
  simp only [this]
  exact span_unit_monomials _ _ (fun a => e a) (fun a => (1 : Multiplicative (Fin 2 →₀ ℕ) →* kˣ)
    (Multiplicative.ofAdd a)) rfl

theorem monomial_fin2 {k : Type} [CommRing k] (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) k) =
      monomial (Finsupp.equivFunOnFinite.symm ![a, b]) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  refine congrArg (fun s => monomial s (1 : k)) (fin2_ext _ _ ?_ ?_) <;> simp

theorem surface (k : Type) [Field k] (r : ℕ) (hr2 : 2 ≤ r) : SurfaceConclusion k r := by
  have hr : 0 < r := by omega
  unfold SurfaceConclusion
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have hm : m.1 0 % r = m.1 1 % r := m.2
    refine ⟨m.1 0 / r, m.1 1 / r, m.1 0 % r, Nat.mod_lt _ hr, ?_, ?_⟩
    · exact (Nat.div_add_mod _ _).symm
    · rw [hm]; exact (Nat.div_add_mod _ _).symm
  · intro i hi
    dsimp only
    obtain ⟨hmem, hmin⟩ := surf_min r i hi
    have hId := monomialIdeal_eq_of_min (R := k) _ _ hmem hmin
    refine ⟨?_, hId, ?_, ?_⟩
    · rw [comap_affine, map_divisor]; rfl
    · rw [hId, ← Ideal.isRadical_iff_quotient_reduced]
      apply sqfree_radical
      intro l; fin_cases l
      · show surfaceSupport i 0 ≤ 1
        rw [ss_val0]; split_ifs <;> omega
      · show surfaceSupport i 1 ≤ 1
        rw [ss_val1]
    · have := Matrix.det_fin_two (Matrix.of fun a b => (![surfaceRay i, surfaceRay (i+1)] :
        Fin 2 → Fin 2 → ℤ) b a)
      simp only [Matrix.of_apply] at this
      erw [this]
      simp [surfaceRay]
  · intro i
    funext l
    fin_cases l <;> simp [surfaceRay] <;> ring
  · intro i hi h0 j
    dsimp only
    obtain ⟨hmem, hmin⟩ := blow_min r i hi h0 j
    have hId := monomialIdeal_eq_of_min (R := k) _ _ hmem hmin
    refine ⟨?_, ?_, ?_, hId, ?_, ?_⟩
    · intro l
      rw [axisBlowupMap, X_eq_single, charMap_single, MonoidHom.one_apply, Units.val_one]
      split_ifs with hl
      · subst hl
        rw [X, X, monomial_mul, one_mul]
        refine congrArg (fun s => monomial s (1 : k)) (fin2_ext _ _ ?_ ?_)
        · rw [be_val0]; fin_cases l <;> simp
        · rw [be_val1]; fin_cases l <;> simp
      · rw [mul_one, X]
        refine congrArg (fun s => monomial s (1 : k)) (fin2_ext _ _ ?_ ?_)
        · rw [be_val0]; fin_cases l <;> simp
        · rw [be_val1]; fin_cases l <;> fin_cases j <;> simp_all
    · rw [comap_affine, axisBlowupMap, map_monomialIdeal, AddMonoidHom.coe_comp, Set.image_comp]
    · rw [comap_affine, map_divisor]; rfl
    · rw [hId, rayStalkIdeal, Ideal.map_span, Set.image_singleton,
        ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
        show rayPrime (R := k) (0 : Fin 2) ^ 2 = Ideal.span {X 0 ^ 2} by
          simp [rayPrime, Ideal.span_singleton_pow], Ideal.map_span, Set.image_singleton,
        ← monomial_fin2, pow_one, map_mul]
      apply Ideal.span_singleton_mul_right_unit
      have hX : (X 1 : MvPolynomial (Fin 2) k) ∈ (rayPrime (R := k) (0 : Fin 2)).primeCompl := by
        rw [Ideal.mem_primeCompl_iff]
        simp [rayPrime, Ideal.mem_span_singleton]
      exact IsLocalization.map_units (M := (rayPrime (R := k) (0 : Fin 2)).primeCompl)
        (RayLocal k (0 : Fin 2)) ⟨X 1, hX⟩
    · rw [hId]
      intro hrad
      have hx : (X 0 ^ 1 * X 1 ^ 1 : MvPolynomial (Fin 2) k) ∈
          (Ideal.span {monomial (Finsupp.equivFunOnFinite.symm ![2, 1]) (1 : k)}).radical := by
        refine ⟨2, ?_⟩
        rw [Ideal.mem_span_singleton, mul_pow, ← pow_mul, ← pow_mul, monomial_fin2,
          monomial_one_dvd_monomial_one, Finsupp.le_def]
        intro l; fin_cases l <;> simp
      have := hrad hx
      rw [Ideal.mem_span_singleton, monomial_fin2, monomial_one_dvd_monomial_one,
        Finsupp.le_def] at this
      have := this 0
      simp at this


/-! Threefold example -/

theorem quot_sets (c : Cone) :
    quotientExponents c '' positiveDegree (quotientDegree 0) = chartExponents c := by
  ext a
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m.1, ⟨?_, m.2⟩, rfl⟩
    have : quotientDegree 0 m = m.1 0 := by
      simp [quotientDegree, scaledRay, Fin.sum_univ_three]
    change 0 < quotientDegree 0 m at hm
    omega
  · rintro ⟨m, ⟨h0, hc⟩, rfl⟩
    refine ⟨⟨m, hc⟩, ?_, rfl⟩
    show 0 < quotientDegree 0 ⟨m, hc⟩
    simp [quotientDegree, scaledRay, Fin.sum_univ_three]
    exact h0

theorem fin3_ext (a b : Fin 3 →₀ ℕ) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := by
  ext l; fin_cases l
  · exact h0
  · exact h1
  · exact h2

theorem ce_val (c : Cone) (m : Fin 3 → ℕ) (i : Fin 3) :
    chartExponent c m i = (∑ j, m j * scaledRay (c i) j) / 4 := rfl

theorem ex_val (a b c : ℕ) (i : Fin 3) : exponents a b c i = ![a, b, c] i := rfl

theorem sup_val (c : Cone) (i : Fin 3) :
    supportExponent c i = if 0 < scaledRay (c i) 0 then 1 else 0 := rfl

theorem chart_ge_support (c : Cone) (a : Fin 3 →₀ ℕ) (ha : a ∈ chartExponents c) :
    supportExponent c ≤ a := by
  obtain ⟨m, ⟨h0, hc⟩, rfl⟩ := ha
  rw [Finsupp.le_def]
  intro i
  rw [sup_val, ce_val]
  generalize c i = q
  fin_cases q <;> simp [scaledRay, Fin.sum_univ_three] <;> omega

theorem chart_mem_four (c : Cone) :
    chartExponent c ![4, 0, 0] ∈ chartExponents c ∧
      chartExponent c ![4, 0, 0] ≤ 4 • supportExponent c := by
  refine ⟨⟨_, ⟨by simp, by simp⟩, rfl⟩, ?_⟩
  rw [Finsupp.le_def]
  intro i
  rw [Finsupp.smul_apply, sup_val, ce_val]
  generalize c i = q
  fin_cases q <;> simp [scaledRay, Fin.sum_univ_three]

theorem chart_radical (R : Type) [CommRing R] [IsDomain R] (c : Cone) :
    (monomialIdeal (R := R) (chartExponents c)).radical =
      Ideal.span {monomial (supportExponent c) (1 : R)} := by
  have hrad := sqfree_radical (R := R) (supportExponent c) (fun i => by
    rw [sup_val]; split_ifs <;> omega)
  apply le_antisymm
  · rw [← hrad.radical]
    apply Ideal.radical_mono
    rw [monomialIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, monomial_one_dvd_monomial_one]
    exact chart_ge_support c a ha
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨4, ?_⟩
    obtain ⟨h1, h2⟩ := chart_mem_four c
    rw [monomial_pow, one_pow]
    exact Ideal.mem_of_dvd _ ((monomial_one_dvd_monomial_one).2 h2) (Ideal.subset_span ⟨_, h1, rfl⟩)

theorem bc_cases (a : Fin 3 →₀ ℕ) (ha : a ∈ chartExponents badCone) :
    exponents 1 1 1 ≤ a ∨ exponents 0 1 2 ≤ a := by
  obtain ⟨m, ⟨h0, hc⟩, rfl⟩ := ha
  by_cases h2 : 1 ≤ m 2
  · left
    rw [Finsupp.le_def]
    intro i
    rw [ex_val, ce_val]
    fin_cases i <;> simp [badCone, scaledRay, Fin.sum_univ_three] <;> omega
  · right
    rw [Finsupp.le_def]
    intro i
    rw [ex_val, ce_val]
    fin_cases i <;> simp [badCone, scaledRay, Fin.sum_univ_three] <;> omega

theorem g1_mem : exponents 1 1 1 ∈ chartExponents badCone := by
  refine ⟨![1, 0, 1], ⟨by simp, by simp⟩, fin3_ext _ _ ?_ ?_ ?_⟩ <;>
    rw [ce_val, ex_val] <;> simp [badCone, scaledRay, Fin.sum_univ_three]

theorem g2_mem : exponents 0 1 2 ∈ chartExponents badCone := by
  refine ⟨![2, 1, 0], ⟨by simp, by simp⟩, fin3_ext _ _ ?_ ?_ ?_⟩ <;>
    rw [ce_val, ex_val] <;> simp [badCone, scaledRay, Fin.sum_univ_three]

theorem bc_ideal (R : Type) [CommRing R] [IsDomain R] :
    monomialIdeal (R := R) (chartExponents badCone) =
      Ideal.span {monomial (exponents 1 1 1) (1 : R), monomial (exponents 0 1 2) 1} := by
  apply le_antisymm
  · rw [monomialIdeal, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rcases bc_cases a ha with h | h
    · exact Ideal.mem_of_dvd _ ((monomial_one_dvd_monomial_one).2 h)
        (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mem_of_dvd _ ((monomial_one_dvd_monomial_one).2 h)
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.subset_span ⟨_, g1_mem, rfl⟩, Ideal.subset_span ⟨_, g2_mem, rfl⟩⟩

theorem bc_sup : supportExponent badCone = exponents 0 1 1 := by
  apply fin3_ext <;> rw [sup_val, ex_val] <;> simp [badCone, scaledRay]

theorem bc_not_le (a : Fin 3 →₀ ℕ) (ha : a ∈ chartExponents badCone) :
    ¬ a ≤ exponents 0 1 1 := by
  intro h
  rw [Finsupp.le_def] at h
  rcases bc_cases a ha with h' | h' <;> rw [Finsupp.le_def] at h'
  · have := (h' 0).trans (h 0)
    simp [ex_val] at this
  · have := (h' 2).trans (h 2)
    simp [ex_val] at this

theorem bad_facts (R : Type) [CommRing R] [IsDomain R] :
      let I := monomialIdeal (R := R) (chartExponents badCone)
      I = Ideal.span {monomial (exponents 1 1 1) (1 : R), monomial (exponents 0 1 2) 1} ∧
      ¬ I.IsPrincipal ∧
      monomial (supportExponent badCone) 1 ∈ I.radical ∧
      monomial (supportExponent badCone) 1 ∉ I ∧
      (∀ i, rayOrder (chartExponents badCone) i = exponents 0 1 1 i) := by
  intro I
  have hne : (chartExponents badCone).Nonempty := ⟨_, g1_mem⟩
  refine ⟨bc_ideal R, ?_, ?_, ?_, ?_⟩
  · rw [principal_iff _ hne]
    rintro ⟨a, ha, hmin⟩
    have h1 := hmin _ g1_mem
    have h2 := hmin _ g2_mem
    rw [Finsupp.le_def] at h1 h2
    apply bc_not_le a ha
    rw [Finsupp.le_def]
    intro i
    fin_cases i
    · exact (h2 0).trans (by simp [ex_val])
    · exact (h2 1).trans (by simp [ex_val])
    · exact (h1 2).trans (by simp [ex_val])
  · show _ ∈ (monomialIdeal (R := R) (chartExponents badCone)).radical
    rw [chart_radical]
    exact Ideal.subset_span rfl
  · show _ ∉ monomialIdeal (R := R) (chartExponents badCone)
    rw [monomialIdeal, mem_ideal_span_monomial_image]
    intro h
    obtain ⟨a, ha, hle⟩ := h (supportExponent badCone) (by simp [support_monomial])
    rw [bc_sup] at hle
    exact bc_not_le a ha hle
  · intro i
    apply le_antisymm
    · unfold rayOrder
      have k1 := Nat.sInf_le (show exponents 1 1 1 i ∈
        (fun a : Fin 3 →₀ ℕ => a i) '' chartExponents badCone from ⟨_, g1_mem, rfl⟩)
      have k2 := Nat.sInf_le (show exponents 0 1 2 i ∈
        (fun a : Fin 3 →₀ ℕ => a i) '' chartExponents badCone from ⟨_, g2_mem, rfl⟩)
      fin_cases i
      · exact k2.trans (by simp [ex_val])
      · exact k1.trans (by simp [ex_val])
      · exact k1.trans (by simp [ex_val])
    · rw [le_rayOrder_iff _ hne]
      intro a ha
      rcases bc_cases a ha with h | h <;> rw [Finsupp.le_def] at h <;> fin_cases i <;>
        simp [ex_val] <;> have := h 1 <;> have := h 2 <;> simp [ex_val] at * <;> omega


theorem monomial_fin3 {k : Type} [CommRing k] (a b c : ℕ) :
    (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) k) = monomial (exponents a b c) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul,
    one_mul, one_mul]
  refine congrArg (fun s => monomial s (1 : k)) (fin3_ext _ _ ?_ ?_ ?_) <;> simp [ex_val]

theorem loc_dvd {k : Type} [Field k] (g h : MvPolynomial (Fin 3) k)
    (hh : algebraMap _ (Localization.AtPrime (originPrime (Fin 3) k)) h ∈
      Ideal.span {algebraMap _ (Localization.AtPrime (originPrime (Fin 3) k)) g}) :
    ∃ s ∉ originPrime (Fin 3) k, g ∣ h * s := by
  rw [← Set.image_singleton, ← Ideal.map_span,
    IsLocalization.mem_map_algebraMap_iff (originPrime (Fin 3) k).primeCompl] at hh
  obtain ⟨⟨a, t⟩, ht⟩ := hh
  simp only at ht
  rw [← map_mul] at ht
  have hinj := IsLocalization.injective (Localization.AtPrime (originPrime (Fin 3) k))
    (le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 (Ideal.zero_mem _)) :
      (originPrime (Fin 3) k).primeCompl ≤ nonZeroDivisors _)
  have h2 := hinj ht
  refine ⟨t, Ideal.mem_primeCompl_iff.1 t.2, ?_⟩
  have := a.2
  rw [← h2, Ideal.mem_span_singleton] at this
  exact this

theorem not_in_origin {k : Type} [Field k] (j : Fin 3) (s : MvPolynomial (Fin 3) k)
    (hs : (X j : MvPolynomial (Fin 3) k) ∣ s) : s ∈ originPrime (Fin 3) k := by
  obtain ⟨q, rfl⟩ := hs
  simp [originPrime, RingHom.mem_ker]

theorem loc_not_principal (k : Type) [Field k] :
    ¬ ((monomialIdeal (R := k) (chartExponents badCone)).map
      (algebraMap _ (Localization.AtPrime (originPrime (Fin 3) k)))).IsPrincipal := by
  set L := Localization.AtPrime (originPrime (Fin 3) k)
  set φ := algebraMap (MvPolynomial (Fin 3) k) L
  have hg1 : monomial (exponents 1 1 1) (1 : k) = X 0 * (X 1 * X 2) := by
    rw [← monomial_fin3]; ring
  have hg2 : monomial (exponents 0 1 2) (1 : k) = (X 1 * X 2) * X 2 := by
    rw [← monomial_fin3]; ring
  rw [bc_ideal, Ideal.map_span, Set.image_pair, hg1, hg2]
  rintro ⟨f, hf⟩
  rw [Ideal.submodule_span_eq] at hf
  set G1 := φ (X 0 * (X 1 * X 2))
  set G2 := φ ((X 1 * X 2) * X 2)
  have m1 : G1 ∈ Ideal.span {f} := hf ▸ Ideal.subset_span (Set.mem_insert _ _)
  have m2 : G2 ∈ Ideal.span {f} := hf ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have mf : f ∈ Ideal.span {G1, G2} := hf ▸ Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton'] at m1 m2
  rw [Ideal.mem_span_pair] at mf
  obtain ⟨a, ha⟩ := m1
  obtain ⟨b, hb⟩ := m2
  obtain ⟨α, β, hαβ⟩ := mf
  have hinj := IsLocalization.injective L
    (le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 (Ideal.zero_mem _)) :
      (originPrime (Fin 3) k).primeCompl ≤ nonZeroDivisors _)
  have hX12 : (X 1 * X 2 : MvPolynomial (Fin 3) k) ≠ 0 :=
    mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  have hG1 : G1 ≠ 0 := by
    intro h0
    rw [← map_zero φ] at h0
    exact mul_ne_zero (X_ne_zero _) hX12 (hinj h0)
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha
    exact hG1 ha.symm
  have hsum : α * a + β * b = 1 := by
    have : (α * a + β * b) * f = 1 * f := by
      rw [one_mul, add_mul, mul_assoc, mul_assoc, ha, hb, hαβ]
    exact mul_right_cancel₀ hf0 this
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu | hu
  · -- G2 ∈ span {G1}
    have hua : IsUnit a := isUnit_of_mul_isUnit_right hu
    have : G2 ∈ Ideal.span {G1} := by
      rw [Ideal.mem_span_singleton']
      refine ⟨b * hua.unit⁻¹, ?_⟩
      rw [← hb, ← ha, mul_assoc, ← mul_assoc _ a f, IsUnit.val_inv_mul, one_mul]
    obtain ⟨s, hs, hdvd⟩ := loc_dvd _ _ this
    apply hs
    obtain ⟨t, ht⟩ := hdvd
    have e : X 2 * s = X 0 * t := by
      apply mul_left_cancel₀ hX12
      calc (X 1 * X 2) * (X 2 * s) = (X 1 * X 2) * X 2 * s := by ring
        _ = X 0 * (X 1 * X 2) * t := ht
        _ = (X 1 * X 2) * (X 0 * t) := by ring
    have hd : (X 0 : MvPolynomial (Fin 3) k) ∣ X 2 * s := ⟨t, e⟩
    rcases X_prime.dvd_or_dvd hd with h | h
    · rw [X_dvd_X] at h; exact absurd h (by decide)
    · exact not_in_origin 0 s h
  · have hub : IsUnit b := isUnit_of_mul_isUnit_right hu
    have : G1 ∈ Ideal.span {G2} := by
      rw [Ideal.mem_span_singleton']
      refine ⟨a * hub.unit⁻¹, ?_⟩
      rw [← hb, ← ha, mul_assoc, ← mul_assoc _ b f, IsUnit.val_inv_mul, one_mul]
    obtain ⟨s, hs, hdvd⟩ := loc_dvd _ _ this
    apply hs
    obtain ⟨t, ht⟩ := hdvd
    have e : X 0 * s = X 2 * t := by
      apply mul_left_cancel₀ hX12
      calc (X 1 * X 2) * (X 0 * s) = X 0 * (X 1 * X 2) * s := by ring
        _ = (X 1 * X 2) * X 2 * t := ht
        _ = (X 1 * X 2) * (X 2 * t) := by ring
    have hd : (X 2 : MvPolynomial (Fin 3) k) ∣ X 0 * s := ⟨t, e⟩
    rcases X_prime.dvd_or_dvd hd with h | h
    · rw [X_dvd_X] at h; exact absurd h (by decide)
    · exact not_in_origin 2 s h

theorem quotient_conc (k : Type) [Field k] : QuotientConclusion k := by
  refine ⟨fun c => ?_, loc_not_principal k⟩
  rw [comap_affine, map_divisor]
  congr 2
  rw [← quot_sets c]


theorem rc_eq : resolutionCones = [![3, 1, 2], ![4, 3, 2], ![6, 1, 3], ![4, 6, 3], ![4, 1, 6],
    ![5, 4, 2], ![0, 4, 5], ![0, 1, 4]] := by
  decide

theorem det3 (c : Cone) :
    Matrix.det (fun i j => latticeRay (c j) i : Matrix (Fin 3) (Fin 3) ℤ) =
      latticeRay (c 0) 0 * latticeRay (c 1) 1 * latticeRay (c 2) 2 -
      latticeRay (c 0) 0 * latticeRay (c 2) 1 * latticeRay (c 1) 2 -
      latticeRay (c 1) 0 * latticeRay (c 0) 1 * latticeRay (c 2) 2 +
      latticeRay (c 1) 0 * latticeRay (c 2) 1 * latticeRay (c 0) 2 +
      latticeRay (c 2) 0 * latticeRay (c 0) 1 * latticeRay (c 1) 2 -
      latticeRay (c 2) 0 * latticeRay (c 1) 1 * latticeRay (c 0) 2 := by
  have := Matrix.det_fin_three (Matrix.of fun i j => latticeRay (c j) i)
  simp only [Matrix.of_apply] at this
  erw [this]

theorem numeric :
    (∀ (r : Ray) (i : Fin 3),
      (scaledRay r i : ℤ) = ∑ j, latticeRay r j * (scaledRay (badCone j) i : ℤ)) ∧
    (∀ i, 4 * scaledRay 4 i = 3 * scaledRay 0 i + 2 * scaledRay 1 i + scaledRay 2 i) ∧
    (∀ i, 3 * scaledRay 3 i = scaledRay 1 i + 2 * scaledRay 2 i + scaledRay 4 i) ∧
    (∀ i, 2 * scaledRay 5 i = scaledRay 0 i + scaledRay 2 i) ∧
    (∀ i, 2 * scaledRay 6 i = scaledRay 1 i + scaledRay 3 i + scaledRay 4 i) ∧
    (∀ c ∈ resolutionCones,
      (Matrix.det (fun i j => latticeRay (c j) i : Matrix (Fin 3) (Fin 3) ℤ)).natAbs = 1) ∧
    (∃ c ∈ resolutionCones, ∀ r, r ∈ List.ofFn c ↔ r ∈ List.ofFn badCone) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro r i
    rw [Fin.sum_univ_three]
    fin_cases r <;> fin_cases i <;> simp [scaledRay, latticeRay, badCone]
  · intro c hc
    rw [det3]
    rw [rc_eq] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨![4, 3, 2], by rw [rc_eq]; simp, ?_⟩
    decide

theorem fullThm : type_of% @OMA.S_mo_446138.main := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := numeric
  refine ⟨part_one, ?_, ?_, fun k _ r hr => surface k r hr, fun k _ => quotient_conc k, ?_,
    n1, n2, n3, n4, n5, n6, n7, fun R _ _ c => chart_radical R c, fun R _ _ => bad_facts R⟩
  · intro M N ι k R _ _ _ _ _ _ _ pairing rays v hv w hw u d e hne
    exact chart_general _ _ _ _ _ _ _ hne
  · intro S ι k R _ _ _ _ _ d e u hne
    exact chart_general _ _ _ _ _ _ _ hne
  · intro ι R _ _ E hE
    exact ⟨fun i n => monomialIdeal_le_iff E hE i n, principal_iff E hE⟩

end OMA.X169w5C

theorem OMA.solution : type_of% @OMA.S_mo_446138.main := OMA.X169w5C.fullThm

