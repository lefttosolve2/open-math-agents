import OMAStatements.S_mo_481570

open Set Function AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

namespace OMA.S_mo_481570
noncomputable section

def coord (i : I) : A →+* TrivSqZeroExt (ZMod i.1.val) (ZMod i.1.val) where
  toFun a := ⟨(a.fst : ZMod i.1.val), a.snd i⟩
  map_zero' := by
    apply TrivSqZeroExt.ext
    · change ((0 : ℤ) : ZMod i.1.val) = 0
      simp
    · change (0 : V) i = 0
      simp
  map_one' := by
    apply TrivSqZeroExt.ext
    · change ((1 : ℤ) : ZMod i.1.val) = 1
      simp
    · change (0 : V) i = 0
      simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · change (((a+b).fst : ℤ) : ZMod i.1.val) = (a.fst : ZMod i.1.val) + (b.fst : ZMod i.1.val)
      simp
    · rfl
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · change (((a*b).fst : ℤ) : ZMod i.1.val) = (a.fst : ZMod i.1.val) * (b.fst : ZMod i.1.val)
      simp
    · let a' : TrivSqZeroExt (ZMod i.1.val) (ZMod i.1.val) := ⟨a.fst,a.snd i⟩
      let b' : TrivSqZeroExt (ZMod i.1.val) (ZMod i.1.val) := ⟨b.fst,b.snd i⟩
      change (a*b).snd i = (a'*b').snd
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul]
      simp [a', b', TrivSqZeroExt.fst, TrivSqZeroExt.snd, zsmul_eq_mul, smul_eq_mul, mul_comm]

def normal : Submonoid A := (nonZeroDivisors ℤ).comap base

private theorem normal_iff (a : A) : a ∈ normal ↔ a.fst ≠ 0 := by
  change base a ∈ nonZeroDivisors ℤ ↔ a.fst ≠ 0
  rw [mem_nonZeroDivisors_iff_ne_zero]
  rfl

def singleOne (i : I) : V := DFinsupp.single i (1 : ZMod i.1.val)

def basis (i : I) : A := TrivSqZeroExt.inr (singleOne i)

private theorem base_pow (a : A) (n : ℕ) : (a ^ n).fst = a.fst ^ n := map_pow base a n

private theorem p_basis_zero (i : I) : (i.1.val : A) * basis i = 0 := by
  apply TrivSqZeroExt.ext
  · simp [basis]
  · rw [← map_natCast (TrivSqZeroExt.inlHom ℤ V)]
    change (TrivSqZeroExt.inl (i.1.val : ℤ) * TrivSqZeroExt.inr (singleOne i)).snd = 0
    rw [TrivSqZeroExt.inl_mul_inr]
    change ((i.1.val : ℤ) • singleOne i) = 0
    ext j
    by_cases h : j = i
    · subst j
      simp [singleOne, DFinsupp.smul_apply, zsmul_eq_mul]
    · simp [singleOne, DFinsupp.smul_apply, DFinsupp.single_eq_of_ne h]

private theorem find_good_prime (a : ℤ) (ha : a ≠ 0) :
    ∃ p : Nat.Primes, (a : ZMod p.val) ≠ 0 := by
  obtain ⟨p, hp, hle⟩ := Nat.exists_infinite_primes (a.natAbs+1)
  refine ⟨⟨p,hle⟩, ?_⟩
  intro hz
  have hdiv : p ∣ a.natAbs := by
    rw [← Int.natCast_dvd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hdiv
  omega

def coordAway (s : A) (i : I) (hs : (s.fst : ZMod i.1.val) ≠ 0) :
    Localization.Away s →+* TrivSqZeroExt (ZMod i.1.val) (ZMod i.1.val) := by
  letI : Fact i.1.val.Prime := ⟨i.1.property⟩
  apply IsLocalization.Away.lift (g := coord i) s
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  exact hs

private theorem coordAway_algebraMap (s a : A) (i : I) (hs : (s.fst : ZMod i.1.val) ≠ 0) :
    coordAway s i hs (algebraMap A (Localization.Away s) a) = coord i a := by
  change (IsLocalization.Away.lift (g := coord i) s _)
    (algebraMap A (Localization.Away s) a) = coord i a
  rw [IsLocalization.Away.lift_eq]

private theorem coord_basis (i : I) :
    coord i (basis i) = TrivSqZeroExt.inr (1 : ZMod i.1.val) := by
  apply TrivSqZeroExt.ext
  · change ((0 : ℤ) : ZMod i.1.val) = 0
    simp
  · change singleOne i i = 1
    simp [singleOne]

private theorem exists_basis_coord (p : Nat.Primes) (t : Finset A) :
    ∃ i : I, i.1 = p ∧ ∀ a ∈ t, a.snd i = 0 := by
  classical
  let J : Finset I := t.biUnion fun a ↦ a.snd.support
  have he : ∃ n : ℕ, n ∉ J.image Prod.snd := Infinite.exists_notMem_finset _
  obtain ⟨n, hn⟩ := he
  refine ⟨(p,n), rfl, fun a ha ↦ ?_⟩
  apply DFinsupp.notMem_support_iff.mp
  intro hi
  have hk : (p,n) ∈ J := Finset.mem_biUnion.mpr ⟨a,ha,hi⟩
  exact hn (Finset.mem_image_of_mem Prod.snd hk)

private theorem gen_apply (a : A) : gen a = (a.fst : ℚ) := rfl

private theorem gen_ne_zero (a : A) (ha : a.fst ≠ 0) : gen a ≠ 0 := by
  rw [gen_apply]
  exact_mod_cast ha

private theorem gAway_algebraMap (s a : A) (hs : s.fst ≠ 0) :
    gAway s hs (algebraMap A (Localization.Away s) a) = gen a := by
  apply IsLocalization.Away.lift_eq

private theorem int_ann_v (v : V) : ∃ c : ℤ, c ≠ 0 ∧ c • v = 0 := by
  classical
  let c : ℤ := ∏ j ∈ v.support, (j.1.val : ℤ)
  refine ⟨c, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by exact_mod_cast j.1.property.ne_zero), ?_⟩
  ext j
  by_cases hj : j ∈ v.support
  · have hd : (j.1.val : ℤ) ∣ c := Finset.dvd_prod_of_mem _ hj
    have he : (c : ZMod j.1.val) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd c j.1.val).mpr hd
    simp [DFinsupp.smul_apply, zsmul_eq_mul, he]
  · simp [DFinsupp.smul_apply, DFinsupp.notMem_support_iff.mp hj]

private theorem clear_nilpotent (a : A) (ha : a.fst = 0) :
    ∃ b : A, b.fst ≠ 0 ∧ b * a = 0 := by
  obtain ⟨c,hc,hd⟩ := int_ann_v a.snd
  refine ⟨TrivSqZeroExt.inl c,hc,?_⟩
  apply TrivSqZeroExt.ext
  · simp [ha]
  · simpa [TrivSqZeroExt.snd_mul] using hd

private theorem clear_away (s : A) (hs : s.fst ≠ 0) (z : Localization.Away s) (hz : gAway s hs z = 0) :
    ∃ b : A, b.fst ≠ 0 ∧ algebraMap A (Localization.Away s) b * z = 0 := by
  let B := Localization.Away s
  let m : A →+* B := algebraMap A B
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj s z
  have hga : gen a = 0 := by
    have h := congrArg (gAway s hs) ha
    simpa [m, B, gAway_algebraMap, hz] using h.symm
  have hfa : a.fst = 0 := by
    rw [gen_apply] at hga
    exact_mod_cast hga
  obtain ⟨b,hb,hba⟩ := clear_nilpotent a hfa
  refine ⟨b,hb,?_⟩
  have hv : IsUnit (m s) := IsLocalization.Away.algebraMap_isUnit s
  apply (hv.pow n).mul_left_inj.mp
  calc
    (m b * z) * m s ^ n = m b * (z * m s ^ n) := mul_assoc ..
    _ = m b * m a := by rw [ha]
    _ = 0 * m s ^ n := by rw [← map_mul, hba, map_zero, zero_mul]

def ann {B P : Type} [CommRing B] [AddCommGroup P] [Module B P] (x : P) : Ideal B :=
  (B ∙ x).annihilator

private theorem mem_ann {B P : Type} [CommRing B] [AddCommGroup P] [Module B P] (x : P) (a : B) :
    a ∈ ann (B := B) x ↔ a • x = 0 :=
  Submodule.mem_annihilator_span_singleton _ _

private theorem clear_gens (s : A) (hs : s.fst ≠ 0) (t : Finset (Localization.Away s))
    (ht : ∀ z ∈ t, gAway s hs z = 0) :
    ∃ b : A, b.fst ≠ 0 ∧ ∀ z ∈ t, algebraMap A (Localization.Away s) b * z = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert d t hd ih =>
    obtain ⟨b,hb,hbt⟩ := ih (fun q hq ↦ ht q (Finset.mem_insert_of_mem hq))
    obtain ⟨c,hc,hcd⟩ := clear_away s hs d (ht d (Finset.mem_insert_self _ _))
    refine ⟨b*c,mul_ne_zero hb hc,fun q hq ↦ ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [mul_assoc, hcd, mul_zero]
    · rw [mul_comm (algebraMap A (Localization.Away s) b), mul_assoc, hbt q hq, mul_zero]

private theorem gen_coord_scalar (s : A) (hs : s.fst ≠ 0) (i : I)
    (hi : (s.fst : ZMod i.1.val) ≠ 0) (z : Localization.Away s) (hz : gAway s hs z = 0)
    (n : ℕ) (a : A)
    (ha : z * algebraMap A (Localization.Away s) s ^ n = algebraMap A (Localization.Away s) a)
    (hzero : a.snd i = 0) :
    coordAway s i hi z = 0 := by
  have hga : gen a = 0 := by
    have h := congrArg (gAway s hs) ha
    simpa [gAway_algebraMap, hz] using h.symm
  have hfa : a.fst = 0 := by
    rw [gen_apply] at hga
    exact_mod_cast hga
  have hca : coord i a = 0 := by
    apply TrivSqZeroExt.ext
    · change (a.fst : ZMod i.1.val) = 0
      simp [hfa]
    · exact hzero
  have hv : IsUnit (coordAway s i hi (algebraMap A (Localization.Away s) s)) :=
    (IsLocalization.Away.algebraMap_isUnit s :
      IsUnit (algebraMap A (Localization.Away s) s)).map _
  have hh := congrArg (coordAway s i hi) ha
  simp only [map_mul, map_pow, coordAway_algebraMap s a i hi, hca] at hh
  exact (hv.pow n).mul_left_cancel (by rw [mul_comm]; simpa using hh)

private theorem eta_vanish (s : A) (hs : s.fst ≠ 0) (P : Type)
    [AddCommGroup P] [Module (Localization.Away s) P]
    (hC : ∀ x : P, (ann (B := Localization.Away s) x).FG) :
    etaAway s hs ∉ Module.support (Localization.Away s) P := by
  classical
  let B := Localization.Away s
  let g := gAway s hs
  let m : A →+* B := algebraMap A B
  intro h
  obtain ⟨x,hx⟩ := Module.mem_support_iff_exists_annihilator.mp h
  obtain ⟨t,ht⟩ := hC x
  have ht' : (Ideal.span (↑t : Set B)) = ann (B := B) x := ht
  have hg : ∀ z ∈ t, g z = 0 := by
    intro z hz
    have hz' : z ∈ ann (B := B) x := ht' ▸ Ideal.subset_span hz
    exact hx hz'
  obtain ⟨b,hb,hbt⟩ := clear_gens s hs t hg
  let Jb : Ideal B := ann (B := B) (m b)
  have hJb : ann (B := B) x ≤ Jb := by
    rw [← ht']
    apply Ideal.span_le.mpr
    intro z hz
    exact (mem_ann (m b) z).mpr (by rw [smul_eq_mul, mul_comm]; exact hbt z hz)
  obtain ⟨p,hp⟩ := find_good_prime s.fst hs
  let Pp : B := p.val
  let J := ann (B := B) (Pp • x)
  obtain ⟨u,hu⟩ := hC (Pp • x)
  have hu' : (Ideal.span (↑u : Set B)) = J := hu
  have g_zero : ∀ r ∈ J, g r = 0 := by
    intro r hr
    have ha : r * Pp ∈ ann (B := B) x := by
      rw [mem_ann, mul_smul]
      exact (mem_ann (Pp • x) r).mp hr
    have hh : (r * Pp) * m b = 0 := (mem_ann (m b) (r * Pp)).mp (hJb ha)
    have hq := congrArg g hh
    have hb' : g (m b) ≠ 0 := by
      change gAway s hs (algebraMap A (Localization.Away s) b) ≠ 0
      rw [gAway_algebraMap]
      exact gen_ne_zero b hb
    have hp' : g Pp ≠ 0 := by
      change g (p.val : B) ≠ 0
      rw [map_natCast]
      exact_mod_cast p.property.ne_zero
    simp only [map_mul, map_zero] at hq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right hb')).resolve_right hp'
  have hnum : ∀ r : B, ∃ a : A, ∃ n : ℕ, r * m s ^ n = m a := by
    intro r
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj s r
    exact ⟨a,n,ha⟩
  choose f n hn using hnum
  obtain ⟨i,hi,houtside⟩ := exists_basis_coord p (u.image f)
  have hs' : (s.fst : ZMod i.1.val) ≠ 0 := by rw [hi]; exact hp
  let C := TrivSqZeroExt (ZMod i.1.val) (ZMod i.1.val)
  let k : B →+* C := coordAway s i hs'
  have hker : J ≤ RingHom.ker k := by
    rw [← hu']
    apply Ideal.span_le.mpr
    intro r hr
    apply RingHom.mem_ker.mpr
    exact gen_coord_scalar s hs i hs' r (g_zero r (hu' ▸ Ideal.subset_span hr))
      (n r) (f r) (hn r) (houtside _ (Finset.mem_image_of_mem f hr))
  have hbi : m (basis i) ∈ J := by
    apply (mem_ann (Pp • x) (m (basis i))).mpr
    rw [← mul_smul]
    have hf : m (basis i) * Pp = 0 := by
      change m (basis i) * (p.val : B) = 0
      rw [← hi, ← map_natCast m, ← map_mul, mul_comm, p_basis_zero, map_zero]
    rw [hf]
    exact zero_smul (Localization.Away s) x
  have hcontra := RingHom.mem_ker.mp (hker hbi)
  change coordAway s i hs' (algebraMap A (Localization.Away s) (basis i)) = 0 at hcontra
  rw [coordAway_algebraMap, coord_basis] at hcontra
  have hbad : (1 : ZMod i.1.val) = 0 := congrArg TrivSqZeroExt.snd hcontra
  let : Fact i.1.val.Prime := ⟨i.1.property⟩
  exact one_ne_zero hbad

instance : Algebra A ℚ := gen.toAlgebra

private theorem etaLocal : IsLocalization eta.asIdeal.primeCompl ℚ := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    apply isUnit_iff_ne_zero.mpr
    apply gen_ne_zero
    exact a.property
  · intro q
    let a : A := TrivSqZeroExt.inl q.num
    let b : A := TrivSqZeroExt.inl (q.den : ℤ)
    have hb : b ∈ eta.asIdeal.primeCompl := by
      change (q.den : ℤ) ≠ 0
      exact_mod_cast q.den_nz
    refine ⟨⟨a,⟨b,hb⟩⟩, ?_⟩
    change q * (q.den : ℚ) = (q.num : ℚ)
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    exact ((div_eq_iff hd).mp q.num_div_den).symm
  · intro a b h
    change gen a = gen b at h
    have hh : gen (a-b) = 0 := by rw [map_sub, h, sub_self]
    have hz : (a-b).fst = 0 := by
      rw [gen_apply] at hh
      exact_mod_cast hh
    obtain ⟨c,hc,hcb⟩ := clear_nilpotent (a-b) hz
    have hmem : c ∈ eta.asIdeal.primeCompl := hc
    exact ⟨⟨c,hmem⟩, by rwa [mul_sub, sub_eq_zero] at hcb⟩

private theorem eta_generic : IsGenericPoint eta (Set.univ : Set (PrimeSpectrum A)) := by
  rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
  apply Set.eq_univ_of_forall
  intro p a ha
  have hf : a.fst = 0 := ha
  have hzero : a ^ 2 = 0 := by
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · simp [hf]
    · simp [TrivSqZeroExt.snd_mul, hf]
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance 2 (hzero.symm ▸ p.asIdeal.zero_mem)

def etaStalk : (XScheme.presheaf.stalk eta) ≃+* ℚ := by
  let R := CommRingCat.of A
  letI : Algebra A (XScheme.presheaf.stalk eta) := StructureSheaf.stalkAlgebra R eta
  letI : IsLocalization eta.asIdeal.primeCompl (XScheme.presheaf.stalk eta) :=
    StructureSheaf.IsLocalization.to_stalk R eta
  letI := etaLocal
  exact (IsLocalization.algEquiv eta.asIdeal.primeCompl (XScheme.presheaf.stalk eta) ℚ).toRingEquiv

private theorem eta_comap (s : A) (hs : s.fst ≠ 0) :
    PrimeSpectrum.comap (algebraMap A (Localization.Away s)) (etaAway s hs) = eta := by
  ext a
  change gAway s hs (algebraMap A (Localization.Away s) a) = 0 ↔ a.fst = 0
  rw [gAway_algebraMap, gen_apply]
  exact_mod_cast (Iff.rfl : a.fst = 0 ↔ a.fst = 0)

private theorem all_neighborhoods (U : TopologicalSpace.Opens (PrimeSpectrum A)) (h : eta ∈ U) :
    ∃ s : A, s.fst ≠ 0 ∧ PrimeSpectrum.basicOpen s ≤ U := by
  have hh := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).isOpen_iff.mp U.isOpen eta h
  obtain ⟨_,⟨s,rfl⟩,hs,hsub⟩ := hh
  exact ⟨s,hs,hsub⟩

private theorem coherent_ann {B : Type} [CommRing B] {P : ModuleCat B}
    (h : AffineCoherent P) (x : P) : (ann (B := B) x).FG := by
  have hh := h.2 B (LinearMap.toSpanSingleton B P x)
  have he : (ann (B := B) x : Submodule B B) = (LinearMap.toSpanSingleton B P x).ker := by
    ext a
    exact mem_ann x a
  rw [he]
  exact hh

private theorem rat_coherent : AffineCoherent (ModuleCat.of ℚ ℚ) := by
  refine ⟨inferInstance, ?_⟩
  intro F _ _ _ _ f
  have hn : IsNoetherian ℚ F := isNoetherian_of_isNoetherianRing_of_finite ℚ F
  exact hn.noetherian f.ker

private theorem local_finite_glues {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (h : LocallyFinite (R := R) M) : Module.Finite R M := by
  let S : Set R := { f | Module.Finite (Localization.Away f) (LocalizedModule.Away f M) }
  have hspan : Ideal.span S = ⊤ := by
    by_contra hn
    obtain ⟨J,hJ,hSJ⟩ := (Ideal.span S).exists_le_maximal hn
    let p : PrimeSpectrum R := ⟨J,hJ.isPrime⟩
    obtain ⟨f,hf,hF⟩ := h p
    exact hf (hSJ (Ideal.subset_span hF))
  exact Module.Finite.of_localizationSpan S hspan (fun f ↦ f.property)

private theorem affine_coherent_from_local_kernels {B : Type} [CommRing B] (P : ModuleCat B)
    (h₁ : LocallyFinite (R := B) P)
    (h₂ : ∀ (F : Type) [AddCommGroup F] [Module B F] [Module.Free B F] [Module.Finite B F]
      (f : F →ₗ[B] P), LocallyFinite (R := B) f.ker) :
    AffineCoherent P := by
  refine ⟨local_finite_glues h₁, ?_⟩
  intro F _ _ _ _ f
  exact Module.Finite.iff_fg.mp (local_finite_glues (h₂ F f))

private theorem LocalAffineCoherent.toAffineCoherent {B : Type} [CommRing B] {P : ModuleCat B}
    (h : LocalAffineCoherent P) : AffineCoherent P :=
  affine_coherent_from_local_kernels P h.1 h.2

private theorem etaAwayLocal (s : A) (hs : s.fst ≠ 0) :
    letI : Algebra (Localization.Away s) ℚ := (gAway s hs).toAlgebra
    IsLocalization (etaAway s hs).asIdeal.primeCompl ℚ := by
  let B := Localization.Away s
  let g := gAway s hs
  letI : Algebra B ℚ := g.toAlgebra
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact isUnit_iff_ne_zero.mpr z.property
  · intro q
    letI := etaLocal
    obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj eta.asIdeal.primeCompl q
    let m : A →+* B := algebraMap A B
    have hb : m b.val ∈ (etaAway s hs).asIdeal.primeCompl := by
      change gAway s hs (algebraMap A (Localization.Away s) b.val) ≠ 0
      rw [gAway_algebraMap]
      exact gen_ne_zero b.val b.property
    refine ⟨⟨m a, ⟨m b.val,hb⟩⟩, ?_⟩
    change q * gAway s hs (algebraMap A (Localization.Away s) b.val) =
      gAway s hs (algebraMap A (Localization.Away s) a)
    rw [gAway_algebraMap, gAway_algebraMap]
    exact hab
  · intro x y h
    change g x = g y at h
    obtain ⟨a,ha,hxy⟩ := clear_away s hs (x-y) (by rw [map_sub,h,sub_self])
    have hm : (algebraMap A B a) ∈ (etaAway s hs).asIdeal.primeCompl := by
      change gAway s hs (algebraMap A (Localization.Away s) a) ≠ 0
      rw [gAway_algebraMap]
      exact gen_ne_zero a ha
    refine ⟨⟨algebraMap A B a,hm⟩, ?_⟩
    change (algebraMap A B a) * x = (algebraMap A B a) * y
    exact sub_eq_zero.mp ((mul_sub (algebraMap A B a) x y).symm.trans hxy)

private theorem zeroTensorOfOutsideSupport {B K P : Type}
    [CommRing B] [CommRing K] [Algebra B K] [AddCommGroup P] [Module B P]
    (p : PrimeSpectrum B) [IsLocalization p.asIdeal.primeCompl K]
    (h : p ∉ Module.support B P) : Subsingleton (K ⊗[B] P) := by
  have hloc : Subsingleton (LocalizedModule p.asIdeal.primeCompl P) :=
    Module.notMem_support_iff.mp h
  let e := IsLocalizedModule.iso p.asIdeal.primeCompl (TensorProduct.mk B K P 1)
  exact e.symm.injective.subsingleton

set_option maxHeartbeats 1000000 in
private theorem genericPullback_vanish (s : A) (hs : s.fst ≠ 0) (P : ModuleCat (Localization.Away s))
    (h : AffineCoherent (B := Localization.Away s) P) : Subsingleton (genericPullback s hs P) := by
  letI : Algebra (Localization.Away s) ℚ := (gAway s hs).toAlgebra
  letI := etaAwayLocal s hs
  let B := Localization.Away s
  have hh (x : P) : (ann (B := B) x).FG := coherent_ann (B := B) h x
  have hη : etaAway s hs ∉ Module.support B P := eta_vanish s hs P hh
  change Subsingleton (ℚ ⊗[Localization.Away s] P)
  exact zeroTensorOfOutsideSupport (B := Localization.Away s) (K := ℚ) (P := ↑P) (etaAway s hs) hη

set_option maxHeartbeats 1200000 in
private theorem result : type_of% @main := by
  refine ⟨eta_generic,⟨etaStalk⟩,rat_coherent,all_neighborhoods,fun s ↦ ⟨awayChart s⟩,?_⟩
  intro s hs
  refine ⟨eta_comap s hs,fun a ↦ gAway_algebraMap s a hs,fun F hF ↦ ?_⟩
  rintro ⟨e⟩
  let P : ModuleCat (Localization.Away s) :=
    (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of (Localization.Away s))).obj F
  have hP : AffineCoherent (B := Localization.Away s) P := hF.2.toAffineCoherent
  have hh : Subsingleton (genericPullback s hs P) := genericPullback_vanish s hs P hP
  let e' : genericPullback s hs P ≃ ℚ := e
  have h : Subsingleton ℚ := e'.symm.injective.subsingleton
  exact one_ne_zero (h.elim (1 : ℚ) 0)

end
end OMA.S_mo_481570

theorem OMA.solution : type_of% @OMA.S_mo_481570.main := OMA.S_mo_481570.result
