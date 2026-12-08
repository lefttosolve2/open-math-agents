import OMAStatements.S_mo_436946

open Filter Set Topology
open scoped Pointwise

namespace OMA.HuberAux

lemma polynomial_dvd {Z σ : Type*} [CommRing Z] (c : Z) (a : MvPolynomial σ Z) :
    (∀ i, c ∣ MvPolynomial.coeff i a) ↔ MvPolynomial.C c ∣ a := by
  classical
  constructor
  · intro h
    choose b hb using h
    refine ⟨∑ i ∈ a.support, MvPolynomial.monomial i (b i), ?_⟩
    ext i
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hi
    · exact hb i
    · rw [MvPolynomial.notMem_support_iff.mp hi, mul_zero]
  · rintro ⟨b, rfl⟩ i
    exact ⟨_, MvPolynomial.coeff_C_mul _ _ _⟩

lemma localHelper {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    (hDK : Function.Injective (algebraMap D K)) :
    IsLocalHom (algebraMap D (integralClosure D K)) := by
  let S := integralClosure D K
  have hS : Function.Injective (algebraMap D S) := by
    intro x y hxy
    exact hDK (congrArg (fun z : S => (z : K)) hxy)
  letI : FaithfulSMul D S := (faithfulSMul_iff_algebraMap_injective D S).mpr hS
  exact Algebra.IsIntegral.isLocalHom D S

lemma boundedSubring (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [CharZero K] [Algebra (Padic p) K] :
    ∃ A : Subring K, (p : K)⁻¹ ∉ A ∧
      (∀ x : K, ∃ n : ℕ, (p : K)^n * x ∈ A) ∧
      (∀ x : Padic p, ‖x‖ ≤ 1 → algebraMap (Padic p) K x ∈ A) := by
  classical
  let Z := PadicInt p
  letI : Algebra Z K := ((algebraMap (Padic p) K).comp (algebraMap Z (Padic p))).toAlgebra
  have hinj : Function.Injective (algebraMap Z K) :=
    (algebraMap (Padic p) K).injective.comp (fun _ _ h => PadicInt.ext h)
  letI : FaithfulSMul Z K := (faithfulSMul_iff_algebraMap_injective Z K).mpr hinj
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis Z K
  let P := MvPolynomial s Z
  let e : P →ₐ[Z] K := MvPolynomial.aeval (Subtype.val : s → K)
  have he : Function.Injective e := hs.1
  let q : P := MvPolynomial.C (p : Z)
  have hqp : q = (p : P) := map_natCast MvPolynomial.C p
  have hq : ¬ IsUnit q := by
    intro h
    apply PadicInt.p_nonunit (p := p)
    simpa only [hqp, map_natCast] using h.map (MvPolynomial.eval (fun _ : s => (0 : Z)))
  let m : Ideal Z := IsLocalRing.maximalIdeal Z
  let r := MvPolynomial.map (Ideal.Quotient.mk m) (σ := s)
  let J : Ideal P := RingHom.ker r
  letI : J.IsPrime := RingHom.ker_isPrime r
  have hJ (a : P) : a ∈ J ↔ q ∣ a := by
    change r a = 0 ↔ _
    rw [← polynomial_dvd]
    simp only [r, MvPolynomial.ext_iff, MvPolynomial.coeff_map, MvPolynomial.coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem]
    change (∀ i, MvPolynomial.coeff i a ∈ IsLocalRing.maximalIdeal (PadicInt p)) ↔ _
    simp only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  let D := Localization.AtPrime J
  have hden (x : J.primeCompl) : IsUnit (e.toRingHom x) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hx : (x : P) = 0 := he (h.trans e.map_zero.symm)
    exact x.2 (hx ▸ J.zero_mem)
  let g : D →+* K := IsLocalization.lift hden
  have hg (x : P) : g (algebraMap P D x) = e x := IsLocalization.lift_eq hden x
  have hgi : Function.Injective g := (IsLocalization.lift_injective_iff hden).mpr (fun x y =>
    ⟨fun h => (hg x).symm.trans ((congrArg g h).trans (hg y)), fun h => congrArg (algebraMap P D) (he h)⟩)
  letI : Algebra D K := g.toAlgebra
  have hlocal : ¬ IsUnit (p : D) := by
    have hqJ : q ∈ J := (hJ q).mpr (dvd_refl _)
    have hh : ¬ IsUnit (algebraMap P D q) := fun h =>
      ((IsLocalization.AtPrime.isUnit_to_map_iff D J q).mp h) hqJ
    simpa [hqp] using hh
  let S := integralClosure D K
  let A : Subring K := S.toSubring
  refine ⟨A, ?_, ?_, ?_⟩
  · intro h
    letI : IsLocalHom (algebraMap D S) := localHelper (D := D) (K := K) hgi
    apply hlocal
    apply IsUnit.of_map (algebraMap D S) (p : D)
    apply isUnit_iff_exists.mpr
    have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpD : g (p : D) = (p : K) := map_natCast g p
    refine ⟨⟨_, h⟩, ?_, ?_⟩ <;> apply Subtype.ext
    · change g (p : D) * (p : K)⁻¹ = 1
      rw [hpD, mul_inv_cancel₀ hp0]
    · change (p : K)⁻¹ * g (p : D) = 1
      rw [hpD, inv_mul_cancel₀ hp0]
  · intro x
    let S₀ := Algebra.adjoin Z (Set.range (Subtype.val : s → K))
    let e' : P ≃ₐ[Z] S₀ := hs.1.aevalEquiv
    let bmap : S₀ →+* D := (algebraMap P D).comp e'.symm.toRingHom
    have hcomp : g.comp bmap = algebraMap S₀ K := by
      ext y
      change g (algebraMap P D (e'.symm y)) = (y : K)
      rw [hg]
      have h : e (e'.symm y) = (e' (e'.symm y) : K) := rfl
      rw [h, e'.apply_symm_apply]
    have hbmap : Function.Injective bmap := by
      intro a b h
      apply Subtype.ext
      change (algebraMap S₀ K) a = (algebraMap S₀ K) b
      rw [← hcomp]
      exact congrArg g h
    obtain ⟨b,hb,hbx⟩ := hs.isAlgebraic.isAlgebraic x
    let a := e'.symm b.leadingCoeff
    have ha : a ≠ 0 := by
      intro h
      exact (Polynomial.leadingCoeff_ne_zero.mpr hb) (e'.symm.injective (h.trans e'.symm.map_zero.symm))
    have hz : Polynomial.aeval x (b.map bmap) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (g.comp bmap) x b = 0
      simpa only [hcomp, ← Polynomial.aeval_def] using hbx
    have hl := isIntegral_leadingCoeff_smul _ x hz
    have hlead : (b.map bmap).leadingCoeff = algebraMap P D a :=
      Polynomial.leadingCoeff_map_of_injective hbmap b
    obtain ⟨n, c, hc, heq⟩ := WfDvdMonoid.max_power_factor' ha hq
    refine ⟨n, ?_⟩
    change IsIntegral D _
    obtain ⟨v, hv⟩ : IsUnit (algebraMap P D c) :=
      IsLocalization.map_units D (⟨c, fun h => hc ((hJ _).mp h)⟩ : J.primeCompl)
    rw [hlead, heq, hqp, map_mul, map_pow, map_natCast, ← hv, Algebra.smul_def,
      map_mul, map_pow, map_natCast] at hl
    have hl' := (isIntegral_algebraMap (R := D) (A := K) (x := (↑v⁻¹ : D))).mul hl
    have heq' : (algebraMap D K) (↑v⁻¹ : D) * ((p : K)^n * (algebraMap D K) (↑v : D) * x) = (p : K)^n * x := by
      calc
        _ = ((algebraMap D K) (↑v⁻¹ : D) * (algebraMap D K) (↑v : D)) * ((p : K)^n * x) := by ac_rfl
        _ = _ := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
    exact heq' ▸ hl'
  · intro x hx
    let y : Z := ⟨x,hx⟩
    have h : algebraMap D K (algebraMap P D (MvPolynomial.C y)) ∈ S := S.algebraMap_mem _
    change g (algebraMap P D (MvPolynomial.C y)) ∈ A at h
    rw [hg] at h
    change MvPolynomial.aeval (Subtype.val : s → K) (MvPolynomial.C y) ∈ A at h
    rw [MvPolynomial.aeval_C] at h
    exact h

lemma makeTopology (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (f : PowerSeries (Padic p) →+* K) (hf : Function.Injective f)
    (A : Subring K) (hp0 : (p : K) ≠ 0) (hpinv : (p : K)⁻¹ ∉ A)
    (hbound : ∀ x : K, ∃ n : ℕ, (p : K)^n * x ∈ A)
    (hint : ∀ x : Padic p, ‖x‖ ≤ 1 → f (PowerSeries.C x) ∈ A) :
    ∃ τ : RingTopology (PowerSeries (Padic p)),
      letI : TopologicalSpace (PowerSeries (Padic p)) := τ.toTopologicalSpace
      T2Space (PowerSeries (Padic p)) ∧
        Continuous (fun x : Padic p => (PowerSeries.C x : PowerSeries (Padic p))) ∧
        ∃ (B : Subring (PowerSeries (Padic p))) (I : Ideal B),
          IsOpen (B : Set (PowerSeries (Padic p))) ∧ I.FG ∧ IsAdic I := by
  classical
  let R := PowerSeries (Padic p)
  let u : K := (p : K)⁻¹
  have hc (n : ℕ) : u ^ n * (p : K) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hp0, one_pow]
  let U (n : ℕ) : AddSubgroup R :=
    { carrier := {x | u ^ n * f x ∈ A}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy; simp only [mem_ofPred_eq, map_add, mul_add]; exact A.add_mem hx hy
      neg_mem' := by intro x hx; simp only [mem_ofPred_eq, map_neg, mul_neg]; exact A.neg_mem hx }
  have hdown (n k : ℕ) : U (n + k) ≤ U n := by
    intro x hx
    change u ^ (n + k) * f x ∈ A at hx
    change u ^ n * f x ∈ A
    have hh := A.mul_mem (A.pow_mem (natCast_mem A p) k) hx
    rwa [pow_add, show (p : K)^k * ((u^n * u^k) * f x) = u^n * f x by
      calc
        _ = (u^k * (p : K)^k) * (u^n * f x) := by ac_rfl
        _ = _ := by rw [hc, one_mul]] at hh
  have hmul (n k : ℕ) (x y : R) (hx : (p : K)^k * f x ∈ A) (hy : y ∈ U (n + k)) : x * y ∈ U n := by
    change u^(n+k) * f y ∈ A at hy
    change u^n * f (x*y) ∈ A
    have hh := A.mul_mem hx hy
    rwa [pow_add, show (p : K)^k * f x * ((u^n * u^k) * f y) = u^n * f (x*y) by
      rw [map_mul]
      calc
        _ = (u^k * (p : K)^k) * (u^n * (f x * f y)) := by ac_rfl
        _ = _ := by rw [hc, one_mul]] at hh
  let F : RingFilterBasis R :=
    { sets := Set.range fun n : ℕ => (U n : Set R)
      nonempty := ⟨_, ⟨0, rfl⟩⟩
      inter_sets := by
        rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
        refine ⟨_, ⟨n+m,rfl⟩, fun x hx => ⟨hdown n m hx, ?_⟩⟩
        rw [Nat.add_comm] at hx
        exact hdown m n hx
      zero' := by rintro _ ⟨n,rfl⟩; exact (U n).zero_mem
      add' := by
        rintro _ ⟨n,rfl⟩
        exact ⟨_, ⟨n,rfl⟩, by rintro _ ⟨x,hx,y,hy,rfl⟩; exact (U n).add_mem hx hy⟩
      neg' := by rintro _ ⟨n,rfl⟩; exact ⟨_, ⟨n,rfl⟩, fun x hx => (U n).neg_mem hx⟩
      conj' := by
        rintro x _ ⟨n,rfl⟩
        refine ⟨_, ⟨n,rfl⟩, fun y hy => ?_⟩
        simpa only [mem_preimage, ← add_assoc, add_comm x y, add_assoc y, add_neg_cancel, add_zero] using hy
      mul' := by
        rintro _ ⟨n,rfl⟩
        refine ⟨_, ⟨n,rfl⟩, ?_⟩
        rintro _ ⟨x,hx,y,hy,rfl⟩
        apply hmul n 0 x y _ hy
        change x ∈ U n at hx
        have h := hdown 0 n (by rw [zero_add]; exact hx)
        change u ^ 0 * f x ∈ A at h
        simpa using h
      mul_left' := by
        rintro x _ ⟨n,rfl⟩
        obtain ⟨k,hk⟩ := hbound (f x)
        exact ⟨_, ⟨n+k,rfl⟩, fun y hy => hmul n k x y hk hy⟩
      mul_right' := by
        rintro x _ ⟨n,rfl⟩
        obtain ⟨k,hk⟩ := hbound (f x)
        exact ⟨_, ⟨n+k,rfl⟩, fun y hy => by simpa [mul_comm] using hmul n k x y hk hy⟩ }
  let τ : RingTopology R := ⟨F.topology, F.isTopologicalRing⟩
  letI : TopologicalSpace R := τ.toTopologicalSpace
  letI : IsTopologicalRing R := τ.toIsTopologicalRing
  have hbasis : (𝓝 (0 : R)).HasBasis (fun _ : ℕ => True) (fun n => (U n : Set R)) := by
    refine ⟨fun s => ?_⟩
    rw [F.toAddGroupFilterBasis.nhds_zero_hasBasis.mem_iff]
    change (∃ t ∈ Set.range (fun n : ℕ => (U n : Set R)), t ⊆ s) ↔ _
    constructor
    · rintro ⟨_, ⟨n,rfl⟩, h⟩; exact ⟨n,trivial,h⟩
    · rintro ⟨n,_,h⟩; exact ⟨_,⟨n,rfl⟩,h⟩
  have hopen (n : ℕ) : IsOpen (U n : Set R) :=
    (U n).isOpen_of_mem_nhds (hbasis.mem_iff.mpr ⟨n,trivial,Subset.rfl⟩)
  let g : Padic p →+* K := f.comp PowerSeries.C
  have hgp (n : ℕ) : g (((p : Padic p)^n)⁻¹) = u^n := by simp [u, map_inv₀, inv_pow]
  refine ⟨τ, ?_, ?_, ?_⟩
  · apply (F.toAddGroupFilterBasis.t2Space_iff_sInter_subset rfl).mpr
    intro x hx
    change x = 0
    by_contra hn
    have hfx : f x ≠ 0 := fun h => hn (hf (h.trans (map_zero f).symm))
    obtain ⟨k,hk⟩ := hbound (f x)⁻¹
    have hy : x ∈ U (k+1) := mem_sInter.mp hx _ ⟨k+1,rfl⟩
    change u^(k+1) * f x ∈ A at hy
    apply hpinv
    have hh := A.mul_mem hk hy
    rwa [pow_succ, show (p : K)^k * (f x)⁻¹ * ((u^k * u) * f x) = u by
      calc
        _ = (u^k * (p : K)^k) * ((f x)⁻¹ * f x) * u := by ac_rfl
        _ = _ := by rw [hc, inv_mul_cancel₀ hfx, one_mul, one_mul]] at hh
  · apply continuous_of_tendsto_nhds_zero PowerSeries.C
    apply hbasis.tendsto_right_iff.mpr
    intro n _
    have hpp : (p : Padic p) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    filter_upwards [Metric.ball_mem_nhds (0 : Padic p) (norm_pos_iff.mpr hpp)] with x hx
    have hnorm : ‖((p : Padic p)^n)⁻¹ * x‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact (div_le_one (norm_pos_iff.mpr hpp)).mpr hx.le
    change u^n * g x ∈ A
    have hh := hint _ hnorm
    change g (_ * x) ∈ A at hh
    rwa [map_mul, hgp] at hh
  · let B := A.comap f
    let I : Ideal B := Ideal.span {(p : B)}
    have hU0 : (U 0 : Set R) = B := by ext x; simp [U,B]
    have hU (n : ℕ) : (Subtype.val : B → R) ⁻¹' (U n : Set R) = ((I ^ n : Ideal B) : Set B) := by
      ext x
      change (u^n * f x.val ∈ A) ↔ x ∈ I ^ n
      rw [show I ^ n = Ideal.span ({(p : B)^n} : Set B) from Ideal.span_singleton_pow _ _, Ideal.mem_span_singleton]
      constructor
      · intro hx
        let c := ((p : Padic p)^n)⁻¹
        have hy : PowerSeries.C c * x.val ∈ B := by
          change f (PowerSeries.C c * x.val) ∈ A
          rw [map_mul, show f (PowerSeries.C c) = u^n from hgp n]
          exact hx
        refine ⟨⟨_,hy⟩, Subtype.ext ?_⟩
        change x.val = (p : R)^n * (PowerSeries.C c * x.val)
        rw [← mul_assoc, ← map_natCast PowerSeries.C p, ← map_pow, ← map_mul,
          mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)), map_one, one_mul]
      · rintro ⟨y, hy⟩
        have hy' : x.val = (p : R)^n * y.val := congrArg Subtype.val hy
        rw [hy', map_mul, map_pow, map_natCast, ← mul_assoc, hc, one_mul]
        exact y.property
    refine ⟨B, I, hU0 ▸ hopen 0, Submodule.fg_span_singleton _, isAdic_iff.mpr ⟨?_,?_⟩⟩
    · intro n
      rw [← hU]
      exact (hopen n).preimage continuous_subtype_val
    · intro s hs
      obtain ⟨t,ht,hsub⟩ := (mem_nhds_subtype (B : Set R) (0 : B) s).mp hs
      obtain ⟨n,_,hn⟩ := hbasis.mem_iff.mp ht
      exact ⟨n, by rw [← hU]; exact (Set.preimage_mono hn).trans hsub⟩

lemma noRestricted (p : ℕ) [Fact (Nat.Prime p)] (τ : RingTopology (PowerSeries (Padic p))) :
    letI : TopologicalSpace (PowerSeries (Padic p)) := τ.toTopologicalSpace
    ¬ ∃ B : Subring (PowerSeries (Padic p)),
        IsOpen (B : Set (PowerSeries (Padic p))) ∧
          (∀ f : PowerSeries (Padic p), f ∈ B ↔
            (∀ n : ℕ, PowerSeries.coeff n f ∈ PadicInt.subring p) ∧
              PowerSeries.IsRestricted 1 f) ∧
          IsAdic (Ideal.span ({(p : B)} : Set B)) := by
  rintro ⟨B, ho, hm, ha⟩
  letI : TopologicalSpace (PowerSeries (Padic p)) := τ.toTopologicalSpace
  letI : IsTopologicalRing (PowerSeries (Padic p)) := τ.toIsTopologicalRing
  let f : PowerSeries (Padic p) := PowerSeries.mk fun _ => 1
  have hcont : Continuous fun a : PowerSeries (Padic p) => a * f := continuous_id.mul continuous_const
  have hpows : Tendsto (fun n : ℕ => ((p : B) ^ n)) atTop (𝓝 0) := by
    apply ha.hasBasis_nhds_zero.tendsto_right_iff.mpr
    intro n _
    filter_upwards [eventually_ge_atTop n] with k hk
    change (p : B)^k ∈ (Ideal.span ({(p : B)} : Set B))^n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact pow_dvd_pow _ hk
  have hpows' : Tendsto (fun n : ℕ => (p : PowerSeries (Padic p)) ^ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Subring.coe_pow, Subring.coe_natCast, Subring.coe_zero] using
      (continuous_subtype_val.tendsto (0 : B)).comp hpows
  have hlim : Tendsto (fun n : ℕ => (p : PowerSeries (Padic p)) ^ n * f) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (hcont.tendsto 0).comp hpows'
  obtain ⟨n, hn⟩ := (hlim.eventually (ho.mem_nhds B.zero_mem)).exists
  have hr := (hm _).mp hn |>.2
  have hcoeff (k : ℕ) : PowerSeries.coeff k ((p : PowerSeries (Padic p))^n * f) = (p : Padic p)^n := by
    rw [← map_natCast (PowerSeries.C : Padic p →+* PowerSeries (Padic p)) p, ← map_pow,
      PowerSeries.coeff_C_mul]
    simp [f]
  have ht : Tendsto (fun _ : ℕ => ‖(p : Padic p) ^ n‖) cofinite (𝓝 (0 : ℝ)) := by
    simpa only [one_pow, mul_one, hcoeff] using (PowerSeries.isRestricted_iff 1 _).mp hr
  have he := tendsto_nhds_unique ht tendsto_const_nhds
  exact (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) (norm_eq_zero.mp he.symm)

end OMA.HuberAux

theorem OMA.solution : type_of% @OMA.S_mo_436946.main := by
  intro p hp
  constructor
  · let R := PowerSeries (Padic p)
    let K := FractionRing R
    let f : R →+* K := algebraMap R K
    have hf : Function.Injective f := IsFractionRing.injective R K
    letI : Algebra (Padic p) K := (f.comp PowerSeries.C).toAlgebra
    letI : CharZero K := ⟨fun m n h => Nat.cast_injective (show (m : Padic p) = n from
      (algebraMap (Padic p) K).injective (by simpa only [map_natCast] using h))⟩
    obtain ⟨A, hpinv, hb, hi⟩ := OMA.HuberAux.boundedSubring p K
    exact OMA.HuberAux.makeTopology p f hf A (Nat.cast_ne_zero.mpr hp.out.ne_zero) hpinv hb hi
  · rintro ⟨τ, h⟩
    exact OMA.HuberAux.noRestricted p τ h