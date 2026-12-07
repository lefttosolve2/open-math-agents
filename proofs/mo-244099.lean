import OMAStatements.S_mo_244099

/-!
Quotients of Dedekind domains (mo-244099)

Proof by @hooplajoop. Thanks to @i-qedaudit for formalizing the statement and outline.
-/

namespace MO244099

open OMA.S_mo_244099
open scoped Classical

universe u





/-! Part 1: Cardinality & ring-equiv helpers -/

lemma cardinal_mk_of_equiv {α β : Type u} (e : α ≃ β) :
    Cardinal.mk α = Cardinal.mk β :=
  Cardinal.mk_congr e

lemma isPrincipalIdealRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsPrincipalIdealRing R] (e : R ≃+* S) : IsPrincipalIdealRing S := by
  refine ⟨fun I => ?_⟩
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (I.comap e.toRingHom)
  refine ⟨e a, ?_⟩
  ext y
  constructor
  · intro hy
    have hy' : e.symm y ∈ I.comap e.toRingHom := by
      change e (e.symm y) ∈ I; simpa using hy
    rw [ha, Ideal.mem_span_singleton] at hy'
    rcases hy' with ⟨r, hr⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨e r, ?_⟩
    have := congrArg e hr
    simpa [map_mul] using this
  · intro hy
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨r, rfl⟩
    have ha_mem : a ∈ I.comap e.toRingHom := by rw [ha]; exact Ideal.subset_span rfl
    exact I.mul_mem_right r ha_mem

lemma isPrincipalIdealRing_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [IsPrincipalIdealRing R] (f : R →+* S) (hf : Function.Surjective f) :
    IsPrincipalIdealRing S := by
  refine ⟨fun I => ?_⟩
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (I.comap f)
  refine ⟨f a, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ I.comap f := hy
    rw [ha, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    rw [Ideal.mem_span_singleton]
    exact ⟨f r, map_mul f a r⟩
  · intro hy
    rw [Ideal.mem_span_singleton] at hy
    rcases hy with ⟨r, rfl⟩
    have ha_mem : a ∈ I.comap f := by rw [ha]; exact Ideal.subset_span rfl
    exact I.mul_mem_right r ha_mem

lemma isPrincipalIdealRing_pi {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, CommRing (R i)] [∀ i, IsPrincipalIdealRing (R i)] :
    IsPrincipalIdealRing (∀ i, R i) := by
  classical
  refine ⟨fun I => ?_⟩
  let piProj : ∀ i, (∀ j, R j) →+* R i := fun i => Pi.evalRingHom R i
  have hgen : ∀ i, ∃ a : R i, I.map (piProj i) = Ideal.span {a} := fun i =>
    ⟨Submodule.IsPrincipal.generator (I.map (piProj i)),
      (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  choose g hg using hgen
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro hx
    rw [Ideal.mem_span_singleton]
    have hcoord : ∀ i, ∃ c : R i, x i = g i * c := by
      intro i
      have hxi : x i ∈ I.map (piProj i) := Ideal.mem_map_of_mem (piProj i) hx
      rw [hg i, Ideal.mem_span_singleton] at hxi
      exact hxi
    choose c hc using hcoord
    exact ⟨c, funext hc⟩
  · intro hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    have hg_mem : g ∈ I := by
      -- For each i, g i ∈ I.map (piProj i), so ∃ y_i ∈ I with y_i i = g i; multiply by e_i!
      have hex : ∀ i, ∃ y : ∀ j, R j, y ∈ I ∧ y i = g i := by
        intro i
        have hgi : g i ∈ I.map (piProj i) := by rw [hg i]; exact Ideal.subset_span rfl
        have hsurj : Function.Surjective (piProj i) := Function.surjective_eval i
        rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hgi
        exact hgi
      choose y hyI hy_eq using hex
      let e : ι → (∀ j, R j) := fun i j => if j = i then 1 else 0
      have hsum : g = ∑ i : ι, e i * y i := by
        ext j
        simp only [Finset.sum_apply, Pi.mul_apply, e]
        rw [Finset.sum_eq_single j]
        · simp [hy_eq j]
        · intro i _ hij; simp [Ne.symm hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum]
      exact I.sum_mem fun i _ => I.mul_mem_left (e i) (hyI i)
    exact I.mul_mem_right c hg_mem

lemma isMaximal_comap_iff_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (m : Ideal S) :
    (m.comap f).IsMaximal ↔ m.IsMaximal := by
  constructor
  · intro hm'
    rw [Ideal.isMaximal_iff] at hm' ⊢
    refine ⟨fun h1 => hm'.1 (by change f 1 ∈ m; rwa [map_one]), fun J y hmJ hym hyJ => ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    have h1 := hm'.2 (J.comap f) x (fun z hz => hmJ hz) hym hyJ
    change f 1 ∈ J at h1
    rwa [map_one] at h1
  · intro hm
    rw [Ideal.isMaximal_iff] at hm ⊢
    refine ⟨fun h1 => hm.1 (by change f 1 ∈ m at h1; rwa [map_one] at h1), fun J x hmJ hxm hxJ => ?_⟩
    have hm_le : m ≤ J.map f := by
      intro z hz
      obtain ⟨r, rfl⟩ := hf z
      exact Ideal.mem_map_of_mem f (hmJ hz)
    have h1 := hm.2 (J.map f) (f x) hm_le hxm (Ideal.mem_map_of_mem f hxJ)
    rw [Ideal.mem_map_iff_of_surjective f hf] at h1
    rcases h1 with ⟨u, huJ, hfu⟩
    have hsub : 1 - u ∈ m.comap f := by
      change f (1 - u) ∈ m
      rw [map_sub, map_one, hfu, sub_self]
      exact m.zero_mem
    simpa using J.add_mem (hmJ hsub) huJ

lemma isDedekindDomain_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] (e : R ≃+* S) : IsDedekindDomain S := by
  have hnt : Nontrivial S := e.symm.toRingHom.domain_nontrivial
  have hnozero : NoZeroDivisors S := ⟨fun {a b} hab => by
    have := congrArg e.symm hab
    rw [map_mul, map_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by simpa using congrArg e h)
    · exact Or.inr (by simpa using congrArg e h)⟩
  let _ : IsDomain S := NoZeroDivisors.to_isDomain S
  have hnoeth : IsNoetherianRing S := isNoetherianRing_of_surjective R S e.toRingHom e.surjective
  have hdim : Ring.DimensionLEOne S := by
    refine ⟨fun {P} hP0 hP => ?_⟩
    have hP' : (P.comap e.toRingHom).IsPrime := hP.comap e.toRingHom
    have hP0' : P.comap e.toRingHom ≠ ⊥ := by
      intro hbot
      apply hP0
      ext y
      constructor
      · intro hy
        have : e.symm y ∈ P.comap e.toRingHom := by change e (e.symm y) ∈ P; simpa using hy
        rw [hbot, Ideal.mem_bot] at this
        have := congrArg e this
        simpa using this
      · intro hy; rw [Ideal.mem_bot.mp hy]; exact P.zero_mem
    have hmax' : (P.comap e.toRingHom).IsMaximal := hP'.isMaximal hP0'
    exact (isMaximal_comap_iff_of_surjective e.toRingHom e.surjective P).mp hmax'
  have hint : IsIntegrallyClosed S := by
    rw [isIntegrallyClosed_iff (FractionRing S)]
    intro x hx
    let eF : FractionRing R ≃+* FractionRing S :=
      IsLocalization.ringEquivOfRingEquiv (FractionRing R) (FractionRing S)
        (M := nonZeroDivisors R) (T := nonZeroDivisors S) e (by
          ext s
          simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
          constructor
          · rintro ⟨r, hr, rfl⟩ h0; exact hr (e.injective (h0.trans (map_zero e).symm))
          · intro hs
            refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
            intro h0; exact hs (by simpa using congrArg e h0))
    have hx' : IsIntegral R (eF.symm x) := by
      rcases hx with ⟨p, hp_monic, hp_eval⟩
      refine ⟨p.map e.symm.toRingHom, hp_monic.map _, ?_⟩
      have hcomm : (algebraMap R (FractionRing R)).comp e.symm.toRingHom =
          eF.symm.toRingHom.comp (algebraMap S (FractionRing S)) := by
        ext s
        have h1 : eF (algebraMap R (FractionRing R) (e.symm s)) =
            algebraMap S (FractionRing S) (e (e.symm s)) :=
          IsLocalization.ringEquivOfRingEquiv_eq _ (e.symm s)
        simpa using congrArg eF.symm h1
      rw [Polynomial.eval₂_map, hcomm]
      change Polynomial.eval₂ (eF.symm.toRingHom.comp (algebraMap S (FractionRing S)))
        (eF.symm.toRingHom x) p = 0
      rw [← Polynomial.hom_eval₂, hp_eval, map_zero]
    obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp inferInstance hx'
    refine ⟨e r, ?_⟩
    have h1 : eF (algebraMap R (FractionRing R) r) = algebraMap S (FractionRing S) (e r) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ r
    rw [← h1, hr, eF.apply_symm_apply]
  exact { }

lemma compatibleResidueCardinals_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : CompatibleResidueCardinals R) : CompatibleResidueCardinals S := by
  intro m n hm hn
  let m' : Ideal R := m.comap e.toRingHom
  let n' : Ideal R := n.comap e.toRingHom
  have hm' : m'.IsMaximal := (isMaximal_comap_iff_of_surjective e.toRingHom e.surjective m).mpr hm
  have hn' : n'.IsMaximal := (isMaximal_comap_iff_of_surjective e.toRingHom e.surjective n).mpr hn
  let em : (R ⧸ m') ≃+* (S ⧸ m) :=
    Ideal.quotientEquiv m' m e (Ideal.map_comap_of_surjective e.toRingHom e.surjective m).symm
  let en : (R ⧸ n') ≃+* (S ⧸ n) :=
    Ideal.quotientEquiv n' n e (Ideal.map_comap_of_surjective e.toRingHom e.surjective n).symm
  rw [← Cardinal.mk_congr em.toEquiv, ← Cardinal.mk_congr en.toEquiv]
  exact h m' n' hm' hn'

/-! Part 2: Dedekind domain local quotients `D ⧸ P ^ n` and cardinal identity -/

lemma dedekind_prime_pow_lt_succ {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (k : ℕ) : P ^ (k + 1) < P ^ k := by
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) ?_
  intro heq
  have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hP0
  have hP1 : P = ⊤ := by
    have hmul : P ^ k * P = P ^ k * ⊤ := by rw [← pow_succ, heq, Ideal.mul_top]
    exact mul_left_cancel₀ hPk0 hmul
  exact hP.ne_top hP1

lemma dedekind_ideal_ge_prime_pow {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {n : ℕ} {K : Ideal D} (hK : P ^ n ≤ K) :
    ∃ m ≤ n, K = P ^ m := by
  have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hdvd : K ∣ P ^ n := Ideal.dvd_iff_le.mpr hK
  obtain ⟨m, hm, hassoc⟩ := (dvd_prime_pow hP_prime n).mp hdvd
  exact ⟨m, hm, associated_iff_eq.mp hassoc⟩

lemma dedekind_exists_uniformizer {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ π : D, π ∈ P ∧ π ∉ P ^ 2 := by
  have hlt : P ^ 2 < P := by simpa [pow_one] using dedekind_prime_pow_lt_succ hP hP0 1
  exact SetLike.exists_of_lt hlt

lemma dedekind_pow_mul_mem_pow_succ_iff {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {π : D} (hπP : π ∈ P) (hπ2 : π ∉ P ^ 2)
    (k : ℕ) (a : D) : a * π ^ k ∈ P ^ (k + 1) ↔ a ∈ P := by
  constructor
  · intro h
    by_contra haP
    have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
    have hπ_ne : π ≠ 0 := fun h0 => hπ2 (h0 ▸ (P ^ 2).zero_mem)
    have hspan_pi : Ideal.span {π} ≠ ⊥ := by
      intro hbot; exact hπ_ne (Ideal.span_singleton_eq_bot.mp hbot)
    have hP_dvd_pi : P ∣ Ideal.span {π} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπP))
    rcases hP_dvd_pi with ⟨Q, hQ⟩
    have hP_ndvd_Q : ¬ (P ∣ Q) := by
      intro hPQ
      apply hπ2
      rcases hPQ with ⟨R, rfl⟩
      have hle : Ideal.span {π} ≤ P ^ 2 := by
        rw [hQ, pow_two, ← mul_assoc]; exact Ideal.mul_le_left
      exact hle (Ideal.subset_span rfl)
    have hP_ndvd_a : ¬ (P ∣ Ideal.span {a}) := by
      intro hPa
      exact haP (Ideal.dvd_iff_le.mp hPa (Ideal.subset_span rfl))
    have h_dvd : P ^ (k + 1) ∣ Ideal.span {a} * (Ideal.span {π}) ^ k := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
      exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    rw [hQ, mul_pow, ← mul_assoc, mul_comm (Ideal.span {a}), mul_assoc, pow_succ'] at h_dvd
    have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hP0
    have hP_dvd_prod : P ∣ Ideal.span {a} * Q ^ k := by
      rcases h_dvd with ⟨R, hR⟩
      refine ⟨R, ?_⟩
      apply mul_left_cancel₀ hPk0
      calc P ^ k * (Ideal.span {a} * Q ^ k)
          = P * P ^ k * R := hR
        _ = P ^ k * (P * R) := by rw [mul_comm P (P ^ k), mul_assoc]
    rcases hP_prime.dvd_or_dvd hP_dvd_prod with h1 | h2
    · exact hP_ndvd_a h1
    · exact hP_ndvd_Q (hP_prime.dvd_of_dvd_pow h2)
  · intro ha
    have h1 : π ^ k ∈ P ^ k := Ideal.pow_mem_pow hπP k
    rw [pow_succ']
    exact Ideal.mul_mem_mul ha h1

lemma dedekind_quot_pow_isPrincipal {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (n : ℕ) :
    IsPrincipalIdealRing (D ⧸ P ^ n) := by
  obtain ⟨π, hπP, hπ2⟩ := dedekind_exists_uniformizer hP hP0
  refine ⟨fun J => ?_⟩
  let K : Ideal D := J.comap (Ideal.Quotient.mk (P ^ n))
  have hK_ge : P ^ n ≤ K := by
    intro x hx
    change Ideal.Quotient.mk (P ^ n) x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  obtain ⟨m, hmn, hKm⟩ := dedekind_ideal_ge_prime_pow hP hP0 hK_ge
  refine ⟨Ideal.Quotient.mk (P ^ n) (π ^ m), ?_⟩
  -- Show span {π^m} ⊔ P^n = P^m
  have hsup : Ideal.span {π ^ m} ⊔ P ^ n = P ^ m := by
    obtain ⟨k, hkn, hk_eq⟩ := dedekind_ideal_ge_prime_pow hP hP0 (le_sup_right : P ^ n ≤ Ideal.span {π ^ m} ⊔ P ^ n)
    have hle_m : Ideal.span {π ^ m} ⊔ P ^ n ≤ P ^ m :=
      sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow hπP m)))
        (Ideal.pow_le_pow_right hmn)
    rw [hk_eq] at hle_m
    have hmk : m ≤ k := by
      by_contra hlt
      push Not at hlt
      have h1 : P ^ m < P ^ k :=
        lt_of_le_of_lt (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt))
          (dedekind_prime_pow_lt_succ hP hP0 k)
      exact not_lt_of_ge hle_m h1
    have hkm : k ≤ m := by
      by_contra hlt
      push Not at hlt
      have hmem : π ^ m ∈ P ^ (m + 1) := by
        have h1 : π ^ m ∈ P ^ k := by
          rw [← hk_eq]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
        exact Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) h1
      have h1 : (1 : D) * π ^ m ∈ P ^ (m + 1) := by simpa using hmem
      have h1P : (1 : D) ∈ P := (dedekind_pow_mul_mem_pow_succ_iff hP hP0 hπP hπ2 m 1).mp h1
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
    rw [hk_eq, le_antisymm hkm hmk]
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  constructor
  · intro hx
    have haK : a ∈ K := hx
    rw [hKm, ← hsup, Submodule.mem_sup] at haK
    rcases haK with ⟨u, hu, v, hv, rfl⟩
    rw [Ideal.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero, map_mul]
    rw [Ideal.mem_span_singleton]
    exact ⟨Ideal.Quotient.mk (P ^ n) c, rfl⟩
  · intro hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨c, hc⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    have ha : a - π ^ m * r ∈ P ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc, sub_self]
    have hmem : a ∈ K := by
      rw [hKm]
      have h1 : π ^ m * r ∈ P ^ m := (P ^ m).mul_mem_right r (Ideal.pow_mem_pow hπP m)
      have h2 : a - π ^ m * r ∈ P ^ m := Ideal.pow_le_pow_right hmn ha
      simpa using (P ^ m).add_mem h2 h1
    exact hmem

lemma dedekind_quot_pow_isArtinian {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (n : ℕ) :
    IsArtinianRing (D ⧸ P ^ n) := by
  -- Every ideal of D ⧸ P^n is the image of P^m for some m ≤ n, so Ideal (D ⧸ P^n) is finite!
  have hfin : Finite (Ideal (D ⧸ P ^ n)) := by
    let f : Ideal (D ⧸ P ^ n) → Fin (n + 1) := fun J =>
      let K := J.comap (Ideal.Quotient.mk (P ^ n))
      have hK : P ^ n ≤ K := fun x hx => by
        change Ideal.Quotient.mk (P ^ n) x ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J.zero_mem
      ⟨(dedekind_ideal_ge_prime_pow hP hP0 hK).choose,
        Nat.lt_succ_of_le (dedekind_ideal_ge_prime_pow hP hP0 hK).choose_spec.1⟩
    apply Finite.of_injective f
    intro J1 J2 hfeq
    have hK1 : P ^ n ≤ J1.comap (Ideal.Quotient.mk (P ^ n)) := fun x hx => by
      change Ideal.Quotient.mk (P ^ n) x ∈ J1
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J1.zero_mem
    have hK2 : P ^ n ≤ J2.comap (Ideal.Quotient.mk (P ^ n)) := fun x hx => by
      change Ideal.Quotient.mk (P ^ n) x ∈ J2
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J2.zero_mem
    have hm_eq : (dedekind_ideal_ge_prime_pow hP hP0 hK1).choose =
        (dedekind_ideal_ge_prime_pow hP hP0 hK2).choose := congrArg Fin.val hfeq
    have hcomap : J1.comap (Ideal.Quotient.mk (P ^ n)) = J2.comap (Ideal.Quotient.mk (P ^ n)) := by
      rw [(dedekind_ideal_ge_prime_pow hP hP0 hK1).choose_spec.2,
          (dedekind_ideal_ge_prime_pow hP hP0 hK2).choose_spec.2, hm_eq]
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact SetLike.ext_iff.mp hcomap a
  rw [isArtinianRing_iff]
  exact ⟨Finite.wellFounded_of_trans_of_irrefl _⟩

lemma dedekind_quot_pow_card {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (n : ℕ) :
    Cardinal.mk (D ⧸ P ^ n) = Cardinal.mk (D ⧸ P) ^ n := by
  classical
  obtain ⟨π, hπP, hπ2⟩ := dedekind_exists_uniformizer hP hP0
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have hsub : Subsingleton (D ⧸ (1 : Ideal D)) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    let _ : Unique (D ⧸ (1 : Ideal D)) := uniqueOfSubsingleton 0
    simp
  | succ k ih =>
    -- Short exact sequence of types: (D ⧸ P ^ (k + 1)) ≃ (D ⧸ P ^ k) × (D ⧸ P)!
    let proj : (D ⧸ P ^ (k + 1)) → (D ⧸ P ^ k) :=
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k))
    have hproj_surj : Function.Surjective proj := Ideal.Quotient.factor_surjective _
    -- Pick a section s : (D ⧸ P ^ k) → D lifting Ideal.Quotient.mk (P ^ k)
    choose sec hsec using Ideal.Quotient.mk_surjective (I := P ^ k)
    -- Show P^k = span {π^k} ⊔ P^(k+1)
    have hsup : Ideal.span {π ^ k} ⊔ P ^ (k + 1) = P ^ k := by
      obtain ⟨m, hmk1, hm_eq⟩ := dedekind_ideal_ge_prime_pow hP hP0
        (le_sup_right : P ^ (k + 1) ≤ Ideal.span {π ^ k} ⊔ P ^ (k + 1))
      have hle : P ^ m ≤ P ^ k := by
        rw [← hm_eq]
        exact sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow hπP k)))
          (Ideal.pow_le_pow_right (Nat.le_succ k))
      have hkm : k ≤ m := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hle (lt_of_le_of_lt (Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt))
          (dedekind_prime_pow_lt_succ hP hP0 m))
      have hmk : m ≤ k := by
        by_contra hlt; push Not at hlt
        have h1 : (1 : D) * π ^ k ∈ P ^ (k + 1) := by
          rw [one_mul]
          have hmem : π ^ k ∈ P ^ m := by rw [← hm_eq]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
          exact Ideal.pow_le_pow_right (Nat.succ_le_of_lt hlt) hmem
        have h1P := (dedekind_pow_mul_mem_pow_succ_iff hP hP0 hπP hπ2 k 1).mp h1
        exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
      rw [hm_eq, le_antisymm hmk hkm]
    -- Build bijection (D ⧸ P ^ k) × (D ⧸ P) ≃ (D ⧸ P ^ (k + 1))
    let f : (D ⧸ P ^ k) × (D ⧸ P) → (D ⧸ P ^ (k + 1)) := fun p =>
      Ideal.Quotient.mk (P ^ (k + 1)) (sec p.1) +
        Quotient.liftOn' p.2 (fun a => Ideal.Quotient.mk (P ^ (k + 1)) (a * π ^ k)) (by
          intro a b hab
          have habP : a - b ∈ P := Ideal.Quotient.eq.mp (Quotient.sound hab)
          rw [Ideal.Quotient.eq]
          have : a * π ^ k - b * π ^ k = (a - b) * π ^ k := by ring
          rw [this]
          exact (dedekind_pow_mul_mem_pow_succ_iff hP hP0 hπP hπ2 k (a - b)).mpr habP)
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨q1, r1⟩ ⟨q2, r2⟩ heq
        obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective r1
        obtain ⟨a2, rfl⟩ := Ideal.Quotient.mk_surjective r2
        have hproj_eq : proj (f (q1, Ideal.Quotient.mk P a1)) = proj (f (q2, Ideal.Quotient.mk P a2)) :=
          congrArg proj heq
        have hproj_val : ∀ (q : D ⧸ P ^ k) (a : D),
            proj (f (q, Ideal.Quotient.mk P a)) = q := by
          intro q a
          change Ideal.Quotient.factor _ (Ideal.Quotient.mk (P ^ (k + 1)) (sec q) +
            Ideal.Quotient.mk (P ^ (k + 1)) (a * π ^ k)) = q
          rw [← map_add, Ideal.Quotient.factor_mk, map_add, hsec q,
            Ideal.Quotient.eq_zero_iff_mem.mpr ((P ^ k).mul_mem_left a (Ideal.pow_mem_pow hπP k)),
            add_zero]
        rw [hproj_val, hproj_val] at hproj_eq
        subst hproj_eq
        have hsub : Ideal.Quotient.mk (P ^ (k + 1)) (a1 * π ^ k) =
            Ideal.Quotient.mk (P ^ (k + 1)) (a2 * π ^ k) := add_left_cancel heq
        rw [Ideal.Quotient.eq] at hsub
        have hsub' : (a1 - a2) * π ^ k ∈ P ^ (k + 1) := by simpa [sub_mul] using hsub
        have ha12 : a1 - a2 ∈ P := (dedekind_pow_mul_mem_pow_succ_iff hP hP0 hπP hπ2 k (a1 - a2)).mp hsub'
        exact Prod.ext rfl (Ideal.Quotient.eq.mpr ha12)
      · intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        let q : D ⧸ P ^ k := Ideal.Quotient.mk (P ^ k) x
        have hdiff : x - sec q ∈ P ^ k := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hsec q]; exact sub_self _
        rw [← hsup, Submodule.mem_sup] at hdiff
        rcases hdiff with ⟨u, hu, v, hv, huv⟩
        rw [Ideal.mem_span_singleton] at hu
        rcases hu with ⟨a, rfl⟩
        refine ⟨(q, Ideal.Quotient.mk P a), ?_⟩
        change Ideal.Quotient.mk (P ^ (k + 1)) (sec q) +
          Ideal.Quotient.mk (P ^ (k + 1)) (a * π ^ k) = Ideal.Quotient.mk (P ^ (k + 1)) x
        rw [← map_add, Ideal.Quotient.eq]
        have heq : sec q + a * π ^ k - x = -v := by
          have : π ^ k * a = a * π ^ k := mul_comm _ _
          rw [this] at huv
          linear_combination huv
        rw [heq]
        exact (P ^ (k + 1)).neg_mem hv
    have heq := Cardinal.mk_congr (Equiv.ofBijective f hf_bij).symm
    rw [heq, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, ih, pow_succ]

lemma dedekind_iInf_pow_eq_bot {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    (⨅ n : ℕ, P ^ n) = ⊥ := by
  ext x
  simp only [Ideal.mem_iInf, Ideal.mem_bot]
  constructor
  · intro hx
    by_contra hx0
    have hP_prime : Prime P := Ideal.prime_of_isPrime hP0 hP
    have hspan0 : Ideal.span {x} ≠ ⊥ := fun h => hx0 (Ideal.span_singleton_eq_bot.mp h)
    let m : ℕ := (UniqueFactorizationMonoid.factors (Ideal.span {x})).count P
    have h_dvd : P ^ (m + 1) ∣ Ideal.span {x} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hx (m + 1))))
    have hcnt : m + 1 ≤ (UniqueFactorizationMonoid.factors (Ideal.span {x})).count P := by
      rcases h_dvd with ⟨Q, hQ⟩
      have hQ0 : Q ≠ ⊥ := fun h0 => hspan0 (by rw [hQ, h0, Ideal.mul_bot])
      have hfac := UniqueFactorizationMonoid.factors_mul (pow_ne_zero (m + 1) hP0) hQ0
      have hfac_pow : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (P ^ (m + 1)))
          (Multiset.replicate (m + 1) P) := by
        have h1' : (Multiset.replicate (m + 1) P).prod = P ^ (m + 1) := by
          rw [Multiset.prod_replicate]
        exact UniqueFactorizationMonoid.factors_unique
          (fun q hq => UniqueFactorizationMonoid.irreducible_of_factor _ hq)
          (fun q hq => by rw [Multiset.eq_of_mem_replicate hq]; exact hP_prime.irreducible)
          ((UniqueFactorizationMonoid.factors_prod (pow_ne_zero (m + 1) hP0)).trans
            (by rw [h1']; exact Associated.refl _))
      have rel_eq : ∀ {s t : Multiset (Ideal D)}, Multiset.Rel Associated s t → s = t := by
        intro s t hst
        induction hst with
        | zero => rfl
        | cons hab _ ih => rw [associated_iff_eq.mp hab, ih]
      have hrel : UniqueFactorizationMonoid.factors (Ideal.span {x}) =
          Multiset.replicate (m + 1) P + UniqueFactorizationMonoid.factors Q := by
        rw [hQ, rel_eq hfac, rel_eq hfac_pow]
      rw [hrel, Multiset.count_add, Multiset.count_replicate_self]
      omega
    omega
  · rintro rfl n; exact (P ^ n).zero_mem

lemma dedekind_residue_card_pow_aleph0 {D : Type u} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} (hP : P.IsMaximal) (hP0 : P ≠ ⊥) :
    Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0 = Cardinal.mk D ^ Cardinal.aleph0 := by
  apply le_antisymm
  · exact Cardinal.power_le_power_right (Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective)
  · -- Inject D into ∏ n : ℕ, (D ⧸ P ^ n) via Krull intersection!
    let φ : D → ∀ n : ℕ, D ⧸ P ^ n := fun x n => Ideal.Quotient.mk (P ^ n) x
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have hsub : x - y ∈ ⨅ n : ℕ, P ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        exact Ideal.Quotient.eq.mp (congrFun hxy n)
      rw [dedekind_iInf_pow_eq_bot hP.isPrime hP0, Ideal.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    have hD_le : Cardinal.mk D ≤ Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0 := by
      have h1 : Cardinal.mk D ≤ Cardinal.mk (∀ n : ℕ, D ⧸ P ^ n) := Cardinal.mk_le_of_injective hφ_inj
      have h2 : Cardinal.mk (∀ n : ℕ, D ⧸ P ^ n) =
          Cardinal.prod (fun n : ℕ => Cardinal.mk (D ⧸ P ^ n)) := by
        rw [Cardinal.mk_pi]
      have h3 : Cardinal.prod (fun n : ℕ => Cardinal.mk (D ⧸ P ^ n)) ≤
          Cardinal.prod (fun _ : ℕ => Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0) := by
        apply Cardinal.prod_le_prod
        intro n
        rw [dedekind_quot_pow_card hP.isPrime hP0 n]
        have hnz : Cardinal.mk (D ⧸ P) ≠ 0 := by
          have : Nontrivial (D ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
          exact Cardinal.mk_ne_zero (D ⧸ P)
        have hnat : (n : Cardinal.{u}) ≤ Cardinal.aleph0 := le_of_lt Cardinal.natCast_lt_aleph0
        simpa [Cardinal.power_natCast] using Cardinal.power_le_power_left hnz hnat
      have h4 : Cardinal.prod (fun _ : ℕ => Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0) =
          Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0 := by
        rw [Cardinal.prod_const]
        simp only [Cardinal.lift_uzero, Cardinal.mk_denumerable, Cardinal.lift_aleph0,
          ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
      exact h1.trans (h2.le.trans (h3.trans h4.le))
    calc Cardinal.mk D ^ Cardinal.aleph0
        ≤ (Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0) ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right hD_le
      _ = Cardinal.mk (D ⧸ P) ^ (Cardinal.aleph0 * Cardinal.aleph0) := Cardinal.power_mul.symm
      _ = Cardinal.mk (D ⧸ P) ^ Cardinal.aleph0 := by rw [Cardinal.aleph0_mul_aleph0]

/-! Part 3: Forward direction of `mo-244099` -/

lemma forward_direction (R : Type u) [CommRing R] (h : IsQuotientOfDedekindDomain R) :
    IsDedekindDomain R ∨ (IsArtinianRing R ∧ IsPrincipalIdealRing R ∧ CompatibleResidueCardinals R) := by
  rcases h with ⟨D, _, _, I, ⟨e⟩⟩
  by_cases hI0 : I = ⊥
  · left
    let e' : D ≃+* R := ((RingEquiv.quotientBot D).symm.trans (Ideal.quotEquivOfEq hI0.symm)).trans e
    exact isDedekindDomain_of_ringEquiv e'
  · right
    by_cases hI1 : I = ⊤
    · have hsubQ : Subsingleton (D ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hI1
      have hsubR : Subsingleton R := e.symm.injective.subsingleton
      refine ⟨Ring.isArtinian_of_zero_eq_one (Subsingleton.elim 0 1), ?_, ?_⟩
      · refine ⟨fun J => ⟨0, ?_⟩⟩
        ext x; simp [Subsingleton.elim x 0]
      · intro m _ hm
        exact absurd (Ideal.eq_top_of_isUnit_mem m (by rw [Subsingleton.elim (1 : R) 0]; exact m.zero_mem)
          isUnit_one) hm.ne_top
    · -- ⊥ < I < ⊤: CRT decomposition into finite product of D ⧸ P ^ k
      let eCRT := IsDedekindDomain.quotientEquivPiFactors hI0
      let eAll := e.symm.trans eCRT
      have hArt_factor : ∀ P : (UniqueFactorizationMonoid.factors I).toFinset,
          IsArtinianRing (D ⧸ (P : Ideal D) ^ (UniqueFactorizationMonoid.factors I).count (P : Ideal D)) := by
        intro P
        have hP_prime : Prime (P : Ideal D) :=
          UniqueFactorizationMonoid.prime_of_factor _ (Multiset.mem_toFinset.mp P.prop)
        exact dedekind_quot_pow_isArtinian (Ideal.isPrime_of_prime hP_prime) hP_prime.ne_zero _
      have hPIR_factor : ∀ P : (UniqueFactorizationMonoid.factors I).toFinset,
          IsPrincipalIdealRing (D ⧸ (P : Ideal D) ^ (UniqueFactorizationMonoid.factors I).count (P : Ideal D)) := by
        intro P
        have hP_prime : Prime (P : Ideal D) :=
          UniqueFactorizationMonoid.prime_of_factor _ (Multiset.mem_toFinset.mp P.prop)
        exact dedekind_quot_pow_isPrincipal (Ideal.isPrime_of_prime hP_prime) hP_prime.ne_zero _
      have hArt : IsArtinianRing R := RingEquiv.isArtinianRing eAll.symm
      have hPIR : IsPrincipalIdealRing R := isPrincipalIdealRing_of_ringEquiv eAll.symm
      have hComp : CompatibleResidueCardinals R := by
        apply compatibleResidueCardinals_of_ringEquiv e
        intro m1 m2 hm1 hm2
        let P1 : Ideal D := m1.comap (Ideal.Quotient.mk I)
        let P2 : Ideal D := m2.comap (Ideal.Quotient.mk I)
        have hP1_max : P1.IsMaximal :=
          (isMaximal_comap_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective m1).mpr hm1
        have hP2_max : P2.IsMaximal :=
          (isMaximal_comap_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective m2).mpr hm2
        have hP1_ge : I ≤ P1 := fun x hx => by
          change Ideal.Quotient.mk I x ∈ m1
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact m1.zero_mem
        have hP2_ge : I ≤ P2 := fun x hx => by
          change Ideal.Quotient.mk I x ∈ m2
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact m2.zero_mem
        have hP1_0 : P1 ≠ ⊥ := fun h0 => hI0 (le_bot_iff.mp (h0 ▸ hP1_ge))
        have hP2_0 : P2 ≠ ⊥ := fun h0 => hI0 (le_bot_iff.mp (h0 ▸ hP2_ge))
        let e1 : (D ⧸ P1) ≃+* ((D ⧸ I) ⧸ m1) :=
          (DoubleQuot.quotQuotEquivQuotOfLE hP1_ge).symm.trans
            (Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective m1))
        let e2 : (D ⧸ P2) ≃+* ((D ⧸ I) ⧸ m2) :=
          (DoubleQuot.quotQuotEquivQuotOfLE hP2_ge).symm.trans
            (Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective m2))
        rw [← Cardinal.mk_congr e1.toEquiv, ← Cardinal.mk_congr e2.toEquiv,
          dedekind_residue_card_pow_aleph0 hP1_max hP1_0,
          dedekind_residue_card_pow_aleph0 hP2_max hP2_0]
      exact ⟨hArt, hPIR, hComp⟩

/-! Part 4: CRT decomposition of a nontrivial Artinian PIR into local Artinian PIRs -/

/-- Structure packaging a nontrivial local Artinian PIR. -/
structure LocalArtinianPIR (A : Type u) [CommRing A] : Prop where
  nontrivial : Nontrivial A
  isLocal : IsLocalRing A
  isPIR : IsPrincipalIdealRing A
  exists_unif : ∃ (π : A) (e : ℕ), 1 ≤ e ∧
    IsLocalRing.maximalIdeal A = Ideal.span {π} ∧
    π ^ e = 0 ∧ π ^ (e - 1) ≠ 0

lemma localArtinianPIR_card {A : Type u} [CommRing A] [IsLocalRing A]
    {π : A} {e : ℕ} (he : 1 ≤ e) (hM : IsLocalRing.maximalIdeal A = Ideal.span {π})
    (hpe : π ^ e = 0) (hpe1 : π ^ (e - 1) ≠ 0) :
    Cardinal.mk A = Cardinal.mk (A ⧸ IsLocalRing.maximalIdeal A) ^ e := by
  classical
  let M := IsLocalRing.maximalIdeal A
  have hM' : M = Ideal.span {π} := hM
  -- Show ∀ k < e, ∀ a : A, a * π ^ k ∈ M ^ (k + 1) ↔ a ∈ M
  have hmul_iff : ∀ k, k < e → ∀ a : A, a * π ^ k ∈ M ^ (k + 1) ↔ a ∈ M := by
    intro k hk a
    have hMk : M ^ (k + 1) = Ideal.span {π ^ (k + 1)} := by rw [hM', Ideal.span_singleton_pow]
    rw [hMk, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      by_contra haM
      have hau : IsUnit a := not_not.mp ((IsLocalRing.mem_maximalIdeal a).not.mp haM)
      obtain ⟨u, rfl⟩ := hau
      have h1 : π ^ k = π ^ (k + 1) * (c * (u⁻¹ : Aˣ)) := by
        have := congrArg (· * ((u⁻¹ : Aˣ) : A)) hc
        calc π ^ k = π ^ k * (u * ((u⁻¹ : Aˣ) : A)) := by simp
          _ = (u : A) * π ^ k * ((u⁻¹ : Aˣ) : A) := by ring
          _ = π ^ (k + 1) * c * ((u⁻¹ : Aˣ) : A) := this
          _ = π ^ (k + 1) * (c * ((u⁻¹ : Aˣ) : A)) := by ring
      have h2 : π ^ (e - 1) = π ^ e * (c * ((u⁻¹ : Aˣ) : A)) := by
        have h3 := congrArg (· * π ^ (e - 1 - k)) h1
        have he1 : k + (e - 1 - k) = e - 1 := by omega
        have he2 : k + 1 + (e - 1 - k) = e := by omega
        calc π ^ (e - 1) = π ^ k * π ^ (e - 1 - k) := by rw [← pow_add, he1]
          _ = π ^ (k + 1) * (c * ((u⁻¹ : Aˣ) : A)) * π ^ (e - 1 - k) := h3
          _ = (π ^ (k + 1) * π ^ (e - 1 - k)) * (c * ((u⁻¹ : Aˣ) : A)) := by ring
          _ = π ^ e * (c * ((u⁻¹ : Aˣ) : A)) := by rw [← pow_add, he2]
      rw [hpe, zero_mul] at h2
      exact hpe1 h2
    · intro haM
      rw [hM', Ideal.mem_span_singleton] at haM
      rcases haM with ⟨c, rfl⟩
      exact ⟨c, by rw [pow_succ']; ring⟩
  have hcard_n : ∀ n, n ≤ e → Cardinal.mk (A ⧸ M ^ n) = Cardinal.mk (A ⧸ M) ^ n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [pow_zero, pow_zero]
      have : Subsingleton (A ⧸ (1 : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
      let _ : Unique (A ⧸ (1 : Ideal A)) := uniqueOfSubsingleton 0
      simp
    | succ k ih =>
      intro hke
      have hk : k < e := Nat.lt_of_succ_le hke
      choose sec hsec using Ideal.Quotient.mk_surjective (I := M ^ k)
      let f : (A ⧸ M ^ k) × (A ⧸ M) → (A ⧸ M ^ (k + 1)) := fun p =>
        Ideal.Quotient.mk (M ^ (k + 1)) (sec p.1) +
          Quotient.liftOn' p.2 (fun a => Ideal.Quotient.mk (M ^ (k + 1)) (a * π ^ k)) (by
            intro a b hab
            have habM : a - b ∈ M := Ideal.Quotient.eq.mp (Quotient.sound hab)
            rw [Ideal.Quotient.eq]
            have : a * π ^ k - b * π ^ k = (a - b) * π ^ k := by ring
            rw [this]
            exact (hmul_iff k hk (a - b)).mpr habM)
      have hf_bij : Function.Bijective f := by
        constructor
        · rintro ⟨q1, r1⟩ ⟨q2, r2⟩ heq
          obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective r1
          obtain ⟨a2, rfl⟩ := Ideal.Quotient.mk_surjective r2
          let proj : (A ⧸ M ^ (k + 1)) →+* (A ⧸ M ^ k) :=
            Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := M) (Nat.le_succ k))
          have hproj_val : ∀ (q : A ⧸ M ^ k) (a : A),
              proj (f (q, Ideal.Quotient.mk M a)) = q := by
            intro q a
            change Ideal.Quotient.factor _ (Ideal.Quotient.mk (M ^ (k + 1)) (sec q) +
              Ideal.Quotient.mk (M ^ (k + 1)) (a * π ^ k)) = q
            have hπM : π ∈ M := by rw [hM']; exact Ideal.subset_span rfl
            rw [← map_add, Ideal.Quotient.factor_mk, map_add, hsec q,
              Ideal.Quotient.eq_zero_iff_mem.mpr ((M ^ k).mul_mem_left a (Ideal.pow_mem_pow hπM k)),
              add_zero]
          have hq : q1 = q2 := by
            have := congrArg proj heq
            rwa [hproj_val, hproj_val] at this
          subst hq
          have hsub : Ideal.Quotient.mk (M ^ (k + 1)) (a1 * π ^ k) =
              Ideal.Quotient.mk (M ^ (k + 1)) (a2 * π ^ k) := add_left_cancel heq
          rw [Ideal.Quotient.eq] at hsub
          have hsub' : (a1 - a2) * π ^ k ∈ M ^ (k + 1) := by simpa [sub_mul] using hsub
          exact Prod.ext rfl (Ideal.Quotient.eq.mpr ((hmul_iff k hk (a1 - a2)).mp hsub'))
        · intro z
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
          let q : A ⧸ M ^ k := Ideal.Quotient.mk (M ^ k) x
          have hdiff : x - sec q ∈ M ^ k := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hsec q]; exact sub_self _
          rw [hM', Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
          rcases hdiff with ⟨a, ha⟩
          refine ⟨(q, Ideal.Quotient.mk M a), ?_⟩
          change Ideal.Quotient.mk (M ^ (k + 1)) (sec q) +
            Ideal.Quotient.mk (M ^ (k + 1)) (a * π ^ k) = Ideal.Quotient.mk (M ^ (k + 1)) x
          rw [← map_add, Ideal.Quotient.eq]
          have : sec q + a * π ^ k - x = 0 := by linear_combination -ha
          rw [this]; exact (M ^ (k + 1)).zero_mem
      rw [Cardinal.mk_congr (Equiv.ofBijective f hf_bij).symm, Cardinal.mk_prod,
        Cardinal.lift_id, Cardinal.lift_id, ih (le_of_lt hk), pow_succ]
  have hMe : M ^ e = ⊥ := by rw [hM', Ideal.span_singleton_pow, hpe, Ideal.span_singleton_eq_bot]
  have e0 : A ≃+* (A ⧸ M ^ e) := (RingEquiv.quotientBot A).symm.trans (Ideal.quotEquivOfEq hMe.symm)
  rw [Cardinal.mk_congr e0.toEquiv, hcard_n e le_rfl]

lemma ideal_finset_inf_eq_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → Ideal R) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) :
    s.inf f = ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha, ih (fun i hi j hj hij =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
    have hcop_prod : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    apply le_antisymm
    · intro x hx
      have hsup : f a ⊔ (∏ i ∈ s, f i) = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop_prod
      have h1mem : (1 : R) ∈ f a ⊔ (∏ i ∈ s, f i) := by rw [hsup]; exact Submodule.mem_top
      rw [Submodule.mem_sup] at h1mem
      rcases h1mem with ⟨u, hu, v, hv, huv⟩
      have h1 : x = x * u + x * v := by
        have := congrArg (x * ·) huv
        simpa [mul_add] using this.symm
      rw [h1]
      have hxu : x * u ∈ f a * ∏ i ∈ s, f i := by
        rw [mul_comm x u]; exact Ideal.mul_mem_mul hu hx.2
      exact Ideal.add_mem _ hxu (Ideal.mul_mem_mul hx.1 hv)
    · exact le_inf Ideal.mul_le_left Ideal.mul_le_right

lemma artinian_pir_decomp (R : Type u) [CommRing R] [Nontrivial R]
    [IsArtinianRing R] [IsPrincipalIdealRing R] :
    ∃ (r : ℕ) (_ : 1 ≤ r) (m : Fin r → Ideal R) (N : ℕ),
      (∀ i, (m i).IsMaximal) ∧
      1 ≤ N ∧
      (∀ i, LocalArtinianPIR (R ⧸ (m i) ^ N)) ∧
      Nonempty (R ≃+* ∀ i, R ⧸ (m i) ^ N) ∧
      (∀ (i : Fin r) (hloc : IsLocalRing (R ⧸ (m i) ^ N)),
        Nonempty (((R ⧸ (m i) ^ N) ⧸ @IsLocalRing.maximalIdeal (R ⧸ (m i) ^ N) _ hloc) ≃+* (R ⧸ m i))) := by
  classical
  have hfin : {m : Ideal R | m.IsMaximal}.Finite := IsArtinianRing.setOfPred_isMaximal_finite R
  let _ : Fintype {m : Ideal R // m.IsMaximal} := hfin.fintype
  let r := Fintype.card {m : Ideal R // m.IsMaximal}
  have hr : 1 ≤ r := by
    obtain ⟨m0, hm0⟩ := Ideal.exists_maximal R
    exact Fintype.card_pos_iff.mpr ⟨⟨m0, hm0⟩⟩
  let eqv : Fin r ≃ {m : Ideal R // m.IsMaximal} := (Fintype.equivFin _).symm
  let m : Fin r → Ideal R := fun i => (eqv i).1
  have hm_max : ∀ i, (m i).IsMaximal := fun i => (eqv i).2
  have hm_inj : Function.Injective m := fun i j h => eqv.injective (Subtype.ext h)
  obtain ⟨N0, hN0⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right N0 1
  have hjac_eq : Ideal.jacobson (⊥ : Ideal R) = ⨅ i : Fin r, m i := by
    rw [Ideal.jacobson]
    apply le_antisymm
    · refine le_iInf fun i => sInf_le ⟨bot_le, hm_max i⟩
    · refine le_sInf fun J ⟨_, hJmax⟩ => ?_
      let i : Fin r := eqv.symm ⟨J, hJmax⟩
      have hi : m i = J := by simp [m, i]
      exact hi ▸ iInf_le m i
  have hcop : Pairwise fun i j : Fin r => IsCoprime (m i) (m j) := fun i j hij =>
    Ideal.isCoprime_iff_sup_eq.mpr ((hm_max i).coprime_of_ne (hm_max j) (fun h => hij (hm_inj h)))
  have hcop_pow : Pairwise fun i j : Fin r => IsCoprime ((m i) ^ N) ((m j) ^ N) := fun i j hij =>
    (hcop hij).pow
  have hiInf_eq_prod : (⨅ i : Fin r, m i) = ∏ i : Fin r, m i := by
    rw [← Finset.inf_univ_eq_iInf]
    exact ideal_finset_inf_eq_prod Finset.univ m (fun i _ j _ hij => hcop hij)
  have hiInf_pow_eq_bot : (⨅ i : Fin r, (m i) ^ N) = ⊥ := by
    have h1 : (⨅ i : Fin r, (m i) ^ N) = ∏ i : Fin r, (m i) ^ N := by
      rw [← Finset.inf_univ_eq_iInf]
      exact ideal_finset_inf_eq_prod Finset.univ (fun i => (m i) ^ N) (fun i _ j _ hij => hcop_pow hij)
    rw [h1, Finset.prod_pow, ← hiInf_eq_prod, ← hjac_eq]
    have hle : Ideal.jacobson (⊥ : Ideal R) ^ N ≤ Ideal.jacobson (⊥ : Ideal R) ^ N0 :=
      Ideal.pow_le_pow_right (le_max_left N0 1)
    rw [hN0] at hle
    exact le_bot_iff.mp hle
  let eCRT : R ≃+* ∀ i : Fin r, R ⧸ (m i) ^ N :=
    ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hiInf_pow_eq_bot.symm)).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun i => (m i) ^ N) hcop_pow)
  have hlocal : ∀ i : Fin r, LocalArtinianPIR (R ⧸ (m i) ^ N) := by
    intro i
    have hne_top : (m i) ^ N ≠ ⊤ := by
      intro htop
      have hle : (m i) ^ N ≤ m i := Ideal.pow_le_self (by omega)
      rw [htop] at hle
      exact (hm_max i).ne_top (top_le_iff.mp hle)
    have hnt : Nontrivial (R ⧸ (m i) ^ N) := Ideal.Quotient.nontrivial_iff.mpr hne_top
    have hpir : IsPrincipalIdealRing (R ⧸ (m i) ^ N) :=
      isPrincipalIdealRing_of_surjective (Ideal.Quotient.mk ((m i) ^ N)) Ideal.Quotient.mk_surjective
    let M : Ideal (R ⧸ (m i) ^ N) := (m i).map (Ideal.Quotient.mk ((m i) ^ N))
    have hM_max : M.IsMaximal := by
      rw [← isMaximal_comap_iff_of_surjective (Ideal.Quotient.mk ((m i) ^ N)) Ideal.Quotient.mk_surjective M]
      have hcomap : M.comap (Ideal.Quotient.mk ((m i) ^ N)) = m i := by
        ext x
        simp only [Ideal.mem_comap, M, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hsub : y - x ∈ (m i) ^ N := Ideal.Quotient.eq.mp hyx
          have hsub' : y - x ∈ m i := Ideal.pow_le_self (by omega) hsub
          simpa using (m i).sub_mem hy hsub'
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [hcomap]; exact hm_max i
    have huniq_max : ∀ J : Ideal (R ⧸ (m i) ^ N), J.IsMaximal → J = M := by
      intro J hJ
      have hJc_max : (J.comap (Ideal.Quotient.mk ((m i) ^ N))).IsMaximal :=
        (isMaximal_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective J).mpr hJ
      have hpow_le : (m i) ^ N ≤ J.comap (Ideal.Quotient.mk ((m i) ^ N)) := fun x hx => by
        change Ideal.Quotient.mk ((m i) ^ N) x ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact J.zero_mem
      have hm_le : m i ≤ J.comap (Ideal.Quotient.mk ((m i) ^ N)) :=
        hJc_max.isPrime.le_of_pow_le hpow_le
      have hJc_eq : J.comap (Ideal.Quotient.mk ((m i) ^ N)) = m i :=
        ((hm_max i).eq_of_le hJc_max.ne_top hm_le).symm
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change a ∈ J.comap (Ideal.Quotient.mk ((m i) ^ N)) ↔ _
      rw [hJc_eq]
      simp only [M, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · intro ha; exact ⟨a, ha, rfl⟩
      · rintro ⟨y, hy, hya⟩
        have hsub : y - a ∈ m i := Ideal.pow_le_self (by omega) (Ideal.Quotient.eq.mp hya)
        simpa using (m i).sub_mem hy hsub
    have hloc : IsLocalRing (R ⧸ (m i) ^ N) :=
      IsLocalRing.of_unique_max_ideal ⟨M, hM_max, huniq_max⟩
    have hM_eq : @IsLocalRing.maximalIdeal (R ⧸ (m i) ^ N) _ hloc = M :=
      huniq_max _ (@IsLocalRing.maximalIdeal.isMaximal (R ⧸ (m i) ^ N) _ hloc)
    obtain ⟨π, hπ_gen⟩ := hpir.principal M
    have hπ_nil : π ^ N = 0 := by
      have hπM : π ∈ M := by rw [hπ_gen]; exact Ideal.subset_span rfl
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hπM
      rcases hπM with ⟨p0, hp0, rfl⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hp0 N
    let e : ℕ := Nat.find (⟨N, hπ_nil⟩ : ∃ k, π ^ k = 0)
    have hpe : π ^ e = 0 := Nat.find_spec (⟨N, hπ_nil⟩ : ∃ k, π ^ k = 0)
    have he1 : 1 ≤ e := by
      by_contra h0; push Not at h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at hpe
      exact one_ne_zero hpe
    have hpe1 : π ^ (e - 1) ≠ 0 := Nat.find_min (⟨N, hπ_nil⟩ : ∃ k, π ^ k = 0) (by omega)
    exact ⟨hnt, hloc, hpir, π, e, he1, hM_eq.trans hπ_gen, hpe, hpe1⟩
  refine ⟨r, hr, m, N, hm_max, hN1, hlocal, ⟨eCRT⟩, ?_⟩
  intro i hloc
  let M : Ideal (R ⧸ (m i) ^ N) := @IsLocalRing.maximalIdeal (R ⧸ (m i) ^ N) _ hloc
  have hM_max : M.IsMaximal := @IsLocalRing.maximalIdeal.isMaximal (R ⧸ (m i) ^ N) _ hloc
  have hMc_max : (M.comap (Ideal.Quotient.mk ((m i) ^ N))).IsMaximal :=
    (isMaximal_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective M).mpr hM_max
  have hpow_le : (m i) ^ N ≤ M.comap (Ideal.Quotient.mk ((m i) ^ N)) := fun x hx => by
    change Ideal.Quotient.mk ((m i) ^ N) x ∈ M
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact M.zero_mem
  have hMc_eq : M.comap (Ideal.Quotient.mk ((m i) ^ N)) = m i :=
    ((hm_max i).eq_of_le hMc_max.ne_top (hMc_max.isPrime.le_of_pow_le hpow_le)).symm
  have hmap_eq : (m i).map (Ideal.Quotient.mk ((m i) ^ N)) = M := by
    have h1 := Ideal.map_comap_of_surjective (Ideal.Quotient.mk ((m i) ^ N)) Ideal.Quotient.mk_surjective M
    rwa [hMc_eq] at h1
  exact ⟨(Ideal.quotEquivOfEq hmap_eq.symm).trans
    (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.pow_le_self (by omega)))⟩






section CharZeroLift


lemma isUnit_iff_notMem_max {A : Type u} [CommRing A] [IsLocalRing A] (x : A) :
    IsUnit x ↔ x ∉ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- Taylor expansion to first order in any commutative ring:
    `p.eval (a + h) = p.eval a + p.derivative.eval a * h + h ^ 2 * r`. -/
lemma poly_eval_add_taylor {A : Type u} [CommRing A] (p : Polynomial A) (a h : A) :
    ∃ r : A, p.eval (a + h) = p.eval a + p.derivative.eval a * h + h ^ 2 * r := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨rp, hrp⟩
    rcases ihq with ⟨rq, hrq⟩
    refine ⟨rp + rq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hrp, hrq]
    ring
  | monomial n c =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ k ih =>
      rcases ih with ⟨rk, hrk⟩
      have h1 : (Polynomial.monomial (k + 1) c).eval (a + h) =
          (Polynomial.monomial k c).eval (a + h) * (a + h) := by
        simp [pow_succ, mul_assoc]
      have h2 : (Polynomial.monomial (k + 1) c).eval a =
          (Polynomial.monomial k c).eval a * a := by
        simp [pow_succ, mul_assoc]
      have h3 : (Polynomial.monomial (k + 1) c).derivative.eval a =
          (Polynomial.monomial k c).derivative.eval a * a + (Polynomial.monomial k c).eval a := by
        simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
        push_cast
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_sub_one, pow_succ]
          ring
      refine ⟨rk * (a + h) + (Polynomial.monomial k c).derivative.eval a, ?_⟩
      rw [h1, hrk, h2, h3]
      ring

/-- Newton-Hensel lifting of a simple root modulo a nilpotent maximal ideal in a local ring. -/
lemma hensel_lift_root {A : Type u} [CommRing A] [IsLocalRing A]
    {e : ℕ} (he : IsLocalRing.maximalIdeal A ^ e = ⊥)
    (P : Polynomial A) (a₀ : A)
    (h0 : P.eval a₀ ∈ IsLocalRing.maximalIdeal A)
    (hd : IsUnit (P.derivative.eval a₀)) :
    ∃ a : A, a - a₀ ∈ IsLocalRing.maximalIdeal A ∧ P.eval a = 0 := by
  let m := IsLocalRing.maximalIdeal A
  have step : ∀ n : ℕ, ∃ a : A, a - a₀ ∈ m ∧ P.eval a ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨a₀, by rw [sub_self]; exact m.zero_mem, by rw [pow_one]; exact h0⟩
    | succ k ih =>
      rcases ih with ⟨a, ha_sub, ha_eval⟩
      have hda_sub : P.derivative.eval a - P.derivative.eval a₀ ∈ m := by
        have hdiff : a - a₀ ∣ P.derivative.eval a - P.derivative.eval a₀ :=
          Polynomial.sub_dvd_eval_sub a a₀ P.derivative
        rcases hdiff with ⟨q, hq⟩
        rw [hq]
        exact Ideal.mul_mem_right q m ha_sub
      have hda_unit : IsUnit (P.derivative.eval a) := by
        rw [isUnit_iff_notMem_max]
        intro hmem
        have hmem0 : P.derivative.eval a₀ ∈ m := by
          have : P.derivative.eval a₀ = P.derivative.eval a - (P.derivative.eval a - P.derivative.eval a₀) := by ring
          rw [this]
          exact m.sub_mem hmem hda_sub
        exact ((isUnit_iff_notMem_max _).mp hd) hmem0
      let u := hda_unit.unit
      let h : A := -(P.eval a * (u⁻¹ : Aˣ))
      have hh : h ∈ m ^ (k + 1) :=
        Submodule.neg_mem _ (Ideal.mul_mem_right _ _ ha_eval)
      refine ⟨a + h, ?_, ?_⟩
      · have : a + h - a₀ = (a - a₀) + h := by ring
        rw [this]
        have hle : m ^ (k + 1) ≤ m := Ideal.pow_le_self (Nat.succ_ne_zero k)
        exact m.add_mem ha_sub (hle hh)
      · rcases poly_eval_add_taylor P a h with ⟨r, hr⟩
        rw [hr]
        have hcancel : P.eval a + P.derivative.eval a * h = 0 := by
          have hu : (u : A) = P.derivative.eval a := hda_unit.unit_spec
          dsimp [h]
          rw [← hu]
          calc P.eval a + (u : A) * -(P.eval a * ((u⁻¹ : Aˣ) : A))
              = P.eval a - P.eval a * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by ring
            _ = P.eval a - P.eval a * 1 := by rw [Units.mul_inv]
            _ = 0 := by ring
        rw [hcancel, zero_add]
        have hh2 : h ^ 2 ∈ m ^ (k + 2) := by
          have h1 : h ^ 2 ∈ (m ^ (k + 1)) ^ 2 := Ideal.pow_mem_pow hh 2
          rw [← pow_mul] at h1
          have hle : m ^ ((k + 1) * 2) ≤ m ^ (k + 2) :=
            Ideal.pow_le_pow_right (by omega)
          exact hle h1
        exact Ideal.mul_mem_right r _ hh2
  rcases step e with ⟨a, ha_sub, ha_eval⟩
  refine ⟨a, ha_sub, ?_⟩
  have hle : m ^ (e + 1) ≤ m ^ e := Ideal.pow_le_pow_right (Nat.le_succ e)
  have hbot : P.eval a ∈ (⊥ : Ideal A) := he ▸ hle ha_eval
  exact Ideal.mem_bot.mp hbot

/-- Partial lifting of a subfield of the residue field `k = A / m` into `A`. -/
structure PartialSection (A : Type u) [CommRing A] [IsLocalRing A] where
  K : Subfield (IsLocalRing.ResidueField A)
  f : K →+* A
  lift : ∀ x : K, IsLocalRing.residue A (f x) = x.val

instance {A : Type u} [CommRing A] [IsLocalRing A] : PartialOrder (PartialSection A) where
  le p q := ∃ h : p.K ≤ q.K, ∀ x : p.K, q.f ⟨x.val, h x.prop⟩ = p.f x
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r := by
    rintro ⟨hpq, hfpq⟩ ⟨hqr, hfqr⟩
    exact ⟨hpq.trans hqr, fun x => (hfqr ⟨x.val, hpq x.prop⟩).trans (hfpq x)⟩
  le_antisymm p q := by
    rintro ⟨hpq, hfpq⟩ ⟨hqp, hfqp⟩
    have hK : p.K = q.K := le_antisymm hpq hqp
    cases p with | mk K₁ f₁ l₁ =>
    cases q with | mk K₂ f₂ l₂ =>
    dsimp at hK hfpq
    subst hK
    congr 1
    ext x
    exact (hfpq x).symm

/-- Existence of a ring homomorphism `ℚ →+* A` when the residue field has characteristic 0. -/
noncomputable def ratHomLocalRing (A : Type u) [CommRing A] [IsLocalRing A]
    [CharZero (IsLocalRing.ResidueField A)] : ℚ →+* A :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom A) fun z => by
    rw [isUnit_iff_notMem_max]
    intro hmem
    have hres : IsLocalRing.residue A ((Int.castRingHom A) z.1) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [Int.coe_castRingHom, map_intCast] at hres
    have hz0 : (z.1 : ℤ) = 0 := Int.cast_eq_zero.mp hres
    exact mem_nonZeroDivisors_iff_ne_zero.mp z.2 hz0

lemma residue_ratHomLocalRing (A : Type u) [CommRing A] [IsLocalRing A]
    [CharZero (IsLocalRing.ResidueField A)] (q : ℚ) :
    IsLocalRing.residue A (ratHomLocalRing A q) = (q : IsLocalRing.ResidueField A) := by
  have h1 : (IsLocalRing.residue A).comp (ratHomLocalRing A) =
      Rat.castHom (IsLocalRing.ResidueField A) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ)
    ext n
    simp [ratHomLocalRing]
  exact RingHom.congr_fun h1 q

/-- Base partial section on the prime subfield `⊥ : Subfield (ResidueField A)`. -/
noncomputable def basePartialSection (A : Type u) [CommRing A] [IsLocalRing A]
    [CharZero (IsLocalRing.ResidueField A)] : PartialSection A := by
  let k := IsLocalRing.ResidueField A
  let ι : ℚ →+* k := Rat.castHom k
  have hrange : ι.fieldRange = (⊥ : Subfield k) := by
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      exact map_ratCast (⊥ : Subfield k).subtype q ▸ (q : (⊥ : Subfield k)).2
    · exact bot_le
  let e : ℚ ≃+* (⊥ : Subfield k) :=
    RingEquiv.ofBijective (ι.codRestrict (⊥ : Subfield k) (fun q => hrange ▸ ⟨q, rfl⟩))
      ⟨fun a b hab => ι.injective (congrArg Subtype.val hab),
       fun ⟨y, hy⟩ => by
         rw [← hrange] at hy
         rcases hy with ⟨q, rfl⟩
         exact ⟨q, rfl⟩⟩
  refine ⟨⊥, (ratHomLocalRing A).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨q, rfl⟩ := e.surjective x
  change IsLocalRing.residue A (ratHomLocalRing A (e.symm (e q))) = (e q).1
  rw [e.symm_apply_apply, residue_ratHomLocalRing]
  rfl

/-- Every local Artinian ring with characteristic-0 residue field admits a coefficient field
    section `ResidueField A →+* A`. -/
lemma exists_residueField_section_charZero (A : Type u) [CommRing A] [IsLocalRing A]
    [CharZero (IsLocalRing.ResidueField A)]
    {e : ℕ} (he : IsLocalRing.maximalIdeal A ^ e = ⊥) :
    ∃ σ : IsLocalRing.ResidueField A →+* A,
      ∀ x, IsLocalRing.residue A (σ x) = x := by
  let k := IsLocalRing.ResidueField A
  have hzorn : ∃ m : PartialSection A, IsMax m := by
    apply zorn_le
    intro c hc
    by_cases hne : c.Nonempty
    · let K_sup : Subfield k := sSup (PartialSection.K '' c)
      have hmem_sup : ∀ x : k, x ∈ K_sup ↔ ∃ p ∈ c, x ∈ p.K := by
        intro x
        have h_eq : (K_sup : Set k) = ⋃ K ∈ PartialSection.K '' c, (K : Set k) := by
          let S_union : Subfield k :=
            { carrier := ⋃ p ∈ c, (p.K : Set k)
              zero_mem' := by
                rcases hne with ⟨p, hp⟩
                exact Set.mem_biUnion hp p.K.zero_mem
              one_mem' := by
                rcases hne with ⟨p, hp⟩
                exact Set.mem_biUnion hp p.K.one_mem
              add_mem' := by
                rintro a b ha hb
                rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
                rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
                rcases hc.total hp hq with h | h
                · exact Set.mem_biUnion hq (q.K.add_mem (h.1 hap) hbq)
                · exact Set.mem_biUnion hp (p.K.add_mem hap (h.1 hbq))
              neg_mem' := by
                rintro a ha
                rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
                exact Set.mem_biUnion hp (p.K.neg_mem hap)
              mul_mem' := by
                rintro a b ha hb
                rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
                rcases Set.mem_iUnion₂.mp hb with ⟨q, hq, hbq⟩
                rcases hc.total hp hq with h | h
                · exact Set.mem_biUnion hq (q.K.mul_mem (h.1 hap) hbq)
                · exact Set.mem_biUnion hp (p.K.mul_mem hap (h.1 hbq))
              inv_mem' := by
                rintro a ha
                rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
                exact Set.mem_biUnion hp (p.K.inv_mem hap) }
          have hS : K_sup = S_union := by
            apply le_antisymm
            · exact sSup_le (by rintro _ ⟨p, hp, rfl⟩ y hy; exact Set.mem_biUnion hp hy)
            · intro y hy
              rcases Set.mem_iUnion₂.mp hy with ⟨p, hp, hyp⟩
              exact (le_sSup (⟨p, hp, rfl⟩ : p.K ∈ PartialSection.K '' c) : p.K ≤ K_sup) hyp
          rw [hS]
          ext y
          simp [S_union]
        constructor
        · intro hx
          have : x ∈ (K_sup : Set k) := hx
          rw [h_eq] at this
          rcases Set.mem_iUnion₂.mp this with ⟨_, ⟨p, hp, rfl⟩, hxp⟩
          exact ⟨p, hp, hxp⟩
        · rintro ⟨p, hp, hxp⟩
          exact (le_sSup (⟨p, hp, rfl⟩ : p.K ∈ PartialSection.K '' c) : p.K ≤ K_sup) hxp
      have hagree : ∀ p ∈ c, ∀ q ∈ c, ∀ (x : k) (hp : x ∈ p.K) (hq : x ∈ q.K),
          p.f ⟨x, hp⟩ = q.f ⟨x, hq⟩ := by
        intro p hp q hq x hxp hxq
        rcases hc.total hp hq with h | h
        · exact (h.2 ⟨x, hxp⟩).symm
        · exact h.2 ⟨x, hxq⟩
      let g_fun : K_sup → A := fun x =>
        let h := (hmem_sup x.1).mp x.2
        h.choose.f ⟨x.1, h.choose_spec.2⟩
      have hg_eq : ∀ (p : PartialSection A) (hp : p ∈ c) (x : k) (hx : x ∈ p.K),
          g_fun ⟨x, (hmem_sup x).mpr ⟨p, hp, hx⟩⟩ = p.f ⟨x, hx⟩ := by
        intro p hp x hx
        dsimp [g_fun]
        set h := (hmem_sup x).mp ((hmem_sup x).mpr ⟨p, hp, hx⟩)
        exact hagree h.choose h.choose_spec.1 p hp x h.choose_spec.2 hx
      let g : K_sup →+* A :=
        { toFun := g_fun
          map_one' := by
            rcases hne with ⟨p, hp⟩
            change g_fun ⟨1, _⟩ = 1
            exact (hg_eq p hp 1 p.K.one_mem).trans p.f.map_one
          map_zero' := by
            rcases hne with ⟨p, hp⟩
            change g_fun ⟨0, _⟩ = 0
            exact (hg_eq p hp 0 p.K.zero_mem).trans p.f.map_zero
          map_mul' := by
            intro x y
            rcases (hmem_sup x.1).mp x.2 with ⟨p, hp, hxp⟩
            rcases (hmem_sup y.1).mp y.2 with ⟨q, hq, hyq⟩
            rcases hc.total hp hq with h | h
            · have hxq := h.1 hxp
              have hxy := hg_eq q hq (x.1 * y.1) (q.K.mul_mem hxq hyq)
              have hx' := hg_eq q hq x.1 hxq
              have hy' := hg_eq q hq y.1 hyq
              change g_fun ⟨x.1 * y.1, _⟩ = g_fun x * g_fun y
              rw [hxy, hx', hy']
              exact q.f.map_mul ⟨x.1, hxq⟩ ⟨y.1, hyq⟩
            · have hyp := h.1 hyq
              have hxy := hg_eq p hp (x.1 * y.1) (p.K.mul_mem hxp hyp)
              have hx' := hg_eq p hp x.1 hxp
              have hy' := hg_eq p hp y.1 hyp
              change g_fun ⟨x.1 * y.1, _⟩ = g_fun x * g_fun y
              rw [hxy, hx', hy']
              exact p.f.map_mul ⟨x.1, hxp⟩ ⟨y.1, hyp⟩
          map_add' := by
            intro x y
            rcases (hmem_sup x.1).mp x.2 with ⟨p, hp, hxp⟩
            rcases (hmem_sup y.1).mp y.2 with ⟨q, hq, hyq⟩
            rcases hc.total hp hq with h | h
            · have hxq := h.1 hxp
              have hxy := hg_eq q hq (x.1 + y.1) (q.K.add_mem hxq hyq)
              have hx' := hg_eq q hq x.1 hxq
              have hy' := hg_eq q hq y.1 hyq
              change g_fun ⟨x.1 + y.1, _⟩ = g_fun x + g_fun y
              rw [hxy, hx', hy']
              exact q.f.map_add ⟨x.1, hxq⟩ ⟨y.1, hyq⟩
            · have hyp := h.1 hyq
              have hxy := hg_eq p hp (x.1 + y.1) (p.K.add_mem hxp hyp)
              have hx' := hg_eq p hp x.1 hxp
              have hy' := hg_eq p hp y.1 hyp
              change g_fun ⟨x.1 + y.1, _⟩ = g_fun x + g_fun y
              rw [hxy, hx', hy']
              exact p.f.map_add ⟨x.1, hxp⟩ ⟨y.1, hyp⟩ }
      refine ⟨⟨K_sup, g, fun x => ?_⟩, fun p hp => ?_⟩
      · rcases (hmem_sup x.1).mp x.2 with ⟨p, hp, hxp⟩
        change IsLocalRing.residue A (g_fun x) = x.1
        rw [hg_eq p hp x.1 hxp]
        exact p.lift ⟨x.1, hxp⟩
      · refine ⟨le_sSup ⟨p, hp, rfl⟩, fun x => ?_⟩
        exact hg_eq p hp x.1 x.2
    · refine ⟨basePartialSection A, fun p hp => (hne ⟨p, hp⟩).elim⟩
  rcases hzorn with ⟨m, hm_ismax⟩
  have hm_max : ∀ p : PartialSection A, m ≤ p → p = m :=
    fun p hp => le_antisymm (hm_ismax hp) hp
  have hm_top : m.K = ⊤ := by
    by_contra hne_top
    have hex : ∃ α : k, α ∉ m.K := by
      by_contra hall
      push Not at hall
      exact hne_top (eq_top_iff.mpr fun x _ => hall x)
    rcases hex with ⟨α, hα⟩
    let _ : Algebra m.K k := m.K.subtype.toAlgebra
    by_cases halg : IsIntegral m.K α
    · let P : Polynomial m.K := minpoly m.K α
      have hP_irred : Irreducible P := minpoly.irreducible halg
      have _ : Fact (Irreducible P) := ⟨hP_irred⟩
      have _ : CharZero m.K := ⟨fun a b h => Nat.cast_injective (congrArg Subtype.val h)⟩
      have hP_sep : P.Separable := hP_irred.separable
      have hP_deriv_ne : Polynomial.aeval α P.derivative ≠ 0 := by
        intro h0
        have hroot_P : Polynomial.aeval α P = 0 := minpoly.aeval m.K α
        have hcop : IsCoprime P P.derivative := hP_sep
        rcases hcop with ⟨u, v, huv⟩
        have h1 := congrArg (Polynomial.aeval α) huv
        simp only [map_add, map_mul, map_one, hroot_P, h0, mul_zero, add_zero] at h1
        exact zero_ne_one h1
      obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective α
      have ha₀' : IsLocalRing.residue A a₀ = α := ha₀
      let PA : Polynomial A := P.map m.f
      have hres_eval : ∀ (Q : Polynomial m.K) (x : A),
          IsLocalRing.residue A ((Q.map m.f).eval x) =
            Polynomial.aeval (IsLocalRing.residue A x) Q := by
        intro Q x
        rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def]
        congr 1
        ext y
        exact m.lift y
      have h0 : PA.eval a₀ ∈ IsLocalRing.maximalIdeal A := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change IsLocalRing.residue A (PA.eval a₀) = 0
        rw [hres_eval P a₀, ha₀']
        exact minpoly.aeval m.K α
      have hd : IsUnit (PA.derivative.eval a₀) := by
        rw [isUnit_iff_notMem_max]
        intro hmem
        have hz : IsLocalRing.residue A (PA.derivative.eval a₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [show PA.derivative = P.derivative.map m.f from Polynomial.derivative_map P m.f,
          hres_eval P.derivative a₀, ha₀'] at hz
        exact hP_deriv_ne hz
      obtain ⟨a, ha_sub, ha_root⟩ := hensel_lift_root he PA a₀ h0 hd
      have ha_res : IsLocalRing.residue A a = α := by
        have hzero : IsLocalRing.residue A (a - a₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr ha_sub
        rw [map_sub, sub_eq_zero] at hzero
        exact hzero.trans ha₀'
      let ψk : AdjoinRoot P →+* k := AdjoinRoot.lift m.K.subtype α (by
        change Polynomial.eval₂ (algebraMap m.K k) α P = 0
        rw [← Polynomial.aeval_def]; exact minpoly.aeval m.K α)
      let ψA : AdjoinRoot P →+* A := AdjoinRoot.lift m.f a (by
        rw [← Polynomial.eval_map]; exact ha_root)
      have hcomm : (IsLocalRing.residue A).comp ψA = ψk := by
        apply AdjoinRoot.ringHom_ext
        · ext x
          simp only [RingHom.comp_apply, ψA, ψk, AdjoinRoot.lift_of]
          exact m.lift x
        · simp only [RingHom.comp_apply, ψA, ψk, AdjoinRoot.lift_root]
          exact ha_res
      let L : Subfield k := ψk.fieldRange
      let eL : AdjoinRoot P ≃+* L :=
        RingEquiv.ofBijective (ψk.codRestrict L (fun z => ⟨z, rfl⟩))
          ⟨fun x y hxy => ψk.injective (congrArg Subtype.val hxy),
           fun ⟨y, hy⟩ => by rcases hy with ⟨z, rfl⟩; exact ⟨z, rfl⟩⟩
      let p_ext : PartialSection A :=
        ⟨L, ψA.comp eL.symm.toRingHom, fun y => by
          obtain ⟨z, rfl⟩ := eL.surjective y
          change IsLocalRing.residue A (ψA (eL.symm (eL z))) = (eL z).1
          rw [eL.symm_apply_apply]
          exact RingHom.congr_fun hcomm z⟩
      have hle : m ≤ p_ext := by
        refine ⟨fun x hx => ⟨AdjoinRoot.of P ⟨x, hx⟩, by simp [ψk]⟩, fun x => ?_⟩
        have h1 : eL (AdjoinRoot.of P x) = ⟨x.val, ⟨AdjoinRoot.of P x, by simp [ψk]⟩⟩ := by
          ext; change ψk (AdjoinRoot.of P x) = x.val; simp [ψk]
        show ψA (eL.symm _) = m.f x
        rw [← h1, eL.symm_apply_apply]
        simp [ψA]
      have heq := hm_max p_ext hle
      have hα_in : α ∈ L := ⟨AdjoinRoot.root P, by simp [ψk]⟩
      rw [show L = m.K from congrArg PartialSection.K heq] at hα_in
      exact hα hα_in
    · have hinj : Function.Injective (Polynomial.aeval (R := m.K) α) := by
        rw [injective_iff_map_eq_zero]
        intro Q hQ
        by_contra hQ0
        have hmon : IsIntegral m.K α := by
          refine ⟨Q * Polynomial.C (Q.leadingCoeff)⁻¹, ?_, ?_⟩
          · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
            exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
          · simp only [Polynomial.eval₂_mul, ← Polynomial.aeval_def, hQ, zero_mul]
        exact halg hmon
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective α
      have ha' : IsLocalRing.residue A a = α := ha
      let evalA : Polynomial m.K →+* A := Polynomial.eval₂RingHom m.f a
      have hres_evalA : ∀ Q : Polynomial m.K,
          IsLocalRing.residue A (evalA Q) = Polynomial.aeval α Q := by
        intro Q
        simp only [evalA, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, Polynomial.aeval_def]
        rw [ha']
        congr 1
        ext y
        exact m.lift y
      let ψk : FractionRing (Polynomial m.K) →+* k :=
        IsLocalization.lift (M := nonZeroDivisors (Polynomial m.K))
          (g := (Polynomial.aeval (R := m.K) α).toRingHom) fun Q => by
            have hQ0 : Q.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q.2
            exact isUnit_iff_ne_zero.mpr fun h0 => hQ0 (hinj (h0.trans (map_zero _).symm))
      let ψA : FractionRing (Polynomial m.K) →+* A :=
        IsLocalization.lift (M := nonZeroDivisors (Polynomial m.K))
          (g := evalA) fun Q => by
            rw [isUnit_iff_notMem_max]
            intro hmem
            have h0 : Polynomial.aeval α Q.1 = 0 := by
              rw [← hres_evalA Q.1]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
            exact (mem_nonZeroDivisors_iff_ne_zero.mp Q.2) (hinj (h0.trans (map_zero _).symm))
      have hcomm : (IsLocalRing.residue A).comp ψA = ψk := by
        apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial m.K))
        apply RingHom.ext
        intro Q
        simp only [RingHom.comp_apply, ψA, ψk, IsLocalization.lift_eq]
        exact hres_evalA Q
      let L : Subfield k := ψk.fieldRange
      let eL : FractionRing (Polynomial m.K) ≃+* L :=
        RingEquiv.ofBijective (ψk.codRestrict L (fun z => ⟨z, rfl⟩))
          ⟨fun x y hxy => ψk.injective (congrArg Subtype.val hxy),
           fun ⟨y, hy⟩ => by rcases hy with ⟨z, rfl⟩; exact ⟨z, rfl⟩⟩
      let p_ext : PartialSection A :=
        ⟨L, ψA.comp eL.symm.toRingHom, fun y => by
          obtain ⟨z, rfl⟩ := eL.surjective y
          change IsLocalRing.residue A (ψA (eL.symm (eL z))) = (eL z).1
          rw [eL.symm_apply_apply]
          exact RingHom.congr_fun hcomm z⟩
      have hle : m ≤ p_ext := by
        refine ⟨fun x hx => ⟨algebraMap (Polynomial m.K) _ (Polynomial.C ⟨x, hx⟩), by
          simp [ψk, IsLocalization.lift_eq]; rfl⟩, fun x => ?_⟩
        have h1 : eL (algebraMap (Polynomial m.K) _ (Polynomial.C x)) =
            ⟨x.val, ⟨algebraMap (Polynomial m.K) _ (Polynomial.C x), by
              simp [ψk, IsLocalization.lift_eq]; rfl⟩⟩ := by
          ext; change ψk (algebraMap (Polynomial m.K) _ (Polynomial.C x)) = x.val
          simp [ψk, IsLocalization.lift_eq]; rfl
        show ψA (eL.symm _) = m.f x
        rw [← h1, eL.symm_apply_apply]
        simp [ψA, IsLocalization.lift_eq, evalA]
      have heq := hm_max p_ext hle
      have hα_in : α ∈ L := ⟨algebraMap (Polynomial m.K) _ Polynomial.X, by
        simp [ψk, IsLocalization.lift_eq]⟩
      rw [show L = m.K from congrArg PartialSection.K heq] at hα_in
      exact hα hα_in
  let σ : k →+* A :=
    { toFun := fun x => m.f ⟨x, hm_top.symm ▸ trivial⟩
      map_one' := m.f.map_one
      map_zero' := m.f.map_zero
      map_mul' := fun x y => m.f.map_mul ⟨x, hm_top.symm ▸ trivial⟩ ⟨y, hm_top.symm ▸ trivial⟩
      map_add' := fun x y => m.f.map_add ⟨x, hm_top.symm ▸ trivial⟩ ⟨y, hm_top.symm ▸ trivial⟩ }
  exact ⟨σ, fun x => m.lift ⟨x, hm_top.symm ▸ trivial⟩⟩

/-- Equicharacteristic-0 local Artinian PIR lift: `A ≃+* PowerSeries k ⧸ (X ^ e)`. -/
theorem exists_charZero_dvr_quotient_of_charZero (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [IsPrincipalIdealRing A]
    [CharZero (IsLocalRing.ResidueField A)] :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : CharZero V) (ϖ : V) (e : ℕ),
      Irreducible ϖ ∧ 1 ≤ e ∧
      Cardinal.mk V = Cardinal.mk (IsLocalRing.ResidueField A) ^ Cardinal.aleph0 ∧
      Nonempty ((V ⧸ (Ideal.span {ϖ} ^ e)) ≃+* A) := by
  let k := IsLocalRing.ResidueField A
  let m := IsLocalRing.maximalIdeal A
  obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal m
  -- Find the least `e ≥ 1` with `m ^ e = ⊥`
  have hnil : IsNilpotent m := by
    have hjac : Ideal.jacobson (⊥ : Ideal A) = m := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    rw [← hjac]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  have hex : ∃ n : ℕ, 1 ≤ n ∧ m ^ n = ⊥ := by
    rcases hnil with ⟨n, hn⟩
    by_cases hn0 : n = 0
    · exfalso
      rw [hn0, pow_zero] at hn
      exact one_ne_zero hn
    · exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  let e : ℕ := Nat.find hex
  have he_spec : 1 ≤ e ∧ m ^ e = ⊥ := Nat.find_spec hex
  have he_ge : 1 ≤ e := he_spec.1
  have he_bot : m ^ e = ⊥ := he_spec.2
  have he_min : ∀ j : ℕ, j < e → π ^ j ≠ 0 := by
    intro j hj h0
    by_cases hj0 : j = 0
    · rw [hj0, pow_zero] at h0; exact one_ne_zero h0
    · have hmj : m ^ j = ⊥ := by
        rw [hπ, Ideal.span_singleton_pow, h0, Ideal.span_singleton_eq_bot]
      exact Nat.find_min hex hj ⟨Nat.pos_of_ne_zero hj0, hmj⟩
  have hπe : π ^ e = 0 := by
    have : π ^ e ∈ m ^ e := by
      rw [hπ, Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    rw [he_bot] at this
    exact Ideal.mem_bot.mp this
  obtain ⟨σ, hσ⟩ := exists_residueField_section_charZero A he_bot
  -- Define `Φ : PowerSeries k →+* A` by `f ↦ ∑_{i < e} σ (coeff i f) * π ^ i`
  let Φ : PowerSeries k →+* A :=
    { toFun := fun f => ∑ i ∈ Finset.range e, σ (PowerSeries.coeff i f) * π ^ i
      map_zero' := by simp
      map_one' := by
        have h0 : (0 : ℕ) ∈ Finset.range e := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          simp [PowerSeries.coeff_one, hb]
        · intro h; exact (h h0).elim
      map_add' := fun f g => by
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_mul' := fun f g => by
        simp only [PowerSeries.coeff_mul, map_sum, map_mul]
        -- Expand LHS and RHS
        rw [Finset.sum_mul_sum]
        have hLHS : ∑ i ∈ Finset.range e,
            (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, σ (PowerSeries.coeff x.1 f) * σ (PowerSeries.coeff x.2 g)) * π ^ i =
            ∑ i ∈ Finset.range e, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
              σ (PowerSeries.coeff x.1 f) * π ^ x.1 * (σ (PowerSeries.coeff x.2 g) * π ^ x.2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxsum : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          rw [← hxsum, pow_add]
          ring
        rw [hLHS]
        -- Split RHS into i + j < e and i + j ≥ e (where π^i * π^j = 0)
        have hRHS : ∑ i ∈ Finset.range e, ∑ j ∈ Finset.range e,
            σ (PowerSeries.coeff i f) * π ^ i * (σ (PowerSeries.coeff j g) * π ^ j) =
            ∑ p ∈ (Finset.range e ×ˢ Finset.range e).filter (fun p => p.1 + p.2 < e),
              σ (PowerSeries.coeff p.1 f) * π ^ p.1 * (σ (PowerSeries.coeff p.2 g) * π ^ p.2) := by
          rw [← Finset.sum_product']
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro p _ hp
          simp only [Finset.mem_filter, not_and, not_lt] at hp
          have hge : e ≤ p.1 + p.2 := hp (by assumption)
          have hpow : π ^ p.1 * π ^ p.2 = 0 := by
            rw [← pow_add]
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
            rw [hd, pow_add, hπe, zero_mul]
          calc σ (PowerSeries.coeff p.1 f) * π ^ p.1 * (σ (PowerSeries.coeff p.2 g) * π ^ p.2)
              = σ (PowerSeries.coeff p.1 f) * σ (PowerSeries.coeff p.2 g) * (π ^ p.1 * π ^ p.2) := by ring
            _ = 0 := by rw [hpow, mul_zero]
        rw [hRHS]
        -- Bijection between Sigma (range e) antidiagonal and filtered product
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij (fun s => s.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro s hs
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hs
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro s₁ hs₁ s₂ hs₂ h
          dsimp at h
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs₁ hs₂
          apply Sigma.ext
          · rw [← hs₁.2, ← hs₂.2, h]
          · exact heq_of_eq h
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨hp.2, rfl⟩ }
  -- Surjectivity of `Φ`
  have hΦ_surj : Function.Surjective Φ := by
    have hstep : ∀ n : ℕ, n ≤ e → ∀ a : A,
        ∃ (c : ℕ → k) (r : A), a = (∑ i ∈ Finset.range n, σ (c i) * π ^ i) + r * π ^ n := by
      intro n
      induction n with
      | zero =>
        intro _ a
        exact ⟨fun _ => 0, a, by simp⟩
      | succ t ih =>
        intro ht a
        obtain ⟨c, r, hr⟩ := ih (by omega) a
        have hdiff : r - σ (IsLocalRing.residue A r) ∈ m := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change IsLocalRing.residue A (r - σ (IsLocalRing.residue A r)) = 0
          rw [map_sub, hσ, sub_self]
        rw [hπ, Ideal.mem_span_singleton] at hdiff
        rcases hdiff with ⟨r', hr'⟩
        refine ⟨Function.update c t (IsLocalRing.residue A r), r', ?_⟩
        rw [Finset.sum_range_succ, hr]
        have hsum_eq : ∑ i ∈ Finset.range t, σ (Function.update c t (IsLocalRing.residue A r) i) * π ^ i =
            ∑ i ∈ Finset.range t, σ (c i) * π ^ i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hi))]
        rw [hsum_eq, Function.update_self]
        have hr_eq : r = σ (IsLocalRing.residue A r) + π * r' := by
          have := hr'; linear_combination this
        conv_lhs => rw [hr_eq]
        rw [pow_succ]
        ring
    intro a
    obtain ⟨c, r, hr⟩ := hstep e le_rfl a
    refine ⟨PowerSeries.mk c, ?_⟩
    rw [hr, hπe, mul_zero, add_zero]
    change ∑ i ∈ Finset.range e, σ (PowerSeries.coeff i (PowerSeries.mk c)) * π ^ i =
      ∑ i ∈ Finset.range e, σ (c i) * π ^ i
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [PowerSeries.coeff_mk]
  -- Kernel of `Φ` is `Ideal.span {X ^ e}`
  have hΦ_ker : RingHom.ker Φ = Ideal.span {PowerSeries.X (R := k)} ^ e := by
    rw [Ideal.span_singleton_pow]
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    constructor
    · intro hf
      -- Strong induction on `j < e` showing `coeff j f = 0`
      intro j hj
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_contra hcj
        have hsum : ∑ i ∈ Finset.range e, σ (PowerSeries.coeff i f) * π ^ i = 0 := hf
        have hsplit : ∑ i ∈ Finset.range e, σ (PowerSeries.coeff i f) * π ^ i =
            π ^ j * (σ (PowerSeries.coeff j f) +
              ∑ i ∈ (Finset.range e).filter (fun i => j < i),
                σ (PowerSeries.coeff i f) * π ^ (i - j)) := by
          rw [mul_add, Finset.mul_sum]
          have h1 : ∀ i ∈ Finset.range e, i < j → σ (PowerSeries.coeff i f) * π ^ i = 0 := by
            intro i _ hij
            rw [ih i hij (by omega), map_zero, zero_mul]
          have hfilt : ∑ i ∈ Finset.range e, σ (PowerSeries.coeff i f) * π ^ i =
              ∑ i ∈ (Finset.range e).filter (fun i => j ≤ i), σ (PowerSeries.coeff i f) * π ^ i := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro i hi hni
            simp only [Finset.mem_filter, not_and, not_le] at hni
            exact h1 i hi (hni hi)
          rw [hfilt]
          have hdisj : (Finset.range e).filter (fun i => j ≤ i) =
              insert j ((Finset.range e).filter (fun i => j < i)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]; omega
          rw [hdisj, Finset.sum_insert (by simp)]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp only [Finset.mem_filter] at hi
            have : π ^ j * (σ (PowerSeries.coeff i f) * π ^ (i - j)) =
                σ (PowerSeries.coeff i f) * (π ^ j * π ^ (i - j)) := by ring
            rw [this, ← pow_add, Nat.add_sub_of_le (le_of_lt hi.2)]
        rw [hsplit] at hsum
        have hu : IsUnit (σ (PowerSeries.coeff j f) +
            ∑ i ∈ (Finset.range e).filter (fun i => j < i),
              σ (PowerSeries.coeff i f) * π ^ (i - j)) := by
          rw [isUnit_iff_notMem_max]
          intro hmem
          have hsum_mem : ∑ i ∈ (Finset.range e).filter (fun i => j < i),
              σ (PowerSeries.coeff i f) * π ^ (i - j) ∈ m := by
            apply Ideal.sum_mem
            intro i hi
            simp only [Finset.mem_filter] at hi
            have hpow_mem : π ^ (i - j) ∈ m := by
              have hpos : 0 < i - j := Nat.sub_pos_of_lt hi.2
              obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
              rw [ht, pow_succ, hπ]
              exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
            exact Ideal.mul_mem_left _ _ hpow_mem
          have hcj_mem : σ (PowerSeries.coeff j f) ∈ m := by
            have := m.sub_mem hmem hsum_mem
            simpa using this
          have hres0 : IsLocalRing.residue A (σ (PowerSeries.coeff j f)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hcj_mem
          rw [hσ] at hres0
          exact hcj hres0
        have hπj0 : π ^ j = 0 := by
          rcases hu with ⟨u, hu_eq⟩
          have hmul : π ^ j * (u : A) = 0 := by rwa [hu_eq]
          calc π ^ j = π ^ j * (u : A) * (u⁻¹ : Aˣ) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
            _ = 0 := by rw [hmul, zero_mul]
        exact he_min j hj hπj0
    · intro hcoeff
      change ∑ i ∈ Finset.range e, σ (PowerSeries.coeff i f) * π ^ i = 0
      apply Finset.sum_eq_zero
      intro i hi
      rw [hcoeff i (Finset.mem_range.mp hi), map_zero, zero_mul]
  -- Assemble the DVR `PowerSeries k`
  have hcz : CharZero (PowerSeries k) :=
    ⟨fun a b h => by simpa using congrArg (PowerSeries.constantCoeff) h⟩
  have hirr : Irreducible (PowerSeries.X (R := k)) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 : IsUnit (PowerSeries.constantCoeff (PowerSeries.X (R := k))) :=
        hu.map PowerSeries.constantCoeff
      simp at h0
    · intro a b hab
      have h1 : PowerSeries.coeff 1 (a * b) = 1 := by rw [← hab]; simp
      have h0 : PowerSeries.coeff 0 (a * b) = 0 := by rw [← hab]; simp
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul] at h0
      rcases mul_eq_zero.mp h0 with ha0 | hb0
      · right
        rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
        intro hb0'
        have hmul1' : PowerSeries.coeff 1 (a * b) =
            PowerSeries.constantCoeff a * PowerSeries.coeff 1 b +
            PowerSeries.coeff 1 a * PowerSeries.constantCoeff b := by
          rw [PowerSeries.coeff_mul]
          have hanti : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by
            ext ⟨x, y⟩
            simp [Finset.HasAntidiagonal.mem_antidiagonal]
            omega
          rw [hanti, Finset.sum_pair (by decide)]
          simp [PowerSeries.coeff_zero_eq_constantCoeff]
        rw [hmul1', ha0, hb0'] at h1
        simp at h1
      · left
        rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
        intro ha0'
        have hmul1' : PowerSeries.coeff 1 (a * b) =
            PowerSeries.constantCoeff a * PowerSeries.coeff 1 b +
            PowerSeries.coeff 1 a * PowerSeries.constantCoeff b := by
          rw [PowerSeries.coeff_mul]
          have hanti : (Finset.HasAntidiagonal.antidiagonal (1 : ℕ)) = {(0, 1), (1, 0)} := by
            ext ⟨x, y⟩
            simp [Finset.HasAntidiagonal.mem_antidiagonal]
            omega
          rw [hanti, Finset.sum_pair (by decide)]
          simp [PowerSeries.coeff_zero_eq_constantCoeff]
        rw [hmul1', ha0', hb0] at h1
        simp at h1
  refine ⟨PowerSeries k, inferInstance, inferInstance, inferInstance, hcz,
    PowerSeries.X, e, hirr, he_ge, ?_, ?_⟩
  · -- Cardinality: `PowerSeries k ≃ (ℕ → k)`
    have ecard : PowerSeries k ≃ (ℕ → k) :=
      { toFun := fun f n => PowerSeries.coeff n f
        invFun := PowerSeries.mk
        left_inv := fun f => by ext n; simp [PowerSeries.coeff_mk]
        right_inv := fun c => by ext n; simp [PowerSeries.coeff_mk] }
    rw [Cardinal.mk_congr ecard, Cardinal.mk_arrow, Cardinal.mk_nat]
    simp only [Cardinal.lift_aleph0, Cardinal.lift_id']
    rfl
  · refine ⟨(Ideal.quotientEquivAlgOfEq ℤ hΦ_ker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hΦ_surj)⟩

end CharZeroLift





section CharPBasis


variable {k : Type u} [Field k] (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP k p]

/-- Monomial in a subset `S ⊆ k` with exponent function `j : S →₀ ℕ`. -/
noncomputable def pMonom {S : Set k} (j : S →₀ ℕ) : k :=
  j.prod fun b e => (b : k) ^ e

/-- A `p`-basis of `k` over `k ^ p`: a subset `B ⊆ k` whose monomials with exponents `< p ^ n`
    form a `k ^ (p ^ n)`-basis of `k` for every `n : ℕ`. -/
structure PBasis (k : Type u) [Field k] (p : ℕ) where
  B : Set k
  gen : ∀ (n : ℕ) (x : k), ∃ c : (B →₀ ℕ) →₀ k,
    (∀ j ∈ c.support, ∀ b, j b < p ^ n) ∧
    x = c.sum fun j a => a ^ (p ^ n) * pMonom j
  indep : ∀ (n : ℕ) (c : (B →₀ ℕ) →₀ k),
    (∀ j ∈ c.support, ∀ b, j b < p ^ n) →
    (c.sum fun j a => a ^ (p ^ n) * pMonom j) = 0 → c = 0

/-- `p`-independence of a subset `S ⊆ k`. -/
def IsPIndep (p : ℕ) (S : Set k) : Prop :=
  ∀ c : (S →₀ ℕ) →₀ k, (∀ j ∈ c.support, ∀ b, j b < p) →
    (c.sum fun j a => a ^ p * pMonom j) = 0 → c = 0

lemma pMonom_zero {S : Set k} : pMonom (0 : S →₀ ℕ) = 1 := by
  simp [pMonom]

lemma pMonom_add {S : Set k} (j₁ j₂ : S →₀ ℕ) :
    pMonom (j₁ + j₂) = pMonom j₁ * pMonom j₂ := by
  unfold pMonom
  rw [Finsupp.prod_add_index']
  · intro b; exact pow_zero _
  · intro b e₁ e₂; exact pow_add _ _ _

lemma pMonom_pow {S : Set k} (j : S →₀ ℕ) (m : ℕ) :
    pMonom (m • j) = pMonom j ^ m := by
  unfold pMonom
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  have hsub : (m • j).support ⊆ j.support := Finsupp.support_smul
  rw [Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp [pow_mul']
  · intro b _ hnb
    simp only [Finsupp.mem_support_iff, not_not] at hnb
    rw [hnb, pow_zero]

lemma pMonom_single {S : Set k} (b : S) (e : ℕ) :
    pMonom (Finsupp.single b e) = (b : k) ^ e := by
  unfold pMonom
  exact Finsupp.prod_single_index (pow_zero _)

/-- Lifting a `Finsupp` along an inclusion `S ⊆ T` preserves `pMonom`. -/
noncomputable def liftIdx {S T : Set k} (h : S ⊆ T) (j : S →₀ ℕ) : T →₀ ℕ :=
  j.mapDomain (Set.inclusion h)

omit [Field k] in
lemma liftIdx_apply_of_mem {S T : Set k} (h : S ⊆ T) (j : S →₀ ℕ) (b : S) :
    liftIdx h j ⟨b.1, h b.2⟩ = j b :=
  Finsupp.mapDomain_apply (Set.inclusion_injective h) j b

omit [Field k] in
lemma liftIdx_apply_of_notMem {S T : Set k} (h : S ⊆ T) (j : S →₀ ℕ) {t : T} (ht : t.1 ∉ S) :
    liftIdx h j t = 0 := by
  unfold liftIdx
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨b, hb⟩
  exact ht (hb ▸ b.2)

omit [Field k] in
lemma liftIdx_injective {S T : Set k} (h : S ⊆ T) : Function.Injective (liftIdx h) :=
  Finsupp.mapDomain_injective (Set.inclusion_injective h)

lemma pMonom_liftIdx {S T : Set k} (h : S ⊆ T) (j : S →₀ ℕ) :
    pMonom (liftIdx h j) = pMonom j := by
  unfold pMonom liftIdx
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- The `k ^ p`-subalgebra generated by `S ⊆ k` (automatically a subfield of `k`!). -/
def pSpanSet (p : ℕ) (S : Set k) : Set k :=
  { x | ∃ c : (S →₀ ℕ) →₀ k, (∀ j ∈ c.support, ∀ b, j b < p) ∧
    x = c.sum fun j a => a ^ p * pMonom j }

lemma sum_pow_char_eq {ι : Type*} (s : Finset ι) (f : ι → k) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  induction s using Finset.induction with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

lemma sum_pow_char_pow {ι : Type*} (s : Finset ι) (f : ι → k) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ n) = ∑ i ∈ s, (f i) ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, sum_pow_char_eq p]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul]

omit [CharP k p] in
/-- Any monomial `pMonom j` decomposes into `u ^ p * pMonom j'` with `j' b < p`. -/
lemma pMonom_mod_p {S : Set k} (j : S →₀ ℕ) :
    ∃ (u : k) (j' : S →₀ ℕ), (∀ b, j' b < p) ∧ pMonom j = u ^ p * pMonom j' := by
  let q : S →₀ ℕ := j.mapRange (· / p) (Nat.zero_div p)
  let r : S →₀ ℕ := j.mapRange (· % p) (Nat.zero_mod p)
  have hj : j = p • q + r := by
    ext b
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, q, r, Finsupp.mapRange_apply]
    exact (Nat.div_add_mod (j b) p).symm
  refine ⟨pMonom q, r, fun b => ?_, ?_⟩
  · simp only [r, Finsupp.mapRange_apply]
    exact Nat.mod_lt _ hp.out.pos
  · conv_lhs => rw [hj]
    rw [pMonom_add, pMonom_pow]

lemma pSpanSet_add {S : Set k} {x y : k} (hx : x ∈ pSpanSet p S) (hy : y ∈ pSpanSet p S) :
    x + y ∈ pSpanSet p S := by
  rcases hx with ⟨cx, hcx, rfl⟩
  rcases hy with ⟨cy, hcy, rfl⟩
  refine ⟨cx + cy, ?_, ?_⟩
  · intro j hj b
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
    · exact hcx j h1 b
    · exact hcy j h2 b
  · rw [Finsupp.sum_add_index']
    · intro j; simp [zero_pow hp.out.ne_zero]
    · intro j a₁ a₂; rw [add_pow_char, add_mul]

lemma pSpanSet_mul {S : Set k} {x y : k} (hx : x ∈ pSpanSet p S) (hy : y ∈ pSpanSet p S) :
    x * y ∈ pSpanSet p S := by
  rcases hx with ⟨cx, hcx, rfl⟩
  rcases hy with ⟨cy, hcy, rfl⟩
  have hsingle : ∀ (j₁ j₂ : S →₀ ℕ) (a₁ a₂ : k),
      (a₁ ^ p * pMonom j₁) * (a₂ ^ p * pMonom j₂) ∈ pSpanSet p S := by
    intro j₁ j₂ a₁ a₂
    rcases pMonom_mod_p p (j₁ + j₂) with ⟨u, j', hj', hmod⟩
    refine ⟨Finsupp.single j' (a₁ * a₂ * u), ?_, ?_⟩
    · intro j hj b
      have hjj' : j = j' := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      rw [hjj']; exact hj' b
    · rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
      calc (a₁ ^ p * pMonom j₁) * (a₂ ^ p * pMonom j₂)
          = a₁ ^ p * a₂ ^ p * (pMonom j₁ * pMonom j₂) := by ring
        _ = a₁ ^ p * a₂ ^ p * pMonom (j₁ + j₂) := by rw [← pMonom_add]
        _ = a₁ ^ p * a₂ ^ p * (u ^ p * pMonom j') := by rw [hmod]
        _ = (a₁ * a₂ * u) ^ p * pMonom j' := by rw [mul_pow, mul_pow]; ring
  have hsum_mem : ∀ {ι : Type u} (t : Finset ι) (f : ι → k),
      (∀ i ∈ t, f i ∈ pSpanSet p S) → (∑ i ∈ t, f i) ∈ pSpanSet p S := by
    intro ι t f hf
    induction t using Finset.induction with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact pSpanSet_add p (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
  refine hsum_mem cx.support (fun j₁ : ↥S →₀ ℕ => ∑ j₂ ∈ cy.support, (cx j₁ ^ p * pMonom j₁) * (cy j₂ ^ p * pMonom j₂)) ?_
  intro j₁ _
  exact hsum_mem cy.support (fun j₂ : ↥S →₀ ℕ => (cx j₁ ^ p * pMonom j₁) * (cy j₂ ^ p * pMonom j₂))
    fun j₂ _ => hsingle j₁ j₂ (cx j₁) (cy j₂)

/-- `pSpanSet p S` forms a `Subfield k`. -/
noncomputable def pSpanSubfield (S : Set k) : Subfield k where
  carrier := pSpanSet p S
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨Finsupp.single 0 1, fun j hj b => by
    have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    rw [hj0]; simp [hp.out.pos], by
    rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero]), one_pow, pMonom_zero, mul_one]⟩
  add_mem' := pSpanSet_add p
  neg_mem' := by
    rintro x ⟨cx, hcx, rfl⟩
    refine ⟨-cx, ?_, ?_⟩
    · intro j hj b
      exact hcx j (by simpa using hj) b
    · rw [Finsupp.sum, Finsupp.sum, Finsupp.support_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finsupp.neg_apply]
      have hneg : (-cx j) ^ p = -(cx j) ^ p := by
        rcases hp.out.eq_two_or_odd with hp2 | hpodd
        · rw [hp2]
          have h2 : (2 : k) = 0 := by
            have := CharP.cast_eq_zero k p
            rw [hp2] at this
            simpa using this
          have hneg1 : (-1 : k) = 1 := by
            have : (1 : k) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
            linear_combination -this
          calc (-cx j) ^ 2 = (cx j) ^ 2 := by ring
            _ = 1 * (cx j) ^ 2 := by ring
            _ = (-1) * (cx j) ^ 2 := by rw [hneg1]
            _ = -(cx j) ^ 2 := by ring
        · exact Odd.neg_pow (Nat.odd_iff.mpr hpodd) (cx j)
      rw [hneg, neg_mul]
  mul_mem' := pSpanSet_mul p
  inv_mem' := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact ⟨0, by simp, by simp⟩
    · have hpow_mem : ∀ m : ℕ, x ^ m ∈ pSpanSet p S := by
        intro m
        induction m with
        | zero =>
          rw [pow_zero]
          exact ⟨Finsupp.single 0 1, fun j hj b => by
            have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
            rw [hj0]; simp [hp.out.pos], by
            rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero]), one_pow, pMonom_zero, mul_one]⟩
        | succ m ih =>
          rw [pow_succ]; exact pSpanSet_mul p ih hx
      rcases hpow_mem (p - 1) with ⟨c, hc, hxp⟩
      refine ⟨c.mapRange (fun a => x⁻¹ * a) (mul_zero _), ?_, ?_⟩
      · intro j hj b
        exact hc j (Finsupp.support_mapRange hj) b
      · have hmul : x⁻¹ = (x⁻¹) ^ p * x ^ (p - 1) := by
          rw [inv_pow]
          field_simp [hx0]
          rw [← pow_succ', show p - 1 + 1 = p by have := hp.out.two_le; omega]
        conv_lhs => rw [hmul, hxp]
        rw [Finsupp.sum_mapRange_index (fun _ => by simp [zero_pow hp.out.ne_zero])]
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, mul_assoc]

/-- Coefficient of `X ^ (d - 1)` in `(X - C x) ^ d` is `-(d : R) * x` for `d ≥ 1`. -/
lemma coeff_X_sub_C_pow_pred {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    ∀ d : ℕ, 1 ≤ d → ((Polynomial.X - Polynomial.C x) ^ d).coeff (d - 1) = -(d : R) * x := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simp
    | succ r =>
      have h1 : (r + 1 + 1) - 1 = r + 1 := rfl
      rw [h1, pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C]
      have hlead : ((Polynomial.X - Polynomial.C x) ^ (r + 1)).coeff (r + 1) = 1 := by
        have hm : ((Polynomial.X - Polynomial.C x) ^ (r + 1)).Monic :=
          (Polynomial.monic_X_sub_C x).pow (r + 1)
        have hdeg : ((Polynomial.X - Polynomial.C x) ^ (r + 1)).natDegree = r + 1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have := hm.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg] at this
      have hih : ((Polynomial.X - Polynomial.C x) ^ (r + 1)).coeff r = -((r + 1 : ℕ) : R) * x :=
        ih (by omega)
      rw [hih, hlead]
      push_cast
      ring

/-- Irreducibility of `X ^ p - x ^ p` over a subfield `L ⊆ k` containing `x ^ p` when `x ∉ L`. -/
lemma p_power_linear_indep_of_notMem (L : Subfield k) {x : k} (hx : x ∉ L) (hxp : x ^ p ∈ L)
    (c : Fin p → L) (hsum : ∑ i : Fin p, (c i : k) * x ^ (i : ℕ) = 0) :
    ∀ i : Fin p, c i = 0 := by
  by_contra hne
  push Not at hne
  let P : Polynomial L := ∑ i : Fin p, Polynomial.monomial (i : ℕ) (c i)
  have hP0 : P ≠ 0 := by
    rcases hne with ⟨i, hi⟩
    intro h0
    have hc : P.coeff (i : ℕ) = 0 := by rw [h0]; simp
    have hc' : P.coeff (i : ℕ) = c i := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Fin.val_inj.ne.mpr hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    exact hi (hc'.symm.trans hc)
  have hPdeg : P.natDegree < p := by
    have hle : ∀ n : ℕ, p ≤ n → P.coeff n = 0 := by
      intro n hn
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (by omega)]
    by_contra hge
    push Not at hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0 (hle P.natDegree hge)
  have hPeval : (P.map L.subtype).eval x = 0 := by
    simp only [P, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
    exact hsum
  let G : Polynomial L := Polynomial.X ^ p - Polynomial.C ⟨x ^ p, hxp⟩
  have hGmap : G.map L.subtype = (Polynomial.X - Polynomial.C x) ^ p := by
    simp only [G, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [sub_pow_char]
    simp [map_pow]
  have hGeval : (G.map L.subtype).eval x = 0 := by
    rw [hGmap, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_pow hp.out.ne_zero]
  let Q : Polynomial L := EuclideanDomain.gcd P G
  have hQP : Q ∣ P := EuclideanDomain.gcd_dvd_left P G
  have hQG : Q ∣ G := EuclideanDomain.gcd_dvd_right P G
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (zero_dvd_iff.mp (h0 ▸ hQP))
  have hQeval : (Q.map L.subtype).eval x = 0 := by
    have hbez : Q = P * EuclideanDomain.gcdA P G + G * EuclideanDomain.gcdB P G :=
      EuclideanDomain.gcd_eq_gcd_ab P G
    have hmap := congrArg (fun f => (f.map L.subtype).eval x) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
      Polynomial.eval_mul, hPeval, hGeval, zero_mul, add_zero] at hmap
    exact hmap
  have hQdeg_le : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hQP hP0
  have hQdeg_lt : Q.natDegree < p := lt_of_le_of_lt hQdeg_le hPdeg
  have hQmap0 : Q.map L.subtype ≠ 0 :=
    (Polynomial.map_ne_zero_iff L.subtype_injective).mpr hQ0
  have hQmap_deg : (Q.map L.subtype).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective L.subtype_injective Q
  have hQdeg_pos : 1 ≤ Q.natDegree := by
    by_contra h0
    have hdeg0 : (Q.map L.subtype).natDegree = 0 := by omega
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hconst, Polynomial.eval_C] at hQeval
    rw [hconst, hQeval, map_zero] at hQmap0
    exact hQmap0 rfl
  have hdvd : Q.map L.subtype ∣ (Polynomial.X - Polynomial.C x) ^ p := by
    rw [← hGmap]
    exact Polynomial.map_dvd L.subtype hQG
  have hprime : Prime (Polynomial.X - Polynomial.C x) :=
    (Polynomial.irreducible_X_sub_C x).prime
  rcases (dvd_prime_pow hprime p).mp hdvd with ⟨d, _, hassoc⟩
  rcases hassoc.symm with ⟨u, hu_eq⟩
  have hu_deg : (u : Polynomial k).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu_const : (u : Polynomial k) = Polynomial.C ((u : Polynomial k).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  set c_u : k := (u : Polynomial k).coeff 0
  have hcu_ne : c_u ≠ 0 := by
    intro h0
    have hu0 : (u : Polynomial k) = 0 := by rw [hu_const, h0, map_zero]
    exact u.ne_zero hu0
  have hQ_eq : Q.map L.subtype = Polynomial.C c_u * (Polynomial.X - Polynomial.C x) ^ d := by
    rw [← hu_eq, hu_const, mul_comm]
  have hd_eq : d = Q.natDegree := by
    have h1 := congrArg Polynomial.natDegree hQ_eq
    rw [hQmap_deg, Polynomial.natDegree_C_mul hcu_ne, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one] at h1
    exact h1.symm
  have hd_pos : 1 ≤ d := hd_eq ▸ hQdeg_pos
  have hd_lt : d < p := hd_eq ▸ hQdeg_lt
  have hcu_in_L : c_u ∈ L := by
    have hcd := congrArg (fun f => f.coeff d) hQ_eq
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcd
    have hlead : ((Polynomial.X - Polynomial.C x) ^ d).coeff d = 1 := by
      have hm : ((Polynomial.X - Polynomial.C x) ^ d).Monic :=
        (Polynomial.monic_X_sub_C x).pow d
      have hdeg : ((Polynomial.X - Polynomial.C x) ^ d).natDegree = d := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have := hm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at this
    rw [hlead, mul_one] at hcd
    rw [← hcd]
    exact (Q.coeff d).2
  have hpred := congrArg (fun f => f.coeff (d - 1)) hQ_eq
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, coeff_X_sub_C_pow_pred x d hd_pos] at hpred
  have hd_ne : (d : k) ≠ 0 := by
    intro h0
    have hpdvd : p ∣ d := (CharP.cast_eq_zero_iff k p d).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hpdvd) (by omega)
  have hx_eq : x = -(c_u * (d : k))⁻¹ * (Q.coeff (d - 1) : k) := by
    have hprod : c_u * (d : k) ≠ 0 := mul_ne_zero hcu_ne hd_ne
    have hpred' : (Q.coeff (d - 1) : k) = -(c_u * (d : k)) * x := by
      calc (Q.coeff (d - 1) : k) = c_u * (-(d : k) * x) := hpred
        _ = -(c_u * (d : k)) * x := by ring
    rw [hpred']
    field_simp [hprod]
  have hx_in_L : x ∈ L := by
    rw [hx_eq]
    exact L.mul_mem (L.neg_mem (L.inv_mem (L.mul_mem hcu_in_L (natCast_mem L d))))
      (Q.coeff (d - 1)).2
  exact hx hx_in_L

lemma finsupp_sum_finset_pPow {α : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → (α →₀ k)) (g : α → k) (n : ℕ) :
    ((∑ i ∈ s, f i).sum fun j a => a ^ (p ^ n) * g j) =
      ∑ i ∈ s, (f i).sum fun j a => a ^ (p ^ n) * g j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index']
    · rw [ih]
    · intro j; simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    · intro j x y; rw [add_pow_char_pow, add_mul]

/-- Adding an element `x ∉ pSpanSubfield p S` preserves `p`-independence. -/
lemma isPIndep_insert_of_notMem {S : Set k} (hS : IsPIndep p S)
    {x : k} (hx : x ∉ pSpanSubfield p S) : IsPIndep p (insert x S) := by
  intro c hc hsum
  have hsub : S ⊆ insert x S := Set.subset_insert x S
  have hx_mem : x ∈ insert x S := Set.mem_insert x S
  have hx_notS : x ∉ S := fun hxS => hx ⟨Finsupp.single (Finsupp.single ⟨x, hxS⟩ 1) 1,
    fun j hj b => by
      have hj1 : j = Finsupp.single ⟨x, hxS⟩ 1 :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      rw [hj1, Finsupp.single_apply]
      split_ifs
      · exact hp.out.one_lt
      · exact hp.out.pos,
    by rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero]), one_pow, one_mul,
      pMonom_single, pow_one]⟩
  let restrictS : (↥(insert x S) →₀ ℕ) → (↥S →₀ ℕ) := fun j =>
    Finsupp.comapDomain (Set.inclusion hsub) j (Set.inclusion_injective hsub).injOn
  have hsplit : ∀ j : ↥(insert x S) →₀ ℕ,
      pMonom j = pMonom (restrictS j) * x ^ (j ⟨x, hx_mem⟩) := by
    intro j
    have hj_eq : j = liftIdx hsub (restrictS j) + Finsupp.single ⟨x, hx_mem⟩ (j ⟨x, hx_mem⟩) := by
      ext ⟨y, hy⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hyx : y = x
      · subst hyx
        rw [liftIdx_apply_of_notMem hsub _ hx_notS, zero_add]
        simp
      · have hyS : y ∈ S := by
          rcases Set.mem_insert_iff.mp hy with rfl | h
          · exact (hyx rfl).elim
          · exact h
        have hne : (⟨x, hx_mem⟩ : ↥(insert x S)) ≠ ⟨y, hy⟩ := fun h => hyx (congrArg Subtype.val h).symm
        rw [if_neg hne, add_zero]
        exact (liftIdx_apply_of_mem hsub (restrictS j) ⟨y, hyS⟩).symm
    conv_lhs => rw [hj_eq]
    rw [pMonom_add, pMonom_liftIdx, pMonom_single]
  have hval_mem : ∀ i : Fin p,
      (∑ j ∈ c.support.filter (fun j => j ⟨x, hx_mem⟩ = i.1), (c j) ^ p * pMonom (restrictS j)) ∈
        pSpanSubfield p S := by
    intro i
    apply Subfield.sum_mem
    intro j hj
    simp only [Finset.mem_filter] at hj
    exact ⟨Finsupp.single (restrictS j) (c j), fun j' hj' b => by
      have hjj : j' = restrictS j := Finset.mem_singleton.mp (Finsupp.support_single_subset hj')
      rw [hjj]; exact hc j hj.1 ⟨b.1, hsub b.2⟩,
      by rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]⟩
  have hxp_mem : x ^ p ∈ pSpanSubfield p S :=
    ⟨Finsupp.single 0 x, fun j hj b => by
      have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      rw [hj0]; simp [hp.out.pos],
      by rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero]), pMonom_zero, mul_one]⟩
  have hsum_grouped : ∑ i : Fin p,
      (∑ j ∈ c.support.filter (fun j => j ⟨x, hx_mem⟩ = i.1),
        (c j) ^ p * pMonom (restrictS j)) * x ^ (i : ℕ) = 0 := by
    rw [← hsum, Finsupp.sum]
    calc ∑ i : Fin p, (∑ j ∈ c.support.filter (fun j => j ⟨x, hx_mem⟩ = i.1),
            (c j) ^ p * pMonom (restrictS j)) * x ^ (i : ℕ)
        = ∑ i : Fin p, ∑ j ∈ c.support.filter (fun j => j ⟨x, hx_mem⟩ = i.1),
            (c j) ^ p * (pMonom (restrictS j) * x ^ (j ⟨x, hx_mem⟩)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter] at hj
          rw [hj.2, mul_assoc]
      _ = ∑ j ∈ c.support, (c j) ^ p * (pMonom (restrictS j) * x ^ (j ⟨x, hx_mem⟩)) := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨_, hj, _⟩; exact hj
            · intro hj; exact ⟨⟨j ⟨x, hx_mem⟩, hc j hj ⟨x, hx_mem⟩⟩, hj, rfl⟩
          · intro i₁ _ i₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            simp only [Finset.mem_filter] at hj₁ hj₂
            exact hne (Fin.ext (hj₁.2.symm.trans hj₂.2))
      _ = ∑ j ∈ c.support, (c j) ^ p * pMonom j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hsplit j]
  have hall0 := p_power_linear_indep_of_notMem p (pSpanSubfield p S) hx hxp_mem
    (fun i => ⟨_, hval_mem i⟩) hsum_grouped
  ext j
  by_contra hcj
  have hj_supp : j ∈ c.support := Finsupp.mem_support_iff.mpr hcj
  let i : Fin p := ⟨j ⟨x, hx_mem⟩, hc j hj_supp ⟨x, hx_mem⟩⟩
  have hi0 : ∑ j' ∈ c.support.filter (fun j' => j' ⟨x, hx_mem⟩ = i.1),
      (c j') ^ p * pMonom (restrictS j') = 0 := congrArg Subtype.val (hall0 i)
  let d : (S →₀ ℕ) →₀ k :=
    ∑ j' ∈ c.support.filter (fun j' => j' ⟨x, hx_mem⟩ = i.1), Finsupp.single (restrictS j') (c j')
  have hd_apply : ∀ j' ∈ c.support.filter (fun j' => j' ⟨x, hx_mem⟩ = i.1),
      d (restrictS j') = c j' := by
    intro j' hj'
    simp only [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single j']
    · simp
    · intro j'' hj'' hne
      rw [if_neg]
      intro hreq
      apply hne
      simp only [Finset.mem_filter] at hj' hj''
      ext ⟨y, hy⟩
      by_cases hyx : y = x
      · subst hyx; exact hj''.2.trans hj'.2.symm
      · have hyS : y ∈ S := by
          rcases Set.mem_insert_iff.mp hy with rfl | h
          · exact (hyx rfl).elim
          · exact h
        exact congrArg (fun f : S →₀ ℕ => f ⟨y, hyS⟩) hreq
    · intro h; exact (h hj').elim
  have hd_supp : ∀ j' ∈ d.support, ∀ b : S, j' b < p := by
    intro j' hj' b
    have hmem := Finsupp.support_finsetSum hj'
    rcases Finset.mem_biUnion.mp hmem with ⟨j'', hj'', hj's⟩
    have heq : j' = restrictS j'' := Finset.mem_singleton.mp (Finsupp.support_single_subset hj's)
    simp only [Finset.mem_filter] at hj''
    rw [heq]; exact hc j'' hj''.1 ⟨b.1, hsub b.2⟩
  have hd_sum : (d.sum fun j' a => a ^ p * pMonom j') = 0 := by
    rw [← hi0]
    unfold d
    simpa [pow_one] using finsupp_sum_finset_pPow p
      (c.support.filter fun j' => j' ⟨x, hx_mem⟩ = i.1)
      (fun j' => Finsupp.single (restrictS j') (c j')) pMonom 1 |>.trans (by
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero]), pow_one])
  have hd0 : d = 0 := hS d hd_supp hd_sum
  have hcj0 : c j = 0 := by
    have hjf : j ∈ c.support.filter (fun j' => j' ⟨x, hx_mem⟩ = i.1) :=
      Finset.mem_filter.mpr ⟨hj_supp, rfl⟩
    rw [← hd_apply j hjf, hd0]
    rfl
  exact hcj hcj0

/-- Existence of a `p`-basis for any field `k` of characteristic `p`. -/
lemma exists_p_basis : Nonempty (PBasis k p) := by
  have hzorn : ∃ B, Maximal (fun S => S ∈ { S : Set k | IsPIndep p S }) B := by
    apply zorn_subset
    intro c hc_sub hc_chain
    refine ⟨⋃₀ c, ?_, fun S hS => Set.subset_sUnion_of_mem hS⟩
    intro f hf hsum
    by_cases hne : c.Nonempty
    · let used : Finset (⋃₀ c) := f.support.biUnion Finsupp.support
      have hex_S : ∀ t : Finset (⋃₀ c), ∃ S ∈ c, ∀ u ∈ t, u.1 ∈ S := by
        intro t
        induction t using Finset.induction with
        | empty =>
          rcases hne with ⟨S, hS⟩
          exact ⟨S, hS, by simp⟩
        | insert a s ha ih =>
          rcases ih with ⟨S₁, hS₁, hs₁⟩
          rcases Set.mem_sUnion.mp a.2 with ⟨S₂, hS₂, ha₂⟩
          rcases hc_chain.total hS₁ hS₂ with h | h
          · refine ⟨S₂, hS₂, fun u hu => ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | hus
            · exact ha₂
            · exact h (hs₁ u hus)
          · refine ⟨S₁, hS₁, fun u hu => ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | hus
            · exact h ha₂
            · exact hs₁ u hus
      rcases hex_S used with ⟨S, hS, hused⟩
      have hsub : S ⊆ ⋃₀ c := Set.subset_sUnion_of_mem hS
      let restrictS : (⋃₀ c →₀ ℕ) → (S →₀ ℕ) := fun j =>
        Finsupp.comapDomain (Set.inclusion hsub) j (Set.inclusion_injective hsub).injOn
      have hlift_eq : ∀ j ∈ f.support, liftIdx hsub (restrictS j) = j := by
        intro j hj
        ext ⟨y, hy⟩
        by_cases hyS : y ∈ S
        · exact liftIdx_apply_of_mem hsub (restrictS j) ⟨y, hyS⟩
        · rw [liftIdx_apply_of_notMem hsub _ hyS]
          symm
          by_contra hjy
          have hmem_used : (⟨y, hy⟩ : ⋃₀ c) ∈ used :=
            Finset.mem_biUnion.mpr ⟨j, hj, Finsupp.mem_support_iff.mpr hjy⟩
          exact hyS (hused ⟨y, hy⟩ hmem_used)
      let g : (S →₀ ℕ) →₀ k := ∑ j ∈ f.support, Finsupp.single (restrictS j) (f j)
      have hg_apply : ∀ j ∈ f.support, g (restrictS j) = f j := by
        intro j hj
        simp only [g, Finsupp.finsetSum_apply, Finsupp.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' hj' hne'
          rw [if_neg]
          intro hreq
          exact hne' (by rw [← hlift_eq j' hj', ← hlift_eq j hj, hreq])
        · intro h; exact (h hj).elim
      have hg_supp : ∀ j' ∈ g.support, ∀ b : S, j' b < p := by
        intro j' hj' b
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hj') with ⟨j, hj, hj's⟩
        have heq : j' = restrictS j := Finset.mem_singleton.mp (Finsupp.support_single_subset hj's)
        rw [heq]; exact hf j hj ⟨b.1, hsub b.2⟩
      have hg_sum : (g.sum fun j' a => a ^ p * pMonom j') = 0 := by
        rw [← hsum]
        unfold g
        have h1 := finsupp_sum_finset_pPow p f.support
          (fun j => Finsupp.single (restrictS j) (f j)) pMonom 1
        simp only [pow_one] at h1
        rw [h1, Finsupp.sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
        rw [← pMonom_liftIdx hsub (restrictS j), hlift_eq j hj]
      have hg0 : g = 0 := hc_sub hS g hg_supp hg_sum
      ext j
      by_contra hfj
      have hj_supp : j ∈ f.support := Finsupp.mem_support_iff.mpr hfj
      have : f j = 0 := by rw [← hg_apply j hj_supp, hg0]; rfl
      exact hfj this
    · have hU : ⋃₀ c = ∅ := by
        ext x; simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro S hS; exact (hne ⟨S, hS⟩).elim
      ext j
      have hj0 : j = 0 := by ext ⟨y, hy⟩; rw [hU] at hy; exact hy.elim
      subst hj0
      have hsupp : f.support ⊆ {0} := by
        intro j' _
        rw [Finset.mem_singleton]
        ext ⟨y, hy⟩; rw [hU] at hy; exact hy.elim
      have h0 : (f 0) ^ p = 0 := by
        rw [← mul_one ((f 0) ^ p), ← pMonom_zero (S := ⋃₀ c), ← hsum, Finsupp.sum]
        by_cases h0s : (0 : ⋃₀ c →₀ ℕ) ∈ f.support
        · rw [Finset.sum_eq_single 0]
          · intro j' hj' hj'0; exact (hj'0 (Finset.mem_singleton.mp (hsupp hj'))).elim
          · intro h; exact (h h0s).elim
        · have hf0 : f 0 = 0 := Finsupp.notMem_support_iff.mp h0s
          rw [hf0, zero_pow hp.out.ne_zero, zero_mul]
          symm
          apply Finset.sum_eq_zero
          intro j' hj'
          have : j' = 0 := Finset.mem_singleton.mp (hsupp hj')
          exact (h0s (this ▸ hj')).elim
      exact eq_zero_of_pow_eq_zero h0
  rcases hzorn with ⟨B, hB_max⟩
  have hB_indep : IsPIndep p B := hB_max.prop
  have hgen1 : ∀ x : k, ∃ c : (B →₀ ℕ) →₀ k,
      (∀ j ∈ c.support, ∀ b, j b < p) ∧ x = c.sum fun j a => a ^ p * pMonom j := by
    intro x
    by_contra hnot
    have hx_not : x ∉ pSpanSubfield p B := hnot
    have hind_ins := isPIndep_insert_of_notMem p hB_indep hx_not
    have heq : insert x B = B :=
      le_antisymm (hB_max.le_of_ge hind_ins (Set.subset_insert x B)) (Set.subset_insert x B)
    have hxB : x ∈ B := heq ▸ Set.mem_insert x B
    exact hx_not ⟨Finsupp.single (Finsupp.single ⟨x, hxB⟩ 1) 1, fun j hj b => by
      have hj1 : j = Finsupp.single ⟨x, hxB⟩ 1 :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      rw [hj1, Finsupp.single_apply]
      split_ifs
      · exact hp.out.one_lt
      · exact hp.out.pos,
      by rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero]), one_pow, one_mul,
        pMonom_single, pow_one]⟩
  have hgen : ∀ (n : ℕ) (x : k), ∃ c : (B →₀ ℕ) →₀ k,
      (∀ j ∈ c.support, ∀ b, j b < p ^ n) ∧ x = c.sum fun j a => a ^ (p ^ n) * pMonom j := by
    intro n
    induction n with
    | zero =>
      intro x
      refine ⟨Finsupp.single 0 x, fun j hj b => ?_, ?_⟩
      · have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
        rw [hj0]; simp
      · simp [pMonom_zero]
    | succ m ih =>
      intro x
      rcases hgen1 x with ⟨c₁, hc₁, hx₁⟩
      choose d hd_supp hd_eq using fun j => ih (c₁ j)
      let c : (B →₀ ℕ) →₀ k :=
        c₁.support.sum fun j₀ =>
          (d j₀).support.sum fun j₁ =>
            Finsupp.single (j₀ + p • j₁) (d j₀ j₁)
      refine ⟨c, ?_, ?_⟩
      · intro j hj b
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hj) with ⟨j₀, hj₀, h1⟩
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1) with ⟨j₁, hj₁, h2⟩
        have hjeq : j = j₀ + p • j₁ := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
        rw [hjeq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have h0lt : j₀ b < p := hc₁ j₀ hj₀ b
        have h1lt : j₁ b < p ^ m := hd_supp j₀ j₁ hj₁ b
        calc j₀ b + p * j₁ b < p + p * j₁ b := by omega
          _ = p * (j₁ b + 1) := by ring
          _ ≤ p * p ^ m := Nat.mul_le_mul_left p (by omega)
          _ = p ^ (m + 1) := by rw [pow_succ']
      · rw [hx₁, Finsupp.sum]
        symm
        unfold c
        rw [finsupp_sum_finset_pPow p]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        rw [finsupp_sum_finset_pPow p]
        rw [hd_eq j₀, Finsupp.sum, sum_pow_char_eq p, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finsupp.sum_single_index (by simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)])]
        rw [mul_pow, ← pow_mul, ← pow_succ, pMonom_add, pMonom_pow]
        ring
  have hindep : ∀ (n : ℕ) (c : (B →₀ ℕ) →₀ k),
      (∀ j ∈ c.support, ∀ b, j b < p ^ n) →
      (c.sum fun j a => a ^ (p ^ n) * pMonom j) = 0 → c = 0 := by
    intro n
    induction n with
    | zero =>
      intro c hc hsum
      ext j
      by_contra hcj
      have hj0 : j = 0 := by
        ext b
        have hlt := hc j (Finsupp.mem_support_iff.mpr hcj) b
        simp only [pow_zero] at hlt
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hj0
      have hsupp : c.support ⊆ {0} := by
        intro j' hj'
        rw [Finset.mem_singleton]
        ext b
        have hlt := hc j' hj' b
        simp only [pow_zero] at hlt
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      rw [Finsupp.sum, Finset.sum_eq_single 0] at hsum
      · simp [pMonom_zero] at hsum; exact hcj hsum
      · intro j' hj' hne; exact (hne (Finset.mem_singleton.mp (hsupp hj'))).elim
      · intro h; exact (h (Finsupp.mem_support_iff.mpr hcj)).elim
    | succ m ih =>
      intro c hc hsum
      let modP : (B →₀ ℕ) → (B →₀ ℕ) := fun j => j.mapRange (· % p) (Nat.zero_mod p)
      let divP : (B →₀ ℕ) → (B →₀ ℕ) := fun j => j.mapRange (· / p) (Nat.zero_div p)
      have hdecomp : ∀ j : B →₀ ℕ, j = modP j + p • divP j := by
        intro j; ext b
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, modP, divP,
          Finsupp.mapRange_apply]
        exact (Nat.mod_add_div (j b) p).symm
      let S₀ : Finset (B →₀ ℕ) := c.support.image modP
      let inner (j₀ : B →₀ ℕ) : (B →₀ ℕ) →₀ k :=
        (c.support.filter fun j => modP j = j₀).sum fun j => Finsupp.single (divP j) (c j)
      let outer : (B →₀ ℕ) →₀ k :=
        S₀.sum fun j₀ => Finsupp.single j₀ ((inner j₀).sum fun j₁ a => a ^ (p ^ m) * pMonom j₁)
      have houter_supp : ∀ j₀ ∈ outer.support, ∀ b, j₀ b < p := by
        intro j₀ hj₀ b
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hj₀) with ⟨j₀', hj₀', hs⟩
        have heq : j₀ = j₀' := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
        rcases Finset.mem_image.mp hj₀' with ⟨j, _, rfl⟩
        rw [heq]; simp only [modP, Finsupp.mapRange_apply]
        exact Nat.mod_lt _ hp.out.pos
      have houter_sum : (outer.sum fun j₀ a => a ^ p * pMonom j₀) = 0 := by
        rw [← hsum]
        unfold outer
        have h1 := finsupp_sum_finset_pPow p S₀
          (fun j₀ => Finsupp.single j₀ ((inner j₀).sum fun j₁ a => a ^ (p ^ m) * pMonom j₁))
          pMonom 1
        simp only [pow_one] at h1
        rw [h1]
        calc ∑ j₀ ∈ S₀, (Finsupp.single j₀ ((inner j₀).sum fun j₁ a => a ^ (p ^ m) * pMonom j₁)).sum
              (fun j₀ a => a ^ p * pMonom j₀)
            = ∑ j₀ ∈ S₀, ((inner j₀).sum fun j₁ a => a ^ (p ^ m) * pMonom j₁) ^ p * pMonom j₀ := by
              refine Finset.sum_congr rfl fun j₀ _ => ?_
              rw [Finsupp.sum_single_index (by simp [zero_pow hp.out.ne_zero])]
          _ = ∑ j₀ ∈ S₀, ∑ j ∈ c.support.filter (fun j => modP j = j₀),
                (c j) ^ (p ^ (m + 1)) * pMonom j := by
              refine Finset.sum_congr rfl fun j₀ _ => ?_
              unfold inner
              rw [finsupp_sum_finset_pPow p, sum_pow_char_eq p, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_filter] at hj
              rw [Finsupp.sum_single_index (by simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)])]
              rw [mul_pow, ← pow_mul, ← pow_succ]
              have hj_m : pMonom j = pMonom j₀ * pMonom (divP j) ^ p := by
                rw [← pMonom_pow, ← pMonom_add, ← hj.2, ← hdecomp j]
              rw [hj_m]
              ring
          _ = ∑ j ∈ c.support, (c j) ^ (p ^ (m + 1)) * pMonom j := by
              rw [← Finset.sum_biUnion]
              · refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext j
                simp only [Finset.mem_biUnion, Finset.mem_filter, S₀, Finset.mem_image]
                constructor
                · rintro ⟨_, _, hj, _⟩; exact hj
                · intro hj; exact ⟨modP j, ⟨j, hj, rfl⟩, hj, rfl⟩
              · intro a _ b _ hab
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro j hja hjb
                simp only [Finset.mem_filter] at hja hjb
                exact hab (hja.2.symm.trans hjb.2)
      have houter0 : outer = 0 := hB_indep outer houter_supp houter_sum
      ext j
      by_contra hcj
      have hj_supp : j ∈ c.support := Finsupp.mem_support_iff.mpr hcj
      let j₀ := modP j
      have hj₀_mem : j₀ ∈ S₀ := Finset.mem_image.mpr ⟨j, hj_supp, rfl⟩
      have hinner_sum0 : (inner j₀).sum (fun j₁ a => a ^ (p ^ m) * pMonom j₁) = 0 := by
        have h0 := congrArg (fun f : (B →₀ ℕ) →₀ k => f j₀) houter0
        simp only [outer, Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero,
          Pi.zero_apply] at h0
        rw [Finset.sum_eq_single j₀] at h0
        · simpa using h0
        · intro j₀' _ hne; simp [hne]
        · intro h; exact (h hj₀_mem).elim
      have hinner_supp : ∀ j₁ ∈ (inner j₀).support, ∀ b, j₁ b < p ^ m := by
        intro j₁ hj₁ b
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hj₁) with ⟨j', hj', hs⟩
        have heq : j₁ = divP j' := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
        simp only [Finset.mem_filter] at hj'
        rw [heq]; simp only [divP, Finsupp.mapRange_apply]
        have hlt : j' b < p ^ (m + 1) := hc j' hj'.1 b
        rw [pow_succ'] at hlt
        exact Nat.div_lt_of_lt_mul hlt
      have hinner0 : inner j₀ = 0 := ih (inner j₀) hinner_supp hinner_sum0
      have hcj0 : c j = 0 := by
        have h0 := congrArg (fun f : (B →₀ ℕ) →₀ k => f (divP j)) hinner0
        simp only [inner, Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero,
          Pi.zero_apply] at h0
        rw [Finset.sum_eq_single j] at h0
        · simpa using h0
        · intro j' hj' hne
          rw [if_neg]
          intro hdiv
          apply hne
          simp only [Finset.mem_filter] at hj'
          rw [hdecomp j', hdecomp j, hj'.2, hdiv]
        · intro h; exact (h (Finset.mem_filter.mpr ⟨hj_supp, rfl⟩)).elim
      exact hcj hcj0
  exact ⟨⟨B, hgen, hindep⟩⟩

end CharPBasis





section CohenRingSection


variable {k : Type u} [Field k] (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP k p]

noncomputable def pMonom' {S : Set k} (j : S →₀ ℕ) : k :=
  j.prod fun b e => (b : k) ^ e

structure PBasis' (k : Type u) [Field k] (p : ℕ) where
  B : Set k
  gen : ∀ (n : ℕ) (x : k), ∃ c : (B →₀ ℕ) →₀ k,
    (∀ j ∈ c.support, ∀ b, j b < p ^ n) ∧
    x = c.sum fun j a => a ^ (p ^ n) * pMonom' j
  indep : ∀ (n : ℕ) (c : (B →₀ ℕ) →₀ k),
    (∀ j ∈ c.support, ∀ b, j b < p ^ n) →
    (c.sum fun j a => a ^ (p ^ n) * pMonom' j) = 0 → c = 0

abbrev PerfK (k : Type u) [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p] :=
  PerfectClosure k p

abbrev WittPerf (k : Type u) [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p] :=
  WittVector p (PerfK k p)

/-- `WittVector p K` has characteristic 0 for any perfect field `K` of characteristic `p`. -/
lemma witt_charZero {K : Type u} [Field K] [CharP K p] [PerfectRing K p] :
    CharZero (WittVector p K) := by
  refine ⟨fun a b hab => ?_⟩
  wlog hle : a ≤ b generalizing a b
  · exact (this b a hab.symm (le_of_not_ge hle)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  suffices hd : d = 0 by omega
  have hd0 : (d : WittVector p K) = 0 := by
    have h1 : (a : WittVector p K) + (d : WittVector p K) = (a : WittVector p K) + 0 := by
      simpa using hab.symm
    exact add_left_cancel h1
  by_contra hd_ne
  let v := d.factorization p
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd d p
  have hm_ndvd : ¬ p ∣ m := by
    intro hpm
    have h1 : p ^ (v + 1) ∣ d := by
      rw [hm, pow_succ]
      rcases hpm with ⟨t, rfl⟩
      exact ⟨t, by ring⟩
    have hle' := (Nat.Prime.pow_dvd_iff_le_factorization hp.out hd_ne).mp h1
    omega
  have hpv_ne : (p : WittVector p K) ^ v ≠ 0 := by
    intro h0
    have := congrArg (fun w : WittVector p K => w.coeff v) h0
    rw [WittVector.coeff_p_pow p K v] at this
    simp at this
  have hm_ne : (m : WittVector p K) ≠ 0 := fun h0 => hm_ndvd ((CharP.cast_eq_zero_iff K p m).mp (by
    have := congrArg (fun w : WittVector p K => WittVector.constantCoeff w) h0
    simpa using this))
  have hmul0 : (p : WittVector p K) ^ v * (m : WittVector p K) = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hm]
    exact hd0
  exact mul_ne_zero hpv_ne hm_ne hmul0

/-- In `WittVector p R` with `CharP R p`, `verschiebung 1 = p`. -/
lemma witt_verschiebung_one {R : Type u} [CommRing R] [CharP R p] :
    WittVector.verschiebung (1 : WittVector p R) = (p : WittVector p R) := by
  ext n
  cases n with
  | zero =>
    rw [WittVector.verschiebung_coeff_zero, WittVector.coeff_p_zero]
  | succ m =>
    rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_p]
    cases m with
    | zero => simp
    | succ r => simp

/-- In `WittVector p R` with `CharP R p`, `p * x = V (F x)`. -/
lemma witt_p_mul {R : Type u} [CommRing R] [CharP R p] (x : WittVector p R) :
    (p : WittVector p R) * x = WittVector.verschiebung (WittVector.frobenius x) := by
  rw [← witt_verschiebung_one p, ← WittVector.verschiebung_mul_frobenius, one_mul]

/-- `(p ^ n * x).coeff i = 0` for all `i < n`. -/
lemma witt_p_pow_mul_coeff_zero {R : Type u} [CommRing R] [CharP R p]
    (n : ℕ) (x : WittVector p R) (i : ℕ) (hi : i < n) :
    ((p : WittVector p R) ^ n * x).coeff i = 0 := by
  induction n generalizing x i with
  | zero => omega
  | succ m ih =>
    rw [pow_succ', mul_assoc, witt_p_mul p]
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ j =>
      rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP,
        ih x j (by omega), zero_pow hp.out.ne_zero]

/-- If `x - y = p ^ n * r`, then `x.coeff i = y.coeff i` for all `i < n`. -/
lemma witt_coeff_eq_of_sub_eq_p_pow_mul {R : Type u} [CommRing R] [CharP R p]
    {n : ℕ} {x y r : WittVector p R} (h : x - y = (p : WittVector p R) ^ n * r)
    (i : ℕ) (hi : i < n) : x.coeff i = y.coeff i := by
  have htr : WittVector.truncate n (x - y) = 0 := by
    ext ⟨j, hj⟩
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero, h]
    exact witt_p_pow_mul_coeff_zero p n r j hj
  rw [map_sub, sub_eq_zero] at htr
  have hci := congrArg (fun w : TruncatedWittVector p n R => w.coeff ⟨i, hi⟩) htr
  simpa [WittVector.coeff_truncate] using hci

/-- For a perfect field `K` of char `p`, `x` is divisible by `p ^ n` in `WittVector p K`
    iff `x.coeff i = 0` for all `i < n`. -/
lemma witt_mem_p_pow_iff {K : Type u} [Field K] [CharP K p] [PerfectRing K p]
    (n : ℕ) (x : WittVector p K) :
    (∃ r : WittVector p K, x = (p : WittVector p K) ^ n * r) ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨r, rfl⟩ i hi
    exact witt_p_pow_mul_coeff_zero p n r i hi
  · induction n generalizing x with
    | zero => intro _; exact ⟨x, by simp⟩
    | succ m ih =>
      intro h0
      let u : WittVector p K := WittVector.mk p (fun i => x.coeff (i + 1))
      have hVu : WittVector.verschiebung u = x := by
        ext i
        cases i with
        | zero => rw [WittVector.verschiebung_coeff_zero, h0 0 (Nat.zero_lt_succ m)]
        | succ j => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
      have hsurj : Function.Surjective (fun a : K => a ^ p) :=
        (PerfectRing.bijective_frobenius (R := K) (p := p)).2
      let y : WittVector p K := WittVector.mk p (fun i => (hsurj (u.coeff i)).choose)
      have hFy : WittVector.frobenius y = u := by
        ext i
        rw [WittVector.coeff_frobenius_charP, WittVector.coeff_mk]
        exact (hsurj (u.coeff i)).choose_spec
      have hxpy : x = (p : WittVector p K) * y := by
        rw [witt_p_mul p, hFy, hVu]
      have hy0 : ∀ i < m, y.coeff i = 0 := by
        intro i hi
        have hpow : (y.coeff i) ^ p = 0 := by
          rw [← WittVector.coeff_frobenius_charP, hFy]
          simp only [u, WittVector.coeff_mk]
          exact h0 (i + 1) (by omega)
        exact eq_zero_of_pow_eq_zero hpow
      rcases ih y hy0 with ⟨r, hr⟩
      exact ⟨r, by rw [hxpy, hr, pow_succ', mul_assoc]⟩

/-- In `WittVector p K` (`K` perfect field of char `p`), `x.coeff 0 ≠ 0 ↔ IsUnit x`. -/
lemma witt_isUnit_iff {K : Type u} [Field K] [CharP K p] [PerfectRing K p]
    (x : WittVector p K) : IsUnit x ↔ x.coeff 0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg (fun w : WittVector p K => WittVector.constantCoeff w) u.mul_inv
    simp only [map_mul, map_one, WittVector.constantCoeff_apply, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro h0
    let w₀ : WittVector p K := WittVector.teichmuller p (x.coeff 0)⁻¹
    have h1sub : (1 - x * w₀).coeff 0 = 0 := by
      rw [← WittVector.constantCoeff_apply, map_sub, map_one, map_mul,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ h0, sub_self]
    have h1sub_p : ∃ r : WittVector p K, 1 - x * w₀ = (p : WittVector p K) * r := by
      have := (witt_mem_p_pow_iff p 1 (1 - x * w₀)).mpr (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; exact h1sub)
      simpa using this
    rcases h1sub_p with ⟨r, hr⟩
    let partialInv (N : ℕ) : WittVector p K :=
      w₀ * ∑ t ∈ Finset.range N, (1 - x * w₀) ^ t
    have hgeom : ∀ N : ℕ, 1 - x * partialInv N = (p : WittVector p K) ^ N * r ^ N := by
      intro N
      have hmul_sum : (∑ t ∈ Finset.range N, (1 - x * w₀) ^ t) * (1 - (1 - x * w₀)) =
          1 - (1 - x * w₀) ^ N := geom_sum_mul_neg (1 - x * w₀) N
      have h1 : x * partialInv N = 1 - (1 - x * w₀) ^ N := by
        calc x * partialInv N
            = (∑ t ∈ Finset.range N, (1 - x * w₀) ^ t) * (1 - (1 - x * w₀)) := by
              dsimp [partialInv]; ring
          _ = 1 - (1 - x * w₀) ^ N := hmul_sum
      rw [h1, sub_sub_cancel, hr, mul_pow]
    let invX : WittVector p K := WittVector.mk p (fun i => (partialInv (i + 1)).coeff i)
    have hinv_trunc : ∀ N : ℕ, ∀ i < N, invX.coeff i = (partialInv N).coeff i := by
      intro N i hi
      rw [WittVector.coeff_mk]
      have hdiff : partialInv N - partialInv (i + 1) =
          (p : WittVector p K) ^ (i + 1) * (w₀ * ∑ t ∈ Finset.Ico (i + 1) N, (p : WittVector p K) ^ (t - (i + 1)) * r ^ t) := by
        dsimp [partialInv]
        rw [← mul_sub]
        have hsub : ∑ t ∈ Finset.range N, (1 - x * w₀) ^ t -
            ∑ t ∈ Finset.range (i + 1), (1 - x * w₀) ^ t =
            ∑ t ∈ Finset.Ico (i + 1) N, (1 - x * w₀) ^ t := by
          have hsplit := Finset.sum_range_add_sum_Ico (fun t => (1 - x * w₀) ^ t) (by omega : i + 1 ≤ N)
          linear_combination -hsplit
        rw [hsub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hle : i + 1 ≤ t := (Finset.mem_Ico.mp ht).1
        rw [hr, mul_pow]
        calc w₀ * ((p : WittVector p K) ^ t * r ^ t)
            = (p : WittVector p K) ^ ((i + 1) + (t - (i + 1))) * (w₀ * r ^ t) := by
              rw [Nat.add_sub_of_le hle]; ring
          _ = (p : WittVector p K) ^ (i + 1) * (w₀ * ((p : WittVector p K) ^ (t - (i + 1)) * r ^ t)) := by
              rw [pow_add]; ring
      exact (witt_coeff_eq_of_sub_eq_p_pow_mul p hdiff i (by omega)).symm
    have hmul1 : x * invX = 1 := by
      ext i
      have htr : WittVector.truncate (i + 1) invX = WittVector.truncate (i + 1) (partialInv (i + 1)) := by
        ext ⟨j, hj⟩
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
        exact hinv_trunc (i + 1) j hj
      have hmul_tr : WittVector.truncate (i + 1) (x * invX) = WittVector.truncate (i + 1) 1 := by
        rw [map_mul, htr, ← map_mul]
        have hdiff : 1 - x * partialInv (i + 1) = (p : WittVector p K) ^ (i + 1) * r ^ (i + 1) := hgeom (i + 1)
        ext ⟨j, hj⟩
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
        exact (witt_coeff_eq_of_sub_eq_p_pow_mul p hdiff j hj).symm
      have hi := congrArg (fun w : TruncatedWittVector p (i + 1) K => w.coeff ⟨i, Nat.lt_succ_self i⟩) hmul_tr
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate] at hi
      exact hi
    exact isUnit_iff_exists_inv.mpr ⟨invX, hmul1⟩

/-- The `n`-th Frobenius power subring `WSub k p n ≤ WittVector p (PerfectClosure k p)`. -/
noncomputable def WSub (k : Type u) [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p] (n : ℕ) :
    Subring (WittPerf k p) :=
  (WittVector.map ((PerfectClosure.of k p).comp (iterateFrobenius k p n))).range

/-- Teichmüller monomial `∏ b, teichmuller p (ι b) ^ (j b)`. -/
noncomputable def teichMonom {S : Set k} (j : S →₀ ℕ) : WittPerf k p :=
  j.prod fun b e => WittVector.teichmuller p (PerfectClosure.of k p b.1) ^ e

lemma teichMonom_zero {S : Set k} : teichMonom p (0 : S →₀ ℕ) = 1 := by
  simp [teichMonom]

lemma teichMonom_add {S : Set k} (j₁ j₂ : S →₀ ℕ) :
    teichMonom p (j₁ + j₂) = teichMonom p j₁ * teichMonom p j₂ := by
  unfold teichMonom
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma teichMonom_pow {S : Set k} (j : S →₀ ℕ) (m : ℕ) :
    teichMonom p (m • j) = teichMonom p j ^ m := by
  unfold teichMonom
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  rw [Finset.prod_subset Finsupp.support_smul]
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp [pow_mul']
  · intro b _ hnb
    simp only [Finsupp.mem_support_iff, not_not] at hnb
    rw [hnb, pow_zero]

lemma teichMonom_single {S : Set k} (b : S) (e : ℕ) :
    teichMonom p (Finsupp.single b e) = WittVector.teichmuller p (PerfectClosure.of k p b.1) ^ e := by
  unfold teichMonom
  exact Finsupp.prod_single_index (pow_zero _)

lemma teichMonom_coeff_zero {S : Set k} (j : S →₀ ℕ) :
    (teichMonom p j).coeff 0 = PerfectClosure.of k p (pMonom' j) := by
  rw [← WittVector.constantCoeff_apply]
  unfold teichMonom pMonom'
  rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [map_pow, map_pow, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

lemma teichMonom_pow_p_pow_mem_WSub {S : Set k} (n : ℕ) (j : S →₀ ℕ) :
    teichMonom p j ^ (p ^ n) ∈ WSub k p n := by
  unfold teichMonom
  rw [Finsupp.prod, ← Finset.prod_pow]
  apply Subring.prod_mem
  intro b _
  rw [← pow_mul, mul_comm (j b), pow_mul]
  apply Subring.pow_mem
  refine ⟨WittVector.teichmuller p (b.1 : k), ?_⟩
  rw [WittVector.map_teichmuller, RingHom.comp_apply, iterateFrobenius_def, map_pow]
  exact (WittVector.teichmuller p).map_pow (PerfectClosure.of k p b.1) (p ^ n)

lemma WSub_antitone (n : ℕ) : WSub k p (n + 1) ≤ WSub k p n := by
  rintro w ⟨u, rfl⟩
  refine ⟨WittVector.map (frobenius k p) u, ?_⟩
  ext i
  simp only [WittVector.map_coeff, RingHom.comp_apply, iterateFrobenius_def, frobenius_def]
  rw [← pow_mul, ← pow_succ']

lemma WSub_le_map_of (n : ℕ) : WSub k p n ≤ (WittVector.map (PerfectClosure.of k p)).range := by
  rintro w ⟨u, rfl⟩
  exact ⟨WittVector.map (iterateFrobenius k p n) u, by
    ext i; simp [WittVector.map_coeff]⟩

/-- The `n`-th approximating subring `ESub p pb n ≤ WittVector p (PerfectClosure k p)`. -/
noncomputable def ESub (pb : PBasis' k p) (n : ℕ) : Subring (WittPerf k p) :=
  Subring.closure ((WSub k p n : Set (WittPerf k p)) ∪
    Set.range fun b : pb.B => WittVector.teichmuller p (PerfectClosure.of k p b.1))

lemma ESub_antitone (pb : PBasis' k p) (n : ℕ) : ESub p pb (n + 1) ≤ ESub p pb n := by
  rw [ESub, Subring.closure_le]
  rintro x (hx | hx)
  · exact Subring.subset_closure (Or.inl (WSub_antitone p n hx))
  · exact Subring.subset_closure (Or.inr hx)

lemma ESub_le_map_of (pb : PBasis' k p) (n : ℕ) :
    ESub p pb n ≤ (WittVector.map (PerfectClosure.of k p)).range := by
  rw [ESub, Subring.closure_le]
  rintro x (hx | ⟨b, rfl⟩)
  · exact WSub_le_map_of p n hx
  · exact ⟨WittVector.teichmuller p b.1, WittVector.map_teichmuller p _ b.1⟩

/-- Every element of `ESub p pb n` is a `WSub k p n`-linear combination of `teichMonom j`
    with `j b < p ^ n`. -/
lemma ESub_decomp (pb : PBasis' k p) (n : ℕ) {y : WittPerf k p} (hy : y ∈ ESub p pb n) :
    ∃ c : (pb.B →₀ ℕ) →₀ WittPerf k p,
      (∀ j ∈ c.support, (∀ b, j b < p ^ n) ∧ c j ∈ WSub k p n) ∧
      y = c.sum fun j w => w * teichMonom p j := by
  let S_set : Set (WittPerf k p) :=
    { z | ∃ c : (pb.B →₀ ℕ) →₀ WittPerf k p,
      (∀ j ∈ c.support, (∀ b, j b < p ^ n) ∧ c j ∈ WSub k p n) ∧
      z = c.sum fun j w => w * teichMonom p j }
  have hadd : ∀ a b, a ∈ S_set → b ∈ S_set → a + b ∈ S_set := by
    rintro a b ⟨ca, hca, rfl⟩ ⟨cb, hcb, rfl⟩
    refine ⟨ca + cb, ?_, ?_⟩
    · intro j hj
      have hlt : ∀ b, j b < p ^ n := by
        rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
        · exact (hca j h1).1
        · exact (hcb j h2).1
      have hmem : (ca + cb) j ∈ WSub k p n := by
        rw [Finsupp.add_apply]
        have ha : ca j ∈ WSub k p n := by
          by_cases h1 : j ∈ ca.support
          · exact (hca j h1).2
          · rw [Finsupp.notMem_support_iff.mp h1]; exact (WSub k p n).zero_mem
        have hb : cb j ∈ WSub k p n := by
          by_cases h2 : j ∈ cb.support
          · exact (hcb j h2).2
          · rw [Finsupp.notMem_support_iff.mp h2]; exact (WSub k p n).zero_mem
        exact (WSub k p n).add_mem ha hb
      exact ⟨hlt, hmem⟩
    · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  have hsubring : ESub p pb n ≤
      ({ carrier := S_set
         zero_mem' := ⟨0, by simp, by simp⟩
         one_mem' := ⟨Finsupp.single 0 1, fun j hj => by
           have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
           rw [hj0, Finsupp.single_eq_same]
           exact ⟨fun _ => by simp [pow_pos hp.out.pos], (WSub k p n).one_mem⟩,
           by simp [teichMonom_zero]⟩
         add_mem' := fun ha hb => hadd _ _ ha hb
         neg_mem' := by
           rintro a ⟨ca, hca, rfl⟩
           refine ⟨-ca, fun j hj => ?_, ?_⟩
           · have hj' : j ∈ ca.support := by simpa using hj
             exact ⟨(hca j hj').1, (WSub k p n).neg_mem (hca j hj').2⟩
           · rw [Finsupp.sum, Finsupp.sum, Finsupp.support_neg, ← Finset.sum_neg_distrib]
             refine Finset.sum_congr rfl fun j _ => by simp
         mul_mem' := by
           rintro a b ⟨ca, hca, rfl⟩ ⟨cb, hcb, rfl⟩
           have hsingle : ∀ (j₁ j₂ : pb.B →₀ ℕ) (w₁ w₂ : WittPerf k p),
               w₁ ∈ WSub k p n → w₂ ∈ WSub k p n →
               (w₁ * teichMonom p j₁) * (w₂ * teichMonom p j₂) ∈ S_set := by
             intro j₁ j₂ w₁ w₂ hw₁ hw₂
             let q : pb.B →₀ ℕ := (j₁ + j₂).mapRange (· / p ^ n) (Nat.zero_div _)
             let r : pb.B →₀ ℕ := (j₁ + j₂).mapRange (· % p ^ n) (Nat.zero_mod _)
             have hj_eq : j₁ + j₂ = (p ^ n) • q + r := by
               ext x
               simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, q, r,
                 Finsupp.mapRange_apply]
               exact (Nat.div_add_mod ((j₁ + j₂) x) (p ^ n)).symm
             have hw_mem : w₁ * w₂ * teichMonom p q ^ (p ^ n) ∈ WSub k p n :=
               (WSub k p n).mul_mem ((WSub k p n).mul_mem hw₁ hw₂) (teichMonom_pow_p_pow_mem_WSub p n q)
             refine ⟨Finsupp.single r (w₁ * w₂ * teichMonom p q ^ (p ^ n)), fun j hj => ?_, ?_⟩
             · have hjr : j = r := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
               rw [hjr, Finsupp.single_eq_same]
               exact ⟨fun x => Nat.mod_lt _ (pow_pos hp.out.pos n), hw_mem⟩
             · rw [Finsupp.sum_single_index (zero_mul _)]
               calc (w₁ * teichMonom p j₁) * (w₂ * teichMonom p j₂)
                   = w₁ * w₂ * (teichMonom p j₁ * teichMonom p j₂) := by ring
                 _ = w₁ * w₂ * teichMonom p (j₁ + j₂) := by rw [← teichMonom_add]
                 _ = w₁ * w₂ * (teichMonom p q ^ (p ^ n) * teichMonom p r) := by
                     conv_lhs => rw [hj_eq]
                     rw [teichMonom_add, teichMonom_pow]
                 _ = w₁ * w₂ * teichMonom p q ^ (p ^ n) * teichMonom p r := by ring
           have hsum_mem : ∀ {ι : Type u} (t : Finset ι) (f : ι → WittPerf k p),
               (∀ i ∈ t, f i ∈ S_set) → (∑ i ∈ t, f i) ∈ S_set := by
             intro ι t f hf
             induction t using Finset.induction with
             | empty => exact ⟨0, by simp, by simp⟩
             | insert u s hu ih =>
               rw [Finset.sum_insert hu]
               exact hadd _ _ (hf u (Finset.mem_insert_self u s))
                 (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
           rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
           refine hsum_mem ca.support
             (fun j₁ : pb.B →₀ ℕ => ∑ j₂ ∈ cb.support, (ca j₁ * teichMonom p j₁) * (cb j₂ * teichMonom p j₂)) ?_
           intro j₁ hj₁
           exact hsum_mem cb.support
             (fun j₂ : pb.B →₀ ℕ => (ca j₁ * teichMonom p j₁) * (cb j₂ * teichMonom p j₂))
             fun j₂ hj₂ => hsingle j₁ j₂ (ca j₁) (cb j₂) (hca j₁ hj₁).2 (hcb j₂ hj₂).2 } : Subring (WittPerf k p)) := by
    rw [ESub, Subring.closure_le]
    rintro x (hx | ⟨b, rfl⟩)
    · refine ⟨Finsupp.single 0 x, fun j hj => ?_, ?_⟩
      · have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
        rw [hj0, Finsupp.single_eq_same]
        exact ⟨fun _ => by simp [pow_pos hp.out.pos], hx⟩
      · rw [Finsupp.sum_single_index (zero_mul _), teichMonom_zero, mul_one]
    · by_cases hn0 : n = 0
      · subst hn0
        refine ⟨Finsupp.single 0 (WittVector.teichmuller p (PerfectClosure.of k p b.1)), fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
          rw [hj0, Finsupp.single_eq_same]
          refine ⟨fun _ => by simp, ⟨WittVector.teichmuller p b.1, ?_⟩⟩
          rw [WittVector.map_teichmuller]
          simp [iterateFrobenius_def]
        · rw [Finsupp.sum_single_index (zero_mul _), teichMonom_zero, mul_one]
      · have h1lt : 1 < p ^ n := by
          have : 1 < p := hp.out.one_lt
          calc 1 = 1 ^ n := (one_pow n).symm
            _ < p ^ n := Nat.pow_lt_pow_left this hn0
        refine ⟨Finsupp.single (Finsupp.single b 1) 1, fun j hj => ?_, ?_⟩
        · have hj1 : j = Finsupp.single b 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
          rw [hj1, Finsupp.single_eq_same]
          refine ⟨fun x => ?_, (WSub k p n).one_mem⟩
          rw [Finsupp.single_apply]
          split_ifs
          · exact h1lt
          · exact pow_pos hp.out.pos n
        · rw [Finsupp.sum_single_index (zero_mul _), one_mul, teichMonom_single, pow_one]
  exact hsubring hy

/-- If `w ∈ WSub k p (n + 1)` has `w.coeff 0 = 0`, then `w = p * w'` for some `w' ∈ WSub k p n`. -/
lemma WSub_div_p {n : ℕ} {w : WittPerf k p} (hw : w ∈ WSub k p (n + 1)) (h0 : w.coeff 0 = 0) :
    ∃ w' ∈ WSub k p n, w = (p : WittPerf k p) * w' := by
  rcases hw with ⟨u, rfl⟩
  have hu0 : u.coeff 0 = 0 := by
    rw [WittVector.map_coeff, RingHom.comp_apply, iterateFrobenius_def] at h0
    have hpow0 : (u.coeff 0) ^ (p ^ (n + 1)) = 0 :=
      (PerfectClosure.of k p).injective (h0.trans (map_zero _).symm)
    exact eq_zero_of_pow_eq_zero hpow0
  let v : WittVector p k := WittVector.mk p (fun i => u.coeff (i + 1))
  let w' : WittPerf k p := WittVector.map ((PerfectClosure.of k p).comp (iterateFrobenius k p n)) v
  refine ⟨w', ⟨v, rfl⟩, ?_⟩
  rw [witt_p_mul p]
  ext i
  cases i with
  | zero =>
    rw [WittVector.verschiebung_coeff_zero, WittVector.map_coeff, RingHom.comp_apply,
      iterateFrobenius_def, hu0, zero_pow (pow_ne_zero _ hp.out.ne_zero), map_zero]
  | succ j =>
    rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP,
      WittVector.map_coeff, WittVector.map_coeff, RingHom.comp_apply, RingHom.comp_apply,
      iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← pow_mul, ← pow_succ]
    simp [v, WittVector.coeff_mk]

/-- Key descent lemma: if `y ∈ ESub p pb (n + 1)` has `y.coeff 0 = 0`, then `y = p * y'`
    for some `y' ∈ ESub p pb n`. -/
lemma ESub_div_p (pb : PBasis' k p) {n : ℕ} {y : WittPerf k p}
    (hy : y ∈ ESub p pb (n + 1)) (h0 : y.coeff 0 = 0) :
    ∃ y' ∈ ESub p pb n, y = (p : WittPerf k p) * y' := by
  rcases ESub_decomp p pb (n + 1) hy with ⟨c, hc, rfl⟩
  -- For each `j ∈ c.support`, `c j ∈ WSub k p (n + 1)` gives `a j : k` with `(c j).coeff 0 = ι ((a j) ^ p^(n+1))`
  have ha_ex : ∀ j : pb.B →₀ ℕ, ∃ a : k, (c j).coeff 0 = PerfectClosure.of k p (a ^ (p ^ (n + 1))) := by
    intro j
    by_cases hj : j ∈ c.support
    · rcases (hc j hj).2 with ⟨u, hu⟩
      refine ⟨u.coeff 0, ?_⟩
      rw [← hu, WittVector.map_coeff, RingHom.comp_apply, iterateFrobenius_def]
    · refine ⟨0, ?_⟩
      rw [Finsupp.notMem_support_iff.mp hj, zero_pow (pow_ne_zero _ hp.out.ne_zero), map_zero]
      simp
  choose a ha using ha_ex
  let aF : (pb.B →₀ ℕ) →₀ k :=
    { toFun := fun j => if j ∈ c.support then a j else 0
      support := c.support.filter (fun j => a j ≠ 0)
      mem_support_toFun := fun j => by
        simp only [Finset.mem_filter]
        split_ifs with h
        · exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
        · simp [h] }
  have haF_supp : ∀ j ∈ aF.support, ∀ b, j b < p ^ (n + 1) := by
    intro j hj b
    exact (hc j (Finset.mem_filter.mp hj).1).1 b
  have haF_sum : (aF.sum fun j x => x ^ (p ^ (n + 1)) * pMonom' j) = 0 := by
    apply (PerfectClosure.of k p).injective
    rw [map_zero, Finsupp.sum, map_sum]
    have hcoeff0 : (c.sum fun j w => w * teichMonom p j).coeff 0 = 0 := h0
    rw [← hcoeff0, Finsupp.sum, ← WittVector.constantCoeff_apply, map_sum]
    symm
    calc ∑ j ∈ c.support, WittVector.constantCoeff (c j * teichMonom p j)
        = ∑ j ∈ c.support, PerfectClosure.of k p ((a j) ^ (p ^ (n + 1)) * pMonom' j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
            ha j, teichMonom_coeff_zero, map_mul]
      _ = ∑ j ∈ aF.support, PerfectClosure.of k p ((a j) ^ (p ^ (n + 1)) * pMonom' j) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j hj hna
          simp only [Finset.mem_filter, not_and, not_not] at hna
          rw [hna hj, zero_pow (pow_ne_zero _ hp.out.ne_zero), zero_mul, map_zero]
      _ = ∑ j ∈ aF.support, PerfectClosure.of k p ((aF j) ^ (p ^ (n + 1)) * pMonom' j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjc : j ∈ c.support := (Finset.mem_filter.mp hj).1
          simp only [aF, Finsupp.coe_mk, if_pos hjc]
  have haF0 : aF = 0 := pb.indep (n + 1) aF haF_supp haF_sum
  -- Therefore `(c j).coeff 0 = 0` for every `j ∈ c.support`!
  have hcj0 : ∀ j ∈ c.support, (c j).coeff 0 = 0 := by
    intro j hj
    have haj0 : a j = 0 := by
      have h0j := congrArg (fun f : (pb.B →₀ ℕ) →₀ k => f j) haF0
      simp only [aF, Finsupp.coe_mk, if_pos hj, Finsupp.coe_zero, Pi.zero_apply] at h0j
      exact h0j
    rw [ha j, haj0, zero_pow (pow_ne_zero _ hp.out.ne_zero), map_zero]
  -- By `WSub_div_p`, each `c j = p * d j` with `d j ∈ WSub k p n`
  have hd_ex : ∀ j : pb.B →₀ ℕ, ∃ d : WittPerf k p, d ∈ WSub k p n ∧ c j = (p : WittPerf k p) * d := by
    intro j
    by_cases hj : j ∈ c.support
    · exact WSub_div_p p (hc j hj).2 (hcj0 j hj)
    · exact ⟨0, (WSub k p n).zero_mem, by rw [Finsupp.notMem_support_iff.mp hj, mul_zero]⟩
  choose d hd_mem hd_eq using hd_ex
  have hteich_mem : ∀ j : pb.B →₀ ℕ, teichMonom p j ∈ ESub p pb n := by
    intro j
    unfold teichMonom
    rw [Finsupp.prod]
    apply Subring.prod_mem
    intro b _
    exact (ESub p pb n).pow_mem (Subring.subset_closure (Or.inr ⟨b, rfl⟩)) _
  refine ⟨∑ j ∈ c.support, d j * teichMonom p j, ?_, ?_⟩
  · apply Subring.sum_mem
    intro j _
    exact (ESub p pb n).mul_mem (Subring.subset_closure (Or.inl (hd_mem j))) (hteich_mem j)
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hd_eq j, mul_assoc]

/-- Every element of `k` is the `0`-th Witt coefficient of some element of `ESub p pb n`. -/
lemma ESub_surj_coeff_zero (pb : PBasis' k p) (n : ℕ) (x : k) :
    ∃ y ∈ ESub p pb n, y.coeff 0 = PerfectClosure.of k p x := by
  rcases pb.gen n x with ⟨c, _, rfl⟩
  have hmem : ∀ j : pb.B →₀ ℕ,
      WittVector.teichmuller p (PerfectClosure.of k p (c j ^ (p ^ n))) * teichMonom p j ∈
        ESub p pb n := by
    intro j
    apply (ESub p pb n).mul_mem
    · apply Subring.subset_closure
      left
      refine ⟨WittVector.teichmuller p (c j), ?_⟩
      rw [WittVector.map_teichmuller, RingHom.comp_apply, iterateFrobenius_def]
    · unfold teichMonom
      rw [Finsupp.prod]
      apply Subring.prod_mem
      intro b _
      exact (ESub p pb n).pow_mem (Subring.subset_closure (Or.inr ⟨b, rfl⟩)) _
  refine ⟨∑ j ∈ c.support,
      WittVector.teichmuller p (PerfectClosure.of k p (c j ^ (p ^ n))) * teichMonom p j,
    Subring.sum_mem _ (fun j _ => hmem j), ?_⟩
  rw [← WittVector.constantCoeff_apply, map_sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, teichMonom_coeff_zero, map_mul]

/-- Iterated `ESub_div_p`: if `y ∈ ESub p pb (n + m)` and `y = p ^ m * w`, then `w ∈ ESub p pb n`. -/
lemma ESub_div_p_pow (pb : PBasis' k p) (n m : ℕ) {y w : WittPerf k p}
    (hy : y ∈ ESub p pb (n + m)) (heq : y = (p : WittPerf k p) ^ m * w) :
    w ∈ ESub p pb n := by
  induction m generalizing y with
  | zero =>
    simpa [heq] using hy
  | succ t ih =>
    have hy0 : y.coeff 0 = 0 := by
      rw [heq]
      exact witt_p_pow_mul_coeff_zero p (t + 1) w 0 (Nat.zero_lt_succ t)
    have hy' : y ∈ ESub p pb ((n + t) + 1) := by simpa [Nat.add_assoc] using hy
    rcases ESub_div_p p pb hy' hy0 with ⟨y₁, hy₁_mem, hy₁_eq⟩
    have hp_ne : (p : WittPerf k p) ≠ 0 := by
      haveI : CharZero (WittPerf k p) := witt_charZero p
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hy₁_pow : y₁ = (p : WittPerf k p) ^ t * w := by
      apply mul_left_cancel₀ hp_ne
      rw [← hy₁_eq, heq, pow_succ', mul_assoc]
    exact ih hy₁_mem hy₁_pow

/-- `p` lies in `WSub k p n` (hence in `ESub p pb n`) for every `n : ℕ`. -/
lemma p_mem_WSub (n : ℕ) : (p : WittPerf k p) ∈ WSub k p n :=
  ⟨(p : WittVector p k), map_natCast _ p⟩

/-- `ESub p pb n ⊆ ESub p pb (n + 1) + p ^ n * W` for every `n : ℕ`. -/
lemma ESub_approx_succ (pb : PBasis' k p) (n : ℕ) {y : WittPerf k p} (hy : y ∈ ESub p pb n) :
    ∃ y' ∈ ESub p pb (n + 1), ∃ r : WittPerf k p, y - y' = (p : WittPerf k p) ^ n * r := by
  have hstep : ∀ m : ℕ, m ≤ n →
      ∃ v ∈ ESub p pb (n + 1), ∃ r : WittPerf k p, y - v = (p : WittPerf k p) ^ m * r := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨0, (ESub p pb (n + 1)).zero_mem, y, by simp⟩
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨v, hv_mem, r, hr⟩
      have hdiff_mem : y - v ∈ ESub p pb n :=
        (ESub p pb n).sub_mem hy (ESub_antitone p pb n hv_mem)
      have hdiff_mem' : y - v ∈ ESub p pb ((n - t) + t) := by
        rwa [Nat.sub_add_cancel (by omega)]
      have hr_mem : r ∈ ESub p pb (n - t) := ESub_div_p_pow p pb (n - t) t hdiff_mem' hr
      -- Since `r ∈ ESub p pb (n - t) ≤ range (WittVector.map ι)`, `r.coeff 0 = ι a` for some `a : k`
      rcases ESub_le_map_of p pb (n - t) hr_mem with ⟨u, hu⟩
      have hr0 : r.coeff 0 = PerfectClosure.of k p (u.coeff 0) := by
        rw [← hu, WittVector.map_coeff]
      rcases ESub_surj_coeff_zero p pb (n + 1) (u.coeff 0) with ⟨δ, hδ_mem, hδ0⟩
      have hrδ0 : (r - δ).coeff 0 = 0 := by
        rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply, hr0, hδ0, sub_self]
      have hrδ_p : ∃ r' : WittPerf k p, r - δ = (p : WittPerf k p) * r' := by
        have := (witt_mem_p_pow_iff p 1 (r - δ)).mpr (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact hrδ0)
        simpa using this
      rcases hrδ_p with ⟨r', hr'⟩
      have hp_mem : (p : WittPerf k p) ^ t ∈ ESub p pb (n + 1) :=
        (ESub p pb (n + 1)).pow_mem (Subring.subset_closure (Or.inl (p_mem_WSub p (n + 1)))) t
      refine ⟨v + (p : WittPerf k p) ^ t * δ, (ESub p pb (n + 1)).add_mem hv_mem
        ((ESub p pb (n + 1)).mul_mem hp_mem hδ_mem), r', ?_⟩
      calc y - (v + (p : WittPerf k p) ^ t * δ)
          = (y - v) - (p : WittPerf k p) ^ t * δ := by ring
        _ = (p : WittPerf k p) ^ t * (r - δ) := by rw [hr]; ring
        _ = (p : WittPerf k p) ^ (t + 1) * r' := by rw [hr', pow_succ]; ring
  exact hstep n le_rfl

/-- The Cohen ring `CohenRing p pb ≤ WittVector p (PerfectClosure k p)`. -/
noncomputable def CohenRing (pb : PBasis' k p) : Subring (WittPerf k p) where
  carrier := { z : WittPerf k p | ∀ n : ℕ, 1 ≤ n →
    ∃ y ∈ ESub p pb n, ∃ r : WittPerf k p, z - y = (p : WittPerf k p) ^ n * r }
  zero_mem' := fun n _ => ⟨0, (ESub p pb n).zero_mem, 0, by simp⟩
  one_mem' := fun n _ => ⟨1, (ESub p pb n).one_mem, 0, by simp⟩
  add_mem' := by
    rintro z₁ z₂ hz₁ hz₂ n hn
    rcases hz₁ n hn with ⟨y₁, hy₁, r₁, h₁⟩
    rcases hz₂ n hn with ⟨y₂, hy₂, r₂, h₂⟩
    refine ⟨y₁ + y₂, (ESub p pb n).add_mem hy₁ hy₂, r₁ + r₂, ?_⟩
    linear_combination h₁ + h₂
  neg_mem' := by
    rintro z hz n hn
    rcases hz n hn with ⟨y, hy, r, h⟩
    refine ⟨-y, (ESub p pb n).neg_mem hy, -r, ?_⟩
    linear_combination -h
  mul_mem' := by
    rintro z₁ z₂ hz₁ hz₂ n hn
    rcases hz₁ n hn with ⟨y₁, hy₁, r₁, h₁⟩
    rcases hz₂ n hn with ⟨y₂, hy₂, r₂, h₂⟩
    refine ⟨y₁ * y₂, (ESub p pb n).mul_mem hy₁ hy₂,
      r₁ * y₂ + y₁ * r₂ + (p : WittPerf k p) ^ n * r₁ * r₂, ?_⟩
    have hz₁_eq : z₁ = y₁ + (p : WittPerf k p) ^ n * r₁ := by linear_combination h₁
    have hz₂_eq : z₂ = y₂ + (p : WittPerf k p) ^ n * r₂ := by linear_combination h₂
    rw [hz₁_eq, hz₂_eq]
    ring

/-- Every `z ∈ CohenRing p pb` has ALL its Witt coefficients in `Set.range (PerfectClosure.of k p)`. -/
lemma cohenRing_coeff_mem_range (pb : PBasis' k p) {z : WittPerf k p} (hz : z ∈ CohenRing p pb)
    (i : ℕ) : z.coeff i ∈ Set.range (PerfectClosure.of k p) := by
  rcases hz (i + 1) (Nat.succ_pos i) with ⟨y, hy_mem, r, hr⟩
  have hci : z.coeff i = y.coeff i := witt_coeff_eq_of_sub_eq_p_pow_mul p hr i (Nat.lt_succ_self i)
  rcases ESub_le_map_of p pb (i + 1) hy_mem with ⟨u, hu⟩
  refine ⟨u.coeff i, ?_⟩
  rw [hci, ← hu, WittVector.map_coeff]

/-- If `z ∈ CohenRing p pb` has `z.coeff 0 = 0`, then `z = p * w` for some `w ∈ CohenRing p pb`. -/
lemma cohenRing_div_p (pb : PBasis' k p) {z : WittPerf k p} (hz : z ∈ CohenRing p pb)
    (h0 : z.coeff 0 = 0) :
    ∃ w ∈ CohenRing p pb, z = (p : WittPerf k p) * w := by
  have hzp : ∃ w : WittPerf k p, z = (p : WittPerf k p) * w := by
    have := (witt_mem_p_pow_iff p 1 z).mpr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; exact h0)
    simpa using this
  rcases hzp with ⟨w, hw⟩
  refine ⟨w, ?_, hw⟩
  intro n hn
  rcases hz (n + 1) (by omega) with ⟨y, hy_mem, r, hr⟩
  have hy0 : y.coeff 0 = 0 := by
    have heq := witt_coeff_eq_of_sub_eq_p_pow_mul p hr 0 (Nat.zero_lt_succ n)
    exact heq.symm.trans h0
  rcases ESub_div_p p pb hy_mem hy0 with ⟨y', hy'_mem, hy'_eq⟩
  refine ⟨y', hy'_mem, r, ?_⟩
  have hp_ne : (p : WittPerf k p) ≠ 0 := by
    haveI : CharZero (WittPerf k p) := witt_charZero p
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_left_cancel₀ hp_ne
  calc (p : WittPerf k p) * (w - y')
      = z - y := by rw [hw, hy'_eq]; ring
    _ = (p : WittPerf k p) ^ (n + 1) * r := hr
    _ = (p : WittPerf k p) * ((p : WittPerf k p) ^ n * r) := by rw [pow_succ', mul_assoc]

/-- If `z ∈ CohenRing p pb` has `z.coeff 0 ≠ 0`, then `z` is a unit in `CohenRing p pb`. -/
lemma cohenRing_isUnit (pb : PBasis' k p) {z : WittPerf k p} (hz : z ∈ CohenRing p pb)
    (h0 : z.coeff 0 ≠ 0) :
    ∃ w ∈ CohenRing p pb, z * w = 1 := by
  rcases (witt_isUnit_iff p z).mpr h0 with ⟨u, hu⟩
  let zinv : WittPerf k p := (u⁻¹ : (WittPerf k p)ˣ)
  have hmul1 : z * zinv = 1 := by rw [← hu]; exact u.mul_inv
  refine ⟨zinv, ?_, hmul1⟩
  intro n hn
  rcases hz n hn with ⟨y, hy_mem, r, hr⟩
  have hy0 : y.coeff 0 = z.coeff 0 := (witt_coeff_eq_of_sub_eq_p_pow_mul p hr 0 (by omega)).symm
  rcases cohenRing_coeff_mem_range p pb hz 0 with ⟨a, ha⟩
  have ha_ne : a ≠ 0 := fun ha0 => h0 (by rw [← ha, ha0, map_zero])
  rcases ESub_surj_coeff_zero p pb n a⁻¹ with ⟨w₁, hw₁_mem, hw₁0⟩
  have h1yw_coeff0 : (1 - y * w₁).coeff 0 = 0 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_one, map_mul,
      WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, hy0, ← ha, hw₁0,
      ← map_mul, mul_inv_cancel₀ ha_ne, map_one, sub_self]
  have h1yw_p : ∃ s : WittPerf k p, 1 - y * w₁ = (p : WittPerf k p) * s := by
    have := (witt_mem_p_pow_iff p 1 (1 - y * w₁)).mpr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; exact h1yw_coeff0)
    simpa using this
  rcases h1yw_p with ⟨s, hs⟩
  let w_approx : WittPerf k p := w₁ * ∑ t ∈ Finset.range n, (1 - y * w₁) ^ t
  have hw_approx_mem : w_approx ∈ ESub p pb n :=
    (ESub p pb n).mul_mem hw₁_mem (Subring.sum_mem _ fun t _ =>
      Subring.pow_mem _ ((ESub p pb n).sub_mem (ESub p pb n).one_mem
        ((ESub p pb n).mul_mem hy_mem hw₁_mem)) t)
  have h1yw_n : 1 - y * w_approx = (p : WittPerf k p) ^ n * s ^ n := by
    have hgeom : (∑ t ∈ Finset.range n, (1 - y * w₁) ^ t) * (1 - (1 - y * w₁)) =
        1 - (1 - y * w₁) ^ n := geom_sum_mul_neg (1 - y * w₁) n
    have h1 : y * w_approx = 1 - (1 - y * w₁) ^ n := by
      calc y * w_approx = (∑ t ∈ Finset.range n, (1 - y * w₁) ^ t) * (1 - (1 - y * w₁)) := by
            dsimp [w_approx]; ring
        _ = 1 - (1 - y * w₁) ^ n := hgeom
    rw [h1, sub_sub_cancel, hs, mul_pow]
  refine ⟨w_approx, hw_approx_mem, zinv * (s ^ n - r * w_approx), ?_⟩
  have h1zw : 1 - z * w_approx = (p : WittPerf k p) ^ n * (s ^ n - r * w_approx) := by
    have hz_eq : z = y + (p : WittPerf k p) ^ n * r := by linear_combination hr
    calc 1 - z * w_approx
        = (1 - y * w_approx) - (p : WittPerf k p) ^ n * r * w_approx := by rw [hz_eq]; ring
      _ = (p : WittPerf k p) ^ n * (s ^ n - r * w_approx) := by rw [h1yw_n]; ring
  calc zinv - w_approx = zinv * (1 - z * w_approx) := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm zinv z, hmul1, one_mul]
    _ = (p : WittPerf k p) ^ n * (zinv * (s ^ n - r * w_approx)) := by rw [h1zw]; ring

/-- Every nonzero element of `CohenRing p pb` is `p ^ m * u` with `u` a unit of `CohenRing p pb`. -/
lemma cohenRing_exists_p_pow_mul_unit (pb : PBasis' k p) (z : CohenRing p pb) (hz : z ≠ 0) :
    ∃ (m : ℕ) (u : (CohenRing p pb)ˣ), z = (p : CohenRing p pb) ^ m * (u : CohenRing p pb) := by
  have hzW : z.1 ≠ 0 := fun h0 => hz (Subtype.ext h0)
  rcases WittVector.exists_eq_pow_p_mul z.1 hzW with ⟨m, uW, huW0, hz_eq⟩
  -- Prove by induction on `m` that `uW ∈ CohenRing p pb`
  have huW_mem : uW ∈ CohenRing p pb := by
    have hrec : ∀ t : ℕ, ∀ x : WittPerf k p, x ∈ CohenRing p pb →
        x = (p : WittPerf k p) ^ t * uW → uW ∈ CohenRing p pb := by
      intro t
      induction t with
      | zero => intro x hx h; simpa [h] using hx
      | succ s ih =>
        intro x hx h
        have hx0 : x.coeff 0 = 0 := by
          rw [h]; exact witt_p_pow_mul_coeff_zero p (s + 1) uW 0 (Nat.zero_lt_succ s)
        rcases cohenRing_div_p p pb hx hx0 with ⟨w, hw_mem, hw_eq⟩
        have hp_ne : (p : WittPerf k p) ≠ 0 := by
          haveI : CharZero (WittPerf k p) := witt_charZero p
          exact Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hw_pow : w = (p : WittPerf k p) ^ s * uW := by
          apply mul_left_cancel₀ hp_ne
          rw [← hw_eq, h, pow_succ', mul_assoc]
        exact ih w hw_mem hw_pow
    exact hrec m z.1 z.2 hz_eq
  rcases cohenRing_isUnit p pb huW_mem huW0 with ⟨vW, hvW_mem, hvW_mul⟩
  let u : (CohenRing p pb)ˣ :=
    { val := ⟨uW, huW_mem⟩
      inv := ⟨vW, hvW_mem⟩
      val_inv := Subtype.ext hvW_mul
      inv_val := Subtype.ext (by rw [mul_comm]; exact hvW_mul) }
  refine ⟨m, u, Subtype.ext ?_⟩
  simpa [u] using hz_eq

/-- `CohenRing p pb` has characteristic 0. -/
lemma cohenRing_charZero (pb : PBasis' k p) : CharZero (CohenRing p pb) := by
  have : CharZero (WittPerf k p) := witt_charZero p
  exact ⟨fun a b h => by simpa using congrArg Subtype.val h⟩

/-- `(p : CohenRing p pb)` is irreducible. -/
lemma cohenRing_p_irreducible (pb : PBasis' k p) : Irreducible (p : CohenRing p pb) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hc0 : ((u : CohenRing p pb).1).coeff 0 = 0 := by
      have := congrArg (fun x : CohenRing p pb => x.1.coeff 0) hu
      simpa [WittVector.coeff_p_zero] using this
    have h1 := congrArg (fun x : CohenRing p pb => WittVector.constantCoeff x.1) u.mul_inv
    simp only [Subring.coe_mul, OneMemClass.coe_one, map_mul, map_one,
      WittVector.constantCoeff_apply, hc0, zero_mul] at h1
    exact zero_ne_one h1
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hab
      haveI : CharZero (CohenRing p pb) := cohenRing_charZero p pb
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      haveI : CharZero (CohenRing p pb) := cohenRing_charZero p pb
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero hab
    rcases cohenRing_exists_p_pow_mul_unit p pb a ha0 with ⟨ma, ua, rfl⟩
    rcases cohenRing_exists_p_pow_mul_unit p pb b hb0 with ⟨mb, ub, rfl⟩
    have hsum : ma + mb = 1 := by
      have heq : (p : WittPerf k p) ^ 1 * (1 : WittPerf k p) =
          (p : WittPerf k p) ^ (ma + mb) * ((ua : CohenRing p pb).1 * (ub : CohenRing p pb).1) := by
        have hval := congrArg Subtype.val hab
        simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at hval
        calc (p : WittPerf k p) ^ 1 * 1 = (p : WittPerf k p) := by ring
          _ = (p : WittPerf k p) ^ ma * (ua : CohenRing p pb).1 *
                ((p : WittPerf k p) ^ mb * (ub : CohenRing p pb).1) := hval
          _ = (p : WittPerf k p) ^ (ma + mb) * ((ua : CohenRing p pb).1 * (ub : CohenRing p pb).1) := by
                rw [pow_add]; ring
      have hu_prod : ((ua : CohenRing p pb).1 * (ub : CohenRing p pb).1).coeff 0 ≠ 0 := by
        rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply]
        have hua0 : ((ua : CohenRing p pb).1).coeff 0 ≠ 0 :=
          (witt_isUnit_iff p _).mp (ua.isUnit.map (CohenRing p pb).subtype)
        have hub0 : ((ub : CohenRing p pb).1).coeff 0 ≠ 0 :=
          (witt_isUnit_iff p _).mp (ub.isUnit.map (CohenRing p pb).subtype)
        exact mul_ne_zero hua0 hub0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm0 : ma + mb = 0 := by omega
        rw [hm0, pow_zero, one_mul, pow_one, mul_one] at heq
        have hc0 := congrArg (fun w : WittPerf k p => w.coeff 0) heq
        rw [WittVector.coeff_p_zero] at hc0
        exact hu_prod hc0.symm
      · have hc1 := congrArg (fun w : WittPerf k p => w.coeff 1) heq
        rw [pow_one, mul_one, WittVector.coeff_p_one,
          witt_p_pow_mul_coeff_zero p (ma + mb) _ 1 hgt] at hc1
        exact one_ne_zero hc1
    rcases (by omega : ma = 0 ∨ mb = 0) with rfl | rfl
    · left; simp [ua.isUnit]
    · right; simp [ub.isUnit]

/-- `CohenRing p pb` is a Discrete Valuation Ring! -/
lemma cohenRing_dvr (pb : PBasis' k p) : IsDiscreteValuationRing (CohenRing p pb) := by
  rw [IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime]
  have hp_irred := cohenRing_p_irreducible p pb
  have hp_ne0 : (p : CohenRing p pb) ≠ 0 := hp_irred.ne_zero
  have hPID : IsPrincipalIdealRing (CohenRing p pb) := by
    refine ⟨fun J => ?_⟩
    by_cases hJ : J = ⊥
    · exact ⟨0, by simp [hJ]⟩
    · have hexJ : ∃ z ∈ J, z ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hJ (eq_bot_iff.mpr fun z hz => Ideal.mem_bot.mpr (hnone z hz))
      have hP : ∃ m : ℕ, (p : CohenRing p pb) ^ m ∈ J := by
        rcases hexJ with ⟨z, hzJ, hz0⟩
        rcases cohenRing_exists_p_pow_mul_unit p pb z hz0 with ⟨m, u, rfl⟩
        refine ⟨m, ?_⟩
        have : (p : CohenRing p pb) ^ m = ((p : CohenRing p pb) ^ m * (u : CohenRing p pb)) * (u⁻¹ : (CohenRing p pb)ˣ) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        rw [this]
        exact Ideal.mul_mem_right _ J hzJ
      let m := Nat.find hP
      have hm_mem : (p : CohenRing p pb) ^ m ∈ J := Nat.find_spec hP
      refine ⟨(p : CohenRing p pb) ^ m, le_antisymm ?_ ?_⟩
      · intro z hzJ
        rw [Ideal.mem_span_singleton]
        by_cases hz0 : z = 0
        · rw [hz0]; exact dvd_zero _
        · rcases cohenRing_exists_p_pow_mul_unit p pb z hz0 with ⟨n, u, rfl⟩
          have hn_mem : (p : CohenRing p pb) ^ n ∈ J := by
            have : (p : CohenRing p pb) ^ n = ((p : CohenRing p pb) ^ n * (u : CohenRing p pb)) * (u⁻¹ : (CohenRing p pb)ˣ) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
            rw [this]
            exact Ideal.mul_mem_right _ J hzJ
          have hmn : m ≤ n := Nat.find_min' hP hn_mem
          exact dvd_mul_of_dvd_left (pow_dvd_pow _ hmn) _
      · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hm_mem
  refine ⟨hPID, Ideal.span {(p : CohenRing p pb)}, ?_, ?_⟩
  · refine ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp_ne0, ?_⟩
    rw [Ideal.span_singleton_prime hp_ne0]
    refine ⟨hp_ne0, hp_irred.not_isUnit, fun a b hab => ?_⟩
    rcases hab with ⟨q, hq⟩
    have hmul0 : a.1.coeff 0 * b.1.coeff 0 = 0 := by
      have h1 := congrArg (fun x : CohenRing p pb => WittVector.constantCoeff x.1) hq
      simp only [Subring.coe_mul, Subring.coe_natCast, map_mul, WittVector.constantCoeff_apply,
        WittVector.coeff_p_zero, zero_mul] at h1
      exact h1
    rcases mul_eq_zero.mp hmul0 with ha0 | hb0
    · left
      rcases cohenRing_div_p p pb a.2 ha0 with ⟨w, hw_mem, hw_eq⟩
      exact ⟨⟨w, hw_mem⟩, Subtype.ext hw_eq⟩
    · right
      rcases cohenRing_div_p p pb b.2 hb0 with ⟨w, hw_mem, hw_eq⟩
      exact ⟨⟨w, hw_mem⟩, Subtype.ext hw_eq⟩
  · rintro P ⟨hP0, hPprime⟩
    obtain ⟨g, hg⟩ := hPID.principal P
    have hg0 : g ≠ 0 := fun h0 => hP0 (by simp [hg, h0])
    rcases cohenRing_exists_p_pow_mul_unit p pb g hg0 with ⟨m, u, rfl⟩
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      rw [hm0, pow_zero, one_mul] at hg
      exact hPprime.ne_top (by rw [hg, Ideal.span_singleton_eq_top]; exact u.isUnit)
    have hpm : (p : CohenRing p pb) ^ m ∈ P := by
      rw [hg, Ideal.mem_span_singleton]
      exact ⟨(u⁻¹ : (CohenRing p pb)ˣ), by rw [mul_assoc, Units.mul_inv, mul_one]⟩
    have hp_in_P : (p : CohenRing p pb) ∈ P := hPprime.mem_of_pow_mem m hpm
    apply le_antisymm
    · rw [hg, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ hm_ne0) _
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hp_in_P

/-- Surjectivity of `constantCoeff : CohenRing p pb → k` (every `x : k` lifts to `CohenRing p pb`). -/
lemma cohenRing_surj_residue (pb : PBasis' k p) (x : k) :
    ∃ z : CohenRing p pb, z.1.coeff 0 = PerfectClosure.of k p x := by
  -- Construct sequence `y n ∈ ESub p pb (n + 1)` with `y 0 .coeff 0 = ι x` and `y (n + 1) - y n ∈ p^(n+1) W`
  obtain ⟨y₀, hy₀_mem, hy₀_coeff⟩ := ESub_surj_coeff_zero p pb 1 x
  let seq : ∀ n : ℕ, { y : WittPerf k p // y ∈ ESub p pb (n + 1) } :=
    Nat.rec ⟨y₀, hy₀_mem⟩ fun n prev =>
      let h := ESub_approx_succ p pb (n + 1) prev.2
      ⟨h.choose, h.choose_spec.1⟩
  have hseq_diff : ∀ n : ℕ, ∃ r : WittPerf k p,
      (seq n).1 - (seq (n + 1)).1 = (p : WittPerf k p) ^ (n + 1) * r := fun n =>
    (ESub_approx_succ p pb (n + 1) (seq n).2).choose_spec.2
  have hseq_agree : ∀ {m n : ℕ}, m ≤ n → ∀ i < m + 1, (seq m).1.coeff i = (seq n).1.coeff i := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step t hmt ih =>
      intro i hi
      rw [ih i hi]
      rcases hseq_diff t with ⟨r, hr⟩
      exact witt_coeff_eq_of_sub_eq_p_pow_mul p hr i (lt_of_lt_of_le hi (Nat.succ_le_succ hmt))
  let z : WittPerf k p := WittVector.mk p (fun i => (seq i).1.coeff i)
  have hz_mem : z ∈ CohenRing p pb := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨(seq m).1, (seq m).2, ?_⟩
    rw [witt_mem_p_pow_iff p (m + 1) (z - (seq m).1)]
    intro i hi
    have htr : WittVector.truncate (m + 1) z = WittVector.truncate (m + 1) (seq m).1 := by
      ext ⟨j, hj⟩
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      simp only [z, WittVector.coeff_mk]
      exact hseq_agree (by omega : j ≤ m) j (Nat.lt_succ_self j)
    have hsub0 : WittVector.truncate (m + 1) (z - (seq m).1) = 0 := by
      rw [map_sub, htr, sub_self]
    have hci := congrArg (fun w : TruncatedWittVector p (m + 1) (PerfK k p) => w.coeff ⟨i, hi⟩) hsub0
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at hci
    exact hci
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  simp only [z, WittVector.coeff_mk]
  exact hy₀_coeff

/-- Cardinality of `CohenRing p pb` equals `(Cardinal.mk k) ^ ℵ₀`. -/
lemma cohenRing_card (pb : PBasis' k p) :
    Cardinal.mk (CohenRing p pb) = Cardinal.mk k ^ Cardinal.aleph0 := by
  apply le_antisymm
  · -- Upper bound: `CohenRing p pb ↪ (ℕ → k)` via `z ↦ fun i => ι⁻¹ (z.coeff i)`!
    let proj : CohenRing p pb → (ℕ → k) := fun z i =>
      (cohenRing_coeff_mem_range p pb z.2 i).choose
    have hproj_inj : Function.Injective proj := by
      intro z₁ z₂ h
      apply Subtype.ext
      ext i
      have hi : proj z₁ i = proj z₂ i := congrFun h i
      have h1 := (cohenRing_coeff_mem_range p pb z₁.2 i).choose_spec
      have h2 := (cohenRing_coeff_mem_range p pb z₂.2 i).choose_spec
      rw [← h1, ← h2]
      exact congrArg (PerfectClosure.of k p) hi
    calc Cardinal.mk (CohenRing p pb)
        ≤ Cardinal.mk (ℕ → k) := Cardinal.mk_le_of_injective hproj_inj
      _ = Cardinal.mk k ^ Cardinal.aleph0 := by
            rw [Cardinal.mk_arrow, Cardinal.mk_nat]
            simp only [Cardinal.lift_aleph0, Cardinal.lift_id']
  · -- Lower bound: `(ℕ → k) ↪ CohenRing p pb` via `p`-adic sum `a ↦ ∑_{j=0}^∞ lift(a j) * p ^ j`
    let liftK : k → CohenRing p pb := fun x => (cohenRing_surj_residue p pb x).choose
    have hliftK : ∀ x : k, (liftK x).1.coeff 0 = PerfectClosure.of k p x := fun x =>
      (cohenRing_surj_residue p pb x).choose_spec
    let partialSum (a : ℕ → k) (N : ℕ) : CohenRing p pb :=
      ∑ j ∈ Finset.range N, liftK (a j) * (p : CohenRing p pb) ^ j
    have hpartial_diff : ∀ (a : ℕ → k) {m n : ℕ}, m ≤ n →
        ∃ r : WittPerf k p, (partialSum a n).1 - (partialSum a m).1 = (p : WittPerf k p) ^ m * r := by
      intro a m n hmn
      refine ⟨∑ j ∈ Finset.Ico m n, (liftK (a j)).1 * (p : WittPerf k p) ^ (j - m), ?_⟩
      have hsplit := Finset.sum_range_add_sum_Ico (fun j => (liftK (a j)).1 * (p : WittPerf k p) ^ j) hmn
      have hsub : (partialSum a n).1 - (partialSum a m).1 =
          ∑ j ∈ Finset.Ico m n, (liftK (a j)).1 * (p : WittPerf k p) ^ j := by
        simp only [partialSum, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Subring.coe_pow,
          Subring.coe_natCast]
        linear_combination -hsplit
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : m ≤ j := (Finset.mem_Ico.mp hj).1
      calc (liftK (a j)).1 * (p : WittPerf k p) ^ j
          = (liftK (a j)).1 * (p : WittPerf k p) ^ (m + (j - m)) := by rw [Nat.add_sub_of_le hjm]
        _ = (p : WittPerf k p) ^ m * ((liftK (a j)).1 * (p : WittPerf k p) ^ (j - m)) := by
              rw [pow_add]; ring
    let embedW (a : ℕ → k) : WittPerf k p :=
      WittVector.mk p (fun i => (partialSum a (i + 1)).1.coeff i)
    have hembed_trunc : ∀ (a : ℕ → k) (N : ℕ),
        WittVector.truncate N (embedW a) = WittVector.truncate N (partialSum a N).1 := by
      intro a N
      ext ⟨i, hi⟩
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      simp only [embedW, WittVector.coeff_mk]
      rcases hpartial_diff a (by omega : i + 1 ≤ N) with ⟨r, hr⟩
      exact (witt_coeff_eq_of_sub_eq_p_pow_mul p hr i (Nat.lt_succ_self i)).symm
    have hembed_mem : ∀ a : ℕ → k, embedW a ∈ CohenRing p pb := by
      intro a n hn
      rcases (partialSum a n).2 n hn with ⟨y, hy_mem, r₁, hr₁⟩
      have hdiff_p : ∃ r₂ : WittPerf k p, embedW a - (partialSum a n).1 = (p : WittPerf k p) ^ n * r₂ := by
        rw [witt_mem_p_pow_iff p n]
        intro i hi
        have htr : WittVector.truncate n (embedW a - (partialSum a n).1) = 0 := by
          rw [map_sub, hembed_trunc a n, sub_self]
        have hci := congrArg (fun w : TruncatedWittVector p n (PerfK k p) => w.coeff ⟨i, hi⟩) htr
        rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at hci
        exact hci
      rcases hdiff_p with ⟨r₂, hr₂⟩
      refine ⟨y, hy_mem, r₁ + r₂, ?_⟩
      linear_combination hr₁ + hr₂
    let embed : (ℕ → k) → CohenRing p pb := fun a => ⟨embedW a, hembed_mem a⟩
    have hembed_inj : Function.Injective embed := by
      intro a b hab
      by_contra hne
      have hex : ∃ n : ℕ, a n ≠ b n := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let n := Nat.find hex
      have han_ne : a n ≠ b n := Nat.find_spec hex
      have hprev : ∀ j < n, a j = b j := fun j hj => by
        by_contra h; exact Nat.find_min hex hj h
      have htr : WittVector.truncate (n + 1) (partialSum a (n + 1)).1 =
          WittVector.truncate (n + 1) (partialSum b (n + 1)).1 := by
        rw [← hembed_trunc a (n + 1), ← hembed_trunc b (n + 1)]
        exact congrArg (fun x : CohenRing p pb => WittVector.truncate (n + 1) x.1) hab
      have hsum_eq : (partialSum a n).1 = (partialSum b n).1 := by
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hprev j (Finset.mem_range.mp hj)]
      have hdiff_eq : (partialSum a (n + 1)).1 - (partialSum b (n + 1)).1 =
          (p : WittPerf k p) ^ n * ((liftK (a n)).1 - (liftK (b n)).1) := by
        have ha1 : (partialSum a (n + 1)).1 =
            (partialSum a n).1 + (liftK (a n)).1 * (p : WittPerf k p) ^ n := by
          simp only [partialSum, Finset.sum_range_succ, Subring.coe_add, Subring.coe_mul,
            Subring.coe_pow, Subring.coe_natCast]
        have hb1 : (partialSum b (n + 1)).1 =
            (partialSum b n).1 + (liftK (b n)).1 * (p : WittPerf k p) ^ n := by
          simp only [partialSum, Finset.sum_range_succ, Subring.coe_add, Subring.coe_mul,
            Subring.coe_pow, Subring.coe_natCast]
        rw [ha1, hb1, hsum_eq]
        ring
      have hdiv : ∃ r : WittPerf k p,
          (partialSum a (n + 1)).1 - (partialSum b (n + 1)).1 = (p : WittPerf k p) ^ (n + 1) * r := by
        rw [witt_mem_p_pow_iff p (n + 1)]
        intro i hi
        have h0 : WittVector.truncate (n + 1) ((partialSum a (n + 1)).1 - (partialSum b (n + 1)).1) = 0 := by
          rw [map_sub, htr, sub_self]
        have hci := congrArg (fun w : TruncatedWittVector p (n + 1) (PerfK k p) => w.coeff ⟨i, hi⟩) h0
        rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at hci
        exact hci
      rcases hdiv with ⟨r, hr⟩
      have hp_ne : (p : WittPerf k p) ^ n ≠ 0 := by
        haveI : CharZero (WittPerf k p) := witt_charZero p
        exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hcancel : (liftK (a n)).1 - (liftK (b n)).1 = (p : WittPerf k p) * r := by
        apply mul_left_cancel₀ hp_ne
        rw [← hdiff_eq, hr, pow_succ, mul_assoc]
      have hc0 := congrArg (fun w : WittPerf k p => w.coeff 0) hcancel
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply, hliftK (a n), hliftK (b n), ← map_sub] at hc0
      have hr0 : ((p : WittPerf k p) * r).coeff 0 = 0 := by
        simpa using witt_p_pow_mul_coeff_zero p 1 r 0 (Nat.zero_lt_one)
      rw [hr0] at hc0
      exact han_ne (sub_eq_zero.mp ((PerfectClosure.of k p).injective (hc0.trans (map_zero _).symm)))
    calc Cardinal.mk k ^ Cardinal.aleph0
        = Cardinal.mk (ℕ → k) := by
            rw [Cardinal.mk_arrow, Cardinal.mk_nat]
            simp only [Cardinal.lift_aleph0, Cardinal.lift_id']
      _ ≤ Cardinal.mk (CohenRing p pb) := Cardinal.mk_le_of_injective hembed_inj

end CohenRingSection





section GhostAndEisenstein


/-- In any commutative ring `R` with an ideal `I` containing `(p : R)` (for prime `p`),
    if `x - y ∈ I`, then `x ^ (p ^ r) - y ^ (p ^ r) ∈ I ^ (r + 1)` for all `r : ℕ`. -/
lemma sub_pow_p_pow_mem_ideal_pow {R : Type u} [CommRing R] {I : Ideal R}
    {p : ℕ} [hp : Fact (Nat.Prime p)] (hpI : (p : R) ∈ I) {x y : R} (hxy : x - y ∈ I) :
    ∀ r : ℕ, x ^ (p ^ r) - y ^ (p ^ r) ∈ I ^ (r + 1) := by
  intro r
  induction r with
  | zero =>
    simpa using hxy
  | succ t ih =>
    set a := y ^ (p ^ t)
    set δ := x ^ (p ^ t) - y ^ (p ^ t)
    have hx_eq : x ^ (p ^ t) = a + δ := by dsimp [a, δ]; ring
    have hpow : x ^ (p ^ (t + 1)) - y ^ (p ^ (t + 1)) = (a + δ) ^ p - a ^ p := by
      rw [pow_succ, pow_mul, pow_mul, hx_eq]
    rw [hpow, add_pow]
    have hsplit : ∑ m ∈ Finset.range (p + 1), a ^ m * δ ^ (p - m) * (p.choose m : R) - a ^ p =
        ∑ m ∈ Finset.range p, a ^ m * δ ^ (p - m) * (p.choose m : R) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hsplit]
    apply Ideal.sum_mem
    intro m hm
    have hm_lt : m < p := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have h1 : δ ^ p ∈ (I ^ (t + 1)) ^ p := Ideal.pow_mem_pow ih p
      rw [← pow_mul] at h1
      have hle : I ^ ((t + 1) * p) ≤ I ^ (t + 2) := by
        apply Ideal.pow_le_pow_right
        have := hp.out.two_le
        nlinarith
      exact hle h1
    · have hp_dvd : p ∣ p.choose m := hp.out.dvd_choose_self hm0 hm_lt
      rcases hp_dvd with ⟨c, hc⟩
      have hchoose_mem : (p.choose m : R) ∈ I := by
        rw [hc, Nat.cast_mul]
        exact Ideal.mul_mem_right (c : R) I hpI
      have hδ_pow : δ ^ (p - m) ∈ I ^ (t + 1) := by
        have hpos : 1 ≤ p - m := by omega
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hpos
        have h1 : δ ^ (p - m) = δ * δ ^ s := by rw [hs, pow_add, pow_one]
        rw [h1]
        exact Ideal.mul_mem_right _ _ ih
      have hprod : (p.choose m : R) * δ ^ (p - m) ∈ I ^ (t + 2) := by
        have hmul := Ideal.mul_mem_mul hchoose_mem hδ_pow
        have hpow_eq : I * I ^ (t + 1) = I ^ (t + 2) := (pow_succ' I (t + 1)).symm
        rwa [hpow_eq] at hmul
      have hrew : a ^ m * δ ^ (p - m) * (p.choose m : R) =
          a ^ m * ((p.choose m : R) * δ ^ (p - m)) := by ring
      rw [hrew]
      exact Ideal.mul_mem_left _ (a ^ m) hprod

/-- If `I ^ e = ⊥` and `(p : R) ∈ I`, then `WittVector.ghostComponent e` on `WittVector p R`
    depends only on the residues modulo `I` of the coordinates! -/
lemma ghostComponent_eq_of_sub_mem {R : Type u} [CommRing R] {I : Ideal R}
    {p : ℕ} [hp : Fact (Nat.Prime p)] {e : ℕ}
    (hpI : (p : R) ∈ I) (hIe : I ^ e = ⊥)
    {x y : WittVector p R} (hxy : ∀ i : ℕ, x.coeff i - y.coeff i ∈ I) :
    WittVector.ghostComponent e x = WittVector.ghostComponent e y := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X]
  by_cases hie : i = e
  · rw [hie]
    have hpe : (p : R) ^ e = 0 := by
      have hmem : (p : R) ^ e ∈ I ^ e := Ideal.pow_mem_pow hpI e
      rw [hIe] at hmem
      exact Ideal.mem_bot.mp hmem
    rw [hpe, zero_mul, zero_mul]
  · have hpi : (p : R) ^ i ∈ I ^ i := Ideal.pow_mem_pow hpI i
    have hsub := sub_pow_p_pow_mem_ideal_pow hpI (hxy i) (e - i)
    have hmul := Ideal.mul_mem_mul hpi hsub
    rw [← pow_add] at hmul
    have hle : I ^ (i + (e - i + 1)) ≤ I ^ e := Ideal.pow_le_pow_right (by omega)
    have h0 : (p : R) ^ i * (x.coeff i ^ p ^ (e - i) - y.coeff i ^ p ^ (e - i)) = 0 :=
      Ideal.mem_bot.mp (hIe ▸ hle hmul)
    linear_combination h0

/-- Induced ring homomorphism `WittVector p (R ⧸ I) →+* R` via `WittVector.ghostComponent e`
    whenever `(p : R) ∈ I` and `I ^ e = ⊥`. -/
noncomputable def wittQuotToRing {R : Type u} [CommRing R] {I : Ideal R}
    {p : ℕ} [hp : Fact (Nat.Prime p)] {e : ℕ}
    (hpI : (p : R) ∈ I) (hIe : I ^ e = ⊥) :
    WittVector p (R ⧸ I) →+* R :=
  let liftI : (R ⧸ I) → R := fun a => (Ideal.Quotient.mk_surjective a).choose
  let liftVec : WittVector p (R ⧸ I) → WittVector p R := fun u =>
    WittVector.mk p (fun i => liftI (u.coeff i))
  have hlift_map : ∀ u : WittVector p (R ⧸ I),
      WittVector.map (Ideal.Quotient.mk I) (liftVec u) = u := by
    intro u; ext i
    rw [WittVector.map_coeff]
    exact (Ideal.Quotient.mk_surjective (u.coeff i)).choose_spec
  have hcompat : ∀ x y : WittVector p R,
      WittVector.map (Ideal.Quotient.mk I) x = WittVector.map (Ideal.Quotient.mk I) y →
      WittVector.ghostComponent e x = WittVector.ghostComponent e y := by
    intro x y h
    apply ghostComponent_eq_of_sub_mem hpI hIe
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hi := congrArg (fun w : WittVector p (R ⧸ I) => w.coeff i) h
    simpa [WittVector.map_coeff] using hi
  { toFun := fun u => WittVector.ghostComponent e (liftVec u)
    map_zero' := by
      have h0 : WittVector.map (Ideal.Quotient.mk I) (liftVec 0) =
          WittVector.map (Ideal.Quotient.mk I) 0 := by rw [hlift_map, map_zero]
      rw [hcompat _ _ h0, map_zero]
    map_one' := by
      have h1 : WittVector.map (Ideal.Quotient.mk I) (liftVec 1) =
          WittVector.map (Ideal.Quotient.mk I) 1 := by rw [hlift_map, map_one]
      rw [hcompat _ _ h1, map_one]
    map_add' := fun u v => by
      have hadd : WittVector.map (Ideal.Quotient.mk I) (liftVec (u + v)) =
          WittVector.map (Ideal.Quotient.mk I) (liftVec u + liftVec v) := by
        rw [hlift_map, map_add, hlift_map, hlift_map]
      rw [hcompat _ _ hadd, map_add]
    map_mul' := fun u v => by
      have hmul : WittVector.map (Ideal.Quotient.mk I) (liftVec (u * v)) =
          WittVector.map (Ideal.Quotient.mk I) (liftVec u * liftVec v) := by
        rw [hlift_map, map_mul, hlift_map, hlift_map]
      rw [hcompat _ _ hmul, map_mul] }

lemma wittQuotToRing_map {R : Type u} [CommRing R] {I : Ideal R}
    {p : ℕ} [hp : Fact (Nat.Prime p)] {e : ℕ}
    (hpI : (p : R) ∈ I) (hIe : I ^ e = ⊥) (v : WittVector p R) :
    wittQuotToRing hpI hIe (WittVector.map (Ideal.Quotient.mk I) v) =
      WittVector.ghostComponent e v := by
  dsimp [wittQuotToRing]
  apply ghostComponent_eq_of_sub_mem hpI hIe
  intro i
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, WittVector.coeff_mk]
  exact (Ideal.Quotient.mk_surjective ((WittVector.map (Ideal.Quotient.mk I) v).coeff i)).choose_spec.trans
    (WittVector.map_coeff _ v i)

/-- Quotient of a `CharZero` DVR `C` (with uniformizer `p`) by a monic Eisenstein polynomial
    `f = X ^ d - C p * g` (`1 ≤ d`, `g.natDegree < d`, `IsUnit (g.coeff 0)`) is a `CharZero` DVR
    with uniformizer `ϖ = AdjoinRoot.root f` and the same infinite cardinality as `C`. -/
theorem eisenstein_dvr {C : Type u} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    [CharZero C] {p : C} (hp_irred : Irreducible p)
    {d : ℕ} (hd : 1 ≤ d) {g : Polynomial C}
    (hg_deg : ∀ n, d ≤ n → g.coeff n = 0) (hg0 : IsUnit (g.coeff 0))
    (hC_inf : Cardinal.aleph0 ≤ Cardinal.mk C) :
    let f : Polynomial C := Polynomial.X ^ d - Polynomial.C p * g
    let V := AdjoinRoot f
    ∃ (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V),
      Irreducible (AdjoinRoot.root f) ∧
      Cardinal.mk V = Cardinal.mk C := by
  let f : Polynomial C := Polynomial.X ^ d - Polynomial.C p * g
  let V := AdjoinRoot f
  let P : Ideal C := Ideal.span {p}
  have hp_ne0 : p ≠ 0 := hp_irred.ne_zero
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hp_ne0).mpr hp_prime
  have hP_max : P.IsMaximal := by
    have huniq := (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime C).mp inferInstance
    have hM_max := IsLocalRing.maximalIdeal.isMaximal C
    have hM_ne : IsLocalRing.maximalIdeal C ≠ ⊥ := by
      intro hbot
      have : p ∈ IsLocalRing.maximalIdeal C := (IsLocalRing.mem_maximalIdeal p).mpr hp_irred.not_isUnit
      rw [hbot, Ideal.mem_bot] at this
      exact hp_ne0 this
    have hP_eq : P = IsLocalRing.maximalIdeal C :=
      huniq.2.unique ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp_ne0, hP_prime⟩
        ⟨hM_ne, hM_max.isPrime⟩
    exact hP_eq ▸ hM_max
  -- Compute coefficients and degree of `f`
  have hf_coeff : ∀ n : ℕ, f.coeff n = (if n = d then 1 else 0) - p * g.coeff n := by
    intro n
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hf_monic : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg : f.natDegree = d := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        rw [hf_coeff, if_neg (by omega), hg_deg n (by omega), mul_zero, sub_zero]
      · rw [hf_coeff, if_pos rfl, hg_deg d le_rfl, mul_zero, sub_zero]
        exact one_ne_zero
    rw [hdeg, hf_coeff, if_pos rfl, hg_deg d le_rfl, mul_zero, sub_zero]
  have hf_deg : f.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [hf_coeff, if_neg (by omega), hg_deg n (by omega), mul_zero, sub_zero]
    · rw [hf_coeff, if_pos rfl, hg_deg d le_rfl, mul_zero, sub_zero]
      exact one_ne_zero
  have hf_degree : f.degree = d := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
  -- Eisenstein criterion proves `Irreducible f`!
  have hf_irred : Irreducible f := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
    · rw [hf_monic.leadingCoeff]
      exact fun h1 => hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    · intro n hn
      rw [hf_degree] at hn
      have hn_lt : n < d := WithBot.coe_lt_coe.mp hn
      rw [hf_coeff, if_neg (ne_of_lt hn_lt), zero_sub]
      exact P.neg_mem (Ideal.mul_mem_right (g.coeff n) P (Ideal.subset_span rfl))
    · rw [hf_degree]
      exact WithBot.coe_lt_coe.mpr (by omega : 0 < d)
    · rw [hf_coeff, if_neg (by omega), zero_sub, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      rintro ⟨c, hc⟩
      have h1 : p * (-(g.coeff 0)) = p * (p * c) := by
        calc p * (-(g.coeff 0)) = -(p * g.coeff 0) := by ring
          _ = p ^ 2 * c := hc
          _ = p * (p * c) := by ring
      have h2 : -(g.coeff 0) = p * c := mul_left_cancel₀ hp_ne0 h1
      have hu : IsUnit (p * c) := by rw [← h2]; exact hg0.neg
      exact hp_irred.not_isUnit (isUnit_of_mul_isUnit_left hu)
    · exact hf_monic.isPrimitive
  have hf_prime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irred
  have hV_domain : IsDomain V := by
    have hprime_ideal : (Ideal.span {f}).IsPrime :=
      (Ideal.span_singleton_prime hf_monic.ne_zero).mpr hf_prime
    exact Ideal.Quotient.isDomain (Ideal.span {f})
  -- `AdjoinRoot.of f : C →+* V` is injective (since `f` is monic of degree `d ≥ 1`)
  have hof_inj : Function.Injective (AdjoinRoot.of f) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hdvd : f ∣ Polynomial.C c :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
    by_contra hc0
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hc0)
    rw [hf_deg, Polynomial.natDegree_C] at hle
    omega
  have hV_charZero : CharZero V :=
    ⟨fun a b h => Nat.cast_injective (hof_inj (by simpa using h))⟩
  -- Every element of `V` is a `C`-linear combination of `1, ϖ, ..., ϖ ^ (d - 1)` (with unique coeffs!)
  let ϖ : V := AdjoinRoot.root f
  let hbasis_equiv : (Fin d → C) ≃ V :=
    { toFun := fun c => ∑ i : Fin d, AdjoinRoot.of f (c i) * ϖ ^ i.1
      invFun := fun v i => (AdjoinRoot.modByMonicHom hf_monic v).coeff i.1
      left_inv := fun c => by
        ext i
        dsimp only
        let Q : Polynomial C := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ j.1
        have hQ_mk : AdjoinRoot.mk f Q = ∑ j : Fin d, AdjoinRoot.of f (c j) * ϖ ^ j.1 := by
          simp only [Q, map_sum, map_mul, map_pow]
          rfl
        have hQ_deg : Q.degree < f.degree := by
          rw [hf_degree, Polynomial.degree_lt_iff_coeff_zero]
          intro m hm
          simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
        have hmod : AdjoinRoot.modByMonicHom hf_monic (AdjoinRoot.mk f Q) = Q := by
          rw [AdjoinRoot.modByMonicHom_mk, Polynomial.modByMonic_eq_self_iff hf_monic |>.mpr hQ_deg]
        rw [← hQ_mk, hmod]
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; rw [if_neg (Fin.val_inj.ne.mpr hne.symm)]
        · intro h; exact (h (Finset.mem_univ i)).elim
      right_inv := fun v => by
        dsimp only
        obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective v
        set R := Q %ₘ f
        have hR_deg : R.natDegree < d := by
          by_cases hR0 : R = 0
          · rw [hR0, Polynomial.natDegree_zero]; omega
          · have hlt := Polynomial.degree_modByMonic_lt Q hf_monic
            rw [Polynomial.degree_eq_natDegree hR0, hf_degree] at hlt
            exact WithBot.coe_lt_coe.mp hlt
        have hR_sum : R = ∑ i : Fin d, Polynomial.C (R.coeff i.1) * Polynomial.X ^ i.1 := by
          ext n
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          by_cases hn : n < d
          · rw [Finset.sum_eq_single ⟨n, hn⟩]
            · simp
            · intro j _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · intro j _; rw [if_neg (by omega)]
        have hmk_eq : AdjoinRoot.mk f Q = AdjoinRoot.mk f R := by
          have hdiv := Polynomial.modByMonic_add_div Q f
          have := congrArg (AdjoinRoot.mk f) hdiv
          simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
          exact this.symm
        rw [AdjoinRoot.modByMonicHom_mk, hmk_eq]
        conv_rhs => rw [hR_sum]
        simp only [map_sum, map_mul, map_pow]
        rfl }
  -- Cardinality of `V` equals `Cardinal.mk C`
  have hV_card : Cardinal.mk V = Cardinal.mk C := by
    rw [← Cardinal.mk_congr hbasis_equiv]
    have hpow : ∀ n : ℕ, 1 ≤ n → Cardinal.mk (Fin n → C) = Cardinal.mk C := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have e1 : (Fin 1 → C) ≃ C :=
            { toFun := fun f => f 0
              invFun := fun c _ => c
              left_inv := fun f => by ext i; fin_cases i; rfl
              right_inv := fun _ => rfl }
          exact Cardinal.mk_congr e1
        | succ r =>
          have e : (Fin (r + 2) → C) ≃ C × (Fin (r + 1) → C) :=
            { toFun := fun f => (f 0, fun i => f i.succ)
              invFun := fun p => Fin.cons p.1 p.2
              left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
              right_inv := fun ⟨a, g⟩ => by ext <;> rfl }
          rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id', Cardinal.lift_id', ih (by omega)]
          exact Cardinal.mul_eq_self hC_inf
    exact hpow d hd
  -- `V / (ϖ) ≃+* C / (p)`, so `(ϖ)` is a maximal ideal of `V`!
  let qC : C →+* C ⧸ P := Ideal.Quotient.mk P
  let toRes : V →+* C ⧸ P := AdjoinRoot.lift qC 0 (by
    rw [← Polynomial.eval_map]
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, zero_pow (by omega : d ≠ 0), zero_sub]
    have hp0 : qC p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hp0, zero_mul, neg_zero])
  have htoRes_surj : Function.Surjective toRes := by
    intro y
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨AdjoinRoot.of f c, AdjoinRoot.lift_of _⟩
  have htoRes_ker : RingHom.ker toRes = Ideal.span {ϖ} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨c, rfl⟩ := hbasis_equiv.surjective v
      have h0 : toRes (hbasis_equiv c) = 0 := hv
      have hsum_res : toRes (hbasis_equiv c) = qC (c ⟨0, hd⟩) := by
        simp only [hbasis_equiv, Equiv.coe_fn_mk, map_sum, map_mul, map_pow, toRes]
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · rw [pow_zero, mul_one, AdjoinRoot.lift_of]
        · intro i _ hne
          have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
          rw [AdjoinRoot.lift_root, zero_pow hi0, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_res] at h0
      have hc0_mem : c ⟨0, hd⟩ ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [Ideal.mem_span_singleton] at hc0_mem
      rcases hc0_mem with ⟨t, ht⟩
      -- Show `AdjoinRoot.of f p ∈ Ideal.span {ϖ}` because `ϖ ^ d = AdjoinRoot.of f p * g(ϖ)`?
      -- Wait: even simpler! `hbasis_equiv c = of(p * t) + ϖ * (...)` AND `of p = ϖ ^ d * g(ϖ)⁻¹`?
      -- Hold on: we don't know `g(ϖ)` is a unit yet!
      -- Instead, check `ker toRes` directly: `toRes (AdjoinRoot.mk f Q) = qC (Q.eval 0) = qC (Q.coeff 0)`!
      -- So `Q.coeff 0 = p * t`, hence `Q = C(p * t) + X * Q₁`!
      -- WAIT: Is `of p ∈ Ideal.span {ϖ}`?!
      -- `f = X ^ d - C p * g`, so `ϖ ^ d = of p * g(ϖ) = of p * (of(g.coeff 0) + ϖ * g₁(ϖ))`!
      -- Since `IsUnit (g.coeff 0)`, `of (g.coeff 0)` IS a unit in `V`!
      -- So `of p * of (g.coeff 0) = ϖ ^ d - of p * ϖ * g₁(ϖ) ∈ Ideal.span {ϖ}`!!
      -- Multiply by `of (g.coeff 0)⁻¹` → `of p ∈ Ideal.span {ϖ}`!!
      -- OH!! GENIUS!! ZERO NEED FOR `g(ϖ)` TO BE A UNIT!!
      have hof_p_mem : AdjoinRoot.of f p ∈ Ideal.span {ϖ} := by
        have hfroot : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
        have hg_split : g = Polynomial.C (g.coeff 0) + Polynomial.X * g.divX := by
          have := Polynomial.X_mul_divX_add g
          linear_combination -this
        have hg_mk : AdjoinRoot.mk f g = AdjoinRoot.of f (g.coeff 0) + ϖ * AdjoinRoot.mk f g.divX := by
          conv_lhs => rw [hg_split]
          rw [map_add, map_mul]
          rfl
        have hf_eq : ϖ ^ d - AdjoinRoot.of f p * (AdjoinRoot.of f (g.coeff 0) +
            ϖ * AdjoinRoot.mk f g.divX) = 0 := by
          have h1 : AdjoinRoot.mk f f = ϖ ^ d - AdjoinRoot.of f p * AdjoinRoot.mk f g := by
            simp only [f, map_sub, map_pow, map_mul]
            rfl
          rw [← hg_mk, ← h1, hfroot]
        have hmul_in : AdjoinRoot.of f p * AdjoinRoot.of f (g.coeff 0) ∈ Ideal.span {ϖ} := by
          have heq : AdjoinRoot.of f p * AdjoinRoot.of f (g.coeff 0) =
              ϖ * (ϖ ^ (d - 1) - AdjoinRoot.of f p * AdjoinRoot.mk f g.divX) := by
            have hpow : ϖ * ϖ ^ (d - 1) = ϖ ^ d := by
              rw [← pow_succ', Nat.sub_add_cancel hd]
            linear_combination -hf_eq - hpow
          rw [heq, Ideal.mem_span_singleton]
          exact dvd_mul_right ϖ _
        rcases hg0 with ⟨u, hu⟩
        have h1 : AdjoinRoot.of f p = (AdjoinRoot.of f p * AdjoinRoot.of f (g.coeff 0)) *
            AdjoinRoot.of f (u⁻¹ : Cˣ) := by
          rw [mul_assoc, ← map_mul, ← hu, Units.mul_inv, map_one, mul_one]
        rw [h1]
        exact Ideal.mul_mem_right _ _ hmul_in
      -- Now `hbasis_equiv c = of(p * t) + ∑_{i > 0} of(c i) * ϖ ^ i ∈ Ideal.span {ϖ}`!
      have hsplit_sum : hbasis_equiv c = AdjoinRoot.of f (c ⟨0, hd⟩) +
          ∑ i ∈ Finset.univ.erase ⟨0, hd⟩, AdjoinRoot.of f (c i) * ϖ ^ i.1 := by
        simp only [hbasis_equiv, Equiv.coe_fn_mk]
        symm
        rw [← Finset.add_sum_erase Finset.univ (fun i : Fin d => AdjoinRoot.of f (c i) * ϖ ^ i.1)
          (Finset.mem_univ ⟨0, hd⟩)]
        simp
      rw [hsplit_sum, ht, map_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ hof_p_mem
      · apply Ideal.sum_mem
        intro i hi
        have hi0 : i.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr (dvd_pow_self ϖ hi0))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show toRes ϖ = 0
      exact AdjoinRoot.lift_root _
  let _ : Field (C ⧸ P) := Ideal.Quotient.field P
  have hϖ_max : (Ideal.span {ϖ}).IsMaximal := by
    rw [← htoRes_ker, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    let e := RingHom.quotientKerEquivOfSurjective htoRes_surj
    refine ⟨⟨0, 1, fun h => zero_ne_one (α := C ⧸ P) (by simpa using congrArg e h)⟩, mul_comm, fun {a} ha => ?_⟩
    have hea : e a ≠ 0 := fun h => ha (e.injective (h.trans (map_zero e).symm))
    exact ⟨e.symm (e a)⁻¹, e.injective (by rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ hea, map_one])⟩
  -- Prove `V` is a local ring: every maximal ideal `M` of `V` equals `Ideal.span {ϖ}`!
  have hV_local : IsLocalRing V := by
    apply IsLocalRing.of_unique_max_ideal
    refine ⟨Ideal.span {ϖ}, hϖ_max, fun M hM => ?_⟩
    -- Show `AdjoinRoot.of f p ∈ M`
    have hp_in_M : AdjoinRoot.of f p ∈ M := by
      let _ : Field (V ⧸ M) := Ideal.Quotient.field M
      by_contra hp_notM
      let φ : C →+* V ⧸ M := (Ideal.Quotient.mk M).comp (AdjoinRoot.of f)
      have hφ_p_ne : φ p ≠ 0 := fun h0 => hp_notM (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      -- `ker φ` is a prime ideal of the DVR `C` not containing `p`, so `ker φ = ⊥`!
      have hker_prime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
      have hker_bot : RingHom.ker φ = ⊥ := by
        by_contra hne
        have huniq := (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime C).mp inferInstance
        have heq_P : RingHom.ker φ = P :=
          huniq.2.unique ⟨hne, hker_prime⟩
            ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp_ne0, hP_prime⟩
        have : p ∈ RingHom.ker φ := heq_P ▸ Ideal.subset_span rfl
        exact hφ_p_ne this
      have hφ_inj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ).mpr hker_bot
      -- `V ⧸ M` is already a finite `C`-algebra via `Ideal.Quotient.algebra C`, so `(φ p)⁻¹` is integral over `C`!
      have : Module.Finite C (V ⧸ M) := by
        rw [Module.finite_def]
        refine ⟨Finset.univ.image (fun i : Fin d => Ideal.Quotient.mk M (ϖ ^ i.1)), ?_⟩
        rw [eq_top_iff]
        intro y _
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨c, rfl⟩ := hbasis_equiv.surjective v
        simp only [hbasis_equiv, Equiv.coe_fn_mk, map_sum, map_mul]
        apply Submodule.sum_mem
        intro i _
        have hsmul : Ideal.Quotient.mk M (AdjoinRoot.of f (c i)) * Ideal.Quotient.mk M (ϖ ^ i.1) =
            c i • Ideal.Quotient.mk M (ϖ ^ i.1) := (Algebra.smul_def (c i) _).symm
        rw [hsmul]
        exact Submodule.smul_mem _ (c i) (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have : Algebra.IsIntegral C (V ⧸ M) := Algebra.IsIntegral.of_finite C (V ⧸ M)
      have hint : IsIntegral C ((φ p)⁻¹) := Algebra.IsIntegral.isIntegral _
      rcases hint with ⟨Q, hQ_monic, hQ_eval⟩
      change Polynomial.eval₂ φ (φ p)⁻¹ Q = 0 at hQ_eval
      -- Multiply `Q((φ p)⁻¹) = 0` by `(φ p) ^ Q.natDegree`
      let m := Q.natDegree
      have hmul : φ (p ^ m) * Polynomial.eval₂ φ (φ p)⁻¹ Q = 0 := by rw [hQ_eval, mul_zero]
      have hsum_eq : φ (p ^ m) * Polynomial.eval₂ φ (φ p)⁻¹ Q =
          φ (1 + p * ∑ i ∈ Finset.range m, Q.coeff i * p ^ (m - 1 - i)) := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ,
          hQ_monic.coeff_natDegree, map_one, one_mul, map_pow, ← mul_pow,
          mul_inv_cancel₀ hφ_p_ne, one_pow, map_add, map_one, map_mul, map_sum,
          Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        rw [map_mul, map_pow]
        have hexp : (φ p) ^ m * ((φ p)⁻¹) ^ i = (φ p) ^ (m - i) := by
          have : m = (m - i) + i := by omega
          conv_lhs => rw [this, pow_add]
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hφ_p_ne, one_pow, mul_one]
        have hexp2 : (φ p) * (φ p) ^ (m - 1 - i) = (φ p) ^ (m - i) := by
          rw [← pow_succ', show m - 1 - i + 1 = m - i by omega]
        calc (φ p) ^ m * (φ (Q.coeff i) * (φ p)⁻¹ ^ i)
            = φ (Q.coeff i) * ((φ p) ^ m * (φ p)⁻¹ ^ i) := by ring
          _ = φ (Q.coeff i) * (φ p) ^ (m - i) := by rw [hexp]
          _ = φ p * (φ (Q.coeff i) * (φ p) ^ (m - 1 - i)) := by rw [← hexp2]; ring
      rw [hsum_eq] at hmul
      have h1_eq : 1 + p * ∑ i ∈ Finset.range m, Q.coeff i * p ^ (m - 1 - i) = 0 :=
        hφ_inj (hmul.trans (map_zero φ).symm)
      have hp_unit : IsUnit p :=
        isUnit_iff_exists_inv.mpr ⟨-(∑ i ∈ Finset.range m, Q.coeff i * p ^ (m - 1 - i)), by
          linear_combination -h1_eq⟩
      exact hp_irred.not_isUnit hp_unit
    -- Since `of p ∈ M`, `ϖ ^ d = of p * g(ϖ) ∈ M`, so `ϖ ∈ M`!
    have hϖd_in_M : ϖ ^ d ∈ M := by
      have hfroot : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
      have heq : ϖ ^ d = AdjoinRoot.of f p * AdjoinRoot.mk f g := by
        have h1 : AdjoinRoot.mk f f = ϖ ^ d - AdjoinRoot.of f p * AdjoinRoot.mk f g := by
          simp only [f, map_sub, map_pow, map_mul]; rfl
        linear_combination h1.symm.trans hfroot
      rw [heq]
      exact Ideal.mul_mem_right _ M hp_in_M
    have hϖ_in_M : ϖ ∈ M := hM.isPrime.mem_of_pow_mem d hϖd_in_M
    have hle : Ideal.span {ϖ} ≤ M := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hϖ_in_M
    exact (hϖ_max.eq_of_le hM.ne_top hle).symm
  -- `V` is Noetherian (quotient of `Polynomial C`, and `C` is PID hence Noetherian!)
  have hV_noeth : IsNoetherianRing V := Ideal.Quotient.isNoetherianRing _
  have hmax_eq : IsLocalRing.maximalIdeal V = Ideal.span {ϖ} :=
    IsLocalRing.eq_maximalIdeal hϖ_max |>.symm
  have hϖ_ne0 : ϖ ≠ 0 := by
    intro h0
    have hdvd : f ∣ Polynomial.X := by
      have hmem : Polynomial.X ∈ Ideal.span {f} :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact Ideal.mem_span_singleton.mp hmem
    rcases hdvd with ⟨q, hq⟩
    have h0' := congrArg (fun P : Polynomial C => P.coeff 0) hq
    rw [Polynomial.coeff_X_zero, Polynomial.mul_coeff_zero, hf_coeff 0,
      if_neg (by omega : (0 : ℕ) ≠ d), zero_sub] at h0'
    have hpg0 : p * g.coeff 0 ≠ 0 := mul_ne_zero hp_ne0 hg0.ne_zero
    have hq0 : q.coeff 0 = 0 := by
      rcases mul_eq_zero.mp h0'.symm with h1 | h2
      · exact (hpg0 (neg_eq_zero.mp h1)).elim
      · exact h2
    have hdeg := Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ Polynomial.X_ne_zero
    rw [hf_deg, Polynomial.natDegree_X] at hdeg
    have hd1 : d = 1 := by omega
    have hq_ne0 : q ≠ 0 := fun h => Polynomial.X_ne_zero (by rw [hq, h, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hf_monic.ne_zero hq_ne0, hf_deg, hd1] at h1
      omega
    have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    rw [hq0, map_zero] at hq_eq
    exact hq_ne0 hq_eq
  -- By Krull's intersection theorem, `⨅ n, (Ideal.span {ϖ}) ^ n = ⊥`
  have hiInf : ⨅ n : ℕ, Ideal.span {ϖ} ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {ϖ}) hϖ_max.ne_top
  -- Every nonzero `v : V` is `ϖ ^ n * u` with `u : Vˣ`
  have hex_pow_unit : ∀ v : V, v ≠ 0 → ∃ (n : ℕ) (u : Vˣ), v = ϖ ^ n * (u : V) := by
    intro v hv0
    have hex_not : ∃ n : ℕ, v ∉ Ideal.span {ϖ} ^ (n + 1) := by
      by_contra hall
      push Not at hall
      have hmem_inf : v ∈ ⨅ n : ℕ, Ideal.span {ϖ} ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        cases n with
        | zero => simp
        | succ m => exact hall m
      rw [hiInf, Ideal.mem_bot] at hmem_inf
      exact hv0 hmem_inf
    let n := Nat.find hex_not
    have hn_not : v ∉ Ideal.span {ϖ} ^ (n + 1) := Nat.find_spec hex_not
    have hn_mem : v ∈ Ideal.span {ϖ} ^ n := by
      cases hn : n with
      | zero => simp
      | succ m =>
        by_contra hnot
        exact Nat.find_min hex_not (show m < n by omega) hnot
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn_mem
    rcases hn_mem with ⟨w, hw⟩
    have hw_not_max : w ∉ IsLocalRing.maximalIdeal V := by
      rw [hmax_eq, Ideal.mem_span_singleton]
      rintro ⟨t, rfl⟩
      apply hn_not
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hw, pow_succ]
      exact ⟨t, by ring⟩
    have hw_unit : IsUnit w := by
      by_contra hnu
      exact hw_not_max ((IsLocalRing.mem_maximalIdeal w).mpr hnu)
    rcases hw_unit with ⟨u, rfl⟩
    exact ⟨n, u, hw⟩
  have hϖ_irred : Irreducible ϖ := by
    refine ⟨?_, ?_⟩
    · intro hu
      exact hϖ_max.ne_top (Ideal.span_singleton_eq_top.mpr hu)
    · intro a b hab
      have ha0 : a ≠ 0 := fun h0 => hϖ_ne0 (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 => hϖ_ne0 (by rw [hab, h0, mul_zero])
      rcases hex_pow_unit a ha0 with ⟨na, ua, rfl⟩
      rcases hex_pow_unit b hb0 with ⟨nb, ub, rfl⟩
      have hsum : na + nb = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h0 : na + nb = 0 := by omega
          have hna : na = 0 := by omega
          have hnb : nb = 0 := by omega
          rw [hna, hnb, pow_zero, one_mul, one_mul] at hab
          exact hϖ_max.ne_top (Ideal.span_singleton_eq_top.mpr (hab ▸ ua.isUnit.mul ub.isUnit))
        · have hdvd2 : ϖ ^ 2 ∣ ϖ := by
            conv_rhs => rw [hab]
            refine ⟨ϖ ^ (na + nb - 2) * ((ua : V) * (ub : V)), ?_⟩
            have : ϖ ^ 2 * ϖ ^ (na + nb - 2) = ϖ ^ (na + nb) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ na + nb)]
            calc ϖ ^ na * (ua : V) * (ϖ ^ nb * (ub : V))
                = ϖ ^ (na + nb) * ((ua : V) * (ub : V)) := by rw [pow_add]; ring
              _ = ϖ ^ 2 * (ϖ ^ (na + nb - 2) * ((ua : V) * (ub : V))) := by rw [← this]; ring
          rcases hdvd2 with ⟨c, hc⟩
          have h1 : ϖ * 1 = ϖ * (ϖ * c) := by rw [mul_one, ← mul_assoc, ← sq]; exact hc
          have hu : IsUnit ϖ :=
            isUnit_iff_exists_inv.mpr ⟨c, (mul_left_cancel₀ hϖ_ne0 h1).symm⟩
          exact hϖ_max.ne_top (Ideal.span_singleton_eq_top.mpr hu)
      rcases (by omega : na = 0 ∨ nb = 0) with rfl | rfl
      · left; simp [ua.isUnit]
      · right; simp [ub.isUnit]
  -- `V` is a DVR!
  have hV_dvr : IsDiscreteValuationRing V := by
    rw [IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime]
    have hPID : IsPrincipalIdealRing V := by
      refine ⟨fun J => ?_⟩
      by_cases hJ : J = ⊥
      · exact ⟨0, by simp [hJ]⟩
      · have hexJ : ∃ v ∈ J, v ≠ 0 := by
          by_contra hnone; push Not at hnone
          exact hJ (eq_bot_iff.mpr fun v hv => Ideal.mem_bot.mpr (hnone v hv))
        have hP' : ∃ m : ℕ, ϖ ^ m ∈ J := by
          rcases hexJ with ⟨v, hvJ, hv0⟩
          rcases hex_pow_unit v hv0 with ⟨m, u, rfl⟩
          refine ⟨m, ?_⟩
          have : ϖ ^ m = (ϖ ^ m * (u : V)) * (u⁻¹ : Vˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
          rw [this]
          exact Ideal.mul_mem_right _ J hvJ
        let m := Nat.find hP'
        refine ⟨ϖ ^ m, le_antisymm ?_ ?_⟩
        · intro v hvJ
          rw [Ideal.mem_span_singleton]
          by_cases hv0 : v = 0
          · rw [hv0]; exact dvd_zero _
          · rcases hex_pow_unit v hv0 with ⟨n, u, rfl⟩
            have hn_mem : ϖ ^ n ∈ J := by
              have : ϖ ^ n = (ϖ ^ n * (u : V)) * (u⁻¹ : Vˣ) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
              rw [this]
              exact Ideal.mul_mem_right _ J hvJ
            exact dvd_mul_of_dvd_left (pow_dvd_pow ϖ (Nat.find_min' hP' hn_mem)) _
        · rw [Ideal.span_le, Set.singleton_subset_iff]; exact Nat.find_spec hP'
    refine ⟨hPID, Ideal.span {ϖ}, ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hϖ_ne0, hϖ_max.isPrime⟩, ?_⟩
    rintro Q ⟨hQ0, hQprime⟩
    obtain ⟨g, hg⟩ := hPID.principal Q
    have hg0 : g ≠ 0 := fun h0 => hQ0 (by rw [hg, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero])
    rcases hex_pow_unit g hg0 with ⟨m, u, rfl⟩
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      rw [hm0, pow_zero, one_mul] at hg
      exact hQprime.ne_top (by rw [hg, Ideal.span_singleton_eq_top]; exact u.isUnit)
    have hϖm : ϖ ^ m ∈ Q := by
      rw [hg, Ideal.mem_span_singleton]
      exact ⟨(u⁻¹ : Vˣ), by rw [mul_assoc, Units.mul_inv, mul_one]⟩
    have hϖ_in_Q : ϖ ∈ Q := hQprime.mem_of_pow_mem m hϖm
    apply le_antisymm
    · rw [hg, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (dvd_pow_self ϖ hm_ne0) _
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hϖ_in_Q
  exact ⟨hV_domain, hV_dvr, hV_charZero, hϖ_irred, hV_card⟩

end GhostAndEisenstein


section CharPDVRLift


/-- `e`-th iterate of the inverse Frobenius automorphism on a perfect field `K` of char `p`. -/
noncomputable def invFrobPow (K : Type u) [Field K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    [PerfectRing K p] : ℕ → (K ≃+* K)
  | 0 => RingEquiv.refl K
  | n + 1 => (frobeniusEquiv K p).symm.trans (invFrobPow K p n)

lemma invFrobPow_symm_apply (K : Type u) [Field K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    [PerfectRing K p] :
    ∀ (e : ℕ) (x : K), (invFrobPow K p e).symm x = x ^ (p ^ e) := by
  intro e
  induction e with
  | zero => intro x; simp [invFrobPow]
  | succ n ih =>
    intro x
    simp only [invFrobPow, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, ih,
      frobeniusEquiv_def, pow_succ, pow_mul]

lemma invFrobPow_pow (K : Type u) [Field K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    [PerfectRing K p] (e : ℕ) (x : K) :
    (invFrobPow K p e x) ^ (p ^ e) = x := by
  rw [← invFrobPow_symm_apply, RingEquiv.symm_apply_apply]

lemma invFrobPow_apply_pow (K : Type u) [Field K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    [PerfectRing K p] (e : ℕ) (x : K) :
    invFrobPow K p e (x ^ (p ^ e)) = x := by
  rw [← invFrobPow_symm_apply, RingEquiv.apply_symm_apply]

/-- `WittVector.ghostComponent e` commutes with `WittVector.map f`. -/
lemma ghostComponent_map {R S : Type u} [CommRing R] [CommRing S] (p : ℕ) [Fact (Nat.Prime p)]
    (f : R →+* S) (e : ℕ) (x : WittVector p R) :
    WittVector.ghostComponent e (WittVector.map f x) = f (WittVector.ghostComponent e x) := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, WittVector.map_coeff]

/-- `WittVector.ghostComponent e (WittVector.teichmuller p x) = x ^ (p ^ e)`. -/
lemma ghostComponent_teichmuller {R : Type u} [CommRing R] (p : ℕ) [hp : Fact (Nat.Prime p)]
    (e : ℕ) (x : R) :
    WittVector.ghostComponent e (WittVector.teichmuller p x) = x ^ (p ^ e) := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [map_pow, MvPolynomial.aeval_X, pow_zero, map_one, one_mul,
      Nat.sub_zero, WittVector.teichmuller_coeff_zero]
  · intro i _ hi0
    simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X,
      WittVector.teichmuller_coeff_pos p x i (Nat.pos_of_ne_zero hi0),
      zero_pow (pow_ne_zero (e - i) hp.out.ne_zero), mul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ e))).elim

/-- Modulo `I`, `wittQuotToRing hpI hIe u` equals `(u.coeff 0) ^ (p ^ e)`. -/
lemma wittQuotToRing_quot_mk {R : Type u} [CommRing R] {I : Ideal R}
    {p : ℕ} [hp : Fact (Nat.Prime p)] {e : ℕ}
    (hpI : (p : R) ∈ I) (hIe : I ^ e = ⊥) (u : WittVector p (R ⧸ I)) :
    Ideal.Quotient.mk I (wittQuotToRing hpI hIe u) = (u.coeff 0) ^ (p ^ e) := by
  dsimp only [wittQuotToRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [map_pow, MvPolynomial.aeval_X, pow_zero, map_one, one_mul,
      Nat.sub_zero, WittVector.coeff_mk]
    rw [(Ideal.Quotient.mk_surjective (u.coeff 0)).choose_spec]
  · intro i _ hi0
    simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X]
    have hp0 : (Ideal.Quotient.mk I (p : R)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpI
    rw [← map_natCast (Ideal.Quotient.mk I) p, hp0, zero_pow hi0, zero_mul]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ e))).elim

/-- If two Witt vectors over `R ⧸ I` agree in all coordinates `< e`, they have the same image under
    `wittQuotToRing hpI hIe`. -/
lemma wittQuotToRing_eq_of_coeff_lt {R : Type u} [CommRing R] {I : Ideal R}
    {p : ℕ} [hp : Fact (Nat.Prime p)] {e : ℕ}
    (hpI : (p : R) ∈ I) (hIe : I ^ e = ⊥) {u v : WittVector p (R ⧸ I)}
    (huv : ∀ i < e, u.coeff i = v.coeff i) :
    wittQuotToRing hpI hIe u = wittQuotToRing hpI hIe v := by
  dsimp only [wittQuotToRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, WittVector.coeff_mk]
  by_cases hie : i = e
  · rw [hie]
    have hpe : (p : R) ^ e = 0 := by
      have hmem : (p : R) ^ e ∈ I ^ e := Ideal.pow_mem_pow hpI e
      rw [hIe] at hmem
      exact Ideal.mem_bot.mp hmem
    rw [hpe, zero_mul, zero_mul]
  · rw [huv i (by omega)]

/-- Part 1 of Cohen lifting: adjoin `p ^ e`-th roots of lifts of a `p`-basis `pb` of `k = A ⧸ m`
    to `A`, producing `A'`, an injective embedding `j : A →+* A'`, an ideal `I' = m.map j` with
    `(p : A') ∈ I'` and `I' ^ e = ⊥`, root elements `xB b : A'` with `(xB b) ^ (p ^ e) = j (lift b)`,
    and an injective ring hom `θ : (A' ⧸ I') →+* PerfK k p` whose image contains `k ^ (1 / p ^ e)`. -/
lemma cohenRing_adj_roots {A : Type u} [CommRing A] [IsLocalRing A]
    (p : ℕ) [hp : Fact (Nat.Prime p)]
    [CharP (IsLocalRing.ResidueField A) p]
    {e : ℕ} (hm_pow : (IsLocalRing.maximalIdeal A) ^ e = ⊥)
    (pb : PBasis' (IsLocalRing.ResidueField A) p) :
    ∃ (A' : Type u) (_ : CommRing A') (j : A →+* A') (I' : Ideal A')
      (lift : pb.B → A) (xB : pb.B → A')
      (θ : (A' ⧸ I') →+* PerfK (IsLocalRing.ResidueField A) p),
      Function.Injective j ∧
      (p : A') ∈ I' ∧
      I' ^ e = ⊥ ∧
      (∀ b : pb.B, Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (lift b) = b.1) ∧
      (∀ b : pb.B, xB b ^ (p ^ e) = j (lift b)) ∧
      (∀ a : A, θ (Ideal.Quotient.mk I' (j a)) =
        PerfectClosure.of (IsLocalRing.ResidueField A) p
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) a)) ∧
      (∀ b : pb.B, θ (Ideal.Quotient.mk I' (xB b)) =
        invFrobPow (PerfK (IsLocalRing.ResidueField A) p) p e
          (PerfectClosure.of (IsLocalRing.ResidueField A) p b.1)) ∧
      Function.Injective θ ∧
      (∀ x : IsLocalRing.ResidueField A,
        invFrobPow (PerfK (IsLocalRing.ResidueField A) p) p e
          (PerfectClosure.of (IsLocalRing.ResidueField A) p x) ∈ Set.range θ) := by
  let m : Ideal A := IsLocalRing.maximalIdeal A
  let k := IsLocalRing.ResidueField A
  let qA : A →+* k := Ideal.Quotient.mk m
  have hp_pos : 0 < p ^ e := pow_pos hp.out.pos e
  let lift : pb.B → A := fun b => (Ideal.Quotient.mk_surjective b.1).choose
  have hlift : ∀ b : pb.B, qA (lift b) = b.1 := fun b =>
    (Ideal.Quotient.mk_surjective b.1).choose_spec
  let relIdeal : Ideal (MvPolynomial pb.B A) :=
    Ideal.span (Set.range fun b : pb.B => MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b))
  let A' := MvPolynomial pb.B A ⧸ relIdeal
  let qA' : MvPolynomial pb.B A →+* A' := Ideal.Quotient.mk relIdeal
  let j : A →+* A' := qA'.comp MvPolynomial.C
  -- Normal-form reduction `red : MvPolynomial pb.B A → MvPolynomial pb.B A`
  let modD : (pb.B →₀ ℕ) → (pb.B →₀ ℕ) := fun d => d.mapRange (· % p ^ e) (Nat.zero_mod _)
  let divD : (pb.B →₀ ℕ) → (pb.B →₀ ℕ) := fun d => d.mapRange (· / p ^ e) (Nat.zero_div _)
  let liftProd : (pb.B →₀ ℕ) → A := fun d => (divD d).prod fun b n => lift b ^ n
  let red : MvPolynomial pb.B A → MvPolynomial pb.B A := fun P =>
    ∑ d ∈ P.support, MvPolynomial.monomial (modD d) (P.coeff d * liftProd d)
  have hred_eq_sum : ∀ (P : MvPolynomial pb.B A) (s : Finset (pb.B →₀ ℕ)), P.support ⊆ s →
      red P = ∑ d ∈ s, MvPolynomial.monomial (modD d) (P.coeff d * liftProd d) := by
    intro P s hs
    refine Finset.sum_subset hs fun d _ hnd => ?_
    have h0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnd
    rw [h0, zero_mul, map_zero]
  have hred_zero : red 0 = 0 := by simp [red]
  have hred_add : ∀ P Q, red (P + Q) = red P + red Q := fun P Q => by
    let s := P.support ∪ Q.support
    have hsPQ : (P + Q).support ⊆ s := MvPolynomial.support_add
    rw [hred_eq_sum (P + Q) s hsPQ, hred_eq_sum P s Finset.subset_union_left,
      hred_eq_sum Q s Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_add, add_mul, map_add]
  have hred_monom : ∀ d a, red (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (modD d) (a * liftProd d) := fun d a => by
    have hsub : (MvPolynomial.monomial d a).support ⊆ {d} := MvPolynomial.support_monomial_subset
    rw [hred_eq_sum _ {d} hsub, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
  have hred_C : ∀ a : A, red (MvPolynomial.C a) = MvPolynomial.C a := fun a => by
    rw [MvPolynomial.C_apply, hred_monom]
    have hmod0 : modD 0 = 0 := by ext b; simp [modD]
    have hdiv0 : divD 0 = 0 := by ext b; simp [divD]
    have hlp0 : liftProd 0 = 1 := by simp [liftProd, hdiv0]
    rw [hmod0, hlp0, mul_one]
  let redHom : MvPolynomial pb.B A →+ MvPolynomial pb.B A :=
    { toFun := red, map_zero' := hred_zero, map_add' := hred_add }
  have hred_mul_gen : ∀ (Q : MvPolynomial pb.B A) (b : pb.B),
      red (Q * (MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b))) = 0 := by
    intro Q b
    change redHom (Q * (MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b))) = 0
    conv_lhs => rw [MvPolynomial.as_sum Q, Finset.sum_mul]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro d _
    change red (MvPolynomial.monomial d (Q.coeff d) * (MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b))) = 0
    have h1 : MvPolynomial.monomial d (Q.coeff d) * (MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b)) =
        MvPolynomial.monomial (d + Finsupp.single b (p ^ e)) (Q.coeff d) +
        MvPolynomial.monomial d (-(Q.coeff d * lift b)) := by
      rw [mul_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
        MvPolynomial.C_apply, MvPolynomial.monomial_mul, add_zero, sub_eq_add_neg, ← map_neg]
    rw [h1, hred_add, hred_monom, hred_monom]
    have hmod_eq : modD (d + Finsupp.single b (p ^ e)) = modD d := by
      ext x
      simp only [modD, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs
      · exact Nat.add_mod_right (d x) (p ^ e)
      · simp
    have hdiv_eq : divD (d + Finsupp.single b (p ^ e)) = divD d + Finsupp.single b 1 := by
      ext x
      simp only [divD, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs
      · exact Nat.add_div_right (d x) hp_pos
      · simp
    have hlp_eq : liftProd (d + Finsupp.single b (p ^ e)) = liftProd d * lift b := by
      simp only [liftProd, hdiv_eq]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hs1 : (Finsupp.single b 1).prod (fun x n => lift x ^ n) = lift b := by
        simp [Finsupp.prod]
      rw [hs1]
    rw [hmod_eq, hlp_eq, ← map_add]
    have hzero : Q.coeff d * (liftProd d * lift b) + -(Q.coeff d * lift b) * liftProd d = 0 := by ring
    rw [hzero, map_zero]
  have hred_rel : ∀ P ∈ relIdeal, red P = 0 := by
    intro P hP
    rw [show relIdeal = Ideal.span (Set.range fun b : pb.B =>
      MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b)) from rfl,
      Submodule.mem_span_set] at hP
    rcases hP with ⟨c, hc_supp, rfl⟩
    change redHom (c.sum fun g q => q • g) = 0
    rw [Finsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro g hg
    rcases hc_supp hg with ⟨b, rfl⟩
    exact hred_mul_gen (c _) b
  -- `j` is injective
  have hj_inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : MvPolynomial.C a ∈ relIdeal := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have h0 : (MvPolynomial.C a : MvPolynomial pb.B A) = 0 := by
      rw [← hred_C a]; exact hred_rel _ hmem
    exact MvPolynomial.C_injective _ _ (h0.trans (map_zero MvPolynomial.C).symm)
  -- `qA' (X b ^ (p ^ e)) = j (lift b)` and `qA' (red P) = qA' P`
  have hqA'_Xpow : ∀ b : pb.B, qA' (MvPolynomial.X b ^ (p ^ e)) = j (lift b) := fun b => by
    have hmem : MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b) ∈ relIdeal :=
      Ideal.subset_span ⟨b, rfl⟩
    apply sub_eq_zero.mp
    change qA' (MvPolynomial.X b ^ (p ^ e)) - qA' (MvPolynomial.C (lift b)) = 0
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hqA'_red : ∀ P : MvPolynomial pb.B A, qA' (red P) = qA' P := by
    intro P
    change qA' (redHom P) = qA' P
    conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum P]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    change qA' (red (MvPolynomial.monomial d (P.coeff d))) = _
    rw [hred_monom]
    have hd_eq : d = modD d + (p ^ e) • divD d := by
      ext b
      simp only [modD, divD, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply]
      rw [add_comm]
      exact (Nat.div_add_mod (d b) (p ^ e)).symm
    have hmon_split : MvPolynomial.monomial d (P.coeff d) =
        MvPolynomial.monomial (modD d) (P.coeff d) *
          (divD d).prod (fun b n => (MvPolynomial.X b ^ (p ^ e)) ^ n) := by
      have hprod_mon : (divD d).prod (fun b n => (MvPolynomial.X b ^ (p ^ e)) ^ n) =
          MvPolynomial.monomial ((p ^ e) • divD d) (1 : A) := by
        rw [Finsupp.prod]
        have haux : ∀ (s : Finset pb.B),
            (∏ b ∈ s, (MvPolynomial.X b ^ (p ^ e)) ^ (divD d b)) =
            MvPolynomial.monomial (∑ b ∈ s, Finsupp.single b (p ^ e * divD d b)) (1 : A) := by
          intro s
          induction s using Finset.induction with
          | empty => simp [MvPolynomial.monomial_zero']
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← pow_mul,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        rw [haux]
        refine congrArg (fun m => MvPolynomial.monomial m (1 : A)) ?_
        ext x
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.smul_apply, smul_eq_mul]
        by_cases hx : x ∈ (divD d).support
        · rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact (h hx).elim
        · rw [Finset.sum_eq_zero]
          · simp only [Finsupp.notMem_support_iff.mp hx, mul_zero]
          · intro b hb; rw [if_neg (show b ≠ x from fun h => hx (h ▸ hb))]
      rw [hprod_mon, MvPolynomial.monomial_mul, mul_one, ← hd_eq]
    conv_rhs => rw [hmon_split, map_mul, Finsupp.prod, map_prod]
    have hprod_eq : (∏ b ∈ (divD d).support, qA' ((MvPolynomial.X b ^ (p ^ e)) ^ (divD d b))) =
        j (liftProd d) := by
      simp only [liftProd, Finsupp.prod, map_prod, map_pow]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← map_pow, hqA'_Xpow b]
    rw [hprod_eq]
    change qA' (MvPolynomial.monomial (modD d) (P.coeff d * liftProd d)) =
      qA' (MvPolynomial.monomial (modD d) (P.coeff d)) * qA' (MvPolynomial.C (liftProd d))
    rw [← map_mul, MvPolynomial.C_apply, MvPolynomial.monomial_mul, add_zero]
  have hred_supp : ∀ (P : MvPolynomial pb.B A) (d : pb.B →₀ ℕ),
      d ∈ (red P).support → ∀ (b : pb.B), d b < p ^ e := by
    intro P d hd b
    rw [MvPolynomial.mem_support_iff] at hd
    by_contra hge
    apply hd
    dsimp only [red]
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro d' _
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    have hb : (modD d') b = d b := congrArg (fun f : pb.B →₀ ℕ => f b) heq
    have hlt : (modD d') b < p ^ e := Nat.mod_lt _ hp_pos
    omega
  -- Ideal `I' = m.map j`
  let I' : Ideal A' := m.map j
  have hpI' : (p : A') ∈ I' := by
    have hp_m : (p : A) ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change (p : k) = 0
      exact CharP.cast_eq_zero k p
    simpa [map_natCast] using Ideal.mem_map_of_mem j hp_m
  have hI'e : I' ^ e = ⊥ := by
    rw [show I' = m.map j from rfl, ← Ideal.map_pow, hm_pow, Ideal.map_bot]
  let qI' : A' →+* A' ⧸ I' := Ideal.Quotient.mk I'
  -- Injective `θ : (A' ⧸ I') →+* PerfK k p`
  let invF : PerfK k p ≃+* PerfK k p := invFrobPow (PerfK k p) p e
  let rootB : pb.B → PerfK k p := fun b => invF (PerfectClosure.of k p b.1)
  have hrootB : ∀ b : pb.B, (rootB b) ^ (p ^ e) = PerfectClosure.of k p b.1 := fun b =>
    invFrobPow_pow (PerfK k p) p e _
  let evP : MvPolynomial pb.B A →+* PerfK k p :=
    MvPolynomial.eval₂Hom ((PerfectClosure.of k p).comp qA) rootB
  have hevP_rel : relIdeal ≤ RingHom.ker evP := by
    rw [show relIdeal = Ideal.span (Set.range fun b : pb.B =>
      MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b)) from rfl, Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    change evP (MvPolynomial.X b ^ (p ^ e) - MvPolynomial.C (lift b)) = 0
    simp only [evP, map_sub, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply, hrootB b, hlift b, sub_self]
  let θ₀ : A' →+* PerfK k p := Ideal.Quotient.lift relIdeal evP (fun P hP => hevP_rel hP)
  have hθ₀_I' : I' ≤ RingHom.ker θ₀ := by
    rw [show I' = m.map j from rfl, Ideal.map_le_iff_le_comap]
    intro a ha
    change θ₀ (qA' (MvPolynomial.C a)) = 0
    rw [show θ₀ (qA' (MvPolynomial.C a)) = evP (MvPolynomial.C a) from Ideal.Quotient.lift_mk _ _ _]
    simp only [evP, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    have hqa0 : qA a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [hqa0, map_zero]
  let θ : (A' ⧸ I') →+* PerfK k p := Ideal.Quotient.lift I' θ₀ (fun x hx => hθ₀_I' hx)
  have hθ_mk : ∀ P : MvPolynomial pb.B A, θ (qI' (qA' P)) = evP P := fun P => rfl
  have hθ_j : ∀ a : A, θ (qI' (j a)) = PerfectClosure.of k p (qA a) := fun a => by
    change θ (qI' (qA' (MvPolynomial.C a))) = _
    rw [hθ_mk]
    simp [evP]
  have hθ_X : ∀ b : pb.B, θ (qI' (qA' (MvPolynomial.X b))) = rootB b := fun b => by
    rw [hθ_mk]
    simp [evP]
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
    let P := red Q
    have hqP : qA' Q = qA' P := (hqA'_red Q).symm
    change θ (qI' (qA' Q)) = 0 at hx
    change qI' (qA' Q) = 0
    rw [hqP] at hx ⊢
    have hP_eval : θ (qI' (qA' P)) =
        ∑ d ∈ P.support, PerfectClosure.of k p (qA (P.coeff d)) *
          d.prod (fun b n => (rootB b) ^ n) := by
      rw [hθ_mk]
      conv_lhs => rw [MvPolynomial.as_sum P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.eval₂Hom_monomial]
      rfl
    have hpow0 : (θ (qI' (qA' P))) ^ (p ^ e) = 0 := by
      rw [hx, zero_pow (pow_ne_zero e hp.out.ne_zero)]
    rw [hP_eval] at hpow0
    have hsum_pow : (∑ d ∈ P.support, PerfectClosure.of k p (qA (P.coeff d)) *
          d.prod (fun b n => (rootB b) ^ n)) ^ (p ^ e) =
        PerfectClosure.of k p (∑ d ∈ P.support, (qA (P.coeff d)) ^ (p ^ e) * pMonom' d) := by
      rw [← iterateFrobenius_def (R := PerfK k p) p e, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [iterateFrobenius_def, mul_pow, map_mul, map_pow]
      congr 1
      unfold pMonom'
      rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow, map_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← pow_mul, mul_comm (d b), pow_mul, hrootB b, map_pow]
    rw [hsum_pow] at hpow0
    have hk0 : (∑ d ∈ P.support, (qA (P.coeff d)) ^ (p ^ e) * pMonom' d) = 0 :=
      (PerfectClosure.of k p).injective (hpow0.trans (map_zero _).symm)
    let c : (pb.B →₀ ℕ) →₀ k := ∑ d ∈ P.support, Finsupp.single d (qA (P.coeff d))
    have hc_apply : ∀ d : pb.B →₀ ℕ, c d = qA (P.coeff d) := by
      intro d
      simp only [c, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hd : d ∈ P.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro d' _ hne; simp [hne]
        · intro h; exact (h hd).elim
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
        · intro d' hd'; simp [show d' ≠ d from fun h => hd (h ▸ hd')]
    have hc_supp_sub : c.support ⊆ P.support := by
      intro d hd
      rw [Finsupp.mem_support_iff, hc_apply] at hd
      rw [MvPolynomial.mem_support_iff]
      intro h0; exact hd (by rw [h0, map_zero])
    have hc_supp : ∀ d ∈ c.support, ∀ b, d b < p ^ e := fun d hd b =>
      hred_supp Q d (hc_supp_sub hd) b
    have hc_sum' : (c.sum fun d a => a ^ (p ^ e) * pMonom' d) = 0 := by
      rw [Finsupp.sum]
      calc ∑ d ∈ c.support, (c d) ^ (p ^ e) * pMonom' d
          = ∑ d ∈ c.support, (qA (P.coeff d)) ^ (p ^ e) * pMonom' d :=
              Finset.sum_congr rfl fun d _ => by rw [hc_apply d]
        _ = ∑ d ∈ P.support, (qA (P.coeff d)) ^ (p ^ e) * pMonom' d := by
              refine Finset.sum_subset hc_supp_sub fun d _ hnd => ?_
              have h0 : qA (P.coeff d) = 0 := by
                rw [← hc_apply d]; exact Finsupp.notMem_support_iff.mp hnd
              rw [h0, zero_pow (pow_ne_zero e hp.out.ne_zero), zero_mul]
        _ = 0 := hk0
    have hc0 : c = 0 := pb.indep e c hc_supp hc_sum'
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [MvPolynomial.as_sum P, map_sum]
    apply Ideal.sum_mem
    intro d _
    have hcoeff_m : P.coeff d ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change qA (P.coeff d) = 0
      rw [← hc_apply d, hc0, Finsupp.coe_zero, Pi.zero_apply]
    have hmon_eq : MvPolynomial.monomial d (P.coeff d) =
        MvPolynomial.C (P.coeff d) * MvPolynomial.monomial d (1 : A) := by
      rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul, zero_add, mul_one]
    rw [hmon_eq, map_mul]
    exact Ideal.mul_mem_right _ I' (Ideal.mem_map_of_mem j hcoeff_m)
  have hinvF_mem_range : ∀ x : k, invF (PerfectClosure.of k p x) ∈ Set.range θ := by
    intro x
    rcases pb.gen e x with ⟨c, _, hx⟩
    let u : A' ⧸ I' := c.sum fun d a =>
      qI' (j ((Ideal.Quotient.mk_surjective a).choose)) *
        d.prod (fun b n => qI' (qA' (MvPolynomial.X b)) ^ n)
    refine ⟨u, ?_⟩
    apply (invF.symm).injective
    rw [RingEquiv.symm_apply_apply, invFrobPow_symm_apply]
    simp only [u, Finsupp.sum, map_sum, map_mul, Finsupp.prod, map_prod, map_pow, hθ_j, hθ_X]
    rw [← iterateFrobenius_def (R := PerfK k p) p e, map_sum]
    rw [hx, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [iterateFrobenius_def, mul_pow, map_mul, map_pow]
    have hspec : qA (Ideal.Quotient.mk_surjective (c d)).choose = c d :=
      (Ideal.Quotient.mk_surjective (c d)).choose_spec
    rw [hspec]
    congr 1
    unfold pMonom'
    rw [Finsupp.prod, ← Finset.prod_pow, map_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← pow_mul, mul_comm (d b), pow_mul, hrootB b, map_pow]
  exact ⟨A', inferInstance, j, I', lift, fun b => qA' (MvPolynomial.X b), θ,
    hj_inj, hpI', hI'e, hlift, fun b => by rw [← map_pow, hqA'_Xpow b],
    hθ_j, hθ_X, hθ_inj, hinvF_mem_range⟩

/-- Key Cohen lifting theorem: for any local Artinian ring `A` with maximal ideal `m` satisfying
    `m ^ e = ⊥` (`1 ≤ e`) and residue field `k = A ⧸ m` of characteristic `p`, and any `p`-basis
    `pb` of `k`, there exists a ring homomorphism `ψ : CohenRing p pb →+* A` lifting the residue
    map (`PerfectClosure.of k p (Ideal.Quotient.mk m (ψ z)) = z.1.coeff 0`). -/
theorem cohenRing_hom_to_localArtinian {A : Type u} [CommRing A] [IsLocalRing A]
    (p : ℕ) [hp : Fact (Nat.Prime p)]
    [CharP (IsLocalRing.ResidueField A) p]
    {e : ℕ} (he : 1 ≤ e) (hm_pow : (IsLocalRing.maximalIdeal A) ^ e = ⊥)
    (pb : PBasis' (IsLocalRing.ResidueField A) p) :
    ∃ ψ : CohenRing p pb →+* A,
      ∀ z : CohenRing p pb,
        PerfectClosure.of (IsLocalRing.ResidueField A) p
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (ψ z)) = z.1.coeff 0 := by
  let k := IsLocalRing.ResidueField A
  let invF : PerfK k p ≃+* PerfK k p := invFrobPow (PerfK k p) p e
  obtain ⟨A', _, j, I', lift, xB, θ, hj_inj, hpI', hI'e, hlift, hxB_pow, hθ_j, hθ_X,
    hθ_inj, hinvF_mem_range⟩ := cohenRing_adj_roots p hm_pow pb
  let qI' : A' →+* A' ⧸ I' := Ideal.Quotient.mk I'
  let Rk : Subring (WittPerf k p) := (WittVector.map (PerfectClosure.of k p)).range
  have hlift_coeff : ∀ (w : Rk) (i : ℕ), ∃ t : A' ⧸ I', θ t = invF (w.1.coeff i) := by
    intro w i
    rcases w.2 with ⟨v, hv⟩
    rw [← hv, WittVector.map_coeff]
    exact hinvF_mem_range (v.coeff i)
  let liftToQuot (w : Rk) : WittVector p (A' ⧸ I') :=
    WittVector.mk p (fun i => (hlift_coeff w i).choose)
  have hliftToQuot_map : ∀ w : Rk,
      WittVector.map θ (liftToQuot w) = WittVector.map invF.toRingHom w.1 := by
    intro w; ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.coeff_mk]
    exact (hlift_coeff w i).choose_spec
  have hmapθ_inj : Function.Injective
      (WittVector.map θ : WittVector p (A' ⧸ I') →+* WittVector p (PerfK k p)) := by
    intro u v huv
    ext i
    apply hθ_inj
    have hi := congrArg (fun w : WittVector p (PerfK k p) => w.coeff i) huv
    simpa [WittVector.map_coeff] using hi
  let liftHom : Rk →+* WittVector p (A' ⧸ I') :=
    { toFun := liftToQuot
      map_zero' := hmapθ_inj (by rw [hliftToQuot_map, Subring.coe_zero, map_zero, map_zero])
      map_one' := hmapθ_inj (by rw [hliftToQuot_map, Subring.coe_one, map_one, map_one])
      map_add' := fun a b => hmapθ_inj (by
        rw [hliftToQuot_map, Subring.coe_add, map_add, map_add, hliftToQuot_map, hliftToQuot_map])
      map_mul' := fun a b => hmapθ_inj (by
        rw [hliftToQuot_map, Subring.coe_mul, map_mul, map_mul, hliftToQuot_map, hliftToQuot_map]) }
  let ΦRk : Rk →+* A' := (wittQuotToRing hpI' hI'e).comp liftHom
  have hESub_le_Rk : ESub p pb e ≤ Rk := ESub_le_map_of p pb e
  have hΦ_ESub_mem : ∀ y : WittPerf k p, (hy : y ∈ ESub p pb e) →
      ΦRk ⟨y, hESub_le_Rk hy⟩ ∈ Set.range j := by
    let S : Subring (WittPerf k p) := (j.range.comap ΦRk).map Rk.subtype
    have hle : ESub p pb e ≤ S := by
      rw [ESub, Subring.closure_le]
      rintro x (hx | ⟨b, rfl⟩)
      · rcases hx with ⟨w, rfl⟩
        have hxRk : WittVector.map ((PerfectClosure.of k p).comp (iterateFrobenius k p e)) w ∈ Rk :=
          WSub_le_map_of p e ⟨w, rfl⟩
        refine ⟨⟨_, hxRk⟩, ?_, rfl⟩
        let wA : WittVector p A :=
          WittVector.mk p (fun i => (Ideal.Quotient.mk_surjective (w.coeff i)).choose)
        have hlift_eq : liftToQuot ⟨_, hxRk⟩ = WittVector.map qI' (WittVector.map j wA) := by
          apply hmapθ_inj
          rw [hliftToQuot_map]
          ext i
          simp only [WittVector.map_coeff, RingHom.comp_apply, wA, WittVector.coeff_mk,
            iterateFrobenius_def, map_pow]
          rw [hθ_j, (Ideal.Quotient.mk_surjective (w.coeff i)).choose_spec]
          exact invFrobPow_pow (PerfK k p) p e (PerfectClosure.of k p (w.coeff i))
        refine ⟨WittVector.ghostComponent e wA, ?_⟩
        change j (WittVector.ghostComponent e wA) = wittQuotToRing hpI' hI'e (liftToQuot ⟨_, hxRk⟩)
        rw [hlift_eq, wittQuotToRing_map, ghostComponent_map]
      · have hxRk : WittVector.teichmuller p (PerfectClosure.of k p b.1) ∈ Rk :=
          ⟨WittVector.teichmuller p b.1, WittVector.map_teichmuller p _ b.1⟩
        refine ⟨⟨_, hxRk⟩, ?_, rfl⟩
        have hlift_eq : liftToQuot ⟨_, hxRk⟩ =
            WittVector.map qI' (WittVector.teichmuller p (xB b)) := by
          apply hmapθ_inj
          rw [hliftToQuot_map, WittVector.map_teichmuller, WittVector.map_teichmuller,
            WittVector.map_teichmuller, hθ_X b]
          rfl
        refine ⟨lift b, ?_⟩
        change j (lift b) = wittQuotToRing hpI' hI'e (liftToQuot ⟨_, hxRk⟩)
        rw [hlift_eq, wittQuotToRing_map, ghostComponent_teichmuller, hxB_pow b]
    intro y hy
    rcases hle hy with ⟨⟨y', hy'⟩, hmem, rfl⟩
    exact hmem
  have hCohen_le_Rk : CohenRing p pb ≤ Rk := fun z hz => by
    refine ⟨WittVector.mk p (fun i => (cohenRing_coeff_mem_range p pb hz i).choose), ?_⟩
    ext i
    rw [WittVector.map_coeff, WittVector.coeff_mk]
    exact (cohenRing_coeff_mem_range p pb hz i).choose_spec
  let incl : CohenRing p pb →+* Rk := Subring.inclusion hCohen_le_Rk
  let Φ : CohenRing p pb →+* A' := ΦRk.comp incl
  have hΦ_range : ∀ z : CohenRing p pb, Φ z ∈ Set.range j := by
    intro z
    rcases z.2 e he with ⟨y, hy_mem, r, hr⟩
    have hcoeff_lt : ∀ i < e, (liftToQuot (incl z)).coeff i =
        (liftToQuot ⟨y, hESub_le_Rk hy_mem⟩).coeff i := by
      intro i hi
      apply hθ_inj
      have h1 := congrArg (fun w : WittVector p (PerfK k p) => w.coeff i) (hliftToQuot_map (incl z))
      have h2 := congrArg (fun w : WittVector p (PerfK k p) => w.coeff i)
        (hliftToQuot_map ⟨y, hESub_le_Rk hy_mem⟩)
      simp only [WittVector.map_coeff] at h1 h2
      rw [h1, h2]
      exact congrArg invF (witt_coeff_eq_of_sub_eq_p_pow_mul p hr i hi)
    have hΦ_eq : Φ z = ΦRk ⟨y, hESub_le_Rk hy_mem⟩ :=
      wittQuotToRing_eq_of_coeff_lt hpI' hI'e hcoeff_lt
    rw [hΦ_eq]
    exact hΦ_ESub_mem y hy_mem
  let ψ : CohenRing p pb →+* A :=
    { toFun := fun z => (hΦ_range z).choose
      map_zero' := hj_inj (by rw [(hΦ_range 0).choose_spec, map_zero, map_zero])
      map_one' := hj_inj (by rw [(hΦ_range 1).choose_spec, map_one, map_one])
      map_add' := fun a b => hj_inj (by
        rw [(hΦ_range (a + b)).choose_spec, map_add, map_add, (hΦ_range a).choose_spec,
          (hΦ_range b).choose_spec])
      map_mul' := fun a b => hj_inj (by
        rw [(hΦ_range (a * b)).choose_spec, map_mul, map_mul, (hΦ_range a).choose_spec,
          (hΦ_range b).choose_spec]) }
  refine ⟨ψ, fun z => ?_⟩
  have hjψ : j (ψ z) = Φ z := (hΦ_range z).choose_spec
  rw [← hθ_j (ψ z), hjψ]
  change θ (qI' (wittQuotToRing hpI' hI'e (liftToQuot (incl z)))) = z.1.coeff 0
  rw [wittQuotToRing_quot_mk, map_pow]
  have hc0 := congrArg (fun w : WittVector p (PerfK k p) => w.coeff 0) (hliftToQuot_map (incl z))
  simp only [WittVector.map_coeff] at hc0
  rw [hc0]
  exact invFrobPow_pow (PerfK k p) p e (z.1.coeff 0)

/-- Construct the Eisenstein relation `π ^ d = (p : A) * eval₂ ψ π g` for a local Artinian PIR
    `A` with `2 ≤ e` and a Cohen ring lifting `ψ : CohenRing p pb →+* A`. -/
lemma exists_eisenstein_poly_of_localArtinian {A : Type u} [CommRing A] [IsLocalRing A]
    (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP (IsLocalRing.ResidueField A) p]
    {π : A} {e : ℕ} (he : 1 ≤ e)
    (hm_gen : IsLocalRing.maximalIdeal A = Ideal.span {π})
    (hπ_pow : π ^ e = 0)
    (pb : PBasis' (IsLocalRing.ResidueField A) p)
    (ψ : CohenRing p pb →+* A)
    (hψ_res : ∀ z : CohenRing p pb,
      PerfectClosure.of (IsLocalRing.ResidueField A) p
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (ψ z)) = z.1.coeff 0) :
    ∃ (d : ℕ) (g : Polynomial (CohenRing p pb)),
      1 ≤ d ∧ (∀ n, d ≤ n → g.coeff n = 0) ∧
      IsUnit (g.coeff 0) ∧ π ^ d - (p : A) * Polynomial.eval₂ ψ π g = 0 := by
  let k := IsLocalRing.ResidueField A
  have hC_dvr : IsDiscreteValuationRing (CohenRing p pb) := cohenRing_dvr p pb
  have hp_irred : Irreducible (p : CohenRing p pb) := cohenRing_p_irreducible p pb
  have hψ_surj_res : ∀ x : k, ∃ c : CohenRing p pb,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (ψ c) = x := by
    intro x
    rcases cohenRing_surj_residue p pb x with ⟨c, hc⟩
    refine ⟨c, (PerfectClosure.of k p).injective ?_⟩
    rw [hψ_res c, hc]
  have hC_unit_iff : ∀ z : CohenRing p pb, IsUnit z ↔ z.1.coeff 0 ≠ 0 := by
    intro z
    constructor
    · intro hu; exact (witt_isUnit_iff p z.1).mp (hu.map (CohenRing p pb).subtype)
    · intro hc0
      have hz0 : z ≠ 0 := fun h => hc0 (by rw [h]; simp)
      rcases cohenRing_exists_p_pow_mul_unit p pb z hz0 with ⟨n, u, hzu⟩
      cases n with
      | zero => rw [hzu, pow_zero, one_mul]; exact u.isUnit
      | succ m' =>
        exfalso
        apply hc0
        have hval := congrArg (fun w : CohenRing p pb => w.1.coeff 0) hzu
        simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at hval
        rw [hval]
        exact witt_p_pow_mul_coeff_zero p (m' + 1) _ 0 (Nat.zero_lt_succ m')
  by_cases hpA : (p : A) = 0
  · refine ⟨e, 1, he, fun n hn => ?_, by simp, ?_⟩
    · rw [Polynomial.coeff_one, if_neg (by omega)]
    · rw [hpA, hπ_pow, zero_mul, sub_zero]
  · have hp_m : (p : A) ∈ Ideal.span {π} := by
      rw [← hm_gen, ← Ideal.Quotient.eq_zero_iff_mem]
      change (p : k) = 0
      exact CharP.cast_eq_zero k p
    have hbot : Ideal.span {π} ^ e = ⊥ := by
      rw [Ideal.span_singleton_pow, hπ_pow, Ideal.span_singleton_zero]
    have hex_not : ∃ n : ℕ, (p : A) ∉ Ideal.span {π} ^ (n + 1) :=
      ⟨e, fun h => hpA (Ideal.mem_bot.mp (hbot ▸ Ideal.pow_le_pow_right (by omega) h))⟩
    let d := Nat.find hex_not
    have hd_not : (p : A) ∉ Ideal.span {π} ^ (d + 1) := Nat.find_spec hex_not
    have hd_ge1 : 1 ≤ d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := by omega
      rw [hd0, zero_add, pow_one] at hd_not
      exact hd_not hp_m
    have hd_mem : (p : A) ∈ Ideal.span {π} ^ d := by
      cases hd_eq : d with
      | zero => omega
      | succ m' =>
        by_contra hnot
        exact Nat.find_min hex_not (show m' < d by omega) hnot
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd_mem
    rcases hd_mem with ⟨u, hu_eq⟩
    have hu_unit : IsUnit u := by
      by_contra hnu
      have hu_m : u ∈ Ideal.span {π} := hm_gen ▸ (IsLocalRing.mem_maximalIdeal u).mpr hnu
      rw [Ideal.mem_span_singleton] at hu_m
      rcases hu_m with ⟨w, rfl⟩
      apply hd_not
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hu_eq, pow_succ]
      exact ⟨w, by ring⟩
    rcases hu_unit with ⟨uu, rfl⟩
    let v : A := (uu⁻¹ : Aˣ)
    have hπd_eq : π ^ d = (p : A) * v := by
      rw [hu_eq, mul_assoc, mul_comm (uu : A), Units.inv_mul, mul_one]
    have hp_mem_d : (p : A) ∈ Ideal.span {π} ^ d := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨uu, hu_eq⟩
    have hind : ∀ t : ℕ, 1 ≤ t → ∃ g : Polynomial (CohenRing p pb),
        (∀ n, d ≤ n → g.coeff n = 0) ∧ IsUnit (g.coeff 0) ∧
        π ^ d - (p : A) * Polynomial.eval₂ ψ π g ∈ Ideal.span {π} ^ (d + t) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t' ih =>
        by_cases ht0 : t' = 0
        · subst ht0
          rcases hψ_surj_res (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) v) with ⟨c0, hc0⟩
          have hc0_unit : IsUnit c0 := by
            rw [hC_unit_iff]
            intro h0
            have hqv0 : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) v : k) = 0 := by
              apply (PerfectClosure.of k p).injective
              rw [← hc0, hψ_res c0, h0]
              exact (map_zero (PerfectClosure.of k p)).symm
            have hv_m : v ∈ IsLocalRing.maximalIdeal A := Ideal.Quotient.eq_zero_iff_mem.mp hqv0
            exact ((IsLocalRing.mem_maximalIdeal v).mp hv_m) (uu⁻¹).isUnit
          refine ⟨Polynomial.C c0, fun n hn => by rw [Polynomial.coeff_C, if_neg (by omega)],
            by simpa using hc0_unit, ?_⟩
          rw [Polynomial.eval₂_C]
          have hv_sub : v - ψ c0 ∈ Ideal.span {π} := by
            rw [← hm_gen, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc0, sub_self]
          have hrew : π ^ d - (p : A) * ψ c0 = (p : A) * (v - ψ c0) := by linear_combination hπd_eq
          rw [hrew, pow_add, pow_one]
          exact Ideal.mul_mem_mul hp_mem_d hv_sub
        · rcases ih (by omega) with ⟨gt, hgt_deg, hgt0, hgt_mem⟩
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hgt_mem
          rcases hgt_mem with ⟨w, hw⟩
          let q := t' / d
          let r := t' % d
          have hr_lt : r < d := Nat.mod_lt t' (by omega)
          have ht_eq : d * q + r = t' := Nat.div_add_mod t' d
          rcases hψ_surj_res (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (w * v ^ (q + 1))) with ⟨c, hc⟩
          let gt1 : Polynomial (CohenRing p pb) :=
            gt + Polynomial.C ((p : CohenRing p pb) ^ q * c) * Polynomial.X ^ r
          refine ⟨gt1, ?_, ?_, ?_⟩
          · intro n hn
            have hnr : n ≠ r := by omega
            simp only [gt1, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
              hgt_deg n hn, zero_add]
            exact if_neg hnr
          · simp only [gt1, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
            by_cases hr0 : r = 0
            · rw [if_pos hr0.symm]
              have hq1 : 1 ≤ q := by
                have hpos : 0 < d * q := by omega
                exact Nat.pos_of_mul_pos_left hpos
              have hmem_max : (p : CohenRing p pb) ^ q * c ∈ IsLocalRing.maximalIdeal (CohenRing p pb) := by
                have hp_max : (p : CohenRing p pb) ∈ IsLocalRing.maximalIdeal (CohenRing p pb) :=
                  (IsLocalRing.mem_maximalIdeal (p : CohenRing p pb)).mpr hp_irred.not_isUnit
                obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
                rw [hq', pow_succ', mul_assoc]
                exact Ideal.mul_mem_right _ _ hp_max
              by_contra hnu
              have hadd_m : gt.coeff 0 + (p : CohenRing p pb) ^ q * c ∈
                  IsLocalRing.maximalIdeal (CohenRing p pb) :=
                (IsLocalRing.mem_maximalIdeal _).mpr hnu
              have hgt0_m : gt.coeff 0 ∈ IsLocalRing.maximalIdeal (CohenRing p pb) := by
                simpa using (IsLocalRing.maximalIdeal (CohenRing p pb)).sub_mem hadd_m hmem_max
              exact ((IsLocalRing.mem_maximalIdeal _).mp hgt0_m) hgt0
            · rw [if_neg (Ne.symm hr0), add_zero]
              exact hgt0
          · have heval1 : Polynomial.eval₂ ψ π gt1 =
                Polynomial.eval₂ ψ π gt + (p : A) ^ q * ψ c * π ^ r := by
              simp only [gt1, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
              rw [Polynomial.eval₂_C, map_mul, map_pow, map_natCast]
            have hsub_m : w * v ^ (q + 1) - ψ c ∈ Ideal.span {π} := by
              rw [← hm_gen, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc, sub_self]
            have hexp : d + t' = d * (q + 1) + r := by rw [mul_add, mul_one]; omega
            have hπ_dt : π ^ (d + t') = (p : A) ^ (q + 1) * v ^ (q + 1) * π ^ r := by
              rw [hexp, pow_add, pow_mul, hπd_eq, mul_pow]
            have hdiff : π ^ d - (p : A) * Polynomial.eval₂ ψ π gt1 =
                ((p : A) ^ (q + 1) * π ^ r) * (w * v ^ (q + 1) - ψ c) := by
              rw [heval1]
              calc π ^ d - (p : A) * (Polynomial.eval₂ ψ π gt + (p : A) ^ q * ψ c * π ^ r)
                  = (π ^ d - (p : A) * Polynomial.eval₂ ψ π gt) - (p : A) ^ (q + 1) * ψ c * π ^ r := by
                      rw [pow_succ']; ring
                _ = π ^ (d + t') * w - (p : A) ^ (q + 1) * ψ c * π ^ r := by rw [hw]
                _ = (p : A) ^ (q + 1) * v ^ (q + 1) * π ^ r * w - (p : A) ^ (q + 1) * ψ c * π ^ r := by
                      rw [hπ_dt]
                _ = ((p : A) ^ (q + 1) * π ^ r) * (w * v ^ (q + 1) - ψ c) := by ring
            rw [hdiff]
            have hpq_mem : (p : A) ^ (q + 1) * π ^ r ∈ Ideal.span {π} ^ (d + t') := by
              have h1 : (p : A) ^ (q + 1) ∈ Ideal.span {π} ^ (d * (q + 1)) := by
                rw [pow_mul]
                exact Ideal.pow_mem_pow hp_mem_d (q + 1)
              have h2 : π ^ r ∈ Ideal.span {π} ^ r := by
                rw [Ideal.span_singleton_pow]
                exact Ideal.subset_span rfl
              have h3 := Ideal.mul_mem_mul h1 h2
              rw [← pow_add, ← hexp] at h3
              exact h3
            have h4 := Ideal.mul_mem_mul hpq_mem hsub_m
            rw [← pow_succ, add_assoc] at h4
            exact h4
    rcases hind e he with ⟨ge, hge_deg, hge0, hge_mem⟩
    have hle : Ideal.span {π} ^ (d + e) ≤ Ideal.span {π} ^ e := Ideal.pow_le_pow_right (by omega)
    exact ⟨d, ge, hd_ge1, hge_deg, hge0, Ideal.mem_bot.mp (hbot ▸ hle hge_mem)⟩

/-- Main char-`p` residue field DVR lifting theorem: any local Artinian PIR `A` whose residue field
    `k = A ⧸ m` has characteristic `p` (`p` prime) is isomorphic to `V ⧸ (ϖ) ^ e` for a
    characteristic-`0` DVR `V` of cardinality `|k| ^ ℵ₀`! -/
theorem exists_charZero_dvr_quotient_of_charP {A : Type u} [CommRing A] [IsLocalRing A]
    (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP (IsLocalRing.ResidueField A) p]
    {π : A} {e : ℕ} (he : 1 ≤ e)
    (hm_gen : IsLocalRing.maximalIdeal A = Ideal.span {π})
    (hπ_pow : π ^ e = 0) (hπ_ne : π ^ (e - 1) ≠ 0) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : CharZero V) (ϖ : V) (eV : ℕ),
      Irreducible ϖ ∧ 1 ≤ eV ∧
      Cardinal.mk V = Cardinal.mk (IsLocalRing.ResidueField A) ^ Cardinal.aleph0 ∧
      Nonempty (V ⧸ Ideal.span {ϖ} ^ eV ≃+* A) := by
  let k := IsLocalRing.ResidueField A
  have hm_pow : (IsLocalRing.maximalIdeal A) ^ e = ⊥ := by
    rw [hm_gen, Ideal.span_singleton_pow, hπ_pow, Ideal.span_singleton_zero]
  obtain ⟨pb0⟩ := exists_p_basis (k := k) p
  let pb : PBasis' k p := ⟨pb0.B, pb0.gen, pb0.indep⟩
  have hC_dvr : IsDiscreteValuationRing (CohenRing p pb) := cohenRing_dvr p pb
  have hC_cz : CharZero (CohenRing p pb) := cohenRing_charZero p pb
  have hp_irred : Irreducible (p : CohenRing p pb) := cohenRing_p_irreducible p pb
  have hC_card : Cardinal.mk (CohenRing p pb) = Cardinal.mk k ^ Cardinal.aleph0 := cohenRing_card p pb
  have hC_inf : Cardinal.aleph0 ≤ Cardinal.mk (CohenRing p pb) := by
    rw [hC_card]
    have hk2 : (2 : Cardinal.{u}) ≤ Cardinal.mk k := by
      have hinj : Function.Injective (fun b : ULift.{u} Bool => if b.down then (1 : k) else 0) := by
        rintro ⟨a⟩ ⟨b⟩ h; cases a <;> cases b <;> simp_all
      simpa using Cardinal.mk_le_of_injective hinj
    calc Cardinal.aleph0 ≤ 2 ^ Cardinal.aleph0 := le_of_lt (Cardinal.cantor Cardinal.aleph0)
      _ ≤ Cardinal.mk k ^ Cardinal.aleph0 := Cardinal.power_le_power_right hk2
  obtain ⟨ψ, hψ_res⟩ := cohenRing_hom_to_localArtinian p he hm_pow pb
  have hψ_surj_res : ∀ x : k, ∃ c : CohenRing p pb,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (ψ c) = x := by
    intro x
    rcases cohenRing_surj_residue p pb x with ⟨c, hc⟩
    refine ⟨c, (PerfectClosure.of k p).injective ?_⟩
    rw [hψ_res c, hc]
  have hpi_expand : ∀ (n : ℕ) (a : A),
      ∃ (c : Fin n → CohenRing p pb) (r : A),
        a = (∑ i : Fin n, ψ (c i) * π ^ i.1) + r * π ^ n := by
    intro n
    induction n with
    | zero => intro a; exact ⟨Fin.elim0, a, by simp⟩
    | succ t ih =>
      intro a
      rcases ih a with ⟨c, r, hr⟩
      rcases hψ_surj_res (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) r) with ⟨ct, hct⟩
      have hsub_m : r - ψ ct ∈ Ideal.span {π} := by
        rw [← hm_gen, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hct, sub_self]
      rw [Ideal.mem_span_singleton] at hsub_m
      rcases hsub_m with ⟨r', hr'⟩
      refine ⟨Fin.snoc (α := fun _ => CohenRing p pb) c ct, r', ?_⟩
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hsum_eq : ∑ i : Fin t, ψ (Fin.snoc (α := fun _ => CohenRing p pb) c ct i.castSucc) * π ^ i.1 =
          ∑ i : Fin t, ψ (c i) * π ^ i.1 :=
        Finset.sum_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
      rw [hsum_eq]
      have hr_eq : r = ψ ct + π * r' := by linear_combination hr'
      rw [hr, hr_eq, pow_succ]
      ring
  -- Case 1: `e = 1`
  by_cases he1 : e = 1
  · subst he1
    have hπ0 : π = 0 := by simpa using hπ_pow
    have hψ_surj : Function.Surjective ψ := by
      intro a
      rcases hpi_expand 1 a with ⟨c, r, hr⟩
      refine ⟨c 0, ?_⟩
      rw [hr, Fin.sum_univ_one]
      simp [hπ0]
    have hψ_ker : RingHom.ker ψ = Ideal.span {(p : CohenRing p pb)} ^ 1 := by
      rw [pow_one]
      apply le_antisymm
      · intro z hz
        have hz0 : ψ z = 0 := hz
        have hc0 : z.1.coeff 0 = 0 := by
          rw [← hψ_res z, hz0]
          have hq0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (0 : A) = (0 : k) := map_zero _
          change PerfectClosure.of k p (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (0 : A)) = 0
          rw [hq0]
          exact map_zero (PerfectClosure.of k p)
        rw [Ideal.mem_span_singleton]
        by_cases hzeq : z = 0
        · rw [hzeq]; exact dvd_zero _
        · rcases cohenRing_exists_p_pow_mul_unit p pb z hzeq with ⟨n, u, hzu⟩
          cases n with
          | zero =>
            exfalso
            rw [hzu, pow_zero, one_mul] at hc0
            exact (witt_isUnit_iff p _).mp (u.isUnit.map (CohenRing p pb).subtype) hc0
          | succ m' =>
            rw [hzu, pow_succ', mul_assoc]
            exact dvd_mul_right _ _
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        change ψ (p : CohenRing p pb) = 0
        rw [map_natCast]
        have hp_m : (p : A) ∈ IsLocalRing.maximalIdeal A := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change (p : k) = 0
          exact CharP.cast_eq_zero k p
        rw [hm_gen, hπ0, Ideal.span_singleton_zero, Ideal.mem_bot] at hp_m
        exact hp_m
    refine ⟨CohenRing p pb, inferInstance, inferInstance, hC_dvr, hC_cz, (p : CohenRing p pb),
      1, hp_irred, le_rfl, hC_card, ?_⟩
    exact ⟨(Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)⟩
  -- Case 2: `2 ≤ e`
  obtain ⟨d, g, hd, hg_deg, hg0, heval0⟩ :=
    exists_eisenstein_poly_of_localArtinian p he hm_gen hπ_pow pb ψ hψ_res
  let f : Polynomial (CohenRing p pb) := Polynomial.X ^ d - Polynomial.C (p : CohenRing p pb) * g
  let V := AdjoinRoot f
  let ϖ : V := AdjoinRoot.root f
  obtain ⟨hV_dom, hV_dvr, hV_cz, hϖ_irred, hV_card⟩ :=
    eisenstein_dvr hp_irred hd hg_deg hg0 hC_inf
  have hf_eval : Polynomial.eval₂ ψ π f = 0 := by
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul]
    rw [Polynomial.eval₂_C, map_natCast]
    exact heval0
  let Φ : V →+* A := AdjoinRoot.lift ψ π hf_eval
  have hΦ_surj : Function.Surjective Φ := by
    intro a
    rcases hpi_expand e a with ⟨c, r, hr⟩
    refine ⟨∑ i : Fin e, AdjoinRoot.of f (c i) * ϖ ^ i.1, ?_⟩
    rw [hr, hπ_pow, mul_zero, add_zero, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    show AdjoinRoot.lift ψ π hf_eval (AdjoinRoot.of f (c i)) *
      (AdjoinRoot.lift ψ π hf_eval (AdjoinRoot.root f)) ^ i.1 = ψ (c i) * π ^ i.1
    rw [AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  have hΦ_ker : RingHom.ker Φ = Ideal.span {ϖ} ^ e := by
    apply le_antisymm
    · intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact (Ideal.span {ϖ} ^ e).zero_mem
      · rcases IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ_irred with ⟨n, u, rfl⟩
        have hne_lt : ¬ n < e := by
          intro hlt
          have h0 : Φ ((u : V) * ϖ ^ n) = 0 := hx
          rw [map_mul, map_pow] at h0
          have hΦϖ : Φ ϖ = π := AdjoinRoot.lift_root _
          rw [hΦϖ] at h0
          have hπn0 : π ^ n = 0 := by
            have := congrArg (fun a : A => Φ (u⁻¹ : Vˣ) * a) h0
            simp only [mul_zero, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this
            exact this
          apply hπ_ne
          have hexp : e - 1 = n + (e - 1 - n) := by omega
          rw [hexp, pow_add, hπn0, zero_mul]
        have hge : e ≤ n := by omega
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ hge) _
    · rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
      change Φ (ϖ ^ e) = 0
      rw [map_pow]
      have hΦϖ : Φ ϖ = π := AdjoinRoot.lift_root _
      rw [hΦϖ, hπ_pow]
  refine ⟨V, inferInstance, hV_dom, hV_dvr, hV_cz, ϖ, e, hϖ_irred, he, hV_card.trans hC_card, ?_⟩
  exact ⟨(Ideal.quotEquivOfEq hΦ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hΦ_surj)⟩

end CharPDVRLift




section SemilocalPID


/-- Cardinality of `Subfield.closure S` is at most `max ℵ₀ |S|`. -/
lemma card_subfield_closure_le {K : Type u} [Field K] (S : Set K) :
    Cardinal.mk (Subfield.closure S) ≤ max Cardinal.aleph0 (Cardinal.mk S) := by
  let step : Set K → Set K := fun T =>
    T ∪ (Set.image2 (· + ·) T T) ∪ (Set.image2 (· * ·) T T) ∪
      (Neg.neg '' T) ∪ (Inv.inv '' T)
  let iter : ℕ → Set K := Nat.rec (S ∪ {0, 1}) (fun _ T => step T)
  let U : Set K := ⋃ n : ℕ, iter n
  have hmono : Monotone iter := by
    refine monotone_nat_of_le_succ fun n => ?_
    intro x hx
    exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hU_sub : Subfield.closure S ≤
      ({ carrier := U
         zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
         one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
         add_mem' := by
           rintro a b ha hb
           rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
           rcases Set.mem_iUnion.mp hb with ⟨m, hm⟩
           refine Set.mem_iUnion.mpr ⟨max n m + 1, ?_⟩
           exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hmono (le_max_left n m) hn,
             b, hmono (le_max_right n m) hm, rfl⟩)))
         neg_mem' := by
           rintro a ha
           rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
           exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨a, hn, rfl⟩)⟩
         mul_mem' := by
           rintro a b ha hb
           rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
           rcases Set.mem_iUnion.mp hb with ⟨m, hm⟩
           refine Set.mem_iUnion.mpr ⟨max n m + 1, ?_⟩
           exact Or.inl (Or.inl (Or.inr ⟨a, hmono (le_max_left n m) hn,
             b, hmono (le_max_right n m) hm, rfl⟩))
         inv_mem' := by
           rintro a ha
           rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
           exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩ } : Subfield K) := by
    rw [Subfield.closure_le]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  set μ : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk S)
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hiter_le : ∀ n : ℕ, Cardinal.mk ↥(iter n) ≤ μ := by
    intro n
    induction n with
    | zero =>
      calc Cardinal.mk (S ∪ {0, 1} : Set K)
          ≤ Cardinal.mk S + Cardinal.mk ({0, 1} : Set K) := Cardinal.mk_union_le _ _
        _ ≤ μ + μ := by
          gcongr
          · exact le_max_right _ _
          · exact le_trans (le_of_lt (Cardinal.lt_aleph0_of_finite _)) hμ_inf
        _ = μ := Cardinal.add_eq_self hμ_inf
    | succ m ih =>
      have hprod : Cardinal.mk (↥(iter m) × ↥(iter m)) ≤ μ := by
        rw [Cardinal.mk_prod, Cardinal.lift_id]
        calc Cardinal.mk ↥(iter m) * Cardinal.mk ↥(iter m)
            ≤ μ * μ := mul_le_mul' ih ih
          _ = μ := Cardinal.mul_eq_self hμ_inf
      have himg2 : ∀ (f : K → K → K), Cardinal.mk ↥(Set.image2 f (iter m) (iter m)) ≤ μ := by
        intro f
        have hsurj : Function.Surjective (fun p : ↥(iter m) × ↥(iter m) =>
            (⟨f p.1.1 p.2.1, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩ : Set.image2 f (iter m) (iter m))) := by
          rintro ⟨_, ⟨a, ha, b, hb, rfl⟩⟩
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        exact le_trans (Cardinal.mk_le_of_surjective hsurj) hprod
      have himg1 : ∀ (f : K → K), Cardinal.mk ↥(f '' iter m) ≤ μ := fun f =>
        le_trans Cardinal.mk_image_le ih
      have hadd : ∀ a b : Cardinal.{u}, a ≤ μ → b ≤ μ → a + b ≤ μ := fun a b ha hb =>
        le_trans (add_le_add ha hb) (Cardinal.add_eq_self hμ_inf).le
      calc Cardinal.mk ↥(iter (m + 1))
          = Cardinal.mk ↥(step (iter m)) := rfl
        _ ≤ Cardinal.mk ↥((iter m ∪ Set.image2 (· + ·) (iter m) (iter m) ∪
              Set.image2 (· * ·) (iter m) (iter m) ∪ (Neg.neg '' iter m) : Set K)) +
            Cardinal.mk ↥((Inv.inv '' iter m : Set K)) := Cardinal.mk_union_le _ _
        _ ≤ μ := hadd _ _
              (le_trans (Cardinal.mk_union_le _ _) (hadd _ _
                (le_trans (Cardinal.mk_union_le _ _) (hadd _ _
                  (le_trans (Cardinal.mk_union_le _ _) (hadd _ _ ih (himg2 _)))
                  (himg2 _)))
                (himg1 _)))
              (himg1 _)
  have hU_surj : Function.Surjective (fun p : Σ n : ℕ, ↥(iter n) =>
      (⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩ : ↥U)) := by
    rintro ⟨x, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact ⟨⟨n, ⟨x, hn⟩⟩, rfl⟩
  calc Cardinal.mk (Subfield.closure S)
      ≤ Cardinal.mk ↥U := Cardinal.mk_le_mk_of_subset hU_sub
    _ ≤ Cardinal.mk (Σ n : ℕ, ↥(iter n)) := Cardinal.mk_le_of_surjective hU_surj
    _ = Cardinal.sum (fun n : ℕ => Cardinal.mk ↥(iter n)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ => μ) := Cardinal.sum_le_sum _ _ hiter_le
    _ = Cardinal.aleph0 * μ := by
          rw [Cardinal.sum_const]
          simp [Cardinal.lift_aleph0]
    _ ≤ μ * μ := mul_le_mul' hμ_inf le_rfl
    _ = μ := Cardinal.mul_eq_self hμ_inf

/-- Cardinality of `Polynomial E` is at most `max ℵ₀ |E|`. -/
lemma card_polynomial_le {E : Type u} [Semiring E] :
    Cardinal.mk (Polynomial E) ≤ max Cardinal.aleph0 (Cardinal.mk E) := by
  set μ : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk E)
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  let φ : (Σ n : ℕ, Fin n → E) → Polynomial E :=
    fun ⟨n, c⟩ => ∑ i : Fin n, Polynomial.monomial i.1 (c i)
  have hsurj : Function.Surjective φ := by
    intro P
    refine ⟨⟨P.natDegree + 1, fun i => P.coeff i.1⟩, ?_⟩
    dsimp [φ]
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hne
        rw [if_neg]
        intro h; exact hne (Fin.ext h)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i _
        rw [if_neg (by omega)]
  have hcard_fin : ∀ n : ℕ, Cardinal.mk (Fin n → E) ≤ μ := by
    intro n
    induction n with
    | zero =>
      simp only [Cardinal.mk_fintype, Fintype.card_ofSubsingleton, Nat.cast_one]
      exact le_trans (le_of_lt (Cardinal.one_lt_aleph0)) hμ_inf
    | succ m ih =>
      have e : (Fin (m + 1) → E) ≃ E × (Fin m → E) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨a, g⟩ => by ext <;> rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact le_trans (mul_le_mul' (le_max_right _ _) ih) (Cardinal.mul_eq_self hμ_inf).le
  calc Cardinal.mk (Polynomial E)
      ≤ Cardinal.mk (Σ n : ℕ, Fin n → E) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.sum (fun n : ℕ => Cardinal.mk (Fin n → E)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ => μ) := Cardinal.sum_le_sum _ _ hcard_fin
    _ = Cardinal.aleph0 * μ := by rw [Cardinal.sum_const]; simp [Cardinal.lift_aleph0]
    _ ≤ μ * μ := mul_le_mul' hμ_inf le_rfl
    _ = μ := Cardinal.mul_eq_self hμ_inf

/-- Cardinality of elements of `K` algebraic over a subfield `E ≤ K` is at most `max ℵ₀ |E|`. -/
lemma card_algebraic_over_subfield_le {K : Type u} [Field K] (E : Subfield K) :
    let _ : Algebra E K := E.subtype.toAlgebra
    Cardinal.mk { x : K | IsAlgebraic E x } ≤ max Cardinal.aleph0 (Cardinal.mk E) := by
  let _ : Algebra E K := E.subtype.toAlgebra
  set μ : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk E)
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hsub : { x : K | IsAlgebraic E x } ⊆
      ⋃ P : { P : Polynomial E // P ≠ 0 }, { x : K | x ∈ (P.1.map E.subtype).roots } := by
    rintro x ⟨P, hP0, hPx⟩
    refine Set.mem_iUnion.mpr ⟨⟨P, hP0⟩, ?_⟩
    rw [Set.mem_ofPred_eq, Polynomial.mem_roots ((Polynomial.map_ne_zero_iff E.subtype_injective).mpr hP0)]
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hPx
  have hfin : ∀ P : { P : Polynomial E // P ≠ 0 },
      Cardinal.mk ({ x : K | x ∈ (P.1.map E.subtype).roots } : Set K) ≤ Cardinal.aleph0 := by
    intro P
    have : Finite ({ x : K | x ∈ (P.1.map E.subtype).roots } : Set K) :=
      (P.1.map E.subtype).roots.toFinset.finite_toSet.subset fun x hx =>
        Multiset.mem_toFinset.mpr hx
    exact le_of_lt (Cardinal.lt_aleph0_of_finite _)
  calc Cardinal.mk { x : K | IsAlgebraic E x }
      ≤ Cardinal.mk (⋃ P : { P : Polynomial E // P ≠ 0 },
          { x : K | x ∈ (P.1.map E.subtype).roots }) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.sum (fun P : { P : Polynomial E // P ≠ 0 } =>
          Cardinal.mk ({ x : K | x ∈ (P.1.map E.subtype).roots } : Set K)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : { P : Polynomial E // P ≠ 0 } => Cardinal.aleph0) :=
          Cardinal.sum_le_sum _ _ hfin
    _ = Cardinal.mk { P : Polynomial E // P ≠ 0 } * Cardinal.aleph0 := by
          rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    _ ≤ Cardinal.mk (Polynomial E) * μ :=
          mul_le_mul' (Cardinal.mk_subtype_le _) hμ_inf
    _ ≤ μ * μ := mul_le_mul' card_polynomial_le le_rfl
    _ = μ := Cardinal.mul_eq_self hμ_inf

/-- Existence of a transcendental element inside any subset `T ⊆ V` of cardinality `κ`
    when `S ⊆ Frac(V)` has cardinality `< κ` and `ℵ₀ < κ`. -/
lemma exists_transcendental_in_target {V : Type u} [CommRing V] [IsDomain V]
    {κ : Cardinal.{u}} (hκ_unc : Cardinal.aleph0 < κ)
    {T : Set V} (hT : Cardinal.mk T = κ)
    {S : Set (FractionRing V)} (hS : Cardinal.mk S < κ) :
    let E := Subfield.closure S
    let _ : Algebra E (FractionRing V) := E.subtype.toAlgebra
    ∃ t ∈ T, ¬ IsAlgebraic E (algebraMap V (FractionRing V) t) := by
  let E := Subfield.closure S
  let _ : Algebra E (FractionRing V) := E.subtype.toAlgebra
  have hE_lt : Cardinal.mk E < κ :=
    lt_of_le_of_lt (card_subfield_closure_le S) (max_lt hκ_unc hS)
  have halg_lt : Cardinal.mk { x : FractionRing V | IsAlgebraic E x } < κ :=
    lt_of_le_of_lt (card_algebraic_over_subfield_le E) (max_lt hκ_unc hE_lt)
  by_contra hall
  have hall' : ∀ t ∈ T, IsAlgebraic E (algebraMap V (FractionRing V) t) := by
    intro t ht
    by_contra hnt
    exact hall ⟨t, ht, hnt⟩
  let f : T → { x : FractionRing V | IsAlgebraic E x } :=
    fun t => ⟨algebraMap V (FractionRing V) t.1, hall' t.1 t.2⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    apply Subtype.ext
    exact IsFractionRing.injective V (FractionRing V) (congrArg Subtype.val h)
  have hle : κ ≤ Cardinal.mk { x : FractionRing V | IsAlgebraic E x } := by
    rw [← hT]
    exact Cardinal.mk_le_of_injective hf_inj
  exact not_lt_of_ge hle halg_lt

/-- Transfinite construction of an algebraically independent map `φ : Γ → V` hitting prescribed
    targets of cardinality `κ` inside a characteristic-0 domain `V` of cardinality `κ`. -/
lemma exists_alg_indep_hitting_targets {V : Type u} [CommRing V] [IsDomain V] [CharZero V]
    {Γ : Type u} {κ : Cardinal.{u}} (hκ_unc : Cardinal.aleph0 < κ) (hΓ_le : Cardinal.mk Γ ≤ κ)
    (target : Γ → Set V) (htarget : ∀ γ, Cardinal.mk (target γ) = κ) :
    ∃ φ : Γ → V, (∀ γ, φ γ ∈ target γ) ∧
      Function.Injective (MvPolynomial.aeval (R := ℚ) (fun γ => algebraMap V (FractionRing V) (φ γ))) := by
  -- Well-order `Γ` with order type `(Cardinal.mk Γ).ord`
  obtain ⟨rel, hwo, htype⟩ := Cardinal.exists_ord_eq Γ
  have hwf : WellFounded rel := hwo.wf
  -- Every strict initial segment `{γ' | rel γ' γ}` has cardinality `< κ`
  have hinit_lt : ∀ γ : Γ, Cardinal.mk { γ' : Γ | rel γ' γ } < κ := by
    intro γ
    have hlt_ord : Ordinal.typein rel γ < (Cardinal.mk Γ).ord := by
      rw [htype]
      exact Ordinal.typein_lt_type rel γ
    have hcard_lt : (Ordinal.typein rel γ).card < Cardinal.mk Γ :=
      Cardinal.lt_ord.mp hlt_ord
    have hmk_eq : Cardinal.mk { γ' : Γ | rel γ' γ } = (Ordinal.typein rel γ).card := by
      rw [Ordinal.card_typein]; rfl
    rw [hmk_eq]
    exact lt_of_lt_of_le hcard_lt hΓ_le
  -- Define `φ : Γ → V` by well-founded recursion, picking a transcendental element in `target γ`
  let step : ∀ γ : Γ, (∀ γ' : Γ, rel γ' γ → V) → V := fun γ prev =>
    let S : Set (FractionRing V) :=
      Set.range fun p : { γ' : Γ // rel γ' γ } => algebraMap V (FractionRing V) (prev p.1 p.2)
    have hS : Cardinal.mk S < κ :=
      lt_of_le_of_lt (Cardinal.mk_range_le) (hinit_lt γ)
    (exists_transcendental_in_target hκ_unc (htarget γ) hS).choose
  let φ : Γ → V := WellFounded.fix hwf step
  have hφ_eq : ∀ γ : Γ, φ γ = step γ (fun γ' _ => φ γ') := fun γ =>
    WellFounded.fix_eq hwf step γ
  have hφ_mem : ∀ γ : Γ, φ γ ∈ target γ := by
    intro γ
    rw [hφ_eq γ]
    dsimp [step]
    exact (exists_transcendental_in_target hκ_unc (htarget γ)
      (lt_of_le_of_lt Cardinal.mk_range_le (hinit_lt γ))).choose_spec.1
  have hφ_trans : ∀ γ : Γ,
      let S : Set (FractionRing V) :=
        Set.range fun p : { γ' : Γ // rel γ' γ } => algebraMap V (FractionRing V) (φ p.1)
      let E := Subfield.closure S
      let _ : Algebra E (FractionRing V) := E.subtype.toAlgebra
      ¬ IsAlgebraic E (algebraMap V (FractionRing V) (φ γ)) := by
    intro γ
    rw [hφ_eq γ]
    dsimp [step]
    exact (exists_transcendental_in_target hκ_unc (htarget γ)
      (lt_of_le_of_lt Cardinal.mk_range_le (hinit_lt γ))).choose_spec.2
  refine ⟨φ, hφ_mem, ?_⟩
  -- Prove injectivity of `MvPolynomial.aeval (algebraMap ∘ φ)` by strong induction on max variable
  rw [injective_iff_map_eq_zero]
  intro P hP_eval
  by_contra hP0
  -- Induct on `P.vars.card`
  have hgen : ∀ n : ℕ, ∀ Q : MvPolynomial Γ ℚ, Q.vars.card = n → Q ≠ 0 →
      MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ)) Q ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hQcard hQ0 hQeval
      by_cases hvars : Q.vars.Nonempty
      · -- Find the maximal element `γ₀` of `Q.vars` under the well-order `rel`
        have hex_max : ∃ γ₀ ∈ Q.vars, ∀ γ' ∈ Q.vars, γ' ≠ γ₀ → rel γ' γ₀ := by
          -- Induct on finite nonempty sets using trichotomy of `hwo.tricho`
          clear hQcard hQ0 hQeval ih n
          revert hvars
          refine Finset.induction_on Q.vars (by simp) ?_
          intro a s ha ih _
          by_cases hs : s.Nonempty
          · rcases ih hs with ⟨m, hm_mem, hm_max⟩
            rcases trichotomous_of rel a m with ham | rfl | hma
            · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun γ' hγ' hne => ?_⟩
              rcases Finset.mem_insert.mp hγ' with rfl | hγ's
              · exact ham
              · exact hm_max γ' hγ's hne
            · exact (ha hm_mem).elim
            · refine ⟨a, Finset.mem_insert_self a s, fun γ' hγ' hne => ?_⟩
              rcases Finset.mem_insert.mp hγ' with rfl | hγ's
              · exact (hne rfl).elim
              · by_cases hγm : γ' = m
                · exact hγm ▸ hma
                · exact trans_of rel (hm_max γ' hγ's hγm) hma
          · rw [Finset.not_nonempty_iff_eq_empty] at hs
            subst hs
            exact ⟨a, Finset.mem_singleton_self a, fun γ' hγ' hne =>
              (hne (Finset.mem_singleton.mp hγ')).elim⟩
        rcases hex_max with ⟨γ₀, hγ₀_mem, hγ₀_max⟩
        -- Express `Q` as a univariate polynomial in `X γ₀` over `MvPolynomial Γ ℚ`
        let cPoly (k : ℕ) : MvPolynomial Γ ℚ :=
          ∑ m ∈ Q.support.filter (fun m => m γ₀ = k),
            MvPolynomial.monomial (m.erase γ₀) (Q.coeff m)
        -- Every `cPoly k` only uses variables in `Q.vars.erase γ₀`
        have hcPoly_vars : ∀ k : ℕ, (cPoly k).vars ⊆ Q.vars.erase γ₀ := by
          intro k γ hγ
          rw [MvPolynomial.mem_vars_iff_mem_support] at hγ
          rcases hγ with ⟨d, hd_supp, hγd⟩
          have hd_ne : (cPoly k).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_supp
          simp only [cPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hd_ne
          have hex_m : ∃ m ∈ Q.support.filter (fun m => m γ₀ = k), m.erase γ₀ = d := by
            by_contra hnone
            push Not at hnone
            apply hd_ne
            apply Finset.sum_eq_zero
            intro m hm
            rw [if_neg (hnone m hm)]
          rcases hex_m with ⟨m, hm, hmd⟩
          simp only [Finset.mem_filter] at hm
          rw [← hmd, Finsupp.support_erase] at hγd
          rw [Finset.mem_erase] at hγd ⊢
          exact ⟨hγd.1, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm.1, hγd.2⟩⟩
        -- Choose some `m₀ ∈ Q.support` so `cPoly (m₀ γ₀) ≠ 0`
        have hQsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
        rcases hQsupp_ne with ⟨m₀, hm₀⟩
        let k₀ : ℕ := m₀ γ₀
        have hcPoly_ne : cPoly k₀ ≠ 0 := by
          intro h0
          have hcoeff0 := congrArg (MvPolynomial.coeff (m₀.erase γ₀)) h0
          simp only [cPoly, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum,
            MvPolynomial.coeff_monomial] at hcoeff0
          rw [Finset.sum_eq_single m₀] at hcoeff0
          · rw [if_pos rfl] at hcoeff0
            exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff0
          · intro m hm hne
            rw [if_neg]
            intro herase
            apply hne
            simp only [Finset.mem_filter] at hm
            ext γ
            by_cases hγγ : γ = γ₀
            · subst hγγ; exact hm.2
            · have := congrArg (fun f : Γ →₀ ℕ => f γ) herase
              simpa [Finsupp.erase_ne hγγ] using this
          · intro h; exact (h (Finset.mem_filter.mpr ⟨hm₀, rfl⟩)).elim
        -- Let `E := Subfield.closure (algebraMap ∘ φ '' {γ' | rel γ' γ₀})`
        let S₀ : Set (FractionRing V) :=
          Set.range fun p : { γ' : Γ // rel γ' γ₀ } => algebraMap V (FractionRing V) (φ p.1)
        let E : Subfield (FractionRing V) := Subfield.closure S₀
        let _ : Algebra E (FractionRing V) := E.subtype.toAlgebra
        -- Every `MvPolynomial.aeval (algebraMap ∘ φ) (cPoly k)` lies in `E`
        have haeval_in_E : ∀ (R : MvPolynomial Γ ℚ),
            (∀ γ ∈ R.vars, rel γ γ₀) →
            MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ)) R ∈ E := by
          intro R hR
          rw [R.as_sum, map_sum]
          apply Subfield.sum_mem
          intro m hm
          rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
          -- `algebraMap ℚ (FractionRing V) (R.coeff m) ∈ E` and each `φ γ ∈ E`
          have hrat_mem : ∀ q : ℚ, algebraMap ℚ (FractionRing V) q ∈ E := by
            intro q
            rw [show algebraMap ℚ (FractionRing V) q = (q : FractionRing V) from rfl,
              Rat.cast_def]
            exact E.div_mem (intCast_mem E q.num) (natCast_mem E q.den)
          have hprod_mem : (m.prod fun γ e => (algebraMap V (FractionRing V) (φ γ)) ^ e) ∈ E := by
            rw [Finsupp.prod]
            apply Subfield.prod_mem
            intro γ hγ
            apply Subfield.pow_mem
            have hrel : rel γ γ₀ := hR γ ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, hγ⟩)
            exact Subfield.subset_closure ⟨⟨γ, hrel⟩, rfl⟩
          simpa [Algebra.smul_def] using E.mul_mem (hrat_mem (R.coeff m)) hprod_mem
        have hcPoly_in_E : ∀ k : ℕ,
            MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ)) (cPoly k) ∈ E := by
          intro k
          apply haeval_in_E
          intro γ hγ
          have hmem := hcPoly_vars k hγ
          rw [Finset.mem_erase] at hmem
          exact hγ₀_max γ hmem.2 hmem.1
        -- Build nonzero polynomial `F : Polynomial E` with root `algebraMap V _ (φ γ₀)`
        let degBound : ℕ := Q.support.sup (fun m => m γ₀) + 1
        let F : Polynomial E :=
          ∑ k ∈ Finset.range degBound, Polynomial.monomial k
            ⟨MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ)) (cPoly k),
              hcPoly_in_E k⟩
        have hk₀_lt : k₀ < degBound := by
          have hle : m₀ γ₀ ≤ Q.support.sup (fun m => m γ₀) :=
            Finset.le_sup (f := fun m : Γ →₀ ℕ => m γ₀) hm₀
          omega
        have hF_ne : F ≠ 0 := by
          intro hF0
          have hcoeff := congrArg (fun p : Polynomial E => p.coeff k₀) hF0
          simp only [F, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
            Polynomial.coeff_monomial] at hcoeff
          rw [Finset.sum_eq_single k₀] at hcoeff
          · rw [if_pos rfl] at hcoeff
            have heval0 : MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ))
                (cPoly k₀) = 0 := congrArg Subtype.val hcoeff
            have hcard_lt : (cPoly k₀).vars.card < n := by
              rw [← hQcard]
              exact lt_of_le_of_lt (Finset.card_le_card (hcPoly_vars k₀))
                (Finset.card_erase_lt_of_mem hγ₀_mem)
            exact ih (cPoly k₀).vars.card hcard_lt (cPoly k₀) rfl hcPoly_ne heval0
          · intro k _ hne; rw [if_neg hne]
          · intro h; exact (h (Finset.mem_range.mpr hk₀_lt)).elim
        have hF_eval : Polynomial.aeval (algebraMap V (FractionRing V) (φ γ₀)) F = 0 := by
          rw [← hQeval]
          simp only [F, map_sum, Polynomial.aeval_monomial]
          change ∑ k ∈ Finset.range degBound,
              MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ)) (cPoly k) *
                (algebraMap V (FractionRing V) (φ γ₀)) ^ k =
            MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ)) Q
          conv_rhs => rw [Q.as_sum, map_sum]
          calc ∑ k ∈ Finset.range degBound,
                  MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ)) (cPoly k) *
                    (algebraMap V (FractionRing V) (φ γ₀)) ^ k
              = ∑ k ∈ Finset.range degBound,
                  ∑ m ∈ Q.support.filter (fun m => m γ₀ = k),
                    MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ))
                      (MvPolynomial.monomial (m.erase γ₀) (Q.coeff m)) *
                      (algebraMap V (FractionRing V) (φ γ₀)) ^ (m γ₀) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [cPoly, map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun m hm => ?_
                simp only [Finset.mem_filter] at hm
                rw [hm.2]
            _ = ∑ m ∈ Q.support,
                  MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ))
                    (MvPolynomial.monomial (m.erase γ₀) (Q.coeff m)) *
                    (algebraMap V (FractionRing V) (φ γ₀)) ^ (m γ₀) := by
                rw [← Finset.sum_biUnion]
                · refine Finset.sum_congr ?_ (fun _ _ => rfl)
                  ext m
                  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
                  constructor
                  · rintro ⟨_, _, hm, _⟩; exact hm
                  · intro hm
                    have hle : m γ₀ ≤ Q.support.sup (fun m => m γ₀) :=
                      Finset.le_sup (f := fun m : Γ →₀ ℕ => m γ₀) hm
                    exact ⟨m γ₀, by omega, hm, rfl⟩
                · intro k₁ _ k₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro m hm₁ hm₂
                  simp only [Finset.mem_filter] at hm₁ hm₂
                  exact hne (hm₁.2.symm.trans hm₂.2)
            _ = ∑ m ∈ Q.support,
                  MvPolynomial.aeval (fun γ => algebraMap V (FractionRing V) (φ γ))
                    (MvPolynomial.monomial m (Q.coeff m)) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                simp only [MvPolynomial.aeval_monomial]
                rw [mul_assoc]
                congr 1
                have hm_eq : m = m.erase γ₀ + Finsupp.single γ₀ (m γ₀) := by
                  ext γ
                  simp only [Finsupp.add_apply, Finsupp.single_apply]
                  by_cases hγγ : γ = γ₀
                  · subst hγγ; simp
                  · rw [Finsupp.erase_ne hγγ, if_neg (Ne.symm hγγ), add_zero]
                conv_rhs => rw [hm_eq]
                rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
                congr 1
                exact (Finsupp.prod_single_index
                  (h := fun x e => (algebraMap V (FractionRing V) (φ x)) ^ e) (pow_zero _)).symm
        exact hφ_trans γ₀ ⟨F, hF_ne, hF_eval⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hvars
        have hconst : Q = MvPolynomial.C (MvPolynomial.constantCoeff Q) := by
          ext d
          by_cases hd0 : d = 0
          · subst hd0
            rw [MvPolynomial.coeff_C, if_pos rfl]
            exact congrFun MvPolynomial.constantCoeff_eq.symm Q
          · simp only [MvPolynomial.coeff_C, if_neg (Ne.symm hd0)]
            by_contra hQd
            have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
            rcases hsupp with ⟨γ, hγ⟩
            have hmem : γ ∈ Q.vars := by
              rw [MvPolynomial.mem_vars_iff_mem_support]
              exact ⟨d, MvPolynomial.mem_support_iff.mpr hQd, hγ⟩
            rw [hvars] at hmem
            exact Finset.notMem_empty γ hmem
        have hc0 : MvPolynomial.constantCoeff Q ≠ 0 := by
          intro h0; exact hQ0 (by rw [hconst, h0, map_zero])
        rw [hconst, MvPolynomial.aeval_C] at hQeval
        have : CharZero (FractionRing V) :=
          ⟨fun a b h => Nat.cast_injective (IsFractionRing.injective V (FractionRing V)
            (by simpa using h))⟩
        exact hc0 (by simpa using hQeval)
  exact hgen P.vars.card P rfl hP0 hP_eval

/-- In a DVR `V` with uniformizer `ϖ`, every element `1 + ϖ * y` is a unit. -/
lemma dvr_one_add_mul_isUnit {V : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ) (y : V) :
    IsUnit (1 + ϖ * y) := by
  have hmax : ϖ ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hmul : ϖ * y ∈ IsLocalRing.maximalIdeal V :=
    Ideal.mul_mem_right y _ hmax
  by_contra hnu
  have hmem : 1 + ϖ * y ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have h1 : (1 : V) ∈ IsLocalRing.maximalIdeal V := by
    have := (IsLocalRing.maximalIdeal V).sub_mem hmem hmul
    simp at this
  exact IsLocalRing.maximalIdeal.isMaximal V |>.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Given `r ≥ 1` characteristic-0 DVRs `V i` of common uncountable cardinality `κ ≥ 2 ^ ℵ₀`,
    uniformizers `ϖ i`, exponents `e i ≥ 1`, there exists a Dedekind domain `D : Type u`
    (in fact a semilocal PID) and an ideal `I : Ideal D` with
    `(D ⧸ I) ≃+* (∀ i : Fin r, V i ⧸ (Ideal.span {ϖ i} ^ e i))`. -/
theorem exists_dedekind_quotient_of_dvrs {r : ℕ} (hr : 1 ≤ r)
    (V : Fin r → Type u) [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)]
    [∀ i, IsDiscreteValuationRing (V i)] [∀ i, CharZero (V i)]
    (ϖ : ∀ i, V i) (hϖ : ∀ i, Irreducible (ϖ i))
    (e : Fin r → ℕ) (he : ∀ i, 1 ≤ e i)
    (κ : Cardinal.{u}) (hκ_uncountable : (2 : Cardinal.{u}) ^ Cardinal.aleph0 ≤ κ)
    (hV_card : ∀ i, Cardinal.mk (V i) = κ) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDedekindDomain D) (I : Ideal D),
      Nonempty ((D ⧸ I) ≃+* (∀ i : Fin r, V i ⧸ (Ideal.span {ϖ i} ^ e i))) := by
  have hκ_unc : Cardinal.aleph0 < κ :=
    lt_of_lt_of_le (Cardinal.cantor Cardinal.aleph0) hκ_uncountable
  have hκ_inf : Cardinal.aleph0 ≤ κ := le_of_lt hκ_unc
  let R : Fin r → Type u := fun i => V i ⧸ (Ideal.span {ϖ i} ^ e i)
  let q : ∀ i, V i →+* R i := fun i => Ideal.Quotient.mk (Ideal.span {ϖ i} ^ e i)
  let liftR : ∀ i, R i → V i := fun i a => (Ideal.Quotient.mk_surjective a).choose
  have hliftR : ∀ i (a : R i), q i (liftR i a) = a := fun i a =>
    (Ideal.Quotient.mk_surjective a).choose_spec
  -- Index set `Γ : Type u`
  let Γ : Type u := ULift.{u} (Fin r) ⊕ (Σ i : Fin r, R i)
  have hR_le : ∀ i : Fin r, Cardinal.mk (R i) ≤ κ := fun i =>
    hV_card i ▸ Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective
  have hΓ_le : Cardinal.mk Γ ≤ κ := by
    have h1 : Cardinal.mk (ULift.{u} (Fin r)) ≤ κ := by
      rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]
      simp only [Cardinal.lift_natCast]
      exact le_trans (le_of_lt Cardinal.natCast_lt_aleph0) hκ_inf
    have h2 : Cardinal.mk (Σ i : Fin r, R i) ≤ κ := by
      rw [Cardinal.mk_sigma]
      calc Cardinal.sum (fun i : Fin r => Cardinal.mk (R i))
          ≤ Cardinal.sum (fun _ : Fin r => κ) := Cardinal.sum_le_sum _ _ hR_le
        _ = Cardinal.lift.{u, 0} (Cardinal.mk (Fin r)) * κ := by
              rw [Cardinal.sum_const, Cardinal.lift_id']
        _ ≤ κ * κ := by
            apply mul_le_mul' _ le_rfl
            rw [Cardinal.mk_fintype, Fintype.card_fin]
            simp only [Cardinal.lift_natCast]
            exact le_trans (le_of_lt Cardinal.natCast_lt_aleph0) hκ_inf
        _ = κ := Cardinal.mul_eq_self hκ_inf
    calc Cardinal.mk Γ
        = Cardinal.mk (ULift.{u} (Fin r)) + Cardinal.mk (Σ i : Fin r, R i) := by
            rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ κ + κ := add_le_add h1 h2
      _ = κ := Cardinal.add_eq_self hκ_inf
  -- Target sets for each `i : Fin r` and `γ : Γ`
  let target : ∀ i : Fin r, Γ → Set (V i) := fun i γ =>
    match γ with
    | Sum.inl ⟨j⟩ =>
        if j = i then Set.range (fun y : V i => ϖ i * (1 + ϖ i * y))
        else Set.range (fun y : V i => 1 + ϖ i * y)
    | Sum.inr ⟨j, a⟩ =>
        if h : j = i then Set.range (fun y : V i => liftR i (h ▸ a) + (ϖ i) ^ (e i) * y)
        else Set.range (fun y : V i => (ϖ i) ^ (e i) * y)
  have htarget_card : ∀ i γ, Cardinal.mk (target i γ) = κ := by
    intro i γ
    have hϖ0 : ϖ i ≠ 0 := (hϖ i).ne_zero
    have hϖe0 : (ϖ i) ^ (e i) ≠ 0 := pow_ne_zero _ hϖ0
    have hrange_eq : ∀ (f : V i → V i), Function.Injective f →
        Cardinal.mk (Set.range f) = κ := by
      intro f hf
      rw [Cardinal.mk_range_eq f hf, hV_card i]
    cases γ with
    | inl u =>
      dsimp [target]
      split_ifs
      · apply hrange_eq
        intro y₁ y₂ h
        have h1 : 1 + ϖ i * y₁ = 1 + ϖ i * y₂ := mul_left_cancel₀ hϖ0 h
        have h2 : ϖ i * y₁ = ϖ i * y₂ := add_left_cancel h1
        exact mul_left_cancel₀ hϖ0 h2
      · apply hrange_eq
        intro y₁ y₂ h
        exact mul_left_cancel₀ hϖ0 (add_left_cancel h)
    | inr p =>
      dsimp [target]
      split_ifs
      · apply hrange_eq
        intro y₁ y₂ h
        exact mul_left_cancel₀ hϖe0 (add_left_cancel h)
      · apply hrange_eq
        intro y₁ y₂ h
        exact mul_left_cancel₀ hϖe0 h
  -- Construct `φ i : Γ → V i` algebraically independent over `ℚ` hitting `target i`
  choose φ hφ_mem hφ_inj using fun i : Fin r =>
    exists_alg_indep_hitting_targets hκ_unc hΓ_le (target i) (htarget_card i)
  -- Extend each `MvPolynomial.aeval (algebraMap ∘ φ i)` to `ι i : FractionRing (MvPolynomial Γ ℚ) →+* FractionRing (V i)`
  let F : Type u := FractionRing (MvPolynomial Γ ℚ)
  let ι : ∀ i : Fin r, F →+* FractionRing (V i) := fun i =>
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Γ ℚ))
      (g := (MvPolynomial.aeval (R := ℚ) (fun γ => algebraMap (V i) (FractionRing (V i)) (φ i γ))).toRingHom)
      fun P => by
        have hP0 : P.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp P.2
        exact isUnit_iff_ne_zero.mpr fun h0 =>
          hP0 (hφ_inj i (h0.trans (map_zero _).symm))
  -- Define `D : Subring F` as the intersection `⋂ i, ι i ⁻¹' (range (algebraMap (V i) (FractionRing (V i))))`
  let D : Subring F :=
    { carrier := { x : F | ∀ i : Fin r, ∃ v : V i, ι i x = algebraMap (V i) (FractionRing (V i)) v }
      zero_mem' := fun i => ⟨0, by simp⟩
      one_mem' := fun i => ⟨1, by simp⟩
      add_mem' := by
        rintro x y hx hy i
        rcases hx i with ⟨vx, hvx⟩
        rcases hy i with ⟨vy, hvy⟩
        exact ⟨vx + vy, by rw [map_add, hvx, hvy, map_add]⟩
      neg_mem' := by
        rintro x hx i
        rcases hx i with ⟨vx, hvx⟩
        exact ⟨-vx, by rw [map_neg, hvx, map_neg]⟩
      mul_mem' := by
        rintro x y hx hy i
        rcases hx i with ⟨vx, hvx⟩
        rcases hy i with ⟨vy, hvy⟩
        exact ⟨vx * vy, by rw [map_mul, hvx, hvy, map_mul]⟩ }
  -- Canonical ring homs `ev i : D →+* V i`
  let evFun : ∀ i : Fin r, D → V i := fun i x => (x.2 i).choose
  have hev_spec : ∀ (i : Fin r) (x : D),
      algebraMap (V i) (FractionRing (V i)) (evFun i x) = ι i x.1 := fun i x =>
    (x.2 i).choose_spec.symm
  have hev_unique : ∀ (i : Fin r) (x : D) (v : V i),
      ι i x.1 = algebraMap (V i) (FractionRing (V i)) v → evFun i x = v := fun i x v hv =>
    IsFractionRing.injective (V i) (FractionRing (V i)) ((hev_spec i x).trans hv)
  let ev : ∀ i : Fin r, D →+* V i := fun i =>
    { toFun := evFun i
      map_zero' := hev_unique i 0 0 (by simp)
      map_one' := hev_unique i 1 1 (by simp)
      map_add' := fun x y => hev_unique i (x + y) (evFun i x + evFun i y) (by
        change ι i (x.1 + y.1) = _
        rw [map_add, map_add, hev_spec i x, hev_spec i y])
      map_mul' := fun x y => hev_unique i (x * y) (evFun i x * evFun i y) (by
        change ι i (x.1 * y.1) = _
        rw [map_mul, map_mul, hev_spec i x, hev_spec i y]) }
  have hev_inj : ∀ i : Fin r, Function.Injective (ev i) := by
    intro i x y hxy
    apply Subtype.ext
    have h1 : ι i x.1 = ι i y.1 := by
      rw [← hev_spec i x, ← hev_spec i y]
      exact congrArg (algebraMap (V i) (FractionRing (V i))) hxy
    exact (ι i).injective h1
  -- Variables in `D`: `varD γ : D` has `ev i (varD γ) = φ i γ`
  let varD : Γ → D := fun γ =>
    ⟨algebraMap (MvPolynomial Γ ℚ) F (MvPolynomial.X γ), fun i =>
      ⟨φ i γ, by simp [ι, IsLocalization.lift_eq]⟩⟩
  have hev_varD : ∀ (i : Fin r) (γ : Γ), ev i (varD γ) = φ i γ := fun i γ =>
    hev_unique i (varD γ) (φ i γ) (by simp [varD, ι, IsLocalization.lift_eq])
  let Z : Fin r → D := fun j => varD (Sum.inl ⟨j⟩)
  let X_el : ∀ (j : Fin r), R j → D := fun j a => varD (Sum.inr ⟨j, a⟩)
  -- Valuation properties of `Z j`
  have hZ_diag : ∀ i : Fin r, Associated (ev i (Z i)) (ϖ i) := by
    intro i
    rw [hev_varD]
    have hmem := hφ_mem i (Sum.inl ⟨i⟩)
    simp only [target, ↓reduceIte, Set.mem_range] at hmem
    rcases hmem with ⟨y, hy⟩
    rw [← hy]
    exact associated_mul_unit_right (ϖ i) (1 + ϖ i * y) (dvr_one_add_mul_isUnit (hϖ i) y) |>.symm
  have hZ_off : ∀ i j : Fin r, j ≠ i → IsUnit (ev i (Z j)) := by
    intro i j hji
    rw [hev_varD]
    have hmem := hφ_mem i (Sum.inl ⟨j⟩)
    simp only [target, hji, ↓reduceIte, Set.mem_range] at hmem
    rcases hmem with ⟨y, hy⟩
    rw [← hy]
    exact dvr_one_add_mul_isUnit (hϖ i) y
  -- Quotient properties of `X_el j a`
  have hX_diag : ∀ (i : Fin r) (a : R i), q i (ev i (X_el i a)) = a := by
    intro i a
    rw [hev_varD]
    have hmem := hφ_mem i (Sum.inr ⟨i, a⟩)
    simp only [target, ↓reduceDIte, Set.mem_range] at hmem
    rcases hmem with ⟨y, hy⟩
    rw [← hy, map_add, hliftR i a]
    have h0 : q i ((ϖ i) ^ (e i) * y) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right y _ (Ideal.subset_span rfl)
    rw [h0, add_zero]
  have hX_off : ∀ (i j : Fin r) (a : R j), j ≠ i → q i (ev i (X_el j a)) = 0 := by
    intro i j a hji
    rw [hev_varD]
    have hmem := hφ_mem i (Sum.inr ⟨j, a⟩)
    simp only [target, hji, ↓reduceDIte, Set.mem_range] at hmem
    rcases hmem with ⟨y, hy⟩
    rw [← hy, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right y _ (Ideal.subset_span rfl)
  -- For any `x : D` with `x ≠ 0` and `i : Fin r`, extract unique valuation `valD i x : ℕ`
  have hex_val : ∀ (i : Fin r) (x : D), x ≠ 0 → ∃ n : ℕ, Associated (ev i x) ((ϖ i) ^ n) := by
    intro i x hx0
    have hev0 : ev i x ≠ 0 := fun h => hx0 (hev_inj i (h.trans (map_zero (ev i)).symm))
    exact IsDiscreteValuationRing.associated_pow_irreducible hev0 (hϖ i)
  let valD : ∀ (i : Fin r) (x : D), x ≠ 0 → ℕ := fun i x hx => (hex_val i x hx).choose
  have hvalD_spec : ∀ (i : Fin r) (x : D) (hx : x ≠ 0),
      Associated (ev i x) ((ϖ i) ^ (valD i x hx)) := fun i x hx => (hex_val i x hx).choose_spec
  -- Helper: in a DVR, `Associated a (ϖ ^ n)` and `Associated b (ϖ ^ m)` with `m ≤ n` implies `b ∣ a`
  have hdvr_dvd : ∀ (i : Fin r) {a b : V i} {n m : ℕ},
      Associated a ((ϖ i) ^ n) → Associated b ((ϖ i) ^ m) → m ≤ n → b ∣ a := by
    intro i a b n m ha hb hmn
    exact hb.dvd_iff_dvd_left.mpr (ha.dvd_iff_dvd_right.mpr (pow_dvd_pow (ϖ i) hmn))
  -- Division in `D`: if `ev i g ∣ ev i y` for all `i`, and `g ≠ 0`, then `g ∣ y` in `D`
  have hD_dvd : ∀ {g y : D}, g ≠ 0 → (∀ i : Fin r, ev i g ∣ ev i y) → g ∣ y := by
    intro g y hg0 hdvd
    have hgF0 : g.1 ≠ 0 := fun h => hg0 (Subtype.ext h)
    let wF : F := y.1 * g.1⁻¹
    have hw_mem : wF ∈ D := by
      intro i
      rcases hdvd i with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hιg0 : ι i g.1 ≠ 0 := (map_ne_zero (ι i)).mpr hgF0
      have hmul : ι i y.1 = ι i g.1 * algebraMap (V i) (FractionRing (V i)) c := by
        rw [← hev_spec i y, ← hev_spec i g]
        change algebraMap (V i) (FractionRing (V i)) (ev i y) =
          algebraMap (V i) (FractionRing (V i)) (ev i g) * algebraMap (V i) (FractionRing (V i)) c
        rw [hc, map_mul]
      dsimp [wF]
      rw [map_mul, map_inv₀, hmul, mul_assoc, mul_comm (algebraMap (V i) (FractionRing (V i)) c),
        ← mul_assoc, mul_inv_cancel₀ hιg0, one_mul]
    refine ⟨⟨wF, hw_mem⟩, ?_⟩
    apply Subtype.ext
    change y.1 = g.1 * (y.1 * g.1⁻¹)
    rw [mul_comm y.1 g.1⁻¹, ← mul_assoc, mul_inv_cancel₀ hgF0, one_mul]
  -- Prove `IsPrincipalIdealRing D`!
  have hPID : IsPrincipalIdealRing D := by
    refine ⟨fun J => ?_⟩
    by_cases hJ : J = ⊥
    · exact ⟨0, by simp [hJ]⟩
    · have hexJ : ∃ x : D, x ∈ J ∧ x ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hJ (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (hnone x hx))
      -- For each `i : Fin r`, choose minimum `n_i = valD i x hx` over nonzero `x ∈ J`
      have hex_min : ∀ i : Fin r, ∃ n : ℕ, ∃ x : D, ∃ hx : x ∈ J, ∃ hx0 : x ≠ 0,
          valD i x hx0 = n ∧ ∀ y ∈ J, ∀ hy0 : y ≠ 0, n ≤ valD i y hy0 := by
        intro i
        let P : ℕ → Prop := fun n => ∃ x : D, x ∈ J ∧ ∃ hx0 : x ≠ 0, valD i x hx0 = n
        have hP : ∃ n, P n := by
          rcases hexJ with ⟨x, hxJ, hx0⟩
          exact ⟨valD i x hx0, x, hxJ, hx0, rfl⟩
        let n := Nat.find hP
        rcases Nat.find_spec hP with ⟨x, hxJ, hx0, hval⟩
        refine ⟨n, x, hxJ, hx0, hval, fun y hyJ hy0 => ?_⟩
        exact Nat.find_min' hP ⟨y, hyJ, hy0, rfl⟩
      choose n x hxJ hx0 hval_x hmin using hex_min
      let g : D := ∏ j : Fin r, Z j ^ n j
      have hg_assoc : ∀ i : Fin r, Associated (ev i g) ((ϖ i) ^ n i) := by
        intro i
        simp only [g, map_prod, map_pow]
        have hprod : ∏ j : Fin r, ev i (Z j) ^ n j =
            ev i (Z i) ^ n i * ∏ j ∈ Finset.univ.erase i, ev i (Z j) ^ n j :=
          (Finset.mul_prod_erase Finset.univ (fun j => ev i (Z j) ^ n j) (Finset.mem_univ i)).symm
        rw [hprod]
        have hu_rest : IsUnit (∏ j ∈ Finset.univ.erase i, ev i (Z j) ^ n j) := by
          refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun j hj => ?_
          exact (hZ_off i j (Finset.ne_of_mem_erase hj)).pow (n j)
        have hpow_assoc : Associated (ev i (Z i) ^ n i) ((ϖ i) ^ n i) := by
          rcases hZ_diag i with ⟨u, hu⟩
          exact ⟨u ^ n i, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
        exact (associated_mul_unit_right (ev i (Z i) ^ n i) _ hu_rest).symm.trans hpow_assoc
      have hg0 : g ≠ 0 := by
        intro h0
        have hi0 : Fin r := ⟨0, hr⟩
        have hass := hg_assoc hi0
        rw [h0, map_zero] at hass
        rcases hass with ⟨u, hu⟩
        rw [zero_mul] at hu
        exact pow_ne_zero (n hi0) (hϖ hi0).ne_zero hu.symm
      refine ⟨g, le_antisymm ?_ ?_⟩
      · -- `J ≤ Ideal.span {g}`
        intro y hyJ
        rw [Ideal.mem_span_singleton]
        by_cases hy0 : y = 0
        · rw [hy0]; exact dvd_zero g
        · apply hD_dvd hg0
          intro i
          exact hdvr_dvd i (hvalD_spec i y hy0) (hg_assoc i) (hmin i y hyJ hy0)
      · -- `Ideal.span {g} ≤ J`
        rw [Ideal.span_le, Set.singleton_subset_iff]
        -- Write `x i = g * y i` with `ev i (y i)` a unit in `V i`
        have hy_ex : ∀ i : Fin r, ∃ y : D, x i = g * y ∧ IsUnit (ev i y) := by
          intro i
          have hdvd_i : g ∣ x i := hD_dvd hg0 fun j =>
            hdvr_dvd j (hvalD_spec j (x i) (hx0 i)) (hg_assoc j) (hmin j (x i) (hxJ i) (hx0 i))
          rcases hdvd_i with ⟨y, hy⟩
          refine ⟨y, hy, ?_⟩
          have hev_eq : ev i (x i) = ev i g * ev i y := by rw [hy, map_mul]
          have h1 : Associated (ev i (x i)) ((ϖ i) ^ n i) := hval_x i ▸ hvalD_spec i (x i) (hx0 i)
          have h2 : Associated (ev i g) ((ϖ i) ^ n i) := hg_assoc i
          have hass_y : Associated ((ϖ i) ^ n i * ev i y) ((ϖ i) ^ n i * 1) := by
            rw [mul_one]
            exact (h2.symm.mul_right (ev i y)).trans (hev_eq ▸ h1)
          rcases hass_y with ⟨u, hu⟩
          have hcancel : ev i y * (u : V i) = 1 :=
            mul_left_cancel₀ (pow_ne_zero (n i) (hϖ i).ne_zero) (by
              calc (ϖ i) ^ n i * (ev i y * (u : V i))
                  = (ϖ i) ^ n i * ev i y * (u : V i) := by ring
                _ = (ϖ i) ^ n i * 1 := hu)
          exact isUnit_iff_exists_inv.mpr ⟨(u : V i), hcancel⟩
        choose y hy_eq hy_unit using hy_ex
        -- Set `c i := X_el i 1` and `u := ∑ i, c i * y i`
        let c : Fin r → D := fun i => X_el i (1 : R i)
        let u : D := ∑ i : Fin r, c i * y i
        have hgu_mem : g * u ∈ J := by
          rw [Finset.mul_sum]
          apply Ideal.sum_mem
          intro i _
          have : g * (c i * y i) = c i * (g * y i) := by ring
          rw [this, ← hy_eq i]
          exact Ideal.mul_mem_left J (c i) (hxJ i)
        -- Show `ev j u` is a unit in `V j` for every `j : Fin r`
        have hu_ev_unit : ∀ j : Fin r, IsUnit (ev j u) := by
          intro j
          have hϖ_in_max : Ideal.span {ϖ j} ^ e j ≤ IsLocalRing.maximalIdeal (V j) := by
            calc Ideal.span {ϖ j} ^ e j
                ≤ Ideal.span {ϖ j} := Ideal.pow_le_self (by have := he j; omega)
              _ ≤ IsLocalRing.maximalIdeal (V j) := by
                  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
                    IsLocalRing.mem_maximalIdeal]
                  exact (hϖ j).not_isUnit
          have hmem_max : ∀ {v : V j}, q j v = 0 → v ∈ IsLocalRing.maximalIdeal (V j) := by
            intro v hv
            rw [Ideal.Quotient.eq_zero_iff_mem] at hv
            exact hϖ_in_max hv
          have hcj_unit : IsUnit (ev j (c j)) := by
            by_contra hnu
            have hmem : ev j (c j) ∈ IsLocalRing.maximalIdeal (V j) :=
              (IsLocalRing.mem_maximalIdeal _).mpr hnu
            have hq1 : q j (ev j (c j)) = 1 := hX_diag j 1
            have h1_sub : ev j (c j) - 1 ∈ Ideal.span {ϖ j} ^ e j := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hq1, map_one, sub_self]
            have h1_mem : (1 : V j) ∈ IsLocalRing.maximalIdeal (V j) := by
              have := (IsLocalRing.maximalIdeal (V j)).sub_mem hmem (hϖ_in_max h1_sub)
              simp at this
            exact (IsLocalRing.maximalIdeal.isMaximal (V j)).ne_top
              (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
          have hsplit : ev j u = ev j (c j) * ev j (y j) +
              ∑ i ∈ Finset.univ.erase j, ev j (c i) * ev j (y i) := by
            simp only [u, map_sum, map_mul]
            exact (Finset.add_sum_erase Finset.univ (fun i => ev j (c i) * ev j (y i))
              (Finset.mem_univ j)).symm
          have hrest_mem : ∑ i ∈ Finset.univ.erase j, ev j (c i) * ev j (y i) ∈
              IsLocalRing.maximalIdeal (V j) := by
            apply Ideal.sum_mem
            intro i hi
            have hne : i ≠ j := Finset.ne_of_mem_erase hi
            exact Ideal.mul_mem_right _ _ (hmem_max (hX_off j i 1 hne))
          by_contra hnu
          have hu_mem : ev j u ∈ IsLocalRing.maximalIdeal (V j) :=
            (IsLocalRing.mem_maximalIdeal _).mpr hnu
          have hdiag_mem : ev j (c j) * ev j (y j) ∈ IsLocalRing.maximalIdeal (V j) := by
            have := (IsLocalRing.maximalIdeal (V j)).sub_mem hu_mem hrest_mem
            rw [hsplit] at this
            simpa using this
          exact ((IsLocalRing.mem_maximalIdeal _).mp hdiag_mem) (hcj_unit.mul (hy_unit j))
        have hu0 : u ≠ 0 := by
          intro h0
          have hi0 : Fin r := ⟨0, hr⟩
          have hu_unit := hu_ev_unit hi0
          rw [h0, map_zero] at hu_unit
          exact not_isUnit_zero hu_unit
        have hu_dvd : u ∣ 1 := hD_dvd hu0 fun j => (hu_ev_unit j).dvd
        rcases hu_dvd with ⟨uinv, huinv⟩
        have hg_eq : g = (g * u) * uinv := by
          rw [mul_assoc, ← huinv, mul_one]
        rw [hg_eq]
        exact Ideal.mul_mem_right uinv J hgu_mem
  -- `D` is a PID hence a Dedekind domain!
  have : IsPrincipalIdealRing D := hPID
  -- Construct surjective ring hom `Ψ : D →+* (∀ i : Fin r, R i)`
  let Ψ : D →+* (∀ i : Fin r, R i) := RingHom.pi (fun i => (q i).comp (ev i))
  have hΨ_surj : Function.Surjective Ψ := by
    intro a
    refine ⟨∑ j : Fin r, X_el j (a j), ?_⟩
    funext i
    simp only [Ψ, map_sum, RingHom.pi_apply, RingHom.comp_apply]
    rw [Finset.sum_eq_single i]
    · exact hX_diag i (a i)
    · intro j _ hne; exact hX_off i j (a j) hne
    · intro h; exact (h (Finset.mem_univ i)).elim
  exact ⟨D, inferInstance, inferInstance, RingHom.ker Ψ,
    ⟨RingHom.quotientKerEquivOfSurjective hΨ_surj⟩⟩

end SemilocalPID


section FinalAssembly


/-- Unified local Artinian PIR lift to a characteristic-0 DVR quotient (covers both residue char `0`
    and residue char `p > 0`). -/
lemma exists_charZero_dvr_quotient (A : Type u) [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] [IsPrincipalIdealRing A]
    {π : A} {e : ℕ} (he : 1 ≤ e)
    (hm_gen : IsLocalRing.maximalIdeal A = Ideal.span {π})
    (hπ_pow : π ^ e = 0) (hπ_ne : π ^ (e - 1) ≠ 0) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (_ : CharZero V) (ϖ : V) (eV : ℕ),
      Irreducible ϖ ∧ 1 ≤ eV ∧
      Cardinal.mk V = Cardinal.mk (IsLocalRing.ResidueField A) ^ Cardinal.aleph0 ∧
      Nonempty (V ⧸ Ideal.span {ϖ} ^ eV ≃+* A) := by
  let k := IsLocalRing.ResidueField A
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp_prime | rfl
  · have : Fact (Nat.Prime p) := ⟨hp_prime⟩
    exact exists_charZero_dvr_quotient_of_charP p he hm_gen hπ_pow hπ_ne
  · have : CharZero k := CharP.charP_to_charZero k
    exact exists_charZero_dvr_quotient_of_charZero A

/-- Reverse direction of `mo-244099`. -/
lemma reverse_direction (R : Type u) [CommRing R]
    (h : IsDedekindDomain R ∨
      (IsArtinianRing R ∧ IsPrincipalIdealRing R ∧ CompatibleResidueCardinals R)) :
    IsQuotientOfDedekindDomain R := by
  rcases h with hded | ⟨hArt, hPIR, hComp⟩
  · -- Case 1: `R` is already a Dedekind domain (`I = ⊥`)
    exact ⟨R, inferInstance, hded, ⊥, ⟨RingEquiv.quotientBot R⟩⟩
  · -- Case 2: `R` is an Artinian PIR with compatible residue cardinals
    by_cases hnt : Nontrivial R
    · -- Subcase 2a: `R` is nontrivial — CRT into `r ≥ 1` local Artinian PIRs, lift each to a
      -- char-0 DVR of common uncountable cardinality `κ`, and glue via `exists_dedekind_quotient_of_dvrs`!
      obtain ⟨r, hr, m, N, hm_max, _, hlocal, ⟨eCRT⟩, hres_eqv⟩ := artinian_pir_decomp R
      let Ri : Fin r → Type u := fun i => R ⧸ (m i) ^ N
      have hRi_loc : ∀ i : Fin r, IsLocalRing (Ri i) := fun i => (hlocal i).isLocal
      have hRi_pir : ∀ i : Fin r, IsPrincipalIdealRing (Ri i) := fun i => (hlocal i).isPIR
      have hRi_art : ∀ i : Fin r, IsArtinianRing (Ri i) := fun i => inferInstance
      let i0 : Fin r := ⟨0, hr⟩
      let κ : Cardinal.{u} := Cardinal.mk (R ⧸ m i0) ^ Cardinal.aleph0
      have hκ_unc : (2 : Cardinal.{u}) ^ Cardinal.aleph0 ≤ κ := by
        let _ : Field (R ⧸ m i0) := Ideal.Quotient.field (m i0)
        have h2 : (2 : Cardinal.{u}) ≤ Cardinal.mk (R ⧸ m i0) := by
          have hinj : Function.Injective (fun b : ULift.{u} Bool => if b.down then (1 : R ⧸ m i0) else 0) := by
            rintro ⟨a⟩ ⟨b⟩ h; cases a <;> cases b <;> simp_all
          simpa using Cardinal.mk_le_of_injective hinj
        exact Cardinal.power_le_power_right h2
      have hlift_i : ∀ i : Fin r,
          ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
            (_ : CharZero V) (ϖ : V) (eV : ℕ),
            Irreducible ϖ ∧ 1 ≤ eV ∧ Cardinal.mk V = κ ∧
            Nonempty (V ⧸ Ideal.span {ϖ} ^ eV ≃+* Ri i) := by
        intro i
        let _ : IsLocalRing (Ri i) := hRi_loc i
        have _ : IsPrincipalIdealRing (Ri i) := hRi_pir i
        have _ : IsArtinianRing (Ri i) := hRi_art i
        rcases (hlocal i).exists_unif with ⟨π, e, he, hm_gen, hπ_pow, hπ_ne⟩
        obtain ⟨V, hCR, hDom, hDVR, hCZ, ϖ, eV, hϖ, heV, hcard, hiso⟩ :=
          exists_charZero_dvr_quotient (Ri i) he hm_gen hπ_pow hπ_ne
        obtain ⟨eres⟩ := hres_eqv i (hRi_loc i)
        have hcard_κ : Cardinal.mk V = κ := by
          rw [hcard]
          have h1 : Cardinal.mk (@IsLocalRing.ResidueField (Ri i) _ (hRi_loc i)) =
              Cardinal.mk (R ⧸ m i) := Cardinal.mk_congr eres.toEquiv
          rw [h1]
          exact hComp (m i) (m i0) (hm_max i) (hm_max i0)
        exact ⟨V, hCR, hDom, hDVR, hCZ, ϖ, eV, hϖ, heV, hcard_κ, hiso⟩
      choose V hCR hDom hDVR hCZ ϖ eV hϖ heV hV_card hV_iso using hlift_i
      obtain ⟨D, hD_cr, hD_ded, I, ⟨eD⟩⟩ :=
        @exists_dedekind_quotient_of_dvrs r hr V hCR hDom hDVR hCZ ϖ hϖ eV heV κ hκ_unc hV_card
      let eProd : (∀ i : Fin r, V i ⧸ Ideal.span {ϖ i} ^ eV i) ≃+* (∀ i : Fin r, Ri i) :=
        RingEquiv.piCongrRight fun i => (hV_iso i).some
      exact ⟨D, hD_cr, hD_ded, I, ⟨(eD.trans eProd).trans eCRT.symm⟩⟩
    · -- Subcase 2b: `R` is the zero ring (`Subsingleton R`) — take `D = Polynomial (ULift ℚ)`, `I = ⊤`!
      have hsubR : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      let D : Type u := Polynomial (ULift.{u} ℚ)
      have hsubQ : Subsingleton (D ⧸ (⊤ : Ideal D)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      let eZero : (D ⧸ (⊤ : Ideal D)) ≃+* R :=
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_add' := fun _ _ => Subsingleton.elim _ _ }
      exact ⟨D, inferInstance, inferInstance, ⊤, ⟨eZero⟩⟩

end FinalAssembly

end MO244099

theorem OMA.solution : type_of% @OMA.S_mo_244099.main := by
  intro R _
  exact ⟨MO244099.forward_direction R, MO244099.reverse_direction R⟩
