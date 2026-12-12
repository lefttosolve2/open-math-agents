import OMAStatements.S_mo_156836

namespace OMA.P_mo_156836

open OMA.S_mo_156836

private lemma frac_mul_le_mul {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    {A₁ A₂ B₁ B₂ : FractionalIdeal (nonZeroDivisors D) K}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : A₁ * B₁ ≤ A₂ * B₂ :=
  FractionalIdeal.mul_le.mpr fun _ hx _ hy => FractionalIdeal.mul_mem_mul (hA hx) (hB hy)

/-! ## Helper 0: Basic Fractional Ideal Equivalences and Rescaling -/

private noncomputable def oneEquiv {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] :
    D ≃ₗ[D] FracMod (1 : FractionalIdeal (nonZeroDivisors D) K) where
  toFun d := ⟨algebraMap D K d, Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨d, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add (algebraMap D K) x y)
  map_smul' r x := Subtype.ext (by
    change algebraMap D K (r * x) = r • algebraMap D K x
    rw [map_mul, Algebra.smul_def])
  invFun x := Classical.choose (Iff.mp (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) x.2)
  left_inv d := by
    apply IsFractionRing.injective D K
    exact Classical.choose_spec (Iff.mp (FractionalIdeal.mem_one_iff (nonZeroDivisors D))
      (Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨d, rfl⟩ : algebraMap D K d ∈ (1 : FractionalIdeal (nonZeroDivisors D) K)))
  right_inv x := Subtype.ext (Classical.choose_spec (Iff.mp (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) x.2))

private lemma oneEquiv_symm_val {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (z : FracMod (1 : FractionalIdeal (nonZeroDivisors D) K)) :
    algebraMap D K (oneEquiv.symm z) = z.1 :=
  congrArg Subtype.val (oneEquiv.apply_symm_apply z)

private lemma oneEquiv_map_ideal {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (L : Ideal D) :
    Submodule.map (oneEquiv (D := D) (K := K)).toLinearMap L = idealScaled L (1 : FractionalIdeal (nonZeroDivisors D) K) := by
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, idealScaled, Submodule.mem_comap, Submodule.coe_subtype,
    FractionalIdeal.mem_coe, mul_one, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨d, hd, hdx⟩
    have hval : algebraMap D K d = x := congrArg Subtype.val hdx
    exact ⟨d, hd, hval⟩
  · rintro ⟨d, hd, hdx⟩
    exact ⟨d, hd, Subtype.ext hdx⟩

private noncomputable def scaleEquiv {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (u : K) (hu : u ≠ 0) (A : FractionalIdeal (nonZeroDivisors D) K) :
    FracMod A ≃ₗ[D] FracMod (FractionalIdeal.spanSingleton (nonZeroDivisors D) u * A) where
  toFun x := ⟨u * x.1, FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ u) x.2⟩
  map_add' x y := Subtype.ext (mul_add u x.1 y.1)
  map_smul' r x := Subtype.ext (by
    change u * (r • x.1) = r • (u * x.1)
    rw [Algebra.smul_def, Algebra.smul_def]
    ring)
  invFun y := ⟨u⁻¹ * y.1, by
    have hmem : y.1 ∈ FractionalIdeal.spanSingleton (nonZeroDivisors D) u * A := y.2
    have h1 : u⁻¹ * y.1 ∈ FractionalIdeal.spanSingleton (nonZeroDivisors D) u⁻¹ *
        (FractionalIdeal.spanSingleton (nonZeroDivisors D) u * A) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ u⁻¹) hmem
    rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hu,
      FractionalIdeal.spanSingleton_one, one_mul] at h1
    exact h1⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ hu x.1)
  right_inv y := Subtype.ext (mul_inv_cancel_left₀ hu y.1)

private lemma scaleEquiv_map_idealScaled {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (u : K) (hu : u ≠ 0) (L : Ideal D) (A : FractionalIdeal (nonZeroDivisors D) K) :
    (idealScaled L A).map (scaleEquiv u hu A).toLinearMap =
      idealScaled L (FractionalIdeal.spanSingleton (nonZeroDivisors D) u * A) := by
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, idealScaled, Submodule.mem_comap, Submodule.coe_subtype,
    FractionalIdeal.mem_coe]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hval : u * x.1 = y := congrArg Subtype.val hxy
    rw [← hval, mul_left_comm]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ u) hx
  · intro hyL
    let x : FracMod A := (scaleEquiv u hu A).symm ⟨y, hy⟩
    refine ⟨x, ?_, (scaleEquiv u hu A).apply_symm_apply ⟨y, hy⟩⟩
    have hxval : x.1 = u⁻¹ * y := rfl
    rw [hxval]
    have h1 : u⁻¹ * y ∈ FractionalIdeal.spanSingleton (nonZeroDivisors D) u⁻¹ *
        ((L : FractionalIdeal (nonZeroDivisors D) K) *
          (FractionalIdeal.spanSingleton (nonZeroDivisors D) u * A)) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ u⁻¹) hyL
    rw [mul_left_comm (L : FractionalIdeal (nonZeroDivisors D) K), ← mul_assoc,
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hu,
      FractionalIdeal.spanSingleton_one, one_mul] at h1
    exact h1

private lemma exists_integral_rescale {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (A : FractionalIdeal (nonZeroDivisors D) K) (hA : A ≠ 0) :
    ∃ (s : D), s ≠ 0 ∧ ∃ (I : Ideal D), I ≠ ⊥ ∧
      FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K s) * A =
        (I : FractionalIdeal (nonZeroDivisors D) K) := by
  rcases A.isFractional with ⟨s, hs, hmul⟩
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hsK : algebraMap D K s ≠ 0 := (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hs0
  let B := FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K s) * A
  have hBle1 : B ≤ 1 := by
    intro y hy
    have h1 : y ∈ (FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K s) * A :
        FractionalIdeal (nonZeroDivisors D) K) := hy
    have h2 : (algebraMap D K s)⁻¹ * y ∈ A := by
      have h3 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors D) (algebraMap D K s)⁻¹) h1
      rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hsK,
        FractionalIdeal.spanSingleton_one, one_mul] at h3
      exact h3
    rcases hmul _ h2 with ⟨c, hc⟩
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨c, ?_⟩
    rw [hc, Algebra.smul_def, mul_inv_cancel_left₀ hsK]
  let I : Ideal D := Submodule.comap (Algebra.linearMap D K) B.coeToSubmodule
  have hBI : B = (I : FractionalIdeal (nonZeroDivisors D) K) := by
    ext y
    simp only [FractionalIdeal.mem_coeIdeal]
    constructor
    · intro hy
      rcases Iff.mp (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) (hBle1 hy) with ⟨c, hc⟩
      refine ⟨c, ?_, hc⟩
      change algebraMap D K c ∈ B
      rwa [hc]
    · rintro ⟨c, hc, rfl⟩
      exact hc
  have hI0 : I ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hBI
    have hA0 : A = 0 := by
      have := congrArg (fun X => FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K s)⁻¹ * X) hBI
      simp only [mul_zero] at this
      rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hsK,
        FractionalIdeal.spanSingleton_one, one_mul] at this
      exact this
    exact hA hA0
  exact ⟨s, hs0, I, hI0, hBI⟩

/-! ## Helper 1: Coprime-Representative Lemma in a Dedekind Domain -/

private lemma exists_coprime_element_for_ideals {D K : Type} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (B I : Ideal D) (hB : B ≠ ⊥) (hI : I ≠ ⊥) :
    ∃ (a d : K) (c : D),
      a ∈ (B : FractionalIdeal (nonZeroDivisors D) K)⁻¹ ∧
      d ∈ (B : FractionalIdeal (nonZeroDivisors D) K) ∧
      c ∈ I ∧
      a * d - algebraMap D K c = 1 := by
  classical
  by_cases hItop : I = ⊤
  · refine ⟨0, 0, -1, Submodule.zero_mem _, Submodule.zero_mem _, ?_, ?_⟩
    · rw [hItop]
      trivial
    · simp
  let S : Finset (Ideal D) := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  have hS_prime : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥ := by
    intro P hP
    have hPmem : P ∈ UniqueFactorizationMonoid.normalizedFactors I := Multiset.mem_toFinset.mp hP
    have hirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPmem
    have hpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
  have hS_max : ∀ P ∈ S, P.IsMaximal := fun P hP => (hS_prime P hP).1.isMaximal (hS_prime P hP).2
  have hBP_lt : ∀ P ∈ S, B * P < B := by
    intro P hP
    refine lt_of_le_of_ne Ideal.mul_le_left ?_
    intro heq
    have hBne : (B : FractionalIdeal (nonZeroDivisors D) K) ≠ 0 := by
      rwa [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    have h1 : (B : FractionalIdeal (nonZeroDivisors D) K) * (P : FractionalIdeal (nonZeroDivisors D) K) =
        (B : FractionalIdeal (nonZeroDivisors D) K) * 1 := by
      rw [mul_one, ← FractionalIdeal.coeIdeal_mul, heq]
    have hP1 : (P : FractionalIdeal (nonZeroDivisors D) K) = 1 := mul_left_cancel₀ hBne h1
    have hPtop : P = ⊤ := by
      rw [← FractionalIdeal.coeIdeal_top] at hP1
      exact FractionalIdeal.coeIdeal_injective hP1
    exact (hS_prime P hP).1.ne_top hPtop
  have hchoose_g : ∀ P : S, ∃ g : D, g ∈ B ∧ g ∉ B * P.1 := by
    intro P
    by_contra h
    push Not at h
    exact (hBP_lt P.1 P.2).not_ge h
  let gP : S → D := fun P => Classical.choose (hchoose_g P)
  have hgP_mem : ∀ P : S, gP P ∈ B := fun P => (Classical.choose_spec (hchoose_g P)).1
  have hgP_not : ∀ P : S, gP P ∉ B * P.1 := fun P => (Classical.choose_spec (hchoose_g P)).2
  have hchoose_e : ∀ P : S, ∃ e : D, e ∈ (∏ Q ∈ S.erase P.1, Q) ∧ 1 - e ∈ P.1 := by
    intro P
    have hcop : IsCoprime P.1 (∏ Q ∈ S.erase P.1, Q) := by
      refine IsCoprime.prod_right fun Q hQ => ?_
      have hQP : Q ≠ P.1 := Finset.ne_of_mem_erase hQ
      have hQS : Q ∈ S := Finset.mem_of_mem_erase hQ
      exact Ideal.isCoprime_iff_sup_eq.mpr ((hS_max P.1 P.2).coprime_of_ne (hS_max Q hQS) hQP.symm)
    have hsup : P.1 ⊔ (∏ Q ∈ S.erase P.1, Q) = ⊤ := hcop.sup_eq
    have h1mem : (1 : D) ∈ P.1 ⊔ (∏ Q ∈ S.erase P.1, Q) := by
      rw [hsup]
      trivial
    rcases Submodule.mem_sup.mp h1mem with ⟨p, hp, e, he, hpe⟩
    refine ⟨e, he, ?_⟩
    have : 1 - e = p := by
      rw [← hpe]
      ring
    rwa [this]
  let eP : S → D := fun P => Classical.choose (hchoose_e P)
  have heP_mem : ∀ P : S, eP P ∈ (∏ Q ∈ S.erase P.1, Q) :=
    fun P => (Classical.choose_spec (hchoose_e P)).1
  have heP_one : ∀ P : S, 1 - eP P ∈ P.1 :=
    fun P => (Classical.choose_spec (hchoose_e P)).2
  let g : D := ∑ P ∈ S.attach, eP P * gP P
  have hg_mem : g ∈ B := by
    refine Submodule.sum_mem B fun P _ => ?_
    exact B.mul_mem_left (eP P) (hgP_mem P)
  have hg_not : ∀ P : S, g ∉ B * P.1 := by
    intro P hgBP
    have hrest : ∀ Q ∈ S.attach, Q ≠ P → eP Q * gP Q ∈ B * P.1 := by
      intro Q _ hQP
      have hP_in_erase : P.1 ∈ S.erase Q.1 :=
        Finset.mem_erase.mpr ⟨fun h => hQP (Subtype.ext h.symm), P.2⟩
      have hprod_le : (∏ R ∈ S.erase Q.1, R) ≤ P.1 :=
        Ideal.prod_le_inf.trans (Finset.inf_le hP_in_erase)
      have heQ_in_P : eP Q ∈ P.1 := hprod_le (heP_mem Q)
      rw [mul_comm (eP Q) (gP Q)]
      exact Ideal.mul_mem_mul (hgP_mem Q) heQ_in_P
    have hsum_rest : ∑ Q ∈ S.attach.erase P, eP Q * gP Q ∈ B * P.1 := by
      refine Submodule.sum_mem (B * P.1) fun Q hQ => ?_
      exact hrest Q (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ)
    have hg_split : eP P * gP P + ∑ Q ∈ S.attach.erase P, eP Q * gP Q = g :=
      Finset.add_sum_erase S.attach (fun Q => eP Q * gP Q) (Finset.mem_attach S P)
    have hterm_in : eP P * gP P ∈ B * P.1 := by
      have hsub : g - ∑ Q ∈ S.attach.erase P, eP Q * gP Q ∈ B * P.1 :=
        (B * P.1).sub_mem hgBP hsum_rest
      have heq : g - ∑ Q ∈ S.attach.erase P, eP Q * gP Q = eP P * gP P := by
        rw [← hg_split]
        ring
      rwa [heq] at hsub
    have hdiff : (1 - eP P) * gP P ∈ B * P.1 := by
      rw [mul_comm (1 - eP P) (gP P)]
      exact Ideal.mul_mem_mul (hgP_mem P) (heP_one P)
    have hgP_in : gP P ∈ B * P.1 := by
      have hadd := (B * P.1).add_mem hterm_in hdiff
      have heq : eP P * gP P + (1 - eP P) * gP P = gP P := by ring
      rwa [heq] at hadd
    exact hgP_not P hgP_in
  have hBne : (B : FractionalIdeal (nonZeroDivisors D) K) ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  let Cfrac : FractionalIdeal (nonZeroDivisors D) K :=
    FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K g) *
      (B : FractionalIdeal (nonZeroDivisors D) K)⁻¹
  have hCle1 : Cfrac ≤ 1 := by
    have hgleB : FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K g) ≤
        (B : FractionalIdeal (nonZeroDivisors D) K) := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem]
      exact Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨g, hg_mem, rfl⟩
    calc
      Cfrac ≤ (B : FractionalIdeal (nonZeroDivisors D) K) *
          (B : FractionalIdeal (nonZeroDivisors D) K)⁻¹ :=
        frac_mul_le_mul hgleB le_rfl
      _ = 1 := mul_inv_cancel₀ hBne
  let C : Ideal D := Submodule.comap (Algebra.linearMap D K) Cfrac.coeToSubmodule
  have hCI_top : C ⊔ I = ⊤ := by
    by_contra hne
    rcases Ideal.exists_le_maximal (C ⊔ I) hne with ⟨P, hPmax, hle⟩
    have hCleP : C ≤ P := le_sup_left.trans hle
    have hIleP : I ≤ P := le_sup_right.trans hle
    have hPne : P ≠ ⊥ := by
      intro hbot
      rw [hbot] at hIleP
      exact hI (le_bot_iff.mp hIleP)
    have hPdvd : P ∣ I := Ideal.dvd_iff_le.mpr hIleP
    have hPmemS : P ∈ S := by
      rw [Multiset.mem_toFinset]
      have hPprime : Prime P := Ideal.prime_of_isPrime hPne hPmax.isPrime
      rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI hPprime.irreducible hPdvd with
        ⟨Q, hQmem, hQassoc⟩
      have hQP : Q = P := by
        have h1 : Q ≤ P := Ideal.dvd_iff_le.mp hQassoc.dvd
        have h2 : P ≤ Q := Ideal.dvd_iff_le.mp hQassoc.symm.dvd
        exact le_antisymm h1 h2
      rwa [← hQP]
    have hCfrac_le_P : Cfrac ≤ (P : FractionalIdeal (nonZeroDivisors D) K) := by
      intro y hy
      rcases Iff.mp (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) (hCle1 hy) with ⟨r, hr⟩
      have hrC : r ∈ C := by
        change algebraMap D K r ∈ Cfrac
        rwa [hr]
      exact Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨r, hCleP hrC, hr⟩
    have hgBP : algebraMap D K g ∈ ((B * P : Ideal D) : FractionalIdeal (nonZeroDivisors D) K) := by
      have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K g) =
          (B : FractionalIdeal (nonZeroDivisors D) K) * Cfrac := by
        dsimp only [Cfrac]
        rw [mul_left_comm, mul_inv_cancel₀ hBne, mul_one]
      have h2 : FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K g) ≤
          (B : FractionalIdeal (nonZeroDivisors D) K) * (P : FractionalIdeal (nonZeroDivisors D) K) := by
        rw [h1]
        exact frac_mul_le_mul le_rfl hCfrac_le_P
      rw [← FractionalIdeal.coeIdeal_mul, FractionalIdeal.spanSingleton_le_iff_mem] at h2
      exact h2
    rcases Iff.mp (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) hgBP with ⟨r, hr, hrg⟩
    have hreq : r = g := IsFractionRing.injective D K hrg
    rw [hreq] at hr
    exact hg_not ⟨P, hPmemS⟩ hr
  have h1mem : (1 : D) ∈ C ⊔ I := by
    rw [hCI_top]
    trivial
  rcases Submodule.mem_sup.mp h1mem with ⟨u, huC, c', hc', huc⟩
  have huCfrac : algebraMap D K u ∈ Cfrac := huC
  have hg_ne0 : g ≠ 0 := by
    intro hg0
    have hS_nonempty : S.Nonempty := by
      rcases Ideal.exists_le_maximal I hItop with ⟨P, hPmax, hIleP⟩
      have hPne : P ≠ ⊥ := fun hbot => hI (le_bot_iff.mp (hbot ▸ hIleP))
      have hPprime : Prime P := Ideal.prime_of_isPrime hPne hPmax.isPrime
      rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI hPprime.irreducible
          (Ideal.dvd_iff_le.mpr hIleP) with ⟨Q, hQmem, _⟩
      exact ⟨Q, Multiset.mem_toFinset.mpr hQmem⟩
    rcases hS_nonempty with ⟨P, hP⟩
    exact hg_not ⟨P, hP⟩ (hg0 ▸ Submodule.zero_mem _)
  have hgK : algebraMap D K g ≠ 0 :=
    (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hg_ne0
  let a : K := (algebraMap D K g)⁻¹ * algebraMap D K u
  have ha_mem : a ∈ (B : FractionalIdeal (nonZeroDivisors D) K)⁻¹ := by
    have h1 := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors D) (algebraMap D K g)⁻¹) huCfrac
    dsimp only [Cfrac] at h1
    rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hgK,
      FractionalIdeal.spanSingleton_one, one_mul] at h1
    exact h1
  refine ⟨a, algebraMap D K g, -c', ha_mem, Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨g, hg_mem, rfl⟩,
    I.neg_mem hc', ?_⟩
  dsimp only [a]
  calc
    (algebraMap D K g)⁻¹ * algebraMap D K u * algebraMap D K g - algebraMap D K (-c')
        = ((algebraMap D K g)⁻¹ * algebraMap D K g) * algebraMap D K u + algebraMap D K c' := by
            rw [map_neg]; ring
    _ = 1 * algebraMap D K u + algebraMap D K c' := by rw [inv_mul_cancel₀ hgK]
    _ = algebraMap D K (u + c') := by rw [one_mul, map_add]
    _ = 1 := by rw [huc, map_one]

private lemma exists_coprime_mul_in_inv {D K : Type} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (A : FractionalIdeal (nonZeroDivisors D) K) (hA : A ≠ 0)
    (I : Ideal D) (hI : I ≠ ⊥) :
    ∃ (a d : K) (c : D),
      a ∈ A⁻¹ ∧ d ∈ A ∧ c ∈ I ∧ a * d - algebraMap D K c = 1 := by
  rcases exists_integral_rescale A hA with ⟨s, hs0, B, hB0, hBA⟩
  have hsK : algebraMap D K s ≠ 0 :=
    (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hs0
  rcases exists_coprime_element_for_ideals (K := K) B I hB0 hI with ⟨a', d', c, ha', hd', hc, heq⟩
  refine ⟨algebraMap D K s * a', (algebraMap D K s)⁻¹ * d', c, ?_, ?_, hc, ?_⟩
  · have hinv : (B : FractionalIdeal (nonZeroDivisors D) K)⁻¹ =
        FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K s)⁻¹ * A⁻¹ := by
      rw [← hBA, mul_inv, FractionalIdeal.spanSingleton_inv]
    rw [hinv] at ha'
    have h1 := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors D) (algebraMap D K s)) ha'
    rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hsK,
      FractionalIdeal.spanSingleton_one, one_mul] at h1
    exact h1
  · rw [← hBA] at hd'
    have h1 := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors D) (algebraMap D K s)⁻¹) hd'
    rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hsK,
      FractionalIdeal.spanSingleton_one, one_mul] at h1
    exact h1
  · calc
      algebraMap D K s * a' * ((algebraMap D K s)⁻¹ * d') - algebraMap D K c
          = (algebraMap D K s * (algebraMap D K s)⁻¹) * (a' * d') - algebraMap D K c := by ring
      _ = 1 * (a' * d') - algebraMap D K c := by rw [mul_inv_cancel₀ hsK]
      _ = a' * d' - algebraMap D K c := by ring
      _ = 1 := heq

/-! ## Part 2a: Simultaneous 2-Summand Steinitz Swap -/

private lemma steinitz_swap_integral_right {D K : Type} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (A₁ : FractionalIdeal (nonZeroDivisors D) K) (B₂ : Ideal D) (L₁ L₂ : Ideal D)
    (hA₁ : A₁ ≠ 0) (hB₂ : B₂ ≠ ⊥) (hL₂ : L₂ ≠ 0) (hL : L₂ ≤ L₁) :
    ∃ Φ : (FracMod A₁ × FracMod (B₂ : FractionalIdeal (nonZeroDivisors D) K)) ≃ₗ[D]
        (D × FracMod (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))),
      ((idealScaled L₁ A₁).prod (idealScaled L₂ (B₂ : FractionalIdeal (nonZeroDivisors D) K))).map
          Φ.toLinearMap =
        Submodule.prod L₁ (idealScaled L₂ (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))) := by
  have hL₁ : L₁ ≠ ⊥ := fun h => hL₂ (le_bot_iff.mp (h ▸ hL))
  have hL₁K : (L₁ : FractionalIdeal (nonZeroDivisors D) K) ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  have hL₂K : (L₂ : FractionalIdeal (nonZeroDivisors D) K) ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.coeIdeal_eq_zero]
  let Jfrac : FractionalIdeal (nonZeroDivisors D) K :=
    (L₁ : FractionalIdeal (nonZeroDivisors D) K)⁻¹ * (L₂ : FractionalIdeal (nonZeroDivisors D) K)
  have hJle1 : Jfrac ≤ 1 := by
    calc
      Jfrac ≤ (L₁ : FractionalIdeal (nonZeroDivisors D) K)⁻¹ *
          (L₁ : FractionalIdeal (nonZeroDivisors D) K) :=
        frac_mul_le_mul le_rfl (FractionalIdeal.coeIdeal_le_coeIdeal (K := K) |>.mpr hL)
      _ = 1 := inv_mul_cancel₀ hL₁K
  let J : Ideal D := Submodule.comap (Algebra.linearMap D K) Jfrac.coeToSubmodule
  have hJfrac_eq : (J : FractionalIdeal (nonZeroDivisors D) K) = Jfrac := by
    ext y
    simp only [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · intro hy
      rcases Iff.mp (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) (hJle1 hy) with ⟨r, hr⟩
      refine ⟨r, ?_, hr⟩
      change algebraMap D K r ∈ Jfrac
      rwa [hr]
  have hJne : J ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hJfrac_eq
    have h0 : Jfrac = 0 := hJfrac_eq.symm
    have hL₂0 : (L₂ : FractionalIdeal (nonZeroDivisors D) K) = 0 := by
      have := congrArg (fun X => (L₁ : FractionalIdeal (nonZeroDivisors D) K) * X) h0
      dsimp only [Jfrac] at this
      rw [← mul_assoc, mul_inv_cancel₀ hL₁K, one_mul, mul_zero] at this
      exact this
    exact hL₂K hL₂0
  have hJB_ne : J * B₂ ≠ ⊥ := mul_ne_zero hJne hB₂
  rcases exists_coprime_mul_in_inv A₁ hA₁ (J * B₂) hJB_ne with ⟨a, d, c, ha, hd, hc, hadc⟩
  have hB₂_le1 : (B₂ : FractionalIdeal (nonZeroDivisors D) K) ≤ 1 := FractionalIdeal.coeIdeal_le_one
  have hc_in_JfracB₂ : algebraMap D K c ∈ Jfrac * (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
    rw [← hJfrac_eq, ← FractionalIdeal.coeIdeal_mul]
    exact Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨c, hc, rfl⟩
  have hc_in_B₂ : algebraMap D K c ∈ (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
    have hle : Jfrac * (B₂ : FractionalIdeal (nonZeroDivisors D) K) ≤
        (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
      calc
        Jfrac * (B₂ : FractionalIdeal (nonZeroDivisors D) K)
            ≤ 1 * (B₂ : FractionalIdeal (nonZeroDivisors D) K) :=
          frac_mul_le_mul hJle1 le_rfl
        _ = (B₂ : FractionalIdeal (nonZeroDivisors D) K) := one_mul _
    exact hle hc_in_JfracB₂
  have h_u_mem : ∀ (x₁ : FracMod A₁) (x₂ : FracMod (B₂ : FractionalIdeal (nonZeroDivisors D) K)),
      a * x₁.1 + x₂.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := by
    intro x₁ x₂
    have h1 : a * x₁.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := by
      have hm := FractionalIdeal.mul_mem_mul ha x₁.2
      rwa [inv_mul_cancel₀ hA₁] at hm
    have h2 : x₂.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := hB₂_le1 x₂.2
    exact Submodule.add_mem _ h1 h2
  have h_v_mem : ∀ (x₁ : FracMod A₁) (x₂ : FracMod (B₂ : FractionalIdeal (nonZeroDivisors D) K)),
      algebraMap D K c * x₁.1 + d * x₂.1 ∈ A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
    intro x₁ x₂
    have h1 : algebraMap D K c * x₁.1 ∈ A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
      rw [mul_comm (algebraMap D K c) x₁.1]
      exact FractionalIdeal.mul_mem_mul x₁.2 hc_in_B₂
    have h2 : d * x₂.1 ∈ A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K) :=
      FractionalIdeal.mul_mem_mul hd x₂.2
    exact Submodule.add_mem _ h1 h2
  have h_x1_mem : ∀ (u : D) (v : FracMod (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))),
      d * algebraMap D K u - v.1 ∈ A₁ := by
    intro u v
    have h1 : d * algebraMap D K u ∈ A₁ := by
      have hm := FractionalIdeal.mul_mem_mul hd
        (Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨u, rfl⟩ : algebraMap D K u ∈ (1 : FractionalIdeal (nonZeroDivisors D) K))
      rwa [mul_one] at hm
    have h2 : v.1 ∈ A₁ := by
      have hle : A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K) ≤ A₁ := by
        calc
          A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K) ≤ A₁ * 1 :=
            frac_mul_le_mul le_rfl hB₂_le1
          _ = A₁ := mul_one _
      exact hle v.2
    exact Submodule.sub_mem _ h1 h2
  have h_x2_mem : ∀ (u : D) (v : FracMod (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))),
      -(algebraMap D K c * algebraMap D K u) + a * v.1 ∈ (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
    intro u v
    have h1 : algebraMap D K c * algebraMap D K u ∈ (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
      have hm := FractionalIdeal.mul_mem_mul hc_in_B₂
        (Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨u, rfl⟩ : algebraMap D K u ∈ (1 : FractionalIdeal (nonZeroDivisors D) K))
      rwa [mul_one] at hm
    have h2 : a * v.1 ∈ (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
      have hm := FractionalIdeal.mul_mem_mul ha v.2
      rwa [← mul_assoc, inv_mul_cancel₀ hA₁, one_mul] at hm
    exact Submodule.add_mem _ (Submodule.neg_mem _ h1) h2
  let Φ : (FracMod A₁ × FracMod (B₂ : FractionalIdeal (nonZeroDivisors D) K)) ≃ₗ[D]
      (D × FracMod (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))) :=
    { toFun := fun p =>
        (oneEquiv.symm ⟨a * p.1.1 + p.2.1, h_u_mem p.1 p.2⟩,
         ⟨algebraMap D K c * p.1.1 + d * p.2.1, h_v_mem p.1 p.2⟩)
      map_add' := fun p q => by
        refine Prod.ext ?_ (Subtype.ext (by
          change algebraMap D K c * (p.1.1 + q.1.1) + d * (p.2.1 + q.2.1) =
            (algebraMap D K c * p.1.1 + d * p.2.1) + (algebraMap D K c * q.1.1 + d * q.2.1)
          ring))
        apply IsFractionRing.injective D K
        have hspec := fun (r : FracMod (1 : FractionalIdeal (nonZeroDivisors D) K)) =>
          congrArg Subtype.val (oneEquiv.apply_symm_apply r)
        change algebraMap D K (oneEquiv.symm _) = algebraMap D K (oneEquiv.symm _ + oneEquiv.symm _)
        rw [map_add]
        have h1 := hspec ⟨a * (p + q).1.1 + (p + q).2.1, h_u_mem (p + q).1 (p + q).2⟩
        have h2 := hspec ⟨a * p.1.1 + p.2.1, h_u_mem p.1 p.2⟩
        have h3 := hspec ⟨a * q.1.1 + q.2.1, h_u_mem q.1 q.2⟩
        change algebraMap D K _ = _ at h1 h2 h3
        rw [h1, h2, h3]
        change a * (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (a * p.1.1 + p.2.1) + (a * q.1.1 + q.2.1)
        ring
      map_smul' := fun r p => by
        refine Prod.ext ?_ (Subtype.ext (by
          change algebraMap D K c * (r • p.1.1) + d * (r • p.2.1) =
            r • (algebraMap D K c * p.1.1 + d * p.2.1)
          rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
          ring))
        apply IsFractionRing.injective D K
        have hspec := fun (z : FracMod (1 : FractionalIdeal (nonZeroDivisors D) K)) =>
          congrArg Subtype.val (oneEquiv.apply_symm_apply z)
        change algebraMap D K (oneEquiv.symm _) = algebraMap D K (r * oneEquiv.symm _)
        rw [map_mul]
        have h1 := hspec ⟨a * (r • p).1.1 + (r • p).2.1, h_u_mem (r • p).1 (r • p).2⟩
        have h2 := hspec ⟨a * p.1.1 + p.2.1, h_u_mem p.1 p.2⟩
        change algebraMap D K _ = _ at h1 h2
        rw [h1, h2]
        change a * (r • p.1.1) + r • p.2.1 = algebraMap D K r * (a * p.1.1 + p.2.1)
        rw [Algebra.smul_def, Algebra.smul_def]
        ring
      invFun := fun q =>
        (⟨d * algebraMap D K q.1 - q.2.1, h_x1_mem q.1 q.2⟩,
         ⟨-(algebraMap D K c * algebraMap D K q.1) + a * q.2.1, h_x2_mem q.1 q.2⟩)
      left_inv := fun ⟨x₁, x₂⟩ => by
        have hu : algebraMap D K (oneEquiv.symm ⟨a * x₁.1 + x₂.1, h_u_mem x₁ x₂⟩) = a * x₁.1 + x₂.1 :=
          congrArg Subtype.val (oneEquiv.apply_symm_apply ⟨a * x₁.1 + x₂.1, h_u_mem x₁ x₂⟩)
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change d * algebraMap D K (oneEquiv.symm _) - (algebraMap D K c * x₁.1 + d * x₂.1) = x₁.1
          rw [hu]
          calc
            d * (a * x₁.1 + x₂.1) - (algebraMap D K c * x₁.1 + d * x₂.1)
                = (a * d - algebraMap D K c) * x₁.1 := by ring
            _ = 1 * x₁.1 := by rw [hadc]
            _ = x₁.1 := one_mul _
        · change -(algebraMap D K c * algebraMap D K (oneEquiv.symm _)) +
              a * (algebraMap D K c * x₁.1 + d * x₂.1) = x₂.1
          rw [hu]
          calc
            -(algebraMap D K c * (a * x₁.1 + x₂.1)) + a * (algebraMap D K c * x₁.1 + d * x₂.1)
                = (a * d - algebraMap D K c) * x₂.1 := by ring
            _ = 1 * x₂.1 := by rw [hadc]
            _ = x₂.1 := one_mul _
      right_inv := fun ⟨u, v⟩ => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · apply IsFractionRing.injective D K
          have hu : algebraMap D K (oneEquiv.symm ⟨a * (d * algebraMap D K u - v.1) +
              (-(algebraMap D K c * algebraMap D K u) + a * v.1),
              h_u_mem ⟨d * algebraMap D K u - v.1, h_x1_mem u v⟩
                ⟨-(algebraMap D K c * algebraMap D K u) + a * v.1, h_x2_mem u v⟩⟩) =
              a * (d * algebraMap D K u - v.1) + (-(algebraMap D K c * algebraMap D K u) + a * v.1) :=
            congrArg Subtype.val (oneEquiv.apply_symm_apply
              ⟨a * (d * algebraMap D K u - v.1) + (-(algebraMap D K c * algebraMap D K u) + a * v.1),
                h_u_mem ⟨d * algebraMap D K u - v.1, h_x1_mem u v⟩
                  ⟨-(algebraMap D K c * algebraMap D K u) + a * v.1, h_x2_mem u v⟩⟩)
          change algebraMap D K (oneEquiv.symm _) = algebraMap D K u
          rw [hu]
          calc
            a * (d * algebraMap D K u - v.1) + (-(algebraMap D K c * algebraMap D K u) + a * v.1)
                = (a * d - algebraMap D K c) * algebraMap D K u := by ring
            _ = 1 * algebraMap D K u := by rw [hadc]
            _ = algebraMap D K u := one_mul _
        · change algebraMap D K c * (d * algebraMap D K u - v.1) +
              d * (-(algebraMap D K c * algebraMap D K u) + a * v.1) = v.1
          calc
            algebraMap D K c * (d * algebraMap D K u - v.1) +
                d * (-(algebraMap D K c * algebraMap D K u) + a * v.1)
                = (a * d - algebraMap D K c) * v.1 := by ring
            _ = 1 * v.1 := by rw [hadc]
            _ = v.1 := one_mul _ }
  refine ⟨Φ, ?_⟩
  ext ⟨u, v⟩
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, hEq⟩
    have hu_eq : oneEquiv.symm ⟨a * x₁.1 + x₂.1, h_u_mem x₁ x₂⟩ = u := congrArg Prod.fst hEq
    have hv_eq : algebraMap D K c * x₁.1 + d * x₂.1 = v.1 :=
      congrArg (fun p => p.2.1) hEq
    have hu_val : algebraMap D K u = a * x₁.1 + x₂.1 := by
      rw [← hu_eq]
      exact congrArg Subtype.val (oneEquiv.apply_symm_apply ⟨a * x₁.1 + x₂.1, h_u_mem x₁ x₂⟩)
    refine ⟨?_, ?_⟩
    · have h1 : a * x₁.1 ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K) := by
        have hm := FractionalIdeal.mul_mem_mul ha hx₁
        have heq : A₁⁻¹ * ((L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁) =
            (L₁ : FractionalIdeal (nonZeroDivisors D) K) := by
          rw [mul_left_comm, inv_mul_cancel₀ hA₁, mul_one]
        rwa [heq] at hm
      have h2 : x₂.1 ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K) := by
        have hle : (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
            (B₂ : FractionalIdeal (nonZeroDivisors D) K) ≤
            (L₁ : FractionalIdeal (nonZeroDivisors D) K) := by
          calc
            (L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K)
                ≤ (L₁ : FractionalIdeal (nonZeroDivisors D) K) * 1 :=
              frac_mul_le_mul (FractionalIdeal.coeIdeal_le_coeIdeal (K := K) |>.mpr hL) hB₂_le1
            _ = (L₁ : FractionalIdeal (nonZeroDivisors D) K) := mul_one _
        exact hle hx₂
      have huL₁ : algebraMap D K u ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K) := by
        rw [hu_val]
        exact Submodule.add_mem _ h1 h2
      rcases Iff.mp (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) huL₁ with ⟨r, hr, hru⟩
      rwa [← IsFractionRing.injective D K hru]
    · change v.1 ∈ (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
          (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))
      rw [← hv_eq]
      have h1 : algebraMap D K c * x₁.1 ∈ (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
          (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by
        have hm := FractionalIdeal.mul_mem_mul hc_in_JfracB₂ hx₁
        have heq : (Jfrac * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) *
            ((L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁) =
            (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
              (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by
          dsimp only [Jfrac]
          calc
            ((L₁ : FractionalIdeal (nonZeroDivisors D) K)⁻¹ * (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
                (B₂ : FractionalIdeal (nonZeroDivisors D) K)) *
                ((L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁)
                = ((L₁ : FractionalIdeal (nonZeroDivisors D) K)⁻¹ * (L₁ : FractionalIdeal (nonZeroDivisors D) K)) *
                    ((L₂ : FractionalIdeal (nonZeroDivisors D) K) *
                      (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))) := by ac_rfl
            _ = 1 * ((L₂ : FractionalIdeal (nonZeroDivisors D) K) *
                  (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))) := by rw [inv_mul_cancel₀ hL₁K]
            _ = _ := one_mul _
        rwa [heq] at hm
      have h2 : d * x₂.1 ∈ (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
          (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by
        have hm := FractionalIdeal.mul_mem_mul hd hx₂
        have heq : A₁ * ((L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) =
            (L₂ : FractionalIdeal (nonZeroDivisors D) K) * (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by
          ac_rfl
        rwa [heq] at hm
      exact Submodule.add_mem _ h1 h2
  · rintro ⟨hu, hv⟩
    refine ⟨Φ.symm (u, v), ⟨?_, ?_⟩, Φ.apply_symm_apply (u, v)⟩
    · change d * algebraMap D K u - v.1 ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁
      have h1 : d * algebraMap D K u ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁ := by
        rw [mul_comm d (algebraMap D K u)]
        have huL : algebraMap D K u ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K) :=
          (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)).mpr ⟨u, hu, rfl⟩
        exact FractionalIdeal.mul_mem_mul huL hd
      have h2 : v.1 ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁ := by
        have hle : (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
            (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) ≤
            (L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁ := by
          calc
            (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
                (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))
                = (L₂ : FractionalIdeal (nonZeroDivisors D) K) * A₁ *
                    (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by ac_rfl
            _ ≤ (L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁ * 1 :=
              frac_mul_le_mul (frac_mul_le_mul (FractionalIdeal.coeIdeal_le_coeIdeal (K := K) |>.mpr hL) le_rfl) hB₂_le1
            _ = (L₁ : FractionalIdeal (nonZeroDivisors D) K) * A₁ := mul_one _
        exact hle hv
      exact Submodule.sub_mem _ h1 h2
    · change -(algebraMap D K c * algebraMap D K u) + a * v.1 ∈
          (L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K)
      have h1 : algebraMap D K c * algebraMap D K u ∈
          (L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
        have hm := FractionalIdeal.mul_mem_mul hc_in_JfracB₂
          (Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨u, hu, rfl⟩ : algebraMap D K u ∈ (L₁ : FractionalIdeal (nonZeroDivisors D) K))
        have heq : (Jfrac * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) *
            (L₁ : FractionalIdeal (nonZeroDivisors D) K) =
            (L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
          dsimp only [Jfrac]
          calc
            ((L₁ : FractionalIdeal (nonZeroDivisors D) K)⁻¹ * (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
                (B₂ : FractionalIdeal (nonZeroDivisors D) K)) * (L₁ : FractionalIdeal (nonZeroDivisors D) K)
                = ((L₁ : FractionalIdeal (nonZeroDivisors D) K)⁻¹ * (L₁ : FractionalIdeal (nonZeroDivisors D) K)) *
                    ((L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by ac_rfl
            _ = 1 * ((L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by
                  rw [inv_mul_cancel₀ hL₁K]
            _ = _ := one_mul _
        rwa [heq] at hm
      have h2 : a * v.1 ∈ (L₂ : FractionalIdeal (nonZeroDivisors D) K) *
          (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
        have hm := FractionalIdeal.mul_mem_mul ha hv
        have heq : A₁⁻¹ * ((L₂ : FractionalIdeal (nonZeroDivisors D) K) *
            (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))) =
            (L₂ : FractionalIdeal (nonZeroDivisors D) K) * (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
          calc
            A₁⁻¹ * ((L₂ : FractionalIdeal (nonZeroDivisors D) K) *
                (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K)))
                = (A₁⁻¹ * A₁) * ((L₂ : FractionalIdeal (nonZeroDivisors D) K) *
                    (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by ac_rfl
            _ = 1 * _ := by rw [inv_mul_cancel₀ hA₁]
            _ = _ := one_mul _
        rwa [heq] at hm
      exact Submodule.add_mem _ (Submodule.neg_mem _ h1) h2

private noncomputable def eqFracEquiv {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    {A B : FractionalIdeal (nonZeroDivisors D) K} (h : A = B) :
    FracMod A ≃ₗ[D] FracMod B :=
  LinearEquiv.ofEq _ _ (by rw [h])

private lemma eqFracEquiv_map_idealScaled {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    {A B : FractionalIdeal (nonZeroDivisors D) K} (h : A = B) (L : Ideal D) :
    (idealScaled L A).map (eqFracEquiv h).toLinearMap = idealScaled L B := by
  subst h
  simp [eqFracEquiv]

private lemma steinitz_swap_two {D K : Type} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (A₁ A₂ : FractionalIdeal (nonZeroDivisors D) K) (L₁ L₂ : Ideal D)
    (hA₁ : A₁ ≠ 0) (hA₂ : A₂ ≠ 0) (hL₂ : L₂ ≠ 0) (hL : L₂ ≤ L₁) :
    ∃ Φ : (FracMod A₁ × FracMod A₂) ≃ₗ[D] (D × FracMod (A₁ * A₂)),
      ((idealScaled L₁ A₁).prod (idealScaled L₂ A₂)).map Φ.toLinearMap =
        Submodule.prod L₁ (idealScaled L₂ (A₁ * A₂)) := by
  rcases exists_integral_rescale A₂ hA₂ with ⟨s, hs0, B₂, hB₂0, hsB₂⟩
  have hsK : algebraMap D K s ≠ 0 :=
    (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hs0
  rcases steinitz_swap_integral_right (K := K) A₁ B₂ L₁ L₂ hA₁ hB₂0 hL₂ hL with ⟨Φ₀, hΦ₀⟩
  let eLeft : FracMod A₂ ≃ₗ[D] FracMod (B₂ : FractionalIdeal (nonZeroDivisors D) K) :=
    (scaleEquiv (algebraMap D K s) hsK A₂).trans (eqFracEquiv hsB₂)
  have heLeft_map : (idealScaled L₂ A₂).map eLeft.toLinearMap =
      idealScaled L₂ (B₂ : FractionalIdeal (nonZeroDivisors D) K) := by
    rw [LinearEquiv.coe_trans, Submodule.map_comp]
    rw [scaleEquiv_map_idealScaled, eqFracEquiv_map_idealScaled]
  have hprod_eq : A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K s) * (A₁ * A₂) := by
    rw [← hsB₂]
    ac_rfl
  let eRight : FracMod (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K)) ≃ₗ[D] FracMod (A₁ * A₂) :=
    (eqFracEquiv hprod_eq).trans (scaleEquiv (algebraMap D K s) hsK (A₁ * A₂)).symm
  have heRight_map : (idealScaled L₂ (A₁ * (B₂ : FractionalIdeal (nonZeroDivisors D) K))).map
      eRight.toLinearMap = idealScaled L₂ (A₁ * A₂) := by
    have h1 := scaleEquiv_map_idealScaled (algebraMap D K s) hsK L₂ (A₁ * A₂)
    have h2 : (idealScaled L₂ (FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K s) *
        (A₁ * A₂))).map (scaleEquiv (algebraMap D K s) hsK (A₁ * A₂)).symm.toLinearMap =
        idealScaled L₂ (A₁ * A₂) := by
      rw [← h1, ← Submodule.map_comp]
      simp
    dsimp only [eRight]
    rw [LinearEquiv.coe_trans, Submodule.map_comp]
    rw [eqFracEquiv_map_idealScaled, h2]
  let Φ : (FracMod A₁ × FracMod A₂) ≃ₗ[D] (D × FracMod (A₁ * A₂)) :=
    ((LinearEquiv.refl D (FracMod A₁)).prodCongr eLeft).trans
      (Φ₀.trans ((LinearEquiv.refl D D).prodCongr eRight))
  refine ⟨Φ, ?_⟩
  dsimp only [Φ]
  rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_comp]
  have hstep1 : ((idealScaled L₁ A₁).prod (idealScaled L₂ A₂)).map
      ((LinearEquiv.refl D (FracMod A₁)).prodCongr eLeft).toLinearMap =
      (idealScaled L₁ A₁).prod (idealScaled L₂ (B₂ : FractionalIdeal (nonZeroDivisors D) K)) := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, Submodule.mem_prod]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨ha, by rw [← heLeft_map]; exact ⟨b, hb, rfl⟩⟩
    · rintro ⟨hx, hy⟩
      rw [← heLeft_map] at hy
      rcases hy with ⟨b, hb, rfl⟩
      exact ⟨⟨x, b⟩, ⟨hx, hb⟩, rfl⟩
  rw [hstep1, hΦ₀]
  ext ⟨u, v⟩
  simp only [Submodule.mem_map, Submodule.mem_prod]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨ha, by rw [← heRight_map]; exact ⟨b, hb, rfl⟩⟩
  · rintro ⟨hu, hv⟩
    rw [← heRight_map] at hv
    rcases hv with ⟨b, hb, rfl⟩
    exact ⟨⟨u, b⟩, ⟨hu, hb⟩, rfl⟩

/-! ## Part 1: Steinitz Inverse-Pair Splitting `H⁻¹ × H ≃ₗ[D] D × D` -/

private lemma steinitz_inverse_pair {D K : Type} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (H : FractionalIdeal (nonZeroDivisors D) K) (hH : H ≠ 0) :
    Nonempty ((FracMod (H⁻¹) × FracMod H) ≃ₗ[D] (D × D)) := by
  have hHinv : H⁻¹ ≠ 0 := inv_ne_zero hH
  have htop : (⊤ : Ideal D) ≠ 0 := by
    intro h
    have hbot : (⊤ : Ideal D) = ⊥ := h
    have h1 : (1 : D) ∈ (⊥ : Ideal D) := hbot ▸ trivial
    exact one_ne_zero ((Submodule.mem_bot D).mp h1)
  rcases steinitz_swap_two H⁻¹ H ⊤ ⊤ hHinv hH htop le_rfl with ⟨Φ, _⟩
  let e1 : FracMod (H⁻¹ * H) ≃ₗ[D] D :=
    (eqFracEquiv (inv_mul_cancel₀ hH)).trans oneEquiv.symm
  exact ⟨Φ.trans ((LinearEquiv.refl D D).prodCongr e1)⟩

/-! ## Part 2b: `r`-Summand Simultaneous Steinitz Sweep -/

private lemma steinitz_sweep_pi {D K : Type} [CommRing D]
    [IsDedekindDomain D] [Field K] [Algebra D K] [IsFractionRing D K] :
    ∀ (r : ℕ) (hr : 1 ≤ r)
      (A : Fin r → FractionalIdeal (nonZeroDivisors D) K) (L : Fin r → Ideal D),
      (∀ i, A i ≠ 0) → (∀ i, L i ≠ 0) → (∀ i j : Fin r, i ≤ j → L j ≤ L i) →
      ∃ Φ : (∀ i : Fin r, FracMod (A i)) ≃ₗ[D] ((Fin (r - 1) → D) × FracMod (∏ i : Fin r, A i)),
        (Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))).map Φ.toLinearMap =
          (Submodule.pi Set.univ (fun i : Fin (r - 1) => L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)).prod
            (idealScaled (L ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) (∏ i : Fin r, A i)) := by
  intro r
  induction r with
  | zero =>
    intro hr
    omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ A L _ _ _
      have hprod : A 0 = ∏ i : Fin 1, A i := (Fin.prod_univ_one A).symm
      let Φ : (∀ i : Fin 1, FracMod (A i)) ≃ₗ[D] ((Fin 0 → D) × FracMod (∏ i : Fin 1, A i)) :=
        { toFun := fun f => (Fin.elim0, eqFracEquiv hprod (f 0))
          map_add' := fun f g => Prod.ext (funext fun i => i.elim0) (map_add _ _ _)
          map_smul' := fun r f => Prod.ext (funext fun i => i.elim0) (by simp [map_smul])
          invFun := fun p i => Fin.cases ((eqFracEquiv hprod).symm p.2) (fun j => j.elim0) i
          left_inv := fun f => funext fun i => by
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            exact (eqFracEquiv hprod).symm_apply_apply (f 0)
          right_inv := fun ⟨g, x⟩ => Prod.ext (funext fun i => i.elim0)
            (by simp [Fin.cases_zero]) }
      refine ⟨Φ, ?_⟩
      ext ⟨g, x⟩
      simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_pi, Set.mem_univ,
        forall_true_left]
      constructor
      · rintro ⟨f, hf, hfx⟩
        refine ⟨fun i => i.elim0, ?_⟩
        have hx : eqFracEquiv hprod (f 0) = x := congrArg Prod.snd hfx
        change x ∈ idealScaled (L 0) (∏ i : Fin 1, A i)
        rw [← hx, ← eqFracEquiv_map_idealScaled hprod (L 0)]
        exact ⟨f 0, hf 0, rfl⟩
      · rintro ⟨_, hx⟩
        change x ∈ idealScaled (L 0) (∏ i : Fin 1, A i) at hx
        rw [← eqFracEquiv_map_idealScaled hprod (L 0)] at hx
        rcases hx with ⟨y, hy, hyx⟩
        refine ⟨fun i => Fin.cases y (fun j => j.elim0) i, fun i => ?_,
          Prod.ext (funext fun i => i.elim0) (by simpa [Φ, Fin.cases_zero] using hyx)⟩
        have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
        subst hi
        simpa [Fin.cases_zero] using hy
    | succ k =>
      intro _ A L hA hL hmono
      let A' : Fin (k + 1) → FractionalIdeal (nonZeroDivisors D) K := fun i => A i.castSucc
      let L' : Fin (k + 1) → Ideal D := fun i => L i.castSucc
      have hA' : ∀ i, A' i ≠ 0 := fun i => hA i.castSucc
      have hL' : ∀ i, L' i ≠ 0 := fun i => hL i.castSucc
      have hmono' : ∀ i j : Fin (k + 1), i ≤ j → L' j ≤ L' i :=
        fun i j hij => hmono i.castSucc j.castSucc hij
      rcases ih (Nat.succ_pos k) A' L' hA' hL' hmono' with ⟨Φ₁, hΦ₁⟩
      have hprod_ne : (∏ i : Fin (k + 1), A' i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hA' i)
      let iLast' : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      have hL_le : L (Fin.last (k + 1)) ≤ L' iLast' :=
        hmono iLast'.castSucc (Fin.last (k + 1)) (Nat.le_succ k)
      rcases steinitz_swap_two (∏ i : Fin (k + 1), A' i) (A (Fin.last (k + 1)))
          (L' iLast') (L (Fin.last (k + 1))) hprod_ne (hA (Fin.last (k + 1)))
          (hL (Fin.last (k + 1))) hL_le with ⟨Φ₂, hΦ₂⟩
      have hprod_eq : (∏ i : Fin (k + 1), A' i) * A (Fin.last (k + 1)) =
          ∏ i : Fin (k + 2), A i := (Fin.prod_univ_castSucc A).symm
      let eSplit : (∀ i : Fin (k + 2), FracMod (A i)) ≃ₗ[D]
          ((∀ i : Fin (k + 1), FracMod (A' i)) × FracMod (A (Fin.last (k + 1)))) :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last (k + 1)))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun ⟨f, x⟩ => Prod.ext (funext fun j => by simp [Fin.snoc_castSucc])
            (by simp [Fin.snoc_last]) }
      let eSnoc : ((Fin k → D) × D) ≃ₗ[D] (Fin (k + 1) → D) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          map_add' := fun p q => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          map_smul' := fun r p => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          left_inv := fun ⟨f, x⟩ => Prod.ext (funext fun j => by simp [Fin.snoc_castSucc])
            (by simp [Fin.snoc_last])
          right_inv := fun f => funext fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc] }
      let eAssoc : (((Fin k → D) × FracMod (∏ i : Fin (k + 1), A' i)) ×
          FracMod (A (Fin.last (k + 1)))) ≃ₗ[D]
          ((Fin k → D) × (FracMod (∏ i : Fin (k + 1), A' i) × FracMod (A (Fin.last (k + 1))))) :=
        LinearEquiv.prodAssoc D (Fin k → D) (FracMod (∏ i : Fin (k + 1), A' i))
          (FracMod (A (Fin.last (k + 1))))
      let eReassoc : ((Fin k → D) × (D × FracMod ((∏ i : Fin (k + 1), A' i) * A (Fin.last (k + 1))))) ≃ₗ[D]
          (((Fin k → D) × D) × FracMod ((∏ i : Fin (k + 1), A' i) * A (Fin.last (k + 1)))) :=
        (LinearEquiv.prodAssoc D (Fin k → D) D
          (FracMod ((∏ i : Fin (k + 1), A' i) * A (Fin.last (k + 1))))).symm
      let Φ : (∀ i : Fin (k + 2), FracMod (A i)) ≃ₗ[D]
          ((Fin (k + 1) → D) × FracMod (∏ i : Fin (k + 2), A i)) :=
        eSplit.trans <|
          (Φ₁.prodCongr (LinearEquiv.refl D _)).trans <|
            eAssoc.trans <|
              ((LinearEquiv.refl D _).prodCongr Φ₂).trans <|
                eReassoc.trans <|
                  eSnoc.prodCongr (eqFracEquiv hprod_eq)
      refine ⟨Φ, ?_⟩
      ext ⟨g, x⟩
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨f, hf, hfx⟩
        have hfx1 : eSnoc ((Φ₁ (fun i => f i.castSucc)).1,
            (Φ₂ ((Φ₁ (fun i => f i.castSucc)).2, f (Fin.last (k + 1)))).1) = g :=
          congrArg Prod.fst hfx
        have hfx2 : eqFracEquiv hprod_eq
            (Φ₂ ((Φ₁ (fun i => f i.castSucc)).2, f (Fin.last (k + 1)))).2 = x :=
          congrArg Prod.snd hfx
        have h1mem : Φ₁ (fun i => f i.castSucc) ∈
            (Submodule.pi Set.univ (fun i : Fin k => L' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le (k + 1) 1)⟩)).prod
              (idealScaled (L' iLast') (∏ i : Fin (k + 1), A' i)) := by
          have h1m : Φ₁ (fun i => f i.castSucc) ∈
              (Submodule.pi Set.univ (fun i : Fin (k + 1) => idealScaled (L' i) (A' i))).map Φ₁.toLinearMap :=
            ⟨fun i => f i.castSucc, fun i _ => hf i.castSucc trivial, rfl⟩
          rw [hΦ₁] at h1m
          exact h1m
        have h2mem : Φ₂ ((Φ₁ (fun i => f i.castSucc)).2, f (Fin.last (k + 1))) ∈
            Submodule.prod (L' iLast') (idealScaled (L (Fin.last (k + 1)))
              ((∏ i : Fin (k + 1), A' i) * A (Fin.last (k + 1)))) := by
          rw [← hΦ₂]
          exact ⟨((Φ₁ (fun i => f i.castSucc)).2, f (Fin.last (k + 1))),
            ⟨h1mem.2, hf (Fin.last (k + 1)) trivial⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro i _
          rw [← hfx1]
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [eSnoc, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
            exact h2mem.1
          · simp only [eSnoc, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
            exact h1mem.1 j trivial
        · change x ∈ idealScaled (L (Fin.last (k + 1))) (∏ i : Fin (k + 2), A i)
          rw [← hfx2, ← eqFracEquiv_map_idealScaled hprod_eq (L (Fin.last (k + 1)))]
          exact ⟨_, h2mem.2, rfl⟩
      · rintro ⟨hg, hx⟩
        change x ∈ idealScaled (L (Fin.last (k + 1))) (∏ i : Fin (k + 2), A i) at hx
        rw [← eqFracEquiv_map_idealScaled hprod_eq (L (Fin.last (k + 1)))] at hx
        rcases hx with ⟨y, hy, hyx⟩
        have h2in : (g (Fin.last k), y) ∈
            ((idealScaled (L' iLast') (∏ i : Fin (k + 1), A' i)).prod
              (idealScaled (L (Fin.last (k + 1))) (A (Fin.last (k + 1))))).map Φ₂.toLinearMap := by
          rw [hΦ₂]
          exact ⟨hg (Fin.last k) trivial, hy⟩
        rcases h2in with ⟨⟨w, z⟩, ⟨hw, hz⟩, hwz⟩
        have h1in : ((fun j : Fin k => g j.castSucc), w) ∈
            (Submodule.pi Set.univ (fun i : Fin (k + 1) => idealScaled (L' i) (A' i))).map Φ₁.toLinearMap := by
          rw [hΦ₁]
          exact ⟨fun j _ => hg j.castSucc trivial, hw⟩
        rcases h1in with ⟨f', hf', hf'eq⟩
        let f : ∀ i : Fin (k + 2), FracMod (A i) := Fin.snoc (α := fun i => FracMod (A i)) f' z
        refine ⟨f, ?_, ?_⟩
        · intro i _
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [f, Fin.snoc_last] using hz
          · simpa [f, Fin.snoc_castSucc] using hf' j trivial
        · have hsnoc_sub : (fun i : Fin (k + 1) => f i.castSucc) = f' :=
            funext fun j => by simp [f, Fin.snoc_castSucc]
          have hsnoc_last : f (Fin.last (k + 1)) = z := by simp [f, Fin.snoc_last]
          have hf'eq' : Φ₁ f' = (fun j => g j.castSucc, w) := hf'eq
          have hwz' : Φ₂ (w, z) = (g (Fin.last k), y) := hwz
          have hyx' : eqFracEquiv hprod_eq y = x := hyx
          refine Prod.ext ?_ ?_
          · change eSnoc ((Φ₁ (fun i => f i.castSucc)).1,
                (Φ₂ ((Φ₁ (fun i => f i.castSucc)).2, f (Fin.last (k + 1)))).1) = g
            rw [hsnoc_sub, hsnoc_last, hf'eq', hwz']
            exact eSnoc.apply_symm_apply g
          · change eqFracEquiv hprod_eq
                (Φ₂ ((Φ₁ (fun i => f i.castSucc)).2, f (Fin.last (k + 1)))).2 = x
            rw [hsnoc_sub, hsnoc_last, hf'eq', hwz', hyx']

/-! ## Part 3: Steinitz Class Cancellation via Determinant -/

private lemma steinitz_cancel_det {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (n : ℕ) (J : FractionalIdeal (nonZeroDivisors D) K) (hJ : J ≠ 0)
    (he : Nonempty (((Fin n → D) × FracMod J) ≃ₗ[D] (Fin (n + 1) → D))) :
    IsPrincipalFractional J := by
  classical
  rcases he with ⟨e⟩
  have hJex : ∃ x₀ : K, x₀ ∈ J ∧ x₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ
    ext x
    simp only [FractionalIdeal.mem_zero_iff]
    exact ⟨h x, fun hx => hx ▸ Submodule.zero_mem J.coeToSubmodule⟩
  rcases hJex with ⟨x₀, hx₀, hx₀ne⟩
  have hscale : ∀ (y : FracMod J) (i : Fin (n + 1)),
      algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) * y.1 = algebraMap D K (e (0, y) i) * x₀ := by
    intro y i
    rcases IsLocalization.exists_integer_multiple (nonZeroDivisors D) x₀ with ⟨⟨s₁, hs₁⟩, d₁, hd₁⟩
    rcases IsLocalization.exists_integer_multiple (nonZeroDivisors D) y.1 with ⟨⟨s₂, hs₂⟩, d₂, hd₂⟩
    have hs₁ne : s₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs₁
    have hs₂ne : s₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs₂
    have hs₁K : algebraMap D K s₁ ≠ 0 :=
      (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hs₁ne
    have hs₂K : algebraMap D K s₂ ≠ 0 :=
      (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hs₂ne
    have hx₀_eq : algebraMap D K s₁ * x₀ = algebraMap D K d₁ := by
      simpa [Algebra.smul_def] using hd₁.symm
    have hy_eq : algebraMap D K s₂ * y.1 = algebraMap D K d₂ := by
      simpa [Algebra.smul_def] using hd₂.symm
    have hrel : (s₁ * d₂) • (⟨x₀, hx₀⟩ : FracMod J) = (s₂ * d₁) • y := by
      apply Subtype.ext
      show (s₁ * d₂) • x₀ = (s₂ * d₁) • y.1
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
      calc
        algebraMap D K s₁ * algebraMap D K d₂ * x₀
            = (algebraMap D K s₁ * x₀) * algebraMap D K d₂ := by ring
        _ = algebraMap D K d₁ * (algebraMap D K s₂ * y.1) := by rw [hx₀_eq, ← hy_eq]
        _ = algebraMap D K s₂ * algebraMap D K d₁ * y.1 := by ring
    have he_rel : e (0, (s₁ * d₂) • (⟨x₀, hx₀⟩ : FracMod J)) i = e (0, (s₂ * d₁) • y) i := by
      rw [hrel]
    have hsmul1 : (0, (s₁ * d₂) • (⟨x₀, hx₀⟩ : FracMod J)) =
        (s₁ * d₂) • ((0 : Fin n → D), (⟨x₀, hx₀⟩ : FracMod J)) := by
      simp
    have hsmul2 : (0, (s₂ * d₁) • y) = (s₂ * d₁) • ((0 : Fin n → D), y) := by
      simp
    rw [hsmul1, hsmul2, map_smul, map_smul] at he_rel
    have hK := congrArg (algebraMap D K) he_rel
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hK
    have hmul : (algebraMap D K s₁ * algebraMap D K s₂) *
        (algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) * y.1) =
        (algebraMap D K s₁ * algebraMap D K s₂) *
        (algebraMap D K (e (0, y) i) * x₀) := by
      calc
        (algebraMap D K s₁ * algebraMap D K s₂) * (algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) * y.1)
            = algebraMap D K s₁ * (algebraMap D K s₂ * y.1) * algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) := by ring
        _ = algebraMap D K s₁ * algebraMap D K d₂ * algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) := by rw [hy_eq]
        _ = algebraMap D K s₂ * algebraMap D K d₁ * algebraMap D K (e (0, y) i) := hK
        _ = algebraMap D K s₂ * (algebraMap D K s₁ * x₀) * algebraMap D K (e (0, y) i) := by rw [← hx₀_eq]
        _ = (algebraMap D K s₁ * algebraMap D K s₂) * (algebraMap D K (e (0, y) i) * x₀) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hs₁K hs₂K) hmul
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j =>
    Fin.lastCases
      (algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) * x₀⁻¹)
      (fun j' => algebraMap D K (e (Pi.single j' 1, 0) i))
      j
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j =>
    Fin.lastCases
      (e.symm (Pi.single j 1)).2.1
      (fun i' => algebraMap D K ((e.symm (Pi.single j 1)).1 i'))
      i
  have hUV : U * V = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc]
    dsimp only [U, V]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    let w := (e.symm (Pi.single k 1)).1
    let y := (e.symm (Pi.single k 1)).2
    have hlast : algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) * x₀⁻¹ * y.1 = algebraMap D K (e (0, y) i) := by
      calc
        algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) * x₀⁻¹ * y.1
            = (algebraMap D K (e (0, ⟨x₀, hx₀⟩) i) * y.1) * x₀⁻¹ := by ring
        _ = (algebraMap D K (e (0, y) i) * x₀) * x₀⁻¹ := by rw [hscale y i]
        _ = algebraMap D K (e (0, y) i) := mul_inv_cancel_right₀ hx₀ne _
    rw [hlast]
    have hsum : ∑ j : Fin n, algebraMap D K (e (Pi.single j 1, 0) i) * algebraMap D K (w j) =
        algebraMap D K (e (w, 0) i) := by
      have hw : (w, (0 : FracMod J)) = ∑ j : Fin n, w j • (Pi.single j (1 : D), (0 : FracMod J)) := by
        refine Prod.ext (funext fun m => ?_) (by simp [Prod.snd_sum])
        simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      conv_rhs => rw [hw, map_sum]
      simp only [Finset.sum_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum, ← map_add]
    have hadd : e (w, 0) i + e (0, y) i = e (w, y) i := by
      have hpair : (w, y) = (w, 0) + (0, y) := by simp
      rw [hpair, map_add, Pi.add_apply]
    rw [hadd]
    have hwy : e (w, y) = Pi.single k 1 := e.apply_symm_apply (Pi.single k 1)
    rw [hwy, Pi.single_apply]
    split_ifs <;> simp
  have hdet_mul : U.det * V.det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  have hVdet_mem : V.det ∈ J := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem J.coeToSubmodule fun σ _ => ?_
    have hprod_mem : (∏ j : Fin (n + 1), V (σ j) j) ∈ J := by
      let j₀ : Fin (n + 1) := σ.symm (Fin.last n)
      have hsplit : ∏ j : Fin (n + 1), V (σ j) j =
          V (σ j₀) j₀ * ∏ j ∈ Finset.univ.erase j₀, V (σ j) j :=
        (Finset.mul_prod_erase Finset.univ (fun j => V (σ j) j) (Finset.mem_univ j₀)).symm
      rw [hsplit]
      have hfac0 : V (σ j₀) j₀ ∈ J := by
        have hσj₀ : σ j₀ = Fin.last n := Equiv.apply_symm_apply σ (Fin.last n)
        rw [hσj₀]
        simp only [V, Fin.lastCases_last]
        exact (e.symm (Pi.single j₀ 1)).2.2
      have hrest : ∀ j ∈ Finset.univ.erase j₀, ∃ d : D, V (σ j) j = algebraMap D K d := by
        intro j hj
        have hjne : σ j ≠ Fin.last n := by
          intro h
          have : j = j₀ := σ.injective (h.trans (Equiv.apply_symm_apply σ (Fin.last n)).symm)
          exact Finset.ne_of_mem_erase hj this
        refine Fin.lastCases (fun h => absurd rfl h) (fun i' _ => ?_) (σ j) hjne
        exact ⟨(e.symm (Pi.single j 1)).1 i', by simp [V]⟩
      have hrest_prod : ∃ d : D, (∏ j ∈ Finset.univ.erase j₀, V (σ j) j) = algebraMap D K d := by
        have h1 : (∏ j ∈ Finset.univ.erase j₀, V (σ j) j) ∈ (algebraMap D K).range :=
          Subring.prod_mem (algebraMap D K).range fun j hj => by
            rcases hrest j hj with ⟨d, hd⟩
            exact ⟨d, hd.symm⟩
        rcases h1 with ⟨d, hd⟩
        exact ⟨d, hd.symm⟩
      rcases hrest_prod with ⟨d, hd⟩
      rw [hd, mul_comm, ← Algebra.smul_def]
      exact J.coeToSubmodule.smul_mem d hfac0
    have hsign : ((Equiv.Perm.sign σ : ℤ) : K) = algebraMap D K (Equiv.Perm.sign σ : ℤ) := by
      simp
    change ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (n + 1), V (σ i) i) ∈ J.coeToSubmodule
    rw [zsmul_eq_mul, hsign, ← Algebra.smul_def]
    exact J.coeToSubmodule.smul_mem _ hprod_mem
  have hUdet_mul : ∀ y : K, y ∈ J → ∃ d : D, U.det * y = algebraMap D K d := by
    intro y hy
    rw [Matrix.det_apply, Finset.sum_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (n + 1), U (σ i) i) * y ∈
          (algebraMap D K).range := by
      intro σ
      rw [zsmul_eq_mul, mul_assoc]
      refine Subring.mul_mem _ ?_ ?_
      · exact ⟨(Equiv.Perm.sign σ : ℤ), by simp⟩
      · rw [Fin.prod_univ_castSucc, mul_assoc]
        refine Subring.mul_mem _ ?_ ?_
        · refine Subring.prod_mem _ fun j _ => ?_
          exact ⟨e (Pi.single j 1, 0) (σ j.castSucc), by simp [U]⟩
        · simp only [U, Fin.lastCases_last]
          have h1 : algebraMap D K (e (0, ⟨x₀, hx₀⟩) (σ (Fin.last n))) * x₀⁻¹ * y =
              algebraMap D K (e (0, ⟨y, hy⟩) (σ (Fin.last n))) := by
            calc
              algebraMap D K (e (0, ⟨x₀, hx₀⟩) (σ (Fin.last n))) * x₀⁻¹ * y
                  = (algebraMap D K (e (0, ⟨x₀, hx₀⟩) (σ (Fin.last n))) * y) * x₀⁻¹ := by ring
              _ = (algebraMap D K (e (0, ⟨y, hy⟩) (σ (Fin.last n))) * x₀) * x₀⁻¹ := by
                    rw [hscale ⟨y, hy⟩ (σ (Fin.last n))]
              _ = algebraMap D K (e (0, ⟨y, hy⟩) (σ (Fin.last n))) := mul_inv_cancel_right₀ hx₀ne _
          exact ⟨e (0, ⟨y, hy⟩) (σ (Fin.last n)), h1.symm⟩
    have hsum : (∑ σ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (n + 1), U (σ i) i) * y) ∈
        (algebraMap D K).range :=
      Subring.sum_mem (algebraMap D K).range fun σ _ => hterm σ
    rcases hsum with ⟨d, hd⟩
    exact ⟨d, hd.symm⟩
  refine ⟨V.det, right_ne_zero_of_mul_eq_one hdet_mul, fun x => ?_⟩
  constructor
  · intro hx
    rcases hUdet_mul x hx with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    calc
      algebraMap D K d * V.det = (U.det * x) * V.det := by rw [hd]
      _ = (U.det * V.det) * x := by ring
      _ = 1 * x := by rw [hdet_mul]
      _ = x := one_mul _
  · rintro ⟨d, rfl⟩
    rw [← Algebra.smul_def]
    exact J.coeToSubmodule.smul_mem d hVdet_mem

/-! ## Part 4: Derivation of Levy's Simultaneous Decomposition -/

private lemma principalEquiv {D K : Type} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K]
    (J : FractionalIdeal (nonZeroDivisors D) K) (hJ : IsPrincipalFractional J) :
    ∃ u : K, u ≠ 0 ∧ J = FractionalIdeal.spanSingleton (nonZeroDivisors D) u := by
  rcases hJ with ⟨u, hu, hiff⟩
  refine ⟨u, hu, ?_⟩
  ext x
  rw [hiff, FractionalIdeal.mem_spanSingleton]
  simp only [Algebra.smul_def]

private lemma split_surjection_of_direct_summand {D E P F : Type} [CommRing D]
    [AddCommGroup E] [Module D E] [AddCommGroup P] [Module D P]
    [AddCommGroup F] [Module D F]
    (n : ℕ) (eFree : (P × F) ≃ₗ[D] (Fin n → D))
    (π : E →ₗ[D] P) (hsurj : Function.Surjective π) :
    ∃ sec : P →ₗ[D] E, ∀ p : P, π (sec p) = p := by
  classical
  let liftBasis : Fin n → E := fun i =>
    Classical.choose (hsurj (eFree.symm (Pi.single i 1)).1)
  have hlift : ∀ i : Fin n, π (liftBasis i) = (eFree.symm (Pi.single i 1)).1 :=
    fun i => Classical.choose_spec (hsurj (eFree.symm (Pi.single i 1)).1)
  let secFull : (Fin n → D) →ₗ[D] E :=
    { toFun := fun v => ∑ i : Fin n, v i • liftBasis i
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let sec : P →ₗ[D] E := secFull.comp (eFree.toLinearMap.comp (LinearMap.inl D P F))
  refine ⟨sec, fun p => ?_⟩
  change π (∑ i : Fin n, (eFree (p, 0) i) • liftBasis i) = p
  rw [map_sum]
  have h1 : ∑ i : Fin n, π ((eFree (p, 0) i) • liftBasis i) =
      ∑ i : Fin n, (eFree (p, 0) i) • (eFree.symm (Pi.single i 1)).1 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hlift]
  rw [h1]
  have hvec : eFree (p, 0) = ∑ i : Fin n, (eFree (p, 0) i) • Pi.single i (1 : D) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hback : (p, (0 : F)) = ∑ i : Fin n, (eFree (p, 0) i) • eFree.symm (Pi.single i 1) := by
    have := congrArg eFree.symm hvec
    rw [eFree.symm_apply_apply, map_sum] at this
    simpa only [map_smul] using this
  have hfst := congrArg Prod.fst hback
  simpa only [Prod.fst_sum, Prod.smul_fst] using hfst.symm

private lemma levy_from_ordinary_lt {D K : Type} [CommRing D] [IsDedekindDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r < n)
    (M : Submodule D (Fin n → D))
    (T : Type) [AddCommGroup T] [Module D T]
    (H : FractionalIdeal (nonZeroDivisors D) K) (hH : H ≠ 0)
    (eN : ((Fin n → D) ⧸ M) ≃ₗ[D] (T × (FracMod H × (Fin (n - r - 1) → D))))
    (A : Fin r → FractionalIdeal (nonZeroDivisors D) K) (L : Fin r → Ideal D)
    (hA : ∀ i, A i ≠ 0) (hL : ∀ i, L i ≠ 0) (hmono : ∀ i j : Fin r, i ≤ j → L j ≤ L i)
    (heM : let M_sat : Submodule D (Fin n → D) :=
        LinearMap.ker ((LinearMap.snd D T (FracMod H × (Fin (n - r - 1) → D))).comp
          (eN.toLinearMap.comp M.mkQ))
      ∃ eM : ↥M_sat ≃ₗ[D] (∀ i : Fin r, FracMod (A i)),
        (M.comap M_sat.subtype).map eM.toLinearMap =
          Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))) :
    ∃ Ψ : (Fin n → D) ≃ₗ[D]
      ((Fin (r - 1) → D) × FracMod (H⁻¹) × FracMod H × (Fin (n - r - 1) → D)),
      M.map Ψ.toLinearMap =
        (Submodule.pi Set.univ (fun i : Fin (r - 1) =>
          L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)).prod
          ((idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) (H⁻¹)).prod
            ((⊥ : Submodule D (FracMod H)).prod (⊥ : Submodule D (Fin (n - r - 1) → D)))) := by
  let P := FracMod H × (Fin (n - r - 1) → D)
  let π : (Fin n → D) →ₗ[D] P :=
    (LinearMap.snd D T P).comp (eN.toLinearMap.comp M.mkQ)
  let M_sat : Submodule D (Fin n → D) := LinearMap.ker π
  rcases heM with ⟨eM, heM_map⟩
  have hπ_surj : Function.Surjective π :=
    Prod.snd_surjective.comp (eN.surjective.comp (Submodule.mkQ_surjective M))
  rcases steinitz_inverse_pair H hH with ⟨eHpair⟩
  let eFin2 : (D × D) ≃ₗ[D] (Fin 2 → D) :=
    { toFun := fun p => ![p.1, p.2]
      map_add' := fun p q => funext fun i => by rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      map_smul' := fun c p => funext fun i => by rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun i => by rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl }
  let ePfree : (P × FracMod (H⁻¹)) ≃ₗ[D] (Fin (2 + (n - r - 1)) → D) :=
    { toFun := fun q => Fin.append (eFin2 (eHpair (q.2, q.1.1))) q.1.2
      map_add' := fun q₁ q₂ => funext fun i => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Pi.add_apply, Fin.append_left]
          change eFin2 (eHpair ((q₁.2, q₁.1.1) + (q₂.2, q₂.1.1))) a = _
          rw [map_add, map_add, Pi.add_apply]
        · simp only [Pi.add_apply, Fin.append_right]
          rfl
      map_smul' := fun c q => funext fun i => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Pi.smul_apply, RingHom.id_apply, Fin.append_left]
          change eFin2 (eHpair (c • (q.2, q.1.1))) a = _
          rw [map_smul, map_smul, Pi.smul_apply]
        · simp only [Pi.smul_apply, RingHom.id_apply, Fin.append_right]
          rfl
      invFun := fun v =>
        let p2 := eHpair.symm (eFin2.symm (fun a : Fin 2 => v (Fin.castAdd (n - r - 1) a)))
        ((p2.2, fun b : Fin (n - r - 1) => v (Fin.natAdd 2 b)), p2.1)
      left_inv := fun ⟨⟨h, u⟩, hinv⟩ => by
        have h1 : (fun a : Fin 2 => Fin.append (eFin2 (eHpair (hinv, h))) u (Fin.castAdd (n - r - 1) a)) =
            eFin2 (eHpair (hinv, h)) := funext fun a => Fin.append_left _ _ a
        have h2 : (fun b : Fin (n - r - 1) => Fin.append (eFin2 (eHpair (hinv, h))) u (Fin.natAdd 2 b)) =
            u := funext fun b => Fin.append_right _ _ b
        simp only [h1, h2, LinearEquiv.symm_apply_apply]
      right_inv := fun v => funext fun i => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  rcases split_surjection_of_direct_summand (2 + (n - r - 1)) ePfree π hπ_surj with ⟨sec, hsec⟩
  let eSplit : (Fin n → D) ≃ₗ[D] (↥M_sat × P) :=
    { toFun := fun v => (⟨v - sec (π v), by
        change π (v - sec (π v)) = 0
        rw [map_sub, hsec, sub_self]⟩, π v)
      map_add' := fun v w => Prod.ext (Subtype.ext (by
        change (v + w) - sec (π (v + w)) = (v - sec (π v)) + (w - sec (π w))
        rw [map_add, map_add, add_sub_add_comm])) (map_add π v w)
      map_smul' := fun c v => Prod.ext (Subtype.ext (by
        change c • v - sec (π (c • v)) = c • (v - sec (π v))
        rw [map_smul, map_smul, smul_sub])) (map_smul π c v)
      invFun := fun q => q.1.1 + sec q.2
      left_inv := fun v => sub_add_cancel v (sec (π v))
      right_inv := fun ⟨⟨x, hx⟩, p⟩ => by
        have hπx : π x = 0 := hx
        have hπsum : π (x + sec p) = p := by rw [map_add, hπx, zero_add, hsec]
        refine Prod.ext (Subtype.ext ?_) hπsum
        change x + sec p - sec (π (x + sec p)) = x
        rw [hπsum, add_sub_cancel_right] }
  have hM_le_sat : M ≤ M_sat := by
    intro v hv
    change (eN (M.mkQ v)).2 = 0
    have hq : M.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hv
    rw [hq, map_zero, Prod.snd_zero]
  have heSplit_M : M.map eSplit.toLinearMap =
      (M.comap M_sat.subtype).prod (⊥ : Submodule D P) := by
    ext ⟨⟨x, hx⟩, p⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_bot]
    constructor
    · rintro ⟨v, hv, hvp⟩
      have hp : π v = p := congrArg Prod.snd hvp
      have hπv : π v = 0 := hM_le_sat hv
      have hp0 : p = 0 := hp.symm.trans hπv
      have hx_eq : v - sec (π v) = x := congrArg (fun q => q.1.1) hvp
      rw [hπv, map_zero, sub_zero] at hx_eq
      exact ⟨hx_eq ▸ hv, hp0⟩
    · rintro ⟨hxM, rfl⟩
      refine ⟨x, hxM, ?_⟩
      have hπx : π x = 0 := hx
      refine Prod.ext (Subtype.ext ?_) hπx
      change x - sec (π x) = x
      rw [hπx, map_zero, sub_zero]
  rcases steinitz_sweep_pi r hr1 A L hA hL hmono with ⟨Φ, hΦ⟩
  let Aprod : FractionalIdeal (nonZeroDivisors D) K := ∏ i : Fin r, A i
  have hAprod : Aprod ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hA i)
  have htop : (⊤ : Ideal D) ≠ 0 := by
    intro h
    have hbot : (⊤ : Ideal D) = ⊥ := h
    have h1 : (1 : D) ∈ (⊥ : Ideal D) := hbot ▸ trivial
    exact one_ne_zero ((Submodule.mem_bot D).mp h1)
  rcases steinitz_swap_two Aprod H ⊤ ⊤ hAprod hH htop le_rfl with ⟨eAH, _⟩
  -- Build ((Fin (n - 1) → D) × FracMod (Aprod * H)) ≃ₗ[D] (Fin n → D) to apply Steinitz cancellation
  have hdim : (r - 1) + 1 + (n - r - 1) = n - 1 := by omega
  have hdim2 : (n - 1) + 1 = n := by omega
  let eFinMerge : (((Fin (r - 1) → D) × D) × (Fin (n - r - 1) → D)) ≃ₗ[D] (Fin (n - 1) → D) :=
    { toFun := fun q i =>
        let j : Fin ((r - 1) + 1 + (n - r - 1)) := Fin.cast hdim.symm i
        Fin.addCases
          (fun a => Fin.addCases (fun b => q.1.1 b) (fun _ => q.1.2) a)
          (fun c => q.2 c)
          j
      map_add' := fun q₁ q₂ => funext fun i => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        generalize Fin.cast hdim.symm i = k
        refine Fin.addCases (fun a => ?_) (fun c => ?_) k
        · simp only [Fin.addCases_left]
          refine Fin.addCases (fun b => ?_) (fun d => ?_) a <;> simp
        · simp
      map_smul' := fun c q => funext fun i => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        generalize Fin.cast hdim.symm i = k
        refine Fin.addCases (fun a => ?_) (fun d => ?_) k
        · simp only [Fin.addCases_left]
          refine Fin.addCases (fun b => ?_) (fun e => ?_) a <;> simp
        · simp
      invFun := fun f =>
        ((fun b : Fin (r - 1) => f (Fin.cast hdim (Fin.castAdd (n - r - 1) (Fin.castAdd 1 b))),
          f (Fin.cast hdim (Fin.castAdd (n - r - 1) (Fin.natAdd (r - 1) 0)))),
         fun c : Fin (n - r - 1) => f (Fin.cast hdim (Fin.natAdd ((r - 1) + 1) c)))
      left_inv := fun ⟨⟨u, d⟩, v⟩ => by
        refine Prod.ext (Prod.ext (funext fun b => ?_) ?_) (funext fun c => ?_)
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_left, Fin.addCases_right]
        · simp [Fin.addCases_right]
      right_inv := fun f => funext fun i => by
        dsimp only
        generalize hk : Fin.cast hdim.symm i = k
        have hik : i = Fin.cast hdim k := Fin.ext (by rw [← hk]; rfl)
        subst hik
        refine Fin.addCases (fun a => ?_) (fun c => ?_) k
        · simp only [Fin.addCases_left]
          refine Fin.addCases (fun b => ?_) (fun d => ?_) a
          · simp only [Fin.addCases_left]
          · have hd : d = 0 := Subsingleton.elim d 0
            subst hd
            simp only [Fin.addCases_right]
        · simp only [Fin.addCases_right] }
  let eFinN : (Fin n → D) ≃ₗ[D] (Fin ((n - 1) + 1) → D) :=
    LinearEquiv.funCongrLeft D D (finCongr hdim2)
  let eCancel : ((Fin (n - 1) → D) × FracMod (Aprod * H)) ≃ₗ[D] (Fin ((n - 1) + 1) → D) :=
    let eMid : (Fin n → D) ≃ₗ[D]
        (((Fin (r - 1) → D) × FracMod Aprod) × (FracMod H × (Fin (n - r - 1) → D))) :=
      eSplit.trans ((eM.trans Φ).prodCongr (LinearEquiv.refl D P))
    let eRearr : (((Fin (r - 1) → D) × FracMod Aprod) × (FracMod H × (Fin (n - r - 1) → D))) ≃ₗ[D]
        ((Fin (n - 1) → D) × FracMod (Aprod * H)) :=
      { toFun := fun q =>
          let p := eAH (q.1.2, q.2.1)
          (eFinMerge ((q.1.1, p.1), q.2.2), p.2)
        map_add' := fun q₁ q₂ => by
          refine Prod.ext ?_ ?_
          · change eFinMerge (((q₁.1.1 + q₂.1.1), (eAH (q₁.1.2 + q₂.1.2, q₁.2.1 + q₂.2.1)).1), q₁.2.2 + q₂.2.2) =
              eFinMerge ((q₁.1.1, (eAH (q₁.1.2, q₁.2.1)).1), q₁.2.2) +
              eFinMerge ((q₂.1.1, (eAH (q₂.1.2, q₂.2.1)).1), q₂.2.2)
            rw [← map_add eFinMerge]
            congr 1
            refine Prod.ext (Prod.ext rfl ?_) rfl
            exact congrArg Prod.fst (map_add eAH (q₁.1.2, q₁.2.1) (q₂.1.2, q₂.2.1))
          · change (eAH ((q₁.1.2, q₁.2.1) + (q₂.1.2, q₂.2.1))).2 = (eAH (q₁.1.2, q₁.2.1)).2 + (eAH (q₂.1.2, q₂.2.1)).2
            exact congrArg Prod.snd (map_add eAH (q₁.1.2, q₁.2.1) (q₂.1.2, q₂.2.1))
        map_smul' := fun c q => by
          refine Prod.ext ?_ ?_
          · change eFinMerge ((c • q.1.1, (eAH (c • q.1.2, c • q.2.1)).1), c • q.2.2) =
              c • eFinMerge ((q.1.1, (eAH (q.1.2, q.2.1)).1), q.2.2)
            rw [← map_smul eFinMerge]
            congr 1
            refine Prod.ext (Prod.ext rfl ?_) rfl
            exact congrArg Prod.fst (map_smul eAH c (q.1.2, q.2.1))
          · change (eAH (c • (q.1.2, q.2.1))).2 = c • (eAH (q.1.2, q.2.1)).2
            exact congrArg Prod.snd (map_smul eAH c (q.1.2, q.2.1))
        invFun := fun q =>
          let w := eFinMerge.symm q.1
          let p := eAH.symm (w.1.2, q.2)
          ((w.1.1, p.1), (p.2, w.2))
        left_inv := fun ⟨⟨u, a⟩, ⟨h, v⟩⟩ => by
          simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply]
        right_inv := fun ⟨f, y⟩ => by
          simp only [Prod.mk.eta, LinearEquiv.apply_symm_apply] }
    (eMid.trans eRearr).symm.trans eFinN
  have hPrinc : IsPrincipalFractional (Aprod * H) :=
    steinitz_cancel_det (n - 1) (Aprod * H) (mul_ne_zero hAprod hH) ⟨eCancel⟩
  rcases principalEquiv (Aprod * H) hPrinc with ⟨u, hu, huEq⟩
  have hAprod_eq : FractionalIdeal.spanSingleton (nonZeroDivisors D) u⁻¹ * Aprod = H⁻¹ := by
    have h1 : Aprod = FractionalIdeal.spanSingleton (nonZeroDivisors D) u * H⁻¹ := by
      have := congrArg (fun X => X * H⁻¹) huEq
      rw [mul_assoc, mul_inv_cancel₀ hH, mul_one] at this
      exact this
    rw [h1, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hu,
      FractionalIdeal.spanSingleton_one, one_mul]
  let eInv : FracMod Aprod ≃ₗ[D] FracMod (H⁻¹) :=
    (scaleEquiv u⁻¹ (inv_ne_zero hu) Aprod).trans (eqFracEquiv hAprod_eq)
  have heInv_map : (idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) Aprod).map eInv.toLinearMap =
      idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) (H⁻¹) := by
    dsimp only [eInv]
    rw [LinearEquiv.coe_trans, Submodule.map_comp]
    rw [scaleEquiv_map_idealScaled, eqFracEquiv_map_idealScaled]
  let Ψ : (Fin n → D) ≃ₗ[D]
      ((Fin (r - 1) → D) × FracMod (H⁻¹) × FracMod H × (Fin (n - r - 1) → D)) :=
    (eSplit.trans ((eM.trans (Φ.trans ((LinearEquiv.refl D _).prodCongr eInv))).prodCongr
      (LinearEquiv.refl D P))).trans
      (LinearEquiv.prodAssoc D (Fin (r - 1) → D) (FracMod (H⁻¹)) P)
  refine ⟨Ψ, ?_⟩
  ext ⟨uVec, hInv, hEl, vVec⟩
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxEq⟩
    have hsp : eSplit x ∈ (M.comap M_sat.subtype).prod (⊥ : Submodule D P) := by
      rw [← heSplit_M]
      exact ⟨x, hx, rfl⟩
    have hM1 : (eSplit x).1 ∈ M.comap M_sat.subtype := hsp.1
    have hP0 : (eSplit x).2 = 0 := (Submodule.mem_bot D).mp hsp.2
    have hΦmem : Φ (eM (eSplit x).1) ∈
        (Submodule.pi Set.univ (fun i : Fin (r - 1) =>
          L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le r 1)⟩)).prod
          (idealScaled (L ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) Aprod) := by
      rw [← hΦ]
      refine ⟨eM (eSplit x).1, ?_, rfl⟩
      rw [← heM_map]
      exact ⟨(eSplit x).1, hM1, rfl⟩
    have h1 : (Φ (eM (eSplit x).1)).1 = uVec := congrArg Prod.fst hxEq
    have h2 : eInv (Φ (eM (eSplit x).1)).2 = hInv := congrArg (fun p => p.2.1) hxEq
    have h3 : (eSplit x).2 = (hEl, vVec) := congrArg (fun p => p.2.2) hxEq
    rw [hP0] at h3
    refine ⟨h1 ▸ hΦmem.1, ?_, ?_, ?_⟩
    · rw [← h2, ← heInv_map]
      exact ⟨_, hΦmem.2, rfl⟩
    · exact (Submodule.mem_bot D).mpr (congrArg Prod.fst h3).symm
    · exact (Submodule.mem_bot D).mpr (congrArg Prod.snd h3).symm
  · rintro ⟨huVec, hhInv, hhEl, hvVec⟩
    have hhEl0 : hEl = 0 := (Submodule.mem_bot D).mp hhEl
    have hvVec0 : vVec = 0 := (Submodule.mem_bot D).mp hvVec
    subst hhEl0
    subst hvVec0
    rw [← heInv_map] at hhInv
    rcases hhInv with ⟨aVal, haVal, haEq⟩
    have hΦin : (uVec, aVal) ∈ (Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))).map Φ.toLinearMap := by
      rw [hΦ]
      exact ⟨huVec, haVal⟩
    rcases hΦin with ⟨f, hf, hfEq⟩
    rw [← heM_map] at hf
    rcases hf with ⟨mSat, hmSat, hmEq⟩
    have hspIn : (mSat, (0 : P)) ∈ M.map eSplit.toLinearMap := by
      rw [heSplit_M]
      exact ⟨hmSat, (Submodule.mem_bot D).mpr rfl⟩
    rcases hspIn with ⟨x, hxM, hxEq⟩
    refine ⟨x, hxM, ?_⟩
    change ((Φ (eM (eSplit x).1)).1, (eInv (Φ (eM (eSplit x).1)).2, (eSplit x).2)) =
      (uVec, (hInv, (0, 0)))
    have hxEq' : eSplit x = (mSat, (0 : P)) := hxEq
    have hmEq' : eM mSat = f := hmEq
    have hfEq' : Φ f = (uVec, aVal) := hfEq
    have haEq' : eInv aVal = hInv := haEq
    rw [hxEq']
    change ((Φ (eM mSat)).1, (eInv (Φ (eM mSat)).2, (0 : P))) = (uVec, (hInv, (0, 0)))
    rw [hmEq', hfEq', haEq']
    rfl

private lemma levy_from_ordinary_eq {D K : Type} [CommRing D] [IsDedekindDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (n : ℕ) (hn : 1 ≤ n)
    (M : Submodule D (Fin n → D))
    (A : Fin n → FractionalIdeal (nonZeroDivisors D) K) (L : Fin n → Ideal D)
    (hA : ∀ i, A i ≠ 0) (hL : ∀ i, L i ≠ 0) (hmono : ∀ i j : Fin n, i ≤ j → L j ≤ L i)
    (he : ∃ e : (Fin n → D) ≃ₗ[D] (∀ i : Fin n, FracMod (A i)),
      M.map e.toLinearMap = Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))) :
    ∃ Ψ : (Fin n → D) ≃ₗ[D] (Fin n → D),
      M.map Ψ.toLinearMap = Submodule.pi Set.univ L := by
  rcases he with ⟨e, he_map⟩
  rcases steinitz_sweep_pi n hn A L hA hL hmono with ⟨Φ, hΦ⟩
  let Aprod : FractionalIdeal (nonZeroDivisors D) K := ∏ i : Fin n, A i
  have hAprod : Aprod ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hA i)
  have hdim : (n - 1) + 1 = n := by omega
  let eFinN : (Fin n → D) ≃ₗ[D] (Fin ((n - 1) + 1) → D) :=
    LinearEquiv.funCongrLeft D D (finCongr hdim)
  have hPrinc : IsPrincipalFractional Aprod :=
    steinitz_cancel_det (n - 1) Aprod hAprod ⟨(e.trans Φ).symm.trans eFinN⟩
  rcases principalEquiv Aprod hPrinc with ⟨u, hu, huEq⟩
  have hAprod_eq : FractionalIdeal.spanSingleton (nonZeroDivisors D) u⁻¹ * Aprod = 1 := by
    rw [huEq, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hu,
      FractionalIdeal.spanSingleton_one]
  let eD : FracMod Aprod ≃ₗ[D] D :=
    ((scaleEquiv u⁻¹ (inv_ne_zero hu) Aprod).trans (eqFracEquiv hAprod_eq)).trans oneEquiv.symm
  have heD_map : (idealScaled (L ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) Aprod).map eD.toLinearMap =
      L ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
    have h1 := oneEquiv_map_ideal (K := K) (L ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    have h2 : (idealScaled (L ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
        (1 : FractionalIdeal (nonZeroDivisors D) K)).map
        (oneEquiv (D := D) (K := K)).symm.toLinearMap =
        L ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
      rw [← h1, ← Submodule.map_comp]
      simp
    dsimp only [eD]
    rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_comp]
    rw [scaleEquiv_map_idealScaled, eqFracEquiv_map_idealScaled, h2]
  let eSnoc : ((Fin (n - 1) → D) × D) ≃ₗ[D] (Fin n → D) :=
    { toFun := fun p i =>
        Fin.lastCases p.2 p.1 (Fin.cast hdim.symm i)
      map_add' := fun p q => funext fun i => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        generalize Fin.cast hdim.symm i = k
        refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
      map_smul' := fun c p => funext fun i => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        generalize Fin.cast hdim.symm i = k
        refine Fin.lastCases ?_ (fun j => ?_) k <;> simp
      invFun := fun f =>
        (fun j : Fin (n - 1) => f ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩,
         f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
      left_inv := fun ⟨uVec, d⟩ => Prod.ext (funext fun j => by
        change Fin.lastCases d uVec (Fin.cast hdim.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩) = uVec j
        have hcast : Fin.cast hdim.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ = j.castSucc :=
          Fin.ext rfl
        rw [hcast, Fin.lastCases_castSucc]) (by
        change Fin.lastCases d uVec (Fin.cast hdim.symm ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) = d
        have hcast : Fin.cast hdim.symm ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = Fin.last (n - 1) :=
          Fin.ext rfl
        rw [hcast, Fin.lastCases_last])
      right_inv := fun f => funext fun i => by
        dsimp only
        generalize hk : Fin.cast hdim.symm i = k
        have hik : i = Fin.cast hdim k := Fin.ext (by rw [← hk]; rfl)
        subst hik
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [Fin.lastCases_last]
          congr 1
        · rw [Fin.lastCases_castSucc]
          congr 1 }
  let Ψ : (Fin n → D) ≃ₗ[D] (Fin n → D) :=
    (e.trans (Φ.trans ((LinearEquiv.refl D _).prodCongr eD))).trans eSnoc
  refine ⟨Ψ, ?_⟩
  ext g
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxg⟩
    have hΦmem : Φ (e x) ∈
        (Submodule.pi Set.univ (fun i : Fin (n - 1) =>
          L ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩)).prod
          (idealScaled (L ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) Aprod) := by
      rw [← hΦ]
      refine ⟨e x, ?_, rfl⟩
      rw [← he_map]
      exact ⟨x, hx, rfl⟩
    intro i _
    rw [← hxg]
    change eSnoc ((Φ (e x)).1, eD (Φ (e x)).2) i ∈ L i
    dsimp only [eSnoc, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    generalize hhi : Fin.cast hdim.symm i = hi
    have hi_val : i = Fin.cast hdim hi := Fin.ext (by rw [← hhi]; rfl)
    rw [hi_val]
    refine Fin.lastCases ?_ (fun j => ?_) hi
    · rw [Fin.lastCases_last]
      have hlast : Fin.cast hdim (Fin.last (n - 1)) = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
        Fin.ext rfl
      rw [hlast, ← heD_map]
      exact ⟨_, hΦmem.2, rfl⟩
    · rw [Fin.lastCases_castSucc]
      have hcast : Fin.cast hdim j.castSucc = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ :=
        Fin.ext rfl
      rw [hcast]
      exact hΦmem.1 j trivial
  · intro hg
    have hLast : g ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ∈
        (idealScaled (L ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) Aprod).map eD.toLinearMap := by
      rw [heD_map]
      exact hg ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ trivial
    rcases hLast with ⟨aVal, haVal, haEq⟩
    have hΦin : ((fun j : Fin (n - 1) => g ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩), aVal) ∈
        (Submodule.pi Set.univ (fun i => idealScaled (L i) (A i))).map Φ.toLinearMap := by
      rw [hΦ]
      exact ⟨fun j _ => hg ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ trivial, haVal⟩
    rcases hΦin with ⟨f, hf, hfEq⟩
    rw [← he_map] at hf
    rcases hf with ⟨x, hxM, hxEq⟩
    refine ⟨x, hxM, ?_⟩
    change eSnoc ((Φ (e x)).1, eD (Φ (e x)).2) = g
    have hxEq' : e x = f := hxEq
    have hfEq' : Φ f = ((fun j : Fin (n - 1) => g ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩), aVal) := hfEq
    have haEq' : eD aVal = g ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := haEq
    rw [hxEq', hfEq', haEq']
    exact eSnoc.apply_symm_apply g

/-! ## Part 5: Explicit Non-PID Witness in `ℤ[√-5]` -/

private structure ZSqrtNeg5 where
  re : ℤ
  im : ℤ
  deriving DecidableEq

private lemma ZSqrtNeg5.ext {x y : ZSqrtNeg5} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance : Zero ZSqrtNeg5 := ⟨⟨0, 0⟩⟩
private instance : One ZSqrtNeg5 := ⟨⟨1, 0⟩⟩
private instance : Add ZSqrtNeg5 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg ZSqrtNeg5 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Mul ZSqrtNeg5 := ⟨fun x y => ⟨x.re * y.re - 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

private instance : CommRing ZSqrtNeg5 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := ZSqrtNeg5.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := ZSqrtNeg5.ext (zero_add a.re) (zero_add a.im)
  add_zero a := ZSqrtNeg5.ext (add_zero a.re) (add_zero a.im)
  add_comm a b := ZSqrtNeg5.ext (add_comm a.re b.re) (add_comm a.im b.im)
  neg_add_cancel a := ZSqrtNeg5.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  mul_assoc a b c := ZSqrtNeg5.ext
    (show (a.re * b.re - 5 * a.im * b.im) * c.re - 5 * (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - 5 * b.im * c.im) - 5 * a.im * (b.re * c.im + b.im * c.re) by ring)
    (show (a.re * b.re - 5 * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - 5 * b.im * c.im) by ring)
  one_mul a := ZSqrtNeg5.ext
    (show 1 * a.re - 5 * 0 * a.im = a.re by ring)
    (show 1 * a.im + 0 * a.re = a.im by ring)
  mul_one a := ZSqrtNeg5.ext
    (show a.re * 1 - 5 * a.im * 0 = a.re by ring)
    (show a.re * 0 + a.im * 1 = a.im by ring)
  left_distrib a b c := ZSqrtNeg5.ext
    (show a.re * (b.re + c.re) - 5 * a.im * (b.im + c.im) =
      (a.re * b.re - 5 * a.im * b.im) + (a.re * c.re - 5 * a.im * c.im) by ring)
    (show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) by ring)
  right_distrib a b c := ZSqrtNeg5.ext
    (show (a.re + b.re) * c.re - 5 * (a.im + b.im) * c.im =
      (a.re * c.re - 5 * a.im * c.im) + (b.re * c.re - 5 * b.im * c.im) by ring)
    (show (a.re + b.re) * c.im + (a.im + b.im) * c.re =
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re) by ring)
  zero_mul a := ZSqrtNeg5.ext
    (show 0 * a.re - 5 * 0 * a.im = 0 by ring)
    (show 0 * a.im + 0 * a.re = 0 by ring)
  mul_zero a := ZSqrtNeg5.ext
    (show a.re * 0 - 5 * a.im * 0 = 0 by ring)
    (show a.re * 0 + a.im * 0 = 0 by ring)
  mul_comm a b := ZSqrtNeg5.ext
    (show a.re * b.re - 5 * a.im * b.im = b.re * a.re - 5 * b.im * a.im by ring)
    (show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re by ring)

private def zNorm (x : ZSqrtNeg5) : ℤ := x.re * x.re + 5 * x.im * x.im

private lemma zNorm_mul (x y : ZSqrtNeg5) : zNorm (x * y) = zNorm x * zNorm y := by
  show (x.re * y.re - 5 * x.im * y.im) * (x.re * y.re - 5 * x.im * y.im) +
      5 * (x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re) =
      (x.re * x.re + 5 * x.im * x.im) * (y.re * y.re + 5 * y.im * y.im)
  ring

private lemma zNorm_eq_zero_iff (x : ZSqrtNeg5) : zNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x.re * x.re ≥ 0 := mul_self_nonneg x.re
    have h2 : x.im * x.im ≥ 0 := mul_self_nonneg x.im
    have hsum : x.re * x.re + 5 * (x.im * x.im) = 0 := by
      dsimp only [zNorm] at h
      rw [mul_assoc] at h; exact h
    have hre2 : x.re * x.re = 0 := by omega
    have him2 : x.im * x.im = 0 := by omega
    exact ZSqrtNeg5.ext (mul_self_eq_zero.mp hre2) (mul_self_eq_zero.mp him2)
  · rintro rfl
    rfl

private instance : Nontrivial ZSqrtNeg5 :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg ZSqrtNeg5.re h)⟩⟩

private instance : NoZeroDivisors ZSqrtNeg5 where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hnorm : zNorm a * zNorm b = 0 := by rw [← zNorm_mul, h]; rfl
    rcases mul_eq_zero.mp hnorm with ha | hb
    · exact Or.inl ((zNorm_eq_zero_iff a).mp ha)
    · exact Or.inr ((zNorm_eq_zero_iff b).mp hb)

private instance : IsDomain ZSqrtNeg5 := NoZeroDivisors.to_isDomain ZSqrtNeg5

private lemma witness_non_pid :
    ∃ (D K : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Field K)
      (_ : Algebra D K) (_ : IsFractionRing D K)
      (H : FractionalIdeal (nonZeroDivisors D) K) (L₁ L₂ : Ideal D)
      (M : Submodule D (Fin 3 → D)),
      H ≠ 0 ∧ ¬ IsPrincipalFractional H ∧ H⁻¹ * H = 1 ∧
      L₂ ≠ 0 ∧ L₂ ≤ L₁ ∧ L₁ ≠ ⊤ ∧
      Nonempty ((FracMod (H⁻¹) × FracMod H) ≃ₗ[D] (D × D)) ∧
      ∃ Ψ : (Fin 3 → D) ≃ₗ[D] (D × FracMod (H⁻¹) × FracMod H),
        M.map Ψ.toLinearMap =
          Submodule.prod L₁ ((idealScaled L₂ (H⁻¹)).prod (⊥ : Submodule D (FracMod H))) := by
  let D := ZSqrtNeg5
  let K := FractionRing D
  let two : D := ⟨2, 0⟩
  let four : D := ⟨4, 0⟩
  let w : D := ⟨1, 1⟩
  let wbar : D := ⟨1, -1⟩
  have htwo_ne : two ≠ 0 := fun h => by
    have := congrArg ZSqrtNeg5.re h
    exact absurd this (by decide)
  have htwoK : algebraMap D K two ≠ 0 :=
    (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr htwo_ne
  let Hideal : Ideal D := Ideal.span ({two, w} : Set D)
  let H : FractionalIdeal (nonZeroDivisors D) K := (Hideal : FractionalIdeal (nonZeroDivisors D) K)
  have htwo_in : two ∈ Hideal := Ideal.subset_span (Set.mem_insert _ _)
  have hw_in : w ∈ Hideal := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hwbar_in : wbar ∈ Hideal := by
    have h : wbar = two - w := rfl
    rw [h]
    exact Hideal.sub_mem htwo_in hw_in
  have hH_ne : H ≠ 0 := by
    intro h0
    have hm : algebraMap D K two ∈ (0 : FractionalIdeal (nonZeroDivisors D) K) :=
      h0 ▸ Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨two, htwo_in, rfl⟩
    exact htwoK (Iff.mp (FractionalIdeal.mem_zero_iff (nonZeroDivisors D)) hm)
  have hparity : ∀ z : D, z ∈ Hideal → Even (z.re - z.im) := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · intro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
      refine ⟨kx + ky, ?_⟩
      change (x.re + y.re) - (x.im + y.im) = (kx + ky) + (kx + ky)
      omega
    · intro r x _ ⟨kx, hkx⟩
      refine ⟨r.re * kx - 3 * r.im * x.im - r.im * kx, ?_⟩
      change (r.re * x.re - 5 * r.im * x.im) - (r.re * x.im + r.im * x.re) = _
      have hkx2 : x.re = x.im + 2 * kx := by omega
      rw [hkx2]; ring
  have hnot_princ : ¬ IsPrincipalFractional H := by
    rintro ⟨u, hu, hiff⟩
    have hu_in_H : u ∈ H := (hiff u).mpr ⟨1, by simp⟩
    rcases Iff.mp (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) hu_in_H with ⟨α, hαH, hαu⟩
    have h2_mem : algebraMap D K two ∈ H := Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨two, htwo_in, rfl⟩
    have hw_mem : algebraMap D K w ∈ H := Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨w, hw_in, rfl⟩
    rcases (hiff _).mp h2_mem with ⟨d₁, hd₁⟩
    rcases (hiff _).mp hw_mem with ⟨d₂, hd₂⟩
    rw [← hαu, ← map_mul] at hd₁ hd₂
    have h1 : d₁ * α = two := IsFractionRing.injective D K hd₁
    have h2 : d₂ * α = w := IsFractionRing.injective D K hd₂
    have hn1 : zNorm d₁ * zNorm α = 4 := by
      have := congrArg zNorm h1
      rw [zNorm_mul] at this
      exact this
    have hn2 : zNorm d₂ * zNorm α = 6 := by
      have := congrArg zNorm h2
      rw [zNorm_mul] at this
      exact this
    have hα_re2 : α.re * α.re ≥ 0 := mul_self_nonneg α.re
    have hα_im2 : α.im * α.im ≥ 0 := mul_self_nonneg α.im
    have hα_pos : zNorm α ≥ 0 := by
      change α.re * α.re + 5 * α.im * α.im ≥ 0
      rw [mul_assoc]
      omega
    have hα_ne0 : zNorm α ≠ 0 := by
      intro h0
      have hα0 : α = 0 := (zNorm_eq_zero_iff α).mp h0
      rw [hα0, map_zero] at hαu
      exact hu hαu.symm
    have hdiv2 : zNorm α ∣ 2 := by
      refine ⟨zNorm d₂ - zNorm d₁, ?_⟩
      calc
        (2 : ℤ) = 6 - 4 := rfl
        _ = zNorm d₂ * zNorm α - zNorm d₁ * zNorm α := by rw [hn2, hn1]
        _ = zNorm α * (zNorm d₂ - zNorm d₁) := by ring
    have hle2 : zNorm α ≤ 2 := Int.le_of_dvd (by decide) hdiv2
    have hne2 : zNorm α ≠ 2 := by
      intro h2eq
      have hsum : α.re * α.re + 5 * (α.im * α.im) = 2 := by
        change α.re * α.re + 5 * α.im * α.im = 2 at h2eq
        rw [mul_assoc] at h2eq
        exact h2eq
      have him2 : α.im * α.im = 0 := by omega
      have hre2 : α.re * α.re = 2 := by omega
      have hge2 : α.re ≥ 2 → α.re * α.re ≥ 4 := fun h => by
        have := Int.mul_le_mul h h (by decide) (by omega)
        omega
      have hle_m2 : α.re ≤ -2 → α.re * α.re ≥ 4 := fun h => by
        have hpos : -α.re ≥ 2 := by omega
        have := Int.mul_le_mul hpos hpos (by decide) (by omega)
        have hsq : (-α.re) * (-α.re) = α.re * α.re := by ring
        omega
      have hrange : -1 ≤ α.re ∧ α.re ≤ 1 := by omega
      have : α.re = -1 ∨ α.re = 0 ∨ α.re = 1 := by omega
      rcases this with hr | hr | hr <;> rw [hr] at hre2 <;> omega
    have hnorm1 : zNorm α = 1 := by omega
    have hsum1 : α.re * α.re + 5 * (α.im * α.im) = 1 := by
      change α.re * α.re + 5 * α.im * α.im = 1 at hnorm1
      rw [mul_assoc] at hnorm1
      exact hnorm1
    have him0 : α.im = 0 := mul_self_eq_zero.mp (by omega : α.im * α.im = 0)
    have hre_sq : α.re * α.re = 1 := by omega
    rcases hparity α hαH with ⟨k, hk⟩
    rw [him0, sub_zero] at hk
    have hk2 : α.re = 2 * k := by omega
    rw [hk2] at hre_sq
    have h4 : 4 * (k * k) = 1 := by
      calc
        4 * (k * k) = 2 * k * (2 * k) := by ring
        _ = 1 := hre_sq
    omega
  -- Show H * H = spanSingleton (algebraMap D K two)
  have hH_sq : H * H = FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K two) := by
    have hHideal_sq : Hideal * Hideal = Ideal.span ({two} : Set D) := by
      apply le_antisymm
      · rw [Ideal.mul_le]
        intro x hx y hy
        have hdiv : ∀ z : D, z ∈ Hideal → ∀ t : D, t ∈ Hideal → ∃ q : D, z * t = two * q := by
          intro z hz t ht
          rcases hparity z hz with ⟨kz, hkz⟩
          rcases hparity t ht with ⟨kt, hkt⟩
          have hzre : z.re = z.im + 2 * kz := by omega
          have htre : t.re = t.im + 2 * kt := by omega
          refine ⟨⟨kz * t.im + kt * z.im + 2 * kz * kt - 2 * z.im * t.im,
            z.im * t.im + kz * t.im + kt * z.im⟩, ZSqrtNeg5.ext ?_ ?_⟩
          · change z.re * t.re - 5 * z.im * t.im = 2 * _ - 5 * 0 * _
            rw [hzre, htre]; ring
          · change z.re * t.im + z.im * t.re = 2 * _ + 0 * _
            rw [hzre, htre]; ring
        rcases hdiv x hx y hy with ⟨q, hq⟩
        rw [Ideal.mem_span_singleton]
        exact ⟨q, hq⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        have hcomb : two = ⟨-1, 0⟩ * (two * two) + ⟨1, 0⟩ * (w * wbar) :=
          rfl
        rw [hcomb]
        exact (Hideal * Hideal).add_mem
          ((Hideal * Hideal).mul_mem_left _ (Ideal.mul_mem_mul htwo_in htwo_in))
          ((Hideal * Hideal).mul_mem_left _ (Ideal.mul_mem_mul hw_in hwbar_in))
    rw [← FractionalIdeal.coeIdeal_mul, hHideal_sq, FractionalIdeal.coeIdeal_span_singleton]
  let HinvExplicit : FractionalIdeal (nonZeroDivisors D) K :=
    FractionalIdeal.spanSingleton (nonZeroDivisors D) (algebraMap D K two)⁻¹ * H
  have hHinv_mul : HinvExplicit * H = 1 := by
    dsimp only [HinvExplicit]
    rw [mul_assoc, hH_sq, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ htwoK,
      FractionalIdeal.spanSingleton_one]
  have hHinv_eq : H⁻¹ = HinvExplicit := by
    have hle1 : HinvExplicit ≤ H⁻¹ := by
      change HinvExplicit ≤ 1 / H
      rw [FractionalIdeal.le_div_iff_mul_le hH_ne, hHinv_mul]
    have hHinv_le1 : H⁻¹ * H ≤ 1 := by
      have hdiv : (1 / H) * H ≤ 1 := (FractionalIdeal.le_div_iff_mul_le hH_ne).mp le_rfl
      exact hdiv
    have hle2 : H⁻¹ ≤ HinvExplicit := by
      calc
        H⁻¹ = H⁻¹ * 1 := (mul_one _).symm
        _ = H⁻¹ * (H * HinvExplicit) := by rw [mul_comm H HinvExplicit, hHinv_mul]
        _ = (H⁻¹ * H) * HinvExplicit := (mul_assoc _ _ _).symm
        _ ≤ 1 * HinvExplicit := frac_mul_le_mul hHinv_le1 le_rfl
        _ = HinvExplicit := one_mul _
    exact le_antisymm hle2 hle1
  have hHinvH : H⁻¹ * H = 1 := by rw [hHinv_eq, hHinv_mul]
  -- Explicit D-linear isomorphism H⁻¹ × H ≃ₗ[D] D × D via [[1+√-5, 1], [2, (1-√-5)/2]]
  let aK : K := algebraMap D K w
  let cK : K := algebraMap D K two
  let dK : K := (algebraMap D K two)⁻¹ * algebraMap D K wbar
  have ha_mem : aK ∈ H := Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨w, hw_in, rfl⟩
  have hc_mem : cK ∈ H := Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨two, htwo_in, rfl⟩
  have hd_mem : dK ∈ H⁻¹ := by
    rw [hHinv_eq]
    exact FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors D) (algebraMap D K two)⁻¹)
      (Iff.mpr (FractionalIdeal.mem_coeIdeal (nonZeroDivisors D)) ⟨wbar, hwbar_in, rfl⟩)
  have h1_in_Hinv : (1 : K) ∈ H⁻¹ := by
    rw [hHinv_eq]
    have h1 : (algebraMap D K two)⁻¹ * algebraMap D K two = 1 := inv_mul_cancel₀ htwoK
    rw [← h1]
    exact FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors D) (algebraMap D K two)⁻¹)
      hc_mem
  have hdet1 : aK * dK - cK = 1 := by
    have hwwbar : w * wbar = ⟨6, 0⟩ :=
      rfl
    have hthree : (⟨6, 0⟩ : D) = ⟨3, 0⟩ * two :=
      rfl
    have hdiff : (⟨3, 0⟩ : D) - two = 1 :=
      rfl
    dsimp only [aK, cK, dK]
    calc
      algebraMap D K w * ((algebraMap D K two)⁻¹ * algebraMap D K wbar) - algebraMap D K two
          = (algebraMap D K two)⁻¹ * algebraMap D K (w * wbar) - algebraMap D K two := by
            rw [map_mul]; ring
      _ = (algebraMap D K two)⁻¹ * (algebraMap D K ⟨3, 0⟩ * algebraMap D K two) - algebraMap D K two := by
            rw [hwwbar, hthree, map_mul]
      _ = algebraMap D K ⟨3, 0⟩ - algebraMap D K two := by
            rw [mul_left_comm, inv_mul_cancel₀ htwoK, mul_one]
      _ = algebraMap D K 1 := by rw [← map_sub, hdiff]
      _ = 1 := map_one _
  have hH_le1 : H ≤ 1 := FractionalIdeal.coeIdeal_le_one
  have hu_mem : ∀ (x₁ : FracMod (H⁻¹)) (x₂ : FracMod H),
      aK * x₁.1 + x₂.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := by
    intro x₁ x₂
    have h1 : aK * x₁.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := by
      rw [mul_comm]
      have hm := FractionalIdeal.mul_mem_mul x₁.2 ha_mem
      rwa [hHinvH] at hm
    exact Submodule.add_mem _ h1 (hH_le1 x₂.2)
  have hv_mem : ∀ (x₁ : FracMod (H⁻¹)) (x₂ : FracMod H),
      cK * x₁.1 + dK * x₂.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := by
    intro x₁ x₂
    have h1 : cK * x₁.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := by
      rw [mul_comm]
      have hm := FractionalIdeal.mul_mem_mul x₁.2 hc_mem
      rwa [hHinvH] at hm
    have h2 : dK * x₂.1 ∈ (1 : FractionalIdeal (nonZeroDivisors D) K) := by
      have hm := FractionalIdeal.mul_mem_mul hd_mem x₂.2
      rwa [hHinvH] at hm
    exact Submodule.add_mem _ h1 h2
  have hx1_mem : ∀ u v : D, dK * algebraMap D K u - algebraMap D K v ∈ H⁻¹ := by
    intro u v
    have h1 : dK * algebraMap D K u ∈ H⁻¹ := by
      have hm := FractionalIdeal.mul_mem_mul hd_mem
        (Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨u, rfl⟩ : algebraMap D K u ∈ (1 : FractionalIdeal (nonZeroDivisors D) K))
      rwa [mul_one] at hm
    have h2 : algebraMap D K v ∈ H⁻¹ := by
      have hm := FractionalIdeal.mul_mem_mul h1_in_Hinv
        (Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨v, rfl⟩ : algebraMap D K v ∈ (1 : FractionalIdeal (nonZeroDivisors D) K))
      rwa [one_mul, mul_one] at hm
    exact Submodule.sub_mem _ h1 h2
  have hx2_mem : ∀ u v : D, -(cK * algebraMap D K u) + aK * algebraMap D K v ∈ H := by
    intro u v
    have h1 : cK * algebraMap D K u ∈ H := by
      have hm := FractionalIdeal.mul_mem_mul hc_mem
        (Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨u, rfl⟩ : algebraMap D K u ∈ (1 : FractionalIdeal (nonZeroDivisors D) K))
      rwa [mul_one] at hm
    have h2 : aK * algebraMap D K v ∈ H := by
      have hm := FractionalIdeal.mul_mem_mul ha_mem
        (Iff.mpr (FractionalIdeal.mem_one_iff (nonZeroDivisors D)) ⟨v, rfl⟩ : algebraMap D K v ∈ (1 : FractionalIdeal (nonZeroDivisors D) K))
      rwa [mul_one] at hm
    exact Submodule.add_mem _ (Submodule.neg_mem _ h1) h2
  let ePair : (FracMod (H⁻¹) × FracMod H) ≃ₗ[D] (D × D) :=
    { toFun := fun p =>
        (oneEquiv.symm ⟨aK * p.1.1 + p.2.1, hu_mem p.1 p.2⟩,
         oneEquiv.symm ⟨cK * p.1.1 + dK * p.2.1, hv_mem p.1 p.2⟩)
      map_add' := fun p q => by
        refine Prod.ext (IsFractionRing.injective D K ?_) (IsFractionRing.injective D K ?_)
        · change algebraMap D K (oneEquiv.symm _) = algebraMap D K (oneEquiv.symm _ + oneEquiv.symm _)
          rw [map_add, oneEquiv_symm_val, oneEquiv_symm_val, oneEquiv_symm_val]
          change aK * (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (aK * p.1.1 + p.2.1) + (aK * q.1.1 + q.2.1)
          ring
        · change algebraMap D K (oneEquiv.symm _) = algebraMap D K (oneEquiv.symm _ + oneEquiv.symm _)
          rw [map_add, oneEquiv_symm_val, oneEquiv_symm_val, oneEquiv_symm_val]
          change cK * (p.1.1 + q.1.1) + dK * (p.2.1 + q.2.1) = (cK * p.1.1 + dK * p.2.1) + (cK * q.1.1 + dK * q.2.1)
          ring
      map_smul' := fun r p => by
        refine Prod.ext (IsFractionRing.injective D K ?_) (IsFractionRing.injective D K ?_)
        · change algebraMap D K (oneEquiv.symm _) = algebraMap D K (r * oneEquiv.symm _)
          rw [map_mul, oneEquiv_symm_val, oneEquiv_symm_val]
          change aK * (r • p.1.1) + r • p.2.1 = algebraMap D K r * (aK * p.1.1 + p.2.1)
          rw [Algebra.smul_def, Algebra.smul_def]; ring
        · change algebraMap D K (oneEquiv.symm _) = algebraMap D K (r * oneEquiv.symm _)
          rw [map_mul, oneEquiv_symm_val, oneEquiv_symm_val]
          change cK * (r • p.1.1) + dK * (r • p.2.1) = algebraMap D K r * (cK * p.1.1 + dK * p.2.1)
          rw [Algebra.smul_def, Algebra.smul_def]; ring
      invFun := fun q =>
        (⟨dK * algebraMap D K q.1 - algebraMap D K q.2, hx1_mem q.1 q.2⟩,
         ⟨-(cK * algebraMap D K q.1) + aK * algebraMap D K q.2, hx2_mem q.1 q.2⟩)
      left_inv := fun ⟨x₁, x₂⟩ => by
        have hu : algebraMap D K (oneEquiv.symm ⟨aK * x₁.1 + x₂.1, hu_mem x₁ x₂⟩) = aK * x₁.1 + x₂.1 :=
          oneEquiv_symm_val ⟨aK * x₁.1 + x₂.1, hu_mem x₁ x₂⟩
        have hv : algebraMap D K (oneEquiv.symm ⟨cK * x₁.1 + dK * x₂.1, hv_mem x₁ x₂⟩) = cK * x₁.1 + dK * x₂.1 :=
          oneEquiv_symm_val ⟨cK * x₁.1 + dK * x₂.1, hv_mem x₁ x₂⟩
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change dK * algebraMap D K (oneEquiv.symm _) - algebraMap D K (oneEquiv.symm _) = x₁.1
          rw [hu, hv]
          calc
            dK * (aK * x₁.1 + x₂.1) - (cK * x₁.1 + dK * x₂.1)
                = (aK * dK - cK) * x₁.1 := by ring
            _ = 1 * x₁.1 := by rw [hdet1]
            _ = x₁.1 := one_mul _
        · change -(cK * algebraMap D K (oneEquiv.symm _)) + aK * algebraMap D K (oneEquiv.symm _) = x₂.1
          rw [hu, hv]
          calc
            -(cK * (aK * x₁.1 + x₂.1)) + aK * (cK * x₁.1 + dK * x₂.1)
                = (aK * dK - cK) * x₂.1 := by ring
            _ = 1 * x₂.1 := by rw [hdet1]
            _ = x₂.1 := one_mul _
      right_inv := fun ⟨u, v⟩ => by
        refine Prod.ext (IsFractionRing.injective D K ?_) (IsFractionRing.injective D K ?_)
        · change algebraMap D K (oneEquiv.symm _) = algebraMap D K u
          rw [oneEquiv_symm_val]
          change aK * (dK * algebraMap D K u - algebraMap D K v) +
              (-(cK * algebraMap D K u) + aK * algebraMap D K v) = algebraMap D K u
          calc
            aK * (dK * algebraMap D K u - algebraMap D K v) +
                (-(cK * algebraMap D K u) + aK * algebraMap D K v)
                = (aK * dK - cK) * algebraMap D K u := by ring
            _ = 1 * algebraMap D K u := by rw [hdet1]
            _ = algebraMap D K u := one_mul _
        · change algebraMap D K (oneEquiv.symm _) = algebraMap D K v
          rw [oneEquiv_symm_val]
          change cK * (dK * algebraMap D K u - algebraMap D K v) +
              dK * (-(cK * algebraMap D K u) + aK * algebraMap D K v) = algebraMap D K v
          calc
            cK * (dK * algebraMap D K u - algebraMap D K v) +
                dK * (-(cK * algebraMap D K u) + aK * algebraMap D K v)
                = (aK * dK - cK) * algebraMap D K v := by ring
            _ = 1 * algebraMap D K v := by rw [hdet1]
            _ = algebraMap D K v := one_mul _ }
  let L₁ : Ideal D := Ideal.span ({two} : Set D)
  let L₂ : Ideal D := Ideal.span ({four} : Set D)
  have hL₂_ne : L₂ ≠ 0 := by
    intro h0
    have hbot : L₂ = ⊥ := h0
    have h4 : four ∈ (⊥ : Ideal D) := hbot ▸ Ideal.subset_span (Set.mem_singleton four)
    have := congrArg ZSqrtNeg5.re ((Submodule.mem_bot D).mp h4)
    exact absurd this (by decide)
  have hL₂_le : L₂ ≤ L₁ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨two, rfl⟩
  have hL₁_ne_top : L₁ ≠ ⊤ := by
    intro htop
    have h1 : (1 : D) ∈ L₁ := htop ▸ trivial
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨q, hq⟩
    have := congrArg ZSqrtNeg5.re hq
    change (1 : ℤ) = 2 * q.re - 5 * 0 * q.im at this
    omega
  let e3 : (Fin 3 → D) ≃ₗ[D] (D × (D × D)) :=
    { toFun := fun f => (f 0, (f 1, f 2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun f => funext fun i => by rcases i with ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let Ψ : (Fin 3 → D) ≃ₗ[D] (D × FracMod (H⁻¹) × FracMod H) :=
    e3.trans ((LinearEquiv.refl D D).prodCongr ePair.symm)
  let M : Submodule D (Fin 3 → D) :=
    (Submodule.prod L₁ ((idealScaled L₂ (H⁻¹)).prod (⊥ : Submodule D (FracMod H)))).comap Ψ.toLinearMap
  refine ⟨D, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    H, L₁, L₂, M, hH_ne, hnot_princ, hHinvH, hL₂_ne, hL₂_le, hL₁_ne_top, ⟨ePair⟩, Ψ, ?_⟩
  exact Submodule.map_comap_eq_of_surjective Ψ.surjective _

end OMA.P_mo_156836

theorem OMA.solution : type_of% @OMA.S_mo_156836.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D K _ _ _ _ _ _ H hH
    exact OMA.P_mo_156836.steinitz_inverse_pair H hH
  · intro D K _ _ _ _ _ _ A₁ A₂ L₁ L₂ hA₁ hA₂ hL₂ hL
    exact OMA.P_mo_156836.steinitz_swap_two A₁ A₂ L₁ L₂ hA₁ hA₂ hL₂ hL
  · intro D K _ _ _ _ _ _ r hr A L hA hL hmono
    exact OMA.P_mo_156836.steinitz_sweep_pi r hr A L hA hL hmono
  · intro D K _ _ _ _ _ n J hJ he
    exact OMA.P_mo_156836.steinitz_cancel_det n J hJ he
  · intro D K _ _ _ _ _ _ n r hr1 hrn M T _ _ H hH eN A L hA hL hmono _ heM
    exact OMA.P_mo_156836.levy_from_ordinary_lt n r hr1 hrn M T H hH eN A L hA hL hmono heM
  · intro D K _ _ _ _ _ _ n hn M A L hA hL hmono he
    exact OMA.P_mo_156836.levy_from_ordinary_eq n hn M A L hA hL hmono he
  · exact OMA.P_mo_156836.witness_non_pid
