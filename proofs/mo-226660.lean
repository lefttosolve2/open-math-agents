import OMAStatements.S_mo_226660

/-!
Pass to the maximal ideal completion, then use a finite primary decomposition of zero.
Each primary quotient embeds into a local ring of dimension at most one, obtained from
its Rees algebra. The maximal ideal powers in those rings give neighborhoods on the
fraction field, and Chevalley's lemma identifies their pullback with the adic topology.
-/

open Polynomial Set Filter Topology
open scoped nonZeroDivisors Pointwise

namespace MO226660

private def nextIdeal {C : Type*} [CommRing C] (m : Ideal C) : Ideal (reesAlgebra m) where
  carrier := {p | ∀ n, (p : C[X]).coeff n ∈ m ^ (n + 1)}
  zero_mem' n := by simp
  add_mem' hf hg n := by simpa only [Subalgebra.coe_add, coeff_add] using add_mem (hf n) (hg n)
  smul_mem' f g hg n := by
    change ((f : C[X]) * (g : C[X])).coeff n ∈ m ^ (n + 1)
    rw [coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨j, k⟩ h
    have he : j + k = n := by simpa using h
    rw [← he, Nat.add_assoc, pow_add]
    exact Ideal.mul_mem_mul (f.property j) (hg k)

private theorem chart_prime {C : Type*} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    (hm : ¬ IsNilpotent (IsLocalRing.maximalIdeal C)) :
    let m := IsLocalRing.maximalIdeal C
    let B := reesAlgebra m
    ∃ (a : C) (ha : a ∈ m) (P : Ideal B),
      P ∈ (m.map (algebraMap C B)).minimalPrimes ∧
        (⟨monomial 1 a, reesAlgebra.monomial_mem.mpr (by simpa using ha)⟩ : B) ∉ P := by
  classical
  let m := IsLocalRing.maximalIdeal C
  let B := reesAlgebra m
  let gen : m → B := fun x ↦ ⟨monomial 1 x, reesAlgebra.monomial_mem.mpr (by simp [x.2])⟩
  let J := m.map (algebraMap C B)
  let I := Ideal.span (Set.range gen)
  change ∃ (a : C) (ha : a ∈ m) (P : Ideal B), P ∈ J.minimalPrimes ∧ gen ⟨a, ha⟩ ∉ P
  have hJ : J ≤ nextIdeal m := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx n
    change (Polynomial.C x).coeff n ∈ m ^ (n + 1)
    by_cases hn : n = 0
    · subst n
      simpa using hx
    · simp [coeff_C, hn]
  have hmon : ∀ n (x : C), x ∈ m ^ n →
      ∃ p : B, p ∈ I ^ n ∧ (p : C[X]) = monomial n x := by
    intro n
    induction n with
    | zero =>
        intro x hx
        exact ⟨algebraMap C B x, by simp, rfl⟩
    | succ n ih =>
        intro x hx
        have hx' : x ∈ m • m ^ n := by rwa [smul_eq_mul, ← pow_succ']
        refine Submodule.smul_induction_on hx' (fun r hr s hs ↦ ?_) (fun v w hv hw ↦ ?_)
        · obtain ⟨p, hp, he⟩ := ih s hs
          refine ⟨gen ⟨r, hr⟩ * p, ?_, ?_⟩
          · rw [pow_succ']
            exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self _)) hp
          · change monomial 1 r * (p : C[X]) = monomial (n + 1) (r • s)
            rw [he, monomial_mul_monomial, Nat.add_comm, smul_eq_mul]
        · obtain ⟨p, hp, hp'⟩ := hv
          obtain ⟨q, hq, hq'⟩ := hw
          exact ⟨p + q, add_mem hp hq, by simp [hp', hq']⟩
  -- If every linear monomial were nilpotent modulo J, Nakayama would force m to be nilpotent.
  have hexc : ∃ a : m, gen a ∉ J.radical := by
    by_contra! h
    have hI : I ≤ J.radical := Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
    obtain ⟨n, hn⟩ := J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing
    have hle : m ^ n ≤ m ^ (n + 1) := by
      intro x hx
      obtain ⟨p, hp, hp'⟩ := hmon n x hx
      have hp'' := (hJ (hn (pow_le_pow_left' hI n hp)) : p ∈ nextIdeal m) n
      simpa [hp', coeff_monomial] using hp''
    apply hm
    refine ⟨n, Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m (m ^ n)
      (m ^ n).fg_of_isNoetherianRing ?_ ?_⟩
    · rwa [smul_eq_mul, ← pow_succ']
    · exact IsLocalRing.maximalIdeal_le_jacobson _
  obtain ⟨a, ha⟩ := hexc
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at ha
  push Not at ha
  obtain ⟨q, hq, haq⟩ := ha
  have : Ideal.IsPrime (α := B) q := hq.2
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le hq.1
  exact ⟨a, a.2, P, hP, fun e ↦ haq (hPq e)⟩

private theorem poly_regular_or_nilpotent {C : Type*} [CommRing C]
    (hC : ∀ {x y : C}, x * y = 0 → x = 0 ∨ IsNilpotent y)
    (p : C[X]) : p ∈ C[X]⁰ ∨ IsNilpotent p := by
  by_cases hp : p ∈ C[X]⁰
  · exact Or.inl hp
  right
  rw [Polynomial.mem_nonZeroDivisors_iff] at hp
  push Not at hp
  obtain ⟨c, hc, hc0⟩ := hp
  apply Polynomial.isNilpotent_iff.mpr
  intro n
  have hcn : c * p.coeff n = 0 := by
    simpa [coeff_smul, smul_eq_mul] using congrArg (fun q : C[X] ↦ q.coeff n) hc
  exact (hC hcn).resolve_left hc0

universe u

private structure LocalChart (C : Type u) [CommRing C] [IsLocalRing C] where
  D : Type u
  [ring : CommRing D]
  [localRing : IsLocalRing D]
  [noetherian : IsNoetherianRing D]
  f : C →+* D
  injective : Function.Injective f
  regular : ∀ x ∈ C⁰, f x ∈ D⁰
  maps_max : IsLocalRing.maximalIdeal C ≤ (IsLocalRing.maximalIdeal D).comap f
  height_le : (IsLocalRing.maximalIdeal D).height ≤ 1

private theorem localChart_exists {C : Type*} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    (hC : ∀ {x y : C}, x * y = 0 → x = 0 ∨ IsNilpotent y) : Nonempty (LocalChart C) := by
  by_cases hm : IsNilpotent (IsLocalRing.maximalIdeal C)
  · have hmin : IsLocalRing.maximalIdeal C ∈ (⊥ : Ideal C).minimalPrimes := by
      refine ⟨⟨inferInstance, bot_le⟩, fun q hq _ r hr ↦ ?_⟩
      obtain ⟨n, hn⟩ := hm
      have hpow := Ideal.pow_mem_pow hr n
      rw [hn, Ideal.zero_eq_bot] at hpow
      exact hq.1.mem_of_pow_mem n ((bot_le : (⊥ : Ideal C) ≤ q) hpow)
    have he := (Ideal.height_eq_zero_iff (I := IsLocalRing.maximalIdeal C)).mpr hmin
    exact ⟨{
      D := C
      f := RingHom.id C
      injective := fun _ _ h ↦ h
      regular := fun _ h ↦ h
      maps_max := le_rfl
      height_le := by simp [he] }⟩
  obtain ⟨a, ha, P, hP, haP⟩ := chart_prime hm
  let m := IsLocalRing.maximalIdeal C
  let B := reesAlgebra m
  have : P.IsPrime := hP.isPrime
  let D := Localization.AtPrime P
  let f := (algebraMap B D).comp (algebraMap C B)
  let lin (r : C) (hr : r ∈ m) : B :=
    ⟨monomial 1 r, reesAlgebra.monomial_mem.mpr (by simpa using hr)⟩
  have hu : IsUnit (algebraMap B D (lin a ha)) :=
    IsLocalization.map_units (M := P.primeCompl) D ⟨lin a ha, haP⟩
  -- Inverting the monomial aX makes the extension of m principal, generated by a.
  have hdiv (r : C) (hr : r ∈ m) : f r ∈ Ideal.span ({f a} : Set D) := by
    have hrel : algebraMap C B a * lin r hr = algebraMap C B r * lin a ha := by
      apply Subtype.ext
      change Polynomial.C a * monomial 1 r = Polynomial.C r * monomial 1 a
      simp [C_mul_monomial, mul_comm]
    have he : f a * algebraMap B D (lin r hr) = f r * algebraMap B D (lin a ha) := by
      simpa only [f, RingHom.comp_apply, map_mul] using congrArg (algebraMap B D) hrel
    apply ((Ideal.span ({f a} : Set D)).unit_mul_mem_iff_mem hu).mp
    rw [mul_comm (algebraMap B D (lin a ha)), ← he, mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hmap : (m.map (algebraMap C B)).map (algebraMap B D) =
      Ideal.span ({f a} : Set D) := by
    rw [Ideal.map_map]
    exact le_antisymm (Ideal.map_le_iff_le_comap.mpr hdiv)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ha))
  have hmin : IsLocalRing.maximalIdeal D ∈ (Ideal.span ({f a} : Set D)).minimalPrimes := by
    rw [← hmap, IsLocalization.minimalPrimes_map P.primeCompl D]
    change (IsLocalRing.maximalIdeal D).under B ∈ (m.map (algebraMap C B)).minimalPrimes
    rwa [IsLocalization.AtPrime.under_maximalIdeal D P]
  -- A denominator outside P cannot be nilpotent, hence is a non-zero-divisor.
  have hinj : Function.Injective (algebraMap B D) := by
    apply IsLocalization.injective (M := P.primeCompl) D
    intro p hp
    rcases poly_regular_or_nilpotent hC (p : C[X]) with hreg | hnil
    · exact mem_nonZeroDivisors_of_injective (f := B.val.toRingHom) Subtype.val_injective hreg
    · obtain ⟨n, hn⟩ := hnil
      have he : p ^ n = 0 := Subtype.ext (by exact hn)
      exact (hp (show p ∈ P from ‹P.IsPrime›.mem_of_pow_mem n (he.symm ▸ P.zero_mem))).elim
  refine ⟨{
    D := D
    f := f
    injective := hinj.comp (fun x y h ↦ Polynomial.C_injective (congrArg Subtype.val h))
    regular := ?_
    maps_max := ?_
    height_le := ?_ }⟩
  · intro r hr
    apply IsLocalization.nonZeroDivisors_le_comap (S := D) P.primeCompl
    apply mem_nonZeroDivisors_of_injective (f := B.val.toRingHom) Subtype.val_injective
    change Polynomial.C r ∈ C[X]⁰
    exact Polynomial.mem_nonzeroDivisors_of_coeff_mem 0 (by simpa using hr)
  · exact fun r hr ↦ hmin.le (hdiv r hr)
  · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing _ hmin


private theorem ideal_adic_separated {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (J : Ideal A) {x : A} (hx : ∀ n : ℕ, x ∈ J ⊔ IsLocalRing.maximalIdeal A ^ n) : x ∈ J := by
  let q := Ideal.Quotient.mk J
  have he : (⨅ n : ℕ, IsLocalRing.maximalIdeal A ^ n •
        (⊤ : Submodule A (A ⧸ J))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (Submodule.mem_bot (R := A)).mp
  rw [← he, Submodule.mem_iInf]
  intro n
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hx n)
  rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
  simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one] using
    (Submodule.smul_mem_smul hb (show (1 : A ⧸ J) ∈ (⊤ : Submodule A _) from Submodule.mem_top))

-- Chevalley's lemma, On the theory of local rings (1943), Lemma 7.
private theorem adic_cofinal {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (F : ℕ → Ideal A) (hF : Antitone F) (hsep : (⨅ n, F n) = ⊥) :
    ∀ k : ℕ, ∃ n, F n ≤ IsLocalRing.maximalIdeal A ^ k := by
  let m := IsLocalRing.maximalIdeal A
  have hstable (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, F n ⊔ m ^ j = F N ⊔ m ^ j := by
    by_cases hj : j = 0
    · subst j
      exact ⟨0, by simp⟩
    let I := m ^ j
    have hI : I ≤ m := Ideal.pow_le_self hj
    have : Nontrivial (A ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top hI)
    let q := Ideal.Quotient.mk I
    have : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    have : IsArtinianRing (A ⧸ I) := by
      rw [isArtinianRing_iff_isNilpotent_maximalIdeal,
        ← IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]
      exact ⟨j, by rw [← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le le_rfl⟩
    let G : ℕ →o (Ideal (A ⧸ I))ᵒᵈ :=
      ⟨fun n ↦ (F n).map q, fun _ _ h ↦ Ideal.map_mono (hF h)⟩
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes G
    refine ⟨N, fun n hn ↦ ?_⟩
    have hh := congrArg (fun L : Ideal (A ⧸ I) ↦ L.comap q) ((hN n hn).symm)
    change ((F n).map q).comap q = ((F N).map q).comap q at hh
    simpa only [q, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] using hh
  choose N hN using hstable
  let s : ℕ → ℕ := Nat.rec (N 0) fun j v ↦ max (N (j + 1)) (v + 1)
  have hs (j : ℕ) : N j ≤ s j := by cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  have hsucc (j : ℕ) : s j + 1 ≤ s (j + 1) := le_max_right _ _
  have hsm : Monotone s := monotone_nat_of_le_succ fun j ↦ le_trans (Nat.le_succ _) (hsucc j)
  have hsid (j : ℕ) : j ≤ s j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (Nat.succ_le_succ ih).trans (hsucc j)
  intro k
  refine ⟨s k, fun x hx ↦ ?_⟩
  have hstep (j : ℕ) (w : {w : A // w ∈ F (s (k + j))}) :
      ∃ v : {v : A // v ∈ F (s (k + (j + 1)))}, w.val - v.val ∈ m ^ (k + j) := by
    have heq : F (s (k + j)) ⊔ m ^ (k + j) = F (s (k + (j + 1))) ⊔ m ^ (k + j) := by
      rw [hN _ _ (hs _), hN _ _ ((hs _).trans (hsm (by omega)))]
    have hw : w.val ∈ F (s (k + (j + 1))) ⊔ m ^ (k + j) := heq ▸ Ideal.mem_sup_left w.2
    obtain ⟨v, hv, u, hu, he⟩ := Submodule.mem_sup.mp hw
    exact ⟨⟨v, hv⟩, by simpa [← he] using hu⟩
  choose step hstep' using hstep
  let y : (j : ℕ) → {w : A // w ∈ F (s (k + j))} :=
    Nat.rec ⟨x, hx⟩ step
  have hdiff (i j : ℕ) (hij : i ≤ j) : (y i).val - (y j).val ∈ m ^ (k + i) := by
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      simp
    | succ j ih =>
      by_cases h : i ≤ j
      · rw [← sub_add_sub_cancel (y i).val (y j).val (y (j + 1)).val]
        exact add_mem (ih h) (Ideal.pow_le_pow_right (by omega) (hstep' j (y j)))
      · obtain rfl : i = j + 1 := by omega
        simp
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (I := m) (M := A) inferInstance
    (f := fun j ↦ (y j).val) (fun {i j} h ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (by omega) (hdiff i j h))
  have hz' (j : ℕ) : (y j).val - z ∈ m ^ j := by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hz j
  have hz0 : z = 0 := by
    apply (Submodule.mem_bot (R := A)).mp
    rw [← hsep, Submodule.mem_iInf]
    intro n
    apply ideal_adic_separated
    intro j
    let r := max n j
    refine Submodule.mem_sup.mpr ⟨(y r).val, hF (by have := hsid (k + r); dsimp [r] at *; omega)
      (y r).2, z - (y r).val, ?_, by ring⟩
    rw [← neg_sub]
    exact neg_mem (Ideal.pow_le_pow_right (le_max_right n j) (hz' r))
  have h := hdiff 0 k (Nat.zero_le k)
  change x - (y k).val ∈ m ^ (k + 0) at h
  simpa [hz0] using add_mem h (hz' k)


private theorem pow_le_span_regular {D : Type*} [CommRing D] [IsNoetherianRing D]
    [IsLocalRing D] (hD : (IsLocalRing.maximalIdeal D).height ≤ 1) {b : D} (hb : b ∈ D⁰) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal D ^ n ≤ Ideal.span ({b} : Set D) := by
  let J := Ideal.span ({b} : Set D)
  have hm : IsLocalRing.maximalIdeal D ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hJP, hp⟩ ↦ ?_
    have : P.IsPrime := hp
    have hpM : P ≤ IsLocalRing.maximalIdeal D := IsLocalRing.le_maximalIdeal hp.ne_top
    have hfin : P.FiniteHeight := Ideal.finiteHeight_iff_lt.mpr
      (Or.inr ((Ideal.height_mono hpM).trans_lt (hD.trans_lt (by simp))))
    have hle := hD.trans ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors hb).trans
      (Ideal.height_mono hJP))
    exact (P.eq_of_le_of_height_le hpM hle).ge
  obtain ⟨n, hn⟩ := J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing
  exact ⟨n, (pow_le_pow_left' hm n).trans hn⟩

private structure BasisData (R A : Type*) [CommRing R] [IsDomain R] [CommRing A]
    [IsLocalRing A] (c : R →+* A) where
  U : ℕ → AddSubgroup (FractionRing R)
  W : ℕ → Ideal A
  antiU : Antitone U
  antiW : Antitone W
  mul : ∀ {n : ℕ} {x y : FractionRing R}, x ∈ U n → y ∈ U n → x * y ∈ U n
  scale : ∀ (k : FractionRing R) (n : ℕ), ∃ j, ∀ ⦃x⦄, x ∈ U j → k * x ∈ U n
  inv : ∀ {n : ℕ} {x : FractionRing R}, x - 1 ∈ U (n + 1) → x⁻¹ - 1 ∈ U n
  pow_le : ∀ n : ℕ, IsLocalRing.maximalIdeal A ^ n ≤ W n
  agrees : ∀ (n : ℕ) (r : R), algebraMap R (FractionRing R) r ∈ U n ↔ c r ∈ W n

private theorem basis_of_chart {R A D : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [IsLocalRing A] [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    (c : R →+* A) (f : A →+* D)
    (hmap : IsLocalRing.maximalIdeal A ≤ (IsLocalRing.maximalIdeal D).comap f)
    (hD : (IsLocalRing.maximalIdeal D).height ≤ 1)
    (hreg : ∀ r : R, r ≠ 0 → f (c r) ∈ D⁰) :
    ∃ P : BasisData R A c, ∀ a : A, (∀ n, a ∈ P.W n) → f a = 0 := by
  let K := FractionRing R
  let L := FractionRing D
  let j := algebraMap D L
  let M := IsLocalRing.maximalIdeal D
  have hj : Function.Injective j := IsFractionRing.injective D L
  have hu (s : R⁰) : IsUnit (j (f (c s))) :=
    IsLocalization.map_units L ⟨f (c s), hreg s (mem_nonZeroDivisors_iff_ne_zero.mp s.2)⟩
  let q : K →+* L := IsLocalization.lift (g := j.comp (f.comp c)) hu
  have hq (r : R) : q (algebraMap R K r) = j (f (c r)) := IsLocalization.lift_eq hu r
  -- Pull the powers of the chart's maximal ideal back to both K and A.
  let U (n : ℕ) : AddSubgroup K := ((M ^ n).toAddSubgroup.map j.toAddMonoidHom).comap q.toAddMonoidHom
  let W (n : ℕ) : Ideal A := (M ^ n).comap f
  have memU {n : ℕ} {x : K} : x ∈ U n ↔ ∃ y ∈ M ^ n, j y = q x := Iff.rfl
  refine ⟨{
    U := U
    W := W
    antiU := ?_
    antiW := fun _ _ h ↦ Ideal.comap_mono (Ideal.pow_le_pow_right h)
    mul := ?_
    scale := ?_
    inv := ?_
    pow_le := ?_
    agrees := ?_ }, ?_⟩
  · intro i k hik x hx
    obtain ⟨y, hy, he⟩ := memU.mp hx
    exact memU.mpr ⟨y, Ideal.pow_le_pow_right hik hy, he⟩
  · intro n x y hx hy
    obtain ⟨a, ha, ea⟩ := memU.mp hx
    obtain ⟨b, hb, eb⟩ := memU.mp hy
    exact memU.mpr ⟨a * b, Ideal.mul_mem_left _ _ hb, by rw [map_mul, map_mul, ea, eb]⟩
  · intro k n
    -- A sufficiently high power of the maximal ideal absorbs the denominator of k.
    obtain ⟨⟨r, s⟩, hks⟩ := IsLocalization.mk'_surjective (R⁰) (S := K) k
    have hk : k * algebraMap R K s = algebraMap R K r := hks ▸ IsLocalization.mk'_spec K r s
    have hke : q k * j (f (c s)) = j (f (c r)) := by
      rw [← hq s, ← map_mul, hk, hq r]
    let b := f (c s)
    obtain ⟨e, he⟩ := pow_le_span_regular hD (hreg s (mem_nonZeroDivisors_iff_ne_zero.mp s.2))
    refine ⟨e + n, fun {x} hx ↦ ?_⟩
    obtain ⟨v, hv, hvx⟩ := memU.mp hx
    have hv' : v ∈ Ideal.span ({b} : Set D) * M ^ n := by
      rw [pow_add] at hv
      exact Ideal.mul_mono he le_rfl hv
    obtain ⟨w, hw, hwv⟩ := Ideal.mem_span_singleton_mul.mp hv'
    refine memU.mpr ⟨f (c r) * w, Ideal.mul_mem_left _ _ hw, ?_⟩
    apply (hu s).mul_right_cancel
    rw [map_mul, map_mul, mul_right_comm, ← hke, mul_assoc, ← map_mul, hwv, hvx]
    ring
  · intro n x hx
    -- If x maps to 1 + y with y in the maximal ideal, its inverse already lies in D.
    obtain ⟨y, hy, hyx⟩ := memU.mp hx
    have hyM : y ∈ M := Ideal.pow_le_self (Nat.succ_ne_zero n) hy
    have huy : IsUnit (1 + y) := by
      have h := Ideal.mem_jacobson_bot.mp
        ((IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal D)) hyM) 1
      simpa [add_comm] using h
    obtain ⟨u, hu⟩ := huy
    have hxu : q x = j (u : D) := by
      rw [hu, map_add, map_one, hyx, map_sub, map_one]
      abel
    have hux : IsUnit (q x) := hxu.symm ▸ u.isUnit.map j
    have hx0 : x ≠ 0 := by
      intro he
      exact hux.ne_zero (he ▸ map_zero q)
    have hxi : q x⁻¹ = j (↑u⁻¹ : D) := by
      apply hux.mul_left_cancel
      calc
        q x * q x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
        _ = q x * j (↑u⁻¹ : D) := by rw [hxu, ← map_mul, Units.mul_inv, map_one]
    refine memU.mpr ⟨(↑u⁻¹ : D) - 1, ?_, by rw [map_sub, map_sub, map_one, map_one, hxi]⟩
    have he : (↑u⁻¹ : D) - 1 = (↑u⁻¹ : D) * (-y) := calc
      (↑u⁻¹ : D) - 1 = (↑u⁻¹ : D) * (1 - ↑u) := by rw [mul_sub, mul_one, Units.inv_mul]
      _ = _ := by rw [hu]; abel
    rw [he]
    exact Ideal.mul_mem_left _ _ (neg_mem (Ideal.pow_le_pow_right (Nat.le_succ n) hy))
  · intro n x hx
    exact (pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr hmap) n)
      (Ideal.map_pow f _ n ▸ Ideal.mem_map_of_mem f hx)
  · intro n r
    rw [memU, hq]
    exact ⟨fun ⟨y, hy, he⟩ ↦ show f (c r) ∈ M ^ n from hj he ▸ hy, fun hr ↦ ⟨_, hr, rfl⟩⟩
  · intro a ha
    have h : f a ∈ ⨅ n : ℕ, M ^ n := by
      rw [Submodule.mem_iInf]
      exact ha
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal D).ne_top,
      Submodule.mem_bot] at h


private theorem primary_components {R A : Type*} [CommRing R] [CommRing A] [IsNoetherianRing A]
    (c : R →+* A) (hreg : ∀ r : R, r ≠ 0 → c r ∈ A⁰) :
    ∃ s : Finset (Ideal A), s.inf id = ⊥ ∧
      ∀ Q ∈ s, Q.IsPrimary ∧ ∀ r : R, r ≠ 0 → c r ∉ Q.radical := by
  classical
  obtain ⟨s, hs⟩ :=
    Submodule.IsLasker.exists_isMinimalPrimaryDecomposition (Submodule.isLasker A A) ⊥
  refine ⟨s, hs.inf_eq, fun Q hQ ↦ ⟨hs.primary hQ, ?_⟩⟩
  intro r hr hn
  obtain ⟨n, hn'⟩ := Ideal.mem_radical_iff.mp hn
  obtain ⟨x, hx, hxQ⟩ := SetLike.not_le_iff_exists.mp (hs.minimal hQ)
  have he : x * (c r) ^ n = 0 := by
    rw [← Submodule.mem_bot (R := A), ← hs.inf_eq, Submodule.mem_finsetInf]
    intro P hP
    by_cases e : P = Q
    · subst P
      exact Ideal.mul_mem_left _ _ hn'
    · have hxp := (Submodule.mem_finsetInf.mp hx) P (Finset.mem_erase.mpr ⟨e, hP⟩)
      exact Ideal.mul_mem_right _ _ hxp
  have hx0 := (mem_nonZeroDivisors_iff_right.mp (pow_mem (hreg r hr) n)) x he
  exact hxQ (hx0.symm ▸ Q.zero_mem)

private theorem primary_quotient {A : Type*} [CommRing A] {Q : Ideal A} (hQ : Q.IsPrimary) :
    ∀ {x y : A ⧸ Q}, x * y = 0 → x = 0 ∨ IsNilpotent y := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hab : a * b ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_mul])
  rcases (Ideal.isPrimary_iff.mp hQ).2 hab with ha | hb
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb
    exact Or.inr ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩

private theorem regular_quotient {A : Type*} [CommRing A] {Q : Ideal A} (hQ : Q.IsPrimary)
    {b : A} (hb : b ∉ Q.radical) : Ideal.Quotient.mk Q b ∈ (A ⧸ Q)⁰ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hab : a * b ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_mul])
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (((Ideal.isPrimary_iff.mp hQ).2 hab).resolve_right hb)

private theorem completion_regular {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (r : R) (hr : r ≠ 0) :
    algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r ∈
      (AdicCompletion (IsLocalRing.maximalIdeal R) R)⁰ := by
  let A := AdicCompletion (IsLocalRing.maximalIdeal R) R
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) (mem_nonZeroDivisors_iff_ne_zero.mpr hr)
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply h.eq_iff.mp
  simpa [Algebra.smul_def] using hx

private theorem completion_pow_comap {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (n : ℕ) :
    let A := AdicCompletion (IsLocalRing.maximalIdeal R) R
    (IsLocalRing.maximalIdeal A ^ n).comap (algebraMap R A) = IsLocalRing.maximalIdeal R ^ n := by
  let m := IsLocalRing.maximalIdeal R
  let A := AdicCompletion m R
  let c := algebraMap R A
  change (IsLocalRing.maximalIdeal A ^ n).comap c = m ^ n
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
  refine le_antisymm (fun r hr ↦ ?_) Ideal.le_comap_map
  change c r ∈ (m ^ n).map c at hr
  have h := Ideal.mem_map_of_mem (AdicCompletion.evalₐ m n).toRingHom hr
  have he : (AdicCompletion.evalₐ m n).toRingHom.comp c = Ideal.Quotient.mk (m ^ n) := by
    ext x
    exact AdicCompletion.evalₐ_of m n x
  rw [Ideal.map_map, he, Ideal.map_mk_eq_bot_of_le le_rfl] at h
  have h' := (Submodule.mem_bot (R := R ⧸ m ^ n)).mp h
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun he r).symm ▸ h')


-- Present the completion as a quotient of a power series ring over the original ring.
private theorem completion_noetherian (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let A := AdicCompletion m R
  let M := IsLocalRing.maximalIdeal A
  let c := algebraMap R A
  obtain ⟨d, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp m.fg_of_isNoetherianRing
  let B := MvPolynomial (Fin d) R
  let I := MvPolynomial.idealOfVars (Fin d) R
  let e : B →+* A := MvPolynomial.eval₂Hom c (c ∘ g)
  have hI : I.map e = M := by
    have he : e ∘ MvPolynomial.X = c ∘ g := funext (MvPolynomial.eval₂Hom_X' c (c ∘ g))
    change (Ideal.span (Set.range (MvPolynomial.X (R := R)))).map e = M
    rw [Ideal.map_span, ← Set.range_comp, he, Set.range_comp,
      ← Ideal.map_span, show Ideal.span (Set.range g) = m from hg]
    exact (AdicCompletion.maximalIdeal_eq_map (R := R)).symm
  let S := AdicCompletion I B
  let b := algebraMap B S
  let J := I.map b
  let f (n : ℕ) : B ⧸ I ^ n →+* A ⧸ M ^ n :=
    Ideal.Quotient.lift (I ^ n) ((Ideal.Quotient.mk (M ^ n)).comp e) (fun x hx ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have h := Ideal.mem_map_of_mem e hx
      rwa [Ideal.map_pow, hI] at h)
  have hf (n : ℕ) (x : B) : f n (Ideal.Quotient.mk (I ^ n) x) =
      Ideal.Quotient.mk (M ^ n) (e x) := Ideal.Quotient.lift_mk _ _ _
  let F (n : ℕ) : S →+* A ⧸ M ^ n := (f n).comp (AdicCompletion.evalₐ I n).toRingHom
  have hF {k n : ℕ} (hkn : k ≤ n) : (Ideal.Quotient.factorPow M hkn).comp (F n) = F k := by
    ext1 x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.eval I B n x)
    have heval (j : ℕ) (hj : j ≤ n) : AdicCompletion.evalₐ I j x = Ideal.Quotient.mk _ y := by
      have h := (AdicCompletion.transitionMap_comp_eval_apply I B hj x).symm
      change AdicCompletion.eval I B j x =
        AdicCompletion.transitionMap I B hj (AdicCompletion.eval I B n x) at h
      rw [← hy, AdicCompletion.transitionMap_ideal_mk] at h
      rw [← AdicCompletion.factor_eval_eq_evalₐ I x Ideal.mul_le_left, h]
      rfl
    change Ideal.Quotient.factorPow M hkn (f n (AdicCompletion.evalₐ I n x)) =
      f k (AdicCompletion.evalₐ I k x)
    rw [heval n le_rfl, heval k hkn, hf, hf, Ideal.Quotient.factor_mk]
  let G := IsAdicComplete.liftRingHom M F hF
  have hGb : G.comp b = e := by
    apply DFunLike.coe_injective
    apply IsHausdorff.funext' M
    intro n x
    change Ideal.Quotient.mk (M ^ n) (G (b x)) = _
    rw [IsAdicComplete.mk_liftRingHom]
    change f n (AdicCompletion.evalₐ I n (AdicCompletion.of I B x)) = _
    rw [AdicCompletion.evalₐ_of, hf]
  have hJ : J.map G = M := by
    change (I.map b).map G = M
    rwa [Ideal.map_map, hGb]
  have : IsAdicComplete J S :=
    (IsAdicComplete.map_algebraMap_iff (I := I) (M := S)).mpr
      (AdicCompletion.isAdicComplete (M := B) (MvPolynomial.idealOfVars_fg (Fin d) R))
  have : IsHausdorff (J.map G) A := hJ.symm ▸ inferInstanceAs (IsHausdorff M A)
  have hG : Function.Surjective G := by
    apply surjective_of_mk_map_comp_surjective (I := J)
    rw [hJ]
    intro x
    obtain ⟨y, hy⟩ := (AdicCompletion.residueField_map_bijective R).surjective x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨b (MvPolynomial.C r), ?_⟩
    change Ideal.Quotient.mk M ((G.comp b) (MvPolynomial.C r)) = x
    rw [hGb, MvPolynomial.eval₂Hom_C]
    exact (IsLocalRing.ResidueField.map_residue c r).symm.trans hy
  have hS : IsNoetherianRing S := isNoetherianRing_of_ringEquiv _
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) R).toRingEquiv
  exact isNoetherianRing_of_surjective S A G hG

private theorem topology_of_bases {R A ι : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (c : R →+* A) (V : ι → BasisData R A c)
    (hc : ∀ n : ℕ, (IsLocalRing.maximalIdeal A ^ n).comap c = IsLocalRing.maximalIdeal R ^ n)
    (hsep : ∀ x : A, (∀ i n, x ∈ (V i).W n) → x = 0) :
    ∃ t : TopologicalSpace (FractionRing R),
      @IsTopologicalDivisionRing (FractionRing R) _ t ∧
        TopologicalSpace.induced (algebraMap R (FractionRing R)) t =
          (IsLocalRing.maximalIdeal R).adicTopology := by
  classical
  let K := FractionRing R
  let b := algebraMap R K
  let U (n : ℕ) : AddSubgroup K := ⨅ i, (V i).U n
  let W (n : ℕ) : Ideal A := ⨅ i, (V i).W n
  have memU {n : ℕ} {x : K} : x ∈ U n ↔ ∀ i, x ∈ (V i).U n := by
    simp [U, AddSubgroup.mem_iInf]
  have memW {n : ℕ} {x : A} : x ∈ W n ↔ ∀ i, x ∈ (V i).W n := by
    change x ∈ (⨅ i, (V i).W n) ↔ _
    rw [Submodule.mem_iInf]
  have antiU : Antitone U := fun _ _ h x hx ↦
    memU.mpr fun i ↦ (V i).antiU h (memU.mp hx i)
  have antiW : Antitone W := fun _ _ h x hx ↦
    memW.mpr fun i ↦ (V i).antiW h (memW.mp hx i)
  have hW0 : (⨅ n, W n) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot (R := A)).mpr (hsep x ?_)
    rw [Submodule.mem_iInf] at hx
    exact fun i n ↦ memW.mp (hx n) i
  have hcof := adic_cofinal W antiW hW0
  have hpow (n : ℕ) : IsLocalRing.maximalIdeal A ^ n ≤ W n :=
    fun _ hx ↦ memW.mpr fun i ↦ (V i).pow_le n hx
  have agree (n : ℕ) (r : R) : b r ∈ U n ↔ c r ∈ W n := by
    rw [memU, memW]
    exact forall_congr' fun i ↦ (V i).agrees n r
  have RB : RingSubgroupsBasis U := RingSubgroupsBasis.of_comm U
    (fun i j ↦ ⟨max i j, le_inf (antiU (le_max_left i j)) (antiU (le_max_right i j))⟩)
    (fun n ↦ ⟨n, by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact memU.mpr fun i ↦ (V i).mul (memU.mp hx i) (memU.mp hy i)⟩)
    (fun k n ↦ by
      choose e he using fun i ↦ (V i).scale k n
      refine ⟨Finset.univ.sup e, fun x hx ↦ memU.mpr fun i ↦ he i ?_⟩
      exact (V i).antiU (Finset.le_sup (f := e) (Finset.mem_univ i)) (memU.mp hx i))
  let _ : TopologicalSpace K := RB.topology
  have hr : IsTopologicalRing K := RB.toRingFilterBasis.isTopologicalRing
  have hi : ContinuousInv₀ K := by
    apply ContinuousInv₀.of_nhds_one
    rw [(RB.hasBasis_nhds (1 : K)).tendsto_iff (RB.hasBasis_nhds (1 : K))]
    intro n _
    refine ⟨n + 1, trivial, fun x hx ↦ ?_⟩
    exact memU.mpr fun i ↦ (V i).inv (memU.mp hx i)
  refine ⟨RB.topology, { toIsTopologicalRing := hr, toContinuousInv₀ := hi }, ?_⟩
  apply TopologicalSpace.ext_nhds
  intro r
  rw [nhds_induced]
  refine ((RB.hasBasis_nhds (b r)).comap b).ext
    ((IsLocalRing.maximalIdeal R).hasBasis_nhds_adic r) ?_ ?_
  · intro n _
    refine ⟨n, trivial, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change b (r + x) - b r ∈ U n
    rw [← map_sub, add_sub_cancel_left]
    exact (agree n x).mpr (hpow n (show x ∈ _ from (hc n).symm ▸ hx))
  · intro n _
    obtain ⟨k, hk⟩ := hcof n
    refine ⟨k, trivial, fun x hx ↦ ⟨x - r, ?_, by abel⟩⟩
    change b x - b r ∈ U k at hx
    rw [← map_sub] at hx
    rw [← hc n]
    exact hk ((agree k (x - r)).mp hx)

end MO226660

open MO226660

-- Problem: Is $k(\!(x,y)\!)$ a topological field?
-- Upstream: formal-conjectures statements/mo-226660.lean:0 (declaration OMA.S_mo_226660.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_226660.main := by
  classical
  intro R _ _ _ _
  let m := IsLocalRing.maximalIdeal R
  let A := AdicCompletion m R
  let c := algebraMap R A
  have : IsNoetherianRing A := completion_noetherian R
  obtain ⟨s, hzero, hs⟩ := primary_components c (completion_regular (R := R))
  let ι := { Q : Ideal A // Q ∈ s }
  have hpiece (Q : ι) :
      ∃ V : BasisData R A c, ∀ x : A, (∀ n, x ∈ V.W n) → x ∈ Q.val := by
    obtain ⟨hp, hreg⟩ := hs Q.val Q.2
    let C := A ⧸ Q.val
    let p := Ideal.Quotient.mk Q.val
    have : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr (Ideal.isPrimary_iff.mp hp).1
    have : IsLocalRing C := IsLocalRing.of_surjective' p Ideal.Quotient.mk_surjective
    obtain ⟨H⟩ := localChart_exists (primary_quotient hp)
    let _ : CommRing H.D := H.ring
    have : IsLocalRing H.D := H.localRing
    have : IsNoetherianRing H.D := H.noetherian
    let g := H.f.comp p
    have hmap : IsLocalRing.maximalIdeal A ≤ (IsLocalRing.maximalIdeal H.D).comap g := by
      intro x hx
      apply H.maps_max
      rw [← IsLocalRing.map_maximalIdeal_of_surjective p Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hx
    have hg (r : R) (hr : r ≠ 0) : g (c r) ∈ H.D⁰ :=
      H.regular _ (regular_quotient hp (hreg r hr))
    obtain ⟨V, hV⟩ := basis_of_chart c g hmap H.height_le hg
    refine ⟨V, fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    apply H.injective
    simpa [g, p] using hV x hx
  choose V hV using hpiece
  exact topology_of_bases c V (completion_pow_comap (R := R)) fun x hx ↦ by
    rw [← Submodule.mem_bot (R := A), ← hzero, Submodule.mem_finsetInf]
    exact fun Q hQ ↦ hV ⟨Q, hQ⟩ x (hx ⟨Q, hQ⟩)
