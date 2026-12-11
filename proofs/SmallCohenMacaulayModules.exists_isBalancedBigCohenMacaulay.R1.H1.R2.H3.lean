import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R2
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Regular

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/SmallCohenMacaulayModules.exists_isSmallCohenMacaulay.variants.ringKrullDim_le_two.lean (via LTS Wiki)
namespace OMA.SmallCM2

open IsLocalRing RingTheory.Sequence

theorem exists_parameters (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ∃ rs : List R, IsSystemOfParameters R rs := by
  obtain ⟨s, hmin, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal R)
  refine ⟨s.toList, ?_, ?_⟩
  · rw [Finset.length_toList, ← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast hcard
  · simp only [Ideal.ofList, Finset.mem_toList, Finset.setOfPred_mem]
    refine le_antisymm ((inferInstance : (maximalIdeal R).IsPrime).radical_le_iff.mpr hmin.le) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun q ⟨hq, hp⟩ ↦ hmin.2 ⟨hp, hq⟩ (le_maximalIdeal hp.ne_top)

theorem exists_fullDim_minimalPrime (R : Type*) [CommRing R] [FiniteRingKrullDim R] :
    ∃ P ∈ minimalPrimes R, ringKrullDim (R ⧸ P) = ringKrullDim R := by
  let c := LTSeries.longestOf (PrimeSpectrum R)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (J := c.head.asIdeal) bot_le
  let p : PrimeSpectrum R := ⟨P, hP.1.1⟩
  refine ⟨P, hP, le_antisymm (ringKrullDim_quotient_le P) ?_⟩
  rw [ringKrullDim_quotient]
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (Set.Ici p)
  rw [← Order.coheight_eq_krullDim_Ici, Order.krullDim_eq_length_of_finiteDimensionalOrder]
  exact WithBot.coe_le_coe.mpr (Order.length_le_coheight (p := c) (x := p) hle)

theorem adicComplete_quotient (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (P : Ideal R) [IsLocalRing (R ⧸ P)] :
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective]
  apply (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) (R ⧸ P)).mpr
  refine (isAdicComplete_iff _ _).mpr ⟨inferInstance, AdicCompletion.of_surjective_iff.mp ?_⟩
  let q := (Ideal.Quotient.mkₐ R P).toLinearMap
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  intro z
  obtain ⟨v, hv⟩ := AdicCompletion.map_surjective (maximalIdeal R) hq z
  obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R v
  exact ⟨q a, (AdicCompletion.map_of (maximalIdeal R) q a).symm.trans hv⟩

def satPower {A : Type*} [CommRing A] (x y : A) (n : ℕ) : Ideal A where
  carrier := {a | ∃ k : ℕ, x ^ n ∣ y ^ k * a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨k, hk⟩ ⟨l, hl⟩ ↦ ⟨k + l, by
    convert dvd_add (hk.mul_left (y ^ l)) (hl.mul_left (y ^ k)) using 1; ring⟩
  smul_mem' c _ := fun ⟨k, hk⟩ ↦ ⟨k, by convert hk.mul_left c using 1; ring⟩

theorem satPower_antitone {A : Type*} [CommRing A] (x y : A) : Antitone (satPower x y) :=
  fun _ _ hij _ ⟨k, hk⟩ ↦ ⟨k, (pow_dvd_pow x hij).trans hk⟩

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- Artin–Rees: the subspace topology on the `y`-power torsion modulo `x` is discrete. -/
theorem exists_pow_inf_le_parameter {x y : A} (hs : IsSystemOfParameters A [x, y]) :
    ∃ n : ℕ, maximalIdeal A ^ n ⊓ satPower x y 1 ≤ Ideal.span {x} := by
  let I : Ideal A := Ideal.span {x}
  let J := satPower x y 1
  let C := I.colon (J : Set A)
  let F : ℕ →o Ideal A := ⟨fun k ↦ I.colon {y ^ k}, monotone_nat_of_le_succ fun k a ha ↦ by
    rw [Submodule.mem_colon_singleton] at ha ⊢
    simpa [pow_succ, ← mul_assoc, smul_eq_mul] using I.mul_mem_right y ha⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  have hy : y ^ k ∈ C := Submodule.mem_colon.mpr fun a ⟨j, hj⟩ ↦ by
    have := F.monotone (le_max_left j k) (Submodule.mem_colon_singleton.mpr
      (Ideal.mem_span_singleton.mpr (by simpa [mul_comm] using hj)))
    rw [← hk _ (le_max_right j k)] at this
    simpa [mul_comm] using Submodule.mem_colon_singleton.mp this
  have hr : maximalIdeal A ≤ C.radical := by
    rw [← hs.radical_eq, Ideal.radical_le_radical_iff, Ideal.ofList_cons, Ideal.ofList_singleton]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.le_radical
      (Submodule.mem_colon.mpr fun a _ ↦ I.mul_mem_right a (Ideal.mem_span_singleton_self x))))
      ((Ideal.span_singleton_le_iff_mem _).mpr ⟨k, hy⟩)
  obtain ⟨d, hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  obtain ⟨e, he⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal A) J
  specialize he (d + e) (by omega)
  simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel] at he
  exact ⟨d + e, he.le.trans ((mul_le_mul' hd inf_le_right).trans
    (Ideal.mul_le.mpr fun _ h _ ha ↦ Submodule.mem_colon.mp h _ ha))⟩

/-- A prime minimal over the first parameter cannot contain the second. -/
theorem exists_prime_separating_parameters {x y : A} (hs : IsSystemOfParameters A [x, y]) :
    ∃ p : Ideal A, p.IsPrime ∧ x ∈ p ∧ y ∉ p := by
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (hs.mem_maximalIdeal (r := x) (by simp)))
  refine ⟨p, hp.isPrime, hp.le (Ideal.mem_span_singleton_self x), fun hy ↦ ?_⟩
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
  rw [hpm.antisymm <| hs.radical_eq ▸ hp.isPrime.radical_le_iff.mpr (by
    simpa only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] using
      sup_le hp.le ((Ideal.span_singleton_le_iff_mem _).mpr hy))] at hht
  have hlen := hs.length_eq.trans_le (maximalIdeal_height_eq_ringKrullDim (R := A) ▸
    (show ((maximalIdeal A).height : WithBot ℕ∞) ≤ 1 by exact_mod_cast hht))
  norm_num at hlen

open scoped Pointwise in
/-- Once a saturated power is contained in `(x)`, the preceding saturated ideal
supports the parameter pair as a regular sequence. -/
theorem regular_satPower [IsDomain A] {x y : A} (hs : IsSystemOfParameters A [x, y]) {n : ℕ}
    (hsmall : satPower x y (n + 1) ≤ Ideal.span {x}) : IsRegular (satPower x y n) [x, y] := by
  obtain ⟨p, -, -, hp⟩ := exists_prime_separating_parameters
    (⟨hs.1, by simpa [sup_comm] using hs.2⟩ : IsSystemOfParameters A [y, x])
  have hx : x ≠ 0 := fun h ↦ hp (h ▸ p.zero_mem)
  have : Nontrivial (satPower x y n) :=
    ⟨⟨⟨x ^ n, 0, by simp⟩, 0, fun h ↦ pow_ne_zero n hx (congrArg Subtype.val h)⟩⟩
  refine (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal fun _ ↦ hs.mem_maximalIdeal).mpr
    (.cons ((show IsSMulRegular A x from fun _ _ h ↦ mul_left_cancel₀ hx h).submodule _ x)
      (.cons ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun a ha ↦ ?_) (.nil _ _)))
  obtain ⟨b, -, hba⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
  have heq : x * (b : A) = y * a := congrArg Subtype.val hba
  obtain ⟨k, c, hc⟩ := b.2
  have hnext : (a : A) ∈ satPower x y (n + 1) := ⟨k + 1, c, by
    linear_combination -y ^ k * heq + x * hc⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hsmall hnext)
  obtain ⟨l, e, he⟩ := hnext
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨d, l, e,
    mul_left_cancel₀ hx (by linear_combination -y ^ l * hd + he)⟩,
    Submodule.mem_top, Subtype.ext hd.symm⟩

/-- Localizing above the first parameter turns the second into a unit;
Krull intersection at this prime kills the intersection of the saturations. -/
theorem satPower_inf_eq_bot [IsDomain A] {x y : A} (hs : IsSystemOfParameters A [x, y]) :
    ⨅ n, satPower x y n = ⊥ := by
  refine bot_unique fun a ha ↦ ?_
  obtain ⟨p, hp, hx, hy⟩ := exists_prime_separating_parameters hs
  let B := Localization.AtPrime p
  let f := algebraMap A B
  have hall : f a ∈ ⨅ n : ℕ, maximalIdeal B ^ n := Ideal.mem_iInf.mpr fun n ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_iInf.mp ha n
    exact (Ideal.unit_mul_mem_iff_mem _
      (((IsLocalization.AtPrime.isUnit_to_map_iff B p y).mpr hy).pow k)).mp
      (Ideal.mem_of_dvd _ (by simpa only [map_pow, map_mul] using map_dvd f hk)
        (Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff B p x).mpr hx) n))
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top] at hall
  exact (FaithfulSMul.algebraMap_injective A B) (by simpa [f] using hall)

theorem stable_mod_power (D : ℕ → Ideal A) (hD : Antitone D) (k : ℕ) :
    ∃ j, ∀ n, j ≤ n → D j ⊔ maximalIdeal A ^ k = D n ⊔ maximalIdeal A ^ k := by
  have : IsArtinianRing (A ⧸ maximalIdeal A ^ k) := by
    cases k
    · have := Ideal.Quotient.subsingleton_iff.mpr (by simp : maximalIdeal A ^ 0 = ⊤)
      exact inferInstanceAs (IsArtinianRing (A ⧸ maximalIdeal A ^ 0))
    · exact quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _
        ⟨⟨inferInstance, Ideal.pow_le_self (by omega)⟩, fun _ ⟨_, h⟩ _ ↦ Ideal.IsPrime.le_of_pow_le h⟩
  let I := maximalIdeal A ^ k
  obtain ⟨j, hj⟩ := IsArtinian.monotone_stabilizes (⟨fun n ↦ (D n).map (Ideal.Quotient.mk I),
    fun _ _ h ↦ Ideal.map_mono (hD h)⟩ : ℕ →o (Ideal (A ⧸ I))ᵒᵈ)
  exact ⟨j, fun n hn ↦ by
    have h : (D j).map (Ideal.Quotient.mk I) = (D n).map _ := hj n hn
    simpa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, I] using
      congrArg (Ideal.comap (Ideal.Quotient.mk I)) h⟩

theorem mem_of_mem_sup_all_powers {J : Ideal A} {a : A}
    (ha : ∀ k : ℕ, a ∈ J ⊔ maximalIdeal A ^ k) : a ∈ J := by
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  apply (inferInstance : IsHausdorff (maximalIdeal A) (A ⧸ J)).haus
  intro k
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp (ha k)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add, SModEq.zero]
  simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using
    (Submodule.smul_mem_smul hc (show (1 : A ⧸ J) ∈ (⊤ : Submodule A (A ⧸ J)) from trivial))

/-- Chevalley: in a complete Noetherian local ring, a descending family of ideals with zero
intersection is eventually contained in each power of the maximal ideal. -/
theorem chevalley_ideals [IsAdicComplete (maximalIdeal A) A]
    (D : ℕ → Ideal A) (hD : Antitone D) (hzero : ⨅ n, D n = ⊥) (k : ℕ) :
    ∃ n, D n ≤ maximalIdeal A ^ k := by
  let m := maximalIdeal A
  choose j hj using stable_mod_power D hD
  let C (r : ℕ) := D (j r) ⊔ m ^ r
  have hC (r n : ℕ) : C r ≤ D n ⊔ m ^ r := by
    rw [show C r = D (max (j r) n) ⊔ m ^ r from hj r _ (le_max_left _ _)]
    exact sup_le_sup_right (hD (le_max_right _ _)) _
  have lift (r : ℕ) (a : C r) : ∃ b : C (r + 1), (a : A) - b ∈ m ^ r := by
    obtain ⟨b, hb, c, hc, eq⟩ := Submodule.mem_sup.mp (hC r (j (r + 1)) a.property)
    exact ⟨⟨b, Submodule.mem_sup_left hb⟩, by simpa [← eq] using hc⟩
  choose next hnext using lift
  refine ⟨j k, fun x hx ↦ ?_⟩
  let s : (i : ℕ) → C (k + i) :=
    Nat.rec (motive := fun i ↦ C (k + i)) ⟨x, Submodule.mem_sup_left hx⟩
      (fun i a ↦ next (k + i) a)
  have coherent {i l : ℕ} (h : i ≤ l) : (s i).val - (s l).val ∈ m ^ (k + i) := by
    induction l, h using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      simpa using (m ^ (k + i)).add_mem ih
        (Ideal.pow_le_pow_right (I := m) (Nat.add_le_add_left hl k) (hnext (k + l) (s l)))
  obtain ⟨L, hL⟩ := (inferInstance : IsPrecomplete m A).prec
    (f := fun i ↦ (s i).val) (fun {i l} h ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (coherent h))
  have limdiff (i : ℕ) : (s i).val - L ∈ m ^ i := by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL i
  have hz : L ∈ ⨅ n, D n := by
    refine (Submodule.mem_iInf _).mpr fun n ↦ mem_of_mem_sup_all_powers fun i ↦ ?_
    simpa using (D n ⊔ m ^ i).sub_mem ((sup_le_sup_left (Ideal.pow_le_pow_right
      (Nat.le_add_left _ _)) (D n)) (hC (k + i) n (s i).property))
      (Submodule.mem_sup_right (limdiff i))
  rw [hzero, Submodule.mem_bot] at hz
  have hi : (s k).val ∈ m ^ k := by simpa [hz] using limdiff k
  have h0 : (s 0).val - (s k).val ∈ m ^ k := by simpa using coherent (Nat.zero_le k)
  simpa [s] using (m ^ k).add_mem h0 hi

/-- Taking the image of a parameter list in a full-dimensional quotient preserves it. -/
theorem parameters_map_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (hd : ringKrullDim S = ringKrullDim R) {rs : List R} (hs : IsSystemOfParameters R rs) :
    IsSystemOfParameters S (rs.map f) := by
  constructor
  · rw [List.length_map, hd, hs.length_eq]
  · rw [← Ideal.map_ofList]
    refine le_antisymm ?_ ?_
    · apply (inferInstance : (maximalIdeal S).IsPrime).radical_le_iff.mpr
      rw [← map_maximalIdeal_of_surjective f hf]
      exact Ideal.map_mono (Ideal.le_radical.trans hs.radical_eq.le)
    · rw [← map_maximalIdeal_of_surjective f hf, ← hs.radical_eq]
      exact Ideal.map_radical_le f

end OMA.SmallCM2

open OMA.SmallCM2 IsLocalRing RingTheory.Sequence in
theorem OMA.exists_small_cm_dim_le_two :
    type_of% @SmallCohenMacaulayModules.exists_isSmallCohenMacaulay.variants.ringKrullDim_le_two := by
  intro R _ _ _ _ hd
  obtain ⟨rs, hs⟩ := exists_parameters R
  obtain ⟨P, hp, hdim⟩ := exists_fullDim_minimalPrime R
  have := hp.isPrime
  let f := Ideal.Quotient.mk P
  have : IsLocalRing (R ⧸ P) := .of_surjective' f Ideal.Quotient.mk_surjective
  have hs' := parameters_map_of_surjective f Ideal.Quotient.mk_surjective hdim hs
  have hlen : rs.length ≤ 2 := by exact_mod_cast hs.length_eq.trans_le hd
  match rs, hs, hs', hlen with
  | [], hs, _, _ => exact ⟨R, _, _, inferInstance, [], hs, .nil R R⟩
  | [x], hs, hs', _ =>
    refine ⟨R ⧸ P, _, _, inferInstance, [x], hs,
      (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal fun _ ↦ hs.mem_maximalIdeal).mpr
      ((isWeaklyRegular_singleton_iff _ _).mpr fun a b ↦ mul_left_cancel₀ (a := f x) fun h ↦ ?_)⟩
    have := hs'.length_eq
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hs'.radical_eq] at this
    simp [h] at this
  | [x, y], hs, hs', _ =>
    have : IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := adicComplete_quotient R P
    obtain ⟨k, hk⟩ := exists_pow_inf_le_parameter hs'
    obtain ⟨n, hn⟩ := chevalley_ideals _ (satPower_antitone _ _) (satPower_inf_eq_bot hs') k
    have : Module.Finite R (satPower (f x) (f y) n) := .trans (R ⧸ P) _
    exact ⟨_, _, _, this, _, hs, (AddEquiv.refl _).isRegular_congr (as := [x, y]) (bs := [f x, f y])
      (.cons (fun _ ↦ rfl) (.cons (fun _ ↦ rfl) .nil)) |>.mpr (regular_satPower hs'
      ((le_inf ((satPower_antitone _ _ n.le_succ).trans hn)
        (satPower_antitone _ _ (by omega))).trans hk))⟩
  | _ :: _ :: _ :: _, _, _, h => simp at h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/SmallCohenMacaulayModules.isBalancedBigCohenMacaulay_iff_isSmallCohenMacaulay.lean (via LTS Wiki)
namespace OMA.SmallCM

open IsLocalRing Module RingTheory.Sequence CategoryTheory Abelian
open scoped Pointwise

lemma ringKrullDim_quotient_succ_le_of_lt {R : Type*} [CommRing R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime] (hpq : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  have : Nonempty (PrimeSpectrum.zeroLocus (R := R) q) := ⟨⟨⟨q, inferInstance⟩, by simp⟩⟩
  have : Nonempty (PrimeSpectrum.zeroLocus (R := R) p) := ⟨⟨⟨p, inferInstance⟩, by simp⟩⟩
  rw [ringKrullDim_quotient, ringKrullDim_quotient, Order.krullDim_eq_iSup_length,
    Order.krullDim_eq_iSup_length, ← WithBot.coe_one, ← WithBot.coe_add,
    ENat.iSup_add, WithBot.coe_le_coe, iSup_le_iff]
  intro l
  let p₀ : PrimeSpectrum.zeroLocus (R := R) p := ⟨⟨p, inferInstance⟩, by simp⟩
  let l' : LTSeries (PrimeSpectrum.zeroLocus (R := R) p) :=
    l.map (fun x => ⟨x.1, hpq.le.trans x.2⟩) (fun _ _ h => h)
  have hlt : p₀ < l'.head := hpq.trans_le l.head.2
  have hlen : l.length = l'.length := rfl
  rw [hlen]
  exact le_trans (by simp)
    (le_iSup (fun s : LTSeries (PrimeSpectrum.zeroLocus (R := R) p) => (s.length : ℕ∞))
      (l'.cons p₀ hlt))

lemma length_le_ringKrullDim_quotient_of_isAssociatedPrime
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hreg : IsRegular M rs)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R)
    {p : Ideal R} (hp : IsAssociatedPrime p M) :
    (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction rs generalizing M p with
  | nil =>
    have := hp.isPrime
    simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)
  | cons x rs' ih =>
    rw [isRegular_cons_iff] at hreg
    obtain ⟨hxreg, hreg'⟩ := hreg
    have hxmem : x ∈ maximalIdeal R := hmem x List.mem_cons_self
    have hmem' : ∀ r ∈ rs', r ∈ maximalIdeal R :=
      fun r hr => hmem r (List.mem_cons_of_mem x hr)
    obtain ⟨hp_prime, m, hm_eq⟩ := (isAssociatedPrime_iff).mp hp
    have hm_ne : m ≠ 0 := by
      intro h0
      apply hp_prime.ne_top
      rw [hm_eq, h0, Submodule.colon_singleton_zero]
    have hxp : x ∉ p := by
      intro hx
      have hxm : x • m = 0 := by
        rw [hm_eq, Submodule.mem_colon_singleton, Submodule.mem_bot] at hx
        exact hx
      exact hm_ne (hxreg (hxm.trans (smul_zero x).symm))
    let N : Submodule R M :=
      { carrier := {y : M | ∀ a ∈ p, a • y = 0}
        add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun _ _ => smul_zero _
        smul_mem' := fun c y hy a ha => by rw [smul_comm, hy a ha, smul_zero] }
    have : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
    have hm_mem : m ∈ N := fun a ha => by
      rw [hm_eq, Submodule.mem_colon_singleton, Submodule.mem_bot] at ha
      exact ha
    have : Nontrivial N := ⟨⟨⟨m, hm_mem⟩, 0, fun h => hm_ne (congrArg Subtype.val h)⟩⟩
    have : Nontrivial (QuotSMulTop x N) := nontrivial_quotSMulTop_of_mem_maximalIdeal N hxmem
    let f : QuotSMulTop x N →ₗ[R] QuotSMulTop x M := QuotSMulTop.map x N.subtype
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      induction u using Submodule.Quotient.induction_on with | _ y =>
      rw [QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists] at hu
      obtain ⟨z, -, hz⟩ := hu
      have hzN : z ∈ N := by
        intro a ha
        apply hxreg
        dsimp only
        rw [smul_comm, hz, Submodule.coe_subtype, y.2 a ha, smul_zero]
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨⟨z, hzN⟩, trivial, Subtype.ext hz⟩
    obtain ⟨q, hq⟩ := associatedPrimes.nonempty R (QuotSMulTop x N)
    have hqM : IsAssociatedPrime q (QuotSMulTop x M) := hq.map_of_injective f hf_inj
    have hpq_le : p ≤ q := by
      intro a ha
      apply hq.annihilator_le
      rw [Submodule.mem_annihilator]
      intro u
      induction u using Submodule.Quotient.induction_on with | _ y =>
      intro _
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have : a • y = 0 := Subtype.ext (y.2 a ha)
      rw [this]
      exact Submodule.zero_mem _
    have hxq : x ∈ q := by
      apply hq.annihilator_le
      rw [Submodule.mem_annihilator]
      intro u
      induction u using Submodule.Quotient.induction_on with | _ y =>
      intro _
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul y x ⊤ trivial
    have hpq : p < q := lt_of_le_of_ne hpq_le (fun h => hxp (h ▸ hxq))
    have ih_res := ih hreg' hmem' hqM
    have : p.IsPrime := hp_prime
    have : q.IsPrime := hq.isPrime
    have hdim := ringKrullDim_quotient_succ_le_of_lt hpq
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih_res le_rfl).trans hdim

set_option maxHeartbeats 800000 in
lemma exists_isRegular_quotSMulTop_cat
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Small.{w} R]
    (M : ModuleCat.{w} R) [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) {m : ℕ}
    (hdep : ∃ rs : List R, rs.length = m + 1 ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular M rs) :
    ∃ rs' : List R, rs'.length = m ∧ (∀ r ∈ rs', r ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) rs' := by
  have : Nontrivial M := by
    obtain ⟨rs, -, -, hreg⟩ := hdep
    exact hreg.nontrivial
  have : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  have hsmul_lt : maximalIdeal R • (⊤ : Submodule R M) < ⊤ :=
    lt_top_iff_ne_top.mpr
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm
  have hsmul_lt' : maximalIdeal R • (⊤ : Submodule R (QuotSMulTop x M)) < ⊤ :=
    lt_top_iff_ne_top.mpr
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm
  let N : ModuleCat.{w} R := ModuleCat.of R (Shrink.{w} (R ⧸ maximalIdeal R))
  have h_tfae1 := (ModuleCat.exists_isRegular_tfae (maximalIdeal R) (m + 1) M hsmul_lt).out 3 1
  have h_ext : ∀ i < m + 1, Subsingleton (Ext N M i) := h_tfae1.mp hdep
  have h_ext' : ∀ i < m, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' N hxreg.smulShortComplex_shortExact) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  have h_tfae2 :=
    (ModuleCat.exists_isRegular_tfae (maximalIdeal R) m
      (ModuleCat.of R (QuotSMulTop x M)) hsmul_lt').out 1 3
  exact h_tfae2.mp h_ext'

lemma exists_isRegular_quotSMulTop
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) {m : ℕ}
    (hdep : ∃ rs : List R, rs.length = m + 1 ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular M rs) :
    ∃ rs' : List R, rs'.length = m ∧ (∀ r ∈ rs', r ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) rs' := by
  have : Small.{max u v} R := ⟨⟨ULift.{max u v, u} R, ⟨Equiv.ulift.symm⟩⟩⟩
  let e : ULift.{u} M ≃ₗ[R] M := ULift.moduleEquiv
  have : Module.Finite R (ULift.{u} M) := Module.Finite.equiv e.symm
  obtain ⟨rs, hrs_len, hrs_mem, hrs_reg⟩ := hdep
  have hrs_reg_u : IsRegular (ULift.{u} M) rs := (e.symm.isRegular_congr rs).mp hrs_reg
  have hxreg_u : IsSMulRegular (ULift.{u} M) x := (e.symm.isSMulRegular_congr x).mp hxreg
  obtain ⟨rs', hrs'_len, hrs'_mem, hrs'_reg⟩ :=
    exists_isRegular_quotSMulTop_cat (ModuleCat.of R (ULift.{u} M)) hx hxreg_u
      ⟨rs, hrs_len, hrs_mem, hrs_reg_u⟩
  exact ⟨rs', hrs'_len, hrs'_mem, ((QuotSMulTop.congr x e).isRegular_congr rs').mp hrs'_reg⟩

lemma supportDim_le_supportDim_quot_ofList_add_length
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ts : List R) (hts : ∀ t ∈ ts, t ∈ maximalIdeal R) :
    supportDim R M ≤ supportDim R (M ⧸ (Ideal.ofList ts • (⊤ : Submodule R M))) + ts.length := by
  induction ts generalizing M with
  | nil =>
    rw [Ideal.ofList_nil, Submodule.bot_smul, List.length_nil, Nat.cast_zero, add_zero]
    exact (supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)).symm.le
  | cons y ts' ih =>
    have hy : y ∈ maximalIdeal R := hts y List.mem_cons_self
    have hts' : ∀ t ∈ ts', t ∈ maximalIdeal R := fun t ht => hts t (List.mem_cons_of_mem y ht)
    have h1 := supportDim_le_supportDim_quotSMulTop_succ (M := M) hy
    have h2 := ih (M := QuotSMulTop y M) hts'
    have h3 : supportDim R (M ⧸ (Ideal.ofList (y :: ts') • (⊤ : Submodule R M))) =
        supportDim R (QuotSMulTop y M ⧸ (Ideal.ofList ts' • (⊤ : Submodule R (QuotSMulTop y M)))) :=
      supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M y ts')
    rw [h3]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact h1.trans (by simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right h2 1)

lemma isRegular_of_supportDim_quot_add_length_le
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (ss : List R) (hss : ∀ s ∈ ss, s ∈ maximalIdeal R)
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (n : ℕ)
    (hdep : ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular M rs)
    (hquot : supportDim R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) + ss.length ≤ n) :
    IsRegular M ss := by
  induction ss generalizing M n with
  | nil =>
    obtain ⟨rs, -, -, hreg⟩ := hdep
    have := hreg.nontrivial
    exact IsRegular.nil R M
  | cons x ss' ih =>
    have hx : x ∈ maximalIdeal R := hss x List.mem_cons_self
    have hss' : ∀ s ∈ ss', s ∈ maximalIdeal R := fun s hs => hss s (List.mem_cons_of_mem x hs)
    have hM_nt : Nontrivial M := by
      obtain ⟨rs, -, -, hreg⟩ := hdep
      exact hreg.nontrivial
    have := hM_nt
    have hQ_nt : Nontrivial (M ⧸ (Ideal.ofList (x :: ss') • (⊤ : Submodule R M))) := by
      rw [Submodule.Quotient.nontrivial_iff]
      refine Ne.symm (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator ?_)
      exact (Ideal.span_le.mpr hss).trans (maximalIdeal_le_jacobson _)
    have hne_bot :
        supportDim R (M ⧸ (Ideal.ofList (x :: ss') • (⊤ : Submodule R M))) ≠ ⊥ :=
      (supportDim_ne_bot_iff_nontrivial R _).mpr hQ_nt
    have hEqQ :
        supportDim R (M ⧸ (Ideal.ofList (x :: ss') • (⊤ : Submodule R M))) =
          supportDim R (QuotSMulTop x M ⧸ (Ideal.ofList ss' • (⊤ : Submodule R (QuotSMulTop x M)))) :=
      supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x ss')
    cases n with
    | zero =>
      exfalso
      cases hval : supportDim R (M ⧸ (Ideal.ofList (x :: ss') • (⊤ : Submodule R M))) with
      | bot => exact hne_bot hval
      | coe a =>
        rw [hval] at hquot
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hquot
        have h' : a + (ss'.length + 1 : ℕ∞) ≤ 0 := WithBot.coe_le_coe.mp hquot
        have : (ss'.length + 1 : ℕ∞) ≤ 0 := le_trans le_add_self h'
        have : ss'.length + 1 ≤ 0 := by exact_mod_cast this
        omega
    | succ m =>
      have hquot' :
          supportDim R (QuotSMulTop x M ⧸ (Ideal.ofList ss' • (⊤ : Submodule R (QuotSMulTop x M)))) +
            ss'.length ≤ m := by
        cases hval : supportDim R (M ⧸ (Ideal.ofList (x :: ss') • (⊤ : Submodule R M))) with
        | bot => exact False.elim (hne_bot hval)
        | coe a =>
          rw [← hEqQ, hval]
          rw [hval] at hquot
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hquot ⊢
          have hq1 : ((a + (ss'.length : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤
              ((m + 1 : ℕ∞) : WithBot ℕ∞) := by
            simpa only [WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_one, add_assoc] using hquot
          rw [WithBot.coe_le_coe] at hq1
          have hq2 := (ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp hq1
          simpa only [WithBot.coe_add, WithBot.coe_natCast] using WithBot.coe_le_coe.mpr hq2
      have hdim' : supportDim R (QuotSMulTop x M) ≤ m :=
        (supportDim_le_supportDim_quot_ofList_add_length (M := QuotSMulTop x M) ss' hss').trans hquot'
      have hxreg : IsSMulRegular M x := by
        by_contra hnot
        have hxmem_union : x ∈ ⋃ p ∈ associatedPrimes R M, p := by
          rw [biUnion_associatedPrimes_eq_compl_regular R M]
          exact hnot
        rw [Set.mem_iUnion₂] at hxmem_union
        obtain ⟨p, hp, hxp⟩ := hxmem_union
        obtain ⟨rs, hrs_len, hrs_mem, hrs_reg⟩ := hdep
        have hlen_le : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
          rw [← hrs_len]
          exact length_le_ringKrullDim_quotient_of_isAssociatedPrime rs hrs_reg hrs_mem hp
        have hsub : PrimeSpectrum.zeroLocus (R := R) p ⊆ support R (QuotSMulTop x M) := by
          intro q hq
          rw [support_quotSMulTop, Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
            Set.singleton_subset_iff]
          have hle : (⟨p, hp.isPrime⟩ : PrimeSpectrum R) ≤ q := hq
          refine ⟨mem_support_mono hle ?_, hq hxp⟩
          exact mem_support_iff_of_finite.mpr
            ((Submodule.annihilator_top (R := R) (M := M)) ▸ hp.annihilator_le)
        have hkrull_le : ringKrullDim (R ⧸ p) ≤ supportDim R (QuotSMulTop x M) := by
          rw [ringKrullDim_quotient, supportDim]
          exact Order.krullDim_le_of_strictMono (fun a => ⟨a.1, hsub a.2⟩) (fun _ _ h => h)
        have hbad : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) :=
          hlen_le.trans (hkrull_le.trans hdim')
        have hbad' : m + 1 ≤ m := by exact_mod_cast hbad
        omega
      have hdep' := exists_isRegular_quotSMulTop hx hxreg hdep
      exact IsRegular.cons hxreg (ih hss' m hdep' hquot')

lemma supportDim_quot_ofList_le_zero_of_isSystemOfParameters
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {ss : List R} (hss : IsSystemOfParameters R ss) :
    supportDim R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) ≤ 0 := by
  have hsub : Subsingleton (support R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M)))) := by
    refine ⟨fun p q => ?_⟩
    have hp_ann : annihilator R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) ≤ p.1.asIdeal :=
      mem_support_iff_of_finite.mp p.2
    have hq_ann : annihilator R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) ≤ q.1.asIdeal :=
      mem_support_iff_of_finite.mp q.2
    have hof_le : Ideal.ofList ss ≤ annihilator R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) := by
      intro r hr
      rw [mem_annihilator]
      intro u
      induction u using Submodule.Quotient.induction_on with | _ y =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have : r • (⊤ : Submodule R M) ≤ Ideal.ofList ss • (⊤ : Submodule R M) := by
        rw [← Submodule.ideal_span_singleton_smul]
        exact Submodule.smul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr))
      exact this (Submodule.smul_mem_pointwise_smul y r ⊤ trivial)
    have hp_rad : maximalIdeal R ≤ p.1.asIdeal := by
      rw [← hss.radical_eq]
      exact p.1.isPrime.isRadical.radical_le_iff.mpr (hof_le.trans hp_ann)
    have hq_rad : maximalIdeal R ≤ q.1.asIdeal := by
      rw [← hss.radical_eq]
      exact q.1.isPrime.isRadical.radical_le_iff.mpr (hof_le.trans hq_ann)
    have hp_eq : p.1.asIdeal = maximalIdeal R :=
      le_antisymm (le_maximalIdeal p.1.isPrime.ne_top) hp_rad
    have hq_eq : q.1.asIdeal = maximalIdeal R :=
      le_antisymm (le_maximalIdeal q.1.isPrime.ne_top) hq_rad
    exact Subtype.ext (PrimeSpectrum.ext (hp_eq.trans hq_eq.symm))
  exact Order.krullDim_nonpos_of_subsingleton

open SmallCohenMacaulayModules in
lemma balanced_of_small {R M : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : IsSmallCohenMacaulay R M) : IsBalancedBigCohenMacaulay R M := by
  obtain ⟨rs₀, hrs₀, hreg₀⟩ := hM.exists_isRegular
  refine ⟨Module.smul_top_ne_top_of_isRegular hrs₀ hreg₀, fun ss hss => ?_⟩
  have hlen : ss.length = rs₀.length := by
    have h := hss.length_eq.trans hrs₀.length_eq.symm
    exact_mod_cast h
  have hq0 := OMA.SmallCM.supportDim_quot_ofList_le_zero_of_isSystemOfParameters (M := M) hss
  refine OMA.SmallCM.isRegular_of_supportDim_quot_add_length_le ss
    (fun _ hr => hss.mem_maximalIdeal hr) rs₀.length
    ⟨rs₀, rfl, fun _ hr => hrs₀.mem_maximalIdeal hr, hreg₀⟩ ?_
  calc Module.supportDim R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) + (ss.length : WithBot ℕ∞)
      ≤ 0 + (rs₀.length : WithBot ℕ∞) := by
        rw [hlen]
        exact add_le_add hq0 le_rfl
    _ = (rs₀.length : WithBot ℕ∞) := zero_add _

end OMA.SmallCM

open SmallCohenMacaulayModules IsLocalRing in
theorem OMA.solution : OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R2.H3 := by
  intro B _ _ _ _ hdim
  obtain ⟨W, _, _, hsmall⟩ := OMA.exists_small_cm_dim_le_two B hdim
  have : Module.Finite B W := hsmall.finite
  exact ⟨W, inferInstance, inferInstance, OMA.SmallCM.balanced_of_small hsmall⟩
