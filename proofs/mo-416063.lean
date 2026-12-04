import OMAStatements.S_mo_416063

/-!
# Disproof of mo-416063

Source: https://mathoverflow.net/questions/416063
Credit: @kent234535

Counterexample:
- `R = ℚ`, `G = DihedralGroup 0` (the infinite dihedral group `D_∞`),
- `H = ker(parityHom : D_∞ →* ℤˣ) ≅ ℤ` (index 2 in `D_∞`),
- `X = ℚ` as the trivial left `ℚ[D_∞]`-module via augmentation.

`ℚ[D_∞]` is left Noetherian (finite module over `ℚ[H] ≅ ℚ[t, t⁻¹]`), `X` is cyclic,
`0 → ℚ[D_∞] e₁ → ℚ[D_∞] e₀ → ℚ → 0` (with idempotents `e₀ = (1+s)/2`, `e₁ = (1-ts)/2`)
is a length-1 projective resolution of `ℚ` over `ℚ[D_∞]` with `Hom(ℚ[D_∞] e₁, ℚ) = 0`,
so `Ext^i_{ℚ[D_∞]}(ℚ, ℚ) = 0` for all `i ≥ 1`.
Yet over `ℚ[H]`, the short exact sequence `0 → ℚ[H] →[·(t-1)] ℚ[H] → ℚ → 0` does not
split, so `Ext^1_{ℚ[H]}(ℚ, ℚ) ≠ 0`.
-/

open CategoryTheory Abelian

namespace OMA.P_mo_416063

abbrev G := DihedralGroup 0
abbrev A := MonoidAlgebra ℚ G

def ofZ (k : ℤ) : ZMod 0 := k
def toZ (k : ZMod 0) : ℤ := k

lemma ofZ_toZ (k : ZMod 0) : ofZ (toZ k) = k := rfl
lemma toZ_ofZ (k : ℤ) : toZ (ofZ k) = k := rfl
lemma ofZ_add (a b : ℤ) : ofZ (a + b) = ofZ a + ofZ b := rfl
lemma ofZ_sub (a b : ℤ) : ofZ (a - b) = ofZ a - ofZ b := rfl
lemma ofZ_neg (a : ℤ) : ofZ (-a) = -ofZ a := rfl

def rInt (k : ℤ) : G := DihedralGroup.r (ofZ k)

lemma rInt_inj : Function.Injective rInt := by
  intro a b h
  dsimp [rInt] at h
  have h' : ofZ a = ofZ b := by injection h
  exact congrArg toZ h'

lemma rInt_mul (a b : ℤ) : rInt a * rInt b = rInt (a + b) := rfl

def parityHom : G →* ℤˣ where
  toFun
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]

def H : Subgroup G := parityHom.ker

lemma sr_not_mem_H (k : ZMod 0) : DihedralGroup.sr k ∉ H := by
  intro hk
  rw [H, MonoidHom.mem_ker] at hk
  change parityHom (DihedralGroup.sr k) = 1 at hk
  simp [parityHom] at hk
  cases hk

instance : H.FiniteIndex := by
  have : Finite (G ⧸ H) := Finite.of_injective _ (QuotientGroup.kerLift_injective parityHom)
  rw [Subgroup.finiteIndex_iff, Subgroup.index_eq_card]
  exact Nat.card_pos.ne'

abbrev B := MonoidAlgebra ℚ H

def multZToH : Multiplicative ℤ →* H where
  toFun k := ⟨rInt (Multiplicative.toAdd k), rfl⟩
  map_one' := by ext; rfl
  map_mul' a b := by
    ext
    change rInt (Multiplicative.toAdd (a * b)) =
      rInt (Multiplicative.toAdd a) * rInt (Multiplicative.toAdd b)
    rw [toAdd_mul, rInt_mul]

def multZEquivH : Multiplicative ℤ ≃* H where
  toEquiv :=
    { toFun := multZToH
      invFun h := match h with
        | ⟨.r k, _⟩ => Multiplicative.ofAdd (toZ k)
        | ⟨.sr k, hk⟩ => absurd hk (sr_not_mem_H k)
      left_inv k := rfl
      right_inv h := by
        rcases h with ⟨x, hx⟩
        cases x with
        | r k => rfl
        | sr k => exact absurd hx (sr_not_mem_H k) }
  map_mul' := multZToH.map_mul

noncomputable def laurentSurj : MvPolynomial (Fin 2) ℚ →+* MonoidAlgebra ℚ (Multiplicative ℤ) :=
  (MvPolynomial.aeval
    ![MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)),
      MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd (-1 : ℤ))]).toRingHom

lemma laurentSurj_of (k : Multiplicative ℤ) :
    ∃ m : MvPolynomial (Fin 2) ℚ, laurentSurj m = MonoidAlgebra.of ℚ (Multiplicative ℤ) k := by
  have hk : ∀ z : ℤ, ∃ m : MvPolynomial (Fin 2) ℚ,
      laurentSurj m = MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd z) := by
    intro z
    rcases le_or_gt 0 z with hz | hz
    · lift z to ℕ using hz
      refine ⟨(MvPolynomial.X 0) ^ z, ?_⟩
      have hx0 : laurentSurj (MvPolynomial.X 0) =
          MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) := by
        simp [laurentSurj]
      induction z with
      | zero => simp; rfl
      | succ n ihn =>
        rw [pow_succ, map_mul, ihn, hx0, ← map_mul, ← ofAdd_add]
        push_cast; rfl
    · have hz' : 0 ≤ -z := by omega
      lift -z to ℕ using hz' with n hn
      refine ⟨(MvPolynomial.X 1) ^ n, ?_⟩
      have hz_eq : z = -(n : ℤ) := by omega
      rw [hz_eq]
      have hx1 : laurentSurj (MvPolynomial.X 1) =
          MonoidAlgebra.of ℚ (Multiplicative ℤ) (Multiplicative.ofAdd (-1 : ℤ)) := by
        simp [laurentSurj]
      clear hn hz hz_eq
      induction n with
      | zero => simp; rfl
      | succ m ihm =>
        rw [pow_succ, map_mul, ihm, hx1, ← map_mul, ← ofAdd_add]
        congr 1; push_cast; ring
  exact hk (Multiplicative.toAdd k)

lemma laurentSurj_surjective : Function.Surjective laurentSurj := by
  intro f
  induction f using MonoidAlgebra.induction_on with
  | of m => exact laurentSurj_of m
  | add x y hx hy =>
    rcases hx with ⟨px, rfl⟩
    rcases hy with ⟨py, rfl⟩
    exact ⟨px + py, map_add _ _ _⟩
  | smul q x hx =>
    rcases hx with ⟨px, rfl⟩
    refine ⟨MvPolynomial.C q * px, ?_⟩
    rw [map_mul]
    simp only [laurentSurj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      Algebra.smul_def]

noncomputable def bEquivLaurent : MonoidAlgebra ℚ (Multiplicative ℤ) ≃+* B :=
  MonoidAlgebra.mapDomainRingEquiv ℚ multZEquivH

instance : IsNoetherianRing B := by
  have h1 : IsNoetherianRing (MonoidAlgebra ℚ (Multiplicative ℤ)) :=
    isNoetherianRing_of_surjective _ _ laurentSurj laurentSurj_surjective
  exact isNoetherianRing_of_surjective _ _ bEquivLaurent.toRingHom bEquivLaurent.surjective

noncomputable def ι : B →+* A := MonoidAlgebra.mapDomainRingHom ℚ H.subtype

instance : IsNoetherianRing A := by
  let modBA : Module B A := RingHom.toModule ι
  letI := modBA
  have hfg : @Submodule.FG B A _ _ modBA ⊤ := by
    refine ⟨{1, MonoidAlgebra.of ℚ G (DihedralGroup.sr 0)}, ?_⟩
    rw [eq_top_iff]
    suffices hspan : ∀ a : A, a ∈ @Submodule.span B A _ _ modBA
        (({1, MonoidAlgebra.of ℚ G (DihedralGroup.sr 0)} : Finset A) : Set A) from
      fun a _ => hspan a
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      cases g with
      | r k =>
        have h1 : MonoidAlgebra.of ℚ G (DihedralGroup.r k) =
            (MonoidAlgebra.of ℚ H ⟨DihedralGroup.r k, rfl⟩) • (1 : A) := by
          change MonoidAlgebra.of ℚ G (DihedralGroup.r k) =
            ι (MonoidAlgebra.of ℚ H ⟨DihedralGroup.r k, rfl⟩) * 1
          simp [ι, MonoidAlgebra.of_apply]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      | sr k =>
        have hmul : DihedralGroup.r (-k) * DihedralGroup.sr 0 = DihedralGroup.sr k := by
          simp [DihedralGroup.r_mul_sr]
        have h1 : MonoidAlgebra.of ℚ G (DihedralGroup.sr k) =
            (MonoidAlgebra.of ℚ H ⟨DihedralGroup.r (-k), rfl⟩) •
              MonoidAlgebra.of ℚ G (DihedralGroup.sr 0) := by
          change MonoidAlgebra.of ℚ G (DihedralGroup.sr k) =
            ι (MonoidAlgebra.of ℚ H ⟨DihedralGroup.r (-k), rfl⟩) *
              MonoidAlgebra.of ℚ G (DihedralGroup.sr 0)
          simp [ι, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, hmul]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | smul q x hx =>
      have h1 : q • x = (q • (1 : B)) • x := by
        change q • x = ι (q • (1 : B)) * x
        have hq : ι (q • (1 : B)) = q • (1 : A) := by
          calc ι (q • (1 : B)) = ι (MonoidAlgebra.single 1 q) := by
                rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            _ = MonoidAlgebra.single (1 : G) q := by
                simp [ι, MonoidAlgebra.mapDomainRingHom_apply]
            _ = q • (1 : A) := by
                rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hq, smul_mul_assoc, one_mul]
      rw [h1]
      exact Submodule.smul_mem _ _ hx
  have hfin : Module.Finite B A := ⟨hfg⟩
  have hnoethBA : IsNoetherian B A := inferInstance
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let IB : Submodule B A :=
    { carrier := (I : Set A)
      add_mem' := fun ha hb => I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun b x hx => I.mul_mem_left (ι b) hx }
  have hIB : IB.FG := IsNoetherian.noetherian IB
  rcases hIB with ⟨S, hS⟩
  refine ⟨S, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ IB := by rw [← hS]; exact Submodule.subset_span hx
    exact hx'
  · intro x hx
    have hx' : x ∈ Submodule.span B (S : Set A) := by rw [hS]; exact hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul b y _ hy =>
      change ι b * y ∈ Submodule.span A (S : Set A)
      exact Submodule.smul_mem _ (ι b) hy

noncomputable def augAlg : A →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ)

noncomputable def aug : A →+* ℚ := augAlg.toRingHom

lemma aug_of (g : G) : aug (MonoidAlgebra.of ℚ G g) = 1 := by
  simp [aug, augAlg]

lemma aug_smul (q : ℚ) (a : A) : aug (q • a) = q * aug a := by
  change augAlg (q • a) = q * augAlg a
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  rfl

noncomputable def augH : B →+* ℚ := aug.comp ι

structure TrivialMod where
  val : ℚ

lemma TrivialMod.ext {x y : TrivialMod} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup TrivialMod :=
  Equiv.addCommGroup ⟨TrivialMod.val, TrivialMod.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

noncomputable instance : Module A TrivialMod where
  smul a x := ⟨aug a * x.val⟩
  one_smul x := by apply TrivialMod.ext; change aug 1 * x.val = x.val; simp [map_one]
  mul_smul a b x := by
    apply TrivialMod.ext
    change aug (a * b) * x.val = aug a * (aug b * x.val)
    simp [map_mul, mul_assoc]
  smul_zero a := by apply TrivialMod.ext; change aug a * 0 = 0; ring
  smul_add a x y := by
    apply TrivialMod.ext
    change aug a * (x.val + y.val) = aug a * x.val + aug a * y.val
    ring
  add_smul a b x := by
    apply TrivialMod.ext
    change aug (a + b) * x.val = aug a * x.val + aug b * x.val
    simp [map_add, add_mul]
  zero_smul x := by
    apply TrivialMod.ext
    change aug 0 * x.val = 0
    simp

instance : Module.Finite A TrivialMod := by
  refine ⟨⟨{⟨1⟩}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have h : x = (x.val • (1 : A)) • ⟨1⟩ := by
    apply TrivialMod.ext
    change x.val = aug (x.val • (1 : A)) * 1
    rw [aug_smul, map_one, mul_one, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

-- Telescoping difference operator on ℤ →₀ ℚ: (Δ f) k = f (k - 1) - f k
noncomputable def diffZ : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) where
  toFun f := f.mapDomain (· + 1) - f
  map_add' f g := by ext k; simp [Finsupp.mapDomain_add]; ring
  map_smul' c f := by ext k; simp [Finsupp.mapDomain_smul]; ring

noncomputable def sumZ : (ℤ →₀ ℚ) →ₗ[ℚ] ℚ where
  toFun f := f.sum fun _ q => q
  map_add' f g := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  map_smul' c f := by simp [Finsupp.sum_smul_index', Finsupp.mul_sum]

lemma sumZ_diffZ (f : ℤ →₀ ℚ) : sumZ (diffZ f) = 0 := by
  simp only [sumZ, diffZ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  have hs : (f.mapDomain (· + 1)).sum (fun _ q => q) = f.sum (fun _ q => q) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  have hn : (-f).sum (fun _ q => q) = - f.sum (fun _ q => q) := by
    rw [Finsupp.sum_neg_index (fun _ => rfl), Finsupp.sum_neg]
  rw [hs, hn, add_neg_cancel]

lemma diffZ_injective : Function.Injective diffZ := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let m := f.support.min' hsupp
  have hm_mem : m ∈ f.support := Finset.min'_mem f.support hsupp
  have hm_ne : f m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
  have hm1 : f (m - 1) = 0 := by
    by_contra h
    have hmem : m - 1 ∈ f.support := Finsupp.mem_support_iff.mpr h
    have hle := Finset.min'_le f.support (m - 1) hmem
    omega
  have hval := congr_arg (fun g : ℤ →₀ ℚ => g m) hf
  simp only [diffZ, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.coe_zero, Pi.zero_apply] at hval
  have hmd : (f.mapDomain (· + 1)) m = f (m - 1) := by
    calc (f.mapDomain (· + 1)) m = (f.mapDomain (· + 1)) ((m - 1) + 1) := by ring_nf
    _ = f (m - 1) := Finsupp.mapDomain_apply (add_left_injective (1 : ℤ)) f (m - 1)
  rw [hmd, hm1, zero_sub, neg_eq_zero] at hval
  exact hm_ne hval

lemma diffZ_exact (g : ℤ →₀ ℚ) (hg : sumZ g = 0) : ∃ f : ℤ →₀ ℚ, diffZ f = g := by
  by_cases hemp : g.support = ∅
  · refine ⟨0, ?_⟩
    rw [Finsupp.support_eq_empty.mp hemp, map_zero]
  · have hne : g.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let lo := g.support.min' hne
    let hi := g.support.max' hne
    let S := Finset.Icc lo hi
    let f : ℤ →₀ ℚ := Finsupp.onFinset S (fun k => - (g.support.filter (· ≤ k)).sum g) (by
      intro k hk
      rw [Finset.mem_Icc]
      by_contra hnot
      rw [not_and_or] at hnot
      apply hk
      rcases hnot with hlt | hgt
      · have hfilt : g.support.filter (· ≤ k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i hi_mem hle
          have := Finset.min'_le g.support i hi_mem
          omega
        simp [hfilt]
      · have hfilt : g.support.filter (· ≤ k) = g.support := by
          rw [Finset.filter_eq_self]
          intro i hi_mem
          have := Finset.le_max' g.support i hi_mem
          omega
        rw [hfilt]
        have hsum : g.support.sum g = sumZ g := rfl
        rw [hsum, hg, neg_zero])
    refine ⟨f, ?_⟩
    ext k
    simp only [diffZ, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_sub, Pi.sub_apply]
    have hmd : (f.mapDomain (· + 1)) k = f (k - 1) := by
      calc (f.mapDomain (· + 1)) k = (f.mapDomain (· + 1)) ((k - 1) + 1) := by ring_nf
      _ = f (k - 1) := Finsupp.mapDomain_apply (add_left_injective (1 : ℤ)) f (k - 1)
    rw [hmd]
    have hfval : ∀ m : ℤ, f m = - (g.support.filter (· ≤ m)).sum g := fun m => rfl
    rw [hfval (k - 1), hfval k]
    by_cases hk : k ∈ g.support
    · have hsplit : g.support.filter (· ≤ k) = insert k (g.support.filter (· ≤ k - 1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, by omega⟩
        · rintro (rfl | ⟨hi, hle⟩)
          · exact ⟨hk, le_refl _⟩
          · exact ⟨hi, by omega⟩
      have hnotin : k ∉ g.support.filter (· ≤ k - 1) := by simp
      rw [hsplit, Finset.sum_insert hnotin]
      ring
    · have hsame : g.support.filter (· ≤ k) = g.support.filter (· ≤ k - 1) := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hle⟩
          refine ⟨hi, ?_⟩
          have hne' : i ≠ k := fun h => hk (h ▸ hi)
          omega
        · rintro ⟨hi, hle⟩
          exact ⟨hi, by omega⟩
      have hgk : g k = 0 := Finsupp.notMem_support_iff.mp hk
      rw [hsame, hgk]
      ring

-- Explicit elements s, t, e₀, e₁ in A
noncomputable def sA : A := MonoidAlgebra.of ℚ G (DihedralGroup.sr 0)
noncomputable def tA : A := MonoidAlgebra.of ℚ G (rInt 1)
noncomputable def e₀ : A := (1 / 2 : ℚ) • (1 + sA)
noncomputable def e₁ : A := (1 / 2 : ℚ) • (1 - tA * sA)

lemma sA_sq : sA * sA = 1 := by
  dsimp [sA]
  rw [← map_mul]
  have h : DihedralGroup.sr (0 : ZMod 0) * DihedralGroup.sr 0 = 1 := by
    rw [DihedralGroup.sr_mul_sr]; rfl
  rw [h, map_one]

lemma ts_sq : (tA * sA) * (tA * sA) = 1 := by
  have hts : tA * sA = MonoidAlgebra.of ℚ G (DihedralGroup.sr (-1)) := by
    dsimp [tA, sA, rInt]
    rw [← map_mul, DihedralGroup.r_mul_sr]
    rfl
  rw [hts, ← map_mul]
  have h : DihedralGroup.sr (-1 : ZMod 0) * DihedralGroup.sr (-1) = 1 := by
    rw [DihedralGroup.sr_mul_sr, sub_self]; rfl
  rw [h, map_one]

lemma e₀_idem : e₀ * e₀ = e₀ := by
  dsimp [e₀]
  rw [smul_mul_smul_comm]
  have h : (1 + sA) * (1 + sA) = (2 : ℚ) • (1 + sA) := by
    calc (1 + sA) * (1 + sA) = 1 + sA + sA + sA * sA := by noncomm_ring
    _ = 1 + sA + sA + 1 := by rw [sA_sq]
    _ = (2 : ℚ) • (1 + sA) := by rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma e₁_idem : e₁ * e₁ = e₁ := by
  dsimp [e₁]
  rw [smul_mul_smul_comm]
  have h : (1 - tA * sA) * (1 - tA * sA) = (2 : ℚ) • (1 - tA * sA) := by
    calc (1 - tA * sA) * (1 - tA * sA)
        = 1 - tA * sA - tA * sA + (tA * sA) * (tA * sA) := by noncomm_ring
    _ = 1 - tA * sA - tA * sA + 1 := by rw [ts_sq]
    _ = (2 : ℚ) • (1 - tA * sA) := by rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma sA_mul_e₀ : sA * e₀ = e₀ := by
  dsimp [e₀]
  rw [mul_smul_comm]
  congr 1
  calc sA * (1 + sA) = sA + sA * sA := by noncomm_ring
  _ = sA + 1 := by rw [sA_sq]
  _ = 1 + sA := add_comm _ _

lemma ts_mul_e₁ : (tA * sA) * e₁ = - e₁ := by
  dsimp [e₁]
  rw [mul_smul_comm, ← smul_neg]
  congr 1
  calc (tA * sA) * (1 - tA * sA) = tA * sA - (tA * sA) * (tA * sA) := by noncomm_ring
  _ = tA * sA - 1 := by rw [ts_sq]
  _ = -(1 - tA * sA) := by abel

lemma e₁_mul_t_sub_one_e₀ : e₁ * (tA - 1) * e₀ = (tA - 1) * e₀ := by
  have hts_t : (tA * sA) * tA = sA := by
    dsimp [tA, sA, rInt]
    rw [← map_mul, ← map_mul, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    congr 1
  have h1 : (tA * sA) * ((tA - 1) * e₀) = - ((tA - 1) * e₀) := by
    calc (tA * sA) * ((tA - 1) * e₀)
        = ((tA * sA) * tA - (tA * sA)) * e₀ := by noncomm_ring
    _ = (sA - tA * sA) * e₀ := by rw [hts_t]
    _ = sA * e₀ - tA * (sA * e₀) := by noncomm_ring
    _ = e₀ - tA * e₀ := by rw [sA_mul_e₀]
    _ = - ((tA - 1) * e₀) := by noncomm_ring
  dsimp [e₁]
  calc ((1 / 2 : ℚ) • (1 - tA * sA)) * (tA - 1) * e₀
      = (1 / 2 : ℚ) • ((1 - tA * sA) * ((tA - 1) * e₀)) := by
        rw [smul_mul_assoc, smul_mul_assoc, mul_assoc]
  _ = (1 / 2 : ℚ) • ((tA - 1) * e₀ - (tA * sA) * ((tA - 1) * e₀)) := by
        congr 1; noncomm_ring
  _ = (1 / 2 : ℚ) • ((tA - 1) * e₀ - - ((tA - 1) * e₀)) := by rw [h1]
  _ = (1 / 2 : ℚ) • ((2 : ℚ) • ((tA - 1) * e₀)) := by
        congr 1; rw [sub_neg_eq_add, two_smul]
  _ = (tA - 1) * e₀ := by rw [smul_smul]; norm_num

noncomputable def P₀Sub : Submodule A A := Submodule.span A {e₀}
noncomputable def P₁Sub : Submodule A A := Submodule.span A {e₁}

lemma mem_P₀ {x : A} : x ∈ P₀Sub ↔ ∃ a : A, x = a * e₀ := by
  simp only [P₀Sub, Submodule.mem_span_singleton, smul_eq_mul]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

lemma mem_P₁ {x : A} : x ∈ P₁Sub ↔ ∃ a : A, x = a * e₁ := by
  simp only [P₁Sub, Submodule.mem_span_singleton, smul_eq_mul]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

lemma mul_e₀_self {x : P₀Sub} : x.1 * e₀ = x.1 := by
  rcases mem_P₀.mp x.2 with ⟨a, ha⟩
  rw [ha, mul_assoc, e₀_idem]

lemma mul_e₁_self {x : P₁Sub} : x.1 * e₁ = x.1 := by
  rcases mem_P₁.mp x.2 with ⟨a, ha⟩
  rw [ha, mul_assoc, e₁_idem]

lemma proj_of_retract {R : Type} [Ring R] {P Q : ModuleCat R}
    (i : P ⟶ Q) (p : Q ⟶ P) (hip : i ≫ p = 𝟙 P) [Projective Q] : Projective P := by
  refine ⟨fun {E X} f e he => ?_⟩
  obtain ⟨h, hh⟩ := Projective.factors (p ≫ f) e
  refine ⟨i ≫ h, ?_⟩
  rw [Category.assoc, hh, ← Category.assoc, hip, Category.id_comp]

lemma projective_P₀ : Projective (ModuleCat.of A P₀Sub) := by
  have : Projective (ModuleCat.of A A) := ModuleCat.projective_of_categoryTheory_projective _
  let i : ModuleCat.of A P₀Sub ⟶ ModuleCat.of A A :=
    ModuleCat.ofHom P₀Sub.subtype
  let p : ModuleCat.of A A ⟶ ModuleCat.of A P₀Sub :=
    ModuleCat.ofHom
      { toFun := fun a => ⟨a * e₀, mem_P₀.mpr ⟨a, rfl⟩⟩
        map_add' := fun a b => by ext; simp [add_mul]
        map_smul' := fun r a => by ext; simp [smul_eq_mul, mul_assoc] }
  refine proj_of_retract i p ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext mul_e₀_self

lemma projective_P₁ : Projective (ModuleCat.of A P₁Sub) := by
  have : Projective (ModuleCat.of A A) := ModuleCat.projective_of_categoryTheory_projective _
  let i : ModuleCat.of A P₁Sub ⟶ ModuleCat.of A A :=
    ModuleCat.ofHom P₁Sub.subtype
  let p : ModuleCat.of A A ⟶ ModuleCat.of A P₁Sub :=
    ModuleCat.ofHom
      { toFun := fun a => ⟨a * e₁, mem_P₁.mpr ⟨a, rfl⟩⟩
        map_add' := fun a b => by ext; simp [add_mul]
        map_smul' := fun r a => by ext; simp [smul_eq_mul, mul_assoc] }
  refine proj_of_retract i p ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext mul_e₁_self

noncomputable def dMap : P₁Sub →ₗ[A] P₀Sub where
  toFun x := ⟨x.1 * (tA - 1) * e₀, mem_P₀.mpr ⟨x.1 * (tA - 1), rfl⟩⟩
  map_add' x y := by ext; simp [add_mul]
  map_smul' a x := by ext; simp [smul_eq_mul, mul_assoc]

noncomputable def epsMap : P₀Sub →ₗ[A] TrivialMod where
  toFun x := ⟨aug x.1⟩
  map_add' x y := by apply TrivialMod.ext; exact map_add aug x.1 y.1
  map_smul' a x := by apply TrivialMod.ext; exact map_mul aug a x.1

noncomputable def zToA : (ℤ →₀ ℚ) →ₗ[ℚ] A where
  toFun f := f.sum fun k q => MonoidAlgebra.single (rInt k) q
  map_add' f g := Finsupp.sum_add_index' (fun _ => MonoidAlgebra.single_zero _)
    (fun _ _ _ => MonoidAlgebra.single_add _ _ _)
  map_smul' c f := by
    simp only [Finsupp.sum_smul_index', MonoidAlgebra.single_zero, implies_true,
      Finsupp.smul_sum]
    congr 1; ext k q
    rw [MonoidAlgebra.smul_single, smul_eq_mul]
    rfl

lemma zToA_single (k : ℤ) (q : ℚ) :
    zToA (Finsupp.single k q) = MonoidAlgebra.single (rInt k) q := by
  simp [zToA]

lemma zToA_diffZ (f : ℤ →₀ ℚ) : zToA (diffZ f) = zToA f * (tA - 1) := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add k q f _ _ ih =>
    rw [map_add diffZ, map_add zToA, map_add zToA, add_mul, ih]
    congr 1
    simp only [diffZ, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapDomain_single]
    rw [map_sub, zToA_single, zToA_single, tA, MonoidAlgebra.of_apply,
      mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one, rInt_mul]

lemma zToA_aug (f : ℤ →₀ ℚ) : aug (zToA f) = sumZ f := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add k q f _ _ ih =>
    rw [map_add, map_add, ih, map_add]
    congr 1
    rw [zToA_single]
    have h : MonoidAlgebra.single (rInt k) q = q • MonoidAlgebra.of ℚ G (rInt k) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h, aug_smul, aug_of, mul_one]
    simp [sumZ]

noncomputable def zToP₀ (f : ℤ →₀ ℚ) : P₀Sub :=
  ⟨zToA f * e₀, mem_P₀.mpr ⟨zToA f, rfl⟩⟩

noncomputable def zToP₁ (f : ℤ →₀ ℚ) : P₁Sub :=
  ⟨zToA f * e₁, mem_P₁.mpr ⟨zToA f, rfl⟩⟩

lemma zToA_coeff_r (f : ℤ →₀ ℚ) (k : ℤ) :
    (zToA f).coeff (rInt k) = f k := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m q g _ _ ih =>
    rw [map_add, zToA_single]
    change (MonoidAlgebra.single (rInt m) q + zToA g).coeff (rInt k) = (Finsupp.single m q + g) k
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, ih,
      MonoidAlgebra.coeff_single_apply, Finsupp.single_apply]
    simp [rInt_inj.eq_iff]

lemma zToA_mul_sA_coeff_r (f : ℤ →₀ ℚ) (k : ℤ) :
    (zToA f * sA).coeff (rInt k) = 0 := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m q g _ _ ih =>
    rw [map_add, add_mul]
    change (zToA (Finsupp.single m q) * sA + zToA g * sA).coeff (rInt k) = 0
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, add_zero, zToA_single, sA,
      MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    have hsr : rInt m * DihedralGroup.sr 0 = DihedralGroup.sr (0 - ofZ m) :=
      DihedralGroup.r_mul_sr _ _
    rw [hsr, MonoidAlgebra.coeff_single_apply]
    simp [rInt]

lemma zToA_mul_ts_coeff_r (f : ℤ →₀ ℚ) (k : ℤ) :
    (zToA f * (tA * sA)).coeff (rInt k) = 0 := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m q g _ _ ih =>
    rw [map_add, add_mul]
    change (zToA (Finsupp.single m q) * (tA * sA) + zToA g * (tA * sA)).coeff (rInt k) = 0
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, add_zero, zToA_single]
    have hts : tA * sA = MonoidAlgebra.single (DihedralGroup.sr (-1)) (1 : ℚ) := by
      dsimp [tA, sA, rInt]
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
        DihedralGroup.r_mul_sr]
      rw [zero_sub, mul_one, ← ofZ_neg]; rfl
    rw [hts, MonoidAlgebra.single_mul_single]
    have hsr : rInt m * DihedralGroup.sr (-1) = DihedralGroup.sr (-1 - ofZ m) :=
      DihedralGroup.r_mul_sr _ _
    rw [hsr, MonoidAlgebra.coeff_single_apply]
    simp [rInt]

lemma zToP₀_injective : Function.Injective zToP₀ := by
  intro f g hfg
  ext k
  have hval := congr_arg (fun x : P₀Sub => x.1.coeff (rInt k)) hfg
  have heq : ∀ u : ℤ →₀ ℚ, (zToP₀ u).1.coeff (rInt k) = (1 / 2 : ℚ) * u k := by
    intro u
    change (zToA u * ((1 / 2 : ℚ) • (1 + sA))).coeff (rInt k) = (1 / 2 : ℚ) * u k
    rw [mul_smul_comm, mul_add, mul_one, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add]
    simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [zToA_coeff_r, zToA_mul_sA_coeff_r, add_zero]
  rw [heq f, heq g] at hval
  linarith

lemma zToP₁_injective : Function.Injective zToP₁ := by
  intro f g hfg
  ext k
  have hval := congr_arg (fun x : P₁Sub => x.1.coeff (rInt k)) hfg
  have heq : ∀ u : ℤ →₀ ℚ, (zToP₁ u).1.coeff (rInt k) = (1 / 2 : ℚ) * u k := by
    intro u
    change (zToA u * ((1 / 2 : ℚ) • (1 - tA * sA))).coeff (rInt k) = (1 / 2 : ℚ) * u k
    rw [mul_smul_comm, mul_sub, mul_one, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub]
    simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [zToA_coeff_r, zToA_mul_ts_coeff_r, sub_zero]
  rw [heq f, heq g] at hval
  linarith

lemma zToP₀_surjective : Function.Surjective zToP₀ := by
  intro ⟨x, hx⟩
  rcases mem_P₀.mp hx with ⟨a, ha⟩
  subst ha
  suffices h : ∀ a : A, ∃ f : ℤ →₀ ℚ, zToA f * e₀ = a * e₀ by
    rcases h a with ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf⟩
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    cases g with
    | r k =>
      refine ⟨Finsupp.single (toZ k) 1, ?_⟩
      rw [zToA_single, MonoidAlgebra.of_apply]
      rfl
    | sr k =>
      refine ⟨Finsupp.single (-(toZ k)) 1, ?_⟩
      have hmul : rInt (-(toZ k)) * DihedralGroup.sr 0 = DihedralGroup.sr k := by
        dsimp [rInt]; rw [ofZ_neg, ofZ_toZ, zero_sub, neg_neg]
      have hs : MonoidAlgebra.of ℚ G (DihedralGroup.sr k) =
          MonoidAlgebra.of ℚ G (rInt (-(toZ k))) * sA := by
        simp [sA, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, hmul]
      rw [hs, mul_assoc, sA_mul_e₀, zToA_single, MonoidAlgebra.of_apply]
  | add x y ihx ihy =>
    rcases ihx with ⟨fx, hfx⟩
    rcases ihy with ⟨fy, hfy⟩
    exact ⟨fx + fy, by rw [map_add, add_mul, hfx, hfy, add_mul]⟩
  | smul q x ihx =>
    rcases ihx with ⟨fx, hfx⟩
    exact ⟨q • fx, by rw [map_smul, smul_mul_assoc, hfx, smul_mul_assoc]⟩

lemma zToP₁_surjective : Function.Surjective zToP₁ := by
  intro ⟨x, hx⟩
  rcases mem_P₁.mp hx with ⟨a, ha⟩
  subst ha
  suffices h : ∀ a : A, ∃ f : ℤ →₀ ℚ, zToA f * e₁ = a * e₁ by
    rcases h a with ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf⟩
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    cases g with
    | r k =>
      refine ⟨Finsupp.single (toZ k) 1, ?_⟩
      rw [zToA_single, MonoidAlgebra.of_apply]
      rfl
    | sr k =>
      refine ⟨Finsupp.single (-1 - toZ k) (-1), ?_⟩
      have hmul : rInt (-1 - toZ k) * DihedralGroup.sr (-1) = DihedralGroup.sr k := by
        dsimp [rInt]
        rw [ofZ_sub, ofZ_neg, ofZ_toZ]
        congr 1; change (-1 : ZMod 0) - (-1 - k) = k; ring
      have hts : tA * sA = MonoidAlgebra.of ℚ G (DihedralGroup.sr (-1)) := by
        dsimp [tA, sA, rInt]
        rw [← map_mul, DihedralGroup.r_mul_sr]
        rfl
      have hs : MonoidAlgebra.of ℚ G (DihedralGroup.sr k) =
          MonoidAlgebra.of ℚ G (rInt (-1 - toZ k)) * (tA * sA) := by
        rw [hts]
        simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, hmul]
      rw [hs, mul_assoc, ts_mul_e₁, mul_neg, zToA_single]
      have hneg : MonoidAlgebra.single (rInt (-1 - toZ k)) (-1 : ℚ) =
          - MonoidAlgebra.of ℚ G (rInt (-1 - toZ k)) := by
        rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.single_neg]
      rw [hneg, neg_mul]
  | add x y ihx ihy =>
    rcases ihx with ⟨fx, hfx⟩
    rcases ihy with ⟨fy, hfy⟩
    exact ⟨fx + fy, by rw [map_add, add_mul, hfx, hfy, add_mul]⟩
  | smul q x ihx =>
    rcases ihx with ⟨fx, hfx⟩
    exact ⟨q • fx, by rw [map_smul, smul_mul_assoc, hfx, smul_mul_assoc]⟩

lemma dMap_zToP₁ (f : ℤ →₀ ℚ) : dMap (zToP₁ f) = zToP₀ (diffZ f) := by
  apply Subtype.ext
  change (zToA f * e₁) * (tA - 1) * e₀ = zToA (diffZ f) * e₀
  rw [mul_assoc, mul_assoc, ← mul_assoc e₁, e₁_mul_t_sub_one_e₀, ← mul_assoc, zToA_diffZ]

lemma epsMap_zToP₀ (f : ℤ →₀ ℚ) : epsMap (zToP₀ f) = ⟨sumZ f⟩ := by
  apply TrivialMod.ext
  change aug (zToA f * e₀) = sumZ f
  have he₀ : aug e₀ = 1 := by
    dsimp [e₀, sA]
    rw [aug_smul, map_add, map_one, aug_of]
    norm_num
  rw [map_mul, he₀, mul_one, zToA_aug]

noncomputable def S_A : ShortComplex (ModuleCat A) where
  X₁ := ModuleCat.of A P₁Sub
  X₂ := ModuleCat.of A P₀Sub
  X₃ := ModuleCat.of A TrivialMod
  f := ModuleCat.ofHom dMap
  g := ModuleCat.ofHom epsMap
  zero := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rcases zToP₁_surjective x with ⟨f, rfl⟩
    apply TrivialMod.ext
    change (epsMap (dMap (zToP₁ f))).val = 0
    rw [dMap_zToP₁, epsMap_zToP₀, sumZ_diffZ]

lemma shortExact_SA : S_A.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    rcases zToP₀_surjective x with ⟨f, rfl⟩
    have hf : sumZ f = 0 := by
      have h' := congr_arg TrivialMod.val hx
      change (epsMap (zToP₀ f)).val = 0 at h'
      rwa [epsMap_zToP₀] at h'
    rcases diffZ_exact f hf with ⟨u, hu⟩
    refine ⟨zToP₁ u, ?_⟩
    change dMap (zToP₁ u) = zToP₀ f
    rw [dMap_zToP₁, hu]
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    rcases zToP₁_surjective x with ⟨fx, rfl⟩
    rcases zToP₁_surjective y with ⟨fy, rfl⟩
    have h' : zToP₀ (diffZ fx) = zToP₀ (diffZ fy) := by
      change dMap (zToP₁ fx) = dMap (zToP₁ fy) at hxy
      simpa only [dMap_zToP₁] using hxy
    rw [diffZ_injective (zToP₀_injective h')]
  · rw [ModuleCat.epi_iff_surjective]
    intro ⟨q⟩
    refine ⟨zToP₀ (Finsupp.single 0 q), ?_⟩
    apply TrivialMod.ext
    change (epsMap (zToP₀ (Finsupp.single 0 q))).val = q
    rw [epsMap_zToP₀]
    simp [sumZ]

lemma hom_P₁_trivial_zero (φ : ModuleCat.of A P₁Sub ⟶ ModuleCat.of A TrivialMod) : φ = 0 := by
  have he1 : (ConcreteCategory.hom φ) ⟨e₁, Submodule.subset_span rfl⟩ = 0 := by
    have hsmul := (ConcreteCategory.hom φ).map_smul (tA * sA) ⟨e₁, Submodule.subset_span rfl⟩
    have hts : (tA * sA) • (⟨e₁, Submodule.subset_span rfl⟩ : P₁Sub) =
        - ⟨e₁, Submodule.subset_span rfl⟩ := by
      apply Subtype.ext
      change (tA * sA) * e₁ = - e₁
      exact ts_mul_e₁
    rw [hts, map_neg] at hsmul
    have hact : (tA * sA) • ((ConcreteCategory.hom φ) ⟨e₁, Submodule.subset_span rfl⟩) =
        (ConcreteCategory.hom φ) ⟨e₁, Submodule.subset_span rfl⟩ := by
      apply TrivialMod.ext
      change aug (tA * sA) * _ = _
      have haug : aug (tA * sA) = 1 := by
        rw [map_mul]; dsimp [tA, sA]; rw [aug_of, aug_of, mul_one]
      rw [haug, one_mul]
    rw [hact] at hsmul
    have hv := congr_arg TrivialMod.val hsmul
    have hneg : ∀ y : TrivialMod, (-y).val = -y.val := fun _ => rfl
    rw [hneg] at hv
    apply TrivialMod.ext
    change ((ConcreteCategory.hom φ) ⟨e₁, Submodule.subset_span rfl⟩).val = 0
    linarith
  ext ⟨x, hx⟩
  rcases mem_P₁.mp hx with ⟨a, rfl⟩
  have ha : (⟨a * e₁, hx⟩ : P₁Sub) = a • ⟨e₁, Submodule.subset_span rfl⟩ := by
    apply Subtype.ext; rfl
  change (ConcreteCategory.hom φ) ⟨a * e₁, hx⟩ = 0
  rw [ha, (ConcreteCategory.hom φ).map_smul, he1, smul_zero]

lemma ext_A_vanish : ∀ i : ℕ, 1 ≤ i →
    Subsingleton (Ext (ModuleCat.of A TrivialMod) (ModuleCat.of A TrivialMod) i) := by
  have : Projective S_A.X₂ := projective_P₀
  have : Projective S_A.X₁ := projective_P₁
  intro i hi
  rw [subsingleton_iff_forall_eq 0]
  intro e
  rcases Nat.exists_eq_add_of_le' hi with ⟨n, rfl⟩
  have hzero : (Ext.mk₀ S_A.g).comp e (zero_add (n + 1)) = 0 :=
    Ext.eq_zero_of_projective _
  obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ shortExact_SA
    (ModuleCat.of A TrivialMod) e hzero (add_comm 1 n)
  cases n with
  | zero =>
    have hx₁_zero : x₁ = 0 :=
      Ext.homEquiv₀.injective ((hom_P₁_trivial_zero (Ext.homEquiv₀ x₁)).trans
        (hom_P₁_trivial_zero (Ext.homEquiv₀ 0)).symm)
    rw [← hx₁, hx₁_zero, Ext.comp_zero]
    rfl
  | succ m =>
    have hx₁_zero : x₁ = 0 := Ext.eq_zero_of_projective x₁
    rw [← hx₁, hx₁_zero, Ext.comp_zero]
    rfl

-- Short exact sequence over B = MonoidAlgebra ℚ H
noncomputable def tB : B := MonoidAlgebra.of ℚ H ⟨rInt 1, rfl⟩

noncomputable def zToB : (ℤ →₀ ℚ) →ₗ[ℚ] B where
  toFun f := f.sum fun k q => MonoidAlgebra.single ⟨rInt k, rfl⟩ q
  map_add' f g := Finsupp.sum_add_index' (fun _ => MonoidAlgebra.single_zero _)
    (fun _ _ _ => MonoidAlgebra.single_add _ _ _)
  map_smul' c f := by
    simp only [Finsupp.sum_smul_index', MonoidAlgebra.single_zero, implies_true,
      Finsupp.smul_sum]
    congr 1; ext k q
    rw [MonoidAlgebra.smul_single, smul_eq_mul]
    rfl

lemma zToB_single (k : ℤ) (q : ℚ) :
    zToB (Finsupp.single k q) = MonoidAlgebra.single ⟨rInt k, rfl⟩ q := by
  simp [zToB]

lemma zToB_coeff (f : ℤ →₀ ℚ) (k : ℤ) :
    (zToB f).coeff ⟨rInt k, rfl⟩ = f k := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m q g _ _ ih =>
    rw [map_add, zToB_single]
    change (MonoidAlgebra.single (⟨rInt m, rfl⟩ : H) q + zToB g).coeff ⟨rInt k, rfl⟩ =
      (Finsupp.single m q + g) k
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, ih,
      MonoidAlgebra.coeff_single_apply, Finsupp.single_apply]
    simp [Subtype.ext_iff, rInt_inj.eq_iff]

lemma zToB_injective : Function.Injective zToB := by
  intro f g hfg
  ext k
  have h := congr_arg (fun b : B => b.coeff ⟨rInt k, rfl⟩) hfg
  rwa [zToB_coeff, zToB_coeff] at h

lemma zToB_surjective : Function.Surjective zToB := by
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of h =>
    rcases h with ⟨g, hg⟩
    cases g with
    | r k =>
      refine ⟨Finsupp.single (toZ k) 1, ?_⟩
      rw [zToB_single, MonoidAlgebra.of_apply]
      rfl
    | sr k => exact absurd hg (sr_not_mem_H k)
  | add x y ihx ihy =>
    rcases ihx with ⟨fx, hfx⟩
    rcases ihy with ⟨fy, hfy⟩
    exact ⟨fx + fy, by rw [map_add, hfx, hfy]⟩
  | smul q x ihx =>
    rcases ihx with ⟨fx, hfx⟩
    exact ⟨q • fx, by rw [map_smul, hfx]⟩

lemma zToB_diffZ (f : ℤ →₀ ℚ) : zToB (diffZ f) = zToB f * (tB - 1) := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add k q f _ _ ih =>
    rw [map_add diffZ, map_add zToB, map_add zToB, add_mul, ih]
    congr 1
    simp only [diffZ, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapDomain_single]
    rw [map_sub, zToB_single, zToB_single, tB, MonoidAlgebra.of_apply,
      mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one]
    have hmul : (⟨rInt k, rfl⟩ : H) * ⟨rInt 1, rfl⟩ = ⟨rInt (k + 1), rfl⟩ := by
      ext; exact rInt_mul k 1
    rw [hmul]

lemma zToB_augH (f : ℤ →₀ ℚ) : augH (zToB f) = sumZ f := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add k q f _ _ ih =>
    rw [map_add, map_add, ih, map_add]
    congr 1
    rw [zToB_single]
    have h : ι (MonoidAlgebra.single ⟨rInt k, rfl⟩ q) =
        MonoidAlgebra.single (rInt k) q := by
      simp [ι, MonoidAlgebra.mapDomainRingHom_apply]
    change aug (ι (MonoidAlgebra.single ⟨rInt k, rfl⟩ q)) = sumZ (Finsupp.single k q)
    rw [h]
    have h' : MonoidAlgebra.single (rInt k) q = q • MonoidAlgebra.of ℚ G (rInt k) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h', aug_smul, aug_of, mul_one]
    simp [sumZ]

noncomputable def mulDiffB : B →ₗ[B] B where
  toFun b := b * (tB - 1)
  map_add' x y := add_mul _ _ _
  map_smul' r x := by simp [smul_eq_mul, mul_assoc]

noncomputable def resObj : ModuleCat B :=
  (ModuleCat.restrictScalars ι).obj (ModuleCat.of A TrivialMod)

noncomputable def epsB : B →ₗ[B] resObj where
  toFun b := (⟨augH b⟩ : TrivialMod)
  map_add' x y := by
    have h : (⟨augH (x + y)⟩ : TrivialMod) = (⟨augH x⟩ : TrivialMod) + ⟨augH y⟩ := by
      apply TrivialMod.ext; exact map_add augH x y
    exact h
  map_smul' r x := by
    have h : (⟨augH (r * x)⟩ : TrivialMod) = (⟨aug (ι r) * augH x⟩ : TrivialMod) := by
      apply TrivialMod.ext; exact map_mul augH r x
    exact h

noncomputable def S_B : ShortComplex (ModuleCat B) where
  X₁ := ModuleCat.of B B
  X₂ := ModuleCat.of B B
  X₃ := resObj
  f := ModuleCat.ofHom mulDiffB
  g := by
    letI : Module B ↑(ModuleCat.of A TrivialMod) := inferInstanceAs (Module B resObj)
    exact ModuleCat.ofHom epsB
  zero := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rcases zToB_surjective x with ⟨f, rfl⟩
    have h0 : epsB (mulDiffB (zToB f)) = (⟨0⟩ : TrivialMod) := by
      apply TrivialMod.ext
      change augH (zToB f * (tB - 1)) = 0
      rw [← zToB_diffZ, zToB_augH, sumZ_diffZ]
    exact h0

lemma shortExact_SB : S_B.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    rcases zToB_surjective x with ⟨f, rfl⟩
    have hf : sumZ f = 0 := by
      have h' : epsB (zToB f) = (⟨0⟩ : TrivialMod) := hx
      have hv := congr_arg TrivialMod.val h'
      change augH (zToB f) = 0 at hv
      rwa [zToB_augH] at hv
    rcases diffZ_exact f hf with ⟨u, hu⟩
    refine ⟨zToB u, ?_⟩
    change zToB u * (tB - 1) = zToB f
    rw [← zToB_diffZ, hu]
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    rcases zToB_surjective x with ⟨fx, rfl⟩
    rcases zToB_surjective y with ⟨fy, rfl⟩
    have h' : zToB (diffZ fx) = zToB (diffZ fy) := by
      change zToB fx * (tB - 1) = zToB fy * (tB - 1) at hxy
      simpa only [zToB_diffZ] using hxy
    rw [diffZ_injective (zToB_injective h')]
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    let q : ℚ := (y : TrivialMod).val
    refine ⟨zToB (Finsupp.single 0 q), ?_⟩
    have h0 : epsB (zToB (Finsupp.single 0 q)) = (⟨q⟩ : TrivialMod) := by
      apply TrivialMod.ext
      change augH (zToB (Finsupp.single 0 q)) = q
      rw [zToB_augH]
      simp [sumZ]
    exact h0

end OMA.P_mo_416063

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416063.main) := by
  intro h
  have hExtH := h ℚ OMA.P_mo_416063.G OMA.P_mo_416063.H
    (ModuleCat.of OMA.P_mo_416063.A OMA.P_mo_416063.TrivialMod)
    OMA.P_mo_416063.ext_A_vanish 1 (le_refl 1)
  have hcomp : OMA.P_mo_416063.shortExact_SB.extClass.comp
      (Ext.mk₀ OMA.P_mo_416063.S_B.g) (rfl : 1 + 0 = 1) = 0 :=
    @Subsingleton.elim (Ext OMA.P_mo_416063.resObj OMA.P_mo_416063.resObj 1) hExtH _ 0
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ OMA.P_mo_416063.shortExact_SB
    OMA.P_mo_416063.resObj (Ext.mk₀ OMA.P_mo_416063.S_B.g) (rfl : 1 + 0 = 1) hcomp
  let φ : OMA.P_mo_416063.S_B.X₂ ⟶ OMA.P_mo_416063.resObj := Ext.homEquiv₀ x₂
  have hx₂' : Ext.mk₀ φ = x₂ := Ext.homEquiv₀.symm_apply_apply x₂
  rw [← hx₂', Ext.mk₀_comp_mk₀] at hx₂
  have hhom : OMA.P_mo_416063.S_B.f ≫ φ = OMA.P_mo_416063.S_B.g :=
    Ext.homEquiv₀.symm.injective hx₂
  have heval : OMA.P_mo_416063.TrivialMod.val
      ((ConcreteCategory.hom (OMA.P_mo_416063.S_B.f ≫ φ)) (1 : OMA.P_mo_416063.B)) =
      OMA.P_mo_416063.TrivialMod.val
        ((ConcreteCategory.hom OMA.P_mo_416063.S_B.g) (1 : OMA.P_mo_416063.B)) :=
    congr_arg (fun m : OMA.P_mo_416063.S_B.X₁ ⟶ OMA.P_mo_416063.resObj =>
      OMA.P_mo_416063.TrivialMod.val ((ConcreteCategory.hom m) (1 : OMA.P_mo_416063.B))) hhom
  have hrhs : OMA.P_mo_416063.TrivialMod.val
      ((ConcreteCategory.hom OMA.P_mo_416063.S_B.g) (1 : OMA.P_mo_416063.B)) = 1 := by
    change OMA.P_mo_416063.augH 1 = 1
    exact map_one _
  have hlhs : OMA.P_mo_416063.TrivialMod.val
      ((ConcreteCategory.hom (OMA.P_mo_416063.S_B.f ≫ φ)) (1 : OMA.P_mo_416063.B)) = 0 := by
    let x : ↑OMA.P_mo_416063.S_B.X₂ := (1 : OMA.P_mo_416063.B)
    have hmul : (ConcreteCategory.hom OMA.P_mo_416063.S_B.f) (1 : OMA.P_mo_416063.B) =
        (OMA.P_mo_416063.tB - 1) • x := by
      change OMA.P_mo_416063.mulDiffB 1 = (OMA.P_mo_416063.tB - 1) • (1 : OMA.P_mo_416063.B)
      simp [OMA.P_mo_416063.mulDiffB, smul_eq_mul]
    have hcomp1 : (ConcreteCategory.hom (OMA.P_mo_416063.S_B.f ≫ φ)) (1 : OMA.P_mo_416063.B) =
        (ConcreteCategory.hom φ) ((ConcreteCategory.hom OMA.P_mo_416063.S_B.f)
          (1 : OMA.P_mo_416063.B)) := rfl
    rw [hcomp1, hmul, (ConcreteCategory.hom φ).map_smul]
    change OMA.P_mo_416063.aug (OMA.P_mo_416063.ι (OMA.P_mo_416063.tB - 1)) * _ = 0
    have haug : OMA.P_mo_416063.aug (OMA.P_mo_416063.ι (OMA.P_mo_416063.tB - 1)) = 0 := by
      rw [map_sub, map_sub, map_one, map_one]
      have ht : OMA.P_mo_416063.ι OMA.P_mo_416063.tB = OMA.P_mo_416063.tA := by
        simp [OMA.P_mo_416063.ι, OMA.P_mo_416063.tB, OMA.P_mo_416063.tA,
          MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.of_apply]
      rw [ht, OMA.P_mo_416063.tA, OMA.P_mo_416063.aug_of, sub_self]
    rw [haug, zero_mul]
  rw [hlhs, hrhs] at heval
  norm_num at heval
