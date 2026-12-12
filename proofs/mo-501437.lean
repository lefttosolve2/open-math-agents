import OMAStatements.S_mo_501437
import Mathlib

namespace MO501437Proof

open CategoryTheory MvPolynomial OMA.S_mo_501437

universe u

lemma span_minors_le {R : Type u} [CommRing R] (x₁ x₂ x₃ y₁ y₂ y₃ d : R) :
    Ideal.span ({x₁ * y₂ - x₂ * y₁, d, x₁ * y₃ - x₃ * y₁} : Set R) ≤
      Ideal.span ({x₁, y₁, d} : Set R) :=
  let I : Ideal R := Ideal.span {x₁, y₁, d}
  have hx1 : x₁ ∈ I := Ideal.subset_span (Set.mem_insert x₁ {y₁, d})
  have hy1 : y₁ ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem x₁ (Set.mem_insert y₁ {d}))
  have hd : d ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem x₁
      (Set.mem_insert_of_mem y₁ (Set.mem_singleton d)))
  have h12 : x₁ * y₂ - x₂ * y₁ ∈ I :=
    I.sub_mem (I.mul_mem_right y₂ hx1) (I.mul_mem_left x₂ hy1)
  have h13 : x₁ * y₃ - x₃ * y₁ ∈ I :=
    I.sub_mem (I.mul_mem_right y₃ hx1) (I.mul_mem_left x₃ hy1)
  Ideal.span_le.mpr
    (Set.insert_subset h12 (Set.insert_subset hd (Set.singleton_subset_iff.mpr h13)))

lemma idealJ_le_idealI (k : Type u) [CommRing k] : idealJ k ≤ idealI k :=
  @span_minors_le (PolyRing k) _ (X .x1) (X .x2) (X .x3) (X .y1) (X .y2) (X .y3) (delta23 k)

instance instFiniteMatrixVar : Finite MatrixVar :=
  Finite.of_surjective
    (fun i : Fin 6 =>
      match i with
      | 0 => .x1 | 1 => .x2 | 2 => .x3 | 3 => .y1 | 4 => .y2 | 5 => .y3)
    (fun v =>
      match v with
      | .x1 => ⟨0, rfl⟩ | .x2 => ⟨1, rfl⟩ | .x3 => ⟨2, rfl⟩
      | .y1 => ⟨3, rfl⟩ | .y2 => ⟨4, rfl⟩ | .y3 => ⟨5, rfl⟩)

/-- The `a`-torsion submodule `Γ_a(M) = {m ∈ M | ∃ n : ℕ, ∀ r ∈ a^n, r • m = 0}`. -/
def idealTorsionSubmodule {R : Type u} [CommRing R] (a : Ideal R)
    (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {m : M | ∃ n : ℕ, ∀ r ∈ a ^ n, r • m = 0}
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨m + n, fun r hr =>
      (smul_add r _ _).trans
        ((congrArg₂ (· + ·)
          (hm r (Ideal.pow_le_pow_right (Nat.le_add_right m n) hr))
          (hn r (Ideal.pow_le_pow_right (Nat.le_add_left n m) hr))).trans (add_zero 0))⟩
  zero_mem' := ⟨0, fun r _ => smul_zero r⟩
  smul_mem' := fun c _ ⟨n, hn⟩ =>
    ⟨n, fun r hr => (smul_comm r c _).trans ((congrArg (c • ·) (hn r hr)).trans (smul_zero c))⟩

/-- Action of an `R`-linear map on `a`-torsion submodules. -/
def idealTorsionMap {R : Type u} [CommRing R] (a : Ideal R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : idealTorsionSubmodule a M →ₗ[R] idealTorsionSubmodule a N where
  toFun x := ⟨f x.1,
    let ⟨n, hn⟩ := x.2
    ⟨n, fun r hr => (f.map_smul r x.1).symm.trans ((congrArg f (hn r hr)).trans f.map_zero)⟩⟩
  map_add' x y := Subtype.ext (f.map_add x.1 y.1)
  map_smul' r x := Subtype.ext (f.map_smul r x.1)

/-! ### Section 1. Torsion and localization of injective modules over a Noetherian ring -/

section InjectiveNoetherian

variable {R : Type u} [CommRing R]

lemma mem_torsion_span_triple_iff {M : Type u} [AddCommGroup M] [Module R M]
    (f₁ f₂ f₃ : R) (m : M) :
    m ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) M ↔
      ∃ k : ℕ, f₁ ^ k • m = 0 ∧ f₂ ^ k • m = 0 ∧ f₃ ^ k • m = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n,
      hn _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n),
      hn _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n),
      hn _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n)⟩
  · rintro ⟨k, h1, h2, h3⟩
    have hstep : ∀ (I₁ I₂ : Ideal R) (p q : ℕ), (I₁ ⊔ I₂) ^ (p + q) ≤ I₁ ^ p ⊔ I₂ ^ q := by
      intro I₁ I₂ p q
      have hbin : ∀ d : ℕ, (I₁ ⊔ I₂) ^ d ≤
          ⨆ i : Fin (d + 1), I₁ ^ (i : ℕ) * I₂ ^ (d - (i : ℕ)) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [pow_succ]
          calc (I₁ ⊔ I₂) ^ d * (I₁ ⊔ I₂)
              ≤ (⨆ i : Fin (d + 1), I₁ ^ (i : ℕ) * I₂ ^ (d - (i : ℕ))) * (I₁ ⊔ I₂) :=
                Ideal.mul_mono_left ih
            _ = (⨆ i : Fin (d + 1), I₁ ^ (i : ℕ) * I₂ ^ (d - (i : ℕ))) * I₁ ⊔
                (⨆ i : Fin (d + 1), I₁ ^ (i : ℕ) * I₂ ^ (d - (i : ℕ))) * I₂ :=
                Ideal.mul_sup _ _ _
            _ ≤ ⨆ j : Fin (d + 2), I₁ ^ (j : ℕ) * I₂ ^ (d + 1 - (j : ℕ)) := by
                refine sup_le ?_ ?_
                · rw [Submodule.iSup_mul]
                  refine iSup_le fun i => le_iSup_of_le ⟨(i : ℕ) + 1, by omega⟩ ?_
                  have heq : d + 1 - ((i : ℕ) + 1) = d - (i : ℕ) := by omega
                  rw [heq, pow_succ, mul_right_comm]
                · rw [Submodule.iSup_mul]
                  refine iSup_le fun i => le_iSup_of_le ⟨(i : ℕ), by omega⟩ ?_
                  have heq : d + 1 - (i : ℕ) = (d - (i : ℕ)) + 1 := by omega
                  rw [heq, pow_succ, mul_assoc]
      refine (hbin (p + q)).trans (iSup_le fun i => ?_)
      by_cases hi : p ≤ (i : ℕ)
      · exact le_sup_of_le_left
          (Ideal.mul_le_left.trans (Ideal.pow_le_pow_right (I := I₁) hi))
      · have hqi : q ≤ p + q - (i : ℕ) := by omega
        exact le_sup_of_le_right
          (Ideal.mul_le_right.trans (Ideal.pow_le_pow_right (I := I₂) hqi))
    refine ⟨3 * k, fun r hr => ?_⟩
    have hspan : Ideal.span ({f₁, f₂, f₃} : Set R) =
        Ideal.span ({f₁} : Set R) ⊔ Ideal.span {f₂} ⊔ Ideal.span {f₃} := by
      simp [Ideal.span_insert, sup_assoc]
    have hle3 : (Ideal.span ({f₁} : Set R) ⊔ Ideal.span {f₂} ⊔ Ideal.span {f₃}) ^ (3 * k) ≤
        Ideal.span {f₁} ^ k ⊔ Ideal.span {f₂} ^ k ⊔ Ideal.span {f₃} ^ k := by
      rw [show 3 * k = (k + k) + k by ring]
      exact (hstep _ _ (k + k) k).trans (sup_le_sup_right (hstep _ _ k k) _)
    have hx' := hle3 (hspan ▸ hr)
    simp only [Ideal.span_singleton_pow] at hx'
    have hmem : r ∈ Ideal.span ({f₁ ^ k, f₂ ^ k, f₃ ^ k} : Set R) := by
      simpa [Ideal.span_insert, sup_assoc] using hx'
    refine Submodule.span_induction (p := fun y _ => y • m = 0) ?_ (zero_smul R m)
      (fun x y _ _ hx hy => by rw [add_smul, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_eq_mul, mul_smul, hx, smul_zero]) hmem
    rintro x (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3

lemma injective_idealTorsion [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (a : Ideal R) :
    Module.Injective R (idealTorsionSubmodule a E) := by
  refine Module.Baer.injective fun b g => ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian b : b.FG)
  have hfin : ∀ x : s, ∃ n : ℕ, ∀ r ∈ a ^ n, r • (g ⟨x.1, hs ▸ Submodule.subset_span x.2⟩).1 = 0 :=
    fun x => (g ⟨x.1, hs ▸ Submodule.subset_span x.2⟩).2
  choose nfn hnfn using hfin
  let N : ℕ := s.attach.sup nfn
  have hkill : ∀ y : b, ∀ r ∈ a ^ N, r • (g y).1 = 0 := by
    intro ⟨y, hy⟩ r hr
    rw [← hs] at hy
    refine Submodule.span_induction (p := fun z hz => r • (g ⟨z, hs ▸ hz⟩).1 = 0)
      ?_ (by
        have h0 : (⟨0, b.zero_mem⟩ : b) = 0 := rfl
        rw [h0, map_zero, Submodule.coe_zero, smul_zero])
      (fun u v hu hv ihu ihv => by
        have : (⟨u + v, hs ▸ Submodule.add_mem _ hu hv⟩ : b) =
            ⟨u, hs ▸ hu⟩ + ⟨v, hs ▸ hv⟩ := rfl
        rw [this, map_add, Submodule.coe_add, smul_add, ihu, ihv, add_zero])
      (fun c u hu ihu => by
        have : (⟨c • u, hs ▸ Submodule.smul_mem _ c hu⟩ : b) = c • ⟨u, hs ▸ hu⟩ := rfl
        rw [this, map_smul, Submodule.coe_smul, smul_comm, ihu, smul_zero]) hy
    intro x hx
    exact hnfn ⟨x, hx⟩ r (Ideal.pow_le_pow_right (Finset.le_sup (s.mem_attach ⟨x, hx⟩)) hr)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul a b
  let m : ℕ := N + k
  have hartin : a ^ m ⊓ b ≤ a ^ N • b := by
    have h1 := hk m (Nat.le_add_left k N)
    have hsub : m - k = N := Nat.add_sub_cancel_right N k
    rw [hsub] at h1
    intro x hx
    have hx' : x ∈ a ^ m • (⊤ : Ideal R) ⊓ b := by
      simpa [Ideal.mul_top] using hx
    rw [h1] at hx'
    exact Submodule.smul_mono le_rfl inf_le_right hx'
  have hvan' : ∀ z ∈ a ^ N • b, ∀ hz : z ∈ b, (g ⟨z, hz⟩).1 = 0 := by
    intro z hzs
    refine Submodule.smul_induction_on
      (p := fun z => z ∈ b ∧ ∀ hz : z ∈ b, (g ⟨z, hz⟩).1 = 0) hzs
      (fun r hr y hy => ⟨b.smul_mem r hy, fun _ => by
        have : (⟨r • y, b.smul_mem r hy⟩ : b) = r • ⟨y, hy⟩ := rfl
        rw [this, map_smul, Submodule.coe_smul]
        exact hkill ⟨y, hy⟩ r hr⟩)
      (fun u v ihu ihv => ⟨b.add_mem ihu.1 ihv.1, fun _ => by
        have : (⟨u + v, b.add_mem ihu.1 ihv.1⟩ : b) = ⟨u, ihu.1⟩ + ⟨v, ihv.1⟩ := rfl
        rw [this, map_add, Submodule.coe_add, ihu.2 ihu.1, ihv.2 ihv.1, add_zero]⟩) |>.2
  let g1 : b →ₗ[R] E := (idealTorsionSubmodule a E).subtype.comp g
  let g2 : (a ^ m : Ideal R) →ₗ[R] E := 0
  have hcompat : ∀ x : R, (hb : x ∈ b) → (ha : x ∈ a ^ m) → g1 ⟨x, hb⟩ = g2 ⟨x, ha⟩ :=
    fun x hb ha => hvan' x (hartin ⟨ha, hb⟩) hb
  let proj : (b × (a ^ m : Ideal R)) →ₗ[R] (b ⊔ a ^ m : Ideal R) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ => by ext; simp [add_add_add_comm]
      map_smul' := fun _ _ => by ext; simp [mul_add] }
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let valMap : (b × (a ^ m : Ideal R)) →ₗ[R] E := g1.comp (LinearMap.fst R b (a ^ m : Ideal R))
  have hker : LinearMap.ker proj ≤ LinearMap.ker valMap := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hp
    have huv : u + v = 0 := congrArg Subtype.val hp
    have hua : u ∈ a ^ m := by
      have : u = -v := eq_neg_of_add_eq_zero_left huv
      rw [this]; exact (a ^ m).neg_mem hv
    change g1 ⟨u, hu⟩ = 0
    exact hcompat u hu hua
  let gSup : (b ⊔ a ^ m : Ideal R) →ₗ[R] E :=
    (LinearMap.ker proj).liftQ valMap hker ∘ₗ
      (proj.quotKerEquivOfSurjective hproj_surj).symm.toLinearMap
  have hgSup_apply : ∀ (u : b) (v : (a ^ m : Ideal R)),
      gSup (proj (u, v)) = (g u).1 := by
    intro u v
    change (LinearMap.ker proj).liftQ valMap hker
      ((proj.quotKerEquivOfSurjective hproj_surj).symm (proj (u, v))) = (g u).1
    have hq : (proj.quotKerEquivOfSurjective hproj_surj).symm (proj (u, v)) =
        Submodule.Quotient.mk (u, v) := by
      apply (proj.quotKerEquivOfSurjective hproj_surj).injective
      simp
    rw [hq]; simp [valMap, g1]
  obtain ⟨h, hh⟩ := Module.Injective.out (R := R) (Q := E)
    (b ⊔ a ^ m : Ideal R).subtype (fun _ _ hxy => Subtype.ext hxy) gSup
  have he0_mem : h 1 ∈ idealTorsionSubmodule a E := by
    refine ⟨m, fun r hr => ?_⟩
    have hr1 : r • h 1 = h r := by rw [← h.map_smul, smul_eq_mul, mul_one]
    rw [hr1]
    have hsub : h ((b ⊔ a ^ m : Ideal R).subtype (proj (0, ⟨r, hr⟩))) =
        gSup (proj (0, ⟨r, hr⟩)) := hh (proj (0, ⟨r, hr⟩))
    have hval : (b ⊔ a ^ m : Ideal R).subtype (proj (0, ⟨r, hr⟩)) = r := zero_add r
    rw [hval, hgSup_apply] at hsub
    simpa using hsub
  refine ⟨(LinearMap.lsmul R (idealTorsionSubmodule a E)).flip ⟨h 1, he0_mem⟩,
    fun x hx => Subtype.ext ?_⟩
  change x • h 1 = (g ⟨x, hx⟩).1
  have hx1 : x • h 1 = h x := by rw [← h.map_smul, smul_eq_mul, mul_one]
  rw [hx1]
  have hsub : h ((b ⊔ a ^ m : Ideal R).subtype (proj (⟨x, hx⟩, 0))) =
      gSup (proj (⟨x, hx⟩, 0)) := hh (proj (⟨x, hx⟩, 0))
  have hval : (b ⊔ a ^ m : Ideal R).subtype (proj (⟨x, hx⟩, 0)) = x := add_zero x
  rw [hval, hgSup_apply] at hsub
  exact hsub

/-- Localization of an `R`-module at the powers of a single element `f : R`. -/
abbrev Loc (f : R) (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  LocalizedModule (Submonoid.powers f) M

noncomputable def locMk (f : R) {M : Type u} [AddCommGroup M] [Module R M] (m : M) (n : ℕ) :
    Loc f M :=
  LocalizedModule.mk m ⟨f ^ n, ⟨n, rfl⟩⟩

lemma locMk_eq_iff {f : R} {M : Type u} [AddCommGroup M] [Module R M]
    (m₁ m₂ : M) (n₁ n₂ : ℕ) :
    locMk f m₁ n₁ = locMk f m₂ n₂ ↔
      ∃ k : ℕ, (f ^ (k + n₂)) • m₁ = (f ^ (k + n₁)) • m₂ := by
  rw [locMk, locMk, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    refine ⟨k, ?_⟩
    simpa [Submonoid.smul_def, smul_smul, pow_add] using hk
  · rintro ⟨k, hk⟩
    refine ⟨⟨f ^ k, k, rfl⟩, ?_⟩
    simpa [Submonoid.smul_def, smul_smul, pow_add] using hk

lemma mkLinearMap_eq_locMk (f : R) {M : Type u} [AddCommGroup M] [Module R M] (m : M) :
    LocalizedModule.mkLinearMap (Submonoid.powers f) M m = locMk f m 0 := by
  change LocalizedModule.mk m (1 : Submonoid.powers f) =
    LocalizedModule.mk m (⟨f ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers f)
  congr 1; ext; simp

lemma locMk_zero_iff {f : R} {M : Type u} [AddCommGroup M] [Module R M] (m : M) (n : ℕ) :
    locMk f m n = 0 ↔ ∃ k : ℕ, (f ^ k) • m = 0 := by
  have hz : (0 : Loc f M) = locMk f 0 0 := by
    simp [locMk]
  rw [hz, locMk_eq_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨k, by simpa using hk⟩⟩

lemma locMk_surj (f : R) {M : Type u} [AddCommGroup M] [Module R M] (z : Loc f M) :
    ∃ (m : M) (n : ℕ), z = locMk f m n := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨_, n, rfl⟩
    exact ⟨m, n, rfl⟩

lemma locMk_add (f : R) {M : Type u} [AddCommGroup M] [Module R M]
    (m₁ m₂ : M) (n₁ n₂ : ℕ) :
    locMk f m₁ n₁ + locMk f m₂ n₂ = locMk f ((f ^ n₂) • m₁ + (f ^ n₁) • m₂) (n₁ + n₂) := by
  simp only [locMk, LocalizedModule.mk_add_mk, Submonoid.smul_def]
  congr 1; ext; simp [pow_add]

lemma locMk_add_same (f : R) {M : Type u} [AddCommGroup M] [Module R M]
    (m₁ m₂ : M) (n : ℕ) :
    locMk f m₁ n + locMk f m₂ n = locMk f (m₁ + m₂) n := by
  rw [locMk_add, locMk_eq_iff]
  exact ⟨0, by simp [pow_add, smul_add, mul_smul]⟩

lemma locMk_smul (f : R) {M : Type u} [AddCommGroup M] [Module R M]
    (r : R) (m : M) (n : ℕ) :
    r • locMk f m n = locMk f (r • m) n :=
  LocalizedModule.smul'_mk r m (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)

lemma locMk_neg (f : R) {M : Type u} [AddCommGroup M] [Module R M] (m : M) (n : ℕ) :
    -locMk f m n = locMk f (-m) n := by
  apply neg_eq_of_add_eq_zero_right
  rw [locMk_add_same, add_neg_cancel, locMk_zero_iff]
  exact ⟨0, by simp⟩

lemma locMk_sub_same (f : R) {M : Type u} [AddCommGroup M] [Module R M]
    (m₁ m₂ : M) (n : ℕ) :
    locMk f m₁ n - locMk f m₂ n = locMk f (m₁ - m₂) n := by
  rw [sub_eq_add_neg, locMk_neg, locMk_add_same, sub_eq_add_neg]

lemma locMk_scale (f : R) {M : Type u} [AddCommGroup M] [Module R M]
    (m : M) (n k : ℕ) :
    locMk f m n = locMk f ((f ^ k) • m) (n + k) := by
  rw [locMk_eq_iff]
  exact ⟨0, by simp [pow_add, mul_smul]⟩

lemma loc_surjective_of_injective [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (f : R) :
    Function.Surjective (LocalizedModule.mkLinearMap (Submonoid.powers f) E) := by
  intro z
  obtain ⟨e, n, rfl⟩ := locMk_surj f z
  let ann : ℕ → Ideal R := fun k =>
    { carrier := {r : R | r * f ^ k = 0}
      add_mem' := fun ha hb => by change _ = 0; rw [add_mul, ha, hb, add_zero]
      zero_mem' := zero_mul _
      smul_mem' := fun c r hr => by change _ = 0; rw [smul_eq_mul, mul_assoc, hr, mul_zero] }
  have hmono : Monotone ann := fun i j hij r hr => by
    change r * f ^ j = 0
    have : f ^ j = f ^ i * f ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
    rw [this, ← mul_assoc, hr, zero_mul]
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨ann, hmono⟩
  let mult : R →ₗ[R] R := LinearMap.mulRight R (f ^ (n + k))
  let val : R →ₗ[R] E := (LinearMap.lsmul R E).flip e ∘ₗ LinearMap.mulRight R (f ^ k)
  have hker : LinearMap.ker mult ≤ LinearMap.ker val := by
    intro r hr
    have hr' : r ∈ ann (k + n) := by simpa [mult, ann, add_comm] using hr
    have hstab : ann (k + n) = ann k := (hk (k + n) (Nat.le_add_right k n)).symm
    rw [hstab] at hr'
    have hrk : r * f ^ k = 0 := hr'
    simp [val, hrk]
  let g : LinearMap.range mult →ₗ[R] E :=
    (LinearMap.ker mult).liftQ val hker ∘ₗ mult.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h, hh⟩ := Module.Injective.out (R := R) (Q := E)
    (LinearMap.range mult).subtype (fun _ _ hxy => Subtype.ext hxy) g
  refine ⟨h 1, ?_⟩
  rw [mkLinearMap_eq_locMk, locMk_eq_iff]
  refine ⟨k, ?_⟩
  have h1 : f ^ (k + n) • h 1 = h (f ^ (n + k)) := by
    rw [← h.map_smul, smul_eq_mul, mul_one, add_comm]
  rw [h1, add_zero]
  have hsub := hh (mult.rangeRestrict 1)
  have hmr : (LinearMap.range mult).subtype (mult.rangeRestrict 1) = f ^ (n + k) := by
    simp [mult]
  have hgv : g (mult.rangeRestrict 1) = (f ^ k) • e := by
    change (LinearMap.ker mult).liftQ val hker
      (mult.quotKerEquivRange.symm (mult.rangeRestrict 1)) = (f ^ k) • e
    have hq : mult.quotKerEquivRange.symm (mult.rangeRestrict 1) = Submodule.Quotient.mk 1 := by
      apply mult.quotKerEquivRange.injective
      exact (mult.quotKerEquivRange.apply_symm_apply _).trans rfl
    rw [hq, Submodule.liftQ_apply]
    simp [val]
  rw [hmr, hgv] at hsub
  exact hsub

lemma injective_loc [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (f : R) :
    Module.Injective R (Loc f E) := by
  classical
  refine Module.Baer.injective fun b g => ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian b : b.FG)
  have hrep : ∀ x : s, ∃ (e : E) (n : ℕ),
      g ⟨x.1, hs ▸ Submodule.subset_span x.2⟩ = locMk f e n :=
    fun x => locMk_surj f _
  choose efn nfn hrep using hrep
  let N : ℕ := s.attach.sup nfn
  let eN : s → E := fun x => (f ^ (N - nfn x)) • efn x
  have heN : ∀ x : s, g ⟨x.1, hs ▸ Submodule.subset_span x.2⟩ = locMk f (eN x) N := by
    intro x
    rw [hrep x, locMk_scale f (efn x) (nfn x) (N - nfn x)]
    have hle : nfn x ≤ N := Finset.le_sup (s.mem_attach x)
    simp [eN, Nat.add_sub_cancel' hle]
  let π : (s → R) →ₗ[R] b :=
    { toFun := fun v => ⟨∑ x : s, v x * x.1,
        hs ▸ Submodule.sum_mem _ fun x _ =>
          Submodule.smul_mem (Submodule.span R (s : Set R)) (v x)
            (Submodule.subset_span x.2)⟩
      map_add' := fun u v => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by ext; simp [mul_assoc, Finset.mul_sum] }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    rw [← hs] at hy
    refine Submodule.span_induction (p := fun z hz => ∃ v : s → R, π v = ⟨z, hs ▸ hz⟩)
      (fun x hx => ⟨Pi.single (M := fun _ : s => R) ⟨x, hx⟩ 1, by
        ext
        change ∑ i : s, Pi.single (M := fun _ : s => R) ⟨x, hx⟩ 1 i * i.1 = x
        rw [Finset.sum_eq_single ⟨x, hx⟩
          (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]⟩)
      ⟨0, by ext; simp [π]⟩
      (fun _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, by ext; simp [map_add, hu, hv]⟩)
      (fun c _ _ ⟨u, hu⟩ => ⟨c • u, by ext; simp [map_smul, hu]⟩) hy
  let φ : (s → R) →ₗ[R] E :=
    { toFun := fun v => ∑ x : s, v x • eN x
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [mul_smul, Finset.smul_sum] }
  have hgπ : ∀ v : s → R, g (π v) = locMk f (φ v) N := by
    intro v
    have hsum : π v = ∑ x : s, v x • (⟨x.1, hs ▸ Submodule.subset_span x.2⟩ : b) := by
      ext; simp [π]
    rw [hsum, map_sum]
    simp only [map_smul, heN, locMk_smul]
    change ∑ x : s, locMk f (v x • eN x) N = locMk f (∑ x : s, v x • eN x) N
    induction (Finset.univ : Finset s) using Finset.induction_on with
    | empty => simp [locMk]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, ih, locMk_add_same]
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian (LinearMap.ker π) : (LinearMap.ker π).FG)
  have hkt : ∀ w : t, ∃ k : ℕ, (f ^ k) • φ w.1 = 0 := by
    intro w
    have hw : w.1 ∈ LinearMap.ker π := ht ▸ Submodule.subset_span w.2
    have h0 : locMk f (φ w.1) N = 0 := by rw [← hgπ w.1, hw, map_zero]
    exact (locMk_zero_iff _ _).mp h0
  choose kfn hkfn using hkt
  let K : ℕ := t.attach.sup kfn
  let φK : (s → R) →ₗ[R] E := (f ^ K) • φ
  have hker : LinearMap.ker π ≤ LinearMap.ker φK := by
    intro v hv
    rw [← ht] at hv
    refine Submodule.span_induction (p := fun z _ => φK z = 0)
      (fun w hw => by
        change (f ^ K) • φ w = 0
        have hle : kfn ⟨w, hw⟩ ≤ K := Finset.le_sup (t.mem_attach ⟨w, hw⟩)
        have hpow : f ^ K = f ^ (K - kfn ⟨w, hw⟩) * f ^ kfn ⟨w, hw⟩ := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hpow, mul_smul, hkfn ⟨w, hw⟩, smul_zero])
      (map_zero φK)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hv
  let ψ : b →ₗ[R] E :=
    (LinearMap.ker π).liftQ φK hker ∘ₗ (π.quotKerEquivOfSurjective hπ_surj).symm.toLinearMap
  have hψπ : ∀ v : s → R, ψ (π v) = (f ^ K) • φ v := by
    intro v
    change (LinearMap.ker π).liftQ φK hker
      ((π.quotKerEquivOfSurjective hπ_surj).symm (π v)) = (f ^ K) • φ v
    have hq : (π.quotKerEquivOfSurjective hπ_surj).symm (π v) = Submodule.Quotient.mk v := by
      apply (π.quotKerEquivOfSurjective hπ_surj).injective; simp
    rw [hq]; rfl
  obtain ⟨h, hh⟩ := Module.Injective.out (R := R) (Q := E)
    b.subtype (fun _ _ hxy => Subtype.ext hxy) ψ
  refine ⟨(LinearMap.lsmul R (Loc f E)).flip (locMk f (h 1) (N + K)), fun x hx => ?_⟩
  change x • locMk f (h 1) (N + K) = g ⟨x, hx⟩
  obtain ⟨v, hv⟩ := hπ_surj ⟨x, hx⟩
  rw [locMk_smul]
  have hx1 : x • h 1 = ψ ⟨x, hx⟩ := by
    rw [← h.map_smul, smul_eq_mul, mul_one]
    exact hh ⟨x, hx⟩
  rw [hx1, ← hv, hψπ v, hgπ v, locMk_scale f (φ v) N K]

end InjectiveNoetherian

/-! ### Section 2. Functorial single-element localization maps and the 3-generator Cech complex -/

section CechComplex

variable {R : Type u} [CommRing R]

lemma isUnit_loc_end {f g : R} (h : f ∣ g) (M : Type u) [AddCommGroup M] [Module R M]
    (s : Submonoid.powers f) :
    IsUnit (Algebra.lsmul R R (Loc g M) s.1) := by
  rcases s with ⟨_, n, rfl⟩
  rcases h with ⟨c, rfl⟩
  let fcPow : Submonoid.powers (f * c) := ⟨(f * c) ^ n, ⟨n, rfl⟩⟩
  let invScalar : Localization (Submonoid.powers (f * c)) := Localization.mk (c ^ n) fcPow
  let invMap : Module.End R (Loc (f * c) M) :=
    { toFun := fun z => invScalar • z
      map_add' := fun x y => smul_add invScalar x y
      map_smul' := fun r x => by
        induction x using LocalizedModule.induction_on with
        | h m t =>
          change invScalar • (r • LocalizedModule.mk m t) =
            r • (invScalar • LocalizedModule.mk m t)
          simp only [invScalar, LocalizedModule.smul'_mk, LocalizedModule.mk_smul_mk,
            smul_comm r (c ^ n) m] }
  refine ⟨⟨Algebra.lsmul R R (Loc (f * c) M) (f ^ n), invMap, ?_, ?_⟩, rfl⟩
  · ext z
    induction z using LocalizedModule.induction_on with
    | h m t =>
      change (f ^ n) • (invScalar • LocalizedModule.mk m t) = LocalizedModule.mk m t
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      exact ⟨1, by simp [fcPow, Submonoid.smul_def, smul_smul, mul_pow, mul_comm]⟩
  · ext z
    induction z using LocalizedModule.induction_on with
    | h m t =>
      change invScalar • ((f ^ n) • LocalizedModule.mk m t) = LocalizedModule.mk m t
      rw [LocalizedModule.smul'_mk, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq]
      exact ⟨1, by simp [fcPow, Submonoid.smul_def, smul_smul, mul_pow, mul_comm]⟩

/-- Canonical `R`-linear localization map `Loc f M →ₗ[R] Loc g M` when `f ∣ g`. -/
noncomputable irreducible_def locDvd {f g : R} (h : f ∣ g)
    {M : Type u} [AddCommGroup M] [Module R M] : Loc f M →ₗ[R] Loc g M :=
  LocalizedModule.lift (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers g) M)
    (isUnit_loc_end h M)

lemma locDvd_mk {f g c : R} (h : g = f * c) {M : Type u} [AddCommGroup M] [Module R M]
    (m : M) (n : ℕ) :
    locDvd ⟨c, h⟩ (locMk f m n) = locMk g ((c ^ n) • m) n := by
  have heq : (f ^ n) • locDvd ⟨c, h⟩ (locMk f m n) = (f ^ n) • locMk g ((c ^ n) • m) n := by
    rw [← map_smul, locMk_smul, locMk_smul]
    have hlhs : locMk f ((f ^ n) • m) n =
        LocalizedModule.mkLinearMap (Submonoid.powers f) M m := by
      rw [mkLinearMap_eq_locMk, locMk_scale f m 0 n, zero_add]
    rw [hlhs]
    have hlift : locDvd ⟨c, h⟩ (LocalizedModule.mkLinearMap (Submonoid.powers f) M m) =
        LocalizedModule.mkLinearMap (Submonoid.powers g) M m := by
      rw [locDvd_def]
      exact LinearMap.congr_fun (LocalizedModule.lift_comp (Submonoid.powers f)
        (LocalizedModule.mkLinearMap (Submonoid.powers g) M) (isUnit_loc_end ⟨c, h⟩ M)) m
    rw [hlift, mkLinearMap_eq_locMk, locMk_scale g m 0 n, zero_add, h, mul_pow, mul_smul]
  rcases isUnit_loc_end (⟨c, h⟩ : f ∣ g) M ⟨f ^ n, ⟨n, rfl⟩⟩ with ⟨u, hu_eq⟩
  have hmul : u.val (locDvd ⟨c, h⟩ (locMk f m n)) = u.val (locMk g ((c ^ n) • m) n) := by
    rw [hu_eq]; exact heq
  have h1 := congrArg u.inv hmul
  change (u.inv * u.val) (locDvd ⟨c, h⟩ (locMk f m n)) =
    (u.inv * u.val) (locMk g ((c ^ n) • m) n) at h1
  rwa [u.inv_val, Module.End.one_apply, Module.End.one_apply] at h1

lemma locDvd_irrel {f g : R} (h1 h2 : f ∣ g) {M : Type u} [AddCommGroup M] [Module R M]
    (z : Loc f M) : locDvd h1 z = locDvd h2 z := rfl

lemma locDvd_comp {f g l : R} (h1 : f ∣ g) (h2 : g ∣ l)
    {M : Type u} [AddCommGroup M] [Module R M] (z : Loc f M) :
    locDvd h2 (locDvd h1 z) = locDvd (dvd_trans h1 h2) z := by
  have hd : f ∣ l := dvd_trans h1 h2
  change locDvd h2 (locDvd h1 z) = locDvd hd z
  cases h1 with
  | intro c₁ hc₁ =>
    cases h2 with
    | intro c₂ hc₂ =>
      obtain ⟨m, n, rfl⟩ := locMk_surj f z
      have hl : l = f * (c₁ * c₂) := by rw [hc₂, hc₁, mul_assoc]
      rw [locDvd_mk hc₁, locDvd_mk hc₂, locDvd_irrel hd ⟨c₁ * c₂, hl⟩, locDvd_mk hl]
      simp only [mul_pow, mul_smul]
      rw [smul_comm]

lemma locDvd_zero_iff {f c : R} {M : Type u} [AddCommGroup M] [Module R M] (z : Loc f M) :
    locDvd (⟨c, rfl⟩ : f ∣ f * c) z = 0 ↔ ∃ k : ℕ, (c ^ k) • z = 0 := by
  obtain ⟨m, n, rfl⟩ := locMk_surj f z
  rw [locDvd_mk rfl, locMk_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + n, ?_⟩
    rw [locMk_smul, locMk_zero_iff]
    refine ⟨k, ?_⟩
    simpa [mul_pow, pow_add, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hk
  · rintro ⟨k, hk⟩
    rw [locMk_smul, locMk_zero_iff] at hk
    rcases hk with ⟨j, hj⟩
    refine ⟨max k j, ?_⟩
    have hfac : (f * c) ^ max k j * c ^ n =
        (f ^ (max k j - j) * c ^ (max k j + n - k)) * (f ^ j * c ^ k) := by
      rw [mul_pow, mul_assoc, ← pow_add]
      have h1 : max k j = (max k j - j) + j := (Nat.sub_add_cancel (le_max_right k j)).symm
      have h2 : max k j + n = (max k j + n - k) + k :=
        (Nat.sub_add_cancel (le_trans (le_max_left k j) (Nat.le_add_right _ n))).symm
      calc f ^ max k j * c ^ (max k j + n)
          = f ^ ((max k j - j) + j) * c ^ ((max k j + n - k) + k) := by rw [← h1, ← h2]
        _ = (f ^ (max k j - j) * c ^ (max k j + n - k)) * (f ^ j * c ^ k) := by
            simp only [pow_add]; ring
    have hj' : (f ^ j * c ^ k) • m = 0 := by rwa [mul_smul]
    rw [smul_smul, hfac, mul_smul, hj', smul_zero]

lemma locDvd_surjective_of_injective [IsNoetherianRing R] {E : Type u}
    [AddCommGroup E] [Module R E] [Module.Injective R E] {f g : R} (h : f ∣ g) :
    Function.Surjective (locDvd h (M := E)) := by
  intro z
  rcases h with ⟨c, rfl⟩
  obtain ⟨e, n, rfl⟩ := locMk_surj (f * c) z
  have : Module.Injective R (Loc f E) := injective_loc f
  obtain ⟨w, hw⟩ := loc_surjective_of_injective (E := Loc f E) c (locMk c (locMk f e n) n)
  obtain ⟨e', m, rfl⟩ := locMk_surj f w
  rw [mkLinearMap_eq_locMk, locMk_eq_iff] at hw
  rcases hw with ⟨k, hk⟩
  rw [add_zero, locMk_smul, locMk_smul, locMk_eq_iff] at hk
  rcases hk with ⟨j, hj⟩
  refine ⟨locMk f ((f ^ n) • e') (m + n), ?_⟩
  rw [locDvd_mk rfl, locMk_eq_iff]
  refine ⟨max k j, ?_⟩
  have hrel : (f ^ (j + n) * c ^ (k + n)) • e' = (f ^ (j + m) * c ^ k) • e := by
    simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hj
  have hlhs : (f * c) ^ (max k j + n) * c ^ (m + n) * f ^ n =
      (f ^ (max k j - j + n) * c ^ (max k j - k + m + n)) * (f ^ (j + n) * c ^ (k + n)) := by
    have hkj : max k j = (max k j - j) + j := (Nat.sub_add_cancel (le_max_right k j)).symm
    have hkk : max k j = (max k j - k) + k := (Nat.sub_add_cancel (le_max_left k j)).symm
    calc (f * c) ^ (max k j + n) * c ^ (m + n) * f ^ n
        = f ^ (((max k j - j) + j) + n) * c ^ (((max k j - k) + k) + n) *
            c ^ (m + n) * f ^ n := by rw [mul_pow, ← hkj, ← hkk]
      _ = _ := by simp only [pow_add]; ring
  have hrhs : (f * c) ^ (max k j + (m + n)) =
      (f ^ (max k j - j + n) * c ^ (max k j - k + m + n)) * (f ^ (j + m) * c ^ k) := by
    have hkj : max k j = (max k j - j) + j := (Nat.sub_add_cancel (le_max_right k j)).symm
    have hkk : max k j = (max k j - k) + k := (Nat.sub_add_cancel (le_max_left k j)).symm
    calc (f * c) ^ (max k j + (m + n))
        = f ^ (((max k j - j) + j) + (m + n)) * c ^ (((max k j - k) + k) + (m + n)) := by
            rw [mul_pow, ← hkj, ← hkk]
      _ = _ := by simp only [pow_add]; ring
  rw [smul_smul, smul_smul, hlhs, hrhs, mul_smul, hrel, ← mul_smul]

lemma locDvd_torsion_surj [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (a : Ideal R) {f c : R} (z : Loc (f * c) E)
    (hz : z ∈ idealTorsionSubmodule a (Loc (f * c) E)) :
    ∃ w : Loc f E, w ∈ idealTorsionSubmodule a (Loc f E) ∧
      locDvd (⟨c, rfl⟩ : f ∣ f * c) w = z := by
  have : Module.Injective R (Loc f E) := injective_loc f
  have : Module.Injective R (idealTorsionSubmodule a (Loc f E)) := injective_idealTorsion a
  obtain ⟨e, n, rfl⟩ := locMk_surj (f * c) z
  rcases hz with ⟨m, hm⟩
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (a ^ m) : (a ^ m).FG)
  have hkill : ∀ r : s, ∃ k : ℕ, ((f * c) ^ k * r.1) • e = 0 := by
    intro r
    have h0 := hm r.1 (hs ▸ Submodule.subset_span r.2)
    rw [locMk_smul, locMk_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    exact ⟨k, by simpa [smul_smul] using hk⟩
  choose kfn hkfn using hkill
  let K : ℕ := s.attach.sup kfn
  let u₀ : Loc f E := locMk f ((c ^ K) • e) n
  have hu₀ : u₀ ∈ idealTorsionSubmodule a (Loc f E) := by
    refine ⟨m, fun r hr => ?_⟩
    rw [← hs] at hr
    refine Submodule.span_induction (p := fun x _ => x • u₀ = 0)
      (fun x hx => by
        simp only [u₀, locMk_smul, locMk_zero_iff]
        refine ⟨K, ?_⟩
        have hle : kfn ⟨x, hx⟩ ≤ K := Finset.le_sup (s.mem_attach ⟨x, hx⟩)
        have hK : K = (K - kfn ⟨x, hx⟩) + kfn ⟨x, hx⟩ := (Nat.sub_add_cancel hle).symm
        have hpow : f ^ K * (x * c ^ K) =
            (f * c) ^ (K - kfn ⟨x, hx⟩) * ((f * c) ^ kfn ⟨x, hx⟩ * x) := by
          calc f ^ K * (x * c ^ K)
              = f ^ ((K - kfn ⟨x, hx⟩) + kfn ⟨x, hx⟩) *
                  (x * c ^ ((K - kfn ⟨x, hx⟩) + kfn ⟨x, hx⟩)) := by rw [← hK]
            _ = _ := by simp [mul_pow, pow_add]; ring
        rw [smul_smul, smul_smul, mul_assoc, hpow, mul_smul, hkfn ⟨x, hx⟩, smul_zero])
      (zero_smul R u₀)
      (fun _ _ _ _ h1 h2 => by rw [add_smul, h1, h2, add_zero])
      (fun d _ _ h1 => by rw [smul_eq_mul, mul_smul, h1, smul_zero]) hr
  obtain ⟨wsub, hweq⟩ := loc_surjective_of_injective
    (E := idealTorsionSubmodule a (Loc f E)) c (locMk c ⟨u₀, hu₀⟩ (n + K))
  rcases wsub with ⟨w, hw⟩
  refine ⟨w, hw, ?_⟩
  rw [mkLinearMap_eq_locMk, locMk_eq_iff] at hweq
  rcases hweq with ⟨j, hj⟩
  have hj' : (c ^ (j + (n + K))) • w = (c ^ j) • u₀ := by
    simpa [add_zero] using congrArg Subtype.val hj
  have happ := congrArg (locDvd (⟨c, rfl⟩ : f ∣ f * c)) hj'
  rw [map_smul, map_smul] at happ
  simp only [u₀, locDvd_mk rfl] at happ
  obtain ⟨ew, nw, rfl⟩ := locMk_surj f w
  rw [locDvd_mk rfl, locMk_smul, locMk_smul, locMk_eq_iff] at happ
  rcases happ with ⟨l, hl⟩
  rw [locDvd_mk rfl, locMk_eq_iff]
  refine ⟨l + j + n + K, ?_⟩
  have h1 : (f * c) ^ (l + j + n + K + n) • (c ^ nw) • ew =
      (f ^ (j + n + K)) • ((f * c) ^ (l + n) • (c ^ (j + (n + K)) • (c ^ nw) • ew)) := by
    simp [smul_smul, mul_pow, pow_add]; ring_nf
  have h2 : (f * c) ^ (l + j + n + K + nw) • e =
      (f ^ (j + n + K)) • ((f * c) ^ (l + nw) • (c ^ j • (c ^ n) • (c ^ K) • e)) := by
    simp [smul_smul, mul_pow, pow_add]; ring_nf
  rw [h1, h2, hl]

/-- Functorial action of `Loc f` on an `R`-linear map `φ : M →ₗ[R] N`. -/
noncomputable def locMap (f : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) : Loc f M →ₗ[R] Loc f N :=
  (LocalizedModule.map (Submonoid.powers f) φ).restrictScalars R

lemma locMap_mk (f : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (m : M) (n : ℕ) :
    locMap f φ (locMk f m n) = locMk f (φ m) n :=
  LocalizedModule.map_mk (Submonoid.powers f) φ m ⟨f ^ n, ⟨n, rfl⟩⟩

lemma locDvd_locMap {f g : R} (h : f ∣ g) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (z : Loc f M) :
    locDvd h (locMap f φ z) = locMap g φ (locDvd h z) := by
  rcases h with ⟨c, rfl⟩
  obtain ⟨m, n, rfl⟩ := locMk_surj f z
  rw [locMap_mk, locDvd_mk rfl, locDvd_mk rfl, locMap_mk, map_smul]

lemma locMap_comp (f : R) {M N P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (φ : M →ₗ[R] N) (ψ : N →ₗ[R] P) (z : Loc f M) :
    locMap f ψ (locMap f φ z) = locMap f (ψ.comp φ) z := by
  obtain ⟨m, n, rfl⟩ := locMk_surj f z
  simp [locMap_mk]

lemma locMap_injective (f : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {φ : M →ₗ[R] N} (hφ : Function.Injective φ) :
    Function.Injective (locMap f φ) := by
  intro z₁ z₂ h
  have h0 : locMap f φ (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨m, n, hm⟩ := locMk_surj f (z₁ - z₂)
  rw [hm, locMap_mk, locMk_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  rw [← map_smul] at hk
  have : locMk f m n = 0 := (locMk_zero_iff _ _).mpr ⟨k, hφ (hk.trans φ.map_zero.symm)⟩
  exact sub_eq_zero.mp (hm.trans this)

lemma locMap_exact (f : R) {M N P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {φ : M →ₗ[R] N} {ψ : N →ₗ[R] P} (hex : Function.Exact φ ψ) :
    Function.Exact (locMap f φ) (locMap f ψ) := by
  intro z
  constructor
  · intro hz
    obtain ⟨y, n, rfl⟩ := locMk_surj f z
    rw [locMap_mk, locMk_zero_iff] at hz
    rcases hz with ⟨k, hk⟩
    rw [← map_smul] at hk
    obtain ⟨x, hx⟩ := (hex ((f ^ k) • y)).mp hk
    refine ⟨locMk f x (n + k), ?_⟩
    rw [locMap_mk, hx, ← locMk_scale]
  · rintro ⟨w, rfl⟩
    rw [locMap_comp]
    obtain ⟨x, n, rfl⟩ := locMk_surj f w
    rw [locMap_mk]
    have : ψ (φ x) = 0 := (hex (φ x)).mpr ⟨x, rfl⟩
    simp [this, locMk]

/-- Degrees 1, 2, 3 of the 3-generator Cech complex. -/
abbrev Cech1 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  Loc f₁ M × Loc f₂ M × Loc f₃ M

abbrev Cech2 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  Loc (f₂ * f₃) M × Loc (f₁ * f₃) M × Loc (f₁ * f₂) M

abbrev Cech3 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M] : Type u :=
  Loc (f₁ * f₂ * f₃) M

noncomputable def cechD0 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M] :
    M →ₗ[R] Cech1 f₁ f₂ f₃ M where
  toFun m := (locMk f₁ m 0, locMk f₂ m 0, locMk f₃ m 0)
  map_add' x y := by simp [locMk_add_same]
  map_smul' r x := by simp [locMk_smul]

noncomputable def cechD1 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M] :
    Cech1 f₁ f₂ f₃ M →ₗ[R] Cech2 f₁ f₂ f₃ M where
  toFun u :=
    (locDvd ⟨f₂, mul_comm f₂ f₃⟩ u.2.2 - locDvd ⟨f₃, rfl⟩ u.2.1,
     locDvd ⟨f₁, mul_comm f₁ f₃⟩ u.2.2 - locDvd ⟨f₃, rfl⟩ u.1,
     locDvd ⟨f₁, mul_comm f₁ f₂⟩ u.2.1 - locDvd ⟨f₂, rfl⟩ u.1)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, map_add] <;> abel
  map_smul' r x := by ext <;> simp [smul_sub]

noncomputable def cechD2 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M] :
    Cech2 f₁ f₂ f₃ M →ₗ[R] Cech3 f₁ f₂ f₃ M where
  toFun v :=
    locDvd ⟨f₁, by ring⟩ v.1 - locDvd ⟨f₂, by ring⟩ v.2.1 + locDvd ⟨f₃, rfl⟩ v.2.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r x := by simp [smul_sub, smul_add]

noncomputable def cech1Map (f₁ f₂ f₃ : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    Cech1 f₁ f₂ f₃ M →ₗ[R] Cech1 f₁ f₂ f₃ N :=
  (locMap f₁ φ).prodMap ((locMap f₂ φ).prodMap (locMap f₃ φ))

noncomputable def cech2Map (f₁ f₂ f₃ : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    Cech2 f₁ f₂ f₃ M →ₗ[R] Cech2 f₁ f₂ f₃ N :=
  (locMap (f₂ * f₃) φ).prodMap ((locMap (f₁ * f₃) φ).prodMap (locMap (f₁ * f₂) φ))

lemma cechD1_comp_D0 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M] (m : M) :
    cechD1 f₁ f₂ f₃ M (cechD0 f₁ f₂ f₃ M m) = 0 := by
  simp only [cechD1, cechD0, LinearMap.coe_mk, AddHom.coe_mk]
  rw [locDvd_mk (mul_comm f₂ f₃), locDvd_mk rfl, locDvd_mk (mul_comm f₁ f₃), locDvd_mk rfl,
    locDvd_mk (mul_comm f₁ f₂), locDvd_mk rfl]
  ext <;> simp

lemma cechD2_comp_D1 (f₁ f₂ f₃ : R) (M : Type u) [AddCommGroup M] [Module R M]
    (u : Cech1 f₁ f₂ f₃ M) :
    cechD2 f₁ f₂ f₃ M (cechD1 f₁ f₂ f₃ M u) = 0 := by
  rcases u with ⟨u₁, u₂, u₃⟩
  simp only [cechD2, cechD1, LinearMap.coe_mk, AddHom.coe_mk, map_sub, locDvd_comp]
  rw [locDvd_irrel (dvd_trans ⟨f₂, mul_comm f₂ f₃⟩ ⟨f₁, by ring⟩)
        (dvd_trans ⟨f₁, mul_comm f₁ f₃⟩ ⟨f₂, by ring⟩) u₃,
      locDvd_irrel (dvd_trans ⟨f₃, rfl⟩ ⟨f₁, by ring⟩)
        (dvd_trans ⟨f₁, mul_comm f₁ f₂⟩ ⟨f₃, rfl⟩) u₂,
      locDvd_irrel (dvd_trans ⟨f₃, rfl⟩ ⟨f₂, by ring⟩)
        (dvd_trans ⟨f₂, rfl⟩ ⟨f₃, rfl⟩) u₁]
  abel

lemma cechD0_eq_zero_iff (f₁ f₂ f₃ : R) {M : Type u} [AddCommGroup M] [Module R M] (m : M) :
    cechD0 f₁ f₂ f₃ M m = 0 ↔
      m ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) M := by
  rw [mem_torsion_span_triple_iff]
  simp only [cechD0, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, locMk_zero_iff]
  constructor
  · rintro ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩, ⟨k₃, h3⟩⟩
    refine ⟨max k₁ (max k₂ k₃), ?_, ?_, ?_⟩
    · have : max k₁ (max k₂ k₃) = (max k₁ (max k₂ k₃) - k₁) + k₁ :=
        (Nat.sub_add_cancel (le_max_left _ _)).symm
      rw [this, pow_add, mul_smul, h1, smul_zero]
    · have : max k₁ (max k₂ k₃) = (max k₁ (max k₂ k₃) - k₂) + k₂ :=
        (Nat.sub_add_cancel (le_trans (le_max_left _ _) (le_max_right _ _))).symm
      rw [this, pow_add, mul_smul, h2, smul_zero]
    · have : max k₁ (max k₂ k₃) = (max k₁ (max k₂ k₃) - k₃) + k₃ :=
        (Nat.sub_add_cancel (le_trans (le_max_right _ _) (le_max_right _ _))).symm
      rw [this, pow_add, mul_smul, h3, smul_zero]
  · rintro ⟨k, h1, h2, h3⟩
    exact ⟨⟨k, h1⟩, ⟨k, h2⟩, ⟨k, h3⟩⟩

lemma cechD0_nat (f₁ f₂ f₃ : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (m : M) :
    cech1Map f₁ f₂ f₃ φ (cechD0 f₁ f₂ f₃ M m) = cechD0 f₁ f₂ f₃ N (φ m) := by
  simp [cech1Map, cechD0, locMap_mk]

lemma cechD1_nat (f₁ f₂ f₃ : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (u : Cech1 f₁ f₂ f₃ M) :
    cech2Map f₁ f₂ f₃ φ (cechD1 f₁ f₂ f₃ M u) =
      cechD1 f₁ f₂ f₃ N (cech1Map f₁ f₂ f₃ φ u) := by
  rcases u with ⟨u₁, u₂, u₃⟩
  ext <;> simp [cech2Map, cech1Map, cechD1, map_sub, locDvd_locMap]

lemma cechD2_nat (f₁ f₂ f₃ : R) {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (v : Cech2 f₁ f₂ f₃ M) :
    locMap (f₁ * f₂ * f₃) φ (cechD2 f₁ f₂ f₃ M v) =
      cechD2 f₁ f₂ f₃ N (cech2Map f₁ f₂ f₃ φ v) := by
  rcases v with ⟨v₁, v₂, v₃⟩
  simp [cech2Map, cechD2, map_sub, map_add, locDvd_locMap]

lemma cechD2_surj_of_injective [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (f₁ f₂ f₃ : R) :
    Function.Surjective (cechD2 f₁ f₂ f₃ E) := by
  intro z
  obtain ⟨v₃, hv₃⟩ := locDvd_surjective_of_injective (E := E) (⟨f₃, rfl⟩ : f₁ * f₂ ∣ f₁ * f₂ * f₃) z
  refine ⟨(0, 0, v₃), ?_⟩
  simp [cechD2, hv₃]

lemma loc_torsion_surj [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (a : Ideal R) (f : R) (z : Loc f E)
    (hz : z ∈ idealTorsionSubmodule a (Loc f E)) :
    ∃ e : E, e ∈ idealTorsionSubmodule a E ∧ locMk f e 0 = z := by
  have : Module.Injective R (idealTorsionSubmodule a E) := injective_idealTorsion a
  obtain ⟨e₀, n, rfl⟩ := locMk_surj f z
  rcases hz with ⟨m, hm⟩
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (a ^ m) : (a ^ m).FG)
  have hkill : ∀ r : s, ∃ k : ℕ, (f ^ k * r.1) • e₀ = 0 := by
    intro r
    have h0 := hm r.1 (hs ▸ Submodule.subset_span r.2)
    rw [locMk_smul, locMk_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    exact ⟨k, by simpa [smul_smul] using hk⟩
  choose kfn hkfn using hkill
  let K : ℕ := s.attach.sup kfn
  have heK : (f ^ K) • e₀ ∈ idealTorsionSubmodule a E := by
    refine ⟨m, fun r hr => ?_⟩
    rw [← hs] at hr
    refine Submodule.span_induction (p := fun x _ => x • (f ^ K) • e₀ = 0)
      (fun x hx => by
        have hle : kfn ⟨x, hx⟩ ≤ K := Finset.le_sup (s.mem_attach ⟨x, hx⟩)
        have hK : K = (K - kfn ⟨x, hx⟩) + kfn ⟨x, hx⟩ := (Nat.sub_add_cancel hle).symm
        have hpow : x * f ^ K = f ^ (K - kfn ⟨x, hx⟩) * (f ^ kfn ⟨x, hx⟩ * x) := by
          conv_lhs => arg 2; rw [hK]
          rw [pow_add]; ring
        rw [smul_smul, hpow, mul_smul, hkfn ⟨x, hx⟩, smul_zero])
      (zero_smul R _)
      (fun _ _ _ _ h1 h2 => by rw [add_smul, h1, h2, add_zero])
      (fun d _ _ h1 => by rw [smul_eq_mul, mul_smul, h1, smul_zero]) hr
  obtain ⟨esub, heq⟩ := loc_surjective_of_injective
    (E := idealTorsionSubmodule a E) f (locMk f ⟨(f ^ K) • e₀, heK⟩ (n + K))
  rcases esub with ⟨e, he⟩
  refine ⟨e, he, ?_⟩
  rw [mkLinearMap_eq_locMk, locMk_eq_iff] at heq
  rcases heq with ⟨j, hj⟩
  have hj' : (f ^ (j + (n + K))) • e = (f ^ j) • (f ^ K) • e₀ := by
    simpa [add_zero] using congrArg Subtype.val hj
  rw [locMk_eq_iff]
  refine ⟨j + K, ?_⟩
  have hl : f ^ (j + K + n) = f ^ (j + (n + K)) := by congr 1; omega
  have hr : (f ^ (j + K + 0)) • e₀ = (f ^ j) • (f ^ K) • e₀ := by
    simp [pow_add, mul_smul]
  rw [hl, hr, hj']

lemma cechD2_exact_of_injective [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (f₁ f₂ f₃ : R) (v : Cech2 f₁ f₂ f₃ E)
    (hv : cechD2 f₁ f₂ f₃ E v = 0) :
    ∃ u : Cech1 f₁ f₂ f₃ E, cechD1 f₁ f₂ f₃ E u = v := by
  obtain ⟨u₂, hu₂⟩ := locDvd_surjective_of_injective (E := E)
    (⟨f₁, mul_comm f₁ f₂⟩ : f₂ ∣ f₁ * f₂) v.2.2
  let v' := v - cechD1 f₁ f₂ f₃ E (0, u₂, 0)
  have hv'3 : v'.2.2 = 0 := by simp [v', cechD1, hu₂]
  obtain ⟨u₃, hu₃⟩ := locDvd_surjective_of_injective (E := E)
    (⟨f₁, mul_comm f₁ f₃⟩ : f₃ ∣ f₁ * f₃) v'.2.1
  let v'' := v' - cechD1 f₁ f₂ f₃ E (0, 0, u₃)
  have hv''3 : v''.2.2 = 0 := by simp [v'', cechD1, hv'3]
  have hv''2 : v''.2.1 = 0 := by simp [v'', cechD1, hu₃]
  have hv''d : cechD2 f₁ f₂ f₃ E v'' = 0 := by
    simp [v'', v', map_sub, hv, cechD2_comp_D1]
  have h1 : locDvd (⟨f₁, by ring⟩ : f₂ * f₃ ∣ f₁ * f₂ * f₃) v''.1 = 0 := by
    simpa [cechD2, hv''2, hv''3] using hv''d
  have h1' : locDvd (⟨f₁, rfl⟩ : f₂ * f₃ ∣ f₂ * f₃ * f₁) v''.1 = 0 := by
    obtain ⟨e, n, he⟩ := locMk_surj (f₂ * f₃) v''.1
    rw [he, locDvd_mk (by ring : f₁ * f₂ * f₃ = f₂ * f₃ * f₁), locMk_zero_iff] at h1
    rw [he, locDvd_mk rfl, locMk_zero_iff, show f₂ * f₃ * f₁ = f₁ * f₂ * f₃ by ring]
    exact h1
  obtain ⟨k, hk⟩ := (locDvd_zero_iff v''.1).mp h1'
  have h23 : f₃ * f₂ = f₂ * f₃ * 1 := by ring
  have h32 : f₂ * f₃ = f₃ * f₂ * 1 := by ring
  let iso23 : Loc (f₂ * f₃) E →ₗ[R] Loc (f₃ * f₂) E := locDvd ⟨1, h23⟩
  let iso32 : Loc (f₃ * f₂) E →ₗ[R] Loc (f₂ * f₃) E := locDvd ⟨1, h32⟩
  have hiso : ∀ z, iso32 (iso23 z) = z := by
    intro z; obtain ⟨e, n, rfl⟩ := locMk_surj _ z
    dsimp only [iso23, iso32]
    rw [locDvd_mk h23, locDvd_mk h32, one_pow, one_smul, one_smul]
  have htors : iso23 v''.1 ∈
      idealTorsionSubmodule (Ideal.span ({f₁} : Set R)) (Loc (f₃ * f₂) E) := by
    refine ⟨k, fun r hr => ?_⟩
    rw [Ideal.span_singleton_pow] at hr
    rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
    have hc : (f₁ ^ k * c) • iso23 v''.1 = c • (f₁ ^ k) • iso23 v''.1 := by
      rw [mul_comm (f₁ ^ k) c, mul_smul]
    rw [hc, ← iso23.map_smul, hk, iso23.map_zero, smul_zero]
  obtain ⟨w, hwt, hweq⟩ := locDvd_torsion_surj (E := E) (Ideal.span ({f₁} : Set R))
    (iso23 v''.1) htors
  have hw23 : locDvd ⟨f₂, mul_comm f₂ f₃⟩ w = v''.1 := by
    have happ := congrArg iso32 hweq
    rw [hiso] at happ
    dsimp only [iso32] at happ
    rw [locDvd_comp,
        locDvd_irrel (dvd_trans ⟨f₂, rfl⟩ ⟨1, by ring⟩) ⟨f₂, mul_comm f₂ f₃⟩ w] at happ
    exact happ
  have hw13 : locDvd ⟨f₁, mul_comm f₁ f₃⟩ w = 0 := by
    rcases hwt with ⟨m, hm⟩
    have hf1_mem : f₁ ∈ Ideal.span ({f₁} : Set R) := Ideal.subset_span (Set.mem_singleton f₁)
    have hm' : (f₁ ^ m) • w = 0 := hm _ (Ideal.pow_mem_pow hf1_mem m)
    have h0 : locDvd ⟨f₁, rfl⟩ w = 0 := (locDvd_zero_iff w).mpr ⟨m, hm'⟩
    obtain ⟨e, n, rfl⟩ := locMk_surj f₃ w
    rw [locDvd_mk rfl, locMk_zero_iff] at h0
    rw [locDvd_mk (mul_comm f₁ f₃), locMk_zero_iff, mul_comm f₁ f₃]
    exact h0
  have hd : cechD1 f₁ f₂ f₃ E (0, 0, w) = v'' := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change locDvd _ w - locDvd _ 0 = v''.1; rw [map_zero, sub_zero, hw23]
    · change locDvd _ w - locDvd _ 0 = v''.2.1; rw [map_zero, sub_zero, hw13, hv''2]
    · change locDvd _ 0 - locDvd _ 0 = v''.2.2; rw [map_zero, map_zero, sub_self, hv''3]
  refine ⟨(0, u₂, 0) + (0, 0, u₃) + (0, 0, w), ?_⟩
  simp only [map_add, hd, v'', v']
  abel

lemma cechD1_exact_of_injective [IsNoetherianRing R] {E : Type u} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (f₁ f₂ f₃ : R) (u : Cech1 f₁ f₂ f₃ E)
    (hu : cechD1 f₁ f₂ f₃ E u = 0) :
    ∃ e : E, cechD0 f₁ f₂ f₃ E e = u := by
  obtain ⟨e₀, he₀⟩ := loc_surjective_of_injective (E := E) f₁ u.1
  rw [mkLinearMap_eq_locMk] at he₀
  let u' := u - cechD0 f₁ f₂ f₃ E e₀
  have hu'1 : u'.1 = 0 := sub_eq_zero.mpr he₀.symm
  have hu'd : cechD1 f₁ f₂ f₃ E u' = 0 := by simp [u', map_sub, hu, cechD1_comp_D0]
  have h21 : locDvd ⟨f₁, mul_comm f₁ f₂⟩ u'.2.1 = 0 := by
    have h := congrArg (fun x => x.2.2) hu'd
    change locDvd ⟨f₁, mul_comm f₁ f₂⟩ u'.2.1 - locDvd ⟨f₂, rfl⟩ u'.1 = 0 at h
    rw [hu'1, map_zero, sub_zero] at h
    exact h
  have h21' : locDvd ⟨f₁, rfl⟩ u'.2.1 = 0 := by
    obtain ⟨e, n, he⟩ := locMk_surj f₂ u'.2.1
    rw [he, locDvd_mk (mul_comm f₁ f₂), locMk_zero_iff] at h21
    rw [he, locDvd_mk rfl, locMk_zero_iff, mul_comm f₂ f₁]
    exact h21
  obtain ⟨k₁, hk₁⟩ := (locDvd_zero_iff u'.2.1).mp h21'
  have ht₁ : u'.2.1 ∈ idealTorsionSubmodule (Ideal.span ({f₁} : Set R)) (Loc f₂ E) := by
    refine ⟨k₁, fun r hr => ?_⟩
    rw [Ideal.span_singleton_pow] at hr
    rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
    rw [mul_comm, mul_smul, hk₁, smul_zero]
  obtain ⟨e₁, he₁t, he₁⟩ := loc_torsion_surj (E := E) (Ideal.span ({f₁} : Set R)) f₂ u'.2.1 ht₁
  have he₁_1 : locMk f₁ e₁ 0 = 0 := by
    rcases he₁t with ⟨m, hm⟩
    have hf1_mem : f₁ ∈ Ideal.span ({f₁} : Set R) := Ideal.subset_span (Set.mem_singleton f₁)
    exact (locMk_zero_iff _ _).mpr ⟨m, hm _ (Ideal.pow_mem_pow hf1_mem m)⟩
  let u'' := u' - cechD0 f₁ f₂ f₃ E e₁
  have hu''1 : u''.1 = 0 := by simp [u'', cechD0, hu'1, he₁_1]
  have hu''2 : u''.2.1 = 0 := by simp [u'', cechD0, he₁]
  have hu''d : cechD1 f₁ f₂ f₃ E u'' = 0 := by simp [u'', map_sub, hu'd, cechD1_comp_D0]
  have h32 : locDvd ⟨f₂, rfl⟩ u''.2.2 = 0 := by
    have h := congrArg Prod.fst hu''d
    simp only [cechD1, LinearMap.coe_mk, AddHom.coe_mk, hu''2, map_zero, sub_zero,
      Prod.fst_zero] at h
    obtain ⟨e, n, he⟩ := locMk_surj f₃ u''.2.2
    rw [he, locDvd_mk (mul_comm f₂ f₃), locMk_zero_iff] at h
    rw [he, locDvd_mk rfl, locMk_zero_iff, mul_comm f₃ f₂]; exact h
  have h31 : locDvd ⟨f₁, rfl⟩ u''.2.2 = 0 := by
    have h := congrArg (fun x => x.2.1) hu''d
    simp only [cechD1, LinearMap.coe_mk, AddHom.coe_mk, hu''1, map_zero, sub_zero,
      Prod.snd_zero, Prod.fst_zero] at h
    obtain ⟨e, n, he⟩ := locMk_surj f₃ u''.2.2
    rw [he, locDvd_mk (mul_comm f₁ f₃), locMk_zero_iff] at h
    rw [he, locDvd_mk rfl, locMk_zero_iff, mul_comm f₃ f₁]; exact h
  obtain ⟨j₁, hj₁⟩ := (locDvd_zero_iff u''.2.2).mp h31
  obtain ⟨j₂, hj₂⟩ := (locDvd_zero_iff u''.2.2).mp h32
  have ht₁₂ : u''.2.2 ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₂} : Set R)) (Loc f₃ E) := by
    rw [mem_torsion_span_triple_iff]
    refine ⟨max j₁ j₂, ?_, ?_, ?_⟩
    · rw [show max j₁ j₂ = (max j₁ j₂ - j₁) + j₁ from (Nat.sub_add_cancel (le_max_left _ _)).symm,
        pow_add, mul_smul, hj₁, smul_zero]
    · rw [show max j₁ j₂ = (max j₁ j₂ - j₂) + j₂ from (Nat.sub_add_cancel (le_max_right _ _)).symm,
        pow_add, mul_smul, hj₂, smul_zero]
    · rw [show max j₁ j₂ = (max j₁ j₂ - j₂) + j₂ from (Nat.sub_add_cancel (le_max_right _ _)).symm,
        pow_add, mul_smul, hj₂, smul_zero]
  obtain ⟨e₂, he₂t, he₂⟩ :=
    loc_torsion_surj (E := E) (Ideal.span ({f₁, f₂, f₂} : Set R)) f₃ u''.2.2 ht₁₂
  obtain ⟨m, hm1, hm2, _⟩ := (mem_torsion_span_triple_iff f₁ f₂ f₂ e₂).mp he₂t
  have he₂_1 : locMk f₁ e₂ 0 = 0 := (locMk_zero_iff _ _).mpr ⟨m, hm1⟩
  have he₂_2 : locMk f₂ e₂ 0 = 0 := (locMk_zero_iff _ _).mpr ⟨m, hm2⟩
  have hd : cechD0 f₁ f₂ f₃ E e₂ = u'' := by
    ext
    · simp [cechD0, hu''1, he₂_1]
    · simp [cechD0, hu''2, he₂_2]
    · simp [cechD0, he₂]
  refine ⟨e₀ + e₁ + e₂, ?_⟩
  simp only [map_add, hd, u'', u']
  abel

/-- The 3rd Cech cohomology module `Ȟ^3(f₁, f₂, f₃; R)`. -/
abbrev CechH3 (f₁ f₂ f₃ : R) : Type u :=
  Cech3 f₁ f₂ f₃ R ⧸ LinearMap.range (cechD2 f₁ f₂ f₃ R)

noncomputable def cechClass (f₁ f₂ f₃ : R) (r : R) (n : ℕ) : CechH3 f₁ f₂ f₃ :=
  Submodule.Quotient.mk (locMk (f₁ * f₂ * f₃) r n)

/-- Class `[r / (f₁^a * f₂^b * f₃^c)]` in `CechH3 f₁ f₂ f₃`. -/
noncomputable def frac3 (f₁ f₂ f₃ : R) (r : R) (a b c : ℕ) : CechH3 f₁ f₂ f₃ :=
  let n := max a (max b c)
  cechClass f₁ f₂ f₃ (f₁ ^ (n - a) * f₂ ^ (n - b) * f₃ ^ (n - c) * r) n

lemma cechClass_scale (f₁ f₂ f₃ : R) (r : R) (n k : ℕ) :
    cechClass f₁ f₂ f₃ ((f₁ * f₂ * f₃) ^ k * r) (n + k) = cechClass f₁ f₂ f₃ r n := by
  simp only [cechClass]
  congr 1
  exact (locMk_scale (f₁ * f₂ * f₃) r n k).symm

lemma frac3_eq_cechClass (f₁ f₂ f₃ : R) (r : R) {a b c N : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    frac3 f₁ f₂ f₃ r a b c =
      cechClass f₁ f₂ f₃ (f₁ ^ (N - a) * f₂ ^ (N - b) * f₃ ^ (N - c) * r) N := by
  dsimp [frac3]
  set n := max a (max b c)
  have hn : n ≤ N := max_le ha (max_le hb hc)
  have hna : a ≤ n := le_max_left _ _
  have hnb : b ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnc : c ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN : N = n + (N - n) := (Nat.add_sub_cancel' hn).symm
  have hpoly : f₁ ^ (N - a) * f₂ ^ (N - b) * f₃ ^ (N - c) * r =
      (f₁ * f₂ * f₃) ^ (N - n) * (f₁ ^ (n - a) * f₂ ^ (n - b) * f₃ ^ (n - c) * r) := by
    rw [show N - a = (N - n) + (n - a) by omega,
        show N - b = (N - n) + (n - b) by omega,
        show N - c = (N - n) + (n - c) by omega]
    simp [mul_pow, pow_add]; ring
  have h1 := cechClass_scale f₁ f₂ f₃ (f₁ ^ (n - a) * f₂ ^ (n - b) * f₃ ^ (n - c) * r) n (N - n)
  rw [← hN, ← hpoly] at h1
  exact h1.symm

lemma frac3_add (f₁ f₂ f₃ : R) (r s : R) (a b c : ℕ) :
    frac3 f₁ f₂ f₃ (r + s) a b c = frac3 f₁ f₂ f₃ r a b c + frac3 f₁ f₂ f₃ s a b c := by
  simp only [frac3, cechClass, ← Submodule.Quotient.mk_add, locMk_add_same, mul_add]

lemma frac3_smul (f₁ f₂ f₃ : R) (s r : R) (a b c : ℕ) :
    s • frac3 f₁ f₂ f₃ r a b c = frac3 f₁ f₂ f₃ (s * r) a b c := by
  simp only [frac3, cechClass, ← Submodule.Quotient.mk_smul, locMk_smul, smul_eq_mul]
  congr 2; ring

lemma frac3_zero_of_a_zero (f₁ f₂ f₃ : R) (r : R) (b c : ℕ) :
    frac3 f₁ f₂ f₃ r 0 b c = 0 := by
  let N := max b c
  rw [frac3_eq_cechClass f₁ f₂ f₃ r (N := N) (Nat.zero_le N) (le_max_left b c) (le_max_right b c),
      cechClass, Submodule.Quotient.mk_eq_zero]
  refine ⟨(locMk (f₂ * f₃) (f₂ ^ (N - b) * f₃ ^ (N - c) * r) N, 0, 0), ?_⟩
  simp only [cechD2, LinearMap.coe_mk, AddHom.coe_mk, map_zero, sub_zero, add_zero,
    locDvd_mk (by ring : f₁ * f₂ * f₃ = f₂ * f₃ * f₁), smul_eq_mul, Nat.sub_zero]
  congr 1; ring

lemma frac3_zero_of_b_zero (f₁ f₂ f₃ : R) (r : R) (a c : ℕ) :
    frac3 f₁ f₂ f₃ r a 0 c = 0 := by
  let N := max a c
  rw [frac3_eq_cechClass f₁ f₂ f₃ r (N := N) (le_max_left a c) (Nat.zero_le N) (le_max_right a c),
      cechClass, Submodule.Quotient.mk_eq_zero]
  refine ⟨(0, -locMk (f₁ * f₃) (f₁ ^ (N - a) * f₃ ^ (N - c) * r) N, 0), ?_⟩
  simp only [cechD2, LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_neg, sub_neg_eq_add,
    zero_add, add_zero, locDvd_mk (by ring : f₁ * f₂ * f₃ = f₁ * f₃ * f₂), smul_eq_mul,
    Nat.sub_zero]
  congr 1; ring

lemma frac3_zero_of_c_zero (f₁ f₂ f₃ : R) (r : R) (a b : ℕ) :
    frac3 f₁ f₂ f₃ r a b 0 = 0 := by
  let N := max a b
  rw [frac3_eq_cechClass f₁ f₂ f₃ r (N := N) (le_max_left a b) (le_max_right a b) (Nat.zero_le N),
      cechClass, Submodule.Quotient.mk_eq_zero]
  refine ⟨(0, 0, locMk (f₁ * f₂) (f₁ ^ (N - a) * f₂ ^ (N - b) * r) N), ?_⟩
  simp only [cechD2, LinearMap.coe_mk, AddHom.coe_mk, map_zero, sub_zero, zero_add,
    locDvd_mk (rfl : f₁ * f₂ * f₃ = f₁ * f₂ * f₃), smul_eq_mul, Nat.sub_zero]
  congr 1; ring

lemma frac3_cancel_a (f₁ f₂ f₃ : R) (r : R) (a b c k : ℕ) :
    frac3 f₁ f₂ f₃ (f₁ ^ k * r) (a + k) b c = frac3 f₁ f₂ f₃ r a b c := by
  let N := a + k + b + c
  rw [frac3_eq_cechClass f₁ f₂ f₃ (f₁ ^ k * r) (N := N) (by omega) (by omega) (by omega),
      frac3_eq_cechClass f₁ f₂ f₃ r (N := N) (by omega) (by omega) (by omega)]
  refine congrArg (fun x => cechClass f₁ f₂ f₃ x N) ?_
  rw [show N - a = (N - (a + k)) + k by omega, pow_add]; ring

lemma frac3_cancel_b (f₁ f₂ f₃ : R) (r : R) (a b c k : ℕ) :
    frac3 f₁ f₂ f₃ (f₂ ^ k * r) a (b + k) c = frac3 f₁ f₂ f₃ r a b c := by
  let N := a + b + k + c
  rw [frac3_eq_cechClass f₁ f₂ f₃ (f₂ ^ k * r) (N := N) (by omega) (by omega) (by omega),
      frac3_eq_cechClass f₁ f₂ f₃ r (N := N) (by omega) (by omega) (by omega)]
  refine congrArg (fun x => cechClass f₁ f₂ f₃ x N) ?_
  rw [show N - b = (N - (b + k)) + k by omega, pow_add]; ring

lemma frac3_cancel_c (f₁ f₂ f₃ : R) (r : R) (a b c k : ℕ) :
    frac3 f₁ f₂ f₃ (f₃ ^ k * r) a b (c + k) = frac3 f₁ f₂ f₃ r a b c := by
  let N := a + b + c + k
  rw [frac3_eq_cechClass f₁ f₂ f₃ (f₃ ^ k * r) (N := N) (by omega) (by omega) (by omega),
      frac3_eq_cechClass f₁ f₂ f₃ r (N := N) (by omega) (by omega) (by omega)]
  refine congrArg (fun x => cechClass f₁ f₂ f₃ x N) ?_
  rw [show N - c = (N - (c + k)) + k by omega, pow_add]; ring

lemma cechClass_eq_zero_iff (f₁ f₂ f₃ : R) (r : R) (n : ℕ) :
    cechClass f₁ f₂ f₃ r n = 0 →
      ∃ N : ℕ, (f₁ * f₂ * f₃) ^ N * r ∈
        Ideal.span ({f₁ ^ (N + n), f₂ ^ (N + n), f₃ ^ (N + n)} : Set R) := by
  intro h
  rw [cechClass, Submodule.Quotient.mk_eq_zero] at h
  rcases h with ⟨⟨v₁, v₂, v₃⟩, hv⟩
  obtain ⟨r₁, n₁, rfl⟩ := locMk_surj _ v₁
  obtain ⟨r₂, n₂, rfl⟩ := locMk_surj _ v₂
  obtain ⟨r₃, n₃, rfl⟩ := locMk_surj _ v₃
  simp only [cechD2, LinearMap.coe_mk, AddHom.coe_mk,
    locDvd_mk (by ring : f₁ * f₂ * f₃ = f₂ * f₃ * f₁),
    locDvd_mk (by ring : f₁ * f₂ * f₃ = f₁ * f₃ * f₂),
    locDvd_mk (rfl : f₁ * f₂ * f₃ = f₁ * f₂ * f₃), smul_eq_mul] at hv
  let M := n₁ + n₂ + n₃
  rw [locMk_scale _ (f₁ ^ n₁ * r₁) n₁ (n₂ + n₃),
      show n₁ + (n₂ + n₃) = M by omega,
      locMk_scale _ (f₂ ^ n₂ * r₂) n₂ (n₁ + n₃),
      show n₂ + (n₁ + n₃) = M by omega,
      locMk_scale _ (f₃ ^ n₃ * r₃) n₃ (n₁ + n₂),
      show n₃ + (n₁ + n₂) = M by omega,
      locMk_sub_same, locMk_add_same, locMk_eq_iff] at hv
  rcases hv with ⟨k, hk⟩
  simp only [smul_eq_mul] at hk
  refine ⟨k + M, ?_⟩
  rw [show k + M = k + (n₁ + n₂ + n₃) from rfl,
      show (f₁ * f₂ * f₃) ^ (k + (n₁ + n₂ + n₃)) * r =
        (f₁ * f₂ * f₃) ^ (k + M) * r from rfl, ← hk]
  have hmem1 : (f₁ * f₂ * f₃) ^ (k + n) * ((f₁ * f₂ * f₃) ^ (n₂ + n₃) * (f₁ ^ n₁ * r₁)) ∈
      Ideal.span ({f₁ ^ (k + M + n), f₂ ^ (k + M + n), f₃ ^ (k + M + n)} : Set R) := by
    have hf : (f₁ * f₂ * f₃) ^ (k + n) * ((f₁ * f₂ * f₃) ^ (n₂ + n₃) * (f₁ ^ n₁ * r₁)) =
        (f₂ ^ (k + n + n₂ + n₃) * f₃ ^ (k + n + n₂ + n₃) * r₁) * f₁ ^ (k + M + n) := by
      have : k + M + n = (k + n) + (n₂ + n₃) + n₁ := by omega
      rw [this]; simp [mul_pow, pow_add]; ring
    rw [hf]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hmem2 : (f₁ * f₂ * f₃) ^ (k + n) * ((f₁ * f₂ * f₃) ^ (n₁ + n₃) * (f₂ ^ n₂ * r₂)) ∈
      Ideal.span ({f₁ ^ (k + M + n), f₂ ^ (k + M + n), f₃ ^ (k + M + n)} : Set R) := by
    have hf : (f₁ * f₂ * f₃) ^ (k + n) * ((f₁ * f₂ * f₃) ^ (n₁ + n₃) * (f₂ ^ n₂ * r₂)) =
        (f₁ ^ (k + n + n₁ + n₃) * f₃ ^ (k + n + n₁ + n₃) * r₂) * f₂ ^ (k + M + n) := by
      have : k + M + n = (k + n) + (n₁ + n₃) + n₂ := by omega
      rw [this]; simp [mul_pow, pow_add]; ring
    rw [hf]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hmem3 : (f₁ * f₂ * f₃) ^ (k + n) * ((f₁ * f₂ * f₃) ^ (n₁ + n₂) * (f₃ ^ n₃ * r₃)) ∈
      Ideal.span ({f₁ ^ (k + M + n), f₂ ^ (k + M + n), f₃ ^ (k + M + n)} : Set R) := by
    have hf : (f₁ * f₂ * f₃) ^ (k + n) * ((f₁ * f₂ * f₃) ^ (n₁ + n₂) * (f₃ ^ n₃ * r₃)) =
        (f₁ ^ (k + n + n₁ + n₂) * f₂ ^ (k + n + n₁ + n₂) * r₃) * f₃ ^ (k + M + n) := by
      have : k + M + n = (k + n) + (n₁ + n₂) + n₃ := by omega
      rw [this]; simp [mul_pow, pow_add]; ring
    rw [hf]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  rw [mul_add, mul_sub]
  exact Ideal.add_mem _ (Ideal.sub_mem _ hmem1 hmem2) hmem3

end CechComplex

/-! ### Section 3. Zig-zag isomorphism `Ȟ^3 ≃ H^3_a(R)` and Koszul transition formula -/

section ZigzagAndKoszul

variable {R : Type u} [CommRing R]

section FixedResolution

variable (P : InjectiveResolution (ModuleCat.of R R))

private abbrev resObj (q : ℕ) : ModuleCat.{u} R := P.cocomplex.X q
private noncomputable abbrev resEta : R →ₗ[R] resObj P 0 := (P.ι.f 0).hom
private noncomputable abbrev resD (q : ℕ) : resObj P q →ₗ[R] resObj P (q + 1) :=
  (P.cocomplex.d q (q + 1)).hom

lemma resObj_injective (q : ℕ) : Module.Injective R (resObj P q) := by
  have : Injective (resObj P q) := P.injective q
  exact Module.injective_module_of_injective_object R (resObj P q)

lemma resEta_injective : Function.Injective (resEta P) :=
  (ModuleCat.mono_iff_injective (P.ι.f 0)).mp inferInstance

lemma resD_comp_eta : Function.Exact (resEta P) (resD P 0) := by
  have hcomm : P.ι.f 0 ≫ P.cocomplex.d 0 1 = 0 := by
    have h := P.ι.comm 0 1
    have hd0 : ((CochainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).d 0 1 = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (ModuleCat.of R R) 1
        (by simp)).eq_of_tgt _ _
    rw [hd0, Limits.zero_comp] at h
    exact h
  have hex : (ShortComplex.mk (P.ι.f 0) (P.cocomplex.d 0 1) hcomm).Exact :=
    ShortComplex.exact_of_f_is_kernel _ P.isLimitKernelFork
  exact LinearMap.exact_iff.mpr ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hex).symm

lemma resD_exact (q : ℕ) : Function.Exact (resD P q) (resD P (q + 1)) :=
  LinearMap.exact_iff.mpr
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (P.exact_succ q)).symm

lemma resD_comp_self (q : ℕ) (x : resObj P q) : resD P (q + 1) (resD P q x) = 0 :=
  (resD_exact P q (resD P q x)).mpr ⟨x, rfl⟩

/-- Concrete 3rd cohomology of `Γ_a(P.cocomplex)`. -/
def ConcreteH3 (a : Ideal R) : Type u :=
  LinearMap.ker (idealTorsionMap a (resD P 3)) ⧸
    LinearMap.range ((idealTorsionMap a (resD P 2)).codRestrict
      (LinearMap.ker (idealTorsionMap a (resD P 3)))
      (fun x => Subtype.ext (resD_comp_self P 2 x.1)))

noncomputable instance (a : Ideal R) : AddCommGroup (ConcreteH3 P a) := by
  unfold ConcreteH3; infer_instance

noncomputable instance (a : Ideal R) : Module R (ConcreteH3 P a) := by
  unfold ConcreteH3; infer_instance

noncomputable def concreteH3Map {a b : Ideal R} (h : a ≤ b) :
    ConcreteH3 P b →ₗ[R] ConcreteH3 P a :=
  Submodule.mapQ _ _
    { toFun := fun x =>
        ⟨⟨x.1.1,
          let ⟨n, hn⟩ := x.1.2
          ⟨n, fun r hr => hn r (Ideal.pow_right_mono h n hr)⟩⟩,
         Subtype.ext (show resD P 3 x.1.1 = 0 from congrArg Subtype.val
           (LinearMap.mem_ker.mp x.2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨y.1, let ⟨n, hn⟩ := y.2; ⟨n, fun r hr => hn r (Ideal.pow_right_mono h n hr)⟩⟩,
        rfl⟩)

/-! Balanced `Ext^3(A, R)` via `Hom_R(Q_•, P^•)` for a projective resolution `Q` of `A`,
giving the natural isomorphism `(localCohomology a 3).obj (of R R) ≅ ModuleCat.of R (ConcreteH3 P a)`. -/

private def HomExtZigzag {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    (f : Q.complex.X 3 ⟶ ModuleCat.of R R) (g : A ⟶ resObj P 3) : Prop :=
  ∃ (h₀ : Q.complex.X 2 ⟶ resObj P 0) (h₁ : Q.complex.X 1 ⟶ resObj P 1)
    (h₂ : Q.complex.X 0 ⟶ resObj P 2),
    Q.complex.d 3 2 ≫ h₀ = f ≫ P.ι.f 0 ∧
    Q.complex.d 2 1 ≫ h₁ = h₀ ≫ P.cocomplex.d 0 1 ∧
    Q.complex.d 1 0 ≫ h₂ = h₁ ≫ P.cocomplex.d 1 2 ∧
    Q.π.f 0 ≫ g = h₂ ≫ P.cocomplex.d 2 3

private lemma proj_exact_step {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    (p : ℕ) {E : ModuleCat.{u} R} [Injective E] (u : Q.complex.X (p + 1) ⟶ E)
    (hu : Q.complex.d (p + 2) (p + 1) ≫ u = 0) :
    ∃ v : Q.complex.X p ⟶ E, Q.complex.d (p + 1) p ≫ v = u := by
  have hex := Q.exact_succ p
  let S := ShortComplex.mk (Q.complex.d (p + 2) (p + 1)) (Q.complex.d (p + 1) p)
    (Q.complex.d_comp_d _ _ _)
  have hS : S.Exact := hex
  have hker : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS
  have hu_ker : LinearMap.ker S.g.hom ≤ LinearMap.ker u.hom := by
    rw [← hker]
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) x
  let bar : LinearMap.range S.g.hom →ₗ[R] E :=
    (LinearMap.ker S.g.hom).liftQ u.hom hu_ker ∘ₗ S.g.hom.quotKerEquivRange.symm.toLinearMap
  have : Module.Injective R E := Module.injective_module_of_injective_object R E
  obtain ⟨v, hv⟩ := Module.Injective.out (LinearMap.range S.g.hom).subtype
    (fun _ _ h => Subtype.ext h) bar
  refine ⟨ModuleCat.ofHom v, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change v (S.g.hom x) = u.hom x
  have h1 := hv (S.g.hom.rangeRestrict x)
  have h2 : S.g.hom.quotKerEquivRange.symm (S.g.hom.rangeRestrict x) =
      Submodule.Quotient.mk x := by
    apply S.g.hom.quotKerEquivRange.injective
    exact (S.g.hom.quotKerEquivRange.apply_symm_apply _).trans rfl
  change v (S.g.hom x) = (LinearMap.ker S.g.hom).liftQ u.hom hu_ker
    (S.g.hom.quotKerEquivRange.symm (S.g.hom.rangeRestrict x)) at h1
  rwa [h2, Submodule.liftQ_apply] at h1

private lemma proj_exact_aug {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    {E : ModuleCat.{u} R} (u : Q.complex.X 0 ⟶ E) (hu : Q.complex.d 1 0 ≫ u = 0) :
    ∃ g : A ⟶ E, Q.π.f 0 ≫ g = u :=
  ⟨Q.isColimitCokernelCofork.desc (Limits.CokernelCofork.ofπ u hu),
   Q.isColimitCokernelCofork.fac (Limits.CokernelCofork.ofπ u hu)
     Limits.WalkingParallelPair.one⟩

private lemma proj_lift_exact {X : ModuleCat.{u} R} [Projective X]
    {M₁ M₂ M₃ : ModuleCat.{u} R} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (hex : Function.Exact α.hom β.hom) (u : X ⟶ M₂) (hu : u ≫ β = 0) :
    ∃ v : X ⟶ M₁, v ≫ α = u := by
  let im := LinearMap.range α.hom
  let u' : X ⟶ ModuleCat.of R im := ModuleCat.ofHom
    (u.hom.codRestrict im fun x => (hex (u.hom x)).mp
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) x))
  let p : M₁ ⟶ ModuleCat.of R im := ModuleCat.ofHom α.hom.rangeRestrict
  have : Epi p := (ModuleCat.epi_iff_surjective p).mpr α.hom.surjective_rangeRestrict
  refine ⟨Projective.factorThru u' p, ?_⟩
  have hf := Projective.factorThru_comp u' p
  ext x
  exact congrArg Subtype.val (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hf) x)

private lemma homExtZigzag_exists {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    (f : Q.complex.X 3 ⟶ ModuleCat.of R R) (hf : Q.complex.d 4 3 ≫ f = 0) :
    ∃ g : A ⟶ resObj P 3, HomExtZigzag P Q f g ∧ g ≫ P.cocomplex.d 3 4 = 0 := by
  have h0 : ∀ x, (P.cocomplex.d 0 1).hom ((P.ι.f 0).hom x) = 0 :=
    fun x => (resD_comp_eta P _).mpr ⟨x, rfl⟩
  obtain ⟨h₀, hh₀⟩ := proj_exact_step Q 2 (f ≫ P.ι.f 0)
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hf) x
      change (P.ι.f 0).hom ((Q.complex.d 4 3 ≫ f).hom x) = 0
      rw [hx]; exact map_zero _))
  obtain ⟨h₁, hh₁⟩ := proj_exact_step Q 1 (h₀ ≫ P.cocomplex.d 0 1)
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₀) x
      change (P.cocomplex.d 0 1).hom ((Q.complex.d 3 2 ≫ h₀).hom x) = 0
      rw [hx]; exact h0 (f.hom x)))
  obtain ⟨h₂, hh₂⟩ := proj_exact_step Q 0 (h₁ ≫ P.cocomplex.d 1 2)
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₁) x
      have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (P.cocomplex.d_comp_d 0 1 2))
        (h₀.hom x)
      change (P.cocomplex.d 1 2).hom ((Q.complex.d 2 1 ≫ h₁).hom x) = 0
      rw [hx]; exact hd))
  obtain ⟨g, hg⟩ := proj_exact_aug Q (h₂ ≫ P.cocomplex.d 2 3)
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₂) x
      have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (P.cocomplex.d_comp_d 1 2 3))
        (h₁.hom x)
      change (P.cocomplex.d 2 3).hom ((Q.complex.d 1 0 ≫ h₂).hom x) = 0
      rw [hx]; exact hd))
  have hgd : g ≫ P.cocomplex.d 3 4 = 0 := by
    have : Epi (Q.π.f 0) := inferInstance
    apply (cancel_epi (Q.π.f 0)).mp
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg) x
    have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (P.cocomplex.d_comp_d 2 3 4))
      (h₂.hom x)
    change (P.cocomplex.d 3 4).hom ((Q.π.f 0 ≫ g).hom x) = 0
    rw [hx]; exact hd
  exact ⟨g, ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, hg⟩, hgd⟩

private lemma homExtZigzag_coboundary_iff {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    {f : Q.complex.X 3 ⟶ ModuleCat.of R R} {g : A ⟶ resObj P 3}
    (hz : HomExtZigzag P Q f g) :
    (∃ t : A ⟶ resObj P 2, t ≫ P.cocomplex.d 2 3 = g) ↔
      (∃ s : Q.complex.X 2 ⟶ ModuleCat.of R R, Q.complex.d 3 2 ≫ s = f) := by
  rcases hz with ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, hg⟩
  have hπ0 : ∀ x, (Q.π.f 0).hom ((Q.complex.d 1 0).hom x) = 0 := fun x => by
    have hc := Q.π.comm 1 0
    have hd : ((ChainComplex.single₀ (ModuleCat.{u} R)).obj A).d 1 0 = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 A 1
        (by simp)).eq_of_src _ _
    rw [hd, Limits.comp_zero] at hc
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hc.symm) x
  have h01 : ∀ x, (P.cocomplex.d 0 1).hom ((P.ι.f 0).hom x) = 0 :=
    fun x => (resD_comp_eta P _).mpr ⟨x, rfl⟩
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨y₁, hy₁⟩ := proj_lift_exact (resD_exact P 1) (h₂ - Q.π.f 0 ≫ t)
      (ModuleCat.hom_ext (LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg) x
        simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply] at hx ⊢
        rw [map_sub]; exact sub_eq_zero.mpr hx.symm))
    obtain ⟨y₀, hy₀⟩ := proj_lift_exact (resD_exact P 0) (h₁ - Q.complex.d 1 0 ≫ y₁)
      (ModuleCat.hom_ext (LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₂) x
        have hy := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hy₁) ((Q.complex.d 1 0).hom x)
        simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply] at hx hy ⊢
        rw [map_sub]
        have htd : (Q.π.f 0 ≫ t).hom ((Q.complex.d 1 0).hom x) = 0 := by
          change t.hom ((Q.π.f 0).hom ((Q.complex.d 1 0).hom x)) = 0
          rw [hπ0 x]; exact map_zero t.hom
        change (P.cocomplex.d 1 2).hom (h₁.hom x) -
          (P.cocomplex.d 1 2).hom (y₁.hom ((Q.complex.d 1 0).hom x)) = 0
        rw [← hx, hy, htd, sub_zero, sub_self]))
    obtain ⟨s, hs⟩ := proj_lift_exact (resD_comp_eta P) (h₀ - Q.complex.d 2 1 ≫ y₀)
      (ModuleCat.hom_ext (LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₁) x
        have hy := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hy₀) ((Q.complex.d 2 1).hom x)
        have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Q.complex.d_comp_d 2 1 0)) x
        simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply] at hx hy hd ⊢
        rw [map_sub]
        change (P.cocomplex.d 0 1).hom (h₀.hom x) -
          (P.cocomplex.d 0 1).hom (y₀.hom ((Q.complex.d 2 1).hom x)) = 0
        rw [← hx, hy, hd, map_zero, sub_zero, sub_self]))
    refine ⟨s, (cancel_mono (P.ι.f 0)).mp (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))⟩
    have hy := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hs) ((Q.complex.d 3 2).hom x)
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₀) x
    have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Q.complex.d_comp_d 3 2 1)) x
    change (s ≫ P.ι.f 0).hom ((Q.complex.d 3 2).hom x) = (f ≫ P.ι.f 0).hom x
    rw [hy, ← hx]
    change h₀.hom ((Q.complex.d 3 2).hom x) -
      y₀.hom ((Q.complex.d 3 2 ≫ Q.complex.d 2 1).hom x) = h₀.hom ((Q.complex.d 3 2).hom x)
    rw [hd]; simp
  · rintro ⟨s, rfl⟩
    obtain ⟨u₁, hu₁⟩ := proj_exact_step Q 1 (h₀ - s ≫ P.ι.f 0)
      (ModuleCat.hom_ext (LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₀) x
        change (Q.complex.d 3 2 ≫ h₀).hom x - ((Q.complex.d 3 2 ≫ s) ≫ P.ι.f 0).hom x = 0
        rw [hx, sub_self]))
    obtain ⟨u₀, hu₀⟩ := proj_exact_step Q 0 (h₁ - u₁ ≫ P.cocomplex.d 0 1)
      (ModuleCat.hom_ext (LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₁) x
        have hu := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu₁) x
        change (Q.complex.d 2 1 ≫ h₁).hom x - (P.cocomplex.d 0 1).hom ((Q.complex.d 2 1 ≫ u₁).hom x) = 0
        rw [hx, hu]
        rw [ModuleCat.hom_sub, LinearMap.sub_apply, map_sub]
        change (P.cocomplex.d 0 1).hom (h₀.hom x) -
          ((P.cocomplex.d 0 1).hom (h₀.hom x) -
            (P.cocomplex.d 0 1).hom ((P.ι.f 0).hom (s.hom x))) = 0
        rw [h01 (s.hom x), sub_zero, sub_self]))
    obtain ⟨t, ht⟩ := proj_exact_aug Q (h₂ - u₀ ≫ P.cocomplex.d 1 2)
      (ModuleCat.hom_ext (LinearMap.ext fun x => by
        have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₂) x
        have hu := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu₀) x
        have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (P.cocomplex.d_comp_d 0 1 2))
          (u₁.hom x)
        have hd0 : (P.cocomplex.d 1 2).hom ((P.cocomplex.d 0 1).hom (u₁.hom x)) = 0 := hd
        have hx' : h₂.hom ((Q.complex.d 1 0).hom x) = (P.cocomplex.d 1 2).hom (h₁.hom x) := hx
        have hu' : u₀.hom ((Q.complex.d 1 0).hom x) =
            h₁.hom x - (P.cocomplex.d 0 1).hom (u₁.hom x) := hu
        change h₂.hom ((Q.complex.d 1 0).hom x) -
          (P.cocomplex.d 1 2).hom (u₀.hom ((Q.complex.d 1 0).hom x)) = 0
        rw [hx', hu', map_sub, hd0, sub_zero, sub_self]))
    have : Epi (Q.π.f 0) := inferInstance
    refine ⟨t, (cancel_epi (Q.π.f 0)).mp (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))⟩
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg) x
    have hu := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ht) x
    have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (P.cocomplex.d_comp_d 1 2 3))
      (u₀.hom x)
    have hd0 : (P.cocomplex.d 2 3).hom ((P.cocomplex.d 1 2).hom (u₀.hom x)) = 0 := hd
    have hx' : g.hom ((Q.π.f 0).hom x) = (P.cocomplex.d 2 3).hom (h₂.hom x) := hx
    have hu' : t.hom ((Q.π.f 0).hom x) = h₂.hom x - (P.cocomplex.d 1 2).hom (u₀.hom x) := hu
    change (P.cocomplex.d 2 3).hom (t.hom ((Q.π.f 0).hom x)) = g.hom ((Q.π.f 0).hom x)
    rw [hu', map_sub, hx', hd0, sub_zero]

private lemma homExtZigzag_surj {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    (g : A ⟶ resObj P 3) (hgd : g ≫ P.cocomplex.d 3 4 = 0) :
    ∃ f : Q.complex.X 3 ⟶ ModuleCat.of R R,
      Q.complex.d 4 3 ≫ f = 0 ∧ HomExtZigzag P Q f g := by
  obtain ⟨h₂, hh₂⟩ := proj_lift_exact (resD_exact P 2) (Q.π.f 0 ≫ g)
    (ModuleCat.hom_ext (LinearMap.ext fun x =>
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hgd) ((Q.π.f 0).hom x)))
  have hπ0 : ∀ x, (Q.π.f 0).hom ((Q.complex.d 1 0).hom x) = 0 := fun x => by
    have hc := Q.π.comm 1 0
    have hd : ((ChainComplex.single₀ (ModuleCat.{u} R)).obj A).d 1 0 = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 A 1
        (by simp)).eq_of_src _ _
    rw [hd, Limits.comp_zero] at hc
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hc.symm) x
  obtain ⟨h₁, hh₁⟩ := proj_lift_exact (resD_exact P 1) (Q.complex.d 1 0 ≫ h₂)
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₂) ((Q.complex.d 1 0).hom x)
      change (h₂ ≫ P.cocomplex.d 2 3).hom ((Q.complex.d 1 0).hom x) = 0
      rw [hx]; change g.hom ((Q.π.f 0).hom ((Q.complex.d 1 0).hom x)) = 0
      rw [hπ0 x]; exact map_zero g.hom))
  obtain ⟨h₀, hh₀⟩ := proj_lift_exact (resD_exact P 0) (Q.complex.d 2 1 ≫ h₁)
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₁) ((Q.complex.d 2 1).hom x)
      have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Q.complex.d_comp_d 2 1 0)) x
      change (h₁ ≫ P.cocomplex.d 1 2).hom ((Q.complex.d 2 1).hom x) = 0
      rw [hx]; change h₂.hom ((Q.complex.d 2 1 ≫ Q.complex.d 1 0).hom x) = 0
      rw [hd]; simp))
  obtain ⟨f, hf⟩ := proj_lift_exact (resD_comp_eta P) (Q.complex.d 3 2 ≫ h₀)
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh₀) ((Q.complex.d 3 2).hom x)
      have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Q.complex.d_comp_d 3 2 1)) x
      change (h₀ ≫ P.cocomplex.d 0 1).hom ((Q.complex.d 3 2).hom x) = 0
      rw [hx]; change h₁.hom ((Q.complex.d 3 2 ≫ Q.complex.d 2 1).hom x) = 0
      rw [hd]; simp))
  have hfd : Q.complex.d 4 3 ≫ f = 0 :=
    (cancel_mono (P.ι.f 0)).mp (ModuleCat.hom_ext (LinearMap.ext fun x => by
      have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hf) ((Q.complex.d 4 3).hom x)
      have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Q.complex.d_comp_d 4 3 2)) x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] at hx hd ⊢
      rw [hx, hd, map_zero, map_zero]))
  exact ⟨f, hfd, h₀, h₁, h₂, hf.symm, hh₀.symm, hh₁.symm, hh₂.symm⟩

private lemma homExtZigzag_nat {A B : ModuleCat.{u} R}
    (QA : ProjectiveResolution A) (QB : ProjectiveResolution B)
    (π : A ⟶ B) (Φ : QA.complex ⟶ QB.complex) (hΦ : Φ.f 0 ≫ QB.π.f 0 = QA.π.f 0 ≫ π)
    {f : QB.complex.X 3 ⟶ ModuleCat.of R R} {g : B ⟶ resObj P 3}
    (hz : HomExtZigzag P QB f g) :
    HomExtZigzag P QA (Φ.f 3 ≫ f) (π ≫ g) := by
  rcases hz with ⟨h₀, h₁, h₂, hh₀, hh₁, hh₂, hg⟩
  refine ⟨Φ.f 2 ≫ h₀, Φ.f 1 ≫ h₁, Φ.f 0 ≫ h₂, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← Φ.comm 3 2, Category.assoc, hh₀]; rfl
  · rw [← Category.assoc, ← Φ.comm 2 1, Category.assoc, hh₁]; rfl
  · rw [← Category.assoc, ← Φ.comm 1 0, Category.assoc, hh₂]; rfl
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hΦ.symm) x
    have h2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg) ((Φ.f 0).hom x)
    change g.hom ((QA.π.f 0 ≫ π).hom x) = (h₂ ≫ P.cocomplex.d 2 3).hom ((Φ.f 0).hom x)
    rw [h1]; exact h2

private lemma homExtZigzag_add {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    {f₁ f₂ : Q.complex.X 3 ⟶ ModuleCat.of R R} {g₁ g₂ : A ⟶ resObj P 3}
    (h1 : HomExtZigzag P Q f₁ g₁) (h2 : HomExtZigzag P Q f₂ g₂) :
    HomExtZigzag P Q (f₁ + f₂) (g₁ + g₂) := by
  rcases h1 with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hag⟩
  rcases h2 with ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbg⟩
  refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, ?_, ?_, ?_, ?_⟩
  · rw [Preadditive.comp_add, ha₀, hb₀]; ext x
    exact (map_add (P.ι.f 0).hom (f₁.hom x) (f₂.hom x)).symm
  · rw [Preadditive.comp_add, ha₁, hb₁]; ext x
    exact (map_add (P.cocomplex.d 0 1).hom (a₀.hom x) (b₀.hom x)).symm
  · rw [Preadditive.comp_add, ha₂, hb₂]; ext x
    exact (map_add (P.cocomplex.d 1 2).hom (a₁.hom x) (b₁.hom x)).symm
  · ext x
    have h1x : g₁.hom ((Q.π.f 0).hom x) = (P.cocomplex.d 2 3).hom (a₂.hom x) :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hag) x
    have h2x : g₂.hom ((Q.π.f 0).hom x) = (P.cocomplex.d 2 3).hom (b₂.hom x) :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hbg) x
    change g₁.hom ((Q.π.f 0).hom x) + g₂.hom ((Q.π.f 0).hom x) =
      (P.cocomplex.d 2 3).hom (a₂.hom x + b₂.hom x)
    rw [h1x, h2x, map_add]

private lemma homExtZigzag_sub {A : ModuleCat.{u} R} (Q : ProjectiveResolution A)
    {f₁ f₂ : Q.complex.X 3 ⟶ ModuleCat.of R R} {g₁ g₂ : A ⟶ resObj P 3}
    (h1 : HomExtZigzag P Q f₁ g₁) (h2 : HomExtZigzag P Q f₂ g₂) :
    HomExtZigzag P Q (f₁ - f₂) (g₁ - g₂) := by
  rcases h1 with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hag⟩
  rcases h2 with ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbg⟩
  refine ⟨a₀ - b₀, a₁ - b₁, a₂ - b₂, ?_, ?_, ?_, ?_⟩
  · rw [Preadditive.comp_sub, ha₀, hb₀]; ext x
    exact (map_sub (P.ι.f 0).hom (f₁.hom x) (f₂.hom x)).symm
  · rw [Preadditive.comp_sub, ha₁, hb₁]; ext x
    exact (map_sub (P.cocomplex.d 0 1).hom (a₀.hom x) (b₀.hom x)).symm
  · rw [Preadditive.comp_sub, ha₂, hb₂]; ext x
    exact (map_sub (P.cocomplex.d 1 2).hom (a₁.hom x) (b₁.hom x)).symm
  · ext x
    have h1x : g₁.hom ((Q.π.f 0).hom x) = (P.cocomplex.d 2 3).hom (a₂.hom x) :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hag) x
    have h2x : g₂.hom ((Q.π.f 0).hom x) = (P.cocomplex.d 2 3).hom (b₂.hom x) :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hbg) x
    change g₁.hom ((Q.π.f 0).hom x) - g₂.hom ((Q.π.f 0).hom x) =
      (P.cocomplex.d 2 3).hom (a₂.hom x - b₂.hom x)
    rw [h1x, h2x, map_sub]

private lemma homExtZigzag_smul {A : ModuleCat.{u} R} (Q : ProjectiveResolution A) (c : R)
    {f : Q.complex.X 3 ⟶ ModuleCat.of R R} {g : A ⟶ resObj P 3}
    (h : HomExtZigzag P Q f g) :
    HomExtZigzag P Q (c • f) (c • g) := by
  rcases h with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hag⟩
  refine ⟨c • a₀, c • a₁, c • a₂, ?_, ?_, ?_, ?_⟩
  · ext x
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ha₀) x
    change c • a₀.hom ((Q.complex.d 3 2).hom x) = (P.ι.f 0).hom (c • f.hom x)
    exact (congrArg (c • ·) hx).trans ((P.ι.f 0).hom.map_smul c (f.hom x)).symm
  · ext x
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ha₁) x
    change c • a₁.hom ((Q.complex.d 2 1).hom x) = (P.cocomplex.d 0 1).hom (c • a₀.hom x)
    rw [(P.cocomplex.d 0 1).hom.map_smul]; exact congrArg (c • ·) hx
  · ext x
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp ha₂) x
    change c • a₂.hom ((Q.complex.d 1 0).hom x) = (P.cocomplex.d 1 2).hom (c • a₁.hom x)
    rw [(P.cocomplex.d 1 2).hom.map_smul]; exact congrArg (c • ·) hx
  · ext x
    have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hag) x
    change c • g.hom ((Q.π.f 0).hom x) = (P.cocomplex.d 2 3).hom (c • a₂.hom x)
    rw [(P.cocomplex.d 2 3).hom.map_smul]; exact congrArg (c • ·) hx

private lemma quot_torsion_apply {a J : Ideal R} {t : ℕ} (ht : a ^ t ≤ J)
    {E : ModuleCat.{u} R} (g : ModuleCat.of R (R ⧸ J) ⟶ E) :
    g.hom (Submodule.Quotient.mk 1) ∈ idealTorsionSubmodule a E :=
  ⟨t, fun r hr => by
    have hq : r • (Submodule.Quotient.mk (1 : R) : R ⧸ J) = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero J).mpr (ht hr)
    rw [← map_smul, hq, map_zero]⟩

/-- Natural map `((Ext R _ 3).obj (op (R ⧸ J))).obj (of R R) ⟶ of R (ConcreteH3 P a)`
whenever `a^t ≤ J`. -/
private noncomputable irreducible_def extToConcrete (a J : Ideal R) (t : ℕ) (ht : a ^ t ≤ J) :
    ((Ext R (ModuleCat.{u} R) 3).obj (Opposite.op (ModuleCat.of R (R ⧸ J)))).obj
      (ModuleCat.of R R) ⟶ ModuleCat.of R (ConcreteH3 P a) := by
  let A := ModuleCat.of R (R ⧸ J)
  let Q : ProjectiveResolution A := ProjectiveResolution.of A
  let CY := Q.complex.linearYonedaObj R (ModuleCat.of R R)
  let S := CY.sc' 2 3 4
  let toTors : (A ⟶ resObj P 3) → idealTorsionSubmodule a (resObj P 3) := fun g =>
    ⟨g.hom (Submodule.Quotient.mk 1), quot_torsion_apply ht g⟩
  let cycMap : LinearMap.ker S.g.hom →ₗ[R] ConcreteH3 P a :=
    { toFun := fun ⟨f, hf⟩ =>
        let hf' : Q.complex.d 4 3 ≫ f = 0 := hf
        let ex := homExtZigzag_exists P Q f hf'
        let g := Classical.choose ex
        let hgd := (Classical.choose_spec ex).2
        Submodule.Quotient.mk ⟨toTors g, Subtype.ext
          (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hgd) (Submodule.Quotient.mk 1))⟩
      map_add' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => by
        let f₁' : Q.complex.X 3 ⟶ ModuleCat.of R R := f₁
        let f₂' : Q.complex.X 3 ⟶ ModuleCat.of R R := f₂
        have hf₁' : Q.complex.d 4 3 ≫ f₁' = 0 := hf₁
        have hf₂' : Q.complex.d 4 3 ≫ f₂' = 0 := hf₂
        have hf₁₂' : Q.complex.d 4 3 ≫ (f₁' + f₂') = 0 := by
          rw [Preadditive.comp_add, hf₁', hf₂', add_zero]
        have hs₁ := (Classical.choose_spec (homExtZigzag_exists P Q f₁' hf₁')).1
        have hs₂ := (Classical.choose_spec (homExtZigzag_exists P Q f₂' hf₂')).1
        have hs₁₂ := (Classical.choose_spec (homExtZigzag_exists P Q (f₁' + f₂') hf₁₂')).1
        have hdiff : HomExtZigzag P Q 0
            (Classical.choose (homExtZigzag_exists P Q (f₁' + f₂') hf₁₂') -
              (Classical.choose (homExtZigzag_exists P Q f₁' hf₁') +
                Classical.choose (homExtZigzag_exists P Q f₂' hf₂'))) := by
          simpa only [sub_self] using
            homExtZigzag_sub P Q hs₁₂ (homExtZigzag_add P Q hs₁ hs₂)
        obtain ⟨u, hu⟩ := (homExtZigzag_coboundary_iff P Q hdiff).mpr ⟨0, Limits.comp_zero⟩
        exact (Submodule.Quotient.eq _).mpr
          ⟨⟨u.hom (Submodule.Quotient.mk 1), quot_torsion_apply ht u⟩,
           Subtype.ext (Subtype.ext
             (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Submodule.Quotient.mk 1)))⟩
      map_smul' := fun c ⟨f, hf⟩ => by
        let f' : Q.complex.X 3 ⟶ ModuleCat.of R R := f
        have hf' : Q.complex.d 4 3 ≫ f' = 0 := hf
        have hfc' : Q.complex.d 4 3 ≫ (c • f') = 0 := by
          rw [Linear.comp_smul, hf', smul_zero]
        have hs := (Classical.choose_spec (homExtZigzag_exists P Q f' hf')).1
        have hsc := (Classical.choose_spec (homExtZigzag_exists P Q (c • f') hfc')).1
        have hdiff : HomExtZigzag P Q 0
            (Classical.choose (homExtZigzag_exists P Q (c • f') hfc') -
              c • Classical.choose (homExtZigzag_exists P Q f' hf')) := by
          simpa only [sub_self] using
            homExtZigzag_sub P Q hsc (homExtZigzag_smul P Q c hs)
        obtain ⟨u, hu⟩ := (homExtZigzag_coboundary_iff P Q hdiff).mpr ⟨0, Limits.comp_zero⟩
        exact (Submodule.Quotient.eq _).mpr
          ⟨⟨u.hom (Submodule.Quotient.mk 1), quot_torsion_apply ht u⟩,
           Subtype.ext (Subtype.ext
             (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Submodule.Quotient.mk 1)))⟩ }
  have hkill : LinearMap.range S.moduleCatToCycles ≤ LinearMap.ker cycMap := by
    rintro _ ⟨s, rfl⟩
    change cycMap _ = 0
    dsimp [cycMap]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    let s' : Q.complex.X 2 ⟶ ModuleCat.of R R := s
    have hds : Q.complex.d 4 3 ≫ (Q.complex.d 3 2 ≫ s') = 0 := by
      rw [← Category.assoc, Q.complex.d_comp_d, Limits.zero_comp]
    have hspec := (Classical.choose_spec (homExtZigzag_exists P Q (Q.complex.d 3 2 ≫ s) hds)).1
    obtain ⟨u, hu⟩ := (homExtZigzag_coboundary_iff P Q hspec).mpr ⟨s', rfl⟩
    exact ⟨⟨u.hom (Submodule.Quotient.mk 1), quot_torsion_apply ht u⟩,
      Subtype.ext (Subtype.ext
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Submodule.Quotient.mk 1)))⟩
  exact ((Q.isoExt 3 (ModuleCat.of R R)) ≪≫
    (CY.homologyIsoSc' 2 3 4 (by simp) (by simp)) ≪≫
    S.moduleCatHomologyIso).hom ≫
    ModuleCat.ofHom ((LinearMap.range S.moduleCatToCycles).liftQ cycMap hkill)

private lemma ext_lift_apply {A B : ModuleCat.{u} R}
    (QA : ProjectiveResolution A) (QB : ProjectiveResolution B)
    (π : A ⟶ B) (Φ : QA.complex ⟶ QB.complex) (hΦ0 : Φ.f 0 ≫ QB.π.f 0 = QA.π.f 0 ≫ π)
    (f : QB.complex.X 3 ⟶ ModuleCat.of R R) (hf : QB.complex.d 4 3 ≫ f = 0)
    (hfA : QA.complex.d 4 3 ≫ (Φ.f 3 ≫ f) = 0) :
    let CYA := QA.complex.linearYonedaObj R (ModuleCat.of R R)
    let CYB := QB.complex.linearYonedaObj R (ModuleCat.of R R)
    let SA := CYA.sc' 2 3 4
    let SB := CYB.sc' 2 3 4
    let eA := QA.isoExt 3 (ModuleCat.of R R) ≪≫
      CYA.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ SA.moduleCatHomologyIso
    let eB := QB.isoExt 3 (ModuleCat.of R R) ≪≫
      CYB.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ SB.moduleCatHomologyIso
    (eB.inv ≫ ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app (ModuleCat.of R R) ≫
      eA.hom).hom (Submodule.Quotient.mk ⟨f, hf⟩) =
      Submodule.Quotient.mk ⟨Φ.f 3 ≫ f, hfA⟩ := by
  intro CYA CYB SA SB eA eB
  let F := ((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).rightOp
  let φop := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map Φ
  let ψ : CYB ⟶ CYA := (HomologicalComplex.unopFunctor _ _).map φop.op
  have hext : (QB.isoExt 3 (ModuleCat.of R R)).inv ≫
      ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app (ModuleCat.of R R) ≫
      (QA.isoExt 3 (ModuleCat.of R R)).hom = HomologicalComplex.homologyMap ψ 3 := by
    let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj QB.complex
    let L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj QA.complex
    have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality π QA QB Φ hΦ0 F 3
    have hunop : (QB.isoLeftDerivedObj F 3).hom.unop ≫ ((F.leftDerived 3).map π).unop =
        (HomologicalComplex.homologyMap φop 3).unop ≫ (QA.isoLeftDerivedObj F 3).hom.unop :=
      congrArg Quiver.Hom.unop hnat
    have hop : (K.homologyUnop 3).hom ≫ (HomologicalComplex.homologyMap φop 3).unop =
        HomologicalComplex.homologyMap ψ 3 ≫ (L.homologyUnop 3).hom :=
      congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality ψ 3)
    apply (cancel_mono (L.homologyUnop 3).hom).mp
    have hlhs : ((QB.isoExt 3 (ModuleCat.of R R)).inv ≫
        ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app (ModuleCat.of R R) ≫
        (QA.isoExt 3 (ModuleCat.of R R)).hom) ≫ (L.homologyUnop 3).hom =
        (K.homologyUnop 3).hom ≫
          (((QB.isoLeftDerivedObj F 3).hom.unop ≫ ((F.leftDerived 3).map π).unop) ≫
            (QA.isoLeftDerivedObj F 3).inv.unop) ≫
          ((L.homologyUnop 3).inv ≫ (L.homologyUnop 3).hom) := by
      dsimp only [ProjectiveResolution.isoExt, Ext, Iso.trans_inv, Iso.trans_hom,
        Iso.symm_inv, Iso.symm_hom, Iso.unop_inv, Iso.unop_hom]
      simp only [Category.assoc]; rfl
    have hL : (L.homologyUnop 3).inv ≫ (L.homologyUnop 3).hom = 𝟙 _ :=
      (L.homologyUnop 3).inv_hom_id
    have hQ : (QA.isoLeftDerivedObj F 3).hom.unop ≫ (QA.isoLeftDerivedObj F 3).inv.unop = 𝟙 _ :=
      congrArg Quiver.Hom.unop (QA.isoLeftDerivedObj F 3).inv_hom_id
    have hmid : (((QB.isoLeftDerivedObj F 3).hom.unop ≫ ((F.leftDerived 3).map π).unop) ≫
        (QA.isoLeftDerivedObj F 3).inv.unop) ≫
        ((L.homologyUnop 3).inv ≫ (L.homologyUnop 3).hom) =
        (HomologicalComplex.homologyMap φop 3).unop :=
      (congrArg (_ ≫ ·) hL).trans
        ((Category.comp_id _).trans
          ((congrArg (· ≫ (QA.isoLeftDerivedObj F 3).inv.unop) hunop).trans
            ((Category.assoc _ _ _).trans
              ((congrArg ((HomologicalComplex.homologyMap φop 3).unop ≫ ·) hQ).trans
                (Category.comp_id _)))))
    exact hlhs.trans ((congrArg ((K.homologyUnop 3).hom ≫ ·) hmid).trans hop)
  let θ := (HomologicalComplex.shortComplexFunctor' _ _ 2 3 4).map ψ
  have hsc_nat : HomologicalComplex.homologyMap ψ 3 ≫
      (CYA.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom =
      (CYB.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom ≫ ShortComplex.homologyMap θ := by
    let α := HomologicalComplex.natIsoSc' (ModuleCat.{u} R) (ComplexShape.up ℕ) 2 3 4
      (by simp) (by simp)
    let ψs := (HomologicalComplex.shortComplexFunctor _ _ 3).map ψ
    have h1 : ShortComplex.homologyMap (ψs ≫ α.hom.app CYA) =
        HomologicalComplex.homologyMap ψ 3 ≫
          (CYA.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom :=
      ShortComplex.homologyMap_comp ψs (α.hom.app CYA)
    have h2 : ShortComplex.homologyMap (α.hom.app CYB ≫ θ) =
        (CYB.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom ≫ ShortComplex.homologyMap θ :=
      ShortComplex.homologyMap_comp (α.hom.app CYB) θ
    have hnat' : ψs ≫ α.hom.app CYA = α.hom.app CYB ≫ θ := α.hom.naturality ψ
    have hmid : ShortComplex.homologyMap (ψs ≫ α.hom.app CYA) =
        ShortComplex.homologyMap (α.hom.app CYB ≫ θ) := hnat' ▸ rfl
    exact h1.symm.trans (hmid.trans h2)
  have hsh : eB.inv ≫ ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app
      (ModuleCat.of R R) ≫ eA.hom =
      SB.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap θ ≫ SA.moduleCatHomologyIso.hom := by
    dsimp only [eA, eB, Iso.trans_inv, Iso.trans_hom]
    simp only [Category.assoc]
    congr 1
    have hmid : (QB.isoExt 3 (ModuleCat.of R R)).inv ≫
        ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app (ModuleCat.of R R) ≫
        (QA.isoExt 3 (ModuleCat.of R R)).hom ≫
        (CYA.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom ≫ SA.moduleCatHomologyIso.hom =
        (CYB.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom ≫
          ShortComplex.homologyMap θ ≫ SA.moduleCatHomologyIso.hom := by
      have h1 := congrArg (· ≫ (CYA.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom ≫
        SA.moduleCatHomologyIso.hom) hext
      simp only [Category.assoc] at h1
      refine h1.trans ?_
      have h2 := congrArg (· ≫ SA.moduleCatHomologyIso.hom) hsc_nat
      simp only [Category.assoc] at h2
      exact h2
    rw [hmid, Iso.inv_hom_id_assoc]
  rw [hsh]
  have hπ : SB.moduleCatLeftHomologyData.π ≫ SB.moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap θ ≫ SA.moduleCatHomologyIso.hom =
      SB.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap θ ≫
      SA.moduleCatCyclesIso.hom ≫ SA.moduleCatLeftHomologyData.π := by
    dsimp only [ShortComplex.moduleCatHomologyIso, ShortComplex.moduleCatCyclesIso]
    rw [SB.moduleCatLeftHomologyData.π_comp_homologyIso_inv_assoc,
        ShortComplex.homologyπ_naturality_assoc,
        SA.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom]
  have happ := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hπ) ⟨f, hf⟩
  have hcyc : (SB.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap θ ≫
      SA.moduleCatCyclesIso.hom).hom ⟨f, hf⟩ = ⟨Φ.f 3 ≫ f, hfA⟩ := by
    have hcomp : SB.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap θ ≫
        SA.moduleCatCyclesIso.hom ≫ SA.moduleCatLeftHomologyData.i =
        SB.moduleCatLeftHomologyData.i ≫ θ.τ₂ := by
      rw [SA.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
          SB.moduleCatCyclesIso_inv_iCycles_assoc]
    exact Subtype.ext (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) ⟨f, hf⟩)
  have hl : (SB.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap θ ≫
      SA.moduleCatHomologyIso.hom).hom (Submodule.Quotient.mk ⟨f, hf⟩) =
      (SA.moduleCatLeftHomologyData.π).hom
        ((SB.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap θ ≫
          SA.moduleCatCyclesIso.hom).hom ⟨f, hf⟩) := happ
  rw [hl, hcyc]
  rfl

private lemma extToConcrete_spec (a J : Ideal R) (t : ℕ) (ht : a ^ t ≤ J)
    (Q : ProjectiveResolution (ModuleCat.of R (R ⧸ J)))
    (f : Q.complex.X 3 ⟶ ModuleCat.of R R) (hf : Q.complex.d 4 3 ≫ f = 0)
    (g : ModuleCat.of R (R ⧸ J) ⟶ resObj P 3) (hz : HomExtZigzag P Q f g)
    (hm : g.hom (Submodule.Quotient.mk 1) ∈ idealTorsionSubmodule a (resObj P 3))
    (hk : idealTorsionMap a (resD P 3) ⟨g.hom (Submodule.Quotient.mk 1), hm⟩ = 0) :
    let CY := Q.complex.linearYonedaObj R (ModuleCat.of R R)
    let S := CY.sc' 2 3 4
    let e := (Q.isoExt 3 (ModuleCat.of R R)) ≪≫
      (CY.homologyIsoSc' 2 3 4 (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso
    (extToConcrete P a J t ht).hom (e.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩)) =
      Submodule.Quotient.mk ⟨⟨g.hom (Submodule.Quotient.mk 1), hm⟩, hk⟩ := by
  intro CY S e
  let A := ModuleCat.of R (R ⧸ J)
  let Q₀ : ProjectiveResolution A := ProjectiveResolution.of A
  let Φ : Q₀.complex ⟶ Q.complex := ProjectiveResolution.lift (𝟙 A) Q₀ Q
  have hΦ : Φ.f 0 ≫ Q.π.f 0 = Q₀.π.f 0 ≫ 𝟙 A :=
    (HomologicalComplex.congr_hom (ProjectiveResolution.lift_commutes (𝟙 A) Q₀ Q) 0).trans
      (by ext x; rfl)
  have hz₀ : HomExtZigzag P Q₀ (Φ.f 3 ≫ f) g := by
    simpa using homExtZigzag_nat P Q₀ Q (𝟙 A) Φ hΦ hz
  let CY₀ := Q₀.complex.linearYonedaObj R (ModuleCat.of R R)
  let S₀ := CY₀.sc' 2 3 4
  let e₀ := Q₀.isoExt 3 (ModuleCat.of R R) ≪≫
    CY₀.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ S₀.moduleCatHomologyIso
  have hf₀ : Q₀.complex.d 4 3 ≫ (Φ.f 3 ≫ f) = 0 := by
    rw [← Category.assoc, ← Φ.comm 4 3, Category.assoc, hf, Limits.comp_zero]
  have hiso := ext_lift_apply Q₀ Q (𝟙 A) Φ hΦ f hf hf₀
  have hid : ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op (𝟙 A))).app (ModuleCat.of R R) = 𝟙 _ :=
    NatTrans.congr_app ((Ext R (ModuleCat.{u} R) 3).map_id (Opposite.op A)) (ModuleCat.of R R)
  have heq_hom : e.inv ≫ ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op (𝟙 A))).app
      (ModuleCat.of R R) ≫ e₀.hom = e.inv ≫ e₀.hom :=
    congrArg (e.inv ≫ ·) ((congrArg (· ≫ e₀.hom) hid).trans (Category.id_comp e₀.hom))
  have heval : e₀.hom.hom (e.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩)) =
      Submodule.Quotient.mk ⟨Φ.f 3 ≫ f, hf₀⟩ :=
    (congrArg (fun m => m.hom (Submodule.Quotient.mk ⟨f, hf⟩)) heq_hom.symm).trans hiso
  rw [extToConcrete_def]
  have hcomp_app : ∀ (M : S₀.moduleCatLeftHomologyData.H →ₗ[R] ConcreteH3 P a),
      (e₀.hom ≫ ModuleCat.ofHom M).hom (e.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩)) =
        M (Submodule.Quotient.mk ⟨Φ.f 3 ≫ f, hf₀⟩) :=
    fun M => congrArg M heval
  refine (hcomp_app _).trans ?_
  refine (Submodule.Quotient.eq _).mpr ?_
  have hcs := (Classical.choose_spec (homExtZigzag_exists P Q₀ (Φ.f 3 ≫ f) hf₀)).1
  have hdiff : HomExtZigzag P Q₀ 0
      (Classical.choose (homExtZigzag_exists P Q₀ (Φ.f 3 ≫ f) hf₀) - g) := by
    simpa only [sub_self] using homExtZigzag_sub P Q₀ hcs hz₀
  obtain ⟨u, hu⟩ := (homExtZigzag_coboundary_iff P Q₀ hdiff).mpr ⟨0, Limits.comp_zero⟩
  exact ⟨⟨u.hom (Submodule.Quotient.mk 1), quot_torsion_apply ht u⟩,
    Subtype.ext (Subtype.ext
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Submodule.Quotient.mk 1)))⟩

private lemma extToConcrete_natural (a J₁ J₂ : Ideal R) (hJ : J₁ ≤ J₂)
    (t₁ t₂ : ℕ) (ht₁ : a ^ t₁ ≤ J₁) (ht₂ : a ^ t₂ ≤ J₂) :
    let π : ModuleCat.of R (R ⧸ J₁) ⟶ ModuleCat.of R (R ⧸ J₂) :=
      ModuleCat.ofHom (Submodule.mapQ J₁ J₂ LinearMap.id hJ)
    ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app (ModuleCat.of R R) ≫
      extToConcrete P a J₁ t₁ ht₁ = extToConcrete P a J₂ t₂ ht₂ := by
  intro π
  let Q₁ := ProjectiveResolution.of (ModuleCat.of R (R ⧸ J₁))
  let Q₂ := ProjectiveResolution.of (ModuleCat.of R (R ⧸ J₂))
  let Φ : Q₁.complex ⟶ Q₂.complex := ProjectiveResolution.lift π Q₁ Q₂
  have hΦ0 : Φ.f 0 ≫ Q₂.π.f 0 = Q₁.π.f 0 ≫ π :=
    HomologicalComplex.congr_hom (ProjectiveResolution.lift_commutes π Q₁ Q₂) 0
  let CY₁ := Q₁.complex.linearYonedaObj R (ModuleCat.of R R)
  let CY₂ := Q₂.complex.linearYonedaObj R (ModuleCat.of R R)
  let S₁ := CY₁.sc' 2 3 4
  let S₂ := CY₂.sc' 2 3 4
  let e₂ := Q₂.isoExt 3 (ModuleCat.of R R) ≪≫
    CY₂.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ S₂.moduleCatHomologyIso
  let e₁ := Q₁.isoExt 3 (ModuleCat.of R R) ≪≫
    CY₁.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ S₁.moduleCatHomologyIso
  rw [← cancel_epi e₂.inv]
  ext q
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let f' : Q₂.complex.X 3 ⟶ ModuleCat.of R R := f
  have hf' : Q₂.complex.d 4 3 ≫ f' = 0 := hf
  obtain ⟨g, hz, hgd⟩ := homExtZigzag_exists P Q₂ f' hf'
  have hm₂ := quot_torsion_apply ht₂ g
  have hk₂ : idealTorsionMap a (resD P 3) ⟨g.hom (Submodule.Quotient.mk 1), hm₂⟩ = 0 :=
    Subtype.ext (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hgd) (Submodule.Quotient.mk 1))
  have hrhs := extToConcrete_spec P a J₂ t₂ ht₂ Q₂ f' hf' g hz hm₂ hk₂
  have hz₁ := homExtZigzag_nat P Q₁ Q₂ π Φ hΦ0 hz
  have hf₁ : Q₁.complex.d 4 3 ≫ (Φ.f 3 ≫ f') = 0 := by
    rw [← Category.assoc, ← Φ.comm 4 3, Category.assoc, hf', Limits.comp_zero]
  have hlhs := extToConcrete_spec P a J₁ t₁ ht₁ Q₁ (Φ.f 3 ≫ f') hf₁ (π ≫ g) hz₁ hm₂ hk₂
  have hlift := ext_lift_apply Q₁ Q₂ π Φ hΦ0 f' hf' hf₁
  have hmap_ext : (e₂.inv ≫ ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app
      (ModuleCat.of R R)).hom (Submodule.Quotient.mk ⟨f, hf⟩) =
      e₁.inv.hom (Submodule.Quotient.mk ⟨Φ.f 3 ≫ f', hf₁⟩) := by
    apply (ModuleCat.mono_iff_injective e₁.hom).mp inferInstance
    have hr : e₁.hom.hom (e₁.inv.hom (Submodule.Quotient.mk ⟨Φ.f 3 ≫ f', hf₁⟩)) =
        Submodule.Quotient.mk ⟨Φ.f 3 ≫ f', hf₁⟩ :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp e₁.inv_hom_id) _
    rw [hr]; exact hlift
  change (extToConcrete P a J₁ t₁ ht₁).hom
    ((e₂.inv ≫ ((Ext R (ModuleCat.{u} R) 3).map (Opposite.op π)).app _).hom
      (Submodule.Quotient.mk ⟨f, hf⟩)) =
    (extToConcrete P a J₂ t₂ ht₂).hom (e₂.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩))
  rw [hmap_ext]
  exact hlhs.trans hrhs.symm

private noncomputable def localCohomologyCocone (a : Ideal R) :
    Limits.Cocone
      ((localCohomology.diagram (localCohomology.idealPowersDiagram a) 3) ⋙
        (evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj (ModuleCat.of R R)) where
  pt := ModuleCat.of R (ConcreteH3 P a)
  ι :=
    { app := fun t => extToConcrete P a (a ^ t.unop.unop) t.unop.unop le_rfl
      naturality := fun t₁ t₂ w =>
        (extToConcrete_natural P a (a ^ t₂.unop.unop) (a ^ t₁.unop.unop)
          (Ideal.pow_le_pow_right (leOfHom w.unop.unop))
          t₂.unop.unop t₁.unop.unop le_rfl le_rfl).trans (Category.comp_id _).symm }

/-- Canonical morphism `(localCohomology a 3).obj (of R R) ⟶ of R (ConcreteH3 P a)`. -/
noncomputable irreducible_def localCohomologyToConcrete (a : Ideal R) :
    (localCohomology a 3).obj (ModuleCat.of R R) ⟶ ModuleCat.of R (ConcreteH3 P a) :=
  (Limits.colimitObjIsoColimitCompEvaluation
    (localCohomology.diagram (localCohomology.idealPowersDiagram a) 3) (ModuleCat.of R R)).hom ≫
    Limits.colimit.desc _ (localCohomologyCocone P a)

private instance isFiltered_natOpOp : IsFiltered ℕᵒᵖᵒᵖ where
  cocone_objs j₁ j₂ :=
    ⟨Opposite.op (Opposite.op (max j₁.unop.unop j₂.unop.unop)),
     Quiver.Hom.op (Quiver.Hom.op (homOfLE (le_max_left _ _))),
     Quiver.Hom.op (Quiver.Hom.op (homOfLE (le_max_right _ _))), trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := ⟨Opposite.op (Opposite.op 0)⟩

private lemma localCohomologyToConcrete_bijective (a : Ideal R) :
    Function.Bijective (localCohomologyToConcrete P a).hom := by
  let Fdiag := localCohomology.diagram (localCohomology.idealPowersDiagram a) 3
  let D : ℕᵒᵖᵒᵖ ⥤ ModuleCat.{u} R :=
    Fdiag ⋙ (evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let eColim := Limits.colimitObjIsoColimitCompEvaluation Fdiag (ModuleCat.of R R)
  let idx (n : ℕ) : ℕᵒᵖᵒᵖ := Opposite.op (Opposite.op n)
  let ι (n : ℕ) : D.obj (idx n) ⟶ Limits.colimit D := Limits.colimit.ι D (idx n)
  have hdesc : ∀ (n : ℕ) (x : D.obj (idx n)),
      (localCohomologyToConcrete P a).hom (eColim.inv.hom ((ι n).hom x)) =
        (extToConcrete P a (a ^ n) n le_rfl).hom x := by
    intro n x
    rw [localCohomologyToConcrete_def]
    have h1 : eColim.hom.hom (eColim.inv.hom ((ι n).hom x)) = (ι n).hom x :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eColim.inv_hom_id) ((ι n).hom x)
    have h2 : (Limits.colimit.desc D (localCohomologyCocone P a)).hom ((ι n).hom x) =
        (extToConcrete P a (a ^ n) n le_rfl).hom x :=
      LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (Limits.colimit.ι_desc (localCohomologyCocone P a) (idx n))) x
    exact (congrArg (Limits.colimit.desc D (localCohomologyCocone P a)).hom h1).trans h2
  constructor
  · intro z₁ z₂ hz
    suffices h0 : ∀ z : ↑(Limits.colimit D),
        (localCohomologyToConcrete P a).hom (eColim.inv.hom z) = 0 → z = 0 by
      apply (ModuleCat.mono_iff_injective eColim.hom).mp inferInstance
      apply sub_eq_zero.mp
      apply h0
      have he1 : eColim.inv.hom (eColim.hom.hom z₁) = z₁ :=
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eColim.hom_inv_id) z₁
      have he2 : eColim.inv.hom (eColim.hom.hom z₂) = z₂ :=
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eColim.hom_inv_id) z₂
      rw [map_sub eColim.inv.hom, he1, he2]
      exact ((localCohomologyToConcrete P a).hom.map_sub z₁ z₂).trans (sub_eq_zero.mpr hz)
    intro z hz
    let hcFC := ModuleCat.FilteredColimits.colimitCoconeIsColimit D
    let eFC := hcFC.coconePointUniqueUpToIso (Limits.colimit.isColimit D)
    obtain ⟨top, x, hmk⟩ := ModuleCat.FilteredColimits.M.mk_surjective D (eFC.inv.hom z)
    have hzx : (Limits.colimit.ι D top).hom x = z := by
      have hfac := hcFC.comp_coconePointUniqueUpToIso_hom (Limits.colimit.isColimit D) top
      have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hfac) x
      have h2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp eFC.inv_hom_id) z
      exact h1.symm.trans ((congrArg eFC.hom.hom hmk).trans h2)
    rw [← hzx] at hz ⊢
    set n : ℕ := top.unop.unop
    have hzn : (extToConcrete P a (a ^ n) n le_rfl).hom x = 0 := (hdesc n x).symm.trans hz
    clear hz
    change (ι n).hom x = 0
    let Qn := ProjectiveResolution.of (ModuleCat.of R (R ⧸ a ^ n))
    let CYn := Qn.complex.linearYonedaObj R (ModuleCat.of R R)
    let Sn := CYn.sc' 2 3 4
    let en := Qn.isoExt 3 (ModuleCat.of R R) ≪≫
      CYn.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ Sn.moduleCatHomologyIso
    obtain ⟨⟨f, hf⟩, hfx⟩ := Submodule.Quotient.mk_surjective _ (en.hom.hom x)
    let f' : Qn.complex.X 3 ⟶ ModuleCat.of R R := f
    have hf' : Qn.complex.d 4 3 ≫ f' = 0 := hf
    have hx_eq : x = en.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩) :=
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp en.hom_inv_id) x).symm.trans
        (congrArg en.inv.hom hfx.symm)
    obtain ⟨g, hzg, hgd⟩ := homExtZigzag_exists P Qn f' hf'
    have hmg := quot_torsion_apply (le_rfl : a ^ n ≤ a ^ n) g
    have hkg : idealTorsionMap a (resD P 3) ⟨g.hom (Submodule.Quotient.mk 1), hmg⟩ = 0 :=
      Subtype.ext (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hgd) (Submodule.Quotient.mk 1))
    rw [hx_eq, extToConcrete_spec P a (a ^ n) n le_rfl Qn f' hf' g hzg hmg hkg] at hzn
    rcases (Submodule.Quotient.mk_eq_zero _).mp hzn with ⟨⟨tval, m, hm⟩, hteq⟩
    let N := n + m
    have hnm : n ≤ N := Nat.le_add_right n m
    let mor : idx n ⟶ idx N := Opposite.op (Opposite.op (homOfLE hnm))
    let π : ModuleCat.of R (R ⧸ a ^ N) ⟶ ModuleCat.of R (R ⧸ a ^ n) :=
      ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id (Ideal.pow_le_pow_right hnm))
    let QN := ProjectiveResolution.of (ModuleCat.of R (R ⧸ a ^ N))
    let Φ : QN.complex ⟶ Qn.complex := ProjectiveResolution.lift π QN Qn
    have hΦ0 : Φ.f 0 ≫ Qn.π.f 0 = QN.π.f 0 ≫ π :=
      HomologicalComplex.congr_hom (ProjectiveResolution.lift_commutes π QN Qn) 0
    have hzN := homExtZigzag_nat P QN Qn π Φ hΦ0 hzg
    let tHom : ModuleCat.of R (R ⧸ a ^ N) ⟶ resObj P 2 :=
      ModuleCat.ofHom ((a ^ N).liftQ ((LinearMap.lsmul R (resObj P 2)).flip tval)
        fun r hr => hm r (Ideal.pow_le_pow_right (Nat.le_add_left m n) hr))
    have htcomp : tHom ≫ P.cocomplex.d 2 3 = π ≫ g := by
      refine ModuleCat.hom_ext (Submodule.linearMap_qext (a ^ N) (LinearMap.ext_ring ?_))
      change resD P 2 ((1 : R) • tval) = g.hom (Submodule.Quotient.mk 1)
      rw [one_smul]; exact congrArg (fun z => z.1.1) hteq
    obtain ⟨s, hs⟩ := (homExtZigzag_coboundary_iff P QN hzN).mp ⟨tHom, htcomp⟩
    have hw : (ι N).hom ((D.map mor).hom x) = (ι n).hom x :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Limits.colimit.w D mor)) x
    rw [← hw]
    suffices hzero : (D.map mor).hom x = 0 by rw [hzero]; exact map_zero (ι N).hom
    let CYN := QN.complex.linearYonedaObj R (ModuleCat.of R R)
    let SN := CYN.sc' 2 3 4
    let eN := QN.isoExt 3 (ModuleCat.of R R) ≪≫
      CYN.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ SN.moduleCatHomologyIso
    have hfN : QN.complex.d 4 3 ≫ (Φ.f 3 ≫ f') = 0 := by
      rw [← Category.assoc, ← Φ.comm 4 3, Category.assoc, hf', Limits.comp_zero]
    have hbdry : (Submodule.Quotient.mk ⟨Φ.f 3 ≫ f', hfN⟩ :
        LinearMap.ker SN.g.hom ⧸ LinearMap.range SN.moduleCatToCycles) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨s, Subtype.ext hs⟩
    have hinjN : Function.Injective eN.hom.hom :=
      (ModuleCat.mono_iff_injective eN.hom).mp inferInstance
    apply hinjN
    refine (congrArg (eN.hom.hom ∘ (D.map mor).hom) hx_eq).trans ?_
    exact (ext_lift_apply QN Qn π Φ hΦ0 f' hf' hfN).trans (hbdry.trans eN.hom.hom.map_zero.symm)
  · intro y
    obtain ⟨⟨⟨w₃, n, hn⟩, hk⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let g : ModuleCat.of R (R ⧸ a ^ n) ⟶ resObj P 3 :=
      ModuleCat.ofHom ((a ^ n).liftQ ((LinearMap.lsmul R (resObj P 3)).flip w₃) hn)
    have hgd : g ≫ P.cocomplex.d 3 4 = 0 := by
      refine ModuleCat.hom_ext (Submodule.linearMap_qext (a ^ n) (LinearMap.ext_ring ?_))
      have hk0 : resD P 3 w₃ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hk)
      change resD P 3 ((1 : R) • w₃) = 0
      rw [one_smul]; exact hk0
    let Qn := ProjectiveResolution.of (ModuleCat.of R (R ⧸ a ^ n))
    obtain ⟨f, hf, hzf⟩ := homExtZigzag_surj P Qn g hgd
    let CYn := Qn.complex.linearYonedaObj R (ModuleCat.of R R)
    let Sn := CYn.sc' 2 3 4
    let en := Qn.isoExt 3 (ModuleCat.of R R) ≪≫
      CYn.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ Sn.moduleCatHomologyIso
    refine ⟨eColim.inv.hom ((ι n).hom (en.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩))), ?_⟩
    have hg1 : g.hom (Submodule.Quotient.mk 1) = w₃ := one_smul R w₃
    have hmg : g.hom (Submodule.Quotient.mk 1) ∈ idealTorsionSubmodule a (resObj P 3) :=
      hg1.symm ▸ ⟨n, hn⟩
    have hkg : idealTorsionMap a (resD P 3) ⟨g.hom (Submodule.Quotient.mk 1), hmg⟩ = 0 :=
      Subtype.ext (by
        change resD P 3 (g.hom (Submodule.Quotient.mk 1)) = 0
        rw [hg1]; exact congrArg Subtype.val (LinearMap.mem_ker.mp hk))
    refine (hdesc n _).trans
      ((extToConcrete_spec P a (a ^ n) n le_rfl Qn f hf g hzf hmg hkg).trans ?_)
    exact congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (Subtype.ext hg1))

/-- `localCohomologyToConcrete P a` is an isomorphism. -/
noncomputable def localCohomologyIsoConcrete (a : Ideal R) :
    (localCohomology a 3).obj (ModuleCat.of R R) ≅ ModuleCat.of R (ConcreteH3 P a) := by
  have : IsIso (localCohomologyToConcrete P a) :=
    (ConcreteCategory.isIso_iff_bijective (localCohomologyToConcrete P a)).mpr
      (localCohomologyToConcrete_bijective P a)
  exact asIso (localCohomologyToConcrete P a)

noncomputable def concreteH3EquivOfEq {a b : Ideal R} (hab : a = b) :
    ConcreteH3 P a ≃ₗ[R] ConcreteH3 P b :=
  { toFun := concreteH3Map P (le_of_eq hab.symm)
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := concreteH3Map P (le_of_eq hab)
    left_inv := fun q => by subst hab; obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
    right_inv := fun q => by subst hab; obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl }

lemma concreteH3Map_comp {a b c : Ideal R} (h₁ : a ≤ b) (h₂ : b ≤ c) (x : ConcreteH3 P c) :
    concreteH3Map P h₁ (concreteH3Map P h₂ x) = concreteH3Map P (le_trans h₁ h₂) x := by
  obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl

lemma localCohomologyOfLE_concrete {a b : Ideal R} (h : a ≤ b) :
    (localCohomologyOfLE h 3).app (ModuleCat.of R R) =
      (localCohomologyIsoConcrete P b).hom ≫
        ModuleCat.ofHom (concreteH3Map P h) ≫
        (localCohomologyIsoConcrete P a).inv := by
  rw [← cancel_mono (localCohomologyIsoConcrete P a).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hiso_a : (localCohomologyIsoConcrete P a).hom = localCohomologyToConcrete P a := rfl
  have hiso_b : (localCohomologyIsoConcrete P b).hom = localCohomologyToConcrete P b := rfl
  rw [hiso_a, hiso_b]
  let Fb := localCohomology.diagram (localCohomology.idealPowersDiagram b) 3
  let Fa := localCohomology.diagram (localCohomology.idealPowersDiagram a) 3
  let eb := Limits.colimitObjIsoColimitCompEvaluation Fb (ModuleCat.of R R)
  let ea := Limits.colimitObjIsoColimitCompEvaluation Fa (ModuleCat.of R R)
  apply (cancel_epi eb.inv).mp
  apply Limits.colimit.hom_ext
  intro top
  set n : ℕ := top.unop.unop
  let α := Functor.whiskerRight (NatTrans.op (ringModIdealsOfLE h)) (Ext R (ModuleCat.{u} R) 3)
  have hl : (Limits.colimit.ι _ top ≫ eb.inv) ≫
      ((localCohomologyOfLE h 3).app (ModuleCat.of R R) ≫ localCohomologyToConcrete P a) =
      ((Ext R (ModuleCat.{u} R) 3).map
        (Opposite.op ((ringModIdealsOfLE h).app top.unop))).app (ModuleCat.of R R) ≫
        extToConcrete P a (a ^ n) n le_rfl := by
    rw [Limits.colimitObjIsoColimitCompEvaluation_ι_inv Fb top (ModuleCat.of R R)]
    have h1 : (Limits.colimit.ι Fb top).app (ModuleCat.of R R) ≫
        (Limits.colimMap α).app (ModuleCat.of R R) =
        (α.app top).app (ModuleCat.of R R) ≫ (Limits.colimit.ι Fa top).app (ModuleCat.of R R) :=
      NatTrans.congr_app (Limits.ι_colimMap α top) (ModuleCat.of R R)
    have h2 : (Limits.colimit.ι Fa top).app (ModuleCat.of R R) ≫
        localCohomologyToConcrete P a = extToConcrete P a (a ^ n) n le_rfl := by
      rw [localCohomologyToConcrete_def]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Limits.colimit.desc _ (localCohomologyCocone P a))
          (Limits.colimitObjIsoColimitCompEvaluation_ι_app_hom Fa top (ModuleCat.of R R))).trans
          (Limits.colimit.ι_desc (localCohomologyCocone P a) top))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ localCohomologyToConcrete P a) h1).trans
        ((Category.assoc _ _ _).trans (congrArg ((α.app top).app _ ≫ ·) h2)))
  have hr : (Limits.colimit.ι _ top ≫ eb.inv) ≫
      (localCohomologyToConcrete P b ≫ ModuleCat.ofHom (concreteH3Map P h)) =
      extToConcrete P b (b ^ n) n le_rfl ≫ ModuleCat.ofHom (concreteH3Map P h) := by
    rw [Limits.colimitObjIsoColimitCompEvaluation_ι_inv Fb top (ModuleCat.of R R)]
    have h2 : (Limits.colimit.ι Fb top).app (ModuleCat.of R R) ≫
        localCohomologyToConcrete P b = extToConcrete P b (b ^ n) n le_rfl := by
      rw [localCohomologyToConcrete_def]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Limits.colimit.desc _ (localCohomologyCocone P b))
          (Limits.colimitObjIsoColimitCompEvaluation_ι_app_hom Fb top (ModuleCat.of R R))).trans
          (Limits.colimit.ι_desc (localCohomologyCocone P b) top))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)
  refine (Category.assoc _ _ _).symm.trans (hl.trans ?_)
  symm
  refine (Category.assoc _ _ _).symm.trans (hr.trans ?_)
  symm
  have h1 := extToConcrete_natural P a (a ^ n) (b ^ n) (Ideal.pow_right_mono h n)
    n n le_rfl (Ideal.pow_right_mono h n)
  refine h1.trans ?_
  -- Compare `extToConcrete P a (b ^ n) n _` with `extToConcrete P b (b ^ n) n le_rfl ≫ concreteH3Map`
  let Q := ProjectiveResolution.of (ModuleCat.of R (R ⧸ b ^ n))
  let CY := Q.complex.linearYonedaObj R (ModuleCat.of R R)
  let S := CY.sc' 2 3 4
  let e := Q.isoExt 3 (ModuleCat.of R R) ≪≫
    CY.homologyIsoSc' 2 3 4 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  rw [← cancel_epi e.inv]
  ext q
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨g, hz, hgd⟩ := homExtZigzag_exists P Q f hf
  have hmb := quot_torsion_apply (le_rfl : b ^ n ≤ b ^ n) g
  have hkb : idealTorsionMap b (resD P 3) ⟨g.hom (Submodule.Quotient.mk 1), hmb⟩ = 0 :=
    Subtype.ext (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hgd) (Submodule.Quotient.mk 1))
  have hma := quot_torsion_apply (Ideal.pow_right_mono h n) g
  have hka : idealTorsionMap a (resD P 3) ⟨g.hom (Submodule.Quotient.mk 1), hma⟩ = 0 :=
    Subtype.ext (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hgd) (Submodule.Quotient.mk 1))
  have hl := extToConcrete_spec P a (b ^ n) n (Ideal.pow_right_mono h n) Q f hf g hz hma hka
  have hrr := extToConcrete_spec P b (b ^ n) n le_rfl Q f hf g hz hmb hkb
  change (extToConcrete P a (b ^ n) n (Ideal.pow_right_mono h n)).hom
      (e.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩)) =
    concreteH3Map P h
      ((extToConcrete P b (b ^ n) n le_rfl).hom (e.inv.hom (Submodule.Quotient.mk ⟨f, hf⟩)))
  rw [hl, hrr]; rfl

/-- Relational 3-step zig-zag connecting `z ∈ Cech3 f₁ f₂ f₃ R` to `w₃ ∈ E³`. -/
def IsZigzag (f₁ f₂ f₃ : R) (z : Cech3 f₁ f₂ f₃ R) (w₃ : resObj P 3) : Prop :=
  ∃ (w₀ : Cech2 f₁ f₂ f₃ (resObj P 0)) (w₁ : Cech1 f₁ f₂ f₃ (resObj P 1)) (w₂ : resObj P 2),
    cechD2 f₁ f₂ f₃ (resObj P 0) w₀ = locMap (f₁ * f₂ * f₃) (resEta P) z ∧
    cechD1 f₁ f₂ f₃ (resObj P 1) w₁ = cech2Map f₁ f₂ f₃ (resD P 0) w₀ ∧
    cechD0 f₁ f₂ f₃ (resObj P 2) w₂ = cech1Map f₁ f₂ f₃ (resD P 1) w₁ ∧
    w₃ = resD P 2 w₂

variable [IsNoetherianRing R]

lemma isZigzag_exists (f₁ f₂ f₃ : R) (z : Cech3 f₁ f₂ f₃ R) :
    ∃ w₃ : resObj P 3, IsZigzag P f₁ f₂ f₃ z w₃ := by
  have := resObj_injective P 0
  have := resObj_injective P 1
  have := resObj_injective P 2
  obtain ⟨w₀, hw₀⟩ := cechD2_surj_of_injective f₁ f₂ f₃ (locMap (f₁ * f₂ * f₃) (resEta P) z)
  have hd₀ : cechD2 f₁ f₂ f₃ (resObj P 1) (cech2Map f₁ f₂ f₃ (resD P 0) w₀) = 0 := by
    rw [← cechD2_nat, hw₀, locMap_comp]
    obtain ⟨r, n, rfl⟩ := locMk_surj _ z
    rw [locMap_mk]
    have : resD P 0 (resEta P r) = 0 := (resD_comp_eta P _).mpr ⟨r, rfl⟩
    simp [this, locMk]
  obtain ⟨w₁, hw₁⟩ := cechD2_exact_of_injective f₁ f₂ f₃ _ hd₀
  have hd₁ : cechD1 f₁ f₂ f₃ (resObj P 2) (cech1Map f₁ f₂ f₃ (resD P 1) w₁) = 0 := by
    rw [← cechD1_nat, hw₁]
    rcases w₀ with ⟨a, b, c⟩
    have hz : ∀ (g : R) (z : Loc g (resObj P 0)),
        locMap g (resD P 1) (locMap g (resD P 0) z) = 0 := by
      intro g z; obtain ⟨e, n, rfl⟩ := locMk_surj _ z
      rw [locMap_mk, locMap_mk, resD_comp_self]; simp [locMk]
    exact Prod.ext (hz _ a) (Prod.ext (hz _ b) (hz _ c))
  obtain ⟨w₂, hw₂⟩ := cechD1_exact_of_injective f₁ f₂ f₃ _ hd₁
  exact ⟨resD P 2 w₂, w₀, w₁, w₂, hw₀, hw₁, hw₂, rfl⟩

omit [IsNoetherianRing R] in
lemma isZigzag_mem (f₁ f₂ f₃ : R) {z : Cech3 f₁ f₂ f₃ R} {w₃ : resObj P 3}
    (hz : IsZigzag P f₁ f₂ f₃ z w₃) :
    ∃ hmem : w₃ ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) (resObj P 3),
      idealTorsionMap (Ideal.span ({f₁, f₂, f₃} : Set R)) (resD P 3) ⟨w₃, hmem⟩ = 0 := by
  rcases hz with ⟨_, w₁, w₂, _, _, hw₂, rfl⟩
  have hmem : resD P 2 w₂ ∈
      idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) (resObj P 3) := by
    rw [← cechD0_eq_zero_iff, ← cechD0_nat, hw₂]
    rcases w₁ with ⟨a, b, c⟩
    have hz : ∀ (g : R) (z : Loc g (resObj P 1)),
        locMap g (resD P 2) (locMap g (resD P 1) z) = 0 := by
      intro g z; obtain ⟨e, n, rfl⟩ := locMk_surj _ z
      rw [locMap_mk, locMap_mk, resD_comp_self]; simp [locMk]
    exact Prod.ext (hz _ a) (Prod.ext (hz _ b) (hz _ c))
  exact ⟨hmem, Subtype.ext (resD_comp_self P 2 w₂)⟩

omit [IsNoetherianRing R] in
lemma isZigzag_add (f₁ f₂ f₃ : R) {z z' : Cech3 f₁ f₂ f₃ R} {w w' : resObj P 3}
    (h : IsZigzag P f₁ f₂ f₃ z w) (h' : IsZigzag P f₁ f₂ f₃ z' w') :
    IsZigzag P f₁ f₂ f₃ (z + z') (w + w') := by
  rcases h with ⟨w₀, w₁, w₂, h0, h1, h2, rfl⟩
  rcases h' with ⟨w₀', w₁', w₂', h0', h1', h2', rfl⟩
  exact ⟨w₀ + w₀', w₁ + w₁', w₂ + w₂', by simp [h0, h0'], by simp [h1, h1'],
    by simp [h2, h2'], by simp⟩

omit [IsNoetherianRing R] in
lemma isZigzag_neg (f₁ f₂ f₃ : R) {z : Cech3 f₁ f₂ f₃ R} {w : resObj P 3}
    (h : IsZigzag P f₁ f₂ f₃ z w) : IsZigzag P f₁ f₂ f₃ (-z) (-w) := by
  rcases h with ⟨w₀, w₁, w₂, h0, h1, h2, rfl⟩
  exact ⟨-w₀, -w₁, -w₂, by simp [h0], by simp [h1], by simp [h2], by simp⟩

omit [IsNoetherianRing R] in
lemma isZigzag_smul (f₁ f₂ f₃ : R) (r : R) {z : Cech3 f₁ f₂ f₃ R} {w : resObj P 3}
    (h : IsZigzag P f₁ f₂ f₃ z w) : IsZigzag P f₁ f₂ f₃ (r • z) (r • w) := by
  rcases h with ⟨w₀, w₁, w₂, h0, h1, h2, rfl⟩
  exact ⟨r • w₀, r • w₁, r • w₂, by simp [h0], by simp [h1], by simp [h2], by simp⟩

lemma isZigzag_coboundary_iff (f₁ f₂ f₃ : R) {z : Cech3 f₁ f₂ f₃ R} {w₃ : resObj P 3}
    (hz : IsZigzag P f₁ f₂ f₃ z w₃) :
    (∃ t ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) (resObj P 2),
      resD P 2 t = w₃) ↔
    z ∈ LinearMap.range (cechD2 f₁ f₂ f₃ R) := by
  have := resObj_injective P 0
  have := resObj_injective P 1
  rcases hz with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, rfl⟩
  constructor
  · rintro ⟨t, ht, hteq⟩
    have hker2 : resD P 2 (w₂ - t) = 0 := by rw [map_sub, hteq, sub_self]
    obtain ⟨y₁, hy₁⟩ := (resD_exact P 1 (w₂ - t)).mp hker2
    have ht0 : cechD0 f₁ f₂ f₃ (resObj P 2) t = 0 := (cechD0_eq_zero_iff f₁ f₂ f₃ t).mpr ht
    have hker1 : cech1Map f₁ f₂ f₃ (resD P 1) (w₁ - cechD0 f₁ f₂ f₃ (resObj P 1) y₁) = 0 := by
      rw [map_sub, ← hw₂, cechD0_nat, hy₁, map_sub, ht0, sub_zero, sub_self]
    obtain ⟨b₁, hb₁⟩ := (locMap_exact f₁ (resD_exact P 0) _).mp (congrArg Prod.fst hker1)
    obtain ⟨b₂, hb₂⟩ := (locMap_exact f₂ (resD_exact P 0) _).mp
      (congrArg (fun x => x.2.1) hker1)
    obtain ⟨b₃, hb₃⟩ := (locMap_exact f₃ (resD_exact P 0) _).mp
      (congrArg (fun x => x.2.2) hker1)
    have hmod1 : w₁ - cechD0 f₁ f₂ f₃ (resObj P 1) y₁ =
        cech1Map f₁ f₂ f₃ (resD P 0) (b₁, b₂, b₃) :=
      Prod.ext hb₁.symm (Prod.ext hb₂.symm hb₃.symm)
    have hker0 : cech2Map f₁ f₂ f₃ (resD P 0)
        (w₀ - cechD1 f₁ f₂ f₃ (resObj P 0) (b₁, b₂, b₃)) = 0 := by
      rw [map_sub, ← hw₁, cechD1_nat, ← hmod1, map_sub, cechD1_comp_D0, sub_zero, sub_self]
    obtain ⟨r₁, hr₁⟩ := (locMap_exact (f₂ * f₃) (resD_comp_eta P) _).mp
      (congrArg Prod.fst hker0)
    obtain ⟨r₂, hr₂⟩ := (locMap_exact (f₁ * f₃) (resD_comp_eta P) _).mp
      (congrArg (fun x => x.2.1) hker0)
    obtain ⟨r₃, hr₃⟩ := (locMap_exact (f₁ * f₂) (resD_comp_eta P) _).mp
      (congrArg (fun x => x.2.2) hker0)
    have hmod0 : w₀ - cechD1 f₁ f₂ f₃ (resObj P 0) (b₁, b₂, b₃) =
        cech2Map f₁ f₂ f₃ (resEta P) (r₁, r₂, r₃) :=
      Prod.ext hr₁.symm (Prod.ext hr₂.symm hr₃.symm)
    refine ⟨(r₁, r₂, r₃), locMap_injective (f₁ * f₂ * f₃) (resEta_injective P) ?_⟩
    rw [cechD2_nat, ← hmod0, map_sub, cechD2_comp_D1, sub_zero, hw₀]
  · rintro ⟨v, rfl⟩
    have hd2 : cechD2 f₁ f₂ f₃ (resObj P 0) (w₀ - cech2Map f₁ f₂ f₃ (resEta P) v) = 0 := by
      rw [map_sub, hw₀, cechD2_nat, sub_self]
    obtain ⟨u₀, hu₀⟩ := cechD2_exact_of_injective f₁ f₂ f₃ _ hd2
    have hd1 : cechD1 f₁ f₂ f₃ (resObj P 1) (w₁ - cech1Map f₁ f₂ f₃ (resD P 0) u₀) = 0 := by
      rw [map_sub, ← cechD1_nat, hu₀, map_sub, hw₁]
      have hzv : cech2Map f₁ f₂ f₃ (resD P 0) (cech2Map f₁ f₂ f₃ (resEta P) v) = 0 := by
        rcases v with ⟨a, b, c⟩
        have hz : ∀ (g : R) (w : Loc g R),
            locMap g (resD P 0) (locMap g (resEta P) w) = 0 := by
          intro g w; obtain ⟨r, n, rfl⟩ := locMk_surj _ w
          rw [locMap_mk, locMap_mk, (resD_comp_eta P _).mpr ⟨r, rfl⟩]; simp [locMk]
        exact Prod.ext (hz _ a) (Prod.ext (hz _ b) (hz _ c))
      rw [hzv, sub_zero, sub_self]
    obtain ⟨e₁, he₁⟩ := cechD1_exact_of_injective f₁ f₂ f₃ _ hd1
    refine ⟨w₂ - resD P 1 e₁, ?_, by rw [map_sub, resD_comp_self, sub_zero]⟩
    rw [← cechD0_eq_zero_iff, map_sub, hw₂, ← cechD0_nat, he₁, map_sub]
    have hzu : cech1Map f₁ f₂ f₃ (resD P 1) (cech1Map f₁ f₂ f₃ (resD P 0) u₀) = 0 := by
      rcases u₀ with ⟨a, b, c⟩
      have hz : ∀ (g : R) (w : Loc g (resObj P 0)),
          locMap g (resD P 1) (locMap g (resD P 0) w) = 0 := by
        intro g w; obtain ⟨e, n, rfl⟩ := locMk_surj _ w
        rw [locMap_mk, locMap_mk, resD_comp_self]; simp [locMk]
      exact Prod.ext (hz _ a) (Prod.ext (hz _ b) (hz _ c))
    rw [hzu, sub_zero, sub_self]

omit [IsNoetherianRing R] in
lemma isZigzag_surj (f₁ f₂ f₃ : R) (w₃ : resObj P 3)
    (hmem : w₃ ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) (resObj P 3))
    (hker : resD P 3 w₃ = 0) :
    ∃ z : Cech3 f₁ f₂ f₃ R, IsZigzag P f₁ f₂ f₃ z w₃ := by
  obtain ⟨w₂, hw₂⟩ := (resD_exact P 2 w₃).mp hker
  have hu₂ : cech1Map f₁ f₂ f₃ (resD P 2) (cechD0 f₁ f₂ f₃ (resObj P 2) w₂) = 0 := by
    rw [cechD0_nat, hw₂, (cechD0_eq_zero_iff f₁ f₂ f₃ w₃).mpr hmem]
  obtain ⟨w₁a, hw₁a⟩ := (locMap_exact f₁ (resD_exact P 1) _).mp (congrArg Prod.fst hu₂)
  obtain ⟨w₁b, hw₁b⟩ := (locMap_exact f₂ (resD_exact P 1) _).mp (congrArg (fun x => x.2.1) hu₂)
  obtain ⟨w₁c, hw₁c⟩ := (locMap_exact f₃ (resD_exact P 1) _).mp (congrArg (fun x => x.2.2) hu₂)
  let w₁ : Cech1 f₁ f₂ f₃ (resObj P 1) := (w₁a, w₁b, w₁c)
  have hw₁ : cechD0 f₁ f₂ f₃ (resObj P 2) w₂ = cech1Map f₁ f₂ f₃ (resD P 1) w₁ := by
    ext <;> simp [w₁, cech1Map, hw₁a, hw₁b, hw₁c]
  have hu₁ : cech2Map f₁ f₂ f₃ (resD P 1) (cechD1 f₁ f₂ f₃ (resObj P 1) w₁) = 0 := by
    rw [cechD1_nat, ← hw₁, cechD1_comp_D0]
  obtain ⟨w₀a, hw₀a⟩ := (locMap_exact (f₂ * f₃) (resD_exact P 0) _).mp (congrArg Prod.fst hu₁)
  obtain ⟨w₀b, hw₀b⟩ := (locMap_exact (f₁ * f₃) (resD_exact P 0) _).mp
    (congrArg (fun x => x.2.1) hu₁)
  obtain ⟨w₀c, hw₀c⟩ := (locMap_exact (f₁ * f₂) (resD_exact P 0) _).mp
    (congrArg (fun x => x.2.2) hu₁)
  let w₀ : Cech2 f₁ f₂ f₃ (resObj P 0) := (w₀a, w₀b, w₀c)
  have hw₀ : cechD1 f₁ f₂ f₃ (resObj P 1) w₁ = cech2Map f₁ f₂ f₃ (resD P 0) w₀ := by
    ext <;> simp [w₀, cech2Map, hw₀a, hw₀b, hw₀c]
  have hu₀ : locMap (f₁ * f₂ * f₃) (resD P 0) (cechD2 f₁ f₂ f₃ (resObj P 0) w₀) = 0 := by
    rw [cechD2_nat, ← hw₀, cechD2_comp_D1]
  obtain ⟨z, hz⟩ := (locMap_exact (f₁ * f₂ * f₃) (resD_comp_eta P) _).mp hu₀
  exact ⟨z, w₀, w₁, w₂, hz.symm, hw₀, hw₁, hw₂.symm⟩

/-- Canonical `R`-linear zig-zag equivalence `CechH3 f₁ f₂ f₃ ≃ₗ[R] ConcreteH3 P ⟨f₁, f₂, f₃⟩`. -/
noncomputable def zigzagEquiv (f₁ f₂ f₃ : R) :
    CechH3 f₁ f₂ f₃ ≃ₗ[R] ConcreteH3 P (Ideal.span ({f₁, f₂, f₃} : Set R)) := by
  let raw : Cech3 f₁ f₂ f₃ R → ConcreteH3 P (Ideal.span ({f₁, f₂, f₃} : Set R)) := fun z =>
    let w := Classical.choose (isZigzag_exists P f₁ f₂ f₃ z)
    let hw := isZigzag_mem P f₁ f₂ f₃ (Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z))
    Submodule.Quotient.mk ⟨⟨w, Classical.choose hw⟩, Classical.choose_spec hw⟩
  have hraw_eq : ∀ (z : Cech3 f₁ f₂ f₃ R) (w : resObj P 3) (hz : IsZigzag P f₁ f₂ f₃ z w)
      (hm : w ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) (resObj P 3))
      (hk : idealTorsionMap _ (resD P 3) ⟨w, hm⟩ = 0),
      raw z = Submodule.Quotient.mk ⟨⟨w, hm⟩, hk⟩ := by
    intro z w hz hm hk
    dsimp [raw]
    refine (Submodule.Quotient.eq _).mpr ?_
    have hsub : IsZigzag P f₁ f₂ f₃ 0
        (Classical.choose (isZigzag_exists P f₁ f₂ f₃ z) - w) := by
      simpa [sub_eq_add_neg] using isZigzag_add P f₁ f₂ f₃
        (Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z)) (isZigzag_neg P f₁ f₂ f₃ hz)
    obtain ⟨t, ht, hteq⟩ := (isZigzag_coboundary_iff P f₁ f₂ f₃ hsub).mpr ⟨0, map_zero _⟩
    exact ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext hteq)⟩
  let rawLin : Cech3 f₁ f₂ f₃ R →ₗ[R] ConcreteH3 P (Ideal.span ({f₁, f₂, f₃} : Set R)) :=
    { toFun := raw
      map_add' := fun z z' => by
        have hz := Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z)
        have hz' := Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z')
        have hadd := isZigzag_add P f₁ f₂ f₃ hz hz'
        obtain ⟨hm, hk⟩ := isZigzag_mem P f₁ f₂ f₃ hadd
        rw [hraw_eq (z + z') _ hadd hm hk]
        rfl
      map_smul' := fun r z => by
        have hz := Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z)
        have hsm := isZigzag_smul P f₁ f₂ f₃ r hz
        obtain ⟨hm, hk⟩ := isZigzag_mem P f₁ f₂ f₃ hsm
        rw [hraw_eq (r • z) _ hsm hm hk]
        rfl }
  have hker : LinearMap.range (cechD2 f₁ f₂ f₃ R) ≤ LinearMap.ker rawLin := by
    intro z hz
    change raw z = 0
    have hzz := Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z)
    obtain ⟨t, ht, hteq⟩ := (isZigzag_coboundary_iff P f₁ f₂ f₃ hzz).mpr hz
    dsimp [raw]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext hteq)⟩
  refine LinearEquiv.ofBijective ((LinearMap.range (cechD2 f₁ f₂ f₃ R)).liftQ rawLin hker) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    have h0 : raw (z₁ - z₂) = 0 := by
      change rawLin (z₁ - z₂) = 0
      rw [map_sub, sub_eq_zero]; exact hq
    dsimp [raw] at h0
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨⟨t, ht⟩, hteq⟩
    have hmem := (isZigzag_coboundary_iff P f₁ f₂ f₃
      (Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ (z₁ - z₂)))).mp
      ⟨t, ht, congrArg (fun x => x.1.1) hteq⟩
    exact sub_eq_zero.mp ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
  · intro y
    obtain ⟨⟨⟨w₃, hm⟩, hk⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, hz⟩ := isZigzag_surj P f₁ f₂ f₃ w₃ hm (congrArg Subtype.val hk)
    exact ⟨Submodule.Quotient.mk z, hraw_eq z w₃ hz hm hk⟩

lemma zigzagEquiv_spec (f₁ f₂ f₃ : R) (z : Cech3 f₁ f₂ f₃ R) (w₃ : resObj P 3)
    (hz : IsZigzag P f₁ f₂ f₃ z w₃)
    (hm : w₃ ∈ idealTorsionSubmodule (Ideal.span ({f₁, f₂, f₃} : Set R)) (resObj P 3))
    (hk : idealTorsionMap _ (resD P 3) ⟨w₃, hm⟩ = 0) :
    zigzagEquiv P f₁ f₂ f₃ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨⟨w₃, hm⟩, hk⟩ := by
  refine (Submodule.Quotient.eq _).mpr ?_
  have hsub : IsZigzag P f₁ f₂ f₃ 0
      (Classical.choose (isZigzag_exists P f₁ f₂ f₃ z) - w₃) := by
    simpa [sub_eq_add_neg] using isZigzag_add P f₁ f₂ f₃
      (Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z)) (isZigzag_neg P f₁ f₂ f₃ hz)
  obtain ⟨t, ht, hteq⟩ := (isZigzag_coboundary_iff P f₁ f₂ f₃ hsub).mpr ⟨0, map_zero _⟩
  exact ⟨⟨t, ht⟩, Subtype.ext (Subtype.ext hteq)⟩

omit [IsNoetherianRing R] in
private lemma koszul_eq0_aux {E : Type u} [AddCommGroup E] [Module R E] (η : R →ₗ[R] E)
    (f₁ f₂ f₃ r : R) (e₁ e₂ e₃ : E)
    (a b c n M k₀ da db dc k : ℕ)
    (h1 : da - (k₀ + M) + (k₀ + M) = da)
    (h2 : db - (k₀ + M) + (k₀ + M) = db)
    (h3 : dc - (k₀ + M) + (k₀ + M) = dc)
    (eak : a + k = da + M) (ebk : b + k = db + M) (eck : c + k = dc + M)
    (ea : da + (M - n) + (n - a) = k)
    (eb : db + (M - n) + (n - b) = k)
    (ec : dc + (M - n) + (n - c) = k)
    (hk₀ : (f₁ * f₂ * f₃) ^ (k₀ + M) • (f₁ ^ M • e₁ - f₂ ^ M • e₂ + f₃ ^ M • e₃) =
      (f₁ * f₂ * f₃) ^ (k₀ + M) • (f₁ * f₂ * f₃) ^ (M - n) •
        η (f₁ ^ (n - a) * f₂ ^ (n - b) * f₃ ^ (n - c) * r)) :
    f₁ ^ (a + k) • ((f₂ ^ db * f₃ ^ dc) • e₁) -
      f₂ ^ (b + k) • ((f₁ ^ da * f₃ ^ dc) • e₂) +
      f₃ ^ (c + k) • ((f₁ ^ da * f₂ ^ db) • e₃) =
      η (f₁ ^ k * f₂ ^ k * f₃ ^ k * r) := by
  have p1 : (f₁ ^ (da - (k₀ + M)) * f₂ ^ (db - (k₀ + M)) * f₃ ^ (dc - (k₀ + M))) *
      (f₁ * f₂ * f₃) ^ (k₀ + M) = f₁ ^ da * f₂ ^ db * f₃ ^ dc := by
    have g1 : f₁ ^ da = f₁ ^ (da - (k₀ + M)) * f₁ ^ (k₀ + M) := by rw [← pow_add, h1]
    have g2 : f₂ ^ db = f₂ ^ (db - (k₀ + M)) * f₂ ^ (k₀ + M) := by rw [← pow_add, h2]
    have g3 : f₃ ^ dc = f₃ ^ (dc - (k₀ + M)) * f₃ ^ (k₀ + M) := by rw [← pow_add, h3]
    rw [g1, g2, g3, mul_pow, mul_pow]; ring
  have hsc := congrArg
    ((f₁ ^ (da - (k₀ + M)) * f₂ ^ (db - (k₀ + M)) * f₃ ^ (dc - (k₀ + M))) • ·) hk₀
  rw [smul_smul, p1, smul_smul, p1, smul_add, smul_sub, ← η.map_smul, ← η.map_smul] at hsc
  have hl : (f₁ ^ da * f₂ ^ db * f₃ ^ dc) • (f₁ ^ M • e₁) -
      (f₁ ^ da * f₂ ^ db * f₃ ^ dc) • (f₂ ^ M • e₂) +
      (f₁ ^ da * f₂ ^ db * f₃ ^ dc) • (f₃ ^ M • e₃) =
      f₁ ^ (a + k) • ((f₂ ^ db * f₃ ^ dc) • e₁) -
      f₂ ^ (b + k) • ((f₁ ^ da * f₃ ^ dc) • e₂) +
      f₃ ^ (c + k) • ((f₁ ^ da * f₂ ^ db) • e₃) := by
    simp only [smul_smul, eak, ebk, eck, pow_add]
    have r1 : f₁ ^ da * f₂ ^ db * f₃ ^ dc * f₁ ^ M = (f₁ ^ da * f₁ ^ M) * (f₂ ^ db * f₃ ^ dc) := by ring
    have r2 : f₁ ^ da * f₂ ^ db * f₃ ^ dc * f₂ ^ M = (f₂ ^ db * f₂ ^ M) * (f₁ ^ da * f₃ ^ dc) := by ring
    have r3 : f₁ ^ da * f₂ ^ db * f₃ ^ dc * f₃ ^ M = (f₃ ^ dc * f₃ ^ M) * (f₁ ^ da * f₂ ^ db) := by ring
    rw [r1, r2, r3]
  have hr : (f₁ ^ da * f₂ ^ db * f₃ ^ dc) •
      ((f₁ * f₂ * f₃) ^ (M - n) • (f₁ ^ (n - a) * f₂ ^ (n - b) * f₃ ^ (n - c) * r)) =
      f₁ ^ k * f₂ ^ k * f₃ ^ k * r := by
    have fk1 : f₁ ^ k = f₁ ^ (da + (M - n) + (n - a)) := by rw [ea]
    have fk2 : f₂ ^ k = f₂ ^ (db + (M - n) + (n - b)) := by rw [eb]
    have fk3 : f₃ ^ k = f₃ ^ (dc + (M - n) + (n - c)) := by rw [ec]
    rw [fk1, fk2, fk3]
    simp only [smul_eq_mul, mul_pow, pow_add]; ring
  rw [hl, hr] at hsc
  exact hsc

omit [IsNoetherianRing R] in
private lemma koszul_eq1_aux {E₀ E₁ : Type u} [AddCommGroup E₀] [Module R E₀]
    [AddCommGroup E₁] [Module R E₁] (d₀ : E₀ →ₗ[R] E₁)
    (u v : R) (eu ev : E₁) (e₀ : E₀) (bu cv du dv k₁ M : ℕ)
    (h1 : du - (k₁ + M) + (k₁ + M) = du)
    (h2 : dv - (k₁ + M) + (k₁ + M) = dv)
    (ebu : bu = du + M) (ecv : cv = dv + M)
    (hk : (u * v) ^ (k₁ + M) • (u ^ M • ev - v ^ M • eu) = (u * v) ^ (k₁ + M) • d₀ e₀) :
    u ^ bu • (v ^ dv • ev) - v ^ cv • (u ^ du • eu) = d₀ ((u ^ du * v ^ dv) • e₀) := by
  have p : (u ^ (du - (k₁ + M)) * v ^ (dv - (k₁ + M))) * (u * v) ^ (k₁ + M) =
      u ^ du * v ^ dv := by
    have g1 : u ^ du = u ^ (du - (k₁ + M)) * u ^ (k₁ + M) := by rw [← pow_add, h1]
    have g2 : v ^ dv = v ^ (dv - (k₁ + M)) * v ^ (k₁ + M) := by rw [← pow_add, h2]
    rw [g1, g2, mul_pow]; ring
  have hsc := congrArg ((u ^ (du - (k₁ + M)) * v ^ (dv - (k₁ + M))) • ·) hk
  rw [smul_smul, p, smul_smul, p, ← d₀.map_smul, smul_sub, smul_smul, smul_smul] at hsc
  have r1 : u ^ du * v ^ dv * u ^ M = u ^ bu * v ^ dv := by rw [ebu, pow_add]; ring
  have r2 : u ^ du * v ^ dv * v ^ M = v ^ cv * u ^ du := by rw [ecv, pow_add]; ring
  rw [r1, r2, ← smul_smul, ← smul_smul] at hsc
  exact hsc

omit [IsNoetherianRing R] in
/-- Lift a Cech zig-zag for `[r / (f₁^a f₂^b f₃^c)]` to a pure-module Koszul zig-zag
for `(f₁^(a+k), f₂^(b+k), f₃^(c+k))` and `f₁^k f₂^k f₃^k r` for a single sufficiently large `k`. -/
lemma isZigzag_to_koszul (f₁ f₂ f₃ : R) (r : R) (a b c : ℕ) (w₃ : resObj P 3)
    (hz : IsZigzag P f₁ f₂ f₃
      (let n := max a (max b c)
       locMk (f₁ * f₂ * f₃) (f₁ ^ (n - a) * f₂ ^ (n - b) * f₃ ^ (n - c) * r) n) w₃) :
    ∃ (k : ℕ) (q₀ : resObj P 0 × resObj P 0 × resObj P 0)
      (q₁ : resObj P 1 × resObj P 1 × resObj P 1) (w₂ : resObj P 2),
      let u₁ := f₁ ^ (a + k); let u₂ := f₂ ^ (b + k); let u₃ := f₃ ^ (c + k)
      u₁ • q₀.1 - u₂ • q₀.2.1 + u₃ • q₀.2.2 =
        resEta P (f₁ ^ k * f₂ ^ k * f₃ ^ k * r) ∧
      u₂ • q₁.2.2 - u₃ • q₁.2.1 = resD P 0 q₀.1 ∧
      u₁ • q₁.2.2 - u₃ • q₁.1 = resD P 0 q₀.2.1 ∧
      u₁ • q₁.2.1 - u₂ • q₁.1 = resD P 0 q₀.2.2 ∧
      u₁ • w₂ = resD P 1 q₁.1 ∧
      u₂ • w₂ = resD P 1 q₁.2.1 ∧
      u₃ • w₂ = resD P 1 q₁.2.2 ∧
      w₃ = resD P 2 w₂ := by
  set n := max a (max b c)
  have hna : a ≤ n := le_max_left _ _
  have hnb : b ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnc : c ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases hz with ⟨⟨v₁, v₂, v₃⟩, ⟨u₁, u₂, u₃⟩, w₂, hw₀, hw₁, hw₂, hw₃⟩
  obtain ⟨e₀₁, m₀₁, rfl⟩ := locMk_surj _ v₁
  obtain ⟨e₀₂, m₀₂, rfl⟩ := locMk_surj _ v₂
  obtain ⟨e₀₃, m₀₃, rfl⟩ := locMk_surj _ v₃
  obtain ⟨e₁₁, m₁₁, rfl⟩ := locMk_surj _ u₁
  obtain ⟨e₁₂, m₁₂, rfl⟩ := locMk_surj _ u₂
  obtain ⟨e₁₃, m₁₃, rfl⟩ := locMk_surj _ u₃
  -- Pick common denominator level M ≥ n and all m's
  let M : ℕ := n + m₀₁ + m₀₂ + m₀₃ + m₁₁ + m₁₂ + m₁₃
  let e₀₁' := (f₂ * f₃) ^ (M - m₀₁) • e₀₁
  let e₀₂' := (f₁ * f₃) ^ (M - m₀₂) • e₀₂
  let e₀₃' := (f₁ * f₂) ^ (M - m₀₃) • e₀₃
  let e₁₁' := f₁ ^ (M - m₁₁) • e₁₁
  let e₁₂' := f₂ ^ (M - m₁₂) • e₁₂
  let e₁₃' := f₃ ^ (M - m₁₃) • e₁₃
  have hv₁ : locMk (f₂ * f₃) e₀₁ m₀₁ = locMk (f₂ * f₃) e₀₁' M := by
    simpa [e₀₁', show m₀₁ + (M - m₀₁) = M by omega] using
      locMk_scale (f₂ * f₃) e₀₁ m₀₁ (M - m₀₁)
  have hv₂ : locMk (f₁ * f₃) e₀₂ m₀₂ = locMk (f₁ * f₃) e₀₂' M := by
    simpa [e₀₂', show m₀₂ + (M - m₀₂) = M by omega] using
      locMk_scale (f₁ * f₃) e₀₂ m₀₂ (M - m₀₂)
  have hv₃ : locMk (f₁ * f₂) e₀₃ m₀₃ = locMk (f₁ * f₂) e₀₃' M := by
    simpa [e₀₃', show m₀₃ + (M - m₀₃) = M by omega] using
      locMk_scale (f₁ * f₂) e₀₃ m₀₃ (M - m₀₃)
  have hu₁ : locMk f₁ e₁₁ m₁₁ = locMk f₁ e₁₁' M := by
    simpa [e₁₁', show m₁₁ + (M - m₁₁) = M by omega] using locMk_scale f₁ e₁₁ m₁₁ (M - m₁₁)
  have hu₂ : locMk f₂ e₁₂ m₁₂ = locMk f₂ e₁₂' M := by
    simpa [e₁₂', show m₁₂ + (M - m₁₂) = M by omega] using locMk_scale f₂ e₁₂ m₁₂ (M - m₁₂)
  have hu₃ : locMk f₃ e₁₃ m₁₃ = locMk f₃ e₁₃' M := by
    simpa [e₁₃', show m₁₃ + (M - m₁₃) = M by omega] using locMk_scale f₃ e₁₃ m₁₃ (M - m₁₃)
  rw [hv₁, hv₂, hv₃, locMap_mk,
      locMk_scale (f₁ * f₂ * f₃) _ n (M - n),
      show n + (M - n) = M by omega] at hw₀
  simp only [cechD2, LinearMap.coe_mk, AddHom.coe_mk,
    locDvd_mk (by ring : f₁ * f₂ * f₃ = f₂ * f₃ * f₁),
    locDvd_mk (by ring : f₁ * f₂ * f₃ = f₁ * f₃ * f₂),
    locDvd_mk (rfl : f₁ * f₂ * f₃ = f₁ * f₂ * f₃),
    locMk_sub_same, locMk_add_same] at hw₀
  obtain ⟨k₀, hk₀⟩ := (locMk_eq_iff _ _ M M).mp hw₀
  rw [hv₁, hv₂, hv₃, hu₁, hu₂, hu₃] at hw₁
  have hw₁_1 := congrArg Prod.fst hw₁
  have hw₁_2 := congrArg (fun x => x.2.1) hw₁
  have hw₁_3 := congrArg (fun x => x.2.2) hw₁
  simp only [cechD1, cech2Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
    locMap_mk, locDvd_mk (mul_comm f₂ f₃), locDvd_mk (rfl : f₂ * f₃ = f₂ * f₃),
    locMk_sub_same] at hw₁_1
  simp only [cechD1, cech2Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
    locMap_mk, locDvd_mk (mul_comm f₁ f₃), locDvd_mk (rfl : f₁ * f₃ = f₁ * f₃),
    locMk_sub_same] at hw₁_2
  simp only [cechD1, cech2Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
    locMap_mk, locDvd_mk (mul_comm f₁ f₂), locDvd_mk (rfl : f₁ * f₂ = f₁ * f₂),
    locMk_sub_same] at hw₁_3
  obtain ⟨k₁₁, hk₁₁⟩ := (locMk_eq_iff _ _ M M).mp hw₁_1
  obtain ⟨k₁₂, hk₁₂⟩ := (locMk_eq_iff _ _ M M).mp hw₁_2
  obtain ⟨k₁₃, hk₁₃⟩ := (locMk_eq_iff _ _ M M).mp hw₁_3
  rw [hu₁, hu₂, hu₃] at hw₂
  have hw₂_1 := congrArg Prod.fst hw₂
  have hw₂_2 := congrArg (fun x => x.2.1) hw₂
  have hw₂_3 := congrArg (fun x => x.2.2) hw₂
  simp only [cechD0, cech1Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
    locMap_mk] at hw₂_1 hw₂_2 hw₂_3
  obtain ⟨k₂₁, hk₂₁⟩ := (locMk_eq_iff _ _ 0 M).mp hw₂_1
  obtain ⟨k₂₂, hk₂₂⟩ := (locMk_eq_iff _ _ 0 M).mp hw₂_2
  obtain ⟨k₂₃, hk₂₃⟩ := (locMk_eq_iff _ _ 0 M).mp hw₂_3
  clear hw₀ hw₁ hw₂ hw₁_1 hw₁_2 hw₁_3 hw₂_1 hw₂_2 hw₂_3 hv₁ hv₂ hv₃ hu₁ hu₂ hu₃
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * M + k₀ + k₁₁ + k₁₂ + k₁₃ + k₂₁ + k₂₂ + k₂₃ := ⟨_, rfl⟩
  have hK0 : k₀ + M ≤ K - (n - a) ∧ k₀ + M ≤ K - (n - b) ∧ k₀ + M ≤ K - (n - c) := by omega
  have hK11 : k₁₁ + M ≤ K - (n - b) ∧ k₁₁ + M ≤ K - (n - c) := by omega
  have hK12 : k₁₂ + M ≤ K - (n - a) ∧ k₁₂ + M ≤ K - (n - c) := by omega
  have hK13 : k₁₃ + M ≤ K - (n - a) ∧ k₁₃ + M ≤ K - (n - b) := by omega
  have hK2 : k₂₁ ≤ K - (n - a) ∧ k₂₂ ≤ K - (n - b) ∧ k₂₃ ≤ K - (n - c) := by omega
  have hKn : n ≤ K := by omega
  clear hK
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = K + M - n := ⟨K + M - n, rfl⟩
  obtain ⟨da, hda⟩ : ∃ da : ℕ, da = K - (n - a) := ⟨K - (n - a), rfl⟩
  obtain ⟨db, hdb⟩ : ∃ db : ℕ, db = K - (n - b) := ⟨K - (n - b), rfl⟩
  obtain ⟨dc, hdc⟩ : ∃ dc : ℕ, dc = K - (n - c) := ⟨K - (n - c), rfl⟩
  let q₀₁ := (f₁ ^ (da) * f₂ ^ (K + M - (n - b)) * f₃ ^ (K + M - (n - c))) • e₀₁'
  let q₀₂ := (f₁ ^ (K + M - (n - a)) * f₂ ^ (db) * f₃ ^ (K + M - (n - c))) • e₀₂'
  let q₀₃ := (f₁ ^ (K + M - (n - a)) * f₂ ^ (K + M - (n - b)) * f₃ ^ (dc)) • e₀₃'
  let q₁₁ := (f₁ ^ (da)) • e₁₁'
  let q₁₂ := (f₂ ^ (db)) • e₁₂'
  let q₁₃ := (f₃ ^ (dc)) • e₁₃'
  clear q₀₁ q₀₂ q₀₃
  let q₀₁ := (f₂ ^ (db) * f₃ ^ (dc)) • e₀₁'
  let q₀₂ := (f₁ ^ (da) * f₃ ^ (dc)) • e₀₂'
  let q₀₃ := (f₁ ^ (da) * f₂ ^ (db)) • e₀₃'
  refine ⟨k, (q₀₁, q₀₂, q₀₃), (q₁₁, q₁₂, q₁₃), w₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw₃⟩
  · exact koszul_eq0_aux (resEta P) f₁ f₂ f₃ r e₀₁' e₀₂' e₀₃' a b c n M k₀ da db dc k
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hk₀
  · exact koszul_eq1_aux (resD P 0) f₂ f₃ e₁₂' e₁₃' e₀₁' (b + k) (c + k) db dc k₁₁ M
      (by omega) (by omega) (by omega) (by omega) hk₁₁
  · exact koszul_eq1_aux (resD P 0) f₁ f₃ e₁₁' e₁₃' e₀₂' (a + k) (c + k) da dc k₁₂ M
      (by omega) (by omega) (by omega) (by omega) hk₁₂
  · exact koszul_eq1_aux (resD P 0) f₁ f₂ e₁₁' e₁₂' e₀₃' (a + k) (b + k) da db k₁₃ M
      (by omega) (by omega) (by omega) (by omega) hk₁₃
  · have hscale := congrArg ((f₁ ^ (da - k₂₁)) • ·) hk₂₁
    simp only [add_zero, q₁₁, smul_smul, ← pow_add, ← map_smul] at hscale ⊢
    rw [show da - k₂₁ + (k₂₁ + M) = a + k by omega,
        show da - k₂₁ + k₂₁ = da by omega] at hscale
    exact hscale
  · have hscale := congrArg ((f₂ ^ (db - k₂₂)) • ·) hk₂₂
    simp only [add_zero, q₁₂, smul_smul, ← pow_add, ← map_smul] at hscale ⊢
    rw [show db - k₂₂ + (k₂₂ + M) = b + k by omega,
        show db - k₂₂ + k₂₂ = db by omega] at hscale
    exact hscale
  · have hscale := congrArg ((f₃ ^ (dc - k₂₃)) • ·) hk₂₃
    simp only [add_zero, q₁₃, smul_smul, ← pow_add, ← map_smul] at hscale ⊢
    rw [show dc - k₂₃ + (k₂₃ + M) = c + k by omega,
        show dc - k₂₃ + k₂₃ = dc by omega] at hscale
    exact hscale

omit [IsNoetherianRing R] in
/-- Block-diagonal `(2 × 2) ⊕ 1` Koszul pushforward: if `g₁^m = p₂ * u₁ + q₂ * u₂`,
`g₂^m = p₃ * u₁ + q₃ * u₂`, and `g₃^l = u₃` (with `u₁ = f₁^a'`, `u₂ = f₂^b'`, `u₃ = f₃^c'`),
a pure-module Koszul zig-zag for `(u₁, u₂, u₃)` and `r'` pushes directly to a Cech zig-zag
for `(g₁, g₂, g₃)` and `(p₂ * q₃ - q₂ * p₃) * r'` over `(g₁^m, g₂^m, g₃^l)`. -/
lemma koszul_block_to_isZigzag (g₁ g₂ g₃ u₁ u₂ u₃ p₂ q₂ p₃ q₃ r' : R) (m l : ℕ)
    (hg₁ : g₁ ^ m = p₂ * u₁ + q₂ * u₂)
    (hg₂ : g₂ ^ m = p₃ * u₁ + q₃ * u₂)
    (hg₃ : g₃ ^ l = u₃)
    (q₀ : resObj P 0 × resObj P 0 × resObj P 0)
    (q₁ : resObj P 1 × resObj P 1 × resObj P 1)
    (w₂ : resObj P 2) (w₃ : resObj P 3)
    (h0 : u₁ • q₀.1 - u₂ • q₀.2.1 + u₃ • q₀.2.2 = resEta P r')
    (h11 : u₂ • q₁.2.2 - u₃ • q₁.2.1 = resD P 0 q₀.1)
    (h12 : u₁ • q₁.2.2 - u₃ • q₁.1 = resD P 0 q₀.2.1)
    (h13 : u₁ • q₁.2.1 - u₂ • q₁.1 = resD P 0 q₀.2.2)
    (h21 : u₁ • w₂ = resD P 1 q₁.1)
    (h22 : u₂ • w₂ = resD P 1 q₁.2.1)
    (h23 : u₃ • w₂ = resD P 1 q₁.2.2)
    (h3 : w₃ = resD P 2 w₂) :
    let N := max m l
    IsZigzag P g₁ g₂ g₃
      (locMk (g₁ * g₂ * g₃)
        (g₁ ^ (N - m) * g₂ ^ (N - m) * g₃ ^ (N - l) * ((p₂ * q₃ - q₂ * p₃) * r')) N) w₃ := by
  intro N
  let d₁ := g₁ ^ (N - m)
  let d₂ := g₂ ^ (N - m)
  let d₃ := g₃ ^ (N - l)
  let a₁₁ := d₁ * p₂; let a₁₂ := d₁ * q₂
  let a₂₁ := d₂ * p₃; let a₂₂ := d₂ * q₃
  have hv₁ : g₁ ^ N = a₁₁ * u₁ + a₁₂ * u₂ := by
    have : N = (N - m) + m := (Nat.sub_add_cancel (le_max_left m l)).symm
    conv_lhs => rw [this]
    rw [pow_add, hg₁]; simp [a₁₁, a₁₂, d₁]; ring
  have hv₂ : g₂ ^ N = a₂₁ * u₁ + a₂₂ * u₂ := by
    have : N = (N - m) + m := (Nat.sub_add_cancel (le_max_left m l)).symm
    conv_lhs => rw [this]
    rw [pow_add, hg₂]; simp [a₂₁, a₂₂, d₂]; ring
  have hv₃ : g₃ ^ N = d₃ * u₃ := by
    have : N = (N - l) + l := (Nat.sub_add_cancel (le_max_right m l)).symm
    conv_lhs => rw [this]
    rw [pow_add, hg₃]
  -- Apply Koszul map for matrix [[a₁₁, a₁₂, 0], [a₂₁, a₂₂, 0], [0, 0, d₃]]
  let q'₁₁ := a₁₁ • q₁.1 + a₁₂ • q₁.2.1
  let q'₁₂ := a₂₁ • q₁.1 + a₂₂ • q₁.2.1
  let q'₁₃ := d₃ • q₁.2.2
  let q'₀₁ := (a₂₂ * d₃) • q₀.1 + (a₂₁ * d₃) • q₀.2.1
  let q'₀₂ := (a₁₂ * d₃) • q₀.1 + (a₁₁ * d₃) • q₀.2.1
  let q'₀₃ := (a₁₁ * a₂₂ - a₁₂ * a₂₁) • q₀.2.2
  have eq0 : g₁ ^ N • q'₀₁ - g₂ ^ N • q'₀₂ + g₃ ^ N • q'₀₃ =
      resEta P (d₁ * d₂ * d₃ * ((p₂ * q₃ - q₂ * p₃) * r')) := by
    have hrhs : resEta P (d₁ * d₂ * d₃ * ((p₂ * q₃ - q₂ * p₃) * r')) =
        ((a₁₁ * a₂₂ - a₁₂ * a₂₁) * d₃) • resEta P r' := by
      rw [← map_smul, smul_eq_mul]
      refine congrArg (resEta P) ?_
      simp only [a₁₁, a₁₂, a₂₁, a₂₂]; ring
    rw [hrhs, ← h0, hv₁, hv₂, hv₃]
    simp only [q'₀₁, q'₀₂, q'₀₃]
    module
  have eq11 : g₂ ^ N • q'₁₃ - g₃ ^ N • q'₁₂ = resD P 0 q'₀₁ := by
    simp only [q'₀₁, map_add, map_smul, ← h11, ← h12, hv₂, hv₃, q'₁₂, q'₁₃]
    module
  have eq12 : g₁ ^ N • q'₁₃ - g₃ ^ N • q'₁₁ = resD P 0 q'₀₂ := by
    simp only [q'₀₂, map_add, map_smul, ← h11, ← h12, hv₁, hv₃, q'₁₁, q'₁₃]
    module
  have eq13 : g₁ ^ N • q'₁₂ - g₂ ^ N • q'₁₁ = resD P 0 q'₀₃ := by
    simp only [q'₀₃, map_smul, ← h13, hv₁, hv₂, q'₁₁, q'₁₂]
    module
  have eq21 : g₁ ^ N • w₂ = resD P 1 q'₁₁ := by
    simp only [q'₁₁, map_add, map_smul, ← h21, ← h22, hv₁]; module
  have eq22 : g₂ ^ N • w₂ = resD P 1 q'₁₂ := by
    simp only [q'₁₂, map_add, map_smul, ← h21, ← h22, hv₂]; module
  have eq23 : g₃ ^ N • w₂ = resD P 1 q'₁₃ := by
    simp only [q'₁₃, map_smul, ← h23, hv₃]; module
  refine ⟨(locMk (g₂ * g₃) q'₀₁ N, locMk (g₁ * g₃) q'₀₂ N, locMk (g₁ * g₂) q'₀₃ N),
          (locMk g₁ q'₁₁ N, locMk g₂ q'₁₂ N, locMk g₃ q'₁₃ N),
          w₂, ?_, ?_, ?_, h3⟩
  · dsimp only [cechD2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [locMap_mk,
        locDvd_mk (by ring : g₁ * g₂ * g₃ = g₂ * g₃ * g₁),
        locDvd_mk (by ring : g₁ * g₂ * g₃ = g₁ * g₃ * g₂),
        locDvd_mk (rfl : g₁ * g₂ * g₃ = g₁ * g₂ * g₃),
        locMk_sub_same, locMk_add_same, eq0]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only [cechD1, cech2Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply]
      rw [locMap_mk, locDvd_mk (mul_comm g₂ g₃), locDvd_mk (rfl : g₂ * g₃ = g₂ * g₃),
          locMk_sub_same, eq11]
    · dsimp only [cechD1, cech2Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply]
      rw [locMap_mk, locDvd_mk (mul_comm g₁ g₃), locDvd_mk (rfl : g₁ * g₃ = g₁ * g₃),
          locMk_sub_same, eq12]
    · dsimp only [cechD1, cech2Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply]
      rw [locMap_mk, locDvd_mk (mul_comm g₁ g₂), locDvd_mk (rfl : g₁ * g₂ = g₁ * g₂),
          locMk_sub_same, eq13]
  · ext
    · simp only [cechD0, cech1Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
        locMap_mk, locMk_eq_iff]; exact ⟨0, by simp [eq21]⟩
    · simp only [cechD0, cech1Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
        locMap_mk, locMk_eq_iff]; exact ⟨0, by simp [eq22]⟩
    · simp only [cechD0, cech1Map, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply,
        locMap_mk, locMk_eq_iff]; exact ⟨0, by simp [eq23]⟩

/-- The induced Cech cohomology map for any two 3-generator ideals `⟨g₁,g₂,g₃⟩ ≤ ⟨f₁,f₂,f₃⟩`. -/
noncomputable def inducedCechMap {f₁ f₂ f₃ g₁ g₂ g₃ : R}
    (h : Ideal.span ({g₁, g₂, g₃} : Set R) ≤ Ideal.span ({f₁, f₂, f₃} : Set R)) :
    CechH3 f₁ f₂ f₃ →ₗ[R] CechH3 g₁ g₂ g₃ :=
  (zigzagEquiv P g₁ g₂ g₃).symm.toLinearMap ∘ₗ
    concreteH3Map P h ∘ₗ (zigzagEquiv P f₁ f₂ f₃).toLinearMap

lemma inducedCechMap_block {f₁ f₂ f₃ g₁ g₂ g₃ : R}
    (h : Ideal.span ({g₁, g₂, g₃} : Set R) ≤ Ideal.span ({f₁, f₂, f₃} : Set R))
    (P₂ Q₂ P₃ Q₃ : ℕ → ℕ → R)
    (hsplit₁ : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      g₁ ^ (a + b - 1) = P₂ a b * f₁ ^ a + Q₂ a b * f₂ ^ b)
    (hsplit₂ : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      g₂ ^ (a + b - 1) = P₃ a b * f₁ ^ a + Q₃ a b * f₂ ^ b)
    (hg₃ : g₃ = f₃)
    (r : R) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ k : ℕ,
      let a' := a + k; let b' := b + k; let c' := c + k
      let m' := a' + b' - 1
      let det' := P₂ a' b' * Q₃ a' b' - Q₂ a' b' * P₃ a' b'
      inducedCechMap P h (frac3 f₁ f₂ f₃ r a b c) =
        frac3 g₁ g₂ g₃ (det' * (f₁ ^ k * f₂ ^ k * f₃ ^ k * r)) m' m' c' := by
  let z := locMk (f₁ * f₂ * f₃)
    (f₁ ^ (max a (max b c) - a) * f₂ ^ (max a (max b c) - b) *
      f₃ ^ (max a (max b c) - c) * r) (max a (max b c))
  have hz := Classical.choose_spec (isZigzag_exists P f₁ f₂ f₃ z)
  set w₃ := Classical.choose (isZigzag_exists P f₁ f₂ f₃ z)
  obtain ⟨hmI, hkI⟩ := isZigzag_mem P f₁ f₂ f₃ hz
  obtain ⟨k, q₀, q₁, w₂, e0, e11, e12, e13, e21, e22, e23, e3⟩ :=
    isZigzag_to_koszul P f₁ f₂ f₃ r a b c w₃ hz
  refine ⟨k, ?_⟩
  let a' := a + k; let b' := b + k; let c' := c + k
  let m' := a' + b' - 1
  have hzJ := koszul_block_to_isZigzag P g₁ g₂ g₃ (f₁ ^ a') (f₂ ^ b') (f₃ ^ c')
    (P₂ a' b') (Q₂ a' b') (P₃ a' b') (Q₃ a' b') (f₁ ^ k * f₂ ^ k * f₃ ^ k * r) m' c'
    (hsplit₁ a' b' (by omega) (by omega)) (hsplit₂ a' b' (by omega) (by omega))
    (by rw [hg₃]) q₀ q₁ w₂ w₃ e0 e11 e12 e13 e21 e22 e23 e3
  obtain ⟨hmJ, hkJ⟩ := isZigzag_mem P g₁ g₂ g₃ hzJ
  dsimp only [inducedCechMap, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe]
  have hf_eq : frac3 f₁ f₂ f₃ r a b c = Submodule.Quotient.mk z := rfl
  rw [hf_eq, zigzagEquiv_spec P f₁ f₂ f₃ z w₃ hz hmI hkI]
  apply (zigzagEquiv P g₁ g₂ g₃).injective
  rw [LinearEquiv.apply_symm_apply]
  have hfracJ : frac3 g₁ g₂ g₃
      ((P₂ a' b' * Q₃ a' b' - Q₂ a' b' * P₃ a' b') * (f₁ ^ k * f₂ ^ k * f₃ ^ k * r))
      m' m' c' =
      Submodule.Quotient.mk
        (locMk (g₁ * g₂ * g₃)
          (g₁ ^ (max m' c' - m') * g₂ ^ (max m' c' - m') * g₃ ^ (max m' c' - c') *
            ((P₂ a' b' * Q₃ a' b' - Q₂ a' b' * P₃ a' b') *
              (f₁ ^ k * f₂ ^ k * f₃ ^ k * r))) (max m' c')) := by
    dsimp [frac3, cechClass]
    rw [show max m' (max m' c') = max m' c' from max_eq_right (le_max_left m' c')]
  rw [hfracJ, zigzagEquiv_spec P g₁ g₂ g₃ _ w₃ hzJ hmJ hkJ]
  rfl

end FixedResolution

end ZigzagAndKoszul

/-! ### Section 4. Explicit Koszul-Cech computation for `I = ⟨x₁, y₁, Δ₂₃⟩` and `J = ⟨Δ₁₂, Δ₂₃, Δ₁₃⟩` -/

section DeterminantalCalculation

variable (k : Type u) [Field k] [CharZero k]

private noncomputable abbrev vx1 : PolyRing k := X .x1
private noncomputable abbrev vx2 : PolyRing k := X .x2
private noncomputable abbrev vx3 : PolyRing k := X .x3
private noncomputable abbrev vy1 : PolyRing k := X .y1
private noncomputable abbrev vy2 : PolyRing k := X .y2
private noncomputable abbrev vy3 : PolyRing k := X .y3

/-- Binomial head `P_{a,b}(u, v)` in `(v x₁ - u y₁)^{a+b-1} = P x₁^a + Q y₁^b`. -/
noncomputable def binomP (u v : PolyRing k) (a b : ℕ) : PolyRing k :=
  let m := a + b - 1
  ∑ j ∈ Finset.range b,
    ((m.choose j : k) • ((-1 : PolyRing k) ^ j * v ^ (m - j) * u ^ j *
      (vx1 k) ^ (b - 1 - j) * (vy1 k) ^ j))

/-- Binomial tail `Q_{a,b}(u, v)` in `(v x₁ - u y₁)^{a+b-1} = P x₁^a + Q y₁^b`. -/
noncomputable def binomQ (u v : PolyRing k) (a b : ℕ) : PolyRing k :=
  let m := a + b - 1
  ∑ j ∈ Finset.Ico b (m + 1),
    ((m.choose j : k) • ((-1 : PolyRing k) ^ j * v ^ (m - j) * u ^ j *
      (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b)))

/-- Critical boundary term `(-1)^b * C(a+b-1, b-1) * v^a * u^b`. -/
noncomputable def binomC (u v : PolyRing k) (a b : ℕ) : PolyRing k :=
  (((a + b - 1).choose (b - 1) : k) • ((-1 : PolyRing k) ^ b * v ^ a * u ^ b))

omit [CharZero k] in
private lemma vx1_ne_zero : vx1 k ≠ 0 := fun h => by
  have hc := congrArg (MvPolynomial.eval (fun _ => (1 : k))) h
  rw [MvPolynomial.eval_X, map_zero] at hc
  exact one_ne_zero hc

omit [CharZero k] in
private lemma leibniz_mul (D : Derivation k (PolyRing k) (PolyRing k)) (p q : PolyRing k) :
    D (p * q) = D p * q + p * D q := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]; ring

omit [CharZero k] in
private lemma deriv_pow_eq (D : Derivation k (PolyRing k) (PolyRing k)) (p : PolyRing k) (m : ℕ) :
    D (p ^ m) = (m : PolyRing k) * p ^ (m - 1) * D p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, leibniz_mul, ih, Nat.add_sub_cancel]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ p m]; push_cast; ring

omit [CharZero k] in
private lemma mul_deriv_pow (D : Derivation k (PolyRing k) (PolyRing k)) (p : PolyRing k) (m : ℕ) :
    p * D (p ^ m) = (m : PolyRing k) * p ^ m * D p := by
  rcases m with _ | m
  · simp
  · rw [deriv_pow_eq, Nat.add_sub_cancel, pow_succ]; ring

omit [CharZero k] in
lemma binom_split (u v : PolyRing k) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (v * vx1 k - u * vy1 k) ^ (a + b - 1) =
      binomP k u v a b * (vx1 k) ^ a + binomQ k u v a b * (vy1 k) ^ b := by
  have hbm : b ≤ (a + b - 1) + 1 := by omega
  have hneg : ∀ j : ℕ, (-(u * vy1 k)) ^ j = (-1 : PolyRing k) ^ j * u ^ j * (vy1 k) ^ j := by
    intro j; rw [show -(u * vy1 k) = (-1) * u * vy1 k by ring, mul_pow, mul_pow]
  have hterm1 : ∀ j ∈ Finset.range b,
      (-(u * vy1 k)) ^ j * (v * vx1 k) ^ (a + b - 1 - j) *
        (((a + b - 1).choose j : ℕ) : PolyRing k) =
      ((a + b - 1).choose j : k) • ((-1 : PolyRing k) ^ j * v ^ (a + b - 1 - j) * u ^ j *
        (vx1 k) ^ (b - 1 - j) * (vy1 k) ^ j) * (vx1 k) ^ a := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hexp : a + b - 1 - j = (b - 1 - j) + a := by omega
    have hxp : (vx1 k) ^ (a + b - 1 - j) = (vx1 k) ^ (b - 1 - j) * (vx1 k) ^ a := by
      rw [hexp, pow_add]
    rw [Algebra.smul_mul_assoc, Algebra.smul_def, map_natCast, hneg j, mul_pow, hxp]
    ring
  have hterm2 : ∀ j ∈ Finset.Ico b ((a + b - 1) + 1),
      (-(u * vy1 k)) ^ j * (v * vx1 k) ^ (a + b - 1 - j) *
        (((a + b - 1).choose j : ℕ) : PolyRing k) =
      ((a + b - 1).choose j : k) • ((-1 : PolyRing k) ^ j * v ^ (a + b - 1 - j) * u ^ j *
        (vx1 k) ^ (a + b - 1 - j) * (vy1 k) ^ (j - b)) * (vy1 k) ^ b := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hexp : j = (j - b) + b := by omega
    have hyp : (vy1 k) ^ j = (vy1 k) ^ (j - b) * (vy1 k) ^ b := by
      conv_lhs => rw [hexp]
      rw [pow_add]
    rw [Algebra.smul_mul_assoc, Algebra.smul_def, map_natCast, hneg j, mul_pow, hyp]
    ring
  rw [sub_eq_add_neg, add_comm, add_pow, ← Finset.sum_range_add_sum_Ico _ hbm,
      Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2,
      ← Finset.sum_mul, ← Finset.sum_mul]
  dsimp only [binomP, binomQ]

omit [CharZero k] in
lemma binomQ_step_a (u v : PolyRing k) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    binomQ k u v (a + 1) b =
      (v * vx1 k - u * vy1 k) * binomQ k u v a b + binomC k u v a b * (vx1 k) ^ a := by
  set m := a + b - 1
  have hm1 : a + 1 + b - 1 = m + 1 := by omega
  have hbm : b ≤ m := by omega
  dsimp only [binomQ, binomC]
  simp only [hm1, Algebra.smul_def, map_natCast, Finset.mul_sum, sub_mul]
  rw [Finset.sum_sub_distrib]
  -- Split `∑_{j=b}^{m+1} C(m+1,j) T_{m+1,j}` using Pascal `C(m+1,j) = C(m,j) + C(m,j-1)`
  have hlhs : (∑ j ∈ Finset.Ico b (m + 2),
      ((m + 1).choose j : PolyRing k) *
        ((-1) ^ j * v ^ (m + 1 - j) * u ^ j * (vx1 k) ^ (m + 1 - j) * (vy1 k) ^ (j - b))) =
      (∑ j ∈ Finset.Ico b (m + 1),
        (m.choose j : PolyRing k) *
          ((-1) ^ j * v ^ (m + 1 - j) * u ^ j * (vx1 k) ^ (m + 1 - j) * (vy1 k) ^ (j - b))) +
      (∑ j ∈ Finset.Ico b (m + 2),
        (m.choose (j - 1) : PolyRing k) *
          ((-1) ^ j * v ^ (m + 1 - j) * u ^ j * (vx1 k) ^ (m + 1 - j) * (vy1 k) ^ (j - b))) := by
    have hsplit : ∀ j ∈ Finset.Ico b (m + 2),
        ((m + 1).choose j : PolyRing k) = (m.choose j : PolyRing k) + (m.choose (j - 1) : PolyRing k) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rcases j with _ | j
      · omega
      · rw [Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.cast_add, add_comm]
    calc _ = ∑ j ∈ Finset.Ico b (m + 2),
          (((m.choose j : PolyRing k) + (m.choose (j - 1) : PolyRing k)) *
            ((-1) ^ j * v ^ (m + 1 - j) * u ^ j * (vx1 k) ^ (m + 1 - j) * (vy1 k) ^ (j - b))) :=
          Finset.sum_congr rfl fun j hj => by rw [hsplit j hj]
      _ = _ := by
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_Ico_succ_top (by omega : b ≤ m + 1),
              Nat.choose_succ_self m, Nat.cast_zero, zero_mul, add_zero]
  rw [hlhs]
  have hs1 : (∑ j ∈ Finset.Ico b (m + 1),
      (m.choose j : PolyRing k) *
        ((-1) ^ j * v ^ (m + 1 - j) * u ^ j * (vx1 k) ^ (m + 1 - j) * (vy1 k) ^ (j - b))) =
      ∑ j ∈ Finset.Ico b (m + 1),
        v * vx1 k * ((m.choose j : PolyRing k) *
          ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b))) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ, pow_succ]; ring
  have hs2 : (∑ j ∈ Finset.Ico b (m + 2),
      (m.choose (j - 1) : PolyRing k) *
        ((-1) ^ j * v ^ (m + 1 - j) * u ^ j * (vx1 k) ^ (m + 1 - j) * (vy1 k) ^ (j - b))) =
      ((m.choose (b - 1) : PolyRing k) * ((-1) ^ b * v ^ a * u ^ b)) * (vx1 k) ^ a -
      ∑ j ∈ Finset.Ico b (m + 1),
        u * vy1 k * ((m.choose j : PolyRing k) *
          ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b))) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : b < m + 2)]
    have hbot : (m.choose (b - 1) : PolyRing k) *
        ((-1) ^ b * v ^ (m + 1 - b) * u ^ b * (vx1 k) ^ (m + 1 - b) * (vy1 k) ^ (b - b)) =
        ((m.choose (b - 1) : PolyRing k) * ((-1) ^ b * v ^ a * u ^ b)) * (vx1 k) ^ a := by
      rw [show m + 1 - b = a by omega, Nat.sub_self, pow_zero]; ring
    rw [hbot, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => j - 1)
      (fun j hj => by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h => by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun i hi => ⟨i + 1, by rw [Finset.mem_Ico] at hi ⊢; omega, by omega⟩)
      (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    set i := j - 1
    have hj_eq : j = i + 1 := by omega
    have hsub1 : m + 1 - (i + 1) = m - i := by omega
    have hsub2 : i + 1 - b = (i - b) + 1 := by omega
    conv_lhs => rw [hj_eq]
    rw [hsub1, hsub2, pow_succ (-1), pow_succ u, pow_succ (vy1 k)]; ring
  rw [hs1, hs2]; ring

omit [CharZero k] in
lemma binomP_step_a (u v : PolyRing k) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    binomP k u v (a + 1) b * vx1 k =
      (v * vx1 k - u * vy1 k) * binomP k u v a b - binomC k u v a b * (vy1 k) ^ b := by
  have h1 := binom_split k u v (by omega : 1 ≤ a + 1) hb
  have h2 := binom_split k u v ha hb
  have hq := binomQ_step_a k u v ha hb
  have hm : a + 1 + b - 1 = (a + b - 1) + 1 := by omega
  rw [hm, pow_succ', h2, hq] at h1
  have hmul : (binomP k u v (a + 1) b * vx1 k -
      ((v * vx1 k - u * vy1 k) * binomP k u v a b - binomC k u v a b * (vy1 k) ^ b)) *
      (vx1 k) ^ a = 0 := by
    have : binomP k u v (a + 1) b * (vx1 k) ^ (a + 1) =
        binomP k u v (a + 1) b * vx1 k * (vx1 k) ^ a := by rw [pow_succ]; ring
    linear_combination -h1 + this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero a (vx1_ne_zero k)))

omit [CharZero k] in
lemma pderiv_x1_binomQ (u v : PolyRing k) (hu : pderiv .x1 u = 0) (hv : pderiv .x1 v = 0)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vx1 k * ((v * vx1 k - u * vy1 k) * pderiv .x1 (binomQ k u v a b) -
      ((a + b - 1 : ℕ) : PolyRing k) * v * binomQ k u v a b) =
      -(a : PolyRing k) * (binomC k u v a b * (vx1 k) ^ a) := by
  set m := a + b - 1
  have hp : pderiv .x1 (binomQ k u v a b) =
      ∑ j ∈ Finset.Ico b m,
        (((m - j) * m.choose j : ℕ) : PolyRing k) *
          ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - 1 - j) * (vy1 k) ^ (j - b)) := by
    dsimp only [binomQ]
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.Ico b (m + 1),
        pderiv .x1 ((m.choose j : k) •
          ((-1 : PolyRing k) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b))) =
        (((m - j) * m.choose j : ℕ) : PolyRing k) *
          ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - 1 - j) * (vy1 k) ^ (j - b)) := by
      intro j _
      rw [Derivation.map_smul, Algebra.smul_def, map_natCast]
      have hc0 : pderiv .x1 ((-1 : PolyRing k) ^ j * v ^ (m - j) * u ^ j) = 0 := by
        simp [hu, hv]
      have hy0 : pderiv .x1 ((vy1 k) ^ (j - b)) = 0 := by rw [deriv_pow_eq k, show pderiv .x1 (vy1 k) = 0 by simp [pderiv_X], mul_zero]
      have hx : pderiv .x1 ((vx1 k) ^ (m - j)) =
          ((m - j : ℕ) : PolyRing k) * (vx1 k) ^ (m - 1 - j) := by
        rw [deriv_pow_eq, pderiv_X_self, mul_one, show m - j - 1 = m - 1 - j by omega]
      rw [leibniz_mul, hy0, mul_zero, add_zero, leibniz_mul, hc0, zero_mul,
          zero_add, hx]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_succ_top (by omega : b ≤ m)]
    simp
  suffices h0 : (v * vx1 k - u * vy1 k) * pderiv .x1 (binomQ k u v a b) -
      (m : PolyRing k) * v * binomQ k u v a b =
      -(a : PolyRing k) * (binomC k u v a b * (vx1 k) ^ (a - 1)) by
    rw [h0]
    have hxpow : (vx1 k) ^ a = vx1 k * (vx1 k) ^ (a - 1) := by
      rw [← pow_succ', show a - 1 + 1 = a by omega]
    rw [hxpow]; ring
  rw [hp, sub_mul, Finset.mul_sum, Finset.mul_sum]
  dsimp only [binomQ, binomC]
  simp only [Algebra.smul_def, map_natCast, Finset.mul_sum]
  have hs1 : (∑ j ∈ Finset.Ico b m,
      v * vx1 k * ((((m - j) * m.choose j : ℕ) : PolyRing k) *
        ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - 1 - j) * (vy1 k) ^ (j - b)))) =
      ∑ j ∈ Finset.Ico b (m + 1),
        (((m - j) * m.choose j : ℕ) : PolyRing k) *
          (v * ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b))) := by
    rw [Finset.sum_Ico_succ_top (by omega : b ≤ m), Nat.sub_self, zero_mul, Nat.cast_zero,
        zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hxp : vx1 k * (vx1 k) ^ (m - 1 - j) = (vx1 k) ^ (m - j) := by
      rw [← pow_succ', show m - 1 - j + 1 = m - j by omega]
    calc _ = (((m - j) * m.choose j : ℕ) : PolyRing k) *
          (v * ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k * (vx1 k) ^ (m - 1 - j)) *
            (vy1 k) ^ (j - b))) := by ring
      _ = _ := by rw [hxp]
  have hs2 : -(∑ j ∈ Finset.Ico b m,
      u * vy1 k * ((((m - j) * m.choose j : ℕ) : PolyRing k) *
        ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - 1 - j) * (vy1 k) ^ (j - b)))) =
      ∑ j ∈ Finset.Ico (b + 1) (m + 1),
        ((j * m.choose j : ℕ) : PolyRing k) *
          (v * ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => i + 1)
      (fun i hi => by rw [Finset.mem_Ico] at hi ⊢; omega)
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun j hj => ⟨j - 1, by rw [Finset.mem_Ico] at hj ⊢; omega,
        by rw [Finset.mem_Ico] at hj; omega⟩)
      (fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    have hch : (m - i) * m.choose i = (i + 1) * m.choose (i + 1) := by
      have h2 := Nat.choose_succ_right_eq m i; linarith
    rw [← hch, show m - i = (m - (i + 1)) + 1 by omega,
        show m - 1 - i = m - (i + 1) by omega,
        show i + 1 - b = (i - b) + 1 by omega,
        pow_succ v, pow_succ (-1), pow_succ u, pow_succ (vy1 k)]
    ring
  rw [sub_eq_add_neg (∑ j ∈ Finset.Ico b m, v * vx1 k * _) _, hs1, hs2]
  have hlt : b < m + 1 := by omega
  rw [Finset.sum_eq_sum_Ico_succ_bot hlt, Finset.sum_eq_sum_Ico_succ_bot hlt]
  have hsum0 : (∑ j ∈ Finset.Ico (b + 1) (m + 1),
      (((m - j) * m.choose j : ℕ) : PolyRing k) *
        (v * ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b)))) +
      (∑ j ∈ Finset.Ico (b + 1) (m + 1),
        ((j * m.choose j : ℕ) : PolyRing k) *
          (v * ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b)))) -
      (∑ j ∈ Finset.Ico (b + 1) (m + 1),
        (m : PolyRing k) * v * ((m.choose j : PolyRing k) *
          ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) * (vy1 k) ^ (j - b)))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hmj : (m - j) * m.choose j + j * m.choose j = m * m.choose j := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : j ≤ m)]
    have hmj' : (((m - j) * m.choose j : ℕ) : PolyRing k) + ((j * m.choose j : ℕ) : PolyRing k) =
        (m : PolyRing k) * (m.choose j : PolyRing k) := by
      rw [← Nat.cast_add, hmj, Nat.cast_mul]
    linear_combination (v * ((-1) ^ j * v ^ (m - j) * u ^ j * (vx1 k) ^ (m - j) *
      (vy1 k) ^ (j - b))) * hmj'
  have hbot_ch : b * m.choose b = a * m.choose (b - 1) := by
    rcases b with _ | b₀
    · omega
    · have h2 := Nat.choose_succ_right_eq m b₀
      rw [Nat.add_sub_cancel]
      have hmb0 : m - b₀ = a := by omega
      rw [hmb0] at h2
      linarith
  have hbot_cast : (((m - b) * m.choose b : ℕ) : PolyRing k) -
      (m : PolyRing k) * (m.choose b : PolyRing k) =
      -(a : PolyRing k) * (m.choose (b - 1) : PolyRing k) := by
    have hmb : (m - b) * m.choose b + b * m.choose b = m * m.choose b := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : b ≤ m)]
    have h1 : (((m - b) * m.choose b : ℕ) : PolyRing k) + ((b * m.choose b : ℕ) : PolyRing k) =
        (m : PolyRing k) * (m.choose b : PolyRing k) := by
      rw [← Nat.cast_add, hmb, Nat.cast_mul]
    have h2 : ((b * m.choose b : ℕ) : PolyRing k) =
        (a : PolyRing k) * (m.choose (b - 1) : PolyRing k) := by
      rw [hbot_ch, Nat.cast_mul]
    linear_combination h1 - h2
  have hbot : (((m - b) * m.choose b : ℕ) : PolyRing k) *
      (v * ((-1) ^ b * v ^ (m - b) * u ^ b * (vx1 k) ^ (m - b) * (vy1 k) ^ (b - b))) -
      (m : PolyRing k) * v * ((m.choose b : PolyRing k) *
        ((-1) ^ b * v ^ (m - b) * u ^ b * (vx1 k) ^ (m - b) * (vy1 k) ^ (b - b))) =
      -(a : PolyRing k) * (((m.choose (b - 1) : PolyRing k) *
        ((-1) ^ b * v ^ a * u ^ b)) * (vx1 k) ^ (a - 1)) := by
    have hmb1 : m - b = a - 1 := by omega
    rw [hmb1] at hbot_cast ⊢
    rw [Nat.sub_self, pow_zero, mul_one,
        show v ^ a = v * v ^ (a - 1) by rw [← pow_succ', show a - 1 + 1 = a by omega]]
    linear_combination (v * ((-1) ^ b * v ^ (a - 1) * u ^ b * (vx1 k) ^ (a - 1))) * hbot_cast
  linear_combination hsum0 + hbot

omit [CharZero k] in
lemma pderiv_x1_binomP (u v : PolyRing k) (hu : pderiv .x1 u = 0) (hv : pderiv .x1 v = 0)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (v * vx1 k - u * vy1 k) * pderiv .x1 (binomP k u v a b) -
      ((a + b - 1 : ℕ) : PolyRing k) * v * binomP k u v a b =
      -(a : PolyRing k) * binomP k u v (a + 1) b := by
  set m := a + b - 1
  set g := v * vx1 k - u * vy1 k
  have hsp := binom_split k u v ha hb
  have hdiff := congrArg (pderiv .x1) hsp
  have hdg : pderiv .x1 (g ^ m) = (m : PolyRing k) * v * g ^ (m - 1) := by
    have hg1 : pderiv .x1 g = v := by simp [g, hu, hv, pderiv_X]
    rw [deriv_pow_eq, hg1]; ring
  have hdx : pderiv .x1 ((vx1 k) ^ a) = (a : PolyRing k) * (vx1 k) ^ (a - 1) := by
    rw [deriv_pow_eq, pderiv_X_self, mul_one]
  have hdy : pderiv .x1 ((vy1 k) ^ b) = 0 := by rw [deriv_pow_eq k, show pderiv .x1 (vy1 k) = 0 by simp [pderiv_X], mul_zero]
  rw [map_add, leibniz_mul, leibniz_mul, hdg, hdx, hdy, mul_zero, add_zero] at hdiff
  have hgm : g * ((m : PolyRing k) * v * g ^ (m - 1)) = (m : PolyRing k) * v * g ^ m := by
    have : g * g ^ (m - 1) = g ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
    calc _ = (m : PolyRing k) * v * (g * g ^ (m - 1)) := by ring
      _ = _ := by rw [this]
  have hxa : vx1 k * (vx1 k) ^ (a - 1) = (vx1 k) ^ a := by
    rw [← pow_succ', show a - 1 + 1 = a by omega]
  have hmul : vx1 k * (g * pderiv .x1 (binomP k u v a b) - (m : PolyRing k) * v * binomP k u v a b +
      (a : PolyRing k) * binomP k u v (a + 1) b) * (vx1 k) ^ a = 0 := by
    have hq := pderiv_x1_binomQ k u v hu hv ha hb
    have hp := binomP_step_a k u v ha hb
    have h1 := congrArg (fun z => vx1 k * g * z) hdiff
    linear_combination -h1 + vx1 k * hgm + (m : PolyRing k) * v * vx1 k * hsp -
      (vy1 k) ^ b * hq + (a : PolyRing k) * (vx1 k) ^ a * hp -
      (a : PolyRing k) * g * binomP k u v a b * hxa
  have hx_ne : (vx1 k) ^ a ≠ 0 := pow_ne_zero a (vx1_ne_zero k)
  have hx1_ne : vx1 k ≠ 0 := vx1_ne_zero k
  have h0 := ((mul_eq_zero.mp hmul).resolve_right hx_ne)
  have h0' := (mul_eq_zero.mp h0).resolve_left hx1_ne
  linear_combination h0'

/-- The Koszul transition determinant `detD k a b` from `(x₁^a, y₁^b)` to `(Δ₁₂^m, Δ₁₃^m)`. -/
noncomputable def detD (a b : ℕ) : PolyRing k :=
  binomP k (vx2 k) (vy2 k) a b * binomQ k (vx3 k) (vy3 k) a b -
    binomQ k (vx2 k) (vy2 k) a b * binomP k (vx3 k) (vy3 k) a b

omit [CharZero k] in
lemma delta12_eq : delta12 k = vy2 k * vx1 k - vx2 k * vy1 k := by
  unfold delta12; ring

omit [CharZero k] in
lemma delta13_eq : delta13 k = vy3 k * vx1 k - vx3 k * vy1 k := by
  unfold delta13; ring

omit [CharZero k] in
lemma detD_one_one : detD k 1 1 = delta23 k := by
  simp [detD, binomP, binomQ, delta23]; ring

omit [CharZero k] in
lemma detD_mul_x1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vx1 k * detD k (a + 1) b =
      delta12 k * delta13 k * detD k a b -
        binomC k (vx2 k) (vy2 k) a b * (delta13 k) ^ (a + b) +
        binomC k (vx3 k) (vy3 k) a b * (delta12 k) ^ (a + b) := by
  have hp2 := binomP_step_a k (vx2 k) (vy2 k) ha hb
  have hq2 := binomQ_step_a k (vx2 k) (vy2 k) ha hb
  have hp3 := binomP_step_a k (vx3 k) (vy3 k) ha hb
  have hq3 := binomQ_step_a k (vx3 k) (vy3 k) ha hb
  have hs2 := binom_split k (vx2 k) (vy2 k) ha hb
  have hs3 := binom_split k (vx3 k) (vy3 k) ha hb
  rw [← delta12_eq k] at hp2 hq2 hs2
  rw [← delta13_eq k] at hp3 hq3 hs3
  have hm : a + b = (a + b - 1) + 1 := by omega
  unfold detD
  rw [hm, pow_succ (delta13 k), pow_succ (delta12 k), hs2, hs3]
  calc vx1 k * (binomP k (vx2 k) (vy2 k) (a + 1) b * binomQ k (vx3 k) (vy3 k) (a + 1) b -
          binomQ k (vx2 k) (vy2 k) (a + 1) b * binomP k (vx3 k) (vy3 k) (a + 1) b)
      = (binomP k (vx2 k) (vy2 k) (a + 1) b * vx1 k) * binomQ k (vx3 k) (vy3 k) (a + 1) b -
          binomQ k (vx2 k) (vy2 k) (a + 1) b * (binomP k (vx3 k) (vy3 k) (a + 1) b * vx1 k) := by
        ring
    _ = _ := by rw [hp2, hq2, hp3, hq3]; ring

omit [CharZero k] in
lemma pderiv_x1_detD {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    delta12 k * delta13 k * pderiv .x1 (detD k a b) -
      ((a + b - 1 : ℕ) : PolyRing k) * (vy2 k * delta13 k + vy3 k * delta12 k) * detD k a b =
      -(a : PolyRing k) * detD k (a + 1) b := by
  have dp2 := pderiv_x1_binomP k (vx2 k) (vy2 k) (by simp [pderiv_X]) (by simp [pderiv_X]) ha hb
  have dp3 := pderiv_x1_binomP k (vx3 k) (vy3 k) (by simp [pderiv_X]) (by simp [pderiv_X]) ha hb
  have dq2 := pderiv_x1_binomQ k (vx2 k) (vy2 k) (by simp [pderiv_X]) (by simp [pderiv_X]) ha hb
  have dq3 := pderiv_x1_binomQ k (vx3 k) (vy3 k) (by simp [pderiv_X]) (by simp [pderiv_X]) ha hb
  have hp2 := binomP_step_a k (vx2 k) (vy2 k) ha hb
  have hq2 := binomQ_step_a k (vx2 k) (vy2 k) ha hb
  have hp3 := binomP_step_a k (vx3 k) (vy3 k) ha hb
  have hq3 := binomQ_step_a k (vx3 k) (vy3 k) ha hb
  rw [← delta12_eq k] at dp2 dq2 hp2 hq2
  rw [← delta13_eq k] at dp3 dq3 hp3 hq3
  set P₂ := binomP k (vx2 k) (vy2 k) a b
  set Q₂ := binomQ k (vx2 k) (vy2 k) a b
  set P₃ := binomP k (vx3 k) (vy3 k) a b
  set Q₃ := binomQ k (vx3 k) (vy3 k) a b
  set P₂' := binomP k (vx2 k) (vy2 k) (a + 1) b
  set Q₂' := binomQ k (vx2 k) (vy2 k) (a + 1) b
  set P₃' := binomP k (vx3 k) (vy3 k) (a + 1) b
  set Q₃' := binomQ k (vx3 k) (vy3 k) (a + 1) b
  set c₂ := binomC k (vx2 k) (vy2 k) a b
  set c₃ := binomC k (vx3 k) (vy3 k) a b
  set g₁ := delta12 k
  set g₂ := delta13 k
  set m : PolyRing k := ((a + b - 1 : ℕ) : PolyRing k)
  have hdd : pderiv .x1 (detD k a b) =
      pderiv .x1 P₂ * Q₃ + P₂ * pderiv .x1 Q₃ - (pderiv .x1 Q₂ * P₃ + Q₂ * pderiv .x1 P₃) := by
    unfold detD; rw [map_sub, leibniz_mul, leibniz_mul]
  have hmul : vx1 k * ((g₁ * g₂ * pderiv .x1 (detD k a b) -
      m * (vy2 k * g₂ + vy3 k * g₁) * detD k a b) + (a : PolyRing k) * detD k (a + 1) b) = 0 := by
    have hdet : detD k a b = P₂ * Q₃ - Q₂ * P₃ := rfl
    have hdet' : detD k (a + 1) b = P₂' * Q₃' - Q₂' * P₃' := rfl
    rw [hdd, hdet, hdet']
    linear_combination
      vx1 k * g₂ * Q₃ * dp2 + g₁ * P₂ * dq3 - g₂ * P₃ * dq2 - vx1 k * g₁ * Q₂ * dp3 +
      (a : PolyRing k) * (vx1 k * P₂' * hq3 - vx1 k * P₃' * hq2 +
        c₃ * (vx1 k) ^ a * hp2 - c₂ * (vx1 k) ^ a * hp3)
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left (vx1_ne_zero k))

/-- Involution of `R` swapping `x_i ↔ y_i` to deduce the `y₁` identities by symmetry. -/
def swapVar : MatrixVar → MatrixVar
  | .x1 => .y1 | .x2 => .y2 | .x3 => .y3
  | .y1 => .x1 | .y2 => .x2 | .y3 => .x3

lemma swapVar_invol (v : MatrixVar) : swapVar (swapVar v) = v := by
  cases v <;> rfl

noncomputable def swapXY : PolyRing k →ₐ[k] PolyRing k :=
  MvPolynomial.rename swapVar

omit [CharZero k] in
lemma swapXY_invol (p : PolyRing k) : swapXY k (swapXY k p) = p := by
  simp [swapXY, MvPolynomial.rename_rename,
    show (swapVar ∘ swapVar : MatrixVar → MatrixVar) = id from funext swapVar_invol]

omit [CharZero k] in
lemma swapXY_delta12 : swapXY k (delta12 k) = -delta12 k := by
  simp [swapXY, delta12, swapVar]; ring

omit [CharZero k] in
lemma swapXY_delta13 : swapXY k (delta13 k) = -delta13 k := by
  simp [swapXY, delta13, swapVar]; ring

omit [CharZero k] in
lemma swapXY_binomP (u v : PolyRing k) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    swapXY k (binomP k u v a b) =
      (-1 : PolyRing k) ^ (a + b - 1) * binomQ k (swapXY k v) (swapXY k u) b a := by
  set m := a + b - 1
  have hm : b + a - 1 = m := by omega
  dsimp only [binomP, binomQ]
  simp only [hm, map_sum, map_smul, map_mul, map_pow, map_neg, map_one, Finset.mul_sum]
  have hx : swapXY k (vx1 k) = vy1 k := by simp [swapXY, swapVar]
  have hy : swapXY k (vy1 k) = vx1 k := by simp [swapXY, swapVar]
  simp only [hx, hy]
  refine Finset.sum_bij (fun j _ => m - j)
    (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
    (fun j₁ hj₁ j₂ hj₂ h => by rw [Finset.mem_range] at hj₁ hj₂; omega)
    (fun i hi => ⟨m - i, by rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Ico] at hi; omega⟩)
    (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [← smul_mul_assoc, mul_comm ((-1 : PolyRing k) ^ m), smul_mul_assoc]
  rw [Nat.choose_symm (by omega : j ≤ m),
      show m - (m - j) = j by omega,
      show m - j - a = b - 1 - j by omega]
  have hsign : (-1 : PolyRing k) ^ m * (-1 : PolyRing k) ^ (m - j) = (-1 : PolyRing k) ^ j := by
    have : m = (m - j) + j := (Nat.sub_add_cancel (by omega : j ≤ m)).symm
    conv_lhs => arg 1; rw [this]
    rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
    have h1 : (-1 : PolyRing k) ^ 2 = 1 := by ring
    rw [h1, one_pow, one_mul]
  simp only [Algebra.smul_def, map_natCast]
  calc (m.choose j : PolyRing k) *
        ((-1) ^ j * (swapXY k v) ^ (m - j) * (swapXY k u) ^ j * (vy1 k) ^ (b - 1 - j) * (vx1 k) ^ j)
      = (m.choose j : PolyRing k) *
        (((-1 : PolyRing k) ^ m * (-1 : PolyRing k) ^ (m - j)) *
          (swapXY k u) ^ j * (swapXY k v) ^ (m - j) * (vx1 k) ^ j * (vy1 k) ^ (b - 1 - j)) := by
        rw [hsign]; ring
    _ = _ := by ring

omit [CharZero k] in
lemma swapXY_binomQ (u v : PolyRing k) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    swapXY k (binomQ k u v a b) =
      (-1 : PolyRing k) ^ (a + b - 1) * binomP k (swapXY k v) (swapXY k u) b a := by
  apply_fun swapXY k using (Function.LeftInverse.injective (swapXY_invol k))
  rw [swapXY_invol, map_mul, map_pow, map_neg, map_one,
      swapXY_binomP k (swapXY k v) (swapXY k u) hb ha, swapXY_invol, swapXY_invol,
      show b + a - 1 = a + b - 1 by omega, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  have h1 : (-1 : PolyRing k) ^ 2 = 1 := by ring
  rw [h1, one_pow, one_mul]

omit [CharZero k] in
lemma swapXY_detD {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    swapXY k (detD k a b) = -detD k b a := by
  unfold detD
  rw [map_sub, map_mul, map_mul,
      swapXY_binomP k (vx2 k) (vy2 k) ha hb, swapXY_binomQ k (vx3 k) (vy3 k) ha hb,
      swapXY_binomQ k (vx2 k) (vy2 k) ha hb, swapXY_binomP k (vx3 k) (vy3 k) ha hb]
  have hs : ∀ p q r s : PolyRing k,
      ((-1 : PolyRing k) ^ (a + b - 1) * p) * ((-1 : PolyRing k) ^ (a + b - 1) * q) -
        ((-1 : PolyRing k) ^ (a + b - 1) * r) * ((-1 : PolyRing k) ^ (a + b - 1) * s) =
      ((-1 : PolyRing k) ^ (2 * (a + b - 1))) * (p * q - r * s) := by
    intro p q r s; rw [two_mul, pow_add]; ring
  rw [hs, pow_mul]
  have h1 : (-1 : PolyRing k) ^ 2 = 1 := by ring
  rw [h1, one_pow, one_mul]
  have hx2 : swapXY k (vx2 k) = vy2 k := by simp [swapXY, swapVar]
  have hy2 : swapXY k (vy2 k) = vx2 k := by simp [swapXY, swapVar]
  have hx3 : swapXY k (vx3 k) = vy3 k := by simp [swapXY, swapVar]
  have hy3 : swapXY k (vy3 k) = vx3 k := by simp [swapXY, swapVar]
  rw [hx2, hy2, hx3, hy3]; ring

omit [CharZero k] in
lemma pderiv_y1_swapXY (p : PolyRing k) :
    swapXY k (pderiv .x1 p) = pderiv .y1 (swapXY k p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [swapXY]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [leibniz_mul, map_mul, leibniz_mul, map_add, map_mul, map_mul, hp]
    congr 2
    cases v <;> simp [swapXY, swapVar, pderiv_X]

omit [CharZero k] in
lemma detD_mul_y1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ s₁ s₂ : PolyRing k,
      vy1 k * detD k a (b + 1) =
        delta12 k * delta13 k * detD k a b +
          s₁ * (delta13 k) ^ (a + b) + s₂ * (delta12 k) ^ (a + b) := by
  have h := congrArg (swapXY k) (detD_mul_x1 k hb ha)
  simp only [map_mul, map_sub, map_add, map_pow, swapXY_delta12, swapXY_delta13,
    swapXY_detD k (by omega : 1 ≤ b + 1) ha, swapXY_detD k hb ha,
    show swapXY k (vx1 k) = vy1 k by simp [swapXY, swapVar],
    show b + a = a + b by omega] at h
  refine ⟨(-1 : PolyRing k) ^ (a + b) * swapXY k (binomC k (vx2 k) (vy2 k) b a),
          -((-1 : PolyRing k) ^ (a + b) * swapXY k (binomC k (vx3 k) (vy3 k) b a)), ?_⟩
  have hn1 : (-delta13 k) ^ (a + b) = (-1 : PolyRing k) ^ (a + b) * (delta13 k) ^ (a + b) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hn2 : (-delta12 k) ^ (a + b) = (-1 : PolyRing k) ^ (a + b) * (delta12 k) ^ (a + b) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hn1, hn2] at h
  linear_combination -h

omit [CharZero k] in
lemma pderiv_y1_detD {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    delta12 k * delta13 k * pderiv .y1 (detD k a b) +
      ((a + b - 1 : ℕ) : PolyRing k) * (vx2 k * delta13 k + vx3 k * delta12 k) * detD k a b =
      -(b : PolyRing k) * detD k a (b + 1) := by
  have h := congrArg (swapXY k) (pderiv_x1_detD k hb ha)
  simp only [map_sub, map_add, map_mul, map_neg, map_natCast,
    swapXY_delta12, swapXY_delta13, pderiv_y1_swapXY,
    swapXY_detD k hb ha, swapXY_detD k (by omega : 1 ≤ b + 1) ha,
    show swapXY k (vy2 k) = vx2 k by simp [swapXY, swapVar],
    show swapXY k (vy3 k) = vx3 k by simp [swapXY, swapVar],
    show b + a - 1 = a + b - 1 by omega] at h
  linear_combination -h

omit [CharZero k] in
lemma frac3_detD_reduce (r : PolyRing k) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∀ t : ℕ,
      frac3 (delta12 k) (delta13 k) (delta23 k)
        (detD k (a + t) (b + t) * ((vx1 k) ^ t * (vy1 k) ^ t * (delta23 k) ^ t * r))
        (a + t + (b + t) - 1) (a + t + (b + t) - 1) (c + t) =
      frac3 (delta12 k) (delta13 k) (delta23 k) (detD k a b * r) (a + b - 1) (a + b - 1) c := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    set A := a + t
    set B := b + t
    set C := c + t
    have hA : 1 ≤ A := by omega
    have hB : 1 ≤ B := by omega
    have hC : 1 ≤ C := by omega
    -- Step 1: cancel delta23
    have hc_eq : c + (t + 1) = (C) + 1 := by omega
    have hm_eq : a + (t + 1) + (b + (t + 1)) - 1 = (A + B) + 1 := by omega
    have ha_eq : a + (t + 1) = A + 1 := by omega
    have hb_eq : b + (t + 1) = B + 1 := by omega
    rw [hm_eq, ha_eq, hb_eq, hc_eq]
    have hpull_d : detD k (A + 1) (B + 1) *
        ((vx1 k) ^ (t + 1) * (vy1 k) ^ (t + 1) * (delta23 k) ^ (t + 1) * r) =
        (delta23 k) ^ 1 * ((vy1 k * detD k (A + 1) (B + 1)) *
          (vx1 k * ((vx1 k) ^ t * (vy1 k) ^ t * (delta23 k) ^ t * r))) := by
      simp [pow_succ]; ring
    rw [hpull_d, frac3_cancel_c]
    -- Step 2: apply detD_mul_y1 at (A + 1, B)
    obtain ⟨s₁, s₂, hy⟩ := detD_mul_y1 k (by omega : 1 ≤ A + 1) hB
    rw [show A + 1 + B = A + B + 1 by omega] at hy
    set R₀ := (vx1 k) ^ t * (vy1 k) ^ t * (delta23 k) ^ t * r
    rw [hy, add_mul, add_mul, frac3_add, frac3_add]
    have hkill1 : frac3 (delta12 k) (delta13 k) (delta23 k)
        (s₁ * (delta13 k) ^ (A + B + 1) * (vx1 k * R₀)) (A + B + 1) (A + B + 1) C = 0 := by
      have hmul1 : s₁ * (delta13 k) ^ (A + B + 1) * (vx1 k * R₀) =
          (delta13 k) ^ (A + B + 1) * (s₁ * vx1 k * R₀) := by ring
      have hc1 := frac3_cancel_b (delta12 k) (delta13 k) (delta23 k)
        (s₁ * vx1 k * R₀) (A + B + 1) 0 C (A + B + 1)
      rw [zero_add] at hc1
      rw [hmul1, hc1, frac3_zero_of_b_zero]
    have hkill2 : frac3 (delta12 k) (delta13 k) (delta23 k)
        (s₂ * (delta12 k) ^ (A + B + 1) * (vx1 k * R₀)) (A + B + 1) (A + B + 1) C = 0 := by
      rw [show s₂ * (delta12 k) ^ (A + B + 1) * (vx1 k * R₀) =
            (delta12 k) ^ (A + B + 1) * (s₂ * vx1 k * R₀) by ring]
      have := frac3_cancel_a (delta12 k) (delta13 k) (delta23 k)
        (s₂ * vx1 k * R₀) 0 (A + B + 1) C (A + B + 1)
      rw [zero_add] at this
      rw [this, frac3_zero_of_a_zero]
    rw [hkill1, hkill2, add_zero, add_zero]
    have hcanc1 : frac3 (delta12 k) (delta13 k) (delta23 k)
        (delta12 k * delta13 k * detD k (A + 1) B * (vx1 k * R₀)) (A + B + 1) (A + B + 1) C =
        frac3 (delta12 k) (delta13 k) (delta23 k)
          ((vx1 k * detD k (A + 1) B) * R₀) (A + B) (A + B) C := by
      rw [show delta12 k * delta13 k * detD k (A + 1) B * (vx1 k * R₀) =
            (delta12 k) ^ 1 * ((delta13 k) ^ 1 * ((vx1 k * detD k (A + 1) B) * R₀)) by ring,
          frac3_cancel_a, frac3_cancel_b]
    rw [hcanc1]
    -- Step 3: apply detD_mul_x1 at (A, B)
    rw [detD_mul_x1 k hA hB, sub_eq_add_neg, add_mul, add_mul, frac3_add, frac3_add]
    have hkill3 : frac3 (delta12 k) (delta13 k) (delta23 k)
        (-(binomC k (vx2 k) (vy2 k) A B * (delta13 k) ^ (A + B)) * R₀) (A + B) (A + B) C = 0 := by
      rw [show -(binomC k (vx2 k) (vy2 k) A B * (delta13 k) ^ (A + B)) * R₀ =
            (delta13 k) ^ (A + B) * (-binomC k (vx2 k) (vy2 k) A B * R₀) by ring]
      have := frac3_cancel_b (delta12 k) (delta13 k) (delta23 k)
        (-binomC k (vx2 k) (vy2 k) A B * R₀) (A + B) 0 C (A + B)
      rw [zero_add] at this
      rw [this, frac3_zero_of_b_zero]
    have hkill4 : frac3 (delta12 k) (delta13 k) (delta23 k)
        (binomC k (vx3 k) (vy3 k) A B * (delta12 k) ^ (A + B) * R₀) (A + B) (A + B) C = 0 := by
      rw [show binomC k (vx3 k) (vy3 k) A B * (delta12 k) ^ (A + B) * R₀ =
            (delta12 k) ^ (A + B) * (binomC k (vx3 k) (vy3 k) A B * R₀) by ring]
      have := frac3_cancel_a (delta12 k) (delta13 k) (delta23 k)
        (binomC k (vx3 k) (vy3 k) A B * R₀) 0 (A + B) C (A + B)
      rw [zero_add] at this
      rw [this, frac3_zero_of_a_zero]
    rw [hkill3, hkill4, add_zero, add_zero]
    have hcanc2 : frac3 (delta12 k) (delta13 k) (delta23 k)
        (delta12 k * delta13 k * detD k A B * R₀) (A + B) (A + B) C =
        frac3 (delta12 k) (delta13 k) (delta23 k)
          (detD k A B * R₀) (A + B - 1) (A + B - 1) C := by
      have hab1 : A + B = (A + B - 1) + 1 := by omega
      have hmul2 : delta12 k * delta13 k * detD k A B * R₀ =
          (delta12 k) ^ 1 * ((delta13 k) ^ 1 * (detD k A B * R₀)) := by ring
      have hc2 := frac3_cancel_a (delta12 k) (delta13 k) (delta23 k)
        ((delta13 k) ^ 1 * (detD k A B * R₀)) (A + B - 1) (A + B) C 1
      have hc3 := frac3_cancel_b (delta12 k) (delta13 k) (delta23 k)
        (detD k A B * R₀) (A + B - 1) (A + B - 1) C 1
      rw [← hab1] at hc2 hc3
      rw [hmul2, hc2, hc3]
    rw [hcanc2]
    exact ih

omit [CharZero k] in
lemma idealJ_reord :
    Ideal.span ({delta12 k, delta13 k, delta23 k} : Set (PolyRing k)) = idealJ k := by
  unfold idealJ
  congr 1
  ext x; simp; tauto

omit [CharZero k] in
lemma idealJ_reord_le_idealI :
    Ideal.span ({delta12 k, delta13 k, delta23 k} : Set (PolyRing k)) ≤ idealI k := by
  rw [idealJ_reord]; exact idealJ_le_idealI k

omit [CharZero k] in
/-- Exact formula for the induced Cech cohomology map `H^3_I(R) → H^3_J(R)`. -/
lemma inducedCech_formula
    (P : InjectiveResolution (ModuleCat.of (PolyRing k) (PolyRing k)))
    (r : PolyRing k) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    inducedCechMap P (idealJ_reord_le_idealI k)
      (frac3 (vx1 k) (vy1 k) (delta23 k) r a b c) =
    frac3 (delta12 k) (delta13 k) (delta23 k) (detD k a b * r) (a + b - 1) (a + b - 1) c := by
  obtain ⟨t, ht⟩ := inducedCechMap_block P (idealJ_reord_le_idealI k)
    (binomP k (vx2 k) (vy2 k)) (binomQ k (vx2 k) (vy2 k))
    (binomP k (vx3 k) (vy3 k)) (binomQ k (vx3 k) (vy3 k))
    (fun a' b' ha' hb' => by rw [delta12_eq]; exact binom_split k (vx2 k) (vy2 k) ha' hb')
    (fun a' b' ha' hb' => by rw [delta13_eq]; exact binom_split k (vx3 k) (vy3 k) ha' hb')
    rfl r ha hb
  rw [ht]
  exact frac3_detD_reduce k r ha hb hc t

omit [CharZero k] in
/-- Action of a `k`-derivation on a localized module `Loc f (PolyRing k)` via the quotient rule. -/
lemma deriv_frac_wd (D : Derivation k (PolyRing k) (PolyRing k)) (f r₁ r₂ : PolyRing k)
    (n₁ n₂ : ℕ) (h : locMk f r₁ n₁ = locMk f r₂ n₂) :
    locMk f (f * D r₁ - (n₁ : PolyRing k) * D f * r₁) (n₁ + 1) =
      locMk f (f * D r₂ - (n₂ : PolyRing k) * D f * r₂) (n₂ + 1) := by
  rw [locMk_eq_iff] at h ⊢
  rcases h with ⟨t, ht⟩
  simp only [smul_eq_mul] at ht ⊢
  have hd := congrArg D ht
  rw [leibniz_mul, leibniz_mul, deriv_pow_eq k D f (t + n₂), deriv_pow_eq k D f (t + n₁)] at hd
  refine ⟨t + 1, ?_⟩
  have hfd := congrArg (fun z => f ^ 2 * z) hd
  have q1 : f ^ 2 * ((t + n₂ : ℕ) : PolyRing k) * f ^ (t + n₂ - 1) * D f * r₁ =
      ((t : PolyRing k) + (n₂ : PolyRing k)) * f * f ^ (t + n₂) * D f * r₁ := by
    rcases htn : t + n₂ with _ | d
    · have : t = 0 ∧ n₂ = 0 := by omega
      rcases this with ⟨rfl, rfl⟩; simp
    · have hcast : ((d + 1 : ℕ) : PolyRing k) = (t : PolyRing k) + (n₂ : PolyRing k) :=
        (congrArg Nat.cast htn.symm).trans (Nat.cast_add t n₂)
      rw [Nat.add_sub_cancel, pow_succ f d, hcast]; ring
  have q2 : f ^ 2 * ((t + n₁ : ℕ) : PolyRing k) * f ^ (t + n₁ - 1) * D f * r₂ =
      ((t : PolyRing k) + (n₁ : PolyRing k)) * f * f ^ (t + n₁) * D f * r₂ := by
    rcases htn : t + n₁ with _ | d
    · have : t = 0 ∧ n₁ = 0 := by omega
      rcases this with ⟨rfl, rfl⟩; simp
    · have hcast : ((d + 1 : ℕ) : PolyRing k) = (t : PolyRing k) + (n₁ : PolyRing k) :=
        (congrArg Nat.cast htn.symm).trans (Nat.cast_add t n₁)
      rw [Nat.add_sub_cancel, pow_succ f d, hcast]; ring
  have e1 : f ^ (t + 1 + (n₂ + 1)) = f * f ^ (t + n₂) * f := by
    rw [show t + 1 + (n₂ + 1) = (t + n₂) + 2 by omega, pow_add]; ring
  have e2 : f ^ (t + 1 + (n₁ + 1)) = f * f ^ (t + n₁) * f := by
    rw [show t + 1 + (n₁ + 1) = (t + n₁) + 2 by omega, pow_add]; ring
  rw [e1, e2]
  linear_combination f * (hfd - q1 + q2) -
    ((t : PolyRing k) + (n₁ : PolyRing k) + (n₂ : PolyRing k)) * f ^ 2 * D f * ht

omit [CharZero k] in
noncomputable def locDerivFun (D : Derivation k (PolyRing k) (PolyRing k)) (f : PolyRing k)
    (z : Loc f (PolyRing k)) : Loc f (PolyRing k) :=
  let r := Classical.choose (locMk_surj f z)
  let n := Classical.choose (Classical.choose_spec (locMk_surj f z))
  locMk f (f * D r - (n : PolyRing k) * D f * r) (n + 1)

omit [CharZero k] in
lemma locDerivFun_mk (D : Derivation k (PolyRing k) (PolyRing k)) (f r : PolyRing k) (n : ℕ) :
    locDerivFun k D f (locMk f r n) = locMk f (f * D r - (n : PolyRing k) * D f * r) (n + 1) :=
  deriv_frac_wd k D f _ r _ n
    (Classical.choose_spec (Classical.choose_spec (locMk_surj f (locMk f r n)))).symm

omit [CharZero k] in
lemma locDerivFun_add (D : Derivation k (PolyRing k) (PolyRing k)) (f : PolyRing k)
    (z₁ z₂ : Loc f (PolyRing k)) :
    locDerivFun k D f (z₁ + z₂) = locDerivFun k D f z₁ + locDerivFun k D f z₂ := by
  obtain ⟨r₁, n₁, rfl⟩ := locMk_surj f z₁
  obtain ⟨r₂, n₂, rfl⟩ := locMk_surj f z₂
  rw [locMk_add, locDerivFun_mk, locDerivFun_mk, locDerivFun_mk, locMk_add, locMk_eq_iff]
  refine ⟨0, ?_⟩
  simp only [smul_eq_mul, zero_add, map_add, leibniz_mul, Nat.cast_add]
  calc f ^ (n₁ + 1 + (n₂ + 1)) *
        (f * (D (f ^ n₂) * r₁ + f ^ n₂ * D r₁ + (D (f ^ n₁) * r₂ + f ^ n₁ * D r₂)) -
          ((n₁ : PolyRing k) + (n₂ : PolyRing k)) * D f * (f ^ n₂ * r₁ + f ^ n₁ * r₂))
      = f ^ (n₁ + 1 + (n₂ + 1)) *
        ((f * D (f ^ n₂)) * r₁ + f * f ^ n₂ * D r₁ + (f * D (f ^ n₁)) * r₂ + f * f ^ n₁ * D r₂ -
          ((n₁ : PolyRing k) + (n₂ : PolyRing k)) * D f * (f ^ n₂ * r₁ + f ^ n₁ * r₂)) := by ring
    _ = _ := by
        rw [mul_deriv_pow k D f n₂, mul_deriv_pow k D f n₁]
        simp only [pow_add, pow_one]; ring

omit [CharZero k] in
lemma locDerivFun_locDvd (D : Derivation k (PolyRing k) (PolyRing k)) {f g c : PolyRing k}
    (h : g = f * c) (z : Loc f (PolyRing k)) :
    locDerivFun k D g (locDvd ⟨c, h⟩ z) = locDvd ⟨c, h⟩ (locDerivFun k D f z) := by
  obtain ⟨r, n, rfl⟩ := locMk_surj f z
  rw [locDvd_mk h, locDerivFun_mk, locDerivFun_mk, locDvd_mk h, locMk_eq_iff]
  refine ⟨0, ?_⟩
  have hdg : D g = D f * c + f * D c := by rw [h, leibniz_mul]
  simp only [smul_eq_mul, zero_add, leibniz_mul, hdg]
  rw [h]
  calc (f * c) ^ (n + 1) * (f * c * (D (c ^ n) * r + c ^ n * D r) -
        (n : PolyRing k) * (D f * c + f * D c) * (c ^ n * r))
      = (f * c) ^ (n + 1) * (f * (c * D (c ^ n)) * r + f * c * c ^ n * D r -
        (n : PolyRing k) * (D f * c + f * D c) * (c ^ n * r)) := by ring
    _ = _ := by
        rw [mul_deriv_pow k D c n]
        simp only [mul_pow, pow_succ]; ring

/-- Quotient-rule action of a `k`-derivation `D` on `CechH3 g₁ g₂ g₃`. -/
noncomputable def cechDeriv (D : Derivation k (PolyRing k) (PolyRing k))
    (g₁ g₂ g₃ : PolyRing k) (q : CechH3 g₁ g₂ g₃) : CechH3 g₁ g₂ g₃ :=
  Quotient.liftOn' q
    (fun z => Submodule.Quotient.mk (locDerivFun k D (g₁ * g₂ * g₃) z))
    (fun z₁ z₂ h => by
      have h' : z₁ - z₂ ∈ LinearMap.range (cechD2 g₁ g₂ g₃ (PolyRing k)) := by
        have hrel : -z₁ + z₂ ∈ LinearMap.range (cechD2 g₁ g₂ g₃ (PolyRing k)) :=
          QuotientAddGroup.leftRel_apply.mp h
        simpa [sub_eq_add_neg, add_comm] using Submodule.neg_mem _ hrel
      have hsub : locDerivFun k D (g₁ * g₂ * g₃) z₁ - locDerivFun k D (g₁ * g₂ * g₃) z₂ =
          locDerivFun k D (g₁ * g₂ * g₃) (z₁ - z₂) :=
        (eq_sub_of_add_eq' (by rw [← locDerivFun_add, add_sub_cancel])).symm
      refine (Submodule.Quotient.eq _).mpr ?_
      rw [hsub]
      rcases h' with ⟨⟨v₁, v₂, v₃⟩, hv⟩
      rw [← hv]
      refine ⟨(locDerivFun k D (g₂ * g₃) v₁, locDerivFun k D (g₁ * g₃) v₂,
               locDerivFun k D (g₁ * g₂) v₃), ?_⟩
      have hneg : ∀ w, locDerivFun k D (g₁ * g₂ * g₃) (-w) = -locDerivFun k D (g₁ * g₂ * g₃) w := by
        intro w
        apply eq_neg_of_add_eq_zero_left
        rw [← locDerivFun_add, neg_add_cancel]
        have h00 : (0 : Loc (g₁ * g₂ * g₃) (PolyRing k)) = locMk (g₁ * g₂ * g₃) 0 0 := by
          simp [locMk]
        rw [h00, locDerivFun_mk]; simp [locMk]
      simp only [cechD2, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg,
        locDerivFun_add, hneg,
        locDerivFun_locDvd k D (by ring : g₁ * g₂ * g₃ = g₂ * g₃ * g₁),
        locDerivFun_locDvd k D (by ring : g₁ * g₂ * g₃ = g₁ * g₃ * g₂),
        locDerivFun_locDvd k D (rfl : g₁ * g₂ * g₃ = g₁ * g₂ * g₃)])

lemma cechDeriv_add (D : Derivation k (PolyRing k) (PolyRing k)) (g₁ g₂ g₃ : PolyRing k)
    (q₁ q₂ : CechH3 g₁ g₂ g₃) :
    cechDeriv k D g₁ g₂ g₃ (q₁ + q₂) =
      cechDeriv k D g₁ g₂ g₃ q₁ + cechDeriv k D g₁ g₂ g₃ q₂ := by
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  change Submodule.Quotient.mk (locDerivFun k D _ (z₁ + z₂)) = _
  rw [locDerivFun_add, Submodule.Quotient.mk_add]; rfl

lemma cechDeriv_frac3 (D : Derivation k (PolyRing k) (PolyRing k)) (g₁ g₂ g₃ r : PolyRing k)
    (a b c : ℕ) :
    cechDeriv k D g₁ g₂ g₃ (frac3 g₁ g₂ g₃ r a b c) =
      frac3 g₁ g₂ g₃
        (g₁ * g₂ * g₃ * D r -
          ((a : PolyRing k) * D g₁ * g₂ * g₃ + (b : PolyRing k) * g₁ * D g₂ * g₃ +
            (c : PolyRing k) * g₁ * g₂ * D g₃) * r)
        (a + 1) (b + 1) (c + 1) := by
  set n := max a (max b c)
  have ha : a ≤ n := le_max_left _ _
  have hb : b ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : c ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : frac3 g₁ g₂ g₃ r a b c =
      Submodule.Quotient.mk
        (locMk (g₁ * g₂ * g₃) (g₁ ^ (n - a) * g₂ ^ (n - b) * g₃ ^ (n - c) * r) n) := rfl
  rw [h1]
  change Submodule.Quotient.mk (locDerivFun k D _ (locMk _ _ n)) = _
  rw [locDerivFun_mk]
  change cechClass g₁ g₂ g₃ _ (n + 1) = _
  rw [frac3_eq_cechClass g₁ g₂ g₃ _ (by omega : a + 1 ≤ n + 1) (by omega) (by omega)]
  congr 1
  simp only [Nat.add_sub_add_right]
  have hcast : ∀ {p q : ℕ}, p ≤ q → ((q - p : ℕ) : PolyRing k) = (q : PolyRing k) - (p : PolyRing k) :=
    fun h => Nat.cast_sub h
  simp only [leibniz_mul]
  calc (g₁ * g₂ * g₃) *
        (((D (g₁ ^ (n - a)) * g₂ ^ (n - b) + g₁ ^ (n - a) * D (g₂ ^ (n - b))) * g₃ ^ (n - c) +
          g₁ ^ (n - a) * g₂ ^ (n - b) * D (g₃ ^ (n - c))) * r +
          g₁ ^ (n - a) * g₂ ^ (n - b) * g₃ ^ (n - c) * D r) -
        (n : PolyRing k) * ((D g₁ * g₂ + g₁ * D g₂) * g₃ + g₁ * g₂ * D g₃) *
          (g₁ ^ (n - a) * g₂ ^ (n - b) * g₃ ^ (n - c) * r)
      = (g₁ * D (g₁ ^ (n - a))) * g₂ ^ (n - b) * g₃ ^ (n - c) * g₂ * g₃ * r +
        g₁ ^ (n - a) * (g₂ * D (g₂ ^ (n - b))) * g₃ ^ (n - c) * g₁ * g₃ * r +
        g₁ ^ (n - a) * g₂ ^ (n - b) * (g₃ * D (g₃ ^ (n - c))) * g₁ * g₂ * r +
        g₁ ^ (n - a) * g₂ ^ (n - b) * g₃ ^ (n - c) * (g₁ * g₂ * g₃ * D r) -
        (n : PolyRing k) * ((D g₁ * g₂ + g₁ * D g₂) * g₃ + g₁ * g₂ * D g₃) *
          (g₁ ^ (n - a) * g₂ ^ (n - b) * g₃ ^ (n - c) * r) := by ring
    _ = _ := by
        rw [mul_deriv_pow k D g₁ (n - a), mul_deriv_pow k D g₂ (n - b), mul_deriv_pow k D g₃ (n - c),
            hcast ha, hcast hb, hcast hc]
        ring

lemma range_closed_pderiv_x1
    (P : InjectiveResolution (ModuleCat.of (PolyRing k) (PolyRing k)))
    {q : CechH3 (delta12 k) (delta13 k) (delta23 k)}
    (hq : q ∈ LinearMap.range (inducedCechMap P (idealJ_reord_le_idealI k))) :
    cechDeriv k (pderiv .x1) (delta12 k) (delta13 k) (delta23 k) q ∈
      LinearMap.range (inducedCechMap P (idealJ_reord_le_idealI k)) := by
  set Φ := inducedCechMap P (idealJ_reord_le_idealI k)
  rcases hq with ⟨ξ, rfl⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨r, n, rfl⟩ := locMk_surj _ z
  rcases n with _ | n
  · have hz0 : (Submodule.Quotient.mk (locMk (vx1 k * vy1 k * delta23 k) r 0) :
        CechH3 (vx1 k) (vy1 k) (delta23 k)) = 0 := by
      simpa [frac3, cechClass] using frac3_zero_of_a_zero (vx1 k) (vy1 k) (delta23 k) r 0 0
    rw [hz0, map_zero]
    have : cechDeriv k (pderiv .x1) (delta12 k) (delta13 k) (delta23 k) 0 = 0 := by
      simpa using cechDeriv_add k (pderiv .x1) (delta12 k) (delta13 k) (delta23 k) 0 0
    rw [this]; exact Submodule.zero_mem _
  · set a := n + 1
    have ha : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le n)
    have hfr : (Submodule.Quotient.mk (locMk (vx1 k * vy1 k * delta23 k) r a) :
        CechH3 (vx1 k) (vy1 k) (delta23 k)) = frac3 (vx1 k) (vy1 k) (delta23 k) r a a a := by
      dsimp [frac3, cechClass]; simp
    rw [hfr, inducedCech_formula k P r ha ha ha, cechDeriv_frac3]
    have hd1 : pderiv .x1 (delta12 k) = vy2 k := by simp [delta12, pderiv_X]
    have hd2 : pderiv .x1 (delta13 k) = vy3 k := by simp [delta13, pderiv_X]
    have hd3 : pderiv .x1 (delta23 k) = 0 := by simp [delta23, pderiv_X]
    rw [hd1, hd2, hd3, leibniz_mul]
    set m := a + a - 1
    have hnum : delta12 k * delta13 k * delta23 k *
          (pderiv .x1 (detD k a a) * r + detD k a a * pderiv .x1 r) -
        ((m : PolyRing k) * vy2 k * delta13 k * delta23 k +
          (m : PolyRing k) * delta12 k * vy3 k * delta23 k +
          (a : PolyRing k) * delta12 k * delta13 k * 0) * (detD k a a * r) =
        (delta23 k) ^ 1 * (((delta12 k * delta13 k * pderiv .x1 (detD k a a) -
            (m : PolyRing k) * (vy2 k * delta13 k + vy3 k * delta12 k) * detD k a a) * r) +
          (delta12 k) ^ 1 * ((delta13 k) ^ 1 * (detD k a a * pderiv .x1 r))) := by ring
    rw [hnum, pderiv_x1_detD k ha ha, frac3_cancel_c, frac3_add, frac3_cancel_a, frac3_cancel_b]
    refine ⟨frac3 (vx1 k) (vy1 k) (delta23 k) (-(a : PolyRing k) * r) (a + 1) a a +
            frac3 (vx1 k) (vy1 k) (delta23 k) (pderiv .x1 r) a a a, ?_⟩
    rw [map_add, inducedCech_formula k P _ (by omega) ha ha,
        inducedCech_formula k P _ ha ha ha]
    have hm1 : a + 1 + a - 1 = m + 1 := by omega
    rw [hm1, show detD k (a + 1) a * (-(a : PolyRing k) * r) =
      -(a : PolyRing k) * detD k (a + 1) a * r by ring]

lemma range_closed_pderiv_y1
    (P : InjectiveResolution (ModuleCat.of (PolyRing k) (PolyRing k)))
    {q : CechH3 (delta12 k) (delta13 k) (delta23 k)}
    (hq : q ∈ LinearMap.range (inducedCechMap P (idealJ_reord_le_idealI k))) :
    cechDeriv k (pderiv .y1) (delta12 k) (delta13 k) (delta23 k) q ∈
      LinearMap.range (inducedCechMap P (idealJ_reord_le_idealI k)) := by
  set Φ := inducedCechMap P (idealJ_reord_le_idealI k)
  rcases hq with ⟨ξ, rfl⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨r, n, rfl⟩ := locMk_surj _ z
  rcases n with _ | n
  · have hz0 : (Submodule.Quotient.mk (locMk (vx1 k * vy1 k * delta23 k) r 0) :
        CechH3 (vx1 k) (vy1 k) (delta23 k)) = 0 := by
      simpa [frac3, cechClass] using frac3_zero_of_a_zero (vx1 k) (vy1 k) (delta23 k) r 0 0
    rw [hz0, map_zero]
    have : cechDeriv k (pderiv .y1) (delta12 k) (delta13 k) (delta23 k) 0 = 0 := by
      simpa using cechDeriv_add k (pderiv .y1) (delta12 k) (delta13 k) (delta23 k) 0 0
    rw [this]; exact Submodule.zero_mem _
  · set a := n + 1
    have ha : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le n)
    have hfr : (Submodule.Quotient.mk (locMk (vx1 k * vy1 k * delta23 k) r a) :
        CechH3 (vx1 k) (vy1 k) (delta23 k)) = frac3 (vx1 k) (vy1 k) (delta23 k) r a a a := by
      dsimp [frac3, cechClass]; simp
    rw [hfr, inducedCech_formula k P r ha ha ha, cechDeriv_frac3]
    have hd1 : pderiv .y1 (delta12 k) = -vx2 k := by simp [delta12, pderiv_X]
    have hd2 : pderiv .y1 (delta13 k) = -vx3 k := by simp [delta13, pderiv_X]
    have hd3 : pderiv .y1 (delta23 k) = 0 := by simp [delta23, pderiv_X]
    rw [hd1, hd2, hd3, leibniz_mul]
    set m := a + a - 1
    have hnum : delta12 k * delta13 k * delta23 k *
          (pderiv .y1 (detD k a a) * r + detD k a a * pderiv .y1 r) -
        ((m : PolyRing k) * (-vx2 k) * delta13 k * delta23 k +
          (m : PolyRing k) * delta12 k * (-vx3 k) * delta23 k +
          (a : PolyRing k) * delta12 k * delta13 k * 0) * (detD k a a * r) =
        (delta23 k) ^ 1 * (((delta12 k * delta13 k * pderiv .y1 (detD k a a) +
            (m : PolyRing k) * (vx2 k * delta13 k + vx3 k * delta12 k) * detD k a a) * r) +
          (delta12 k) ^ 1 * ((delta13 k) ^ 1 * (detD k a a * pderiv .y1 r))) := by ring
    rw [hnum, pderiv_y1_detD k ha ha, frac3_cancel_c, frac3_add, frac3_cancel_a, frac3_cancel_b]
    refine ⟨frac3 (vx1 k) (vy1 k) (delta23 k) (-(a : PolyRing k) * r) a (a + 1) a +
            frac3 (vx1 k) (vy1 k) (delta23 k) (pderiv .y1 r) a a a, ?_⟩
    rw [map_add, inducedCech_formula k P _ ha (by omega) ha,
        inducedCech_formula k P _ ha ha ha]
    have hm1 : a + (a + 1) - 1 = m + 1 := by omega
    rw [hm1, show detD k a (a + 1) * (-(a : PolyRing k) * r) =
      -(a : PolyRing k) * detD k a (a + 1) * r by ring]

lemma inducedCech_surjective
    (P : InjectiveResolution (ModuleCat.of (PolyRing k) (PolyRing k))) :
    Function.Surjective (inducedCechMap P (idealJ_reord_le_idealI k)) := by
  set S := LinearMap.range (inducedCechMap P (idealJ_reord_le_idealI k))
  have hunit : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      frac3 (delta12 k) (delta13 k) (delta23 k) 1 a b c ∈ S := by
    have hbase : ∀ c : ℕ, 1 ≤ c → frac3 (delta12 k) (delta13 k) (delta23 k) 1 1 1 c ∈ S := by
      intro c hc
      refine ⟨frac3 (vx1 k) (vy1 k) (delta23 k) 1 1 1 (c + 1), ?_⟩
      rw [inducedCech_formula k P 1 le_rfl le_rfl (by omega), detD_one_one, mul_one,
          ← frac3_cancel_c (delta12 k) (delta13 k) (delta23 k) 1 1 1 c 1, pow_one, mul_one]
    have hstep_a : ∀ a : ℕ, 1 ≤ a → ∀ c : ℕ, 1 ≤ c →
        frac3 (delta12 k) (delta13 k) (delta23 k) 1 a 1 c ∈ S := by
      intro a ha
      induction a with
      | zero => omega
      | succ a₀ ih =>
        rcases a₀ with _ | a₁
        · exact hbase
        · intro c hc
          have hprev : frac3 (delta12 k) (delta13 k) (delta23 k) 1 (a₁ + 1) 1 (c + 1) ∈ S :=
            ih (by omega) (c + 1) (by omega)
          have hdx := S.smul_mem (vx3 k) (range_closed_pderiv_x1 k P hprev)
          have hdy := S.smul_mem (vy3 k) (range_closed_pderiv_y1 k P hprev)
          have hcomb := S.smul_mem (C ((a₁ + 1 : k)⁻¹)) (S.add_mem hdx hdy)
          have heval : vx3 k • cechDeriv k (pderiv .x1) (delta12 k) (delta13 k) (delta23 k)
              (frac3 (delta12 k) (delta13 k) (delta23 k) 1 (a₁ + 1) 1 (c + 1)) +
            vy3 k • cechDeriv k (pderiv .y1) (delta12 k) (delta13 k) (delta23 k)
              (frac3 (delta12 k) (delta13 k) (delta23 k) 1 (a₁ + 1) 1 (c + 1)) =
            frac3 (delta12 k) (delta13 k) (delta23 k)
              (((a₁ + 1 : ℕ) : PolyRing k)) (a₁ + 2) 1 c := by
            rw [cechDeriv_frac3, cechDeriv_frac3, frac3_smul, frac3_smul, ← frac3_add]
            have hpd :
                vx3 k * (delta12 k * delta13 k * delta23 k * pderiv .x1 (1 : PolyRing k) -
                  (((a₁ + 1 : ℕ) : PolyRing k) * pderiv .x1 (delta12 k) * delta13 k * delta23 k +
                    ((1 : ℕ) : PolyRing k) * delta12 k * pderiv .x1 (delta13 k) * delta23 k +
                    ((c + 1 : ℕ) : PolyRing k) * delta12 k * delta13 k * pderiv .x1 (delta23 k)) * 1) +
                vy3 k * (delta12 k * delta13 k * delta23 k * pderiv .y1 (1 : PolyRing k) -
                  (((a₁ + 1 : ℕ) : PolyRing k) * pderiv .y1 (delta12 k) * delta13 k * delta23 k +
                    ((1 : ℕ) : PolyRing k) * delta12 k * pderiv .y1 (delta13 k) * delta23 k +
                    ((c + 1 : ℕ) : PolyRing k) * delta12 k * delta13 k * pderiv .y1 (delta23 k)) * 1) =
                (delta13 k) ^ 1 * ((delta23 k) ^ 2 * ((a₁ + 1 : ℕ) : PolyRing k)) := by
              rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero,
                  show pderiv .x1 (delta12 k) = vy2 k by simp [delta12, pderiv_X],
                  show pderiv .x1 (delta13 k) = vy3 k by simp [delta13, pderiv_X],
                  show pderiv .x1 (delta23 k) = 0 by simp [delta23, pderiv_X],
                  show pderiv .y1 (delta12 k) = -vx2 k by simp [delta12, pderiv_X],
                  show pderiv .y1 (delta13 k) = -vx3 k by simp [delta13, pderiv_X],
                  show pderiv .y1 (delta23 k) = 0 by simp [delta23, pderiv_X]]
              unfold delta23; push_cast; ring
            rw [hpd, frac3_cancel_b, show c + 1 + 1 = c + 2 from rfl, frac3_cancel_c]
          rw [heval, frac3_smul] at hcomb
          have hinv : C ((a₁ + 1 : k)⁻¹) * ((a₁ + 1 : ℕ) : PolyRing k) = 1 := by
            rw [← map_natCast C, ← map_mul, Nat.cast_add, Nat.cast_one,
                inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero a₁), map_one]
          rwa [hinv] at hcomb
    intro a b c ha hb
    revert c
    induction b with
    | zero => omega
    | succ b₀ ih =>
      rcases b₀ with _ | b₁
      · intro c hc; exact hstep_a a ha c hc
      · intro c hc
        have hprev : frac3 (delta12 k) (delta13 k) (delta23 k) 1 a (b₁ + 1) (c + 1) ∈ S :=
          ih (by omega) (c + 1) (by omega)
        have hdx := S.smul_mem (vx2 k) (range_closed_pderiv_x1 k P hprev)
        have hdy := S.smul_mem (vy2 k) (range_closed_pderiv_y1 k P hprev)
        have hcomb := S.smul_mem (C (-((b₁ + 1 : k)⁻¹))) (S.add_mem hdx hdy)
        have heval : vx2 k • cechDeriv k (pderiv .x1) (delta12 k) (delta13 k) (delta23 k)
            (frac3 (delta12 k) (delta13 k) (delta23 k) 1 a (b₁ + 1) (c + 1)) +
          vy2 k • cechDeriv k (pderiv .y1) (delta12 k) (delta13 k) (delta23 k)
            (frac3 (delta12 k) (delta13 k) (delta23 k) 1 a (b₁ + 1) (c + 1)) =
          frac3 (delta12 k) (delta13 k) (delta23 k)
            (-((b₁ + 1 : ℕ) : PolyRing k)) a (b₁ + 2) c := by
          rw [cechDeriv_frac3, cechDeriv_frac3, frac3_smul, frac3_smul, ← frac3_add]
          have hpd :
              vx2 k * (delta12 k * delta13 k * delta23 k * pderiv .x1 (1 : PolyRing k) -
                ((a : PolyRing k) * pderiv .x1 (delta12 k) * delta13 k * delta23 k +
                  ((b₁ + 1 : ℕ) : PolyRing k) * delta12 k * pderiv .x1 (delta13 k) * delta23 k +
                  ((c + 1 : ℕ) : PolyRing k) * delta12 k * delta13 k * pderiv .x1 (delta23 k)) * 1) +
              vy2 k * (delta12 k * delta13 k * delta23 k * pderiv .y1 (1 : PolyRing k) -
                ((a : PolyRing k) * pderiv .y1 (delta12 k) * delta13 k * delta23 k +
                  ((b₁ + 1 : ℕ) : PolyRing k) * delta12 k * pderiv .y1 (delta13 k) * delta23 k +
                  ((c + 1 : ℕ) : PolyRing k) * delta12 k * delta13 k * pderiv .y1 (delta23 k)) * 1) =
              (delta12 k) ^ 1 * ((delta23 k) ^ 2 * (-((b₁ + 1 : ℕ) : PolyRing k))) := by
            rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero,
                show pderiv .x1 (delta12 k) = vy2 k by simp [delta12, pderiv_X],
                show pderiv .x1 (delta13 k) = vy3 k by simp [delta13, pderiv_X],
                show pderiv .x1 (delta23 k) = 0 by simp [delta23, pderiv_X],
                show pderiv .y1 (delta12 k) = -vx2 k by simp [delta12, pderiv_X],
                show pderiv .y1 (delta13 k) = -vx3 k by simp [delta13, pderiv_X],
                show pderiv .y1 (delta23 k) = 0 by simp [delta23, pderiv_X]]
            unfold delta23; ring
          rw [hpd, frac3_cancel_a, show c + 1 + 1 = c + 2 from rfl, frac3_cancel_c]
        rw [heval, frac3_smul] at hcomb
        have hinv : C (-((b₁ + 1 : k)⁻¹)) * (-((b₁ + 1 : ℕ) : PolyRing k)) = 1 := by
          rw [map_neg, neg_mul_neg, ← map_natCast C, ← map_mul, Nat.cast_add, Nat.cast_one,
              inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero b₁), map_one]
        rwa [hinv] at hcomb
  intro (q : CechH3 (delta12 k) (delta13 k) (delta23 k))
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨r, n, rfl⟩ := locMk_surj _ z
  rcases n with _ | n
  · have h0 : (Submodule.Quotient.mk (locMk (delta12 k * delta13 k * delta23 k) r 0) :
        CechH3 (delta12 k) (delta13 k) (delta23 k)) = 0 := by
      simpa [frac3, cechClass] using
        frac3_zero_of_a_zero (delta12 k) (delta13 k) (delta23 k) r 0 0
    rw [h0]; exact Submodule.zero_mem S
  · have hq : (Submodule.Quotient.mk (locMk (delta12 k * delta13 k * delta23 k) r (n + 1)) :
        CechH3 (delta12 k) (delta13 k) (delta23 k)) =
        r • frac3 (delta12 k) (delta13 k) (delta23 k) 1 (n + 1) (n + 1) (n + 1) := by
      rw [frac3_smul, mul_one]; dsimp [frac3, cechClass]; simp
    rw [hq]
    exact S.smul_mem r (hunit (n + 1) (n + 1) (n + 1) (by omega) (by omega) (by omega))

omit [CharZero k] in
lemma inducedCech_not_injective
    (P : InjectiveResolution (ModuleCat.of (PolyRing k) (PolyRing k))) :
    ¬ Function.Injective (inducedCechMap P (idealJ_reord_le_idealI k)) := by
  intro hinj
  let ξ : CechH3 (vx1 k) (vy1 k) (delta23 k) := frac3 (vx1 k) (vy1 k) (delta23 k) 1 1 1 1
  have himg : inducedCechMap P (idealJ_reord_le_idealI k) ξ = 0 := by
    rw [inducedCech_formula k P 1 le_rfl le_rfl le_rfl, detD_one_one, mul_one]
    have hc0 := frac3_cancel_c (delta12 k) (delta13 k) (delta23 k) 1 1 1 0 1
    rw [pow_one, mul_one, zero_add] at hc0
    rw [hc0, frac3_zero_of_c_zero]
  have hξ0 : ξ = 0 := hinj (himg.trans (map_zero _).symm)
  have hcech0 : cechClass (vx1 k) (vy1 k) (delta23 k) 1 1 = 0 := by
    simpa [ξ, frac3] using hξ0
  obtain ⟨N, hN⟩ := cechClass_eq_zero_iff (vx1 k) (vy1 k) (delta23 k) 1 1 hcech0
  rw [mul_one] at hN
  -- Specialize x₂ ↦ 1, x₃ ↦ 0, y₂ ↦ 0, fixing x₁, y₁, y₃ (so Δ₂₃ ↦ y₃)
  let spec : PolyRing k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval fun v =>
      match v with
      | .x1 => X 0 | .y1 => X 1 | .y3 => X 2
      | .x2 => 1   | .x3 => 0   | .y2 => 0
  have hspec_d : spec (delta23 k) = X 2 := by simp [spec, delta23]
  have hspec_mem : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) k) ^ N ∈
      Ideal.span ({(X 0 : MvPolynomial (Fin 3) k) ^ (N + 1),
                   (X 1) ^ (N + 1), (X 2) ^ (N + 1)} : Set (MvPolynomial (Fin 3) k)) := by
    have hmap : spec ((vx1 k * vy1 k * delta23 k) ^ N) = (X 0 * X 1 * X 2) ^ N := by
      rw [map_pow, map_mul, map_mul, hspec_d]
      have hx : spec (vx1 k) = X 0 := by simp [spec]
      have hy : spec (vy1 k) = X 1 := by simp [spec]
      rw [hx, hy]
    rw [← hmap]
    refine Submodule.span_induction
      (p := fun z _ => spec z ∈ Ideal.span ({(X 0) ^ (N + 1), (X 1) ^ (N + 1), (X 2) ^ (N + 1)}))
      ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Ideal.add_mem _ h1 h2)
      (fun c _ _ h1 => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h1) hN
    rintro z (rfl | rfl | rfl)
    · simp [spec]; exact Ideal.subset_span (by simp)
    · simp [spec]; exact Ideal.subset_span (by simp)
    · simp [hspec_d]; exact Ideal.subset_span (by simp)
  let deg : Fin 3 →₀ ℕ :=
    Finsupp.single 0 N + Finsupp.single 1 N + Finsupp.single 2 N
  have hvan : ∀ i : Fin 3, ∀ c : MvPolynomial (Fin 3) k,
      MvPolynomial.coeff deg (c * (X i) ^ (N + 1)) = 0 := by
    intro i c
    induction c using MvPolynomial.induction_on' with
    | monomial s r =>
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
          MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hi := Finsupp.ext_iff.mp heq i
        have hdi : deg i = N := by fin_cases i <;> simp [deg]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hdi] at hi
        omega
      · rfl
    | add p q hp hq => rw [add_mul, MvPolynomial.coeff_add, hp, hq, add_zero]
  have h0' : ∀ c : MvPolynomial (Fin 3) k,
      MvPolynomial.coeff deg (c * (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) k) ^ N) = 0 := by
    refine Submodule.span_induction
      (p := fun q _ => ∀ c, MvPolynomial.coeff deg (c * q) = 0)
      ?_ (fun c => by simp)
      (fun _ _ _ _ h1 h2 c => by rw [mul_add, MvPolynomial.coeff_add, h1, h2, add_zero])
      (fun d _ _ h1 c => by rw [smul_eq_mul, ← mul_assoc]; exact h1 (c * d)) hspec_mem
    rintro q (rfl | rfl | rfl)
    · exact hvan 0
    · exact hvan 1
    · exact hvan 2
  have h1 : MvPolynomial.coeff deg ((X 0 * X 1 * X 2 : MvPolynomial (Fin 3) k) ^ N) = 1 := by
    rw [mul_pow, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul, one_mul, MvPolynomial.coeff_monomial]
    simp [deg]
  have h10 := h0' 1
  rw [one_mul, h1] at h10
  exact one_ne_zero h10

lemma main_proof :
    ¬ Function.Injective (inducedLocalCohomologyMap k (idealJ_le_idealI k)).hom ∧
      Function.Surjective (inducedLocalCohomologyMap k (idealJ_le_idealI k)).hom := by
  let M₀ := ModuleCat.of (PolyRing k) (PolyRing k)
  let P : InjectiveResolution M₀ := InjectiveResolution.of M₀
  have hfact := localCohomologyOfLE_concrete P (idealJ_le_idealI k)
  change ¬ Function.Injective ((localCohomologyOfLE (idealJ_le_idealI k) 3).app M₀).hom ∧
    Function.Surjective ((localCohomologyOfLE (idealJ_le_idealI k) 3).app M₀).hom
  rw [hfact]
  let eI := (localCohomologyIsoConcrete P (idealI k)).toLinearEquiv
  let eJ := (localCohomologyIsoConcrete P (idealJ k)).toLinearEquiv
  let eqJ : ConcreteH3 P (Ideal.span ({delta12 k, delta13 k, delta23 k} : Set (PolyRing k)))
      ≃ₗ[PolyRing k] ConcreteH3 P (idealJ k) :=
    concreteH3EquivOfEq P (idealJ_reord k)
  have hmap : ∀ x : ConcreteH3 P (idealI k),
      concreteH3Map P (idealJ_le_idealI k) x =
        eqJ (concreteH3Map P (idealJ_reord_le_idealI k) x) :=
    fun x => (concreteH3Map_comp P (le_of_eq (idealJ_reord k).symm)
      (idealJ_reord_le_idealI k) x).symm
  let zI : CechH3 (vx1 k) (vy1 k) (delta23 k) ≃ₗ[PolyRing k] ConcreteH3 P (idealI k) :=
    zigzagEquiv P (X .x1) (X .y1) (delta23 k)
  let zJ := zigzagEquiv P (delta12 k) (delta13 k) (delta23 k)
  set F := ((localCohomologyIsoConcrete P (idealI k)).hom ≫
    ModuleCat.ofHom (concreteH3Map P (idealJ_le_idealI k)) ≫
    (localCohomologyIsoConcrete P (idealJ k)).inv).hom
  have hcomm : ∀ u : CechH3 (vx1 k) (vy1 k) (delta23 k),
      F (eI.symm (zI u)) = eJ.symm (eqJ (zJ (inducedCechMap P (idealJ_reord_le_idealI k) u))) := by
    intro u
    change (localCohomologyIsoConcrete P (idealJ k)).inv
      (concreteH3Map P (idealJ_le_idealI k)
        ((localCohomologyIsoConcrete P (idealI k)).hom (eI.symm (zI u)))) = _
    have h1 : (localCohomologyIsoConcrete P (idealI k)).hom (eI.symm (zI u)) = zI u :=
      eI.apply_symm_apply (zI u)
    rw [h1, hmap]
    have h2 : zJ (inducedCechMap P (idealJ_reord_le_idealI k) u) =
        concreteH3Map P (idealJ_reord_le_idealI k) (zI u) :=
      zJ.apply_symm_apply _
    rw [h2]; rfl
  constructor
  · intro hinjF
    refine inducedCech_not_injective k P fun u₁ u₂ hu => ?_
    apply zI.injective; apply eI.symm.injective; apply hinjF
    rw [hcomm, hcomm, hu]
  · intro y
    obtain ⟨v, hv⟩ := inducedCech_surjective k P (zJ.symm (eqJ.symm (eJ y)))
    refine ⟨eI.symm (zI v), ?_⟩
    rw [hcomm, hv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply]

end DeterminantalCalculation

end MO501437Proof

theorem OMA.solution : type_of% @OMA.S_mo_501437.main :=
  fun k _ _ => ⟨MO501437Proof.idealJ_le_idealI k, MO501437Proof.main_proof k⟩
