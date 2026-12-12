import OMAStatements.S_mo_420572
import Mathlib
-- Credit: @pankajarm

open scoped Pointwise

namespace OMA.X420572
open OMA.S_mo_420572

section P1
variable {K : Type*} [Field K] {A B : Subring K}

theorem algMap_eq (A : Subring K) (y : A) : algebraMap A K y = (y : K) := rfl

def Jb (hAB : A ≤ B) (I : Ideal B) (b : B) : Submodule A K where
  carrier := {x | ∃ a : A, ∃ c : B, c ∈ I ∧ x = (a : K) * (b : K) + (c : K)}
  add_mem' := by
    rintro x y ⟨a, c, hc, rfl⟩ ⟨a', c', hc', rfl⟩
    exact ⟨a + a', c + c', I.add_mem hc hc', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro r x ⟨a, c, hc, rfl⟩
    refine ⟨r * a, ⟨r.1, hAB r.2⟩ * c, I.mul_mem_left _ hc, ?_⟩
    show (r : K) * _ = _
    push_cast
    ring

theorem mem_Jb (hAB : A ≤ B) (I : Ideal B) (b : B) (x : K) :
    x ∈ Jb hAB I b ↔ ∃ a : A, ∃ c : B, c ∈ I ∧ x = (a : K) * (b : K) + (c : K) := Iff.rfl

theorem Jb_sub_B (hAB : A ≤ B) (I : Ideal B) (b : B) (x : K) (hx : x ∈ Jb hAB I b) :
    ∃ β : B, (β : K) = x := by
  obtain ⟨a, c, _, rfl⟩ := hx
  exact ⟨⟨a.1, hAB a.2⟩ * b + c, by push_cast; ring⟩

theorem self_mem_Jb (hAB : A ≤ B) (I : Ideal B) (b : B) : (b : K) ∈ Jb hAB I b :=
  ⟨1, 0, I.zero_mem, by simp⟩

theorem I_mem_Jb (hAB : A ≤ B) (I : Ideal B) (b c : B) (hc : c ∈ I) : (c : K) ∈ Jb hAB I b :=
  ⟨0, c, hc, by simp⟩

theorem Jb_le (hAB : A ≤ B) (I : Ideal B) (b b' : B)
    (h : Ideal.Quotient.mk I b = Ideal.Quotient.mk I b') : Jb hAB I b ≤ Jb hAB I b' := by
  rintro x ⟨a, c, hc, rfl⟩
  have hd : b - b' ∈ I := Ideal.Quotient.eq.1 h
  refine ⟨a, ⟨a.1, hAB a.2⟩ * (b - b') + c, I.add_mem (I.mul_mem_left _ hd) hc, ?_⟩
  push_cast
  ring

theorem Jb_congr (hAB : A ≤ B) (I : Ideal B) (b b' : B)
    (h : Ideal.Quotient.mk I b = Ideal.Quotient.mk I b') : Jb hAB I b = Jb hAB I b' :=
  le_antisymm (Jb_le hAB I b b' h) (Jb_le hAB I b' b h.symm)

theorem Jb_mul (hAB : A ≤ B) (I : Ideal B) (b c : B) (hb : IsUnit (Ideal.Quotient.mk I b)) :
    Jb hAB I b * Jb hAB I c = Jb hAB I (b * c) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    rintro x ⟨a, i, hi, rfl⟩ y ⟨a', j, hj, rfl⟩
    refine ⟨a * a', ⟨a.1, hAB a.2⟩ * b * j + i * ⟨a'.1, hAB a'.2⟩ * c + i * j,
      I.add_mem (I.add_mem (I.mul_mem_left _ hj) (I.mul_mem_right _ (I.mul_mem_right _ hi)))
        (I.mul_mem_right _ hi), ?_⟩
    push_cast
    ring
  · rintro x ⟨a, i, hi, rfl⟩
    obtain ⟨u, hu⟩ := hb
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ I)
    have hbb : b * b' - 1 ∈ I := by
      rw [← Ideal.Quotient.eq, map_mul, hb', ← hu]
      simp
    have e : (a : K) * ((b * c : B) : K) + (i : K) =
        (a : K) * (b : K) * (c : K) + ((b : K) * ((b' * i : B) : K) - ((b * b' - 1 : B) : K) * (i : K)) := by
      push_cast; ring
    rw [e]
    refine Submodule.add_mem _ ?_ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.mul_mem_mul ⟨a, 0, I.zero_mem, by simp⟩ (self_mem_Jb hAB I c)
    · exact Submodule.mul_mem_mul (self_mem_Jb hAB I b) (I_mem_Jb hAB I c _ (I.mul_mem_left _ hi))
    · exact Submodule.mul_mem_mul (I_mem_Jb hAB I b _ hbb) (I_mem_Jb hAB I c _ hi)

theorem Jb_incl (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A) (a : A)
    (ha : IsUnit (Ideal.Quotient.mk (I.comap (Subring.inclusion hAB)) a)) :
    Jb hAB I (Subring.inclusion hAB a) = 1 := by
  apply le_antisymm
  · rintro x ⟨a0, c, hc, rfl⟩
    rw [Submodule.mem_one]
    exact ⟨a0 * a + ⟨c.1, hIA c hc⟩, by simp [Subring.inclusion, algMap_eq]⟩
  · rintro x hx
    rw [Submodule.mem_one] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [algMap_eq]
    obtain ⟨u, hu⟩ := ha
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A ⧸ I.comap (Subring.inclusion hAB))
    have haa : a * a' - 1 ∈ I.comap (Subring.inclusion hAB) := by
      rw [← Ideal.Quotient.eq, map_mul, ha', ← hu]
      simp
    rw [Ideal.mem_comap] at haa
    refine ⟨y * a', -(⟨y.1, hAB y.2⟩ * Subring.inclusion hAB (a * a' - 1)),
      I.neg_mem (I.mul_mem_left _ haa), ?_⟩
    simp [Subring.inclusion]
    ring

theorem Jb_one (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A) :
    Jb hAB I 1 = 1 := by
  have := Jb_incl hAB I hIA 1 (by simp)
  simpa using this

theorem span_Jb (hAB : A ≤ B) (I : Ideal B) (b : B) (hb : IsUnit (Ideal.Quotient.mk I b)) :
    Submodule.span B (Jb hAB I b : Set K) = 1 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨β, rfl⟩ := Jb_sub_B hAB I b x hx
    exact (Submodule.mem_one).2 ⟨β, rfl⟩
  · rw [Submodule.one_le]
    obtain ⟨u, hu⟩ := hb
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : B ⧸ I)
    have hbb : b * b' - 1 ∈ I := by
      rw [← Ideal.Quotient.eq, map_mul, hb', ← hu]
      simp
    have e : (1 : K) = b' • (b : K) - (1 : B) • ((b * b' - 1 : B) : K) := by
      simp only [Subring.smul_def, smul_eq_mul]
      push_cast; ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (self_mem_Jb hAB I b)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (I_mem_Jb hAB I b _ hbb)))


noncomputable def lb (I : Ideal B) (u : (B ⧸ I)ˣ) : B :=
  (Ideal.Quotient.mk_surjective (u : B ⧸ I)).choose

theorem lb_spec (I : Ideal B) (u : (B ⧸ I)ˣ) : Ideal.Quotient.mk I (lb I u) = u :=
  (Ideal.Quotient.mk_surjective (u : B ⧸ I)).choose_spec

theorem lb_unit (I : Ideal B) (u : (B ⧸ I)ˣ) : IsUnit (Ideal.Quotient.mk I (lb I u)) := by
  rw [lb_spec]; exact u.isUnit

noncomputable def gU (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A) (u : (B ⧸ I)ˣ) :
    (Submodule A K)ˣ where
  val := Jb hAB I (lb I u)
  inv := Jb hAB I (lb I u⁻¹)
  val_inv := by
    rw [Jb_mul hAB I _ _ (lb_unit I u), Jb_congr hAB I _ 1 (by rw [map_mul, lb_spec, lb_spec]; simp),
      Jb_one hAB I hIA]
  inv_val := by
    rw [Jb_mul hAB I _ _ (lb_unit I u⁻¹), Jb_congr hAB I _ 1 (by rw [map_mul, lb_spec, lb_spec]; simp),
      Jb_one hAB I hIA]

noncomputable def gHom (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A) :
    (B ⧸ I)ˣ →* (Submodule A K)ˣ where
  toFun := gU hAB I hIA
  map_one' := Units.ext (by
    show Jb hAB I (lb I 1) = 1
    rw [Jb_congr hAB I _ 1 (by rw [lb_spec]; simp), Jb_one hAB I hIA])
  map_mul' u v := Units.ext (by
    show Jb hAB I (lb I (u * v)) = Jb hAB I (lb I u) * Jb hAB I (lb I v)
    rw [Jb_mul hAB I _ _ (lb_unit I u)]
    exact Jb_congr hAB I _ _ (by rw [map_mul, lb_spec, lb_spec, lb_spec]; rfl))

theorem ext_gU (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A) (u : (B ⧸ I)ˣ) :
    extUnit hAB (gU hAB I hIA u) = 1 :=
  Units.ext (span_Jb hAB I (lb I u) (lb_unit I u))

noncomputable def fMap (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A) :
    (B ⧸ I)ˣ →* (picPullback hAB).ker :=
  ((QuotientGroup.mk' (prinFrac A)).comp (gHom hAB I hIA)).codRestrict _ (fun u => by
    rw [MonoidHom.mem_ker]
    show picPullback hAB (QuotientGroup.mk (gU hAB I hIA u)) = 1
    rw [picPullback, QuotientGroup.map_mk, ext_gU]
    rfl)

noncomputable def pU (x : Kˣ) : (Submodule A K)ˣ where
  val := Submodule.span A {(x : K)}
  inv := Submodule.span A {((x⁻¹ : Kˣ) : K)}
  val_inv := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, Units.mul_inv, ← Submodule.one_eq_span]
  inv_val := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, Units.inv_mul, ← Submodule.one_eq_span]

theorem span_span_single (hAB : A ≤ B) (x : K) :
    Submodule.span B (Submodule.span A {x} : Set K) = Submodule.span B {x} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact Submodule.mem_span_singleton.2 ⟨⟨a.1, hAB a.2⟩, rfl⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton_self x))

theorem exists_Jb (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A)
    (hloc : IsLocalRing (A ⧸ I.comap (Subring.inclusion hAB))) (J : (Submodule A K)ˣ)
    (hJ : extUnit hAB J = 1) :
    ∃ β : B, IsUnit (Ideal.Quotient.mk I β) ∧ (J : Submodule A K) = Jb hAB I β := by
  have hv : Submodule.span B (J.val : Set K) = 1 := congrArg Units.val hJ
  have hi : Submodule.span B (J.inv : Set K) = 1 := congrArg Units.inv hJ
  have hJB : ∀ x ∈ J.val, ∃ β : B, (β : K) = x := fun x hx => by
    have : x ∈ Submodule.span B (J.val : Set K) := Submodule.subset_span hx
    rw [hv, Submodule.mem_one] at this
    obtain ⟨β, hβ⟩ := this
    exact ⟨β, hβ⟩
  have hJiB : ∀ x ∈ J.inv, ∃ β : B, (β : K) = x := fun x hx => by
    have : x ∈ Submodule.span B (J.inv : Set K) := Submodule.subset_span hx
    rw [hi, Submodule.mem_one] at this
    obtain ⟨β, hβ⟩ := this
    exact ⟨β, hβ⟩
  have hIJ : ∀ c ∈ I, (c : K) ∈ J.val := by
    let S : Submodule B K :=
      { carrier := {x | ∀ c ∈ I, (c : K) * x ∈ J.val}
        add_mem' := fun {x y} hx hy c hc => by
          rw [mul_add]; exact J.val.add_mem (hx c hc) (hy c hc)
        zero_mem' := fun c _ => by rw [mul_zero]; exact J.val.zero_mem
        smul_mem' := fun β x hx c hc => by
          have e : (c : K) * (β • x) = ((c * β : B) : K) * x := by
            show (c : K) * ((β : K) * x) = _
            push_cast; ring
          show (c : K) * (β • x) ∈ J.val
          rw [e]; exact hx _ (I.mul_mem_right _ hc) }
    have hle : Submodule.span B (J.val : Set K) ≤ S := Submodule.span_le.2 (fun x hx c hc => by
      have e : (c : K) * x = (⟨c.1, hIA c hc⟩ : A) • x := rfl
      rw [e]; exact J.val.smul_mem _ hx)
    intro c hc
    have h1 : (1 : K) ∈ Submodule.span B (J.val : Set K) := by
      rw [hv]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
    simpa using hle h1 c hc
  have hJJ : ∀ x ∈ J.val, ∀ z ∈ J.inv, ∃ a : A, (a : K) = x * z := by
    intro x hx z hz
    have := Submodule.mul_mem_mul hx hz
    rw [J.val_inv, Submodule.mem_one] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha⟩
  have hex : ∃ x ∈ J.val, ∃ z ∈ J.inv, ∃ a : A, (a : K) = x * z ∧
      IsUnit (Ideal.Quotient.mk (I.comap (Subring.inclusion hAB)) a) := by
    by_contra hcon
    have hcon' : ∀ x ∈ J.val, ∀ z ∈ J.inv, ∀ a : A, (a : K) = x * z →
        ¬ IsUnit (Ideal.Quotient.mk (I.comap (Subring.inclusion hAB)) a) :=
      fun x hx z hz a ha hu => hcon ⟨x, hx, z, hz, a, ha, hu⟩
    have h1 : (1 : K) ∈ J.val * J.inv := by
      rw [J.val_inv]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
    have key : ∃ a : A, (a : K) = 1 ∧
        ¬ IsUnit (Ideal.Quotient.mk (I.comap (Subring.inclusion hAB)) a) := by
      refine Submodule.mul_induction_on (C := fun w => ∃ a : A, (a : K) = w ∧
        ¬ IsUnit (Ideal.Quotient.mk (I.comap (Subring.inclusion hAB)) a)) h1 ?_ ?_
      · intro x hx z hz
        obtain ⟨a, ha⟩ := hJJ x hx z hz
        exact ⟨a, ha, hcon' x hx z hz a ha⟩
      · rintro _ _ ⟨a1, rfl, h1⟩ ⟨a2, rfl, h2⟩
        refine ⟨a1 + a2, by push_cast; rfl, ?_⟩
        rw [map_add]
        exact IsLocalRing.nonunits_add h1 h2
    obtain ⟨a, ha1, ha2⟩ := key
    have : a = 1 := Subtype.ext ha1
    exact ha2 (by rw [this, map_one]; exact isUnit_one)
  obtain ⟨x, hx, z, hz, a, hxz, hau⟩ := hex
  obtain ⟨β, rfl⟩ := hJB x hx
  obtain ⟨γ, rfl⟩ := hJiB z hz
  obtain ⟨u, hu⟩ := hau
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A ⧸ I.comap (Subring.inclusion hAB))
  have haa : Subring.inclusion hAB (a * a' - 1) ∈ I := by
    rw [← Ideal.mem_comap, ← Ideal.Quotient.eq, map_mul, ha', ← hu]
    simp
  have hβγ : β * γ = Subring.inclusion hAB a := Subtype.ext (by
    simp [Subring.inclusion]; exact hxz.symm)
  have h1m : 1 - Subring.inclusion hAB (a * a') ∈ I := by
    have := I.neg_mem haa
    rwa [map_sub, map_one, neg_sub] at this
  refine ⟨β, ?_, ?_⟩
  · apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (γ * Subring.inclusion hAB a'))
    rw [← map_mul, ← mul_assoc, hβγ, ← map_mul (Subring.inclusion hAB)]
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have := I.neg_mem h1m
    rwa [neg_sub] at this
  · apply le_antisymm
    · intro y hy
      obtain ⟨δ, rfl⟩ := hJB y hy
      obtain ⟨e, he⟩ := hJJ _ hy _ hz
      refine ⟨e * a', δ * (1 - Subring.inclusion hAB (a * a')), I.mul_mem_left _ h1m, ?_⟩
      simp [Subring.inclusion]
      linear_combination (-((a' : K) * (β : K))) * he + ((δ : K) * (a' : K)) * hxz
    · rintro y ⟨a0, c, hc, rfl⟩
      exact J.val.add_mem (J.val.smul_mem a0 hx) (hIJ c hc)


theorem f_surj (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A)
    (hloc : IsLocalRing (A ⧸ I.comap (Subring.inclusion hAB))) :
    Function.Surjective (fMap hAB I hIA) := by
  rintro ⟨q, hq⟩
  obtain ⟨J, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, picPullback, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq
  obtain ⟨y, hy⟩ := hq
  have hJ' : extUnit hAB (J * pU (A := A) y⁻¹) = 1 := by
    apply Units.ext
    rw [map_mul]
    show (extUnit hAB J : Submodule B K) * Submodule.span B (Submodule.span A {((y⁻¹ : Kˣ) : K)} : Set K) = 1
    rw [hy, span_span_single hAB, Submodule.span_mul_span, Set.singleton_mul_singleton,
      Units.mul_inv, ← Submodule.one_eq_span]
  obtain ⟨β, hβ, hJβ⟩ := exists_Jb hAB I hIA hloc _ hJ'
  refine ⟨hβ.unit, ?_⟩
  apply Subtype.ext
  show (QuotientGroup.mk (gU hAB I hIA hβ.unit) : Pic A) = QuotientGroup.mk J
  have : gU hAB I hIA hβ.unit = J * pU (A := A) y⁻¹ := Units.ext (by
    show Jb hAB I (lb I hβ.unit) = _
    rw [hJβ]
    exact Jb_congr hAB I _ _ (by rw [lb_spec]; rfl))
  rw [this, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (show pU (A := A) y⁻¹ ∈ prinFrac A from ⟨y⁻¹, rfl⟩)]
  exact mul_one (QuotientGroup.mk J : Pic A)

theorem f_ker (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A) :
    (fMap hAB I hIA).ker = conductorSubgroup hAB I := by
  have hmem : ∀ u, u ∈ (fMap hAB I hIA).ker ↔ gU hAB I hIA u ∈ prinFrac A := by
    intro u
    rw [MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff]
    exact Subtype.ext_iff
  have hle : conductorSubgroup hAB I ≤ (fMap hAB I hIA).ker := by
    refine sup_le ?_ ?_
    · rintro _ ⟨ξ, rfl⟩
      rw [hmem]
      refine ⟨Units.map B.subtype.toMonoidHom ξ, ?_⟩
      show Jb hAB I (lb I _) = Submodule.span A {(((ξ : B)) : K)}
      rw [Jb_congr hAB I _ ξ (by rw [lb_spec]; rfl)]
      apply le_antisymm
      · rintro y ⟨a, c, hc, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨a + ⟨((c * ((ξ⁻¹ : Bˣ) : B) : B) : K), hIA _ (I.mul_mem_right _ hc)⟩, ?_⟩
        have hK : ((((ξ⁻¹ : Bˣ) : B)) : K) * ((ξ : B) : K) = 1 := by
          rw [← Subring.coe_mul, Units.inv_mul]
          rfl
        show ((a : K) + ((c * ((ξ⁻¹ : Bˣ) : B) : B) : K)) * ((ξ : B) : K) = _
        push_cast
        linear_combination (c : K) * hK
      · intro y hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
        exact ⟨a, 0, I.zero_mem, by simp; rfl⟩
    · rintro _ ⟨α, rfl⟩
      rw [hmem]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (α : A ⧸ I.comap (Subring.inclusion hAB))
      refine ⟨1, ?_⟩
      show Jb hAB I (lb I _) = Submodule.span A {((1 : Kˣ) : K)}
      rw [Units.val_one, ← Submodule.one_eq_span]
      rw [Jb_congr hAB I _ (Subring.inclusion hAB a) ?_]
      · exact Jb_incl hAB I hIA a (by rw [ha]; exact α.isUnit)
      · rw [lb_spec]
        show Ideal.Quotient.lift _ _ _ (α : A ⧸ I.comap (Subring.inclusion hAB)) = _
        rw [← ha, Ideal.Quotient.lift_mk]
        rfl
  ext u
  refine ⟨fun hu => ?_, fun hu => hle hu⟩
  rw [hmem] at hu
  obtain ⟨x, hx⟩ := hu
  change Jb hAB I (lb I u) = Submodule.span A {(x : K)} at hx
  have hβu := lb_unit I u
  have hxJ : (x : K) ∈ Jb hAB I (lb I u) := by rw [hx]; exact Submodule.mem_span_singleton_self _
  obtain ⟨ξ0, hξ0⟩ := Jb_sub_B hAB I _ _ hxJ
  obtain ⟨a0, c0, hc0, hx0⟩ := hxJ
  have hβx : ((lb I u : B) : K) ∈ Submodule.span A {(x : K)} := by
    rw [← hx]; exact self_mem_Jb hAB I _
  obtain ⟨a1, ha1⟩ := Submodule.mem_span_singleton.1 hβx
  have ha1' : (a1 : K) * (x : K) = ((lb I u : B) : K) := ha1
  have hsp : Submodule.span B {(x : K)} = 1 := by
    rw [← span_span_single hAB, ← hx, span_Jb hAB I _ hβu]
  have h1 : (1 : K) ∈ Submodule.span B {(x : K)} := by
    rw [hsp]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
  obtain ⟨η, hη⟩ := Submodule.mem_span_singleton.1 h1
  have hη' : (η : K) * (x : K) = 1 := hη
  have hηξ : η * ξ0 = 1 := Subtype.ext (by
    show (η : K) * (ξ0 : K) = 1
    rw [hξ0]; exact hη')
  let ξ : Bˣ := ⟨ξ0, η, by rw [mul_comm]; exact hηξ, hηξ⟩
  have hc : Subring.inclusion hAB (1 - a0 * a1) = c0 * η := Subtype.ext (by
    simp [Subring.inclusion]
    linear_combination (-(1 - (a0 : K) * (a1 : K))) * hη' + (η : K) * hx0 - (η : K) * (a0 : K) * ha1')
  have hcI : 1 - a0 * a1 ∈ I.comap (Subring.inclusion hAB) := by
    rw [Ideal.mem_comap, hc]; exact I.mul_mem_right _ hc0
  have hunit : IsUnit (Ideal.Quotient.mk (I.comap (Subring.inclusion hAB)) a1) := by
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk (I.comap (Subring.inclusion hAB)) a0)
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    have e : a1 * a0 - 1 = -(1 - a0 * a1) := by ring
    rw [e]; exact neg_mem hcI
  have hu : u = Units.map (Ideal.Quotient.mk I).toMonoidHom ξ *
      Units.map (Ideal.Quotient.lift (I.comap (Subring.inclusion hAB))
        ((Ideal.Quotient.mk I).comp (Subring.inclusion hAB))
        (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)).toMonoidHom hunit.unit := by
    apply Units.ext
    rw [← lb_spec I u]
    simp only [Units.val_mul, Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, Ideal.Quotient.lift_mk, RingHom.comp_apply, ← map_mul]
    congr 1
    apply Subtype.ext
    show ((lb I u : B) : K) = (ξ0 : K) * (a1 : K)
    rw [hξ0, ← ha1', mul_comm]
  rw [hu]
  exact Subgroup.mul_mem_sup ⟨ξ, rfl⟩ ⟨hunit.unit, rfl⟩

theorem part1 (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A)
    (hloc : IsLocalRing (A ⧸ I.comap (Subring.inclusion hAB))) :
    ∃ f : (B ⧸ I)ˣ →* (picPullback hAB).ker, Function.Surjective f ∧
      f.ker = conductorSubgroup hAB I :=
  ⟨fMap hAB I hIA, f_surj hAB I hIA hloc, f_ker hAB I hIA⟩

theorem part2a (A : Subring K) (g : (picPullback (le_refl A)).ker) : g = 1 := by
  obtain ⟨q, hq⟩ := g
  obtain ⟨J, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, picPullback, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hq
  obtain ⟨y, hy⟩ := hq
  apply Subtype.ext
  show (QuotientGroup.mk J : Pic A) = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨y, ?_⟩
  have e : ((extUnit (le_refl A) J : (Submodule A K)ˣ) : Submodule A K) =
      Submodule.span A ((J : Submodule A K) : Set K) := rfl
  rw [e, Submodule.span_eq] at hy
  exact hy

theorem part2b (hAB : A ≤ B) (I : Ideal B) (hIA : ∀ b ∈ I, b.1 ∈ A)
    (hloc : IsLocalRing (A ⧸ I.comap (Subring.inclusion hAB))) (ht : IsMulTorsion (B ⧸ I)ˣ) :
    IsMulTorsion (picPullback hAB).ker := by
  intro g
  obtain ⟨u, rfl⟩ := f_surj hAB I hIA hloc g
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 (ht u)
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hp, map_one]⟩

end P1
end OMA.X420572

namespace OMA.X420572
open OMA.S_mo_420572 Polynomial

theorem iso_of {G H H' : Type*} [Group G] [Group H] [Group H'] (f : G →* H)
    (hf : Function.Surjective f) (ψ : G →* H') (hψ : Function.Surjective ψ)
    (h : f.ker = ψ.ker) : Nonempty (H' ≃* H) :=
  ⟨((QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq h.symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩

section Conc
variable (k : Type*) [Field k]

theorem alg_inj : Function.Injective (algebraMap k[X] (FractionRing k[X])) :=
  IsFractionRing.injective _ _

noncomputable def eP : k[X] ≃+* polySubring k :=
  RingEquiv.ofBijective (algebraMap k[X] (FractionRing k[X])).rangeRestrict
    ⟨fun _ _ h => alg_inj k (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem eP_val (p : k[X]) :
    ((eP k p : polySubring k) : FractionRing k[X]) = algebraMap k[X] _ p := rfl

theorem val_eq (b : polySubring k) :
    (b : FractionRing k[X]) = algebraMap k[X] _ ((eP k).symm b) := by
  have := eP_val k ((eP k).symm b)
  rwa [RingEquiv.apply_symm_apply] at this

noncomputable def Iq (q : k[X]) : Ideal (polySubring k) :=
  Ideal.comap (eP k).symm (Ideal.span {q})

theorem mem_Iq (q : k[X]) (b : polySubring k) : b ∈ Iq k q ↔ q ∣ (eP k).symm b := by
  rw [Iq, Ideal.mem_comap, Ideal.mem_span_singleton]

theorem mk_unit_of (q g h : k[X]) (hgh : q ∣ g * h - 1) :
    IsUnit (Ideal.Quotient.mk (Iq k q) (eP k g)) := by
  apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Iq k q) (eP k h))
  rw [← map_mul, ← map_mul, ← map_one (Ideal.Quotient.mk (Iq k q)), Ideal.Quotient.eq, mem_Iq]
  simpa using hgh

theorem units_poly (ξ : (polySubring k)ˣ) : ∃ r : k, (eP k).symm ξ = C r := by
  have : IsUnit ((eP k).symm (ξ : polySubring k)) := (ξ.isUnit).map (eP k).symm
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 this
  exact ⟨r, hr.symm⟩

/-! Nodal curve -/

noncomputable def qN : k[X] := X * (X - C 1)

theorem dvd_qN (g : k[X]) : qN k ∣ g ↔ g.eval 0 = 0 ∧ g.eval 1 = 0 := by
  constructor
  · rintro ⟨h, rfl⟩
    simp [qN]
  · rintro ⟨h0, h1⟩
    have hX : X ∣ g := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0
    have hX1 : X - C 1 ∣ g := by rw [dvd_iff_isRoot]; exact h1
    have hcop : IsCoprime (X : k[X]) (X - C 1) := ⟨1, -1, by rw [map_one]; ring⟩
    exact hcop.mul_dvd hX hX1

theorem hN : nodalSubring k ≤ polySubring k := fun _ ⟨f, _, h⟩ => ⟨f, h⟩

theorem nodal_eval (a : nodalSubring k) :
    ((eP k).symm (Subring.inclusion (hN k) a)).eval 0 =
      ((eP k).symm (Subring.inclusion (hN k) a)).eval 1 := by
  obtain ⟨p, hp, hpa⟩ := Subring.mem_map.1 a.2
  have : (eP k).symm (Subring.inclusion (hN k) a) = p := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact hpa.symm
  rw [this]
  exact hp

theorem mem_nodal (p : k[X]) (hp : p.eval 0 = p.eval 1) :
    algebraMap k[X] (FractionRing k[X]) p ∈ nodalSubring k :=
  Subring.mem_map.2 ⟨p, hp, rfl⟩

theorem hIA_N : ∀ b ∈ Iq k (qN k), b.1 ∈ nodalSubring k := by
  intro b hb
  rw [mem_Iq, dvd_qN] at hb
  rw [val_eq k b]
  exact mem_nodal k _ (by rw [hb.1, hb.2])

theorem nodal_unit (a : nodalSubring k)
    (hc : ((eP k).symm (Subring.inclusion (hN k) a)).eval 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk ((Iq k (qN k)).comap (Subring.inclusion (hN k))) a) := by
  set c := ((eP k).symm (Subring.inclusion (hN k) a)).eval 0 with hcdef
  let a' : nodalSubring k := ⟨algebraMap _ _ (C c⁻¹), mem_nodal k _ (by simp)⟩
  have hPa' : (eP k).symm (Subring.inclusion (hN k) a') = C c⁻¹ := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ a')
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_comap, mem_Iq]
  simp only [map_sub, map_mul, map_one, hPa', dvd_qN, eval_sub, eval_mul, eval_C, eval_one]
  rw [← nodal_eval k a, ← hcdef]
  constructor <;> field_simp <;> ring

theorem local_N : IsLocalRing (nodalSubring k ⧸ (Iq k (qN k)).comap (Subring.inclusion (hN k))) := by
  have : Nontrivial (nodalSubring k ⧸ (Iq k (qN k)).comap (Subring.inclusion (hN k))) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : nodalSubring k) ∈ (Iq k (qN k)).comap (Subring.inclusion (hN k)) := by
      rw [htop]; exact Submodule.mem_top
    rw [Ideal.mem_comap, map_one, mem_Iq, map_one, dvd_qN] at h1
    simp at h1
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases h : ((eP k).symm (Subring.inclusion (hN k) a)).eval 0 = 0
  · right
    rw [← map_one (Ideal.Quotient.mk _), ← map_sub]
    apply nodal_unit
    simp [map_sub, h]
  · left
    exact nodal_unit k a h

noncomputable def ev0N : polySubring k ⧸ Iq k (qN k) →+* k :=
  Ideal.Quotient.lift (Iq k (qN k)) ((evalRingHom 0).comp (eP k).symm.toRingHom)
    (fun b hb => by
      rw [mem_Iq, dvd_qN] at hb
      exact hb.1)

noncomputable def ev1N : polySubring k ⧸ Iq k (qN k) →+* k :=
  Ideal.Quotient.lift (Iq k (qN k)) ((evalRingHom 1).comp (eP k).symm.toRingHom)
    (fun b hb => by
      rw [mem_Iq, dvd_qN] at hb
      exact hb.2)

theorem ev0N_mk (b : polySubring k) :
    ev0N k (Ideal.Quotient.mk _ b) = ((eP k).symm b).eval 0 := rfl

theorem ev1N_mk (b : polySubring k) :
    ev1N k (Ideal.Quotient.mk _ b) = ((eP k).symm b).eval 1 := rfl

noncomputable def psiN : (polySubring k ⧸ Iq k (qN k))ˣ →* kˣ :=
  Units.map (ev0N k).toMonoidHom * (Units.map (ev1N k).toMonoidHom)⁻¹

theorem psiN_one_iff (u : (polySubring k ⧸ Iq k (qN k))ˣ) :
    psiN k u = 1 ↔ ev0N k u = ev1N k u := by
  show Units.map (ev0N k).toMonoidHom u * (Units.map (ev1N k).toMonoidHom u)⁻¹ = 1 ↔ _
  rw [mul_inv_eq_one, Units.ext_iff]
  rfl

theorem ker_N : (psiN k).ker = conductorSubgroup (hN k) (Iq k (qN k)) := by
  apply le_antisymm
  · intro u hu
    rw [MonoidHom.mem_ker, psiN_one_iff] at hu
    have hb := lb_spec (Iq k (qN k)) u
    set b := lb (Iq k (qN k)) u
    set g := (eP k).symm b with hgdef
    have hg : g.eval 0 = g.eval 1 := by
      rw [← hb, ev0N_mk, ev1N_mk] at hu
      exact hu
    let a : nodalSubring k := ⟨algebraMap _ _ g, mem_nodal k g hg⟩
    have hab : Subring.inclusion (hN k) a = b := Subtype.ext (by
      show algebraMap _ _ g = (b : FractionRing k[X])
      rw [val_eq k b])
    have hc : g.eval 0 ≠ 0 := by
      intro h0
      have h1 : ev0N k (u : polySubring k ⧸ Iq k (qN k)) = 0 := by
        rw [← hb, ev0N_mk]; exact h0
      have h2 := u.isUnit.map (ev0N k)
      rw [h1] at h2
      exact not_isUnit_zero h2
    have hunit := nodal_unit k a (by rw [hab]; exact hc)
    apply Subgroup.mem_sup_right
    refine ⟨hunit.unit, Units.ext ?_⟩
    simp only [Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Ideal.Quotient.lift_mk, RingHom.comp_apply]
    rw [hab, hb]
  · refine sup_le ?_ ?_
    · rintro _ ⟨ξ, rfl⟩
      rw [MonoidHom.mem_ker, psiN_one_iff]
      obtain ⟨r, hr⟩ := units_poly k ξ
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [ev0N_mk, ev1N_mk, hr]
      simp
    · rintro _ ⟨α, rfl⟩
      rw [MonoidHom.mem_ker, psiN_one_iff]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
        (α : nodalSubring k ⧸ (Iq k (qN k)).comap (Subring.inclusion (hN k)))
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [← ha, Ideal.Quotient.lift_mk, RingHom.comp_apply, ev0N_mk, ev1N_mk]
      exact nodal_eval k a

theorem surj_N : Function.Surjective (psiN k) := by
  intro l
  have hl : (l : k) ≠ 0 := l.ne_zero
  let g : k[X] := C (l : k) + C (1 - (l : k)) * X
  let h : k[X] := C (l : k)⁻¹ + C (1 - (l : k)⁻¹) * X
  have hgh : qN k ∣ g * h - 1 := by
    rw [dvd_qN]
    simp only [g, h, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one]
    constructor
    · field_simp; ring
    · ring
  have hu := mk_unit_of k (qN k) g h hgh
  refine ⟨hu.unit, ?_⟩
  have h0 : Units.map (ev0N k).toMonoidHom hu.unit = l := by
    apply Units.ext
    show ev0N k (Ideal.Quotient.mk _ (eP k g)) = l
    rw [ev0N_mk, RingEquiv.symm_apply_apply]
    simp [g]
  have h1 : Units.map (ev1N k).toMonoidHom hu.unit = 1 := by
    apply Units.ext
    show ev1N k (Ideal.Quotient.mk _ (eP k g)) = 1
    rw [ev1N_mk, RingEquiv.symm_apply_apply]
    simp [g]
  show Units.map (ev0N k).toMonoidHom hu.unit * (Units.map (ev1N k).toMonoidHom hu.unit)⁻¹ = l
  rw [h0, h1, inv_one, mul_one]

theorem nodal_iso : Nonempty (kˣ ≃* (picPullback (hN k)).ker) := by
  obtain ⟨f, hf, hker⟩ := part1 (hN k) (Iq k (qN k)) (hIA_N k) (local_N k)
  exact iso_of f hf (psiN k) (surj_N k) (hker.trans (ker_N k).symm)

end Conc
end OMA.X420572

namespace OMA.X420572
open OMA.S_mo_420572 Polynomial

section Cusp
variable (k : Type*) [Field k]

noncomputable def qC : k[X] := X ^ 2

theorem dvd_qC (g : k[X]) : qC k ∣ g ↔ g.eval 0 = 0 ∧ g.derivative.eval 0 = 0 := by
  constructor
  · rintro ⟨h, rfl⟩
    simp [qC, derivative_mul]
  · rintro ⟨h0, h1⟩
    have hX : X ∣ g := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0
    obtain ⟨h, rfl⟩ := hX
    have hh : h.eval 0 = 0 := by simpa [derivative_mul] using h1
    have hX' : X ∣ h := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hh
    obtain ⟨h2, rfl⟩ := hX'
    exact ⟨h2, by rw [qC]; ring⟩

theorem hC : cuspidalSubring k ≤ polySubring k := fun _ ⟨f, _, h⟩ => ⟨f, h⟩

theorem cusp_der (a : cuspidalSubring k) :
    ((eP k).symm (Subring.inclusion (hC k) a)).derivative.eval 0 = 0 := by
  obtain ⟨p, hp, hpa⟩ := Subring.mem_map.1 a.2
  have : (eP k).symm (Subring.inclusion (hC k) a) = p := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact hpa.symm
  rw [this]
  exact hp

theorem mem_cusp (p : k[X]) (hp : p.derivative.eval 0 = 0) :
    algebraMap k[X] (FractionRing k[X]) p ∈ cuspidalSubring k :=
  Subring.mem_map.2 ⟨p, hp, rfl⟩

theorem hIA_C : ∀ b ∈ Iq k (qC k), b.1 ∈ cuspidalSubring k := by
  intro b hb
  rw [mem_Iq, dvd_qC] at hb
  rw [val_eq k b]
  exact mem_cusp k _ hb.2

theorem cusp_unit (a : cuspidalSubring k)
    (hc : ((eP k).symm (Subring.inclusion (hC k) a)).eval 0 ≠ 0) :
    IsUnit (Ideal.Quotient.mk ((Iq k (qC k)).comap (Subring.inclusion (hC k))) a) := by
  set c := ((eP k).symm (Subring.inclusion (hC k) a)).eval 0 with hcdef
  let a' : cuspidalSubring k := ⟨algebraMap _ _ (C c⁻¹), mem_cusp k _ (by simp)⟩
  have hPa' : (eP k).symm (Subring.inclusion (hC k) a') = C c⁻¹ := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  have hd := cusp_der k a
  apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ a')
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_comap, mem_Iq]
  simp only [map_sub, map_mul, map_one, hPa', dvd_qC, eval_sub, eval_mul, eval_C, eval_one,
    derivative_sub, derivative_mul, derivative_C, derivative_one, eval_add, mul_zero, add_zero,
    eval_zero, sub_zero]
  rw [hd, ← hcdef]
  constructor
  · field_simp; ring
  · ring

theorem local_C : IsLocalRing (cuspidalSubring k ⧸ (Iq k (qC k)).comap (Subring.inclusion (hC k))) := by
  have : Nontrivial (cuspidalSubring k ⧸ (Iq k (qC k)).comap (Subring.inclusion (hC k))) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : cuspidalSubring k) ∈ (Iq k (qC k)).comap (Subring.inclusion (hC k)) := by
      rw [htop]; exact Submodule.mem_top
    rw [Ideal.mem_comap, map_one, mem_Iq, map_one, dvd_qC] at h1
    simp at h1
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases h : ((eP k).symm (Subring.inclusion (hC k) a)).eval 0 = 0
  · right
    rw [← map_one (Ideal.Quotient.mk _), ← map_sub]
    apply cusp_unit
    simp [map_sub, h]
  · left
    exact cusp_unit k a h

noncomputable def ev0C : polySubring k ⧸ Iq k (qC k) →+* k :=
  Ideal.Quotient.lift (Iq k (qC k)) ((evalRingHom 0).comp (eP k).symm.toRingHom)
    (fun b hb => by
      rw [mem_Iq, dvd_qC] at hb
      exact hb.1)

theorem ev0C_mk (b : polySubring k) :
    ev0C k (Ideal.Quotient.mk _ b) = ((eP k).symm b).eval 0 := rfl

noncomputable def Dk (b : polySubring k) : k := ((eP k).symm b).derivative.eval 0

theorem Dk_congr (b b' : polySubring k)
    (h : Ideal.Quotient.mk (Iq k (qC k)) b = Ideal.Quotient.mk (Iq k (qC k)) b') :
    Dk k b = Dk k b' := by
  rw [Ideal.Quotient.eq, mem_Iq, dvd_qC] at h
  have := h.2
  simp only [map_sub, derivative_sub, eval_sub] at this
  show ((eP k).symm b).derivative.eval 0 = ((eP k).symm b').derivative.eval 0
  exact sub_eq_zero.1 this

theorem Dk_mul (b b' : polySubring k) :
    Dk k (b * b') = Dk k b * ((eP k).symm b').eval 0 + ((eP k).symm b).eval 0 * Dk k b' := by
  unfold Dk
  simp [derivative_mul]

theorem E_ne (u : (polySubring k ⧸ Iq k (qC k))ˣ) :
    ((eP k).symm (lb (Iq k (qC k)) u)).eval 0 ≠ 0 := by
  intro h0
  have h1 : ev0C k (u : polySubring k ⧸ Iq k (qC k)) = 0 := by
    rw [← lb_spec (Iq k (qC k)) u, ev0C_mk]; exact h0
  have h2 := u.isUnit.map (ev0C k)
  rw [h1] at h2
  exact not_isUnit_zero h2

theorem E_congr (b b' : polySubring k)
    (h : Ideal.Quotient.mk (Iq k (qC k)) b = Ideal.Quotient.mk (Iq k (qC k)) b') :
    ((eP k).symm b).eval 0 = ((eP k).symm b').eval 0 := by
  rw [← ev0C_mk, ← ev0C_mk, h]

noncomputable def psiC : (polySubring k ⧸ Iq k (qC k))ˣ →* Multiplicative k where
  toFun u := Multiplicative.ofAdd (Dk k (lb (Iq k (qC k)) u) /
    ((eP k).symm (lb (Iq k (qC k)) u)).eval 0)
  map_one' := by
    have h : Ideal.Quotient.mk (Iq k (qC k)) (lb (Iq k (qC k)) 1) = Ideal.Quotient.mk _ 1 := by
      rw [lb_spec]; simp
    rw [Dk_congr k _ _ h]
    simp [Dk]
  map_mul' u v := by
    have h : Ideal.Quotient.mk (Iq k (qC k)) (lb (Iq k (qC k)) (u * v)) =
        Ideal.Quotient.mk _ (lb (Iq k (qC k)) u * lb (Iq k (qC k)) v) := by
      rw [map_mul, lb_spec, lb_spec, lb_spec]; rfl
    rw [Dk_congr k _ _ h, E_congr k _ _ h, Dk_mul, ← ofAdd_add]
    congr 1
    have hu := E_ne k u
    have hv := E_ne k v
    rw [map_mul, eval_mul]
    field_simp

theorem psiC_one_iff (u : (polySubring k ⧸ Iq k (qC k))ˣ) :
    psiC k u = 1 ↔ Dk k (lb (Iq k (qC k)) u) = 0 := by
  show Multiplicative.ofAdd _ = 1 ↔ _
  rw [ofAdd_eq_one, div_eq_zero_iff]
  have := E_ne k u
  tauto

theorem ker_C : (psiC k).ker = conductorSubgroup (hC k) (Iq k (qC k)) := by
  apply le_antisymm
  · intro u hu
    rw [MonoidHom.mem_ker, psiC_one_iff] at hu
    have hb := lb_spec (Iq k (qC k)) u
    set b := lb (Iq k (qC k)) u
    set g := (eP k).symm b with hgdef
    let a : cuspidalSubring k := ⟨algebraMap _ _ g, mem_cusp k g hu⟩
    have hab : Subring.inclusion (hC k) a = b := Subtype.ext (by
      show algebraMap _ _ g = (b : FractionRing k[X])
      rw [val_eq k b])
    have hunit := cusp_unit k a (by rw [hab]; exact E_ne k u)
    apply Subgroup.mem_sup_right
    refine ⟨hunit.unit, Units.ext ?_⟩
    simp only [Units.coe_map, IsUnit.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Ideal.Quotient.lift_mk, RingHom.comp_apply]
    rw [hab, hb]
  · refine sup_le ?_ ?_
    · rintro _ ⟨ξ, rfl⟩
      rw [MonoidHom.mem_ker, psiC_one_iff]
      obtain ⟨r, hr⟩ := units_poly k ξ
      rw [Dk_congr k _ (ξ : polySubring k) (by rw [lb_spec]; rfl)]
      simp [Dk, hr]
    · rintro _ ⟨α, rfl⟩
      rw [MonoidHom.mem_ker, psiC_one_iff]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
        (α : cuspidalSubring k ⧸ (Iq k (qC k)).comap (Subring.inclusion (hC k)))
      rw [Dk_congr k _ (Subring.inclusion (hC k) a)]
      · exact cusp_der k a
      · rw [lb_spec]
        simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
        rw [← ha, Ideal.Quotient.lift_mk, RingHom.comp_apply]

theorem surj_C : Function.Surjective (psiC k) := by
  intro m
  set l := Multiplicative.toAdd m
  let g : k[X] := 1 + C l * X
  let h : k[X] := 1 - C l * X
  have hgh : qC k ∣ g * h - 1 := by
    rw [dvd_qC]
    simp only [g, h, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one, derivative_sub,
      derivative_mul, derivative_add, derivative_one, derivative_C, derivative_X]
    constructor <;> (simp; try ring)
  have hu := mk_unit_of k (qC k) g h hgh
  refine ⟨hu.unit, ?_⟩
  have hc : Ideal.Quotient.mk (Iq k (qC k)) (lb (Iq k (qC k)) hu.unit) =
      Ideal.Quotient.mk _ (eP k g) := by
    rw [lb_spec]; rfl
  show Multiplicative.ofAdd _ = m
  rw [Dk_congr k _ _ hc, E_congr k _ _ hc]
  unfold Dk
  rw [RingEquiv.symm_apply_apply]
  simp [g, l]

theorem cusp_iso : Nonempty (Multiplicative k ≃* (picPullback (hC k)).ker) := by
  obtain ⟨f, hf, hker⟩ := part1 (hC k) (Iq k (qC k)) (hIA_C k) (local_C k)
  exact iso_of f hf (psiC k) (surj_C k) (hker.trans (ker_C k).symm)

end Cusp

theorem fin_of_iso {G H : Type*} [Monoid G] [Monoid H] (φ : G ≃* H) (x : G)
    (h : IsOfFinOrder (φ x)) : IsOfFinOrder x := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, φ.injective (by rw [map_pow, hp, map_one])⟩

theorem nodal_Q : ¬ IsMulTorsion (picPullback (hN ℚ)).ker := by
  intro ht
  obtain ⟨φ⟩ := nodal_iso ℚ
  have h2 := fin_of_iso φ (Units.mk0 (2 : ℚ) two_ne_zero) (ht _)
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h2
  have := congrArg Units.val hp
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
  have h3 : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  linarith

theorem cusp_char0 (k : Type*) [Field k] [CharZero k] :
    ¬ IsMulTorsion (picPullback (hC k)).ker := by
  intro ht
  obtain ⟨φ⟩ := cusp_iso k
  have h2 := fin_of_iso φ (Multiplicative.ofAdd (1 : k)) (ht _)
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h2
  have := congrArg Multiplicative.toAdd hp
  simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at this
  omega

theorem cusp_charp (k : Type*) [Field k] (p : ℕ) [CharP k p] (hp : 0 < p) :
    (∀ g : (picPullback (hC k)).ker, g ^ p = 1) ∧ IsMulTorsion (picPullback (hC k)).ker := by
  obtain ⟨φ⟩ := cusp_iso k
  have key : ∀ g : (picPullback (hC k)).ker, g ^ p = 1 := by
    intro g
    obtain ⟨m, rfl⟩ := φ.surjective g
    rw [← map_pow]
    have : m ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero]
    rw [this, map_one]
  exact ⟨key, fun g => isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp, key g⟩⟩

end OMA.X420572

theorem OMA.solution : type_of% @OMA.S_mo_420572.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ A B hAB I hIA hloc
    exact OMA.X420572.part1 hAB I hIA hloc
  · intro K _ A g
    exact OMA.X420572.part2a A g
  · intro K _ A B hAB I hIA hloc ht
    exact OMA.X420572.part2b hAB I hIA hloc ht
  · intro k _
    exact OMA.X420572.nodal_iso k
  · exact OMA.X420572.nodal_Q
  · intro k _
    exact OMA.X420572.cusp_iso k
  · intro k _ _
    exact OMA.X420572.cusp_char0 k
  · intro k _ p _ hp
    exact OMA.X420572.cusp_charp k p hp
