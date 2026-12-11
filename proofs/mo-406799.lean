import OMAStatements.S_mo_406799
import Mathlib

namespace OMA.S_mo_406799

open PresentedGroup

theorem toGroup_mk {α G : Type*} [Group G] {rels : Set (FreeGroup α)} {f : α → G}
    (h : ∀ r ∈ rels, FreeGroup.lift f r = 1) (w : FreeGroup α) :
    PresentedGroup.toGroup h (PresentedGroup.mk rels w) = FreeGroup.lift f w := by
  have : (PresentedGroup.toGroup h).comp (PresentedGroup.mk rels) = FreeGroup.lift f := by
    apply FreeGroup.ext_hom
    intro x
    show PresentedGroup.toGroup h (PresentedGroup.of x) = FreeGroup.lift f (FreeGroup.of x)
    rw [PresentedGroup.toGroup.of, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun this w

section hnn
variable (H : Type*) [Group H] (A B : Subgroup H) (φ : A ≃* B)

def hnnι : H →* HNNGroup H A B φ :=
  MonoidHom.mk' (fun h => PresentedGroup.of (some h)) (fun a b => by
    have := PresentedGroup.one_of_mem (rels := hnnRels H A B φ) (Or.inl ⟨a, b, rfl⟩)
    simp only [map_mul, map_inv] at this
    exact (mul_inv_eq_one.1 this).symm)

theorem hnnι_apply (h : H) : hnnι H A B φ h = PresentedGroup.of (some h) := rfl

theorem hnn_conj (a : A) :
    hnnStable φ * hnnι H A B φ a.1 * (hnnStable φ)⁻¹ = hnnι H A B φ (φ a).1 := by
  have := PresentedGroup.one_of_mem (rels := hnnRels H A B φ) (Or.inr ⟨a, rfl⟩)
  simp only [map_mul, map_inv] at this
  exact mul_inv_eq_one.1 this

def toM : HNNGroup H A B φ →* HNNExtension H A B φ :=
  PresentedGroup.toGroup (f := fun o => Option.elim o HNNExtension.t HNNExtension.of) (by
    rintro r (⟨h1, h2, rfl⟩ | ⟨a, rfl⟩)
    · simp
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim]
      rw [HNNExtension.t_mul_of]
      group)

theorem toM_ι (h : H) : toM H A B φ (hnnι H A B φ h) = HNNExtension.of h := by
  rw [hnnι_apply, toM, PresentedGroup.toGroup.of]
  rfl

theorem hnnι_inj : Function.Injective (hnnι H A B φ) := by
  intro a b hab
  apply HNNExtension.of_injective (A := A) (B := B) (φ := φ)
  rw [← toM_ι, ← toM_ι, hab]

end hnn

noncomputable def cycEquiv {K : Type*} [Group K] (x : K) (hx : HasInfiniteOrder x) :
    Multiplicative ℤ ≃* Subgroup.closure ({x} : Set K) :=
  MulEquiv.ofBijective (zpowersHom _ ⟨x, Subgroup.subset_closure rfl⟩) (by
    constructor
    · intro p q hpq
      have h1 : x ^ (Multiplicative.toAdd p) = x ^ (Multiplicative.toAdd q) := by
        have := congrArg Subtype.val hpq
        simpa using this
      by_contra hne
      have hne' : Multiplicative.toAdd p - Multiplicative.toAdd q ≠ 0 := by
        intro h0; apply hne
        exact Multiplicative.toAdd.injective (by omega)
      apply hx _ hne'
      rw [zpow_sub, h1, mul_inv_cancel]
    · rintro ⟨y, hy⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.1 hy
      exact ⟨Multiplicative.ofAdd n, Subtype.ext (by simp)⟩)

theorem cycEquiv_apply {K : Type*} [Group K] (x : K) (hx : HasInfiniteOrder x)
    (n : Multiplicative ℤ) : (cycEquiv x hx n : K) = x ^ (Multiplicative.toAdd n) := by
  show ((zpowersHom (Subgroup.closure ({x} : Set K)) ⟨x, Subgroup.subset_closure rfl⟩ n :
    Subgroup.closure ({x} : Set K)) : K) = _
  simp

section orb
variable (g' k : ℕ) (m : Fin k → ℕ)

abbrev Cut := CutOrbifoldGroup g' k m
abbrev Orb := OrbifoldGroup g' k m

def chiF : CutGen g' k → Multiplicative ℤ
  | .a0 => Multiplicative.ofAdd 1
  | _ => 1

def chi : Cut g' k m →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := chiF g' k) (by
    rintro r ⟨j, rfl⟩
    simp [chiF])

theorem lift_cutTail {G : Type*} [Group G] (f : CutGen g' k → G) :
    FreeGroup.lift f (cutTailWord g' k) =
      ((List.finRange g').map (fun i => f (.a i) * f (.b i) * (f (.a i))⁻¹ * (f (.b i))⁻¹)).prod *
      ((List.finRange k).map (fun j => f (.c j))).prod := by
  simp [cutTailWord, map_list_prod, List.map_map, Function.comp_def, fgComm]

theorem lift_orbTail {G : Type*} [Group G] (f : OrbGen g' k → G) :
    FreeGroup.lift f (orbTailWord g' k) =
      ((List.finRange g').map (fun i => f (.a i) * f (.b i) * (f (.a i))⁻¹ * (f (.b i))⁻¹)).prod *
      ((List.finRange k).map (fun j => f (.c j))).prod := by
  simp [orbTailWord, map_list_prod, List.map_map, Function.comp_def, fgComm]

theorem chi_W : chi g' k m (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)) = 1 := by
  change chi g' k m (PresentedGroup.mk _ (cutTailWord g' k)) = 1
  rw [chi, toGroup_mk, lift_cutTail]
  simp [chiF]

theorem inf_of_chi {x : Cut g' k m} (hx : chi g' k m x = Multiplicative.ofAdd (-1)) :
    HasInfiniteOrder x := by
  intro n hn h1
  have := congrArg (chi g' k m) h1
  rw [map_zpow, hx, map_one] at this
  apply hn
  have h2 : Multiplicative.toAdd ((Multiplicative.ofAdd (-1 : ℤ)) ^ n) = 0 := by rw [this]; rfl
  simp at h2
  exact h2

theorem u_inf : HasInfiniteOrder (cutLeft g' k m) := by
  apply inf_of_chi
  show chi g' k m (PresentedGroup.of .a0)⁻¹ = _
  rw [map_inv, chi, PresentedGroup.toGroup.of]
  rfl

theorem v_inf : HasInfiniteOrder (cutRight g' k m) := by
  apply inf_of_chi
  show chi g' k m ((PresentedGroup.of .a0)⁻¹ * (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))⁻¹) = _
  rw [map_mul, map_inv, map_inv, chi_W, chi, PresentedGroup.toGroup.of]
  rfl

def cutToOrbHom : Cut g' k m →* Orb g' k m :=
  PresentedGroup.toGroup (f := fun x => PresentedGroup.of (cutToOrbGen x)) (by
    rintro r ⟨j, rfl⟩
    simp only [map_pow, FreeGroup.lift_apply_of]
    exact PresentedGroup.one_of_mem (rels := orbRels g' k m) (Or.inr ⟨j, by simp [cutToOrbGen]⟩))

theorem cutToOrb_of (x : CutGen g' k) :
    cutToOrbHom g' k m (PresentedGroup.of x) = PresentedGroup.of (cutToOrbGen x) :=
  PresentedGroup.toGroup.of _

theorem cutToOrb_W : cutToOrbHom g' k m (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)) =
    PresentedGroup.mk _ (orbTailWord g' k) := by
  change cutToOrbHom g' k m (PresentedGroup.mk _ (cutTailWord g' k)) = _
  rw [cutToOrbHom, toGroup_mk, lift_cutTail]
  rw [show PresentedGroup.mk (orbRels g' k m) (orbTailWord g' k) =
    FreeGroup.lift (fun x => (PresentedGroup.of x : Orb g' k m)) (orbTailWord g' k) from ?_]
  · rw [lift_orbTail]; rfl
  · have : PresentedGroup.mk (orbRels g' k m) = FreeGroup.lift (fun x => (PresentedGroup.of x : Orb g' k m)) :=
      FreeGroup.ext_hom _ _ (fun x => by rw [FreeGroup.lift_apply_of]; rfl)
    rw [this]

end orb

theorem part2 (g' k : ℕ) (m : Fin k → ℕ) (hm : ∀ j : Fin k, 2 ≤ m j) :
      let u := cutLeft g' k m
      let v := cutRight g' k m
      HasInfiniteOrder u ∧
      HasInfiniteOrder v ∧
      ∃ (φ : Subgroup.closure ({u} : Set (CutOrbifoldGroup g' k m)) ≃*
             Subgroup.closure ({v} : Set (CutOrbifoldGroup g' k m)))
        (cutToOrb : CutOrbifoldGroup g' k m →* OrbifoldGroup g' k m)
        (e : OrbifoldGroup g' k m ≃*
             HNNGroup (CutOrbifoldGroup g' k m)
               (Subgroup.closure {u}) (Subgroup.closure {v}) φ),
        (φ ⟨u, Subgroup.subset_closure rfl⟩).1 = v ∧
        (∀ x : CutGen g' k,
          cutToOrb (PresentedGroup.of x) = PresentedGroup.of (cutToOrbGen x)) ∧
        Function.Injective cutToOrb ∧
        (∀ h : CutOrbifoldGroup g' k m,
          e (cutToOrb h) = PresentedGroup.of (some h)) ∧
        e (PresentedGroup.of .b0) = hnnStable φ ∧
        (∀ j : Fin k,
          HasExactOrder (PresentedGroup.of (rels := orbRels g' k m) (.c j)) (m j)) := by
  intro u v
  have hu := u_inf g' k m
  have hv := v_inf g' k m
  let eu := cycEquiv u hu
  let ev := cycEquiv v hv
  let φ := eu.symm.trans ev
  have hφu : (φ ⟨u, Subgroup.subset_closure rfl⟩).1 = v := by
    have h1 : eu (Multiplicative.ofAdd 1) = ⟨u, Subgroup.subset_closure rfl⟩ :=
      Subtype.ext (by rw [cycEquiv_apply]; simp)
    show (ev (eu.symm ⟨u, Subgroup.subset_closure rfl⟩) : Cut g' k m) = v
    rw [← h1, MulEquiv.symm_apply_apply, cycEquiv_apply]
    simp
  have hφpow : ∀ (n : ℤ) (ha : u ^ n ∈ Subgroup.closure ({u} : Set (Cut g' k m))),
      (φ ⟨u ^ n, ha⟩ : Cut g' k m) = v ^ n := by
    intro n ha
    have h1 : eu (Multiplicative.ofAdd n) = ⟨u ^ n, ha⟩ :=
      Subtype.ext (by rw [cycEquiv_apply]; simp)
    show (ev (eu.symm ⟨u ^ n, ha⟩) : Cut g' k m) = v ^ n
    rw [← h1, MulEquiv.symm_apply_apply, cycEquiv_apply]
    simp
  let cto := cutToOrbHom g' k m
  let ι := hnnι (Cut g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ
  let t := hnnStable φ
  have hconj := hnn_conj (Cut g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ
  -- the key conjugation identity in the HNN group
  have key : t * (ι (PresentedGroup.of .a0))⁻¹ * t⁻¹ =
      (ι (PresentedGroup.of .a0))⁻¹ * (ι (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)))⁻¹ := by
    have h0 := hconj ⟨u, Subgroup.subset_closure rfl⟩
    rw [hφu] at h0
    have h1 : t * ι ((PresentedGroup.of .a0)⁻¹) * t⁻¹ = ι ((PresentedGroup.of .a0)⁻¹ *
        (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))⁻¹) := h0
    rw [map_inv, map_mul, map_inv, map_inv] at h1
    exact h1
  let f0 : OrbGen g' k → HNNGroup (Cut g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ
    | .a0 => ι (PresentedGroup.of .a0)
    | .b0 => t
    | .a i => ι (PresentedGroup.of (.a i))
    | .b i => ι (PresentedGroup.of (.b i))
    | .c j => ι (PresentedGroup.of (.c j))
  have hW : FreeGroup.lift f0 (orbTailWord g' k) = ι (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)) := by
    rw [lift_orbTail]
    change _ = ι (PresentedGroup.mk _ (cutTailWord g' k))
    have : ι.comp (PresentedGroup.mk _) =
        FreeGroup.lift (fun x => ι (PresentedGroup.of x)) := FreeGroup.ext_hom _ _ (fun x => rfl)
    rw [← MonoidHom.comp_apply, this, lift_cutTail]
  let fwd : Orb g' k m →* HNNGroup (Cut g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ :=
    PresentedGroup.toGroup (f := f0) (by
      rintro r (rfl | ⟨j, rfl⟩)
      · rw [map_mul, hW]
        simp only [fgComm, map_mul, map_inv, FreeGroup.lift_apply_of]
        show ι (PresentedGroup.of .a0) * t * (ι (PresentedGroup.of .a0))⁻¹ * t⁻¹ *
          ι (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)) = 1
        calc ι (PresentedGroup.of .a0) * t * (ι (PresentedGroup.of .a0))⁻¹ * t⁻¹ *
              ι (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))
            = ι (PresentedGroup.of .a0) * (t * (ι (PresentedGroup.of .a0))⁻¹ * t⁻¹) *
              ι (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)) := by group
          _ = 1 := by rw [key]; group
      · simp only [map_pow, FreeGroup.lift_apply_of]
        show (ι (PresentedGroup.of (.c j))) ^ m j = 1
        rw [← map_pow]
        have : (PresentedGroup.of (rels := cutRels g' k m) (.c j)) ^ m j = 1 := by
          have := PresentedGroup.one_of_mem (rels := cutRels g' k m) ⟨j, rfl⟩
          rw [map_pow] at this; exact this
        rw [this, map_one])
  -- relation in Orb
  have orbRel : (PresentedGroup.of (rels := orbRels g' k m) .b0) *
      (PresentedGroup.of .a0)⁻¹ * (PresentedGroup.of .b0)⁻¹ =
      (PresentedGroup.of .a0)⁻¹ * (PresentedGroup.mk _ (orbTailWord g' k))⁻¹ := by
    have R := PresentedGroup.one_of_mem (rels := orbRels g' k m) (Or.inl rfl)
    simp only [fgComm, map_mul, map_inv] at R
    change PresentedGroup.of .a0 * PresentedGroup.of .b0 * (PresentedGroup.of .a0)⁻¹ *
      (PresentedGroup.of .b0)⁻¹ * PresentedGroup.mk _ (orbTailWord g' k) = 1 at R
    calc (PresentedGroup.of (rels := orbRels g' k m) .b0) * (PresentedGroup.of .a0)⁻¹ *
          (PresentedGroup.of .b0)⁻¹
        = (PresentedGroup.of .a0)⁻¹ * (PresentedGroup.of .a0 * PresentedGroup.of .b0 *
            (PresentedGroup.of .a0)⁻¹ * (PresentedGroup.of .b0)⁻¹ *
            PresentedGroup.mk _ (orbTailWord g' k)) *
            (PresentedGroup.mk _ (orbTailWord g' k))⁻¹ := by group
      _ = _ := by rw [R]; group
  have conjBase : (PresentedGroup.of (rels := orbRels g' k m) .b0) * cto u *
      (PresentedGroup.of .b0)⁻¹ = cto v := by
    show PresentedGroup.of .b0 * cto ((PresentedGroup.of .a0)⁻¹) * (PresentedGroup.of .b0)⁻¹ =
      cto ((PresentedGroup.of .a0)⁻¹ * (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))⁻¹)
    rw [map_inv, map_mul, map_inv, map_inv, cutToOrb_of, cutToOrb_W]
    exact orbRel
  let f1 : Option (Cut g' k m) → Orb g' k m
    | some h => cto h
    | none => PresentedGroup.of .b0
  let bwd : HNNGroup (Cut g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ →* Orb g' k m :=
    PresentedGroup.toGroup (f := f1) (by
      rintro r (⟨h1, h2, rfl⟩ | ⟨a, rfl⟩)
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        show cto h1 * cto h2 * (cto (h1 * h2))⁻¹ = 1
        rw [map_mul]; group
      · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
        show PresentedGroup.of .b0 * cto a.1 * (PresentedGroup.of .b0)⁻¹ * (cto (φ a).1)⁻¹ = 1
        obtain ⟨a, ha⟩ := a
        obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.1 ha
        show PresentedGroup.of .b0 * cto (u ^ n) * (PresentedGroup.of .b0)⁻¹ * (cto (φ ⟨u ^ n, ha⟩).1)⁻¹ = 1
        rw [hφpow n ha, map_zpow cto u n, map_zpow cto v n, ← conjBase, conj_zpow]
        group)
  have hfc : fwd.comp cto = ι := by
    apply PresentedGroup.ext
    intro x
    cases x <;> rfl
  have hbf : bwd.comp fwd = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    cases x <;> rfl
  have hfb : fwd.comp bwd = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    cases x with
    | none => rfl
    | some h =>
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      have hb : bwd (PresentedGroup.of (some h)) = cto h := PresentedGroup.toGroup.of _
      rw [hb]
      exact DFunLike.congr_fun hfc h
  let e := MonoidHom.toMulEquiv fwd bwd hbf hfb
  have hinj : Function.Injective cto := by
    intro a b hab
    apply hnnι_inj (Cut g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ
    have h2 : (fwd.comp cto) a = (fwd.comp cto) b := by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hab]
    rw [hfc] at h2
    exact h2
  refine ⟨u_inf g' k m, v_inf g' k m, φ, cto, e, hφu, cutToOrb_of g' k m, hinj, ?_, rfl, ?_⟩
  · intro h
    exact DFunLike.congr_fun hfc h
  · intro j
    refine ⟨?_, fun r hr hrm h1 => ?_⟩
    · have := PresentedGroup.one_of_mem (rels := orbRels g' k m) (Or.inr ⟨j, rfl⟩)
      rw [map_pow] at this; exact this
    · -- pull back to the cut group and map to ZMod (m j)
      have h2 : (PresentedGroup.of (rels := cutRels g' k m) (.c j)) ^ r = 1 := by
        apply hinj
        rw [map_pow, map_one, cutToOrb_of]
        exact h1
      let ψF : CutGen g' k → Multiplicative (ZMod (m j))
        | .c i => if i = j then Multiplicative.ofAdd 1 else 1
        | _ => 1
      let ψ : Cut g' k m →* Multiplicative (ZMod (m j)) :=
        PresentedGroup.toGroup (f := ψF) (by
          rintro s ⟨i, rfl⟩
          simp only [map_pow, FreeGroup.lift_apply_of]
          show ψF (.c i) ^ m i = 1
          by_cases hij : i = j
          · subst hij
            simp only [ψF, if_true]
            rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]
            rfl
          · simp [ψF, hij])
      have h3 := congrArg ψ h2
      rw [map_pow, map_one] at h3
      rw [show ψ (PresentedGroup.of (.c j)) = ψF (.c j) from PresentedGroup.toGroup.of _] at h3
      rw [show ψF (.c j) = Multiplicative.ofAdd 1 from if_pos rfl] at h3
      rw [← ofAdd_nsmul, nsmul_one] at h3
      have h4 : ((r : ℕ) : ZMod (m j)) = 0 := by
        have := congrArg Multiplicative.toAdd h3
        simpa using this
      rw [ZMod.natCast_eq_zero_iff] at h4
      exact absurd (Nat.le_of_dvd hr h4) (by omega)

end OMA.S_mo_406799

open OMA.S_mo_406799 in
/-- Map the presented HNN group onto Mathlib's HNNExtension to get injectivity of the base; infinite order via a homomorphism to Z; the orbifold group is identified with the HNN extension of the cut group by explicit inverse homomorphisms using the surface relation; cone points keep exact order through the injective cut group and a map to ZMod. -/
theorem OMA.solution : type_of% @OMA.S_mo_406799.main := by
  refine ⟨fun H _ A B φ => ⟨hnnι H A B φ, hnnι_apply H A B φ, hnnι_inj H A B φ,
    hnn_conj H A B φ⟩, fun g' k m hm => part2 g' k m hm⟩
