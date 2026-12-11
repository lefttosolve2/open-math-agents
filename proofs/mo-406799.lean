import OMAStatements.S_mo_406799

namespace OMA.S_mo_406799_Proof

private lemma fgLift_of {α G : Type*} [Group G] (f : α → G) (x : α) :
    FreeGroup.lift f (FreeGroup.of x) = f x := by
  simp

private lemma presentedGroup_hom_ext {α G : Type*} [Group G] {rels : Set (FreeGroup α)}
    {f g : PresentedGroup rels →* G}
    (h : ∀ x : α, f (PresentedGroup.of x) = g (PresentedGroup.of x)) :
    ∀ y : PresentedGroup rels, f y = g y := by
  have hmk : ∀ w : FreeGroup α,
      (f.comp (PresentedGroup.mk rels)) w = (g.comp (PresentedGroup.mk rels)) w := by
    intro w
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · exact (map_one _).trans (map_one _).symm
    · intro x; exact h x
    · intro x hx
      rw [map_inv, map_inv, hx]
    · intro u v hu hv
      rw [map_mul, map_mul, hu, hv]
  intro y
  exact QuotientGroup.induction_on y hmk

open OMA.S_mo_406799

/-! ### Part 1: General Higman–Neumann–Neumann Embedding Theorem -/

section HNN

variable {H : Type*} [Group H] {A B : Subgroup H} (φ : A ≃* B)

private lemma presentedGroup_rel_eq_one {α : Type*} {rels : Set (FreeGroup α)}
    {r : FreeGroup α} (hr : r ∈ rels) :
    PresentedGroup.mk rels r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

private lemma hnn_mul_rel (h₁ h₂ : H) :
    (PresentedGroup.of (rels := hnnRels H A B φ) (some h₁)) *
    (PresentedGroup.of (rels := hnnRels H A B φ) (some h₂)) =
    PresentedGroup.of (rels := hnnRels H A B φ) (some (h₁ * h₂)) := by
  have hmem : FreeGroup.of (some h₁) * FreeGroup.of (some h₂) *
      (FreeGroup.of (some (h₁ * h₂)))⁻¹ ∈ hnnRels H A B φ :=
    Or.inl ⟨h₁, h₂, rfl⟩
  have h1 := presentedGroup_rel_eq_one hmem
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

private def hnnIncl : H →* HNNGroup H A B φ where
  toFun h := PresentedGroup.of (some h)
  map_one' := by
    have h := hnn_mul_rel φ (1 : H) 1
    rw [one_mul] at h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  map_mul' h₁ h₂ := (hnn_mul_rel φ h₁ h₂).symm

private lemma hnn_conj_rel (a : A) :
    hnnStable φ * hnnIncl φ a.1 * (hnnStable φ)⁻¹ = hnnIncl φ (φ a).1 := by
  have hmem : FreeGroup.of none * FreeGroup.of (some a.1) *
      (FreeGroup.of none)⁻¹ * (FreeGroup.of (some (φ a).1))⁻¹ ∈ hnnRels H A B φ :=
    Or.inr ⟨a, rfl⟩
  have h1 := presentedGroup_rel_eq_one hmem
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

/-! #### Van der Waerden / Britton Action on HNN-Reduced Words -/

private def rcoset (K : Subgroup H) (h : H) : Set H :=
  { x | x * h⁻¹ ∈ K }

private lemma mem_rcoset_self (K : Subgroup H) (h : H) : h ∈ rcoset K h := by
  change h * h⁻¹ ∈ K
  rw [mul_inv_cancel]
  exact K.one_mem

private lemma rcoset_mul_left (K : Subgroup H) {k : H} (hk : k ∈ K) (h : H) :
    rcoset K (k * h) = rcoset K h := by
  ext x
  change x * (k * h)⁻¹ ∈ K ↔ x * h⁻¹ ∈ K
  rw [mul_inv_rev, ← mul_assoc]
  constructor
  · intro hx
    have := K.mul_mem hx hk
    simpa [mul_assoc] using this
  · intro hx
    exact K.mul_mem hx (K.inv_mem hk)

private noncomputable def setRep (S : Set H) : H :=
  letI := Classical.propDecidable
  if (1 : H) ∈ S then 1 else if hS : S.Nonempty then Classical.choose hS else 1

private noncomputable def cosetRep (K : Subgroup H) (h : H) : H :=
  setRep (rcoset K h)

private lemma cosetRep_mem (K : Subgroup H) (h : H) :
    cosetRep K h ∈ rcoset K h := by
  unfold cosetRep setRep
  let _ := Classical.propDecidable
  have hne : (rcoset K h).Nonempty := ⟨h, mem_rcoset_self K h⟩
  split_ifs with h1
  · exact h1
  · exact Classical.choose_spec hne

private lemma cosetRep_mul_left (K : Subgroup H) {k : H} (hk : k ∈ K) (h : H) :
    cosetRep K (k * h) = cosetRep K h :=
  congrArg setRep (rcoset_mul_left K hk h)

private lemma cosetRep_eq_one_iff (K : Subgroup H) (h : H) :
    cosetRep K h = 1 ↔ h ∈ K := by
  constructor
  · intro heq
    have hm := cosetRep_mem K h
    rw [heq] at hm
    change 1 * h⁻¹ ∈ K at hm
    rw [one_mul] at hm
    simpa using K.inv_mem hm
  · intro hh
    unfold cosetRep setRep
    let _ := Classical.propDecidable
    have h1 : (1 : H) ∈ rcoset K h := by
      change 1 * h⁻¹ ∈ K
      rw [one_mul]
      exact K.inv_mem hh
    simp [h1]

private noncomputable def cosetCoeff (K : Subgroup H) (h : H) : K :=
  ⟨h * (cosetRep K h)⁻¹, by
    have hm := cosetRep_mem K h
    change cosetRep K h * h⁻¹ ∈ K at hm
    simpa [mul_inv_rev] using K.inv_mem hm⟩

private lemma cosetCoeff_mul_rep (K : Subgroup H) (h : H) :
    (cosetCoeff K h).1 * cosetRep K h = h := by
  change h * (cosetRep K h)⁻¹ * cosetRep K h = h
  rw [inv_mul_cancel_right]

private lemma cosetRep_idem (K : Subgroup H) (h : H) :
    cosetRep K (cosetRep K h) = cosetRep K h := by
  have h1 := cosetRep_mul_left K (cosetCoeff K h).2 (cosetRep K h)
  rw [cosetCoeff_mul_rep K h] at h1
  exact h1.symm

private lemma cosetCoeff_mul_left (K : Subgroup H) (k : K) (h : H) :
    cosetCoeff K (k.1 * h) = k * cosetCoeff K h := by
  apply Subtype.ext
  change k.1 * h * (cosetRep K (k.1 * h))⁻¹ = k.1 * (h * (cosetRep K h)⁻¹)
  rw [cosetRep_mul_left K k.2 h, mul_assoc]

private lemma cosetCoeff_mul_rep_fixed (K : Subgroup H) (k : K) {r : H}
    (hr : cosetRep K r = r) :
    cosetCoeff K (k.1 * r) = k := by
  apply Subtype.ext
  change k.1 * r * (cosetRep K (k.1 * r))⁻¹ = k.1
  rw [cosetRep_mul_left K k.2 r, hr, mul_inv_cancel_right]

private def IsValidTail (A B : Subgroup H) : List (Bool × H) → Prop
  | [] => True
  | (true, r) :: rest =>
      cosetRep A r = r ∧ IsValidTail A B rest ∧
      ∀ r' rest', rest = (false, r') :: rest' → r ≠ 1
  | (false, r) :: rest =>
      cosetRep B r = r ∧ IsValidTail A B rest ∧
      ∀ r' rest', rest = (true, r') :: rest' → r ≠ 1

private abbrev HNNWord (A B : Subgroup H) :=
  { p : H × List (Bool × H) // IsValidTail A B p.2 }

private noncomputable def actH (g : H) (w : HNNWord A B) : HNNWord A B :=
  ⟨(g * w.1.1, w.1.2), w.2⟩

private noncomputable def actT (w : HNNWord A B) : HNNWord A B :=
  letI := Classical.propDecidable
  match w with
  | ⟨(h, []), hw⟩ =>
      ⟨((φ (cosetCoeff A h)).1, (true, cosetRep A h) :: []),
        ⟨cosetRep_idem A h, hw, fun _ _ hrest => by cases hrest⟩⟩
  | ⟨(h, (true, r) :: rest), hw⟩ =>
      ⟨((φ (cosetCoeff A h)).1, (true, cosetRep A h) :: (true, r) :: rest),
        ⟨cosetRep_idem A h, hw, fun _ _ hrest => by cases hrest⟩⟩
  | ⟨(h, (false, r) :: rest), hw⟩ =>
      if hA : h ∈ A then
        ⟨((φ ⟨h, hA⟩).1 * r, rest), hw.2.1⟩
      else
        ⟨((φ (cosetCoeff A h)).1, (true, cosetRep A h) :: (false, r) :: rest),
          ⟨cosetRep_idem A h, hw, fun _ _ _ h1 => hA ((cosetRep_eq_one_iff A h).mp h1)⟩⟩

private noncomputable def actTinv (w : HNNWord A B) : HNNWord A B :=
  letI := Classical.propDecidable
  match w with
  | ⟨(h, []), hw⟩ =>
      ⟨((φ.symm (cosetCoeff B h)).1, (false, cosetRep B h) :: []),
        ⟨cosetRep_idem B h, hw, fun _ _ hrest => by cases hrest⟩⟩
  | ⟨(h, (false, r) :: rest), hw⟩ =>
      ⟨((φ.symm (cosetCoeff B h)).1, (false, cosetRep B h) :: (false, r) :: rest),
        ⟨cosetRep_idem B h, hw, fun _ _ hrest => by cases hrest⟩⟩
  | ⟨(h, (true, r) :: rest), hw⟩ =>
      if hB : h ∈ B then
        ⟨((φ.symm ⟨h, hB⟩).1 * r, rest), hw.2.1⟩
      else
        ⟨((φ.symm (cosetCoeff B h)).1, (false, cosetRep B h) :: (true, r) :: rest),
          ⟨cosetRep_idem B h, hw, fun _ _ _ h1 => hB ((cosetRep_eq_one_iff B h).mp h1)⟩⟩

private lemma actT_actTinv (w : HNNWord A B) : actT φ (actTinv φ w) = w := by
  let _ := Classical.propDecidable
  rcases w with ⟨⟨h, tail⟩, hw⟩
  cases tail with
  | nil =>
    simp only [actTinv, actT, (φ.symm (cosetCoeff B h)).2, ↓reduceDIte]
    apply Subtype.ext
    simp only [Prod.mk.injEq, and_true]
    change (φ (φ.symm (cosetCoeff B h))).1 * cosetRep B h = h
    rw [φ.apply_symm_apply, cosetCoeff_mul_rep B h]
  | cons hd tl =>
    rcases hd with ⟨b, r⟩
    cases b with
    | false =>
      simp only [actTinv, actT, (φ.symm (cosetCoeff B h)).2, ↓reduceDIte]
      apply Subtype.ext
      simp only [Prod.mk.injEq, and_true]
      change (φ (φ.symm (cosetCoeff B h))).1 * cosetRep B h = h
      rw [φ.apply_symm_apply, cosetCoeff_mul_rep B h]
    | true =>
      by_cases hB : h ∈ B
      · simp only [actTinv, hB, ↓reduceDIte]
        have hr : cosetRep A r = r := hw.1
        have hrep : cosetRep A ((φ.symm ⟨h, hB⟩).1 * r) = r := by
          rw [cosetRep_mul_left A (φ.symm ⟨h, hB⟩).2 r, hr]
        have hcoeff : cosetCoeff A ((φ.symm ⟨h, hB⟩).1 * r) = φ.symm ⟨h, hB⟩ :=
          cosetCoeff_mul_rep_fixed A (φ.symm ⟨h, hB⟩) hr
        cases tl with
        | nil =>
          simp only [actT]
          apply Subtype.ext
          simp only [hrep, hcoeff, φ.apply_symm_apply]
        | cons hd2 tl2 =>
          rcases hd2 with ⟨b2, r2⟩
          cases b2 with
          | true =>
            simp only [actT]
            apply Subtype.ext
            simp only [hrep, hcoeff, φ.apply_symm_apply]
          | false =>
            have hrne1 : r ≠ 1 := hw.2.2 r2 tl2 rfl
            have hnotA : (φ.symm ⟨h, hB⟩).1 * r ∉ A := by
              intro hmem
              have : cosetRep A ((φ.symm ⟨h, hB⟩).1 * r) = 1 :=
                (cosetRep_eq_one_iff A _).mpr hmem
              rw [hrep] at this
              exact hrne1 this
            simp only [actT, hnotA, ↓reduceDIte]
            apply Subtype.ext
            simp only [hrep, hcoeff, φ.apply_symm_apply]
      · simp only [actTinv, hB, ↓reduceDIte, actT, (φ.symm (cosetCoeff B h)).2]
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        change (φ (φ.symm (cosetCoeff B h))).1 * cosetRep B h = h
        rw [φ.apply_symm_apply, cosetCoeff_mul_rep B h]

private lemma actTinv_actT (w : HNNWord A B) : actTinv φ (actT φ w) = w := by
  let _ := Classical.propDecidable
  rcases w with ⟨⟨h, tail⟩, hw⟩
  cases tail with
  | nil =>
    simp only [actT, actTinv, (φ (cosetCoeff A h)).2, ↓reduceDIte]
    apply Subtype.ext
    simp only [Prod.mk.injEq, and_true]
    change (φ.symm (φ (cosetCoeff A h))).1 * cosetRep A h = h
    rw [φ.symm_apply_apply, cosetCoeff_mul_rep A h]
  | cons hd tl =>
    rcases hd with ⟨b, r⟩
    cases b with
    | true =>
      simp only [actT, actTinv, (φ (cosetCoeff A h)).2, ↓reduceDIte]
      apply Subtype.ext
      simp only [Prod.mk.injEq, and_true]
      change (φ.symm (φ (cosetCoeff A h))).1 * cosetRep A h = h
      rw [φ.symm_apply_apply, cosetCoeff_mul_rep A h]
    | false =>
      by_cases hA : h ∈ A
      · simp only [actT, hA, ↓reduceDIte]
        have hr : cosetRep B r = r := hw.1
        have hrep : cosetRep B ((φ ⟨h, hA⟩).1 * r) = r := by
          rw [cosetRep_mul_left B (φ ⟨h, hA⟩).2 r, hr]
        have hcoeff : cosetCoeff B ((φ ⟨h, hA⟩).1 * r) = φ ⟨h, hA⟩ :=
          cosetCoeff_mul_rep_fixed B (φ ⟨h, hA⟩) hr
        cases tl with
        | nil =>
          simp only [actTinv]
          apply Subtype.ext
          simp only [hrep, hcoeff, φ.symm_apply_apply]
        | cons hd2 tl2 =>
          rcases hd2 with ⟨b2, r2⟩
          cases b2 with
          | false =>
            simp only [actTinv]
            apply Subtype.ext
            simp only [hrep, hcoeff, φ.symm_apply_apply]
          | true =>
            have hrne1 : r ≠ 1 := hw.2.2 r2 tl2 rfl
            have hnotB : (φ ⟨h, hA⟩).1 * r ∉ B := by
              intro hmem
              have : cosetRep B ((φ ⟨h, hA⟩).1 * r) = 1 :=
                (cosetRep_eq_one_iff B _).mpr hmem
              rw [hrep] at this
              exact hrne1 this
            simp only [actTinv, hnotB, ↓reduceDIte]
            apply Subtype.ext
            simp only [hrep, hcoeff, φ.symm_apply_apply]
      · simp only [actT, hA, ↓reduceDIte, actTinv, (φ (cosetCoeff A h)).2]
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        change (φ.symm (φ (cosetCoeff A h))).1 * cosetRep A h = h
        rw [φ.symm_apply_apply, cosetCoeff_mul_rep A h]

private lemma actT_actH_mem (a : A) (w : HNNWord A B) :
    actT φ (actH a.1 w) = actH (φ a).1 (actT φ w) := by
  let _ := Classical.propDecidable
  rcases w with ⟨⟨h, tail⟩, hw⟩
  cases tail with
  | nil =>
    simp only [actH, actT]
    apply Subtype.ext
    simp only [cosetCoeff_mul_left A a h, map_mul, Subgroup.coe_mul, cosetRep_mul_left A a.2 h]
  | cons hd tl =>
    rcases hd with ⟨b, r⟩
    cases b with
    | true =>
      simp only [actH, actT]
      apply Subtype.ext
      simp only [cosetCoeff_mul_left A a h, map_mul, Subgroup.coe_mul, cosetRep_mul_left A a.2 h]
    | false =>
      by_cases hA : h ∈ A
      · have hAa : a.1 * h ∈ A := A.mul_mem a.2 hA
        simp only [actH, actT, hA, hAa, ↓reduceDIte]
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        have hmul : (⟨a.1 * h, hAa⟩ : A) = a * ⟨h, hA⟩ := rfl
        rw [hmul, map_mul, Subgroup.coe_mul, mul_assoc]
      · have hnotAa : a.1 * h ∉ A := fun hm => by
          have := A.mul_mem (A.inv_mem a.2) hm
          simpa [mul_assoc] using hA (by simpa [mul_assoc] using this)
        simp only [actH, actT, hA, hnotAa, ↓reduceDIte]
        apply Subtype.ext
        simp only [cosetCoeff_mul_left A a h, map_mul, Subgroup.coe_mul, cosetRep_mul_left A a.2 h]

private noncomputable def permH (g : H) : Equiv.Perm (HNNWord A B) where
  toFun := actH g
  invFun := actH g⁻¹
  left_inv w := by apply Subtype.ext; simp [actH, ← mul_assoc]
  right_inv w := by apply Subtype.ext; simp [actH, ← mul_assoc]

private noncomputable def permT : Equiv.Perm (HNNWord A B) where
  toFun := actT φ
  invFun := actTinv φ
  left_inv := actTinv_actT φ
  right_inv := actT_actTinv φ

private lemma permH_mul (h₁ h₂ : H) :
    permH (A := A) (B := B) (h₁ * h₂) = permH h₁ * permH h₂ := by
  ext w : 1
  apply Subtype.ext
  simp [permH, actH, mul_assoc]

private lemma hnnIncl_injective : Function.Injective (hnnIncl φ) := by
  let genMap : Option H → Equiv.Perm (HNNWord A B)
    | none => permT φ
    | some h => permH h
  have hrel : ∀ r ∈ hnnRels H A B φ, FreeGroup.lift genMap r = 1 := by
    intro r hr
    rcases hr with ⟨h₁, h₂, rfl⟩ | ⟨a, rfl⟩
    · simp only [map_mul, map_inv, fgLift_of, genMap]
      rw [← permH_mul, mul_inv_cancel]
    · simp only [map_mul, map_inv, fgLift_of, genMap]
      rw [mul_inv_eq_one]
      ext w : 1
      change actT φ (actH a.1 (actTinv φ w)) = actH (φ a).1 w
      rw [actT_actH_mem φ a, actT_actTinv φ]
  let act : HNNGroup H A B φ →* Equiv.Perm (HNNWord A B) := PresentedGroup.toGroup hrel
  intro h₁ h₂ heq
  have h1 : act (hnnIncl φ h₁) ⟨(1, []), trivial⟩ = act (hnnIncl φ h₂) ⟨(1, []), trivial⟩ := by
    rw [heq]
  have hval : ∀ h : H, (act (hnnIncl φ h) ⟨(1, []), trivial⟩).1.1 = h := by
    intro h
    change (PresentedGroup.toGroup hrel (PresentedGroup.of (some h)) ⟨(1, []), trivial⟩).1.1 = h
    rw [PresentedGroup.toGroup.of]
    simp [genMap, permH, actH]
  have := congrArg (fun w : HNNWord A B => w.1.1) h1
  rwa [hval h₁, hval h₂] at this

private lemma part1_hnn_embed :
    ∀ (H : Type) [Group H] (A B : Subgroup H) (φ : A ≃* B),
      ∃ ι : H →* HNNGroup H A B φ,
        (∀ h : H, ι h = PresentedGroup.of (some h)) ∧
        Function.Injective ι ∧
        (∀ a : A, hnnStable φ * ι a.1 * (hnnStable φ)⁻¹ = ι (φ a).1) :=
  fun _ _ _ _ φ => ⟨hnnIncl φ, fun _ => rfl, hnnIncl_injective φ, hnn_conj_rel φ⟩

end HNN

/-! ### Part 2–4: Orbifold Fundamental Group HNN Splitting and Exact Cone Orders -/

private lemma list_prod_map_hom {α G H : Type*} [Monoid G] [Monoid H]
    (f : G →* H) (l : List α) (g : α → G) :
    f (l.map g).prod = (l.map (fun x => f (g x))).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_prod_eq_one {α G : Type*} [Monoid G] (l : List α) (g : α → G)
    (hg : ∀ x ∈ l, g x = 1) : (l.map g).prod = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [hg x (List.mem_cons_self ..), ih (fun y hy => hg y (List.mem_cons_of_mem x hy))]

private lemma a0Count_hom (g' k : ℕ) (m : Fin k → ℕ) :
    ∃ f : CutOrbifoldGroup g' k m →* Multiplicative ℤ,
      f (PresentedGroup.of .a0) = Multiplicative.ofAdd 1 ∧
      (∀ i, f (PresentedGroup.of (.a i)) = 1) ∧
      (∀ i, f (PresentedGroup.of (.b i)) = 1) ∧
      (∀ j, f (PresentedGroup.of (.c j)) = 1) := by
  let gen : CutGen g' k → Multiplicative ℤ
    | .a0 => Multiplicative.ofAdd 1
    | .a _ => 1
    | .b _ => 1
    | .c _ => 1
  have hrel : ∀ r ∈ cutRels g' k m, FreeGroup.lift gen r = 1 := by
    rintro r ⟨j, rfl⟩
    simp [gen]
  refine ⟨PresentedGroup.toGroup hrel, ?_, ?_, ?_, ?_⟩
  · exact PresentedGroup.toGroup.of hrel
  · intro i; exact PresentedGroup.toGroup.of hrel
  · intro i; exact PresentedGroup.toGroup.of hrel
  · intro j; exact PresentedGroup.toGroup.of hrel

private lemma hasInfiniteOrder_cutLeft_right (g' k : ℕ) (m : Fin k → ℕ) :
    HasInfiniteOrder (cutLeft g' k m) ∧ HasInfiniteOrder (cutRight g' k m) := by
  rcases a0Count_hom g' k m with ⟨f, hf0, hfa, hfb, hfc⟩
  let φc : FreeGroup (CutGen g' k) →* Multiplicative ℤ :=
    f.comp (PresentedGroup.mk (cutRels g' k m))
  have htail : φc (cutTailWord g' k) = 1 := by
    unfold cutTailWord
    rw [map_mul]
    have h1 : φc (((List.finRange g').map (fun i =>
        fgComm (FreeGroup.of (.a i)) (FreeGroup.of (.b i)))).prod) = 1 := by
      rw [list_prod_map_hom]
      apply list_prod_eq_one
      intro i _
      unfold fgComm
      simp only [map_mul, map_inv]
      change f (PresentedGroup.of (.a i)) * f (PresentedGroup.of (.b i)) *
        (f (PresentedGroup.of (.a i)))⁻¹ * (f (PresentedGroup.of (.b i)))⁻¹ = 1
      rw [hfa i, hfb i]; simp
    have h2 : φc (((List.finRange k).map (fun j => FreeGroup.of (.c j))).prod) = 1 := by
      rw [list_prod_map_hom]
      apply list_prod_eq_one
      intro j _
      exact hfc j
    rw [h1, h2, mul_one]
  have hfu : f (cutLeft g' k m) = Multiplicative.ofAdd (-1) := by
    unfold cutLeft
    rw [map_inv, hf0]; rfl
  have hfv : f (cutRight g' k m) = Multiplicative.ofAdd (-1) := by
    change f ((PresentedGroup.of .a0)⁻¹ * (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))⁻¹) =
      Multiplicative.ofAdd (-1)
    rw [map_mul, map_inv, map_inv, hf0]
    change (Multiplicative.ofAdd (1 : ℤ))⁻¹ * (φc (cutTailWord g' k))⁻¹ = _
    rw [htail, inv_one, mul_one]; rfl
  have hinf : ∀ x : CutOrbifoldGroup g' k m, f x = Multiplicative.ofAdd (-1) → HasInfiniteOrder x := by
    intro x hfx n hn hxn
    have h1 := congrArg f hxn
    rw [map_zpow, hfx, map_one] at h1
    have h2 : n • (-1 : ℤ) = 0 := by
      change Multiplicative.ofAdd (n • (-1 : ℤ)) = Multiplicative.ofAdd (0 : ℤ) at h1
      exact Multiplicative.ofAdd.injective h1
    have h3 : n * (-1 : ℤ) = 0 := by simpa [smul_eq_mul] using h2
    omega
  exact ⟨hinf _ hfu, hinf _ hfv⟩

private lemma mem_closure_singleton_iff {G : Type*} [Group G] {u x : G} :
    x ∈ Subgroup.closure ({u} : Set G) ↔ ∃ n : ℤ, u ^ n = x := by
  constructor
  · intro hx
    refine Subgroup.closure_induction (p := fun y _ => ∃ n : ℤ, u ^ n = y) ?_ ?_ ?_ ?_ hx
    · rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨1, zpow_one u⟩
    · exact ⟨0, zpow_zero u⟩
    · rintro y z _ _ ⟨n, rfl⟩ ⟨m, rfl⟩; exact ⟨n + m, zpow_add u n m⟩
    · rintro y _ ⟨n, rfl⟩; exact ⟨-n, zpow_neg u n⟩
  · rintro ⟨n, rfl⟩
    exact (Subgroup.closure ({u} : Set G)).zpow_mem (Subgroup.subset_closure rfl) n

private lemma zpow_injective_of_infiniteOrder {G : Type*} [Group G] {u : G}
    (hu : HasInfiniteOrder u) {m n : ℤ} (h : u ^ m = u ^ n) : m = n := by
  by_contra hne
  have h0 : u ^ (m - n) = 1 := by
    rw [zpow_sub, h, mul_inv_cancel]
  exact hu (m - n) (sub_ne_zero.mpr hne) h0

private noncomputable def closureMulEquiv {G : Type*} [Group G] {u v : G}
    (hu : HasInfiniteOrder u) (hv : HasInfiniteOrder v) :
    Subgroup.closure ({u} : Set G) ≃* Subgroup.closure ({v} : Set G) :=
  let expU : Subgroup.closure ({u} : Set G) → ℤ :=
    fun x => Classical.choose (mem_closure_singleton_iff.mp x.2)
  let expV : Subgroup.closure ({v} : Set G) → ℤ :=
    fun y => Classical.choose (mem_closure_singleton_iff.mp y.2)
  have hexpU : ∀ x : Subgroup.closure ({u} : Set G), u ^ expU x = x.1 :=
    fun x => Classical.choose_spec (mem_closure_singleton_iff.mp x.2)
  have hexpV : ∀ y : Subgroup.closure ({v} : Set G), v ^ expV y = y.1 :=
    fun y => Classical.choose_spec (mem_closure_singleton_iff.mp y.2)
  { toFun := fun x =>
      ⟨v ^ expU x, (Subgroup.closure ({v} : Set G)).zpow_mem (Subgroup.subset_closure rfl) _⟩
    invFun := fun y =>
      ⟨u ^ expV y, (Subgroup.closure ({u} : Set G)).zpow_mem (Subgroup.subset_closure rfl) _⟩
    left_inv := fun x => by
      apply Subtype.ext
      have h : expV ⟨v ^ expU x,
          (Subgroup.closure ({v} : Set G)).zpow_mem (Subgroup.subset_closure rfl) _⟩ = expU x :=
        zpow_injective_of_infiniteOrder hv (hexpV _)
      change u ^ expV ⟨v ^ expU x, _⟩ = x.1
      rw [h, hexpU]
    right_inv := fun y => by
      apply Subtype.ext
      have h : expU ⟨u ^ expV y,
          (Subgroup.closure ({u} : Set G)).zpow_mem (Subgroup.subset_closure rfl) _⟩ = expV y :=
        zpow_injective_of_infiniteOrder hu (hexpU _)
      change v ^ expU ⟨u ^ expV y, _⟩ = y.1
      rw [h, hexpV]
    map_mul' := fun x y => by
      apply Subtype.ext
      have h : expU (x * y) = expU x + expU y := by
        apply zpow_injective_of_infiniteOrder hu
        rw [hexpU (x * y), zpow_add, hexpU x, hexpU y]; rfl
      change v ^ expU (x * y) = v ^ expU x * v ^ expU y
      rw [h, zpow_add] }

private lemma closureMulEquiv_apply_gen {G : Type*} [Group G] {u v : G}
    (hu : HasInfiniteOrder u) (hv : HasInfiniteOrder v) :
    (closureMulEquiv hu hv ⟨u, Subgroup.subset_closure rfl⟩).1 = v := by
  change v ^ (Classical.choose (mem_closure_singleton_iff.mp (Subgroup.subset_closure (rfl : u ∈ {u})))) = v
  have h1 : Classical.choose (mem_closure_singleton_iff.mp (Subgroup.subset_closure (rfl : u ∈ {u}))) = 1 := by
    apply zpow_injective_of_infiniteOrder hu
    rw [Classical.choose_spec (mem_closure_singleton_iff.mp (Subgroup.subset_closure (rfl : u ∈ {u}))), zpow_one]
  rw [h1, zpow_one]

private def rotPerm (d : ℕ) (hd : 0 < d) : Equiv.Perm (Fin d) where
  toFun x := ⟨(x.val + 1) % d, Nat.mod_lt _ hd⟩
  invFun x := ⟨(x.val + (d - 1)) % d, Nat.mod_lt _ hd⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    have hx := x.isLt
    have h1 : ((x.val + 1) % d + (d - 1)) % d = (x.val + 1 + (d - 1)) % d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x.val + 1 + (d - 1) = x.val + d := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  right_inv x := by
    apply Fin.ext
    dsimp only
    have hx := x.isLt
    have h1 : ((x.val + (d - 1)) % d + 1) % d = (x.val + (d - 1) + 1) % d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : x.val + (d - 1) + 1 = x.val + d := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma rotPerm_pow_apply (d : ℕ) (hd : 0 < d) (r : ℕ) (x : Fin d) :
    ((rotPerm d hd) ^ r) x = ⟨(x.val + r) % d, Nat.mod_lt _ hd⟩ := by
  induction r with
  | zero =>
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ n ih =>
    rw [pow_succ']
    change rotPerm d hd (((rotPerm d hd) ^ n) x) = _
    rw [ih]
    apply Fin.ext
    change ((x.val + n) % d + 1) % d = (x.val + (n + 1)) % d
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma rotPerm_exactOrder (d : ℕ) (hd : 0 < d) :
    HasExactOrder (rotPerm d hd) d := by
  refine ⟨?_, ?_⟩
  · ext x : 1
    rw [rotPerm_pow_apply d hd d x]
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.isLt]
  · intro r hr1 hr2 hpow
    have h0 := congrArg (fun p : Equiv.Perm (Fin d) => (p ⟨0, hd⟩).val) hpow
    rw [rotPerm_pow_apply d hd r ⟨0, hd⟩] at h0
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hr2, Equiv.Perm.coe_one, id_eq] at h0
    omega

private lemma cut_cone_exactOrder (g' k : ℕ) (m : Fin k → ℕ) (hm : ∀ j, 2 ≤ m j) (j : Fin k) :
    HasExactOrder (PresentedGroup.of (rels := cutRels g' k m) (.c j)) (m j) := by
  have hmj : 0 < m j := by have := hm j; omega
  have hpow : (PresentedGroup.of (rels := cutRels g' k m) (.c j)) ^ (m j) = 1 := by
    have h1 := presentedGroup_rel_eq_one (rels := cutRels g' k m) ⟨j, rfl⟩
    simpa [PresentedGroup.of, map_pow] using h1
  refine ⟨hpow, ?_⟩
  let gen : CutGen g' k → Equiv.Perm (Fin (m j)) := fun x =>
    match x with
    | .c j' => if j' = j then rotPerm (m j) hmj else 1
    | _ => 1
  have hrel : ∀ r ∈ cutRels g' k m, FreeGroup.lift gen r = 1 := by
    rintro r ⟨j', rfl⟩
    simp only [map_pow, fgLift_of, gen]
    by_cases hjj : j' = j
    · subst hjj; simp [(rotPerm_exactOrder (m j') hmj).1]
    · simp [hjj]
  let f : CutOrbifoldGroup g' k m →* Equiv.Perm (Fin (m j)) := PresentedGroup.toGroup hrel
  intro r hr1 hr2 hcr
  have h1 := congrArg f hcr
  rw [map_pow, map_one] at h1
  change (PresentedGroup.toGroup hrel (PresentedGroup.of (.c j))) ^ r = 1 at h1
  rw [PresentedGroup.toGroup.of] at h1
  simp only [gen, ↓reduceIte] at h1
  exact (rotPerm_exactOrder (m j) hmj).2 r hr1 hr2 h1

private lemma part2_orbifold_hnn (g' k : ℕ) (m : Fin k → ℕ) (hm : ∀ j, 2 ≤ m j) :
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
  dsimp only
  set u := cutLeft g' k m
  set v := cutRight g' k m
  rcases hasInfiniteOrder_cutLeft_right g' k m with ⟨hu, hv⟩
  let φ := closureMulEquiv hu hv
  have hφu : (φ ⟨u, Subgroup.subset_closure rfl⟩).1 = v := closureMulEquiv_apply_gen hu hv
  have hcutRel : ∀ r ∈ cutRels g' k m,
      FreeGroup.lift (fun x : CutGen g' k =>
        PresentedGroup.of (rels := orbRels g' k m) (cutToOrbGen x)) r = 1 := by
    rintro r ⟨j, rfl⟩
    simp only [map_pow, fgLift_of, cutToOrbGen]
    have h1 := presentedGroup_rel_eq_one (rels := orbRels g' k m) (Or.inr ⟨j, rfl⟩)
    simpa [PresentedGroup.of, map_pow] using h1
  let cutToOrb : CutOrbifoldGroup g' k m →* OrbifoldGroup g' k m :=
    PresentedGroup.toGroup hcutRel
  have hcutOf : ∀ x : CutGen g' k,
      cutToOrb (PresentedGroup.of x) = PresentedGroup.of (cutToOrbGen x) :=
    fun _ => PresentedGroup.toGroup.of hcutRel
  have hcutTail : cutToOrb (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)) =
      PresentedGroup.mk (orbRels g' k m) (orbTailWord g' k) := by
    change (cutToOrb.comp (PresentedGroup.mk (cutRels g' k m))) (cutTailWord g' k) =
      PresentedGroup.mk (orbRels g' k m) (orbTailWord g' k)
    unfold cutTailWord orbTailWord
    rw [map_mul, map_mul]
    congr 1
    · rw [list_prod_map_hom, list_prod_map_hom]
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _
      dsimp only [fgComm]
      simp only [map_mul, map_inv]
      change cutToOrb (PresentedGroup.of (.a i)) * cutToOrb (PresentedGroup.of (.b i)) *
        (cutToOrb (PresentedGroup.of (.a i)))⁻¹ * (cutToOrb (PresentedGroup.of (.b i)))⁻¹ =
        PresentedGroup.of (.a i) * PresentedGroup.of (.b i) *
        (PresentedGroup.of (.a i))⁻¹ * (PresentedGroup.of (.b i))⁻¹
      rw [hcutOf (.a i), hcutOf (.b i)]
      rfl
    · rw [list_prod_map_hom, list_prod_map_hom]
      apply congrArg List.prod
      apply List.map_congr_left
      intro j _
      exact hcutOf (.c j)
  have horbConj : PresentedGroup.of (rels := orbRels g' k m) .b0 * cutToOrb u *
      (PresentedGroup.of (rels := orbRels g' k m) .b0)⁻¹ = cutToOrb v := by
    have hsurf := presentedGroup_rel_eq_one (rels := orbRels g' k m) (Or.inl rfl)
    unfold fgComm at hsurf
    simp only [map_mul, map_inv] at hsurf
    have hcu : cutToOrb u = (PresentedGroup.of (rels := orbRels g' k m) .a0)⁻¹ := by
      change cutToOrb ((PresentedGroup.of .a0)⁻¹) = _
      rw [map_inv, hcutOf .a0]; rfl
    have hcv : cutToOrb v = (PresentedGroup.of (rels := orbRels g' k m) .a0)⁻¹ *
        (PresentedGroup.mk (orbRels g' k m) (orbTailWord g' k))⁻¹ := by
      change cutToOrb ((PresentedGroup.of .a0)⁻¹ *
        (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))⁻¹) = _
      rw [map_mul, map_inv, map_inv, hcutOf .a0, hcutTail]; rfl
    rw [hcu, hcv]
    have h1 := congrArg (fun x => (PresentedGroup.of (rels := orbRels g' k m) .a0)⁻¹ * x *
      (PresentedGroup.mk (orbRels g' k m) (orbTailWord g' k))⁻¹) hsurf
    change (PresentedGroup.of .a0)⁻¹ *
      (PresentedGroup.of .a0 * PresentedGroup.of .b0 * (PresentedGroup.of .a0)⁻¹ *
        (PresentedGroup.of .b0)⁻¹ * PresentedGroup.mk (orbRels g' k m) (orbTailWord g' k)) *
      (PresentedGroup.mk (orbRels g' k m) (orbTailWord g' k))⁻¹ = _ at h1
    simp only [mul_one, mul_assoc, inv_mul_cancel_left] at h1
    simpa [mul_assoc] using h1
  let orbGenToHNN : OrbGen g' k → HNNGroup (CutOrbifoldGroup g' k m)
      (Subgroup.closure {u}) (Subgroup.closure {v}) φ
    | .a0 => hnnIncl φ (PresentedGroup.of .a0)
    | .b0 => hnnStable φ
    | .a i => hnnIncl φ (PresentedGroup.of (.a i))
    | .b i => hnnIncl φ (PresentedGroup.of (.b i))
    | .c j => hnnIncl φ (PresentedGroup.of (.c j))
  have horbToHNNRel : ∀ r ∈ orbRels g' k m, FreeGroup.lift orbGenToHNN r = 1 := by
    rintro r (rfl | ⟨j, rfl⟩)
    · have htailImg : FreeGroup.lift orbGenToHNN (orbTailWord g' k) =
          hnnIncl φ (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k)) := by
        change FreeGroup.lift orbGenToHNN (orbTailWord g' k) =
          ((hnnIncl φ).comp (PresentedGroup.mk (cutRels g' k m))) (cutTailWord g' k)
        unfold orbTailWord cutTailWord
        rw [map_mul, map_mul]
        congr 1
        · rw [list_prod_map_hom, list_prod_map_hom]
          apply congrArg List.prod
          apply List.map_congr_left
          intro i _
          dsimp only [fgComm]
          simp [orbGenToHNN, PresentedGroup.of]
        · rw [list_prod_map_hom, list_prod_map_hom]
          apply congrArg List.prod
          apply List.map_congr_left
          intro j _
          simp [orbGenToHNN, PresentedGroup.of]
      rw [map_mul, htailImg]
      unfold fgComm
      simp only [map_mul, map_inv, fgLift_of, orbGenToHNN]
      have hconj := hnn_conj_rel φ ⟨u, Subgroup.subset_closure rfl⟩
      rw [hφu] at hconj
      change hnnStable φ * hnnIncl φ (PresentedGroup.of .a0)⁻¹ * (hnnStable φ)⁻¹ =
        hnnIncl φ ((PresentedGroup.of .a0)⁻¹ *
          (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))⁻¹) at hconj
      simp only [map_mul, map_inv] at hconj
      have h1 := congrArg (fun x => hnnIncl φ (PresentedGroup.of .a0) * x *
        hnnIncl φ (PresentedGroup.mk (cutRels g' k m) (cutTailWord g' k))) hconj
      simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel] at h1
      simpa [mul_assoc] using h1
    · rw [map_pow, fgLift_of]
      dsimp only [orbGenToHNN]
      rw [← map_pow]
      have h1 := presentedGroup_rel_eq_one (rels := cutRels g' k m) ⟨j, rfl⟩
      have h2 : (PresentedGroup.of (rels := cutRels g' k m) (.c j)) ^ (m j) = 1 := by
        simpa [PresentedGroup.of, map_pow] using h1
      rw [h2, map_one]
  let toHNN : OrbifoldGroup g' k m →*
      HNNGroup (CutOrbifoldGroup g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ :=
    PresentedGroup.toGroup horbToHNNRel
  let hnnGenToOrb : Option (CutOrbifoldGroup g' k m) → OrbifoldGroup g' k m
    | none => PresentedGroup.of .b0
    | some h => cutToOrb h
  have hhnnToOrbRel : ∀ r ∈ hnnRels (CutOrbifoldGroup g' k m)
      (Subgroup.closure {u}) (Subgroup.closure {v}) φ,
      FreeGroup.lift hnnGenToOrb r = 1 := by
    rintro r (⟨h₁, h₂, rfl⟩ | ⟨a, rfl⟩)
    · simp [hnnGenToOrb, map_mul]
    · simp only [map_mul, map_inv, fgLift_of, hnnGenToOrb]
      rw [mul_inv_eq_one]
      rcases mem_closure_singleton_iff.mp a.2 with ⟨n, hn⟩
      have haeq : a = ⟨u, Subgroup.subset_closure rfl⟩ ^ n := by
        apply Subtype.ext
        simpa using hn.symm
      have hφa : (φ a).1 = v ^ n := by
        rw [haeq, map_zpow]
        change (φ ⟨u, Subgroup.subset_closure rfl⟩).1 ^ n = v ^ n
        rw [hφu]
      rw [← hn, hφa, map_zpow, map_zpow]
      rw [← horbConj, conj_zpow]
  let fromHNN : HNNGroup (CutOrbifoldGroup g' k m)
      (Subgroup.closure {u}) (Subgroup.closure {v}) φ →* OrbifoldGroup g' k m :=
    PresentedGroup.toGroup hhnnToOrbRel
  have hto_cut : ∀ h : CutOrbifoldGroup g' k m, toHNN (cutToOrb h) = hnnIncl φ h := by
    refine presentedGroup_hom_ext (f := toHNN.comp cutToOrb) (g := hnnIncl φ) fun x => ?_
    change toHNN (cutToOrb (PresentedGroup.of x)) = hnnIncl φ (PresentedGroup.of x)
    rw [hcutOf x]
    cases x with
    | a0 => exact PresentedGroup.toGroup.of horbToHNNRel
    | a i => exact PresentedGroup.toGroup.of horbToHNNRel
    | b i => exact PresentedGroup.toGroup.of horbToHNNRel
    | c j => exact PresentedGroup.toGroup.of horbToHNNRel
  have hleft : Function.LeftInverse fromHNN toHNN := by
    refine presentedGroup_hom_ext (f := fromHNN.comp toHNN) (g := MonoidHom.id _) fun x => ?_
    change fromHNN (toHNN (PresentedGroup.of x)) = PresentedGroup.of x
    cases x with
    | a0 =>
      rw [PresentedGroup.toGroup.of]
      change fromHNN (PresentedGroup.of (some (PresentedGroup.of .a0))) = _
      rw [PresentedGroup.toGroup.of]
      exact hcutOf .a0
    | b0 =>
      rw [PresentedGroup.toGroup.of]
      change fromHNN (PresentedGroup.of none) = _
      exact PresentedGroup.toGroup.of hhnnToOrbRel
    | a i =>
      rw [PresentedGroup.toGroup.of]
      change fromHNN (PresentedGroup.of (some (PresentedGroup.of (.a i)))) = _
      rw [PresentedGroup.toGroup.of]
      exact hcutOf (.a i)
    | b i =>
      rw [PresentedGroup.toGroup.of]
      change fromHNN (PresentedGroup.of (some (PresentedGroup.of (.b i)))) = _
      rw [PresentedGroup.toGroup.of]
      exact hcutOf (.b i)
    | c j =>
      rw [PresentedGroup.toGroup.of]
      change fromHNN (PresentedGroup.of (some (PresentedGroup.of (.c j)))) = _
      rw [PresentedGroup.toGroup.of]
      exact hcutOf (.c j)
  have hright : Function.RightInverse fromHNN toHNN := by
    refine presentedGroup_hom_ext (f := toHNN.comp fromHNN) (g := MonoidHom.id _) fun x => ?_
    change toHNN (fromHNN (PresentedGroup.of x)) = PresentedGroup.of x
    cases x with
    | none =>
      rw [PresentedGroup.toGroup.of]
      exact PresentedGroup.toGroup.of horbToHNNRel
    | some h =>
      rw [PresentedGroup.toGroup.of]
      exact hto_cut h
  let e : OrbifoldGroup g' k m ≃*
      HNNGroup (CutOrbifoldGroup g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ :=
    { toFun := toHNN
      invFun := fromHNN
      left_inv := hleft
      right_inv := hright
      map_mul' := toHNN.map_mul }
  have hcutInj : Function.Injective cutToOrb := by
    intro h₁ h₂ heq
    apply hnnIncl_injective φ
    rw [← hto_cut h₁, ← hto_cut h₂, heq]
  have hconeOrd : ∀ j : Fin k,
      HasExactOrder (PresentedGroup.of (rels := orbRels g' k m) (.c j)) (m j) := by
    intro j
    have hord := cut_cone_exactOrder g' k m hm j
    have heq : PresentedGroup.of (rels := orbRels g' k m) (.c j) =
        cutToOrb (PresentedGroup.of (.c j)) := (hcutOf (.c j)).symm
    rw [heq]
    refine ⟨by rw [← map_pow, hord.1, map_one], fun r hr1 hr2 hpow => ?_⟩
    rw [← map_pow, ← map_one cutToOrb] at hpow
    exact hord.2 r hr1 hr2 (hcutInj hpow)
  have he_b0 : e (PresentedGroup.of .b0) = hnnStable φ := by
    change toHNN (PresentedGroup.of .b0) = orbGenToHNN .b0
    exact PresentedGroup.toGroup.of horbToHNNRel
  exact ⟨hu, hv, φ, cutToOrb, e, hφu, hcutOf, hcutInj, hto_cut, he_b0, hconeOrd⟩

end OMA.S_mo_406799_Proof

open OMA.S_mo_406799 OMA.S_mo_406799_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_406799.main :=
  ⟨part1_hnn_embed, part2_orbifold_hnn⟩
