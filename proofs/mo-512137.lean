import OMAStatements.S_mo_512137
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj
open Monoid

namespace OMA.X_mo_512137

universe u

section FreeAction

variable {ι : Type u} (C : ι → Type u) [∀ i, Group (C i)]
variable (A : Type u) [MulAction (CoprodI C) A]

private abbrev q0 (i : ι) : C i →* CoprodI C :=
  CoprodI.of

private def q1 (i : ι) (b : A) : Set A :=
  {a | ∃ g : C i, q0 C i g • a = b}

private theorem q2 (i : ι) (b : A) :
    (q1 C A i b).Nonempty := ⟨b, 1, by simp⟩

private theorem q3 (i : ι) (g : C i) (b : A) :
    q1 C A i (q0 C i g • b) = q1 C A i b := by
  ext a
  change (∃ h : C i, q0 C i h • a = q0 C i g • b) ↔
    ∃ h : C i, q0 C i h • a = b
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨g⁻¹ * h, ?_⟩
    rw [map_mul, mul_smul, hh, map_inv, inv_smul_smul]
  · rintro ⟨h, hh⟩
    exact ⟨g * h, by rw [map_mul, mul_smul, hh]⟩

private noncomputable def q4 (s : Set A) (b : A) : A := by
  classical
  exact if hs : s.Nonempty then hs.choose else b

private noncomputable def root (i : ι) (b : A) : A :=
  q4 A (q1 C A i b) b

private theorem q5 (i : ι) (b : A) :
    root C A i b ∈ q1 C A i b := by
  rw [root, q4, dif_pos (q2 C A i b)]
  exact (q2 C A i b).choose_spec

private theorem q6 (i : ι) (g : C i) (b : A) :
    root C A i (q0 C i g • b) = root C A i b := by
  unfold root
  rw [q3]
  simp only [q4, dif_pos (q2 C A i b)]

private noncomputable def move (i : ι) (b : A) : C i :=
  (q5 C A i b).choose

private theorem q7 (i : ι) (b : A) :
    q0 C i (move C A i b) • root C A i b = b :=
  (q5 C A i b).choose_spec

private abbrev q8 := IsFreeGroupoid.Generators (ActionCategory (CoprodI C) A)

private abbrev q9 : Quiver.{u} (q8 C A) :=
  ⟨fun a b => {i : ι // root C A i b.back = a.back ∧ a.back ≠ b.back}⟩

private noncomputable def qa {a b : q8 C A}
    (e : (q9 C A).Hom a b) : (show ActionCategory (CoprodI C) A from a) ⟶ b :=
  ⟨q0 C e.val (move C A e.val b.back), by
    change q0 C e.val (move C A e.val b.back) • a.back = b.back
    exact (congrArg (fun x => q0 C e.val (move C A e.val b.back) • x)
      e.property.1.symm).trans (q7 C A e.val b.back)⟩

private abbrev qb {X : Type u} := @Quiver.Labelling _ (q9 C A) X

variable {X : Type u} [Group X]

private noncomputable def qc (f : qb C A (X := X)) (i : ι) (b : A) : X := by
  classical
  exact if h : root C A i b = b then 1
  else @f ((root C A i b : A) : ActionCategory (CoprodI C) A)
    (b : ActionCategory (CoprodI C) A) ⟨i, rfl, h⟩

private noncomputable def qd (f : qb C A (X := X)) (i : ι) :
    C i →* (A → X) ⋊[mulAutArrow] (CoprodI C) where
  toFun g := ⟨fun b => qc C A f i b * (qc C A f i ((q0 C i g)⁻¹ • b))⁻¹,
    q0 C i g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext b
      simp
    · simp
  map_mul' g h := by
    apply SemidirectProduct.ext
    · funext b
      change qc C A f i b *
          (qc C A f i ((q0 C i (g * h))⁻¹ • b))⁻¹ =
        (qc C A f i b * (qc C A f i ((q0 C i g)⁻¹ • b))⁻¹) *
          (qc C A f i ((q0 C i g)⁻¹ • b) *
            (qc C A f i ((q0 C i h)⁻¹ • ((q0 C i g)⁻¹ • b)))⁻¹)
      simp [map_mul, mul_inv_rev, mul_smul, mul_assoc]
    · exact map_mul _ _ _

private def qe (b : A) : ActionCategory (CoprodI C) A :=
  objEquiv (CoprodI C) A b

private noncomputable def qf (i : ι) (b : A) :
    qe C A (root C A i b) ⟶ qe C A b :=
  ⟨q0 C i (move C A i b), q7 C A i b⟩

variable (hfree : ∀ i (g : C i) (b : A), q0 C i g • b = b → g = 1)

include hfree in
private theorem qg (i : ι) {g h : C i} {a : A}
    (he : q0 C i g • a = q0 C i h • a) : g = h := by
  have hs := hfree i (h⁻¹ * g) a (by rw [map_mul, mul_smul, he, map_inv, inv_smul_smul])
  exact (inv_mul_eq_one.mp hs).symm

include hfree in
private theorem qh (f : qb C A (X := X))
    (F : ActionCategory (CoprodI C) A ⥤ CategoryTheory.SingleObj X)
    (hF : ∀ a b (e : (q9 C A).Hom a b), F.map (qa C A e) = f e)
    (i : ι) (b : A) : F.map (qf C A i b) = qc C A f i b := by
  classical
  by_cases hb : root C A i b = b
  · have hm : move C A i b = 1 := hfree i _ (root C A i b) ((q7 C A i b).trans hb.symm)
    have aux {a : A} (ha : a = b)
        (u : qe C A a ⟶ qe C A b) (hu : (u.val : CoprodI C) = (1 : CoprodI C)) :
        F.map u = (1 : X) := by
      subst a
      have heu : u = 𝟙 (qe C A b) := Subtype.ext hu
      rw [heu, F.map_id]
      rfl
    rw [qc, dif_pos hb]
    apply aux hb
    change q0 C i (move C A i b) = 1
    rw [hm, map_one]
  · rw [qc, dif_neg hb]
    exact hF (qe C A (root C A i b)) (qe C A b) ⟨i, rfl, hb⟩

private theorem qi
    (F : ActionCategory (CoprodI C) A ⥤ CategoryTheory.SingleObj X)
    {a b : ActionCategory (CoprodI C) A} (u : a ⟶ b) :
    (curry F u.val).left b.back = F.map u := by
  induction u using ActionCategory.cases
  rfl

include hfree in
private theorem qj (f : qb C A (X := X))
    (F : ActionCategory (CoprodI C) A ⥤ CategoryTheory.SingleObj X)
    (hF : ∀ a b (e : (q9 C A).Hom a b), F.map (qa C A e) = f e)
    (i : ι) (g : C i) (b : A) :
    (curry F (q0 C i g)).left b = (qd C A f i g).left b := by
  let a := (q0 C i g)⁻¹ • b
  have hba : q0 C i g • a = b := smul_inv_smul _ _
  have hr : root C A i a = root C A i b := by
    change root C A i ((q0 C i g)⁻¹ • b) = _
    rw [← map_inv]
    exact q6 C A i g⁻¹ b
  have hmove : g * move C A i a = move C A i b := by
    apply qg C A hfree i (a := root C A i b)
    rw [q7, map_mul, mul_smul, ← hr, q7, hba]
  have hprod : (curry F (q0 C i g)).left b *
      (curry F (q0 C i (move C A i a))).left a =
      (curry F (q0 C i (move C A i b))).left b := by
    change ((curry F (q0 C i g) * curry F (q0 C i (move C A i a))).left b) = _
    rw [← map_mul, ← map_mul, hmove]
  have ha := qi C A F (qf C A i a)
  have hb := qi C A F (qf C A i b)
  change (curry F (q0 C i (move C A i a))).left a = _ at ha
  change (curry F (q0 C i (move C A i b))).left b = _ at hb
  rw [ha, hb, qh C A hfree f F hF, qh C A hfree f F hF] at hprod
  change _ = qc C A f i b * (qc C A f i a)⁻¹
  exact eq_mul_inv_of_mul_eq hprod

include hfree in
private noncomputable abbrev qk : IsFreeGroupoid (ActionCategory (CoprodI C) A) where
  quiverGenerators := q9 C A
  of := qa C A
  unique_lift := by
    intro X _ f
    let H := CoprodI.lift (fun i => qd C A f i)
    have hsane : ∀ g, (H g).right = g := by
      have heq : SemidirectProduct.rightHom.comp H = MonoidHom.id _ := by
        apply CoprodI.ext_hom
        intro i
        ext g
        change (H (q0 C i g)).right = q0 C i g
        rw [CoprodI.lift_of]
        rfl
      exact DFunLike.ext_iff.mp heq
    refine ⟨uncurry H hsane, ?_, ?_⟩
    · rintro ⟨⟨⟩, a : A⟩ ⟨⟨⟩, b : A⟩ ⟨i, hi, hne⟩
      change root C A i b = a at hi
      subst a
      change (H (q0 C i (move C A i b))).left b =
        f (a := qe C A (root C A i b)) (b := qe C A b) ⟨i, rfl, hne⟩
      rw [CoprodI.lift_of]
      change qc C A f i b *
        (qc C A f i ((q0 C i (move C A i b))⁻¹ • b))⁻¹ = _
      have hmv := q7 C A i b
      have hsrc : (q0 C i (move C A i b))⁻¹ • b = root C A i b :=
        inv_smul_eq_iff.mpr hmv.symm
      have hroot : root C A i (root C A i b) = root C A i b := by
        have h := q6 C A i (move C A i b) (root C A i b)
        rw [hmv] at h
        exact h.symm
      change root C A i b ≠ b at hne
      classical
      simp only [hsrc, qc, dif_pos hroot, dif_neg hne, inv_one, mul_one]
      rfl
    · intro F hF
      have heq : curry F = H := by
        apply CoprodI.ext_hom
        intro i
        ext g : 1
        change curry F (q0 C i g) = H (q0 C i g)
        rw [CoprodI.lift_of]
        apply SemidirectProduct.ext
        · funext b
          exact qj C A hfree f F hF i g b
        · rfl
      apply Functor.hext
      · intro
        apply Unit.ext
      · refine ActionCategory.cases ?_
        intro b g
        change HEq ((curry F g).left b) ((H g).left b)
        rw [heq]

end FreeAction

private theorem ql {ι : Type u} (C : ι → Type u) [∀ i, CommGroup (C i)] :
    IsFreeGroup (commutator (CoprodI C)) := by
  classical
  let G := CoprodI C
  let H := commutator G
  have hfree (i : ι) (g : C i) (b : G ⧸ H) :
      q0 C i g • b = b → g = 1 := by
    intro h
    change (q0 C i g : G ⧸ H) * b = b at h
    have h₁ : (q0 C i g : G ⧸ H) = 1 :=
      mul_right_cancel (h.trans (one_mul b).symm)
    let ρ : G →* C i := CoprodI.lift (Pi.mulSingle i (MonoidHom.id (C i)))
    have hk : q0 C i g ∈ H := (QuotientGroup.eq_one_iff _).mp h₁
    have hρ : ρ (q0 C i g) = 1 :=
      Abelianization.commutator_subset_ker ρ hk
    simpa only [ρ, CoprodI.of_leftInverse i g] using hρ
  let gd : Groupoid.{u} (ActionCategory G (G ⧸ H)) := inferInstance
  let free := qk C (G ⧸ H) hfree
  let : MulAction.IsPretransitive G (G ⧸ H) := MulAction.isPretransitive_quotient G H
  have conn : @IsConnected (ActionCategory G (G ⧸ H)) gd.toCategory := by
    exact (inferInstance : IsConnected (ActionCategory G (G ⧸ H)))
  let r : ActionCategory G (G ⧸ H) := objEquiv G (G ⧸ H) ((1 : G) : G ⧸ H)
  let : Group (End r) := @End.group _ gd r
  let : IsFreeGroup (End r) := @IsFreeGroupoid.endIsFreeOfConnectedFree _ gd conn free r
  change IsFreeGroup H
  exact IsFreeGroup.ofMulEquiv (G := End r) (endMulEquivSubgroup H)

private theorem qm {G Q ι : Type u}
    [Group G] [Group Q] [Group.IsSolvable Q] (φ : G →* Q)
    (C : ι → Type u) [∀ i, Group (C i)] (hc : ∀ i, IsCyclic (C i))
    (e : φ.ker ≃* CoprodI C) :
    ∃ n : ℕ, IsFreeGroup (derivedSeries G n) := by
  let : ∀ i, IsCyclic (C i) := hc
  let : ∀ i, CommGroup (C i) := fun i => IsCyclic.commGroup
  let : IsFreeGroup (commutator (CoprodI C)) := ql C
  have he : (commutator φ.ker).map (e : φ.ker →* CoprodI C) = commutator (CoprodI C) := by
    rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective _ e.surjective, commutator_def]
  let : IsFreeGroup (commutator φ.ker) := IsFreeGroup.ofMulEquiv
    (((commutator φ.ker).equivMapOfInjective (e : φ.ker →* CoprodI C) e.injective).trans
      (MulEquiv.subgroupCongr he)).symm
  let K := ⁅φ.ker, φ.ker⁆
  let : IsFreeGroup K := IsFreeGroup.ofMulEquiv
    (((commutator φ.ker).equivMapOfInjective φ.ker.subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr φ.ker.map_subtype_commutator))
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := Q)
  have hk : derivedSeries G n ≤ φ.ker := by
    have hmap := map_derivedSeries_le_derivedSeries φ n
    rw [hn] at hmap
    intro x hx
    exact (Subgroup.mem_bot.mp (hmap (Subgroup.mem_map_of_mem φ hx)))
  have hle : derivedSeries G (n + 1) ≤ K := Subgroup.commutator_mono hk hk
  refine ⟨n + 1, ?_⟩
  exact IsFreeGroup.ofMulEquiv (Subgroup.subgroupOfEquivOfLe hle)

end OMA.X_mo_512137

open OMA.X_mo_512137 in
theorem OMA.solution : type_of% @OMA.S_mo_512137.main := by
  intro G Q ι _ _ _ φ C _ hc e
  exact qm φ C hc e
