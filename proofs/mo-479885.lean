import OMAStatements.S_mo_479885

namespace OMA.S_mo_479885

lemma mkOnto {X : Type*} (R : Set (FreeGroup X)) :
    Function.Surjective (PresentedGroup.mk R) := by
  exact QuotientGroup.mk'_surjective _

lemma mkRel {X : Type*} (R : Set (FreeGroup X)) {w : FreeGroup X} (hw : w ∈ R) :
    PresentedGroup.mk R w = 1 := by
  first | exact PresentedGroup.one_of_mem hw | exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hw) | exact PresentedGroup.mk_eq_one_of_mem hw

def extEval {X : Type*} (R : Finset (FreeGroup X)) {H : Type*} [Group H]
    (f : PresentedGroup (R : Set (FreeGroup X)) →* H) (z : H) :
    PresentedGroup (extendedRelators R) →* H := by
  apply PresentedGroup.toGroup (f := Sum.elim (fun x => f (PresentedGroup.mk _ (FreeGroup.of x))) (fun _ => z))
  intro w hw
  simp [extendedRelators] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  change ((FreeGroup.lift _).comp (FreeGroup.map Sum.inl)) u = 1
  have e : (FreeGroup.lift (Sum.elim (fun x => f (PresentedGroup.mk _ (FreeGroup.of x))) (fun _ : Unit => z))).comp (FreeGroup.map Sum.inl) = f.comp (PresentedGroup.mk _) := by
    ext x
    simp
  rw [e, MonoidHom.comp_apply, mkRel _ hu, map_one]

lemma evalInr {X : Type*} (R : Finset (FreeGroup X)) {H : Type*} [Group H]
    (f : PresentedGroup (R : Set (FreeGroup X)) →* H) (z : H) :
    extEval R f z (PresentedGroup.mk _ (FreeGroup.of (Sum.inr ()))) = z := by
  change FreeGroup.lift (Sum.elim (fun x => f (PresentedGroup.mk _ (FreeGroup.of x))) (fun _ : Unit => z)) (FreeGroup.of (Sum.inr ())) = z
  simp

lemma evalLeft {X : Type*} (R : Finset (FreeGroup X)) {H : Type*} [Group H]
    (f : PresentedGroup (R : Set (FreeGroup X)) →* H) (z : H) :
    ((extEval R f z).comp (PresentedGroup.mk _)).comp (FreeGroup.map Sum.inl) = f.comp (PresentedGroup.mk _) := by
  ext x
  simp only [MonoidHom.comp_apply]
  change FreeGroup.lift (Sum.elim (fun x => f (PresentedGroup.mk _ (FreeGroup.of x))) (fun _ : Unit => z)) (FreeGroup.of (Sum.inl x)) = _
  simp

def firstPerm {G : Type*} [Group G] : G →* Equiv.Perm (G × G) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl G)
  map_one' := by ext p <;> simp
  map_mul' g h := by ext p <;> simp [mul_assoc]

lemma firstPerm_apply {G : Type*} [Group G] (g : G) (p : G × G) :
    firstPerm g p = (g * p.1, p.2) := by
  rfl

lemma trivialIfAb {X : Type*} (R : Finset (FreeGroup X))
    (hc : ∀ a b : PresentedGroup (extendedRelators R), a*b=b*a) : Subsingleton (PresentedGroup (R : Set (FreeGroup X))) := by
  let G := PresentedGroup (R : Set (FreeGroup X))
  let t : Equiv.Perm (G × G) := Equiv.prodComm G G
  let F := extEval R (firstPerm (G := G)) t
  have key (g : G) : g = 1 := by
    obtain ⟨w, rfl⟩ := mkOnto _ g
    have e := congrArg F (hc (PresentedGroup.mk _ (FreeGroup.map Sum.inl w)) (PresentedGroup.mk _ (FreeGroup.of (Sum.inr ()))))
    have h := congrArg (fun q => q w) (evalLeft R (firstPerm (G := G)) t)
    simp only [MonoidHom.comp_apply] at h
    simp only [F, map_mul, h, evalInr] at e
    have k := congrArg (fun p : Equiv.Perm (G × G) => (p (1,1)).1) e
    simpa [Equiv.Perm.mul_apply, firstPerm_apply, t] using k
  exact ⟨fun a b => (key a).trans (key b).symm⟩

noncomputable def incOld {X : Type*} (R : Finset (FreeGroup X)) : PresentedGroup (R : Set (FreeGroup X)) →* PresentedGroup (extendedRelators R) := by
  apply PresentedGroup.toGroup (f := fun x => PresentedGroup.mk _ (FreeGroup.of (Sum.inl x)))
  intro w hw
  have e : FreeGroup.lift (fun x : X => PresentedGroup.mk (extendedRelators R) (FreeGroup.of (Sum.inl x))) = (PresentedGroup.mk _).comp (FreeGroup.map Sum.inl) := by
    ext x
    simp
  rw [e, MonoidHom.comp_apply]
  apply mkRel
  exact Or.inl ⟨w, hw, rfl⟩

lemma incOldGen {X : Type*} (R : Finset (FreeGroup X)) (x : X) :
    incOld R (PresentedGroup.mk _ (FreeGroup.of x)) = PresentedGroup.mk _ (FreeGroup.of (Sum.inl x)) := by
  change FreeGroup.lift (fun x : X => PresentedGroup.mk (extendedRelators R) (FreeGroup.of (Sum.inl x))) (FreeGroup.of x) = _
  simp

lemma extPowers {X : Type*} (R : Finset (FreeGroup X)) [Subsingleton (PresentedGroup (R : Set (FreeGroup X)))]
    (a : PresentedGroup (extendedRelators R)) : a ∈ Subgroup.zpowers (PresentedGroup.mk (extendedRelators R) (FreeGroup.of (Sum.inr ()))) := by
  let t := PresentedGroup.mk (extendedRelators R) (FreeGroup.of (Sum.inr ()))
  let S := Subgroup.zpowers t
  let v : X ⊕ Unit → S := Sum.elim (fun _ => 1) (fun _ => ⟨t, Subgroup.mem_zpowers t⟩)
  have e : S.subtype.comp (FreeGroup.lift v) = PresentedGroup.mk (extendedRelators R) := by
    ext x
    cases x with
    | inl x =>
      simp [v, ← incOldGen, Subsingleton.elim (PresentedGroup.mk (R : Set (FreeGroup X)) (FreeGroup.of x)) 1]
    | inr y => cases y; simp [v,t]
  obtain ⟨w, rfl⟩ := mkOnto _ a
  rw [← e]
  exact (FreeGroup.lift v w).property

end OMA.S_mo_479885

open OMA.S_mo_479885 in
theorem OMA.solution : type_of% @OMA.S_mo_479885.main := by
  intro X _ R
  refine ⟨trivialIfAb R, ?_⟩
  intro h a b
  obtain ⟨m, hm⟩ := extPowers R a
  obtain ⟨n, hn⟩ := extPowers R b
  rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm m n]
