import OMAStatements.S_mo_345712
import Mathlib.Tactic

open OMA.S_mo_345712

namespace OMA.P_mo_345712

theorem pair_unique (C : CtxCat) {k n : Nat} {Y : C.Obj k} (X : C.Obj (n+1))
    (f g : C.Hom Y (C.selfPull X))
    (h1 : C.comp (C.fstProj X) f = C.comp (C.fstProj X) g)
    (h2 : C.comp (C.sndProj X) f = C.comp (C.sndProj X) g) : f = g := by
  have hc : C.comp (C.proj X) (C.comp (C.fstProj X) g) =
      C.comp (C.proj X) (C.comp (C.sndProj X) g) := by
    rw [← C.comp_assoc, ← C.comp_assoc]
    exact congrArg (fun q => C.comp q g) (C.pull_comm (C.proj X))
  exact (C.pullLift_uniq (C.proj X) _ _ hc f h1 h2).trans
    (C.pullLift_uniq (C.proj X) _ _ hc g rfl rfl).symm

theorem diag_fst (C : CtxCat) {n} (X : C.Obj (n+1)) :
    C.comp (C.fstProj X) (C.diag X) = C.id X :=
  C.pullLift_proj _ _ _ _

theorem diag_snd (C : CtxCat) {n} (X : C.Obj (n+1)) :
    C.comp (C.sndProj X) (C.diag X) = C.id X :=
  C.pullLift_hom _ _ _ _

theorem swap_diag (C : CtxCat) {n} (X : C.Obj (n+1)) :
    C.comp (C.twist X) (C.diag X) = C.diag X := by
  apply pair_unique C X
  · rw [← C.comp_assoc]
    have h : C.comp (C.fstProj X) (C.twist X) = C.sndProj X :=
      C.pullLift_proj _ _ _ _
    rw [h, diag_snd, diag_fst]
  · rw [← C.comp_assoc]
    have h : C.comp (C.sndProj X) (C.twist X) = C.fstProj X :=
      C.pullLift_hom _ _ _ _
    rw [h, diag_fst, diag_snd]

theorem sections (C : CtxCat) (n : Nat) (X : C.Obj (n+1)) (I : IdTypeForm C X) :
    ReflFactorsDiag I ↔ (ReflIsCompositeSection I ∧ ReflIsSecondSection I) := by
  unfold ReflFactorsDiag ReflIsCompositeSection ReflIsSecondSection
  rw [C.comp_assoc, C.comp_assoc]
  constructor
  · intro h
    rw [h]
    exact ⟨diag_fst C X, diag_snd C X⟩
  · rintro ⟨h1,h2⟩
    apply pair_unique C X
    · rw [diag_fst]; exact h1
    · rw [diag_snd]; exact h2

theorem lift_transport (C : CtxCat) {k m p : Nat} {Y : C.Obj k} {A B : C.Obj m}
    {Z : C.Obj p} (h : A = B) (f : C.Hom Y A) (g : C.Hom Z Y) :
    C.comp (h ▸ f) g = (h ▸ C.comp f g) := by
  cases h
  rfl

theorem transport_back (C : CtxCat) {k m : Nat} {Y : C.Obj k} {A B : C.Obj m}
    (h : A = B) (f : C.Hom Y A) (g : C.Hom Y B)
    (hf : (h ▸ f) = g) : f = (h.symm ▸ g) := by
  cases h
  exact hf

theorem transport_round (C : CtxCat) {k m : Nat} {Y : C.Obj k} {A B : C.Obj m}
    (h : A = B) (g : C.Hom Y B) : (h ▸ (h.symm ▸ g : C.Hom Y A)) = g := by
  cases h
  rfl

theorem j_llp (C : CtxCat) (n : Nat) (X : C.Obj (n+1)) (I : IdTypeForm C X) :
    HasJElim C I ↔ HasLLPAgainstDisplay C I := by
  constructor
  · intro hj m E u d hd
    let P := C.pullObj u
    have hp : C.ft P = I.idObj := C.ft_pullObj u
    have he : C.pullProj u = Eq.rec (motive := fun T _ => C.Hom (C.pullObj u) T) (C.proj (C.pullObj u)) hp := C.pullProj_eq u
    let w := C.pullLift u I.refl d hd.symm
    have hw : C.comp (C.pullProj u) w = I.refl := C.pullLift_proj _ _ _ _
    have hwp : C.comp (Eq.rec (motive := fun T _ => C.Hom (C.pullObj u) T) (C.proj (C.pullObj u)) hp) w = I.refl := by
      rw [← he]; exact hw
    obtain ⟨j,hj1,hj2⟩ := hj P hp w hwp
    rw [← he] at hj1
    refine ⟨C.comp (C.pullHom u) j, ?_, ?_⟩
    · rw [← C.comp_assoc, ← C.pull_comm, C.comp_assoc, hj1, C.comp_id]
    · rw [C.comp_assoc, hj2]
      exact C.pullLift_hom _ _ _ _
  · intro hl B hft d hd
    let u : C.Hom I.idObj (C.ft B) := hft.symm ▸ C.id I.idObj
    have hd' : C.comp (C.proj B) d = C.comp u I.refl := by
      dsimp [u]
      rw [lift_transport, C.id_comp]
      rw [lift_transport] at hd
      exact transport_back C hft _ _ hd
    obtain ⟨j,hj1,hj2⟩ := hl B u d hd'
    refine ⟨j, ?_, hj2⟩
    rw [lift_transport, hj1]
    dsimp [u]
    exact transport_round C hft _

theorem symmetry (C : CtxCat) (n : Nat) (X : C.Obj (n+1)) (I : IdTypeForm C X)
    (hp : I.idProj = (I.ft_idObj ▸ C.proj I.idObj))
    (hd : ReflFactorsDiag I) (hj : HasJElim C I) : HasSymmetry I := by
  unfold ReflFactorsDiag at hd
  let u : C.Hom I.idObj (C.ft I.idObj) := I.ft_idObj.symm ▸ C.comp (C.twist X) I.idProj
  have hc : C.comp I.idProj I.refl = C.comp (C.comp (C.twist X) I.idProj) I.refl := by
    rw [C.comp_assoc, hd, swap_diag]
  have hc' : C.comp (C.proj I.idObj) I.refl = C.comp u I.refl := by
    dsimp [u]
    rw [lift_transport]
    conv at hc => lhs; rw [hp, lift_transport]
    exact transport_back C I.ft_idObj _ _ hc
  obtain ⟨l,hl1,hl2⟩ := (j_llp C n X I).mp hj I.idObj u I.refl hc'
  refine ⟨l, ?_, hl2⟩
  conv => lhs; rw [hp, lift_transport, hl1]
  dsimp [u]
  exact transport_round C I.ft_idObj _

theorem j_of_inverse (C : CtxCat) {n} {X : C.Obj (n+1)} (I : IdTypeForm C X)
    (r : C.Hom I.idObj X) (h1 : C.comp r I.refl = C.id X)
    (h2 : C.comp I.refl r = C.id I.idObj) : HasJElim C I := by
  intro B hft d hd
  refine ⟨C.comp d r, ?_, ?_⟩
  · rw [← C.comp_assoc, hd, h2]
  · rw [C.comp_assoc, h1, C.comp_id]

theorem std_good (n : Nat) (X : SetCtxCat.Obj (n+1)) :
    ReflFactorsDiag (stdIdType X) ∧ HasJElim SetCtxCat (stdIdType X) := by
  constructor
  · rfl
  · apply j_of_inverse SetCtxCat (stdIdType X) (fun z => z.1.1)
    · rfl
    · funext z
      rcases z with ⟨⟨⟨g,a⟩,b⟩,⟨h⟩⟩
      cases h
      rfl

theorem twisted_good : ReflIsCompositeSection twistedIdForm ∧
      HasJElim SetCtxCat twistedIdForm ∧ ¬ ReflFactorsDiag twistedIdForm := by
  refine ⟨rfl, ?_, ?_⟩
  · apply j_of_inverse SetCtxCat twistedIdForm (fun z => z.1.1)
    · rfl
    · funext z
      rcases z with ⟨⟨⟨g,a⟩,b⟩,⟨h⟩⟩
      cases h
      rfl
  · intro h
    have h' := congrFun h ⟨PUnit.unit,false⟩
    change (⟨⟨PUnit.unit,false⟩,true⟩ : TelEval (SetCtxCat.selfPull boolObj)) =
      ⟨⟨PUnit.unit,false⟩,false⟩ at h'
    have hb := congrArg (fun z : TelEval (SetCtxCat.selfPull boolObj) => (z.2 : Bool)) h'
    cases hb

theorem triv_bad : ReflFactorsDiag trivIdForm ∧ ¬ HasJElim SetCtxCat trivIdForm := by
  refine ⟨rfl, ?_⟩
  intro h
  let B : SetCtxCat.Obj 4 := ⟨trivIdForm.idObj, fun z => PLift ((z.1.1.2 : Bool) = z.1.2)⟩
  let d : SetCtxCat.Hom boolObj B := fun x => ⟨trivIdForm.refl x, ⟨rfl⟩⟩
  obtain ⟨j,hj1,hj2⟩ := h B rfl d rfl
  let z : TelEval trivIdForm.idObj := ⟨⟨⟨PUnit.unit,false⟩,true⟩,PUnit.unit⟩
  have hj : (j z).1 = z := congrFun hj1 z
  have hz := (j z).2.down
  change ((j z).1.1.1.2 : Bool) = (j z).1.1.2 at hz
  rw [hj] at hz
  cases hz

end OMA.P_mo_345712

theorem OMA.solution : type_of% @OMA.S_mo_345712.main := by
  open OMA.P_mo_345712 in
  exact ⟨sections, j_llp, symmetry, std_good, twisted_good, triv_bad⟩
