import OMAStatements.S_mo_419650

namespace OMA.P_mo_419650

open OMA.S_mo_419650

/-! ## Part 1: Auxiliary Extensionality and Opposite Automorphism Group Lemmas -/

private theorem autObj_ext {C : SmallCat} {X : C.Obj} {g h : AutObj C X}
    (h1 : g.hom = h.hom) : g = h := by
  have hinv : g.inv = h.inv := by
    calc g.inv = C.comp g.inv (C.id X) := (C.comp_id g.inv).symm
      _ = C.comp g.inv (C.comp h.hom h.inv) := by rw [h.hom_inv]
      _ = C.comp (C.comp g.inv h.hom) h.inv := (C.comp_assoc g.inv h.hom h.inv).symm
      _ = C.comp (C.comp g.inv g.hom) h.inv := by rw [h1]
      _ = C.comp (C.id X) h.inv := by rw [g.inv_hom]
      _ = h.inv := C.id_comp h.inv
  rcases g with ⟨gh, gi, _, _⟩
  rcases h with ⟨hh, hi, _, _⟩
  cases h1
  cases hinv
  rfl

private theorem natEnd_ext {C : SmallCat} {F : FinSetFunctor C} {σ τ : NatEnd F}
    (h : ∀ (X : C.Obj) (x : Fin (F.card X)), σ.app X x = τ.app X x) : σ = τ := by
  rcases σ with ⟨f₁, _⟩
  rcases τ with ⟨f₂, _⟩
  have hf : f₁ = f₂ := funext fun X => funext fun x => h X x
  cases hf
  rfl

private theorem natAut_ext {C : SmallCat} {F : FinSetFunctor C} {σ τ : NatAut F}
    (h : ∀ (X : C.Obj) (x : Fin (F.card X)), σ.toEnd.app X x = τ.toEnd.app X x) : σ = τ := by
  have h1 : σ.toEnd = τ.toEnd := natEnd_ext h
  have h2 : σ.invEnd = τ.invEnd := by
    apply natEnd_ext
    intro X x
    calc σ.invEnd.app X x
        = σ.invEnd.app X (τ.toEnd.app X (τ.invEnd.app X x)) := by rw [τ.right_inv]
      _ = σ.invEnd.app X (σ.toEnd.app X (τ.invEnd.app X x)) := by rw [h1]
      _ = τ.invEnd.app X x := σ.left_inv X (τ.invEnd.app X x)
  rcases σ with ⟨s1, s2, _, _⟩
  rcases τ with ⟨t1, t2, _, _⟩
  cases h1
  cases h2
  rfl

private theorem profiniteLimit_ext {I : DirectedIdx} {S : FinGroupInvSys I}
    {x y : ProfiniteLimit S} (h : ∀ i : I.Idx, x.val i = y.val i) : x = y := by
  rcases x with ⟨vx, _⟩
  rcases y with ⟨vy, _⟩
  have hv : vx = vy := funext h
  cases hv
  rfl

/-! ## Part 2: Finite Group Inverse System from a `ProGaloisSystem` -/

/-- The opposite finite group `Aut_C(P_i)ᵒᵖ` equipped with its explicit bijection to `Fin (F.card (P_i))`. -/
private def galoisFinGroup {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (i : G.I.Idx) : FinGroup where
  Carrier := AutObj C (G.P i)
  card := F.card (G.P i)
  equivFin :=
    { toFun := fun g => F.map g.hom (G.pt i)
      invFun := fun y => G.galoisAct i y
      left_inv := fun g => (G.galoisAct_unique i g (F.map g.hom (G.pt i)) rfl).symm
      right_inv := fun y => G.galoisAct_eval i y }
  one := AutObj.refl C (G.P i)
  mul g h := h.mul g
  inv g := g.symm
  one_mul g := autObj_ext (C.comp_id g.hom)
  mul_one g := autObj_ext (C.id_comp g.hom)
  mul_assoc g h k := autObj_ext (C.comp_assoc k.hom h.hom g.hom).symm
  inv_mul g := autObj_ext g.hom_inv
  mul_inv g := autObj_ext g.inv_hom

/-- Transition group homomorphism `Aut_C(P_j)ᵒᵖ → Aut_C(P_i)ᵒᵖ` for `i ≤ j`. -/
private def galoisTransHom {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    {i j : G.I.Idx} (h : G.I.le i j) :
    FinGroupHom (galoisFinGroup G j) (galoisFinGroup G i) where
  toFun g := G.galoisAct i (F.map (G.trans h) (F.map g.hom (G.pt j)))
  map_one := by
    symm
    apply G.galoisAct_unique i (AutObj.refl C (G.P i))
    dsimp [galoisFinGroup, AutObj.refl]
    rw [F.map_id, F.map_id, G.pt_compat h]
  map_mul g₁ g₂ := by
    dsimp [galoisFinGroup]
    symm
    apply G.galoisAct_unique i
      ((G.galoisAct i (F.map (G.trans h) (F.map g₂.hom (G.pt j)))).mul
       (G.galoisAct i (F.map (G.trans h) (F.map g₁.hom (G.pt j)))))
    dsimp [AutObj.mul]
    rw [F.map_comp, G.galoisAct_eval i]
    rw [← F.map_comp, ← G.trans_equivariant h g₂, F.map_comp, F.map_comp]

/-- The inverse system of finite groups `(Aut_C(P_i)ᵒᵖ, π_{ij})`. -/
private def galoisInvSys {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F) :
    FinGroupInvSys G.I where
  grp i := galoisFinGroup G i
  trans h := galoisTransHom G h
  trans_refl i g := by
    dsimp [galoisTransHom]
    rw [G.trans_refl i, F.map_id]
    exact (G.galoisAct_unique i g (F.map g.hom (G.pt i)) rfl).symm
  trans_comp hij hjk g := by
    dsimp [galoisTransHom]
    rw [G.galoisAct_eval]
    rw [← F.map_comp, G.trans_comp hij hjk]

/-! ## Part 3: Pro-Representability Equivalence `NatEnd F ≃ NatAut F ≃* lim_← Aut(P_i)ᵒᵖ` -/

private def endToLimit {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (σ : NatEnd F) : ProfiniteLimit (galoisInvSys G) where
  val i := G.galoisAct i (σ.app (G.P i) (G.pt i))
  compat {i j} h := by
    dsimp [galoisInvSys, galoisTransHom]
    rw [G.galoisAct_eval j, ← σ.nat (G.trans h) (G.pt j), G.pt_compat h]

private theorem endToLimit_id {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F) :
    endToLimit G (NatEnd.id F) = ProfiniteLimit.one (galoisInvSys G) := by
  apply profiniteLimit_ext
  intro i
  dsimp [endToLimit, ProfiniteLimit.one, galoisInvSys, galoisFinGroup, NatEnd.id]
  symm
  apply G.galoisAct_unique i (AutObj.refl C (G.P i))
  exact F.map_id (G.P i) (G.pt i)

private theorem endToLimit_comp {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (σ τ : NatEnd F) :
    endToLimit G (σ.comp τ) = (endToLimit G σ).mul (endToLimit G τ) := by
  apply profiniteLimit_ext
  intro i
  dsimp [endToLimit, ProfiniteLimit.mul, galoisInvSys, galoisFinGroup, NatEnd.comp]
  symm
  apply G.galoisAct_unique i
    ((G.galoisAct i (τ.app (G.P i) (G.pt i))).mul (G.galoisAct i (σ.app (G.P i) (G.pt i))))
  dsimp [AutObj.mul]
  rw [F.map_comp, G.galoisAct_eval i, ← σ.nat, G.galoisAct_eval i]

/-- Key well-definedness lemma: for any `g ∈ lim_← Aut(P_i)ᵒᵖ`, the formula
`F.map f (F.map (g.val i).hom (G.pt i))` depends only on `F.map f (G.pt i)`. -/
private theorem limit_action_wellDef {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (g : ProfiniteLimit (galoisInvSys G)) {X : C.Obj} {i j : G.I.Idx}
    (f₁ : C.Hom (G.P i) X) (f₂ : C.Hom (G.P j) X)
    (heq : F.map f₁ (G.pt i) = F.map f₂ (G.pt j)) :
    F.map f₁ (F.map (g.val i).hom (G.pt i)) = F.map f₂ (F.map (g.val j).hom (G.pt j)) := by
  rcases G.rep_unique f₁ f₂ heq with ⟨k, hi, hj, hcomm⟩
  have hcompat_i : F.map (G.trans hi) (F.map (g.val k).hom (G.pt k)) =
      F.map (g.val i).hom (G.pt i) := by
    have hc := g.compat hi
    dsimp [galoisInvSys, galoisTransHom] at hc
    rw [← hc, G.galoisAct_eval i]
  have hcompat_j : F.map (G.trans hj) (F.map (g.val k).hom (G.pt k)) =
      F.map (g.val j).hom (G.pt j) := by
    have hc := g.compat hj
    dsimp [galoisInvSys, galoisTransHom] at hc
    rw [← hc, G.galoisAct_eval j]
  rw [← hcompat_i, ← hcompat_j, ← F.map_comp f₁, ← F.map_comp f₂, hcomm]

private def limitToEnd {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (g : ProfiniteLimit (galoisInvSys G)) : NatEnd F where
  app X x :=
    F.map (G.repHom X x) (F.map (g.val (G.repIdx X x)).hom (G.pt (G.repIdx X x)))
  nat {X Y} f x := by
    have heq : F.map (G.repHom Y (F.map f x)) (G.pt (G.repIdx Y (F.map f x))) =
        F.map (C.comp f (G.repHom X x)) (G.pt (G.repIdx X x)) := by
      rw [G.rep_eval Y (F.map f x), F.map_comp, G.rep_eval X x]
    rw [limit_action_wellDef G g (G.repHom Y (F.map f x)) (C.comp f (G.repHom X x)) heq]
    exact F.map_comp f (G.repHom X x) _

private theorem limitToEnd_eval {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (g : ProfiniteLimit (galoisInvSys G)) {X : C.Obj} {i : G.I.Idx} (f : C.Hom (G.P i) X) :
    (limitToEnd G g).app X (F.map f (G.pt i)) = F.map f (F.map (g.val i).hom (G.pt i)) := by
  dsimp [limitToEnd]
  exact limit_action_wellDef G g (G.repHom X (F.map f (G.pt i))) f (G.rep_eval X (F.map f (G.pt i)))

private theorem limitToEnd_endToLimit {C : SmallCat} {F : FinSetFunctor C}
    (G : ProGaloisSystem C F) (σ : NatEnd F) :
    limitToEnd G (endToLimit G σ) = σ := by
  apply natEnd_ext
  intro X x
  dsimp [limitToEnd, endToLimit]
  rw [G.galoisAct_eval, ← σ.nat (G.repHom X x), G.rep_eval X x]

private theorem endToLimit_limitToEnd {C : SmallCat} {F : FinSetFunctor C}
    (G : ProGaloisSystem C F) (g : ProfiniteLimit (galoisInvSys G)) :
    endToLimit G (limitToEnd G g) = g := by
  apply profiniteLimit_ext
  intro i
  dsimp [endToLimit]
  have h1 := limitToEnd_eval G g (C.id (G.P i))
  rw [F.map_id, F.map_id] at h1
  rw [h1]
  exact (G.galoisAct_unique i (g.val i) (F.map (g.val i).hom (G.pt i)) rfl).symm

private theorem limitToEnd_one {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F) :
    limitToEnd G (ProfiniteLimit.one (galoisInvSys G)) = NatEnd.id F := by
  rw [← endToLimit_id G, limitToEnd_endToLimit G]

private theorem limitToEnd_mul {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (g h : ProfiniteLimit (galoisInvSys G)) :
    limitToEnd G (g.mul h) = (limitToEnd G g).comp (limitToEnd G h) := by
  calc limitToEnd G (g.mul h)
      = limitToEnd G ((endToLimit G (limitToEnd G g)).mul (endToLimit G (limitToEnd G h))) := by
        rw [endToLimit_limitToEnd G g, endToLimit_limitToEnd G h]
    _ = limitToEnd G (endToLimit G ((limitToEnd G g).comp (limitToEnd G h))) := by
        rw [← endToLimit_comp G]
    _ = (limitToEnd G g).comp (limitToEnd G h) := limitToEnd_endToLimit G _

private theorem profiniteLimit_inv_mul {I : DirectedIdx} {S : FinGroupInvSys I}
    (x : ProfiniteLimit S) : x.inv.mul x = ProfiniteLimit.one S := by
  apply profiniteLimit_ext
  intro i
  exact (S.grp i).inv_mul (x.val i)

private theorem profiniteLimit_mul_inv {I : DirectedIdx} {S : FinGroupInvSys I}
    (x : ProfiniteLimit S) : x.mul x.inv = ProfiniteLimit.one S := by
  apply profiniteLimit_ext
  intro i
  exact (S.grp i).mul_inv (x.val i)

/-- Every natural endomorphism of `F` is automatically invertible. -/
private theorem natEnd_invertible {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F)
    (σ : NatEnd F) :
    ∃ τ : NatEnd F,
      (∀ X x, τ.app X (σ.app X x) = x) ∧ (∀ X x, σ.app X (τ.app X x) = x) := by
  let g := endToLimit G σ
  let τ := limitToEnd G g.inv
  refine ⟨τ, ?_, ?_⟩
  · intro X x
    have hcomp : τ.comp σ = NatEnd.id F := by
      calc τ.comp σ
          = (limitToEnd G g.inv).comp (limitToEnd G g) := by rw [limitToEnd_endToLimit G σ]
        _ = limitToEnd G (g.inv.mul g) := (limitToEnd_mul G g.inv g).symm
        _ = limitToEnd G (ProfiniteLimit.one (galoisInvSys G)) := by rw [profiniteLimit_inv_mul]
        _ = NatEnd.id F := limitToEnd_one G
    exact congrFun (congrFun (congrArg NatEnd.app hcomp) X) x
  · intro X x
    have hcomp : σ.comp τ = NatEnd.id F := by
      calc σ.comp τ
          = (limitToEnd G g).comp (limitToEnd G g.inv) := by rw [limitToEnd_endToLimit G σ]
        _ = limitToEnd G (g.mul g.inv) := (limitToEnd_mul G g g.inv).symm
        _ = limitToEnd G (ProfiniteLimit.one (galoisInvSys G)) := by rw [profiniteLimit_mul_inv]
        _ = NatEnd.id F := limitToEnd_one G
    exact congrFun (congrFun (congrArg NatEnd.app hcomp) X) x

/-- Explicit group isomorphism `Aut(F) ≃* lim_← Aut_C(P_i)ᵒᵖ`. -/
private def autProfiniteIso {C : SmallCat} {F : FinSetFunctor C} (G : ProGaloisSystem C F) :
    AutProfiniteIso F (galoisInvSys G) where
  equiv :=
    { toFun := fun σ => endToLimit G σ.toEnd
      invFun := fun g =>
        { toEnd := limitToEnd G g
          invEnd := limitToEnd G g.inv
          left_inv := fun X x => by
            have hc : (limitToEnd G g.inv).comp (limitToEnd G g) = NatEnd.id F := by
              rw [← limitToEnd_mul G, profiniteLimit_inv_mul, limitToEnd_one G]
            exact congrFun (congrFun (congrArg NatEnd.app hc) X) x
          right_inv := fun X x => by
            have hc : (limitToEnd G g).comp (limitToEnd G g.inv) = NatEnd.id F := by
              rw [← limitToEnd_mul G, profiniteLimit_mul_inv, limitToEnd_one G]
            exact congrFun (congrFun (congrArg NatEnd.app hc) X) x }
      left_inv := fun σ => by
        apply natAut_ext
        intro X x
        exact congrFun (congrFun (congrArg NatEnd.app (limitToEnd_endToLimit G σ.toEnd)) X) x
      right_inv := fun g => endToLimit_limitToEnd G g }
  map_one := endToLimit_id G
  map_mul σ τ := endToLimit_comp G σ.toEnd τ.toEnd

private theorem action_factors_finite {C : SmallCat} {F : FinSetFunctor C}
    (G : ProGaloisSystem C F) :
    ActionFactorsThroughFinite F (galoisInvSys G) (autProfiniteIso G) := by
  intro X x
  refine ⟨G.repIdx X x, fun g => F.map (G.repHom X x) (F.map g.hom (G.pt (G.repIdx X x))), ?_⟩
  intro σ
  have h := congrFun (congrFun (congrArg NatEnd.app (limitToEnd_endToLimit G σ.toEnd)) X) x
  exact h.symm

private theorem proGalois_implies_profinite (C : SmallCat) (F : FinSetFunctor C)
    (G : ProGaloisSystem C F) :
    (∀ σ : NatEnd F, ∃ τ : NatEnd F,
      (∀ X x, τ.app X (σ.app X x) = x) ∧ (∀ X x, σ.app X (τ.app X x) = x)) ∧
    ∃ (S : FinGroupInvSys G.I) (iso : AutProfiniteIso F S),
      (∀ i : G.I.Idx, (S.grp i).card = F.card (G.P i)) ∧
      ActionFactorsThroughFinite F S iso :=
  ⟨natEnd_invertible G, galoisInvSys G, autProfiniteIso G, fun _ => rfl, action_factors_finite G⟩

/-! ## Part 4: Non-Degenerate Positive Witness (`dyadicGaloisCat`, `Aut(F) ≅ Z_2`) -/

private def natDirectedIdx : DirectedIdx where
  Idx := Nat
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  directed i j := ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

private def dyadicAutOfFin (n : Nat) (y : Fin (2 ^ n)) : AutObj dyadicGaloisCat n where
  hom := ⟨PLift.up (Nat.le_refl n), y⟩
  inv := ⟨PLift.up (Nat.le_refl n), ⟨(2 ^ n - y.1) % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩⟩
  hom_inv := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp [dyadicGaloisCat]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.sub_add_cancel (Nat.le_of_lt y.2), Nat.mod_self]
  inv_hom := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp [dyadicGaloisCat]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_sub_of_le (Nat.le_of_lt y.2), Nat.mod_self]

private def dyadicProGalois : ProGaloisSystem dyadicGaloisCat dyadicFibreFunctor where
  I := natDirectedIdx
  P n := n
  trans {_ i} h := ⟨PLift.up h, ⟨0, Nat.pow_pos (by decide)⟩⟩
  trans_refl _ := rfl
  trans_comp {_ _ _} _ _ := by
    apply Prod.ext
    · rfl
    · rfl
  pt n := ⟨0, Nat.pow_pos (by decide)⟩
  pt_compat {_ _} _ := rfl
  repIdx X _ := X
  repHom (X : Nat) x := ⟨PLift.up (Nat.le_refl X), x⟩
  rep_eval (X : Nat) x := by
    apply Fin.ext
    dsimp [dyadicFibreFunctor]
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (x.2 : x.1 < 2 ^ X)
  rep_unique {X : Nat} {i j : Nat} f g heq := by
    refine ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j, ?_⟩
    have hval : f.2.1 = g.2.1 := by
      have hv := congrArg Fin.val heq
      dsimp [dyadicFibreFunctor] at hv
      rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt f.2.2, Nat.mod_eq_of_lt g.2.2] at hv
      exact hv
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp [dyadicGaloisCat]
      rw [Nat.zero_add, Nat.zero_add, hval]
  galoisAct n y := dyadicAutOfFin n y
  galoisAct_eval (n : Nat) y := by
    apply Fin.ext
    dsimp [dyadicFibreFunctor, dyadicAutOfFin]
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (y.2 : y.1 < 2 ^ n)
  galoisAct_unique (n : Nat) g y hy := by
    apply autObj_ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hv := congrArg Fin.val hy
      dsimp [dyadicFibreFunctor] at hv
      rw [Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (g.hom.2.2 : g.hom.2.1 < 2 ^ n)] at hv
      exact hv
  trans_equivariant {i j : Nat} h g := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp [dyadicGaloisCat, dyadicFibreFunctor, dyadicAutOfFin]
      rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (g.hom.2.2 : g.hom.2.1 < 2 ^ j), Nat.mod_mod]

/-- Non-trivial automorphism (`+1` in `Z_2`) of `dyadicFibreFunctor`. -/
private def dyadicShiftAut : NatAut dyadicFibreFunctor where
  toEnd :=
    { app := fun (n : Nat) x => ⟨(x.1 + 1) % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      nat := fun {n : Nat} {m : Nat} f x => by
        apply Fin.ext
        dsimp [dyadicFibreFunctor]
        have hpow : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 f.1.down
        have h1 : ((x.1 + 1) % 2 ^ n) % 2 ^ m = (x.1 + 1) % 2 ^ m :=
          Nat.mod_mod_of_dvd (x.1 + 1) hpow
        rw [Nat.add_mod ((x.1 + f.2.1) % 2 ^ m), Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((x.1 + 1) % 2 ^ n), h1, ← Nat.add_mod]
        rw [Nat.add_right_comm] }
  invEnd :=
    { app := fun (n : Nat) x =>
        ⟨(x.1 + (2 ^ n - 1)) % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      nat := fun {n : Nat} {m : Nat} f x => by
        apply Fin.ext
        dsimp [dyadicFibreFunctor]
        have hpow : 2 ^ m ∣ 2 ^ n := Nat.pow_dvd_pow 2 f.1.down
        have h1 : ((x.1 + (2 ^ n - 1)) % 2 ^ n) % 2 ^ m = (x.1 + (2 ^ n - 1)) % 2 ^ m :=
          Nat.mod_mod_of_dvd _ hpow
        rw [Nat.add_mod ((x.1 + f.2.1) % 2 ^ m), Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((x.1 + (2 ^ n - 1)) % 2 ^ n), h1, ← Nat.add_mod]
        have hpos_m : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
        rcases hpow with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          cases q with
          | zero => simp at hq
          | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
        have hsub : 2 ^ n - 1 = (2 ^ m - 1) + 2 ^ m * (q - 1) := by
          have hmul : 2 ^ m * q = 2 ^ m + 2 ^ m * (q - 1) := by
            calc 2 ^ m * q = 2 ^ m * (1 + (q - 1)) := by rw [Nat.add_sub_of_le hq1]
              _ = 2 ^ m * 1 + 2 ^ m * (q - 1) := Nat.mul_add _ _ _
              _ = 2 ^ m + 2 ^ m * (q - 1) := by rw [Nat.mul_one]
          rw [hq, hmul, Nat.add_comm (2 ^ m), Nat.add_sub_assoc hpos_m, Nat.add_comm]
        rw [hsub]
        have hre : x.1 + (2 ^ m - 1 + 2 ^ m * (q - 1)) + f.2.1 =
            (x.1 + f.2.1 + (2 ^ m - 1)) + 2 ^ m * (q - 1) := by
          rw [← Nat.add_assoc, Nat.add_right_comm (x.1 + (2 ^ m - 1)), Nat.add_right_comm x.1]
        rw [hre, Nat.add_mul_mod_self_left] }
  left_inv (n : Nat) x := by
    apply Fin.ext
    dsimp
    have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
    rw [Nat.add_mod ((x.1 + 1) % 2 ^ n), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc, Nat.add_comm 1 (2 ^ n - 1), Nat.sub_add_cancel hpos]
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (x.2 : x.1 < 2 ^ n)
  right_inv (n : Nat) x := by
    apply Fin.ext
    dsimp
    have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
    rw [Nat.add_mod ((x.1 + (2 ^ n - 1)) % 2 ^ n), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_assoc, Nat.sub_add_cancel hpos]
    rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (x.2 : x.1 < 2 ^ n)

private theorem dyadic_witness :
    ∃ (G : ProGaloisSystem dyadicGaloisCat dyadicFibreFunctor)
      (S : FinGroupInvSys G.I) (_iso : AutProfiniteIso dyadicFibreFunctor S),
      (∀ n : Nat, ∃ i : G.I.Idx, (S.grp i).card = 2 ^ n) ∧
      ∃ σ : NatAut dyadicFibreFunctor, σ ≠ NatAut.id dyadicFibreFunctor := by
  refine ⟨dyadicProGalois, galoisInvSys dyadicProGalois, autProfiniteIso dyadicProGalois,
    fun n => ⟨n, rfl⟩, dyadicShiftAut, ?_⟩
  intro h
  have h0 := congrFun (congrFun (congrArg (fun σ => σ.toEnd.app) h) (1 : Nat)) ⟨0, by decide⟩
  have hv := congrArg Fin.val h0
  dsimp [dyadicShiftAut, NatAut.id, NatEnd.id] at hv
  exact Nat.noConfusion hv

/-! ## Part 5: Non-Degenerate Negative Witness (`nonGaloisCat`) -/

private def unitDirectedIdx : DirectedIdx where
  Idx := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  directed _ _ := ⟨(), trivial, trivial⟩

private def nonGaloisProRep : ProRepSystem nonGaloisCat nonGaloisFibre where
  I := unitDirectedIdx
  P _ := ()
  trans _ := true
  trans_refl _ := rfl
  trans_comp _ _ := rfl
  pt _ := ⟨1, by decide⟩
  pt_compat _ := rfl
  repIdx _ _ := ()
  repHom _ x := if x.1 = 1 then true else false
  rep_eval _ x := by
    rcases x with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
  rep_unique {_ _ _} f g heq := by
    refine ⟨(), trivial, trivial, ?_⟩
    cases f <;> cases g
    · rfl
    · have hv := congrArg Fin.val heq
      dsimp [nonGaloisFibre] at hv
      exact Nat.noConfusion hv
    · have hv := congrArg Fin.val heq
      dsimp [nonGaloisFibre] at hv
      exact Nat.noConfusion hv
    · rfl

private def nonGaloisConstEnd : NatEnd nonGaloisFibre where
  app (_ : Unit) _ := ⟨0, Nat.zero_lt_two⟩
  nat {_ _} f _ := by
    cases f <;> rfl

private theorem nonGalois_not_invertible :
    ¬ ∃ τ : NatEnd nonGaloisFibre, ∀ X x, nonGaloisConstEnd.app X (τ.app X x) = x := by
  rintro ⟨τ, hτ⟩
  have hv := congrArg Fin.val (hτ () ⟨1, by decide⟩)
  dsimp [nonGaloisConstEnd] at hv
  exact Nat.noConfusion hv

private theorem nonGalois_witness :
    Nonempty (ProRepSystem nonGaloisCat nonGaloisFibre) ∧
    (∃ σ : NatEnd nonGaloisFibre,
      ¬ ∃ τ : NatEnd nonGaloisFibre, ∀ X x, σ.app X (τ.app X x) = x) ∧
    IsEmpty (ProGaloisSystem nonGaloisCat nonGaloisFibre) := by
  refine ⟨⟨nonGaloisProRep⟩, ⟨nonGaloisConstEnd, nonGalois_not_invertible⟩, ⟨fun G => ?_⟩⟩
  rcases natEnd_invertible G nonGaloisConstEnd with ⟨τ, _, hright⟩
  exact nonGalois_not_invertible ⟨τ, hright⟩

end OMA.P_mo_419650

theorem OMA.solution : type_of% @OMA.S_mo_419650.main :=
  ⟨OMA.P_mo_419650.proGalois_implies_profinite,
   OMA.P_mo_419650.dyadic_witness,
   OMA.P_mo_419650.nonGalois_witness⟩
