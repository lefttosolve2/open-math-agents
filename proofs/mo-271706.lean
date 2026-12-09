import OMAStatements.S_mo_271706

namespace OMA.P_mo_271706
open OMA.S_mo_271706

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

private theorem mem_finList : ∀ {n : Nat} (j : Fin n), j ∈ finList n
  | 0, j => Fin.elim0 j
  | _ + 1, ⟨0, _⟩ => List.mem_cons.mpr (Or.inl rfl)
  | _ + 1, ⟨k + 1, hk⟩ => List.mem_cons.mpr (Or.inr (List.mem_map.mpr
      ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finList ⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩))

private def liftSupport {V : Type} (wCount : V → Nat) :
    List V → List (Sigma fun v : V => Fin (wCount v))
  | [] => []
  | v :: vs => (finList (wCount v)).map (fun j => ⟨v, j⟩) ++ liftSupport wCount vs

private theorem not_mem_liftSupport {V : Type} (wCount : V → Nat) :
    ∀ (S : List V) (v : V) (j : Fin (wCount v)), ⟨v, j⟩ ∉ liftSupport wCount S → v ∉ S
  | [], _, _, _, hv => by cases hv
  | u :: us, v, j, hnot, hmem => by
    cases List.mem_cons.mp hmem with
    | inl hvu => subst hvu; apply hnot; exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, mem_finList j, rfl⟩))
    | inr hus => exact not_mem_liftSupport wCount us v j (fun h => hnot (List.mem_append.mpr (Or.inr h))) hus

private def unionList {V : Type} : (k : Nat) → (Fin k → List V) → List V
  | 0, _ => []
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ ++ unionList k (fun i => f i.succ)

private theorem not_mem_unionList {V : Type} :
    ∀ (k : Nat) (f : Fin k → List V) (v : V), v ∉ unionList k f → ∀ ψ : Fin k, v ∉ f ψ
  | 0, _, _, _, ψ => Fin.elim0 ψ
  | _ + 1, _, _, hnot, ⟨0, _⟩ => fun h => hnot (List.mem_append.mpr (Or.inl h))
  | k + 1, f, v, hnot, ⟨i + 1, hi⟩ => not_mem_unionList k (fun r => f r.succ) v
      (fun h => hnot (List.mem_append.mpr (Or.inr h))) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private def ideleEquiv (m : Nat) (V : Type) (D : IdelicSetup m V) :
    AbGroupEquiv (ideleKG D) (piAbGroup (ideleKψ D)) where
  toEquiv :=
    { toFun := fun x ψ =>
        ⟨fun w => (D.localEquiv w.1).toEquiv (x.1 w.1) ψ w.2, by
          cases x.2 with | intro Sx hx =>
          refine ⟨liftSupport (D.wCount ψ) Sx, fun w hw => ?_⟩
          exact ((D.localUnit_iff w.1 (x.1 w.1)).mp
            (hx w.1 (not_mem_liftSupport (D.wCount ψ) Sx w.1 w.2 hw))) ψ w.2⟩
      invFun := fun y =>
        ⟨fun v => (D.localEquiv v).toEquiv.symm (fun ψ j => (y ψ).1 ⟨v, j⟩), by
          let projS : Fin m → List V := fun ψ => (Classical.choose (y ψ).2).map Sigma.fst
          refine ⟨unionList m projS, fun v hv => ?_⟩
          apply (D.localUnit_iff v _).mpr
          intro ψ j
          dsimp only
          rw [congrFun (congrFun ((D.localEquiv v).toEquiv.apply_symm_apply (fun ψ j => (y ψ).1 ⟨v, j⟩)) ψ) j]
          have hvψ : v ∉ projS ψ := not_mem_unionList m projS v hv ψ
          exact Classical.choose_spec (y ψ).2 ⟨v, j⟩
            fun hmem => hvψ (List.mem_map.mpr ⟨⟨v, j⟩, hmem, rfl⟩)⟩
      left_inv := fun x => Subtype.ext (funext fun v => (D.localEquiv v).toEquiv.left_inv (x.1 v))
      right_inv := fun y => funext fun ψ => Subtype.ext (funext fun w =>
        congrFun (congrFun ((D.localEquiv w.1).toEquiv.right_inv _) ψ) w.2) }
  map_mul := fun x₁ x₂ => funext fun ψ => Subtype.ext (funext fun w =>
    congrFun (congrFun ((D.localEquiv w.1).map_mul (x₁.1 w.1) (x₂.1 w.1)) ψ) w.2)

private theorem ideleEquiv_map_inv {m : Nat} {V : Type} (D : IdelicSetup m V)
    (Φ : AbGroupEquiv (ideleKG D) (piAbGroup (ideleKψ D))) (x : (ideleKG D).carrier) :
    Φ.toEquiv ((ideleKG D).inv x) = (piAbGroup (ideleKψ D)).inv (Φ.toEquiv x) := by
  have h1 : (piAbGroup (ideleKψ D)).mul (Φ.toEquiv x) (Φ.toEquiv ((ideleKG D).inv x)) =
      (piAbGroup (ideleKψ D)).one := by
    rw [← Φ.map_mul, (ideleKG D).mul_comm, (ideleKG D).mul_left_inv]
    have h0 := Φ.map_mul (ideleKG D).one (ideleKG D).one
    rw [(ideleKG D).one_mul] at h0
    have h2 := congrArg ((piAbGroup (ideleKψ D)).mul
      ((piAbGroup (ideleKψ D)).inv (Φ.toEquiv (ideleKG D).one))) h0
    rw [(piAbGroup (ideleKψ D)).mul_left_inv, ← (piAbGroup (ideleKψ D)).mul_assoc,
        (piAbGroup (ideleKψ D)).mul_left_inv, (piAbGroup (ideleKψ D)).one_mul] at h2
    exact h2.symm
  have h3 := congrArg ((piAbGroup (ideleKψ D)).mul ((piAbGroup (ideleKψ D)).inv (Φ.toEquiv x))) h1
  rw [← (piAbGroup (ideleKψ D)).mul_assoc, (piAbGroup (ideleKψ D)).mul_left_inv,
      (piAbGroup (ideleKψ D)).one_mul, (piAbGroup (ideleKψ D)).mul_comm _ (piAbGroup (ideleKψ D)).one,
      (piAbGroup (ideleKψ D)).one_mul] at h3
  exact h3

private theorem cl_iso {m : Nat} {V : Type} (D : IdelicSetup m V)
    (P_KG : Subgroup (ideleKG D)) (P_ψ : ∀ ψ, Subgroup (ideleKψ D ψ))
    (hP : ∀ x, P_KG.mem x ↔ ∀ ψ, (P_ψ ψ).mem ((ideleEquiv m V D).toEquiv x ψ)) :
    Nonempty (AbGroupEquiv
      (quotientAbGroup (ideleKG D) (mulSubgroup P_KG (globalUnitSubgroup D.Gv D.Mv)))
      (piAbGroup fun ψ => quotientAbGroup (ideleKψ D ψ)
        (mulSubgroup (P_ψ ψ) (globalUnitSubgroup
          (fun w : Σ v : V, Fin (D.wCount ψ v) => D.L ψ w.1 w.2)
          (fun w => D.U_loc ψ w.1 w.2))))) := by
  let Φ := ideleEquiv m V D
  let U_KG := globalUnitSubgroup D.Gv D.Mv
  let U_ψ : ∀ ψ, Subgroup (ideleKψ D ψ) := fun ψ => globalUnitSubgroup
    (fun w : Σ v : V, Fin (D.wCount ψ v) => D.L ψ w.1 w.2) (fun w => D.U_loc ψ w.1 w.2)
  let H_KG := mulSubgroup P_KG U_KG
  let H_ψ : ∀ ψ, Subgroup (ideleKψ D ψ) := fun ψ => mulSubgroup (P_ψ ψ) (U_ψ ψ)
  have hU : ∀ x, U_KG.mem x ↔ ∀ ψ, (U_ψ ψ).mem (Φ.toEquiv x ψ) := fun x =>
    ⟨fun hx ψ w => ((D.localUnit_iff w.1 (x.1 w.1)).mp (hx w.1)) ψ w.2,
     fun hy v => (D.localUnit_iff v (x.1 v)).mpr fun ψ j => hy ψ ⟨v, j⟩⟩
  have hH : ∀ x, H_KG.mem x ↔ ∀ ψ, (H_ψ ψ).mem (Φ.toEquiv x ψ) := by
    intro x
    constructor
    · intro hx ψ
      cases hx with | intro p hx1 => cases hx1 with | intro u hx2 =>
      cases hx2 with | intro hp hx3 => cases hx3 with | intro hu hxeq =>
      refine ⟨Φ.toEquiv p ψ, Φ.toEquiv u ψ, (hP p).mp hp ψ, (hU u).mp hu ψ, ?_⟩
      rw [hxeq]; exact congrFun (Φ.map_mul p u) ψ
    · intro hy
      let pf : (piAbGroup (ideleKψ D)).carrier := fun ψ => Classical.choose (hy ψ)
      let uf : (piAbGroup (ideleKψ D)).carrier := fun ψ => Classical.choose (Classical.choose_spec (hy ψ))
      refine ⟨Φ.toEquiv.symm pf, Φ.toEquiv.symm uf, ?_, ?_, ?_⟩
      · apply (hP _).mpr; intro ψ; rw [Φ.toEquiv.apply_symm_apply]
        exact (Classical.choose_spec (Classical.choose_spec (hy ψ))).1
      · apply (hU _).mpr; intro ψ; rw [Φ.toEquiv.apply_symm_apply]
        exact (Classical.choose_spec (Classical.choose_spec (hy ψ))).2.1
      · apply Φ.toEquiv.injective
        rw [Φ.map_mul, Φ.toEquiv.apply_symm_apply, Φ.toEquiv.apply_symm_apply]
        funext ψ; exact (Classical.choose_spec (Classical.choose_spec (hy ψ))).2.2
  refine ⟨{
    toEquiv :=
      { toFun := Quotient.lift (fun x ψ => Quotient.mk (modSetoid (ideleKψ D ψ) (H_ψ ψ)) (Φ.toEquiv x ψ)) (by
          intro x₁ x₂ hx; funext ψ; apply Quotient.sound
          change (H_ψ ψ).mem ((ideleKψ D ψ).mul (Φ.toEquiv x₁ ψ) ((ideleKψ D ψ).inv (Φ.toEquiv x₂ ψ)))
          have hmul : (ideleKψ D ψ).mul (Φ.toEquiv x₁ ψ) ((ideleKψ D ψ).inv (Φ.toEquiv x₂ ψ)) =
              Φ.toEquiv ((ideleKG D).mul x₁ ((ideleKG D).inv x₂)) ψ := by
            rw [Φ.map_mul, ideleEquiv_map_inv]; rfl
          rw [hmul]; exact (hH _).mp hx ψ)
        invFun := fun q => Quotient.mk (modSetoid (ideleKG D) H_KG)
          (Φ.toEquiv.symm (fun ψ => Classical.choose (Quotient.exists_rep (q ψ))))
        left_inv := Quotient.ind fun x => by
          apply Quotient.sound; apply (hH _).mpr; intro ψ
          rw [Φ.map_mul, ideleEquiv_map_inv]
          let f : (ψ' : Fin m) → (ideleKψ D ψ').carrier := fun ψ' =>
            Classical.choose (Quotient.exists_rep (Quotient.mk (modSetoid (ideleKψ D ψ') (H_ψ ψ')) (Φ.toEquiv x ψ')))
          have hrep : Φ.toEquiv (Φ.toEquiv.symm f) ψ = f ψ := congrFun (Φ.toEquiv.apply_symm_apply f) ψ
          change (H_ψ ψ).mem ((ideleKψ D ψ).mul (Φ.toEquiv (Φ.toEquiv.symm f) ψ) ((ideleKψ D ψ).inv (Φ.toEquiv x ψ)))
          rw [hrep]
          exact Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (modSetoid (ideleKψ D ψ) (H_ψ ψ)) (Φ.toEquiv x ψ))))
        right_inv := fun q => by
          funext ψ; dsimp
          let f : (ψ' : Fin m) → (ideleKψ D ψ').carrier := fun ψ' => Classical.choose (Quotient.exists_rep (q ψ'))
          have hrep : Φ.toEquiv (Φ.toEquiv.symm f) ψ = f ψ := congrFun (Φ.toEquiv.apply_symm_apply f) ψ
          change Quotient.mk (modSetoid (ideleKψ D ψ) (H_ψ ψ)) (Φ.toEquiv (Φ.toEquiv.symm f) ψ) = q ψ
          rw [hrep]; exact Classical.choose_spec (Quotient.exists_rep (q ψ)) }
    map_mul := fun a b => Quotient.inductionOn₂ a b fun x₁ x₂ => by
      funext ψ; exact congrArg (Quotient.mk (modSetoid (ideleKψ D ψ) (H_ψ ψ))) (congrFun (Φ.map_mul x₁ x₂) ψ) }⟩

private theorem hom_equiv_part
    (Ω Ghat Y : Type) (m : Nat)
    (mulΩ : Ω → Ω → Ω) (oneΩ : Ω) (invΩ : Ω → Ω)
    (actG : Ω → Ghat → Ghat) (actY : Ω → Y → Y)
    (orb : Ghat → Fin m) (rep : Fin m → Ghat)
    (hmul_l : ∀ σ, mulΩ (invΩ σ) σ = oneΩ) (hmul_r : ∀ σ, mulΩ σ (invΩ σ) = oneΩ)
    (hactG : ∀ σ τ χ, actG (mulΩ σ τ) χ = actG σ (actG τ χ))
    (hactY : ∀ σ τ y, actY (mulΩ σ τ) y = actY σ (actY τ y))
    (hactG_one : ∀ χ, actG oneΩ χ = χ) (hactY_one : ∀ y, actY oneΩ y = y)
    (horb_rep : ∀ ψ, orb (rep ψ) = ψ) (horb_act : ∀ σ χ, orb (actG σ χ) = orb χ)
    (htrans : ∀ χ, ∃ σ, actG σ (rep (orb χ)) = χ) :
    Nonempty ({ f : Ghat → Y // ∀ σ χ, f (actG σ χ) = actY σ (f χ) } ≃
      (∀ ψ : Fin m, { y : Y // ∀ σ, actG σ (rep ψ) = rep ψ → actY σ y = y })) := by
  refine ⟨{
    toFun := fun f ψ => ⟨f.1 (rep ψ), fun σ hσ => by rw [← f.2 σ (rep ψ), hσ]⟩
    invFun := fun g =>
      ⟨fun χ => actY (Classical.choose (htrans χ)) (g (orb χ)).1, by
        intro τ χ
        let σ₁ := Classical.choose (htrans χ)
        let σ₂ := Classical.choose (htrans (actG τ χ))
        have h1 : actG σ₁ (rep (orb χ)) = χ := Classical.choose_spec (htrans χ)
        have h2 : actG σ₂ (rep (orb (actG τ χ))) = actG τ χ := Classical.choose_spec (htrans (actG τ χ))
        rw [horb_act] at h2
        have hstab : actG (mulΩ (invΩ σ₂) (mulΩ τ σ₁)) (rep (orb χ)) = rep (orb χ) := by
          rw [hactG, hactG, h1, ← h2, ← hactG, hmul_l, hactG_one]
        have hy2 := congrArg (actY σ₂) ((g (orb χ)).2 (mulΩ (invΩ σ₂) (mulΩ τ σ₁)) hstab)
        rw [← hactY] at hy2
        have hcancel : actY (mulΩ σ₂ (mulΩ (invΩ σ₂) (mulΩ τ σ₁))) (g (orb χ)).1 =
            actY (mulΩ τ σ₁) (g (orb χ)).1 := by
          rw [hactY, hactY, ← hactY σ₂ (invΩ σ₂), hmul_r, hactY_one]
        rw [hcancel, hactY] at hy2
        change actY σ₂ (g (orb (actG τ χ))).1 = actY τ (actY σ₁ (g (orb χ)).1)
        rw [congrArg (fun x => (g x).1) (horb_act τ χ)]
        exact hy2.symm⟩
    left_inv := fun f => Subtype.ext (funext fun χ => by
      dsimp; rw [← f.2 (Classical.choose (htrans χ)) (rep (orb χ)), Classical.choose_spec (htrans χ)])
    right_inv := fun g => funext fun ψ => Subtype.ext (by
      dsimp
      have hrep : rep (orb (rep ψ)) = rep ψ := congrArg rep (horb_rep ψ)
      have hspec : actG (Classical.choose (htrans (rep ψ))) (rep ψ) = rep ψ :=
        Eq.trans (congrArg (actG (Classical.choose (htrans (rep ψ)))) hrep.symm)
          (Classical.choose_spec (htrans (rep ψ)))
      rw [congrArg (fun x => (g x).1) (horb_rep ψ)]
      exact (g ψ).2 _ hspec) }⟩

end OMA.P_mo_271706

theorem OMA.solution : type_of% @OMA.S_mo_271706.main := by
  open OMA.S_mo_271706 OMA.P_mo_271706 in
  refine ⟨fun m V D => ⟨ideleEquiv m V D, fun x ψ v j => rfl, fun P_KG P_ψ hP => cl_iso D P_KG P_ψ hP⟩,
    hom_equiv_part,
    ⟨fun ψ p => if ψ.1 = 0 then 1 else if p % 3 = 1 then 2 else 1,
     fun ψ p => by
       cases ψ with | mk i hi =>
       cases i with
       | zero => exact Nat.zero_lt_one
       | succ i' =>
         dsimp
         by_cases h : p % 3 = 1
         · rw [if_pos h]; exact Nat.zero_lt_succ 1
         · rw [if_neg h]; exact Nat.zero_lt_one,
     fun p => rfl, rfl, rfl⟩⟩
