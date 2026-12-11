import OMAStatements.S_mo_137251
import Mathlib.Algebra.Group.Fin.Basic

-- Crux: ∀ (M : SmoothProjMorphism) (γ : M.pi1B.Carrier) (c : Fin M.fiberCompCount),
--   (∃ x : M.pi1X.Carrier,
--     M.fStar.toFun x = M.pi1B.mul (M.pi1B.inv (M.liftComp c)) γ) ↔
--   M.monodromy γ M.baseComp = c

open OMA.S_mo_137251

private theorem mul_inv_mul (G : Grp) (a b : G.Carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem lift_difference (M : SmoothProjMorphism)
    (γ : M.pi1B.Carrier) (c : Fin M.fiberCompCount) :
    (∃ x : M.pi1X.Carrier,
      M.fStar.toFun x = M.pi1B.mul (M.pi1B.inv (M.liftComp c)) γ) ↔
    M.monodromy γ M.baseComp = c := by
  rw [M.exact_at_pi1B]
  constructor
  · intro h
    calc
      M.monodromy γ M.baseComp =
          M.monodromy (M.pi1B.mul (M.liftComp c)
            (M.pi1B.mul (M.pi1B.inv (M.liftComp c)) γ)) M.baseComp :=
        congrArg (fun δ => M.monodromy δ M.baseComp)
          (mul_inv_mul M.pi1B (M.liftComp c) γ).symm
      _ = c := by rw [M.act_mul, h, M.h_liftComp]
  · intro h
    calc
      M.monodromy (M.pi1B.mul (M.pi1B.inv (M.liftComp c)) γ) M.baseComp =
          M.monodromy (M.pi1B.inv (M.liftComp c)) c := by rw [M.act_mul, h]
      _ = M.monodromy (M.pi1B.inv (M.liftComp c))
          (M.monodromy (M.liftComp c) M.baseComp) :=
        congrArg (M.monodromy (M.pi1B.inv (M.liftComp c))) (M.h_liftComp c).symm
      _ = M.baseComp := by rw [← M.act_mul, M.pi1B.inv_mul, M.act_one]

private theorem exact_index (M : SmoothProjMorphism) :
    HasExactIndex M.fStar M.fiberCompCount := by
  refine ⟨M.liftComp, ?_, ?_⟩
  · intro γ
    obtain ⟨x, hx⟩ :=
      (lift_difference M γ (M.monodromy γ M.baseComp)).mpr rfl
    refine ⟨M.monodromy γ M.baseComp, x, ?_⟩
    rw [hx, mul_inv_mul]
  · rintro j k ⟨x, hx⟩
    calc
      j = M.monodromy (M.liftComp k) M.baseComp :=
        ((lift_difference M (M.liftComp k) j).mp ⟨x, hx.symm⟩).symm
      _ = k := M.h_liftComp k

private theorem surjective_iff_one (M : SmoothProjMorphism) :
    IsSurjective M.fStar ↔ M.fiberCompCount = 1 := by
  constructor
  · intro hs
    have hEq (c : Fin M.fiberCompCount) : c = M.baseComp :=
      (M.h_liftComp c).symm.trans ((M.exact_at_pi1B (M.liftComp c)).mp (hs (M.liftComp c)))
    have hPos := M.h_comp_pos
    by_contra h
    have hTwo : 1 < M.fiberCompCount := by omega
    have hFin : (⟨0, hPos⟩ : Fin M.fiberCompCount) = ⟨1, hTwo⟩ :=
      (hEq ⟨0, hPos⟩).trans (hEq ⟨1, hTwo⟩).symm
    have hNat : (0 : Nat) = 1 := congrArg Fin.val hFin
    omega
  · intro h γ
    apply (M.exact_at_pi1B γ).mpr
    apply Fin.ext
    have hAct := (M.monodromy γ M.baseComp).isLt
    have hBase := M.baseComp.isLt
    omega

private theorem transported_surjective {G H K : Grp} (e : H = K)
    (φ : GrpHom G H) (hφ : IsSurjective φ) :
    IsSurjective (e ▸ φ : GrpHom G K) := by
  subst K
  exact hφ

private def trivialGrp : Grp where
  Carrier := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul a := by cases a; rfl
  mul_one a := by cases a; rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

private abbrev cyclicGrp (d : Nat) [NeZero d] : Grp where
  Carrier := Fin d
  one := 0
  mul a b := a + b
  inv a := -a
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel

private def cyclicMorphism (n d : Nat) (hd : 0 < d) : SmoothProjMorphism := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact {
    relDim := n
    pi1F := trivialGrp
    pi1X := trivialGrp
    pi1B := cyclicGrp d
    iStar := {
      toFun := id
      map_one := rfl
      map_mul := fun _ _ => rfl }
    fStar := {
      toFun := fun _ => (0 : Fin d)
      map_one := rfl
      map_mul := fun _ _ => (zero_add (0 : Fin d)).symm }
    fiberCompCount := d
    h_comp_pos := hd
    baseComp := 0
    monodromy := fun (γ : Fin d) c => γ + c
    act_one := zero_add
    act_mul := fun (a b c : Fin d) => add_assoc a b c
    liftComp := id
    h_liftComp := add_zero
    exact_at_pi1X := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
    exact_at_pi1B := by
      intro γ
      change (∃ _ : Unit, (0 : Fin d) = γ) ↔ (γ : Fin d) + 0 = 0
      rw [add_zero]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩ }

theorem OMA.solution : type_of% @OMA.S_mo_137251.main := by
  refine ⟨exact_index, surjective_iff_one, ?_, ?_, ?_⟩
  · intro M sStar hs
    have hsurj : IsSurjective M.fStar := fun γ => ⟨sStar.toFun γ, hs γ⟩
    refine ⟨hsurj, (surjective_iff_one M).mp hsurj, ?_⟩
    intro x
    let t := sStar.toFun (M.fStar.toFun x)
    have ht : M.fStar.toFun t = M.fStar.toFun x := hs (M.fStar.toFun x)
    have hker : M.fStar.toFun (M.pi1X.mul x (M.pi1X.inv t)) = M.pi1B.one := by
      calc
        M.fStar.toFun (M.pi1X.mul x (M.pi1X.inv t)) =
            M.fStar.toFun (M.pi1X.mul t (M.pi1X.inv t)) := by
          simp only [M.fStar.map_mul, ht]
        _ = M.pi1B.one := by rw [M.pi1X.mul_inv, M.fStar.map_one]
    obtain ⟨y, hy⟩ := (M.exact_at_pi1X _).mp hker
    refine ⟨y, ?_⟩
    change M.pi1X.mul (M.iStar.toFun y) t = x
    rw [hy, M.pi1X.mul_assoc, M.pi1X.inv_mul, M.pi1X.mul_one]
  · intro g h heq hg
    let gStar : GrpHom g.pi1X h.pi1X := heq ▸ g.fStar
    have hsurj : IsSurjective gStar :=
      transported_surjective heq g.fStar ((surjective_iff_one g).mpr hg)
    let fStar := grpHomComp h.fStar gStar
    have hrange (γ : h.pi1B.Carrier) :
        (∃ x : g.pi1X.Carrier, fStar.toFun x = γ) ↔
        (∃ b : h.pi1X.Carrier, h.fStar.toFun b = γ) := by
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨gStar.toFun x, hx⟩
      · rintro ⟨b, hb⟩
        obtain ⟨x, hx⟩ := hsurj b
        exact ⟨x, (congrArg h.fStar.toFun hx).trans hb⟩
    change (∀ γ, (∃ x, fStar.toFun x = γ) ↔ (∃ b, h.fStar.toFun b = γ)) ∧
      HasExactIndex fStar h.fiberCompCount
    obtain ⟨reps, hcover, hsep⟩ := exact_index h
    refine ⟨hrange, reps, ?_, ?_⟩
    · intro γ
      obtain ⟨j, b, hb⟩ := hcover γ
      obtain ⟨x, hx⟩ := (hrange (h.fStar.toFun b)).mpr ⟨b, rfl⟩
      exact ⟨j, x, (congrArg (h.pi1B.mul (reps j)) hx).trans hb⟩
    · rintro j k ⟨x, hx⟩
      obtain ⟨b, hb⟩ := (hrange _).mp ⟨x, hx.symm⟩
      exact hsep j k ⟨b, hb.symm⟩
  · intro n d hd
    have hPos : 0 < d := by omega
    let M := cyclicMorphism n d hPos
    refine ⟨M, rfl, rfl, ?_, exact_index M⟩
    intro hs
    have h := (surjective_iff_one M).mp hs
    change d = 1 at h
    omega
