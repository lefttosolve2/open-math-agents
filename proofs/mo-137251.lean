import OMAStatements.S_mo_137251
import Mathlib

-- Problem: mo-137251
-- Upstream: https://mathoverflow.net/questions/137251
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_137251

open OMA.S_mo_137251

theorem undo_mul (G : Grp) (a b : G.Carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem undo_act (M : SmoothProjMorphism) (a : M.pi1B.Carrier)
    (c : Fin M.fiberCompCount) :
    M.monodromy (M.pi1B.inv a) (M.monodromy a c) = c := by
  rw [← M.act_mul, M.pi1B.inv_mul, M.act_one]

theorem index_of_morphism (M : SmoothProjMorphism) :
    HasExactIndex M.fStar M.fiberCompCount := by
  refine ⟨M.liftComp, ?_, ?_⟩
  · intro h
    let j := M.monodromy h M.baseComp
    have hj : M.monodromy (M.liftComp j) M.baseComp = j := M.h_liftComp j
    have hfix : M.monodromy (M.pi1B.mul (M.pi1B.inv (M.liftComp j)) h)
        M.baseComp = M.baseComp := by
      rw [M.act_mul]
      change M.monodromy (M.pi1B.inv (M.liftComp j)) j = M.baseComp
      calc
        _ = M.monodromy (M.pi1B.inv (M.liftComp j))
            (M.monodromy (M.liftComp j) M.baseComp) :=
          congrArg (M.monodromy (M.pi1B.inv (M.liftComp j))) hj.symm
        _ = _ := undo_act M _ _
    obtain ⟨x, hx⟩ := (M.exact_at_pi1B _).mpr hfix
    refine ⟨j, x, ?_⟩
    rw [hx, undo_mul]
  · rintro j k ⟨x, hx⟩
    have hfix := (M.exact_at_pi1B _).mp ⟨x, hx.symm⟩
    rw [M.act_mul, M.h_liftComp] at hfix
    have hh := congrArg (M.monodromy (M.liftComp j)) hfix
    rw [← M.act_mul, M.pi1B.mul_inv, M.act_one, M.h_liftComp] at hh
    exact hh.symm

theorem surj_iff (M : SmoothProjMorphism) :
    IsSurjective M.fStar ↔ M.fiberCompCount = 1 := by
  constructor
  · intro hs
    have hc (c : Fin M.fiberCompCount) : c = M.baseComp :=
      (M.h_liftComp c).symm.trans ((M.exact_at_pi1B _).mp (hs (M.liftComp c)))
    by_contra hn
    have hpos := M.h_comp_pos
    have h0 := congrArg Fin.val (hc ⟨0, hpos⟩)
    have h1 := congrArg Fin.val (hc ⟨1, by omega⟩)
    change 0 = M.baseComp.val at h0
    change 1 = M.baseComp.val at h1
    omega
  · intro h γ
    apply (M.exact_at_pi1B γ).mpr
    apply Fin.ext
    have h1 := (M.monodromy γ M.baseComp).isLt
    have h2 := M.baseComp.isLt
    omega

theorem section_factor (M : SmoothProjMorphism) (s : GrpHom M.pi1B M.pi1X)
    (hs : ∀ γ, M.fStar.toFun (s.toFun γ) = γ) :
    IsSurjective M.fStar ∧ M.fiberCompCount = 1 ∧
    ∀ x : M.pi1X.Carrier, ∃ y : M.pi1F.Carrier,
      M.pi1X.mul (M.iStar.toFun y) (s.toFun (M.fStar.toFun x)) = x := by
  have hsurj : IsSurjective M.fStar := fun γ => ⟨s.toFun γ, hs γ⟩
  refine ⟨hsurj, (surj_iff M).mp hsurj, ?_⟩
  intro x
  let z := s.toFun (M.fStar.toFun x)
  have hz : M.fStar.toFun z = M.fStar.toFun x := hs _
  have hker : M.fStar.toFun (M.pi1X.mul x (M.pi1X.inv z)) = M.pi1B.one := by
    rw [M.fStar.map_mul, ← hz, ← M.fStar.map_mul, M.pi1X.mul_inv, M.fStar.map_one]
  obtain ⟨y, hy⟩ := (M.exact_at_pi1X _).mp hker
  change ∃ y, M.pi1X.mul (M.iStar.toFun y) z = x
  refine ⟨y, ?_⟩
  rw [hy, M.pi1X.mul_assoc, M.pi1X.inv_mul, M.pi1X.mul_one]

theorem transport_surj {A B C : Grp} (e : B = C) (f : GrpHom A B)
    (hf : IsSurjective f) : IsSurjective (e ▸ f) := by
  subst C
  exact hf

theorem comp_image {A B C : Grp} (f : GrpHom A B) (g : GrpHom B C)
    (hf : IsSurjective f) (c : C.Carrier) :
    (∃ x : A.Carrier, (grpHomComp g f).toFun x = c) ↔
      ∃ b : B.Carrier, g.toFun b = c := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f.toFun x, hx⟩
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx⟩ := hf b
    exact ⟨x, (congrArg g.toFun hx).trans hb⟩

theorem index_transfer {A B C : Grp} (f : GrpHom A C) (g : GrpHom B C)
    (h : ∀ c, (∃ x, f.toFun x = c) ↔ (∃ y, g.toFun y = c))
    {d : Nat} (hg : HasExactIndex g d) : HasExactIndex f d := by
  obtain ⟨reps, cover, distinct⟩ := hg
  refine ⟨reps, ?_, ?_⟩
  · intro c
    obtain ⟨j, y, hy⟩ := cover c
    obtain ⟨x, hx⟩ := (h (g.toFun y)).mpr ⟨y, rfl⟩
    exact ⟨j, x, by rw [hx, hy]⟩
  · rintro j k ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (h (f.toFun x)).mp ⟨x, rfl⟩
    exact distinct j k ⟨y, hx.trans hy.symm⟩

def ofAddGroup (A : Type) [AddGroup A] : Grp where
  Carrier := A
  one := 0
  mul := (· + ·)
  inv := Neg.neg
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel

def trivial : Grp where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := by intros; rfl
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  inv_mul := by intros; rfl
  mul_inv := by intros; rfl

def trivialHom (G : Grp) : GrpHom trivial G where
  toFun := fun _ => G.one
  map_one := rfl
  map_mul := by intro _ _; exact (G.one_mul _).symm

def exampleMorphism (n d : Nat) (hd : 0 < d) : SmoothProjMorphism := by
  letI : NeZero d := ⟨ne_of_gt hd⟩
  exact {
    relDim := n
    pi1F := trivial
    pi1X := trivial
    pi1B := ofAddGroup (Fin d)
    iStar := trivialHom trivial
    fStar := trivialHom (ofAddGroup (Fin d))
    fiberCompCount := d
    h_comp_pos := hd
    baseComp := 0
    monodromy := fun (a : Fin d) c => a + c
    act_one := fun c => zero_add c
    act_mul := fun (a b : Fin d) c => add_assoc a b c
    liftComp := id
    h_liftComp := fun c => add_zero c
    exact_at_pi1X := by
      intro x
      constructor
      · intro _
        change Unit at x
        cases x
        exact ⟨(), rfl⟩
      · intro _
        rfl
    exact_at_pi1B := by
      intro γ
      change Fin d at γ
      change (∃ _ : Unit, (0 : Fin d) = γ) ↔ γ + 0 = 0
      rw [add_zero]
      constructor
      · rintro ⟨_, h⟩
        exact h.symm
      · intro h
        exact ⟨(), h.symm⟩
  }

end OMA.Aux_mo_137251

open OMA.S_mo_137251 OMA.Aux_mo_137251 in
theorem OMA.solution : type_of% @OMA.S_mo_137251.main := by
  refine ⟨index_of_morphism, surj_iff, section_factor, ?_, ?_⟩
  · intro g h heq hg
    let f := (heq ▸ g.fStar : GrpHom g.pi1X h.pi1X)
    have hf : IsSurjective f := transport_surj heq g.fStar ((surj_iff g).mpr hg)
    have himg := comp_image f h.fStar hf
    exact ⟨himg, index_transfer _ _ himg (index_of_morphism h)⟩
  · intro n d hd
    let M := exampleMorphism n d (by omega)
    have hdim : M.relDim = n := rfl
    have hcount : M.fiberCompCount = d := rfl
    refine ⟨M, hdim, hcount, ?_, ?_⟩
    · intro hs
      have h := (surj_iff M).mp hs
      omega
    · exact hcount ▸ index_of_morphism M
