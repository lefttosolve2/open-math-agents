import OMAStatements.S_mo_137251
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_137251

namespace OMA.P_mo_137251

theorem index (M : SmoothProjMorphism) : HasExactIndex M.fStar M.fiberCompCount := by
  refine ⟨M.liftComp, ?_, ?_⟩
  · intro γ
    let c := M.monodromy γ M.baseComp
    have hc : M.monodromy (M.liftComp c) M.baseComp = c := M.h_liftComp c
    have hf : M.monodromy (M.pi1B.mul (M.pi1B.inv (M.liftComp c)) γ) M.baseComp =
        M.baseComp := by
      rw [M.act_mul]
      change M.monodromy (M.pi1B.inv (M.liftComp c)) c = M.baseComp
      calc
        _ = M.monodromy (M.pi1B.inv (M.liftComp c))
            (M.monodromy (M.liftComp c) M.baseComp) :=
          congrArg (M.monodromy (M.pi1B.inv (M.liftComp c))) hc.symm
        _ = M.baseComp := by rw [← M.act_mul, M.pi1B.inv_mul, M.act_one]
    obtain ⟨x, hx⟩ := (M.exact_at_pi1B _).mpr hf
    exact ⟨c, x, by rw [hx, ← M.pi1B.mul_assoc, M.pi1B.mul_inv, M.pi1B.one_mul]⟩
  · intro j k hjk
    obtain ⟨x, hx⟩ := hjk
    have hf := (M.exact_at_pi1B _).mp ⟨x, hx.symm⟩
    calc
      j = M.monodromy (M.liftComp j) M.baseComp := (M.h_liftComp j).symm
      _ = M.monodromy (M.liftComp j)
          (M.monodromy (M.pi1B.mul (M.pi1B.inv (M.liftComp j)) (M.liftComp k))
            M.baseComp) := by rw [hf]
      _ = M.monodromy (M.pi1B.mul (M.liftComp j)
          (M.pi1B.mul (M.pi1B.inv (M.liftComp j)) (M.liftComp k))) M.baseComp :=
        (M.act_mul _ _ _).symm
      _ = M.monodromy (M.liftComp k) M.baseComp := by
        rw [← M.pi1B.mul_assoc, M.pi1B.mul_inv, M.pi1B.one_mul]
      _ = k := M.h_liftComp k

theorem surj_iff (M : SmoothProjMorphism) : IsSurjective M.fStar ↔ M.fiberCompCount = 1 := by
  constructor
  · intro hs
    rw [← Fintype.card_fin M.fiberCompCount, Fintype.card_eq_one_iff]
    refine ⟨M.baseComp, fun c => ?_⟩
    exact (M.h_liftComp c).symm.trans ((M.exact_at_pi1B _).mp (hs (M.liftComp c)))
  · intro hc γ
    have hcard : Fintype.card (Fin M.fiberCompCount) = 1 := by
      simpa only [Fintype.card_fin] using hc
    obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp hcard
    exact (M.exact_at_pi1B γ).mpr ((hc _).trans (hc _).symm)

theorem split (M : SmoothProjMorphism) (s : GrpHom M.pi1B M.pi1X)
    (hs : ∀ γ, M.fStar.toFun (s.toFun γ) = γ) :
    IsSurjective M.fStar ∧ M.fiberCompCount = 1 ∧
      ∀ x : M.pi1X.Carrier, ∃ y : M.pi1F.Carrier,
        M.pi1X.mul (M.iStar.toFun y) (s.toFun (M.fStar.toFun x)) = x := by
  have hsurj : IsSurjective M.fStar := fun γ => ⟨s.toFun γ, hs γ⟩
  refine ⟨hsurj, (surj_iff M).mp hsurj, ?_⟩
  intro x
  let b := s.toFun (M.fStar.toFun x)
  have hb : M.fStar.toFun b = M.fStar.toFun x := hs _
  have hk : M.fStar.toFun (M.pi1X.mul x (M.pi1X.inv b)) = M.pi1B.one := by
    rw [M.fStar.map_mul, ← hb, ← M.fStar.map_mul, M.pi1X.mul_inv, M.fStar.map_one]
  obtain ⟨y, hy⟩ := (M.exact_at_pi1X _).mp hk
  exact ⟨y, by change M.pi1X.mul (M.iStar.toFun y) b = x
               rw [hy, M.pi1X.mul_assoc, M.pi1X.inv_mul, M.pi1X.mul_one]⟩

theorem transport_surj {G H K : Grp} (e : H = K) (f : GrpHom G H)
    (hf : IsSurjective f) : IsSurjective (e ▸ f : GrpHom G K) := by
  subst K
  exact hf

abbrev triv : Grp where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := by intros; rfl
  one_mul := by intro a; cases a; rfl
  mul_one := by intro a; cases a; rfl
  inv_mul := by intros; rfl
  mul_inv := by intros; rfl

abbrev finGroup (d : Nat) [NeZero d] : Grp where
  Carrier := Fin d
  one := 0
  mul := (· + ·)
  inv := Neg.neg
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel

abbrev model (n d : Nat) (hd : 0 < d) [NeZero d] : SmoothProjMorphism where
  relDim := n
  pi1F := triv
  pi1X := triv
  pi1B := finGroup d
  iStar := ⟨id, rfl, fun _ _ => rfl⟩
  fStar := ⟨fun _ => 0, rfl, by intro a b; change (0 : Fin d) = 0 + 0; simp⟩
  fiberCompCount := d
  h_comp_pos := hd
  baseComp := 0
  monodromy := fun a b => a + b
  act_one := zero_add
  act_mul := add_assoc
  liftComp := id
  h_liftComp := add_zero
  exact_at_pi1X := by
    intro x
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  exact_at_pi1B := by
    intro γ
    change (∃ x : Unit, (0 : Fin d) = γ) ↔ γ + 0 = 0
    rw [add_zero]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩

end OMA.P_mo_137251

open OMA.P_mo_137251

theorem OMA.solution : type_of% @OMA.S_mo_137251.main := by
  refine ⟨index, surj_iff, split, ?_, ?_⟩
  · intro g h e hg
    let φ : GrpHom g.pi1X h.pi1X := e ▸ g.fStar
    have hs : IsSurjective φ := transport_surj e g.fStar ((surj_iff g).mpr hg)
    let f := grpHomComp h.fStar φ
    have he : ∀ γ : h.pi1B.Carrier, (∃ x : g.pi1X.Carrier, f.toFun x = γ) ↔
        (∃ b : h.pi1X.Carrier, h.fStar.toFun b = γ) := by
      intro γ
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨φ.toFun x, hx⟩
      · rintro ⟨b, hb⟩
        obtain ⟨x, hx⟩ := hs b
        exact ⟨x, by change h.fStar.toFun (φ.toFun x) = γ; rw [hx, hb]⟩
    change (∀ γ, _ ↔ _) ∧ HasExactIndex f h.fiberCompCount
    refine ⟨he, ?_⟩
    obtain ⟨r, hc, hd⟩ := index h
    refine ⟨r, ?_, ?_⟩
    · intro γ
      obtain ⟨j, b, hb⟩ := hc γ
      obtain ⟨x, hx⟩ := (he (h.fStar.toFun b)).mpr ⟨b, rfl⟩
      exact ⟨j, x, by rw [hx, hb]⟩
    · intro j k hjk
      obtain ⟨x, hx⟩ := hjk
      obtain ⟨b, hb⟩ := (he _).mp ⟨x, hx.symm⟩
      exact hd j k ⟨b, hb.symm⟩
  · intro n d hd
    letI : NeZero d := ⟨by omega⟩
    let M := model n d (by omega)
    refine ⟨M, rfl, rfl, ?_, index M⟩
    intro h
    have hh := (surj_iff M).mp h
    change d = 1 at hh
    omega
