import OMAStatements.S_mo_225681
import Mathlib

-- Problem: mo-225681
-- Upstream: https://mathoverflow.net/questions/225681
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_225681

open OMA.S_mo_225681

def regular (G : Grp) : GMod G where
  Carrier := G.Carrier
  act := G.mul
  act_one := G.one_mul
  act_mul := G.mul_assoc

def point (G : Grp) : GMod G where
  Carrier := Unit
  act _ _ := ()
  act_one _ := rfl
  act_mul _ _ _ := rfl

def toPoint (G : Grp) : GModHom (regular G) (point G) where
  toFun _ := ()
  map_act _ _ := rfl

lemma split_toPoint (G : Grp) : IsSplitSurj (toPoint G) :=
  ⟨fun _ => G.one, fun y => by cases y; rfl⟩

def fixedPoint (G : Grp) : Invariants (point G) :=
  ⟨(), fun _ => rfl⟩

lemma regular_fixed (G : Grp) (x : Invariants (regular G)) (g : G.Carrier) :
    g = G.one := by
  let y : G.Carrier := x.val
  have h : G.mul g y = y := x.property g
  have h' := congrArg (fun a : G.Carrier => G.mul a (G.inv y)) h
  change G.mul (G.mul g y) (G.inv y) = G.mul y (G.inv y) at h'
  rw [G.mul_assoc, G.mul_inv, G.mul_one] at h'
  exact h' 

lemma trivial_of_split {H : Grp} (h : IsSplitLinearlyReductive H) :
    ∀ g : H.Carrier, g = H.one := by
  obtain ⟨x, _⟩ := h (regular H) (point H) (toPoint H) (split_toPoint H) (fixedPoint H)
  exact regular_fixed H x

lemma suff (G H : Grp) (ι : GrpHom H G) (h : IsSplitLinearlyReductive H) :
    IsExactInd G H ι := by
  intro M N f hf β
  obtain ⟨s, hs⟩ := hf
  refine ⟨⟨fun g => s (β.val g), ?_⟩, ?_⟩
  · intro a g
    rw [trivial_of_split h a, ι.map_one, G.mul_one, M.act_one]
  · apply Subtype.ext
    funext g
    exact hs (β.val g)

lemma necess (G H : Grp) (ι : GrpHom H G) (hG : IsLinearlyReductive G)
    (h : IsExactInd G H ι) : IsSplitLinearlyReductive H := by
  intro M N f hf y
  obtain ⟨x, hx⟩ := hG (indMod G H ι M) (indMod G H ι N) (indMap G H ι f)
    (h M N f hf) (frobConst G H ι N y)
  refine ⟨frobEval G H ι M x, ?_⟩
  apply Subtype.ext
  exact congrArg (fun z : Invariants (indMod G H ι N) => z.val.val G.one) hx

def integers : Grp where
  Carrier := ℤ
  one := 0
  mul := (· + ·)
  inv := Neg.neg
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel

lemma no_integer_fixed (x : Invariants (regular integers)) : False := by
  have h := regular_fixed integers x (1 : ℤ)
  change (1 : ℤ) = 0 at h
  norm_num at h

lemma integers_not_split : ¬ IsSplitLinearlyReductive integers := by
  intro h
  have hh := trivial_of_split h (1 : ℤ)
  change (1 : ℤ) = 0 at hh
  norm_num at hh

def identity (G : Grp) : GrpHom G G where
  toFun := id
  map_one := rfl
  map_mul _ _ := rfl

lemma inverse_product (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]
  have hh := congrArg (G.mul (G.inv (G.mul a b))) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at hh
  exact hh.symm

lemma exact_identity (G : Grp) : IsExactInd G G (identity G) := by
  intro M N f hf β
  obtain ⟨s, hs⟩ := hf
  let x := s (β.val G.one)
  have hx : f.toFun x = β.val G.one := hs _
  refine ⟨⟨fun g => M.act (G.inv g) x, ?_⟩, ?_⟩
  · intro a g
    change M.act a (M.act (G.inv (G.mul g a)) x) = M.act (G.inv g) x
    rw [inverse_product, ← M.act_mul, ← G.mul_assoc, G.mul_inv, G.one_mul]
  · apply Subtype.ext
    funext g
    change f.toFun (M.act (G.inv g) x) = β.val g
    rw [f.map_act, hx]
    have hg := β.property g G.one
    change N.act g (β.val (G.mul G.one g)) = β.val G.one at hg
    rw [G.one_mul] at hg
    rw [← hg, ← N.act_mul, G.inv_mul, N.act_one]

end OMA.Aux_mo_225681

open OMA.S_mo_225681 OMA.Aux_mo_225681 in
theorem OMA.solution : type_of% @OMA.S_mo_225681.main := by
  refine ⟨?_, ?_, suff, ?_, ?_, ?_⟩
  · intro G H ι M
    constructor
    · intro α
      apply Subtype.ext
      apply Subtype.ext
      funext g
      have h := congrArg (fun z : IndCarrier G H ι M => z.val g) (α.property g)
      change α.val.val (G.mul (G.inv g) g) = α.val.val g at h
      rw [G.inv_mul] at h
      exact h
    · intro m
      rfl
  · intros
    rfl
  · intro G H ι h
    exact ⟨⟨necess G H ι h, suff G H ι⟩, fun ⟨hn, he⟩ => hn (necess G H ι h he)⟩
  · exact ⟨integers, regular integers, point integers, toPoint integers,
      split_toPoint integers, ⟨fixedPoint integers, fun x => False.elim (no_integer_fixed x)⟩,
      integers_not_split⟩
  · exact ⟨integers, integers, identity integers, integers_not_split, exact_identity integers⟩
