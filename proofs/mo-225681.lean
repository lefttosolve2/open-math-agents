import OMAStatements.S_mo_225681

open OMA.S_mo_225681

namespace OMA.P_mo_225681

lemma inv_inv (G : Grp) (g : G.Carrier) : G.inv (G.inv g) = g := by
  have h : G.mul (G.inv g) (G.inv (G.inv g)) = G.mul (G.inv g) g := by
    rw [G.mul_inv, G.inv_mul]
  have hh := congrArg (G.mul g) h
  change G.mul g (G.mul (G.inv g) (G.inv (G.inv g))) = G.mul g (G.mul (G.inv g) g) at hh
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_inv, G.one_mul, G.one_mul] at hh
  exact hh

lemma inv_mul_rev (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]
  have hh := congrArg (G.mul (G.inv (G.mul a b))) ((G.mul_inv (G.mul a b)).trans h.symm)
  simpa only [← G.mul_assoc (G.inv (G.mul a b)) (G.mul a b), G.inv_mul, G.one_mul] using hh

def reg (G : Grp) : GMod G where
  Carrier := G.Carrier
  act := G.mul
  act_one := G.one_mul
  act_mul := G.mul_assoc

def triv (G : Grp) : GMod G where
  Carrier := Unit
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl

def proj (G : Grp) : GModHom (reg G) (triv G) where
  toFun _ := ()
  map_act _ _ := rfl

lemma proj_split (G : Grp) : IsSplitSurj (proj G) := by
  exact ⟨fun _ => G.one, fun y => by cases y; rfl⟩

def pt (G : Grp) : Invariants (triv G) := ⟨(), fun _ => rfl⟩

lemma reg_fixed (G : Grp) (x : Invariants (reg G)) (g : G.Carrier) : g = G.one := by
  let t : G.Carrier := x.val
  have h : G.mul g t = t := x.2 g
  calc
    g = G.mul g G.one := (G.mul_one g).symm
    _ = G.mul g (G.mul t (G.inv t)) := by rw [G.mul_inv]
    _ = G.mul (G.mul g t) (G.inv t) := (G.mul_assoc g t (G.inv t)).symm
    _ = G.mul t (G.inv t) := congrArg (fun z => G.mul z (G.inv t)) h
    _ = G.one := G.mul_inv t

lemma split_triv (G : Grp) (h : IsSplitLinearlyReductive G) (g : G.Carrier) : g = G.one := by
  obtain ⟨x, _⟩ := h (reg G) (triv G) (proj G) (proj_split G) (pt G)
  exact reg_fixed G x g

lemma suff (G H : Grp) (i : GrpHom H G) (hh : IsSplitLinearlyReductive H) :
    IsExactInd G H i := by
  intro M N f hf y
  obtain ⟨s, hs⟩ := hf
  refine ⟨⟨fun g => s (y.val g), ?_⟩, ?_⟩
  · intro h g
    change M.act h (s (y.val (G.mul g (i.toFun h)))) = s (y.val g)
    rw [split_triv H hh h, i.map_one, G.mul_one, M.act_one]
  · apply Subtype.ext
    funext g
    exact hs (y.val g)

lemma nec (G H : Grp) (i : GrpHom H G) (hg : IsLinearlyReductive G)
    (hi : IsExactInd G H i) : IsSplitLinearlyReductive H := by
  intro M N f hf y
  obtain ⟨x, hx⟩ := hg (indMod G H i M) (indMod G H i N) (indMap G H i f)
    (hi M N f hf) (frobConst G H i N y)
  refine ⟨frobEval G H i M x, ?_⟩
  have hn : frobEval G H i N (invMap (indMap G H i f) x) =
      invMap f (frobEval G H i M x) := rfl
  rw [← hn, hx]
  rfl

def U : Grp where
  Carrier := Int
  one := 0
  mul := (· + ·)
  inv := Neg.neg
  mul_assoc _ _ _ := by omega
  one_mul _ := by omega
  mul_one _ := by omega
  inv_mul _ := by omega
  mul_inv _ := by omega

lemma no_fixed (x : Invariants (reg U)) : False := by
  have h := reg_fixed U x (1 : Int)
  change (1 : Int) = 0 at h
  omega

lemma not_split : ¬ IsSplitLinearlyReductive U := by
  intro h
  have hh := split_triv U h (1 : Int)
  change (1 : Int) = 0 at hh
  omega

def ident (G : Grp) : GrpHom G G where
  toFun := id
  map_one := rfl
  map_mul _ _ := rfl

lemma exact_ident (G : Grp) : IsExactInd G G (ident G) := by
  intro M N f hf y
  obtain ⟨s, hs⟩ := hf
  refine ⟨⟨fun g => M.act (G.inv g) (s (y.val G.one)), ?_⟩, ?_⟩
  · intro h g
    change M.act h (M.act (G.inv (G.mul g h)) (s (y.val G.one))) =
      M.act (G.inv g) (s (y.val G.one))
    rw [← M.act_mul, inv_mul_rev, ← G.mul_assoc, G.mul_inv, G.one_mul]
  · apply Subtype.ext
    funext g
    change f.toFun (M.act (G.inv g) (s (y.val G.one))) = y.val g
    rw [f.map_act, hs]
    have hy := y.2 g G.one
    change N.act g (y.val (G.mul G.one g)) = y.val G.one at hy
    rw [G.one_mul] at hy
    rw [← hy, ← N.act_mul, G.inv_mul, N.act_one]

end OMA.P_mo_225681

open OMA.P_mo_225681

theorem OMA.solution : type_of% @OMA.S_mo_225681.main := by
  refine ⟨?_, ?_, suff, ?_, ?_, ?_⟩
  · intro G H i M
    constructor
    · intro a
      apply Subtype.ext
      apply Subtype.ext
      funext g
      have h := congrArg (fun z : (indMod G H i M).Carrier => z.val G.one) (a.2 (G.inv g))
      change a.val.val (G.mul (G.inv (G.inv g)) G.one) = a.val.val G.one at h
      rw [inv_inv, G.mul_one] at h
      exact h.symm
    · intro m
      rfl
  · intros
    rfl
  · intro G H i hg
    exact ⟨⟨nec G H i hg, suff G H i⟩, fun h => h.1 (nec G H i hg h.2)⟩
  · exact ⟨U, reg U, triv U, proj U, proj_split U, ⟨pt U, fun x => (no_fixed x).elim⟩, not_split⟩
  · exact ⟨U, U, ident U, not_split, exact_ident U⟩
