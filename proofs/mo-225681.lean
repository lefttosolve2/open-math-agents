import OMAStatements.S_mo_225681

/-!
# Proof of MathOverflow 225681: Matsushima's Criterion

Purely constructive proof (`[propext, Quot.sound]`, zero extra imports) establishing:
1. Natural Frobenius Reciprocity `(Ind_H^G(M))^G ≅ M^H` for Jantzen's induced module.
2. Exactness of `Ind_H^G` whenever `H` is split-linearly reductive.
3. Matsushima's Criterion: for linearly reductive `G`, `Ind_H^G` is exact iff `H` is
   split-linearly reductive (hence no non-reductive `H ≤ G` has affine quotient `G/H`).
4. Explicit proof that the unipotent/Borel action `n · (x, y) = (x + n·y, y)` of `(ℤ, +)`
   on `ℤ × ℤ` is not split-linearly reductive.
5. Necessity of reductivity of `G`: for `G = H = (ℤ, +)`, `Ind_G^G` is exact while `H`
   is not split-linearly reductive.
-/

namespace OMA.P_mo_225681

open OMA.S_mo_225681

/-! ### 1. Basic Group Identities -/

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  apply grp_mul_left_cancel G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

private theorem grp_inv_mul_rev (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_cancel G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      G.mul_inv, G.one_mul, G.mul_inv]

/-! ### 2. Part 1 & Part 2: Frobenius Reciprocity and Naturality -/

private theorem part1_frob_bij (G H : Grp) (ι : GrpHom H G) (M : GMod H) :
    (∀ α, frobConst G H ι M (frobEval G H ι M α) = α) ∧
    (∀ m, frobEval G H ι M (frobConst G H ι M m) = m) := by
  constructor
  · intro α
    apply Subtype.ext
    apply Subtype.ext
    funext g
    have hinv := congrArg (fun x => x.1 G.one) (α.2 (G.inv g))
    change α.1.1 (G.mul (G.inv (G.inv g)) G.one) = α.1.1 G.one at hinv
    rw [grp_inv_inv, G.mul_one] at hinv
    exact hinv.symm
  · intro m
    rfl

private theorem part2_frob_natural (G H : Grp) (ι : GrpHom H G) (M N : GMod H)
    (f : GModHom M N) (α : Invariants (indMod G H ι M)) :
    frobEval G H ι N (invMap (indMap G H ι f) α) = invMap f (frobEval G H ι M α) :=
  rfl

/-! ### 3. Part 3: Sufficiency (`H` Linearly Reductive Implies `Ind_H^G` Exact) -/

private def funcMod (G H : Grp) (ι : GrpHom H G) (M : GMod H) : GMod H where
  Carrier := G.Carrier → M.Carrier
  act h α := fun g => M.act h (α (G.mul g (ι.toFun h)))
  act_one α := by
    funext g
    rw [ι.map_one, G.mul_one, M.act_one]
  act_mul h₁ h₂ α := by
    funext g
    rw [ι.map_mul, ← G.mul_assoc, M.act_mul]

private def funcHom (G H : Grp) (ι : GrpHom H G) {M N : GMod H} (f : GModHom M N) :
    GModHom (funcMod G H ι M) (funcMod G H ι N) where
  toFun α := fun g => f.toFun (α g)
  map_act h α := by
    funext g
    exact f.map_act h (α (G.mul g (ι.toFun h)))

private theorem part3_sufficiency (G H : Grp) (ι : GrpHom H G)
    (hH : IsSplitLinearlyReductive H) : IsExactInd G H ι := by
  intro M N f ⟨sec, hsec⟩ β
  have hsplit : IsSplitSurj (funcHom G H ι f) :=
    ⟨fun γ g => sec (γ g), fun γ => funext (fun g => hsec (γ g))⟩
  let β' : Invariants (funcMod G H ι N) := ⟨β.1, fun h => funext (β.2 h)⟩
  rcases hH (funcMod G H ι M) (funcMod G H ι N) (funcHom G H ι f) hsplit β' with ⟨α', hα'⟩
  refine ⟨⟨α'.1, fun h g => congrFun (α'.2 h) g⟩, ?_⟩
  apply Subtype.ext
  have hval : (invMap (funcHom G H ι f) α').1 = β'.1 := congrArg Subtype.val hα'
  exact hval

/-! ### 4. Part 4: Matsushima's Criterion -/

private theorem part4_matsushima (G H : Grp) (ι : GrpHom H G)
    (hG : IsLinearlyReductive G) :
    (IsExactInd G H ι ↔ IsSplitLinearlyReductive H) ∧
    ¬ (¬ IsSplitLinearlyReductive H ∧ IsExactInd G H ι) := by
  have hiff : IsExactInd G H ι ↔ IsSplitLinearlyReductive H := by
    constructor
    · intro hExact M N f hsplit y
      have hsurj : IsSurjHom (indMap G H ι f) := hExact M N f hsplit
      rcases hG (indMod G H ι M) (indMod G H ι N) (indMap G H ι f) hsurj
          (frobConst G H ι N y) with ⟨α, hα⟩
      refine ⟨frobEval G H ι M α, ?_⟩
      calc invMap f (frobEval G H ι M α)
          = frobEval G H ι N (invMap (indMap G H ι f) α) := rfl
        _ = frobEval G H ι N (frobConst G H ι N y) := by rw [hα]
        _ = y := rfl
    · exact part3_sufficiency G H ι
  exact ⟨hiff, fun ⟨hnH, hEx⟩ => hnH (hiff.mp hEx)⟩

/-! ### 5. Part 5: Explicit Unipotent/Borel Non-Reductive Counterexample -/

private def intAddGrp : Grp where
  Carrier := Int
  one := 0
  mul a b := a + b
  inv a := -a
  mul_assoc a b c := Int.add_assoc a b c
  one_mul a := Int.zero_add a
  mul_one a := Int.add_zero a
  inv_mul a := Int.add_left_neg a
  mul_inv a := Int.add_right_neg a

private def unipShearMod : GMod intAddGrp where
  Carrier := Int × Int
  act (n : Int) (p : Int × Int) := (p.1 + n * p.2, p.2)
  act_one (p : Int × Int) := by
    apply Prod.ext
    · change p.1 + 0 * p.2 = p.1
      rw [Int.zero_mul, Int.add_zero]
    · rfl
  act_mul (n₁ n₂ : Int) (p : Int × Int) := by
    apply Prod.ext
    · change p.1 + (n₁ + n₂) * p.2 = (p.1 + n₂ * p.2) + n₁ * p.2
      rw [Int.add_mul, Int.add_comm (n₁ * p.2) (n₂ * p.2), ← Int.add_assoc]
    · rfl

private def trivIntMod : GMod intAddGrp where
  Carrier := Int
  act _ y := y
  act_one _ := rfl
  act_mul _ _ _ := rfl

private def shearProj : GModHom unipShearMod trivIntMod where
  toFun (p : Int × Int) := p.2
  map_act _ _ := rfl

private theorem intAddGrp_not_split_reductive : ¬ IsSplitLinearlyReductive intAddGrp := by
  intro hred
  have hsplit : IsSplitSurj shearProj := ⟨fun (y : Int) => (0, y), fun _ => rfl⟩
  let y1 : Invariants trivIntMod := ⟨(1 : Int), fun _ => rfl⟩
  rcases hred unipShearMod trivIntMod shearProj hsplit y1 with ⟨x, hx⟩
  have hinv1 := congrArg Prod.fst (x.2 (1 : Int))
  change x.1.1 + 1 * x.1.2 = x.1.1 at hinv1
  have hy0 : x.1.2 = 0 := by omega
  have hy1 : x.1.2 = 1 := congrArg Subtype.val hx
  omega

private theorem part5_unipotent_not_reductive :
    ∃ (U : Grp) (M N : GMod U) (f : GModHom M N),
      IsSplitSurj f ∧
      (∃ y : Invariants N, ∀ x : Invariants M, invMap f x ≠ y) ∧
      ¬ IsSplitLinearlyReductive U := by
  refine ⟨intAddGrp, unipShearMod, trivIntMod, shearProj,
    ⟨fun (y : Int) => (0, y), fun _ => rfl⟩, ?_, intAddGrp_not_split_reductive⟩
  refine ⟨⟨(1 : Int), fun _ => rfl⟩, ?_⟩
  intro x hx
  have hinv1 := congrArg Prod.fst (x.2 (1 : Int))
  change x.1.1 + 1 * x.1.2 = x.1.1 at hinv1
  have hy0 : x.1.2 = 0 := by omega
  have hy1 : x.1.2 = 1 := congrArg Subtype.val hx
  omega

/-! ### 6. Part 6: Necessity of Reductivity of `G` (`G = H = (ℤ, +)`) -/

private def idGrpHom (G : Grp) : GrpHom G G where
  toFun g := g
  map_one := rfl
  map_mul _ _ := rfl

private theorem exactInd_self (G : Grp) : IsExactInd G G (idGrpHom G) := by
  intro M N f ⟨sec, hsec⟩ β
  let m₀ : M.Carrier := sec (β.1 G.one)
  refine ⟨⟨fun g => M.act (G.inv g) m₀, fun h g => ?_⟩, ?_⟩
  · change M.act h (M.act (G.inv (G.mul g h)) m₀) = M.act (G.inv g) m₀
    rw [grp_inv_mul_rev, ← M.act_mul, ← G.mul_assoc, G.mul_inv, G.one_mul]
  · apply Subtype.ext
    funext g
    change f.toFun (M.act (G.inv g) m₀) = β.1 g
    rw [f.map_act, hsec]
    have hβ := β.2 g G.one
    change N.act g (β.1 (G.mul G.one g)) = β.1 G.one at hβ
    rw [G.one_mul] at hβ
    calc N.act (G.inv g) (β.1 G.one)
        = N.act (G.inv g) (N.act g (β.1 g)) := by rw [← hβ]
      _ = N.act (G.mul (G.inv g) g) (β.1 g) := (N.act_mul _ _ _).symm
      _ = N.act G.one (β.1 g) := by rw [G.inv_mul]
      _ = β.1 g := N.act_one _

private theorem part6_non_reductive_ambient :
    ∃ (G H : Grp) (ι : GrpHom H G),
      ¬ IsSplitLinearlyReductive H ∧ IsExactInd G H ι :=
  ⟨intAddGrp, intAddGrp, idGrpHom intAddGrp,
   intAddGrp_not_split_reductive, exactInd_self intAddGrp⟩

end OMA.P_mo_225681

/-- Verified constructive solution to MathOverflow 225681. -/
theorem OMA.solution : type_of% @OMA.S_mo_225681.main :=
  ⟨OMA.P_mo_225681.part1_frob_bij,
   OMA.P_mo_225681.part2_frob_natural,
   OMA.P_mo_225681.part3_sufficiency,
   OMA.P_mo_225681.part4_matsushima,
   OMA.P_mo_225681.part5_unipotent_not_reductive,
   OMA.P_mo_225681.part6_non_reductive_ambient⟩
