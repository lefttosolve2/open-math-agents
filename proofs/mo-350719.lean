import OMAStatements.S_mo_350719

namespace OMA.P_mo_350719

open OMA.S_mo_350719

/-! ## Basic Group & Abelian Group Lemmas -/

private theorem grp_inv_one (Γ : Grp) : Γ.inv Γ.one = Γ.one := by
  have h := Γ.mul_left_inv Γ.one
  rw [Γ.mul_one] at h
  exact h

private theorem grp_inv_inv (Γ : Grp) (x : Γ.Carrier) : Γ.inv (Γ.inv x) = x := by
  have h1 := Γ.mul_left_inv (Γ.inv x)
  have h2 := congrArg (fun t => Γ.mul t x) h1
  rw [Γ.mul_assoc, Γ.mul_left_inv, Γ.mul_one, Γ.one_mul] at h2
  exact h2

private theorem grp_inv_mul (Γ : Grp) (x y : Γ.Carrier) :
    Γ.inv (Γ.mul x y) = Γ.mul (Γ.inv y) (Γ.inv x) := by
  have h : Γ.mul (Γ.mul x y) (Γ.mul (Γ.inv y) (Γ.inv x)) = Γ.one := by
    rw [Γ.mul_assoc, ← Γ.mul_assoc y (Γ.inv y), Γ.mul_right_inv, Γ.one_mul, Γ.mul_right_inv]
  have h1 := congrArg (fun t => Γ.mul (Γ.inv (Γ.mul x y)) t) h
  rw [← Γ.mul_assoc, Γ.mul_left_inv, Γ.one_mul, Γ.mul_one] at h1
  exact h1.symm

private theorem grp_mul_inv_cancel_right (Γ : Grp) (x y : Γ.Carrier) :
    Γ.mul (Γ.mul x y) (Γ.inv y) = x := by
  rw [Γ.mul_assoc, Γ.mul_right_inv, Γ.mul_one]

private theorem grp_inv_mul_cancel_right (Γ : Grp) (x y : Γ.Carrier) :
    Γ.mul (Γ.mul x (Γ.inv y)) y = x := by
  rw [Γ.mul_assoc, Γ.mul_left_inv, Γ.mul_one]

private theorem grp_quot_cancel (Γ : Grp) (x y z : Γ.Carrier) :
    Γ.mul (Γ.mul x (Γ.inv z)) (Γ.inv (Γ.mul y (Γ.inv z))) = Γ.mul x (Γ.inv y) := by
  rw [grp_inv_mul, grp_inv_inv, Γ.mul_assoc, ← Γ.mul_assoc (Γ.inv z) z,
      Γ.mul_left_inv, Γ.one_mul]

private theorem grp_mul_cancel_inner (Γ : Grp) (x y z : Γ.Carrier) :
    Γ.mul (Γ.mul x z) (Γ.inv (Γ.mul y z)) = Γ.mul x (Γ.inv y) := by
  rw [grp_inv_mul, Γ.mul_assoc, ← Γ.mul_assoc z (Γ.inv z),
      Γ.mul_right_inv, Γ.one_mul]

private theorem ab_neg_zero (M : AbGrp) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [M.add_zero] at h
  exact h

private theorem ab_sub_self (M : AbGrp) (x : M.Carrier) : M.sub x x = M.zero := by
  dsimp [AbGrp.sub]
  rw [M.add_comm]
  exact M.add_left_neg x

private theorem ab_neg_neg (M : AbGrp) (x : M.Carrier) : M.neg (M.neg x) = x := by
  have h1 := M.add_left_neg (M.neg x)
  have h2 := congrArg (fun t => M.add t x) h1
  rw [M.add_assoc, M.add_left_neg, M.add_zero, M.zero_add] at h2
  exact h2

private theorem ab_neg_add (M : AbGrp) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc y (M.neg x), M.add_comm y (M.neg x),
        M.add_assoc (M.neg x), M.add_comm y (M.neg y), M.add_left_neg,
        M.add_zero, M.add_comm x (M.neg x), M.add_left_neg]
  have h1 := congrArg (M.add (M.neg (M.add x y))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_zero] at h1
  exact h1.symm

private theorem ab_neg_sub (M : AbGrp) (x y : M.Carrier) :
    M.neg (M.sub x y) = M.sub y x := by
  dsimp [AbGrp.sub]
  rw [ab_neg_add, ab_neg_neg, M.add_comm]

private theorem ab_sub_eq_sub_iff (M : AbGrp) (a b c d : M.Carrier) :
    M.sub a b = M.sub c d ↔ M.add a d = M.add c b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => M.add (M.add t b) d) h
    dsimp [AbGrp.sub] at h1
    rw [M.add_assoc a (M.neg b) b, M.add_left_neg, M.add_zero] at h1
    rw [M.add_assoc c (M.neg d) b, M.add_comm (M.neg d) b, ← M.add_assoc c b (M.neg d),
        M.add_assoc (M.add c b) (M.neg d) d, M.add_left_neg, M.add_zero] at h1
    exact h1
  · intro h
    have h1 := congrArg (fun t => M.add (M.add t (M.neg b)) (M.neg d)) h
    dsimp [AbGrp.sub]
    rw [M.add_assoc a d (M.neg b), M.add_comm d (M.neg b), ← M.add_assoc a (M.neg b) d,
        M.add_assoc (M.add a (M.neg b)) d (M.neg d), M.add_comm d (M.neg d),
        M.add_left_neg, M.add_zero] at h1
    rw [M.add_assoc c b (M.neg b), M.add_comm b (M.neg b), M.add_left_neg, M.add_zero] at h1
    exact h1

private theorem ab_sub_add_sub (M : AbGrp) (a b c d : M.Carrier) :
    M.add (M.sub a b) (M.sub c d) = M.sub (M.add a c) (M.add b d) := by
  dsimp [AbGrp.sub]
  rw [ab_neg_add, M.add_assoc, ← M.add_assoc (M.neg b) c (M.neg d),
      M.add_comm (M.neg b) c, M.add_assoc c (M.neg b) (M.neg d), ← M.add_assoc]

private theorem ab_sub_sub_eq (M : AbGrp) (a b c d : M.Carrier) :
    M.sub (M.sub a b) (M.sub c d) = M.sub (M.add a d) (M.add b c) := by
  dsimp [AbGrp.sub]
  rw [ab_neg_add, ab_neg_neg, ab_neg_add,
      M.add_assoc, ← M.add_assoc (M.neg b) (M.neg c) d,
      M.add_comm (M.add (M.neg b) (M.neg c)) d, ← M.add_assoc]

private theorem ab_add4_swap (M : AbGrp) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

/-! ## Part 1: Explicit Bijections `Shift2Cocycle ≃ Hom2Cocycle` and `Shift2Cocycle ≃ Bar2Cocycle` -/

private def shiftToHomEquiv (Γ : Grp) (M : AbGrp) :
    Shift2Cocycle Γ M ≃ Hom2Cocycle Γ M where
  toFun ω :=
    ⟨fun a b c => ω.1 (Γ.mul a (Γ.inv c)) (Γ.mul b (Γ.inv c)), by
      constructor
      · intro a b c d
        dsimp only
        rw [grp_mul_cancel_inner, grp_mul_cancel_inner]
      · intro a b c d
        dsimp only
        have h := ω.2 (Γ.mul a (Γ.inv d)) (Γ.mul b (Γ.inv d)) (Γ.mul c (Γ.inv d))
        rw [grp_quot_cancel, grp_quot_cancel] at h
        have h' := (ab_sub_eq_sub_iff M _ _ _ _).mp h
        rw [M.add_comm (ω.1 (Γ.mul a (Γ.inv d)) (Γ.mul b (Γ.inv d))) _] at h'
        exact h'⟩
  invFun μ :=
    ⟨fun u v => μ.1 u v Γ.one, by
      intro u v w
      dsimp only
      rw [ab_sub_eq_sub_iff]
      have hinv := μ.2.1 (Γ.mul u (Γ.inv w)) (Γ.mul v (Γ.inv w)) Γ.one w
      rw [grp_inv_mul_cancel_right, grp_inv_mul_cancel_right, Γ.one_mul] at hinv
      rw [← hinv]
      have hcoc := μ.2.2 u v w Γ.one
      rw [M.add_comm (μ.1 v w Γ.one) (μ.1 u v Γ.one)] at hcoc
      exact hcoc⟩
  left_inv ω := by
    apply Subtype.ext
    funext u v
    dsimp
    rw [grp_inv_one, Γ.mul_one, Γ.mul_one]
  right_inv μ := by
    apply Subtype.ext
    funext a b c
    dsimp
    have hinv := μ.2.1 (Γ.mul a (Γ.inv c)) (Γ.mul b (Γ.inv c)) Γ.one c
    rw [grp_inv_mul_cancel_right, grp_inv_mul_cancel_right, Γ.one_mul] at hinv
    exact hinv.symm

private def shiftToBarEquiv (Γ : Grp) (M : AbGrp) :
    Shift2Cocycle Γ M ≃ Bar2Cocycle Γ M where
  toFun ω :=
    ⟨fun x y => ω.1 (Γ.mul x y) y, by
      intro x y z
      dsimp only
      have h := ω.2 (Γ.mul x (Γ.mul y z)) (Γ.mul y z) z
      rw [← Γ.mul_assoc x y z, grp_mul_inv_cancel_right, grp_mul_inv_cancel_right] at h
      have h' := (ab_sub_eq_sub_iff M _ _ _ _).mp h
      rw [M.add_comm (ω.1 (Γ.mul (Γ.mul x y) z) (Γ.mul y z)) _] at h'
      rw [← Γ.mul_assoc x y z]
      exact h'⟩
  invFun c :=
    ⟨fun u v => c.1 (Γ.mul u (Γ.inv v)) v, by
      intro u v w
      dsimp only
      rw [ab_sub_eq_sub_iff]
      have h := c.2 (Γ.mul u (Γ.inv v)) (Γ.mul v (Γ.inv w)) w
      rw [grp_inv_mul_cancel_right,
          Γ.mul_assoc u (Γ.inv v) (Γ.mul v (Γ.inv w)),
          ← Γ.mul_assoc (Γ.inv v) v (Γ.inv w), Γ.mul_left_inv, Γ.one_mul] at h
      rw [grp_quot_cancel]
      rw [M.add_comm (c.1 (Γ.mul u (Γ.inv v)) v) _]
      exact h⟩
  left_inv ω := by
    apply Subtype.ext
    funext u v
    dsimp
    rw [grp_inv_mul_cancel_right]
  right_inv c := by
    apply Subtype.ext
    funext x y
    dsimp
    rw [grp_mul_inv_cancel_right]

/-! ## Part 2: Transpose Duality, Subgroup Closure, and `DoubleH2` Injection -/

private theorem eq1_iff_shift1 (G : Grp) (M : AbGrp) (F : Cochain4 G M) :
    IsEq1 G M F ↔ IsShift2Cocycle (prodGrp G G) M (toShift1 F) := by
  constructor
  · intro h u v w
    exact h u.1 v.1 w.1 u.2 v.2 w.2
  · intro h A B C α β γ
    exact h (A, α) (B, β) (C, γ)

private theorem eq2_iff_eq1_transpose (G : Grp) (M : AbGrp) (F : Cochain4 G M) :
    IsEq2 G M F ↔ IsEq1 G M (transpose4 F) := by
  constructor
  · intro h A B C α β γ
    exact h A α C B β γ
  · intro h A B C α β γ
    exact h A α C B β γ

private theorem eq2_iff_shift2 (G : Grp) (M : AbGrp) (F : Cochain4 G M) :
    IsEq2 G M F ↔ IsShift2Cocycle (prodGrp G G) M (toShift2 F) := by
  constructor
  · intro h u v w
    exact h u.1 u.2 w.1 v.1 v.2 w.2
  · intro h A B C α β γ
    exact h (A, B) (α, β) (C, γ)

private theorem double_zero (G : Grp) (M : AbGrp) :
    IsDouble2Cocycle G M (fun _ _ _ _ => M.zero) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private theorem double_add (G : Grp) (M : AbGrp) (F₁ F₂ : Cochain4 G M)
    (h1 : IsDouble2Cocycle G M F₁) (h2 : IsDouble2Cocycle G M F₂) :
    IsDouble2Cocycle G M (fun A B α β => M.add (F₁ A B α β) (F₂ A B α β)) := by
  constructor
  · intro A B C α β γ
    rw [← ab_sub_add_sub, h1.1 A B C α β γ, h2.1 A B C α β γ, ab_sub_add_sub]
  · intro A B C α β γ
    rw [← ab_sub_add_sub, h1.2 A B C α β γ, h2.2 A B C α β γ, ab_sub_add_sub]

private theorem double_neg (G : Grp) (M : AbGrp) (F : Cochain4 G M)
    (h : IsDouble2Cocycle G M F) :
    IsDouble2Cocycle G M (fun A B α β => M.neg (F A B α β)) := by
  constructor
  · intro A B C α β γ
    have hsub : ∀ x y : M.Carrier, M.sub (M.neg x) (M.neg y) = M.neg (M.sub x y) := by
      intro x y; dsimp [AbGrp.sub]; rw [ab_neg_add]
    rw [hsub, hsub, h.1 A B C α β γ]
  · intro A B C α β γ
    have hsub : ∀ x y : M.Carrier, M.sub (M.neg x) (M.neg y) = M.neg (M.sub x y) := by
      intro x y; dsimp [AbGrp.sub]; rw [ab_neg_add]
    rw [hsub, hsub, h.2 A B C α β γ]

private theorem double_transpose (G : Grp) (M : AbGrp) (F : Cochain4 G M)
    (h : IsDouble2Cocycle G M F) :
    IsDouble2Cocycle G M (transpose4 F) :=
  ⟨(eq2_iff_eq1_transpose G M F).mp h.2,
   (eq2_iff_eq1_transpose G M (transpose4 F)).mpr h.1⟩

private theorem shiftCohomRel_refl (Γ : Grp) (M : AbGrp) (ω : Shift2Cocycle Γ M) :
    ShiftCohomRel Γ M ω ω := by
  refine ⟨fun _ => M.zero, fun u v => ?_⟩
  dsimp [shiftCoboundary, AbGrp.sub]
  rw [M.add_zero, ab_neg_zero, M.add_zero, M.add_comm, M.add_left_neg]

private theorem shiftCohomRel_symm (Γ : Grp) (M : AbGrp) {ω₁ ω₂ : Shift2Cocycle Γ M}
    (h : ShiftCohomRel Γ M ω₁ ω₂) : ShiftCohomRel Γ M ω₂ ω₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun x => M.neg (f x), fun u v => ?_⟩
  dsimp only
  have h1 := hf u v
  have h2 := congrArg M.neg h1
  rw [ab_neg_sub] at h2
  rw [h2]
  dsimp [shiftCoboundary, AbGrp.sub]
  rw [ab_neg_add, ab_neg_add]

private theorem shiftCohomRel_trans (Γ : Grp) (M : AbGrp) {ω₁ ω₂ ω₃ : Shift2Cocycle Γ M}
    (h12 : ShiftCohomRel Γ M ω₁ ω₂) (h23 : ShiftCohomRel Γ M ω₂ ω₃) :
    ShiftCohomRel Γ M ω₁ ω₃ := by
  rcases h12 with ⟨f1, hf1⟩
  rcases h23 with ⟨f2, hf2⟩
  refine ⟨fun x => M.add (f1 x) (f2 x), fun u v => ?_⟩
  have hsum : M.sub (ω₁.1 u v) (ω₃.1 u v) =
      M.add (M.sub (ω₁.1 u v) (ω₂.1 u v)) (M.sub (ω₂.1 u v) (ω₃.1 u v)) := by
    dsimp [AbGrp.sub]
    rw [M.add_assoc, ← M.add_assoc (M.neg (ω₂.1 u v)) (ω₂.1 u v),
        M.add_left_neg, M.zero_add]
  dsimp only at hf1 hf2 ⊢
  rw [hsum, hf1 u v, hf2 u v]
  dsimp [shiftCoboundary]
  rw [ab_sub_add_sub, ab_add4_swap]

private theorem shiftCohomRel_of_mk_eq {Γ : Grp} {M : AbGrp} {ω₁ ω₂ : Shift2Cocycle Γ M}
    (h : Quot.mk (ShiftCohomRel Γ M) ω₁ = Quot.mk (ShiftCohomRel Γ M) ω₂) :
    ShiftCohomRel Γ M ω₁ ω₂ := by
  let P : ShiftH2 Γ M → Prop :=
    Quot.lift (fun z => ShiftCohomRel Γ M ω₁ z) (fun a b hab =>
      propext ⟨fun h1a => shiftCohomRel_trans Γ M h1a hab,
               fun h1b => shiftCohomRel_trans Γ M h1b (shiftCohomRel_symm Γ M hab)⟩)
  have h1 : P (Quot.mk (ShiftCohomRel Γ M) ω₁) := shiftCohomRel_refl Γ M ω₁
  rw [h] at h1
  exact h1

private def doubleH2Forget (G : Grp) (M : AbGrp) :
    DoubleH2 G M → ShiftH2 (prodGrp G G) M × ShiftH2 (prodGrp G G) M :=
  Quot.lift
    (fun F =>
      (Quot.mk (ShiftCohomRel (prodGrp G G) M) ⟨toShift1 F.1, (eq1_iff_shift1 G M F.1).mp F.2.1⟩,
       Quot.mk (ShiftCohomRel (prodGrp G G) M) ⟨toShift2 F.1, (eq2_iff_shift2 G M F.1).mp F.2.2⟩))
    (fun F₁ F₂ hrel => by
      apply Prod.ext
      · apply Quot.sound
        exact hrel.1
      · apply Quot.sound
        exact hrel.2)

private theorem doubleH2Forget_injective (G : Grp) (M : AbGrp) :
    Function.Injective (doubleH2Forget G M) := by
  intro x y
  refine Quot.inductionOn x (fun F₁ => Quot.inductionOn y (fun F₂ hxy => ?_))
  have h1 := shiftCohomRel_of_mk_eq (congrArg Prod.fst hxy)
  have h2 := shiftCohomRel_of_mk_eq (congrArg Prod.snd hxy)
  apply Quot.sound
  exact ⟨h1, h2⟩

/-! ## Part 3: Universal Antisymmetric Double 2-Cocycle & Abelian Commutator Obstruction -/

private theorem bihom_one_left {G : Grp} {M : AbGrp} (φ : Bihom G M) (y : G.Carrier) :
    φ.toFun G.one y = M.zero := by
  have h := φ.map_mul_left G.one G.one y
  rw [G.one_mul] at h
  have h' := congrArg (fun t => M.add (M.neg (φ.toFun G.one y)) t) h
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h'
  exact h'.symm

private theorem bihom_one_right {G : Grp} {M : AbGrp} (φ : Bihom G M) (x : G.Carrier) :
    φ.toFun x G.one = M.zero := by
  have h := φ.map_mul_right x G.one G.one
  rw [G.one_mul] at h
  have h' := congrArg (fun t => M.add (M.neg (φ.toFun x G.one)) t) h
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h'
  exact h'.symm

private theorem bihom_inv_left {G : Grp} {M : AbGrp} (φ : Bihom G M) (x y : G.Carrier) :
    φ.toFun (G.inv x) y = M.neg (φ.toFun x y) := by
  have h := φ.map_mul_left (G.inv x) x y
  rw [G.mul_left_inv, bihom_one_left] at h
  have h' := congrArg (fun t => M.add t (M.neg (φ.toFun x y))) h
  rw [M.zero_add, M.add_assoc, M.add_comm (φ.toFun x y), M.add_left_neg, M.add_zero] at h'
  exact h'.symm

private theorem bihom_inv_right {G : Grp} {M : AbGrp} (φ : Bihom G M) (x y : G.Carrier) :
    φ.toFun x (G.inv y) = M.neg (φ.toFun x y) := by
  have h := φ.map_mul_right x (G.inv y) y
  rw [G.mul_left_inv, bihom_one_right] at h
  have h' := congrArg (fun t => M.add t (M.neg (φ.toFun x y))) h
  rw [M.zero_add, M.add_assoc, M.add_comm (φ.toFun x y), M.add_left_neg, M.add_zero] at h'
  exact h'.symm

private theorem bihom_sub_left {G : Grp} {M : AbGrp} (φ : Bihom G M) (x y z : G.Carrier) :
    φ.toFun (G.mul x (G.inv y)) z = M.sub (φ.toFun x z) (φ.toFun y z) := by
  rw [φ.map_mul_left, bihom_inv_left]; rfl

private theorem bihom_sub_right {G : Grp} {M : AbGrp} (φ : Bihom G M) (x y z : G.Carrier) :
    φ.toFun x (G.mul y (G.inv z)) = M.sub (φ.toFun x y) (φ.toFun x z) := by
  rw [φ.map_mul_right, bihom_inv_right]; rfl

private theorem antisymDouble_isDouble (G : Grp) (M : AbGrp) (φ : Bihom G M) :
    IsDouble2Cocycle G M (antisymDouble φ) := by
  constructor
  · -- Eq. (1)
    intro A B C α β γ
    dsimp [antisymDouble]
    rw [grp_quot_cancel, grp_quot_cancel, bihom_sub_right, bihom_sub_right]
    -- LHS: (φ(AB⁻¹, β) - φ(αβ⁻¹, B)) - ((φ(AB⁻¹, β) - φ(AB⁻¹, γ)) - (φ(αβ⁻¹, B) - φ(αβ⁻¹, C)))
    --    = φ(AB⁻¹, γ) - φ(αβ⁻¹, C)
    -- RHS: (φ(AC⁻¹, γ) - φ(αγ⁻¹, C)) - (φ(BC⁻¹, γ) - φ(βγ⁻¹, C))
    have hdiff : ∀ x y u v : M.Carrier,
        M.sub (M.sub x y) (M.sub (M.sub x u) (M.sub y v)) = M.sub u v := by
      intro x y u v
      rw [ab_sub_sub_eq, ab_sub_eq_sub_iff]
      dsimp [AbGrp.sub]
      rw [M.add_assoc x (M.add y (M.neg v)) v, M.add_assoc y (M.neg v) v,
          M.add_left_neg, M.add_zero, M.add_comm u (M.add y (M.add x (M.neg u))),
          M.add_assoc y (M.add x (M.neg u)) u, M.add_assoc x (M.neg u) u,
          M.add_left_neg, M.add_zero, M.add_comm x y]
    rw [hdiff]
    -- Show φ(AB⁻¹, γ) - φ(αβ⁻¹, C) = (φ(AC⁻¹, γ) - φ(αγ⁻¹, C)) - (φ(BC⁻¹, γ) - φ(βγ⁻¹, C))
    have hAB : φ.toFun (G.mul A (G.inv B)) γ =
        M.sub (φ.toFun (G.mul A (G.inv C)) γ) (φ.toFun (G.mul B (G.inv C)) γ) := by
      rw [bihom_sub_left, bihom_sub_left, bihom_sub_left]
      dsimp [AbGrp.sub]
      rw [ab_neg_add, ab_neg_neg, M.add_assoc, ← M.add_assoc (M.neg (φ.toFun C γ)) _ _,
          M.add_comm (M.neg (φ.toFun C γ)) (M.neg (φ.toFun B γ)),
          M.add_assoc (M.neg (φ.toFun B γ)), M.add_left_neg, M.add_zero]
    have hαβ : φ.toFun (G.mul α (G.inv β)) C =
        M.sub (φ.toFun (G.mul α (G.inv γ)) C) (φ.toFun (G.mul β (G.inv γ)) C) := by
      rw [bihom_sub_left, bihom_sub_left, bihom_sub_left]
      dsimp [AbGrp.sub]
      rw [ab_neg_add, ab_neg_neg, M.add_assoc, ← M.add_assoc (M.neg (φ.toFun γ C)) _ _,
          M.add_comm (M.neg (φ.toFun γ C)) (M.neg (φ.toFun β C)),
          M.add_assoc (M.neg (φ.toFun β C)), M.add_left_neg, M.add_zero]
    rw [hAB, hαβ]
    -- (a - b) - (c - d) = (a - c) - (b - d)
    rw [ab_sub_sub_eq, ab_sub_sub_eq, M.add_comm (φ.toFun (G.mul B (G.inv C)) γ)]
  · -- Eq. (2)
    intro A B C α β γ
    dsimp [antisymDouble]
    -- Compute φ((AC⁻¹)(Bγ⁻¹)⁻¹, βγ⁻¹) = φ(AB⁻¹, βγ⁻¹) - φ(Cγ⁻¹, βγ⁻¹)
    have hL1 : φ.toFun (G.mul (G.mul A (G.inv C)) (G.inv (G.mul B (G.inv γ)))) (G.mul β (G.inv γ)) =
        M.sub (φ.toFun (G.mul A (G.inv B)) (G.mul β (G.inv γ)))
              (φ.toFun (G.mul C (G.inv γ)) (G.mul β (G.inv γ))) := by
      rw [grp_inv_mul, grp_inv_inv, φ.map_mul_left, φ.map_mul_left, φ.map_mul_left,
          bihom_inv_left, bihom_inv_left, bihom_sub_left, bihom_sub_left]
      dsimp [AbGrp.sub]
      rw [ab_neg_add, ab_neg_neg, ab_add4_swap, M.add_comm (M.neg (φ.toFun C _)) (M.neg (φ.toFun B _)),
          ab_add4_swap, M.add_comm (φ.toFun γ _) (M.neg (φ.toFun C _))]
    have hL2 : φ.toFun (G.mul (G.mul α (G.inv C)) (G.inv (G.mul β (G.inv γ)))) (G.mul B (G.inv γ)) =
        M.sub (φ.toFun (G.mul α (G.inv β)) (G.mul B (G.inv γ)))
              (φ.toFun (G.mul C (G.inv γ)) (G.mul B (G.inv γ))) := by
      rw [grp_inv_mul, grp_inv_inv, φ.map_mul_left, φ.map_mul_left, φ.map_mul_left,
          bihom_inv_left, bihom_inv_left, bihom_sub_left, bihom_sub_left]
      dsimp [AbGrp.sub]
      rw [ab_neg_add, ab_neg_neg, ab_add4_swap, M.add_comm (M.neg (φ.toFun C _)) (M.neg (φ.toFun β _)),
          ab_add4_swap, M.add_comm (φ.toFun γ _) (M.neg (φ.toFun C _))]
    rw [hL1, hL2, bihom_sub_right, bihom_sub_right, bihom_sub_right, bihom_sub_right]
    -- Now abbreviate the 7 atomic values to finish cleanly in M!
    generalize φ.toFun (G.mul A (G.inv B)) β = x1
    generalize φ.toFun (G.mul A (G.inv B)) γ = x2
    generalize φ.toFun (G.mul α (G.inv β)) B = y1
    generalize φ.toFun (G.mul α (G.inv β)) γ = y2
    generalize φ.toFun (G.mul C (G.inv γ)) β = z1
    generalize φ.toFun (G.mul C (G.inv γ)) B = z2
    generalize φ.toFun (G.mul C (G.inv γ)) γ = z3
    have hz3' : ∀ a b c d e : M.Carrier,
        M.sub (M.sub a (M.sub b e)) (M.sub c (M.sub d e)) =
        M.sub (M.sub a b) (M.sub c d) := by
      intro a b c d e
      have h1 : M.sub a (M.sub b e) = M.add (M.sub a b) e := by
        dsimp [AbGrp.sub]; rw [ab_neg_add, ab_neg_neg, M.add_assoc]
      have h2 : M.sub c (M.sub d e) = M.add (M.sub c d) e := by
        dsimp [AbGrp.sub]; rw [ab_neg_add, ab_neg_neg, M.add_assoc]
      rw [h1, h2]
      dsimp [AbGrp.sub]
      rw [ab_neg_add, M.add_assoc, ← M.add_assoc e (M.neg (M.add c (M.neg d))) (M.neg e),
          M.add_comm e (M.neg (M.add c (M.neg d))), M.add_assoc _ e (M.neg e),
          M.add_comm e (M.neg e), M.add_left_neg, M.add_zero]
    rw [hz3']
    -- Now goal: (x1 - y1) - (((x1 - x2) - z1) - ((y1 - y2) - z2)) = (x2 - z2) - (y2 - z1)
    have hdiff2 : ∀ a b u v : M.Carrier,
        M.sub (M.sub a b) (M.sub (M.sub a u) (M.sub b v)) = M.sub u v := by
      intro a b u v
      rw [ab_sub_sub_eq, ab_sub_eq_sub_iff]
      dsimp [AbGrp.sub]
      rw [M.add_assoc a (M.add b (M.neg v)) v, M.add_assoc b (M.neg v) v,
          M.add_left_neg, M.add_zero, M.add_comm u (M.add b (M.add a (M.neg u))),
          M.add_assoc b (M.add a (M.neg u)) u, M.add_assoc a (M.neg u) u,
          M.add_left_neg, M.add_zero, M.add_comm a b]
    have hre1 : M.sub (M.sub x1 x2) z1 = M.sub x1 (M.add x2 z1) := by
      dsimp [AbGrp.sub]; rw [M.add_assoc, ← ab_neg_add]
    have hre2 : M.sub (M.sub y1 y2) z2 = M.sub y1 (M.add y2 z2) := by
      dsimp [AbGrp.sub]; rw [M.add_assoc, ← ab_neg_add]
    rw [hre1, hre2, hdiff2, ab_sub_sub_eq, M.add_comm x2 z1, M.add_comm y2 z2]

/-! ## Abelian Commutator Obstruction -/

private theorem abelian_coboundary_commutator (Γ : Grp) (M : AbGrp)
    (ω : Γ.Carrier → Γ.Carrier → M.Carrier)
    (hcomm : ∀ x y : Γ.Carrier, Γ.mul x y = Γ.mul y x)
    (hcob : IsShift2Coboundary Γ M ω) :
    ∀ x y : Γ.Carrier, ω (Γ.mul x y) y = ω (Γ.mul y x) x := by
  rcases hcob with ⟨f, hf⟩
  intro x y
  rw [hf (Γ.mul x y) y, hf (Γ.mul y x) x]
  dsimp [shiftCoboundary]
  rw [grp_mul_inv_cancel_right, grp_mul_inv_cancel_right, M.add_comm (f x) (f y), hcomm x y]

/-! ## Part 4 & Part 5: Non-Degenerate Positive & Separation Witnesses on `ℤ/3ℤ` -/

private theorem part4_z3_positive :
    IsDouble2Cocycle z3Grp z3AbGrp (antisymDouble z3MulBihom) ∧
    ¬ IsShift2Coboundary (prodGrp z3Grp z3Grp) z3AbGrp (toShift1 (antisymDouble z3MulBihom)) ∧
    ¬ IsDouble2Coboundary z3Grp z3AbGrp (antisymDouble z3MulBihom) := by
  have hdbl := antisymDouble_isDouble z3Grp z3AbGrp z3MulBihom
  have hnot1 : ¬ IsShift2Coboundary (prodGrp z3Grp z3Grp) z3AbGrp
      (toShift1 (antisymDouble z3MulBihom)) := by
    intro hcob
    have hcomm : ∀ x y : (prodGrp z3Grp z3Grp).Carrier,
        (prodGrp z3Grp z3Grp).mul x y = (prodGrp z3Grp z3Grp).mul y x := by
      intro x y
      apply Prod.ext
      · apply Fin.ext; dsimp [prodGrp, z3Grp]; omega
      · apply Fin.ext; dsimp [prodGrp, z3Grp]; omega
    have heq := abelian_coboundary_commutator (prodGrp z3Grp z3Grp) z3AbGrp
      (toShift1 (antisymDouble z3MulBihom)) hcomm hcob
      (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hval : (toShift1 (antisymDouble z3MulBihom)
        ((prodGrp z3Grp z3Grp).mul (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩))
        (⟨0, by omega⟩, ⟨1, by omega⟩)).1 =
      (toShift1 (antisymDouble z3MulBihom)
        ((prodGrp z3Grp z3Grp).mul (⟨0, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩))
        (⟨1, by omega⟩, ⟨0, by omega⟩)).1 := congrArg Fin.val heq
    dsimp [toShift1, antisymDouble, z3MulBihom, prodGrp, z3Grp, z3AbGrp, AbGrp.sub] at hval
    omega
  exact ⟨hdbl, hnot1, fun h => hnot1 h.1⟩

private theorem part5_z3_separation :
    IsEq1 z3Grp z3AbGrp z3SingleCup ∧ ¬ IsEq2 z3Grp z3AbGrp z3SingleCup := by
  constructor
  · intro A B C α β γ
    dsimp [z3SingleCup]
    rw [grp_quot_cancel, bihom_sub_right]
    have hdiff : ∀ x u : z3AbGrp.Carrier, z3AbGrp.sub x (z3AbGrp.sub x u) = u := by
      intro x u
      dsimp [AbGrp.sub]
      rw [ab_neg_add, ab_neg_neg, z3AbGrp.add_comm (z3AbGrp.neg x) u,
          ← z3AbGrp.add_assoc, z3AbGrp.add_comm x u, z3AbGrp.add_assoc,
          z3AbGrp.add_comm x (z3AbGrp.neg x), z3AbGrp.add_left_neg, z3AbGrp.add_zero]
    rw [hdiff]
    rw [bihom_sub_left, bihom_sub_left, bihom_sub_left]
    dsimp [AbGrp.sub]
    rw [ab_neg_add, ab_neg_neg, z3AbGrp.add_assoc,
        ← z3AbGrp.add_assoc (z3AbGrp.neg (z3MulBihom.toFun C γ)),
        z3AbGrp.add_comm (z3AbGrp.neg (z3MulBihom.toFun C γ)) (z3AbGrp.neg (z3MulBihom.toFun B γ)),
        z3AbGrp.add_assoc (z3AbGrp.neg (z3MulBihom.toFun B γ)),
        z3AbGrp.add_left_neg, z3AbGrp.add_zero]
  · intro heq2
    have h := heq2 ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
                   ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    have hval := congrArg Fin.val h
    dsimp [z3SingleCup, z3MulBihom, z3Grp, z3AbGrp, AbGrp.sub] at hval
    omega

/-! ## Assembly -/

private theorem main_proof :
    (∀ (Γ : Grp) (M : AbGrp),
      Nonempty (Shift2Cocycle Γ M ≃ Hom2Cocycle Γ M) ∧
      Nonempty (Shift2Cocycle Γ M ≃ Bar2Cocycle Γ M)) ∧
    (∀ (G : Grp) (M : AbGrp),
      (∀ F : Cochain4 G M, IsEq1 G M F ↔ IsShift2Cocycle (prodGrp G G) M (toShift1 F)) ∧
      (∀ F : Cochain4 G M, IsEq2 G M F ↔ IsEq1 G M (transpose4 F)) ∧
      IsDouble2Cocycle G M (fun _ _ _ _ => M.zero) ∧
      (∀ F₁ F₂ : Cochain4 G M,
        IsDouble2Cocycle G M F₁ → IsDouble2Cocycle G M F₂ →
          IsDouble2Cocycle G M (fun A B α β => M.add (F₁ A B α β) (F₂ A B α β))) ∧
      (∀ F : Cochain4 G M,
        IsDouble2Cocycle G M F →
          IsDouble2Cocycle G M (fun A B α β => M.neg (F A B α β))) ∧
      (∀ F : Cochain4 G M,
        IsDouble2Cocycle G M F → IsDouble2Cocycle G M (transpose4 F)) ∧
      (∃ π : DoubleH2 G M → ShiftH2 (prodGrp G G) M × ShiftH2 (prodGrp G G) M,
        Function.Injective π)) ∧
    ((∀ (G : Grp) (M : AbGrp) (φ : Bihom G M),
        IsDouble2Cocycle G M (antisymDouble φ)) ∧
     (∀ (Γ : Grp) (M : AbGrp) (ω : Γ.Carrier → Γ.Carrier → M.Carrier),
        (∀ x y : Γ.Carrier, Γ.mul x y = Γ.mul y x) →
        IsShift2Coboundary Γ M ω →
        ∀ x y : Γ.Carrier, ω (Γ.mul x y) y = ω (Γ.mul y x) x)) ∧
    (IsDouble2Cocycle z3Grp z3AbGrp (antisymDouble z3MulBihom) ∧
      ¬ IsShift2Coboundary (prodGrp z3Grp z3Grp) z3AbGrp (toShift1 (antisymDouble z3MulBihom)) ∧
      ¬ IsDouble2Coboundary z3Grp z3AbGrp (antisymDouble z3MulBihom)) ∧
    (IsEq1 z3Grp z3AbGrp z3SingleCup ∧ ¬ IsEq2 z3Grp z3AbGrp z3SingleCup) :=
  ⟨fun Γ M => ⟨⟨shiftToHomEquiv Γ M⟩, ⟨shiftToBarEquiv Γ M⟩⟩,
   fun G M =>
     ⟨eq1_iff_shift1 G M,
      eq2_iff_eq1_transpose G M,
      double_zero G M,
      double_add G M,
      double_neg G M,
      double_transpose G M,
      ⟨doubleH2Forget G M, doubleH2Forget_injective G M⟩⟩,
   ⟨antisymDouble_isDouble, abelian_coboundary_commutator⟩,
   part4_z3_positive,
   part5_z3_separation⟩

end OMA.P_mo_350719

theorem OMA.solution : type_of% @OMA.S_mo_350719.main :=
  OMA.P_mo_350719.main_proof
