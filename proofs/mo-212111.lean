import OMAStatements.S_mo_212111

/-!
# Proof of `mo-212111` (*Milnor descent for ring spectra*)

Proves all five parts of `OMA.S_mo_212111.main`:
1. `CommRing` structure on `MilnorPullback f₁ f₂`, projections `p₁, p₂`, surjectivity of `p₂`,
   and Mayer–Vietoris exactness from surjectivity of `f₁` alone.
2. Single-surjection algebraic base change (`Function.Surjective B.toFun` when `f` is surjective;
   `Subsingleton M → Subsingleton M'` for arbitrary `f`).
3. Strong induction on `k ≥ n₀` proving that every connective `CofiberHomotopyTriple` vanishes
   in all degrees `k : ℤ` (Lurie DAG IX Prop 7.6, single-surjection form).
4. Construction of `CatEquivalence C D F R` from `MilnorDescentAdjunction C D F R`.
5. Explicit unbounded counterexample `(ℤ, ℤ, ℤ × ℤ)` showing connectivity cannot be removed
   (Warning 7.3).
-/

namespace OMA.P_mo_212111

open OMA.S_mo_212111

universe u

section Helpers

private theorem ac_neg_zero {H : Type u} [AddCommGroup H] : -(0 : H) = 0 := by
  rw [← add_zero (-(0 : H)), neg_add_cancel]

private theorem ac_sub_zero {H : Type u} [AddCommGroup H] (a : H) : a - 0 = a := by
  rw [sub_eq_add_neg, ac_neg_zero, add_zero]

private theorem ac_sub_self {H : Type u} [AddCommGroup H] (a : H) : a - a = 0 := by
  rw [sub_eq_add_neg, add_comm, neg_add_cancel]

private theorem rh_map_neg {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (-x) = -f x := by
  have h : f (-x) + f x = 0 := by
    rw [← map_add, neg_add_cancel, map_zero]
  calc
    f (-x) = f (-x) + 0 := (add_zero _).symm
    _ = f (-x) + (f x + -f x) := by rw [add_comm (f x) (-f x), neg_add_cancel]
    _ = (f (-x) + f x) + -f x := (add_assoc _ _ _).symm
    _ = -f x := by rw [h, zero_add]

end Helpers

section Part1

private def mkPullbackRing {R₁ R₂ R' : Type u} [CommRing R₁] [CommRing R₂] [CommRing R']
    (f₁ : R₁ →+* R') (f₂ : R₂ →+* R') :
    Σ (inst : CommRing (MilnorPullback f₁ f₂)),
      (@RingHom (MilnorPullback f₁ f₂) R₁ inst.toNonAssocSemiring _) ×
      (@RingHom (MilnorPullback f₁ f₂) R₂ inst.toNonAssocSemiring _) :=
  let zeroP : MilnorPullback f₁ f₂ := ⟨(0, 0), by rw [map_zero, map_zero]⟩
  let oneP : MilnorPullback f₁ f₂ := ⟨(1, 1), by rw [map_one, map_one]⟩
  let addP : MilnorPullback f₁ f₂ → MilnorPullback f₁ f₂ → MilnorPullback f₁ f₂ :=
    fun x y => ⟨(x.1.1 + y.1.1, x.1.2 + y.1.2), by rw [map_add, map_add, x.2, y.2]⟩
  let mulP : MilnorPullback f₁ f₂ → MilnorPullback f₁ f₂ → MilnorPullback f₁ f₂ :=
    fun x y => ⟨(x.1.1 * y.1.1, x.1.2 * y.1.2), by rw [map_mul, map_mul, x.2, y.2]⟩
  let negP : MilnorPullback f₁ f₂ → MilnorPullback f₁ f₂ :=
    fun x => ⟨(-x.1.1, -x.1.2), by rw [rh_map_neg, rh_map_neg, x.2]⟩
  let inst : CommRing (MilnorPullback f₁ f₂) :=
    { add := addP
      zero := zeroP
      neg := negP
      mul := mulP
      one := oneP
      nsmul := @nsmulRec (MilnorPullback f₁ f₂) ⟨zeroP⟩ ⟨addP⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec (MilnorPullback f₁ f₂) ⟨zeroP⟩ ⟨addP⟩ ⟨negP⟩
        (@nsmulRec (MilnorPullback f₁ f₂) ⟨zeroP⟩ ⟨addP⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      npow := @npowRec (MilnorPullback f₁ f₂) ⟨oneP⟩ ⟨mulP⟩
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      add_assoc := fun a b c => Subtype.ext (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
      zero_add := fun a => Subtype.ext (Prod.ext (zero_add _) (zero_add _))
      add_zero := fun a => Subtype.ext (Prod.ext (add_zero _) (add_zero _))
      add_comm := fun a b => Subtype.ext (Prod.ext (add_comm _ _) (add_comm _ _))
      neg_add_cancel := fun a => Subtype.ext (Prod.ext (neg_add_cancel _) (neg_add_cancel _))
      mul_assoc := fun a b c => Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
      one_mul := fun a => Subtype.ext (Prod.ext (one_mul _) (one_mul _))
      mul_one := fun a => Subtype.ext (Prod.ext (mul_one _) (mul_one _))
      mul_comm := fun a b => Subtype.ext (Prod.ext (mul_comm _ _) (mul_comm _ _))
      left_distrib := fun a b c =>
        Subtype.ext (Prod.ext (left_distrib _ _ _) (left_distrib _ _ _))
      right_distrib := fun a b c =>
        Subtype.ext (Prod.ext (right_distrib _ _ _) (right_distrib _ _ _))
      zero_mul := fun a => Subtype.ext (Prod.ext (zero_mul _) (zero_mul _))
      mul_zero := fun a => Subtype.ext (Prod.ext (mul_zero _) (mul_zero _)) }
  letI : CommRing (MilnorPullback f₁ f₂) := inst
  let p₁ : MilnorPullback f₁ f₂ →+* R₁ :=
    { toFun := fun x => x.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let p₂ : MilnorPullback f₁ f₂ →+* R₂ :=
    { toFun := fun x => x.1.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  ⟨inst, p₁, p₂⟩

private theorem part1 (R₁ R₂ R' : Type u) [CommRing R₁] [CommRing R₂] [CommRing R']
    (f₁ : R₁ →+* R') (f₂ : R₂ →+* R') (hf₁ : Function.Surjective f₁) :
    ∃ (inst : CommRing (MilnorPullback f₁ f₂))
      (p₁ : @RingHom (MilnorPullback f₁ f₂) R₁ inst.toNonAssocSemiring _)
      (p₂ : @RingHom (MilnorPullback f₁ f₂) R₂ inst.toNonAssocSemiring _),
      (∀ x, f₁ (p₁ x) = f₂ (p₂ x)) ∧
      Function.Surjective p₂ ∧
      (∀ a : R₁, ∀ b : R₂, f₁ a = f₂ b → ∃! x : MilnorPullback f₁ f₂,
        p₁ x = a ∧ p₂ x = b) ∧
      (∀ r' : R', ∃ (a : R₁) (b : R₂), f₁ a - f₂ b = r') := by
  let data := mkPullbackRing f₁ f₂
  refine ⟨data.1, data.2.1, data.2.2, ?_, ?_, ?_, ?_⟩
  · intro x
    exact x.2
  · intro b
    rcases hf₁ (f₂ b) with ⟨a, ha⟩
    exact ⟨⟨(a, b), ha⟩, rfl⟩
  · intro a b hab
    refine ⟨⟨(a, b), hab⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨⟨a', b'⟩, _⟩ ⟨ha', hb'⟩
    exact Subtype.ext (Prod.ext ha' hb')
  · intro r'
    rcases hf₁ r' with ⟨a, ha⟩
    refine ⟨a, 0, ?_⟩
    rw [ha, map_zero, ac_sub_zero]

end Part1

section Part2

private theorem part2a (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
    (M : Type u) [AddCommGroup M] [Module R M]
    (M' : Type u) [AddCommGroup M'] [Module R' M']
    (B : BaseChangeSpan f M M') (hf : Function.Surjective f) :
    Function.Surjective B.toFun := by
  intro m'
  rcases B.span m' with ⟨l, hl⟩
  rw [hl]
  clear hl m'
  induction l with
  | nil =>
    exact ⟨0, B.map_zero⟩
  | cons p tl ih =>
    rcases hf p.1 with ⟨r, hr⟩
    rcases ih with ⟨m, hm⟩
    refine ⟨r • p.2 + m, ?_⟩
    rw [B.map_add, B.map_smul, hr, hm]
    rfl

private theorem part2b (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
    (M : Type u) [AddCommGroup M] [Module R M]
    (M' : Type u) [AddCommGroup M'] [Module R' M']
    (B : BaseChangeSpan f M M') (hM : Subsingleton M) :
    Subsingleton M' := by
  have hzero : ∀ m' : M', m' = 0 := by
    intro m'
    rcases B.span m' with ⟨l, hl⟩
    rw [hl]
    clear hl m'
    induction l with
    | nil => rfl
    | cons p tl ih =>
      have hp : p.2 = 0 := Subsingleton.elim p.2 0
      change p.1 • B.toFun p.2 + (tl.map fun q => q.1 • B.toFun q.2).foldr (· + ·) 0 = 0
      rw [hp, B.map_zero, smul_zero, ih, add_zero]
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end Part2

section Part3

private theorem subsingleton_of_eq_zero {A : Type u} [AddCommGroup A]
    (h : ∀ x : A, x = 0) : Subsingleton A :=
  ⟨fun a b => (h a).trans (h b).symm⟩

private theorem step_vanish {G₁ G₂ G' : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G'] (α₁ : G₁ →+ G') (α₂ : G₂ →+ G')
    (hb : Function.Bijective (fun p : G₁ × G₂ => α₁ p.1 - α₂ p.2))
    (hs₁ : Function.Surjective α₁) (hz₂ : Subsingleton G₂ → Subsingleton G') :
    Subsingleton G₁ ∧ Subsingleton G₂ ∧ Subsingleton G' := by
  have hsub₂ : Subsingleton G₂ := by
    refine subsingleton_of_eq_zero fun y => ?_
    rcases hs₁ (α₂ y) with ⟨x, hx⟩
    have hmv : (fun p : G₁ × G₂ => α₁ p.1 - α₂ p.2) (x, y) =
        (fun p : G₁ × G₂ => α₁ p.1 - α₂ p.2) (0, 0) := by
      change α₁ x - α₂ y = α₁ 0 - α₂ 0
      rw [hx, ac_sub_self, map_zero, map_zero, ac_sub_self]
    exact congrArg Prod.snd (hb.1 hmv)
  have hsub' : Subsingleton G' := hz₂ hsub₂
  have hsub₁ : Subsingleton G₁ := by
    refine subsingleton_of_eq_zero fun x => ?_
    have hmv : (fun p : G₁ × G₂ => α₁ p.1 - α₂ p.2) (x, 0) =
        (fun p : G₁ × G₂ => α₁ p.1 - α₂ p.2) (0, 0) :=
      Subsingleton.elim _ _
    exact congrArg Prod.fst (hb.1 hmv)
  exact ⟨hsub₁, hsub₂, hsub'⟩

private theorem part3 (T : CofiberHomotopyTriple.{u}) (hconn : IsConnective T) :
    ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
  rcases hconn with ⟨n₀, hn₀⟩
  have hind : ∀ d : ℕ, ∀ k : ℤ, k < n₀ + (d : ℤ) →
      Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      exact hn₀ k (by omega)
    | succ d ih =>
      intro k hk
      by_cases hlt : k < n₀ + (d : ℤ)
      · exact ih k hlt
      · have hkeq : k = n₀ + (d : ℤ) := by omega
        subst hkeq
        exact @step_vanish (T.G₁ (n₀ + d)) (T.G₂ (n₀ + d)) (T.G' (n₀ + d))
          (T.inst₁ (n₀ + d)) (T.inst₂ (n₀ + d)) (T.inst' (n₀ + d))
          (T.α₁ (n₀ + d)) (T.α₂ (n₀ + d)) (T.mv_bij (n₀ + d))
          (T.bottom_surj₁ (n₀ + d) ih) (T.bottom_zero₂ (n₀ + d) ih)
  intro k
  let d : ℕ := (k - n₀ + 1).toNat
  exact hind d k (by omega)

end Part3

section Part4

private theorem part4 (C D : SmallCat.{u}) (F : SmallFunctor C D) (R : SmallFunctor D C)
    (A : MilnorDescentAdjunction C D F R) :
    Nonempty (CatEquivalence C D F R) :=
  ⟨{ η := A.η
     η_iso := A.η_iso
     η_nat := A.η_nat
     ε := A.ε
     ε_iso := fun Y => A.ε_iso_of_cofiber_zero Y (part3 (A.cofiber Y) (A.cofiber_conn Y))
     ε_nat := A.ε_nat }⟩

end Part4

section Part5

private theorem not_subsingleton_int : ¬ Subsingleton ℤ := by
  intro h
  have h01 : (0 : ℤ) = 1 := Subsingleton.elim 0 1
  omega

private theorem not_subsingleton_intProd : ¬ Subsingleton (ℤ × ℤ) := by
  intro h
  have h01 : ((0, 0) : ℤ × ℤ) = (1, 0) := Subsingleton.elim (0, 0) (1, 0)
  have hf : (0 : ℤ) = 1 := congrArg Prod.fst h01
  omega

private def unboundedTriple : CofiberHomotopyTriple.{0} :=
  let intGrp : AddCommGroup ℤ :=
    { add := (· + ·)
      zero := 0
      neg := (- ·)
      nsmul := @nsmulRec ℤ ⟨0⟩ ⟨(· + ·)⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec ℤ ⟨0⟩ ⟨(· + ·)⟩ ⟨(- ·)⟩ (@nsmulRec ℤ ⟨0⟩ ⟨(· + ·)⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      add_assoc := Int.add_assoc
      zero_add := Int.zero_add
      add_zero := Int.add_zero
      add_comm := Int.add_comm
      neg_add_cancel := Int.add_left_neg }
  let prodGrp : AddCommGroup (ℤ × ℤ) :=
    { add := fun p q => (p.1 + q.1, p.2 + q.2)
      zero := (0, 0)
      neg := fun p => (-p.1, -p.2)
      nsmul := @nsmulRec (ℤ × ℤ) ⟨(0, 0)⟩ ⟨fun p q => (p.1 + q.1, p.2 + q.2)⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec (ℤ × ℤ) ⟨(0, 0)⟩ ⟨fun p q => (p.1 + q.1, p.2 + q.2)⟩
        ⟨fun p => (-p.1, -p.2)⟩
        (@nsmulRec (ℤ × ℤ) ⟨(0, 0)⟩ ⟨fun p q => (p.1 + q.1, p.2 + q.2)⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      add_assoc := fun a b c => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
      zero_add := fun a => Prod.ext (Int.zero_add _) (Int.zero_add _)
      add_zero := fun a => Prod.ext (Int.add_zero _) (Int.add_zero _)
      add_comm := fun a b => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
      neg_add_cancel := fun a => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _) }
  letI : AddCommGroup ℤ := intGrp
  letI : AddCommGroup (ℤ × ℤ) := prodGrp
  { G₁ := fun _ => ℤ
    G₂ := fun _ => ℤ
    G' := fun _ => ℤ × ℤ
    inst₁ := fun _ => intGrp
    inst₂ := fun _ => intGrp
    inst' := fun _ => prodGrp
    α₁ := fun _ =>
      { toFun := fun x => (x, 0)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    α₂ := fun _ =>
      { toFun := fun y => (0, -y)
        map_zero' := rfl
        map_add' := fun a b => Prod.ext rfl (Int.neg_add) }
    mv_bij := fun _ => by
      have heq : (fun p : ℤ × ℤ => (p.1, (0 : ℤ)) - ((0 : ℤ), -p.2)) = id := by
        funext ⟨a, b⟩
        change (a + -(0 : ℤ), (0 : ℤ) + -(-b)) = (a, b)
        exact Prod.ext (by omega) (by omega)
      change Function.Bijective (fun p : ℤ × ℤ => (p.1, (0 : ℤ)) - ((0 : ℤ), -p.2))
      rw [heq]
      exact Function.bijective_id
    bottom_surj₁ := fun n h =>
      False.elim (not_subsingleton_int (h (n - 1) (by omega)).1)
    bottom_zero₂ := fun n h =>
      False.elim (not_subsingleton_int (h (n - 1) (by omega)).1) }

private theorem part5 :
    ∃ (T : CofiberHomotopyTriple.{0}),
      ∀ k : ℤ, ¬ Subsingleton (T.G₁ k) ∧ ¬ Subsingleton (T.G₂ k) ∧ ¬ Subsingleton (T.G' k) :=
  ⟨unboundedTriple, fun _ => ⟨not_subsingleton_int, not_subsingleton_int, not_subsingleton_intProd⟩⟩

end Part5

end OMA.P_mo_212111

theorem OMA.solution : type_of% @OMA.S_mo_212111.main :=
  ⟨OMA.P_mo_212111.part1, ⟨OMA.P_mo_212111.part2a, OMA.P_mo_212111.part2b⟩,
   OMA.P_mo_212111.part3, OMA.P_mo_212111.part4, OMA.P_mo_212111.part5⟩
