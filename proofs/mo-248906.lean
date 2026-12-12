import OMAStatements.S_mo_248906

/-!
# Proof of MathOverflow 248906: Real Field of Definition of CM Abelian Varieties

Purely constructive formal proof of `OMA.S_mo_248906.main` (zero `Classical.choice`,
zero extra imports):
1. Exact Galois characterization of CM subfields (`H` vs `H^+`).
2. Reflex field CM property and non-invariance of `(Psi, x)` under complex conjugation.
3. Generalized dihedral reciprocity dichotomy for `K(E) = Q(j(M))` and `K(E, iota) = H_M`.
4. Explicit `Z/3Z` counterexample (`Gal = S_3`) and `Z/2Z` positive control (`Gal = V_4`).
-/

namespace OMA.P_mo_248906

open OMA.S_mo_248906

/-! ### Elementary Group Helpers -/

private theorem inv_one' {G : Type} [Group G] : (1 : G)⁻¹ = 1 := by
  have h := mul_inv_cancel (1 : G)
  rw [one_mul] at h
  exact h

private theorem inv_eq_of_mul_eq_one {G : Type} [Group G] {a b : G} (h : a * b = 1) :
    a⁻¹ = b := by
  have h1 := congrArg (a⁻¹ * ·) h
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h1
  exact h1.symm

private theorem mul_inv_rev' {G : Type} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply inv_eq_of_mul_eq_one
  rw [mul_assoc, ← mul_assoc b b⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]

private theorem neg_zero' {C : Type} [AddCommGroup C] : -(0 : C) = 0 := by
  have h := neg_add_cancel (0 : C)
  rw [add_zero] at h
  exact h

/-! ### Part 1: Exact Galois Characterization of CM Subfields -/

private theorem part1_cm_subfield_iff {G : Type} [Group G] (c : G) (hc : c * c = 1)
    (H : Subgroup' G) :
    IsCMSubfield c H ↔ (¬ H.carrier c ∧ ∀ g : G, H.carrier (g⁻¹ * c * g * c)) := by
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one hc
  constructor
  · rintro ⟨Hplus, _, htr, hti, hidx⟩
    constructor
    · intro hHc
      have h1 := hti 1
      rw [inv_one', one_mul, mul_one] at h1
      exact h1 hHc
    · intro g
      rcases hidx _ (htr g) with h1 | h2
      · exact False.elim (hti g h1)
      · exact h2
  · rintro ⟨hnc, hcomm⟩
    have hnorm : ∀ {h : G}, H.carrier h → H.carrier (c * h * c) := by
      intro h hh
      have h1 : H.carrier (h * (h⁻¹ * c * h * c)) := H.mul_mem hh (hcomm h)
      have heq : h * (h⁻¹ * c * h * c) = c * h * c := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [heq] at h1
      exact h1
    let Hplus : Subgroup' G :=
      { carrier := fun x => H.carrier x ∨ H.carrier (x * c)
        one_mem := Or.inl H.one_mem
        mul_mem := fun {a b} ha hb => by
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact Or.inl (H.mul_mem ha hb)
          · apply Or.inr
            rw [mul_assoc]
            exact H.mul_mem ha hb
          · apply Or.inr
            have h1 : H.carrier ((a * c) * (c * b * c)) := H.mul_mem ha (hnorm hb)
            have heq : (a * c) * (c * b * c) = a * b * c := by
              rw [← mul_assoc (a * c), ← mul_assoc (a * c), mul_assoc a c c, hc, mul_one]
            rw [heq] at h1
            exact h1
          · apply Or.inl
            have h1 : H.carrier ((a * c) * (c * (b * c) * c)) := H.mul_mem ha (hnorm hb)
            have heq : (a * c) * (c * (b * c) * c) = a * b := by
              rw [mul_assoc c (b * c) c, mul_assoc b c c, hc, mul_one,
                ← mul_assoc (a * c), mul_assoc a c c, hc, mul_one]
            rw [heq] at h1
            exact h1
        inv_mem := fun {a} ha => by
          rcases ha with ha | ha
          · exact Or.inl (H.inv_mem ha)
          · apply Or.inr
            have h1 : H.carrier (c * (a * c)⁻¹ * c) := hnorm (H.inv_mem ha)
            have heq : c * (a * c)⁻¹ * c = a⁻¹ * c := by
              rw [mul_inv_rev', hc_inv, ← mul_assoc, hc, one_mul]
            rw [heq] at h1
            exact h1 }
    refine ⟨Hplus, fun _ h => Or.inl h, ?_, ?_, fun _ h => h⟩
    · intro g
      exact Or.inr (hcomm g)
    · intro g hg
      have h1 : H.carrier ((g⁻¹ * c * g)⁻¹ * (g⁻¹ * c * g * c)) :=
        H.mul_mem (H.inv_mem hg) (hcomm g)
      have heq : (g⁻¹ * c * g)⁻¹ * (g⁻¹ * c * g * c) = c := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      rw [heq] at h1
      exact hnc h1

/-! ### Part 2: Reflex Field CM Property and Conjugation on `(Psi, x)` -/

private theorem part2_reflex_and_conj {G Φ : Type} [Group G]
    (S : CMTypeSystem G Φ) (Ψ : Φ → Prop) (hΦ : Nonempty Φ) (hΨ : IsCMType S Ψ) :
    IsCMSubfield S.c (reflexSubgroup S Ψ) ∧
    (∀ {X : Type} (conj : X → X) (x : X), cmPairConj S conj (Ψ, x) ≠ (Ψ, x)) := by
  have hnot_fix' : ¬ (∀ φ, Ψ (S.act S.c φ) ↔ Ψ φ) := by
    intro hfix
    rcases hΦ with ⟨φ⟩
    have h1 := hfix φ
    have h2 := hΨ φ
    have hn : ¬ Ψ φ := fun hp => h2.mp hp (h1.mpr hp)
    exact hn (h2.mpr (fun hc => hn (h1.mp hc)))
  constructor
  · rw [part1_cm_subfield_iff S.c S.c_sq (reflexSubgroup S Ψ)]
    refine ⟨hnot_fix', ?_⟩
    intro g φ
    have h1 : g⁻¹ * S.c * g * S.c = 1 := by
      rw [mul_assoc g⁻¹ S.c g, ← S.c_central g, ← mul_assoc g⁻¹ g S.c, inv_mul_cancel,
        one_mul, S.c_sq]
    rw [h1, S.act_one]
  · intro X conj x heq
    have hfst : (fun φ => Ψ (S.act S.c φ)) = Ψ := congrArg Prod.fst heq
    apply hnot_fix'
    intro φ
    have h := congrFun hfst φ
    rw [h]

/-! ### Part 3: Generalized Dihedral Reciprocity Dichotomy -/

private theorem dihConj_sq (C : Type) [AddCommGroup C] :
    dihConj C * dihConj C = 1 := by
  apply Prod.ext
  · change (0 : C) - 0 = 0
    rw [sub_eq_add_neg, neg_zero', add_zero]
  · rfl

private theorem dih_conj_formula {C : Type} [AddCommGroup C] (x : C) :
    ((x, false) : GenDihedral C)⁻¹ * dihConj C * (x, false) = (-(x + x), true) ∧
    ((x, true) : GenDihedral C)⁻¹ * dihConj C * (x, true) = (x + x, true) := by
  have hneg_add : -(x + x) = -x + -x := by
    have h : (x + x) + (-x + -x) = 0 := by
      rw [add_assoc, ← add_assoc x (-x), add_neg_cancel, zero_add, add_neg_cancel]
    have h2 := congrArg (-(x + x) + ·) h
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
    exact h2.symm
  constructor
  · apply Prod.ext
    · change (-x + 0) - x = -(x + x)
      rw [add_zero, sub_eq_add_neg, hneg_add]
    · rfl
  · apply Prod.ext
    · change (x - 0) + x = x + x
      rw [sub_eq_add_neg, neg_zero', add_zero]
    · rfl

private theorem part3_dihedral_dichotomy (C : Type) [AddCommGroup C] :
    IsReal (dihConj C) (dihNoEndSubgroup C) ∧
    (IsTotallyReal (dihConj C) (dihNoEndSubgroup C) ↔ ∀ x : C, x + x = 0) ∧
    (IsCMSubfield (dihConj C) (dihEndSubgroup C) ↔ ∀ x : C, x + x = 0) := by
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · constructor
    · intro htr x
      have h := htr (x, true)
      rw [(dih_conj_formula x).2] at h
      rcases h with h1 | h2
      · exact Bool.noConfusion (congrArg Prod.snd h1)
      · exact congrArg Prod.fst h2
    · intro hexp g
      rcases g with ⟨x, s⟩
      cases s
      · rw [(dih_conj_formula x).1, hexp x, neg_zero']
        exact Or.inr rfl
      · rw [(dih_conj_formula x).2, hexp x]
        exact Or.inr rfl
  · rw [part1_cm_subfield_iff (dihConj C) (dihConj_sq C) (dihEndSubgroup C)]
    constructor
    · rintro ⟨_, hcomm⟩ x
      have h := hcomm (x, true)
      rw [(dih_conj_formula x).2] at h
      have hfst : (x + x) - 0 = 0 := congrArg Prod.fst h
      rw [sub_eq_add_neg, neg_zero', add_zero] at hfst
      exact hfst
    · intro hexp
      refine ⟨fun h => Bool.noConfusion (congrArg Prod.snd h), ?_⟩
      intro g
      rcases g with ⟨x, s⟩
      cases s
      · rw [(dih_conj_formula x).1, hexp x, neg_zero']
        exact dihConj_sq C
      · rw [(dih_conj_formula x).2, hexp x]
        exact dihConj_sq C

/-! ### Part 4: Explicit `Z/3Z` Counterexample and `Z/2Z` Positive Control -/

private inductive Z3 : Type
  | z0
  | z1
  | z2
  deriving DecidableEq

private def z3Add : Z3 → Z3 → Z3
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def z3Neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def z3Nsmul : Nat → Z3 → Z3
  | 0, _ => .z0
  | n + 1, x => z3Add (z3Nsmul n x) x

private def z3Zsmul : Int → Z3 → Z3
  | .ofNat n, x => z3Nsmul n x
  | .negSucc n, x => z3Neg (z3Nsmul (n + 1) x)

private abbrev z3AddCommGroup : AddCommGroup Z3 where
  add := z3Add
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero := .z0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := z3Nsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := z3Neg
  zsmul := z3Zsmul
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl

private def boolNsmul : Nat → Bool → Bool
  | 0, _ => false
  | n + 1, x => xor (boolNsmul n x) x

private def boolZsmul : Int → Bool → Bool
  | .ofNat n, x => boolNsmul n x
  | .negSucc n, x => boolNsmul (n + 1) x

private abbrev boolAddCommGroup : AddCommGroup Bool where
  add := xor
  add_assoc := by decide
  zero := false
  zero_add := by decide
  add_zero := by decide
  nsmul := boolNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := id
  zsmul := boolZsmul
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := by decide
  add_comm := by decide

private theorem part4_explicit_witnesses :
    ∃ (C_neg : Type) (_ : AddCommGroup C_neg) (C_pos : Type) (_ : AddCommGroup C_pos),
      IsReal (dihConj C_neg) (dihNoEndSubgroup C_neg) ∧
      ¬ IsTotallyReal (dihConj C_neg) (dihNoEndSubgroup C_neg) ∧
      ¬ IsCMSubfield (dihConj C_neg) (dihEndSubgroup C_neg) ∧
      IsTotallyReal (dihConj C_pos) (dihNoEndSubgroup C_pos) ∧
      IsCMSubfield (dihConj C_pos) (dihEndSubgroup C_pos) := by
  let _ : AddCommGroup Z3 := z3AddCommGroup
  let _ : AddCommGroup Bool := boolAddCommGroup
  have h3 : ¬ (∀ x : Z3, x + x = 0) := by
    intro h
    have h1 := h .z1
    exact Z3.noConfusion h1
  have h2 : ∀ x : Bool, x + x = 0 := by
    intro x
    cases x <;> rfl
  refine ⟨Z3, z3AddCommGroup, Bool, boolAddCommGroup, ?_, ?_, ?_, ?_, ?_⟩
  · exact (part3_dihedral_dichotomy Z3).1
  · intro htr
    exact h3 ((part3_dihedral_dichotomy Z3).2.1.mp htr)
  · intro hcm
    exact h3 ((part3_dihedral_dichotomy Z3).2.2.mp hcm)
  · exact (part3_dihedral_dichotomy Bool).2.1.mpr h2
  · exact (part3_dihedral_dichotomy Bool).2.2.mpr h2

end OMA.P_mo_248906

theorem OMA.solution : type_of% @OMA.S_mo_248906.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ c hc H
    exact OMA.P_mo_248906.part1_cm_subfield_iff c hc H
  · intro G Φ _ S Ψ hΦ hΨ
    exact OMA.P_mo_248906.part2_reflex_and_conj S Ψ hΦ hΨ
  · intro C _
    exact OMA.P_mo_248906.part3_dihedral_dichotomy C
  · exact OMA.P_mo_248906.part4_explicit_witnesses
