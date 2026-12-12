import OMAStatements.S_mo_195335

/-!
# Proof of MathOverflow 195335: Signs associated to self-dual simple objects in a fusion category

Purely constructive proof (zero `Classical.choice`, zero extra imports) of all
four parts of `OMA.S_mo_195335.main`:
1. General theory of the canonical snake-associator scalar `a(X)` in any
   `K`-linear rigid monoidal category: Kelly's unit coherence, duality
   adjunction, existence, uniqueness, Muger squared dimension `a(X)^2 = |X|^2`,
   and strong `K`-linear monoidal functor invariance.
2. Exact pivotal / Frobenius-Schur factorization `dim_L(X) = nu_2(X) * a(X)`,
   `dim_R(X) = nu_2(X)^(-1) * a(X)`, sphericality criterion, and ordered-field
   sign laws.
3. Concrete `Vec_{Z/2}^omega` family giving `SuperVect` (`omega = +1`, `j = -1`)
   and anomalous `Vec_{Z/2}^omega` (`omega = -1`, both spherical structures).
4. Concrete Tambara-Yamagami `TY(V_4, chi, tau)` family over every linearly
   ordered field `K` for both signs `tau = +1/2` and `tau = -1/2`.
-/

namespace OMA.S_mo_195335

section FieldLemmas

universe u

variable {K : Type u}

private theorem f_add_zero (F : FieldData K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg (F : FieldData K) (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_add_left_cancel (F : FieldData K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_add_right_cancel (F : FieldData K) {a b c : K}
    (h : F.add a c = F.add b c) : a = b := by
  apply f_add_left_cancel F (a := c)
  rw [F.add_comm c a, F.add_comm c b]
  exact h

private theorem f_neg_eq_of_add_eq_zero (F : FieldData K) {a b : K}
    (h : F.add a b = F.zero) : a = F.neg b := by
  apply f_add_right_cancel F (c := b)
  rw [h, F.add_left_neg]

private theorem f_neg_zero (F : FieldData K) : F.neg F.zero = F.zero :=
  (f_neg_eq_of_add_eq_zero F (F.zero_add F.zero)).symm

private theorem f_neg_neg (F : FieldData K) (a : K) : F.neg (F.neg a) = a :=
  (f_neg_eq_of_add_eq_zero F (f_add_right_neg F a)).symm

private theorem f_mul_one (F : FieldData K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : FieldData K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_zero (F : FieldData K) (a : K) : F.mul a F.zero = F.zero := by
  apply f_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, f_add_zero]

private theorem f_zero_mul (F : FieldData K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg (F : FieldData K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, F.add_left_neg, f_mul_zero]

private theorem f_neg_mul (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_mul_neg (F : FieldData K) (a b : K) :
    F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_inv_mul_cancel (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem f_mul_eq_zero (F : FieldData K) {a b : K} (h : F.mul a b = F.zero)
    (ha : a ≠ F.zero) : b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, f_mul_zero] at h1
  exact h1

private theorem f_mul_ne_zero (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := fun h =>
  hb (f_mul_eq_zero F h ha)

private theorem f_inv_ne_zero (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro h
  have h1 := F.mul_inv_cancel a ha
  rw [h, f_mul_zero] at h1
  exact F.zero_ne_one h1

private theorem f_mul_left_cancel (F : FieldData K) {a b c : K}
    (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, F.one_mul] at h1
  exact h1

private theorem f_mul_right_cancel (F : FieldData K) {a b c : K}
    (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  apply f_mul_left_cancel F hc
  rw [F.mul_comm c a, F.mul_comm c b]
  exact h

private theorem f_inv_unique (F : FieldData K) {a b : K} (h : F.mul a b = F.one) :
    b = F.inv a := by
  have ha : a ≠ F.zero := by
    intro h0
    rw [h0, f_zero_mul] at h
    exact F.zero_ne_one h
  apply f_mul_left_cancel F ha
  rw [h, F.mul_inv_cancel a ha]

private theorem f_inv_inv (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.inv (F.inv a) = a :=
  (f_inv_unique F (f_inv_mul_cancel F ha)).symm

private theorem f_inv_mul (F : FieldData K) {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  symm
  apply f_inv_unique F
  rw [F.mul_assoc, ← F.mul_assoc b (F.inv a) (F.inv b), F.mul_comm b (F.inv a),
      F.mul_assoc (F.inv a) b (F.inv b), F.mul_inv_cancel b hb, f_mul_one,
      F.mul_inv_cancel a ha]

end FieldLemmas

section OrderedFieldLemmas

universe u

variable {K : Type u}

private theorem of_lt_asymm (F : OrderedFieldData K) {a b : K}
    (h : F.lt a b) : ¬ F.lt b a := fun h' => F.lt_irrefl a (F.lt_trans h h')

private theorem of_ne_of_lt (F : OrderedFieldData K) {a b : K}
    (h : F.lt a b) : a ≠ b := fun heq => F.lt_irrefl a (heq ▸ h)

private theorem of_ne_of_gt (F : OrderedFieldData K) {a b : K}
    (h : F.lt a b) : b ≠ a := fun heq => F.lt_irrefl a (heq ▸ h)

private theorem of_neg_pos_of_neg (F : OrderedFieldData K) {a : K}
    (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.add_lt_add_left a F.zero (F.neg a) h
  rw [F.add_left_neg, f_add_zero] at h1
  exact h1

private theorem of_neg_neg_of_pos (F : OrderedFieldData K) {a : K}
    (h : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have h1 := F.add_lt_add_left F.zero a (F.neg a) h
  rw [f_add_zero, F.add_left_neg] at h1
  exact h1

private theorem of_zero_lt_one (F : OrderedFieldData K) : F.lt F.zero F.one := by
  rcases F.lt_trichotomy F.zero F.one with h | h | h
  · exact h
  · exact absurd h F.zero_ne_one
  · have hneg : F.lt F.zero (F.neg F.one) := of_neg_pos_of_neg F h
    have hsq : F.lt F.zero (F.mul (F.neg F.one) (F.neg F.one)) := F.mul_pos hneg hneg
    rw [f_neg_mul_neg, F.one_mul] at hsq
    exact hsq

private theorem of_neg_one_lt_zero (F : OrderedFieldData K) : F.lt (F.neg F.one) F.zero :=
  of_neg_neg_of_pos F (of_zero_lt_one F)

private theorem of_sq_eq_one_iff (F : OrderedFieldData K) (x : K) :
    F.mul x x = F.one ↔ x = F.one ∨ x = F.neg F.one := by
  constructor
  · intro h
    rcases F.eq_or_ne x F.one with heq | hne1
    · exact Or.inl heq
    · have hne : F.add x (F.neg F.one) ≠ F.zero := by
        intro h0
        have heq1 : x = F.one := by
          apply f_add_right_cancel F.toFieldData (c := F.neg F.one)
          rw [h0, f_add_right_neg]
        exact hne1 heq1
      have h0 : F.mul (F.add x (F.neg F.one)) (F.add x F.one) = F.zero := by
        rw [f_right_distrib, F.left_distrib, F.left_distrib, f_mul_one, f_neg_mul,
            F.one_mul, f_neg_mul, F.one_mul, h]
        rw [F.add_assoc, ← F.add_assoc x (F.neg x) (F.neg F.one), f_add_right_neg,
            F.zero_add, f_add_right_neg]
      exact Or.inr (f_neg_eq_of_add_eq_zero F.toFieldData
        (f_mul_eq_zero F.toFieldData h0 hne))
  · intro h
    cases h with
    | inl h1 => rw [h1, F.one_mul]
    | inr h1 => rw [h1, f_neg_mul_neg, F.one_mul]

private theorem of_add_pos (F : OrderedFieldData K) {a b : K}
    (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  have h1 := F.add_lt_add_left F.zero b a hb
  rw [f_add_zero] at h1
  exact F.lt_trans ha h1

private theorem of_mul_neg_pos (F : OrderedFieldData K) {a b : K}
    (ha : F.lt a F.zero) (hb : F.lt F.zero b) : F.lt (F.mul a b) F.zero := by
  have h1 := F.mul_pos (of_neg_pos_of_neg F ha) hb
  rw [f_neg_mul] at h1
  have h2 := of_neg_neg_of_pos F h1
  rw [f_neg_neg] at h2
  exact h2

private theorem of_mul_pos_neg (F : OrderedFieldData K) {a b : K}
    (ha : F.lt F.zero a) (hb : F.lt b F.zero) : F.lt (F.mul a b) F.zero := by
  rw [F.mul_comm]
  exact of_mul_neg_pos F hb ha

private theorem of_inv_pos_of_pos (F : OrderedFieldData K) {a : K}
    (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne : a ≠ F.zero := of_ne_of_gt F ha
  rcases F.lt_trichotomy F.zero (F.inv a) with h | h | h
  · exact h
  · exact absurd h.symm (f_inv_ne_zero F.toFieldData hne)
  · have hneg := of_mul_pos_neg F ha h
    rw [F.mul_inv_cancel a hne] at hneg
    exact absurd hneg (of_lt_asymm F (of_zero_lt_one F))

private theorem of_inv_neg_of_neg (F : OrderedFieldData K) {a : K}
    (ha : F.lt a F.zero) : F.lt (F.inv a) F.zero := by
  have hne : a ≠ F.zero := of_ne_of_lt F ha
  rcases F.lt_trichotomy (F.inv a) F.zero with h | h | h
  · exact h
  · exact absurd h (f_inv_ne_zero F.toFieldData hne)
  · have hneg := of_mul_neg_pos F ha h
    rw [F.mul_inv_cancel a hne] at hneg
    exact absurd hneg (of_lt_asymm F (of_zero_lt_one F))

private theorem of_isSignOf_inv (F : OrderedFieldData K) {s x : K}
    (h : IsSignOf F s x) : IsSignOf F s (F.inv x) := by
  cases h with
  | inl h1 => exact Or.inl ⟨h1.1, of_inv_pos_of_pos F h1.2⟩
  | inr h2 => exact Or.inr ⟨h2.1, of_inv_neg_of_neg F h2.2⟩

private theorem of_isSignOf_mul_sign (F : OrderedFieldData K) {s ν a : K}
    (hs : IsSignOf F s a) (hν : F.mul ν ν = F.one) :
    IsSignOf F (F.mul ν s) (F.mul ν a) := by
  rcases (of_sq_eq_one_iff F ν).mp hν with rfl | rfl
  · rw [F.one_mul, F.one_mul]
    exact hs
  · rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
    · right
      refine ⟨by rw [f_mul_one], ?_⟩
      rw [f_neg_mul, F.one_mul]
      exact of_neg_neg_of_pos F hpos
    · left
      refine ⟨by rw [f_neg_mul_neg, F.one_mul], ?_⟩
      rw [f_neg_mul, F.one_mul]
      exact of_neg_pos_of_neg F hneg

private theorem of_isSignOf_of_pos_mul (F : OrderedFieldData K) {ν a : K}
    (hpos : F.lt F.zero (F.mul ν a)) (hν : F.mul ν ν = F.one) :
    IsSignOf F ν a := by
  rcases (of_sq_eq_one_iff F ν).mp hν with rfl | rfl
  · rw [F.one_mul] at hpos
    exact Or.inl ⟨rfl, hpos⟩
  · rw [f_neg_mul, F.one_mul] at hpos
    have hneg := of_neg_neg_of_pos F hpos
    rw [f_neg_neg] at hneg
    exact Or.inr ⟨rfl, hneg⟩

private theorem of_two_pos (F : OrderedFieldData K) : F.lt F.zero (F.add F.one F.one) :=
  of_add_pos F (of_zero_lt_one F) (of_zero_lt_one F)

private theorem of_exists_tau_pos_neg (F : OrderedFieldData K) :
    let four := F.add (F.add F.one F.one) (F.add F.one F.one)
    ∃ τPos τNeg : K,
      F.lt F.zero τPos ∧ F.lt τNeg F.zero ∧
      F.mul four (F.mul τPos τPos) = F.one ∧
      F.mul four (F.mul τNeg τNeg) = F.one := by
  intro four
  let two := F.add F.one F.one
  have h2pos : F.lt F.zero two := of_two_pos F
  have h2ne : two ≠ F.zero := of_ne_of_gt F h2pos
  have hfour_eq : four = F.mul two two := by
    show F.add two two = F.mul two two
    rw [F.left_distrib, f_mul_one]
  refine ⟨F.inv two, F.neg (F.inv two), of_inv_pos_of_pos F h2pos,
    of_neg_neg_of_pos F (of_inv_pos_of_pos F h2pos), ?_, ?_⟩
  · rw [hfour_eq, F.mul_assoc, ← F.mul_assoc two (F.inv two) (F.inv two),
        F.mul_inv_cancel two h2ne, F.one_mul, F.mul_inv_cancel two h2ne]
  · rw [f_neg_mul_neg, hfour_eq, F.mul_assoc, ← F.mul_assoc two (F.inv two) (F.inv two),
        F.mul_inv_cancel two h2ne, F.one_mul, F.mul_inv_cancel two h2ne]

end OrderedFieldLemmas

section MonoidalCatLemmas

universe u v

variable {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)

private theorem c_hadd_zero {X Y : C.Obj} (f : C.Hom X Y) :
    C.hadd f (C.hzero X Y) = f := by
  rw [C.hadd_comm, C.hzero_add]

private theorem c_hadd_left_cancel {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.hadd f g = C.hadd f h) : g = h := by
  have h1 := congrArg (C.hadd (C.hneg f)) heq
  rw [← C.hadd_assoc, ← C.hadd_assoc, C.hadd_left_neg, C.hzero_add, C.hzero_add] at h1
  exact h1

private theorem c_zero_smul {X Y : C.Obj} (f : C.Hom X Y) :
    C.smul F.zero f = C.hzero X Y := by
  apply c_hadd_left_cancel C (f := C.smul F.zero f)
  rw [← C.add_smul, F.zero_add, c_hadd_zero]

private theorem c_smul_zero {X Y : C.Obj} (a : K) :
    C.smul a (C.hzero X Y) = C.hzero X Y := by
  apply c_hadd_left_cancel C (f := C.smul a (C.hzero X Y))
  rw [← C.smul_add, C.hzero_add, c_hadd_zero]

private theorem c_smul_inj {X Y : C.Obj} {a b : K} {f : C.Hom X Y}
    (hf : f ≠ C.hzero X Y) (h : C.smul a f = C.smul b f) : a = b := by
  rcases F.eq_or_ne a b with heq | hne
  · exact heq
  · exfalso
    have hdiff_ne : F.add a (F.neg b) ≠ F.zero := by
      intro h0
      exact hne (f_add_right_cancel F (c := F.neg b) (by rw [h0, f_add_right_neg]))
    have h0 : C.smul (F.add a (F.neg b)) f = C.hzero X Y := by
      rw [C.add_smul, h, ← C.add_smul, f_add_right_neg, c_zero_smul]
    have h1 := congrArg (C.smul (F.inv (F.add a (F.neg b)))) h0
    rw [← C.mul_smul, f_inv_mul_cancel F hdiff_ne, C.one_smul, c_smul_zero] at h1
    exact hf h1

private theorem c_smul_ne_zero_left {X Y : C.Obj} {a : K} {f : C.Hom X Y}
    (h : C.smul a f ≠ C.hzero X Y) : a ≠ F.zero := by
  intro ha
  rw [ha, c_zero_smul] at h
  exact h rfl

private theorem c_comp_zero_left {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.hzero Y Z) f = C.hzero X Z := by
  apply c_hadd_left_cancel C (f := C.comp (C.hzero Y Z) f)
  rw [← C.comp_add_left, C.hzero_add, c_hadd_zero]

private theorem c_comp_zero_right {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (C.hzero X Y) = C.hzero X Z := by
  apply c_hadd_left_cancel C (f := C.comp g (C.hzero X Y))
  rw [← C.comp_add_right, C.hzero_add, c_hadd_zero]

private theorem c_tensor_zero_left {X₁ Y₁ X₂ Y₂ : C.Obj} (g : C.Hom X₂ Y₂) :
    C.tensorHom (C.hzero X₁ Y₁) g = C.hzero (C.tensorObj X₁ X₂) (C.tensorObj Y₁ Y₂) := by
  apply c_hadd_left_cancel C (f := C.tensorHom (C.hzero X₁ Y₁) g)
  rw [← C.tensor_add_left, C.hzero_add, c_hadd_zero]

private theorem c_tensor_zero_right {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) :
    C.tensorHom f (C.hzero X₂ Y₂) = C.hzero (C.tensorObj X₁ X₂) (C.tensorObj Y₁ Y₂) := by
  apply c_hadd_left_cancel C (f := C.tensorHom f (C.hzero X₂ Y₂))
  rw [← C.tensor_add_right, C.hzero_add, c_hadd_zero]

private theorem c_comp_cancel_left {W Y Z : C.Obj} {f : C.Hom Y Z} {fInv : C.Hom Z Y}
    (hinv : C.comp fInv f = C.id Y) {g₁ g₂ : C.Hom W Y}
    (h : C.comp f g₁ = C.comp f g₂) : g₁ = g₂ := by
  have h1 := congrArg (C.comp fInv) h
  rw [C.comp_assoc, C.comp_assoc, hinv, C.id_comp, C.id_comp] at h1
  exact h1

private theorem c_comp_cancel_right {W X Z : C.Obj} {f : C.Hom W X} {fInv : C.Hom X W}
    (hinv : C.comp f fInv = C.id X) {g₁ g₂ : C.Hom X Z}
    (h : C.comp g₁ f = C.comp g₂ f) : g₁ = g₂ := by
  have h1 := congrArg (fun k => C.comp k fInv) h
  rw [← C.comp_assoc, ← C.comp_assoc, hinv, C.comp_id, C.comp_id] at h1
  exact h1

private theorem c_assocInv_nat {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    C.comp (C.assocInv Y₁ Y₂ Y₃) (C.tensorHom f (C.tensorHom g h)) =
    C.comp (C.tensorHom (C.tensorHom f g) h) (C.assocInv X₁ X₂ X₃) := by
  apply c_comp_cancel_left C (C.assoc_inv_l Y₁ Y₂ Y₃)
  rw [C.comp_assoc, C.assoc_inv_r, C.id_comp, C.comp_assoc, C.assoc_nat,
      ← C.comp_assoc, C.assoc_inv_r, C.comp_id]

private theorem c_lunitInv_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.lunitInv Y) f = C.comp (C.tensorHom (C.id C.one) f) (C.lunitInv X) := by
  apply c_comp_cancel_left C (C.lunit_inv_l Y)
  rw [C.comp_assoc, C.lunit_inv_r, C.id_comp, C.comp_assoc, C.lunit_nat,
      ← C.comp_assoc, C.lunit_inv_r, C.comp_id]

private theorem c_runitInv_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.runitInv Y) f = C.comp (C.tensorHom f (C.id C.one)) (C.runitInv X) := by
  apply c_comp_cancel_left C (C.runit_inv_l Y)
  rw [C.comp_assoc, C.runit_inv_r, C.id_comp, C.comp_assoc, C.runit_nat,
      ← C.comp_assoc, C.runit_inv_r, C.comp_id]

private theorem c_tensor_one_left_inj {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.tensorHom (C.id C.one) f = C.tensorHom (C.id C.one) g) : f = g := by
  have h1 := congrArg (fun k => C.comp (C.lunit Y) (C.comp k (C.lunitInv X))) h
  rw [C.comp_assoc, C.lunit_nat, ← C.comp_assoc, C.lunit_inv_r, C.comp_id] at h1
  rw [C.comp_assoc, C.lunit_nat, ← C.comp_assoc, C.lunit_inv_r, C.comp_id] at h1
  exact h1

private theorem c_tensor_one_right_inj {X Y : C.Obj} {h₁ h₂ : C.Hom X Y}
    (h : C.tensorHom h₁ (C.id C.one) = C.tensorHom h₂ (C.id C.one)) : h₁ = h₂ := by
  have h3 := congrArg (fun k => C.comp (C.runit Y) (C.comp k (C.runitInv X))) h
  rw [C.comp_assoc, C.runit_nat, ← C.comp_assoc, C.runit_inv_r, C.comp_id] at h3
  rw [C.comp_assoc, C.runit_nat, ← C.comp_assoc, C.runit_inv_r, C.comp_id] at h3
  exact h3

/-- Kelly's left unit coherence: `lunit (X ⊗ Y) ∘ assoc 1 X Y = lunit X ⊗ id Y`. -/
private theorem c_lunit_tensor (X Y : C.Obj) :
    C.comp (C.lunit (C.tensorObj X Y)) (C.assoc C.one X Y) =
    C.tensorHom (C.lunit X) (C.id Y) := by
  apply c_tensor_one_left_inj C
  apply c_comp_cancel_right C (f := C.assoc C.one (C.tensorObj C.one X) Y)
    (fInv := C.assocInv C.one (C.tensorObj C.one X) Y)
    (C.assoc_inv_r C.one (C.tensorObj C.one X) Y)
  apply c_comp_cancel_right C (f := C.tensorHom (C.assoc C.one C.one X) (C.id Y))
    (fInv := C.tensorHom (C.assocInv C.one C.one X) (C.id Y))
    (by rw [← C.tensor_comp, C.assoc_inv_r, C.comp_id, C.tensor_id])
  have hp := congrArg (C.comp (C.tensorHom (C.id C.one) (C.lunit (C.tensorObj X Y))))
    (C.pentagon C.one C.one X Y)
  rw [C.comp_assoc, C.triangle C.one (C.tensorObj X Y), ← C.tensor_id X Y,
      ← C.assoc_nat (C.runit C.one) (C.id X) (C.id Y), ← C.triangle C.one X] at hp
  rw [← C.comp_id (C.id Y), C.tensor_comp (C.tensorHom (C.id C.one) (C.lunit X)) (C.assoc C.one C.one X)
        (C.id Y) (C.id Y)] at hp
  rw [C.comp_assoc, C.assoc_nat (C.id C.one) (C.lunit X) (C.id Y)] at hp
  rw [C.comp_assoc, C.comp_assoc,
      ← C.tensor_comp (C.id C.one) (C.id C.one) (C.lunit (C.tensorObj X Y)) (C.assoc C.one X Y),
      C.comp_id] at hp
  rw [C.comp_id] at hp
  exact hp.symm

/-- Kelly's right unit coherence: `runit (X ⊗ Y) ∘ assocInv X Y 1 = id X ⊗ runit Y`. -/
private theorem c_runit_tensor (X Y : C.Obj) :
    C.comp (C.runit (C.tensorObj X Y)) (C.assocInv X Y C.one) =
    C.tensorHom (C.id X) (C.runit Y) := by
  apply c_comp_cancel_right C (f := C.assoc X Y C.one) (fInv := C.assocInv X Y C.one)
    (C.assoc_inv_r X Y C.one)
  rw [← C.comp_assoc, C.assoc_inv_l, C.comp_id]
  apply c_tensor_one_right_inj C
  apply c_comp_cancel_left C (C.assoc_inv_l X Y C.one)
  rw [← C.triangle (C.tensorObj X Y) C.one, C.comp_assoc,
      ← C.tensor_id X Y, C.assoc_nat (C.id X) (C.id Y) (C.lunit C.one),
      ← C.comp_assoc, C.pentagon X Y C.one C.one]
  rw [C.comp_assoc, C.comp_assoc,
      ← C.tensor_comp (C.id X) (C.id X) (C.tensorHom (C.id Y) (C.lunit C.one))
        (C.assoc Y C.one C.one),
      C.comp_id, C.triangle Y C.one,
      ← C.assoc_nat (C.id X) (C.runit Y) (C.id C.one),
      ← C.comp_assoc, ← C.tensor_comp, C.comp_id]

private theorem c_lunit_one_eq_runit_one : C.lunit C.one = C.runit C.one := by
  have h1 : C.tensorHom (C.id C.one) (C.lunit C.one) = C.lunit (C.tensorObj C.one C.one) := by
    apply c_comp_cancel_left C (C.lunit_inv_l C.one)
    exact C.lunit_nat (C.lunit C.one)
  apply c_tensor_one_right_inj C
  rw [← C.triangle C.one C.one, h1, c_lunit_tensor C C.one C.one]

private theorem c_lunitInv_tensor (X Y : C.Obj) :
    C.comp (C.assocInv C.one X Y) (C.lunitInv (C.tensorObj X Y)) =
    C.tensorHom (C.lunitInv X) (C.id Y) := by
  apply c_comp_cancel_left C (C.assoc_inv_l C.one X Y)
  rw [C.comp_assoc, C.assoc_inv_r, C.id_comp]
  apply c_comp_cancel_left C (C.lunit_inv_l (C.tensorObj X Y))
  rw [C.comp_assoc, C.lunit_inv_r, c_lunit_tensor,
      ← C.tensor_comp, C.lunit_inv_r, C.comp_id, C.tensor_id]

private theorem c_runitInv_tensor (X Y : C.Obj) :
    C.comp (C.assoc X Y C.one) (C.runitInv (C.tensorObj X Y)) =
    C.tensorHom (C.id X) (C.runitInv Y) := by
  apply c_comp_cancel_left C (C.assoc_inv_r X Y C.one)
  rw [C.comp_assoc, C.assoc_inv_l, C.id_comp]
  apply c_comp_cancel_left C (C.runit_inv_l (C.tensorObj X Y))
  rw [C.comp_assoc, C.runit_inv_r, c_runit_tensor,
      ← C.tensor_comp, C.runit_inv_r, C.comp_id, C.tensor_id]

private theorem c_triangle_inv (X Y : C.Obj) :
    C.comp (C.assoc X C.one Y) (C.tensorHom (C.runitInv X) (C.id Y)) =
    C.tensorHom (C.id X) (C.lunitInv Y) := by
  apply c_comp_cancel_left C (f := C.tensorHom (C.id X) (C.lunit Y))
    (fInv := C.tensorHom (C.id X) (C.lunitInv Y))
    (by rw [← C.tensor_comp, C.comp_id, C.lunit_inv_l, C.tensor_id])
  rw [C.comp_assoc, C.triangle, ← C.tensor_comp, C.runit_inv_r, C.comp_id, C.tensor_id,
      ← C.tensor_comp, C.comp_id, C.lunit_inv_r, C.tensor_id]

private theorem c_pentagon_mid (W X Y Z : C.Obj) :
    C.comp (C.assoc (C.tensorObj W X) Y Z) (C.tensorHom (C.assocInv W X Y) (C.id Z)) =
    C.comp (C.assocInv W X (C.tensorObj Y Z))
      (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z)) (C.assoc W (C.tensorObj X Y) Z)) := by
  apply c_comp_cancel_left C (C.assoc_inv_l W X (C.tensorObj Y Z))
  rw [C.comp_assoc, C.comp_assoc (C.assoc W X (C.tensorObj Y Z)), C.assoc_inv_r, C.id_comp]
  apply c_comp_cancel_right C (f := C.tensorHom (C.assoc W X Y) (C.id Z))
    (fInv := C.tensorHom (C.assocInv W X Y) (C.id Z))
    (by rw [← C.tensor_comp, C.assoc_inv_r, C.comp_id, C.tensor_id])
  rw [← C.comp_assoc, ← C.comp_assoc, ← C.tensor_comp, C.assoc_inv_l, C.comp_id,
      C.tensor_id, C.comp_id, C.pentagon, C.comp_assoc]

/-- General duality contraction: for `d : LeftDual C X Y`, any `g : (Z ⊗ W) → 1`
and `h : X → W`, `d.ev ∘ (snake(g, (h ⊗ id Y) ∘ d.coev) ⊗ id X) = g ∘ (id Z ⊗ h)`. -/
private theorem c_ev_snake_eval {X Y Z W : C.Obj} (d : LeftDual C X Y)
    (g : C.Hom (C.tensorObj Z W) C.one) (h : C.Hom X W) :
    C.comp d.ev
      (C.tensorHom
        (C.comp (C.lunit Y)
          (C.comp (C.tensorHom g (C.id Y))
            (C.comp (C.assocInv Z W Y)
              (C.comp (C.tensorHom (C.id Z) (C.comp (C.tensorHom h (C.id Y)) d.coev))
                (C.runitInv Z)))))
        (C.id X)) =
    C.comp g (C.tensorHom (C.id Z) h) := by
  have hdist :
      C.tensorHom
        (C.comp (C.lunit Y)
          (C.comp (C.tensorHom g (C.id Y))
            (C.comp (C.assocInv Z W Y)
              (C.comp (C.tensorHom (C.id Z) (C.comp (C.tensorHom h (C.id Y)) d.coev))
                (C.runitInv Z)))))
        (C.id X) =
      C.comp (C.tensorHom (C.lunit Y) (C.id X))
        (C.comp (C.tensorHom (C.tensorHom g (C.id Y)) (C.id X))
          (C.comp (C.tensorHom (C.assocInv Z W Y) (C.id X))
            (C.comp (C.tensorHom (C.tensorHom (C.id Z) (C.comp (C.tensorHom h (C.id Y)) d.coev)) (C.id X))
              (C.tensorHom (C.runitInv Z) (C.id X))))) := by
    simp only [← C.tensor_comp, C.comp_id]
  rw [hdist, C.comp_assoc, ← c_lunit_tensor C Y X, C.comp_assoc d.ev,
      ← C.lunit_nat d.ev, ← C.comp_assoc (C.lunit C.one),
      ← C.comp_assoc (C.lunit C.one),
      ← C.comp_assoc (C.tensorHom (C.id C.one) d.ev),
      C.comp_assoc (C.assoc C.one Y X), C.assoc_nat g (C.id Y) (C.id X)]
  have hg :
      C.comp (C.lunit C.one)
        (C.comp (C.tensorHom (C.id C.one) d.ev) (C.tensorHom g (C.tensorHom (C.id Y) (C.id X)))) =
      C.comp g (C.comp (C.runit (C.tensorObj Z W)) (C.tensorHom (C.id (C.tensorObj Z W)) d.ev)) := by
    rw [← C.tensor_comp, C.id_comp, C.tensor_id, C.comp_id, c_lunit_one_eq_runit_one C]
    have hsplit : C.tensorHom g d.ev =
        C.comp (C.tensorHom g (C.id C.one)) (C.tensorHom (C.id (C.tensorObj Z W)) d.ev) := by
      rw [← C.tensor_comp, C.comp_id, C.id_comp]
    rw [hsplit, C.comp_assoc, C.runit_nat g, ← C.comp_assoc]
  rw [← C.comp_assoc (C.tensorHom g (C.tensorHom (C.id Y) (C.id X))),
      C.comp_assoc (C.tensorHom (C.id C.one) d.ev),
      C.comp_assoc (C.lunit C.one), hg]
  rw [← C.comp_assoc g, ← C.comp_assoc (C.runit (C.tensorObj Z W)),
      C.comp_assoc (C.assoc (C.tensorObj Z W) Y X) (C.tensorHom (C.assocInv Z W Y) (C.id X)),
      c_pentagon_mid C Z W Y X]
  rw [← C.comp_assoc (C.assocInv Z W (C.tensorObj Y X)),
      C.comp_assoc (C.tensorHom (C.id (C.tensorObj Z W)) d.ev) (C.assocInv Z W (C.tensorObj Y X)),
      ← C.tensor_id Z W,
      ← c_assocInv_nat C (C.id Z) (C.id W) d.ev,
      ← C.comp_assoc (C.assocInv Z W C.one),
      C.comp_assoc (C.runit (C.tensorObj Z W)) (C.assocInv Z W C.one),
      c_runit_tensor C Z W]
  rw [← C.comp_assoc (C.tensorHom (C.id Z) (C.assoc W Y X)),
      C.comp_assoc (C.assoc Z (C.tensorObj W Y) X),
      C.assoc_nat (C.id Z) (C.comp (C.tensorHom h (C.id Y)) d.coev) (C.id X)]
  rw [← C.comp_assoc (C.tensorHom (C.id Z) (C.tensorHom (C.comp (C.tensorHom h (C.id Y)) d.coev) (C.id X))),
      c_triangle_inv C Z X]
  have hinner :
      C.comp (C.tensorHom (C.id Z) (C.runit W))
        (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id W) d.ev))
          (C.comp (C.tensorHom (C.id Z) (C.assoc W Y X))
            (C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.comp (C.tensorHom h (C.id Y)) d.coev) (C.id X)))
              (C.tensorHom (C.id Z) (C.lunitInv X))))) =
      C.tensorHom (C.id Z) h := by
    simp only [← C.tensor_comp, C.comp_id]
    congr 1
    have hsplit : C.tensorHom (C.comp (C.tensorHom h (C.id Y)) d.coev) (C.id X) =
        C.comp (C.tensorHom (C.tensorHom h (C.id Y)) (C.id X)) (C.tensorHom d.coev (C.id X)) := by
      rw [← C.tensor_comp, C.comp_id]
    rw [hsplit, C.comp_assoc (C.assoc W Y X), C.comp_assoc (C.assoc W Y X), C.assoc_nat h (C.id Y) (C.id X)]
    rw [← C.comp_assoc (C.tensorHom h (C.tensorHom (C.id Y) (C.id X))),
        C.comp_assoc (C.tensorHom (C.id W) d.ev),
        C.comp_assoc (C.tensorHom (C.id W) d.ev),
        ← C.tensor_comp, C.id_comp, C.tensor_id, C.comp_id]
    have hswap : C.tensorHom h d.ev =
        C.comp (C.tensorHom h (C.id C.one)) (C.tensorHom (C.id X) d.ev) := by
      rw [← C.tensor_comp, C.comp_id, C.id_comp]
    rw [hswap]
    simp only [← C.comp_assoc]
    rw [C.comp_assoc (C.runit W), C.runit_nat h, ← C.comp_assoc h]
    have hrs :
        C.comp (C.runit X)
          (C.comp (C.tensorHom (C.id X) d.ev)
            (C.comp (C.assoc X Y X)
              (C.comp (C.tensorHom d.coev (C.id X)) (C.lunitInv X)))) = C.id X :=
      d.snake_right
    rw [hrs, C.comp_id]
  rw [hinner]

/-- Corollary 1: Every `g : (Y ⊗ X) → 1` factors through `d.ev` via `leftSnake C g d.coev`. -/
private theorem c_ev_eq_of_leftDual {X Y : C.Obj} (d : LeftDual C X Y)
    (g : C.Hom (C.tensorObj Y X) C.one) :
    C.comp d.ev (C.tensorHom (leftSnake C g d.coev) (C.id X)) = g := by
  have h := c_ev_snake_eval C d g (C.id X)
  rw [C.tensor_id, C.id_comp, C.tensor_id, C.comp_id] at h
  exact h

/-- Corollary 2: Dual-transpose evaluation identity `d₁.ev ∘ (dualHom d₁ d₂ f ⊗ id X) = d₂.ev ∘ (id Z ⊗ f)`. -/
private theorem c_dualHom_ev {X Y Z : C.Obj} (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
    (f : C.Hom X Y) :
    C.comp d₁.ev (C.tensorHom (dualHom C d₁ d₂ f) (C.id X)) =
    C.comp d₂.ev (C.tensorHom (C.id Z) f) :=
  c_ev_snake_eval C d₁ d₂.ev f

/-- Dual adjunction: every `h : 1 → (X ⊗ Y)` factors through `d.coev` via `rightSnake C d.ev h`. -/
private theorem c_coev_eq_of_leftDual {X Y : C.Obj} (d : LeftDual C X Y)
    (h : C.Hom C.one (C.tensorObj X Y)) :
    C.comp (C.tensorHom (rightSnake C d.ev h) (C.id Y)) d.coev = h := by
  have hdist :
      C.tensorHom (rightSnake C d.ev h) (C.id Y) =
      C.comp (C.tensorHom (C.runit X) (C.id Y))
        (C.comp (C.tensorHom (C.tensorHom (C.id X) d.ev) (C.id Y))
          (C.comp (C.tensorHom (C.assoc X Y X) (C.id Y))
            (C.comp (C.tensorHom (C.tensorHom h (C.id X)) (C.id Y))
              (C.tensorHom (C.lunitInv X) (C.id Y))))) := by
    unfold rightSnake
    simp only [← C.tensor_comp, C.comp_id]
  rw [hdist, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc]
  rw [← c_lunitInv_tensor C X Y, ← C.comp_assoc (C.assocInv C.one X Y),
      c_lunitInv_nat C d.coev,
      C.comp_assoc (C.tensorHom (C.tensorHom h (C.id X)) (C.id Y)),
      ← c_assocInv_nat C h (C.id X) (C.id Y)]
  have hh :
      C.comp (C.tensorHom h (C.tensorHom (C.id X) (C.id Y)))
        (C.comp (C.tensorHom (C.id C.one) d.coev) (C.lunitInv C.one)) =
      C.comp (C.tensorHom (C.id (C.tensorObj X Y)) d.coev)
        (C.comp (C.runitInv (C.tensorObj X Y)) h) := by
    rw [C.tensor_id, C.comp_assoc, ← C.tensor_comp, C.comp_id, C.id_comp]
    have hsplit : C.tensorHom h d.coev =
        C.comp (C.tensorHom (C.id (C.tensorObj X Y)) d.coev) (C.tensorHom h (C.id C.one)) := by
      rw [← C.tensor_comp, C.comp_id, C.id_comp]
    have hlreq : C.lunitInv C.one = C.runitInv C.one := by
      apply c_comp_cancel_left C (C.lunit_inv_l C.one)
      rw [C.lunit_inv_r, c_lunit_one_eq_runit_one C, C.runit_inv_r]
    rw [hsplit, hlreq, ← C.comp_assoc, ← c_runitInv_nat C h]
  rw [← C.comp_assoc (C.assocInv (C.tensorObj X Y) X Y), hh]
  have hpent :
      C.comp (C.tensorHom (C.assoc X Y X) (C.id Y)) (C.assocInv (C.tensorObj X Y) X Y) =
      C.comp (C.assocInv X (C.tensorObj Y X) Y)
        (C.comp (C.tensorHom (C.id X) (C.assocInv Y X Y)) (C.assoc X Y (C.tensorObj X Y))) := by
    apply c_comp_cancel_right C (C.assoc_inv_r (C.tensorObj X Y) X Y)
    rw [← C.comp_assoc, C.assoc_inv_l, C.comp_id]
    apply c_comp_cancel_left C (C.assoc_inv_l X (C.tensorObj Y X) Y)
    rw [C.comp_assoc, C.comp_assoc (C.assoc X (C.tensorObj Y X) Y), C.assoc_inv_r, C.id_comp]
    apply c_comp_cancel_left C (f := C.tensorHom (C.id X) (C.assoc Y X Y))
      (fInv := C.tensorHom (C.id X) (C.assocInv Y X Y))
      (by rw [← C.tensor_comp, C.comp_id, C.assoc_inv_l, C.tensor_id])
    rw [← C.comp_assoc (C.tensorHom (C.id X) (C.assocInv Y X Y)),
        C.comp_assoc (C.tensorHom (C.id X) (C.assoc Y X Y)) (C.tensorHom (C.id X) (C.assocInv Y X Y)),
        ← C.tensor_comp, C.comp_id, C.assoc_inv_r, C.tensor_id, C.id_comp]
    exact (C.pentagon X Y X Y).symm
  rw [C.comp_assoc (C.tensorHom (C.assoc X Y X) (C.id Y)) (C.assocInv (C.tensorObj X Y) X Y),
      hpent]
  rw [← C.comp_assoc (C.assocInv X (C.tensorObj Y X) Y),
      ← C.comp_assoc (C.tensorHom (C.id X) (C.assocInv Y X Y)),
      C.comp_assoc (C.assoc X Y (C.tensorObj X Y)),
      ← C.tensor_id X Y,
      C.assoc_nat (C.id X) (C.id Y) d.coev,
      ← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.id Y) d.coev)),
      C.comp_assoc (C.assoc X Y C.one),
      c_runitInv_tensor C X Y]
  rw [C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) d.ev) (C.id Y)) (C.assocInv X (C.tensorObj Y X) Y),
      ← c_assocInv_nat C (C.id X) d.ev (C.id Y),
      ← C.comp_assoc (C.assocInv X C.one Y),
      C.comp_assoc (C.tensorHom (C.runit X) (C.id Y)) (C.assocInv X C.one Y)]
  have htri : C.comp (C.tensorHom (C.runit X) (C.id Y)) (C.assocInv X C.one Y) =
      C.tensorHom (C.id X) (C.lunit Y) := by
    rw [← C.triangle X Y, ← C.comp_assoc, C.assoc_inv_r, C.comp_id]
  rw [htri]
  have hinner :
      C.comp (C.tensorHom (C.id X) (C.lunit Y))
        (C.comp (C.tensorHom (C.id X) (C.tensorHom d.ev (C.id Y)))
          (C.comp (C.tensorHom (C.id X) (C.assocInv Y X Y))
            (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id Y) d.coev))
              (C.tensorHom (C.id X) (C.runitInv Y))))) =
      C.id (C.tensorObj X Y) := by
    simp only [← C.tensor_comp, C.comp_id]
    have hls :
        C.comp (C.lunit Y)
          (C.comp (C.tensorHom d.ev (C.id Y))
            (C.comp (C.assocInv Y X Y)
              (C.comp (C.tensorHom (C.id Y) d.coev) (C.runitInv Y)))) = C.id Y :=
      d.snake_left
    rw [hls, C.tensor_id]
  have hgrp :
      C.comp (C.tensorHom (C.id X) (C.lunit Y))
        (C.comp (C.tensorHom (C.id X) (C.tensorHom d.ev (C.id Y)))
          (C.comp (C.tensorHom (C.id X) (C.assocInv Y X Y))
            (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id Y) d.coev))
              (C.comp (C.tensorHom (C.id X) (C.runitInv Y)) h)))) =
      C.comp
        (C.comp (C.tensorHom (C.id X) (C.lunit Y))
          (C.comp (C.tensorHom (C.id X) (C.tensorHom d.ev (C.id Y)))
            (C.comp (C.tensorHom (C.id X) (C.assocInv Y X Y))
              (C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id Y) d.coev))
                (C.tensorHom (C.id X) (C.runitInv Y))))))
        h := by
    simp only [C.comp_assoc]
  rw [hgrp, hinner, C.id_comp]

private theorem c_leftSnake_smul_left {X Y : C.Obj} (a : K)
    (ev : C.Hom (C.tensorObj Y X) C.one) (coev : C.Hom C.one (C.tensorObj X Y)) :
    leftSnake C (C.smul a ev) coev = C.smul a (leftSnake C ev coev) := by
  unfold leftSnake
  simp only [C.tensor_smul_left, C.comp_smul_left, C.comp_smul_right]

private theorem c_leftSnake_smul_right {X Y : C.Obj} (a : K)
    (ev : C.Hom (C.tensorObj Y X) C.one) (coev : C.Hom C.one (C.tensorObj X Y)) :
    leftSnake C ev (C.smul a coev) = C.smul a (leftSnake C ev coev) := by
  unfold leftSnake
  simp only [C.tensor_smul_right, C.comp_smul_left, C.comp_smul_right]

private theorem c_rightSnake_smul_left {X Y : C.Obj} (a : K)
    (ev : C.Hom (C.tensorObj Y X) C.one) (coev : C.Hom C.one (C.tensorObj X Y)) :
    rightSnake C (C.smul a ev) coev = C.smul a (rightSnake C ev coev) := by
  unfold rightSnake
  simp only [C.tensor_smul_right, C.comp_smul_left, C.comp_smul_right]

private theorem c_rightSnake_smul_right {X Y : C.Obj} (a : K)
    (ev : C.Hom (C.tensorObj Y X) C.one) (coev : C.Hom C.one (C.tensorObj X Y)) :
    rightSnake C ev (C.smul a coev) = C.smul a (rightSnake C ev coev) := by
  unfold rightSnake
  simp only [C.tensor_smul_left, C.comp_smul_left, C.comp_smul_right]

/-- Transport of `LeftDual C X Y` along an isomorphism `φ : Iso C X Y` to `LeftDual C X X`. -/
private def c_leftDual_self_of_iso {X Y : C.Obj} (d : LeftDual C X Y) (φ : Iso C X Y) :
    LeftDual C X X where
  ev := C.comp d.ev (C.tensorHom φ.hom (C.id X))
  coev := C.comp (C.tensorHom (C.id X) φ.inv) d.coev
  snake_left := by
    unfold leftSnake
    have h1 : C.comp (C.tensorHom (C.id X) (C.comp (C.tensorHom (C.id X) φ.inv) d.coev))
        (C.runitInv X) =
        C.comp (C.tensorHom (C.id X) (C.tensorHom (C.id X) φ.inv))
          (C.comp (C.tensorHom (C.id X) d.coev) (C.runitInv X)) := by
      rw [C.comp_assoc, ← C.tensor_comp, C.id_comp]
    rw [h1, C.comp_assoc (C.assocInv X X X) (C.tensorHom (C.id X) (C.tensorHom (C.id X) φ.inv)),
        c_assocInv_nat C (C.id X) (C.id X) φ.inv]
    have h2 : C.tensorHom (C.comp d.ev (C.tensorHom φ.hom (C.id X))) (C.id X) =
        C.comp (C.tensorHom d.ev (C.id X)) (C.tensorHom (C.tensorHom φ.hom (C.id X)) (C.id X)) := by
      rw [← C.tensor_comp, C.comp_id]
    rw [h2, ← C.comp_assoc (C.tensorHom d.ev (C.id X)),
        ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) (C.id X)) φ.inv),
        C.comp_assoc (C.tensorHom (C.tensorHom φ.hom (C.id X)) (C.id X))
          (C.tensorHom (C.tensorHom (C.id X) (C.id X)) φ.inv),
        ← C.tensor_comp, ← C.tensor_comp, C.comp_id, C.comp_id, C.id_comp]
    have h3 : C.tensorHom (C.tensorHom φ.hom (C.id X)) φ.inv =
        C.comp (C.tensorHom (C.id (C.tensorObj Y X)) φ.inv)
          (C.tensorHom (C.tensorHom φ.hom (C.id X)) (C.id Y)) := by
      rw [← C.tensor_comp, C.id_comp, C.comp_id]
    rw [h3, ← C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y X)) φ.inv),
        C.comp_assoc (C.tensorHom d.ev (C.id X)) (C.tensorHom (C.id (C.tensorObj Y X)) φ.inv),
        ← C.tensor_comp, C.comp_id, C.id_comp]
    have h4 : C.tensorHom d.ev φ.inv =
        C.comp (C.tensorHom (C.id C.one) φ.inv) (C.tensorHom d.ev (C.id Y)) := by
      rw [← C.tensor_comp, C.id_comp, C.comp_id]
    rw [h4, C.comp_assoc (C.lunit X), C.comp_assoc (C.lunit X), C.lunit_nat φ.inv]
    simp only [← C.comp_assoc]
    rw [
        C.comp_assoc (C.tensorHom (C.tensorHom φ.hom (C.id X)) (C.id Y)) (C.assocInv X X Y),
        ← c_assocInv_nat C φ.hom (C.id X) (C.id Y),
        ← C.comp_assoc (C.assocInv Y X Y), C.tensor_id,
        C.comp_assoc (C.tensorHom φ.hom (C.id (C.tensorObj X Y))),
        ← C.tensor_comp, C.comp_id, C.id_comp]
    have h5 : C.tensorHom φ.hom d.coev =
        C.comp (C.tensorHom (C.id Y) d.coev) (C.tensorHom φ.hom (C.id C.one)) := by
      rw [← C.tensor_comp, C.id_comp, C.comp_id]
    rw [h5, ← C.comp_assoc (C.tensorHom (C.id Y) d.coev),
        ← c_runitInv_nat C φ.hom,
        C.comp_assoc (C.tensorHom (C.id Y) d.coev) (C.runitInv Y),
        C.comp_assoc (C.assocInv Y X Y),
        C.comp_assoc (C.tensorHom d.ev (C.id Y)),
        C.comp_assoc (C.lunit Y)]
    have hls : leftSnake C d.ev d.coev = C.id Y := d.snake_left
    unfold leftSnake at hls
    rw [hls, C.id_comp, φ.inv_hom]
  snake_right := by
    unfold rightSnake
    have h1 : C.tensorHom (C.id X) (C.comp d.ev (C.tensorHom φ.hom (C.id X))) =
        C.comp (C.tensorHom (C.id X) d.ev) (C.tensorHom (C.id X) (C.tensorHom φ.hom (C.id X))) := by
      rw [← C.tensor_comp, C.id_comp]
    have h2 : C.tensorHom (C.comp (C.tensorHom (C.id X) φ.inv) d.coev) (C.id X) =
        C.comp (C.tensorHom (C.tensorHom (C.id X) φ.inv) (C.id X)) (C.tensorHom d.coev (C.id X)) := by
      rw [← C.tensor_comp, C.comp_id]
    rw [h1, h2, ← C.comp_assoc (C.tensorHom (C.id X) d.ev),
        ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) φ.inv) (C.id X)),
        C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom φ.hom (C.id X))) (C.assoc X X X),
        ← C.assoc_nat (C.id X) φ.hom (C.id X),
        ← C.comp_assoc (C.assoc X Y X),
        C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) φ.hom) (C.id X))
          (C.tensorHom (C.tensorHom (C.id X) φ.inv) (C.id X)),
        ← C.tensor_comp, ← C.tensor_comp, C.comp_id, φ.hom_inv, C.tensor_id, C.tensor_id,
        C.id_comp]
    exact d.snake_right

/-- Part 1: Given `d : LeftDual C X X`, the loop scalar `a` of `d.ev ∘ d.coev`
is the unique `IsSnakeInvariant C X a`, gives `IsMugerSqDim C X (a * a)`, and
is preserved by every strong `K`-linear monoidal functor. -/
private theorem part1_core (X : C.Obj) (h1 : IsSimple C C.one) (hX : IsSimple C X)
    (d : LeftDual C X X) :
    ∃ a : K,
      IsSnakeInvariant C X a ∧
      (∀ a' : K, IsSnakeInvariant C X a' → a' = a) ∧
      IsMugerSqDim C X (F.mul a a) ∧
      (∀ (D : KLinMonoidalCat.{u, v} F) (G : KLinMonoidalFunctor C D),
        IsSimple D D.one → IsSimple D (G.mapObj X) →
        IsSnakeInvariant D (G.mapObj X) a) := by
  obtain ⟨a, ha⟩ := h1.2 (C.comp d.ev d.coev)
  have hinv : IsSnakeInvariant C X a := by
    intro ev coev hev hcoev
    obtain ⟨c₁, hc₁⟩ := hX.2 (leftSnake C ev d.coev)
    obtain ⟨c₂, hc₂⟩ := hX.2 (rightSnake C d.ev coev)
    have hev_eq : ev = C.smul c₁ d.ev := by
      have h := c_ev_eq_of_leftDual C d ev
      rw [hc₁, C.tensor_smul_left, C.tensor_id, C.comp_smul_right, C.comp_id] at h
      exact h.symm
    have hcoev_eq : coev = C.smul c₂ d.coev := by
      have h := c_coev_eq_of_leftDual C d coev
      rw [hc₂, C.tensor_smul_left, C.tensor_id, C.comp_smul_left, C.id_comp] at h
      exact h.symm
    have hc₁_ne : c₁ ≠ F.zero := c_smul_ne_zero_left C (hev_eq ▸ hev)
    have hc₂_ne : c₂ ≠ F.zero := c_smul_ne_zero_left C (hcoev_eq ▸ hcoev)
    refine ⟨F.mul c₁ c₂, f_mul_ne_zero F hc₁_ne hc₂_ne, ?_, ?_, ?_⟩
    · rw [hev_eq, hcoev_eq, c_leftSnake_smul_left, c_leftSnake_smul_right,
          d.snake_left, ← C.mul_smul]
    · rw [hev_eq, hcoev_eq, c_rightSnake_smul_left, c_rightSnake_smul_right,
          d.snake_right, ← C.mul_smul]
    · rw [hev_eq, hcoev_eq, C.comp_smul_left, C.comp_smul_right, ha,
          ← C.mul_smul, ← C.mul_smul, F.mul_comm (F.mul c₁ c₂) a]
  have huniq : ∀ a' : K, IsSnakeInvariant C X a' → a' = a := by
    intro a' ha'
    have hdev_ne : d.ev ≠ C.hzero (C.tensorObj X X) C.one := by
      intro h0
      have hls := d.snake_left
      unfold leftSnake at hls
      rw [h0, c_tensor_zero_left, c_comp_zero_left, c_comp_zero_right] at hls
      exact hX.1 hls.symm
    have hdcoev_ne : d.coev ≠ C.hzero C.one (C.tensorObj X X) := by
      intro h0
      have hls := d.snake_left
      unfold leftSnake at hls
      rw [h0, c_tensor_zero_right, c_comp_zero_left, c_comp_zero_right, c_comp_zero_right,
          c_comp_zero_right] at hls
      exact hX.1 hls.symm
    obtain ⟨s, _, hsL, _, hloop⟩ := ha' d.ev d.coev hdev_ne hdcoev_ne
    rw [d.snake_left] at hsL
    have hs1 : s = F.one := by
      apply c_smul_inj C hX.1
      rw [C.one_smul]
      exact hsL.symm
    rw [hs1, f_mul_one, ha] at hloop
    exact (c_smul_inj C h1.1 hloop).symm
  have hmuger : IsMugerSqDim C X (F.mul a a) := by
    intro Y Z dL dR ψ
    let hdualZ : LeftDual C X Z := by
      refine {
        ev := C.comp dL.ev (C.tensorHom ψ.inv (C.id X))
        coev := C.comp (C.tensorHom (C.id X) ψ.hom) dL.coev
        snake_left := ?_
        snake_right := ?_ }
      · unfold leftSnake
        have h1' : C.comp (C.tensorHom (C.id Z) (C.comp (C.tensorHom (C.id X) ψ.hom) dL.coev))
            (C.runitInv Z) =
            C.comp (C.tensorHom (C.id Z) (C.tensorHom (C.id X) ψ.hom))
              (C.comp (C.tensorHom (C.id Z) dL.coev) (C.runitInv Z)) := by
          rw [C.comp_assoc, ← C.tensor_comp, C.id_comp]
        rw [h1', C.comp_assoc (C.assocInv Z X Z) (C.tensorHom (C.id Z) (C.tensorHom (C.id X) ψ.hom)),
            c_assocInv_nat C (C.id Z) (C.id X) ψ.hom]
        have h2 : C.tensorHom (C.comp dL.ev (C.tensorHom ψ.inv (C.id X))) (C.id Z) =
            C.comp (C.tensorHom dL.ev (C.id Z)) (C.tensorHom (C.tensorHom ψ.inv (C.id X)) (C.id Z)) := by
          rw [← C.tensor_comp, C.comp_id]
        rw [h2, ← C.comp_assoc (C.tensorHom dL.ev (C.id Z)),
            ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id Z) (C.id X)) ψ.hom),
            C.comp_assoc (C.tensorHom (C.tensorHom ψ.inv (C.id X)) (C.id Z))
              (C.tensorHom (C.tensorHom (C.id Z) (C.id X)) ψ.hom),
            ← C.tensor_comp, ← C.tensor_comp, C.comp_id, C.comp_id, C.id_comp]
        have h3 : C.tensorHom (C.tensorHom ψ.inv (C.id X)) ψ.hom =
            C.comp (C.tensorHom (C.id (C.tensorObj Y X)) ψ.hom)
              (C.tensorHom (C.tensorHom ψ.inv (C.id X)) (C.id Y)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [h3, ← C.comp_assoc (C.tensorHom (C.id (C.tensorObj Y X)) ψ.hom),
            C.comp_assoc (C.tensorHom dL.ev (C.id Z)) (C.tensorHom (C.id (C.tensorObj Y X)) ψ.hom),
            ← C.tensor_comp, C.comp_id, C.id_comp]
        have h4 : C.tensorHom dL.ev ψ.hom =
            C.comp (C.tensorHom (C.id C.one) ψ.hom) (C.tensorHom dL.ev (C.id Y)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [h4, C.comp_assoc (C.lunit Z), C.comp_assoc (C.lunit Z), C.lunit_nat ψ.hom]
        simp only [← C.comp_assoc]
        rw [
            C.comp_assoc (C.tensorHom (C.tensorHom ψ.inv (C.id X)) (C.id Y)) (C.assocInv Z X Y),
            ← c_assocInv_nat C ψ.inv (C.id X) (C.id Y),
            ← C.comp_assoc (C.assocInv Y X Y), C.tensor_id,
            C.comp_assoc (C.tensorHom ψ.inv (C.id (C.tensorObj X Y))),
            ← C.tensor_comp, C.comp_id, C.id_comp]
        have h5 : C.tensorHom ψ.inv dL.coev =
            C.comp (C.tensorHom (C.id Y) dL.coev) (C.tensorHom ψ.inv (C.id C.one)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [h5, ← C.comp_assoc (C.tensorHom (C.id Y) dL.coev),
            ← c_runitInv_nat C ψ.inv,
            C.comp_assoc (C.tensorHom (C.id Y) dL.coev) (C.runitInv Y),
            C.comp_assoc (C.assocInv Y X Y),
            C.comp_assoc (C.tensorHom dL.ev (C.id Y)),
            C.comp_assoc (C.lunit Y)]
        have hls : leftSnake C dL.ev dL.coev = C.id Y := dL.snake_left
        unfold leftSnake at hls
        rw [hls, C.id_comp, ψ.hom_inv]
      · unfold rightSnake
        have h1' : C.tensorHom (C.id X) (C.comp dL.ev (C.tensorHom ψ.inv (C.id X))) =
            C.comp (C.tensorHom (C.id X) dL.ev) (C.tensorHom (C.id X) (C.tensorHom ψ.inv (C.id X))) := by
          rw [← C.tensor_comp, C.id_comp]
        have h2 : C.tensorHom (C.comp (C.tensorHom (C.id X) ψ.hom) dL.coev) (C.id X) =
            C.comp (C.tensorHom (C.tensorHom (C.id X) ψ.hom) (C.id X)) (C.tensorHom dL.coev (C.id X)) := by
          rw [← C.tensor_comp, C.comp_id]
        rw [h1', h2, ← C.comp_assoc (C.tensorHom (C.id X) dL.ev),
            ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) ψ.hom) (C.id X)),
            C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom ψ.inv (C.id X))) (C.assoc X Z X),
            ← C.assoc_nat (C.id X) ψ.inv (C.id X),
            ← C.comp_assoc (C.assoc X Y X),
            C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) ψ.inv) (C.id X))
              (C.tensorHom (C.tensorHom (C.id X) ψ.hom) (C.id X)),
            ← C.tensor_comp, ← C.tensor_comp, C.comp_id, ψ.inv_hom, C.tensor_id, C.tensor_id,
            C.id_comp]
        exact dL.snake_right
    let γ : C.Hom X Z :=
      C.comp (C.lunit Z)
        (C.comp (C.tensorHom d.ev (C.id Z))
          (C.comp (C.assocInv X X Z)
            (C.comp (C.tensorHom (C.id X) hdualZ.coev) (C.runitInv X))))
    let γInv : C.Hom Z X :=
      C.comp (C.lunit X)
        (C.comp (C.tensorHom hdualZ.ev (C.id X))
          (C.comp (C.assocInv Z X X)
            (C.comp (C.tensorHom (C.id Z) d.coev) (C.runitInv Z))))
    have hγ_ev : C.comp hdualZ.ev (C.tensorHom γ (C.id X)) = d.ev := by
      have h := c_ev_snake_eval C hdualZ d.ev (C.id X)
      rw [C.tensor_id, C.id_comp, C.tensor_id, C.comp_id] at h
      exact h
    have hγInv_ev : C.comp d.ev (C.tensorHom γInv (C.id X)) = hdualZ.ev := by
      have h := c_ev_snake_eval C d hdualZ.ev (C.id X)
      rw [C.tensor_id, C.id_comp, C.tensor_id, C.comp_id] at h
      exact h
    have hγ_hom_inv : C.comp γ γInv = C.id Z := by
      have heq : C.comp hdualZ.ev (C.tensorHom (C.comp γ γInv) (C.id X)) = hdualZ.ev := by
        rw [← C.comp_id (C.id X), C.tensor_comp, C.comp_assoc, hγ_ev, hγInv_ev]
      have hls : ∀ f : C.Hom Z Z,
          leftSnake C (C.comp hdualZ.ev (C.tensorHom f (C.id X))) hdualZ.coev = f := by
        intro f
        unfold leftSnake
        have hs : C.tensorHom (C.comp hdualZ.ev (C.tensorHom f (C.id X))) (C.id Z) =
            C.comp (C.tensorHom hdualZ.ev (C.id Z)) (C.tensorHom (C.tensorHom f (C.id X)) (C.id Z)) := by
          rw [← C.tensor_comp, C.comp_id]
        rw [hs, ← C.comp_assoc (C.tensorHom hdualZ.ev (C.id Z)),
            C.comp_assoc (C.tensorHom (C.tensorHom f (C.id X)) (C.id Z)) (C.assocInv Z X Z),
            ← c_assocInv_nat C f (C.id X) (C.id Z),
            ← C.comp_assoc (C.assocInv Z X Z), C.tensor_id,
            C.comp_assoc (C.tensorHom f (C.id (C.tensorObj X Z))),
            ← C.tensor_comp, C.comp_id, C.id_comp]
        have hs2 : C.tensorHom f hdualZ.coev =
            C.comp (C.tensorHom (C.id Z) hdualZ.coev) (C.tensorHom f (C.id C.one)) := by
          rw [← C.tensor_comp, C.id_comp, C.comp_id]
        rw [hs2, ← C.comp_assoc (C.tensorHom (C.id Z) hdualZ.coev), ← c_runitInv_nat C f,
            C.comp_assoc (C.tensorHom (C.id Z) hdualZ.coev) (C.runitInv Z),
            C.comp_assoc (C.assocInv Z X Z),
            C.comp_assoc (C.tensorHom hdualZ.ev (C.id Z)),
            C.comp_assoc (C.lunit Z)]
        have h0 := hdualZ.snake_left
        unfold leftSnake at h0
        rw [h0, C.id_comp]
      rw [← hls (C.comp γ γInv), heq, hdualZ.snake_left]
    have hγ_coev : C.comp (C.tensorHom (C.id X) γ) d.coev = hdualZ.coev := by
      have h := c_coev_eq_of_leftDual C hdualZ (C.comp (C.tensorHom (C.id X) γ) d.coev)
      have hrs : rightSnake C hdualZ.ev (C.comp (C.tensorHom (C.id X) γ) d.coev) = C.id X := by
        unfold rightSnake
        have hs : C.tensorHom (C.comp (C.tensorHom (C.id X) γ) d.coev) (C.id X) =
            C.comp (C.tensorHom (C.tensorHom (C.id X) γ) (C.id X)) (C.tensorHom d.coev (C.id X)) := by
          rw [← C.tensor_comp, C.comp_id]
        rw [hs, ← C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) γ) (C.id X)),
            C.comp_assoc (C.assoc X Z X) (C.tensorHom (C.tensorHom (C.id X) γ) (C.id X)),
            C.assoc_nat (C.id X) γ (C.id X),
            ← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom γ (C.id X))),
            C.comp_assoc (C.tensorHom (C.id X) hdualZ.ev),
            ← C.tensor_comp, C.comp_id, hγ_ev]
        exact d.snake_right
      rw [hrs, C.tensor_id, C.id_comp] at h
      exact h.symm
    have hevR_sc : ∃ c₁ : K, C.comp dR.ev (C.tensorHom (C.id X) γ) = C.smul c₁ d.ev := by
      obtain ⟨c₁, hc₁⟩ := hX.2 (leftSnake C (C.comp dR.ev (C.tensorHom (C.id X) γ)) d.coev)
      refine ⟨c₁, ?_⟩
      have h := c_ev_eq_of_leftDual C d (C.comp dR.ev (C.tensorHom (C.id X) γ))
      rw [hc₁, C.tensor_smul_left, C.tensor_id, C.comp_smul_right, C.comp_id] at h
      exact h.symm
    have hcoevR_sc : ∃ c₂ : K, C.comp (C.tensorHom γInv (C.id X)) dR.coev = C.smul c₂ d.coev := by
      obtain ⟨c₂, hc₂⟩ := hX.2 (rightSnake C d.ev (C.comp (C.tensorHom γInv (C.id X)) dR.coev))
      refine ⟨c₂, ?_⟩
      have h := c_coev_eq_of_leftDual C d (C.comp (C.tensorHom γInv (C.id X)) dR.coev)
      rw [hc₂, C.tensor_smul_left, C.tensor_id, C.comp_smul_left, C.id_comp] at h
      exact h.symm
    obtain ⟨c₁, hc₁⟩ := hevR_sc
    obtain ⟨c₂, hc₂⟩ := hcoevR_sc
    have hc12 : F.mul c₁ c₂ = F.one := by
      have hls_eq : leftSnake C (C.comp dR.ev (C.tensorHom (C.id X) γ))
          (C.comp (C.tensorHom γInv (C.id X)) dR.coev) = C.id X := by
        unfold leftSnake
        have hs1 : C.tensorHom (C.comp dR.ev (C.tensorHom (C.id X) γ)) (C.id X) =
            C.comp (C.tensorHom dR.ev (C.id X)) (C.tensorHom (C.tensorHom (C.id X) γ) (C.id X)) := by
          rw [← C.tensor_comp, C.comp_id]
        have hs2 : C.tensorHom (C.id X) (C.comp (C.tensorHom γInv (C.id X)) dR.coev) =
            C.comp (C.tensorHom (C.id X) (C.tensorHom γInv (C.id X))) (C.tensorHom (C.id X) dR.coev) := by
          rw [← C.tensor_comp, C.id_comp]
        rw [hs1, hs2, ← C.comp_assoc (C.tensorHom dR.ev (C.id X)),
            ← C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom γInv (C.id X))),
            C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) γ) (C.id X)) (C.assocInv X X X),
            ← c_assocInv_nat C (C.id X) γ (C.id X),
            ← C.comp_assoc (C.assocInv X Z X),
            C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom γ (C.id X)))
              (C.tensorHom (C.id X) (C.tensorHom γInv (C.id X))),
            ← C.tensor_comp, ← C.tensor_comp, C.comp_id, hγ_hom_inv, C.tensor_id, C.tensor_id,
            C.id_comp]
        exact dR.snake_left
      rw [hc₁, hc₂, c_leftSnake_smul_left, c_leftSnake_smul_right, d.snake_left,
          ← C.mul_smul] at hls_eq
      apply c_smul_inj C hX.1
      rw [C.one_smul]
      exact hls_eq
    have hf1 : C.comp dL.ev (C.comp (C.tensorHom ψ.inv (C.id X)) dR.coev) =
        C.smul (F.mul c₂ a) (C.id C.one) := by
      rw [C.comp_assoc]
      change C.comp hdualZ.ev dR.coev = _
      rw [← hγInv_ev, ← C.comp_assoc, hc₂, C.comp_smul_right, ha, ← C.mul_smul]
    have hf2 : C.comp dR.ev (C.comp (C.tensorHom (C.id X) ψ.hom) dL.coev) =
        C.smul (F.mul c₁ a) (C.id C.one) := by
      change C.comp dR.ev hdualZ.coev = _
      rw [← hγ_coev, C.comp_assoc, hc₁, C.comp_smul_left, ha, ← C.mul_smul]
    rw [hf1, hf2, C.comp_smul_left, C.comp_smul_right, C.comp_id, ← C.mul_smul]
    congr 1
    rw [F.mul_assoc, ← F.mul_assoc a c₁ a, F.mul_comm a c₁, F.mul_assoc c₁ a a,
        ← F.mul_assoc c₂ c₁ (F.mul a a), F.mul_comm c₂ c₁, hc12, F.one_mul]
  have hfunc : ∀ (D : KLinMonoidalCat.{u, v} F) (G : KLinMonoidalFunctor C D),
      IsSimple D D.one → IsSimple D (G.mapObj X) →
      IsSnakeInvariant D (G.mapObj X) a := by
    intro D G _ hDX
    have hmu_inv_nat : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂),
        D.comp (G.mu Y₁ Y₂).inv (G.mapHom (C.tensorHom f g)) =
        D.comp (D.tensorHom (G.mapHom f) (G.mapHom g)) (G.mu X₁ X₂).inv := by
      intro X₁ Y₁ X₂ Y₂ f g
      apply c_comp_cancel_left D (G.mu Y₁ Y₂).inv_hom
      rw [D.comp_assoc, (G.mu Y₁ Y₂).hom_inv, D.id_comp, D.comp_assoc, ← G.mu_nat,
          ← D.comp_assoc, (G.mu X₁ X₂).hom_inv, D.comp_id]
    have hmu_runitInv :
        D.comp (G.mu X C.one).inv (G.mapHom (C.runitInv X)) =
        D.comp (D.tensorHom (D.id (G.mapObj X)) G.eps.hom) (D.runitInv (G.mapObj X)) := by
      apply c_comp_cancel_right D (D.runit_inv_r (G.mapObj X))
      rw [← D.comp_assoc, ← D.comp_assoc, D.runit_inv_l, D.comp_id]
      apply c_comp_cancel_left D (G.mu X C.one).inv_hom
      rw [D.comp_assoc, (G.mu X C.one).hom_inv, D.id_comp, ← G.mu_runit X]
      rw [D.comp_assoc, D.comp_assoc, ← G.map_comp, C.runit_inv_l, G.map_id, D.id_comp]
    have hmu_lunitInv :
        D.comp (G.mu C.one X).inv (G.mapHom (C.lunitInv X)) =
        D.comp (D.tensorHom G.eps.hom (D.id (G.mapObj X))) (D.lunitInv (G.mapObj X)) := by
      apply c_comp_cancel_right D (D.lunit_inv_r (G.mapObj X))
      rw [← D.comp_assoc, ← D.comp_assoc, D.lunit_inv_l, D.comp_id]
      apply c_comp_cancel_left D (G.mu C.one X).inv_hom
      rw [D.comp_assoc, (G.mu C.one X).hom_inv, D.id_comp, ← G.mu_lunit X]
      rw [D.comp_assoc, D.comp_assoc, ← G.map_comp, C.lunit_inv_l, G.map_id, D.id_comp]
    have hmu_assocInv :
        D.comp (D.tensorHom (G.mu X X).inv (D.id (G.mapObj X)))
          (D.comp (G.mu (C.tensorObj X X) X).inv (G.mapHom (C.assocInv X X X))) =
        D.comp (D.assocInv (G.mapObj X) (G.mapObj X) (G.mapObj X))
          (D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).inv) (G.mu X (C.tensorObj X X)).inv) := by
      apply c_comp_cancel_left D (f := D.assoc (G.mapObj X) (G.mapObj X) (G.mapObj X))
        (fInv := D.assocInv (G.mapObj X) (G.mapObj X) (G.mapObj X))
        (D.assoc_inv_l (G.mapObj X) (G.mapObj X) (G.mapObj X))
      rw [D.comp_assoc (D.assoc (G.mapObj X) (G.mapObj X) (G.mapObj X))
            (D.assocInv (G.mapObj X) (G.mapObj X) (G.mapObj X)),
          D.assoc_inv_r, D.id_comp]
      apply c_comp_cancel_left D (f := D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom)
        (fInv := D.tensorHom (D.id (G.mapObj X)) (G.mu X X).inv)
        (by rw [← D.tensor_comp, D.comp_id, (G.mu X X).inv_hom, D.tensor_id])
      rw [D.comp_assoc (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom)
            (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).inv),
          ← D.tensor_comp, D.comp_id, (G.mu X X).hom_inv, D.tensor_id, D.id_comp]
      apply c_comp_cancel_left D (G.mu X (C.tensorObj X X)).inv_hom
      rw [(G.mu X (C.tensorObj X X)).hom_inv]
      have hma : D.comp (G.mu X (C.tensorObj X X)).hom
          (D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom)
            (D.assoc (G.mapObj X) (G.mapObj X) (G.mapObj X))) =
          D.comp (G.mapHom (C.assoc X X X))
            (D.comp (G.mu (C.tensorObj X X) X).hom (D.tensorHom (G.mu X X).hom (D.id (G.mapObj X)))) :=
        (G.mu_assoc X X X).symm
      have hreg :
          D.comp (G.mu X (C.tensorObj X X)).hom
            (D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom)
              (D.comp (D.assoc (G.mapObj X) (G.mapObj X) (G.mapObj X))
                (D.comp (D.tensorHom (G.mu X X).inv (D.id (G.mapObj X)))
                  (D.comp (G.mu (C.tensorObj X X) X).inv (G.mapHom (C.assocInv X X X)))))) =
          D.comp
            (D.comp (G.mu X (C.tensorObj X X)).hom
              (D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom)
                (D.assoc (G.mapObj X) (G.mapObj X) (G.mapObj X))))
            (D.comp (D.tensorHom (G.mu X X).inv (D.id (G.mapObj X)))
              (D.comp (G.mu (C.tensorObj X X) X).inv (G.mapHom (C.assocInv X X X)))) := by
        simp only [D.comp_assoc]
      rw [hreg, hma]
      rw [← D.comp_assoc (G.mapHom (C.assoc X X X)),
          ← D.comp_assoc (G.mu (C.tensorObj X X) X).hom,
          D.comp_assoc (D.tensorHom (G.mu X X).hom (D.id (G.mapObj X))),
          ← D.tensor_comp, (G.mu X X).hom_inv, D.comp_id, D.tensor_id, D.id_comp,
          D.comp_assoc (G.mu (C.tensorObj X X) X).hom, (G.mu (C.tensorObj X X) X).hom_inv,
          D.id_comp, ← G.map_comp, C.assoc_inv_r, G.map_id]
    let dG : LeftDual D (G.mapObj X) (G.mapObj X) := {
      ev := D.comp G.eps.inv (D.comp (G.mapHom d.ev) (G.mu X X).hom)
      coev := D.comp (G.mu X X).inv (D.comp (G.mapHom d.coev) G.eps.hom)
      snake_left := by
        unfold leftSnake
        rw [← G.mu_lunit X]
        have h1' : D.comp (D.tensorHom G.eps.hom (D.id (G.mapObj X)))
            (D.tensorHom (D.comp G.eps.inv (D.comp (G.mapHom d.ev) (G.mu X X).hom)) (D.id (G.mapObj X))) =
            D.comp (D.tensorHom (G.mapHom d.ev) (D.id (G.mapObj X)))
              (D.tensorHom (G.mu X X).hom (D.id (G.mapObj X))) := by
          simp only [← D.tensor_comp, D.comp_id, D.comp_assoc, G.eps.hom_inv, D.id_comp]
        rw [← D.comp_assoc (G.mapHom (C.lunit X)),
            ← D.comp_assoc (G.mu C.one X).hom,
            D.comp_assoc (D.tensorHom G.eps.hom (D.id (G.mapObj X))), h1']
        rw [← D.comp_assoc (D.tensorHom (G.mapHom d.ev) (D.id (G.mapObj X))),
            D.comp_assoc (G.mu C.one X).hom (D.tensorHom (G.mapHom d.ev) (D.id (G.mapObj X))),
            ← G.map_id X, ← G.mu_nat d.ev (C.id X), G.map_id X]
        have h2 : D.comp (D.tensorHom (D.id (G.mapObj X))
              (D.comp (G.mu X X).inv (D.comp (G.mapHom d.coev) G.eps.hom)))
            (D.runitInv (G.mapObj X)) =
            D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).inv)
              (D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mapHom d.coev))
                (D.comp (D.tensorHom (D.id (G.mapObj X)) G.eps.hom) (D.runitInv (G.mapObj X)))) := by
          simp only [← D.tensor_comp, D.comp_id, D.comp_assoc]
        rw [h2, ← hmu_runitInv,
            D.comp_assoc (D.tensorHom (D.id (G.mapObj X)) (G.mapHom d.coev)) (G.mu X C.one).inv,
            ← G.map_id X, ← hmu_inv_nat (C.id X) d.coev, G.map_id X]
        rw [← D.comp_assoc (G.mu X (C.tensorObj X X)).inv,
            D.comp_assoc (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).inv) (G.mu X (C.tensorObj X X)).inv,
            D.comp_assoc (D.assocInv (G.mapObj X) (G.mapObj X) (G.mapObj X))
              (D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).inv) (G.mu X (C.tensorObj X X)).inv),
            ← hmu_assocInv]
        simp only [← D.comp_assoc]
        rw [D.comp_assoc (D.tensorHom (G.mu X X).hom (D.id (G.mapObj X))),
            ← D.tensor_comp, (G.mu X X).hom_inv, D.comp_id, D.tensor_id, D.id_comp,
            D.comp_assoc (G.mu (C.tensorObj X X) X).hom, (G.mu (C.tensorObj X X) X).hom_inv,
            D.id_comp]
        rw [← G.map_comp, ← G.map_comp, ← G.map_comp, ← G.map_comp]
        have hls := d.snake_left
        unfold leftSnake at hls
        rw [hls, G.map_id]
      snake_right := by
        unfold rightSnake
        rw [← G.mu_runit X]
        have h1' : D.comp (D.tensorHom (D.id (G.mapObj X)) G.eps.hom)
            (D.tensorHom (D.id (G.mapObj X)) (D.comp G.eps.inv (D.comp (G.mapHom d.ev) (G.mu X X).hom))) =
            D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mapHom d.ev))
              (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom) := by
          simp only [← D.tensor_comp, D.comp_id, D.comp_assoc, G.eps.hom_inv, D.id_comp]
        rw [← D.comp_assoc (G.mapHom (C.runit X)),
            ← D.comp_assoc (G.mu X C.one).hom,
            D.comp_assoc (D.tensorHom (D.id (G.mapObj X)) G.eps.hom), h1']
        rw [← D.comp_assoc (D.tensorHom (D.id (G.mapObj X)) (G.mapHom d.ev)),
            D.comp_assoc (G.mu X C.one).hom (D.tensorHom (D.id (G.mapObj X)) (G.mapHom d.ev)),
            ← G.map_id X, ← G.mu_nat (C.id X) d.ev, G.map_id X]
        have h2 : D.comp (D.tensorHom (D.comp (G.mu X X).inv (D.comp (G.mapHom d.coev) G.eps.hom))
              (D.id (G.mapObj X))) (D.lunitInv (G.mapObj X)) =
            D.comp (D.tensorHom (G.mu X X).inv (D.id (G.mapObj X)))
              (D.comp (D.tensorHom (G.mapHom d.coev) (D.id (G.mapObj X)))
                (D.comp (D.tensorHom G.eps.hom (D.id (G.mapObj X))) (D.lunitInv (G.mapObj X)))) := by
          simp only [← D.tensor_comp, D.comp_id, D.comp_assoc]
        rw [h2, ← hmu_lunitInv,
            D.comp_assoc (D.tensorHom (G.mapHom d.coev) (D.id (G.mapObj X))) (G.mu C.one X).inv,
            ← G.map_id X, ← hmu_inv_nat d.coev (C.id X), G.map_id X]
        have hma : D.comp (G.mu X (C.tensorObj X X)).hom
            (D.comp (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom)
              (D.assoc (G.mapObj X) (G.mapObj X) (G.mapObj X))) =
            D.comp (G.mapHom (C.assoc X X X))
              (D.comp (G.mu (C.tensorObj X X) X).hom (D.tensorHom (G.mu X X).hom (D.id (G.mapObj X)))) :=
          (G.mu_assoc X X X).symm
        rw [← D.comp_assoc (G.mapHom (C.tensorHom (C.id X) d.ev)),
            D.comp_assoc (G.mu X (C.tensorObj X X)).hom,
            ← D.comp_assoc (G.mu X (C.tensorObj X X)).hom,
            D.comp_assoc (D.tensorHom (D.id (G.mapObj X)) (G.mu X X).hom),
            D.comp_assoc (G.mu X (C.tensorObj X X)).hom,
            hma]
        simp only [← D.comp_assoc]
        rw [D.comp_assoc (D.tensorHom (G.mu X X).hom (D.id (G.mapObj X))),
            ← D.tensor_comp, (G.mu X X).hom_inv, D.comp_id, D.tensor_id, D.id_comp,
            D.comp_assoc (G.mu (C.tensorObj X X) X).hom, (G.mu (C.tensorObj X X) X).hom_inv,
            D.id_comp]
        rw [← G.map_comp, ← G.map_comp, ← G.map_comp, ← G.map_comp]
        have hrs := d.snake_right
        unfold rightSnake at hrs
        rw [hrs, G.map_id] }
    have hloopG : D.comp dG.ev dG.coev = D.smul a (D.id D.one) := by
      show D.comp (D.comp G.eps.inv (D.comp (G.mapHom d.ev) (G.mu X X).hom))
        (D.comp (G.mu X X).inv (D.comp (G.mapHom d.coev) G.eps.hom)) = _
      rw [← D.comp_assoc G.eps.inv, ← D.comp_assoc (G.mapHom d.ev),
          D.comp_assoc (G.mu X X).hom, (G.mu X X).hom_inv, D.id_comp,
          D.comp_assoc (G.mapHom d.ev), ← G.map_comp, ha, G.map_smul, G.map_id,
          D.comp_smul_left, D.id_comp, D.comp_smul_right, G.eps.inv_hom]
    intro ev coev hev hcoev
    obtain ⟨c₁, hc₁⟩ := hDX.2 (leftSnake D ev dG.coev)
    obtain ⟨c₂, hc₂⟩ := hDX.2 (rightSnake D dG.ev coev)
    have hev_eq : ev = D.smul c₁ dG.ev := by
      have h := c_ev_eq_of_leftDual D dG ev
      rw [hc₁, D.tensor_smul_left, D.tensor_id, D.comp_smul_right, D.comp_id] at h
      exact h.symm
    have hcoev_eq : coev = D.smul c₂ dG.coev := by
      have h := c_coev_eq_of_leftDual D dG coev
      rw [hc₂, D.tensor_smul_left, D.tensor_id, D.comp_smul_left, D.id_comp] at h
      exact h.symm
    have hc₁_ne : c₁ ≠ F.zero := c_smul_ne_zero_left D (hev_eq ▸ hev)
    have hc₂_ne : c₂ ≠ F.zero := c_smul_ne_zero_left D (hcoev_eq ▸ hcoev)
    refine ⟨F.mul c₁ c₂, f_mul_ne_zero F hc₁_ne hc₂_ne, ?_, ?_, ?_⟩
    · rw [hev_eq, hcoev_eq, c_leftSnake_smul_left, c_leftSnake_smul_right,
          dG.snake_left, ← D.mul_smul]
    · rw [hev_eq, hcoev_eq, c_rightSnake_smul_left, c_rightSnake_smul_right,
          dG.snake_right, ← D.mul_smul]
    · rw [hev_eq, hcoev_eq, D.comp_smul_left, D.comp_smul_right, hloopG,
          ← D.mul_smul, ← D.mul_smul, F.mul_comm (F.mul c₁ c₂) a]
  exact ⟨a, hinv, huniq, hmuger, hfunc⟩

/-- Part 2: Exact pivotal / Frobenius-Schur factorization and sign laws. -/
private theorem part2_core {K : Type u} (F : OrderedFieldData K)
    (C : KLinMonoidalCat.{u, v} F.toFieldData) {X Y Z : C.Obj}
    (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
    (φ₀ : Iso C X Y) (j : Iso C X Z)
    (h1 : IsSimple C C.one) (hX : IsSimple C X) :
    ∃ a ν dL dR : K,
      ν ≠ F.zero ∧
      IsSnakeInvariant C X a ∧
      IsFS2 C d₁ d₂ j ν ∧
      IsLeftPivDim C d₁ d₂ j dL ∧
      IsRightPivDim C d₁ d₂ j dR ∧
      dL = F.mul ν a ∧
      dR = F.mul (F.inv ν) a ∧
      F.mul dL dR = F.mul a a ∧
      (a ≠ F.zero → (dL = dR ↔ F.mul ν ν = F.one)) ∧
      (F.lt F.zero dL → F.mul ν ν = F.one → IsSignOf F ν a) ∧
      (∀ s : K, IsSignOf F s a → F.mul ν ν = F.one →
        IsSignOf F (F.mul ν s) dL) := by
  let dX : LeftDual C X X := c_leftDual_self_of_iso C d₁ φ₀
  obtain ⟨a, ha_inv, _, _, _⟩ := part1_core C X h1 hX dX
  have ha_loop : C.comp dX.ev dX.coev = C.smul a (C.id C.one) := by
    have hdev_ne : dX.ev ≠ C.hzero (C.tensorObj X X) C.one := by
      intro h0
      have hls := dX.snake_left
      unfold leftSnake at hls
      rw [h0, c_tensor_zero_left, c_comp_zero_left, c_comp_zero_right] at hls
      exact hX.1 hls.symm
    have hdcoev_ne : dX.coev ≠ C.hzero C.one (C.tensorObj X X) := by
      intro h0
      have hls := dX.snake_left
      unfold leftSnake at hls
      rw [h0, c_tensor_zero_right, c_comp_zero_left, c_comp_zero_right, c_comp_zero_right,
          c_comp_zero_right] at hls
      exact hX.1 hls.symm
    obtain ⟨s, _, hsL, _, hloop⟩ := ha_inv dX.ev dX.coev hdev_ne hdcoev_ne
    rw [dX.snake_left] at hsL
    have hs1 : s = F.one := by
      apply c_smul_inj C hX.1
      rw [C.one_smul]
      exact hsL.symm
    rw [hs1, f_mul_one] at hloop
    exact hloop
  obtain ⟨ν, hν0⟩ := hX.2 (C.comp φ₀.inv (C.comp (dualHom C d₁ d₂ φ₀.hom) j.hom))
  have hd2_ev : d₂.ev = C.comp d₁.ev (C.tensorHom (dualHom C d₁ d₂ φ₀.hom) φ₀.inv) := by
    have h := c_dualHom_ev C d₁ d₂ φ₀.hom
    have h1' := congrArg (fun k => C.comp k (C.tensorHom (C.id Z) φ₀.inv)) h
    rw [← C.comp_assoc, ← C.tensor_comp, C.comp_id, C.id_comp,
        ← C.comp_assoc, ← C.tensor_comp, C.comp_id, φ₀.hom_inv, C.tensor_id, C.comp_id] at h1'
    exact h1'.symm
  have hdual_j : C.comp (dualHom C d₁ d₂ φ₀.hom) j.hom = C.smul ν φ₀.hom := by
    have h := congrArg (C.comp φ₀.hom) hν0
    rw [C.comp_assoc, φ₀.hom_inv, C.id_comp, C.comp_smul_right, C.comp_id] at h
    exact h
  have hν_ne : ν ≠ F.zero := by
    intro h0
    rw [h0, c_zero_smul] at hdual_j
    have hzero_ev : C.comp d₂.ev (C.tensorHom j.hom (C.id Y)) = C.hzero (C.tensorObj X Y) C.one := by
      rw [hd2_ev, ← C.comp_assoc, ← C.tensor_comp, hdual_j, c_tensor_zero_left, c_comp_zero_right]
    have hzero_d2 : d₂.ev = C.hzero (C.tensorObj Z Y) C.one := by
      have h := congrArg (fun k => C.comp k (C.tensorHom j.inv (C.id Y))) hzero_ev
      rw [← C.comp_assoc, ← C.tensor_comp, j.hom_inv, C.comp_id, C.tensor_id, C.comp_id,
          c_comp_zero_left] at h
      exact h
    have hrs := d₂.snake_right
    unfold rightSnake at hrs
    rw [hzero_d2, c_tensor_zero_right, c_comp_zero_left, c_comp_zero_right] at hrs
    have hX0 : C.id X = C.hzero X X := by
      rw [← φ₀.inv_hom, ← C.comp_id φ₀.inv, ← hrs, c_comp_zero_right, c_comp_zero_left]
    exact hX.1 hX0
  have hfs2 : IsFS2 C d₁ d₂ j ν := by
    intro φ
    obtain ⟨c, hc⟩ := hX.2 (C.comp φ₀.inv φ.hom)
    have hφ_eq : φ.hom = C.smul c φ₀.hom := by
      have h := congrArg (C.comp φ₀.hom) hc
      rw [C.comp_assoc, φ₀.hom_inv, C.id_comp, C.comp_smul_right, C.comp_id] at h
      exact h
    have hc_ne : c ≠ F.zero := by
      intro h0
      rw [h0, c_zero_smul] at hφ_eq
      have hx0 : C.id X = C.hzero X X := by
        rw [← φ.inv_hom, hφ_eq, c_comp_zero_right]
      exact hX.1 hx0
    have hφinv_eq : φ.inv = C.smul (F.inv c) φ₀.inv := by
      have h : C.comp (C.smul (F.inv c) φ₀.inv) φ.hom = C.id X := by
        rw [hφ_eq, C.comp_smul_left, C.comp_smul_right, ← C.mul_smul,
            f_inv_mul_cancel F.toFieldData hc_ne, C.one_smul, φ₀.inv_hom]
      have h2 := congrArg (fun k => C.comp k φ.inv) h
      rw [← C.comp_assoc, φ.hom_inv, C.comp_id, C.id_comp] at h2
      exact h2.symm
    have hdual_smul : dualHom C d₁ d₂ (C.smul c φ₀.hom) = C.smul c (dualHom C d₁ d₂ φ₀.hom) := by
      unfold dualHom
      simp only [C.tensor_smul_left, C.comp_smul_left, C.comp_smul_right, C.tensor_smul_right]
    rw [hφinv_eq, hφ_eq, hdual_smul, C.comp_smul_left, C.comp_smul_left, C.comp_smul_right,
        ← C.mul_smul, f_inv_mul_cancel F.toFieldData hc_ne, C.one_smul, hν0]
  have hloop_eq : C.comp d₁.ev (C.comp (C.tensorHom φ₀.hom φ₀.inv) d₁.coev) =
      C.smul a (C.id C.one) := by
    have hsplit : C.tensorHom φ₀.hom φ₀.inv =
        C.comp (C.tensorHom φ₀.hom (C.id X)) (C.tensorHom (C.id X) φ₀.inv) := by
      rw [← C.tensor_comp, C.comp_id, C.id_comp]
    rw [hsplit, ← C.comp_assoc (C.tensorHom φ₀.hom (C.id X)), C.comp_assoc d₁.ev]
    exact ha_loop
  have hdL : IsLeftPivDim C d₁ d₂ j (F.mul ν a) := by
    unfold IsLeftPivDim
    rw [hd2_ev, ← C.comp_assoc, C.comp_assoc (C.tensorHom (dualHom C d₁ d₂ φ₀.hom) φ₀.inv),
        ← C.tensor_comp, hdual_j, C.comp_id, C.tensor_smul_left, C.comp_smul_left,
        C.comp_smul_right, hloop_eq, ← C.mul_smul]
  let dualInv : C.Hom Y Z := C.smul (F.inv ν) (C.comp j.hom φ₀.inv)
  have hdual_inv_r : C.comp (dualHom C d₁ d₂ φ₀.hom) dualInv = C.id Y := by
    show C.comp (dualHom C d₁ d₂ φ₀.hom) (C.smul (F.inv ν) (C.comp j.hom φ₀.inv)) = _
    rw [C.comp_smul_right, C.comp_assoc, hdual_j, C.comp_smul_left, φ₀.hom_inv,
        ← C.mul_smul, f_inv_mul_cancel F.toFieldData hν_ne, C.one_smul]
  have hd2_coev : d₂.coev = C.comp (C.tensorHom φ₀.hom dualInv) d₁.coev := by
    have h := c_coev_eq_of_leftDual C d₂ (C.comp (C.tensorHom φ₀.hom dualInv) d₁.coev)
    have hrs : rightSnake C d₂.ev (C.comp (C.tensorHom φ₀.hom dualInv) d₁.coev) = C.id Y := by
      unfold rightSnake
      have hs1 : C.tensorHom (C.comp (C.tensorHom φ₀.hom dualInv) d₁.coev) (C.id Y) =
          C.comp (C.tensorHom (C.tensorHom φ₀.hom dualInv) (C.id Y)) (C.tensorHom d₁.coev (C.id Y)) := by
        rw [← C.tensor_comp, C.comp_id]
      rw [hs1, ← C.comp_assoc (C.tensorHom (C.tensorHom φ₀.hom dualInv) (C.id Y)),
          C.comp_assoc (C.assoc Y Z Y) (C.tensorHom (C.tensorHom φ₀.hom dualInv) (C.id Y)),
          C.assoc_nat φ₀.hom dualInv (C.id Y),
          ← C.comp_assoc (C.tensorHom φ₀.hom (C.tensorHom dualInv (C.id Y))),
          C.comp_assoc (C.tensorHom (C.id Y) d₂.ev),
          ← C.tensor_comp, C.id_comp, hd2_ev,
          ← C.comp_assoc d₁.ev, ← C.tensor_comp, hdual_inv_r, C.comp_id]
      have hs2 : C.tensorHom φ₀.hom (C.comp d₁.ev (C.tensorHom (C.id Y) φ₀.inv)) =
          C.comp (C.tensorHom φ₀.hom (C.id C.one))
            (C.comp (C.tensorHom (C.id X) d₁.ev) (C.tensorHom (C.id X) (C.tensorHom (C.id Y) φ₀.inv))) := by
        simp only [← C.tensor_comp, C.comp_id, C.id_comp]
      rw [hs2, ← C.comp_assoc (C.tensorHom φ₀.hom (C.id C.one)),
          C.comp_assoc (C.runit Y), C.runit_nat φ₀.hom,
          ← C.comp_assoc φ₀.hom,
          ← C.comp_assoc (C.tensorHom (C.id X) d₁.ev),
          C.comp_assoc (C.tensorHom (C.id X) (C.tensorHom (C.id Y) φ₀.inv)),
          ← C.assoc_nat (C.id X) (C.id Y) φ₀.inv,
          ← C.comp_assoc (C.assoc X Y X),
          C.comp_assoc (C.tensorHom (C.tensorHom (C.id X) (C.id Y)) φ₀.inv),
          C.tensor_id, ← C.tensor_comp, C.id_comp, C.comp_id]
      have hs3 : C.tensorHom d₁.coev φ₀.inv =
          C.comp (C.tensorHom d₁.coev (C.id X)) (C.tensorHom (C.id C.one) φ₀.inv) := by
        rw [← C.tensor_comp, C.comp_id, C.id_comp]
      rw [hs3, ← C.comp_assoc (C.tensorHom d₁.coev (C.id X)), ← c_lunitInv_nat C φ₀.inv,
          C.comp_assoc (C.tensorHom d₁.coev (C.id X)) (C.lunitInv X),
          C.comp_assoc (C.assoc X Y X),
          C.comp_assoc (C.tensorHom (C.id X) d₁.ev),
          C.comp_assoc (C.runit X)]
      have h0 := d₁.snake_right
      unfold rightSnake at h0
      rw [h0, C.id_comp, φ₀.hom_inv]
    rw [hrs, C.tensor_id, C.id_comp] at h
    exact h
  have hdR : IsRightPivDim C d₁ d₂ j (F.mul (F.inv ν) a) := by
    unfold IsRightPivDim
    rw [hd2_coev, C.comp_assoc (C.tensorHom (C.id Y) j.inv),
        ← C.tensor_comp, C.id_comp]
    have hjdual : C.comp j.inv dualInv = C.smul (F.inv ν) φ₀.inv := by
      show C.comp j.inv (C.smul (F.inv ν) (C.comp j.hom φ₀.inv)) = _
      rw [C.comp_smul_right, C.comp_assoc, j.inv_hom, C.id_comp]
    rw [hjdual, C.tensor_smul_right, C.comp_smul_left, C.comp_smul_right, hloop_eq, ← C.mul_smul]
  refine ⟨a, ν, F.mul ν a, F.mul (F.inv ν) a, hν_ne, ha_inv, hfs2, hdL, hdR, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [F.mul_assoc, ← F.mul_assoc a (F.inv ν) a, F.mul_comm a (F.inv ν),
        F.mul_assoc (F.inv ν) a a, ← F.mul_assoc ν (F.inv ν) (F.mul a a),
        F.mul_inv_cancel ν hν_ne, F.one_mul]
  · intro ha_ne
    constructor
    · intro heq
      have h1' := f_mul_right_cancel F.toFieldData ha_ne heq
      have h2' := congrArg (F.mul ν) h1'
      rw [F.mul_inv_cancel ν hν_ne] at h2'
      exact h2'
    · intro hsq
      have hinv : F.inv ν = ν := (f_inv_unique F.toFieldData hsq).symm
      rw [hinv]
  · intro hpos hsq
    exact of_isSignOf_of_pos_mul F hpos hsq
  · intro s hs hsq
    exact of_isSignOf_mul_sign F hs hsq

end MonoidalCatLemmas


/-! ## Section 3: Concrete `Vec_{Z/2}^epsilon` Realizations (`SuperVect` and Anomalous `Vec_{Z/2}^omega`) -/

section VecZ2Realization

private structure VecZ2Hom {K : Type u} (F : FieldData K) (a b : Bool) : Type u where
  val : K
  zero_of_ne : a ≠ b → val = F.zero

private theorem vecZ2Hom_ext {K : Type u} {F : FieldData K} {a b : Bool}
    {f g : VecZ2Hom F a b} (h : f.val = g.val) : f = g := by
  cases f; cases g; simp only [VecZ2Hom.mk.injEq]; exact h

private def vecZ2AssocScalar {K : Type u} (F : FieldData K) (ε : K) (a b c : Bool) : K :=
  if a && b && c then ε else F.one

private theorem vecZ2AssocScalar_sq {K : Type u} (F : FieldData K) (ε : K)
    (hε : F.mul ε ε = F.one) (a b c : Bool) :
    F.mul (vecZ2AssocScalar F ε a b c) (vecZ2AssocScalar F ε a b c) = F.one := by
  cases a <;> cases b <;> cases c <;>
    dsimp only [vecZ2AssocScalar] <;>
    first | exact F.one_mul F.one | exact hε

private def vecZ2Cat {K : Type u} (F : FieldData K) (ε : K) (hε : F.mul ε ε = F.one) :
    KLinMonoidalCat.{u, u} F where
  Obj := ULift.{u} Bool
  Hom a b := VecZ2Hom F a.down b.down
  id a := ⟨F.one, fun h => (h rfl).elim⟩
  comp {a b c} g f := ⟨F.mul g.val f.val, fun hne => by
    by_cases hab : a.down = b.down
    · rw [g.zero_of_ne (fun hbc => hne (hab.trans hbc)), f_zero_mul]
    · rw [f.zero_of_ne hab, f_mul_zero]⟩
  id_comp f := vecZ2Hom_ext (F.one_mul f.val)
  comp_id f := vecZ2Hom_ext (f_mul_one F f.val)
  comp_assoc h g f := vecZ2Hom_ext (F.mul_assoc h.val g.val f.val).symm
  hzero a b := ⟨F.zero, fun _ => rfl⟩
  hadd f g := ⟨F.add f.val g.val, fun hne => by
    rw [f.zero_of_ne hne, g.zero_of_ne hne, F.zero_add]⟩
  hneg f := ⟨F.neg f.val, fun hne => by
    rw [f.zero_of_ne hne, f_neg_zero]⟩
  smul c f := ⟨F.mul c f.val, fun hne => by
    rw [f.zero_of_ne hne, f_mul_zero]⟩
  hadd_assoc f g h := vecZ2Hom_ext (F.add_assoc f.val g.val h.val)
  hadd_comm f g := vecZ2Hom_ext (F.add_comm f.val g.val)
  hzero_add f := vecZ2Hom_ext (F.zero_add f.val)
  hadd_left_neg f := vecZ2Hom_ext (F.add_left_neg f.val)
  one_smul f := vecZ2Hom_ext (F.one_mul f.val)
  mul_smul c₁ c₂ f := vecZ2Hom_ext (F.mul_assoc c₁ c₂ f.val)
  smul_add c f g := vecZ2Hom_ext (F.left_distrib c f.val g.val)
  add_smul c₁ c₂ f := vecZ2Hom_ext (f_right_distrib F c₁ c₂ f.val)
  comp_add_left g₁ g₂ f := vecZ2Hom_ext (f_right_distrib F g₁.val g₂.val f.val)
  comp_add_right g f₁ f₂ := vecZ2Hom_ext (F.left_distrib g.val f₁.val f₂.val)
  comp_smul_left c g f := vecZ2Hom_ext (F.mul_assoc c g.val f.val)
  comp_smul_right c g f := vecZ2Hom_ext (by
    dsimp only; rw [← F.mul_assoc, F.mul_comm g.val c, F.mul_assoc])
  one := ULift.up false
  tensorObj a b := ULift.up (xor a.down b.down)
  tensorHom {a b c d} f g := ⟨F.mul f.val g.val, fun hne => by
    by_cases hab : a.down = b.down
    · rw [g.zero_of_ne (fun hcd => hne (congrArg₂ xor hab hcd)), f_mul_zero]
    · rw [f.zero_of_ne hab, f_zero_mul]⟩
  tensor_id _ _ := vecZ2Hom_ext (F.one_mul F.one)
  tensor_comp g₁ f₁ g₂ f₂ := vecZ2Hom_ext (by
    change F.mul (F.mul g₁.val f₁.val) (F.mul g₂.val f₂.val) =
      F.mul (F.mul g₁.val g₂.val) (F.mul f₁.val f₂.val)
    rw [F.mul_assoc g₁.val f₁.val, ← F.mul_assoc f₁.val g₂.val f₂.val,
        F.mul_comm f₁.val g₂.val, F.mul_assoc g₂.val f₁.val f₂.val,
        ← F.mul_assoc g₁.val g₂.val])
  tensor_add_left f₁ f₂ g := vecZ2Hom_ext (f_right_distrib F f₁.val f₂.val g.val)
  tensor_add_right f g₁ g₂ := vecZ2Hom_ext (F.left_distrib f.val g₁.val g₂.val)
  tensor_smul_left c f g := vecZ2Hom_ext (F.mul_assoc c f.val g.val)
  tensor_smul_right c f g := vecZ2Hom_ext (by
    dsimp only; rw [← F.mul_assoc, F.mul_comm f.val c, F.mul_assoc])
  assoc a b c := ⟨vecZ2AssocScalar F ε a.down b.down c.down, fun hne => by
    exfalso; apply hne; cases a.down <;> cases b.down <;> cases c.down <;> rfl⟩
  assocInv a b c := ⟨vecZ2AssocScalar F ε a.down b.down c.down, fun hne => by
    exfalso; apply hne; cases a.down <;> cases b.down <;> cases c.down <;> rfl⟩
  assoc_inv_l a b c := vecZ2Hom_ext (vecZ2AssocScalar_sq F ε hε a.down b.down c.down)
  assoc_inv_r a b c := vecZ2Hom_ext (vecZ2AssocScalar_sq F ε hε a.down b.down c.down)
  assoc_nat {a a' b b' c c'} f g h := vecZ2Hom_ext (by
    change F.mul (vecZ2AssocScalar F ε a'.down b'.down c'.down) (F.mul (F.mul f.val g.val) h.val) =
      F.mul (F.mul f.val (F.mul g.val h.val)) (vecZ2AssocScalar F ε a.down b.down c.down)
    by_cases hab : a.down = a'.down
    · by_cases hbc : b.down = b'.down
      · by_cases hcd : c.down = c'.down
        · have hsc : vecZ2AssocScalar F ε a.down b.down c.down =
              vecZ2AssocScalar F ε a'.down b'.down c'.down := by
            rw [hab, hbc, hcd]
          rw [hsc, F.mul_comm (F.mul f.val (F.mul g.val h.val)), F.mul_assoc]
        · rw [h.zero_of_ne hcd]; simp only [f_mul_zero, f_zero_mul]
      · rw [g.zero_of_ne hbc]; simp only [f_mul_zero, f_zero_mul]
    · rw [f.zero_of_ne hab]; simp only [f_mul_zero, f_zero_mul])
  lunit a := ⟨F.one, fun hne => by exfalso; apply hne; cases a.down <;> rfl⟩
  lunitInv a := ⟨F.one, fun hne => by exfalso; apply hne; cases a.down <;> rfl⟩
  lunit_inv_l _ := vecZ2Hom_ext (F.one_mul F.one)
  lunit_inv_r _ := vecZ2Hom_ext (F.one_mul F.one)
  lunit_nat f := vecZ2Hom_ext (by
    change F.mul F.one (F.mul F.one f.val) = F.mul f.val F.one
    rw [F.one_mul, F.one_mul, f_mul_one])
  runit a := ⟨F.one, fun hne => by exfalso; apply hne; cases a.down <;> rfl⟩
  runitInv a := ⟨F.one, fun hne => by exfalso; apply hne; cases a.down <;> rfl⟩
  runit_inv_l _ := vecZ2Hom_ext (F.one_mul F.one)
  runit_inv_r _ := vecZ2Hom_ext (F.one_mul F.one)
  runit_nat f := vecZ2Hom_ext (by
    change F.mul F.one (F.mul f.val F.one) = F.mul f.val F.one
    rw [F.one_mul])
  pentagon := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩
    apply vecZ2Hom_ext
    change F.mul (vecZ2AssocScalar F ε a b (xor c d))
        (vecZ2AssocScalar F ε (xor a b) c d) =
      F.mul (F.mul F.one (vecZ2AssocScalar F ε b c d))
        (F.mul (vecZ2AssocScalar F ε a (xor b c) d)
          (F.mul (vecZ2AssocScalar F ε a b c) F.one))
    cases a <;> cases b <;> cases c <;> cases d <;>
      (dsimp [vecZ2AssocScalar]; simp only [F.one_mul, f_mul_one, hε])
  triangle := by
    rintro ⟨a⟩ ⟨b⟩
    apply vecZ2Hom_ext
    change F.mul (F.mul F.one F.one) (vecZ2AssocScalar F ε a false b) =
      F.mul F.one F.one
    cases a <;> cases b <;>
      (dsimp [vecZ2AssocScalar]; simp only [F.one_mul])

private theorem vecZ2_simple_one {K : Type u} (F : FieldData K) (ε : K) (hε : F.mul ε ε = F.one) :
    IsSimple (vecZ2Cat F ε hε) (vecZ2Cat F ε hε).one := by
  refine ⟨fun h => F.zero_ne_one.symm (congrArg VecZ2Hom.val h), fun f => ⟨f.val, ?_⟩⟩
  exact vecZ2Hom_ext (f_mul_one F f.val).symm

private theorem vecZ2_simple_X {K : Type u} (F : FieldData K) (ε : K) (hε : F.mul ε ε = F.one) :
    IsSimple (vecZ2Cat F ε hε) (ULift.up true) := by
  refine ⟨fun h => F.zero_ne_one.symm (congrArg VecZ2Hom.val h), fun f => ⟨f.val, ?_⟩⟩
  exact vecZ2Hom_ext (f_mul_one F f.val).symm

private def vecZ2_dual_X {K : Type u} (F : FieldData K) (ε : K) (hε : F.mul ε ε = F.one) :
    LeftDual (vecZ2Cat F ε hε) (ULift.up true) (ULift.up true) where
  ev := ⟨F.one, fun h => (h rfl).elim⟩
  coev := ⟨ε, fun h => (h rfl).elim⟩
  snake_left := vecZ2Hom_ext (by
    change F.mul F.one (F.mul (F.mul F.one F.one) (F.mul ε (F.mul (F.mul F.one ε) F.one))) = F.one
    simp only [F.one_mul, f_mul_one, hε])
  snake_right := vecZ2Hom_ext (by
    change F.mul F.one (F.mul (F.mul F.one F.one) (F.mul ε (F.mul (F.mul ε F.one) F.one))) = F.one
    simp only [F.one_mul, f_mul_one, hε])

private def vecZ2_iso_X {K : Type u} (F : FieldData K) (ε : K) (hε : F.mul ε ε = F.one)
    (c : K) (hc : F.mul c c = F.one) :
    Iso (vecZ2Cat F ε hε) (ULift.up true) (ULift.up true) where
  hom := ⟨c, fun h => (h rfl).elim⟩
  inv := ⟨c, fun h => (h rfl).elim⟩
  hom_inv := vecZ2Hom_ext hc
  inv_hom := vecZ2Hom_ext hc

private theorem vecZ2_analysis {K : Type u} (F : OrderedFieldData K)
    (ε c : K) (hε : F.mul ε ε = F.one) (hc : F.mul c c = F.one) :
    let C := vecZ2Cat F.toFieldData ε hε
    let X : C.Obj := ULift.up true
    let d := vecZ2_dual_X F.toFieldData ε hε
    let j := vecZ2_iso_X F.toFieldData ε hε c hc
    IsSimple C C.one ∧ IsSimple C X ∧
    IsSnakeInvariant C X ε ∧
    IsMugerSqDim C X F.one ∧
    IsFS2 C d d j c ∧
    IsLeftPivDim C d d j (F.mul c ε) ∧
    IsRightPivDim C d d j (F.mul c ε) := by
  intro C X d j
  have h1 := vecZ2_simple_one F.toFieldData ε hε
  have hX := vecZ2_simple_X F.toFieldData ε hε
  obtain ⟨a, ha_inv, ha_uniq, ha_muger, _⟩ := part1_core C X h1 hX d
  have hloop : C.comp d.ev d.coev = C.smul ε (C.id C.one) := vecZ2Hom_ext (by
    change F.mul F.one ε = F.mul ε F.one
    rw [F.one_mul, f_mul_one])
  have ha_eq : a = ε := by
    have hdev : d.ev ≠ C.hzero (C.tensorObj X X) C.one :=
      fun h => F.zero_ne_one.symm (congrArg VecZ2Hom.val h)
    have hdcoev : d.coev ≠ C.hzero C.one (C.tensorObj X X) := by
      intro h0
      have hε0 : ε = F.zero := congrArg VecZ2Hom.val h0
      have h10 : F.zero = F.one := by rw [← hε, hε0, f_zero_mul]
      exact F.zero_ne_one.symm h10.symm
    obtain ⟨s, _, hsL, _, hlp⟩ := ha_inv d.ev d.coev hdev hdcoev
    rw [d.snake_left] at hsL
    have hs1 : s = F.one := by
      apply c_smul_inj C hX.1
      rw [C.one_smul (C.id X)]
      exact hsL.symm
    rw [hs1, f_mul_one, hloop] at hlp
    exact c_smul_inj C h1.1 hlp.symm
  have ha_inv' : IsSnakeInvariant C X ε := ha_eq ▸ ha_inv
  have ha_muger' : IsMugerSqDim C X F.one := by
    rw [ha_eq, hε] at ha_muger
    exact ha_muger
  let idIso : Iso C X X := vecZ2_iso_X F.toFieldData ε hε F.one (F.one_mul F.one)
  obtain ⟨a', ν, dL, dR, _, ha'_inv, hfs2, hdL, hdR, hdL_eq, hdR_eq, _, _, _, _⟩ :=
    part2_core F C d d idIso j h1 hX
  have ha'_eq : a' = ε := (ha_uniq a' ha'_inv).trans ha_eq
  have hdual_id : dualHom C d d idIso.hom = C.id X := vecZ2Hom_ext (by
    change F.mul F.one (F.mul (F.mul F.one F.one)
      (F.mul ε (F.mul (F.mul F.one (F.mul (F.mul F.one F.one) ε)) F.one))) = F.one
    simp only [F.one_mul, f_mul_one, hε])
  have hν_eq : ν = c := by
    have h := hfs2 idIso
    rw [hdual_id, C.id_comp j.hom] at h
    have hv := congrArg VecZ2Hom.val h
    change F.mul F.one c = F.mul ν F.one at hv
    rw [F.one_mul, f_mul_one] at hv
    exact hv.symm
  have hcinv : F.inv c = c := (f_inv_unique F.toFieldData hc).symm
  rw [hν_eq] at hfs2 hdL_eq hdR_eq
  rw [ha'_eq] at hdL_eq hdR_eq
  rw [hcinv] at hdR_eq
  rw [hdL_eq] at hdL
  rw [hdR_eq] at hdR
  exact ⟨h1, hX, ha_inv', ha_muger', hfs2, hdL, hdR⟩

private theorem part3_core {K : Type u} (F : OrderedFieldData K) :
    (∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (X : C.Obj)
        (d : LeftDual C X X) (j : Iso C X X),
      IsSimple C C.one ∧ IsSimple C X ∧
      IsSnakeInvariant C X F.one ∧
      IsSignOf F F.one F.one ∧
      IsFS2 C d d j (F.neg F.one) ∧
      IsLeftPivDim C d d j (F.neg F.one) ∧
      IsRightPivDim C d d j (F.neg F.one) ∧
      IsMugerSqDim C X F.one) ∧
    (∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (X : C.Obj)
        (d : LeftDual C X X) (jPos jNeg : Iso C X X),
      IsSimple C C.one ∧ IsSimple C X ∧
      IsSnakeInvariant C X (F.neg F.one) ∧
      IsSignOf F (F.neg F.one) (F.neg F.one) ∧
      IsMugerSqDim C X F.one ∧
      IsLeftPivDim C d d jPos F.one ∧
      IsRightPivDim C d d jPos F.one ∧
      IsFS2 C d d jPos (F.neg F.one) ∧
      IsLeftPivDim C d d jNeg (F.neg F.one) ∧
      IsRightPivDim C d d jNeg (F.neg F.one) ∧
      IsFS2 C d d jNeg F.one) := by
  have h1sq : F.mul F.one F.one = F.one := F.one_mul F.one
  have hm1sq : F.mul (F.neg F.one) (F.neg F.one) = F.one := by
    rw [f_neg_mul_neg, F.one_mul]
  constructor
  · obtain ⟨h1, hX, ha, hm, hfs, hdL, hdR⟩ :=
      vecZ2_analysis F F.one (F.neg F.one) h1sq hm1sq
    rw [f_mul_one] at hdL hdR
    refine ⟨vecZ2Cat F.toFieldData F.one h1sq, ULift.up true,
      vecZ2_dual_X F.toFieldData F.one h1sq,
      vecZ2_iso_X F.toFieldData F.one h1sq (F.neg F.one) hm1sq,
      h1, hX, ha, ?_, hfs, hdL, hdR, hm⟩
    exact Or.inl ⟨rfl, of_zero_lt_one F⟩
  · obtain ⟨h1, hX, ha, hm, hfsP, hdLP, hdRP⟩ :=
      vecZ2_analysis F (F.neg F.one) (F.neg F.one) hm1sq hm1sq
    obtain ⟨_, _, _, _, hfsN, hdLN, hdRN⟩ :=
      vecZ2_analysis F (F.neg F.one) F.one hm1sq h1sq
    rw [hm1sq] at hdLP hdRP
    rw [F.one_mul] at hdLN hdRN
    refine ⟨vecZ2Cat F.toFieldData (F.neg F.one) hm1sq, ULift.up true,
      vecZ2_dual_X F.toFieldData (F.neg F.one) hm1sq,
      vecZ2_iso_X F.toFieldData (F.neg F.one) hm1sq (F.neg F.one) hm1sq,
      vecZ2_iso_X F.toFieldData (F.neg F.one) hm1sq F.one h1sq,
      h1, hX, ha, ?_, hm, hdLP, hdRP, hfsP, hdLN, hdRN, hfsN⟩
    exact Or.inr ⟨rfl, of_neg_one_lt_zero F⟩

end VecZ2Realization


/-! ## Section 4: Concrete Tambara-Yamagami `TY(V_4, chi, tau)` Realizations -/

section TYRealization

/-- Finite sum over a list in a `FieldData K`. -/
private def listSum {K : Type u} (F : FieldData K) {α : Type} : List α → (α → K) → K
  | [], _ => F.zero
  | a :: l, f => F.add (f a) (listSum F l f)

private def NoDupList {α : Type} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ NoDupList l

private theorem listSum_congr {K : Type u} (F : FieldData K) {α : Type}
    {l : List α} {f g : α → K} (h : ∀ x ∈ l, f x = g x) :
    listSum F l f = listSum F l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [listSum]
    rw [h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

private theorem listSum_zero {K : Type u} (F : FieldData K) {α : Type}
    {l : List α} {f : α → K} (h : ∀ x ∈ l, f x = F.zero) :
    listSum F l f = F.zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [listSum]
    rw [h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx)), F.zero_add]

private theorem listSum_add {K : Type u} (F : FieldData K) {α : Type}
    (l : List α) (f g : α → K) :
    listSum F l (fun x => F.add (f x) (g x)) = F.add (listSum F l f) (listSum F l g) := by
  induction l with
  | nil => exact (F.zero_add F.zero).symm
  | cons a t ih =>
    dsimp only [listSum]
    rw [ih, F.add_assoc, ← F.add_assoc (g a), F.add_comm (g a) (listSum F t f),
        F.add_assoc (listSum F t f), ← F.add_assoc]

private theorem listSum_neg {K : Type u} (F : FieldData K) {α : Type}
    (l : List α) (f : α → K) :
    listSum F l (fun x => F.neg (f x)) = F.neg (listSum F l f) := by
  induction l with
  | nil => exact (f_neg_zero F).symm
  | cons a t ih =>
    dsimp only [listSum]
    rw [ih]
    have hneg_add : ∀ x y : K, F.add (F.neg x) (F.neg y) = F.neg (F.add x y) := by
      intro x y
      have h : F.add (F.add (F.neg x) (F.neg y)) (F.add x y) = F.zero := by
        rw [F.add_assoc, ← F.add_assoc (F.neg y), F.add_comm (F.neg y) x,
            F.add_assoc x, F.add_left_neg y, f_add_zero, F.add_left_neg x]
      have h2 := congrArg (fun z => F.add z (F.neg (F.add x y))) h
      rw [F.zero_add, F.add_assoc, f_add_right_neg, f_add_zero] at h2
      exact h2
    exact hneg_add (f a) (listSum F t f)

private theorem listSum_mul_left {K : Type u} (F : FieldData K) {α : Type}
    (c : K) (l : List α) (f : α → K) :
    F.mul c (listSum F l f) = listSum F l (fun x => F.mul c (f x)) := by
  induction l with
  | nil => exact f_mul_zero F c
  | cons a t ih =>
    dsimp only [listSum]
    rw [F.left_distrib, ih]

private theorem listSum_mul_right {K : Type u} (F : FieldData K) {α : Type}
    (l : List α) (f : α → K) (c : K) :
    F.mul (listSum F l f) c = listSum F l (fun x => F.mul (f x) c) := by
  induction l with
  | nil => exact f_zero_mul F c
  | cons a t ih =>
    dsimp only [listSum]
    rw [f_right_distrib, ih]

private theorem listSum_append {K : Type u} (F : FieldData K) {α : Type}
    (l₁ l₂ : List α) (f : α → K) :
    listSum F (l₁ ++ l₂) f = F.add (listSum F l₁ f) (listSum F l₂ f) := by
  induction l₁ with
  | nil => exact (F.zero_add _).symm
  | cons a t ih =>
    dsimp only [List.cons_append, listSum]
    rw [ih, F.add_assoc]

private theorem listSum_map {K : Type u} (F : FieldData K) {α β : Type}
    (l : List α) (g : α → β) (f : β → K) :
    listSum F (l.map g) f = listSum F l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons]; dsimp only [listSum]; rw [ih]

private theorem listSum_flatMap {K : Type u} (F : FieldData K) {α β : Type}
    (l : List α) (g : α → List β) (f : β → K) :
    listSum F (l.flatMap g) f = listSum F l (fun x => listSum F (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, listSum_append, ih]; rfl

private theorem listSum_comm {K : Type u} (F : FieldData K) {α β : Type}
    (l₁ : List α) (l₂ : List β) (f : α → β → K) :
    listSum F l₁ (fun x => listSum F l₂ (fun y => f x y)) =
    listSum F l₂ (fun y => listSum F l₁ (fun x => f x y)) := by
  induction l₁ with
  | nil =>
    dsimp only [listSum]
    exact (listSum_zero F (fun _ _ => rfl)).symm
  | cons a t ih =>
    dsimp only [listSum]
    rw [ih, ← listSum_add]

private theorem listSum_single {K : Type u} (F : FieldData K) {α : Type}
    {l : List α} (hnd : NoDupList l) {a : α} (ha : a ∈ l) {f : α → K}
    (hzero : ∀ x ∈ l, x ≠ a → f x = F.zero) :
    listSum F l f = f a := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    dsimp only [listSum]
    rcases hnd with ⟨hb_not_mem, hnd_t⟩
    cases ha with
    | head =>
      have ht : listSum F t f = F.zero :=
        listSum_zero F (fun x hx => hzero x (List.Mem.tail a hx) (fun hxa => hb_not_mem (hxa ▸ hx)))
      rw [ht, f_add_zero]
    | tail _ ha_t =>
      have hba : b ≠ a := fun h => hb_not_mem (h ▸ ha_t)
      rw [hzero b (List.Mem.head t) hba, F.zero_add,
          ih hnd_t ha_t (fun x hx hxa => hzero x (List.Mem.tail b hx) hxa)]

private theorem noDupList_append {α : Type} {l₁ l₂ : List α}
    (h₁ : NoDupList l₁) (h₂ : NoDupList l₂) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    NoDupList (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons a t ih =>
    rcases h₁ with ⟨ha_t, hnd_t⟩
    refine ⟨fun hmem => ?_, ih hnd_t (fun x hx => hdisj x (List.Mem.tail a hx))⟩
    rcases List.mem_append.mp hmem with h | h
    · exact ha_t h
    · exact hdisj a (List.Mem.head t) h

private theorem noDupList_map {α β : Type} {l : List α} {g : α → β}
    (hnd : NoDupList l) (hinj : ∀ x y, g x = g y → x = y) :
    NoDupList (l.map g) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rcases hnd with ⟨ha_t, hnd_t⟩
    refine ⟨fun hmem => ?_, ih hnd_t⟩
    rcases List.mem_map.mp hmem with ⟨x, hx, hxg⟩
    exact ha_t (hinj x a hxg ▸ hx)

private theorem noDupList_flatMap {α β : Type} {l : List α} {g : α → List β}
    (hnd : NoDupList l) (hg : ∀ x ∈ l, NoDupList (g x))
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ g x, z ∉ g y) :
    NoDupList (l.flatMap g) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rcases hnd with ⟨ha_t, hnd_t⟩
    rw [List.flatMap_cons]
    refine noDupList_append (hg a (List.Mem.head t))
      (ih hnd_t (fun x hx => hg x (List.Mem.tail a hx))
        (fun x hx y hy hxy => hdisj x (List.Mem.tail a hx) y (List.Mem.tail a hy) hxy)) ?_
    intro z hz hmem
    rcases List.mem_flatMap.mp hmem with ⟨y, hy, hzy⟩
    have hay : a ≠ y := fun h => ha_t (h ▸ hy)
    exact hdisj a (List.Mem.head t) y (List.Mem.tail a hy) hay z hz hzy

/-! ### Klein Four-Group `V_4` and Nondegenerate Symmetric Bicharacter `chi` -/

private abbrev V4 : Type := Bool × Bool

private def v4zero : V4 := (false, false)

private def v4add (x y : V4) : V4 := (xor x.1 y.1, xor x.2 y.2)

private def v4List : List V4 :=
  [(false, false), (false, true), (true, false), (true, true)]

private theorem v4add_zero_left (x : V4) : v4add v4zero x = x := by
  cases x with | mk a b => cases a <;> cases b <;> rfl

private theorem v4add_zero_right (x : V4) : v4add x v4zero = x := by
  cases x with | mk a b => cases a <;> cases b <;> rfl

private theorem v4add_comm (x y : V4) : v4add x y = v4add y x := by
  cases x with | mk a b => cases y with | mk c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem v4add_assoc (x y z : V4) : v4add (v4add x y) z = v4add x (v4add y z) := by
  cases x with | mk a₁ a₂ => cases y with | mk b₁ b₂ => cases z with | mk c₁ c₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl

private theorem v4add_self (x : V4) : v4add x x = v4zero := by
  cases x with | mk a b => cases a <;> cases b <;> rfl

private def chi {K : Type u} (F : FieldData K) (x y : V4) : K :=
  if xor (x.1 && y.1) (x.2 && y.2) then F.neg F.one else F.one

private theorem chi_symm {K : Type u} (F : FieldData K) (x y : V4) :
    chi F x y = chi F y x := by
  cases x with | mk a b => cases y with | mk c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem chi_zero_left {K : Type u} (F : FieldData K) (y : V4) :
    chi F v4zero y = F.one := by
  cases y with | mk c d => cases c <;> cases d <;> rfl

private theorem chi_zero_right {K : Type u} (F : FieldData K) (x : V4) :
    chi F x v4zero = F.one := by
  cases x with | mk a b => cases a <;> cases b <;> rfl

private theorem chi_sq {K : Type u} (F : FieldData K) (x y : V4) :
    F.mul (chi F x y) (chi F x y) = F.one := by
  cases x with | mk a b => cases y with | mk c d =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      (dsimp [chi]; first | exact F.one_mul F.one | (rw [f_neg_mul_neg, F.one_mul]))

private theorem chi_mul_right {K : Type u} (F : FieldData K) (x y z : V4) :
    chi F x (v4add y z) = F.mul (chi F x y) (chi F x z) := by
  cases x with | mk a₁ a₂ => cases y with | mk b₁ b₂ => cases z with | mk c₁ c₂ =>
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
      (dsimp [chi, v4add];
       first
       | exact (F.one_mul F.one).symm
       | exact (F.one_mul (F.neg F.one)).symm
       | exact (f_mul_one F (F.neg F.one)).symm
       | (rw [f_neg_mul_neg, F.one_mul]))

private theorem chi_mul_left {K : Type u} (F : FieldData K) (x y z : V4) :
    chi F (v4add x y) z = F.mul (chi F x z) (chi F y z) := by
  rw [chi_symm, chi_mul_right, chi_symm F z x, chi_symm F z y]

private theorem chi_ortho {K : Type u} (F : FieldData K) (a : V4) :
    listSum F v4List (fun u => chi F u a) =
    if a = v4zero then F.add (F.add F.one F.one) (F.add F.one F.one) else F.zero := by
  cases a with | mk a₁ a₂ =>
    cases a₁ <;> cases a₂
    · dsimp [v4List, listSum, chi, v4zero]
      rw [f_add_zero, F.add_assoc]
    · dsimp [v4List, listSum, chi, v4zero]
      rw [f_add_zero, ← F.add_assoc F.one (F.neg F.one), f_add_right_neg, F.zero_add]
    · dsimp [v4List, listSum, chi, v4zero]
      rw [f_add_zero, ← F.add_assoc F.one (F.neg F.one), f_add_right_neg, F.zero_add,
          f_add_right_neg]
    · dsimp [v4List, listSum, chi, v4zero]
      rw [f_add_zero, ← F.add_assoc F.one (F.neg F.one), f_add_right_neg, F.zero_add,
          F.add_left_neg]

private theorem chi_ortho_pair {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one)
    (a b : V4) :
    listSum F v4List (fun u => F.mul (F.mul τ (chi F a u)) (F.mul τ (chi F b u))) =
    if a = b then F.one else F.zero := by
  have hrew : ∀ u ∈ v4List,
      F.mul (F.mul τ (chi F a u)) (F.mul τ (chi F b u)) =
      F.mul (F.mul τ τ) (chi F u (v4add a b)) := by
    intro u _
    rw [chi_symm F u (v4add a b), chi_mul_left,
        F.mul_assoc τ (chi F a u), ← F.mul_assoc (chi F a u) τ (chi F b u),
        F.mul_comm (chi F a u) τ, F.mul_assoc τ (chi F a u) (chi F b u),
        ← F.mul_assoc τ τ]
  rw [listSum_congr F hrew, ← listSum_mul_left, chi_ortho]
  by_cases hab : a = b
  · rw [hab, v4add_self]
    simp only [ite_true]
    rw [F.mul_comm, hτ]
  · have hne : v4add a b ≠ v4zero := by
      intro h0
      apply hab
      have h := congrArg (v4add · b) h0
      rw [v4add_assoc, v4add_self, v4add_zero_right, v4add_zero_left] at h
      exact h
    simp only [hab, hne, ite_false]
    exact f_mul_zero F (F.mul τ τ)

/-! ### Simple Objects, Fusion Rules, and 6j-Symbols of `TY(V_4, chi, tau)` -/

private inductive TYSimple : Type
  | g : V4 → TYSimple
  | m : TYSimple
  deriving DecidableEq

private def isValidProd : TYSimple → TYSimple → TYSimple → Bool
  | .g a, .g b, .g c => decide (c = v4add a b)
  | .g _, .m, .m => true
  | .m, .g _, .m => true
  | .m, .m, .g _ => true
  | _, _, _ => false

private def prodList : TYSimple → TYSimple → List TYSimple
  | .g a, .g b => [.g (v4add a b)]
  | .g _, .m => [.m]
  | .m, .g _ => [.m]
  | .m, .m => v4List.map TYSimple.g

private theorem mem_prodList_iff (s₁ s₂ s : TYSimple) :
    s ∈ prodList s₁ s₂ ↔ isValidProd s₁ s₂ s = true := by
  cases s₁ <;> cases s₂ <;> cases s <;>
    simp only [prodList, isValidProd, v4List, List.map, List.mem_cons, List.not_mem_nil,
      or_false, TYSimple.g.injEq, decide_eq_true_eq, reduceCtorEq, Bool.false_eq_true]
  · case m.m.g a =>
    cases a with | mk a₁ a₂ =>
      cases a₁ <;> cases a₂ <;> simp

private theorem prodList_nodup (s₁ s₂ : TYSimple) : NoDupList (prodList s₁ s₂) := by
  cases s₁ <;> cases s₂
  · exact ⟨by simp, trivial⟩
  · exact ⟨by simp, trivial⟩
  · exact ⟨by simp, trivial⟩
  · refine noDupList_map ?_ (fun _ _ h => TYSimple.g.inj h)
    refine ⟨by simp, ⟨by simp, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩

private def tyAlpha {K : Type u} (F : FieldData K) (τ : K)
    (s₁ s₂ s₃ sL sR sOut : TYSimple) : K :=
  if isValidProd s₁ s₂ sL && isValidProd s₂ s₃ sR &&
     isValidProd sL s₃ sOut && isValidProd s₁ sR sOut then
    match s₁, s₂, s₃, sL, sR, sOut with
    | .g a, .m, .g c, _, _, _ => chi F a c
    | .m, .g b, .m, _, _, .g u => chi F b u
    | .m, .m, .m, .g p, .g r, _ => F.mul τ (chi F p r)
    | _, _, _, _, _, _ => F.one
  else F.zero

private theorem tyAlpha_inv {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one)
    (s₁ s₂ s₃ sL₁ sL₂ sOut : TYSimple)
    (h₁ : isValidProd s₁ s₂ sL₁ = true) (h₂ : isValidProd s₁ s₂ sL₂ = true)
    (h₃ : isValidProd sL₁ s₃ sOut = true) (h₄ : isValidProd sL₂ s₃ sOut = true) :
    listSum F (prodList s₂ s₃)
      (fun sR => F.mul (tyAlpha F τ s₁ s₂ s₃ sL₂ sR sOut) (tyAlpha F τ s₁ s₂ s₃ sL₁ sR sOut)) =
    if sL₂ = sL₁ then F.one else F.zero := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> cases sL₁ <;> cases sL₂ <;> cases sOut <;>
    simp only [isValidProd, decide_eq_true_eq, Bool.false_eq_true] at h₁ h₂ h₃ h₄
  · -- g a, g b, g c
    subst h₁; subst h₂; subst h₃
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    simp only [v4add_assoc, decide_true, Bool.and_self, ite_true, F.one_mul, f_add_zero]
  · -- g a, g b, m
    subst h₁; subst h₂
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    simp [F.one_mul, f_add_zero]
  · -- g a, m, g c
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    rw [f_add_zero, chi_sq]
  · -- g a, m, m
    dsimp [prodList, tyAlpha, isValidProd]
    rw [listSum_map]
    rename_i a u
    have hsingle : listSum F v4List
        (fun r => F.mul (if decide (u = v4add a r) then F.one else F.zero)
                        (if decide (u = v4add a r) then F.one else F.zero)) =
        F.one := by
      have hmem : v4add a u ∈ v4List := by
        cases a with | mk a₁ a₂ => cases u with | mk u₁ u₂ =>
          cases a₁ <;> cases a₂ <;> cases u₁ <;> cases u₂ <;> simp [v4List, v4add]
      have hnd : NoDupList v4List :=
        ⟨by simp, ⟨by simp, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩
      rw [listSum_single F hnd hmem]
      · rw [← v4add_assoc, v4add_self, v4add_zero_left]
        simp [F.one_mul]
      · intro r _ hne
        have hne2 : u ≠ v4add a r := by
          intro heq
          apply hne
          rw [heq, ← v4add_assoc, v4add_self, v4add_zero_left]
        simp [hne2, f_zero_mul]
    simpa [isValidProd] using hsingle
  · -- m, g b, g c
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    simp [F.one_mul, f_add_zero]
  · -- m, g b, m
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    rw [f_add_zero, chi_sq]
  · -- m, m, g c
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    subst h₃
    have heq : ∀ p q c : V4, v4add p c = v4add q c → p = q := by
      intro p q c h
      have h' := congrArg (v4add · c) h
      rw [v4add_assoc, v4add_assoc, v4add_self, v4add_zero_right, v4add_zero_right] at h'
      exact h'
    have h12 := heq _ _ _ h₄
    subst h12
    simp [F.one_mul, f_add_zero]
  · -- m, m, m
    dsimp [prodList, tyAlpha, isValidProd]
    rw [listSum_map]
    rename_i p₁ p₂
    have hrew : ∀ r ∈ v4List,
        F.mul (F.mul τ (chi F p₂ r)) (F.mul τ (chi F p₁ r)) =
        F.mul (F.mul τ (chi F p₂ r)) (F.mul τ (chi F p₁ r)) := fun _ _ => rfl
    have h0 := chi_ortho_pair F τ hτ p₂ p₁
    by_cases h12 : p₂ = p₁
    · subst h12
      simp only [ite_true] at h0 ⊢
      exact h0
    · simp only [h12, TYSimple.g.injEq, ite_false] at h0 ⊢
      exact h0

private theorem tyAlpha_inv_r {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one)
    (s₁ s₂ s₃ sR₁ sR₂ sOut : TYSimple)
    (h₁ : isValidProd s₂ s₃ sR₁ = true) (h₂ : isValidProd s₂ s₃ sR₂ = true)
    (h₃ : isValidProd s₁ sR₁ sOut = true) (h₄ : isValidProd s₁ sR₂ sOut = true) :
    listSum F (prodList s₁ s₂)
      (fun sL => F.mul (tyAlpha F τ s₁ s₂ s₃ sL sR₂ sOut) (tyAlpha F τ s₁ s₂ s₃ sL sR₁ sOut)) =
    if sR₂ = sR₁ then F.one else F.zero := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> cases sR₁ <;> cases sR₂ <;> cases sOut <;>
    simp only [isValidProd, decide_eq_true_eq, Bool.false_eq_true] at h₁ h₂ h₃ h₄
  · subst h₁; subst h₂; subst h₃
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    simp only [v4add_assoc, decide_true, Bool.and_self, ite_true, F.one_mul, f_add_zero]
  · dsimp [prodList, listSum, tyAlpha, isValidProd]
    simp only [decide_true, Bool.and_self, ite_true, F.one_mul, f_add_zero]
  · dsimp [prodList, listSum, tyAlpha, isValidProd]
    rw [f_add_zero, chi_sq]
  · dsimp [prodList, listSum, tyAlpha, isValidProd]
    subst h₃
    have heq : ∀ a r₁ r₂ : V4, v4add a r₁ = v4add a r₂ → r₁ = r₂ := by
      intro a r₁ r₂ h
      have h' := congrArg (v4add a) h
      rw [← v4add_assoc, ← v4add_assoc, v4add_self, v4add_zero_left, v4add_zero_left] at h'
      exact h'
    have h12 := heq _ _ _ h₄
    subst h12
    simp [F.one_mul, f_add_zero]
  · subst h₁; subst h₂
    dsimp [prodList, listSum, tyAlpha, isValidProd]
    simp [F.one_mul, f_add_zero]
  · dsimp [prodList, listSum, tyAlpha, isValidProd]
    rw [f_add_zero, chi_sq]
  · dsimp [prodList, tyAlpha, isValidProd]
    rw [listSum_map]
    rename_i c u
    have hmem : v4add u c ∈ v4List := by
      cases u with | mk u₁ u₂ => cases c with | mk c₁ c₂ =>
        cases u₁ <;> cases u₂ <;> cases c₁ <;> cases c₂ <;> simp [v4List, v4add]
    have hnd : NoDupList v4List :=
      ⟨by simp, ⟨by simp, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩
    have hsingle : listSum F v4List
        (fun p => F.mul (if decide (u = v4add p c) then F.one else F.zero)
                        (if decide (u = v4add p c) then F.one else F.zero)) =
        F.one := by
      rw [listSum_single F hnd hmem]
      · rw [v4add_assoc, v4add_self, v4add_zero_right]
        simp [F.one_mul]
      · intro p _ hne
        have hne2 : u ≠ v4add p c := by
          intro heq
          apply hne
          rw [heq, v4add_assoc, v4add_self, v4add_zero_right]
        simp [hne2, f_zero_mul]
    simpa [isValidProd] using hsingle
  · dsimp only [prodList]
    rw [listSum_map]
    rename_i r₁ r₂
    have hrew : ∀ p ∈ v4List,
        F.mul (tyAlpha F τ .m .m .m (.g p) (.g r₂) .m)
              (tyAlpha F τ .m .m .m (.g p) (.g r₁) .m) =
        F.mul (F.mul τ (chi F r₂ p)) (F.mul τ (chi F r₁ p)) := by
      intro p _
      dsimp [tyAlpha, isValidProd]
      rw [chi_symm F p r₂, chi_symm F p r₁]
    rw [listSum_congr F hrew]
    have h0 := chi_ortho_pair F τ hτ r₂ r₁
    by_cases h12 : r₂ = r₁
    · subst h12
      simp only [ite_true] at h0 ⊢
      exact h0
    · simp only [h12, TYSimple.g.injEq, ite_false] at h0 ⊢
      exact h0


private theorem v4_mem_list (a : V4) : a ∈ v4List := by
  cases a with | mk a₁ a₂ =>
    cases a₁ <;> cases a₂ <;> simp [v4List]

private theorem v4List_nodup : NoDupList v4List :=
  ⟨by simp, ⟨by simp, ⟨by simp, ⟨by simp, trivial⟩⟩⟩⟩

private theorem tyAlpha_pentagon {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one)
    (s₁ s₂ s₃ s₄ s₁₂ s₁₂₃ s₃₄ s₂₃₄ sOut : TYSimple)
    (h12 : isValidProd s₁ s₂ s₁₂ = true)
    (h123 : isValidProd s₁₂ s₃ s₁₂₃ = true)
    (hLout : isValidProd s₁₂₃ s₄ sOut = true)
    (h34 : isValidProd s₃ s₄ s₃₄ = true)
    (h234 : isValidProd s₂ s₃₄ s₂₃₄ = true)
    (hRout : isValidProd s₁ s₂₃₄ sOut = true) :
    F.mul (tyAlpha F τ s₁ s₂ s₃₄ s₁₂ s₂₃₄ sOut) (tyAlpha F τ s₁₂ s₃ s₄ s₁₂₃ s₃₄ sOut) =
    listSum F (prodList s₂ s₃) (fun s₂₃ =>
      F.mul (tyAlpha F τ s₂ s₃ s₄ s₂₃ s₃₄ s₂₃₄)
        (F.mul (tyAlpha F τ s₁ s₂₃ s₄ s₁₂₃ s₂₃₄ sOut)
               (tyAlpha F τ s₁ s₂ s₃ s₁₂ s₂₃ s₁₂₃))) := by
  cases s₁ with
  | g a =>
    cases s₂ with
    | g b =>
      cases s₁₂ with | m => simp [isValidProd] at h12 | g ab =>
      simp only [isValidProd, decide_eq_true_eq] at h12; subst h12
      cases s₃ with
      | g c =>
        cases s₁₂₃ with | m => simp [isValidProd] at h123 | g abc =>
        simp only [isValidProd, decide_eq_true_eq] at h123; subst h123
        cases s₄ with
        | g d =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g cd =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g bcd =>
          cases sOut with | m => simp [isValidProd] at hLout | g out =>
          simp only [isValidProd, decide_eq_true_eq] at hLout h34 h234 hRout
          subst hLout; subst h34; subst h234
          simp [prodList, listSum, tyAlpha, isValidProd, v4add_assoc, F.one_mul, f_add_zero]
        | m =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          simp [prodList, listSum, tyAlpha, isValidProd, v4add_assoc, F.one_mul, f_add_zero]
      | m =>
        cases s₁₂₃ with | g _ => simp [isValidProd] at h123 | m =>
        cases s₄ with
        | g d =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          simp [prodList, listSum, tyAlpha, isValidProd, F.one_mul, f_mul_one, f_add_zero]
          rw [chi_mul_left, F.mul_comm]
        | m =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g r =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g br =>
          cases sOut with | m => simp [isValidProd] at hLout | g out =>
          simp only [isValidProd, decide_eq_true_eq] at h234 hRout
          subst h234; subst hRout
          simp [prodList, listSum, tyAlpha, isValidProd, v4add_assoc, F.one_mul, f_add_zero]
    | m =>
      cases s₁₂ with | g _ => simp [isValidProd] at h12 | m =>
      cases s₃ with
      | g c =>
        cases s₁₂₃ with | g _ => simp [isValidProd] at h123 | m =>
        cases s₄ with
        | g d =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g cd =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          simp only [isValidProd, decide_eq_true_eq] at h34; subst h34
          simp [prodList, listSum, tyAlpha, isValidProd, F.one_mul, f_mul_one, f_add_zero]
          rw [chi_mul_right, F.mul_comm]
        | m =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g u =>
          cases sOut with | m => simp [isValidProd] at hLout | g out =>
          simp only [isValidProd, decide_eq_true_eq] at hRout; subst hRout
          simp [prodList, listSum, tyAlpha, isValidProd, F.one_mul, f_add_zero]
          rw [chi_mul_right, F.mul_comm (chi F c a), chi_symm F c a]
      | m =>
        cases s₁₂₃ with | m => simp [isValidProd] at h123 | g p =>
        cases s₄ with
        | g d =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g u =>
          cases sOut with | m => simp [isValidProd] at hLout | g out =>
          simp only [isValidProd, decide_eq_true_eq] at hLout hRout
          subst hLout
          dsimp only [prodList]
          rw [listSum_map]
          have h1 : tyAlpha F τ (.g a) .m .m .m (.g u) (.g (v4add p d)) = F.one := by
            simp [tyAlpha, isValidProd, hRout]
          have h2 : tyAlpha F τ .m .m (.g d) (.g p) .m (.g (v4add p d)) = F.one := by
            simp [tyAlpha, isValidProd]
          rw [h1, h2, F.one_mul]
          rw [listSum_single F v4List_nodup (v4_mem_list (v4add a p))]
          · have hap : v4add a (v4add a p) = p := by
              rw [← v4add_assoc, v4add_self, v4add_zero_left]
            have hu : v4add (v4add a p) d = u := by
              have h' := congrArg (v4add a) hRout
              rw [← v4add_assoc a a u, v4add_self, v4add_zero_left] at h'
              rw [v4add_assoc, h']
            simp [tyAlpha, isValidProd, hap, hu, hRout, F.one_mul]
          · intro r _ hne
            have hne2 : p ≠ v4add a r := by
              intro heq; apply hne; rw [heq, ← v4add_assoc, v4add_self, v4add_zero_left]
            simp [tyAlpha, isValidProd, hne2, f_mul_zero]
        | m =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g r =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          dsimp only [prodList]
          rw [listSum_map]
          have h1 : tyAlpha F τ (.g a) .m (.g r) .m .m .m = chi F a r := by
            simp [tyAlpha, isValidProd]
          have h2 : tyAlpha F τ .m .m .m (.g p) (.g r) .m = F.mul τ (chi F p r) := by
            simp [tyAlpha, isValidProd]
          rw [h1, h2]
          rw [listSum_single F v4List_nodup (v4_mem_list (v4add a p))]
          · have hap : v4add a (v4add a p) = p := by
              rw [← v4add_assoc, v4add_self, v4add_zero_left]
            simp [tyAlpha, isValidProd, hap, f_mul_one, F.one_mul]
            rw [chi_mul_left, F.mul_comm (chi F a r) (F.mul τ (chi F p r)),
                F.mul_assoc τ (chi F p r) (chi F a r),
                F.mul_comm (chi F p r) (chi F a r)]
          · intro x _ hne
            have hne2 : p ≠ v4add a x := by
              intro heq; apply hne; rw [heq, ← v4add_assoc, v4add_self, v4add_zero_left]
            simp [tyAlpha, isValidProd, hne2, f_mul_zero]
  | m =>
    cases s₂ with
    | g b =>
      cases s₁₂ with | g _ => simp [isValidProd] at h12 | m =>
      cases s₃ with
      | g c =>
        cases s₁₂₃ with | g _ => simp [isValidProd] at h123 | m =>
        cases s₄ with
        | g d =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g cd =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g bcd =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          simp only [isValidProd, decide_eq_true_eq] at h34 h234
          subst h34; subst h234
          simp [prodList, listSum, tyAlpha, isValidProd, v4add_assoc, F.one_mul, f_add_zero]
        | m =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | m => simp [isValidProd] at hLout | g u =>
          simp [prodList, listSum, tyAlpha, isValidProd, F.one_mul, f_mul_one, f_add_zero]
          exact (chi_mul_left F b c u).symm
      | m =>
        cases s₁₂₃ with | m => simp [isValidProd] at h123 | g u =>
        cases s₄ with
        | g d =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | m => simp [isValidProd] at hLout | g out =>
          simp only [isValidProd, decide_eq_true_eq] at hLout; subst hLout
          simp [prodList, listSum, tyAlpha, isValidProd, F.one_mul, f_mul_one, f_add_zero]
          rw [chi_mul_right, F.mul_comm (chi F b u)]
        | m =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g r =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g br =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          simp only [isValidProd, decide_eq_true_eq] at h234; subst h234
          simp [prodList, listSum, tyAlpha, isValidProd, F.one_mul, f_add_zero]
          rw [chi_mul_right, F.mul_assoc τ (F.mul (chi F u b) (chi F u r)),
              F.mul_assoc (chi F u b) (chi F u r) (chi F b u),
              F.mul_comm (chi F u r) (chi F b u),
              ← F.mul_assoc (chi F u b) (chi F b u), chi_symm F b u, chi_sq, F.one_mul]
    | m =>
      cases s₁₂ with | m => simp [isValidProd] at h12 | g p =>
      cases s₃ with
      | g c =>
        cases s₁₂₃ with | m => simp [isValidProd] at h123 | g pc =>
        simp only [isValidProd, decide_eq_true_eq] at h123; subst h123
        cases s₄ with
        | g d =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g cd =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | m => simp [isValidProd] at hLout | g out =>
          simp only [isValidProd, decide_eq_true_eq] at hLout h34
          subst hLout; subst h34
          simp [prodList, listSum, tyAlpha, isValidProd, v4add_assoc, F.one_mul, f_add_zero]
        | m =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g r =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          simp [prodList, listSum, tyAlpha, isValidProd, f_mul_one, f_add_zero]
          rw [chi_mul_left, F.mul_comm (chi F c r) (F.mul τ (F.mul (chi F p r) (chi F c r))),
              F.mul_assoc τ (F.mul (chi F p r) (chi F c r)) (chi F c r),
              F.mul_assoc (chi F p r) (chi F c r) (chi F c r), chi_sq, f_mul_one]
      | m =>
        cases s₁₂₃ with | g _ => simp [isValidProd] at h123 | m =>
        cases s₄ with
        | g d =>
          cases s₃₄ with | g _ => simp [isValidProd] at h34 | m =>
          cases s₂₃₄ with | m => simp [isValidProd] at h234 | g r =>
          cases sOut with | g _ => simp [isValidProd] at hLout | m =>
          dsimp only [prodList]
          rw [listSum_map]
          have h1 : tyAlpha F τ .m .m .m (.g p) (.g r) .m = F.mul τ (chi F p r) := by
            simp [tyAlpha, isValidProd]
          have h2 : tyAlpha F τ (.g p) .m (.g d) .m .m .m = chi F p d := by
            simp [tyAlpha, isValidProd]
          rw [h1, h2]
          rw [listSum_single F v4List_nodup (v4_mem_list (v4add r d))]
          · have hr : v4add (v4add r d) d = r := by
              rw [v4add_assoc, v4add_self, v4add_zero_right]
            simp [tyAlpha, isValidProd, hr, F.one_mul]
            rw [chi_mul_right, F.mul_assoc τ (chi F p r) (chi F p d)]
          · intro x _ hne
            have hne2 : r ≠ v4add x d := by
              intro heq; apply hne; rw [heq, v4add_assoc, v4add_self, v4add_zero_right]
            simp [tyAlpha, isValidProd, hne2, f_zero_mul]
        | m =>
          cases s₃₄ with | m => simp [isValidProd] at h34 | g r =>
          cases s₂₃₄ with | g _ => simp [isValidProd] at h234 | m =>
          cases sOut with | m => simp [isValidProd] at hLout | g u =>
          dsimp only [prodList]
          rw [listSum_map]
          have hrew : ∀ x ∈ v4List,
              F.mul (tyAlpha F τ .m .m .m (.g x) (.g r) .m)
                (F.mul (tyAlpha F τ .m (.g x) .m .m .m (.g u))
                       (tyAlpha F τ .m .m .m (.g p) (.g x) .m)) =
              F.mul (F.mul τ (chi F (v4add p r) x)) (F.mul τ (chi F u x)) := by
            intro x _
            simp only [tyAlpha, isValidProd, Bool.and_self, ite_true]
            rw [chi_mul_left, chi_symm F u x, chi_symm F r x]
            rw [← F.mul_assoc (F.mul τ (chi F x r)),
                F.mul_assoc τ (chi F x r) (chi F x u),
                F.mul_comm (chi F x r) (chi F x u),
                ← F.mul_assoc τ (chi F x u) (chi F x r),
                F.mul_assoc (F.mul τ (chi F x u)) (chi F x r),
                ← F.mul_assoc (chi F x r) τ (chi F p x),
                F.mul_comm (chi F x r) τ,
                F.mul_assoc τ (chi F x r) (chi F p x),
                F.mul_comm (chi F x r) (chi F p x),
                ← F.mul_assoc τ (chi F p x) (chi F x r),
                F.mul_comm (F.mul τ (chi F x u)),
                F.mul_assoc τ (chi F p x) (chi F x r)]
          rw [listSum_congr F hrew, chi_ortho_pair F τ hτ (v4add p r) u]
          by_cases heq : u = v4add p r
          · subst heq
            simp [tyAlpha, isValidProd, F.one_mul]
          · have heq' : v4add p r ≠ u := fun h => heq h.symm
            simp [tyAlpha, isValidProd, heq, heq', f_zero_mul]


/-! ### Monoidal Category `TY(V_4, chi, tau)` via Non-Dependent Basis Trees -/

private inductive TYObj : Type
  | atom : TYSimple → TYObj
  | tens : TYObj → TYObj → TYObj

private abbrev TYIdx : TYObj → Type
  | .atom _ => PUnit
  | .tens X Y => TYIdx X × TYIdx Y × TYSimple

private def tyIdxDecEq : (X : TYObj) → DecidableEq (TYIdx X)
  | .atom _ => inferInstanceAs (DecidableEq PUnit)
  | .tens X Y =>
    letI := tyIdxDecEq X
    letI := tyIdxDecEq Y
    inferInstanceAs (DecidableEq (TYIdx X × TYIdx Y × TYSimple))

private instance (X : TYObj) : DecidableEq (TYIdx X) := tyIdxDecEq X

private def tyLabel : {X : TYObj} → TYIdx X → TYSimple
  | .atom s, _ => s
  | .tens _ _, (_, _, s) => s

private theorem tyLabel_atom (s : TYSimple) : tyLabel (X := .atom s) PUnit.unit = s := rfl
private theorem tyLabel_tens {X Y : TYObj} (p : TYIdx (.tens X Y)) :
    tyLabel (X := .tens X Y) p = p.2.2 := rfl

private def validIdx : {X : TYObj} → TYIdx X → Bool
  | .atom _, _ => true
  | .tens _ _, (i, j, s) => validIdx i && validIdx j && isValidProd (tyLabel i) (tyLabel j) s

private def enumIdx : (X : TYObj) → List (TYIdx X)
  | .atom _ => [PUnit.unit]
  | .tens X Y =>
    (enumIdx X).flatMap fun i =>
      (enumIdx Y).flatMap fun j =>
        (prodList (tyLabel i) (tyLabel j)).map fun s => (i, j, s)

private theorem mem_enumIdx_iff : ∀ {X : TYObj} (i : TYIdx X),
    i ∈ enumIdx X ↔ validIdx i = true
  | .atom _, PUnit.unit => ⟨fun _ => rfl, fun _ => List.Mem.head []⟩
  | .tens X Y, (i, j, s) => by
    change (i, j, s) ∈ ((enumIdx X).flatMap fun i' =>
      (enumIdx Y).flatMap fun j' =>
        (prodList (tyLabel i') (tyLabel j')).map fun s' => (i', j', s')) ↔
      (validIdx i && validIdx j && isValidProd (tyLabel i) (tyLabel j) s) = true
    rw [List.mem_flatMap]
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, Bool.and_eq_true]
    constructor
    · rintro ⟨i', hi', j', hj', s', hs', rfl, rfl, rfl⟩
      exact ⟨⟨(mem_enumIdx_iff i').mp hi', (mem_enumIdx_iff j').mp hj'⟩,
        (mem_prodList_iff _ _ _).mp hs'⟩
    · rintro ⟨⟨hi, hj⟩, hs⟩
      refine ⟨i, (mem_enumIdx_iff i).mpr hi, ?_⟩
      refine ⟨j, (mem_enumIdx_iff j).mpr hj, ?_⟩
      exact ⟨s, (mem_prodList_iff _ _ _).mpr hs, rfl, rfl, rfl⟩

private theorem enumIdx_nodup : ∀ X : TYObj, NoDupList (enumIdx X)
  | .atom _ => ⟨(fun h => nomatch h), trivial⟩
  | .tens X Y => by
    dsimp only [enumIdx]
    refine noDupList_flatMap (enumIdx_nodup X) ?_ ?_
    · intro i _
      refine noDupList_flatMap (enumIdx_nodup Y) ?_ ?_
      · intro j _
        exact noDupList_map (prodList_nodup (tyLabel i) (tyLabel j))
          (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
      · intro j₁ _ j₂ _ hne z hz₁ hz₂
        rcases List.mem_map.mp hz₁ with ⟨s₁, _, rfl⟩
        rcases List.mem_map.mp hz₂ with ⟨s₂, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · intro i₁ _ i₂ _ hne z hz₁ hz₂
      rcases List.mem_flatMap.mp hz₁ with ⟨j₁, _, hz₁'⟩
      rcases List.mem_map.mp hz₁' with ⟨s₁, _, rfl⟩
      rcases List.mem_flatMap.mp hz₂ with ⟨j₂, _, hz₂'⟩
      rcases List.mem_map.mp hz₂' with ⟨s₂, _, h⟩
      exact hne (Prod.mk.inj h).1.symm

private structure TYHom {K : Type u} (F : FieldData K) (X Y : TYObj) : Type u where
  entry : TYIdx Y → TYIdx X → K
  zero_of_ne : ∀ i j, tyLabel i ≠ tyLabel j → entry i j = F.zero
  zero_of_invalid_left : ∀ i j, validIdx i = false → entry i j = F.zero
  zero_of_invalid_right : ∀ i j, validIdx j = false → entry i j = F.zero

private theorem tyHom_ext {K : Type u} {F : FieldData K} {X Y : TYObj}
    {f g : TYHom F X Y} (h : ∀ i j, f.entry i j = g.entry i j) : f = g := by
  cases f; cases g
  simp only [TYHom.mk.injEq]
  funext i j
  exact h i j

private theorem tyHom_entry_eq_zero_of_not_valid_left {K : Type u} {F : FieldData K}
    {X Y : TYObj} (f : TYHom F X Y) {i : TYIdx Y} {j : TYIdx X} (h : validIdx i ≠ true) :
    f.entry i j = F.zero := by
  cases hv : validIdx i
  · exact f.zero_of_invalid_left i j hv
  · exact (h hv).elim

private theorem tyHom_entry_eq_zero_of_not_valid_right {K : Type u} {F : FieldData K}
    {X Y : TYObj} (f : TYHom F X Y) {i : TYIdx Y} {j : TYIdx X} (h : validIdx j ≠ true) :
    f.entry i j = F.zero := by
  cases hv : validIdx j
  · exact f.zero_of_invalid_right i j hv
  · exact (h hv).elim

private def tyId {K : Type u} (F : FieldData K) (X : TYObj) : TYHom F X X where
  entry i j := if i = j ∧ validIdx i = true then F.one else F.zero
  zero_of_ne i j hne := by
    split
    · next h => exact (hne (congrArg tyLabel h.1)).elim
    · rfl
  zero_of_invalid_left i j h := by simp [h]
  zero_of_invalid_right i j h := by
    split
    · next h' => rw [← h'.1] at h; rw [h] at h'; exact absurd h'.2 (by decide)
    · rfl

private def tyComp {K : Type u} (F : FieldData K) {X Y Z : TYObj}
    (g : TYHom F Y Z) (f : TYHom F X Y) : TYHom F X Z where
  entry i k := listSum F (enumIdx Y) (fun j => F.mul (g.entry i j) (f.entry j k))
  zero_of_ne i k hne := listSum_zero F (fun j _ => by
    by_cases hij : tyLabel i = tyLabel j
    · rw [f.zero_of_ne j k (fun hjk => hne (hij.trans hjk)), f_mul_zero]
    · rw [g.zero_of_ne i j hij, f_zero_mul])
  zero_of_invalid_left i k h := listSum_zero F (fun j _ => by
    rw [g.zero_of_invalid_left i j h, f_zero_mul])
  zero_of_invalid_right i k h := listSum_zero F (fun j _ => by
    rw [f.zero_of_invalid_right j k h, f_mul_zero])

private def tyTensorHom {K : Type u} (F : FieldData K) {X₁ Y₁ X₂ Y₂ : TYObj}
    (f : TYHom F X₁ Y₁) (g : TYHom F X₂ Y₂) : TYHom F (.tens X₁ X₂) (.tens Y₁ Y₂) where
  entry
    | (i₂, j₂, s₂), (i₁, j₁, s₁) =>
      if s₂ = s₁ ∧ validIdx (X := .tens Y₁ Y₂) (i₂, j₂, s₂) = true ∧
         validIdx (X := .tens X₁ X₂) (i₁, j₁, s₁) = true
      then F.mul (f.entry i₂ i₁) (g.entry j₂ j₁) else F.zero
  zero_of_ne := by
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩ hne
    simp only [tyLabel] at hne
    simp [hne]
  zero_of_invalid_left := by
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩ h
    simp [h]
  zero_of_invalid_right := by
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩ h
    simp [h]

private def tyAssoc {K : Type u} (F : FieldData K) (τ : K) (X Y Z : TYObj) :
    TYHom F (.tens (.tens X Y) Z) (.tens X (.tens Y Z)) where
  entry
    | (i', (j', k', s₂₃), sOut'), ((i, j, s₁₂), k, sOut) =>
      if i' = i ∧ j' = j ∧ k' = k ∧ sOut' = sOut ∧
         validIdx i = true ∧ validIdx j = true ∧ validIdx k = true
      then tyAlpha F τ (tyLabel i) (tyLabel j) (tyLabel k) s₁₂ s₂₃ sOut else F.zero
  zero_of_ne := by
    rintro ⟨i', ⟨j', k', s₂₃⟩, sOut'⟩ ⟨⟨i, j, s₁₂⟩, k, sOut⟩ hne
    simp only [tyLabel] at hne
    simp [hne]
  zero_of_invalid_left := by
    rintro ⟨i', ⟨j', k', s₂₃⟩, sOut'⟩ ⟨⟨i, j, s₁₂⟩, k, sOut⟩ h
    dsimp only
    split
    · next hc =>
      rcases hc with ⟨rfl, rfl, rfl, rfl, hi, hj, hk⟩
      simp only [validIdx, hi, hj, hk, Bool.true_and, Bool.and_true,
        Bool.and_eq_false_iff] at h
      dsimp only [tyLabel] at h
      dsimp only [tyAlpha]
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨_, h2⟩, _⟩, h4⟩
        dsimp only [tyLabel] at h2 h4
        rcases h with h | h <;> simp [h2, h4] at h
      · rfl
    · rfl
  zero_of_invalid_right := by
    rintro ⟨i', ⟨j', k', s₂₃⟩, sOut'⟩ ⟨⟨i, j, s₁₂⟩, k, sOut⟩ h
    dsimp only
    split
    · next hc =>
      rcases hc with ⟨rfl, rfl, rfl, rfl, hi, hj, hk⟩
      simp only [validIdx, hi, hj, hk, Bool.true_and, Bool.and_true,
        Bool.and_eq_false_iff] at h
      dsimp only [tyLabel] at h
      dsimp only [tyAlpha]
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨h1, _⟩, h3⟩, _⟩
        dsimp only [tyLabel] at h1 h3
        rcases h with h | h <;> simp [h1, h3] at h
      · rfl
    · rfl

private def tyAssocInv {K : Type u} (F : FieldData K) (τ : K) (X Y Z : TYObj) :
    TYHom F (.tens X (.tens Y Z)) (.tens (.tens X Y) Z) where
  entry
    | ((i, j, s₁₂), k, sOut), (i', (j', k', s₂₃), sOut') =>
      if i' = i ∧ j' = j ∧ k' = k ∧ sOut' = sOut ∧
         validIdx i = true ∧ validIdx j = true ∧ validIdx k = true
      then tyAlpha F τ (tyLabel i) (tyLabel j) (tyLabel k) s₁₂ s₂₃ sOut else F.zero
  zero_of_ne := by
    rintro ⟨⟨i, j, s₁₂⟩, k, sOut⟩ ⟨i', ⟨j', k', s₂₃⟩, sOut'⟩ hne
    simp only [tyLabel] at hne
    have hne' : sOut' ≠ sOut := fun h => hne h.symm
    simp [hne']
  zero_of_invalid_left := by
    rintro ⟨⟨i, j, s₁₂⟩, k, sOut⟩ ⟨i', ⟨j', k', s₂₃⟩, sOut'⟩ h
    dsimp only
    split
    · next hc =>
      rcases hc with ⟨rfl, rfl, rfl, rfl, hi, hj, hk⟩
      simp only [validIdx, hi, hj, hk, Bool.true_and, Bool.and_true,
        Bool.and_eq_false_iff] at h
      dsimp only [tyLabel] at h
      dsimp only [tyAlpha]
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨h1, _⟩, h3⟩, _⟩
        dsimp only [tyLabel] at h1 h3
        rcases h with h | h <;> simp [h1, h3] at h
      · rfl
    · rfl
  zero_of_invalid_right := by
    rintro ⟨⟨i, j, s₁₂⟩, k, sOut⟩ ⟨i', ⟨j', k', s₂₃⟩, sOut'⟩ h
    dsimp only
    split
    · next hc =>
      rcases hc with ⟨rfl, rfl, rfl, rfl, hi, hj, hk⟩
      simp only [validIdx, hi, hj, hk, Bool.true_and, Bool.and_true,
        Bool.and_eq_false_iff] at h
      dsimp only [tyLabel] at h
      dsimp only [tyAlpha]
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨_, h2⟩, _⟩, h4⟩
        dsimp only [tyLabel] at h2 h4
        rcases h with h | h <;> simp [h2, h4] at h
      · rfl
    · rfl

private theorem isValidProd_one_left (s t : TYSimple) :
    isValidProd (.g v4zero) s t = decide (t = s) := by
  cases s <;> cases t <;> simp [isValidProd, v4add_zero_left]

private theorem isValidProd_one_right (s t : TYSimple) :
    isValidProd s (.g v4zero) t = decide (t = s) := by
  cases s <;> cases t <;> simp [isValidProd, v4add_zero_right]

private def tyLunit {K : Type u} (F : FieldData K) (X : TYObj) :
    TYHom F (.tens (.atom (.g v4zero)) X) X where
  entry
    | i, (PUnit.unit, j, s) =>
      if i = j ∧ s = tyLabel j ∧ validIdx j = true then F.one else F.zero
  zero_of_ne := by
    rintro i ⟨⟨⟩, j, s⟩ hne
    change tyLabel i ≠ s at hne
    dsimp only
    split
    · next h => exact (hne (by rw [h.1, h.2.1])).elim
    · rfl
  zero_of_invalid_left := by
    rintro i ⟨⟨⟩, j, s⟩ h
    dsimp only
    split
    · next h' => rw [h'.1] at h; rw [h] at h'; exact absurd h'.2.2 (by decide)
    · rfl
  zero_of_invalid_right := by
    rintro i ⟨⟨⟩, j, s⟩ h
    simp only [validIdx, tyLabel, Bool.true_and, isValidProd_one_left,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    dsimp only
    split
    · next h' =>
      rcases h with h | h
      · rw [h] at h'; exact absurd h'.2.2 (by decide)
      · exact (h h'.2.1).elim
    · rfl

private def tyLunitInv {K : Type u} (F : FieldData K) (X : TYObj) :
    TYHom F X (.tens (.atom (.g v4zero)) X) where
  entry
    | (PUnit.unit, j, s), i =>
      if i = j ∧ s = tyLabel j ∧ validIdx j = true then F.one else F.zero
  zero_of_ne := by
    rintro ⟨⟨⟩, j, s⟩ i hne
    change s ≠ tyLabel i at hne
    dsimp only
    split
    · next h => exact (hne (by rw [h.1, h.2.1])).elim
    · rfl
  zero_of_invalid_left := by
    rintro ⟨⟨⟩, j, s⟩ i h
    simp only [validIdx, tyLabel, Bool.true_and, isValidProd_one_left,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    dsimp only
    split
    · next h' =>
      rcases h with h | h
      · rw [h] at h'; exact absurd h'.2.2 (by decide)
      · exact (h h'.2.1).elim
    · rfl
  zero_of_invalid_right := by
    rintro ⟨⟨⟩, j, s⟩ i h
    dsimp only
    split
    · next h' => rw [h'.1] at h; rw [h] at h'; exact absurd h'.2.2 (by decide)
    · rfl

private def tyRunit {K : Type u} (F : FieldData K) (X : TYObj) :
    TYHom F (.tens X (.atom (.g v4zero))) X where
  entry
    | i, (j, PUnit.unit, s) =>
      if i = j ∧ s = tyLabel j ∧ validIdx j = true then F.one else F.zero
  zero_of_ne := by
    rintro i ⟨j, ⟨⟩, s⟩ hne
    change tyLabel i ≠ s at hne
    dsimp only
    split
    · next h => exact (hne (by rw [h.1, h.2.1])).elim
    · rfl
  zero_of_invalid_left := by
    rintro i ⟨j, ⟨⟩, s⟩ h
    dsimp only
    split
    · next h' => rw [h'.1] at h; rw [h] at h'; exact absurd h'.2.2 (by decide)
    · rfl
  zero_of_invalid_right := by
    rintro i ⟨j, ⟨⟩, s⟩ h
    simp only [validIdx, tyLabel, Bool.and_true, isValidProd_one_right,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    dsimp only
    split
    · next h' =>
      rcases h with h | h
      · rw [h] at h'; exact absurd h'.2.2 (by decide)
      · exact (h h'.2.1).elim
    · rfl

private def tyRunitInv {K : Type u} (F : FieldData K) (X : TYObj) :
    TYHom F X (.tens X (.atom (.g v4zero))) where
  entry
    | (j, PUnit.unit, s), i =>
      if i = j ∧ s = tyLabel j ∧ validIdx j = true then F.one else F.zero
  zero_of_ne := by
    rintro ⟨j, ⟨⟩, s⟩ i hne
    change s ≠ tyLabel i at hne
    dsimp only
    split
    · next h => exact (hne (by rw [h.1, h.2.1])).elim
    · rfl
  zero_of_invalid_left := by
    rintro ⟨j, ⟨⟩, s⟩ i h
    simp only [validIdx, tyLabel, Bool.and_true, isValidProd_one_right,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    dsimp only
    split
    · next h' =>
      rcases h with h | h
      · rw [h] at h'; exact absurd h'.2.2 (by decide)
      · exact (h h'.2.1).elim
    · rfl
  zero_of_invalid_right := by
    rintro ⟨j, ⟨⟩, s⟩ i h
    dsimp only
    split
    · next h' => rw [h'.1] at h; rw [h] at h'; exact absurd h'.2.2 (by decide)
    · rfl

private def tyCat {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one) :
    KLinMonoidalCat.{u, u} F where
  Obj := ULift.{u} TYObj
  Hom X Y := TYHom F X.down Y.down
  id X := tyId F X.down
  comp g f := tyComp F g f
  id_comp := by
    rintro ⟨X⟩ ⟨Y⟩ f
    apply tyHom_ext; intro i k
    dsimp only [tyComp, tyId]
    by_cases hi : validIdx i = true
    · rw [listSum_single F (enumIdx_nodup Y) ((mem_enumIdx_iff i).mpr hi)]
      · simp only [hi, and_self, ite_true, F.one_mul]
      · intro j _ hji
        have hij : i ≠ j := fun h => hji h.symm
        simp only [hij, false_and, ite_false, f_zero_mul]
    · rw [tyHom_entry_eq_zero_of_not_valid_left f hi]
      exact listSum_zero F (fun j _ => by rw [if_neg (fun h => hi h.2), f_zero_mul])
  comp_id := by
    rintro ⟨X⟩ ⟨Y⟩ f
    apply tyHom_ext; intro i k
    dsimp only [tyComp, tyId]
    by_cases hk : validIdx k = true
    · rw [listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff k).mpr hk)]
      · simp only [hk, and_self, ite_true, f_mul_one]
      · intro j _ hjk
        simp only [hjk, false_and, ite_false, f_mul_zero]
    · rw [tyHom_entry_eq_zero_of_not_valid_right f hk]
      exact listSum_zero F (fun j _ => by
        by_cases hjk : j = k
        · subst hjk; rw [if_neg (fun h => hk h.2), f_mul_zero]
        · simp only [hjk, false_and, ite_false, f_mul_zero])
  comp_assoc := by
    rintro ⟨W⟩ ⟨X⟩ ⟨Y⟩ ⟨Z⟩ h g f
    apply tyHom_ext; intro i l
    dsimp only [tyComp]
    have hL : listSum F (enumIdx X)
        (fun j => F.mul (listSum F (enumIdx Y) (fun k => F.mul (h.entry i k) (g.entry k j))) (f.entry j l)) =
        listSum F (enumIdx X)
        (fun j => listSum F (enumIdx Y) (fun k => F.mul (h.entry i k) (F.mul (g.entry k j) (f.entry j l)))) := by
      refine listSum_congr F (fun j _ => ?_)
      rw [listSum_mul_right]
      exact listSum_congr F (fun k _ => F.mul_assoc _ _ _)
    have hR : listSum F (enumIdx Y)
        (fun k => F.mul (h.entry i k) (listSum F (enumIdx X) (fun j => F.mul (g.entry k j) (f.entry j l)))) =
        listSum F (enumIdx Y)
        (fun k => listSum F (enumIdx X) (fun j => F.mul (h.entry i k) (F.mul (g.entry k j) (f.entry j l)))) :=
      listSum_congr F (fun k _ => listSum_mul_left F _ _ _)
    rw [hL, hR, listSum_comm]
  hzero X Y := {
    entry := fun _ _ => F.zero
    zero_of_ne := fun _ _ _ => rfl
    zero_of_invalid_left := fun _ _ _ => rfl
    zero_of_invalid_right := fun _ _ _ => rfl }
  hadd f g := {
    entry := fun i j => F.add (f.entry i j) (g.entry i j)
    zero_of_ne := fun i j h => by rw [f.zero_of_ne i j h, g.zero_of_ne i j h, F.zero_add]
    zero_of_invalid_left := fun i j h => by
      rw [f.zero_of_invalid_left i j h, g.zero_of_invalid_left i j h, F.zero_add]
    zero_of_invalid_right := fun i j h => by
      rw [f.zero_of_invalid_right i j h, g.zero_of_invalid_right i j h, F.zero_add] }
  hneg f := {
    entry := fun i j => F.neg (f.entry i j)
    zero_of_ne := fun i j h => by rw [f.zero_of_ne i j h, f_neg_zero]
    zero_of_invalid_left := fun i j h => by rw [f.zero_of_invalid_left i j h, f_neg_zero]
    zero_of_invalid_right := fun i j h => by rw [f.zero_of_invalid_right i j h, f_neg_zero] }
  smul c f := {
    entry := fun i j => F.mul c (f.entry i j)
    zero_of_ne := fun i j h => by rw [f.zero_of_ne i j h, f_mul_zero]
    zero_of_invalid_left := fun i j h => by rw [f.zero_of_invalid_left i j h, f_mul_zero]
    zero_of_invalid_right := fun i j h => by rw [f.zero_of_invalid_right i j h, f_mul_zero] }
  hadd_assoc f g h := tyHom_ext (fun i j => F.add_assoc _ _ _)
  hadd_comm f g := tyHom_ext (fun i j => F.add_comm _ _)
  hzero_add f := tyHom_ext (fun i j => F.zero_add _)
  hadd_left_neg f := tyHom_ext (fun i j => F.add_left_neg _)
  one_smul f := tyHom_ext (fun i j => F.one_mul _)
  mul_smul c₁ c₂ f := tyHom_ext (fun i j => F.mul_assoc _ _ _)
  smul_add c f g := tyHom_ext (fun i j => F.left_distrib _ _ _)
  add_smul c₁ c₂ f := tyHom_ext (fun i j => f_right_distrib F _ _ _)
  comp_add_left g₁ g₂ f := tyHom_ext (fun i k => by
    dsimp only [tyComp]
    rw [← listSum_add]
    exact listSum_congr F (fun j _ => f_right_distrib F _ _ _))
  comp_add_right g f₁ f₂ := tyHom_ext (fun i k => by
    dsimp only [tyComp]
    rw [← listSum_add]
    exact listSum_congr F (fun j _ => F.left_distrib _ _ _))
  comp_smul_left c g f := tyHom_ext (fun i k => by
    dsimp only [tyComp]
    rw [listSum_mul_left]
    exact listSum_congr F (fun j _ => F.mul_assoc _ _ _))
  comp_smul_right c g f := tyHom_ext (fun i k => by
    dsimp only [tyComp]
    rw [listSum_mul_left]
    exact listSum_congr F (fun j _ => by
      rw [← F.mul_assoc, F.mul_comm (g.entry i j) c, F.mul_assoc]))
  one := ULift.up (.atom (.g v4zero))
  tensorObj X Y := ULift.up (.tens X.down Y.down)
  tensorHom f g := tyTensorHom F f g
  tensor_id := by
    rintro ⟨X⟩ ⟨Y⟩
    apply tyHom_ext
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩
    dsimp only [tyTensorHom, tyId]
    by_cases h : (i₂, j₂, s₂) = (i₁, j₁, s₁) ∧ validIdx (X := .tens X Y) (i₂, j₂, s₂) = true
    · rcases h with ⟨heq, hv⟩
      have hi : i₂ = i₁ := (Prod.mk.inj heq).1
      have hj : j₂ = j₁ := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hs : s₂ = s₁ := (Prod.mk.inj (Prod.mk.inj heq).2).2
      subst hi; subst hj; subst hs
      have hvi : validIdx i₂ = true := by
        simp only [validIdx, Bool.and_eq_true] at hv; exact hv.1.1
      have hvj : validIdx j₂ = true := by
        simp only [validIdx, Bool.and_eq_true] at hv; exact hv.1.2
      rw [if_pos ⟨rfl, hv, hv⟩, if_pos ⟨rfl, hvi⟩, if_pos ⟨rfl, hvj⟩,
          F.one_mul, if_pos ⟨rfl, hv⟩]
    · erw [if_neg h]
      split
      · next hc =>
        rcases hc with ⟨hs, hv₂, _⟩
        by_cases hi : i₂ = i₁
        · by_cases hj : j₂ = j₁
          · exfalso; apply h; exact ⟨by rw [hi, hj, hs], hv₂⟩
          · simp only [hj, false_and, ite_false, f_mul_zero]
        · simp only [hi, false_and, ite_false, f_zero_mul]
      · rfl
  tensor_comp := by
    rintro ⟨X₁⟩ ⟨Y₁⟩ ⟨Z₁⟩ ⟨X₂⟩ ⟨Y₂⟩ ⟨Z₂⟩ g₁ f₁ g₂ f₂
    apply tyHom_ext
    rintro ⟨i₃, j₃, s₃⟩ ⟨i₁, j₁, s₁⟩
    dsimp only [tyComp]
    change (if s₃ = s₁ ∧ validIdx (X := .tens Z₁ Z₂) (i₃, j₃, s₃) = true ∧
        validIdx (X := .tens X₁ X₂) (i₁, j₁, s₁) = true
      then F.mul (listSum F (enumIdx Y₁) (fun i₂ => F.mul (g₁.entry i₃ i₂) (f₁.entry i₂ i₁)))
                 (listSum F (enumIdx Y₂) (fun j₂ => F.mul (g₂.entry j₃ j₂) (f₂.entry j₂ j₁)))
      else F.zero) = _
    by_cases hok : s₃ = s₁ ∧ validIdx (X := .tens Z₁ Z₂) (i₃, j₃, s₃) = true ∧
        validIdx (X := .tens X₁ X₂) (i₁, j₁, s₁) = true
    · rcases hok with ⟨rfl, hv₃, hv₁⟩
      rw [if_pos ⟨rfl, hv₃, hv₁⟩]
      symm
      dsimp only [enumIdx]
      rw [listSum_flatMap]
      have hinner : ∀ i₂ ∈ enumIdx Y₁,
          listSum F ((enumIdx Y₂).flatMap fun j₂ =>
            (prodList (tyLabel i₂) (tyLabel j₂)).map fun s₂ => (i₂, j₂, s₂))
            (fun mid => F.mul ((tyTensorHom F g₁ g₂).entry (i₃, j₃, s₃) mid)
                              ((tyTensorHom F f₁ f₂).entry mid (i₁, j₁, s₃))) =
          listSum F (enumIdx Y₂) (fun j₂ =>
            F.mul (F.mul (g₁.entry i₃ i₂) (g₂.entry j₃ j₂))
                  (F.mul (f₁.entry i₂ i₁) (f₂.entry j₂ j₁))) := by
        intro i₂ hi₂
        rw [listSum_flatMap]
        refine listSum_congr F (fun j₂ hj₂ => ?_)
        erw [listSum_map]
        by_cases hvalid : isValidProd (tyLabel i₂) (tyLabel j₂) s₃ = true
        · rw [listSum_single F (prodList_nodup (tyLabel i₂) (tyLabel j₂))
                ((mem_prodList_iff _ _ _).mpr hvalid)]
          · have hvm : validIdx (X := .tens Y₁ Y₂) (i₂, j₂, s₃) = true := by
              simp only [validIdx, (mem_enumIdx_iff i₂).mp hi₂, (mem_enumIdx_iff j₂).mp hj₂,
                hvalid, Bool.and_self]
            dsimp only [tyTensorHom]
            simp only [hv₃, hv₁, hvm, and_self, ite_true]
          · intro s₂ _ hne
            have hne' : s₃ ≠ s₂ := fun h => hne h.symm
            dsimp only [tyTensorHom]
            simp only [hne', false_and, ite_false, f_zero_mul]
        · have hzeroR : F.mul (F.mul (g₁.entry i₃ i₂) (g₂.entry j₃ j₂))
              (F.mul (f₁.entry i₂ i₁) (f₂.entry j₂ j₁)) = F.zero := by
            by_cases hli : tyLabel i₃ = tyLabel i₂
            · by_cases hlj : tyLabel j₃ = tyLabel j₂
              · exfalso; apply hvalid
                simp only [validIdx, Bool.and_eq_true] at hv₃
                rw [← hli, ← hlj]; exact hv₃.2
              · rw [g₂.zero_of_ne j₃ j₂ hlj, f_mul_zero, f_zero_mul]
            · rw [g₁.zero_of_ne i₃ i₂ hli, f_zero_mul, f_zero_mul]
          rw [hzeroR]
          refine listSum_zero F (fun s₂ hs₂ => ?_)
          have hne : s₃ ≠ s₂ := fun h => hvalid (h ▸ (mem_prodList_iff _ _ _).mp hs₂)
          dsimp only [tyTensorHom]
          simp only [hne, false_and, ite_false, f_zero_mul]
      erw [listSum_congr F hinner]
      symm
      rw [listSum_mul_right]
      refine listSum_congr F (fun i₂ _ => ?_)
      rw [listSum_mul_left]
      refine listSum_congr F (fun j₂ _ => ?_)
      rw [F.mul_assoc (g₁.entry i₃ i₂) (f₁.entry i₂ i₁),
          ← F.mul_assoc (f₁.entry i₂ i₁) (g₂.entry j₃ j₂),
          F.mul_comm (f₁.entry i₂ i₁) (g₂.entry j₃ j₂),
          F.mul_assoc (g₂.entry j₃ j₂) (f₁.entry i₂ i₁),
          ← F.mul_assoc (g₁.entry i₃ i₂) (g₂.entry j₃ j₂)]
    · simp only [hok, ite_false]
      symm
      refine listSum_zero F (fun mid _ => ?_)
      rcases mid with ⟨i₂, j₂, s₂⟩
      dsimp only [tyTensorHom]
      by_cases h1 : s₃ = s₂ ∧ validIdx (X := .tens Z₁ Z₂) (i₃, j₃, s₃) = true ∧
          validIdx (X := .tens Y₁ Y₂) (i₂, j₂, s₂) = true
      · have h2 : ¬(s₂ = s₁ ∧ validIdx (X := .tens Y₁ Y₂) (i₂, j₂, s₂) = true ∧
            validIdx (X := .tens X₁ X₂) (i₁, j₁, s₁) = true) := by
          rintro ⟨h21, _, h23⟩
          exact hok ⟨h1.1.trans h21, h1.2.1, h23⟩
        simp only [h2, ite_false, f_mul_zero]
      · simp only [h1, ite_false, f_zero_mul]
  tensor_add_left f₁ f₂ g := tyHom_ext (by
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩
    dsimp only [tyTensorHom]
    split
    · exact f_right_distrib F _ _ _
    · exact (F.zero_add F.zero).symm)
  tensor_add_right f g₁ g₂ := tyHom_ext (by
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩
    dsimp only [tyTensorHom]
    split
    · exact F.left_distrib _ _ _
    · exact (F.zero_add F.zero).symm)
  tensor_smul_left c f g := tyHom_ext (by
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩
    dsimp only [tyTensorHom]
    split
    · exact F.mul_assoc _ _ _
    · exact (f_mul_zero F c).symm)
  tensor_smul_right c f g := tyHom_ext (by
    rintro ⟨i₂, j₂, s₂⟩ ⟨i₁, j₁, s₁⟩
    dsimp only [tyTensorHom]
    split
    · rw [← F.mul_assoc, F.mul_comm (f.entry i₂ i₁) c, F.mul_assoc]
    · exact (f_mul_zero F c).symm)
  assoc X Y Z := tyAssoc F τ X.down Y.down Z.down
  assocInv X Y Z := tyAssocInv F τ X.down Y.down Z.down
  assoc_inv_l := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    apply tyHom_ext
    rintro ⟨⟨i₂, j₂, s₁₂'⟩, k₂, sOut₂⟩ ⟨⟨i₁, j₁, s₁₂⟩, k₁, sOut₁⟩
    dsimp only [tyComp, tyId]
    by_cases hbase : i₂ = i₁ ∧ j₂ = j₁ ∧ k₂ = k₁ ∧ sOut₂ = sOut₁ ∧
        validIdx (X := .tens (.tens X Y) Z) ((i₂, j₂, s₁₂'), k₂, sOut₂) = true ∧
        validIdx (X := .tens (.tens X Y) Z) ((i₁, j₁, s₁₂), k₁, sOut₁) = true
    · rcases hbase with ⟨rfl, rfl, rfl, rfl, hv₂, hv₁⟩
      simp only [validIdx, tyLabel_tens, Bool.and_eq_true] at hv₂ hv₁
      rcases hv₂ with ⟨⟨⟨⟨hi, hj⟩, h12'⟩, hk⟩, hout'⟩
      rcases hv₁ with ⟨⟨⟨⟨_, _⟩, h12⟩, _⟩, hout⟩
      dsimp only [enumIdx]
      rw [listSum_flatMap, listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff i₂).mpr hi)]
      · rw [listSum_flatMap, listSum_flatMap,
            listSum_single F (enumIdx_nodup Y) ((mem_enumIdx_iff j₂).mpr hj)]
        · rw [listSum_flatMap, listSum_single F (enumIdx_nodup Z) ((mem_enumIdx_iff k₂).mpr hk)]
          · erw [listSum_map]
            have hinner : ∀ sR ∈ prodList (tyLabel j₂) (tyLabel k₂),
                listSum F ((prodList (tyLabel i₂) sR).map fun sO => (i₂, (j₂, k₂, sR), sO))
                  (fun mid => F.mul ((tyAssocInv F τ X Y Z).entry ((i₂, j₂, s₁₂'), k₂, sOut₂) mid)
                                    ((tyAssoc F τ X Y Z).entry mid ((i₂, j₂, s₁₂), k₂, sOut₂))) =
                F.mul (tyAlpha F τ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) s₁₂' sR sOut₂)
                      (tyAlpha F τ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) s₁₂ sR sOut₂) := by
              intro sR _
              erw [listSum_map]
              by_cases hvalid : isValidProd (tyLabel i₂) sR sOut₂ = true
              · rw [listSum_single F (prodList_nodup (tyLabel i₂) sR)
                      ((mem_prodList_iff _ _ _).mpr hvalid)]
                · dsimp only [tyAssocInv, tyAssoc]
                  simp only [hi, hj, hk, and_self, ite_true]
                · intro sO _ hne
                  dsimp only [tyAssocInv, tyAssoc]
                  simp only [hne, false_and, and_false, ite_false, f_zero_mul]
              · have h0 : tyAlpha F τ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) s₁₂' sR sOut₂ = F.zero := by
                  dsimp [tyAlpha]; simp [hvalid]
                rw [h0, f_zero_mul]
                refine listSum_zero F (fun sO hsO => ?_)
                have hne : sO ≠ sOut₂ := fun h => hvalid (h ▸ (mem_prodList_iff _ _ _).mp hsO)
                dsimp only [tyAssocInv, tyAssoc]
                simp only [hne, false_and, and_false, ite_false, f_zero_mul]
            erw [listSum_congr F hinner]
            rw [tyAlpha_inv F τ hτ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) s₁₂ s₁₂' sOut₂
                  h12 h12' hout hout']
            by_cases hs : s₁₂' = s₁₂
            · subst hs
              simp only [validIdx, tyLabel_tens, hi, hj, hk, h12, hout, Bool.and_self, and_self, ite_true]
            · have hne : ((i₂, j₂, s₁₂'), k₂, sOut₂) ≠ ((i₂, j₂, s₁₂), k₂, sOut₂) :=
                fun h => hs (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2
              simp only [hs, hne, false_and, ite_false]
          · intro k' _ hk'
            erw [listSum_map]
            refine listSum_zero F (fun sR _ => ?_)
            erw [listSum_map]
            refine listSum_zero F (fun sO _ => ?_)
            dsimp only [tyAssocInv, tyAssoc]
            simp only [hk', false_and, and_false, ite_false, f_zero_mul]
        · intro j' _ hj'
          rw [listSum_flatMap]
          refine listSum_zero F (fun k' _ => ?_)
          erw [listSum_map]
          refine listSum_zero F (fun sR _ => ?_)
          erw [listSum_map]
          refine listSum_zero F (fun sO _ => ?_)
          dsimp only [tyAssocInv, tyAssoc]
          simp only [hj', false_and, and_false, ite_false, f_zero_mul]
      · intro i' _ hi'
        rw [listSum_flatMap]
        refine listSum_zero F (fun mid _ => ?_)
        rcases mid with ⟨j', k', sR⟩
        erw [listSum_map]
        refine listSum_zero F (fun sO _ => ?_)
        dsimp only [tyAssocInv, tyAssoc]
        simp only [hi', false_and, ite_false, f_zero_mul]
    · have hId0 : (if ((i₂, j₂, s₁₂'), k₂, sOut₂) = ((i₁, j₁, s₁₂), k₁, sOut₁) ∧
          validIdx (X := .tens (.tens X Y) Z) ((i₂, j₂, s₁₂'), k₂, sOut₂) = true
          then F.one else F.zero) = F.zero := by
        split
        · next h =>
          rcases h with ⟨heq, hv⟩
          exfalso; apply hbase
          have h1 := Prod.mk.inj heq
          have h2 := Prod.mk.inj h1.1
          have h3 := Prod.mk.inj h2.2
          have h4 := Prod.mk.inj h1.2
          exact ⟨h2.1, h3.1, h4.1, h4.2, hv, heq ▸ hv⟩
        · rfl
      erw [hId0]
      refine listSum_zero F (fun mid _ => ?_)
      rcases mid with ⟨i', ⟨j', k', sR⟩, sO⟩
      by_cases h1 : i' = i₂ ∧ j' = j₂ ∧ k' = k₂ ∧ sO = sOut₂ ∧
          validIdx i₂ = true ∧ validIdx j₂ = true ∧ validIdx k₂ = true
      · rcases h1 with ⟨rfl, rfl, rfl, rfl, hi, hj, hk⟩
        by_cases h2 : i' = i₁ ∧ j' = j₁ ∧ k' = k₁ ∧ sO = sOut₁ ∧
            validIdx i₁ = true ∧ validIdx j₁ = true ∧ validIdx k₁ = true
        · rcases h2 with ⟨rfl, rfl, rfl, rfl, _, _, _⟩
          by_cases hv₂ : validIdx (X := .tens (.tens X Y) Z) ((i', j', s₁₂'), k', sO) = true
          · by_cases hv₁ : validIdx (X := .tens (.tens X Y) Z) ((i', j', s₁₂), k', sO) = true
            · exact (hbase ⟨rfl, rfl, rfl, rfl, hv₂, hv₁⟩).elim
            · erw [tyHom_entry_eq_zero_of_not_valid_right (tyAssoc F τ X Y Z) hv₁]; exact f_mul_zero F _
          · erw [tyHom_entry_eq_zero_of_not_valid_left (tyAssocInv F τ X Y Z) hv₂]; exact f_zero_mul F _
        · dsimp only [tyAssoc]; simp only [h2, ite_false, f_mul_zero]
      · dsimp only [tyAssocInv]; simp only [h1, ite_false, f_zero_mul]
  assoc_inv_r := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    apply tyHom_ext
    rintro ⟨i₂, ⟨j₂, k₂, s₂₃'⟩, sOut₂⟩ ⟨i₁, ⟨j₁, k₁, s₂₃⟩, sOut₁⟩
    dsimp only [tyComp, tyId]
    by_cases hbase : i₂ = i₁ ∧ j₂ = j₁ ∧ k₂ = k₁ ∧ sOut₂ = sOut₁ ∧
        validIdx (X := .tens X (.tens Y Z)) (i₂, (j₂, k₂, s₂₃'), sOut₂) = true ∧
        validIdx (X := .tens X (.tens Y Z)) (i₁, (j₁, k₁, s₂₃), sOut₁) = true
    · rcases hbase with ⟨rfl, rfl, rfl, rfl, hv₂, hv₁⟩
      simp only [validIdx, tyLabel_tens, Bool.and_eq_true] at hv₂ hv₁
      rcases hv₂ with ⟨⟨hi, ⟨⟨hj, hk⟩, h23'⟩⟩, hout'⟩
      rcases hv₁ with ⟨⟨_, ⟨⟨_, _⟩, h23⟩⟩, hout⟩
      dsimp only [enumIdx]
      rw [listSum_flatMap, listSum_flatMap,
          listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff i₂).mpr hi)]
      · rw [listSum_flatMap, listSum_single F (enumIdx_nodup Y) ((mem_enumIdx_iff j₂).mpr hj)]
        · erw [listSum_map]
          have hinner : ∀ sL ∈ prodList (tyLabel i₂) (tyLabel j₂),
              listSum F ((enumIdx Z).flatMap fun k' =>
                (prodList sL (tyLabel k')).map fun sO => ((i₂, j₂, sL), k', sO))
                (fun mid => F.mul ((tyAssoc F τ X Y Z).entry (i₂, (j₂, k₂, s₂₃'), sOut₂) mid)
                                  ((tyAssocInv F τ X Y Z).entry mid (i₂, (j₂, k₂, s₂₃), sOut₂))) =
              F.mul (tyAlpha F τ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) sL s₂₃' sOut₂)
                    (tyAlpha F τ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) sL s₂₃ sOut₂) := by
            intro sL _
            rw [listSum_flatMap, listSum_single F (enumIdx_nodup Z) ((mem_enumIdx_iff k₂).mpr hk)]
            · erw [listSum_map]
              by_cases hvalid : isValidProd sL (tyLabel k₂) sOut₂ = true
              · rw [listSum_single F (prodList_nodup sL (tyLabel k₂))
                      ((mem_prodList_iff _ _ _).mpr hvalid)]
                · dsimp only [tyAssoc, tyAssocInv]
                  simp only [hi, hj, hk, and_self, ite_true]
                · intro sO _ hne
                  have hne' : sOut₂ ≠ sO := fun h => hne h.symm
                  dsimp only [tyAssoc, tyAssocInv]
                  simp only [hne', false_and, and_false, ite_false, f_zero_mul]
              · have h0 : tyAlpha F τ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) sL s₂₃' sOut₂ = F.zero := by
                  dsimp [tyAlpha]; simp [hvalid]
                rw [h0, f_zero_mul]
                refine listSum_zero F (fun sO hsO => ?_)
                have hne : sOut₂ ≠ sO := fun h => hvalid (h ▸ (mem_prodList_iff _ _ _).mp hsO)
                dsimp only [tyAssoc, tyAssocInv]
                simp only [hne, false_and, and_false, ite_false, f_zero_mul]
            · intro k' _ hk'
              have hk'' : k₂ ≠ k' := fun h => hk' h.symm
              erw [listSum_map]
              refine listSum_zero F (fun sO _ => ?_)
              dsimp only [tyAssoc, tyAssocInv]
              simp only [hk'', false_and, and_false, ite_false, f_zero_mul]
          erw [listSum_congr F hinner]
          rw [tyAlpha_inv_r F τ hτ (tyLabel i₂) (tyLabel j₂) (tyLabel k₂) s₂₃ s₂₃' sOut₂
                h23 h23' hout hout']
          by_cases hs : s₂₃' = s₂₃
          · subst hs
            simp only [validIdx, tyLabel_tens, hi, hj, hk, h23, hout, Bool.and_self, and_self, ite_true]
          · have hne : (i₂, (j₂, k₂, s₂₃'), sOut₂) ≠ (i₂, (j₂, k₂, s₂₃), sOut₂) :=
              fun h => hs (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2).2
            simp only [hs, hne, false_and, ite_false]
        · intro j' _ hj'
          have hj'' : j₂ ≠ j' := fun h => hj' h.symm
          erw [listSum_map]
          refine listSum_zero F (fun sL _ => ?_)
          rw [listSum_flatMap]
          refine listSum_zero F (fun k' _ => ?_)
          erw [listSum_map]
          refine listSum_zero F (fun sO _ => ?_)
          dsimp only [tyAssoc, tyAssocInv]
          simp only [hj'', false_and, and_false, ite_false, f_zero_mul]
      · intro i' _ hi'
        have hi'' : i₂ ≠ i' := fun h => hi' h.symm
        rw [listSum_flatMap]
        refine listSum_zero F (fun j' _ => ?_)
        erw [listSum_map]
        refine listSum_zero F (fun sL _ => ?_)
        rw [listSum_flatMap]
        refine listSum_zero F (fun k' _ => ?_)
        erw [listSum_map]
        refine listSum_zero F (fun sO _ => ?_)
        dsimp only [tyAssoc, tyAssocInv]
        simp only [hi'', false_and, ite_false, f_zero_mul]
    · have hId0 : (if (i₂, (j₂, k₂, s₂₃'), sOut₂) = (i₁, (j₁, k₁, s₂₃), sOut₁) ∧
          validIdx (X := .tens X (.tens Y Z)) (i₂, (j₂, k₂, s₂₃'), sOut₂) = true
          then F.one else F.zero) = F.zero := by
        split
        · next h =>
          rcases h with ⟨heq, hv⟩
          exfalso; apply hbase
          have h1 := Prod.mk.inj heq
          have h2 := Prod.mk.inj h1.2
          have h3 := Prod.mk.inj h2.1
          have h4 := Prod.mk.inj h3.2
          exact ⟨h1.1, h3.1, h4.1, h2.2, hv, heq ▸ hv⟩
        · rfl
      erw [hId0]
      refine listSum_zero F (fun mid _ => ?_)
      rcases mid with ⟨⟨i', j', sL⟩, k', sO⟩
      by_cases h1 : i₂ = i' ∧ j₂ = j' ∧ k₂ = k' ∧ sOut₂ = sO ∧
          validIdx i' = true ∧ validIdx j' = true ∧ validIdx k' = true
      · rcases h1 with ⟨rfl, rfl, rfl, rfl, hi, hj, hk⟩
        by_cases h2 : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ ∧ sOut₁ = sOut₂ ∧
            validIdx i₂ = true ∧ validIdx j₂ = true ∧ validIdx k₂ = true
        · rcases h2 with ⟨rfl, rfl, rfl, rfl, _, _, _⟩
          by_cases hv₂ : validIdx (X := .tens X (.tens Y Z)) (i₁, (j₁, k₁, s₂₃'), sOut₁) = true
          · by_cases hv₁ : validIdx (X := .tens X (.tens Y Z)) (i₁, (j₁, k₁, s₂₃), sOut₁) = true
            · exact (hbase ⟨rfl, rfl, rfl, rfl, hv₂, hv₁⟩).elim
            · erw [tyHom_entry_eq_zero_of_not_valid_right (tyAssocInv F τ X Y Z) hv₁]; exact f_mul_zero F _
          · erw [tyHom_entry_eq_zero_of_not_valid_left (tyAssoc F τ X Y Z) hv₂]; exact f_zero_mul F _
        · dsimp only [tyAssocInv]; simp only [h2, ite_false, f_mul_zero]
      · dsimp only [tyAssoc]; simp only [h1, ite_false, f_zero_mul]
  assoc_nat := by
    rintro ⟨X⟩ ⟨X'⟩ ⟨Y⟩ ⟨Y'⟩ ⟨Z⟩ ⟨Z'⟩ f g h
    apply tyHom_ext
    rintro ⟨i', ⟨j', k', s₂₃⟩, sOut'⟩ ⟨⟨i, j, s₁₂⟩, k, sOut⟩
    dsimp only [tyComp]
    by_cases hok : sOut' = sOut ∧
        validIdx (X := .tens X' (.tens Y' Z')) (i', (j', k', s₂₃), sOut') = true ∧
        validIdx (X := .tens (.tens X Y) Z) ((i, j, s₁₂), k, sOut) = true
    · rcases hok with ⟨rfl, hvR, hvL⟩
      simp only [validIdx, tyLabel_tens, Bool.and_eq_true] at hvR hvL
      rcases hvR with ⟨⟨hi', ⟨⟨hj', hk'⟩, h23'⟩⟩, hout'⟩
      rcases hvL with ⟨⟨⟨⟨hi, hj⟩, h12⟩, hk⟩, hout⟩
      by_cases hlbl : tyLabel i' = tyLabel i ∧ tyLabel j' = tyLabel j ∧ tyLabel k' = tyLabel k
      · rcases hlbl with ⟨hli, hlj, hlk⟩
        have hLHS : listSum F (enumIdx (.tens (.tens X' Y') Z'))
            (fun mid => F.mul ((tyAssoc F τ X' Y' Z').entry (i', (j', k', s₂₃), sOut') mid)
              ((tyTensorHom F (tyTensorHom F f g) h).entry mid ((i, j, s₁₂), k, sOut'))) =
            F.mul (tyAlpha F τ (tyLabel i') (tyLabel j') (tyLabel k') s₁₂ s₂₃ sOut')
              (F.mul (F.mul (f.entry i' i) (g.entry j' j)) (h.entry k' k)) := by
          have hvMid : validIdx (X := .tens (.tens X' Y') Z') ((i', j', s₁₂), k', sOut') = true := by
            simp [validIdx, tyLabel_tens, hi', hj', hk', hli, hlj, hlk, h12, hout]
          rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hvMid)]
          · dsimp only [tyAssoc, tyTensorHom]
            simp [validIdx, tyLabel_tens, hi', hj', hk', hi, hj, hk, hli, hlj, hlk, h12, hout]
          · intro mid _ hne
            rcases mid with ⟨⟨i₂, j₂, sL⟩, k₂, sO⟩
            by_cases hm : i' = i₂ ∧ j' = j₂ ∧ k' = k₂ ∧ sOut' = sO
            · rcases hm with ⟨rfl, rfl, rfl, rfl⟩
              have hsne : sL ≠ s₁₂ := fun hs => hne (by rw [hs])
              dsimp only [tyTensorHom]
              simp [hsne, f_mul_zero, f_zero_mul]
            · dsimp only [tyAssoc]
              have hm' : ¬(i' = i₂ ∧ j' = j₂ ∧ k' = k₂ ∧ sOut' = sO ∧
                  validIdx i₂ = true ∧ validIdx j₂ = true ∧ validIdx k₂ = true) :=
                fun hc => hm ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
              simp only [hm', ite_false, f_zero_mul]
        have hRHS : listSum F (enumIdx (.tens X (.tens Y Z)))
            (fun mid => F.mul ((tyTensorHom F f (tyTensorHom F g h)).entry (i', (j', k', s₂₃), sOut') mid)
              ((tyAssoc F τ X Y Z).entry mid ((i, j, s₁₂), k, sOut'))) =
            F.mul (F.mul (f.entry i' i) (F.mul (g.entry j' j) (h.entry k' k)))
              (tyAlpha F τ (tyLabel i) (tyLabel j) (tyLabel k) s₁₂ s₂₃ sOut') := by
          have hvMid : validIdx (X := .tens X (.tens Y Z)) (i, (j, k, s₂₃), sOut') = true := by
            simp [validIdx, tyLabel_tens, hi, hj, hk, ← hli, ← hlj, ← hlk, h23', hout']
          rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hvMid)]
          · dsimp only [tyAssoc, tyTensorHom]
            simp [validIdx, tyLabel_tens, hi', hj', hk', hi, hj, hk, ← hli, ← hlj, ← hlk, h23', hout']
          · intro mid _ hne
            rcases mid with ⟨i₂, ⟨j₂, k₂, sR⟩, sO⟩
            by_cases hm : i₂ = i ∧ j₂ = j ∧ k₂ = k ∧ sO = sOut'
            · rcases hm with ⟨rfl, rfl, rfl, rfl⟩
              have hsne : s₂₃ ≠ sR := fun hs => hne (by rw [hs])
              dsimp only [tyTensorHom]
              simp [hsne, f_mul_zero, f_zero_mul]
            · dsimp only [tyAssoc]
              have hm' : ¬(i₂ = i ∧ j₂ = j ∧ k₂ = k ∧ sO = sOut' ∧
                  validIdx i = true ∧ validIdx j = true ∧ validIdx k = true) :=
                fun hc => hm ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
              simp only [hm', ite_false, f_mul_zero]
        rw [hLHS, hRHS, hli, hlj, hlk, F.mul_assoc (f.entry i' i),
            F.mul_comm (tyAlpha F τ (tyLabel i) (tyLabel j) (tyLabel k) s₁₂ s₂₃ sOut')]
      · have hL0 : listSum F (enumIdx (.tens (.tens X' Y') Z'))
            (fun mid => F.mul ((tyAssoc F τ X' Y' Z').entry (i', (j', k', s₂₃), sOut') mid)
              ((tyTensorHom F (tyTensorHom F f g) h).entry mid ((i, j, s₁₂), k, sOut'))) = F.zero := by
          refine listSum_zero F (fun mid _ => ?_)
          rcases mid with ⟨⟨i₂, j₂, sL⟩, k₂, sO⟩
          by_cases hm : i' = i₂ ∧ j' = j₂ ∧ k' = k₂ ∧ sOut' = sO ∧
              validIdx i₂ = true ∧ validIdx j₂ = true ∧ validIdx k₂ = true
          · rcases hm with ⟨rfl, rfl, rfl, rfl, _, _, _⟩
            dsimp only [tyTensorHom]
            split
            · split
              · by_cases hli : tyLabel i' = tyLabel i
                · by_cases hlj : tyLabel j' = tyLabel j
                  · have hlk : tyLabel k' ≠ tyLabel k := fun hc => hlbl ⟨hli, hlj, hc⟩
                    rw [h.zero_of_ne k' k hlk, f_mul_zero, f_mul_zero]
                  · rw [g.zero_of_ne j' j hlj, f_mul_zero, f_zero_mul, f_mul_zero]
                · rw [f.zero_of_ne i' i hli, f_zero_mul, f_zero_mul, f_mul_zero]
              · rw [f_zero_mul, f_mul_zero]
            · rw [f_mul_zero]
          · dsimp only [tyAssoc]; simp only [hm, ite_false, f_zero_mul]
        have hR0 : listSum F (enumIdx (.tens X (.tens Y Z)))
            (fun mid => F.mul ((tyTensorHom F f (tyTensorHom F g h)).entry (i', (j', k', s₂₃), sOut') mid)
              ((tyAssoc F τ X Y Z).entry mid ((i, j, s₁₂), k, sOut'))) = F.zero := by
          refine listSum_zero F (fun mid _ => ?_)
          rcases mid with ⟨i₂, ⟨j₂, k₂, sR⟩, sO⟩
          by_cases hm : i₂ = i ∧ j₂ = j ∧ k₂ = k ∧ sO = sOut' ∧
              validIdx i = true ∧ validIdx j = true ∧ validIdx k = true
          · rcases hm with ⟨hi2, hj2, hk2, hsO, _, _, _⟩
            subst hi2; subst hj2; subst hk2; subst hsO
            dsimp only [tyTensorHom]
            split
            · split
              · by_cases hli : tyLabel i' = tyLabel i₂
                · by_cases hlj : tyLabel j' = tyLabel j₂
                  · have hlk : tyLabel k' ≠ tyLabel k₂ := fun hc => hlbl ⟨hli, hlj, hc⟩
                    rw [h.zero_of_ne k' k₂ hlk, f_mul_zero, f_mul_zero, f_zero_mul]
                  · rw [g.zero_of_ne j' j₂ hlj, f_zero_mul, f_mul_zero, f_zero_mul]
                · rw [f.zero_of_ne i' i₂ hli, f_zero_mul, f_zero_mul]
              · rw [f_mul_zero, f_zero_mul]
            · rw [f_zero_mul]
          · dsimp only [tyAssoc]; simp only [hm, ite_false, f_mul_zero]
        rw [hL0, hR0]
    · have hL0 : listSum F (enumIdx (.tens (.tens X' Y') Z'))
          (fun mid => F.mul ((tyAssoc F τ X' Y' Z').entry (i', (j', k', s₂₃), sOut') mid)
            ((tyTensorHom F (tyTensorHom F f g) h).entry mid ((i, j, s₁₂), k, sOut))) = F.zero := by
        refine listSum_zero F (fun mid _ => ?_)
        by_cases hvR : validIdx (X := .tens X' (.tens Y' Z')) (i', (j', k', s₂₃), sOut') = true
        · by_cases hvL : validIdx (X := .tens (.tens X Y) Z) ((i, j, s₁₂), k, sOut) = true
          · have hne : sOut' ≠ sOut := fun hs => hok ⟨hs, hvR, hvL⟩
            by_cases hm : tyLabel mid = sOut'
            · rw [(tyTensorHom F (tyTensorHom F f g) h).zero_of_ne mid ((i, j, s₁₂), k, sOut) (by
                change tyLabel mid ≠ sOut; rw [hm]; exact hne), f_mul_zero]
            · rw [(tyAssoc F τ X' Y' Z').zero_of_ne (i', (j', k', s₂₃), sOut') mid (by
                change sOut' ≠ tyLabel mid; exact fun hs => hm hs.symm), f_zero_mul]
          · rw [tyHom_entry_eq_zero_of_not_valid_right (tyTensorHom F (tyTensorHom F f g) h) hvL,
                f_mul_zero]
        · rw [tyHom_entry_eq_zero_of_not_valid_left (tyAssoc F τ X' Y' Z') hvR, f_zero_mul]
      have hR0 : listSum F (enumIdx (.tens X (.tens Y Z)))
          (fun mid => F.mul ((tyTensorHom F f (tyTensorHom F g h)).entry (i', (j', k', s₂₃), sOut') mid)
            ((tyAssoc F τ X Y Z).entry mid ((i, j, s₁₂), k, sOut))) = F.zero := by
        refine listSum_zero F (fun mid _ => ?_)
        by_cases hvR : validIdx (X := .tens X' (.tens Y' Z')) (i', (j', k', s₂₃), sOut') = true
        · by_cases hvL : validIdx (X := .tens (.tens X Y) Z) ((i, j, s₁₂), k, sOut) = true
          · have hne : sOut' ≠ sOut := fun hs => hok ⟨hs, hvR, hvL⟩
            by_cases hm : tyLabel mid = sOut'
            · rw [(tyAssoc F τ X Y Z).zero_of_ne mid ((i, j, s₁₂), k, sOut) (by
                change tyLabel mid ≠ sOut; rw [hm]; exact hne), f_mul_zero]
            · rw [(tyTensorHom F f (tyTensorHom F g h)).zero_of_ne (i', (j', k', s₂₃), sOut') mid (by
                change sOut' ≠ tyLabel mid; exact fun hs => hm hs.symm), f_zero_mul]
          · rw [tyHom_entry_eq_zero_of_not_valid_right (tyAssoc F τ X Y Z) hvL, f_mul_zero]
        · rw [tyHom_entry_eq_zero_of_not_valid_left (tyTensorHom F f (tyTensorHom F g h)) hvR,
              f_zero_mul]
      rw [hL0, hR0]
  lunit X := tyLunit F X.down
  lunitInv X := tyLunitInv F X.down
  lunit_inv_l := by
    rintro ⟨X⟩
    apply tyHom_ext
    rintro ⟨⟨⟩, j₂, s₂⟩ ⟨⟨⟩, j₁, s₁⟩
    dsimp only [tyComp, tyLunitInv, tyLunit, tyId]
    by_cases hok : j₂ = j₁ ∧ s₂ = tyLabel j₂ ∧ s₁ = tyLabel j₁ ∧ validIdx j₂ = true
    · rcases hok with ⟨rfl, rfl, rfl, hj⟩
      rw [listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff j₂).mpr hj)]
      · have hv : validIdx (X := .tens (.atom (.g v4zero)) X) (PUnit.unit, j₂, tyLabel j₂) = true := by
          simp only [validIdx, tyLabel_atom, hj, isValidProd_one_left, decide_true, Bool.and_self]
        rw [if_pos ⟨rfl, rfl, hj⟩, if_pos ⟨rfl, hv⟩, F.one_mul]
      · intro i _ hne
        simp only [hne, false_and, ite_false, f_zero_mul]
    · have hId0 : (if (PUnit.unit, j₂, s₂) = (PUnit.unit, j₁, s₁) ∧
          validIdx (X := .tens (.atom (.g v4zero)) X) (PUnit.unit, j₂, s₂) = true
          then F.one else F.zero) = F.zero := by
        split
        · next h =>
          rcases h with ⟨heq, hv⟩
          exfalso; apply hok
          have h1 := Prod.mk.inj (Prod.mk.inj heq).2
          simp only [validIdx, tyLabel_atom, Bool.true_and, isValidProd_one_left,
            Bool.and_eq_true, decide_eq_true_eq] at hv
          exact ⟨h1.1, hv.2, h1.2 ▸ h1.1 ▸ hv.2, hv.1⟩
        · rfl
      erw [hId0]
      refine listSum_zero F (fun i _ => ?_)
      by_cases h1 : i = j₂ ∧ s₂ = tyLabel j₂ ∧ validIdx j₂ = true
      · have h2 : ¬(i = j₁ ∧ s₁ = tyLabel j₁ ∧ validIdx j₁ = true) :=
          fun h2 => hok ⟨h1.1.symm.trans h2.1, h1.2.1, h2.2.1, h1.2.2⟩
        simp only [h2, ite_false, f_mul_zero]
      · simp only [h1, ite_false, f_zero_mul]
  lunit_inv_r := by
    rintro ⟨X⟩
    apply tyHom_ext
    intro i₂ i₁
    dsimp only [tyComp, tyLunit, tyLunitInv, tyId]
    by_cases hok : i₂ = i₁ ∧ validIdx i₂ = true
    · rcases hok with ⟨rfl, hi⟩
      have hv : validIdx (X := .tens (.atom (.g v4zero)) X) (PUnit.unit, i₂, tyLabel i₂) = true := by
        simp only [validIdx, tyLabel_atom, hi, isValidProd_one_left, decide_true, Bool.and_self]
      rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hv)]
      · simp only [hi, and_self, ite_true, F.one_mul]
      · intro mid _ hne
        rcases mid with ⟨⟨⟩, j, s⟩
        have hm : ¬(i₂ = j ∧ s = tyLabel j ∧ validIdx j = true) := by
          rintro ⟨rfl, rfl, _⟩; exact hne rfl
        simp only [hm, ite_false, f_zero_mul]
    · simp only [hok, ite_false]
      refine listSum_zero F (fun mid _ => ?_)
      rcases mid with ⟨⟨⟩, j, s⟩
      by_cases h1 : i₂ = j ∧ s = tyLabel j ∧ validIdx j = true
      · have h2 : ¬(i₁ = j ∧ s = tyLabel j ∧ validIdx j = true) :=
          fun h2 => hok ⟨h1.1.trans h2.1.symm, h1.1 ▸ h1.2.2⟩
        simp only [h2, ite_false, f_mul_zero]
      · simp only [h1, ite_false, f_zero_mul]
  lunit_nat := by
    rintro ⟨X⟩ ⟨Y⟩ f
    apply tyHom_ext
    rintro i ⟨⟨⟩, j, s⟩
    dsimp only [tyComp]
    by_cases hok : s = tyLabel j ∧ validIdx j = true ∧ validIdx i = true
    · rcases hok with ⟨rfl, hj, hi⟩
      have hLHS : listSum F (enumIdx (.tens (.atom (.g v4zero)) Y))
          (fun mid => F.mul ((tyLunit F Y).entry i mid)
            ((tyTensorHom F (tyId F (.atom (.g v4zero))) f).entry mid (PUnit.unit, j, tyLabel j))) =
          f.entry i j := by
        have hv : validIdx (X := .tens (.atom (.g v4zero)) Y) (PUnit.unit, i, tyLabel i) = true := by
          simp only [validIdx, tyLabel_atom, hi, isValidProd_one_left, decide_true, Bool.and_self]
        rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hv)]
        · dsimp only [tyLunit, tyTensorHom, tyId]
          have hvj : validIdx (X := .tens (.atom (.g v4zero)) X) (PUnit.unit, j, tyLabel j) = true := by
            simp only [validIdx, tyLabel_atom, hj, isValidProd_one_left, decide_true, Bool.and_self]
          by_cases hlbl : tyLabel i = tyLabel j
          · simp [hi, hj, hlbl, F.one_mul, validIdx, tyLabel_atom, isValidProd_one_left]
          · rw [f.zero_of_ne i j hlbl]
            simp only [hlbl, false_and, ite_false, f_mul_zero]
        · intro mid _ hne
          rcases mid with ⟨⟨⟩, k, t⟩
          dsimp only [tyLunit]
          have hm : ¬(i = k ∧ t = tyLabel k ∧ validIdx k = true) := by
            rintro ⟨rfl, rfl, _⟩; exact hne rfl
          simp only [hm, ite_false, f_zero_mul]
      have hRHS : listSum F (enumIdx X)
          (fun k => F.mul (f.entry i k) ((tyLunit F X).entry k (PUnit.unit, j, tyLabel j))) =
          f.entry i j := by
        rw [listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff j).mpr hj)]
        · dsimp only [tyLunit]
          simp only [hj, and_self, ite_true, f_mul_one]
        · intro k _ hne
          dsimp only [tyLunit]
          simp only [hne, false_and, ite_false, f_mul_zero]
      rw [hLHS, hRHS]
    · have hL0 : listSum F (enumIdx (.tens (.atom (.g v4zero)) Y))
          (fun mid => F.mul ((tyLunit F Y).entry i mid)
            ((tyTensorHom F (tyId F (.atom (.g v4zero))) f).entry mid (PUnit.unit, j, s))) = F.zero := by
        refine listSum_zero F (fun mid _ => ?_)
        rcases mid with ⟨⟨⟩, k, t⟩
        dsimp only [tyLunit, tyTensorHom]
        by_cases h1 : i = k ∧ t = tyLabel k ∧ validIdx k = true
        · rcases h1 with ⟨rfl, rfl, hi⟩
          have hvj : validIdx (X := .tens (.atom (.g v4zero)) X) (PUnit.unit, j, s) = false := by
            simp only [validIdx, tyLabel_atom, Bool.true_and, isValidProd_one_left,
              Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases hj : validIdx j = true
            · right; exact fun hs => hok ⟨hs, hj, hi⟩
            · left; cases hv : validIdx j; rfl; exact (hj hv).elim
          simp only [hvj, Bool.false_eq_true, and_false, ite_false, f_mul_zero]
        · simp only [h1, ite_false, f_zero_mul]
      have hR0 : listSum F (enumIdx X)
          (fun k => F.mul (f.entry i k) ((tyLunit F X).entry k (PUnit.unit, j, s))) = F.zero := by
        refine listSum_zero F (fun k _ => ?_)
        dsimp only [tyLunit]
        by_cases h1 : k = j ∧ s = tyLabel j ∧ validIdx j = true
        · have hi : validIdx i ≠ true := fun hi => hok ⟨h1.2.1, h1.2.2, hi⟩
          rw [tyHom_entry_eq_zero_of_not_valid_left f hi, f_zero_mul]
        · simp only [h1, ite_false, f_mul_zero]
      rw [hL0, hR0]
  runit X := tyRunit F X.down
  runitInv X := tyRunitInv F X.down
  runit_inv_l := by
    rintro ⟨X⟩
    apply tyHom_ext
    rintro ⟨j₂, ⟨⟩, s₂⟩ ⟨j₁, ⟨⟩, s₁⟩
    dsimp only [tyComp, tyRunitInv, tyRunit, tyId]
    by_cases hok : j₂ = j₁ ∧ s₂ = tyLabel j₂ ∧ s₁ = tyLabel j₁ ∧ validIdx j₂ = true
    · rcases hok with ⟨rfl, rfl, rfl, hj⟩
      rw [listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff j₂).mpr hj)]
      · have hv : validIdx (X := .tens X (.atom (.g v4zero))) (j₂, PUnit.unit, tyLabel j₂) = true := by
          simp only [validIdx, tyLabel_atom, hj, isValidProd_one_right, decide_true, Bool.and_self]
        rw [if_pos ⟨rfl, rfl, hj⟩, if_pos ⟨rfl, hv⟩, F.one_mul]
      · intro i _ hne
        simp only [hne, false_and, ite_false, f_zero_mul]
    · have hId0 : (if (j₂, PUnit.unit, s₂) = (j₁, PUnit.unit, s₁) ∧
          validIdx (X := .tens X (.atom (.g v4zero))) (j₂, PUnit.unit, s₂) = true
          then F.one else F.zero) = F.zero := by
        split
        · next h =>
          rcases h with ⟨heq, hv⟩
          exfalso; apply hok
          have h1 := Prod.mk.inj heq
          have h2 := Prod.mk.inj h1.2
          simp only [validIdx, tyLabel_atom, Bool.and_true, isValidProd_one_right,
            Bool.and_eq_true, decide_eq_true_eq] at hv
          exact ⟨h1.1, hv.2, h2.2 ▸ h1.1 ▸ hv.2, hv.1⟩
        · rfl
      erw [hId0]
      refine listSum_zero F (fun i _ => ?_)
      by_cases h1 : i = j₂ ∧ s₂ = tyLabel j₂ ∧ validIdx j₂ = true
      · have h2 : ¬(i = j₁ ∧ s₁ = tyLabel j₁ ∧ validIdx j₁ = true) :=
          fun h2 => hok ⟨h1.1.symm.trans h2.1, h1.2.1, h2.2.1, h1.2.2⟩
        simp only [h2, ite_false, f_mul_zero]
      · simp only [h1, ite_false, f_zero_mul]
  runit_inv_r := by
    rintro ⟨X⟩
    apply tyHom_ext
    intro i₂ i₁
    dsimp only [tyComp, tyRunit, tyRunitInv, tyId]
    by_cases hok : i₂ = i₁ ∧ validIdx i₂ = true
    · rcases hok with ⟨rfl, hi⟩
      have hv : validIdx (X := .tens X (.atom (.g v4zero))) (i₂, PUnit.unit, tyLabel i₂) = true := by
        simp only [validIdx, tyLabel_atom, hi, isValidProd_one_right, decide_true, Bool.and_self]
      rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hv)]
      · simp only [hi, and_self, ite_true, F.one_mul]
      · intro mid _ hne
        rcases mid with ⟨j, ⟨⟩, s⟩
        have hm : ¬(i₂ = j ∧ s = tyLabel j ∧ validIdx j = true) := by
          rintro ⟨rfl, rfl, _⟩; exact hne rfl
        simp only [hm, ite_false, f_zero_mul]
    · simp only [hok, ite_false]
      refine listSum_zero F (fun mid _ => ?_)
      rcases mid with ⟨j, ⟨⟩, s⟩
      by_cases h1 : i₂ = j ∧ s = tyLabel j ∧ validIdx j = true
      · have h2 : ¬(i₁ = j ∧ s = tyLabel j ∧ validIdx j = true) :=
          fun h2 => hok ⟨h1.1.trans h2.1.symm, h1.1 ▸ h1.2.2⟩
        simp only [h2, ite_false, f_mul_zero]
      · simp only [h1, ite_false, f_zero_mul]
  runit_nat := by
    rintro ⟨X⟩ ⟨Y⟩ f
    apply tyHom_ext
    rintro i ⟨j, ⟨⟩, s⟩
    dsimp only [tyComp]
    by_cases hok : s = tyLabel j ∧ validIdx j = true ∧ validIdx i = true
    · rcases hok with ⟨rfl, hj, hi⟩
      have hLHS : listSum F (enumIdx (.tens Y (.atom (.g v4zero))))
          (fun mid => F.mul ((tyRunit F Y).entry i mid)
            ((tyTensorHom F f (tyId F (.atom (.g v4zero)))).entry mid (j, PUnit.unit, tyLabel j))) =
          f.entry i j := by
        have hv : validIdx (X := .tens Y (.atom (.g v4zero))) (i, PUnit.unit, tyLabel i) = true := by
          simp only [validIdx, tyLabel_atom, hi, isValidProd_one_right, decide_true, Bool.and_self]
        rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hv)]
        · dsimp only [tyRunit, tyTensorHom, tyId]
          have hvj : validIdx (X := .tens X (.atom (.g v4zero))) (j, PUnit.unit, tyLabel j) = true := by
            simp only [validIdx, tyLabel_atom, hj, isValidProd_one_right, decide_true, Bool.and_self]
          by_cases hlbl : tyLabel i = tyLabel j
          · simp [hi, hj, hlbl, F.one_mul, f_mul_one, validIdx, tyLabel_atom, isValidProd_one_right]
          · rw [f.zero_of_ne i j hlbl]
            simp only [hlbl, false_and, ite_false, f_mul_zero]
        · intro mid _ hne
          rcases mid with ⟨k, ⟨⟩, t⟩
          dsimp only [tyRunit]
          have hm : ¬(i = k ∧ t = tyLabel k ∧ validIdx k = true) := by
            rintro ⟨rfl, rfl, _⟩; exact hne rfl
          simp only [hm, ite_false, f_zero_mul]
      have hRHS : listSum F (enumIdx X)
          (fun k => F.mul (f.entry i k) ((tyRunit F X).entry k (j, PUnit.unit, tyLabel j))) =
          f.entry i j := by
        rw [listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff j).mpr hj)]
        · dsimp only [tyRunit]
          simp only [hj, and_self, ite_true, f_mul_one]
        · intro k _ hne
          dsimp only [tyRunit]
          simp only [hne, false_and, ite_false, f_mul_zero]
      rw [hLHS, hRHS]
    · have hL0 : listSum F (enumIdx (.tens Y (.atom (.g v4zero))))
          (fun mid => F.mul ((tyRunit F Y).entry i mid)
            ((tyTensorHom F f (tyId F (.atom (.g v4zero)))).entry mid (j, PUnit.unit, s))) = F.zero := by
        refine listSum_zero F (fun mid _ => ?_)
        rcases mid with ⟨k, ⟨⟩, t⟩
        dsimp only [tyRunit, tyTensorHom]
        by_cases h1 : i = k ∧ t = tyLabel k ∧ validIdx k = true
        · rcases h1 with ⟨rfl, rfl, hi⟩
          have hvj : validIdx (X := .tens X (.atom (.g v4zero))) (j, PUnit.unit, s) = false := by
            simp only [validIdx, tyLabel_atom, Bool.and_true, isValidProd_one_right,
              Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases hj : validIdx j = true
            · right; exact fun hs => hok ⟨hs, hj, hi⟩
            · left; cases hv : validIdx j; rfl; exact (hj hv).elim
          simp only [hvj, Bool.false_eq_true, and_false, ite_false, f_mul_zero]
        · simp only [h1, ite_false, f_zero_mul]
      have hR0 : listSum F (enumIdx X)
          (fun k => F.mul (f.entry i k) ((tyRunit F X).entry k (j, PUnit.unit, s))) = F.zero := by
        refine listSum_zero F (fun k _ => ?_)
        dsimp only [tyRunit]
        by_cases h1 : k = j ∧ s = tyLabel j ∧ validIdx j = true
        · have hi : validIdx i ≠ true := fun hi => hok ⟨h1.2.1, h1.2.2, hi⟩
          rw [tyHom_entry_eq_zero_of_not_valid_left f hi, f_zero_mul]
        · simp only [h1, ite_false, f_mul_zero]
      rw [hL0, hR0]
  pentagon := by
    rintro ⟨W⟩ ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    apply tyHom_ext
    rintro ⟨i', ⟨j', ⟨k', l', s₃₄⟩, s₂₃₄⟩, sOut'⟩ ⟨⟨⟨i, j, s₁₂⟩, k, s₁₂₃⟩, l, sOut⟩
    dsimp only [tyComp]
    by_cases hok : i' = i ∧ j' = j ∧ k' = k ∧ l' = l ∧ sOut' = sOut ∧
        validIdx (X := .tens W (.tens X (.tens Y Z))) (i', (j', (k', l', s₃₄), s₂₃₄), sOut') = true ∧
        validIdx (X := .tens (.tens (.tens W X) Y) Z) (((i, j, s₁₂), k, s₁₂₃), l, sOut) = true
    · rcases hok with ⟨rfl, rfl, rfl, rfl, rfl, hvR, hvL⟩
      simp only [validIdx, tyLabel_tens, Bool.and_eq_true] at hvR hvL
      rcases hvR with ⟨⟨hi, ⟨⟨hj, ⟨⟨hk, hl⟩, h34⟩⟩, h234⟩⟩, hRout⟩
      rcases hvL with ⟨⟨⟨⟨⟨⟨_, _⟩, h12⟩, _⟩, h123⟩, _⟩, hLout⟩
      have hLHS : listSum F (enumIdx (.tens (.tens W X) (.tens Y Z)))
          (fun mid => F.mul ((tyAssoc F τ W X (.tens Y Z)).entry (i', (j', (k', l', s₃₄), s₂₃₄), sOut') mid)
            ((tyAssoc F τ (.tens W X) Y Z).entry mid (((i', j', s₁₂), k', s₁₂₃), l', sOut'))) =
          F.mul (tyAlpha F τ (tyLabel i') (tyLabel j') s₃₄ s₁₂ s₂₃₄ sOut')
                (tyAlpha F τ s₁₂ (tyLabel k') (tyLabel l') s₁₂₃ s₃₄ sOut') := by
        by_cases hvalid : isValidProd s₁₂ s₃₄ sOut' = true
        · have hvMid : validIdx (X := .tens (.tens W X) (.tens Y Z))
              ((i', j', s₁₂), (k', l', s₃₄), sOut') = true := by
            simp only [validIdx, tyLabel_tens, hi, hj, hk, hl, h12, h34, hvalid, Bool.and_self]
          rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hvMid)]
          · dsimp only [tyAssoc]
            simp only [validIdx, tyLabel_tens, hi, hj, hk, hl, h12, h34, Bool.and_self, and_self, ite_true]
          · intro mid _ hne
            rcases mid with ⟨⟨i₂, j₂, sL⟩, ⟨k₂, l₂, sR⟩, sO⟩
            dsimp only [tyAssoc]
            by_cases hm : i' = i₂ ∧ j' = j₂ ∧ (k', l', s₃₄) = (k₂, l₂, sR) ∧ sOut' = sO
            · rcases hm with ⟨rfl, rfl, hk34, rfl⟩
              have hkl := Prod.mk.inj hk34
              have hl34 := Prod.mk.inj hkl.2
              rcases hkl.1 with rfl; rcases hl34.1 with rfl; rcases hl34.2 with rfl
              have hsne : sL ≠ s₁₂ := fun hs => hne (by rw [hs])
              simp [hsne, f_mul_zero]
            · have hm' : ¬(i' = i₂ ∧ j' = j₂ ∧ (k', l', s₃₄) = (k₂, l₂, sR) ∧ sOut' = sO ∧
                  validIdx i₂ = true ∧ validIdx j₂ = true ∧
                  validIdx (X := .tens Y Z) (k₂, l₂, sR) = true) :=
                fun hc => hm ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
              simp only [hm', ite_false, f_zero_mul]
        · have h0 : tyAlpha F τ (tyLabel i') (tyLabel j') s₃₄ s₁₂ s₂₃₄ sOut' = F.zero := by
            dsimp [tyAlpha]; simp [hvalid]
          rw [h0, f_zero_mul]
          refine listSum_zero F (fun mid hmid => ?_)
          rcases mid with ⟨⟨i₂, j₂, sL⟩, ⟨k₂, l₂, sR⟩, sO⟩
          dsimp only [tyAssoc]
          by_cases hm : i' = i₂ ∧ j' = j₂ ∧ (k', l', s₃₄) = (k₂, l₂, sR) ∧ sOut' = sO ∧
              validIdx i₂ = true ∧ validIdx j₂ = true ∧
              validIdx (X := .tens Y Z) (k₂, l₂, sR) = true
          · rcases hm with ⟨rfl, rfl, hk34, rfl, _, _, _⟩
            have hkl := Prod.mk.inj hk34
            have hl34 := Prod.mk.inj hkl.2
            rcases hkl.1 with rfl; rcases hl34.1 with rfl; rcases hl34.2 with rfl
            by_cases hs : sL = s₁₂
            · subst hs
              exfalso; apply hvalid
              have hvm := (mem_enumIdx_iff _).mp hmid
              simp only [validIdx, tyLabel_tens, Bool.and_eq_true] at hvm
              exact hvm.2
            · simp [hs, f_mul_zero]
          · simp only [hm, ite_false, f_zero_mul]
      have hStep2 : ∀ s₂₃ ∈ prodList (tyLabel j') (tyLabel k'),
          listSum F (enumIdx (.tens (.tens W (.tens X Y)) Z))
            (fun mid => F.mul ((tyAssoc F τ W (.tens X Y) Z).entry
                (i', ((j', k', s₂₃), l', s₂₃₄), sOut') mid)
              ((tyTensorHom F (tyAssoc F τ W X Y) (tyId F Z)).entry mid
                (((i', j', s₁₂), k', s₁₂₃), l', sOut'))) =
          F.mul (tyAlpha F τ (tyLabel i') s₂₃ (tyLabel l') s₁₂₃ s₂₃₄ sOut')
                (tyAlpha F τ (tyLabel i') (tyLabel j') (tyLabel k') s₁₂ s₂₃ s₁₂₃) := by
        intro s₂₃ hs₂₃
        have h23 : isValidProd (tyLabel j') (tyLabel k') s₂₃ = true :=
          (mem_prodList_iff _ _ _).mp hs₂₃
        by_cases hvalid : isValidProd (tyLabel i') s₂₃ s₁₂₃ = true
        · have hvMid : validIdx (X := .tens (.tens W (.tens X Y)) Z)
              ((i', (j', k', s₂₃), s₁₂₃), l', sOut') = true := by
            simp only [validIdx, tyLabel_tens, hi, hj, hk, hl, h23, hvalid, hLout, Bool.and_self]
          rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hvMid)]
          · dsimp only [tyAssoc, tyTensorHom, tyId]
            simp only [validIdx, tyLabel_tens, hi, hj, hk, hl, h12, h123, h23, hvalid, hLout,
              Bool.and_self, and_self, ite_true, f_mul_one]
          · intro mid _ hne
            rcases mid with ⟨⟨i₂, ⟨j₂, k₂, s₂₃'⟩, sL⟩, l₂, sO⟩
            dsimp only [tyAssoc, tyTensorHom]
            by_cases hm : i' = i₂ ∧ (j', k', s₂₃) = (j₂, k₂, s₂₃') ∧ l' = l₂ ∧ sOut' = sO
            · rcases hm with ⟨rfl, hjk, rfl, rfl⟩
              have hjk1 := Prod.mk.inj hjk
              have hjk2 := Prod.mk.inj hjk1.2
              rcases hjk1.1 with rfl; rcases hjk2.1 with rfl; rcases hjk2.2 with rfl
              have hsne : sL ≠ s₁₂₃ := fun hs => hne (by rw [hs])
              simp [hsne, f_mul_zero, f_zero_mul]
            · have hm' : ¬(i' = i₂ ∧ (j', k', s₂₃) = (j₂, k₂, s₂₃') ∧ l' = l₂ ∧ sOut' = sO ∧
                  validIdx i₂ = true ∧ validIdx (X := .tens X Y) (j₂, k₂, s₂₃') = true ∧
                  validIdx l₂ = true) :=
                fun hc => hm ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
              simp only [hm', ite_false, f_zero_mul]
        · have h0 : tyAlpha F τ (tyLabel i') (tyLabel j') (tyLabel k') s₁₂ s₂₃ s₁₂₃ = F.zero := by
            dsimp [tyAlpha]; simp [hvalid]
          rw [h0, f_mul_zero]
          refine listSum_zero F (fun mid hmid => ?_)
          rcases mid with ⟨⟨i₂, ⟨j₂, k₂, s₂₃'⟩, sL⟩, l₂, sO⟩
          dsimp only [tyAssoc, tyTensorHom]
          by_cases hm : i' = i₂ ∧ (j', k', s₂₃) = (j₂, k₂, s₂₃') ∧ l' = l₂ ∧ sOut' = sO ∧
              validIdx i₂ = true ∧ validIdx (X := .tens X Y) (j₂, k₂, s₂₃') = true ∧
              validIdx l₂ = true
          · rcases hm with ⟨rfl, hjk, rfl, rfl, _, _, _⟩
            have hjk1 := Prod.mk.inj hjk
            have hjk2 := Prod.mk.inj hjk1.2
            rcases hjk1.1 with rfl; rcases hjk2.1 with rfl; rcases hjk2.2 with rfl
            by_cases hs : sL = s₁₂₃
            · subst hs
              exfalso; apply hvalid
              have hvm := (mem_enumIdx_iff _).mp hmid
              simp only [validIdx, tyLabel_tens, Bool.and_eq_true] at hvm
              exact hvm.1.1.2
            · simp [hs, f_mul_zero, f_zero_mul]
          · simp only [hm, ite_false, f_zero_mul]
      have hRHS : listSum F (enumIdx (.tens W (.tens (.tens X Y) Z)))
          (fun mid => F.mul ((tyTensorHom F (tyId F W) (tyAssoc F τ X Y Z)).entry
              (i', (j', (k', l', s₃₄), s₂₃₄), sOut') mid)
            (listSum F (enumIdx (.tens (.tens W (.tens X Y)) Z))
              (fun mid₂ => F.mul ((tyAssoc F τ W (.tens X Y) Z).entry mid mid₂)
                ((tyTensorHom F (tyAssoc F τ W X Y) (tyId F Z)).entry mid₂
                  (((i', j', s₁₂), k', s₁₂₃), l', sOut'))))) =
          listSum F (prodList (tyLabel j') (tyLabel k')) (fun s₂₃ =>
            F.mul (tyAlpha F τ (tyLabel j') (tyLabel k') (tyLabel l') s₂₃ s₃₄ s₂₃₄)
              (F.mul (tyAlpha F τ (tyLabel i') s₂₃ (tyLabel l') s₁₂₃ s₂₃₄ sOut')
                     (tyAlpha F τ (tyLabel i') (tyLabel j') (tyLabel k') s₁₂ s₂₃ s₁₂₃))) := by
        dsimp only [enumIdx]
        rw [listSum_flatMap, listSum_single F (enumIdx_nodup W) ((mem_enumIdx_iff i').mpr hi)]
        · rw [listSum_flatMap, listSum_flatMap, listSum_flatMap,
              listSum_single F (enumIdx_nodup X) ((mem_enumIdx_iff j').mpr hj)]
          · rw [listSum_flatMap, listSum_single F (enumIdx_nodup Y) ((mem_enumIdx_iff k').mpr hk)]
            · erw [listSum_map]
              refine listSum_congr F (fun s₂₃ hs₂₃ => ?_)
              have h23 : isValidProd (tyLabel j') (tyLabel k') s₂₃ = true :=
                (mem_prodList_iff _ _ _).mp hs₂₃
              rw [listSum_flatMap, listSum_single F (enumIdx_nodup Z) ((mem_enumIdx_iff l').mpr hl)]
              · erw [listSum_map]
                by_cases hvalid : isValidProd s₂₃ (tyLabel l') s₂₃₄ = true
                · rw [tyLabel_tens]
                  rw [listSum_single F (prodList_nodup s₂₃ (tyLabel l'))
                        ((mem_prodList_iff _ _ _).mpr hvalid)]
                  · erw [listSum_map, listSum_single F (prodList_nodup (tyLabel i') s₂₃₄)
                          ((mem_prodList_iff _ _ _).mpr hRout)]
                    · erw [hStep2 s₂₃ hs₂₃]
                      dsimp only [tyTensorHom, tyId, tyAssoc]
                      simp [validIdx, tyLabel_tens, hi, hj, hk, hl, h34, h234, hRout, h23, hvalid,
                        F.one_mul]
                    · intro sO _ hne
                      have hne' : sOut' ≠ sO := fun h => hne h.symm
                      dsimp only [tyTensorHom]
                      simp only [hne', false_and, ite_false, f_zero_mul]
                  · intro sO _ hne
                    have hne' : s₂₃₄ ≠ sO := fun h => hne h.symm
                    erw [listSum_map]
                    refine listSum_zero F (fun sO₂ _ => ?_)
                    dsimp only [tyTensorHom, tyAssoc]
                    simp [hne', f_mul_zero, f_zero_mul]
                · have h0 : tyAlpha F τ (tyLabel j') (tyLabel k') (tyLabel l') s₂₃ s₃₄ s₂₃₄ = F.zero := by
                    dsimp [tyAlpha]; simp [hvalid]
                  rw [h0, f_zero_mul]
                  refine listSum_zero F (fun sO hsO => ?_)
                  have hne' : s₂₃₄ ≠ sO := fun h => hvalid (h ▸ (mem_prodList_iff _ _ _).mp hsO)
                  erw [listSum_map]
                  refine listSum_zero F (fun sO₂ _ => ?_)
                  dsimp only [tyTensorHom, tyAssoc]
                  simp [hne', f_mul_zero, f_zero_mul]
              · intro l₂ _ hl₂
                have hl₂' : l' ≠ l₂ := fun h => hl₂ h.symm
                erw [listSum_map]
                refine listSum_zero F (fun sO _ => ?_)
                erw [listSum_map]
                refine listSum_zero F (fun sO₂ _ => ?_)
                dsimp only [tyTensorHom, tyAssoc]
                simp [hl₂', f_mul_zero, f_zero_mul]
            · intro k₂ _ hk₂
              have hk₂' : k' ≠ k₂ := fun h => hk₂ h.symm
              erw [listSum_map]
              refine listSum_zero F (fun s₂₃ _ => ?_)
              rw [listSum_flatMap]
              refine listSum_zero F (fun l₂ _ => ?_)
              erw [listSum_map]
              refine listSum_zero F (fun sO _ => ?_)
              erw [listSum_map]
              refine listSum_zero F (fun sO₂ _ => ?_)
              dsimp only [tyTensorHom, tyAssoc]
              simp [hk₂', f_mul_zero, f_zero_mul]
          · intro j₂ _ hj₂
            have hj₂' : j' ≠ j₂ := fun h => hj₂ h.symm
            rw [listSum_flatMap]
            refine listSum_zero F (fun k₂ _ => ?_)
            erw [listSum_map]
            refine listSum_zero F (fun s₂₃ _ => ?_)
            rw [listSum_flatMap]
            refine listSum_zero F (fun l₂ _ => ?_)
            erw [listSum_map]
            refine listSum_zero F (fun sO _ => ?_)
            erw [listSum_map]
            refine listSum_zero F (fun sO₂ _ => ?_)
            dsimp only [tyTensorHom, tyAssoc]
            simp [hj₂', f_mul_zero, f_zero_mul]
        · intro i₂ _ hi₂
          have hi₂' : i' ≠ i₂ := fun h => hi₂ h.symm
          rw [listSum_flatMap]
          refine listSum_zero F (fun mid₂ _ => ?_)
          erw [listSum_map]
          refine listSum_zero F (fun sO _ => ?_)
          dsimp only [tyTensorHom, tyId]
          simp [hi₂', f_zero_mul]
      rw [hLHS, hRHS]
      exact tyAlpha_pentagon F τ hτ (tyLabel i') (tyLabel j') (tyLabel k') (tyLabel l')
        s₁₂ s₁₂₃ s₃₄ s₂₃₄ sOut' h12 h123 hLout h34 h234 hRout
    · -- Off-diagonal or invalid case: both LHS and RHS are zero
      have hL0 : listSum F (enumIdx (.tens (.tens W X) (.tens Y Z)))
          (fun mid => F.mul ((tyAssoc F τ W X (.tens Y Z)).entry (i', (j', (k', l', s₃₄), s₂₃₄), sOut') mid)
            ((tyAssoc F τ (.tens W X) Y Z).entry mid (((i, j, s₁₂), k, s₁₂₃), l, sOut))) = F.zero := by
        refine listSum_zero F (fun mid _ => ?_)
        rcases mid with ⟨⟨i₂, j₂, sL⟩, ⟨k₂, l₂, sR⟩, sO⟩
        by_cases h1 : i' = i₂ ∧ j' = j₂ ∧ (k', l', s₃₄) = (k₂, l₂, sR) ∧ sOut' = sO ∧
            validIdx i₂ = true ∧ validIdx j₂ = true ∧ validIdx (X := .tens Y Z) (k₂, l₂, sR) = true
        · rcases h1 with ⟨rfl, rfl, hk34, rfl, _, _, _⟩
          have hkl := Prod.mk.inj hk34
          have hl34 := Prod.mk.inj hkl.2
          rcases hkl.1 with rfl; rcases hl34.1 with rfl; rcases hl34.2 with rfl
          by_cases h2 : (i', j', sL) = (i, j, s₁₂) ∧ k' = k ∧ l' = l ∧ sOut' = sOut ∧
              validIdx (X := .tens W X) (i, j, s₁₂) = true ∧ validIdx k = true ∧ validIdx l = true
          · rcases h2 with ⟨hij, rfl, rfl, rfl, _, _, _⟩
            have hij1 := Prod.mk.inj hij
            have hij2 := Prod.mk.inj hij1.2
            rcases hij1.1 with rfl; rcases hij2.1 with rfl; rcases hij2.2 with rfl
            by_cases hvR : validIdx (X := .tens W (.tens X (.tens Y Z)))
                (i', (j', (k', l', s₃₄), s₂₃₄), sOut') = true
            · by_cases hvL : validIdx (X := .tens (.tens (.tens W X) Y) Z)
                  (((i', j', sL), k', s₁₂₃), l', sOut') = true
              · exact (hok ⟨rfl, rfl, rfl, rfl, rfl, hvR, hvL⟩).elim
              · rw [tyHom_entry_eq_zero_of_not_valid_right (tyAssoc F τ (.tens W X) Y Z) hvL,
                    f_mul_zero]
            · rw [tyHom_entry_eq_zero_of_not_valid_left (tyAssoc F τ W X (.tens Y Z)) hvR,
                  f_zero_mul]
          · dsimp only [tyAssoc]; simp only [h2, ite_false, f_mul_zero]
        · dsimp only [tyAssoc]; simp only [h1, ite_false, f_zero_mul]
      have hR0 : listSum F (enumIdx (.tens W (.tens (.tens X Y) Z)))
          (fun mid => F.mul ((tyTensorHom F (tyId F W) (tyAssoc F τ X Y Z)).entry
              (i', (j', (k', l', s₃₄), s₂₃₄), sOut') mid)
            (listSum F (enumIdx (.tens (.tens W (.tens X Y)) Z))
              (fun mid₂ => F.mul ((tyAssoc F τ W (.tens X Y) Z).entry mid mid₂)
                ((tyTensorHom F (tyAssoc F τ W X Y) (tyId F Z)).entry mid₂
                  (((i, j, s₁₂), k, s₁₂₃), l, sOut))))) = F.zero := by
        refine listSum_zero F (fun mid _ => ?_)
        rcases mid with ⟨i₂, ⟨⟨j₂, k₂, s₂₃⟩, l₂, s₂₃₄'⟩, sO⟩
        by_cases h1 : sOut' = sO ∧
            validIdx (X := .tens W (.tens X (.tens Y Z))) (i', (j', (k', l', s₃₄), s₂₃₄), sOut') = true ∧
            validIdx (X := .tens W (.tens (.tens X Y) Z)) (i₂, ((j₂, k₂, s₂₃), l₂, s₂₃₄'), sO) = true ∧
            i' = i₂ ∧ j' = j₂ ∧ k' = k₂ ∧ l' = l₂ ∧ s₂₃₄ = s₂₃₄'
        · rcases h1 with ⟨rfl, hvR, _, rfl, rfl, rfl, rfl, rfl⟩
          suffices hinner : listSum F (enumIdx (.tens (.tens W (.tens X Y)) Z))
              (fun mid₂ => F.mul ((tyAssoc F τ W (.tens X Y) Z).entry
                  (i', ((j', k', s₂₃), l', s₂₃₄), sOut') mid₂)
                ((tyTensorHom F (tyAssoc F τ W X Y) (tyId F Z)).entry mid₂
                  (((i, j, s₁₂), k, s₁₂₃), l, sOut))) = F.zero by
            rw [hinner, f_mul_zero]
          refine listSum_zero F (fun mid₂ _ => ?_)
          rcases mid₂ with ⟨⟨i₃, ⟨j₃, k₃, s₂₃'⟩, sL⟩, l₃, sO₂⟩
          by_cases h2 : i' = i₃ ∧ (j', k', s₂₃) = (j₃, k₃, s₂₃') ∧ l' = l₃ ∧ sOut' = sO₂
          · rcases h2 with ⟨rfl, hjk, rfl, rfl⟩
            have hjk1 := Prod.mk.inj hjk
            have hjk2 := Prod.mk.inj hjk1.2
            rcases hjk1.1 with rfl; rcases hjk2.1 with rfl; rcases hjk2.2 with rfl
            by_cases h3 : i' = i ∧ j' = j ∧ k' = k ∧ l' = l ∧ sOut' = sOut
            · rcases h3 with ⟨rfl, rfl, rfl, rfl, rfl⟩
              have hvL : validIdx (X := .tens (.tens (.tens W X) Y) Z)
                  (((i', j', s₁₂), k', s₁₂₃), l', sOut') ≠ true :=
                fun hvL => hok ⟨rfl, rfl, rfl, rfl, rfl, hvR, hvL⟩
              rw [tyHom_entry_eq_zero_of_not_valid_right
                    (tyTensorHom F (tyAssoc F τ W X Y) (tyId F Z)) hvL, f_mul_zero]
            · dsimp only [tyTensorHom, tyAssoc, tyId]
              have h3' : ¬(sOut' = sOut ∧
                  validIdx (X := .tens (.tens W (.tens X Y)) Z) ((i', (j', k', s₂₃), sL), l', sOut') = true ∧
                  validIdx (X := .tens (.tens (.tens W X) Y) Z) (((i, j, s₁₂), k, s₁₂₃), l, sOut) = true) ∨
                  ¬(i' = i ∧ j' = j ∧ k' = k ∧ sL = s₁₂₃ ∧
                    validIdx i = true ∧ validIdx j = true ∧ validIdx k = true) ∨
                  ¬(l' = l ∧ validIdx l' = true) := by
                by_cases hs : sOut' = sOut
                · by_cases hi' : i' = i
                  · by_cases hj' : j' = j
                    · by_cases hk' : k' = k
                      · right; right; intro hl'; exact h3 ⟨hi', hj', hk', hl'.1, hs⟩
                      · right; left; intro hc; exact hk' hc.2.2.1
                    · right; left; intro hc; exact hj' hc.2.1
                  · right; left; intro hc; exact hi' hc.1
                · left; intro hc; exact hs hc.1
              rcases h3' with h3' | h3' | h3' <;> simp [h3', f_zero_mul, f_mul_zero]
          · dsimp only [tyAssoc]
            have h2' : ¬(i' = i₃ ∧ (j', k', s₂₃) = (j₃, k₃, s₂₃') ∧ l' = l₃ ∧ sOut' = sO₂ ∧
                validIdx i₃ = true ∧ validIdx (X := .tens X Y) (j₃, k₃, s₂₃') = true ∧
                validIdx l₃ = true) :=
              fun hc => h2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
            simp only [h2', ite_false, f_zero_mul]
        · dsimp only [tyTensorHom, tyId, tyAssoc]
          split
          · next hc =>
            rcases hc with ⟨rfl, hvR, hvM⟩
            by_cases hi' : i' = i₂
            · subst hi'
              have hne : ¬(j' = j₂ ∧ k' = k₂ ∧ l' = l₂ ∧ s₂₃₄ = s₂₃₄' ∧
                  validIdx j₂ = true ∧ validIdx k₂ = true ∧ validIdx l₂ = true) :=
                fun hc => h1 ⟨rfl, hvR, hvM, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
              simp only [hne, ite_false, f_mul_zero, f_zero_mul]
            · simp only [hi', false_and, ite_false, f_zero_mul]
          · rw [f_zero_mul]
      rw [hL0, hR0]
  triangle := by
    rintro ⟨X⟩ ⟨Y⟩
    apply tyHom_ext
    rintro ⟨i', j', s'⟩ ⟨⟨i, ⟨⟩, s₁⟩, j, s⟩
    dsimp only [tyComp]
    by_cases hok : i' = i ∧ j' = j ∧ s' = s ∧ s₁ = tyLabel i ∧
        validIdx (X := .tens X Y) (i', j', s') = true
    · rcases hok with ⟨rfl, rfl, rfl, rfl, hv⟩
      simp only [validIdx, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨hi, hj⟩, hij⟩
      have hvMid : validIdx (X := .tens X (.tens (.atom (.g v4zero)) Y))
          (i', (PUnit.unit, j', tyLabel j'), s') = true := by
        simp only [validIdx, tyLabel_atom, tyLabel_tens, hi, hj, isValidProd_one_left, decide_true, hij, Bool.and_self]
      rw [listSum_single F (enumIdx_nodup _) ((mem_enumIdx_iff _).mpr hvMid)]
      · dsimp only [tyTensorHom, tyId, tyLunit, tyRunit, tyAssoc]
        simp only [validIdx, tyLabel_atom, tyLabel_tens, hi, hj, hij, isValidProd_one_left,
          isValidProd_one_right, decide_true, Bool.and_self, and_self, ite_true, F.one_mul]
        cases hi' : tyLabel i' <;> cases hj' : tyLabel j' <;> cases s' <;>
          simp only [hi', hj', isValidProd, decide_eq_true_eq, Bool.false_eq_true] at hij <;>
          try exact False.elim (by contradiction)
        · subst hij; simp [tyAlpha, isValidProd, v4add_zero_left, v4add_zero_right]
        · simp [tyAlpha, isValidProd, v4add_zero_right]
        · simp [tyAlpha, isValidProd, v4add_zero_left]
        · simp [tyAlpha, isValidProd, chi_zero_left]
      · intro mid _ hne
        rcases mid with ⟨i₂, ⟨⟨⟩, j₂, s₂⟩, sO⟩
        dsimp only [tyAssoc]
        have hm : ¬(i₂ = i' ∧ j₂ = j' ∧ sO = s') ∨ s₂ ≠ tyLabel j' := by
          by_cases h1 : i₂ = i' ∧ j₂ = j' ∧ sO = s'
          · rcases h1 with ⟨rfl, rfl, rfl⟩
            right; intro hs; exact hne (by rw [hs])
          · left; exact h1
        rcases hm with hm | hs
        · rw [if_neg (fun hc => hm ⟨hc.1, hc.2.2.1, hc.2.2.2.1⟩), f_mul_zero]
        · dsimp only [tyTensorHom, tyLunit]
          have hlu : ¬(j' = j₂ ∧ s₂ = tyLabel j₂ ∧ validIdx j₂ = true) := by
            by_cases hj2 : j' = j₂
            · subst hj2; intro hc; exact hs hc.2.1
            · intro hc; exact hj2 hc.1
          split
          · simp only [f_mul_zero, f_zero_mul]
          · rw [f_zero_mul]
    · have hR0 : (tyTensorHom F (tyRunit F X) (tyId F Y)).entry (i', j', s') ((i, PUnit.unit, s₁), j, s) =
          F.zero := by
        dsimp only [tyTensorHom, tyRunit, tyId]
        split
        · next hc =>
          rcases hc with ⟨rfl, hv, _⟩
          by_cases h1 : i' = i ∧ s₁ = tyLabel i ∧ validIdx i = true
          · rcases h1 with ⟨rfl, rfl, _⟩
            by_cases hj : j' = j
            · subst hj; exact (hok ⟨rfl, rfl, rfl, rfl, hv⟩).elim
            · simp only [hj, false_and, ite_false, f_mul_zero]
          · simp only [h1, ite_false, f_zero_mul]
        · rfl
      rw [hR0]
      refine listSum_zero F (fun mid _ => ?_)
      rcases mid with ⟨i₂, ⟨⟨⟩, j₂, s₂⟩, sO⟩
      by_cases hv : validIdx (X := .tens X Y) (i', j', s') = true
      · by_cases h1 : s' = sO ∧ i' = i₂ ∧ j' = j₂ ∧ s₂ = tyLabel j₂ ∧ validIdx j₂ = true
        · rcases h1 with ⟨rfl, rfl, rfl, rfl, _⟩
          by_cases h2 : i' = i ∧ j' = j ∧ s' = s
          · rcases h2 with ⟨rfl, rfl, rfl⟩
            have hs1 : s₁ ≠ tyLabel i' := fun hs => hok ⟨rfl, rfl, rfl, hs, hv⟩
            dsimp only [tyAssoc, tyAlpha]
            split
            · simp [tyLabel_atom, isValidProd_one_right, hs1, f_mul_zero]
            · rw [f_mul_zero]
          · dsimp only [tyAssoc]
            rw [if_neg (fun hc => h2 ⟨hc.1, hc.2.2.1, hc.2.2.2.1⟩), f_mul_zero]
        · dsimp only [tyTensorHom, tyId, tyLunit]
          split
          · next hc =>
            by_cases hi' : i' = i₂
            · subst hi'
              have hlu : ¬(j' = j₂ ∧ s₂ = tyLabel j₂ ∧ validIdx j₂ = true) :=
                fun hl => h1 ⟨hc.1, rfl, hl.1, hl.2.1, hl.2.2⟩
              simp only [hlu, ite_false, f_mul_zero, f_zero_mul]
            · simp only [hi', false_and, ite_false, f_zero_mul]
          · rw [f_zero_mul]
      · rw [tyHom_entry_eq_zero_of_not_valid_left (tyTensorHom F (tyId F X) (tyLunit F Y)) hv,
            f_zero_mul]

private theorem ty_simple_one {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one) :
    IsSimple (tyCat F τ hτ) (tyCat F τ hτ).one := by
  refine ⟨fun h => ?_, fun f => ⟨f.entry PUnit.unit PUnit.unit, ?_⟩⟩
  · have hv := congrArg (fun k => k.entry PUnit.unit PUnit.unit) h
    exact F.zero_ne_one.symm hv
  · apply tyHom_ext; rintro ⟨⟩ ⟨⟩
    exact (f_mul_one F (f.entry PUnit.unit PUnit.unit)).symm

private theorem ty_simple_m {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one) :
    IsSimple (tyCat F τ hτ) (ULift.up (.atom .m)) := by
  refine ⟨fun h => ?_, fun f => ⟨f.entry PUnit.unit PUnit.unit, ?_⟩⟩
  · have hv := congrArg (fun k => k.entry PUnit.unit PUnit.unit) h
    exact F.zero_ne_one.symm hv
  · apply tyHom_ext; rintro ⟨⟩ ⟨⟩
    exact (f_mul_one F (f.entry PUnit.unit PUnit.unit)).symm

private def ty_ev_m {K : Type u} (F : FieldData K) :
    TYHom F (.tens (.atom .m) (.atom .m)) (.atom (.g v4zero)) where
  entry
    | PUnit.unit, (PUnit.unit, PUnit.unit, s) => if s = .g v4zero then F.one else F.zero
  zero_of_ne := by
    rintro ⟨⟩ ⟨⟨⟩, ⟨⟩, s⟩ hne
    simp only [tyLabel] at hne
    have hne' : s ≠ .g v4zero := fun h => hne h.symm
    simp [hne']
  zero_of_invalid_left := by rintro ⟨⟩ _ h; simp [validIdx] at h
  zero_of_invalid_right := by
    rintro ⟨⟩ ⟨⟨⟩, ⟨⟩, s⟩ h
    dsimp only
    split
    · next hs => subst hs; simp [validIdx, tyLabel, isValidProd] at h
    · rfl

private def ty_coev_m {K : Type u} (F : FieldData K) (τ : K) :
    TYHom F (.atom (.g v4zero)) (.tens (.atom .m) (.atom .m)) where
  entry
    | (PUnit.unit, PUnit.unit, s), PUnit.unit => if s = .g v4zero then F.inv τ else F.zero
  zero_of_ne := by
    rintro ⟨⟨⟩, ⟨⟩, s⟩ ⟨⟩ hne
    simp only [tyLabel] at hne
    simp [hne]
  zero_of_invalid_left := by
    rintro ⟨⟨⟩, ⟨⟩, s⟩ ⟨⟩ h
    dsimp only
    split
    · next hs => subst hs; simp [validIdx, tyLabel, isValidProd] at h
    · rfl
  zero_of_invalid_right := by rintro _ ⟨⟩ h; simp [validIdx] at h

private theorem ty_tau_ne_zero {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one) :
    τ ≠ F.zero := by
  intro h0
  rw [h0, f_zero_mul, f_mul_zero] at hτ
  exact F.zero_ne_one.symm hτ.symm

private def ty_dual_m {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one) :
    LeftDual (tyCat F τ hτ) (ULift.up (.atom .m)) (ULift.up (.atom .m)) where
  ev := ty_ev_m F
  coev := ty_coev_m F τ
  snake_left := by
    apply tyHom_ext; rintro ⟨⟩ ⟨⟩
    dsimp only [leftSnake, tyCat, tyComp, tyLunit, tyRunitInv, tyAssocInv, tyTensorHom, tyId,
      ty_ev_m, ty_coev_m, enumIdx, prodList, v4List, listSum, tyLabel, validIdx, isValidProd,
      tyAlpha, chi, v4zero]
    simp [TYIdx, List.flatMap, List.flatten, List.map, List.cons_append, List.nil_append,
      listSum, f_zero_mul, f_mul_zero, F.zero_add, f_add_zero, F.one_mul, f_mul_one]
    exact F.mul_inv_cancel τ (ty_tau_ne_zero F τ hτ)
  snake_right := by
    apply tyHom_ext; rintro ⟨⟩ ⟨⟩
    dsimp only [rightSnake, tyCat, tyComp, tyRunit, tyLunitInv, tyAssoc, tyTensorHom, tyId,
      ty_ev_m, ty_coev_m, enumIdx, prodList, v4List, listSum, tyLabel, validIdx, isValidProd,
      tyAlpha, chi, v4zero]
    simp [TYIdx, List.flatMap, List.flatten, List.map, List.cons_append, List.nil_append,
      listSum, f_zero_mul, f_mul_zero, F.zero_add, f_add_zero, F.one_mul, f_mul_one]
    exact F.mul_inv_cancel τ (ty_tau_ne_zero F τ hτ)

private def ty_iso_m {K : Type u} (F : FieldData K) (τ : K)
    (hτ : F.mul (F.add (F.add F.one F.one) (F.add F.one F.one)) (F.mul τ τ) = F.one)
    (c : K) (hc : F.mul c c = F.one) :
    Iso (tyCat F τ hτ) (ULift.up (.atom .m)) (ULift.up (.atom .m)) where
  hom := (tyCat F τ hτ).smul c ((tyCat F τ hτ).id (ULift.up (.atom .m)))
  inv := (tyCat F τ hτ).smul c ((tyCat F τ hτ).id (ULift.up (.atom .m)))
  hom_inv := by
    apply tyHom_ext; rintro ⟨⟩ ⟨⟩
    dsimp only [tyCat, tyComp, tyId, enumIdx, listSum, validIdx]
    simp [TYIdx, f_mul_one, f_add_zero, hc]
  inv_hom := by
    apply tyHom_ext; rintro ⟨⟩ ⟨⟩
    dsimp only [tyCat, tyComp, tyId, enumIdx, listSum, validIdx]
    simp [TYIdx, f_mul_one, f_add_zero, hc]

private theorem part4_core {K : Type u} (F : OrderedFieldData K) :
    let four := F.add (F.add F.one F.one) (F.add F.one F.one)
    (∃ τPos τNeg : K,
      F.lt F.zero τPos ∧ F.lt τNeg F.zero ∧
      F.mul four (F.mul τPos τPos) = F.one ∧
      F.mul four (F.mul τNeg τNeg) = F.one) ∧
    (∀ τ : K, F.mul four (F.mul τ τ) = F.one →
      ∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (m : C.Obj)
        (d : LeftDual C m m) (j : Iso C m m),
        IsSimple C C.one ∧ IsSimple C m ∧
        IsSnakeInvariant C m (F.inv τ) ∧
        IsMugerSqDim C m four ∧
        (∀ s : K, IsSignOf F s τ →
          IsSignOf F s (F.inv τ) ∧
          IsFS2 C d d j s ∧
          IsLeftPivDim C d d j (F.mul s (F.inv τ)) ∧
          IsRightPivDim C d d j (F.mul s (F.inv τ)) ∧
          F.lt F.zero (F.mul s (F.inv τ)))) := by
  intro four
  have h1pos : F.lt F.zero F.one := of_zero_lt_one F
  have h2pos : F.lt F.zero (F.add F.one F.one) := of_two_pos F
  have h2ne : F.add F.one F.one ≠ F.zero := fun h =>
    F.lt_irrefl F.zero (h ▸ h2pos)
  have hfour_eq : four = F.mul (F.add F.one F.one) (F.add F.one F.one) := by
    show F.add (F.add F.one F.one) (F.add F.one F.one) = _
    rw [F.left_distrib, f_mul_one]
  constructor
  · let τPos := F.inv (F.add F.one F.one)
    let τNeg := F.neg τPos
    have hpos : F.lt F.zero τPos := of_inv_pos_of_pos F h2pos
    have hneg : F.lt τNeg F.zero := of_neg_neg_of_pos F hpos
    have hsqP : F.mul four (F.mul τPos τPos) = F.one := by
      rw [hfour_eq, F.mul_assoc (F.add F.one F.one) (F.add F.one F.one),
          ← F.mul_assoc (F.add F.one F.one) τPos τPos,
          F.mul_inv_cancel _ h2ne, F.one_mul, F.mul_inv_cancel _ h2ne]
    have hsqN : F.mul four (F.mul τNeg τNeg) = F.one := by
      show F.mul four (F.mul (F.neg τPos) (F.neg τPos)) = F.one
      rw [f_neg_mul_neg, hsqP]
    exact ⟨τPos, τNeg, hpos, hneg, hsqP, hsqN⟩
  · intro τ hτ
    have hτ_ne : τ ≠ F.zero := ty_tau_ne_zero F.toFieldData τ hτ
    have hinv_sq : F.mul (F.inv τ) (F.inv τ) = four := by
      have h1 := congrArg (F.mul (F.inv τ)) hτ
      rw [f_mul_one, ← F.mul_assoc (F.inv τ) four, F.mul_comm (F.inv τ) four,
          F.mul_assoc four (F.inv τ), ← F.mul_assoc (F.inv τ) τ τ,
          f_inv_mul_cancel F.toFieldData hτ_ne, F.one_mul] at h1
      have h2 := congrArg (F.mul (F.inv τ)) h1
      rw [← F.mul_assoc (F.inv τ) four τ, F.mul_comm (F.inv τ) four,
          F.mul_assoc four (F.inv τ) τ, f_inv_mul_cancel F.toFieldData hτ_ne,
          f_mul_one] at h2
      exact h2.symm
    let C := tyCat F.toFieldData τ hτ
    let m : C.Obj := ULift.up (.atom .m)
    let d := ty_dual_m F.toFieldData τ hτ
    have h1 := ty_simple_one F.toFieldData τ hτ
    have hm := ty_simple_m F.toFieldData τ hτ
    obtain ⟨a, ha_inv, ha_uniq, ha_muger, _⟩ := part1_core C m h1 hm d
    have hloop : C.comp d.ev d.coev = C.smul (F.inv τ) (C.id C.one) := by
      apply tyHom_ext; rintro ⟨⟩ ⟨⟩
      dsimp only [C, d, tyCat, tyComp, tyId, ty_dual_m, ty_ev_m, ty_coev_m, enumIdx, prodList,
        v4List, v4zero, listSum, tyLabel, validIdx]
      simp [TYIdx, List.flatMap, List.flatten, List.map,
        listSum, f_mul_zero, F.zero_add, f_add_zero, F.one_mul, f_mul_one]
    have ha_eq : a = F.inv τ := by
      have hdev : d.ev ≠ C.hzero (C.tensorObj m m) C.one := by
        intro h0
        have hv := congrArg (fun k => k.entry PUnit.unit (PUnit.unit, PUnit.unit, .g v4zero)) h0
        dsimp only [d, C, tyCat, ty_dual_m, ty_ev_m] at hv
        rw [if_pos rfl] at hv
        exact F.zero_ne_one.symm hv
      have hdcoev : d.coev ≠ C.hzero C.one (C.tensorObj m m) := by
        intro h0
        have hv := congrArg (fun k => k.entry (PUnit.unit, PUnit.unit, .g v4zero) PUnit.unit) h0
        dsimp only [d, C, tyCat, ty_dual_m, ty_coev_m] at hv
        rw [if_pos rfl] at hv
        have h10 : F.zero = F.one := by
          rw [← F.mul_inv_cancel τ hτ_ne, hv, f_mul_zero]
        exact F.zero_ne_one.symm h10.symm
      obtain ⟨sc, _, hscL, _, hlp⟩ := ha_inv d.ev d.coev hdev hdcoev
      rw [d.snake_left] at hscL
      have hsc1 : sc = F.one := by
        apply c_smul_inj C hm.1
        rw [C.one_smul (C.id m)]
        exact hscL.symm
      rw [hsc1, f_mul_one, hloop] at hlp
      exact c_smul_inj C h1.1 hlp.symm
    have ha_inv' : IsSnakeInvariant C m (F.inv τ) := ha_eq ▸ ha_inv
    have ha_muger' : IsMugerSqDim C m four := by
      rw [ha_eq, hinv_sq] at ha_muger
      exact ha_muger
    have hdual_id : dualHom C d d (C.id m) = C.id m := by
      unfold dualHom
      rw [C.tensor_id m m, C.id_comp]
      exact d.snake_left
    have hsign_case : ∀ (s₀ : K), IsSignOf F s₀ τ →
        ∃ j : Iso C m m,
          ∀ s : K, IsSignOf F s τ →
            IsSignOf F s (F.inv τ) ∧
            IsFS2 C d d j s ∧
            IsLeftPivDim C d d j (F.mul s (F.inv τ)) ∧
            IsRightPivDim C d d j (F.mul s (F.inv τ)) ∧
            F.lt F.zero (F.mul s (F.inv τ)) := by
      intro s₀ hs₀
      have hs₀_sq : F.mul s₀ s₀ = F.one := by
        rcases hs₀ with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact F.one_mul F.one
        · rw [f_neg_mul_neg, F.one_mul]
      let idIso : Iso C m m := ty_iso_m F.toFieldData τ hτ F.one (F.one_mul F.one)
      let j : Iso C m m := ty_iso_m F.toFieldData τ hτ s₀ hs₀_sq
      obtain ⟨a', ν, dL, dR, _, ha'_inv, hfs2, hdL, hdR, hdL_eq, hdR_eq, _, _, _, _⟩ :=
        part2_core F C d d idIso j h1 hm
      have ha'_eq : a' = F.inv τ := (ha_uniq a' ha'_inv).trans ha_eq
      have hid_eq : idIso.hom = C.id m := by
        show C.smul F.one (C.id m) = C.id m
        exact C.one_smul (C.id m)
      have hid_inv_eq : idIso.inv = C.id m := hid_eq
      have hν_eq : ν = s₀ := by
        have h := hfs2 idIso
        rw [hid_eq, hid_inv_eq, hdual_id, C.id_comp j.hom, C.id_comp j.hom] at h
        exact (c_smul_inj C hm.1 h).symm
      have hs₀_inv : F.inv s₀ = s₀ := (f_inv_unique F.toFieldData hs₀_sq).symm
      rw [hν_eq] at hfs2 hdL_eq hdR_eq
      rw [ha'_eq] at hdL_eq hdR_eq
      rw [hs₀_inv] at hdR_eq
      rw [hdL_eq] at hdL
      rw [hdR_eq] at hdR
      refine ⟨j, fun s hs => ?_⟩
      have hss : s = s₀ := by
        rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩ <;>
        rcases hs₀ with ⟨rfl, hpos₀⟩ | ⟨rfl, hneg₀⟩
        · rfl
        · exact absurd (F.lt_trans hpos hneg₀) (F.lt_irrefl F.zero)
        · exact absurd (F.lt_trans hpos₀ hneg) (F.lt_irrefl F.zero)
        · rfl
      subst hss
      have hsign_inv : IsSignOf F s (F.inv τ) := by
        rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
        · exact Or.inl ⟨rfl, of_inv_pos_of_pos F hpos⟩
        · exact Or.inr ⟨rfl, of_inv_neg_of_neg F hneg⟩
      have hprod_pos : F.lt F.zero (F.mul s (F.inv τ)) := by
        rcases hsign_inv with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
        · rw [F.one_mul]; exact hpos
        · rw [f_neg_mul, F.one_mul]; exact of_neg_pos_of_neg F hneg
      exact ⟨hsign_inv, hfs2, hdL, hdR, hprod_pos⟩
    rcases F.lt_trichotomy F.zero τ with hpos | heq | hneg
    · obtain ⟨j, hj⟩ := hsign_case F.one (Or.inl ⟨rfl, hpos⟩)
      exact ⟨C, m, d, j, h1, hm, ha_inv', ha_muger', hj⟩
    · exact absurd heq.symm hτ_ne
    · obtain ⟨j, hj⟩ := hsign_case (F.neg F.one) (Or.inr ⟨rfl, hneg⟩)
      exact ⟨C, m, d, j, h1, hm, ha_inv', ha_muger', hj⟩

end TYRealization

/-! ## Section 5: Main Theorem Assembly -/

end OMA.S_mo_195335

theorem OMA.solution : type_of% @OMA.S_mo_195335.main :=
  ⟨fun _ C X h1 hX ⟨d⟩ => OMA.S_mo_195335.part1_core C X h1 hX d,
   fun F C _ _ _ d₁ d₂ φ₀ j h1 hX => OMA.S_mo_195335.part2_core F C d₁ d₂ φ₀ j h1 hX,
   fun F => OMA.S_mo_195335.part3_core F,
   fun F => OMA.S_mo_195335.part4_core F⟩
