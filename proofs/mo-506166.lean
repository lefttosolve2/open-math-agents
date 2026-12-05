import OMAStatements.S_mo_506166
import Mathlib

/-
Disproof. Counterexample: the monomial subring R of the group algebra F_2[Z^3]
(exponents (i, j, k), a = x^(1,0,0), b = x^(0,1,0)) spanned by the monomials with
  k = 0 and i, j >= 0,   or   k >= 2 and (i >= 0 or j >= 0),   or   k >= 4.
R is a domain (subring of a domain).  Every monomial of R other than 1 is divisible in R
by a or by b, so R/(a, b) has at most 2 elements.  The monomials w2 = x^(0,0,2) and
w3 = x^(0,0,3) are divisible by a and by b, but none of w2, w3, w2 - w3 is divisible by a*b
(the coefficient at exponent (-1,-1,2) resp. (-1,-1,3) of the cofactor would be nonzero),
so (I ∩ J)/(I * J) has at least 3 elements 0, w2, w3.
-/

universe u

namespace OMA506166

abbrev F : Type u := ULift.{u} (ZMod 2)
abbrev G : Type := ℤ × ℤ × ℤ
abbrev A : Type u := AddMonoidAlgebra F.{u} G

def inM (m : G) : Prop :=
  (m.2.2 = 0 ∧ 0 ≤ m.1 ∧ 0 ≤ m.2.1) ∨ (2 ≤ m.2.2 ∧ (0 ≤ m.1 ∨ 0 ≤ m.2.1)) ∨ 4 ≤ m.2.2

instance : DecidablePred inM := fun m => by unfold inM; infer_instance

lemma inM_add {m n : G} (hm : inM m) (hn : inM n) : inM (m + n) := by
  unfold inM at *
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma inM_zero : inM 0 := by decide

lemma inM_split {m : G} (hm : inM m) : m = 0 ∨ inM (m - (1, 0, 0)) ∨ inM (m - (0, 1, 0)) := by
  obtain ⟨i, j, k⟩ := m
  unfold inM at *
  simp only [Prod.mk_sub_mk, Prod.mk_eq_zero, sub_zero] at *
  omega

lemma F_cases (c : F.{u}) : c = 0 ∨ c = 1 := by
  obtain ⟨c⟩ := c
  fin_cases c
  · left; rfl
  · right; rfl


noncomputable def R0 : Subring A.{u} where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → inM m}
  mul_mem' := by
    intro f g hf hg m hm
    classical
    have h1 : m ∈ (f * g).coeff.support := Finsupp.mem_support_iff.2 hm
    have h2 := AddMonoidAlgebra.support_coeff_mul_subset f g h1
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 h2
    exact inM_add (hf x (Finsupp.mem_support_iff.1 hx)) (hg y (Finsupp.mem_support_iff.1 hy))
  one_mem' := by
    intro m hm
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hm
    split_ifs at hm with h
    · exact h ▸ inM_zero
    · exact absurd rfl hm
  add_mem' := by
    intro f g hf hg m hm
    by_contra hcon
    apply hm
    have h1 : f.coeff m = 0 := by by_contra h; exact hcon (hf m h)
    have h2 : g.coeff m = 0 := by by_contra h; exact hcon (hg m h)
    simp [h1, h2]
  zero_mem' := by
    intro m hm
    exact absurd rfl hm
  neg_mem' := by
    intro f hf m hm
    apply hf m
    intro h
    apply hm
    simp [h]


lemma mem_R0 (f : A.{u}) : f ∈ R0.{u} ↔ ∀ m, f.coeff m ≠ 0 → inM m := Iff.rfl

noncomputable def mono (m : G) (r : F.{u}) (h : inM m) : ↥R0.{u} :=
  ⟨AddMonoidAlgebra.single m r, by
    intro m' hm'
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hm'
    split_ifs at hm' with h'
    · exact h' ▸ h
    · exact absurd rfl hm'⟩

lemma coe_mono (m : G) (r : F.{u}) (h : inM m) :
    ((mono m r h : ↥R0.{u}) : A.{u}) = AddMonoidAlgebra.single m r := rfl

noncomputable def a0 : ↥R0.{u} := mono (1, 0, 0) 1 (by decide)
noncomputable def b0 : ↥R0.{u} := mono (0, 1, 0) 1 (by decide)
noncomputable def w2 : ↥R0.{u} := mono (0, 0, 2) 1 (by decide)
noncomputable def w3 : ↥R0.{u} := mono (0, 0, 3) 1 (by decide)

lemma mono_ne_zero (m : G) (h : inM m) : mono m (1 : F.{u}) h ≠ 0 := by
  intro e
  have e' := congrArg Subtype.val e
  rw [coe_mono] at e'
  exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.1 e')

lemma mono_dvd (m n : G) (hm : inM m) (hn : inM n) (hd : inM (n - m)) :
    mono m (1 : F.{u}) hm ∣ mono n 1 hn :=
  ⟨mono (n - m) 1 hd, Subtype.ext (by
    rw [Subring.coe_mul, coe_mono, coe_mono, coe_mono, AddMonoidAlgebra.single_mul_single,
      add_sub_cancel, one_mul])⟩

lemma coeff_of_dvd (y : ↥R0.{u}) (h : a0 * b0 ∣ y) (m : G) (hm : ¬ inM (m - (1, 1, 0))) :
    (y : A.{u}).coeff m = 0 := by
  obtain ⟨g, rfl⟩ := h
  by_contra hne
  apply hm
  have e : ((a0 * b0 * g : ↥R0.{u}) : A.{u}) = AddMonoidAlgebra.single (1, 1, 0) 1 * (g : A.{u}) := by
    rw [Subring.coe_mul, Subring.coe_mul, a0, b0, coe_mono, coe_mono,
      AddMonoidAlgebra.single_mul_single, one_mul]
    rfl
  rw [e, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hne
  have := (mem_R0 _).1 g.2 _ hne
  rwa [neg_add_eq_sub] at this

lemma n1 : ¬ (a0.{u} * b0 ∣ w2) := by
  intro h
  have := coeff_of_dvd w2 h (0, 0, 2) (by decide)
  rw [w2, coe_mono, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  exact one_ne_zero this

lemma n2 : ¬ (a0.{u} * b0 ∣ w3) := by
  intro h
  have := coeff_of_dvd w3 h (0, 0, 3) (by decide)
  rw [w3, coe_mono, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  exact one_ne_zero this

lemma n3 : ¬ (a0.{u} * b0 ∣ w2 - w3) := by
  intro h
  have := coeff_of_dvd (w2 - w3) h (0, 0, 2) (by decide)
  rw [AddSubgroupClass.coe_sub, w2, w3, coe_mono, coe_mono, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_apply, if_neg (by decide), sub_zero] at this
  exact one_ne_zero this

lemma decomp (f : A.{u}) (hf : f ∈ R0.{u}) : ∃ g h : ↥R0.{u}, ∃ c : F.{u},
    f = AddMonoidAlgebra.single 0 c + (a0 : A.{u}) * (g : A.{u}) + (b0 : A.{u}) * (h : A.{u}) := by
  induction f using AddMonoidAlgebra.induction with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | single_add m r x hm hr ih =>
    rw [mem_R0] at hf
    have hx : x ∈ R0 := by
      intro m' hm'
      apply hf m'
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs with h
      · subst h; exact absurd (Finsupp.mem_support_iff.2 hm') hm
      · simpa using hm'
    have hmM : inM m := by
      apply hf m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hm, add_zero]
      exact hr
    obtain ⟨g, h, c, e⟩ := ih hx
    rcases inM_split hmM with rfl | h1 | h2
    · refine ⟨g, h, r + c, ?_⟩
      rw [e, AddMonoidAlgebra.single_add]; abel
    · refine ⟨g + mono (m - (1, 0, 0)) r h1, h, c, ?_⟩
      have e2 : (a0 : A.{u}) * (mono (m - (1, 0, 0)) r h1 : ↥R0.{u}) = AddMonoidAlgebra.single m r := by
        rw [a0, coe_mono, coe_mono, AddMonoidAlgebra.single_mul_single, add_sub_cancel, one_mul]
      rw [e, Subring.coe_add, mul_add, e2]
      abel
    · refine ⟨g, h + mono (m - (0, 1, 0)) r h2, c, ?_⟩
      have e2 : (b0 : A.{u}) * (mono (m - (0, 1, 0)) r h2 : ↥R0.{u}) = AddMonoidAlgebra.single m r := by
        rw [b0, coe_mono, coe_mono, AddMonoidAlgebra.single_mul_single, add_sub_cancel, one_mul]
      rw [e, Subring.coe_add, mul_add, e2]
      abel

lemma H1 (x : ↥R0.{u}) : ∃ g h : ↥R0.{u}, x = a0 * g + b0 * h ∨ x = 1 + a0 * g + b0 * h := by
  obtain ⟨g, h, c, e⟩ := decomp x.1 x.2
  refine ⟨g, h, ?_⟩
  rcases F_cases c with rfl | rfl
  · left; apply Subtype.ext; rw [e]; simp
  · right; apply Subtype.ext; rw [e]; simp [AddMonoidAlgebra.one_def]

lemma key (R : Type u) [CommRing R] [IsDomain R] (a b w w' : R)
    (h1 : ∀ x : R, ∃ g h : R, x = a * g + b * h ∨ x = 1 + a * g + b * h)
    (haw : a ∣ w) (hbw : b ∣ w) (haw' : a ∣ w') (hbw' : b ∣ w')
    (hn1 : ¬ a * b ∣ w) (hn2 : ¬ a * b ∣ w') (hn3 : ¬ a * b ∣ w - w')
    (I J : Ideal R) (hI : I = Ideal.span {a}) (hJ : J = Ideal.span {b})
    (K : Submodule R ↥(I ⊓ J : Ideal R))
    (hK : K = Submodule.comap (I ⊓ J : Ideal R).subtype (I * J)) :
    ¬ (Cardinal.mk (↥(I ⊓ J : Ideal R) ⧸ K) ≤ Cardinal.mk (R ⧸ (I ⊔ J))) := by
  intro hle
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
  have mem : ∀ y : R, a ∣ y → b ∣ y → y ∈ (I ⊓ J : Ideal R) := fun y hy hy' =>
    Submodule.mem_inf.2 ⟨hI ▸ Ideal.mem_span_singleton.2 hy, hJ ▸ Ideal.mem_span_singleton.2 hy'⟩
  have hq : ∀ (y z : R) (hy : y ∈ (I ⊓ J : Ideal R)) (hz : z ∈ (I ⊓ J : Ideal R)),
      (Submodule.Quotient.mk (⟨y, hy⟩ : ↥(I ⊓ J : Ideal R)) : ↥(I ⊓ J : Ideal R) ⧸ K) =
        Submodule.Quotient.mk (⟨z, hz⟩ : ↥(I ⊓ J : Ideal R)) → a * b ∣ y - z := by
    intro y z hy hz e
    have h2 := (Submodule.Quotient.eq K).1 e
    rw [hK, Submodule.mem_comap] at h2
    have h3 : y - z ∈ I * J := h2
    rw [hI, hJ, Ideal.span_singleton_mul_span_singleton] at h3
    exact Ideal.mem_span_singleton.1 h3
  have two : ∀ t : R ⧸ (I ⊔ J), t = 0 ∨ t = 1 := by
    intro t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hI : ∀ g h : R, a * g + b * h ∈ I ⊔ J := fun g h =>
      (I ⊔ J).add_mem
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (hI ▸ Ideal.mem_span_singleton_self a)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (hJ ▸ Ideal.mem_span_singleton_self b)))
    obtain ⟨g, h, e | e⟩ := h1 x
    · left
      rw [Ideal.Quotient.eq_zero_iff_mem, e]
      exact hI g h
    · right
      rw [Ideal.Quotient.mk_eq_one_iff_sub_mem, e]
      have e3 : 1 + a * g + b * h - 1 = a * g + b * h := by ring
      rw [e3]
      exact hI g h
  have m0 : (0 : R) ∈ (I ⊓ J : Ideal R) := (I ⊓ J).zero_mem
  have m1 := mem w haw hbw
  have m2 := mem w' haw' hbw'
  have d1 : f (Submodule.Quotient.mk ⟨w, m1⟩) ≠ f (Submodule.Quotient.mk ⟨0, m0⟩) := fun e =>
    hn1 (by simpa using hq w 0 m1 m0 (f.injective e))
  have d2 : f (Submodule.Quotient.mk ⟨w', m2⟩) ≠ f (Submodule.Quotient.mk ⟨0, m0⟩) := fun e =>
    hn2 (by simpa using hq w' 0 m2 m0 (f.injective e))
  have d3 : f (Submodule.Quotient.mk ⟨w, m1⟩) ≠ f (Submodule.Quotient.mk ⟨w', m2⟩) := fun e =>
    hn3 (hq w w' m1 m2 (f.injective e))
  rcases two (f (Submodule.Quotient.mk ⟨0, m0⟩)) with e0 | e0 <;>
  rcases two (f (Submodule.Quotient.mk ⟨w, m1⟩)) with e1 | e1 <;>
  rcases two (f (Submodule.Quotient.mk ⟨w', m2⟩)) with e2 | e2 <;>
  first
    | exact d1 (e1.trans e0.symm)
    | exact d2 (e2.trans e0.symm)
    | exact d3 (e1.trans e2.symm)

end OMA506166

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506166.main) := by
  intro h
  exact OMA506166.key (↥OMA506166.R0) OMA506166.a0 OMA506166.b0 OMA506166.w2 OMA506166.w3
    OMA506166.H1
    (OMA506166.mono_dvd _ _ _ _ (by decide)) (OMA506166.mono_dvd _ _ _ _ (by decide))
    (OMA506166.mono_dvd _ _ _ _ (by decide)) (OMA506166.mono_dvd _ _ _ _ (by decide))
    OMA506166.n1 OMA506166.n2 OMA506166.n3 _ _ rfl rfl _ rfl
    (h (↥OMA506166.R0) OMA506166.a0 OMA506166.b0
      (OMA506166.mono_ne_zero _ _) (OMA506166.mono_ne_zero _ _))
