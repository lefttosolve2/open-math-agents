import OMAStatements.S_mo_249865
import Mathlib

namespace OMA.S_mo_249865.CE

open OMA.S_mo_249865

section General

variable {A B : Type} [Ring A] [Ring B] (φ : A →+* B)

def gen (N : Type) [AddCommGroup N] [Module A N] (b : B) (n : N) : BalancedTensor φ N :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (b, n))

variable {φ}

lemma gen_add_left {N : Type} [AddCommGroup N] [Module A N] (b₁ b₂ : B) (n : N) :
    gen φ N (b₁ + b₂) n = gen φ N b₁ n + gen φ N b₂ n := by
  have h : FreeAbelianGroup.of (b₁ + b₂, n) - FreeAbelianGroup.of (b₁, n)
      - FreeAbelianGroup.of (b₂, n) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨b₁, b₂, n, rfl⟩))
  have h2 := (QuotientAddGroup.eq_zero_iff _).2 h
  simp only [QuotientAddGroup.mk_sub] at h2
  unfold gen
  rw [sub_sub, sub_eq_zero] at h2
  exact h2

lemma gen_add_right {N : Type} [AddCommGroup N] [Module A N] (b : B) (n₁ n₂ : N) :
    gen φ N b (n₁ + n₂) = gen φ N b n₁ + gen φ N b n₂ := by
  have h : FreeAbelianGroup.of (b, n₁ + n₂) - FreeAbelianGroup.of (b, n₁)
      - FreeAbelianGroup.of (b, n₂) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inl (Or.inr ⟨b, n₁, n₂, rfl⟩))
  have h2 := (QuotientAddGroup.eq_zero_iff _).2 h
  simp only [QuotientAddGroup.mk_sub] at h2
  unfold gen
  rw [sub_sub, sub_eq_zero] at h2
  exact h2

lemma gen_smul {N : Type} [AddCommGroup N] [Module A N] (b : B) (a : A) (n : N) :
    gen φ N (b * φ a) n = gen φ N b (a • n) := by
  have h : FreeAbelianGroup.of (b * φ a, n) - FreeAbelianGroup.of (b, a • n) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inr ⟨b, a, n, rfl⟩)
  have h2 := (QuotientAddGroup.eq_zero_iff _).2 h
  simp only [QuotientAddGroup.mk_sub] at h2
  unfold gen
  rw [sub_eq_zero] at h2
  exact h2

lemma gen_zero_left {N : Type} [AddCommGroup N] [Module A N] (n : N) :
    gen φ N 0 n = 0 := by
  have := gen_add_left (φ := φ) (0 : B) 0 n
  simp only [add_zero] at this
  exact left_eq_add.mp this |>.symm ▸ rfl

def genHom (N : Type) [AddCommGroup N] [Module A N] (b : B) : N →+ BalancedTensor φ N :=
  AddMonoidHom.mk' (gen φ N b) (gen_add_right b)

def genHomL (N : Type) [AddCommGroup N] [Module A N] (n : N) : B →+ BalancedTensor φ N :=
  AddMonoidHom.mk' (fun b => gen φ N b n) (fun b₁ b₂ => gen_add_left b₁ b₂ n)

lemma hom_ext {N G : Type} [AddCommGroup N] [Module A N] [AddCommGroup G]
    (f g : BalancedTensor φ N →+ G) (h : ∀ b n, f (gen φ N b n) = g (gen φ N b n)) : f = g := by
  refine DFunLike.ext _ _ (fun x => ?_)
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    have : f.comp (QuotientAddGroup.mk' _) = g.comp (QuotientAddGroup.mk' _) :=
      FreeAbelianGroup.lift_ext _ _ (fun p => h p.1 p.2)
    exact DFunLike.congr_fun this z

lemma map_gen {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂] [Module A N₁] [Module A N₂]
    (f : N₁ →ₗ[A] N₂) (b : B) (n : N₁) :
    mapBalancedTensor φ f (gen φ N₁ b n) = gen φ N₂ b (f n) := by
  simp [mapBalancedTensor, gen]

end General

section Dual

variable {A B : Type} [Ring A] [Ring B] {φ : A →+* B} {k : ℕ} (c : Fin k → B → A)
  (hadd : ∀ i x y, c i (x + y) = c i x + c i y)
  (hmul : ∀ i x a, c i (x * φ a) = c i x * a)

include hadd hmul in
def phi (N : Type) [AddCommGroup N] [Module A N] : BalancedTensor φ N →+ (Fin k → N) :=
  QuotientAddGroup.lift (tensorRel φ N)
    (FreeAbelianGroup.lift (fun p : B × N => fun i => c i p.1 • p.2)) (by
      intro x hx
      have hle : tensorRel φ N ≤
          (FreeAbelianGroup.lift (fun p : B × N => fun i => c i p.1 • p.2)).ker := by
        rw [tensorRel, AddSubgroup.closure_le]
        rintro y ((⟨b₁, b₂, n, rfl⟩ | ⟨b, n₁, n₂, rfl⟩) | ⟨b, a, n, rfl⟩) <;>
        · rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
          funext i
          simp [hadd, hmul, add_smul, smul_add, mul_smul]
      exact hle hx)

lemma phi_gen (N : Type) [AddCommGroup N] [Module A N] (b : B) (n : N) :
    phi c hadd hmul N (gen φ N b n) = fun i => c i b • n := by
  simp [phi, gen]

end Dual

theorem flat_of_dual {A B : Type} [Ring A] [Ring B] (φ : A →+* B) {k : ℕ}
    (e : Fin k → B) (c : Fin k → B → A)
    (hadd : ∀ i x y, c i (x + y) = c i x + c i y)
    (hmul : ∀ i x a, c i (x * φ a) = c i x * a)
    (hsum : ∀ x, ∑ i, e i * φ (c i x) = x) : IsRightFlat φ := by
  intro N₁ N₂ _ _ _ _ f hf
  let psi : (Fin k → N₁) →+ BalancedTensor φ N₁ :=
    AddMonoidHom.mk' (fun v => ∑ i, gen φ N₁ (e i) (v i))
      (by intro v w; simp [gen_add_right, Finset.sum_add_distrib])
  have hpsi : ∀ x, psi (phi c hadd hmul N₁ x) = x := by
    intro x
    have : psi.comp (phi c hadd hmul N₁) = AddMonoidHom.id _ := by
      apply hom_ext
      intro b n
      simp only [AddMonoidHom.comp_apply, phi_gen, AddMonoidHom.id_apply, psi,
        AddMonoidHom.mk'_apply, ← gen_smul]
      have := map_sum (genHomL (φ := φ) N₁ n) (fun i => e i * φ (c i b)) Finset.univ
      simp only [genHomL, AddMonoidHom.mk'_apply] at this
      rw [← this, hsum]
    exact DFunLike.congr_fun this x
  have hnat : (phi c hadd hmul N₂).comp (mapBalancedTensor φ f) =
      (f.toAddMonoidHom.compLeft (Fin k)).comp (phi c hadd hmul N₁) := by
    apply hom_ext
    intro b n
    simp only [AddMonoidHom.comp_apply, map_gen, phi_gen]
    funext i
    simp
  intro x y hxy
  have h1 := congrArg (phi c hadd hmul N₂) hxy
  have h2 : phi c hadd hmul N₁ x = phi c hadd hmul N₁ y := by
    have hx := DFunLike.congr_fun hnat x
    have hy := DFunLike.congr_fun hnat y
    simp only [AddMonoidHom.comp_apply] at hx hy
    rw [hx, hy] at h1
    funext i
    exact hf (congrFun h1 i)
  rw [← hpsi x, ← hpsi y, h2]

section Concrete

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℤ
abbrev P2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

def Usub : Subring M2 where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    simp [ha]

lemma mem_Usub {M : M2} : M ∈ Usub ↔ M 1 0 = 0 := Iff.rfl

def Tsub : Subring M3 where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ 2 ∣ M 0 1 ∧ 2 ∣ M 2 1}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    simp only [Set.mem_setOf_eq, Matrix.mul_apply, Fin.sum_univ_three, ha1, ha2, hb1, hb2,
      mul_zero, zero_mul, add_zero, zero_add]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · exact dvd_add (dvd_add (dvd_mul_of_dvd_right hb3 _) (dvd_mul_of_dvd_left ha3 _))
        (dvd_mul_of_dvd_right hb4 _)
    · exact dvd_add (dvd_mul_of_dvd_left ha4 _) (dvd_mul_of_dvd_right hb4 _)
  one_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    simp only [Set.mem_setOf_eq, Matrix.add_apply, ha1, ha2, hb1, hb2, add_zero]
    exact ⟨trivial, trivial, dvd_add ha3 hb3, dvd_add ha4 hb4⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro a ⟨ha1, ha2, ha3, ha4⟩
    simp only [Set.mem_setOf_eq, Matrix.neg_apply, ha1, ha2, neg_zero]
    exact ⟨trivial, trivial, (dvd_neg).2 ha3, (dvd_neg).2 ha4⟩

lemma mem_Tsub {M : M3} : M ∈ Tsub ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ 2 ∣ M 0 1 ∧ 2 ∣ M 2 1 := Iff.rfl

abbrev U := ↥Usub
abbrev T := ↥Tsub

def iR : U →+* M2 := Usub.subtype

lemma iR_inj : Function.Injective iR := Subtype.val_injective

def iTfun (u : U) : T :=
  ⟨!![u.1 0 0, 0, u.1 0 1; 0, u.1 1 1, 0; 0, 0, u.1 1 1], by
    rw [mem_Tsub]; simp⟩

def iT : U →+* T where
  toFun := iTfun
  map_one' := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [iTfun]
  map_mul' := by
    intro u v
    have hu : u.1 1 0 = 0 := u.2
    have hv : v.1 1 0 = 0 := v.2
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [iTfun, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, hu, hv]
  map_zero' := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [iTfun]
  map_add' := by
    intro u v
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [iTfun]

lemma iT_apply (u : U) :
    (iT u).1 = !![u.1 0 0, 0, u.1 0 1; 0, u.1 1 1, 0; 0, 0, u.1 1 1] := rfl

lemma iT_inj : Function.Injective iT := by
  intro u v h
  have h' := congrArg Subtype.val h
  rw [iT_apply, iT_apply] at h'
  have hu : u.1 1 0 = 0 := u.2
  have hv : v.1 1 0 = 0 := v.2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using congrFun (congrFun h' 0) 0
  · simpa using congrFun (congrFun h' 0) 2
  · simp [hu, hv]
  · simpa using congrFun (congrFun h' 1) 1

def jR : M2 →+* P2 := (Int.castRingHom (ZMod 2)).mapMatrix

def jTfun (t : T) : P2 := !![(t.1 0 0 : ZMod 2), (t.1 0 2 : ZMod 2); 0, (t.1 2 2 : ZMod 2)]

lemma two_dvd_cast {a : ℤ} (h : 2 ∣ a) : (a : ZMod 2) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).2 h

def jT : T →+* P2 where
  toFun := jTfun
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jTfun]
  map_mul' := by
    intro t s
    obtain ⟨ht1, ht2, ht3, ht4⟩ := (mem_Tsub).1 t.2
    obtain ⟨hs1, hs2, hs3, hs4⟩ := (mem_Tsub).1 s.2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jTfun, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, ht1, ht2, hs1, hs2,
        two_dvd_cast ht3, two_dvd_cast ht4]
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jTfun]
  map_add' := by
    intro t s
    ext i j; fin_cases i <;> fin_cases j <;> simp [jTfun]

def mkU (a b d : ℤ) : U := ⟨!![a, b; 0, d], by rw [mem_Usub]; simp⟩

lemma mkU_val (a b d : ℤ) : (mkU a b d).1 = !![a, b; 0, d] := rfl

def cR : Fin 2 → M2 → U := ![fun r => mkU (r 0 0) (r 0 1) 0, fun r => mkU (r 1 0) (r 1 1) 0]

lemma flat_iR : IsRightFlat iR := by
  refine flat_of_dual iR ![!![1, 0; 0, 0], !![0, 0; 1, 0]] cR ?_ ?_ ?_
  · intro i x y
    fin_cases i <;> (apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
      simp [cR, mkU_val])
  · intro i x a
    have ha : a.1 1 0 = 0 := a.2
    fin_cases i <;> (apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
      simp [cR, mkU_val, iR, Matrix.mul_apply, Fin.sum_univ_two, ha])
  · intro x
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [cR, mkU_val, iR, Matrix.mul_apply, Fin.sum_univ_two]

def mkT (M : M3) (h : M ∈ Tsub) : T := ⟨M, h⟩

def eT : Fin 6 → T := ![
  ⟨!![1, 0, 0; 0, 0, 0; 0, 0, 0], by rw [mem_Tsub]; simp⟩,
  ⟨!![0, 2, 0; 0, 0, 0; 0, 0, 0], by rw [mem_Tsub]; simp⟩,
  ⟨!![0, 0, 0; 0, 1, 0; 0, 0, 0], by rw [mem_Tsub]; simp⟩,
  ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], by rw [mem_Tsub]; simp⟩,
  ⟨!![0, 0, 0; 0, 0, 0; 0, 2, 0], by rw [mem_Tsub]; simp⟩,
  ⟨!![0, 0, 0; 0, 0, 0; 0, 0, 1], by rw [mem_Tsub]; simp⟩]

def cT : Fin 6 → T → U := ![
  fun t => mkU (t.1 0 0) (t.1 0 2) 0,
  fun t => mkU 0 0 (t.1 0 1 / 2),
  fun t => mkU 0 0 (t.1 1 1),
  fun t => mkU 0 0 (t.1 1 2),
  fun t => mkU 0 0 (t.1 2 1 / 2),
  fun t => mkU 0 0 (t.1 2 2)]

lemma hsumT : ∀ x : T, ∑ i, eT i * iT (cT i x) = x := by
  intro x
  obtain ⟨hx1, hx2, ⟨m3, hx3⟩, ⟨m4, hx4⟩⟩ := (mem_Tsub).1 x.2
  rw [Fin.sum_univ_six]
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_mul, iT_apply]
  simp only [cT, eT, mkU_val, Matrix.cons_val, Matrix.of_apply]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hx1, hx2, hx3, hx4]


lemma flat_iT : IsRightFlat iT := by
  refine flat_of_dual iT eT cT ?_ ?_ ?_
  · intro i x y
    obtain ⟨hx1, hx2, hx3, hx4⟩ := (mem_Tsub).1 x.2
    obtain ⟨hy1, hy2, hy3, hy4⟩ := (mem_Tsub).1 y.2
    fin_cases i <;> (apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
      simp [cT, mkU_val]) <;> omega
  · intro i x a
    have ha : a.1 1 0 = 0 := a.2
    obtain ⟨hx1, hx2, ⟨m3, hx3⟩, ⟨m4, hx4⟩⟩ := (mem_Tsub).1 x.2
    fin_cases i <;> (apply Subtype.ext; ext p q; fin_cases p <;> fin_cases q <;>
      simp [cT, mkU_val, iT_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, ha,
        hx1, hx2, hx3, hx4, mul_assoc])
  · exact hsumT

lemma key {S : Type} [Ring S] (g : M2 →+* S) (h : T →+* S) (hc : ∀ u, g (iR u) = h (iT u)) :
    (2 : S) = 0 ∧ h (eT 2) = 0 ∧ h (eT 3) = 0 ∧ h (eT 4) = 0 := by
  have e1 : iT (mkU 0 1 0) * eT 2 = 0 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [eT, iT_apply, mkU_val, Matrix.mul_apply, Fin.sum_univ_three]
  have e2 : (!![0, 0; 1, 0] : M2) * iR (mkU 0 1 0) = iR (mkU 0 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [iR, mkU_val, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : iT (mkU 0 0 1) * eT 2 = eT 2 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [eT, iT_apply, mkU_val, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : h (eT 2) = 0 := by
    have := congrArg h e3
    rw [map_mul, ← hc, ← e2, map_mul, hc, mul_assoc, ← map_mul, e1, map_zero, mul_zero] at this
    exact this.symm
  have e4 : eT 4 * eT 2 = eT 4 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [eT, Matrix.mul_apply, Fin.sum_univ_three]
  have h4 : h (eT 4) = 0 := by
    rw [← e4, map_mul, h2, mul_zero]
  have e5 : eT 2 * eT 3 = eT 3 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [eT, Matrix.mul_apply, Fin.sum_univ_three]
  have h3 : h (eT 3) = 0 := by
    rw [← e5, map_mul, h2, zero_mul]
  have e6 : iT (mkU 0 0 2) = eT 2 + eT 2 + eT 4 * eT 3 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [eT, iT_apply, mkU_val, Matrix.mul_apply, Fin.sum_univ_three]
  have h6 : g (iR (mkU 0 0 2)) = 0 := by
    rw [hc, e6, map_add, map_add, map_mul, h2, h4]; simp
  have e7 : (1 + 1 : M2) = !![0, 1; 0, 0] * iR (mkU 0 0 2) * !![0, 0; 1, 0] + iR (mkU 0 0 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [iR, mkU_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨?_, h2, h3, h4⟩
  have := congrArg g e7
  rw [map_add, map_add, map_mul, map_mul, h6, map_one] at this
  rw [← one_add_one_eq_two]
  simpa using this

def liftP (M : P2) : M2 := M.map (fun x => ((x.val : ℕ) : ℤ))

lemma jR_liftP : Function.RightInverse liftP jR := by
  intro M
  ext i j
  simp [jR, liftP]

lemma ker_le {S : Type} [Ring S] (g : M2 →+* S) (h2 : (2 : S) = 0) :
    RingHom.ker jR ≤ RingHom.ker g := by
  intro M hM
  rw [RingHom.mem_ker] at hM ⊢
  have hd : ∀ i j, 2 ∣ M i j := by
    intro i j
    have := congrFun (congrFun hM i) j
    simp only [jR, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  have : M = M.map (fun x => x / 2) + M.map (fun x => x / 2) := by
    ext i j
    have := hd i j
    simp only [Matrix.add_apply, Matrix.map_apply]
    omega
  rw [this, map_add, ← two_mul, h2, zero_mul]

lemma T_hom_ext {S : Type} [Ring S] (φ1 φ2 : T →+* S) (hi : ∀ u, φ1 (iT u) = φ2 (iT u))
    (he : ∀ i, φ1 (eT i) = φ2 (eT i)) : φ1 = φ2 := by
  ext x
  rw [← hsumT x]
  simp [map_sum, map_mul, hi, he]

lemma eT0 : eT 0 = iT (mkU 1 0 0) := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [eT, iT_apply, mkU_val]

lemma eT1 : eT 1 = iT (mkU 0 1 0) * eT 4 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [eT, iT_apply, mkU_val, Matrix.mul_apply, Fin.sum_univ_three]

lemma eT5 : eT 5 = iT (mkU 0 0 1) - eT 2 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [eT, iT_apply, mkU_val]

lemma jT_eT (i : Fin 6) (hi : i = 2 ∨ i = 3 ∨ i = 4) : jT (eT i) = 0 := by
  rcases hi with rfl | rfl | rfl <;>
  · ext p q; fin_cases p <;> fin_cases q <;> simp [jT, jTfun, eT]

lemma hcomm : jR.comp iR = jT.comp iT := by
  ext u i j
  have hu : u.1 1 0 = 0 := u.2
  fin_cases i <;> fin_cases j <;> simp [jR, jT, jTfun, iR, iT_apply, hu]

open CategoryTheory CategoryTheory.Limits in
theorem isPushout : IsPushout (RingCat.ofHom iR) (RingCat.ofHom iT)
    (RingCat.ofHom jR) (RingCat.ofHom jT) := by
  have w : CommSq (RingCat.ofHom iR) (RingCat.ofHom iT) (RingCat.ofHom jR) (RingCat.ofHom jT) :=
    ⟨by rw [← RingCat.ofHom_comp, ← RingCat.ofHom_comp, hcomm]⟩
  have hc : ∀ (s : PushoutCocone (RingCat.ofHom iR) (RingCat.ofHom iT)) (u : U),
      s.inl.hom (iR u) = s.inr.hom (iT u) := by
    intro s u
    have := congrArg (fun f => RingCat.Hom.hom f u) s.condition
    simpa using this
  let desc : ∀ s : PushoutCocone (RingCat.ofHom iR) (RingCat.ofHom iT), P2 →+* s.pt :=
    fun s => jR.liftOfRightInverse liftP jR_liftP
      ⟨s.inl.hom, ker_le _ (key s.inl.hom s.inr.hom (hc s)).1⟩
  have hdesc : ∀ s x, desc s (jR x) = s.inl.hom x := fun s x =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine IsPushout.of_isColimit' w (PushoutCocone.IsColimit.mk w.w
    (fun s => RingCat.ofHom (desc s)) ?_ ?_ ?_)
  · intro s
    apply RingCat.hom_ext
    ext x
    simp [hdesc]
  · intro s
    apply RingCat.hom_ext
    obtain ⟨_, h2, h3, h4⟩ := key s.inl.hom s.inr.hom (hc s)
    have hi : ∀ u, (desc s).comp jT (iT u) = s.inr.hom (iT u) := by
      intro u
      have := congrArg (fun f => f u) hcomm
      simp only [RingHom.comp_apply] at this
      simp only [RingHom.comp_apply, ← this, hdesc, hc]
    have := T_hom_ext ((desc s).comp jT) s.inr.hom hi (by
      intro i
      fin_cases i
      · show desc s (jT (eT 0)) = s.inr.hom (eT 0)
        rw [eT0]; exact hi _
      · show desc s (jT (eT 1)) = s.inr.hom (eT 1)
        rw [eT1, map_mul, map_mul, map_mul, jT_eT 4 (by simp), h4, map_zero, mul_zero, mul_zero]
      · show desc s (jT (eT 2)) = s.inr.hom (eT 2)
        rw [jT_eT 2 (by simp), map_zero, h2]
      · show desc s (jT (eT 3)) = s.inr.hom (eT 3)
        rw [jT_eT 3 (by simp), map_zero, h3]
      · show desc s (jT (eT 4)) = s.inr.hom (eT 4)
        rw [jT_eT 4 (by simp), map_zero, h4]
      · show desc s (jT (eT 5)) = s.inr.hom (eT 5)
        rw [eT5, map_sub, map_sub, map_sub, jT_eT 2 (by simp), h2, map_zero, sub_zero, sub_zero]
        exact hi _)
    simpa using this
  · intro s m h1 _
    apply RingCat.hom_ext
    ext x
    rw [← jR_liftP x]
    have := congrArg (fun f => RingCat.Hom.hom f (liftP x)) h1
    simp only [RingCat.hom_comp, RingCat.hom_ofHom, RingHom.comp_apply] at this
    simp [this, hdesc]

lemma not_flat : ¬ IsRightFlat jR := by
  intro hfl
  let f : M2 →ₗ[M2] M2 := (2 : ℕ) • LinearMap.id
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, LinearMap.smul_apply, LinearMap.id_apply] at hxy
    ext i j
    have := congrFun (congrFun hxy i) j
    simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
    omega
  have hinj := hfl M2 M2 f hf
  have h0 : mapBalancedTensor jR f (gen jR M2 1 1) = 0 := by
    rw [map_gen]
    have e : f 1 = (2 • (1 : M2)) • (1 : M2) := by simp [f]
    have e2 : jR (2 • (1 : M2)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [jR, Matrix.one_apply] <;> decide
    rw [e, ← gen_smul, e2, mul_zero, gen_zero_left]
  have h1 : gen jR M2 (1 : P2) (1 : M2) = 0 := hinj (by rw [h0, map_zero])
  let Ψ : BalancedTensor jR M2 →+ ZMod 2 :=
    QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun p : P2 × M2 => (p.1 * jR p.2) 0 0) (by
      intro x hx
      have hle : tensorRel jR M2 ≤
          (FreeAbelianGroup.lift fun p : P2 × M2 => (p.1 * jR p.2) 0 0).ker := by
        rw [tensorRel, AddSubgroup.closure_le]
        rintro y ((⟨b₁, b₂, n, rfl⟩ | ⟨b, n₁, n₂, rfl⟩) | ⟨b, a, n, rfl⟩) <;>
        · rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
          simp [add_mul, mul_add, mul_assoc, smul_eq_mul]
      exact hle hx)
  have hΨ : Ψ (gen jR M2 1 1) = 1 := by simp [Ψ, gen]
  rw [h1, map_zero] at hΨ
  exact absurd hΨ (by decide)

end Concrete

end OMA.S_mo_249865.CE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249865.main) := by
  intro h
  open OMA.S_mo_249865.CE in
  exact not_flat (h U M2 T P2 iR iT jR jT iR_inj iT_inj flat_iR flat_iT isPushout)
