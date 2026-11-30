import OMAStatements.S_mo_210000

open scoped TensorProduct BigOperators

namespace MO210000Proof

structure SL2 where
  e : ℚ
  h : ℚ
  f : ℚ

lemma SL2.ext {x y : SL2} (he : x.e = y.e) (hh : x.h = y.h) (hf : x.f = y.f) : x = y := by
  cases x; cases y; congr

instance : Zero SL2 := ⟨⟨0, 0, 0⟩⟩
instance : Add SL2 := ⟨fun x y => ⟨x.e + y.e, x.h + y.h, x.f + y.f⟩⟩
instance : Neg SL2 := ⟨fun x => ⟨-x.e, -x.h, -x.f⟩⟩
instance : Sub SL2 := ⟨fun x y => ⟨x.e - y.e, x.h - y.h, x.f - y.f⟩⟩
instance : SMul ℕ SL2 := ⟨fun n x => ⟨n • x.e, n • x.h, n • x.f⟩⟩
instance : SMul ℤ SL2 := ⟨fun n x => ⟨n • x.e, n • x.h, n • x.f⟩⟩
instance : SMul ℚ SL2 := ⟨fun c x => ⟨c * x.e, c * x.h, c * x.f⟩⟩

@[simp] lemma zero_e : (0 : SL2).e = 0 := rfl
@[simp] lemma zero_h : (0 : SL2).h = 0 := rfl
@[simp] lemma zero_f : (0 : SL2).f = 0 := rfl
@[simp] lemma add_e (x y : SL2) : (x + y).e = x.e + y.e := rfl
@[simp] lemma add_h (x y : SL2) : (x + y).h = x.h + y.h := rfl
@[simp] lemma add_f (x y : SL2) : (x + y).f = x.f + y.f := rfl
@[simp] lemma neg_e (x : SL2) : (-x).e = -x.e := rfl
@[simp] lemma neg_h (x : SL2) : (-x).h = -x.h := rfl
@[simp] lemma neg_f (x : SL2) : (-x).f = -x.f := rfl
@[simp] lemma sub_e (x y : SL2) : (x - y).e = x.e - y.e := rfl
@[simp] lemma sub_h (x y : SL2) : (x - y).h = x.h - y.h := rfl
@[simp] lemma sub_f (x y : SL2) : (x - y).f = x.f - y.f := rfl
@[simp] lemma smul_e (c : ℚ) (x : SL2) : (c • x).e = c * x.e := rfl
@[simp] lemma smul_h (c : ℚ) (x : SL2) : (c • x).h = c * x.h := rfl
@[simp] lemma smul_f (c : ℚ) (x : SL2) : (c • x).f = c * x.f := rfl

instance : AddCommGroup SL2 where
  add_assoc a b c := by apply SL2.ext <;> simp [add_assoc]
  zero_add a := by apply SL2.ext <;> simp
  add_zero a := by apply SL2.ext <;> simp
  add_comm a b := by apply SL2.ext <;> simp [add_comm]
  neg_add_cancel a := by apply SL2.ext <;> simp
  sub_eq_add_neg a b := by apply SL2.ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℚ SL2 where
  one_smul a := by apply SL2.ext <;> simp
  mul_smul c d a := by apply SL2.ext <;> simp [mul_assoc]
  smul_zero c := by apply SL2.ext <;> simp
  smul_add c a b := by apply SL2.ext <;> simp [mul_add]
  add_smul c d a := by apply SL2.ext <;> simp [add_mul]
  zero_smul a := by apply SL2.ext <;> simp

instance : Bracket SL2 SL2 :=
  ⟨fun x y => ⟨2 * (x.h * y.e - x.e * y.h), x.e * y.f - x.f * y.e, 2 * (x.f * y.h - x.h * y.f)⟩⟩

@[simp] lemma bracket_e (x y : SL2) : ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] lemma bracket_h (x y : SL2) : ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] lemma bracket_f (x y : SL2) : ⁅x, y⁆.f = 2 * (x.f * y.h - x.h * y.f) := rfl

instance : LieRing SL2 where
  add_lie x y z := by apply SL2.ext <;> simp <;> ring
  lie_add x y z := by apply SL2.ext <;> simp <;> ring
  lie_self x := by apply SL2.ext <;> simp <;> ring
  leibniz_lie x y z := by apply SL2.ext <;> simp <;> ring

instance : LieAlgebra ℚ SL2 where
  lie_smul c x y := by apply SL2.ext <;> simp <;> ring

def sl2Equiv : SL2 ≃ₗ[ℚ] Fin 3 → ℚ where
  toFun x := ![x.e, x.h, x.f]
  invFun v := ⟨v 0, v 1, v 2⟩
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv x := by apply SL2.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

lemma sl2_finiteDimensional : FiniteDimensional ℚ SL2 :=
  Module.Finite.equiv sl2Equiv.symm

def E : SL2 := ⟨1, 0, 0⟩
def H : SL2 := ⟨0, 1, 0⟩
def F : SL2 := ⟨0, 0, 1⟩

lemma sl2_isSimple : LieAlgebra.IsSimple ℚ SL2 where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      rw [eq_top_iff]
      have hne : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push_neg at h
        apply hI
        ext x
        simp only [LieSubmodule.mem_bot]
        exact ⟨h x, fun hx => hx ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hne
      have hHE : ∀ y : SL2, y ∈ I → (⟨2 * y.e, 0, -2 * y.f⟩ : SL2) ∈ I := fun y hy => by
        have h1 : ⁅H, y⁆ ∈ I := I.lie_mem (x := H) hy
        have heq : (⟨2 * y.e, 0, -2 * y.f⟩ : SL2) = ⁅H, y⁆ := by apply SL2.ext <;> simp [H]
        rwa [heq]
      have hH2 : ∀ y : SL2, y ∈ I → (⟨4 * y.e, 0, 4 * y.f⟩ : SL2) ∈ I := fun y hy => by
        have h1 := hHE _ (hHE y hy)
        have heq : (⟨4 * y.e, 0, 4 * y.f⟩ : SL2) = ⟨2 * (2 * y.e), 0, -2 * (-2 * y.f)⟩ := by
          apply SL2.ext <;> simp <;> ring
        rwa [heq]
      have he_mem : E ∈ I → H ∈ I ∧ F ∈ I := fun hE => by
        have hH : H ∈ I := by
          have h1 : ⁅F, E⁆ ∈ I := I.lie_mem (x := F) hE
          have hneg : -H ∈ I := by
            have heq : -H = ⁅F, E⁆ := by apply SL2.ext <;> simp [E, F, H]
            rwa [heq]
          simpa using I.neg_mem hneg
        have hF : F ∈ I := by
          have h1 : ⁅F, H⁆ ∈ I := I.lie_mem (x := F) hH
          have h2F : (2 : ℚ) • F ∈ I := by
            have heq : (2 : ℚ) • F = ⁅F, H⁆ := by apply SL2.ext <;> simp [F, H]
            rwa [heq]
          have h2 : (1 / 2 : ℚ) • ((2 : ℚ) • F) ∈ I := I.smul_mem (1 / 2 : ℚ) h2F
          have heq : F = (1 / 2 : ℚ) • ((2 : ℚ) • F) := by apply SL2.ext <;> simp [F]
          rwa [heq]
        exact ⟨hH, hF⟩
      have hf_mem : F ∈ I → E ∈ I ∧ H ∈ I := fun hF => by
        have hH : H ∈ I := by
          have h1 : ⁅E, F⁆ ∈ I := I.lie_mem (x := E) hF
          have heq : H = ⁅E, F⁆ := by apply SL2.ext <;> simp [E, F, H]
          rwa [heq]
        have hE : E ∈ I := by
          have h1 : ⁅E, H⁆ ∈ I := I.lie_mem (x := E) hH
          have h2E : (-2 : ℚ) • E ∈ I := by
            have heq : (-2 : ℚ) • E = ⁅E, H⁆ := by apply SL2.ext <;> simp [E, H]
            rwa [heq]
          have h2 : (-1 / 2 : ℚ) • ((-2 : ℚ) • E) ∈ I := I.smul_mem (-1 / 2 : ℚ) h2E
          have heq : E = (-1 / 2 : ℚ) • ((-2 : ℚ) • E) := by apply SL2.ext <;> simp [E]
          rwa [heq]
        exact ⟨hE, hH⟩
      have hh_mem : H ∈ I → E ∈ I ∧ F ∈ I := fun hH => by
        have hE : E ∈ I := by
          have h1 : ⁅E, H⁆ ∈ I := I.lie_mem (x := E) hH
          have h2E : (-2 : ℚ) • E ∈ I := by
            have heq : (-2 : ℚ) • E = ⁅E, H⁆ := by apply SL2.ext <;> simp [E, H]
            rwa [heq]
          have h2 : (-1 / 2 : ℚ) • ((-2 : ℚ) • E) ∈ I := I.smul_mem (-1 / 2 : ℚ) h2E
          have heq : E = (-1 / 2 : ℚ) • ((-2 : ℚ) • E) := by apply SL2.ext <;> simp [E]
          rwa [heq]
        exact ⟨hE, (he_mem hE).2⟩
      have hall : E ∈ I ∧ H ∈ I ∧ F ∈ I := by
        have hx1 := hHE x hxI
        have hx2 := hH2 x hxI
        have h8e : (8 * x.e) • E ∈ I := by
          have hsum : (2 : ℚ) • ({ e := 2 * x.e, h := 0, f := -2 * x.f } : SL2) +
              ({ e := 4 * x.e, h := 0, f := 4 * x.f } : SL2) ∈ I :=
            I.add_mem (I.smul_mem (2 : ℚ) hx1) hx2
          have heq : (8 * x.e) • E = (2 : ℚ) • ({ e := 2 * x.e, h := 0, f := -2 * x.f } : SL2) +
              ({ e := 4 * x.e, h := 0, f := 4 * x.f } : SL2) := by
            apply SL2.ext <;> simp [E] <;> ring
          rwa [heq]
        have h8f : (8 * x.f) • F ∈ I := by
          have hsub : ({ e := 4 * x.e, h := 0, f := 4 * x.f } : SL2) -
              (2 : ℚ) • ({ e := 2 * x.e, h := 0, f := -2 * x.f } : SL2) ∈ I :=
            I.sub_mem hx2 (I.smul_mem (2 : ℚ) hx1)
          have heq : (8 * x.f) • F = ({ e := 4 * x.e, h := 0, f := 4 * x.f } : SL2) -
              (2 : ℚ) • ({ e := 2 * x.e, h := 0, f := -2 * x.f } : SL2) := by
            apply SL2.ext <;> simp [F] <;> ring
          rwa [heq]
        by_cases hxe : x.e ≠ 0
        · have hE : E ∈ I := by
            have := I.smul_mem (8 * x.e)⁻¹ h8e
            have hne8 : 8 * x.e ≠ 0 := mul_ne_zero (by norm_num) hxe
            rwa [smul_smul, inv_mul_cancel₀ hne8, one_smul] at this
          exact ⟨hE, he_mem hE⟩
        · push_neg at hxe
          by_cases hxf : x.f ≠ 0
          · have hF : F ∈ I := by
              have := I.smul_mem (8 * x.f)⁻¹ h8f
              have hne8 : 8 * x.f ≠ 0 := mul_ne_zero (by norm_num) hxf
              rwa [smul_smul, inv_mul_cancel₀ hne8, one_smul] at this
            exact ⟨(hf_mem hF).1, (hf_mem hF).2, hF⟩
          · push_neg at hxf
            have hxh : x.h ≠ 0 := by
              intro h0
              exact hx0 (by apply SL2.ext <;> assumption)
            have hH : H ∈ I := by
              have hxH : x = x.h • H := by apply SL2.ext <;> simp [H, hxe, hxf]
              rw [hxH] at hxI
              have := I.smul_mem x.h⁻¹ hxI
              rwa [smul_smul, inv_mul_cancel₀ hxh, one_smul] at this
            exact ⟨(hh_mem hH).1, hH, (hh_mem hH).2⟩
      intro y _
      have hy : y = y.e • E + y.h • H + y.f • F := by apply SL2.ext <;> simp [E, H, F]
      rw [hy]
      exact I.add_mem (I.add_mem (I.smul_mem _ hall.1) (I.smul_mem _ hall.2.1))
        (I.smul_mem _ hall.2.2)
  non_abelian h := by
    have hEF : ⁅E, F⁆ = 0 := h.trivial E F
    have h1 : ⁅E, F⁆.h = 1 := by simp [E, F]
    rw [hEF, zero_h] at h1
    norm_num at h1

lemma sl2_isSemisimple : LieAlgebra.IsSemisimple ℚ SL2 :=
  letI : LieAlgebra.IsSimple ℚ SL2 := sl2_isSimple
  inferInstance

-- Verma module of highest weight `lam : ℚ`
structure Verma (lam : ℚ) where
  val : ℕ →₀ ℚ

namespace Verma

noncomputable section

variable {lam : ℚ}

lemma ext {x y : Verma lam} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; congr; exact Finsupp.ext h

lemma ext_val {x y : Verma lam} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Zero (Verma lam) := ⟨⟨0⟩⟩
instance : Add (Verma lam) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (Verma lam) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (Verma lam) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℚ (Verma lam) := ⟨fun c x => ⟨c • x.val⟩⟩

@[simp] lemma zero_val : (0 : Verma lam).val = 0 := rfl
@[simp] lemma add_val (x y : Verma lam) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : Verma lam) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : Verma lam) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val (c : ℚ) (x : Verma lam) : (c • x).val = c • x.val := rfl

instance : AddCommGroup (Verma lam) where
  add_assoc a b c := by apply Verma.ext_val; simp [add_assoc]
  zero_add a := by apply Verma.ext_val; simp
  add_zero a := by apply Verma.ext_val; simp
  add_comm a b := by apply Verma.ext_val; simp [add_comm]
  neg_add_cancel a := by apply Verma.ext_val; simp
  sub_eq_add_neg a b := by apply Verma.ext_val; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℚ (Verma lam) where
  one_smul a := by apply Verma.ext_val; simp
  mul_smul c d a := by apply Verma.ext_val; simp [mul_smul]
  smul_zero c := by apply Verma.ext_val; simp
  smul_add c a b := by apply Verma.ext_val; simp [smul_add]
  add_smul c d a := by apply Verma.ext_val; simp [add_smul]
  zero_smul a := by apply Verma.ext_val; simp

def basis (lam : ℚ) (n : ℕ) : Verma lam := ⟨Finsupp.single n 1⟩

lemma basis_ne_zero (lam : ℚ) (n : ℕ) : basis lam n ≠ 0 := by
  intro h
  have := congrArg (fun v : Verma lam => v.val n) h
  simp [basis] at this

instance : Nontrivial (Verma lam) := ⟨⟨basis lam 0, 0, basis_ne_zero lam 0⟩⟩

-- Action of e, h, f on Verma lam via Finsupp.linearCombination / Finsupp.sum
noncomputable def actE (lam : ℚ) (v : Verma lam) : Verma lam :=
  ⟨v.val.sum fun n c =>
    match n with
    | 0 => 0
    | k + 1 => Finsupp.single k (c * ((k + 1 : ℚ) * (lam - k)))⟩

noncomputable def actH (lam : ℚ) (v : Verma lam) : Verma lam :=
  ⟨v.val.sum fun n c => Finsupp.single n (c * (lam - 2 * n))⟩

noncomputable def actF (lam : ℚ) (v : Verma lam) : Verma lam :=
  ⟨v.val.sum fun n c => Finsupp.single (n + 1) c⟩

lemma actE_val (lam : ℚ) (v : Verma lam) (n : ℕ) :
    (actE lam v).val n = v.val (n + 1) * ((n + 1 : ℚ) * (lam - n)) := by
  unfold actE
  dsimp only
  rw [Finsupp.sum, Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single (n + 1)]
  · simp
  · intro b _ hb
    cases b with
    | zero => simp
    | succ k =>
      have hk : k ≠ n := fun h => hb (congrArg Nat.succ h)
      simp [Finsupp.single_apply, hk]
  · intro hnot
    have hv0 : v.val (n + 1) = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [hv0]

lemma actH_val (lam : ℚ) (v : Verma lam) (n : ℕ) :
    (actH lam v).val n = v.val n * (lam - 2 * n) := by
  unfold actH
  dsimp only
  rw [Finsupp.sum, Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    simp [Finsupp.single_apply, hb]
  · intro hnot
    have hv0 : v.val n = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [hv0]

lemma actF_val (lam : ℚ) (v : Verma lam) (n : ℕ) :
    (actF lam v).val n = match n with | 0 => 0 | k + 1 => v.val k := by
  unfold actF
  dsimp only
  rw [Finsupp.sum, Finsupp.finset_sum_apply]
  cases n with
  | zero =>
    apply Finset.sum_eq_zero
    intro b _
    simp
  | succ k =>
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnot
      have hv0 : v.val k = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [hv0]

noncomputable instance : Bracket SL2 (Verma lam) :=
  ⟨fun x v => x.e • actE lam v + x.h • actH lam v + x.f • actF lam v⟩

lemma lie_val (x : SL2) (v : Verma lam) (n : ℕ) :
    ⁅x, v⁆.val n =
      x.e * (v.val (n + 1) * ((n + 1 : ℚ) * (lam - n))) +
      x.h * (v.val n * (lam - 2 * n)) +
      x.f * (match n with | 0 => 0 | k + 1 => v.val k) := by
  show (x.e • actE lam v + x.h • actH lam v + x.f • actF lam v).val n = _
  simp only [add_val, smul_val, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, actE_val, actH_val, actF_val]

noncomputable instance : LieRingModule SL2 (Verma lam) where
  add_lie x y v := by
    apply Verma.ext; intro n; simp only [lie_val, add_e, add_h, add_f, add_val, Finsupp.coe_add, Pi.add_apply]
    cases n <;> ring
  lie_add x v w := by
    apply Verma.ext; intro n; simp only [lie_val, add_val, Finsupp.coe_add, Pi.add_apply]
    cases n <;> ring
  leibniz_lie x y v := by
    apply Verma.ext; intro n
    simp only [lie_val, bracket_e, bracket_h, bracket_f, add_val, Finsupp.coe_add, Pi.add_apply]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, mul_zero]
      ring
    | succ k =>
      push_cast
      ring

noncomputable instance : LieModule ℚ SL2 (Verma lam) where
  smul_lie c x v := by
    apply Verma.ext; intro n; simp only [lie_val, smul_e, smul_h, smul_f, smul_val, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    cases n <;> ring
  lie_smul c x v := by
    apply Verma.ext; intro n; simp only [lie_val, smul_val, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    cases n <;> ring

lemma lie_E_basis_zero : ⁅E, basis lam 0⁆ = 0 := by
  apply Verma.ext; intro n; simp [lie_val, E, basis]

lemma lie_E_basis_succ (n : ℕ) :
    ⁅E, basis lam (n + 1)⁆ = ((n + 1 : ℚ) * (lam - n)) • basis lam n := by
  apply Verma.ext; intro m
  simp only [lie_val, E, smul_val, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    one_mul, zero_mul, add_zero, basis]
  by_cases h : m = n
  · subst h; simp
  · have h1 : m + 1 ≠ n + 1 := fun heq => h (Nat.succ.inj heq)
    simp [Finsupp.single_apply, Ne.symm h, Ne.symm h1]

lemma lie_H_basis (n : ℕ) :
    ⁅H, basis lam n⁆ = (lam - 2 * n) • basis lam n := by
  apply Verma.ext; intro m
  simp only [lie_val, H, smul_val, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    zero_mul, one_mul, zero_add, add_zero, basis]
  by_cases h : m = n
  · subst h; simp
  · simp [Finsupp.single_apply, Ne.symm h]

lemma lie_F_basis (n : ℕ) :
    ⁅F, basis lam n⁆ = basis lam (n + 1) := by
  apply Verma.ext; intro m
  simp only [lie_val, F, zero_mul, one_mul, zero_add, basis]
  cases m with
  | zero => simp
  | succ k =>
    by_cases h : k = n
    · subst h; simp
    · have h1 : k + 1 ≠ n + 1 := fun heq => h (Nat.succ.inj heq)
      simp [Finsupp.single_apply, Ne.symm h, Ne.symm h1]

lemma eq_sum_basis (v : Verma lam) :
    v = ∑ n ∈ v.val.support, v.val n • basis lam n := by
  apply Verma.ext; intro m
  have hval : (∑ n ∈ v.val.support, v.val n • basis lam n).val =
      ∑ n ∈ v.val.support, v.val n • (basis lam n).val := by
    have : ∀ s : Finset ℕ, (∑ n ∈ s, v.val n • basis lam n).val =
        ∑ n ∈ s, v.val n • (basis lam n).val := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp only [Finset.sum_cons, add_val, smul_val, ih]
    exact this _
  rw [hval]
  conv_lhs => rw [← Finsupp.sum_single v.val]
  simp only [Finsupp.sum, basis, Finsupp.smul_single, smul_eq_mul, mul_one]

-- Simplicity of Verma lam when lam is not a natural number
lemma isSimple_of_not_nat (hlam : ∀ n : ℕ, lam ≠ n) :
    IsSimpleOrder (LieSubmodule ℚ SL2 (Verma lam)) := by
  have hnt : Nontrivial (LieSubmodule ℚ SL2 (Verma lam)) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h0 : basis lam 0 ∈ (⊥ : LieSubmodule ℚ SL2 (Verma lam)) := by rw [h]; trivial
    rw [LieSubmodule.mem_bot] at h0
    exact basis_ne_zero lam 0 h0
  refine ⟨fun P => ?_⟩
  by_cases hP : P = ⊥
  · exact Or.inl hP
  · right
    have hne : ∃ v ∈ P, v ≠ 0 := by
      by_contra h
      push_neg at h
      apply hP
      ext v
      simp only [LieSubmodule.mem_bot]
      exact ⟨h v, fun hv => hv ▸ P.zero_mem⟩
    obtain ⟨v0, hv0P, hv0ne⟩ := hne
    -- Prove by induction on m that if some v ∈ P has v.val m ≠ 0 and ∀ k > m, v.val k = 0, then basis lam 0 ∈ P
    have hreach : ∀ m : ℕ, ∀ v ∈ P, v.val m ≠ 0 → (∀ k, m < k → v.val k = 0) → basis lam 0 ∈ P := by
      intro m
      induction m with
      | zero =>
        intro v hvP h0 hgt
        have hveq : v = v.val 0 • basis lam 0 := by
          apply Verma.ext; intro k
          cases k with
          | zero => simp [basis]
          | succ r => simp [basis, hgt (r + 1) (Nat.zero_lt_succ r)]
        rw [hveq] at hvP
        have := P.smul_mem (v.val 0)⁻¹ hvP
        rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
      | succ m ih =>
        intro v hvP hm1 hgt
        refine ih ⁅E, v⁆ (P.lie_mem hvP) ?_ ?_
        · simp only [lie_val, E, one_mul, zero_mul, add_zero]
          have h1 : (m + 1 : ℚ) ≠ 0 := by positivity
          have h2 : lam - (m : ℚ) ≠ 0 := sub_ne_zero.mpr (hlam m)
          exact mul_ne_zero hm1 (mul_ne_zero h1 h2)
        · intro k hk
          simp only [lie_val, E, one_mul, zero_mul, add_zero]
          rw [hgt (k + 1) (by omega), zero_mul]
    have hsup : v0.val.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hv0ne (by apply Verma.ext; intro n; simp [h0])
    set m := v0.val.support.max' hsup
    have hm_ne : v0.val m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsup)
    have hm_gt : ∀ k, m < k → v0.val k = 0 := by
      intro k hk
      by_contra hne
      have hmem := Finsupp.mem_support_iff.mpr hne
      have hle := Finset.le_max' v0.val.support k hmem
      omega
    have hb0 : basis lam 0 ∈ P := hreach m v0 hv0P hm_ne hm_gt
    have hball : ∀ n : ℕ, basis lam n ∈ P := by
      intro n
      induction n with
      | zero => exact hb0
      | succ n ih =>
        rw [← lie_F_basis]
        exact P.lie_mem ih
    rw [eq_top_iff]
    intro v _
    rw [eq_sum_basis v]
    exact P.sum_mem fun n _ => P.smul_mem _ (hball n)

-- Properties of W = Verma 0: proper nonzero submodule and indecomposability
def subW : LieSubmodule ℚ SL2 (Verma 0) where
  carrier := {v | v.val 0 = 0}
  add_mem' {a b} ha hb := by
    show (a + b).val 0 = 0
    simp only [add_val, Finsupp.coe_add, Pi.add_apply]
    rw [ha, hb]; ring
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    show (c • a).val 0 = 0
    simp only [smul_val, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [ha]; ring
  lie_mem {x v} hv := by
    show ⁅x, v⁆.val 0 = 0
    simp [lie_val, hv]

lemma subW_ne_bot : subW ≠ ⊥ := by
  intro h
  have h1 : basis 0 1 ∈ subW := by show (basis 0 1).val 0 = 0; simp [basis]
  rw [h, LieSubmodule.mem_bot] at h1
  exact basis_ne_zero 0 1 h1

lemma subW_ne_top : subW ≠ ⊤ := by
  intro h
  have h0 : basis 0 0 ∈ subW := by rw [h]; trivial
  have : (basis 0 0).val 0 = 0 := h0
  simp [basis] at this

lemma mem_basis_one_of_ne_bot (P : LieSubmodule ℚ SL2 (Verma 0)) (hP : P ≠ ⊥) :
    basis 0 1 ∈ P := by
  have hne : ∃ v ∈ P, v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hP
    ext v
    simp only [LieSubmodule.mem_bot]
    exact ⟨h v, fun hv => hv ▸ P.zero_mem⟩
  obtain ⟨v0, hv0P, hv0ne⟩ := hne
  have hsup : v0.val.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hv0ne (by apply Verma.ext; intro n; simp [h0])
  set m := v0.val.support.max' hsup
  have hm_ne : v0.val m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsup)
  have hm_gt : ∀ k, m < k → v0.val k = 0 := by
    intro k hk
    by_contra hne
    have hle := Finset.le_max' v0.val.support k (Finsupp.mem_support_iff.mpr hne)
    omega
  -- Induction down from m ≥ 1 to m = 1
  have hreach1 : ∀ n : ℕ, 1 ≤ n → ∀ v ∈ P, v.val n ≠ 0 → (∀ k, n < k → v.val k = 0) → basis 0 1 ∈ P := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ r ih =>
      intro _ v hvP hr1 hgt
      cases r with
      | zero =>
        -- v has support ⊆ {0, 1} and v.val 1 ≠ 0; apply H to kill the 0-component!
        have hHv : ⁅H, v⁆ = (-2 * v.val 1) • basis 0 1 := by
          apply Verma.ext; intro k
          cases k with
          | zero => simp [lie_val, H, basis]
          | succ j =>
            cases j with
            | zero => simp [lie_val, H, basis]; ring
            | succ j' => simp [lie_val, H, basis, hgt (j' + 2) (by omega)]
        have hmem := P.lie_mem (x := H) hvP
        rw [hHv] at hmem
        have hne2 : -2 * v.val 1 ≠ 0 := mul_ne_zero (by norm_num) hr1
        have := P.smul_mem (-2 * v.val 1)⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ hne2, one_smul] at this
      | succ r' =>
        refine ih (by omega) ⁅E, v⁆ (P.lie_mem hvP) ?_ ?_
        · simp only [lie_val, E, one_mul, zero_mul, add_zero]
          have h1 : (((r' + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          have h2 : (0 : ℚ) - ((r' + 1 : ℕ) : ℚ) ≠ 0 := by
            push_cast; linarith
          exact mul_ne_zero hr1 (mul_ne_zero h1 h2)
        · intro k hk
          simp only [lie_val, E, one_mul, zero_mul, add_zero]
          rw [hgt (k + 1) (by omega), zero_mul]
  cases hm : m with
  | zero =>
    rw [hm] at hm_ne hm_gt
    have hv0eq : v0 = v0.val 0 • basis 0 0 := by
      apply Verma.ext; intro k
      cases k with
      | zero => simp [basis]
      | succ r => simp [basis, hm_gt (r + 1) (Nat.zero_lt_succ r)]
    rw [hv0eq] at hv0P
    have hb0 : basis 0 0 ∈ P := by
      have := P.smul_mem (v0.val 0)⁻¹ hv0P
      rwa [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at this
    rw [← lie_F_basis]
    exact P.lie_mem hb0
  | succ r =>
    rw [hm] at hm_ne hm_gt
    exact hreach1 (r + 1) (Nat.succ_pos r) v0 hv0P hm_ne hm_gt

lemma indecomposable_W (P Q : LieSubmodule ℚ SL2 (Verma 0)) (h : IsCompl P Q) :
    P = ⊥ ∨ Q = ⊥ := by
  by_contra hboth
  push_neg at hboth
  have h1 : basis 0 1 ∈ P := mem_basis_one_of_ne_bot P hboth.1
  have h2 : basis 0 1 ∈ Q := mem_basis_one_of_ne_bot Q hboth.2
  have hinf : basis 0 1 ∈ P ⊓ Q := ⟨h1, h2⟩
  rw [h.inf_eq_bot, LieSubmodule.mem_bot] at hinf
  exact basis_ne_zero 0 1 hinf

-- Universal property of Verma modules: a singular vector u of weight lam defines a LieModuleHom
section Universal

variable {M : Type} [AddCommGroup M] [Module ℚ M] [LieRingModule SL2 M] [LieModule ℚ SL2 M]

noncomputable def fIter (u : M) : ℕ → M
  | 0 => u
  | n + 1 => ⁅F, fIter u n⁆

lemma lie_H_fIter {lam : ℚ} {u : M} (hH : ⁅H, u⁆ = lam • u) :
    ∀ n : ℕ, ⁅H, fIter u n⁆ = (lam - 2 * n) • fIter u n := by
  intro n
  induction n with
  | zero => simp [fIter, hH]
  | succ n ih =>
    simp only [fIter]
    have hleib := leibniz_lie H F (fIter u n)
    have hHF : ⁅H, F⁆ = (-2 : ℚ) • F := by apply SL2.ext <;> simp [H, F]
    rw [hHF, smul_lie, ih, lie_smul] at hleib
    -- hleib : ⁅H, ⁅F, fIter u n⁆⁆ = (-2) • ⁅F, fIter u n⁆ + (lam - 2 * n) • ⁅F, fIter u n⁆
    rw [hleib, ← add_smul]
    congr 1
    push_cast
    ring

lemma lie_E_fIter {lam : ℚ} {u : M} (hE : ⁅E, u⁆ = 0) (hH : ⁅H, u⁆ = lam • u) :
    ∀ n : ℕ, ⁅E, fIter u (n + 1)⁆ = ((n + 1 : ℚ) * (lam - n)) • fIter u n := by
  intro n
  induction n with
  | zero =>
    simp only [fIter]
    have hleib := leibniz_lie E F u
    have hEF : ⁅E, F⁆ = H := by apply SL2.ext <;> simp [E, F, H]
    rw [hEF, hE, lie_zero, add_zero, hH] at hleib
    simpa using hleib
  | succ n ih =>
    change ⁅E, ⁅F, fIter u (n + 1)⁆⁆ = _
    have hleib := leibniz_lie E F (fIter u (n + 1))
    have hEF : ⁅E, F⁆ = H := by apply SL2.ext <;> simp [E, F, H]
    rw [hEF, lie_H_fIter hH (n + 1), ih, lie_smul] at hleib
    rw [hleib]
    change (lam - 2 * ((n + 1 : ℕ) : ℚ)) • fIter u (n + 1) +
        ((n + 1 : ℚ) * (lam - n)) • fIter u (n + 1) = _
    rw [← add_smul]
    congr 1
    push_cast
    ring

noncomputable def liftVermaLin (lam : ℚ) (u : M) : Verma lam →ₗ[ℚ] M where
  toFun v := Finsupp.linearCombination ℚ (fIter u) v.val
  map_add' v w := map_add (Finsupp.linearCombination ℚ (fIter u)) v.val w.val
  map_smul' c v := map_smul (Finsupp.linearCombination ℚ (fIter u)) c v.val

lemma liftVermaLin_basis (lam : ℚ) (u : M) (n : ℕ) :
    liftVermaLin lam u (basis lam n) = fIter u n := by
  simp [liftVermaLin, basis]

noncomputable def liftVerma (lam : ℚ) (u : M) (hE : ⁅E, u⁆ = 0) (hH : ⁅H, u⁆ = lam • u) :
    Verma lam →ₗ⁅ℚ, SL2⁆ M :=
  { liftVermaLin lam u with
    map_lie' := fun {x v} => by
      let g := liftVermaLin lam u
      have hbas : ∀ n : ℕ, g ⁅x, basis lam n⁆ = ⁅x, fIter u n⁆ := by
        intro n
        have hx : x = x.e • E + x.h • H + x.f • F := by apply SL2.ext <;> simp [E, H, F]
        conv_lhs => rw [hx]
        conv_rhs => rw [hx]
        simp only [add_lie, smul_lie, map_add, map_smul]
        congr 1
        · congr 1
          · congr 1
            cases n with
            | zero => rw [lie_E_basis_zero, map_zero, fIter, hE]
            | succ k => rw [lie_E_basis_succ, map_smul, liftVermaLin_basis, lie_E_fIter hE hH]
          · congr 1
            rw [lie_H_basis, map_smul, liftVermaLin_basis, lie_H_fIter hH]
        · congr 1
          rw [lie_F_basis, liftVermaLin_basis]
          rfl
      show g ⁅x, v⁆ = ⁅x, g v⁆
      conv_lhs => rw [eq_sum_basis v]
      conv_rhs => rw [eq_sum_basis v]
      simp only [lie_sum, lie_smul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      rw [liftVermaLin_basis]
      exact hbas n }

lemma liftVerma_basis_zero (lam : ℚ) (u : M) (hE : ⁅E, u⁆ = 0) (hH : ⁅H, u⁆ = lam • u) :
    liftVerma lam u hE hH (basis lam 0) = u :=
  liftVermaLin_basis lam u 0

lemma isAtom_range_liftVerma (lam : ℚ) (hlam : ∀ n : ℕ, lam ≠ n)
    (u : M) (hu : u ≠ 0) (hE : ⁅E, u⁆ = 0) (hH : ⁅H, u⁆ = lam • u) :
    IsAtom (liftVerma lam u hE hH).range := by
  set φ := liftVerma lam u hE hH
  rw [isAtom_iff_le_of_ge]
  constructor
  · intro hbot
    have hu_mem : u ∈ φ.range := ⟨basis lam 0, liftVerma_basis_zero lam u hE hH⟩
    rw [hbot, LieSubmodule.mem_bot] at hu_mem
    exact hu hu_mem
  · intro Q hQne hQle
    let P : LieSubmodule ℚ SL2 (Verma lam) := Q.comap φ
    have hPne : P ≠ ⊥ := by
      intro hPbot
      apply hQne
      ext y
      simp only [LieSubmodule.mem_bot]
      refine ⟨fun hy => ?_, fun hy => hy ▸ Q.zero_mem⟩
      have hy_range : y ∈ φ.range := hQle hy
      obtain ⟨x, rfl⟩ := hy_range
      have hxP : x ∈ P := hy
      rw [hPbot, LieSubmodule.mem_bot] at hxP
      rw [hxP, map_zero]
    haveI : IsSimpleOrder (LieSubmodule ℚ SL2 (Verma lam)) := isSimple_of_not_nat hlam
    have hPtop : P = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top P).resolve_left hPne
    rintro y ⟨x, rfl⟩
    have hxP : x ∈ P := by rw [hPtop]; trivial
    exact hxP

end Universal

-- Now specialize to V = Verma (1/2) and W = Verma 0, and construct singular vectors u_k in V ⊗[ℚ] W
abbrev V := Verma (1 / 2)
abbrev W := Verma 0

def coeff (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | i + 1 => coeff k i * (((k - i : ℕ) : ℚ) * ((k - i - 1 : ℕ) : ℚ)) / (((i + 1 : ℕ) : ℚ) * (1 / 2 - (i : ℚ)))

lemma half_sub_nat_ne_zero (i : ℕ) : (1 / 2 : ℚ) - (i : ℚ) ≠ 0 := by
  intro h
  have h1 : (2 : ℚ) * (i : ℚ) = 1 := by linarith
  have h2 : (2 * i : ℕ) = 1 := by exact_mod_cast h1
  omega

lemma half_sub_two_nat_ne_nat (k n : ℕ) : (1 / 2 : ℚ) - 2 * (k : ℚ) ≠ (n : ℚ) := by
  intro h
  have h1 : (2 : ℚ) * ((n + 2 * k : ℕ) : ℚ) = 1 := by push_cast; linarith
  have h2 : (2 * (n + 2 * k) : ℕ) = 1 := by exact_mod_cast h1
  omega

lemma coeff_self_eq_zero (k : ℕ) (hk : 1 ≤ k) : coeff k k = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    simp [coeff]

noncomputable def singVec (k : ℕ) : V ⊗[ℚ] W :=
  ∑ i ∈ Finset.range (k + 1), coeff k i • (basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (k - i))

lemma lie_H_singVec (k : ℕ) :
    ⁅H, singVec k⁆ = ((1 / 2 : ℚ) - 2 * k) • singVec k := by
  unfold singVec
  rw [lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_H_basis, lie_H_basis,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, smul_smul, smul_smul]
  congr 1
  have hcast : ((k - i : ℕ) : ℚ) = (k : ℚ) - (i : ℚ) := Nat.cast_sub hik
  rw [hcast]
  ring

lemma lie_E_singVec (k : ℕ) : ⁅E, singVec k⁆ = 0 := by
  unfold singVec
  cases k with
  | zero =>
    simp [coeff, TensorProduct.LieModule.lie_tmul_right, lie_E_basis_zero]
  | succ m =>
    rw [lie_sum]
    have hterm : ∀ i ∈ Finset.range (m + 2),
        ⁅E, coeff (m + 1) i • (basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (m + 1 - i))⁆ =
        coeff (m + 1) i • (⁅E, basis (1 / 2) i⁆ ⊗ₜ[ℚ] basis 0 (m + 1 - i)) +
        coeff (m + 1) i • (basis (1 / 2) i ⊗ₜ[ℚ] ⁅E, basis 0 (m + 1 - i)⁆) := by
      intro i _
      rw [lie_smul, TensorProduct.LieModule.lie_tmul_right, smul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- First sum: shift i = j + 1 (i = 0 term is 0)
    have hsum1 : ∑ i ∈ Finset.range (m + 2),
        coeff (m + 1) i • (⁅E, basis (1 / 2) i⁆ ⊗ₜ[ℚ] basis 0 (m + 1 - i)) =
        ∑ j ∈ Finset.range (m + 1),
          (coeff (m + 1) (j + 1) * (((j + 1 : ℕ) : ℚ) * (1 / 2 - (j : ℚ)))) •
            (basis (1 / 2) j ⊗ₜ[ℚ] basis 0 (m - j)) := by
      rw [Finset.sum_range_succ']
      simp only [lie_E_basis_zero, TensorProduct.zero_tmul, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lie_E_basis_succ, TensorProduct.smul_tmul', smul_smul]
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]
      push_cast
      rfl
    -- Second sum: drop last term i = m + 1 (since m + 1 - (m + 1) = 0)
    have hsum2 : ∑ i ∈ Finset.range (m + 2),
        coeff (m + 1) i • (basis (1 / 2) i ⊗ₜ[ℚ] ⁅E, basis 0 (m + 1 - i)⁆) =
        ∑ j ∈ Finset.range (m + 1),
          (coeff (m + 1) j * (-(((m + 1 - j : ℕ) : ℚ) * ((m - j : ℕ) : ℚ)))) •
            (basis (1 / 2) j ⊗ₜ[ℚ] basis 0 (m - j)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, lie_E_basis_zero, TensorProduct.tmul_zero, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, lie_E_basis_succ, TensorProduct.tmul_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← add_smul]
    have hcoef : coeff (m + 1) (j + 1) * (((j + 1 : ℕ) : ℚ) * (1 / 2 - (j : ℚ))) +
        coeff (m + 1) j * (-(((m + 1 - j : ℕ) : ℚ) * ((m - j : ℕ) : ℚ))) = 0 := by
      simp only [coeff]
      have hden : (((j + 1 : ℕ) : ℚ) * (1 / 2 - (j : ℚ))) ≠ 0 :=
        mul_ne_zero (by positivity) (half_sub_nat_ne_zero j)
      have hsub : m + 1 - j - 1 = m - j := by omega
      rw [hsub, div_mul_cancel₀ _ hden]
      ring
    rw [hcoef, zero_smul]

lemma singVec_ne_zero (k : ℕ) : singVec k ≠ 0 := by
  intro h0
  let ev : V ⊗[ℚ] W →ₗ[ℚ] ℚ :=
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun w => v.val 0 * w.val k
            map_add' := fun w1 w2 => by simp [mul_add]
            map_smul' := fun c w => by simp; ring }
        map_add' := fun v1 v2 => by ext w; simp [add_mul]
        map_smul' := fun c v => by ext w; simp; ring }
  have h1 : ev (singVec k) = 0 := by rw [h0, map_zero]
  have h2 : ev (singVec k) = 1 := by
    unfold singVec
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [ev, coeff, basis]
    · intro i _ hi0
      simp [ev, basis, Finsupp.single_eq_of_ne hi0.symm]
    · intro hnot; simp at hnot
  linarith

-- Alternating sum of coeff k i is strictly nonzero!
lemma alt_sum_coeff_ne_zero (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ i * coeff k i) ≠ 0 := by
  cases k with
  | zero =>
    simp [coeff]
  | succ m =>
    cases m with
    | zero =>
      simp [Finset.sum_range_succ, coeff]
    | succ m' =>
      -- k = m' + 2 ≥ 2: term 0 is 1, term 1 is -2 * (m'+2) * (m'+1) ≤ -4, and all terms i ≥ 2 are ≤ 0!
      have hterm_nonpos : ∀ i : ℕ, 1 ≤ i → (-1 : ℚ) ^ i * coeff (m' + 2) i ≤ 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero =>
            have hsub : m' + 2 - 1 = m' + 1 := by omega
            have heq1 : (-1 : ℚ) ^ 1 * coeff (m' + 2) 1 =
                -2 * ((m' + 2 : ℕ) : ℚ) * ((m' + 1 : ℕ) : ℚ) := by
              simp only [coeff, Nat.sub_zero, hsub, Nat.cast_zero, sub_zero]
              ring
            rw [heq1]
            have hmpos : (0 : ℚ) < (m' + 2 : ℕ) := by positivity
            have hm1pos : (0 : ℚ) < (m' + 1 : ℕ) := by positivity
            nlinarith
          | succ r =>
            have hprev : (-1 : ℚ) ^ (r + 1) * coeff (m' + 2) (r + 1) ≤ 0 := ih (by omega)
            have hstep : (-1 : ℚ) ^ (r + 2) * coeff (m' + 2) (r + 2) =
                ((-1 : ℚ) ^ (r + 1) * coeff (m' + 2) (r + 1)) *
                  ((((m' + 2 - (r + 1) : ℕ) : ℚ) * ((m' + 2 - (r + 1) - 1 : ℕ) : ℚ)) /
                    (((r + 2 : ℕ) : ℚ) * (((r + 1 : ℕ) : ℚ) - 1 / 2))) := by
              simp only [coeff, pow_succ]
              have hden : (1 / 2 : ℚ) - ((r + 1 : ℕ) : ℚ) = -(((r + 1 : ℕ) : ℚ) - 1 / 2) := by ring
              rw [hden]
              have hne1 : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
              have hne2 : ((r + 1 : ℕ) : ℚ) - 1 / 2 ≠ 0 := by push_cast; linarith
              field_simp [hne1, hne2]
            rw [hstep]
            have hfac_nonneg : 0 ≤ (((m' + 2 - (r + 1) : ℕ) : ℚ) * ((m' + 2 - (r + 1) - 1 : ℕ) : ℚ)) /
                (((r + 2 : ℕ) : ℚ) * (((r + 1 : ℕ) : ℚ) - 1 / 2)) := by
              refine div_nonneg (by positivity) ?_
              have h1 : (0 : ℚ) < ((r + 2 : ℕ) : ℚ) := by positivity
              have h2 : (0 : ℚ) < ((r + 1 : ℕ) : ℚ) - 1 / 2 := by push_cast; linarith
              positivity
            exact mul_nonpos_of_nonpos_of_nonneg hprev hfac_nonneg
      have hlt : ∑ i ∈ Finset.range (m' + 3), (-1 : ℚ) ^ i * coeff (m' + 2) i < 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range (m' + 1), (-1 : ℚ) ^ (k + 1 + 1) * coeff (m' + 2) (k + 1 + 1) ≤ 0 :=
          Finset.sum_nonpos fun k _ => hterm_nonpos (k + 2) (by omega)
        have h0 : (-1 : ℚ) ^ 0 * coeff (m' + 2) 0 = 1 := by simp [coeff]
        have h1 : (-1 : ℚ) ^ (0 + 1) * coeff (m' + 2) (0 + 1) ≤ -4 := by
          have hsub : m' + 2 - 1 = m' + 1 := by omega
          have heq1 : (-1 : ℚ) ^ (0 + 1) * coeff (m' + 2) (0 + 1) =
              -2 * ((m' + 2 : ℕ) : ℚ) * ((m' + 1 : ℕ) : ℚ) := by
            simp only [coeff, Nat.sub_zero, hsub, Nat.cast_zero, sub_zero]
            ring
          rw [heq1]
          have h1' : (2 : ℚ) ≤ ((m' + 2 : ℕ) : ℚ) := by push_cast; linarith
          have h2' : (1 : ℚ) ≤ ((m' + 1 : ℕ) : ℚ) := by push_cast; linarith
          nlinarith
        linarith
      exact hlt.ne

lemma sSup_atoms_tensor_eq_top :
    sSup {P : LieSubmodule ℚ SL2 (V ⊗[ℚ] W) | IsAtom P} = ⊤ := by
  set S : LieSubmodule ℚ SL2 (V ⊗[ℚ] W) := sSup {P | IsAtom P}
  have hsing_mem : ∀ k : ℕ, singVec k ∈ S := by
    intro k
    let φ := liftVerma ((1 / 2 : ℚ) - 2 * k) (singVec k) (lie_E_singVec k) (lie_H_singVec k)
    have hatom : IsAtom φ.range :=
      isAtom_range_liftVerma _ (half_sub_two_nat_ne_nat k) (singVec k) (singVec_ne_zero k)
        (lie_E_singVec k) (lie_H_singVec k)
    have hle : φ.range ≤ S := le_sSup hatom
    exact hle ⟨basis _ 0, liftVerma_basis_zero _ _ _ _⟩
  -- Prove by induction on N that ∀ i ≤ N, basis (1/2) i ⊗ₜ basis 0 (N - i) ∈ S
  have hdiag : ∀ N : ℕ, ∀ i ≤ N, basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (N - i) ∈ S := by
    intro N
    induction N with
    | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 : singVec 0 = basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 0 := by simp [singVec, coeff]
      rw [← h0]
      exact hsing_mem 0
    | succ N ih =>
      -- Step 1: Show z_{i+1} + z_i ∈ S for all i ≤ N
      have hadj : ∀ i ≤ N,
          basis (1 / 2) (i + 1) ⊗ₜ[ℚ] basis 0 (N - i) +
            basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (N + 1 - i) ∈ S := by
        intro i hi
        have hF := S.lie_mem (x := F) (ih i hi)
        rw [TensorProduct.LieModule.lie_tmul_right, lie_F_basis, lie_F_basis] at hF
        have hsub : N - i + 1 = N + 1 - i := by omega
        rwa [hsub] at hF
      -- Step 2: By induction on i ≤ N + 1, z_i - (-1)^i • z_0 ∈ S
      have hmod : ∀ i ≤ N + 1,
          basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (N + 1 - i) -
            (-1 : ℚ) ^ i • (basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1)) ∈ S := by
        intro i
        induction i with
        | zero =>
          intro _
          simp [S.zero_mem]
        | succ i ihi =>
          intro hi
          have h1 := hadj i (by omega)
          have h2 := ihi (by omega)
          have hsub : N + 1 - (i + 1) = N - i := by omega
          rw [hsub]
          have heq : basis (1 / 2) (i + 1) ⊗ₜ[ℚ] basis 0 (N - i) -
              (-1 : ℚ) ^ (i + 1) • (basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1)) =
              (basis (1 / 2) (i + 1) ⊗ₜ[ℚ] basis 0 (N - i) +
                basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (N + 1 - i)) -
              (basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (N + 1 - i) -
                (-1 : ℚ) ^ i • (basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1))) := by
            rw [pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
            abel
          rw [heq]
          exact S.sub_mem h1 h2
      -- Step 3: Deduce (∑ (-1)^i * coeff (N+1) i) • z_0 ∈ S, hence z_0 ∈ S
      have hcomb : singVec (N + 1) -
          (∑ i ∈ Finset.range (N + 2), (-1 : ℚ) ^ i * coeff (N + 1) i) •
            (basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1)) ∈ S := by
        have heq : singVec (N + 1) -
            (∑ i ∈ Finset.range (N + 2), (-1 : ℚ) ^ i * coeff (N + 1) i) •
              (basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1)) =
            ∑ i ∈ Finset.range (N + 2), coeff (N + 1) i •
              (basis (1 / 2) i ⊗ₜ[ℚ] basis 0 (N + 1 - i) -
                (-1 : ℚ) ^ i • (basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1))) := by
          unfold singVec
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_smul, mul_comm]
        rw [heq]
        exact S.sum_mem fun i hi => S.smul_mem _ (hmod i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      have hz0_smul : (∑ i ∈ Finset.range (N + 2), (-1 : ℚ) ^ i * coeff (N + 1) i) •
          (basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1)) ∈ S := by
        have hsub := S.sub_mem (hsing_mem (N + 1)) hcomb
        simpa using hsub
      have hz0 : basis (1 / 2) 0 ⊗ₜ[ℚ] basis 0 (N + 1) ∈ S := by
        have hne := alt_sum_coeff_ne_zero (N + 1)
        have := S.smul_mem (∑ i ∈ Finset.range (N + 2), (-1 : ℚ) ^ i * coeff (N + 1) i)⁻¹ hz0_smul
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      intro i hi
      have hm := hmod i hi
      have hadd := S.add_mem hm (S.smul_mem ((-1 : ℚ) ^ i) hz0)
      simpa using hadd
  -- Every pure tensor v ⊗ₜ w lies in S, hence S = ⊤
  have hall : ∀ t : V ⊗[ℚ] W, t ∈ S := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul v w =>
      rw [eq_sum_basis v, eq_sum_basis w, TensorProduct.sum_tmul]
      refine S.sum_mem fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine S.sum_mem fun j _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      refine S.smul_mem _ (S.smul_mem _ ?_)
      have := hdiag (i + j) i (Nat.le_add_right i j)
      simpa [Nat.add_sub_cancel_left] using this
    | add x y hx hy => exact S.add_mem hx hy
  rw [eq_top_iff]
  exact fun t _ => hall t

end

end Verma

end MO210000Proof

theorem OMA.solution : type_of% @OMA.S_mo_210000.main := by
  refine ⟨ℚ, inferInstance, MO210000Proof.SL2, inferInstance, inferInstance,
    inferInstance, MO210000Proof.sl2_finiteDimensional, MO210000Proof.sl2_isSemisimple,
    MO210000Proof.Verma (1 / 2), MO210000Proof.Verma 0,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    MO210000Proof.Verma.isSimple_of_not_nat (fun n => by
      have h := MO210000Proof.Verma.half_sub_two_nat_ne_nat 0 n
      simpa using h),
    ⟨MO210000Proof.Verma.subW, MO210000Proof.Verma.subW_ne_bot, MO210000Proof.Verma.subW_ne_top⟩,
    MO210000Proof.Verma.indecomposable_W,
    MO210000Proof.Verma.sSup_atoms_tensor_eq_top⟩
