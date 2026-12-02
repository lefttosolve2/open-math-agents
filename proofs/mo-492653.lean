import OMAStatements.S_mo_492653
import Mathlib

namespace OMAX

structure A where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  g : ℚ
  h : ℚ
  k : ℚ

theorem Aext {u v : A} (h1 : u.a = v.a) (h2 : u.b = v.b) (h3 : u.c = v.c) (h4 : u.d = v.d)
    (h5 : u.e = v.e) (h6 : u.f = v.f) (h7 : u.g = v.g) (h8 : u.h = v.h) (h9 : u.k = v.k) :
    u = v := by
  cases u; cases v; simp_all

instance : Zero A := ⟨⟨0,0,0,0,0,0,0,0,0⟩⟩
instance : One A := ⟨⟨1,0,0,0,0,0,0,0,0⟩⟩
instance : Add A := ⟨fun u v => ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f,u.g+v.g,u.h+v.h,u.k+v.k⟩⟩
instance : Neg A := ⟨fun u => ⟨-u.a,-u.b,-u.c,-u.d,-u.e,-u.f,-u.g,-u.h,-u.k⟩⟩
instance : SMul ℚ A := ⟨fun r u => ⟨r*u.a,r*u.b,r*u.c,r*u.d,r*u.e,r*u.f,r*u.g,r*u.h,r*u.k⟩⟩
instance : Mul A := ⟨fun u v => ⟨u.a*v.a, u.a*v.b+u.b*v.a, u.a*v.c+u.c*v.a, u.a*v.d+u.d*v.a,
  u.a*v.e+u.e*v.a+u.c*v.d-u.d*v.c, u.a*v.f+u.f*v.a+u.d*v.b-u.b*v.d,
  u.a*v.g+u.g*v.a+u.b*v.c-u.c*v.b,
  u.a*v.h+u.h*v.a+u.b*v.e+u.e*v.b+u.c*v.f+u.f*v.c+u.d*v.g+u.g*v.d+u.k*v.k+u.k*v.b,
  u.a*v.k+u.k*v.a⟩⟩

theorem zero_def : (0:A) = ⟨0,0,0,0,0,0,0,0,0⟩ := rfl
theorem one_def : (1:A) = ⟨1,0,0,0,0,0,0,0,0⟩ := rfl
theorem add_def (u v : A) : u + v = ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f,u.g+v.g,u.h+v.h,u.k+v.k⟩ := rfl
theorem neg_def (u : A) : -u = ⟨-u.a,-u.b,-u.c,-u.d,-u.e,-u.f,-u.g,-u.h,-u.k⟩ := rfl
theorem smul_def (r : ℚ) (u : A) : r • u = ⟨r*u.a,r*u.b,r*u.c,r*u.d,r*u.e,r*u.f,r*u.g,r*u.h,r*u.k⟩ := rfl
theorem mul_def (u v : A) : u * v = ⟨u.a*v.a, u.a*v.b+u.b*v.a, u.a*v.c+u.c*v.a, u.a*v.d+u.d*v.a,
  u.a*v.e+u.e*v.a+u.c*v.d-u.d*v.c, u.a*v.f+u.f*v.a+u.d*v.b-u.b*v.d,
  u.a*v.g+u.g*v.a+u.b*v.c-u.c*v.b,
  u.a*v.h+u.h*v.a+u.b*v.e+u.e*v.b+u.c*v.f+u.f*v.c+u.d*v.g+u.g*v.d+u.k*v.k+u.k*v.b,
  u.a*v.k+u.k*v.a⟩ := rfl

instance : AddCommGroup A where
  add_assoc := by intros; apply Aext <;> simp [add_def] <;> ring
  zero_add := by intros; apply Aext <;> simp [add_def, zero_def]
  add_zero := by intros; apply Aext <;> simp [add_def, zero_def]
  add_comm := by intros; apply Aext <;> simp [add_def] <;> ring
  neg_add_cancel := by intros; apply Aext <;> simp [add_def, neg_def, zero_def]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Ring A :=
  { (inferInstance : AddCommGroup A) with
    mul_assoc := by intros; apply Aext <;> simp [mul_def] <;> ring
    one_mul := by intros; apply Aext <;> simp [mul_def, one_def]
    mul_one := by intros; apply Aext <;> simp [mul_def, one_def]
    zero_mul := by intros; apply Aext <;> simp [mul_def, zero_def]
    mul_zero := by intros; apply Aext <;> simp [mul_def, zero_def]
    left_distrib := by intros; apply Aext <;> simp [mul_def, add_def] <;> ring
    right_distrib := by intros; apply Aext <;> simp [mul_def, add_def] <;> ring }

instance : Module ℚ A where
  smul := (· • ·)
  one_smul := by intros; apply Aext <;> simp [smul_def]
  mul_smul := by intros; apply Aext <;> simp [smul_def] <;> ring
  smul_zero := by intros; apply Aext <;> simp [smul_def, zero_def]
  smul_add := by intros; apply Aext <;> simp [smul_def, add_def] <;> ring
  add_smul := by intros; apply Aext <;> simp [smul_def, add_def] <;> ring
  zero_smul := by intros; apply Aext <;> simp [smul_def, zero_def]

instance : Algebra ℚ A :=
  Algebra.ofModule (fun r x y => by apply Aext <;> simp [smul_def, mul_def] <;> ring)
    (fun r x y => by apply Aext <;> simp [smul_def, mul_def] <;> ring)

def toFin : A ≃ₗ[ℚ] (Fin 9 → ℚ) where
  toFun u := ![u.a,u.b,u.c,u.d,u.e,u.f,u.g,u.h,u.k]
  map_add' u v := by funext i; fin_cases i <;> simp [add_def]
  map_smul' r u := by funext i; fin_cases i <;> simp [smul_def]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩
  left_inv u := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

instance : FiniteDimensional ℚ A := LinearEquiv.finiteDimensional toFin.symm

def X : A := ⟨0,1,0,0,0,0,0,0,0⟩
def Y : A := ⟨0,0,1,0,0,0,0,0,0⟩
def Z : A := ⟨0,0,0,1,0,0,0,0,0⟩
def T : A := ⟨0,0,0,0,0,0,0,0,1⟩
def W : A := ⟨0,0,0,0,0,0,0,1,0⟩

def Φ : A →ₗ[ℚ] Module.Dual ℚ A :=
  LinearMap.mk₂ ℚ (fun u v => (u * v).h)
    (fun _ _ _ => by simp [mul_def, add_def]; ring)
    (fun _ _ _ => by simp [mul_def, smul_def]; ring)
    (fun _ _ _ => by simp [mul_def, add_def]; ring)
    (fun _ _ _ => by simp [mul_def, smul_def]; ring)

theorem Φ_inj : Function.Injective Φ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h1 := LinearMap.congr_fun hu W
  have h2 := LinearMap.congr_fun hu (⟨0,0,0,0,1,0,0,0,0⟩ : A)
  have h3 := LinearMap.congr_fun hu (⟨0,0,0,0,0,1,0,0,0⟩ : A)
  have h4 := LinearMap.congr_fun hu (⟨0,0,0,0,0,0,1,0,0⟩ : A)
  have h5 := LinearMap.congr_fun hu T
  have h6 := LinearMap.congr_fun hu X
  have h7 := LinearMap.congr_fun hu Y
  have h8 := LinearMap.congr_fun hu Z
  have h9 := LinearMap.congr_fun hu 1
  simp [Φ, mul_def, W, T, X, Y, Z, one_def] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  apply Aext <;> simp [zero_def] <;> linarith

theorem selfInj : OMA.S_mo_492653.SelfInjective ℚ A := by
  refine ⟨LinearMap.linearEquivOfInjective Φ Φ_inj Subspace.dual_finrank_eq.symm, ?_⟩
  intro a r b
  simp [LinearMap.linearEquivOfInjective_apply, Φ, mul_assoc]

def m : Ideal A where
  carrier := {u | u.a = 0}
  add_mem' := by intro x y hx hy; simp_all [add_def]
  zero_mem' := by simp [zero_def]
  smul_mem' := by intro c x hx; simp_all [mul_def]

theorem key (I : Ideal A) (u : A) (hu : u ∈ I) (ha : u.a ≠ 0) : I = ⊤ := by
  have hw : (u.a⁻¹ • (1:A)) * u ∈ I := I.mul_mem_left _ hu
  set w := (u.a⁻¹ • (1:A)) * u with hwdef
  have hwa : w.a = 1 := by simp [hwdef, mul_def, smul_def, one_def, ha]
  have hinv : ((1 - (w - 1)) * (1 + (w - 1) * (w - 1))) * w = 1 := by
    obtain ⟨a,b,c,d,e,f,g,h,k⟩ := w
    simp only at hwa
    subst hwa
    apply Aext <;> simp [mul_def, add_def, neg_def, one_def, sub_eq_add_neg] <;> ring
  rw [Ideal.eq_top_iff_one, ← hinv]
  exact I.mul_mem_left _ hw

theorem m_coatom : IsCoatom m := by
  refine ⟨?_, fun J hJ => ?_⟩
  · intro h
    have : (1:A) ∈ m := h ▸ Submodule.mem_top
    simp [m, one_def] at this
  · obtain ⟨u, huJ, hum⟩ := SetLike.exists_of_lt hJ
    exact key J u huJ hum

theorem local_ : ∃! I : Ideal A, IsCoatom I := by
  refine ⟨m, m_coatom, fun I hI => ?_⟩
  have hle : I ≤ m := by
    intro u hu
    by_contra hne
    exact hI.1 (key I u hu hne)
  exact ((hI.le_iff.mp hle).resolve_left m_coatom.1).symm

theorem notSym : ¬ OMA.S_mo_492653.Symmetric ℚ A := by
  rintro ⟨e, h1, h2⟩
  have hTX : T * X = W := by apply Aext <;> simp [mul_def, T, X, W]
  have hz : ∀ b : A, X * (b * T) = 0 := by
    intro b; apply Aext <;> simp [mul_def, T, X, zero_def]
  have : e W = 0 := by
    apply LinearMap.ext
    intro b
    rw [← hTX, h2 X T b, ← one_mul X, h1 1 X (b * T), hz, map_zero]
    rfl
  have hW : W = 0 := e.injective (by rw [this, map_zero])
  have := congrArg A.h hW
  simp [W, zero_def] at this

def qmap : A →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun u := ![u.a,u.b,u.c,u.d,u.k]
  map_add' u v := by funext i; fin_cases i <;> simp [add_def]
  map_smul' r u := by funext i; fin_cases i <;> simp [smul_def]

theorem qsurj : Function.Surjective qmap := by
  intro v
  exact ⟨⟨v 0, v 1, v 2, v 3, 0,0,0,0, v 4⟩, by funext i; fin_cases i <;> rfl⟩

theorem hker : LinearMap.ker qmap = OMA.S_mo_492653.commutators ℚ A := by
  apply le_antisymm
  · intro u hu
    rw [LinearMap.mem_ker] at hu
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    have e2 := congrFun hu 2
    have e3 := congrFun hu 3
    have e4 := congrFun hu 4
    simp [qmap] at e0 e1 e2 e3 e4
    have hsp : ∀ p q : A, p * q - q * p ∈ OMA.S_mo_492653.commutators ℚ A :=
      fun p q => Submodule.subset_span ⟨(p, q), rfl⟩
    have hu' : u = (u.e/2) • (Y*Z - Z*Y) + (u.f/2) • (Z*X - X*Z) + (u.g/2) • (X*Y - Y*X)
        + u.h • (T*X - X*T) := by
      apply Aext <;> simp [mul_def, add_def, smul_def, neg_def, sub_eq_add_neg, X, Y, Z, T, e0, e1, e2, e3, e4] <;> ring
    rw [hu']
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> exact Submodule.smul_mem _ _ (hsp _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, q⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    funext i; fin_cases i <;> simp [qmap, mul_def, add_def, neg_def, sub_eq_add_neg] <;> ring

theorem central (u : A) (hu : u ∈ Subalgebra.center ℚ A) :
    u.b = 0 ∧ u.c = 0 ∧ u.d = 0 ∧ u.k = 0 := by
  rw [Subalgebra.mem_center_iff] at hu
  have h1 := hu X
  have h2 := hu Y
  have e1 := congrArg A.f h1
  have e2 := congrArg A.g h1
  have e3 := congrArg A.h h1
  have e4 := congrArg A.g h2
  simp only [mul_def, X, Y] at e1 e2 e3 e4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

def zmap : Subalgebra.center ℚ A →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun z := ![(z:A).a, (z:A).e, (z:A).f, (z:A).g, (z:A).h]
  map_add' u v := by funext i; fin_cases i <;> simp [add_def]
  map_smul' r u := by funext i; fin_cases i <;> simp [smul_def]

theorem zbij : Function.Bijective zmap := by
  constructor
  · intro z w hzw
    have e0 := congrFun hzw 0
    have e1 := congrFun hzw 1
    have e2 := congrFun hzw 2
    have e3 := congrFun hzw 3
    have e4 := congrFun hzw 4
    simp [zmap] at e0 e1 e2 e3 e4
    obtain ⟨b1, c1, d1, k1⟩ := central _ z.2
    obtain ⟨b2, c2, d2, k2⟩ := central _ w.2
    apply Subtype.ext
    apply Aext <;> simp_all
  · intro v
    have hc : (⟨v 0, 0, 0, 0, v 1, v 2, v 3, v 4, 0⟩ : A) ∈ Subalgebra.center ℚ A := by
      rw [Subalgebra.mem_center_iff]
      intro g; apply Aext <;> simp [mul_def] <;> ring
    exact ⟨⟨_, hc⟩, by funext i; fin_cases i <;> rfl⟩

theorem iso : Nonempty (Subalgebra.center ℚ A ≃ₗ[ℚ] A ⧸ OMA.S_mo_492653.commutators ℚ A) :=
  ⟨LinearEquiv.ofBijective zmap zbij ≪≫ₗ
    ((Submodule.quotEquivOfEq _ _ hker.symm) ≪≫ₗ LinearMap.quotKerEquivOfSurjective qmap qsurj).symm⟩

end OMAX

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492653.main) := by
  intro h
  exact OMAX.notSym ((h ℚ OMAX.A OMAX.selfInj OMAX.local_).mpr OMAX.iso)
