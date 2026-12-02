import OMAStatements.S_mo_506004
import Mathlib

namespace OMA.MO506004

/-- The algebra `ℚ[s,t]/(s²t, st³, s⁴, t⁴)`, written in the monomial basis
`1, s, s², s³, t, t², t³, st, st²`. -/
structure A where
  c1 : ℚ
  cs : ℚ
  cs2 : ℚ
  cs3 : ℚ
  ct : ℚ
  ct2 : ℚ
  ct3 : ℚ
  cst : ℚ
  cst2 : ℚ

namespace A

def zero : A := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def one : A := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add (u v : A) : A :=
  ⟨u.c1 + v.c1, u.cs + v.cs, u.cs2 + v.cs2, u.cs3 + v.cs3, u.ct + v.ct, u.ct2 + v.ct2,
    u.ct3 + v.ct3, u.cst + v.cst, u.cst2 + v.cst2⟩

def neg (u : A) : A :=
  ⟨-u.c1, -u.cs, -u.cs2, -u.cs3, -u.ct, -u.ct2, -u.ct3, -u.cst, -u.cst2⟩

def mul (u v : A) : A :=
  ⟨u.c1 * v.c1,
    u.c1 * v.cs + u.cs * v.c1,
    u.c1 * v.cs2 + u.cs * v.cs + u.cs2 * v.c1,
    u.c1 * v.cs3 + u.cs * v.cs2 + u.cs2 * v.cs + u.cs3 * v.c1,
    u.c1 * v.ct + u.ct * v.c1,
    u.c1 * v.ct2 + u.ct * v.ct + u.ct2 * v.c1,
    u.c1 * v.ct3 + u.ct * v.ct2 + u.ct2 * v.ct + u.ct3 * v.c1,
    u.c1 * v.cst + u.cs * v.ct + u.ct * v.cs + u.cst * v.c1,
    u.c1 * v.cst2 + u.cs * v.ct2 + u.ct * v.cst + u.cst * v.ct + u.ct2 * v.cs + u.cst2 * v.c1⟩

end A

instance : Zero A := ⟨A.zero⟩
instance : One A := ⟨A.one⟩
instance : Add A := ⟨A.add⟩
instance : Neg A := ⟨A.neg⟩
instance : Mul A := ⟨A.mul⟩

theorem zero_def : (0 : A) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : A) = ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
theorem add_def (u v : A) : u + v = A.add u v := rfl
theorem neg_def (u : A) : -u = A.neg u := rfl
theorem mul_def (u v : A) : u * v = A.mul u v := rfl

theorem A_add_assoc (u v w : A) : u + v + w = u + (v + w) := by
  cases u; cases v; cases w
  simp only [add_def, A.add, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_zero_add (u : A) : 0 + u = u := by
  cases u
  simp only [add_def, zero_def, A.add, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_add_zero (u : A) : u + 0 = u := by
  cases u
  simp only [add_def, zero_def, A.add, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_add_comm (u v : A) : u + v = v + u := by
  cases u; cases v
  simp only [add_def, A.add, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_neg_add_cancel (u : A) : -u + u = 0 := by
  cases u
  simp only [add_def, neg_def, zero_def, A.add, A.neg, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_mul_assoc (u v w : A) : u * v * w = u * (v * w) := by
  cases u; cases v; cases w
  simp only [mul_def, A.mul, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_mul_comm (u v : A) : u * v = v * u := by
  cases u; cases v
  simp only [mul_def, A.mul, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_one_mul (u : A) : 1 * u = u := by
  cases u
  simp only [mul_def, one_def, A.mul, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_mul_one (u : A) : u * 1 = u := by
  rw [A_mul_comm, A_one_mul]

theorem A_zero_mul (u : A) : 0 * u = 0 := by
  cases u
  simp only [mul_def, zero_def, A.mul, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_mul_zero (u : A) : u * 0 = 0 := by
  rw [A_mul_comm, A_zero_mul]

theorem A_left_distrib (u v w : A) : u * (v + w) = u * v + u * w := by
  cases u; cases v; cases w
  simp only [mul_def, add_def, A.mul, A.add, A.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem A_right_distrib (u v w : A) : (u + v) * w = u * w + v * w := by
  rw [A_mul_comm, A_left_distrib, A_mul_comm w u, A_mul_comm w v]

instance : CommRing A where
  add := (· + ·)
  add_assoc := A_add_assoc
  zero := 0
  zero_add := A_zero_add
  add_zero := A_add_zero
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel := A_neg_add_cancel
  add_comm := A_add_comm
  mul := (· * ·)
  left_distrib := A_left_distrib
  right_distrib := A_right_distrib
  zero_mul := A_zero_mul
  mul_zero := A_mul_zero
  mul_assoc := A_mul_assoc
  one := 1
  one_mul := A_one_mul
  mul_one := A_mul_one
  mul_comm := A_mul_comm

/-- The class of `s`. -/
def sE : A := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩

/-- The class of `t`. -/
def tE : A := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩

/-- The class of `t²`, the image of `ε`. -/
def eE : A := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩

/-- The structure map `ℚ[ε] → A`, `a + b ε ↦ a + b t²`. -/
def iota : DualNumber ℚ →+* A where
  toFun d := ⟨TrivSqZeroExt.fst d, 0, 0, 0, 0, TrivSqZeroExt.snd d, 0, 0, 0⟩
  map_one' := by simp [one_def]
  map_mul' := by
    intro x y
    simp [mul_def, A.mul, TrivSqZeroExt.fst_mul]
  map_zero' := by simp [zero_def]
  map_add' := by
    intro x y
    simp [add_def, A.add]

instance : Algebra (DualNumber ℚ) A := iota.toAlgebra

theorem algebraMap_def (d : DualNumber ℚ) :
    algebraMap (DualNumber ℚ) A d
      = ⟨TrivSqZeroExt.fst d, 0, 0, 0, 0, TrivSqZeroExt.snd d, 0, 0, 0⟩ := rfl

theorem algebraMap_eps : algebraMap (DualNumber ℚ) A DualNumber.eps = eE := by
  rw [algebraMap_def]
  simp [eE]

theorem smul_def' (d : DualNumber ℚ) (u : A) :
    d • u = (⟨TrivSqZeroExt.fst d, 0, 0, 0, 0, TrivSqZeroExt.snd d, 0, 0, 0⟩ : A) * u := by
  rw [Algebra.smul_def, algebraMap_def]

theorem finA : Module.Finite (DualNumber ℚ) A := by
  refine ⟨Submodule.fg_def.2 ⟨{(⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ : A), ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩}, Set.toFinite _, ?_⟩⟩
  rw [eq_top_iff]
  intro u _
  have hu : u = (TrivSqZeroExt.inl u.c1 : DualNumber ℚ) • (⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩ : A)
      + (TrivSqZeroExt.inl u.cs : DualNumber ℚ) • (⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ : A)
      + (TrivSqZeroExt.inl u.cs2 : DualNumber ℚ) • (⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : A)
      + (TrivSqZeroExt.inl u.cs3 : DualNumber ℚ) • (⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩ : A)
      + (TrivSqZeroExt.inl u.ct : DualNumber ℚ) • (⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩ : A)
      + (TrivSqZeroExt.inl u.ct2 : DualNumber ℚ) • (⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩ : A)
      + (TrivSqZeroExt.inl u.ct3 : DualNumber ℚ) • (⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩ : A)
      + (TrivSqZeroExt.inl u.cst : DualNumber ℚ) • (⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ : A)
      + (TrivSqZeroExt.inl u.cst2 : DualNumber ℚ) • (⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩ : A) := by
    cases u
    simp [smul_def', mul_def, add_def, A.mul, A.add]
  rw [hu]
  repeat' apply Submodule.add_mem
  all_goals
    apply Submodule.smul_mem
    apply Submodule.subset_span
    simp

instance : Module.Finite (DualNumber ℚ) A := finA

theorem ann_sq (a b : A) (ha : eE * a = 0) (hb : eE * b = 0) : a * b = 0 := by
  cases a with
  | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
  cases b with
  | mk b1 b2 b3 b4 b5 b6 b7 b8 b9 =>
  simp only [mul_def, zero_def, A.mul, eE, A.mk.injEq] at ha hb
  simp only [mul_def, zero_def, A.mul, A.mk.injEq]
  have ha1 : a1 = 0 := by linarith [ha.2.2.2.2.2.1]
  have ha2 : a2 = 0 := by linarith [ha.2.2.2.2.2.2.2.2]
  have ha5 : a5 = 0 := by linarith [ha.2.2.2.2.2.2.1]
  have hb1 : b1 = 0 := by linarith [hb.2.2.2.2.2.1]
  have hb2 : b2 = 0 := by linarith [hb.2.2.2.2.2.2.2.2]
  have hb5 : b5 = 0 := by linarith [hb.2.2.2.2.2.2.1]
  subst ha1 ha2 ha5 hb1 hb2 hb5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem tt_eq : tE * tE = eE := by
  simp [mul_def, A.mul, tE, eE]

theorem e_ss : eE * (sE * sE) = 0 := by
  simp [mul_def, A.mul, sE, eE, zero_def]

theorem e_st : eE * (sE * tE) = 0 := by
  simp [mul_def, A.mul, sE, tE, eE, zero_def]

theorem t_ss : tE * (sE * sE) = 0 := by
  simp [mul_def, A.mul, sE, tE, zero_def]

theorem sss_ne : sE * sE * sE ≠ 0 := by
  intro h
  have := congrArg A.cs3 h
  simp [mul_def, A.mul, sE, zero_def] at this

/-- A matrix over the dual numbers killed by `ε` is a multiple of `ε`. -/
theorem eps_div {n : ℕ} (P : Matrix (Fin n) (Fin n) (DualNumber ℚ))
    (h : (DualNumber.eps : DualNumber ℚ) • P = 0) :
    ∃ P' : Matrix (Fin n) (Fin n) (DualNumber ℚ), P = (DualNumber.eps : DualNumber ℚ) • P' := by
  refine ⟨P.map (fun d => TrivSqZeroExt.inl (TrivSqZeroExt.snd d)), ?_⟩
  refine Matrix.ext (fun i j => ?_)
  have hij : (DualNumber.eps : DualNumber ℚ) * P i j = 0 := by
    have := congrFun (congrFun h i) j
    simpa using this
  have hf : TrivSqZeroExt.fst (P i j) = 0 := by
    have := congrArg TrivSqZeroExt.snd hij
    simpa [DualNumber.snd_mul] using this
  apply TrivSqZeroExt.ext
  · simp [hf, TrivSqZeroExt.fst_mul]
  · simp

/-- Every `ℚ[ε]`-algebra map from `A` to matrices over `ℚ[ε]` kills `s³`. -/
theorem kills {n : ℕ} (f : A →ₐ[DualNumber ℚ] Matrix (Fin n) (Fin n) (DualNumber ℚ)) :
    f (sE * sE * sE) = 0 := by
  have hfe : f eE = (DualNumber.eps : DualNumber ℚ) • 1 := by
    rw [← algebraMap_eps, f.commutes, Algebra.algebraMap_eq_smul_one]
  have hε : ∀ a : A, f (eE * a) = (DualNumber.eps : DualNumber ℚ) • f a := by
    intro a
    rw [map_mul, hfe, smul_mul_assoc, one_mul]
  have hTT : f tE * f tE = (DualNumber.eps : DualNumber ℚ) • 1 := by
    rw [← map_mul, tt_eq, hfe]
  have hSS : (DualNumber.eps : DualNumber ℚ) • (f sE * f sE) = 0 := by
    rw [← map_mul, ← hε, e_ss, map_zero]
  have hST : (DualNumber.eps : DualNumber ℚ) • (f sE * f tE) = 0 := by
    rw [← map_mul, ← hε, e_st, map_zero]
  have hTSS : f tE * (f sE * f sE) = 0 := by
    rw [← map_mul, ← map_mul, t_ss, map_zero]
  obtain ⟨X, hX⟩ := eps_div _ hSS
  obtain ⟨Z, hZ⟩ := eps_div _ hST
  have e1 : (DualNumber.eps : DualNumber ℚ) • f sE = (DualNumber.eps : DualNumber ℚ) • (Z * f tE) := by
    calc (DualNumber.eps : DualNumber ℚ) • f sE = f sE * (f tE * f tE) := by
          rw [hTT, mul_smul_comm, mul_one]
      _ = (f sE * f tE) * f tE := (mul_assoc _ _ _).symm
      _ = (DualNumber.eps : DualNumber ℚ) • (Z * f tE) := by rw [hZ, smul_mul_assoc]
  rw [map_mul, map_mul]
  calc f sE * f sE * f sE = f sE * (f sE * f sE) := mul_assoc _ _ _
    _ = ((DualNumber.eps : DualNumber ℚ) • f sE) * X := by
        rw [hX, mul_smul_comm, smul_mul_assoc]
    _ = ((DualNumber.eps : DualNumber ℚ) • (Z * f tE)) * X := by rw [e1]
    _ = Z * (f tE * (f sE * f sE)) := by
        rw [hX, mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = 0 := by rw [hTSS, mul_zero]

end OMA.MO506004

open OMA.MO506004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506004.main) := by
  intro h
  obtain ⟨n, f, hf⟩ := h ℚ A (fun a b ha hb => by
    rw [algebraMap_eps] at ha hb
    exact ann_sq a b ha hb)
  have h0 : sE * sE * sE = 0 := hf (by rw [kills f, map_zero])
  exact sss_ne h0
