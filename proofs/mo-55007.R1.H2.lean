import OMAReductions.R_mo_55007_R1
import Mathlib

open OMA.S_mo_55007

namespace OMA.MO55007

/-- Permuting the variables as an additive automorphism of exponent vectors. -/
def permAddEquiv (M k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (Fin k → ZMod M) ≃+ (Fin k → ZMod M) where
  toFun a := a ∘ σ.symm
  invFun a := a ∘ σ
  map_add' a b := by ext i; simp
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp

lemma domCongr_eq_smul {M k : ℕ} (σ : Equiv.Perm (Fin k)) {f : R M k}
    (hf : Antisym M k f) :
    AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) f =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • f := by
  ext a
  rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_smul_apply]
  change f.coeff (a ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * f.coeff a
  exact hf σ a

lemma sign_cube (σ : Equiv.Perm (Fin k)) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 3 =
      ((Equiv.Perm.sign σ : ℤ) : ℂ)) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma domCongr_mul_three {M k : ℕ} (σ : Equiv.Perm (Fin k)) {f g h : R M k}
    (hf : Antisym M k f) (hg : Antisym M k g) (hh : Antisym M k h) :
    AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) (f * g * h) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • (f * g * h) := by
  let c : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hf' : AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) f = c • f :=
    domCongr_eq_smul σ hf
  have hg' : AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) g = c • g :=
    domCongr_eq_smul σ hg
  have hh' : AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) h = c • h :=
    domCongr_eq_smul σ hh
  calc
    AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) (f * g * h)
        = AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) (f * g) *
          AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) h := by rw [map_mul]
    _ = (AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) f *
          AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) g) *
          AddMonoidAlgebra.domCongr ℂ ℂ (permAddEquiv M k σ) h := by rw [map_mul]
    _ = (c • f * c • g) * c • h := by rw [hf', hg', hh']
    _ = (c * c * c) • (f * g * h) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc]
    _ = c • (f * g * h) := by
      rw [show c * c * c = c ^ 3 by ring]
      rw [sign_cube σ]

end OMA.MO55007

theorem OMA.solution : OMA.R_mo_55007_R1.H2 := by
  intro M k f g h hf hg hh σ a
  let e := OMA.MO55007.permAddEquiv M k σ
  have hp := OMA.MO55007.domCongr_mul_three (M := M) (k := k) σ hf hg hh
  have hcoeff := congrArg (fun x : R M k => x.coeff a) hp
  rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_smul_apply] at hcoeff
  change (f * g * h).coeff (a ∘ σ) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (f * g * h).coeff a
  exact hcoeff
