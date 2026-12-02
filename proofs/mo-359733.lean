import OMAStatements.S_mo_359733
import Mathlib

namespace Mo359733

open OMA.S_mo_359733

noncomputable def X (K : Type) [Field K] : MonoidAlgebra K T := MonoidAlgebra.of K T T.x
noncomputable def Y (K : Type) [Field K] : MonoidAlgebra K T := MonoidAlgebra.of K T T.y

theorem xx (K : Type) [Field K] : X K * X K = X K :=
  ((MonoidAlgebra.of K T).map_mul T.x T.x).symm
theorem xy (K : Type) [Field K] : X K * Y K = X K :=
  ((MonoidAlgebra.of K T).map_mul T.x T.y).symm
theorem yx (K : Type) [Field K] : Y K * X K = Y K :=
  ((MonoidAlgebra.of K T).map_mul T.y T.x).symm
theorem yy (K : Type) [Field K] : Y K * Y K = Y K :=
  ((MonoidAlgebra.of K T).map_mul T.y T.y).symm

def cf (K : Type) [Field K] (t : T) (f : MonoidAlgebra K T) : K := f.coeff t

theorem cf_add (K : Type) [Field K] (t : T) (f g : MonoidAlgebra K T) :
    cf K t (f + g) = cf K t f + cf K t g := rfl
theorem cf_smul (K : Type) [Field K] (t : T) (r : K) (f : MonoidAlgebra K T) :
    cf K t (r • f) = r * cf K t f := rfl
theorem cf_sub (K : Type) [Field K] (t : T) (f g : MonoidAlgebra K T) :
    cf K t (f - g) = cf K t f - cf K t g := rfl
theorem cf_zero (K : Type) [Field K] (t : T) : cf K t 0 = 0 := rfl
theorem cf_xX (K : Type) [Field K] : cf K T.x (X K) = 1 := by
  show (Finsupp.single T.x (1 : K)) T.x = 1
  simp
theorem cf_xY (K : Type) [Field K] : cf K T.x (Y K) = 0 := by
  show (Finsupp.single T.y (1 : K)) T.x = 0
  simp
theorem cf_yX (K : Type) [Field K] : cf K T.y (X K) = 0 := by
  show (Finsupp.single T.x (1 : K)) T.y = 0
  simp
theorem cf_yY (K : Type) [Field K] : cf K T.y (Y K) = 1 := by
  show (Finsupp.single T.y (1 : K)) T.y = 1
  simp

theorem sq_zero (K : Type) [Field K] : (X K - Y K) * (X K - Y K) = 0 := by
  rw [sub_mul, mul_sub, mul_sub, xx, xy, yx, yy]
  simp

theorem claim2 (K : Type) [Field K] (a : MonoidAlgebra K T) :
    (X K - Y K) * a * (X K - Y K) = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    cases m
    · show (X K - Y K) * (1 : MonoidAlgebra K T) * (X K - Y K) = 0
      rw [mul_one]
      exact sq_zero K
    · show (X K - Y K) * X K * (X K - Y K) = 0
      rw [sub_mul, xx, yx]
      exact sq_zero K
    · show (X K - Y K) * Y K * (X K - Y K) = 0
      rw [sub_mul, xy, yy]
      exact sq_zero K
  | add f g hf hg => rw [mul_add, add_mul, hf, hg, add_zero]
  | smul r f hf => rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem ne_zero (K : Type) [Field K] : X K - Y K ≠ 0 := by
  intro h
  have h1 := congrArg (cf K T.x) h
  rw [cf_sub, cf_xX, cf_xY, cf_zero] at h1
  simp at h1

theorem claim4 (K : Type) [Field K] : ¬ ∀ a : MonoidAlgebra K T, ∃ b, a = a * b * a := by
  intro h
  obtain ⟨b, hb⟩ := h (X K - Y K)
  rw [claim2] at hb
  exact ne_zero K hb

theorem decomp (K : Type) [Field K] (a : MonoidAlgebra K T) :
    ∃ α β γ : K, a = α • (1 : MonoidAlgebra K T) + β • X K + γ • Y K := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    cases m
    · refine ⟨1, 0, 0, ?_⟩
      show (1 : MonoidAlgebra K T) = _
      simp
    · refine ⟨0, 1, 0, ?_⟩
      show X K = _
      simp
    · refine ⟨0, 0, 1, ?_⟩
      show Y K = _
      simp
  | add f g hf hg =>
    obtain ⟨a1, b1, c1, rfl⟩ := hf
    obtain ⟨a2, b2, c2, rfl⟩ := hg
    refine ⟨a1 + a2, b1 + b2, c1 + c2, ?_⟩
    simp only [add_smul]
    abel
  | smul r f hf =>
    obtain ⟨a1, b1, c1, rfl⟩ := hf
    exact ⟨r * a1, r * b1, r * c1, by simp only [smul_add, smul_smul]⟩

theorem center_bot (K : Type) [Field K] : Subalgebra.center K (MonoidAlgebra K T) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Subalgebra.mem_center_iff] at ha
  obtain ⟨α, β, γ, rfl⟩ := decomp K a
  have h1 := ha (X K)
  have h2 := ha (Y K)
  have e1 : X K * (α • (1 : MonoidAlgebra K T) + β • X K + γ • Y K)
      = (α + β + γ) • X K := by
    simp only [mul_add, mul_smul_comm, mul_one, xx, xy, add_smul]
  have e2 : (α • (1 : MonoidAlgebra K T) + β • X K + γ • Y K) * X K
      = (α + β) • X K + γ • Y K := by
    simp only [add_mul, smul_mul_assoc, one_mul, xx, yx, add_smul]
  have e3 : Y K * (α • (1 : MonoidAlgebra K T) + β • X K + γ • Y K)
      = (α + β + γ) • Y K := by
    simp only [mul_add, mul_smul_comm, mul_one, yx, yy, add_smul]
  have e4 : (α • (1 : MonoidAlgebra K T) + β • X K + γ • Y K) * Y K
      = α • Y K + β • X K + γ • Y K := by
    simp only [add_mul, smul_mul_assoc, one_mul, xy, yy]
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  have hγ : γ = 0 := by
    have hc := congrArg (cf K T.y) h1
    rw [cf_smul, cf_add, cf_smul, cf_smul, cf_yX, cf_yY] at hc
    linear_combination -hc
  have hβ : β = 0 := by
    have hc := congrArg (cf K T.x) h2
    rw [cf_smul, cf_add, cf_add, cf_smul, cf_smul, cf_smul, cf_xX, cf_xY] at hc
    linear_combination -hc
  rw [Algebra.mem_bot]
  refine ⟨α, ?_⟩
  rw [hβ, hγ, zero_smul, zero_smul, add_zero, add_zero, Algebra.algebraMap_eq_smul_one]

end Mo359733

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := fun K _ => ⟨Mo359733.center_bot K, Mo359733.claim2 K, Mo359733.ne_zero K, Mo359733.claim4 K⟩
