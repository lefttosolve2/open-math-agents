import OMAStatements.S_mo_507140

open OMA.S_mo_507140

namespace OMA.P_mo_507140

open scoped ContDiff Manifold
open Manifold

instance fact1 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1) := ⟨by simp⟩

abbrev S0 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1

theorem neg_one_ne : (-1 : ℤˣ) ≠ 1 := by decide

noncomputable instance act : MulAction ℤˣ S0 where
  smul u x := if u = 1 then x else -x
  one_smul x := if_pos rfl
  mul_smul a b x := by
    show (if a * b = 1 then x else -x) = if a = 1 then (if b = 1 then x else -x)
      else -(if b = 1 then x else -x)
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp

theorem smul_one' (x : S0) : (1 : ℤˣ) • x = x := if_pos rfl
theorem smul_neg_one' (x : S0) : (-1 : ℤˣ) • x = -x := if_neg neg_one_ne

instance subE0 : Subsingleton (E 0) :=
  (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton

theorem smoothAct : SmoothAction ℤˣ 0 S0 := by
  intro g
  rcases Int.units_eq_one_or g with rfl | rfl
  · have : (fun x : S0 => (1 : ℤˣ) • x) = id := funext smul_one'
    rw [this]; exact contMDiff_id
  · have : (fun x : S0 => (-1 : ℤˣ) • x) = fun x => -x := funext smul_neg_one'
    rw [this]; exact contMDiff_neg_sphere

noncomputable def framing : EquivStableFraming ℤˣ 0 S0 (E 0 × E 0) (E 0) 1 1 where
  e _ := ContinuousLinearEquiv.refl ℝ (E 0 × E 0)
  smooth := by
    have key : ∀ g : TangentBundle 𝓘(ℝ, E 0) S0 × E 0 → E 0 × E 0,
        ContMDiff ((𝓘(ℝ, E 0)).tangent.prod 𝓘(ℝ, E 0)) 𝓘(ℝ, E 0 × E 0) ∞ g := by
      intro g
      have : g = fun _ => (0 : E 0 × E 0) := funext fun _ => Subsingleton.elim _ _
      rw [this]; exact contMDiff_const
    exact key _
  equivariant _ _ _ _ := Subsingleton.elim _ _

end OMA.P_mo_507140

open OMA.P_mo_507140 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro h
  obtain ⟨n, f, hf, hf2⟩ := h ℤˣ 0 S0 smoothAct (E 0 × E 0) (E 0) 1 1 ⟨framing⟩
  let x0 : S0 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : f ((-1 : ℤˣ) • x0) = f x0 :=
    (hf2 (-1) x0).trans (Prod.ext (Subsingleton.elim _ _) rfl)
  have h2 := hf.isEmbedding.injective h1
  rw [smul_neg_one'] at h2
  have h3 := congrArg (fun y : S0 => (y : EuclideanSpace ℝ (Fin 1)) 0) h2
  simp [x0] at h3
  norm_num at h3
