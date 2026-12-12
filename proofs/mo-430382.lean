import OMAStatements.S_mo_430382
import Mathlib.Tactic

open Set Filter Topology
open scoped ContDiff Manifold

namespace MO430382Proof

open OMA.S_mo_430382

private abbrev interval := (⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)

private def cylinderToProduct (X : Type) [TopologicalSpace X] :
    Cylinder (ContinuousMap.id X) → X × unitInterval :=
  Quot.lift (Sum.elim id (fun x => (x, 1))) (by
    rintro (⟨x,t⟩ | x) (⟨y,s⟩ | y) h <;> try contradiction
    rcases h with ⟨rfl, rfl⟩
    rfl)

private def cylinderIdHomeo (X : Type) [TopologicalSpace X] :
    Cylinder (ContinuousMap.id X) ≃ₜ X × unitInterval where
  toFun := cylinderToProduct X
  invFun := Quot.mk _ ∘ Sum.inl
  left_inv := by
    intro v
    refine Quot.inductionOn v ?_
    intro w
    cases w with
    | inl xt => rfl
    | inr x => exact Quot.sound (show (1 : unitInterval) = 1 ∧ x = x from ⟨rfl, rfl⟩)
  right_inv := fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_id.sumElim (continuous_id.prodMk continuous_const))
  continuous_invFun := continuous_quot_mk.comp continuous_inl

-- The two missing endpoints meet on the bottom rim and separate on the top rim.
private def strip (n : ℕ) (x t : ℝ) : Euclidean (n + 3) :=
  fun i => if i = 0 then x ^ 2 else if i = 1 then x * (1 - x ^ 2 + t) else if i = 2 then t else 0

private theorem continuous_strip (n : ℕ) : Continuous (fun p : ℝ × ℝ => strip n p.1 p.2) := by
  refine continuous_pi ?_
  intro i
  unfold strip
  split_ifs
  · exact continuous_fst.pow 2
  · exact continuous_fst.mul ((continuous_const.sub (continuous_fst.pow 2)).add continuous_snd)
  · exact continuous_snd
  · exact continuous_const

private theorem two_ne_zero (n : ℕ) : (2 : Fin (n+3)) ≠ 0 := by
  intro h
  have hh := congrArg Fin.val h
  change 2 % (n+3) = 0 at hh
  rw [Nat.mod_eq_of_lt (show 2 < n+3 by omega)] at hh
  omega

private theorem two_ne_one (n : ℕ) : (2 : Fin (n+3)) ≠ 1 := by
  intro h
  have hh := congrArg Fin.val h
  change 2 % (n+3) = 1 at hh
  rw [Nat.mod_eq_of_lt (show 2 < n+3 by omega)] at hh
  omega

private theorem strip_embedding (n : ℕ) :
    IsEmbedding (fun p : interval × unitInterval => strip n p.1.val p.2.val) := by
  let U : Set (Euclidean (n+3)) := {a | 0 < 1 - a 0 + a 2}
  let s : interval × unitInterval → U := fun p => ⟨strip n p.1.val p.2.val, by
    have hp : -(1 : ℝ) < p.1.val ∧ p.1.val < 1 := p.1.property
    have h₁ : 0 < 1 - p.1.val := by linarith [hp.2]
    have h₂ : 0 < 1 + p.1.val := by linarith [hp.1]
    have h₃ : 0 ≤ p.2.val := p.2.property.1
    change 0 < 1 - strip n p.1.val p.2.val 0 + strip n p.1.val p.2.val 2
    simp [strip, two_ne_zero, two_ne_one]
    nlinarith [mul_pos h₁ h₂]⟩
  have hcont : Continuous (fun p : interval × unitInterval => strip n p.1.val p.2.val) :=
    (continuous_strip n).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hs : Continuous s := hcont.subtype_mk _
  let inv : U → ℝ × ℝ := fun a => (a.val 1 / (1 - a.val 0 + a.val 2), a.val 2)
  have hinv : Continuous inv := by
    let c (i : Fin (n+3)) : U → ℝ := fun a => a.val i
    have hc (i) : Continuous (c i) := (continuous_apply i).comp continuous_subtype_val
    exact ((hc 1).div ((continuous_const.sub (hc 0)).add (hc 2))
      (fun a => ne_of_gt a.property)).prodMk (hc 2)
  have hleft (p : interval × unitInterval) : inv (s p) = (p.1.val, p.2.val) := by
    have hd := (s p).property
    change 0 < 1 - strip n p.1.val p.2.val 0 + strip n p.1.val p.2.val 2 at hd
    simp [strip, two_ne_zero, two_ne_one] at hd
    change (strip n p.1.val p.2.val 1 / (1 - strip n p.1.val p.2.val 0 +
      strip n p.1.val p.2.val 2), strip n p.1.val p.2.val 2) = _
    simp [strip, two_ne_zero, two_ne_one, ne_of_gt hd]
  have hprod : IsEmbedding (fun p : interval × unitInterval => (p.1.val, p.2.val)) :=
    IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have hse : IsEmbedding s := IsEmbedding.of_comp hs hinv (by
    simpa only [Function.comp_def, hleft] using hprod)
  exact IsEmbedding.subtypeVal.comp hse

private theorem continuous_inSphere (d : ℕ) : Continuous (inSphere d) :=
  Homeomorph.continuous _ |>.comp OnePoint.continuous_coe

private theorem injective_inSphere (d : ℕ) : Function.Injective (inSphere d) :=
  Homeomorph.injective _ |>.comp OnePoint.coe_injective

private theorem no_extension (n : ℕ)
    (H : C(Sphere (n+3), Sphere (n+3))) :
    ¬ ∀ x : interval, H (inSphere _ (strip n x.val 0)) = inSphere _ (strip n x.val 1) := by
  intro h
  let a (x : ℝ) := H (inSphere _ (strip n x 0))
  let b (x : ℝ) := inSphere _ (strip n x 1)
  have hcont (t : ℝ) : Continuous (fun x => inSphere _ (strip n x t)) :=
    (continuous_inSphere _).comp ((continuous_strip n).comp (continuous_id.prodMk continuous_const))
  have ha : Continuous a := H.continuous.comp (hcont 0)
  have hb : Continuous b := hcont 1
  have hclosed : IsClosed {x | a x = b x} := isClosed_eq ha hb
  have hsubset : closure (Ioo (-1 : ℝ) 1) ⊆ {x | a x = b x} :=
    closure_minimal (fun x hx => h ⟨x, hx⟩) hclosed
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hsubset
  have hneg : a (-1) = b (-1) := hsubset (by exact ⟨le_rfl, by norm_num⟩)
  have hpos : a 1 = b 1 := hsubset (by exact ⟨by norm_num, le_rfl⟩)
  have heq : a (-1) = a 1 := by
    suffices strip n (-1) 0 = strip n 1 0 by simp only [a, this]
    funext i
    unfold strip
    split_ifs <;> norm_num
  have hs := injective_inSphere _ (hneg.symm.trans (heq.trans hpos))
  have hc := congrFun hs (1 : Fin (n + 3))
  norm_num [strip] at hc

theorem no_extension_property (n : ℕ) : ¬ ExtensionProperty (n+3) := by
  intro h
  let f := ContinuousMap.HomotopyEquiv.refl interval
  let e : Cylinder f.toFun → Euclidean (n+3) :=
    (fun p : interval × unitInterval => strip n p.1.val p.2.val) ∘ cylinderIdHomeo interval
  obtain ⟨H, hH, _⟩ := h ℝ ℝ interval interval f e
    ((strip_embedding n).comp (cylinderIdHomeo interval).isEmbedding)
  exact no_extension n H.toFun hH

end MO430382Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430382.main) := by
  intro h
  exact MO430382Proof.no_extension_property 0 (h 3)