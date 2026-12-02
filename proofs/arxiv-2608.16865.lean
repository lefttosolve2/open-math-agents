import OMAStatements.S_arxiv_2608_16865
import Mathlib

namespace OMA.S_arxiv_2608_16865

open TensorProduct

section BoxSumLemmas

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private lemma fst_inl (x : V) : LinearMap.fst ℂ V W (LinearMap.inl ℂ V W x) = x := rfl
private lemma snd_inl (x : V) : LinearMap.snd ℂ V W (LinearMap.inl ℂ V W x) = 0 := rfl
private lemma fst_inr (y : W) : LinearMap.fst ℂ V W (LinearMap.inr ℂ V W y) = 0 := rfl
private lemma snd_inr (y : W) : LinearMap.snd ℂ V W (LinearMap.inr ℂ V W y) = y := rfl

private lemma boxSum_inl_inl (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (x y : V) :
    boxSum R S (LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) =
      TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) (R (x ⊗ₜ[ℂ] y)) := by
  simp only [boxSum, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    fst_inl, snd_inl, map_zero, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, add_zero]

private lemma boxSum_inr_inr (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (x y : W) :
    boxSum R S (LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) =
      TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) (S (x ⊗ₜ[ℂ] y)) := by
  simp only [boxSum, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    fst_inr, snd_inr, map_zero, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, zero_add, add_zero]

private lemma boxSum_inl_inr (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (x : V) (y : W) :
    boxSum R S (LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) =
      LinearMap.inr ℂ V W y ⊗ₜ[ℂ] LinearMap.inl ℂ V W x := by
  simp only [boxSum, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    fst_inl, snd_inl, fst_inr, snd_inr, map_zero,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.comm_tmul,
    LinearEquiv.coe_coe, zero_add, add_zero]

private lemma boxSum_inr_inl (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (x : W) (y : V) :
    boxSum R S (LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) =
      LinearMap.inl ℂ V W y ⊗ₜ[ℂ] LinearMap.inr ℂ V W x := by
  simp only [boxSum, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    fst_inl, snd_inl, fst_inr, snd_inr, map_zero,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.comm_tmul,
    LinearEquiv.coe_coe, zero_add, add_zero]

private lemma boxSum_map_inl (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : V ⊗[ℂ] V) :
    boxSum R S (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t) =
      TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) (R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp only [TensorProduct.map_tmul, boxSum_inl_inl]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma boxSum_map_inr (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : W ⊗[ℂ] W) :
    boxSum R S (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t) =
      TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) (S t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp only [TensorProduct.map_tmul, boxSum_inr_inr]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma R12_tmul {U : Type} [AddCommGroup U] [Module ℂ U]
    (T : U ⊗[ℂ] U →ₗ[ℂ] U ⊗[ℂ] U) (t : U ⊗[ℂ] U) (z : U) :
    R12 T (t ⊗ₜ[ℂ] z) = T t ⊗ₜ[ℂ] z := rfl

private lemma R23_tmul {U : Type} [AddCommGroup U] [Module ℂ U]
    (T : U ⊗[ℂ] U →ₗ[ℂ] U ⊗[ℂ] U) (a b c : U) :
    R23 T ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) =
      (TensorProduct.assoc ℂ U U U).symm (a ⊗ₜ[ℂ] T (b ⊗ₜ[ℂ] c)) := rfl

private lemma R12_R23_vv_w (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : V ⊗[ℂ] V) (z : W) :
    R12 (boxSum R S) (R23 (boxSum R S)
      (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t ⊗ₜ[ℂ]
        LinearMap.inr ℂ V W z)) =
      (TensorProduct.assoc ℂ (V × W) (V × W) (V × W)).symm
        (LinearMap.inr ℂ V W z ⊗ₜ[ℂ]
          TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, R23_tmul, boxSum_inl_inr, TensorProduct.assoc_symm_tmul,
      R12_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]

private lemma R23_R12_w_vv (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (z : W) (t : V ⊗[ℂ] V) :
    R23 (boxSum R S) (R12 (boxSum R S)
      ((TensorProduct.assoc ℂ (V × W) (V × W) (V × W)).symm
        (LinearMap.inr ℂ V W z ⊗ₜ[ℂ]
          TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t))) =
      TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t ⊗ₜ[ℂ]
        LinearMap.inr ℂ V W z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, R12_tmul, boxSum_inr_inl,
      R23_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]

private lemma R12_w_vv_eq_R23_vv_w (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (z : W) (t : V ⊗[ℂ] V) :
    R12 (boxSum R S)
      ((TensorProduct.assoc ℂ (V × W) (V × W) (V × W)).symm
        (LinearMap.inr ℂ V W z ⊗ₜ[ℂ]
          TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t)) =
    R23 (boxSum R S)
      (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) t ⊗ₜ[ℂ]
        LinearMap.inr ℂ V W z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, R12_tmul, boxSum_inr_inl,
      R23_tmul, boxSum_inl_inr]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]

private lemma R12_R23_ww_v (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : W ⊗[ℂ] W) (z : V) :
    R12 (boxSum R S) (R23 (boxSum R S)
      (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t ⊗ₜ[ℂ]
        LinearMap.inl ℂ V W z)) =
      (TensorProduct.assoc ℂ (V × W) (V × W) (V × W)).symm
        (LinearMap.inl ℂ V W z ⊗ₜ[ℂ]
          TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, R23_tmul, boxSum_inr_inl, TensorProduct.assoc_symm_tmul,
      R12_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]

private lemma R23_R12_v_ww (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (z : V) (t : W ⊗[ℂ] W) :
    R23 (boxSum R S) (R12 (boxSum R S)
      ((TensorProduct.assoc ℂ (V × W) (V × W) (V × W)).symm
        (LinearMap.inl ℂ V W z ⊗ₜ[ℂ]
          TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t))) =
      TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t ⊗ₜ[ℂ]
        LinearMap.inl ℂ V W z := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, R12_tmul, boxSum_inl_inr,
      R23_tmul]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]

private lemma R12_v_ww_eq_R23_ww_v (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (z : V) (t : W ⊗[ℂ] W) :
    R12 (boxSum R S)
      ((TensorProduct.assoc ℂ (V × W) (V × W) (V × W)).symm
        (LinearMap.inl ℂ V W z ⊗ₜ[ℂ]
          TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t)) =
    R23 (boxSum R S)
      (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) t ⊗ₜ[ℂ]
        LinearMap.inl ℂ V W z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul, R12_tmul, boxSum_inl_inr,
      R23_tmul, boxSum_inr_inl]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hy]

private lemma R12_embVVV (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : (V ⊗[ℂ] V) ⊗[ℂ] V) :
    R12 (boxSum R S)
      (TensorProduct.map (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W))
        (LinearMap.inl ℂ V W) t) =
      TensorProduct.map (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W))
        (LinearMap.inl ℂ V W) (R12 R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, R12_tmul, boxSum_map_inl]
  | add a b ha hb => simp only [map_add, ha, hb]

private lemma R23_embVVV (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : (V ⊗[ℂ] V) ⊗[ℂ] V) :
    R23 (boxSum R S)
      (TensorProduct.map (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W))
        (LinearMap.inl ℂ V W) t) =
      TensorProduct.map (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W))
        (LinearMap.inl ℂ V W) (R23 R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.map_tmul, R23_tmul, boxSum_inl_inl]
      generalize R (y ⊗ₜ[ℂ] c) = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
      | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | add a b ha hb => simp only [map_add, ha, hb]

private lemma R12_embWWW (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : (W ⊗[ℂ] W) ⊗[ℂ] W) :
    R12 (boxSum R S)
      (TensorProduct.map (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W))
        (LinearMap.inr ℂ V W) t) =
      TensorProduct.map (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W))
        (LinearMap.inr ℂ V W) (R12 S t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, R12_tmul, boxSum_map_inr]
  | add a b ha hb => simp only [map_add, ha, hb]

private lemma R23_embWWW (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (t : (W ⊗[ℂ] W) ⊗[ℂ] W) :
    R23 (boxSum R S)
      (TensorProduct.map (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W))
        (LinearMap.inr ℂ V W) t) =
      TensorProduct.map (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W))
        (LinearMap.inr ℂ V W) (R23 S t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.map_tmul, R23_tmul, boxSum_inr_inr]
      generalize S (y ⊗ₜ[ℂ] c) = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp only [TensorProduct.map_tmul, TensorProduct.assoc_symm_tmul]
      | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | add a b ha hb => simp only [map_add, ha, hb]

private lemma boxSum_isYB (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (hR : IsYB R) (hS : IsYB S) : IsYB (boxSum R S) := by
  unfold IsYB
  apply TensorProduct.ext'
  intro ab c
  induction ab using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [TensorProduct.add_tmul, map_add]
    rw [hu, hv]
  | tmul a b =>
    have ha : a = LinearMap.inl ℂ V W a.1 + LinearMap.inr ℂ V W a.2 := by ext <;> simp
    have hb : b = LinearMap.inl ℂ V W b.1 + LinearMap.inr ℂ V W b.2 := by ext <;> simp
    have hc : c = LinearMap.inl ℂ V W c.1 + LinearMap.inr ℂ V W c.2 := by ext <;> simp
    rw [ha, hb, hc]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
    have hVVV : ∀ x y z : V,
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) := by
      intro x y z
      have h0 : ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) =
          TensorProduct.map (TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W))
            (LinearMap.inl ℂ V W) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) := by simp
      simp only [LinearMap.comp_apply, h0, R12_embVVV, R23_embVVV]
      have hyb := congrArg (fun f : (V ⊗[ℂ] V) ⊗[ℂ] V →ₗ[ℂ] (V ⊗[ℂ] V) ⊗[ℂ] V =>
        f ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) hR
      simp only [LinearMap.comp_apply] at hyb
      rw [hyb]
    have hWWW : ∀ x y z : W,
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) := by
      intro x y z
      have h0 : ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) =
          TensorProduct.map (TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W))
            (LinearMap.inr ℂ V W) ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) := by simp
      simp only [LinearMap.comp_apply, h0, R12_embWWW, R23_embWWW]
      have hyb := congrArg (fun f : (W ⊗[ℂ] W) ⊗[ℂ] W →ₗ[ℂ] (W ⊗[ℂ] W) ⊗[ℂ] W =>
        f ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) hS
      simp only [LinearMap.comp_apply] at hyb
      rw [hyb]
    have hVVW : ∀ (x y : V) (z : W),
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) := by
      intro x y z
      simp only [LinearMap.comp_apply, R12_tmul, boxSum_inl_inl, R12_R23_vv_w, R23_tmul,
        boxSum_inl_inr, TensorProduct.assoc_symm_tmul]
    have hVWV : ∀ (x : V) (y : W) (z : V),
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) := by
      intro x y z
      simp only [LinearMap.comp_apply, R12_tmul, boxSum_inl_inr, R23_tmul, boxSum_inl_inl,
        boxSum_inr_inl, TensorProduct.assoc_symm_tmul, R12_w_vv_eq_R23_vv_w]
    have hWVV : ∀ (x : W) (y z : V),
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) := by
      intro x y z
      simp only [LinearMap.comp_apply, R12_tmul, boxSum_inr_inl, R23_tmul, boxSum_inl_inl,
        TensorProduct.assoc_symm_tmul, R23_R12_w_vv]
    have hWWV : ∀ (x y : W) (z : V),
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inl ℂ V W z) := by
      intro x y z
      simp only [LinearMap.comp_apply, R12_tmul, boxSum_inr_inr, R12_R23_ww_v, R23_tmul,
        boxSum_inr_inl, TensorProduct.assoc_symm_tmul]
    have hWVW : ∀ (x : W) (y : V) (z : W),
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inr ℂ V W x ⊗ₜ[ℂ] LinearMap.inl ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) := by
      intro x y z
      simp only [LinearMap.comp_apply, R12_tmul, boxSum_inr_inl, R23_tmul, boxSum_inr_inr,
        boxSum_inl_inr, TensorProduct.assoc_symm_tmul, R12_v_ww_eq_R23_ww_v]
    have hVWW : ∀ (x : V) (y z : W),
        (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) =
        (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S))
          ((LinearMap.inl ℂ V W x ⊗ₜ[ℂ] LinearMap.inr ℂ V W y) ⊗ₜ[ℂ] LinearMap.inr ℂ V W z) := by
      intro x y z
      simp only [LinearMap.comp_apply, R12_tmul, boxSum_inl_inr, R23_tmul, boxSum_inr_inr,
        TensorProduct.assoc_symm_tmul, R23_R12_v_ww]
    rw [hVVV, hVVW, hVWV, hVWW, hWVV, hWVW, hWWV, hWWW]

private lemma boxSum_comp_eq_id (R R' : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V)
    (S S' : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (hR : R' ∘ₗ R = LinearMap.id) (hS : S' ∘ₗ S = LinearMap.id) :
    boxSum R' S' ∘ₗ boxSum R S = LinearMap.id := by
  apply TensorProduct.ext'
  intro a b
  have ha : a = LinearMap.inl ℂ V W a.1 + LinearMap.inr ℂ V W a.2 := by ext <;> simp
  have hb : b = LinearMap.inl ℂ V W b.1 + LinearMap.inr ℂ V W b.2 := by ext <;> simp
  rw [ha, hb]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.comp_apply,
    LinearMap.id_apply, boxSum_inl_inl, boxSum_inr_inr, boxSum_inl_inr, boxSum_inr_inl,
    boxSum_map_inl, boxSum_map_inr]
  have hr : R' (R (a.1 ⊗ₜ[ℂ] b.1)) = a.1 ⊗ₜ[ℂ] b.1 :=
    congrArg (fun f : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V => f (a.1 ⊗ₜ[ℂ] b.1)) hR
  have hs : S' (S (a.2 ⊗ₜ[ℂ] b.2)) = a.2 ⊗ₜ[ℂ] b.2 :=
    congrArg (fun f : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W => f (a.2 ⊗ₜ[ℂ] b.2)) hS
  rw [hr, hs]
  simp only [TensorProduct.map_tmul]

private lemma boxSum_bijective (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (hR : Function.Bijective R) (hS : Function.Bijective S) :
    Function.Bijective (boxSum R S) := by
  let eR := LinearEquiv.ofBijective R hR
  let eS := LinearEquiv.ofBijective S hS
  have h1 : boxSum eR.symm.toLinearMap eS.symm.toLinearMap ∘ₗ boxSum R S = LinearMap.id :=
    boxSum_comp_eq_id R eR.symm.toLinearMap S eS.symm.toLinearMap
      (by ext x; simp [eR]) (by ext x; simp [eS])
  have h2 : boxSum R S ∘ₗ boxSum eR.symm.toLinearMap eS.symm.toLinearMap = LinearMap.id :=
    boxSum_comp_eq_id eR.symm.toLinearMap R eS.symm.toLinearMap S
      (by ext x; simp [eR]) (by ext x; simp [eS])
  exact Function.bijective_iff_has_inverse.mpr
    ⟨boxSum eR.symm.toLinearMap eS.symm.toLinearMap,
      fun x => congrArg (fun f : _ →ₗ[ℂ] _ => f x) h1,
      fun x => congrArg (fun f : _ →ₗ[ℂ] _ => f x) h2⟩

end BoxSumLemmas

private theorem w_main : ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W),
    IsYB R → IsYB S →
      IsYB (boxSum R S) ∧
        (Function.Bijective R → Function.Bijective S → Function.Bijective (boxSum R S)) :=
  fun _ _ _ _ _ _ R S hR hS => ⟨boxSum_isYB R S hR hS, boxSum_bijective R S⟩

end OMA.S_arxiv_2608_16865

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16865.main := OMA.S_arxiv_2608_16865.w_main
