import OMAStatements.S_mo_218830
import Mathlib

open OMA.S_mo_218830

namespace MO218830

section Exterior2

variable {p n : ℕ} [Fact p.Prime]

private abbrev V (p n : ℕ) := Fin n → ZMod p
private abbrev EA (p n : ℕ) := ExteriorAlgebra (ZMod p) (V p n)

private noncomputable def ι' (p n : ℕ) : V p n →ₗ[ZMod p] EA p n :=
  ExteriorAlgebra.ι (ZMod p)

private noncomputable def projLin {d : ℕ} (idx : Fin d → Fin n) :
    V p n →ₗ[ZMod p] (Fin d → ZMod p) where
  toFun v c := v (idx c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def detAlt {d : ℕ} (idx : Fin d → Fin n) :
    (V p n) [⋀^Fin d]→ₗ[ZMod p] ZMod p :=
  Matrix.detRowAlternating.compLinearMap (projLin idx)

private noncomputable def liftDet {d : ℕ} (idx : Fin d → Fin n) : EA p n →ₗ[ZMod p] ZMod p :=
  ExteriorAlgebra.liftAlternating (fun i => if h : i = d then h ▸ detAlt idx else 0)

private lemma liftDet_ιMulti {d : ℕ} (idx : Fin d → Fin n) (v : Fin d → V p n) :
    liftDet idx (ExteriorAlgebra.ιMulti (ZMod p) d v) =
      Matrix.det (Matrix.of fun r c => v r (idx c)) := by
  simp [liftDet, ExteriorAlgebra.liftAlternating_apply_ιMulti, detAlt, projLin]
  rfl

private lemma liftDet2_mul (i j : Fin n) (u v : V p n) :
    liftDet ![i, j] (ι' p n u * ι' p n v) = u i * v j - u j * v i := by
  have hmul : ι' p n u * ι' p n v = ExteriorAlgebra.ιMulti (ZMod p) 2 ![u, v] := by
    simp [ι', ExteriorAlgebra.ιMulti_apply]
  rw [hmul, liftDet_ιMulti, Matrix.det_fin_two]
  simp

private lemma liftDet3_mul (i j k : Fin n) (u v w : V p n) :
    liftDet ![i, j, k] (ι' p n u * ι' p n v * ι' p n w) =
      Matrix.det (Matrix.of fun r c : Fin 3 => (![u, v, w] r) (![i, j, k] c)) := by
  have hmul : ι' p n u * ι' p n v * ι' p n w = ExteriorAlgebra.ιMulti (ZMod p) 3 ![u, v, w] := by
    simp [ι', ExteriorAlgebra.ιMulti_apply, mul_assoc]
  rw [hmul, liftDet_ιMulti]

private lemma liftDet4_mul (i j k l : Fin n) (u1 u2 u3 u4 : V p n) :
    liftDet ![i, j, k, l] (ι' p n u1 * ι' p n u2 * ι' p n u3 * ι' p n u4) =
      Matrix.det (Matrix.of fun r c : Fin 4 => (![u1, u2, u3, u4] r) (![i, j, k, l] c)) := by
  have hmul : ι' p n u1 * ι' p n u2 * ι' p n u3 * ι' p n u4 =
      ExteriorAlgebra.ιMulti (ZMod p) 4 ![u1, u2, u3, u4] := by
    simp [ι', ExteriorAlgebra.ιMulti_apply, mul_assoc]
  rw [hmul, liftDet_ιMulti]

private lemma ι_mul_self (u : V p n) : ι' p n u * ι' p n u = 0 :=
  ExteriorAlgebra.ι_sq_zero u

private lemma ι_mul_comm_neg (u v : V p n) : ι' p n u * ι' p n v = -(ι' p n v * ι' p n u) := by
  have h : ι' p n (u + v) * ι' p n (u + v) = 0 := ι_mul_self (u + v)
  rw [map_add, add_mul, mul_add, mul_add, ι_mul_self u, ι_mul_self v, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma mul_mem_pow2 (u v : V p n) :
    ι' p n u * ι' p n v ∈ ExteriorAlgebra.exteriorPower (ZMod p) 2 (V p n) := by
  rw [ExteriorAlgebra.exteriorPower, pow_two]
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ u) (LinearMap.mem_range_self _ v)

private lemma sq_ι_mul (u v : V p n) : (ι' p n u * ι' p n v) ^ 2 = 0 := by
  rw [sq]
  calc ι' p n u * ι' p n v * (ι' p n u * ι' p n v)
      = ι' p n u * (ι' p n v * ι' p n u) * ι' p n v := by noncomm_ring
    _ = ι' p n u * (-(ι' p n u * ι' p n v)) * ι' p n v := by rw [ι_mul_comm_neg v u]
    _ = -(ι' p n u * ι' p n u) * (ι' p n v * ι' p n v) := by noncomm_ring
    _ = 0 := by rw [ι_mul_self, neg_zero, zero_mul]

private def stdE (i : Fin n) : V p n := Pi.single i 1

private lemma vec_eq_sum (u : V p n) : u = ∑ i : Fin n, u i • stdE (p := p) i := by
  ext j
  simp [stdE, Pi.single_apply]

private lemma ι_mul_eq_sum (u v : V p n) :
    ι' p n u * ι' p n v =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
        (u a * v b - u b * v a) • (ι' p n (stdE a) * ι' p n (stdE b)) := by
  have hu := vec_eq_sum u
  have hv := vec_eq_sum v
  conv_lhs => rw [hu, hv, map_sum, map_sum]
  simp only [map_smul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hsplit : ∀ a : Fin n,
      ∑ b : Fin n, (u a * v b) • (ι' p n (stdE a) * ι' p n (stdE b)) =
        (∑ b ∈ Finset.univ.filter (fun b => a < b),
          (u a * v b) • (ι' p n (stdE a) * ι' p n (stdE b))) +
        (∑ b ∈ Finset.univ.filter (fun b => b < a),
          (u a * v b) • (ι' p n (stdE a) * ι' p n (stdE b))) := by
    intro a
    rw [← Finset.sum_union]
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hb
      have hab : a = b := le_antisymm (le_of_not_gt hb.2) (le_of_not_gt hb.1)
      subst hab
      rw [ι_mul_self, smul_zero]
    · rw [Finset.disjoint_filter]
      intro b _ h1 h2
      exact lt_asymm h1 h2
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b => b < a),
        (u a * v b) • (ι' p n (stdE a) * ι' p n (stdE b))) =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        (-(u b * v a)) • (ι' p n (stdE a) * ι' p n (stdE b)) := by
    trans ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.2 < q.1),
        (u x.1 * v x.2) • (ι' p n (stdE x.1) * ι' p n (stdE x.2))
    · rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
    · trans ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
          (-(u x.2 * v x.1)) • (ι' p n (stdE x.1) * ι' p n (stdE x.2))
      · refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · intro x _
          dsimp only
          rw [ι_mul_comm_neg (stdE x.1) (stdE x.2), smul_neg, neg_smul]
      · rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_filter]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← add_smul, sub_eq_add_neg]

private lemma ext2_eq_sum {ω : EA p n}
    (hω : ω ∈ ExteriorAlgebra.exteriorPower (ZMod p) 2 (V p n)) :
    ω = ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
      (liftDet ![a, b] ω) • (ι' p n (stdE a) * ι' p n (stdE b)) := by
  let S : Submodule (ZMod p) (EA p n) :=
    { carrier := {x | x = ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
        (liftDet ![a, b] x) • (ι' p n (stdE a) * ι' p n (stdE b))}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change x + y = _
        conv_lhs => rw [hx, hy]
        simp_rw [map_add, add_smul, Finset.sum_add_distrib]
      smul_mem' := by
        intro c x hx
        change c • x = _
        conv_lhs => rw [hx]
        simp_rw [map_smul, smul_eq_mul, ← smul_smul, ← Finset.smul_sum] }
  have hle : ExteriorAlgebra.exteriorPower (ZMod p) 2 (V p n) ≤ S := by
    rw [ExteriorAlgebra.exteriorPower, pow_two, Submodule.mul_le]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    change ι' p n u * ι' p n v =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
        (liftDet ![a, b] (ι' p n u * ι' p n v)) • (ι' p n (stdE a) * ι' p n (stdE b))
    conv_lhs => rw [ι_mul_eq_sum u v]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [liftDet2_mul a b u v]
  exact hle hω

private lemma liftDet2_antisymm (ω : EA p n) (i j : Fin n) :
    liftDet ![j, i] ω = -liftDet ![i, j] ω := by
  have h1 : detAlt (p := p) ![j, i] = -detAlt (p := p) ![i, j] := by
    ext v
    change Matrix.det (Matrix.of fun r c : Fin 2 => v r (![j, i] c)) =
      -(Matrix.det (Matrix.of fun r c : Fin 2 => v r (![i, j] c)))
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have h2 : liftDet (p := p) ![j, i] = -liftDet (p := p) ![i, j] := by
    unfold liftDet
    rw [← map_neg]
    congr 1
    funext d
    by_cases hd : d = 2
    · subst hd; simp [h1]
    · simp [hd]
  rw [h2, LinearMap.neg_apply]

private lemma pfaffian_sum4 {R : Type*} [CommRing R] (B : Fin 4 → Fin 4 → R)
    (hanti : ∀ r s, B s r = -B r s) :
    ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) • (B (σ 0) (σ 1) * B (σ 2) (σ 3)) =
    8 * (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2) := by
  let f : Equiv.Perm (Fin 4) → R := fun σ =>
    (Equiv.Perm.sign σ : ℤ) • (B (σ 0) (σ 1) * B (σ 2) (σ 3))
  let pairIdx : Equiv.Perm (Fin 4) → Fin 3 := fun σ =>
    let partner := if σ 0 = 0 then σ 1 else if σ 1 = 0 then σ 0 else if σ 2 = 0 then σ 3 else σ 2
    if partner = 1 then 0 else if partner = 2 then 1 else 2
  have hpart : ∑ σ : Equiv.Perm (Fin 4), f σ =
      ∑ c : Fin 3, ∑ σ ∈ Finset.univ.filter (fun σ => pairIdx σ = c), f σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pairIdx) (fun _ _ => Finset.mem_univ _)]
  rw [hpart, Fin.sum_univ_three]
  have hfib0 : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => pairIdx σ = 0),
      f σ = B 0 1 * B 2 3 := by
    intro σ hσ
    have hcases : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 3 ∧ σ 3 = 2 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 2 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 1 ∧ σ 3 = 0 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 3 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ σ 3 = 1 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 3 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 0 ∧ Equiv.Perm.sign σ = 1) := by
      revert σ hσ; decide
    have h10 : B 1 0 = -B 0 1 := hanti 0 1
    have h32 : B 3 2 = -B 2 3 := hanti 2 3
    rcases hcases with ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ |
      ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ <;>
      (simp only [f, h0, h1, h2, h3, hs, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul, h10, h32]; try ring)
  have hfib1 : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => pairIdx σ = 1),
      f σ = -(B 0 2 * B 1 3) := by
    intro σ hσ
    have hcases : (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 3 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 1 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ σ 3 = 3 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 1 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 1 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 2 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 1 ∧ σ 1 = 3 ∧ σ 2 = 2 ∧ σ 3 = 0 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 3 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ σ 3 = 2 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 3 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 0 ∧ Equiv.Perm.sign σ = -1) := by
      revert σ hσ; decide
    have h20 : B 2 0 = -B 0 2 := hanti 0 2
    have h31 : B 3 1 = -B 1 3 := hanti 1 3
    rcases hcases with ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ |
      ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ <;>
      (simp only [f, h0, h1, h2, h3, hs, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul, h20, h31]; try ring)
  have hfib2 : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => pairIdx σ = 2),
      f σ = B 0 3 * B 1 2 := by
    intro σ hσ
    have hcases : (σ 0 = 0 ∧ σ 1 = 3 ∧ σ 2 = 1 ∧ σ 3 = 2 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 0 ∧ σ 1 = 3 ∧ σ 2 = 2 ∧ σ 3 = 1 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 3 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ σ 3 = 2 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 3 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 1 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ σ 3 = 3 ∧ Equiv.Perm.sign σ = 1) ∨
        (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 3 ∧ σ 3 = 0 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ σ 3 = 3 ∧ Equiv.Perm.sign σ = -1) ∨
        (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 3 ∧ σ 3 = 0 ∧ Equiv.Perm.sign σ = 1) := by
      revert σ hσ; decide
    have h30 : B 3 0 = -B 0 3 := hanti 0 3
    have h21 : B 2 1 = -B 1 2 := hanti 1 2
    rcases hcases with ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ |
      ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ | ⟨h0,h1,h2,h3,hs⟩ <;>
      (simp only [f, h0, h1, h2, h3, hs, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul, h30, h21]; try ring)
  rw [Finset.sum_congr rfl hfib0, Finset.sum_congr rfl hfib1, Finset.sum_congr rfl hfib2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hc0 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => pairIdx σ = 0)).card = 8 := by decide
  have hc1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => pairIdx σ = 1)).card = 8 := by decide
  have hc2 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => pairIdx σ = 2)).card = 8 := by decide
  rw [hc0, hc1, hc2]
  push_cast
  ring

private lemma plucker_of_sq_zero {ω : EA p n} (hp_odd : Odd p)
    (hω : ω ∈ ExteriorAlgebra.exteriorPower (ZMod p) 2 (V p n)) (hsq : ω ^ 2 = 0)
    (i j k l : Fin n) :
    let A := fun r s => liftDet ![r, s] ω
    A i j * A k l - A i k * A j l + A i l * A j k = 0 := by
  intro A
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hpeq : p = 2 := le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) (Fact.out : p.Prime).two_le
    subst hpeq
    exact absurd hp_odd (by decide)
  have hω_full : (2 : ZMod p) • ω =
      ∑ a : Fin n, ∑ b : Fin n, A a b • (ι' p n (stdE a) * ι' p n (stdE b)) := by
    have h1 := ext2_eq_sum hω
    conv_lhs => rw [h1, Finset.smul_sum]
    have hsplit : ∀ a : Fin n,
        ∑ b : Fin n, A a b • (ι' p n (stdE a) * ι' p n (stdE b)) =
          (∑ b ∈ Finset.univ.filter (fun b => a < b), A a b • (ι' p n (stdE a) * ι' p n (stdE b))) +
          (∑ b ∈ Finset.univ.filter (fun b => b < a), A a b • (ι' p n (stdE a) * ι' p n (stdE b))) := by
      intro a
      rw [← Finset.sum_union]
      · symm
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hb
        have hab : a = b := le_antisymm (le_of_not_gt hb.2) (le_of_not_gt hb.1)
        subst hab; rw [ι_mul_self, smul_zero]
      · rw [Finset.disjoint_filter]; intro b _ h1 h2; exact lt_asymm h1 h2
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b => b < a),
          A a b • (ι' p n (stdE a) * ι' p n (stdE b))) =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b => a < b),
          A a b • (ι' p n (stdE a) * ι' p n (stdE b)) := by
      trans ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.2 < q.1),
          A x.1 x.2 • (ι' p n (stdE x.1) * ι' p n (stdE x.2))
      · rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_filter]
      · trans ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
            A x.1 x.2 • (ι' p n (stdE x.1) * ι' p n (stdE x.2))
        · refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx
          · intro x₁ _ x₂ _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
          · intro x _
            dsimp only
            rw [ι_mul_comm_neg (stdE x.1) (stdE x.2), show A x.1 x.2 = -A x.2 x.1 from
              liftDet2_antisymm ω x.2 x.1, neg_smul, smul_neg, neg_neg]
        · rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_filter]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    ring
  have h4zero : liftDet ![i, j, k, l] (((2 : ZMod p) • ω) * ((2 : ZMod p) • ω)) = 0 := by
    rw [smul_mul_smul_comm]
    have hω2 : ω * ω = 0 := by simpa [sq] using hsq
    rw [hω2, smul_zero, map_zero]
  rw [hω_full] at h4zero
  have hterm : ∀ a b c d : Fin n,
      liftDet ![i, j, k, l] ((ι' p n (stdE a) * ι' p n (stdE b)) * (ι' p n (stdE c) * ι' p n (stdE d))) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
        ((if a = ![i, j, k, l] (σ.symm 0) then (1 : ZMod p) else 0) *
         (if b = ![i, j, k, l] (σ.symm 1) then 1 else 0) *
         (if c = ![i, j, k, l] (σ.symm 2) then 1 else 0) *
         (if d = ![i, j, k, l] (σ.symm 3) then 1 else 0)) := by
    intro a b c d
    rw [← mul_assoc, liftDet4_mul, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    have hprod : (∏ x : Fin 4, (![stdE (p := p) a, stdE b, stdE c, stdE d] (σ x)) (![i, j, k, l] x)) =
        ∏ y : Fin 4, (![stdE (p := p) a, stdE b, stdE c, stdE d] y) (![i, j, k, l] (σ.symm y)) := by
      refine Fintype.prod_equiv σ _ _ fun x => ?_
      simp
    change (∏ x : Fin 4, (![stdE (p := p) a, stdE b, stdE c, stdE d] (σ x)) (![i, j, k, l] x)) = _
    rw [hprod, Fin.prod_univ_four]
    simp only [stdE, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, eq_comm]
  have h4exp :
      liftDet ![i, j, k, l]
        ((∑ a : Fin n, ∑ b : Fin n, A a b • (ι' p n (stdE a) * ι' p n (stdE b))) *
         (∑ c : Fin n, ∑ d : Fin n, A c d • (ι' p n (stdE c) * ι' p n (stdE d)))) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (A a b * A c d) *
          liftDet ![i, j, k, l] ((ι' p n (stdE a) * ι' p n (stdE b)) * (ι' p n (stdE c) * ι' p n (stdE d))) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  rw [h4exp] at h4zero
  simp_rw [hterm] at h4zero
  have hswap4 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (A a b * A c d) *
          ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
            ((if a = ![i, j, k, l] (σ.symm 0) then (1 : ZMod p) else 0) *
             (if b = ![i, j, k, l] (σ.symm 1) then 1 else 0) *
             (if c = ![i, j, k, l] (σ.symm 2) then 1 else 0) *
             (if d = ![i, j, k, l] (σ.symm 3) then 1 else 0))) =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
        (A (![i, j, k, l] (σ 0)) (![i, j, k, l] (σ 1)) *
         A (![i, j, k, l] (σ 2)) (![i, j, k, l] (σ 3))) := by
    let F : Fin n → Fin n → Fin n → Fin n → Equiv.Perm (Fin 4) → ZMod p := fun a b c d σ =>
      (Equiv.Perm.sign σ : ℤ) • ((A a b * A c d) *
        ((if a = ![i, j, k, l] (σ.symm 0) then (1 : ZMod p) else 0) *
         (if b = ![i, j, k, l] (σ.symm 1) then 1 else 0) *
         (if c = ![i, j, k, l] (σ.symm 2) then 1 else 0) *
         (if d = ![i, j, k, l] (σ.symm 3) then 1 else 0)))
    have hstep1 :
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (A a b * A c d) *
            ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
              ((if a = ![i, j, k, l] (σ.symm 0) then (1 : ZMod p) else 0) *
               (if b = ![i, j, k, l] (σ.symm 1) then 1 else 0) *
               (if c = ![i, j, k, l] (σ.symm 2) then 1 else 0) *
               (if d = ![i, j, k, l] (σ.symm 3) then 1 else 0))) =
        ∑ σ : Equiv.Perm (Fin 4), ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, F a b c d σ := by
      have h0 : ∀ a b c d, (A a b * A c d) *
          ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) •
            ((if a = ![i, j, k, l] (σ.symm 0) then (1 : ZMod p) else 0) *
             (if b = ![i, j, k, l] (σ.symm 1) then 1 else 0) *
             (if c = ![i, j, k, l] (σ.symm 2) then 1 else 0) *
             (if d = ![i, j, k, l] (σ.symm 3) then 1 else 0)) =
          ∑ σ : Equiv.Perm (Fin 4), F a b c d σ := fun a b c d => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp only [F]
        rw [mul_smul_comm]
      simp_rw [h0]
      have s1 : ∀ a b c, (∑ d : Fin n, ∑ σ : Equiv.Perm (Fin 4), F a b c d σ) =
          ∑ σ, ∑ d, F a b c d σ := fun a b c => Finset.sum_comm
      have s2 : ∀ a b, (∑ c : Fin n, ∑ σ : Equiv.Perm (Fin 4), ∑ d, F a b c d σ) =
          ∑ σ, ∑ c, ∑ d, F a b c d σ := fun a b => Finset.sum_comm
      have s3 : ∀ a, (∑ b : Fin n, ∑ σ : Equiv.Perm (Fin 4), ∑ c, ∑ d, F a b c d σ) =
          ∑ σ, ∑ b, ∑ c, ∑ d, F a b c d σ := fun a => Finset.sum_comm
      simp_rw [s1, s2, s3]
      exact Finset.sum_comm
    rw [hstep1]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 4))) _ _ fun σ => ?_
    simp only [F, Equiv.inv_apply, Equiv.Perm.sign_inv, ← Finset.smul_sum]
    congr 1
    simp_rw [← mul_assoc]
    have hcollapse : ∀ (x0 x1 x2 x3 : Fin n),
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          A a b * A c d *
            (if a = x0 then (1 : ZMod p) else 0) *
            (if b = x1 then 1 else 0) *
            (if c = x2 then 1 else 0) *
            (if d = x3 then 1 else 0)) = A x0 x1 * A x2 x3 := by
      intro x0 x1 x2 x3
      rw [Finset.sum_eq_single x0]
      · rw [Finset.sum_eq_single x1]
        · rw [Finset.sum_eq_single x2]
          · rw [Finset.sum_eq_single x3]
            · simp
            · intro d _ hd; simp [hd]
            · intro h; exact absurd (Finset.mem_univ x3) h
          · intro c _ hc; exact Finset.sum_eq_zero fun d _ => by simp [hc]
          · intro h; exact absurd (Finset.mem_univ x2) h
        · intro b _ hb
          exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [hb]
        · intro h; exact absurd (Finset.mem_univ x1) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ x0) h
    exact hcollapse (![i, j, k, l] (σ.symm 0)) (![i, j, k, l] (σ.symm 1))
      (![i, j, k, l] (σ.symm 2)) (![i, j, k, l] (σ.symm 3))
  rw [hswap4] at h4zero
  let B : Fin 4 → Fin 4 → ZMod p := fun r s => A (![i, j, k, l] r) (![i, j, k, l] s)
  have hBanti : ∀ r s, B s r = -B r s := fun r s => liftDet2_antisymm ω (![i, j, k, l] r) (![i, j, k, l] s)
  have hpf := pfaffian_sum4 B hBanti
  rw [hpf] at h4zero
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have h8eq : (8 : ZMod p) = 2 * 2 * 2 := by norm_num
    rw [h8eq]
    exact mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne
  have hres := (mul_eq_zero.mp h4zero).resolve_left h8ne
  simpa [B] using hres

private lemma decomposable_of_sq_zero {ω : EA p n} (hp_odd : Odd p)
    (hω : ω ∈ ExteriorAlgebra.exteriorPower (ZMod p) 2 (V p n)) (hsq : ω ^ 2 = 0)
    (hne : ω ≠ 0) :
    ∃ u v : V p n, ω = ι' p n u * ι' p n v := by
  have hex : ∃ i j : Fin n, liftDet ![i, j] ω ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [ext2_eq_sum hω]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hall a b, zero_smul]
  obtain ⟨i0, j0, hΔ⟩ := hex
  let A := fun r s => liftDet ![r, s] ω
  let u : V p n := fun k => A k j0 * (A i0 j0)⁻¹
  let v : V p n := fun l => A i0 l
  refine ⟨u, v, ?_⟩
  rw [ext2_eq_sum hω, ι_mul_eq_sum u v]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hpl := plucker_of_sq_zero hp_odd hω hsq i0 j0 k l
  have hsym1 : A j0 l = -A l j0 := liftDet2_antisymm ω l j0
  have hsym2 : A j0 k = -A k j0 := liftDet2_antisymm ω k j0
  have hmul_eq : A i0 j0 * A k l = A k j0 * A i0 l - A l j0 * A i0 k := by
    change A i0 j0 * A k l - A i0 k * A j0 l + A i0 l * A j0 k = 0 at hpl
    rw [hsym1, hsym2] at hpl
    linear_combination hpl
  have hΔ' : A i0 j0 ≠ 0 := hΔ
  dsimp only [u, v]
  field_simp [hΔ']
  linear_combination hmul_eq

private lemma ι_mul_ne_zero_iff (u v : V p n) :
    ι' p n u * ι' p n v ≠ 0 ↔ u ≠ 0 ∧ ∀ c : ZMod p, v ≠ c • u := by
  constructor
  · intro hne
    refine ⟨?_, ?_⟩
    · rintro rfl; simp at hne
    · intro c rfl
      rw [map_smul, mul_smul_comm, ι_mul_self, smul_zero] at hne
      exact hne rfl
  · rintro ⟨hu, hv⟩ hzero
    have hex_i : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨i, hui⟩ := hex_i
    let c : ZMod p := v i * (u i)⁻¹
    have hvc : v ≠ c • u := hv c
    have hex_j : ∃ j : Fin n, v j ≠ c * u j := by
      by_contra hall; push Not at hall
      exact hvc (funext fun j => hall j)
    obtain ⟨j, hvj⟩ := hex_j
    have hdet : u i * v j - u j * v i = 0 := by
      have h := congrArg (liftDet ![i, j]) hzero
      rw [liftDet2_mul, map_zero] at h
      exact h
    apply hvj
    dsimp only [c]
    field_simp [hui]
    linear_combination hdet

private lemma fiber_eq_sl2 {u v : V p n} (huv : ι' p n u * ι' p n v ≠ 0) (u' v' : V p n) :
    ι' p n u' * ι' p n v' = ι' p n u * ι' p n v ↔
      ∃ a b c d : ZMod p, a * d - b * c = 1 ∧ u' = a • u + b • v ∧ v' = c • u + d • v := by
  constructor
  · intro heq
    have hex : ∃ i j : Fin n, u i * v j - u j * v i ≠ 0 := by
      by_contra hall; push Not at hall
      apply huv
      rw [ι_mul_eq_sum u v]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hall a b, zero_smul]
    obtain ⟨i, j, hΔ⟩ := hex
    have hspan : ∀ w : V p n, ι' p n w * (ι' p n u * ι' p n v) = 0 →
        ∃ a b : ZMod p, w = a • u + b • v := by
      intro w hw
      let Δ := u i * v j - u j * v i
      let a := (w i * v j - w j * v i) * Δ⁻¹
      let b := (u i * w j - u j * w i) * Δ⁻¹
      refine ⟨a, b, funext fun k => ?_⟩
      have h3 : liftDet ![i, j, k] (ι' p n w * ι' p n u * ι' p n v) = 0 := by
        rw [mul_assoc, hw, map_zero]
      rw [liftDet3_mul, Matrix.det_fin_three] at h3
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h3
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
      apply mul_right_cancel₀ (b := Δ) hΔ
      have hmul : ((w i * v j - w j * v i) * Δ⁻¹ * u k + (u i * w j - u j * w i) * Δ⁻¹ * v k) * Δ =
          (w i * v j - w j * v i) * u k + (u i * w j - u j * w i) * v k := by
        rw [add_mul, mul_right_comm _ _ Δ, mul_assoc _ Δ⁻¹ Δ, inv_mul_cancel₀ hΔ, mul_one,
          mul_right_comm _ _ Δ, mul_assoc _ Δ⁻¹ Δ, inv_mul_cancel₀ hΔ, mul_one]
      rw [hmul]
      dsimp only [Δ]
      linear_combination h3
    have hu' : ∃ a b : ZMod p, u' = a • u + b • v := by
      apply hspan
      rw [← heq, ← mul_assoc, ι_mul_self, zero_mul]
    have hv' : ∃ c d : ZMod p, v' = c • u + d • v := by
      apply hspan
      rw [← heq, ← mul_assoc, ι_mul_comm_neg v' u', neg_mul, mul_assoc, ι_mul_self, mul_zero, neg_zero]
    obtain ⟨a, b, rfl⟩ := hu'
    obtain ⟨c, d, rfl⟩ := hv'
    refine ⟨a, b, c, d, ?_, rfl, rfl⟩
    have hdet := congrArg (liftDet ![i, j]) heq
    rw [liftDet2_mul, liftDet2_mul] at hdet
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdet
    have hfac : ((a * u i + b * v i) * (c * u j + d * v j) -
        (a * u j + b * v j) * (c * u i + d * v i)) - (u i * v j - u j * v i) =
        (a * d - b * c - 1) * (u i * v j - u j * v i) := by ring
    have h0 : (a * d - b * c - 1) * (u i * v j - u j * v i) = 0 := by
      rw [← hfac, hdet, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hΔ)
  · rintro ⟨a, b, c, d, hdet, rfl, rfl⟩
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      ι_mul_self, smul_zero, add_zero, zero_add]
    rw [ι_mul_comm_neg v u, smul_neg, ← neg_smul, ← add_smul]
    have hcoeff : -(c * b) + d * a = 1 := by linear_combination hdet
    rw [hcoeff, one_smul]

private lemma card_zmod_ne_zero (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
  have heq : Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
    ext a; simp
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

private lemma card_sl2 (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
      q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1)).card = p * (p ^ 2 - 1) := by
  let S := Finset.univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
    q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1)
  let S1 := S.filter (fun q => q.1 ≠ 0)
  let S0 := S.filter (fun q => q.1 = 0)
  have hsplit : S.card = S1.card + S0.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext q; simp [S1, S0]; tauto
    · rw [Finset.disjoint_filter]; intro q _ h1 h2; exact h1 h2
  have hS1 : S1.card = (p - 1) * p * p := by
    let T := (Finset.univ.filter (fun a : ZMod p => a ≠ 0)) ×ˢ
      ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)))
    have hbij : S1.card = T.card := by
      refine Finset.card_bij (fun q _ => (q.1, q.2.1, q.2.2.1)) ?_ ?_ ?_
      · intro q hq
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp [T, hq.2]
      · intro q1 hq1 q2 hq2 h
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨ha, hb, hc⟩
        have hd : q1.2.2.2 = q2.2.2.2 := by
          have h1 := hq1.1; have h2 := hq2.1
          rw [ha, hb, hc] at h1
          have hsub : q2.1 * (q1.2.2.2 - q2.2.2.2) = 0 := by linear_combination h1 - h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hq2.2)
        exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
      · intro t ht
        simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨(t.1, t.2.1, t.2.2, (1 + t.2.1 * t.2.2) * t.1⁻¹), ?_, rfl⟩
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ht.1⟩
        field_simp [ht.1]
        ring
    rw [hbij]
    simp only [T, Finset.card_product, Finset.card_univ, ZMod.card, card_zmod_ne_zero]
    ring
  have hS0 : S0.card = (p - 1) * p := by
    let T := (Finset.univ.filter (fun b : ZMod p => b ≠ 0)) ×ˢ (Finset.univ : Finset (ZMod p))
    have hbij : S0.card = T.card := by
      refine Finset.card_bij (fun q _ => (q.2.1, q.2.2.2)) ?_ ?_ ?_
      · intro q hq
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        intro hb
        rw [hq.2, hb, zero_mul, zero_mul, sub_self] at hq
        exact zero_ne_one hq.1
      · intro q1 hq1 q2 hq2 h
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨hb, hd⟩
        have ha : q1.1 = q2.1 := by rw [hq1.2, hq2.2]
        have hbne : q2.2.1 ≠ 0 := by
          intro hb0
          have h1 := hq2.1
          rw [hq2.2, hb0, zero_mul, zero_mul, sub_self] at h1
          exact zero_ne_one h1
        have hc : q1.2.2.1 = q2.2.2.1 := by
          have h1 := hq1.1; have h2 := hq2.1
          rw [hq1.2, hb, zero_mul, zero_sub] at h1
          rw [hq2.2, zero_mul, zero_sub] at h2
          have hsub : q2.2.1 * (q1.2.2.1 - q2.2.2.1) = 0 := by linear_combination -(h1 - h2)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hbne)
        exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
      · intro t ht
        simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨(0, t.1, -t.1⁻¹, t.2), ?_, rfl⟩
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, trivial⟩
        field_simp [ht.1]
        ring
    rw [hbij]
    simp only [T, Finset.card_product, Finset.card_univ, ZMod.card, card_zmod_ne_zero]
  rw [hsplit, hS1, hS0]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
  ring

private lemma card_indep_pairs (p n : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun uv : V p n × V p n => uv.1 ≠ 0 ∧ ∀ c : ZMod p, uv.2 ≠ c • uv.1)).card =
      (p ^ n - 1) * (p ^ n - p) := by
  have heq : (Finset.univ.filter (fun uv : V p n × V p n => uv.1 ≠ 0 ∧ ∀ c : ZMod p, uv.2 ≠ c • uv.1)) =
      (Finset.univ.filter (fun u : V p n => u ≠ 0)).biUnion (fun u =>
        (Finset.univ.filter (fun v : V p n => ∀ c : ZMod p, v ≠ c • u)).map
          ⟨fun v => (u, v), fun _ _ h => congrArg Prod.snd h⟩) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨hu, hv⟩; exact ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨u', hu', v', hv', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨hu', hv'⟩
  rw [heq, Finset.card_biUnion]
  · have hfib : ∀ u ∈ Finset.univ.filter (fun u : V p n => u ≠ 0),
        ((Finset.univ.filter (fun v : V p n => ∀ c : ZMod p, v ≠ c • u)).map
          ⟨fun v => (u, v), fun _ _ h => congrArg Prod.snd h⟩).card = p ^ n - p := by
      intro u hu
      rw [Finset.card_map]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (V p n))) (p := fun v => ∃ c : ZMod p, v = c • u)
      have hline : (Finset.univ.filter (fun v : V p n => ∃ c : ZMod p, v = c • u)).card = p := by
        have himg : Finset.univ.filter (fun v : V p n => ∃ c : ZMod p, v = c • u) =
            Finset.univ.image (fun c : ZMod p => c • u) := by
          ext v; simp [eq_comm]
        rw [himg, Finset.card_image_of_injective]
        · simp [ZMod.card]
        · intro c1 c2 hc
          dsimp only at hc
          have hsub : (c1 - c2) • u = 0 := by rw [sub_smul, hc, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu)
      have hcardV : (Finset.univ : Finset (V p n)).card = p ^ n := by
        simp [Fintype.card_pi, ZMod.card]
      have hnot : (Finset.univ.filter (fun v : V p n => ¬ ∃ c : ZMod p, v = c • u)) =
          Finset.univ.filter (fun v : V p n => ∀ c : ZMod p, v ≠ c • u) := by
        ext v; simp
      rw [hline, hcardV, hnot] at hcomp
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hne0 : (Finset.univ.filter (fun u : V p n => u ≠ 0)).card = p ^ n - 1 := by
      have heq0 : Finset.univ.filter (fun u : V p n => u ≠ 0) = Finset.univ.erase (0 : V p n) := by
        ext u; simp
      rw [heq0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
      simp [ZMod.card]
    rw [hne0]
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h2⟩ := hx2
    exact hne (congrArg Prod.fst h2).symm

private lemma squareZeroCount_two (p n : ℕ) [Fact p.Prime] (hp_odd : Odd p) (hn : 1 ≤ n) :
    (squareZeroCount p n 2 : ℚ) * ((p : ℚ) ^ 2 - 1) =
      ((p : ℚ) ^ 2 - 1) + ((p : ℚ) ^ n - 1) * ((p : ℚ) ^ (n - 1) - 1) := by
  classical
  let Dom := Finset.univ.filter (fun uv : V p n × V p n => uv.1 ≠ 0 ∧ ∀ c : ZMod p, uv.2 ≠ c • uv.1)
  let Img := Dom.image (fun uv => ι' p n uv.1 * ι' p n uv.2)
  have hS_eq : ({a : EA p n | a ∈ ExteriorAlgebra.exteriorPower (ZMod p) 2 (V p n) ∧ a ^ 2 = 0}) =
      (insert (0 : EA p n) Img : Finset (EA p n)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Img,
      Finset.mem_image, Dom, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hω2, hsq⟩
      by_cases h0 : ω = 0
      · exact Or.inl h0
      · right
        obtain ⟨u, v, rfl⟩ := decomposable_of_sq_zero hp_odd hω2 hsq h0
        exact ⟨(u, v), (ι_mul_ne_zero_iff u v).mp h0, rfl⟩
    · rintro (rfl | ⟨⟨u, v⟩, _, rfl⟩)
      · exact ⟨Submodule.zero_mem _, by simp⟩
      · exact ⟨mul_mem_pow2 u v, sq_ι_mul u v⟩
  have h0_notin : (0 : EA p n) ∉ Img := by
    simp only [Img, Finset.mem_image, Dom, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨⟨u, v⟩, hne, h0⟩
    exact ((ι_mul_ne_zero_iff u v).mpr hne) h0
  have hcount : squareZeroCount p n 2 = Img.card + 1 := by
    unfold squareZeroCount
    rw [hS_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem h0_notin]
  have hfib_card : ∀ ω ∈ Img,
      (Dom.filter (fun uv => ι' p n uv.1 * ι' p n uv.2 = ω)).card = p * (p ^ 2 - 1) := by
    intro ω hω
    simp only [Img, Finset.mem_image] at hω
    obtain ⟨⟨u, v⟩, huv_dom, rfl⟩ := hω
    have huv : ι' p n u * ι' p n v ≠ 0 := (ι_mul_ne_zero_iff u v).mpr (Finset.mem_filter.mp huv_dom).2
    have hSL := card_sl2 p
    rw [← hSL]
    let SL := Finset.univ.filter (fun q : ZMod p × ZMod p × ZMod p × ZMod p =>
      q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1)
    symm
    refine Finset.card_bij (fun q _ => (q.1 • u + q.2.1 • v, q.2.2.1 • u + q.2.2.2 • v)) ?_ ?_ ?_
    · intro q hq
      have hdet : q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 := (Finset.mem_filter.mp hq).2
      have heq : ι' p n (q.1 • u + q.2.1 • v) * ι' p n (q.2.2.1 • u + q.2.2.2 • v) =
          ι' p n u * ι' p n v := (fiber_eq_sl2 huv _ _).mpr ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, hdet, rfl, rfl⟩
      simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(ι_mul_ne_zero_iff _ _).mp (by rwa [heq]), heq⟩
    · intro q1 _ q2 _ h
      have h1 : q1.1 • u + q1.2.1 • v = q2.1 • u + q2.2.1 • v := congrArg Prod.fst h
      have h2 : q1.2.2.1 • u + q1.2.2.2 • v = q2.2.2.1 • u + q2.2.2.2 • v := congrArg Prod.snd h
      have hindep : ∀ x y : ZMod p, x • u + y • v = 0 → x = 0 ∧ y = 0 := by
        intro x y hxy
        have ⟨hu0, hv0⟩ := (ι_mul_ne_zero_iff u v).mp huv
        by_cases hy : y = 0
        · subst hy
          simp only [zero_smul, add_zero] at hxy
          exact ⟨(smul_eq_zero.mp hxy).resolve_right hu0, rfl⟩
        · exfalso
          have hv_eq : v = (-(y⁻¹ * x)) • u := by
            have h1' : y • v = (-x) • u := by
              rw [neg_smul]
              exact eq_neg_of_add_eq_zero_right hxy
            have h2' := congrArg (fun z => y⁻¹ • z) h1'
            simpa [smul_smul, inv_mul_cancel₀ hy, neg_mul] using h2'
          exact hv0 (-(y⁻¹ * x)) hv_eq
      have hd1 := hindep (q1.1 - q2.1) (q1.2.1 - q2.2.1) (by
        rw [sub_smul, sub_smul]
        calc q1.1 • u - q2.1 • u + (q1.2.1 • v - q2.2.1 • v)
            = (q1.1 • u + q1.2.1 • v) - (q2.1 • u + q2.2.1 • v) := by abel
          _ = 0 := sub_eq_zero.mpr h1)
      have hd2 := hindep (q1.2.2.1 - q2.2.2.1) (q1.2.2.2 - q2.2.2.2) (by
        rw [sub_smul, sub_smul]
        calc q1.2.2.1 • u - q2.2.2.1 • u + (q1.2.2.2 • v - q2.2.2.2 • v)
            = (q1.2.2.1 • u + q1.2.2.2 • v) - (q2.2.2.1 • u + q2.2.2.2 • v) := by abel
          _ = 0 := sub_eq_zero.mpr h2)
      exact Prod.ext (sub_eq_zero.mp hd1.1) (Prod.ext (sub_eq_zero.mp hd1.2)
        (Prod.ext (sub_eq_zero.mp hd2.1) (sub_eq_zero.mp hd2.2)))
    · intro uv huv'
      have heq : ι' p n uv.1 * ι' p n uv.2 = ι' p n u * ι' p n v := (Finset.mem_filter.mp huv').2
      obtain ⟨a, b, c, d, hdet, hu', hv'⟩ := (fiber_eq_sl2 huv uv.1 uv.2).mp heq
      refine ⟨(a, b, c, d), ?_, Prod.ext hu'.symm hv'.symm⟩
      simp [hdet]
  have hDom_card : Dom.card = Img.card * (p * (p ^ 2 - 1)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun uv => ι' p n uv.1 * ι' p n uv.2) (t := Img)
      (fun uv huv => Finset.mem_image_of_mem _ huv)]
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
  have hDom_val : Dom.card = (p ^ n - 1) * (p ^ n - p) := card_indep_pairs p n
  rw [hDom_val] at hDom_card
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_ge1 : 1 ≤ p := hp_pos
  have hpn_ge_p : p ≤ p ^ n := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp_pos hn
  have hpn_ge_1 : 1 ≤ p ^ n := le_trans hp_ge1 hpn_ge_p
  have hp2_ge_1 : 1 ≤ p ^ 2 := by nlinarith
  have hcast : ((Img.card : ℚ) * ((p : ℚ) * ((p : ℚ) ^ 2 - 1))) =
      ((p : ℚ) ^ n - 1) * ((p : ℚ) ^ n - (p : ℚ)) := by
    have h := congrArg (fun m : ℕ => (m : ℚ)) hDom_card
    push_cast [hp2_ge_1, hpn_ge_1, hpn_ge_p] at h
    exact h.symm
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp_pos)
  have hpow : (p : ℚ) ^ n = (p : ℚ) * (p : ℚ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hcount]
  push_cast
  have himg : (Img.card : ℚ) * ((p : ℚ) ^ 2 - 1) =
      ((p : ℚ) ^ n - 1) * ((p : ℚ) ^ (n - 1) - 1) := by
    apply mul_left_cancel₀ hpq
    calc (p : ℚ) * ((Img.card : ℚ) * ((p : ℚ) ^ 2 - 1))
        = (Img.card : ℚ) * ((p : ℚ) * ((p : ℚ) ^ 2 - 1)) := by ring
      _ = ((p : ℚ) ^ n - 1) * ((p : ℚ) ^ n - (p : ℚ)) := hcast
      _ = (p : ℚ) * (((p : ℚ) ^ n - 1) * ((p : ℚ) ^ (n - 1) - 1)) := by rw [hpow]; ring
  linarith

end Exterior2

end MO218830

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218830.main) := by
  intro hmain
  obtain ⟨k, a, e, _, hform⟩ := hmain 2
  let r : ℕ := k + 2
  let n : ℕ := 2 * r
  let Q : Polynomial ℚ :=
    (∑ j ∈ Finset.range r, (Polynomial.X : Polynomial ℚ) ^ (2 * r - 1 + 2 * j)) -
    (∑ j ∈ Finset.range (r - 1), (Polynomial.X : Polynomial ℚ) ^ (2 * (j + 1)))
  have hQ_eval : ∀ p : ℕ, p.Prime → Odd p → Q.eval (p : ℚ) = (squareZeroCount p n 2 : ℚ) := by
    intro p hp hp_odd
    have : Fact p.Prime := ⟨hp⟩
    have hsq := MO218830.squareZeroCount_two p n hp_odd (by omega)
    have hp2_ne : (p : ℚ) ^ 2 - 1 ≠ 0 := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
      nlinarith
    apply mul_right_cancel₀ hp2_ne
    rw [hsq]
    have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, (p : ℚ) ^ (2 * j)) * ((p : ℚ) ^ 2 - 1) =
        (p : ℚ) ^ (2 * m) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        have : (p : ℚ) ^ (2 * (m + 1)) = (p : ℚ) ^ (2 * m) * (p : ℚ) ^ 2 := by ring
        rw [this]; ring
    have hsum1 : (∑ j ∈ Finset.range r, (p : ℚ) ^ (2 * r - 1 + 2 * j)) =
        (p : ℚ) ^ (2 * r - 1) * ∑ j ∈ Finset.range r, (p : ℚ) ^ (2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => pow_add (p : ℚ) (2 * r - 1) (2 * j)
    have hsum2 : (∑ j ∈ Finset.range (r - 1), (p : ℚ) ^ (2 * (j + 1))) =
        (∑ j ∈ Finset.range r, (p : ℚ) ^ (2 * j)) - 1 := by
      have hr : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hr, Finset.sum_range_succ']
      simp only [mul_zero, pow_zero, add_sub_cancel_right]
    have hQe : Q.eval (p : ℚ) =
        (∑ j ∈ Finset.range r, (p : ℚ) ^ (2 * r - 1 + 2 * j)) -
        (∑ j ∈ Finset.range (r - 1), (p : ℚ) ^ (2 * (j + 1))) := by
      simp [Q, Polynomial.eval_finsetSum]
    rw [hQe, hsum1, hsum2, sub_mul, mul_assoc, hgeom r, sub_mul, hgeom r, one_mul]
    simp only [n]
    ring
  let M : ℕ := (Finset.univ : Finset (Fin k)).sup (fun i => (-e i (n : ℤ)).toNat)
  let R : Polynomial ℚ :=
    ∑ i : Fin k, Polynomial.C (a i) * Polynomial.X ^ (e i (n : ℤ) + (M : ℤ)).toNat
  have hpoly_eq : Polynomial.X ^ M * Q = R := by
    by_contra hne
    have hsub_ne : Polynomial.X ^ M * Q - R ≠ 0 := sub_ne_zero.mpr hne
    let bound : ℕ := (Polynomial.X ^ M * Q - R).roots.toFinset.sup (fun q : ℚ => q.num.natAbs) + 3
    obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes bound
    have hp_odd : Odd p := by
      have hp_gt2 : 2 < p := by omega
      exact hp.odd_of_ne_two (by omega)
    have heval : (Polynomial.X ^ M * Q - R).eval (p : ℚ) = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        hQ_eval p hp hp_odd, hform p n hp hp_odd]
      have hReval : R.eval (p : ℚ) =
          (p : ℚ) ^ M * ∑ i : Fin k, a i * (p : ℚ) ^ (e i (n : ℤ)) := by
        simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hMge : -e i (n : ℤ) ≤ (M : ℤ) := by
          have h1 : (-e i (n : ℤ)).toNat ≤ M :=
            Finset.le_sup (f := fun i => (-e i (n : ℤ)).toNat) (Finset.mem_univ i)
          omega
        have hnn : 0 ≤ e i (n : ℤ) + (M : ℤ) := by omega
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hpow_eq : (p : ℚ) ^ (e i (n : ℤ) + (M : ℤ)).toNat =
            (p : ℚ) ^ (e i (n : ℤ)) * (p : ℚ) ^ M := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_add₀ hpq, zpow_natCast]
        rw [hpow_eq]
        ring
      rw [hReval, sub_self]
    have hmem : (p : ℚ) ∈ (Polynomial.X ^ M * Q - R).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne]
      exact heval
    have hle : ((p : ℚ).num.natAbs) ≤
        (Polynomial.X ^ M * Q - R).roots.toFinset.sup (fun q : ℚ => q.num.natAbs) :=
      Finset.le_sup (f := fun q : ℚ => q.num.natAbs) hmem
    have hp_num : (p : ℚ).num.natAbs = p := by simp
    rw [hp_num] at hle
    omega
  have hQ_supp : r ≤ (Polynomial.X ^ M * Q).support.card := by
    let idx : ℕ → ℕ := fun j => (2 * r - 1 + 2 * j) + M
    have hinj : Set.InjOn idx (Finset.range r : Set ℕ) := by
      intro j1 _ j2 _ h
      dsimp only [idx] at h
      omega
    have hsub : (Finset.range r).image idx ⊆ (Polynomial.X ^ M * Q).support := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      rw [Finset.mem_range] at hj
      dsimp only [idx]
      rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul]
      simp only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
      have h1 : (∑ i ∈ Finset.range r, if 2 * r - 1 + 2 * j = 2 * r - 1 + 2 * i then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hj) h
      have h2 : (∑ i ∈ Finset.range (r - 1), if 2 * r - 1 + 2 * j = 2 * (i + 1) then (1 : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [show 2 * r - 1 + 2 * j ≠ 2 * (i + 1) by omega]
      rw [h1, h2, sub_zero]
      exact one_ne_zero
    have hcard : ((Finset.range r).image idx).card = r := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hR_supp : R.support.card ≤ k := by
    have hsub : R.support ⊆ Finset.univ.image (fun i : Fin k => (e i (n : ℤ) + (M : ℤ)).toNat) := by
      intro d hd
      rw [Polynomial.mem_support_iff] at hd
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hd
      by_contra hnot
      apply hd
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : d ≠ (e i (n : ℤ) + (M : ℤ)).toNat := by
        intro heq
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
      simp [hne]
    calc R.support.card
        ≤ (Finset.univ.image (fun i : Fin k => (e i (n : ℤ) + (M : ℤ)).toNat)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
  rw [hpoly_eq] at hQ_supp
  omega
