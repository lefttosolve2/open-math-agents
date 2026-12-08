import OMAReductions.R_mo_468145_R2

-- Step mo-468145.R2.H1: hypothesis H1 of reduction mo-468145.R2
-- Credit: @markgoho

namespace OMA_mo_468145_R2_H1

open scoped BigOperators
open Classical

abbrev V (K : Type) := Matrix (Fin 3) (Fin 3) K

section Basic

variable {K : Type} [Field K]

def comm (A B : V K) : V K := A * B - B * A

def maninSub (A B : V K) : Submodule K (V K × V K) where
  carrier := {Y : V K × V K | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧
    A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨c1, d1⟩ ⟨c2, d2⟩ ⟨h1a, h1b, h1c⟩ ⟨h2a, h2b, h2c⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, mul_add, add_mul, h1a, h2a]
    · simp only [Prod.snd_add, mul_add, add_mul, h1b, h2b]
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul]
      calc A * d1 + A * d2 - (d1 * A + d2 * A)
        _ = (A * d1 - d1 * A) + (A * d2 - d2 * A) := by abel
        _ = (c1 * B - B * c1) + (c2 * B - B * c2) := by rw [h1c, h2c]
        _ = c1 * B + c2 * B - (B * c1 + B * c2) := by abel
  smul_mem' := by
    rintro r ⟨c, d⟩ ⟨ha, hb, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.smul_fst, mul_smul_comm, smul_mul_assoc, ha]
    · simp only [Prod.smul_snd, mul_smul_comm, smul_mul_assoc, hb]
    · simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc, ← smul_sub, hc]

lemma span_eq_maninSub (A B : V K) :
    Submodule.span K {Y : V K × V K | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧
      A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1} = maninSub A B :=
  Submodule.span_eq (maninSub A B)

noncomputable def mdim (A B : V K) : ℕ :=
  Module.finrank K (maninSub A B)

lemma mdim_eq_target (A B : V K) :
    Module.finrank K (Submodule.span K {Y : V K × V K | A * Y.1 = Y.1 * A ∧ B * Y.2 = Y.2 * B ∧
      A * Y.2 - Y.2 * A = Y.1 * B - B * Y.1}) = mdim A B := by
  rw [span_eq_maninSub]; rfl

/-! ### Universal invariances of `mdim` -/

lemma mdim_comm (A B : V K) : mdim A B = mdim B A := by
  unfold mdim
  refine LinearEquiv.finrank_eq ?_
  refine LinearEquiv.ofLinear
    { toFun := fun ⟨⟨c, d⟩, h⟩ => ⟨⟨d, c⟩, h.2.1, h.1, by
        have h3 := h.2.2
        calc B * c - c * B = -(c * B - B * c) := by abel
          _ = -(A * d - d * A) := by rw [← h3]
          _ = d * A - A * d := by abel⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun ⟨⟨c, d⟩, h⟩ => ⟨⟨d, c⟩, h.2.1, h.1, by
        have h3 := h.2.2
        calc A * c - c * A = -(c * A - A * c) := by abel
          _ = -(B * d - d * B) := by rw [← h3]
          _ = d * B - B * d := by abel⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by ext x <;> rfl) (by ext x <;> rfl)

lemma mdim_shift (A B : V K) (a b : K) :
    mdim (A + a • (1 : V K)) (B + b • (1 : V K)) = mdim A B := by
  unfold mdim
  have heq : maninSub (A + a • (1 : V K)) (B + b • (1 : V K)) = maninSub A B := by
    ext ⟨c, d⟩
    simp only [maninSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · exact add_right_cancel h1
      · exact add_right_cancel h2
      · have : (A * d + a • d) - (d * A + a • d) = A * d - d * A := by abel
        have : (c * B + b • c) - (B * c + b • c) = c * B - B * c := by abel
        rw [‹(A * d + a • d) - (d * A + a • d) = A * d - d * A›,
            ‹(c * B + b • c) - (B * c + b • c) = c * B - B * c›] at h3
        exact h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [h1], by rw [h2], ?_⟩
      calc (A * d + a • d) - (d * A + a • d) = A * d - d * A := by abel
        _ = c * B - B * c := h3
        _ = (c * B + b • c) - (B * c + b • c) := by abel
  rw [heq]

lemma mdim_conj (g : (V K)ˣ) (A B : V K) :
    mdim ((g : V K) * A * ((g⁻¹ : (V K)ˣ) : V K)) ((g : V K) * B * ((g⁻¹ : (V K)ˣ) : V K)) = mdim A B := by
  unfold mdim
  have hg1 : (g : V K) * ((g⁻¹ : (V K)ˣ) : V K) = 1 := g.mul_inv
  have hg2 : ((g⁻¹ : (V K)ˣ) : V K) * (g : V K) = 1 := g.inv_mul
  have hmul : ∀ X Y : V K,
      ((g : V K) * X * ((g⁻¹ : (V K)ˣ) : V K)) * ((g : V K) * Y * ((g⁻¹ : (V K)ˣ) : V K)) =
      (g : V K) * (X * Y) * ((g⁻¹ : (V K)ˣ) : V K) := by
    intro X Y
    calc (g : V K) * X * ↑g⁻¹ * ((g : V K) * Y * ↑g⁻¹)
      _ = (g : V K) * X * ((↑g⁻¹ * (g : V K)) * (Y * ↑g⁻¹)) := by simp only [mul_assoc]
      _ = (g : V K) * (X * Y) * ↑g⁻¹ := by rw [hg2, one_mul]; simp only [mul_assoc]
  have hinv1 : ∀ X : V K,
      ((g⁻¹ : (V K)ˣ) : V K) * ((g : V K) * X * ((g⁻¹ : (V K)ˣ) : V K)) * (g : V K) = X := by
    intro X
    calc ↑g⁻¹ * ((g : V K) * X * ↑g⁻¹) * (g : V K)
      _ = (↑g⁻¹ * (g : V K)) * X * (↑g⁻¹ * (g : V K)) := by simp only [mul_assoc]
      _ = X := by rw [hg2, one_mul, mul_one]
  have hinv2 : ∀ X : V K,
      (g : V K) * (((g⁻¹ : (V K)ˣ) : V K) * X * (g : V K)) * ((g⁻¹ : (V K)ˣ) : V K) = X := by
    intro X
    calc (g : V K) * (↑g⁻¹ * X * (g : V K)) * ↑g⁻¹
      _ = ((g : V K) * ↑g⁻¹) * X * ((g : V K) * ↑g⁻¹) := by simp only [mul_assoc]
      _ = X := by rw [hg1, one_mul, mul_one]
  have hconj_l : ∀ X Y : V K,
      ↑g⁻¹ * (((g : V K) * X * ↑g⁻¹) * Y) * (g : V K) = X * (↑g⁻¹ * Y * (g : V K)) := by
    intro X Y
    calc ↑g⁻¹ * (((g : V K) * X * ↑g⁻¹) * Y) * (g : V K)
      _ = (↑g⁻¹ * (g : V K)) * (X * (↑g⁻¹ * Y * (g : V K))) := by simp only [mul_assoc]
      _ = X * (↑g⁻¹ * Y * (g : V K)) := by rw [hg2, one_mul]
  have hconj_r : ∀ X Y : V K,
      ↑g⁻¹ * (Y * ((g : V K) * X * ↑g⁻¹)) * (g : V K) = (↑g⁻¹ * Y * (g : V K)) * X := by
    intro X Y
    calc ↑g⁻¹ * (Y * ((g : V K) * X * ↑g⁻¹)) * (g : V K)
      _ = (↑g⁻¹ * Y * (g : V K)) * X * (↑g⁻¹ * (g : V K)) := by simp only [mul_assoc]
      _ = (↑g⁻¹ * Y * (g : V K)) * X := by rw [hg2, mul_one]
  let e : maninSub ((g : V K) * A * ((g⁻¹ : (V K)ˣ) : V K))
      ((g : V K) * B * ((g⁻¹ : (V K)ˣ) : V K)) ≃ₗ[K] maninSub A B :=
    { toFun := fun x =>
        ⟨(↑g⁻¹ * x.1.1 * (g : V K), ↑g⁻¹ * x.1.2 * (g : V K)), by
          rcases x.2 with ⟨h1, h2, h3⟩
          have ha : A * (↑g⁻¹ * x.1.1 * (g : V K)) = (↑g⁻¹ * x.1.1 * (g : V K)) * A := by
            rw [← hconj_l A x.1.1, h1, hconj_r A x.1.1]
          have hb : B * (↑g⁻¹ * x.1.2 * (g : V K)) = (↑g⁻¹ * x.1.2 * (g : V K)) * B := by
            rw [← hconj_l B x.1.2, h2, hconj_r B x.1.2]
          have hc : A * (↑g⁻¹ * x.1.2 * (g : V K)) - (↑g⁻¹ * x.1.2 * (g : V K)) * A =
              (↑g⁻¹ * x.1.1 * (g : V K)) * B - B * (↑g⁻¹ * x.1.1 * (g : V K)) := by
            rw [← hconj_l A x.1.2, ← hconj_r A x.1.2, ← hconj_r B x.1.1, ← hconj_l B x.1.1]
            calc ↑g⁻¹ * (((g : V K) * A * ↑g⁻¹) * x.1.2) * (g : V K) -
                  ↑g⁻¹ * (x.1.2 * ((g : V K) * A * ↑g⁻¹)) * (g : V K)
              _ = ↑g⁻¹ * (((g : V K) * A * ↑g⁻¹) * x.1.2 - x.1.2 * ((g : V K) * A * ↑g⁻¹)) * (g : V K) := by
                  rw [mul_sub, sub_mul]
              _ = ↑g⁻¹ * (x.1.1 * ((g : V K) * B * ↑g⁻¹) - ((g : V K) * B * ↑g⁻¹) * x.1.1) * (g : V K) := by
                  rw [h3]
              _ = ↑g⁻¹ * (x.1.1 * ((g : V K) * B * ↑g⁻¹)) * (g : V K) -
                  ↑g⁻¹ * (((g : V K) * B * ↑g⁻¹) * x.1.1) * (g : V K) := by
                  rw [mul_sub, sub_mul]
          exact ⟨ha, hb, hc⟩⟩
      invFun := fun x =>
        ⟨((g : V K) * x.1.1 * ↑g⁻¹, (g : V K) * x.1.2 * ↑g⁻¹), by
          rcases x.2 with ⟨h1, h2, h3⟩
          refine ⟨by rw [hmul, hmul, h1], by rw [hmul, hmul, h2], ?_⟩
          rw [hmul, hmul, hmul, hmul]
          calc (g : V K) * (A * x.1.2) * ↑g⁻¹ - (g : V K) * (x.1.2 * A) * ↑g⁻¹
            _ = (g : V K) * (A * x.1.2 - x.1.2 * A) * ↑g⁻¹ := by rw [mul_sub, sub_mul]
            _ = (g : V K) * (x.1.1 * B - B * x.1.1) * ↑g⁻¹ := by rw [h3]
            _ = (g : V K) * (x.1.1 * B) * ↑g⁻¹ - (g : V K) * (B * x.1.1) * ↑g⁻¹ := by rw [mul_sub, sub_mul]⟩
      map_add' := fun x y => by
        refine Subtype.ext (Prod.ext ?_ ?_) <;> (dsimp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; rw [mul_add, add_mul])
      map_smul' := fun r x => by
        refine Subtype.ext (Prod.ext ?_ ?_) <;> (dsimp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; rw [mul_smul_comm, smul_mul_assoc])
      left_inv := fun x => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact hinv2 x.1.1
        · exact hinv2 x.1.2
      right_inv := fun x => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact hinv1 x.1.1
        · exact hinv1 x.1.2 }
  exact e.finrank_eq

lemma mdim_shear (A B : V K) (β : K) :
    mdim A (B - β • A) = mdim A B := by
  unfold mdim
  refine LinearEquiv.finrank_eq
    { toFun := fun x =>
        ⟨(x.1.1, x.1.2 + β • x.1.1), by
          rcases x.2 with ⟨h1, h2, h3⟩
          refine ⟨h1, ?_, ?_⟩
          · have h2' : B * x.1.2 - β • (A * x.1.2) = x.1.2 * B - β • (x.1.2 * A) := by
              simpa [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm] using h2
            have h3' : A * x.1.2 - x.1.2 * A = x.1.1 * B - B * x.1.1 := by
              have : x.1.1 * (B - β • A) - (B - β • A) * x.1.1 = x.1.1 * B - B * x.1.1 := by
                simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1]; abel
              rw [this] at h3; exact h3
            have hdiff : B * (x.1.2 + β • x.1.1) - (x.1.2 + β • x.1.1) * B =
                (B * x.1.2 - β • (A * x.1.2)) - (x.1.2 * B - β • (x.1.2 * A)) +
                β • ((A * x.1.2 - x.1.2 * A) - (x.1.1 * B - B * x.1.1)) := by
              simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
            rw [h2', h3', sub_self, sub_self, smul_zero, add_zero] at hdiff
            exact sub_eq_zero.mp hdiff
          · have h3' : A * x.1.2 - x.1.2 * A = x.1.1 * B - B * x.1.1 := by
              have : x.1.1 * (B - β • A) - (B - β • A) * x.1.1 = x.1.1 * B - B * x.1.1 := by
                simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1]; abel
              rw [this] at h3; exact h3
            calc A * (x.1.2 + β • x.1.1) - (x.1.2 + β • x.1.1) * A
              _ = (A * x.1.2 - x.1.2 * A) + β • (A * x.1.1 - x.1.1 * A) := by
                  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
              _ = x.1.1 * B - B * x.1.1 := by rw [h3', h1, sub_self, smul_zero, add_zero]⟩
      invFun := fun x =>
        ⟨(x.1.1, x.1.2 - β • x.1.1), by
          rcases x.2 with ⟨h1, h2, h3⟩
          refine ⟨h1, ?_, ?_⟩
          · have hdiff : (B - β • A) * (x.1.2 - β • x.1.1) - (x.1.2 - β • x.1.1) * (B - β • A) =
                (B * x.1.2 - x.1.2 * B) + β • ((x.1.1 * B - B * x.1.1) - (A * x.1.2 - x.1.2 * A)) +
                (β * β) • (A * x.1.1 - x.1.1 * A) := by
              simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_smul]; abel
            rw [h2, h3, h1, sub_self, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero] at hdiff
            exact sub_eq_zero.mp hdiff
          · calc A * (x.1.2 - β • x.1.1) - (x.1.2 - β • x.1.1) * A
              _ = (A * x.1.2 - x.1.2 * A) - β • (A * x.1.1 - x.1.1 * A) := by
                  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
              _ = x.1.1 * B - B * x.1.1 := by rw [h3, h1, sub_self, smul_zero, sub_zero]
              _ = x.1.1 * (B - β • A) - (B - β • A) * x.1.1 := by
                  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1]; abel⟩
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (by dsimp; rw [smul_add]; abel))
      map_smul' := fun r x => Subtype.ext (Prod.ext rfl (by dsimp; rw [smul_add, smul_comm]))
      left_inv := fun x => Subtype.ext (Prod.ext rfl (by dsimp; abel))
      right_inv := fun x => Subtype.ext (Prod.ext rfl (by dsimp; abel)) }

lemma mdim_scale_left (A B : V K) {α : K} (hα : α ≠ 0) :
    mdim (α • A) B = mdim A B := by
  unfold mdim
  refine LinearEquiv.finrank_eq
    { toFun := fun x =>
        ⟨(x.1.1, α • x.1.2), by
          rcases x.2 with ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · simp only [smul_mul_assoc, mul_smul_comm] at h1
            exact smul_right_injective (V K) hα h1
          · simp only [mul_smul_comm, smul_mul_assoc, h2]
          · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
            simpa only [smul_mul_assoc, mul_smul_comm, ← smul_sub] using h3⟩
      invFun := fun x =>
        ⟨(x.1.1, α⁻¹ • x.1.2), by
          rcases x.2 with ⟨h1, h2, h3⟩
          refine ⟨by simp only [smul_mul_assoc, mul_smul_comm, h1],
                  by simp only [mul_smul_comm, smul_mul_assoc, h2], ?_⟩
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hα,
            inv_mul_cancel₀ hα, one_smul]
          exact h3⟩
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (by dsimp; rw [smul_add]))
      map_smul' := fun r x => Subtype.ext (Prod.ext rfl (by dsimp; rw [smul_comm]))
      left_inv := fun x => Subtype.ext (Prod.ext rfl (by dsimp; rw [smul_smul, inv_mul_cancel₀ hα, one_smul]))
      right_inv := fun x => Subtype.ext (Prod.ext rfl (by dsimp; rw [smul_smul, mul_inv_cancel₀ hα, one_smul])) }

/-! ### Centralizer and 3-type classification of `M_3(K)` -/

def centSub (A : V K) : Submodule K (V K) where
  carrier := {C : V K | A * C = C * A}
  zero_mem' := by simp
  add_mem' := fun {a b} h1 h2 => by
    change A * (a + b) = (a + b) * A
    change A * a = a * A at h1
    change A * b = b * A at h2
    rw [mul_add, add_mul, h1, h2]
  smul_mem' := fun r {a} h => by
    change A * (r • a) = (r • a) * A
    change A * a = a * A at h
    rw [mul_smul_comm, smul_mul_assoc, h]

lemma mdim_zero_left (B : V K) : mdim (0 : V K) B = 2 * Module.finrank K (centSub B) := by
  unfold mdim
  have heq : LinearEquiv (RingHom.id K) (maninSub (0 : V K) B) (centSub B × centSub B) :=
    { toFun := fun x =>
        (⟨x.1.1, by
          change B * x.1.1 = x.1.1 * B
          have h0 : (0 : V K) = x.1.1 * B - B * x.1.1 := by simpa using x.2.2.2
          exact (sub_eq_zero.mp h0.symm).symm⟩,
         ⟨x.1.2, x.2.2.1⟩)
      invFun := fun y =>
        ⟨(y.1.1, y.2.1), by simp, y.2.2, by
          change (0 : V K) * y.2.1 - y.2.1 * 0 = y.1.1 * B - B * y.1.1
          have hc : B * y.1.1 = y.1.1 * B := y.1.2
          simp [hc]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [heq.finrank_eq, Module.finrank_prod, two_mul]

def outer (u v : Fin 3 → K) : V K :=
  Matrix.of fun i j => u i * v j

lemma outer_mul_vec (u v w : Fin 3 → K) :
    (outer u v).mulVec w = (dotProduct v w) • u := by
  ext i
  simp [outer, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma outer_mul_outer (u1 v1 u2 v2 : Fin 3 → K) :
    outer u1 v1 * outer u2 v2 = (dotProduct v1 u2) • outer u1 v2 := by
  ext i j
  simp [outer, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
  ring

lemma outer_ne_zero {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    outer u v ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  have hij : outer u v i j = 0 := by rw [h]; rfl
  simp [outer] at hij
  rcases hij with h1 | h2
  · exact hi h1
  · exact hj h2

def IsScalar (A : V K) : Prop :=
  ∃ a : K, A = a • (1 : V K)

def IsRank1 (P : V K) : Prop :=
  ∃ u v : Fin 3 → K, u ≠ 0 ∧ v ≠ 0 ∧ P = outer u v

def IsDeg2 (A : V K) : Prop :=
  ∃ a : K, IsRank1 (A - a • (1 : V K))

def IsRegular (A : V K) : Prop :=
  ∀ a b c : K, a • (1 : V K) + b • A + c • A ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0

lemma isRank1_not_scalar {P : V K} (hP : IsRank1 P) : ¬ IsScalar P := by
  rcases hP with ⟨u, v, hu, hv, rfl⟩
  rintro ⟨a, ha⟩
  have h1 : a = 0 := by
    by_contra ha0
    -- outer u v has rank 1, cannot equal a • 1 (det != 0)
    have hdet : (outer u v).det = 0 := by
      simp [outer, Matrix.det_fin_three]; ring
    have hdet2 : (a • (1 : V K)).det = a ^ 3 := by
      simp [Matrix.det_smul]
    rw [ha] at hdet
    rw [hdet2] at hdet
    exact pow_ne_zero 3 ha0 hdet
  subst h1
  simp at ha
  exact outer_ne_zero hu hv ha

lemma isScalar_not_deg2 {A : V K} (hA : IsScalar A) : ¬ IsDeg2 A := by
  rcases hA with ⟨a, rfl⟩
  rintro ⟨b, hP⟩
  apply isRank1_not_scalar hP
  refine ⟨a - b, ?_⟩
  rw [sub_smul]

lemma isDeg2_not_regular {A : V K} (hA : IsDeg2 A) : ¬ IsRegular A := by
  rcases hA with ⟨a, u, v, hu, hv, hP⟩
  intro hreg
  set t := dotProduct v u
  have hsq : (A - a • (1 : V K)) ^ 2 = t • (A - a • (1 : V K)) := by
    rw [sq, hP, outer_mul_outer]
  have hrel : (a ^ 2 + t * a) • (1 : V K) + (-(2 * a + t)) • A + (1 : K) • A ^ 2 = 0 := by
    have h1 : A ^ 2 - (2 * a) • A + a ^ 2 • (1 : V K) = t • A - (t * a) • (1 : V K) := by
      have hexp : (A - a • (1 : V K)) ^ 2 = A ^ 2 - (2 * a) • A + a ^ 2 • (1 : V K) := by
        rw [sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
            smul_mul_smul_comm, mul_one, two_mul, add_smul, ← sq, ← sq]
        abel
      rw [hexp, smul_sub, smul_smul] at hsq
      exact hsq
    calc (a ^ 2 + t * a) • (1 : V K) + (-(2 * a + t)) • A + (1 : K) • A ^ 2
      _ = (A ^ 2 - (2 * a) • A + a ^ 2 • (1 : V K)) - (t • A - (t * a) • (1 : V K)) := by
          simp only [add_smul, neg_smul, one_smul]; abel
      _ = 0 := sub_eq_zero.mpr h1
  have h0 := (hreg _ _ _ hrel).2.2
  exact one_ne_zero h0

lemma isScalar_not_regular {A : V K} (hA : IsScalar A) : ¬ IsRegular A := by
  rcases hA with ⟨a, rfl⟩
  intro hreg
  have h0 := (hreg (-a) 1 0 (by simp [neg_smul])).2.1
  exact one_ne_zero h0

lemma exists_span_eq_of_finrank_eq_one {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (h1 : Module.finrank K M = 1) :
    ∃ v : M, v ≠ 0 ∧ ∀ x : M, ∃ c : K, c • v = x := by
  let b := Module.finBasisOfFinrankEq K M h1
  refine ⟨b 0, b.ne_zero 0, fun x => ⟨b.repr x 0, ?_⟩⟩
  simpa [Fin.sum_univ_one] using b.sum_repr x

lemma isRank1_of_finrank_range_eq_one {P : V K}
    (h1 : Module.finrank K (LinearMap.range (Matrix.mulVecLin P)) = 1) : IsRank1 P := by
  obtain ⟨u, hu_ne, hu_span⟩ := exists_span_eq_of_finrank_eq_one h1
  have hu0 : (u : Fin 3 → K) ≠ 0 := fun h0 => hu_ne (Subtype.ext h0)
  have hcol : ∀ j : Fin 3, ∃ c : K, P.mulVec (Pi.single j 1) = c • (u : Fin 3 → K) := by
    intro j
    have hmem : P.mulVec (Pi.single j 1) ∈ LinearMap.range (Matrix.mulVecLin P) :=
      ⟨Pi.single j 1, rfl⟩
    obtain ⟨c, hc⟩ := hu_span ⟨P.mulVec (Pi.single j 1), hmem⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  choose v hv using hcol
  have hPeq : P = outer (u : Fin 3 → K) v := by
    ext i j
    have hij := congrFun (hv j) i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at hij
    simpa [outer, mul_comm] using hij
  have hv0 : v ≠ 0 := by
    intro hvz
    rw [hvz] at hPeq
    have hPz : P = 0 := by ext i j; simp [hPeq, outer]
    rw [hPz] at h1
    have hbot : LinearMap.range (Matrix.mulVecLin (0 : V K)) = ⊥ := by
      ext x; simp
    rw [hbot, finrank_bot] at h1
    omega
  exact ⟨u, v, hu0, hv0, hPeq⟩

lemma exists_eigen_of_quad {A : V K} {s t : K} (hq : A ^ 2 + s • A + t • (1 : V K) = 0) :
    ∃ r : K, r ^ 2 + s * r + t = 0 := by
  have hq_vec : ∀ w : Fin 3 → K, A.mulVec (A.mulVec w) = (-s) • A.mulVec w + (-t) • w := by
    intro w
    have h0 : (A ^ 2 + s • A + t • (1 : V K)).mulVec w = 0 := by rw [hq]; simp
    rw [Matrix.add_mulVec, Matrix.add_mulVec, sq, ← Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    ext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  by_cases heig : ∃ (w : Fin 3 → K) (r : K), w ≠ 0 ∧ A.mulVec w = r • w
  · rcases heig with ⟨w, r, hw0, hAw⟩
    refine ⟨r, ?_⟩
    have h2 : A.mulVec (A.mulVec w) = (r ^ 2) • w := by
      rw [hAw, Matrix.mulVec_smul, hAw, smul_smul, sq]
    have h3 : (r ^ 2 + s * r + t) • w = 0 := by
      have := hq_vec w
      rw [h2, hAw, smul_smul] at this
      ext i
      have hi := congrFun this i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    exact (smul_eq_zero.mp h3).resolve_right hw0
  · exfalso
    push_neg at heig
    let U : (Fin 3 → K) → Submodule K (Fin 3 → K) := fun w =>
      Submodule.span K ({w, A.mulVec w} : Set (Fin 3 → K))
    have hU_inv : ∀ w v, v ∈ U w → A.mulVec v ∈ U w := by
      intro w v hv
      rw [Submodule.mem_span_pair] at hv
      rcases hv with ⟨c1, c2, rfl⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hq_vec w]
      rw [Submodule.mem_span_pair]
      refine ⟨c2 * (-t), c1 + c2 * (-s), ?_⟩
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hU_dim : ∀ w : Fin 3 → K, w ≠ 0 → Module.finrank K (U w) = 2 := by
      intro w hw0
      have hli : LinearIndependent K ![w, A.mulVec w] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have h0 : g 0 • w + g 1 • A.mulVec w = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          have : A.mulVec w = (-(g 1)⁻¹ * g 0) • w := by
            ext i
            have hi := congrFun h0 i
            simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
            field_simp [h1]
            linear_combination hi
          exact heig w (-(g 1)⁻¹ * g 0) hw0 this
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at h0
          exact (smul_eq_zero.mp h0).resolve_right hw0
        intro i; fin_cases i <;> assumption
      have hspan : U w = Submodule.span K (Set.range ![w, A.mulVec w]) := by
        dsimp [U]; congr 1; ext x; simp; tauto
      rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
    let e0 : Fin 3 → K := Pi.single 0 1
    have he0 : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
    have hd0 : Module.finrank K (U e0) = 2 := hU_dim e0 he0
    have hnot_top : U e0 ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, Module.finrank_fin_fun] at hd0
      omega
    obtain ⟨w2, hw2_not⟩ : ∃ w2 : Fin 3 → K, w2 ∉ U e0 := by
      by_contra hall; push_neg at hall
      exact hnot_top (Submodule.eq_top_iff'.mpr hall)
    have hw2_ne : w2 ≠ 0 := fun h => hw2_not (h ▸ (U e0).zero_mem)
    have hd2 : Module.finrank K (U w2) = 2 := hU_dim w2 hw2_ne
    have hsup : Module.finrank K (U e0 ⊔ U w2 : Submodule K (Fin 3 → K)) ≤ 3 := by
      calc Module.finrank K (U e0 ⊔ U w2 : Submodule K (Fin 3 → K))
        _ ≤ Module.finrank K (Fin 3 → K) := Submodule.finrank_le _
        _ = 3 := Module.finrank_fin_fun K
    have hinf_eq := Submodule.finrank_sup_add_finrank_inf_eq (U e0) (U w2)
    have hinf_pos : 0 < Module.finrank K (U e0 ⊓ U w2 : Submodule K (Fin 3 → K)) := by omega
    have hinf_lt : Module.finrank K (U e0 ⊓ U w2 : Submodule K (Fin 3 → K)) < 2 := by
      by_contra hge
      have hle : Module.finrank K (U e0 ⊓ U w2 : Submodule K (Fin 3 → K)) ≤ 2 := by
        rw [← hd2]; exact Submodule.finrank_mono inf_le_right
      have heq_dim : Module.finrank K (U e0 ⊓ U w2 : Submodule K (Fin 3 → K)) =
          Module.finrank K (U w2) := by omega
      have hsub_eq : U e0 ⊓ U w2 = U w2 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right heq_dim
      have : w2 ∈ U e0 ⊓ U w2 := by
        rw [hsub_eq]; exact Submodule.subset_span (by simp)
      exact hw2_not this.1
    have hinf_one : Module.finrank K (U e0 ⊓ U w2 : Submodule K (Fin 3 → K)) = 1 := by omega
    obtain ⟨v, hv_ne, hv_span⟩ := exists_span_eq_of_finrank_eq_one hinf_one
    have hv0 : (v : Fin 3 → K) ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hAv_mem : A.mulVec (v : Fin 3 → K) ∈ U e0 ⊓ U w2 :=
      ⟨hU_inv e0 v v.2.1, hU_inv w2 v v.2.2⟩
    obtain ⟨r, hr⟩ := hv_span ⟨A.mulVec v, hAv_mem⟩
    exact heig v r hv0 (congrArg Subtype.val hr).symm

lemma trichotomy_V (A : V K) : IsScalar A ∨ IsDeg2 A ∨ IsRegular A := by
  by_cases hsc : IsScalar A
  · exact Or.inl hsc
  by_cases hreg : IsRegular A
  · exact Or.inr (Or.inr hreg)
  right; left
  unfold IsRegular at hreg
  push_neg at hreg
  obtain ⟨a, b, c, hrel, hne⟩ := hreg
  have hc0 : c ≠ 0 := by
    intro hc
    subst hc
    simp only [zero_smul, add_zero] at hrel
    have hb0 : b ≠ 0 := by
      intro hb
      subst hb
      simp only [zero_smul, add_zero] at hrel
      have ha0 : a = 0 := by
        have := congrFun (congrFun hrel 0) 0
        simpa using this
      exact hne ha0 rfl rfl
    apply hsc
    refine ⟨-(b⁻¹ * a), ?_⟩
    have h1 : b • A = (-a) • (1 : V K) := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrel
    calc A = b⁻¹ • (b • A) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
      _ = b⁻¹ • ((-a) • (1 : V K)) := by rw [h1]
      _ = (-(b⁻¹ * a)) • (1 : V K) := by rw [smul_smul]; ring_nf
  have hquad : A ^ 2 + (c⁻¹ * b) • A + (c⁻¹ * a) • (1 : V K) = 0 := by
    have h1 : c⁻¹ • (a • (1 : V K) + b • A + c • A ^ 2) = 0 := by rw [hrel, smul_zero]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
    rw [← h1]; abel
  obtain ⟨r1, hr1⟩ := exists_eigen_of_quad hquad
  set r2 : K := -(c⁻¹ * b) - r1
  have hr_sum : r1 + r2 = -(c⁻¹ * b) := by dsimp [r2]; ring
  have hr_prod : r1 * r2 = c⁻¹ * a := by
    dsimp [r2]; linear_combination -hr1
  have hfact : (A - r1 • (1 : V K)) * (A - r2 • (1 : V K)) = 0 := by
    calc (A - r1 • (1 : V K)) * (A - r2 • (1 : V K))
      _ = A ^ 2 + (-(r1 + r2)) • A + (r1 * r2) • (1 : V K) := by
          rw [sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
              smul_mul_smul_comm, mul_one, neg_add, add_smul, neg_smul, neg_smul]
          abel
      _ = A ^ 2 + (c⁻¹ * b) • A + (c⁻¹ * a) • (1 : V K) := by
          rw [hr_sum, neg_neg, hr_prod]
      _ = 0 := hquad
  set P1 := A - r1 • (1 : V K)
  set P2 := A - r2 • (1 : V K)
  have hP1_ne : P1 ≠ 0 := fun h => hsc ⟨r1, sub_eq_zero.mp h⟩
  have hP2_ne : P2 ≠ 0 := fun h => hsc ⟨r2, sub_eq_zero.mp h⟩
  have hle_ker : LinearMap.range (Matrix.mulVecLin P2) ≤ LinearMap.ker (Matrix.mulVecLin P1) := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change P1.mulVec (P2.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, hfact, Matrix.zero_mulVec]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P1)
  rw [Module.finrank_fin_fun] at hrn
  have hsum_le : Module.finrank K (LinearMap.range (Matrix.mulVecLin P1)) +
      Module.finrank K (LinearMap.range (Matrix.mulVecLin P2)) ≤ 3 := by
    have := Submodule.finrank_mono hle_ker
    omega
  have hr1_pos : 0 < Module.finrank K (LinearMap.range (Matrix.mulVecLin P1)) := by
    by_contra h0
    have h0' : Module.finrank K (LinearMap.range (Matrix.mulVecLin P1)) = 0 := by omega
    have hbot : LinearMap.range (Matrix.mulVecLin P1) = ⊥ :=
      Submodule.finrank_eq_zero.mp h0'
    apply hP1_ne
    ext i j
    have hmem : P1.mulVec (Pi.single j 1) ∈ (⊥ : Submodule K (Fin 3 → K)) := by
      rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_bot] at hmem
    have hij := congrFun hmem i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
  have hr2_pos : 0 < Module.finrank K (LinearMap.range (Matrix.mulVecLin P2)) := by
    by_contra h0
    have h0' : Module.finrank K (LinearMap.range (Matrix.mulVecLin P2)) = 0 := by omega
    have hbot : LinearMap.range (Matrix.mulVecLin P2) = ⊥ :=
      Submodule.finrank_eq_zero.mp h0'
    apply hP2_ne
    ext i j
    have hmem : P2.mulVec (Pi.single j 1) ∈ (⊥ : Submodule K (Fin 3 → K)) := by
      rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_bot] at hmem
    have hij := congrFun hmem i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
  by_cases h1 : Module.finrank K (LinearMap.range (Matrix.mulVecLin P1)) = 1
  · exact ⟨r1, isRank1_of_finrank_range_eq_one h1⟩
  · have hr2_eq : Module.finrank K (LinearMap.range (Matrix.mulVecLin P2)) = 1 := by
      have := hsum_le; omega
    exact ⟨r2, isRank1_of_finrank_range_eq_one hr2_eq⟩

/-! ### Part 2: Centralizer structure for regular and rank-1 matrices -/

lemma cyclic_vector_of_regular {A : V K} (hA : IsRegular A) :
    ∃ w : Fin 3 → K, LinearIndependent K ![w, A.mulVec w, (A ^ 2).mulVec w] := by
  by_contra hno
  push_neg at hno
  -- Helper: if {w, Aw, A^2 w} is linearly dependent, there is a nonzero relation
  have hdep : ∀ w : Fin 3 → K, ∃ a b c : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      a • w + b • A.mulVec w + c • (A ^ 2).mulVec w = 0 := by
    intro w
    have hnd := hno w
    rw [Fintype.linearIndependent_iff] at hnd
    push_neg at hnd
    obtain ⟨g, hg, i, hi⟩ := hnd
    refine ⟨g 0, g 1, g 2, ?_, by simpa [Fin.sum_univ_three] using hg⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  -- First, there exists w1 with {w1, A w1} linearly independent (else A is scalar)
  have hex_dim2 : ∃ w1 : Fin 3 → K, LinearIndependent K ![w1, A.mulVec w1] := by
    by_contra hall
    push_neg at hall
    have heig_all : ∀ w : Fin 3 → K, ∃ r : K, A.mulVec w = r • w := by
      intro w
      by_cases hw : w = 0
      · exact ⟨0, by simp [hw]⟩
      have hnd := hall w
      rw [Fintype.linearIndependent_iff] at hnd
      push_neg at hnd
      obtain ⟨g, hg, i, hi⟩ := hnd
      have h0 : g 0 • w + g 1 • A.mulVec w = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 ≠ 0 := by
        intro h1
        rw [h1, zero_smul, add_zero] at h0
        have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hw
        fin_cases i
        · exact hi hg0
        · exact hi h1
      refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      ext k
      have hk := congrFun h0 k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
      field_simp [hg1]
      linear_combination hk
    -- Every basis vector is an eigenvector with the SAME eigenvalue
    choose r hr using heig_all
    let e0 : Fin 3 → K := Pi.single 0 1
    have hsame : ∀ j : Fin 3, r (Pi.single j 1) = r e0 := by
      intro j
      by_cases hj : j = 0
      · subst hj; rfl
      have hsum := hr (e0 + Pi.single j 1)
      rw [Matrix.mulVec_add, hr e0, hr (Pi.single j 1), smul_add] at hsum
      have h0 := congrFun hsum 0
      have hj' := congrFun hsum j
      simp [e0, Pi.single_apply, hj, Ne.symm hj] at h0 hj'
      exact hj'.trans h0.symm
    have hsc : IsScalar A := by
      refine ⟨r e0, ?_⟩
      ext i j
      have hj := congrFun (hr (Pi.single j 1)) i
      rw [hsame j] at hj
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hj
    exact isScalar_not_regular hsc hA
  -- Helper: given w1 with {w1, A w1} LI and an eigenvector w2 ∉ span{w1, A w1},
  -- w1 + w2 is cyclic unless p1(r2) = 0 (which means p1(A) = 0 on all of K^3, contradicting hA!)
  have hcaseA : ∀ (w1 w2 : Fin 3 → K) (s1 t1 r2 : K),
      LinearIndependent K ![w1, A.mulVec w1] →
      (A ^ 2).mulVec w1 + s1 • A.mulVec w1 + t1 • w1 = 0 →
      w2 ∉ Submodule.span K ({w1, A.mulVec w1} : Set (Fin 3 → K)) →
      A.mulVec w2 = r2 • w2 → False := by
    intro w1 w2 s1 t1 r2 hli1 hp1 hw2_not hAw2
    set U1 := Submodule.span K ({w1, A.mulVec w1} : Set (Fin 3 → K))
    have hp1_val : r2 ^ 2 + s1 * r2 + t1 ≠ 0 := by
      intro h0
      have hmat : t1 • (1 : V K) + s1 • A + (1 : K) • A ^ 2 = 0 := by
        set M := t1 • (1 : V K) + s1 • A + (1 : K) • A ^ 2
        have hMw1 : M.mulVec w1 = 0 := by
          dsimp [M]
          rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
              Matrix.smul_mulVec, Matrix.one_mulVec, one_smul]
          rw [← hp1]; abel
        have hMAw1 : M.mulVec (A.mulVec w1) = 0 := by
          have hcomm : M * A = A * M := by
            dsimp [M]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq, mul_assoc]
          rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hMw1, Matrix.mulVec_zero]
        have hMw2 : M.mulVec w2 = 0 := by
          dsimp [M]
          rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
              Matrix.smul_mulVec, Matrix.one_mulVec, one_smul, sq, ← Matrix.mulVec_mulVec,
              hAw2, Matrix.mulVec_smul, hAw2, smul_smul]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          linear_combination (w2 i) * h0
        have hspan3 : Submodule.span K ({w1, A.mulVec w1, w2} : Set (Fin 3 → K)) = ⊤ := by
          have hU1_dim : Module.finrank K U1 = 2 := by
            have : U1 = Submodule.span K (Set.range ![w1, A.mulVec w1]) := by
              dsimp [U1]; congr 1; ext x; simp; tauto
            rw [this, finrank_span_eq_card hli1, Fintype.card_fin]
          have hlt : U1 < Submodule.span K ({w1, A.mulVec w1, w2} : Set (Fin 3 → K)) := by
            refine lt_of_le_of_ne (Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto)) ?_
            intro heq
            exact hw2_not (heq ▸ Submodule.subset_span (by simp))
          have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
          have hdim_le : Module.finrank K (Submodule.span K ({w1, A.mulVec w1, w2} : Set (Fin 3 → K))) ≤ 3 := by
            calc _ ≤ Module.finrank K (Fin 3 → K) := Submodule.finrank_le _
              _ = 3 := Module.finrank_fin_fun K
          exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
        have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊤ := by
          rw [eq_top_iff, ← hspan3, Submodule.span_le]
          rintro x (rfl | rfl | rfl)
          · exact hMw1
          · exact hMAw1
          · exact hMw2
        ext i j
        have hmem : Pi.single j (1 : K) ∈ LinearMap.ker (Matrix.mulVecLin M) := by
          rw [hker]; trivial
        have hij := congrFun hmem i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
      exact one_ne_zero (hA t1 s1 1 hmat).2.2
    -- Now w = w1 + w2 has a nonzero relation a*w + b*Aw + c*A^2 w = 0
    obtain ⟨a, b, c, habc, hrel⟩ := hdep (w1 + w2)
    have hA2w2 : (A ^ 2).mulVec w2 = (r2 ^ 2) • w2 := by
      rw [sq, ← Matrix.mulVec_mulVec, hAw2, Matrix.mulVec_smul, hAw2, smul_smul, sq]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hAw2, hA2w2] at hrel
    have hcomb : (a • w1 + b • A.mulVec w1 + c • (A ^ 2).mulVec w1) +
        (a + b * r2 + c * r2 ^ 2) • w2 = 0 := by
      ext i
      have hi := congrFun hrel i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    have hU1_mem : a • w1 + b • A.mulVec w1 + c • (A ^ 2).mulVec w1 ∈ U1 := by
      have hA2w1 : (A ^ 2).mulVec w1 = (-s1) • A.mulVec w1 + (-t1) • w1 := by
        ext i
        have hi := congrFun hp1 i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      rw [hA2w1]
      apply U1.add_mem
      · apply U1.add_mem
        · exact U1.smul_mem a (Submodule.subset_span (by simp))
        · exact U1.smul_mem b (Submodule.subset_span (by simp))
      · rw [smul_add, smul_smul, smul_smul]
        exact U1.add_mem (U1.smul_mem _ (Submodule.subset_span (by simp)))
          (U1.smul_mem _ (Submodule.subset_span (by simp)))
    have hr2_root : a + b * r2 + c * r2 ^ 2 = 0 := by
      by_contra hnz
      have hw2_in : w2 ∈ U1 := by
        have h1 : (a + b * r2 + c * r2 ^ 2) • w2 = -(a • w1 + b • A.mulVec w1 + c • (A ^ 2).mulVec w1) :=
          eq_neg_of_add_eq_zero_right hcomb
        have h2 : w2 = (a + b * r2 + c * r2 ^ 2)⁻¹ • (-(a • w1 + b • A.mulVec w1 + c • (A ^ 2).mulVec w1)) := by
          rw [← h1, smul_smul, inv_mul_cancel₀ hnz, one_smul]
        rw [h2]
        exact U1.smul_mem _ (U1.neg_mem hU1_mem)
      exact hw2_not hw2_in
    rw [hr2_root, zero_smul, add_zero] at hcomb
    have hA2w1 : (A ^ 2).mulVec w1 = (-s1) • A.mulVec w1 + (-t1) • w1 := by
      ext i
      have hi := congrFun hp1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    rw [hA2w1] at hcomb
    have hlin : (a - c * t1) • w1 + (b - c * s1) • A.mulVec w1 = 0 := by
      ext i
      have hi := congrFun hcomb i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    rw [Fintype.linearIndependent_iff] at hli1
    have hg := hli1 ![a - c * t1, b - c * s1] (by simpa [Fin.sum_univ_two] using hlin)
    have ha_eq : a = c * t1 := sub_eq_zero.mp (hg 0)
    have hb_eq : b = c * s1 := sub_eq_zero.mp (hg 1)
    have hc_ne : c ≠ 0 := by
      intro hc0; subst hc0
      simp at ha_eq hb_eq
      rcases habc with h | h | h
      · exact h ha_eq
      · exact h hb_eq
      · exact h rfl
    rw [ha_eq, hb_eq] at hr2_root
    have : c * (r2 ^ 2 + s1 * r2 + t1) = 0 := by linear_combination hr2_root
    exact hp1_val ((mul_eq_zero.mp this).resolve_left hc_ne)
  -- Helper: given w with {w, A w} LI, get monic quadratic relation
  have hquad_of_li : ∀ w : Fin 3 → K, LinearIndependent K ![w, A.mulVec w] →
      ∃ s t : K, (A ^ 2).mulVec w + s • A.mulVec w + t • w = 0 := by
    intro w hli
    obtain ⟨a, b, c, habc, hrel⟩ := hdep w
    have hc : c ≠ 0 := by
      intro hc0; subst hc0
      simp only [zero_smul, add_zero] at hrel
      rw [Fintype.linearIndependent_iff] at hli
      have hg := hli ![a, b] (by simpa [Fin.sum_univ_two] using hrel)
      rcases habc with h | h | h
      · exact h (hg 0)
      · exact h (hg 1)
      · exact h rfl
    refine ⟨c⁻¹ * b, c⁻¹ * a, ?_⟩
    ext i
    have hi := congrFun hrel i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    field_simp [hc]
    linear_combination hi
  obtain ⟨w1, hli1⟩ := hex_dim2
  obtain ⟨s1, t1, hp1⟩ := hquad_of_li w1 hli1
  set U1 := Submodule.span K ({w1, A.mulVec w1} : Set (Fin 3 → K))
  have hU1_dim : Module.finrank K U1 = 2 := by
    have : U1 = Submodule.span K (Set.range ![w1, A.mulVec w1]) := by
      dsimp [U1]; congr 1; ext x; simp; tauto
    rw [this, finrank_span_eq_card hli1, Fintype.card_fin]
  have hU1_inv : ∀ v ∈ U1, A.mulVec v ∈ U1 := by
    intro v hv
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c1, c2, rfl⟩
    have hA2w1 : (A ^ 2).mulVec w1 = (-s1) • A.mulVec w1 + (-t1) • w1 := by
      ext i
      have hi := congrFun hp1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← sq, hA2w1]
    rw [Submodule.mem_span_pair]
    refine ⟨c2 * (-t1), c1 + c2 * (-s1), ?_⟩
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨w2, hw2_not⟩ : ∃ w2 : Fin 3 → K, w2 ∉ U1 := by
    by_contra hall; push_neg at hall
    have htop : U1 = ⊤ := Submodule.eq_top_iff'.mpr hall
    rw [htop, finrank_top, Module.finrank_fin_fun] at hU1_dim
    omega
  have hw2_ne : w2 ≠ 0 := fun h => hw2_not (h ▸ U1.zero_mem)
  by_cases hli2 : LinearIndependent K ![w2, A.mulVec w2]
  · -- Case B: both U1 and U2 have dim 2
    obtain ⟨s2, t2, hp2⟩ := hquad_of_li w2 hli2
    set U2 := Submodule.span K ({w2, A.mulVec w2} : Set (Fin 3 → K))
    have hU2_dim : Module.finrank K U2 = 2 := by
      have : U2 = Submodule.span K (Set.range ![w2, A.mulVec w2]) := by
        dsimp [U2]; congr 1; ext x; simp; tauto
      rw [this, finrank_span_eq_card hli2, Fintype.card_fin]
    have hU2_inv : ∀ v ∈ U2, A.mulVec v ∈ U2 := by
      intro v hv
      rw [Submodule.mem_span_pair] at hv
      rcases hv with ⟨c1, c2, rfl⟩
      have hA2w2 : (A ^ 2).mulVec w2 = (-s2) • A.mulVec w2 + (-t2) • w2 := by
        ext i
        have hi := congrFun hp2 i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← sq, hA2w2]
      rw [Submodule.mem_span_pair]
      refine ⟨c2 * (-t2), c1 + c2 * (-s2), ?_⟩
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsup : Module.finrank K (U1 ⊔ U2 : Submodule K (Fin 3 → K)) ≤ 3 := by
      calc _ ≤ Module.finrank K (Fin 3 → K) := Submodule.finrank_le _
        _ = 3 := Module.finrank_fin_fun K
    have hinf_eq := Submodule.finrank_sup_add_finrank_inf_eq U1 U2
    have hinf_lt : Module.finrank K (U1 ⊓ U2 : Submodule K (Fin 3 → K)) < 2 := by
      by_contra hge
      have hle : Module.finrank K (U1 ⊓ U2 : Submodule K (Fin 3 → K)) ≤ 2 := by
        rw [← hU2_dim]; exact Submodule.finrank_mono inf_le_right
      have heq_sub : U1 ⊓ U2 = U2 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      have : w2 ∈ U1 ⊓ U2 := by rw [heq_sub]; exact Submodule.subset_span (by simp)
      exact hw2_not this.1
    have hinf_one : Module.finrank K (U1 ⊓ U2 : Submodule K (Fin 3 → K)) = 1 := by omega
    obtain ⟨u, hu_ne, hu_span⟩ := exists_span_eq_of_finrank_eq_one hinf_one
    have hu0 : (u : Fin 3 → K) ≠ 0 := fun h => hu_ne (Subtype.ext h)
    obtain ⟨lam, hlam⟩ := hu_span ⟨A.mulVec u, hU1_inv u u.2.1, hU2_inv u u.2.2⟩
    have hAu : A.mulVec (u : Fin 3 → K) = lam • (u : Fin 3 → K) := (congrArg Subtype.val hlam).symm
    -- Both p1 and p2 vanish at lam
    have hroot : ∀ (w : Fin 3 → K) (s t : K),
        (A ^ 2).mulVec w + s • A.mulVec w + t • w = 0 →
        (u : Fin 3 → K) ∈ Submodule.span K ({w, A.mulVec w} : Set (Fin 3 → K)) →
        lam ^ 2 + s * lam + t = 0 := by
      intro w s t hpw hu_mem
      have hkill : ∀ v ∈ Submodule.span K ({w, A.mulVec w} : Set (Fin 3 → K)),
          (A ^ 2).mulVec v + s • A.mulVec v + t • v = 0 := by
        intro v hv
        rw [Submodule.mem_span_pair] at hv
        rcases hv with ⟨c1, c2, rfl⟩
        have hAw : (A ^ 2).mulVec (A.mulVec w) + s • A.mulVec (A.mulVec w) + t • A.mulVec w = 0 := by
          have h1 : A.mulVec ((A ^ 2).mulVec w + s • A.mulVec w + t • w) = 0 := by
            rw [hpw, Matrix.mulVec_zero]
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1
          have hcomm : A * A ^ 2 = A ^ 2 * A := by simp only [sq, mul_assoc]
          have h1' : A.mulVec ((A ^ 2).mulVec w) = (A ^ 2).mulVec (A.mulVec w) := by
            rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
          rw [h1'] at h1
          exact h1
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, Matrix.mulVec_smul]
        ext i
        have hi1 := congrFun hpw i
        have hi2 := congrFun hAw i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi1 hi2 ⊢
        linear_combination c1 * hi1 + c2 * hi2
      have hu_kill := hkill u hu_mem
      have hA2u : (A ^ 2).mulVec (u : Fin 3 → K) = (lam ^ 2) • (u : Fin 3 → K) := by
        rw [sq, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul, hAu, smul_smul, sq]
      rw [hA2u, hAu, smul_smul] at hu_kill
      have hsc : (lam ^ 2 + s * lam + t) • (u : Fin 3 → K) = 0 := by
        ext i
        have hi := congrFun hu_kill i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      exact (smul_eq_zero.mp hsc).resolve_right hu0
    have hlam1 : lam ^ 2 + s1 * lam + t1 = 0 := hroot w1 s1 t1 hp1 u.2.1
    have hlam2 : lam ^ 2 + s2 * lam + t2 = 0 := hroot w2 s2 t2 hp2 u.2.2
    set mu1 : K := -s1 - lam
    set mu2 : K := -s2 - lam
    have hw2'_eig : A.mulVec (A.mulVec w2 - lam • w2) = mu2 • (A.mulVec w2 - lam • w2) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← sq]
      ext i
      have hi := congrFun hp2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      dsimp [mu2]
      linear_combination hi - w2 i * hlam2
    by_cases hw2'_in : A.mulVec w2 - lam • w2 ∈ U1
    · -- Then p1(mu2) = 0; since p1 != p2 (else p1 kills all of K^3), mu2 = lam != mu1
      have hw2'_ne : A.mulVec w2 - lam • w2 ≠ 0 := by
        intro h0
        have hAw2 : A.mulVec w2 = lam • w2 := sub_eq_zero.mp h0
        exact hcaseA w1 w2 s1 t1 lam hli1 hp1 hw2_not hAw2
      have hmu2_root : mu2 ^ 2 + s1 * mu2 + t1 = 0 := by
        have hkill : ∀ v ∈ U1, (A ^ 2).mulVec v + s1 • A.mulVec v + t1 • v = 0 := by
          intro v hv
          rw [Submodule.mem_span_pair] at hv
          rcases hv with ⟨c1, c2, rfl⟩
          have hAw : (A ^ 2).mulVec (A.mulVec w1) + s1 • A.mulVec (A.mulVec w1) + t1 • A.mulVec w1 = 0 := by
            have h1 : A.mulVec ((A ^ 2).mulVec w1 + s1 • A.mulVec w1 + t1 • w1) = 0 := by
              rw [hp1, Matrix.mulVec_zero]
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1
            have hcomm : A * A ^ 2 = A ^ 2 * A := by simp only [sq, mul_assoc]
            have h1' : A.mulVec ((A ^ 2).mulVec w1) = (A ^ 2).mulVec (A.mulVec w1) := by
              rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
            rw [h1'] at h1
            exact h1
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              Matrix.mulVec_smul, Matrix.mulVec_smul]
          ext i
          have hi1 := congrFun hp1 i
          have hi2 := congrFun hAw i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi1 hi2 ⊢
          linear_combination c1 * hi1 + c2 * hi2
        have hk := hkill _ hw2'_in
        have hA2 : (A ^ 2).mulVec (A.mulVec w2 - lam • w2) = (mu2 ^ 2) • (A.mulVec w2 - lam • w2) := by
          rw [sq, ← Matrix.mulVec_mulVec, hw2'_eig, Matrix.mulVec_smul, hw2'_eig, smul_smul, sq]
        rw [hA2, hw2'_eig, smul_smul] at hk
        have hsc : (mu2 ^ 2 + s1 * mu2 + t1) • (A.mulVec w2 - lam • w2) = 0 := by
          ext i
          have hi := congrFun hk i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
          linear_combination hi
        exact (smul_eq_zero.mp hsc).resolve_right hw2'_ne
      have hne_mu : mu1 ≠ mu2 := by
        intro heq
        have hs : s1 = s2 := by dsimp [mu1, mu2] at heq; linear_combination -heq
        have ht : t1 = t2 := by linear_combination hlam1 - hlam2 - lam * hs
        -- Then p1 = p2 kills both U1 and U2, hence all of K^3!
        set M := t1 • (1 : V K) + s1 • A + (1 : K) • A ^ 2
        have hkill_w : ∀ w, (A ^ 2).mulVec w + s1 • A.mulVec w + t1 • w = 0 →
            M.mulVec w = 0 ∧ M.mulVec (A.mulVec w) = 0 := by
          intro w hpw
          have h1 : M.mulVec w = 0 := by
            dsimp [M]
            rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
                Matrix.smul_mulVec, Matrix.one_mulVec, one_smul]
            rw [← hpw]; abel
          have h2 : M.mulVec (A.mulVec w) = 0 := by
            have hcomm : M * A = A * M := by
              dsimp [M]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq, mul_assoc]
            rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
          exact ⟨h1, h2⟩
        have hk1 := hkill_w w1 hp1
        have hk2 := hkill_w w2 (by rw [hs, ht]; exact hp2)
        have hsup_top : U1 ⊔ U2 = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
        have hker : LinearMap.ker (Matrix.mulVecLin M) = ⊤ := by
          rw [eq_top_iff, ← hsup_top, sup_le_iff]
          constructor <;> (rw [Submodule.span_le]; rintro x (rfl | rfl) <;> tauto)
        have hM0 : M = 0 := by
          ext i j
          have hmem : Pi.single j (1 : K) ∈ LinearMap.ker (Matrix.mulVecLin M) := by
            rw [hker]; trivial
          have hij := congrFun hmem i
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
        exact one_ne_zero (hA t1 s1 1 hM0).2.2
      have hmu2_eq : mu2 = lam := by
        have hfact : (mu2 - lam) * (mu2 - mu1) = 0 := by
          dsimp [mu1]; linear_combination hmu2_root - hlam1
        rcases mul_eq_zero.mp hfact with h | h
        · exact sub_eq_zero.mp h
        · exfalso; exact hne_mu (sub_eq_zero.mp h).symm
      -- Now w1' = A w1 - lam w1 has eigenvalue mu1 != lam, so w1' ∉ U2!
      have hw1'_eig : A.mulVec (A.mulVec w1 - lam • w1) = mu1 • (A.mulVec w1 - lam • w1) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← sq]
        ext i
        have hi := congrFun hp1 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        dsimp [mu1]
        linear_combination hi - w1 i * hlam1
      have hw1'_ne : A.mulVec w1 - lam • w1 ≠ 0 := by
        intro h0
        have hAw1 : A.mulVec w1 = lam • w1 := sub_eq_zero.mp h0
        rw [Fintype.linearIndependent_iff] at hli1
        have := hli1 ![-lam, 1] (by simpa [Fin.sum_univ_two, hAw1, neg_smul])
        exact one_ne_zero (this 1)
      have hw1'_not : A.mulVec w1 - lam • w1 ∉ U2 := by
        intro hin
        have hkill2 : ∀ v ∈ U2, (A ^ 2).mulVec v + s2 • A.mulVec v + t2 • v = 0 := by
          intro v hv
          rw [Submodule.mem_span_pair] at hv
          rcases hv with ⟨c1, c2, rfl⟩
          have hAw : (A ^ 2).mulVec (A.mulVec w2) + s2 • A.mulVec (A.mulVec w2) + t2 • A.mulVec w2 = 0 := by
            have h1 : A.mulVec ((A ^ 2).mulVec w2 + s2 • A.mulVec w2 + t2 • w2) = 0 := by
              rw [hp2, Matrix.mulVec_zero]
            rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h1
            have hcomm : A * A ^ 2 = A ^ 2 * A := by simp only [sq, mul_assoc]
            have h1' : A.mulVec ((A ^ 2).mulVec w2) = (A ^ 2).mulVec (A.mulVec w2) := by
              rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
            rw [h1'] at h1
            exact h1
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              Matrix.mulVec_smul, Matrix.mulVec_smul]
          ext i
          have hi1 := congrFun hp2 i
          have hi2 := congrFun hAw i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi1 hi2 ⊢
          linear_combination c1 * hi1 + c2 * hi2
        have hk := hkill2 _ hin
        have hA2 : (A ^ 2).mulVec (A.mulVec w1 - lam • w1) = (mu1 ^ 2) • (A.mulVec w1 - lam • w1) := by
          rw [sq, ← Matrix.mulVec_mulVec, hw1'_eig, Matrix.mulVec_smul, hw1'_eig, smul_smul, sq]
        rw [hA2, hw1'_eig, smul_smul] at hk
        have hsc : (mu1 ^ 2 + s2 * mu1 + t2) • (A.mulVec w1 - lam • w1) = 0 := by
          ext i
          have hi := congrFun hk i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
          linear_combination hi
        have hmu1_root : mu1 ^ 2 + s2 * mu1 + t2 = 0 := (smul_eq_zero.mp hsc).resolve_right hw1'_ne
        have hsq0 : (mu1 - lam) ^ 2 = 0 := by
          have hs2 : s2 = -(2 * lam) := by dsimp [mu2] at hmu2_eq; linear_combination -hmu2_eq
          linear_combination hmu1_root - hlam2 - (mu1 - lam) * (hs2)
        have : mu1 = lam := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        exact hne_mu (this.trans hmu2_eq.symm)
      exact hcaseA w2 (A.mulVec w1 - lam • w1) s2 t2 mu1 hli2 hp2 hw1'_not hw1'_eig
    · exact hcaseA w1 (A.mulVec w2 - lam • w2) s1 t1 mu2 hli1 hp1 hw2'_in hw2'_eig
  · -- Case A: {w2, A w2} linearly dependent, so w2 is an eigenvector!
    rw [Fintype.linearIndependent_iff] at hli2
    push_neg at hli2
    obtain ⟨g, hg, i, hi⟩ := hli2
    have h0 : g 0 • w2 + g 1 • A.mulVec w2 = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at h0
      have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hw2_ne
      fin_cases i
      · exact hi hg0
      · exact hi h1
    have hAw2 : A.mulVec w2 = (-(g 1)⁻¹ * g 0) • w2 := by
      ext k
      have hk := congrFun h0 k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
      field_simp [hg1]
      linear_combination hk
    exact hcaseA w1 w2 s1 t1 (-(g 1)⁻¹ * g 0) hli1 hp1 hw2_not hAw2

lemma centralizer_regular {A : V K} (hA : IsRegular A) (C : V K) :
    C ∈ centSub A ↔ ∃ c0 c1 c2 : K, C = c0 • (1 : V K) + c1 • A + c2 • A ^ 2 := by
  constructor
  · intro hC
    change A * C = C * A at hC
    obtain ⟨w, hli⟩ := cyclic_vector_of_regular hA
    have hspan : Submodule.span K (Set.range ![w, A.mulVec w, (A ^ 2).mulVec w]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun])
    let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
      Module.Basis.mk hli (by rw [hspan])
    set c0 : K := b.repr (C.mulVec w) 0
    set c1 : K := b.repr (C.mulVec w) 1
    set c2 : K := b.repr (C.mulVec w) 2
    refine ⟨c0, c1, c2, ?_⟩
    set C' : V K := c0 • (1 : V K) + c1 • A + c2 • A ^ 2
    have hC'w : C'.mulVec w = C.mulVec w := by
      have hrepr := b.sum_repr (C.mulVec w)
      simp only [Fin.sum_univ_three, b, Module.Basis.mk_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrepr
      dsimp [C']
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      exact hrepr
    have hcomm' : A * C' = C' * A := by
      dsimp [C']
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sq, mul_assoc]
    have hC'Aw : C'.mulVec (A.mulVec w) = C.mulVec (A.mulVec w) := by
      rw [Matrix.mulVec_mulVec, ← hcomm', ← Matrix.mulVec_mulVec, hC'w,
          Matrix.mulVec_mulVec, hC, ← Matrix.mulVec_mulVec]
    have hC'A2w : C'.mulVec ((A ^ 2).mulVec w) = C.mulVec ((A ^ 2).mulVec w) := by
      rw [sq, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hcomm', ← Matrix.mulVec_mulVec,
          hC'Aw, Matrix.mulVec_mulVec, hC, ← Matrix.mulVec_mulVec]
    have hlin : Matrix.mulVecLin C = Matrix.mulVecLin C' := by
      apply b.ext
      intro i
      fin_cases i
      · simp only [b, Module.Basis.mk_apply, Matrix.cons_val_zero]; exact hC'w.symm
      · simp only [b, Module.Basis.mk_apply, Matrix.cons_val_one, Matrix.head_cons]; exact hC'Aw.symm
      · simp only [b, Module.Basis.mk_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hC'A2w.symm
    ext i j
    have hij := congrFun (congrArg (fun f => f (Pi.single j 1)) hlin) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
  · rintro ⟨c0, c1, c2, rfl⟩
    change A * (c0 • (1 : V K) + c1 • A + c2 • A ^ 2) = (c0 • (1 : V K) + c1 • A + c2 • A ^ 2) * A
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sq, mul_assoc]

lemma finrank_centSub_regular {A : V K} (hA : IsRegular A) :
    Module.finrank K (centSub A) = 3 := by
  let e : (Fin 3 → K) ≃ₗ[K] centSub A :=
    { toFun := fun v =>
        ⟨v 0 • (1 : V K) + v 1 • A + v 2 • A ^ 2,
          (centralizer_regular hA _).mpr ⟨v 0, v 1, v 2, rfl⟩⟩
      invFun := fun C =>
        let h := (centralizer_regular hA C.1).mp C.2
        ![h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose]
      map_add' := fun v w => Subtype.ext (by
        dsimp only [Submodule.coe_add, Pi.add_apply]
        simp only [add_smul]; abel)
      map_smul' := fun r v => Subtype.ext (by
        dsimp only [Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        simp only [smul_add, smul_smul])
      left_inv := fun v => by
        dsimp only
        set C : centSub A := ⟨v 0 • (1 : V K) + v 1 • A + v 2 • A ^ 2,
          (centralizer_regular hA _).mpr ⟨v 0, v 1, v 2, rfl⟩⟩
        have h := (centralizer_regular hA C.1).mp C.2
        have heq := h.choose_spec.choose_spec.choose_spec
        have h0 : (h.choose - v 0) • (1 : V K) + (h.choose_spec.choose - v 1) • A +
            (h.choose_spec.choose_spec.choose - v 2) • A ^ 2 = 0 := by
          simp only [sub_smul]
          calc h.choose • (1 : V K) - v 0 • 1 + (h.choose_spec.choose • A - v 1 • A) +
                (h.choose_spec.choose_spec.choose • A ^ 2 - v 2 • A ^ 2)
            _ = (h.choose • (1 : V K) + h.choose_spec.choose • A +
                  h.choose_spec.choose_spec.choose • A ^ 2) - C.1 := by dsimp [C]; abel
            _ = 0 := by rw [← heq, sub_self]
        obtain ⟨h00, h01, h02⟩ := hA _ _ _ h0
        ext i
        fin_cases i
        · exact sub_eq_zero.mp h00
        · exact sub_eq_zero.mp h01
        · exact sub_eq_zero.mp h02
      right_inv := fun C => by
        apply Subtype.ext
        dsimp only
        exact ((centralizer_regular hA C.1).mp C.2).choose_spec.choose_spec.choose_spec.symm }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

lemma finrank_centSub_scalar {A : V K} (hA : IsScalar A) :
    Module.finrank K (centSub A) = 9 := by
  rcases hA with ⟨a, rfl⟩
  have htop : centSub (a • (1 : V K)) = ⊤ := by
    rw [eq_top_iff]
    intro C _
    change (a • (1 : V K)) * C = C * (a • (1 : V K))
    simp [smul_mul_assoc, mul_smul_comm]
  rw [htop, finrank_top]
  simp [V, Module.finrank_matrix]

/-! ### Part 2b: Canonical rank-1 matrices, centralizers, and commutator proportionality -/

def E00 : V K := outer (Pi.single 0 1) (Pi.single 0 1)
def E02 : V K := outer (Pi.single 0 1) (Pi.single 2 1)

lemma unit_of_cols_li (u w1 w2 : Fin 3 → K) (hli : LinearIndependent K ![u, w1, w2]) :
    ∃ g : (V K)ˣ, (g : V K) = Matrix.of (fun i j => ![u, w1, w2] j i) := by
  set M : V K := Matrix.of (fun i j => ![u, w1, w2] j i)
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hc' : M.mulVec c = 0 := hc
    have hsum : ∑ j : Fin 3, c j • ![u, w1, w2] j = 0 := by
      ext i
      have hi := congrFun hc' i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      convert hi using 1
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [Fintype.linearIndependent_iff] at hli
    exact funext (hli c hsum)
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let f : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
  set N : V K := LinearMap.toMatrix' f.symm.toLinearMap
  have hMN : M * N = 1 := by
    ext i j
    have h1 : (M * N).mulVec (Pi.single j 1) = M.mulVec (N.mulVec (Pi.single j 1)) :=
      (Matrix.mulVec_mulVec (Pi.single j 1) M N).symm
    have h2 : N.mulVec (Pi.single j 1) = f.symm (Pi.single j 1) := by
      change (Matrix.toLin' N) (Pi.single j 1) = f.symm (Pi.single j 1)
      simp [N]
    have h3 : M.mulVec (f.symm (Pi.single j 1)) = f (f.symm (Pi.single j 1)) := rfl
    have h4 : (M * N).mulVec (Pi.single j 1) = Pi.single j 1 := by
      rw [h1, h2, h3, f.apply_symm_apply]
    have hi := congrFun h4 i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hi
  have hNM : N * M = 1 := by
    ext i j
    have h1 : (N * M).mulVec (Pi.single j 1) = N.mulVec (M.mulVec (Pi.single j 1)) :=
      (Matrix.mulVec_mulVec (Pi.single j 1) N M).symm
    have h2 : N.mulVec (M.mulVec (Pi.single j 1)) = f.symm (f (Pi.single j 1)) := by
      change (Matrix.toLin' N) (f (Pi.single j 1)) = f.symm (f (Pi.single j 1))
      simp [N]
    have h4 : (N * M).mulVec (Pi.single j 1) = Pi.single j 1 := by
      rw [h1, h2, f.symm_apply_apply]
    have hi := congrFun h4 i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hi
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

lemma conj_rank1_idem {u v : Fin 3 → K} (hu : u ≠ 0) (hvu : v ⬝ᵥ u ≠ 0) :
    ∃ g : (V K)ˣ, (g : V K) * outer u v * ((g⁻¹ : (V K)ˣ) : V K) = (v ⬝ᵥ u) • (E00 : V K) := by
  let phi : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun r x => dotProduct_smul r v x }
  have hsurj : LinearMap.range phi = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine ⟨(a * (v ⬝ᵥ u)⁻¹) • u, ?_⟩
    change v ⬝ᵥ ((a * (v ⬝ᵥ u)⁻¹) • u) = a
    rw [dotProduct_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hvu, mul_one]
  have hker_dim : Module.finrank K (LinearMap.ker phi) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker phi
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker phi) hker_dim
  set w1 : Fin 3 → K := (b 0).1
  set w2 : Fin 3 → K := (b 1).1
  have hw1 : v ⬝ᵥ w1 = 0 := (b 0).2
  have hw2 : v ⬝ᵥ w2 = 0 := (b 1).2
  have hli : LinearIndependent K ![u, w1, w2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • u + c 1 • w1 + c 2 • w2 = 0 := by simpa [Fin.sum_univ_three] using hc
    have hdot : v ⬝ᵥ (c 0 • u + c 1 • w1 + c 2 • w2) = 0 := by rw [h0, dotProduct_zero]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hw1, hw2, smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul] at hdot
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hdot).resolve_right hvu
    rw [hc0, zero_smul, zero_add] at h0
    have hsub : c 1 • b 0 + c 2 • b 1 = 0 := Subtype.ext h0
    have hb := Fintype.linearIndependent_iff.mp b.linearIndependent ![c 1, c 2]
      (by simpa [Fin.sum_univ_two] using hsub)
    intro i; fin_cases i
    · exact hc0
    · exact hb 0
    · exact hb 1
  obtain ⟨h, hh⟩ := unit_of_cols_li u w1 w2 hli
  refine ⟨h⁻¹, ?_⟩
  have hmul : outer u v * (h : V K) = (h : V K) * ((v ⬝ᵥ u) • (E00 : V K)) := by
    ext i j
    rw [hh]
    fin_cases j
    · simp [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, E00, outer,
        Pi.single_apply, Fin.sum_univ_three, dotProduct]
      ring
    · simp [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, E00, outer,
        Pi.single_apply, Fin.sum_univ_three]
      have h1 : v 0 * w1 0 + v 1 * w1 1 + v 2 * w1 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hw1
      linear_combination u i * h1
    · simp [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, E00, outer,
        Pi.single_apply, Fin.sum_univ_three]
      have h2 : v 0 * w2 0 + v 1 * w2 1 + v 2 * w2 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hw2
      linear_combination u i * h2
  have hinv_inv : (((h⁻¹)⁻¹ : (V K)ˣ) : V K) = (h : V K) := by simp
  rw [hinv_inv, mul_assoc, hmul, ← mul_assoc]
  have h1 : ((h⁻¹ : (V K)ˣ) : V K) * (h : V K) = 1 := Units.inv_mul h
  rw [h1, one_mul]

lemma conj_rank1_nilp {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (hvu : v ⬝ᵥ u = 0) :
    ∃ g : (V K)ˣ, (g : V K) * outer u v * ((g⁻¹ : (V K)ˣ) : V K) = (E02 : V K) := by
  have ⟨k, hk⟩ : ∃ k : Fin 3, v k ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  set w2 : Fin 3 → K := (v k)⁻¹ • Pi.single k 1
  have hw2 : v ⬝ᵥ w2 = 1 := by
    dsimp [w2]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, inv_mul_cancel₀ hk]
  let phi : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun r x => dotProduct_smul r v x }
  have hsurj : LinearMap.range phi = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine ⟨a • w2, ?_⟩
    change v ⬝ᵥ (a • w2) = a
    rw [dotProduct_smul, hw2, smul_eq_mul, mul_one]
  have hker_dim : Module.finrank K (LinearMap.ker phi) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker phi
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  have hu_ker : u ∈ LinearMap.ker phi := hvu
  have hspan_lt : Submodule.span K ({u} : Set (Fin 3 → K)) < LinearMap.ker phi := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (by intro x hx; simp at hx; subst hx; exact hu_ker)) ?_
    intro heq
    have h1 : Module.finrank K (Submodule.span K ({u} : Set (Fin 3 → K))) = 1 := finrank_span_singleton hu
    rw [heq, hker_dim] at h1
    omega
  obtain ⟨w1, hw1_ker, hw1_not⟩ := SetLike.exists_of_lt hspan_lt
  have hw1 : v ⬝ᵥ w1 = 0 := hw1_ker
  have hli : LinearIndependent K ![u, w1, w2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • u + c 1 • w1 + c 2 • w2 = 0 := by simpa [Fin.sum_univ_three] using hc
    have hdot : v ⬝ᵥ (c 0 • u + c 1 • w1 + c 2 • w2) = 0 := by rw [h0, dotProduct_zero]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hvu, hw1, hw2, smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, mul_one] at hdot
    rw [hdot, zero_smul, add_zero] at h0
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hw1_eq : w1 = (-(c 1)⁻¹ * c 0) • u := by
        have h1' : c 1 • w1 = -(c 0 • u) := eq_neg_of_add_eq_zero_right h0
        calc w1 = (c 1)⁻¹ • (c 1 • w1) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (c 1)⁻¹ • (-(c 0 • u)) := by rw [h1']
          _ = (-(c 1)⁻¹ * c 0) • u := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      exact hw1_not (hw1_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))
    rw [hc1, zero_smul, add_zero] at h0
    have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hu
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hdot
  obtain ⟨h, hh⟩ := unit_of_cols_li u w1 w2 hli
  refine ⟨h⁻¹, ?_⟩
  have hmul : outer u v * (h : V K) = (h : V K) * (E02 : V K) := by
    ext i j
    rw [hh]
    fin_cases j
    · simp [Matrix.mul_apply, Matrix.of_apply, E02, outer, Pi.single_apply, Fin.sum_univ_three]
      have h0 : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hvu
      linear_combination u i * h0
    · simp [Matrix.mul_apply, Matrix.of_apply, E02, outer, Pi.single_apply, Fin.sum_univ_three]
      have h1 : v 0 * w1 0 + v 1 * w1 1 + v 2 * w1 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hw1
      linear_combination u i * h1
    · simp [Matrix.mul_apply, Matrix.of_apply, E02, outer, Pi.single_apply, Fin.sum_univ_three]
      have h2 : v 0 * w2 0 + v 1 * w2 1 + v 2 * w2 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using hw2
      linear_combination u i * h2
  have hinv_inv : (((h⁻¹)⁻¹ : (V K)ˣ) : V K) = (h : V K) := by simp
  rw [hinv_inv, mul_assoc, hmul, ← mul_assoc]
  have h1 : ((h⁻¹ : (V K)ˣ) : V K) * (h : V K) = 1 := Units.inv_mul h
  rw [h1, one_mul]

lemma centSub_conj (g : (V K)ˣ) (A : V K) :
    Module.finrank K (centSub ((g : V K) * A * ((g⁻¹ : (V K)ˣ) : V K))) = Module.finrank K (centSub A) := by
  have hg1 : (g : V K) * ((g⁻¹ : (V K)ˣ) : V K) = 1 := Units.mul_inv g
  have hg2 : ((g⁻¹ : (V K)ˣ) : V K) * (g : V K) = 1 := Units.inv_mul g
  set gi : V K := ((g⁻¹ : (V K)ˣ) : V K)
  let e : centSub ((g : V K) * A * gi) ≃ₗ[K] centSub A :=
    { toFun := fun C =>
        ⟨gi * C.1 * (g : V K), by
          have hC : ((g : V K) * A * gi) * C.1 = C.1 * ((g : V K) * A * gi) := C.2
          change A * (gi * C.1 * (g : V K)) = (gi * C.1 * (g : V K)) * A
          calc A * (gi * C.1 * (g : V K))
            _ = (gi * (g : V K)) * A * (gi * C.1 * (g : V K)) := by rw [hg2, one_mul]
            _ = gi * (((g : V K) * A * gi) * C.1) * (g : V K) := by simp only [mul_assoc]
            _ = gi * (C.1 * ((g : V K) * A * gi)) * (g : V K) := by rw [hC]
            _ = (gi * C.1 * (g : V K)) * A * (gi * (g : V K)) := by simp only [mul_assoc]
            _ = (gi * C.1 * (g : V K)) * A := by rw [hg2, mul_one]⟩
      invFun := fun C =>
        ⟨(g : V K) * C.1 * gi, by
          have hC : A * C.1 = C.1 * A := C.2
          change ((g : V K) * A * gi) * ((g : V K) * C.1 * gi) =
            ((g : V K) * C.1 * gi) * ((g : V K) * A * gi)
          calc ((g : V K) * A * gi) * ((g : V K) * C.1 * gi)
            _ = (g : V K) * A * (gi * (g : V K)) * C.1 * gi := by simp only [mul_assoc]
            _ = (g : V K) * (A * C.1) * gi := by rw [hg2, mul_one]; simp only [mul_assoc]
            _ = (g : V K) * (C.1 * A) * gi := by rw [hC]
            _ = (g : V K) * C.1 * (gi * (g : V K)) * A * gi := by rw [hg2, mul_one]; simp only [mul_assoc]
            _ = ((g : V K) * C.1 * gi) * ((g : V K) * A * gi) := by simp only [mul_assoc]⟩
      map_add' := fun x y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun r x => Subtype.ext (by simp [mul_smul_comm, smul_mul_assoc])
      left_inv := fun x => Subtype.ext (by
        calc (g : V K) * (gi * x.1 * (g : V K)) * gi
          _ = ((g : V K) * gi) * x.1 * ((g : V K) * gi) := by simp only [mul_assoc]
          _ = x.1 := by rw [hg1, one_mul, mul_one])
      right_inv := fun x => Subtype.ext (by
        calc gi * ((g : V K) * x.1 * gi) * (g : V K)
          _ = (gi * (g : V K)) * x.1 * (gi * (g : V K)) := by simp only [mul_assoc]
          _ = x.1 := by rw [hg2, one_mul, mul_one]) }
  exact e.finrank_eq

lemma mem_centSub_E00 (A : V K) :
    A ∈ centSub (E00 : V K) ↔ A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 := by
  change (E00 : V K) * A = A * (E00 : V K) ↔ _
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    have h10 := congrFun (congrFun h 1) 0
    have h20 := congrFun (congrFun h 2) 0
    simp [Matrix.mul_apply, E00, outer, Pi.single_apply, Fin.sum_univ_three] at h01 h02 h10 h20
    exact ⟨h01, h02, h10.symm, h20.symm⟩
  · rintro ⟨h01, h02, h10, h20⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, E00, outer, Pi.single_apply, Fin.sum_univ_three, h01, h02, h10, h20]

lemma mem_centSub_E02 (A : V K) :
    A ∈ centSub (E02 : V K) ↔ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 0 0 = A 2 2 := by
  change (E02 : V K) * A = A * (E02 : V K) ↔ _
  constructor
  · intro h
    have h12 := congrFun (congrFun h 1) 2
    have h22 := congrFun (congrFun h 2) 2
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    simp [Matrix.mul_apply, E02, outer, Pi.single_apply, Fin.sum_univ_three] at h12 h22 h00 h01 h02
    exact ⟨h12.symm, h00, h01, h02.symm⟩
  · rintro ⟨h10, h20, h21, h00⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, E02, outer, Pi.single_apply, Fin.sum_univ_three, h10, h20, h21, h00]

lemma finrank_centSub_E00 : Module.finrank K (centSub (E00 : V K)) = 5 := by
  let e : (Fin 5 → K) ≃ₗ[K] centSub (E00 : V K) :=
    { toFun := fun v =>
        ⟨Matrix.of ![![v 0, 0, 0], ![0, v 1, v 2], ![0, v 3, v 4]], by
          rw [mem_centSub_E00]; simp⟩
      invFun := fun A => ![A.1 0 0, A.1 1 1, A.1 1 2, A.1 2 1, A.1 2 2]
      map_add' := fun v w => Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      map_smul' := fun r v => Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun A => Subtype.ext (by
        have ⟨h01, h02, h10, h20⟩ := (mem_centSub_E00 A.1).mp A.2
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20]) }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

lemma finrank_centSub_E02 : Module.finrank K (centSub (E02 : V K)) = 5 := by
  let e : (Fin 5 → K) ≃ₗ[K] centSub (E02 : V K) :=
    { toFun := fun v =>
        ⟨Matrix.of ![![v 0, v 1, v 2], ![0, v 3, v 4], ![0, 0, v 0]], by
          rw [mem_centSub_E02]; simp⟩
      invFun := fun A => ![A.1 0 0, A.1 0 1, A.1 0 2, A.1 1 1, A.1 1 2]
      map_add' := fun v w => Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      map_smul' := fun r v => Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun A => Subtype.ext (by
        have ⟨h10, h20, h21, h00⟩ := (mem_centSub_E02 A.1).mp A.2
        ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h00]) }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

lemma centSub_shift (lam : K) (A : V K) : centSub (lam • (1 : V K) + A) = centSub A := by
  ext C
  change (lam • (1 : V K) + A) * C = C * (lam • (1 : V K) + A) ↔ A * C = C * A
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_right_inj]

lemma centSub_smul {t : K} (ht : t ≠ 0) (A : V K) : centSub (t • A) = centSub A := by
  ext C
  change (t • A) * C = C * (t • A) ↔ A * C = C * A
  simp only [smul_mul_assoc, mul_smul_comm]
  constructor
  · intro h
    calc A * C = t⁻¹ • (t • (A * C)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • (t • (C * A)) := by rw [h]
      _ = C * A := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  · intro h; rw [h]

lemma finrank_centSub_rank1 {P : V K} (hP : IsRank1 P) :
    Module.finrank K (centSub P) = 5 := by
  rcases hP with ⟨u, v, hu, hv, rfl⟩
  by_cases hvu : v ⬝ᵥ u = 0
  · obtain ⟨g, hg⟩ := conj_rank1_nilp hu hv hvu
    rw [← centSub_conj g (outer u v), hg, finrank_centSub_E02]
  · obtain ⟨g, hg⟩ := conj_rank1_idem hu hvu
    rw [← centSub_conj g (outer u v), hg, centSub_smul hvu, finrank_centSub_E00]

lemma finrank_centSub_deg2 {A : V K} (hA : IsDeg2 A) :
    Module.finrank K (centSub A) = 5 := by
  rcases hA with ⟨lam, hP⟩
  have hEq : A = lam • (1 : V K) + (A - lam • (1 : V K)) := by abel
  rw [hEq, centSub_shift]
  exact finrank_centSub_rank1 hP

lemma comm_sq_centSub_E00 {A B : V K} (hA : A ∈ centSub (E00 : V K)) (hB : B ∈ centSub (E00 : V K)) :
    A ^ 2 * B - B * A ^ 2 = (A 1 1 + A 2 2) • (A * B - B * A) := by
  have ⟨a01, a02, a10, a20⟩ := (mem_centSub_E00 A).mp hA
  have ⟨b01, b02, b10, b20⟩ := (mem_centSub_E00 B).mp hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sq, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three, a01, a02, a10, a20, b01, b02, b10, b20] <;> ring

lemma comm_sq_centSub_E02 {A B : V K} (hA : A ∈ centSub (E02 : V K)) (hB : B ∈ centSub (E02 : V K)) :
    A ^ 2 * B - B * A ^ 2 = (A 0 0 + A 1 1) • (A * B - B * A) := by
  have ⟨a10, a20, a21, a00⟩ := (mem_centSub_E02 A).mp hA
  have ⟨b10, b20, b21, b00⟩ := (mem_centSub_E02 B).mp hB
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sq, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three, a10, a20, a21, a00, b10, b20, b21, b00] <;> ring

lemma comm_sq_centSub_rank1 {P A B : V K} (hP : IsRank1 P)
    (hA : A ∈ centSub P) (hB : B ∈ centSub P) :
    ∃ s : K, A ^ 2 * B - B * A ^ 2 = s • (A * B - B * A) := by
  have hconj : ∀ (g : (V K)ˣ) (Q : V K),
      (g : V K) * P * ((g⁻¹ : (V K)ˣ) : V K) = Q →
      (∀ A' B' : V K, A' ∈ centSub Q → B' ∈ centSub Q →
        ∃ s : K, A' ^ 2 * B' - B' * A' ^ 2 = s • (A' * B' - B' * A')) →
      ∃ s : K, A ^ 2 * B - B * A ^ 2 = s • (A * B - B * A) := by
    intro g Q hQ hbase
    set gi : V K := ((g⁻¹ : (V K)ˣ) : V K)
    have hg1 : (g : V K) * gi = 1 := Units.mul_inv g
    have hg2 : gi * (g : V K) = 1 := Units.inv_mul g
    set A' : V K := (g : V K) * A * gi
    set B' : V K := (g : V K) * B * gi
    have hmul : ∀ X Y : V K, ((g : V K) * X * gi) * ((g : V K) * Y * gi) = (g : V K) * (X * Y) * gi := by
      intro X Y
      calc ((g : V K) * X * gi) * ((g : V K) * Y * gi)
        _ = (g : V K) * X * (gi * (g : V K)) * Y * gi := by simp only [mul_assoc]
        _ = (g : V K) * (X * Y) * gi := by rw [hg2, mul_one]; simp only [mul_assoc]
    have hA' : A' ∈ centSub Q := by
      change Q * A' = A' * Q
      rw [← hQ]; dsimp [A']; rw [hmul, hmul, show P * A = A * P from hA]
    have hB' : B' ∈ centSub Q := by
      change Q * B' = B' * Q
      rw [← hQ]; dsimp [B']; rw [hmul, hmul, show P * B = B * P from hB]
    obtain ⟨s, hs⟩ := hbase A' B' hA' hB'
    refine ⟨s, ?_⟩
    have hA'2 : A' ^ 2 = (g : V K) * A ^ 2 * gi := by
      simp only [sq, A', hmul]
    rw [hA'2] at hs
    dsimp [A', B'] at hs
    rw [hmul, hmul, hmul, hmul] at hs
    have hconj_eq : (g : V K) * (A ^ 2 * B - B * A ^ 2) * gi = (g : V K) * (s • (A * B - B * A)) * gi := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      exact hs
    calc A ^ 2 * B - B * A ^ 2
      _ = (gi * (g : V K)) * (A ^ 2 * B - B * A ^ 2) * (gi * (g : V K)) := by rw [hg2, one_mul, mul_one]
      _ = gi * ((g : V K) * (A ^ 2 * B - B * A ^ 2) * gi) * (g : V K) := by simp only [mul_assoc]
      _ = gi * ((g : V K) * (s • (A * B - B * A)) * gi) * (g : V K) := by rw [hconj_eq]
      _ = (gi * (g : V K)) * (s • (A * B - B * A)) * (gi * (g : V K)) := by simp only [mul_assoc]
      _ = s • (A * B - B * A) := by rw [hg2, one_mul, mul_one]
  rcases hP with ⟨u, v, hu, hv, rfl⟩
  by_cases hvu : v ⬝ᵥ u = 0
  · obtain ⟨g, hg⟩ := conj_rank1_nilp hu hv hvu
    exact hconj g E02 hg (fun A' B' hA' hB' => ⟨A' 0 0 + A' 1 1, comm_sq_centSub_E02 hA' hB'⟩)
  · obtain ⟨g, hg⟩ := conj_rank1_idem hu hvu
    refine hconj g ((v ⬝ᵥ u) • E00) hg (fun A' B' hA' hB' => ?_)
    rw [centSub_smul hvu] at hA' hB'
    exact ⟨A' 1 1 + A' 2 2, comm_sq_centSub_E00 hA' hB'⟩

lemma exists_rank1_centSub_of_comm_sq {A B : V K} (hA : IsRegular A) (hB : B ∉ centSub A)
    (s : K) (hs : A ^ 2 * B - B * A ^ 2 = s • (A * B - B * A)) :
    ∃ P : V K, IsRank1 P ∧ P ∈ centSub A ∧ P ∈ centSub B := by
  set C : V K := A ^ 2 - s • A
  have hCA : C ∈ centSub A := by
    change A * (A ^ 2 - s • A) = (A ^ 2 - s • A) * A
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc]
  have hCB : C ∈ centSub B := by
    change B * (A ^ 2 - s • A) = (A ^ 2 - s • A) * B
    have h0 : (A ^ 2 - s • A) * B - B * (A ^ 2 - s • A) = 0 := by
      calc (A ^ 2 - s • A) * B - B * (A ^ 2 - s • A)
        _ = (A ^ 2 * B - B * A ^ 2) - s • (A * B - B * A) := by
            simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
        _ = 0 := sub_eq_zero.mpr hs
    exact (sub_eq_zero.mp h0).symm
  have hC_not_sc : ¬ IsScalar C := by
    rintro ⟨lam, hlam⟩
    have h0 : (-lam) • (1 : V K) + (-s) • A + (1 : K) • A ^ 2 = 0 := by
      have : A ^ 2 - s • A = lam • (1 : V K) := hlam
      rw [one_smul, neg_smul, neg_smul, ← this]
      abel
    exact one_ne_zero (hA (-lam) (-s) 1 h0).2.2
  have hC_not_reg : ¬ IsRegular C := by
    intro hCreg
    have hle : centSub A ≤ centSub C := by
      intro X hX
      rw [centralizer_regular hA] at hX
      rcases hX with ⟨c0, c1, c2, rfl⟩
      change C * (c0 • (1 : V K) + c1 • A + c2 • A ^ 2) =
        (c0 • (1 : V K) + c1 • A + c2 • A ^ 2) * C
      dsimp [C]
      simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, sq, mul_assoc, smul_add, smul_sub, smul_smul]
      simp only [mul_comm s]
      abel
    have heq : centSub A = centSub C :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_centSub_regular hA, finrank_centSub_regular hCreg])
    have hBC : B ∈ centSub C := by
      change C * B = B * C
      exact (show B * C = C * B from hCB).symm
    rw [← heq] at hBC
    exact hB hBC
  have hCdeg2 : IsDeg2 C := by
    rcases trichotomy_V C with h | h | h
    · exact (hC_not_sc h).elim
    · exact h
    · exact (hC_not_reg h).elim
  rcases hCdeg2 with ⟨lam, hP⟩
  refine ⟨C - lam • (1 : V K), hP, ?_, ?_⟩
  · exact (centSub A).sub_mem hCA ((centSub A).smul_mem lam (by change A * 1 = 1 * A; simp))
  · exact (centSub B).sub_mem hCB ((centSub B).smul_mem lam (by change B * 1 = 1 * B; simp))

lemma unique_rank1_line_centSub {A B P1 P2 : V K} (hA : IsRegular A) (hB : B ∉ centSub A)
    (hP1 : IsRank1 P1) (hP2 : IsRank1 P2)
    (h1A : P1 ∈ centSub A) (h1B : P1 ∈ centSub B)
    (h2A : P2 ∈ centSub A) (h2B : P2 ∈ centSub B) :
    ∃ t : K, t ≠ 0 ∧ P2 = t • P1 := by
  by_contra hnot
  push Not at hnot
  have hli : LinearIndependent K ![(1 : V K), P1, P2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • (1 : V K) + c 1 • P1 + c 2 • P2 = 0 := by simpa [Fin.sum_univ_three] using hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hP2_eq : P2 = (-(c 2)⁻¹ * c 0) • (1 : V K) + (-(c 2)⁻¹ * c 1) • P1 := by
        have h' : c 2 • P2 = -(c 0 • (1 : V K) + c 1 • P1) := eq_neg_of_add_eq_zero_right h0
        calc P2 = (c 2)⁻¹ • (c 2 • P2) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
          _ = (c 2)⁻¹ • (-(c 0 • (1 : V K) + c 1 • P1)) := by rw [h']
          _ = (-(c 2)⁻¹ * c 0) • (1 : V K) + (-(c 2)⁻¹ * c 1) • P1 := by
              rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, neg_smul]
      by_cases hc0 : c 0 = 0
      · rw [hc0, mul_zero, zero_smul, zero_add] at hP2_eq
        have hne : -(c 2)⁻¹ * c 1 ≠ 0 := by
          intro hz
          rw [hz, zero_smul] at hP2_eq
          rcases hP2 with ⟨u, v, hu, hv, hP2u⟩
          have : outer u v = 0 := hP2u ▸ hP2_eq
          obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
          obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
          have hij := congrFun (congrFun this i) j
          simp [outer] at hij
          rcases hij with h | h
          · exact hi h
          · exact hj h
        exact hnot (-(c 2)⁻¹ * c 1) hne hP2_eq
      · -- Then P2 - t1 • P1 = lam • 1 with lam ≠ 0, impossible since rank(P2) = 1 and rank(t1•P1) ≤ 1
        set lam : K := -(c 2)⁻¹ * c 0
        set t1 : K := -(c 2)⁻¹ * c 1
        have hlam : lam ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero h2)) hc0
        rcases hP1 with ⟨u1, v1, _, _, rfl⟩
        rcases hP2 with ⟨u2, v2, _, _, rfl⟩
        -- Kernel of x ↦ (v1 ⬝ᵥ x, v2 ⬝ᵥ x) is nonzero (dim ≥ 3 - 2 = 1)
        let psi : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
          { toFun := fun x => ![v1 ⬝ᵥ x, v2 ⬝ᵥ x]
            map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
            map_smul' := fun r x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
        have hker_pos : 0 < Module.finrank K (LinearMap.ker psi) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker psi
          have hle : Module.finrank K (LinearMap.range psi) ≤ 2 := by
            calc _ ≤ Module.finrank K (Fin 2 → K) := Submodule.finrank_le _
              _ = 2 := Module.finrank_fin_fun K
          rw [Module.finrank_fin_fun] at hrn
          omega
        obtain ⟨x, hx_ker, hx_ne⟩ : ∃ x : Fin 3 → K, x ∈ LinearMap.ker psi ∧ x ≠ 0 := by
          by_contra hall; push Not at hall
          have hbot : LinearMap.ker psi = ⊥ := (Submodule.eq_bot_iff _).mpr hall
          rw [hbot, finrank_bot] at hker_pos; omega
        have hv1x : v1 ⬝ᵥ x = 0 := congrFun hx_ker 0
        have hv2x : v2 ⬝ᵥ x = 0 := congrFun hx_ker 1
        have heval := congrArg (fun M : V K => M.mulVec x) hP2_eq
        have houter_mv : ∀ (u v : Fin 3 → K), (outer u v).mulVec x = (v ⬝ᵥ x) • u := by
          intro u v; ext i; simp [outer, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        rw [houter_mv, hv2x, zero_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, houter_mv, hv1x, zero_smul, smul_zero, add_zero] at heval
        exact hx_ne ((smul_eq_zero.mp heval.symm).resolve_left hlam)
    rw [hc2, zero_smul, add_zero] at h0
    have hc1 : c 1 = 0 := by
      by_contra h1
      rcases hP1 with ⟨u1, v1, hu1, hv1, rfl⟩
      have hsc : outer u1 v1 = (-(c 1)⁻¹ * c 0) • (1 : V K) := by
        have h' : c 1 • outer u1 v1 = -(c 0 • (1 : V K)) := eq_neg_of_add_eq_zero_right h0
        calc outer u1 v1 = (c 1)⁻¹ • (c 1 • outer u1 v1) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (c 1)⁻¹ • (-(c 0 • (1 : V K))) := by rw [h']
          _ = (-(c 1)⁻¹ * c 0) • (1 : V K) := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      exact isScalar_not_deg2 ⟨-(c 1)⁻¹ * c 0, hsc⟩ ⟨0, by rw [zero_smul, sub_zero]; exact ⟨u1, v1, hu1, hv1, rfl⟩⟩
    rw [hc1, zero_smul, add_zero] at h0
    have hc0 : c 0 = 0 := by
      have h00 := congrFun (congrFun h0 0) 0
      simpa using h00
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  -- Now span {1, P1, P2} ≤ centSub A and both have finrank 3, so equal!
  set S : Submodule K (V K) := Submodule.span K (Set.range ![(1 : V K), P1, P2])
  have hS_le_A : S ≤ centSub A := by
    rw [Submodule.span_le]
    rintro X ⟨i, rfl⟩
    fin_cases i
    · change A * 1 = 1 * A; simp
    · exact h1A
    · exact h2A
  have hS_le_B : S ≤ centSub B := by
    rw [Submodule.span_le]
    rintro X ⟨i, rfl⟩
    fin_cases i
    · change B * 1 = 1 * B; simp
    · exact h1B
    · exact h2B
  have hS_eq : S = centSub A :=
    Submodule.eq_of_le_of_finrank_eq hS_le_A
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_centSub_regular hA])
  have hA_in_B : A ∈ centSub B := hS_le_B (hS_eq.symm ▸ (by change A * A = A * A; rfl))
  exact hB (show A * B = B * A from (show B * A = A * B from hA_in_B).symm)

/-! ### Part 3: Manin Dimension Formulas -/

open scoped Matrix

lemma mdim_transpose (A B : V K) : mdim Aᵀ Bᵀ = mdim A B := by
  let e : maninSub Aᵀ Bᵀ ≃ₗ[K] maninSub A B :=
    { toFun := fun x =>
        ⟨(x.1.1ᵀ, x.1.2ᵀ), by
          rcases x.2 with ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · have := congrArg Matrix.transpose h1
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at this
            exact this.symm
          · have := congrArg Matrix.transpose h2
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at this
            exact this.symm
          · have := congrArg Matrix.transpose h3
            simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose] at this
            rw [← neg_inj]; simp only [neg_sub]; exact this⟩
      invFun := fun x =>
        ⟨(x.1.1ᵀ, x.1.2ᵀ), by
          rcases x.2 with ⟨h1, h2, h3⟩
          refine ⟨?_, ?_, ?_⟩
          · have := congrArg Matrix.transpose h1
            simp only [Matrix.transpose_mul] at this
            exact this.symm
          · have := congrArg Matrix.transpose h2
            simp only [Matrix.transpose_mul] at this
            exact this.symm
          · have := congrArg Matrix.transpose h3
            simp only [Matrix.transpose_sub, Matrix.transpose_mul] at this
            rw [← neg_inj]; simp only [neg_sub]; exact this⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (Matrix.transpose_add _ _) (Matrix.transpose_add _ _))
      map_smul' := fun r x => Subtype.ext (Prod.ext (Matrix.transpose_smul _ _) (Matrix.transpose_smul _ _))
      left_inv := fun x => Subtype.ext (Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _))
      right_inv := fun x => Subtype.ext (Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _)) }
  exact e.finrank_eq

lemma mdim_shift_right (A B : V K) (lam : K) : mdim A (B + lam • (1 : V K)) = mdim A B := by
  simpa using mdim_shift A B 0 lam

lemma mdim_scale_right (A B : V K) {c : K} (hc : c ≠ 0) : mdim A (c • B) = mdim A B := by
  rw [mdim_comm, mdim_scale_left _ _ hc, mdim_comm]

lemma mdim_of_isScalar_left {A B : V K} (hA : IsScalar A) :
    mdim A B = 2 * Module.finrank K (centSub B) := by
  rcases hA with ⟨lam, rfl⟩
  calc mdim (lam • (1 : V K)) B
    _ = mdim ((0 : V K) + lam • (1 : V K)) (B + (0 : K) • (1 : V K)) := by simp
    _ = mdim (0 : V K) B := mdim_shift 0 B lam 0
    _ = 2 * Module.finrank K (centSub B) := mdim_zero_left B

lemma mdim_of_isScalar_right {A B : V K} (hB : IsScalar B) :
    mdim A B = 2 * Module.finrank K (centSub A) := by
  rw [mdim_comm, mdim_of_isScalar_left hB]

lemma vecMul_dotProduct_eq (v : Fin 3 → K) (M : V K) (u : Fin 3 → K) :
    (v ᵥ* M) ⬝ᵥ u = v ⬝ᵥ M.mulVec u := by
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma outer_mul (u v : Fin 3 → K) (X : V K) :
    outer u v * X = outer u (v ᵥ* X) := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  ring

lemma mul_outer (X : V K) (u v : Fin 3 → K) :
    X * outer u v = outer (X.mulVec u) v := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma outer_transpose (u v : Fin 3 → K) : (outer u v)ᵀ = outer v u := by
  ext i j
  simp [outer, mul_comm]

lemma mem_centSub_outer {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) (X : V K) :
    X ∈ centSub (outer u v) ↔ ∃ α : K, X.mulVec u = α • u ∧ v ᵥ* X = α • v := by
  change outer u v * X = X * outer u v ↔ _
  rw [outer_mul, mul_outer]
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
    set α : K := (X.mulVec u) i * (u i)⁻¹
    refine ⟨α, ?_, ?_⟩
    · ext i'
      have h1 := congrFun (congrFun h i') j
      have h2 := congrFun (congrFun h i) j
      simp only [outer, Matrix.of_apply] at h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, α]
      have hmul : (X.mulVec u) i' * (u i * v j) = (X.mulVec u) i * (u i' * v j) := by
        linear_combination u i * (-h1) + u i' * h2
      have hcancel : (X.mulVec u) i' * u i = (X.mulVec u) i * u i' := by
        apply mul_right_cancel₀ hj
        linear_combination hmul
      field_simp [hi]
      linear_combination hcancel
    · ext j'
      have h1 := congrFun (congrFun h i) j'
      simp only [outer, Matrix.of_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul, α]
      field_simp [hi]
      linear_combination h1
  · rintro ⟨α, h1, h2⟩
    ext i j
    have hi := congrFun h1 i
    have hj := congrFun h2 j
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    simp only [outer, Matrix.of_apply, hi, hj]
    ring

lemma mdim_outer_parallel_both {u1 v1 u2 v2 : Fin 3 → K} (hu1 : u1 ≠ 0) (hv1 : v1 ≠ 0)
    {c1 c2 : K} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hu : u2 = c1 • u1) (hv : v2 = c2 • v1) :
    mdim (outer u1 v1) (outer u2 v2) = 10 := by
  have hB : outer u2 v2 = (c1 * c2) • outer u1 v1 := by
    ext i j; simp [outer, hu, hv]; ring
  rw [hB, mdim_scale_right _ _ (mul_ne_zero hc1 hc2)]
  have h0 : (outer u1 v1) - (1 : K) • outer u1 v1 = 0 := by simp
  rw [← mdim_shear (outer u1 v1) (outer u1 v1) 1, h0, mdim_comm, mdim_zero_left,
      finrank_centSub_rank1 ⟨u1, v1, hu1, hv1, rfl⟩]

lemma mdim_outer_parallel_u {u1 v1 v2 : Fin 3 → K} (hu1 : u1 ≠ 0)
    (hli_v : LinearIndependent K ![v1, v2]) :
    mdim (outer u1 v1) (outer u1 v2) = 8 := by
  have hv1 : v1 ≠ 0 := by
    intro h0; rw [Fintype.linearIndependent_iff] at hli_v
    exact one_ne_zero (hli_v ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0)
  have hv2 : v2 ≠ 0 := by
    intro h0; rw [Fintype.linearIndependent_iff] at hli_v
    exact one_ne_zero (hli_v ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
  set A : V K := outer u1 v1
  set B : V K := outer u1 v2
  let phi : (centSub A × centSub B) →ₗ[K] V K :=
    { toFun := fun p => (A * p.2.1 - p.2.1 * A) - (p.1.1 * B - B * p.1.1)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add, add_mul]; abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, RingHom.id_apply,
          mul_smul_comm, smul_mul_assoc, smul_sub] }
  have hker_eq : Module.finrank K (LinearMap.ker phi) = mdim A B := by
    let e : LinearMap.ker phi ≃ₗ[K] maninSub A B :=
      { toFun := fun x =>
          ⟨(x.1.1.1, x.1.2.1), x.1.1.2, x.1.2.2, sub_eq_zero.mp x.2⟩
        invFun := fun x =>
          ⟨(⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2.1⟩), sub_eq_zero.mpr x.2.2.2⟩
        map_add' := fun x y => rfl
        map_smul' := fun r x => rfl
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    exact e.finrank_eq
  -- Range of phi is { outer u1 w | w ⬝ᵥ u1 = 0 }, which has dim 2
  set W : Submodule K (V K) :=
    { carrier := { M | ∃ w : Fin 3 → K, w ⬝ᵥ u1 = 0 ∧ M = outer u1 w }
      zero_mem' := ⟨0, by simp, by ext i j; simp [outer]⟩
      add_mem' := by
        rintro _ _ ⟨w1, hw1, rfl⟩ ⟨w2, hw2, rfl⟩
        exact ⟨w1 + w2, by rw [add_dotProduct, hw1, hw2, add_zero], by ext i j; simp [outer, mul_add]⟩
      smul_mem' := by
        rintro r _ ⟨w, hw, rfl⟩
        exact ⟨r • w, by rw [smul_dotProduct, hw, smul_zero], by ext i j; simp [outer]; ring⟩ }
  have hrange_eq : LinearMap.range phi = W := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨C, hC⟩, ⟨D, hD⟩⟩, rfl⟩
      obtain ⟨α, hCu, hCv⟩ := (mem_centSub_outer hu1 hv1 C).mp hC
      obtain ⟨β, hDu, hDv⟩ := (mem_centSub_outer hu1 hv2 D).mp hD
      set w : Fin 3 → K := (v1 ᵥ* D) + (v2 ᵥ* C) - β • v1 - α • v2
      refine ⟨w, ?_, ?_⟩
      · dsimp [w]
        simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
          vecMul_dotProduct_eq, hDu, hCu, dotProduct_smul]
        ring
      · change (outer u1 v1 * D - D * outer u1 v1) - (C * outer u1 v2 - outer u1 v2 * C) = outer u1 w
        rw [outer_mul, mul_outer, outer_mul, mul_outer, hDu, hCu]
        ext i j
        simp only [Matrix.sub_apply, outer, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
          smul_eq_mul, w]
        ring
    · rintro _ ⟨w, hw, rfl⟩
      -- Pick x with v2 ⬝ᵥ x = 0 and v1 ⬝ᵥ x = 1 (possible since v1, v2 are LI)
      let psi : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
        { toFun := fun x => ![v1 ⬝ᵥ x, v2 ⬝ᵥ x]
          map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
          map_smul' := fun r x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
      have hsurj : LinearMap.range psi = ⊤ := by
        by_contra hlt
        have hdim_lt : Module.finrank K (LinearMap.range psi) < 2 := by
          have hle : Module.finrank K (LinearMap.range psi) ≤ 2 := by
            calc _ ≤ Module.finrank K (Fin 2 → K) := Submodule.finrank_le _
              _ = 2 := Module.finrank_fin_fun K
          have hne : Module.finrank K (LinearMap.range psi) ≠ 2 := by
            intro h2; exact hlt (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h2))
          omega
        -- Then range psi is contained in a proper subspace of K^2, so ∃ (a, b) ≠ (0,0) with a(v1⬝x) + b(v2⬝x) = 0 ∀x
        have hex_ab : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x : Fin 3 → K, a * (v1 ⬝ᵥ x) + b * (v2 ⬝ᵥ x) = 0 := by
          by_cases h0 : Module.finrank K (LinearMap.range psi) = 0
          · refine ⟨1, 0, Or.inl one_ne_zero, fun x => ?_⟩
            have hbot : LinearMap.range psi = ⊥ := Submodule.finrank_eq_zero.mp h0
            have hx : psi x = 0 := by
              have : psi x ∈ (⊥ : Submodule K (Fin 2 → K)) := hbot ▸ LinearMap.mem_range_self psi x
              exact this
            have h0' := congrFun hx 0
            simp [psi] at h0'
            simp [h0']
          · have h1 : Module.finrank K (LinearMap.range psi) = 1 := by omega
            obtain ⟨y, hy0, hyspan⟩ := exists_span_eq_of_finrank_eq_one h1
            set a : K := y.1 1
            set b : K := -(y.1 0)
            have hab : a ≠ 0 ∨ b ≠ 0 := by
              by_contra hall; push Not at hall
              exact hy0 (Subtype.ext (funext fun i => by
                fin_cases i
                · exact neg_eq_zero.mp hall.2
                · exact hall.1))
            refine ⟨a, b, hab, fun x => ?_⟩
            obtain ⟨c, hc⟩ := hyspan ⟨psi x, LinearMap.mem_range_self psi x⟩
            have h0' := congrFun (congrArg Subtype.val hc) 0
            have h1' := congrFun (congrArg Subtype.val hc) 1
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, psi,
              LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons] at h0' h1'
            dsimp [a, b]
            linear_combination y.1 1 * (-h0') - y.1 0 * (-h1')
        obtain ⟨a, b, hab, hall⟩ := hex_ab
        have hcomb : a • v1 + b • v2 = 0 := by
          ext j
          have hj := hall (Pi.single j 1)
          simpa [dotProduct_single] using hj
        rw [Fintype.linearIndependent_iff] at hli_v
        have hc := hli_v ![a, b] (by simpa [Fin.sum_univ_two] using hcomb)
        rcases hab with ha | hb
        · exact ha (hc 0)
        · exact hb (hc 1)
      have hmem : (![1, 0] : Fin 2 → K) ∈ LinearMap.range psi := by rw [hsurj]; trivial
      obtain ⟨x, hx⟩ := hmem
      have hv1x : v1 ⬝ᵥ x = 1 := by simpa [psi] using congrFun hx 0
      have hv2x : v2 ⬝ᵥ x = 0 := by simpa [psi] using congrFun hx 1
      set D : V K := outer x w
      have hD_cent : D ∈ centSub B := by
        rw [mem_centSub_outer hu1 hv2]
        refine ⟨0, ?_, ?_⟩
        · ext i
          have h0 : w ⬝ᵥ u1 = 0 := hw
          simp only [D, outer, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, zero_smul, Pi.zero_apply] at h0 ⊢
          linear_combination x i * h0
        · ext j
          have h0 : v2 ⬝ᵥ x = 0 := hv2x
          simp only [D, outer, Matrix.of_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, zero_smul, Pi.zero_apply] at h0 ⊢
          linear_combination w j * h0
      refine ⟨(⟨0, (centSub A).zero_mem⟩, ⟨D, hD_cent⟩), ?_⟩
      change (outer u1 v1 * outer x w - outer x w * outer u1 v1) - (0 * B - B * 0) = outer u1 w
      simp only [zero_mul, mul_zero, sub_self, sub_zero]
      ext i j
      have h1 : v1 ⬝ᵥ x = 1 := hv1x
      have h2 : w ⬝ᵥ u1 = 0 := hw
      simp only [Matrix.sub_apply, Matrix.mul_apply, outer, Matrix.of_apply, dotProduct, Fin.sum_univ_three] at h1 h2 ⊢
      linear_combination u1 i * w j * h1 - x i * v1 j * h2
  have hW_dim : Module.finrank K W = 2 := by
    let phi_u : (Fin 3 → K) →ₗ[K] K :=
      { toFun := fun w => w ⬝ᵥ u1
        map_add' := fun w1 w2 => add_dotProduct w1 w2 u1
        map_smul' := fun r w => smul_dotProduct r w u1 }
    have hsurj_u : LinearMap.range phi_u = ⊤ := by
      obtain ⟨k, hk⟩ : ∃ k, u1 k ≠ 0 := by by_contra hall; push Not at hall; exact hu1 (funext hall)
      rw [eq_top_iff]; intro a _
      refine ⟨(a * (u1 k)⁻¹) • Pi.single k 1, ?_⟩
      change ((a * (u1 k)⁻¹) • Pi.single k 1) ⬝ᵥ u1 = a
      rw [smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul, mul_assoc, inv_mul_cancel₀ hk, mul_one]
    have hker_u : Module.finrank K (LinearMap.ker phi_u) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker phi_u
      rw [hsurj_u, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
      omega
    obtain ⟨k, hk⟩ : ∃ k, u1 k ≠ 0 := by by_contra hall; push Not at hall; exact hu1 (funext hall)
    let eW : LinearMap.ker phi_u ≃ₗ[K] W :=
      { toFun := fun w => ⟨outer u1 w.1, w.1, w.2, rfl⟩
        invFun := fun M => ⟨fun j => (u1 k)⁻¹ * M.1 k j, by
          rcases M.2 with ⟨w, hw, hM⟩
          change (fun j => (u1 k)⁻¹ * M.1 k j) ⬝ᵥ u1 = 0
          have heq : (fun j => (u1 k)⁻¹ * M.1 k j) = w := by
            ext j; rw [hM]; simp [outer, ← mul_assoc, inv_mul_cancel₀ hk]
          rw [heq]; exact hw⟩
        map_add' := fun w1 w2 => Subtype.ext (by ext i j; simp [outer, mul_add])
        map_smul' := fun r w => Subtype.ext (by ext i j; simp [outer]; ring)
        left_inv := fun w => Subtype.ext (by ext j; simp [outer, ← mul_assoc, inv_mul_cancel₀ hk])
        right_inv := fun M => Subtype.ext (by
          rcases M.2 with ⟨w, hw, hM⟩
          ext i j; dsimp only; rw [hM]; simp [outer, ← mul_assoc, mul_comm (u1 i), inv_mul_cancel₀ hk]) }
    rw [← eW.finrank_eq, hker_u]
  have hrn := LinearMap.finrank_range_add_finrank_ker phi
  rw [hrange_eq, hW_dim, hker_eq, Module.finrank_prod,
      finrank_centSub_rank1 ⟨u1, v1, hu1, hv1, rfl⟩,
      finrank_centSub_rank1 ⟨u1, v2, hu1, hv2, rfl⟩] at hrn
  omega

lemma mdim_outer_parallel_v {u1 u2 v1 : Fin 3 → K} (hv1 : v1 ≠ 0)
    (hli_u : LinearIndependent K ![u1, u2]) :
    mdim (outer u1 v1) (outer u2 v1) = 8 := by
  rw [← mdim_transpose, outer_transpose, outer_transpose]
  exact mdim_outer_parallel_u hv1 hli_u

lemma exists_extend_basis2 {u1 u2 : Fin 3 → K} (hli : LinearIndependent K ![u1, u2]) :
    ∃ u3 : Fin 3 → K, LinearIndependent K ![u1, u2, u3] := by
  set S : Submodule K (Fin 3 → K) := Submodule.span K (Set.range ![u1, u2])
  have hS_dim : Module.finrank K S = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hS_lt : S < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro heq
    rw [heq, finrank_top, Module.finrank_fin_fun] at hS_dim
    omega
  obtain ⟨u3, _, hu3⟩ := SetLike.exists_of_lt hS_lt
  refine ⟨u3, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 • u1 + c 1 • u2 + c 2 • u3 = 0 := by simpa [Fin.sum_univ_three] using hc
  have hc2 : c 2 = 0 := by
    by_contra h2
    have hu3_eq : u3 = (-(c 2)⁻¹ * c 0) • u1 + (-(c 2)⁻¹ * c 1) • u2 := by
      have h' : c 2 • u3 = -(c 0 • u1 + c 1 • u2) := eq_neg_of_add_eq_zero_right h0
      calc u3 = (c 2)⁻¹ • (c 2 • u3) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        _ = (c 2)⁻¹ • (-(c 0 • u1 + c 1 • u2)) := by rw [h']
        _ = (-(c 2)⁻¹ * c 0) • u1 + (-(c 2)⁻¹ * c 1) • u2 := by
            rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, neg_smul]
    have hmem : u3 ∈ S := by
      rw [hu3_eq]
      exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    exact hu3 hmem
  rw [hc2, zero_smul, add_zero] at h0
  rw [Fintype.linearIndependent_iff] at hli
  have h12 := hli ![c 0, c 1] (by simpa [Fin.sum_univ_two] using h0)
  intro i; fin_cases i
  · exact h12 0
  · exact h12 1
  · exact hc2

def mkMatCols (Ui : V K) (w1 w2 w3 : Fin 3 → K) : V K :=
  Matrix.of (fun i j => ![w1, w2, w3] j i) * Ui

def outerIndepParam (p q r s : K) : Submodule K (Fin 8 → K) where
  carrier := { t | r * t 2 + p * t 4 = 0 ∧ s * t 2 + p * t 5 = 0 ∧
    s * t 3 + q * t 5 = 0 ∧ r * t 3 + q * t 4 = 0 ∧ r * t 5 - s * t 4 = 0 }
  zero_mem' := by simp
  add_mem' := by
    rintro t1 t2 ⟨h1, h2, h3, h4, h5⟩ ⟨g1, g2, g3, g4, g5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply]; linear_combination h1 + g1
    · simp only [Pi.add_apply]; linear_combination h2 + g2
    · simp only [Pi.add_apply]; linear_combination h3 + g3
    · simp only [Pi.add_apply]; linear_combination h4 + g4
    · simp only [Pi.add_apply]; linear_combination h5 + g5
  smul_mem' := by
    rintro c t ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · linear_combination c * h1
    · linear_combination c * h2
    · linear_combination c * h3
    · linear_combination c * h4
    · linear_combination c * h5

lemma finrank_outerIndepParam (p q r s : K) (hpq_imp : r = 0 ∧ s = 0 → p ≠ 0 ∨ q ≠ 0) :
    Module.finrank K (outerIndepParam p q r s) = if r = 0 ∧ s = 0 then 6 else 5 := by
  split_ifs with hrs
  · rcases hrs with ⟨hr0, hs0⟩
    have hpq := hpq_imp ⟨hr0, hs0⟩
    let e6 : (Fin 6 → K) ≃ₗ[K] outerIndepParam p q r s :=
      { toFun := fun z => ⟨![z 0, z 1, z 2, z 3, 0, 0, z 4, z 5],
          ⟨by simp [hr0], by simp [hs0], by simp [hs0], by simp [hr0], by simp [hr0, hs0]⟩⟩
        invFun := fun t => ![t.1 0, t.1 1, t.1 2, t.1 3, t.1 6, t.1 7]
        map_add' := fun z1 z2 => Subtype.ext (by ext i; fin_cases i <;> simp)
        map_smul' := fun c z => Subtype.ext (by ext i; fin_cases i <;> simp)
        left_inv := fun z => by ext i; fin_cases i <;> simp
        right_inv := fun t => Subtype.ext (by
          rcases t.2 with ⟨h1, h2, h3, h4, _⟩
          have h1' : p * t.1 4 = 0 := by linear_combination h1 - t.1 2 * hr0
          have h2' : p * t.1 5 = 0 := by linear_combination h2 - t.1 2 * hs0
          have h3' : q * t.1 5 = 0 := by linear_combination h3 - t.1 3 * hs0
          have h4' : q * t.1 4 = 0 := by linear_combination h4 - t.1 3 * hr0
          have h40 : t.1 4 = 0 := by
            rcases hpq with hp | hq
            · exact (mul_eq_zero.mp h1').resolve_left hp
            · exact (mul_eq_zero.mp h4').resolve_left hq
          have h50 : t.1 5 = 0 := by
            rcases hpq with hp | hq
            · exact (mul_eq_zero.mp h2').resolve_left hp
            · exact (mul_eq_zero.mp h3').resolve_left hq
          ext i; fin_cases i
          · rfl
          · rfl
          · rfl
          · rfl
          · exact h40.symm
          · exact h50.symm
          · rfl
          · rfl) }
    rw [← e6.finrank_eq, Module.finrank_fin_fun]
  · by_cases hr : r ≠ 0
    · let e5 : (Fin 5 → K) ≃ₗ[K] outerIndepParam p q r s :=
        { toFun := fun z =>
            ⟨![z 0, z 1, -(p * r⁻¹) * z 2, -(q * r⁻¹) * z 2, z 2, (s * r⁻¹) * z 2, z 3, z 4],
              ⟨by change r * (-(p * r⁻¹) * z 2) + p * z 2 = 0; field_simp [hr]; ring,
               by change s * (-(p * r⁻¹) * z 2) + p * ((s * r⁻¹) * z 2) = 0; field_simp [hr]; ring,
               by change s * (-(q * r⁻¹) * z 2) + q * ((s * r⁻¹) * z 2) = 0; field_simp [hr]; ring,
               by change r * (-(q * r⁻¹) * z 2) + q * z 2 = 0; field_simp [hr]; ring,
               by change r * ((s * r⁻¹) * z 2) - s * z 2 = 0; field_simp [hr]; ring⟩⟩
          invFun := fun t => ![t.1 0, t.1 1, t.1 4, t.1 6, t.1 7]
          map_add' := fun z1 z2 => Subtype.ext (by ext i; fin_cases i <;> simp <;> ring)
          map_smul' := fun c z => Subtype.ext (by ext i; fin_cases i <;> simp <;> ring)
          left_inv := fun z => by ext i; fin_cases i <;> simp
          right_inv := fun t => Subtype.ext (by
            rcases t.2 with ⟨h1, _, _, h4, h5⟩
            ext i; fin_cases i
            · rfl
            · rfl
            · change -(p * r⁻¹) * t.1 4 = t.1 2; field_simp [hr]; linear_combination -h1
            · change -(q * r⁻¹) * t.1 4 = t.1 3; field_simp [hr]; linear_combination -h4
            · rfl
            · change (s * r⁻¹) * t.1 4 = t.1 5; field_simp [hr]; linear_combination -h5
            · rfl
            · rfl) }
      rw [← e5.finrank_eq, Module.finrank_fin_fun]
    · push Not at hr
      have hs : s ≠ 0 := by intro hs0; exact hrs ⟨hr, hs0⟩
      let e5 : (Fin 5 → K) ≃ₗ[K] outerIndepParam p q r s :=
        { toFun := fun z =>
            ⟨![z 0, z 1, -(p * s⁻¹) * z 2, -(q * s⁻¹) * z 2, (r * s⁻¹) * z 2, z 2, z 3, z 4],
              ⟨by change r * (-(p * s⁻¹) * z 2) + p * ((r * s⁻¹) * z 2) = 0; field_simp [hs]; ring,
               by change s * (-(p * s⁻¹) * z 2) + p * z 2 = 0; field_simp [hs]; ring,
               by change s * (-(q * s⁻¹) * z 2) + q * z 2 = 0; field_simp [hs]; ring,
               by change r * (-(q * s⁻¹) * z 2) + q * ((r * s⁻¹) * z 2) = 0; field_simp [hs]; ring,
               by change r * z 2 - s * ((r * s⁻¹) * z 2) = 0; field_simp [hs]; ring⟩⟩
          invFun := fun t => ![t.1 0, t.1 1, t.1 5, t.1 6, t.1 7]
          map_add' := fun z1 z2 => Subtype.ext (by ext i; fin_cases i <;> simp <;> ring)
          map_smul' := fun c z => Subtype.ext (by ext i; fin_cases i <;> simp <;> ring)
          left_inv := fun z => by ext i; fin_cases i <;> simp
          right_inv := fun t => Subtype.ext (by
            rcases t.2 with ⟨_, h2, h3, _, h5⟩
            ext i; fin_cases i
            · rfl
            · rfl
            · change -(p * s⁻¹) * t.1 5 = t.1 2; field_simp [hs]; linear_combination -h2
            · change -(q * s⁻¹) * t.1 5 = t.1 3; field_simp [hs]; linear_combination -h3
            · change (r * s⁻¹) * t.1 5 = t.1 4; field_simp [hs]; linear_combination h5
            · rfl
            · rfl
            · rfl) }
      rw [← e5.finrank_eq, Module.finrank_fin_fun]

set_option maxHeartbeats 400000 in
lemma mdim_outer_indep {u1 u2 v1 v2 : Fin 3 → K}
    (hli_u : LinearIndependent K ![u1, u2]) (hli_v : LinearIndependent K ![v1, v2]) :
    mdim (outer u1 v1) (outer u2 v2) = if v1 ⬝ᵥ u2 = 0 ∧ v2 ⬝ᵥ u1 = 0 then 6 else 5 := by
  have hu1 : u1 ≠ 0 := by
    intro h0; rw [Fintype.linearIndependent_iff] at hli_u
    exact one_ne_zero (hli_u ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0)
  have hu2 : u2 ≠ 0 := by
    intro h0; rw [Fintype.linearIndependent_iff] at hli_u
    exact one_ne_zero (hli_u ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
  have hv1 : v1 ≠ 0 := by
    intro h0; rw [Fintype.linearIndependent_iff] at hli_v
    exact one_ne_zero (hli_v ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0)
  have hv2 : v2 ≠ 0 := by
    intro h0; rw [Fintype.linearIndependent_iff] at hli_v
    exact one_ne_zero (hli_v ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
  obtain ⟨u3, hli_u3⟩ := exists_extend_basis2 hli_u
  obtain ⟨v3, hli_v3⟩ := exists_extend_basis2 hli_v
  obtain ⟨gu, hgu⟩ := unit_of_cols_li u1 u2 u3 hli_u3
  obtain ⟨gv, hgv⟩ := unit_of_cols_li v1 v2 v3 hli_v3
  set U : V K := (gu : V K)
  set Ui : V K := ((gu⁻¹ : (V K)ˣ) : V K)
  set Vt : V K := (gv : V K)ᵀ
  set Vti : V K := ((gv⁻¹ : (V K)ˣ) : V K)ᵀ
  have hU_inv : U * Ui = 1 := Units.mul_inv gu
  have hUi_inv : Ui * U = 1 := Units.inv_mul gu
  have hVt_inv : Vt * Vti = 1 := by
    calc Vt * Vti = (((gv⁻¹ : (V K)ˣ) : V K) * (gv : V K))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (1 : V K)ᵀ := by rw [Units.inv_mul]
      _ = 1 := Matrix.transpose_one
  have hVti_inv : Vti * Vt = 1 := by
    calc Vti * Vt = ((gv : V K) * ((gv⁻¹ : (V K)ˣ) : V K))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (1 : V K)ᵀ := by rw [Units.mul_inv]
      _ = 1 := Matrix.transpose_one
  -- Helper: U *ᵥ e_j = ![u1, u2, u3] j, and Vt *ᵥ w = ![v1 ⬝ w, v2 ⬝ w, v3 ⬝ w]
  have hU_col : ∀ j : Fin 3, U.mulVec (Pi.single j 1) = ![u1, u2, u3] j := by
    intro j; ext i
    simp [U, hgu, Matrix.mulVec, dotProduct_single]
  have hVt_mulVec : ∀ w : Fin 3 → K, Vt.mulVec w = ![v1 ⬝ᵥ w, v2 ⬝ᵥ w, v3 ⬝ᵥ w] := by
    intro w; ext i
    fin_cases i <;> simp [Vt, hgv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  -- Dual rows of Ui: p_j = row j of Ui satisfies p_j ⬝ u_k = δ_{jk}
  set p0 : Fin 3 → K := fun i => Ui 0 i
  set p1 : Fin 3 → K := fun i => Ui 1 i
  have hp_dot : ∀ (k : Fin 3), p0 ⬝ᵥ ![u1, u2, u3] k = (if k = 0 then 1 else 0) ∧
      p1 ⬝ᵥ ![u1, u2, u3] k = (if k = 1 then 1 else 0) := by
    intro k
    have h0k := congrFun (congrFun hUi_inv 0) k
    have h1k := congrFun (congrFun hUi_inv 1) k
    simp only [Matrix.mul_apply, Matrix.one_apply, U, hgu, Matrix.of_apply] at h0k h1k
    constructor
    · simpa [p0, dotProduct, eq_comm] using h0k
    · simpa [p1, dotProduct, eq_comm] using h1k
  have hp0_u1 : p0 ⬝ᵥ u1 = 1 := by simpa using (hp_dot 0).1
  have hp0_u2 : p0 ⬝ᵥ u2 = 0 := by simpa using (hp_dot 1).1
  have hp1_u1 : p1 ⬝ᵥ u1 = 0 := by simpa using (hp_dot 0).2
  have hp1_u2 : p1 ⬝ᵥ u2 = 1 := by simpa using (hp_dot 1).2
  -- Dual cols of Vti: q_k = col k of Vti satisfies v_j ⬝ q_k = δ_{jk}
  set q0 : Fin 3 → K := fun i => Vti i 0
  set q1 : Fin 3 → K := fun i => Vti i 1
  have hq_dot : ∀ (j : Fin 3), ![v1, v2, v3] j ⬝ᵥ q0 = (if j = 0 then 1 else 0) ∧
      ![v1, v2, v3] j ⬝ᵥ q1 = (if j = 1 then 1 else 0) := by
    intro j
    have hj0 := congrFun (congrFun hVt_inv j) 0
    have hj1 := congrFun (congrFun hVt_inv j) 1
    simp only [Matrix.mul_apply, Matrix.one_apply, Vt, hgv, Matrix.transpose_apply, Matrix.of_apply] at hj0 hj1
    constructor
    · simpa [q0, dotProduct] using hj0
    · simpa [q1, dotProduct] using hj1
  have hv1_q0 : v1 ⬝ᵥ q0 = 1 := by simpa using (hq_dot 0).1
  have hv1_q1 : v1 ⬝ᵥ q1 = 0 := by simpa using (hq_dot 0).2
  have hv2_q0 : v2 ⬝ᵥ q0 = 0 := by simpa using (hq_dot 1).1
  have hv2_q1 : v2 ⬝ᵥ q1 = 1 := by simpa using (hq_dot 1).2
  -- Parameters p = v1⬝u1, q = v2⬝u2, r = v1⬝u2, s = v2⬝u1
  set p : K := v1 ⬝ᵥ u1
  set q : K := v2 ⬝ᵥ u2
  set r : K := v1 ⬝ᵥ u2
  set s : K := v2 ⬝ᵥ u1
  let P : Submodule K (Fin 8 → K) := outerIndepParam p q r s
  -- Helper: build matrix from its action on ![u1, u2, u3]
  have hmkMat_u : ∀ (w1 w2 w3 : Fin 3 → K) (k : Fin 3),
      (mkMatCols Ui w1 w2 w3).mulVec (![u1, u2, u3] k) = ![w1, w2, w3] k := by
    intro w1 w2 w3 k
    rw [← hU_col k]
    dsimp [mkMatCols]
    rw [Matrix.mulVec_mulVec, mul_assoc, hUi_inv, mul_one]
    ext i; simp [Matrix.mulVec, dotProduct_single]
  have hmkMat_u0 : ∀ w1 w2 w3 : Fin 3 → K, (mkMatCols Ui w1 w2 w3).mulVec u1 = w1 := fun w1 w2 w3 => hmkMat_u w1 w2 w3 0
  have hmkMat_u1 : ∀ w1 w2 w3 : Fin 3 → K, (mkMatCols Ui w1 w2 w3).mulVec u2 = w2 := fun w1 w2 w3 => hmkMat_u w1 w2 w3 1
  have hmkMat_u2 : ∀ w1 w2 w3 : Fin 3 → K, (mkMatCols Ui w1 w2 w3).mulVec u3 = w3 := fun w1 w2 w3 => hmkMat_u w1 w2 w3 2
  have hLR_decomp : ∀ (C D : V K),
      outer u1 v1 * D - D * outer u1 v1 = C * outer u2 v2 - outer u2 v2 * C →
      v1 ᵥ* D = (p0 ⬝ᵥ D.mulVec u1) • v1 + (p0 ⬝ᵥ C.mulVec u2) • v2 ∧
      v2 ᵥ* C = (p1 ⬝ᵥ D.mulVec u1) • v1 + (p1 ⬝ᵥ C.mulVec u2) • v2 ∧
      D.mulVec u1 = (p0 ⬝ᵥ D.mulVec u1) • u1 + (p1 ⬝ᵥ D.mulVec u1) • u2 ∧
      C.mulVec u2 = (p0 ⬝ᵥ C.mulVec u2) • u1 + (p1 ⬝ᵥ C.mulVec u2) • u2 := by
    intro C D hman
    rw [outer_mul, mul_outer, mul_outer, outer_mul] at hman
    have hLR : outer u1 (v1 ᵥ* D) + outer u2 (v2 ᵥ* C) =
        outer (D.mulVec u1) v1 + outer (C.mulVec u2) v2 := by
      ext i j; have hij := congrFun (congrFun hman i) j
      simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢; linear_combination hij
    have hv1D : v1 ᵥ* D = (p0 ⬝ᵥ D.mulVec u1) • v1 + (p0 ⬝ᵥ C.mulVec u2) • v2 := by
      ext j
      have h := congrFun (congrArg (fun M : V K => p0 ᵥ* M) hLR) j
      simp only [Matrix.vecMul, Matrix.add_apply, outer, Matrix.of_apply,
        dotProduct, Fin.sum_univ_three] at h
      have h00 := hp0_u1; have h01 := hp0_u2
      simp only [dotProduct, Fin.sum_univ_three] at h00 h01
      simp only [Matrix.vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]
      linear_combination h - (v1 0 * D 0 j + v1 1 * D 1 j + v1 2 * D 2 j) * h00 -
        (v2 0 * C 0 j + v2 1 * C 1 j + v2 2 * C 2 j) * h01
    have hv2C : v2 ᵥ* C = (p1 ⬝ᵥ D.mulVec u1) • v1 + (p1 ⬝ᵥ C.mulVec u2) • v2 := by
      ext j
      have h := congrFun (congrArg (fun M : V K => p1 ᵥ* M) hLR) j
      simp only [Matrix.vecMul, Matrix.add_apply, outer, Matrix.of_apply,
        dotProduct, Fin.sum_univ_three] at h
      have h10 := hp1_u1; have h11 := hp1_u2
      simp only [dotProduct, Fin.sum_univ_three] at h10 h11
      simp only [Matrix.vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]
      linear_combination h - (v1 0 * D 0 j + v1 1 * D 1 j + v1 2 * D 2 j) * h10 -
        (v2 0 * C 0 j + v2 1 * C 1 j + v2 2 * C 2 j) * h11
    have hDu1 : D.mulVec u1 = (p0 ⬝ᵥ D.mulVec u1) • u1 + (p1 ⬝ᵥ D.mulVec u1) • u2 := by
      ext i
      have h := congrFun (congrArg (fun M : V K => M.mulVec q0) hLR) i
      simp only [Matrix.mulVec, Matrix.add_apply, outer, Matrix.of_apply,
        dotProduct, Fin.sum_univ_three] at h
      have hq00 := hv1_q0; have hq10 := hv2_q0
      simp only [dotProduct, Fin.sum_univ_three] at hq00 hq10
      have hv1Dq0 : (v1 ᵥ* D) ⬝ᵥ q0 = p0 ⬝ᵥ D.mulVec u1 := by
        rw [hv1D, add_dotProduct, smul_dotProduct, smul_dotProduct, hv1_q0, hv2_q0]; simp
      have hv2Cq0 : (v2 ᵥ* C) ⬝ᵥ q0 = p1 ⬝ᵥ D.mulVec u1 := by
        rw [hv2C, add_dotProduct, smul_dotProduct, smul_dotProduct, hv1_q0, hv2_q0]; simp
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hv1Dq0 hv2Cq0 h ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination -h - (D i 0 * u1 0 + D i 1 * u1 1 + D i 2 * u1 2) * hq00 -
        (C i 0 * u2 0 + C i 1 * u2 1 + C i 2 * u2 2) * hq10 + u1 i * hv1Dq0 + u2 i * hv2Cq0
    have hCu2 : C.mulVec u2 = (p0 ⬝ᵥ C.mulVec u2) • u1 + (p1 ⬝ᵥ C.mulVec u2) • u2 := by
      ext i
      have h := congrFun (congrArg (fun M : V K => M.mulVec q1) hLR) i
      simp only [Matrix.mulVec, Matrix.add_apply, outer, Matrix.of_apply,
        dotProduct, Fin.sum_univ_three] at h
      have hq01 := hv1_q1; have hq11 := hv2_q1
      simp only [dotProduct, Fin.sum_univ_three] at hq01 hq11
      have hv1Dq1 : (v1 ᵥ* D) ⬝ᵥ q1 = p0 ⬝ᵥ C.mulVec u2 := by
        rw [hv1D, add_dotProduct, smul_dotProduct, smul_dotProduct, hv1_q1, hv2_q1]; simp
      have hv2Cq1 : (v2 ᵥ* C) ⬝ᵥ q1 = p1 ⬝ᵥ C.mulVec u2 := by
        rw [hv2C, add_dotProduct, smul_dotProduct, smul_dotProduct, hv1_q1, hv2_q1]; simp
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at hv1Dq1 hv2Cq1 h ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linear_combination -h - (D i 0 * u1 0 + D i 1 * u1 1 + D i 2 * u1 2) * hq01 -
        (C i 0 * u2 0 + C i 1 * u2 1 + C i 2 * u2 2) * hq11 + u1 i * hv1Dq1 + u2 i * hv2Cq1
    exact ⟨hv1D, hv2C, hDu1, hCu2⟩
  have hmat_eq_of_u : ∀ X Y : V K,
      X.mulVec u1 = Y.mulVec u1 → X.mulVec u2 = Y.mulVec u2 → X.mulVec u3 = Y.mulVec u3 → X = Y := by
    intro X Y h1 h2 h3
    have hXU : X * U = Y * U := by
      ext i j
      have hj : (X * U).mulVec (Pi.single j 1) = (Y * U).mulVec (Pi.single j 1) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_col j]
        fin_cases j
        · exact h1
        · exact h2
        · exact h3
      have hij := congrFun hj i
      simpa [Matrix.mulVec, dotProduct_single] using hij
    calc X = X * (U * Ui) := by rw [hU_inv, mul_one]
      _ = (X * U) * Ui := by rw [mul_assoc]
      _ = (Y * U) * Ui := by rw [hXU]
      _ = Y * (U * Ui) := by rw [mul_assoc]
      _ = Y := by rw [hU_inv, mul_one]
  -- Helper: vecMul equality checked on ![u1, u2, u3]
  have hvec_eq_of_u : ∀ y1 y2 : Fin 3 → K,
      y1 ⬝ᵥ u1 = y2 ⬝ᵥ u1 → y1 ⬝ᵥ u2 = y2 ⬝ᵥ u2 → y1 ⬝ᵥ u3 = y2 ⬝ᵥ u3 → y1 = y2 := by
    intro y1 y2 h1 h2 h3
    have hyU : y1 ᵥ* U = y2 ᵥ* U := by
      ext j
      have : (y1 ᵥ* U) j = y1 ⬝ᵥ ![u1, u2, u3] j := by
        simp [Matrix.vecMul, dotProduct, U, hgu]
      have : (y2 ᵥ* U) j = y2 ⬝ᵥ ![u1, u2, u3] j := by
        simp [Matrix.vecMul, dotProduct, U, hgu]
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, U, hgu] at * <;> assumption
    calc y1 = (y1 ᵥ* U) ᵥ* Ui := by rw [Matrix.vecMul_vecMul, hU_inv, Matrix.vecMul_one]
      _ = (y2 ᵥ* U) ᵥ* Ui := by rw [hyU]
      _ = y2 := by rw [Matrix.vecMul_vecMul, hU_inv, Matrix.vecMul_one]
  -- LinearEquiv P ≃ₗ[K] maninSub (outer u1 v1) (outer u2 v2)
  let e : P ≃ₗ[K] maninSub (outer u1 v1) (outer u2 v2) :=
    { toFun := fun t =>
        let α := t.1 0; let β := t.1 1; let x := t.1 2; let y := t.1 3
        let b := t.1 4; let c := t.1 5; let γ1 := t.1 6; let γ2 := t.1 7
        let wC3 := Vti.mulVec ![α * (v1 ⬝ᵥ u3), c * (v1 ⬝ᵥ u3) + (α + x) * (v2 ⬝ᵥ u3), γ1]
        let wD3 := Vti.mulVec ![b * (v2 ⬝ᵥ u3) + (β + y) * (v1 ⬝ᵥ u3), β * (v2 ⬝ᵥ u3), γ2]
        let C := mkMatCols Ui (α • u1) (b • u1 + (α + x) • u2) wC3
        let D := mkMatCols Ui ((β + y) • u1 + c • u2) (β • u2) wD3
        ⟨(C, D), by
          rcases t.2 with ⟨he1, he2, he3, he4, he5⟩
          have hCu1 : C.mulVec u1 = α • u1 := hmkMat_u _ _ _ 0
          have hCu2 : C.mulVec u2 = b • u1 + (α + x) • u2 := hmkMat_u _ _ _ 1
          have hCu3 : C.mulVec u3 = wC3 := hmkMat_u _ _ _ 2
          have hDu1 : D.mulVec u1 = (β + y) • u1 + c • u2 := hmkMat_u _ _ _ 0
          have hDu2 : D.mulVec u2 = β • u2 := hmkMat_u _ _ _ 1
          have hDu3 : D.mulVec u3 = wD3 := hmkMat_u _ _ _ 2
          have hwC3 : v1 ⬝ᵥ wC3 = α * (v1 ⬝ᵥ u3) ∧ v2 ⬝ᵥ wC3 = c * (v1 ⬝ᵥ u3) + (α + x) * (v2 ⬝ᵥ u3) := by
            have h := hVt_mulVec wC3
            have h' : Vt.mulVec wC3 = ![α * (v1 ⬝ᵥ u3), c * (v1 ⬝ᵥ u3) + (α + x) * (v2 ⬝ᵥ u3), γ1] := by
              dsimp [wC3]; rw [Matrix.mulVec_mulVec, hVt_inv, Matrix.one_mulVec]
            rw [h'] at h
            exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩
          have hwD3 : v1 ⬝ᵥ wD3 = b * (v2 ⬝ᵥ u3) + (β + y) * (v1 ⬝ᵥ u3) ∧ v2 ⬝ᵥ wD3 = β * (v2 ⬝ᵥ u3) := by
            have h := hVt_mulVec wD3
            have h' : Vt.mulVec wD3 = ![b * (v2 ⬝ᵥ u3) + (β + y) * (v1 ⬝ᵥ u3), β * (v2 ⬝ᵥ u3), γ2] := by
              dsimp [wD3]; rw [Matrix.mulVec_mulVec, hVt_inv, Matrix.one_mulVec]
            rw [h'] at h
            exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩
          have hv1C : v1 ᵥ* C = α • v1 := by
            apply hvec_eq_of_u
            · rw [vecMul_dotProduct_eq, hCu1, dotProduct_smul, smul_dotProduct]
            · simp only [vecMul_dotProduct_eq, hCu2, dotProduct_add, dotProduct_smul,
                smul_dotProduct, smul_eq_mul]
              linear_combination he1
            · rw [vecMul_dotProduct_eq, hCu3, hwC3.1, smul_dotProduct, smul_eq_mul]
          have hv2C : v2 ᵥ* C = c • v1 + (α + x) • v2 := by
            apply hvec_eq_of_u
            · simp only [vecMul_dotProduct_eq, hCu1, dotProduct_smul, add_dotProduct,
                smul_dotProduct, smul_eq_mul]
              linear_combination -he2
            · simp only [vecMul_dotProduct_eq, hCu2, dotProduct_add, dotProduct_smul,
                add_dotProduct, smul_dotProduct, smul_eq_mul]
              linear_combination -he5
            · rw [vecMul_dotProduct_eq, hCu3, hwC3.2, add_dotProduct, smul_dotProduct,
                smul_dotProduct, smul_eq_mul, smul_eq_mul]
          have hv2D : v2 ᵥ* D = β • v2 := by
            apply hvec_eq_of_u
            · simp only [vecMul_dotProduct_eq, hDu1, dotProduct_add, dotProduct_smul,
                smul_dotProduct, smul_eq_mul]
              linear_combination he3
            · rw [vecMul_dotProduct_eq, hDu2, dotProduct_smul, smul_dotProduct]
            · rw [vecMul_dotProduct_eq, hDu3, hwD3.2, smul_dotProduct, smul_eq_mul]
          have hv1D : v1 ᵥ* D = (β + y) • v1 + b • v2 := by
            apply hvec_eq_of_u
            · simp only [vecMul_dotProduct_eq, hDu1, dotProduct_add, dotProduct_smul,
                add_dotProduct, smul_dotProduct, smul_eq_mul]
              linear_combination he5
            · simp only [vecMul_dotProduct_eq, hDu2, dotProduct_smul, add_dotProduct,
                smul_dotProduct, smul_eq_mul]
              linear_combination -he4
            · rw [vecMul_dotProduct_eq, hDu3, hwD3.1, add_dotProduct, smul_dotProduct,
                smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
          refine ⟨(mem_centSub_outer hu1 hv1 C).mpr ⟨α, hCu1, hv1C⟩,
                  (mem_centSub_outer hu2 hv2 D).mpr ⟨β, hDu2, hv2D⟩, ?_⟩
          rw [outer_mul, mul_outer, mul_outer, outer_mul, hv1D, hDu1, hCu2, hv2C]
          ext i j
          simp only [Matrix.sub_apply, outer, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring⟩
      invFun := fun cd =>
        let C := cd.1.1; let D := cd.1.2
        let α := p0 ⬝ᵥ C.mulVec u1
        let β := p1 ⬝ᵥ D.mulVec u2
        let a := p0 ⬝ᵥ D.mulVec u1
        let b := p0 ⬝ᵥ C.mulVec u2
        let c := p1 ⬝ᵥ D.mulVec u1
        let d := p1 ⬝ᵥ C.mulVec u2
        let γ1 := v3 ⬝ᵥ C.mulVec u3
        let γ2 := v3 ⬝ᵥ D.mulVec u3
        ⟨![α, β, d - α, a - β, b, c, γ1, γ2], by
          rcases cd.2 with ⟨hC, hD, hman⟩
          obtain ⟨α0, hCu1, hv1C⟩ := (mem_centSub_outer hu1 hv1 C).mp hC
          obtain ⟨β0, hDu2, hv2D⟩ := (mem_centSub_outer hu2 hv2 D).mp hD
          have hα : α = α0 := by
            dsimp [α]; rw [hCu1, dotProduct_smul, hp0_u1]; simp
          have hβ : β = β0 := by
            dsimp [β]; rw [hDu2, dotProduct_smul, hp1_u2]; simp
          obtain ⟨hv1D, hv2C, hDu1, hCu2⟩ := hLR_decomp C D hman
          have hC12 : (v1 ᵥ* C) ⬝ᵥ u2 = v1 ⬝ᵥ C.mulVec u2 := vecMul_dotProduct_eq v1 C u2
          rw [hv1C, hCu2, ← hα, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul] at hC12
          have hC21 : (v2 ᵥ* C) ⬝ᵥ u1 = v2 ⬝ᵥ C.mulVec u1 := vecMul_dotProduct_eq v2 C u1
          rw [hv2C, hCu1, ← hα, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul] at hC21
          have hC22 : (v2 ᵥ* C) ⬝ᵥ u2 = v2 ⬝ᵥ C.mulVec u2 := vecMul_dotProduct_eq v2 C u2
          rw [hv2C, hCu2] at hC22
          simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
            smul_eq_mul, hp1_u1, hp1_u2] at hC22
          have hD21 : (v2 ᵥ* D) ⬝ᵥ u1 = v2 ⬝ᵥ D.mulVec u1 := vecMul_dotProduct_eq v2 D u1
          rw [hv2D, hDu1, ← hβ, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul] at hD21
          have hD12 : (v1 ᵥ* D) ⬝ᵥ u2 = v1 ⬝ᵥ D.mulVec u2 := vecMul_dotProduct_eq v1 D u2
          rw [hv1D, hDu2, ← hβ, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul] at hD12
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
            linear_combination -hC12
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
            linear_combination hC21
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
            linear_combination -hD21
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
            linear_combination hD12
          · change r * c - s * b = 0
            dsimp only [r, s, b, c]
            linear_combination hC22⟩
      map_add' := fun t1 t2 => by
        apply Subtype.ext; apply Prod.ext
        · apply hmat_eq_of_u
          · simp only [Submodule.coe_add, Prod.fst_add, Matrix.add_mulVec, hmkMat_u0, Pi.add_apply, add_smul]
          · simp only [Submodule.coe_add, Prod.fst_add, Matrix.add_mulVec, hmkMat_u1, Pi.add_apply, add_smul]; abel
          · simp only [Submodule.coe_add, Prod.fst_add, Matrix.add_mulVec, hmkMat_u2, Pi.add_apply, ← Matrix.mulVec_add]
            congr 1; ext i; fin_cases i <;> simp <;> ring
        · apply hmat_eq_of_u
          · simp only [Submodule.coe_add, Prod.snd_add, Matrix.add_mulVec, hmkMat_u0, Pi.add_apply, add_smul]; abel
          · simp only [Submodule.coe_add, Prod.snd_add, Matrix.add_mulVec, hmkMat_u1, Pi.add_apply, add_smul]
          · simp only [Submodule.coe_add, Prod.snd_add, Matrix.add_mulVec, hmkMat_u2, Pi.add_apply, ← Matrix.mulVec_add]
            congr 1; ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun k t => by
        apply Subtype.ext; apply Prod.ext
        · apply hmat_eq_of_u
          · simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, RingHom.id_apply,
              Matrix.smul_mulVec, hmkMat_u0, Pi.smul_apply, smul_eq_mul, smul_smul]
          · simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, RingHom.id_apply,
              Matrix.smul_mulVec, hmkMat_u1, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, mul_add]
          · simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, RingHom.id_apply,
              Matrix.smul_mulVec, hmkMat_u2, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_smul]
            congr 1; ext i; fin_cases i <;> simp <;> ring
        · apply hmat_eq_of_u
          · simp only [Submodule.coe_smul_of_tower, Prod.smul_snd, RingHom.id_apply,
              Matrix.smul_mulVec, hmkMat_u0, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, mul_add]
          · simp only [Submodule.coe_smul_of_tower, Prod.smul_snd, RingHom.id_apply,
              Matrix.smul_mulVec, hmkMat_u1, Pi.smul_apply, smul_eq_mul, smul_smul]
          · simp only [Submodule.coe_smul_of_tower, Prod.smul_snd, RingHom.id_apply,
              Matrix.smul_mulVec, hmkMat_u2, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_smul]
            congr 1; ext i; fin_cases i <;> simp <;> ring
      left_inv := fun t => by
        apply Subtype.ext; ext i
        have hVt3 : ∀ a1 a2 a3 : K, v3 ⬝ᵥ Vti.mulVec ![a1, a2, a3] = a3 := by
          intro a1 a2 a3
          have h := hVt_mulVec (Vti.mulVec ![a1, a2, a3])
          rw [Matrix.mulVec_mulVec, hVt_inv, Matrix.one_mulVec] at h
          exact (congrFun h 2).symm
        fin_cases i
        · dsimp only; simp [hmkMat_u0, dotProduct_smul, hp0_u1]
        · dsimp only; simp [hmkMat_u1, dotProduct_smul, hp1_u2]
        · dsimp only; simp [hmkMat_u0, hmkMat_u1, dotProduct_add, dotProduct_smul, hp0_u1, hp1_u1, hp1_u2]
        · dsimp only; simp [hmkMat_u0, hmkMat_u1, dotProduct_add, dotProduct_smul, hp0_u1, hp0_u2, hp1_u2]
        · dsimp only; simp [hmkMat_u1, dotProduct_add, dotProduct_smul, hp0_u1, hp0_u2]
        · dsimp only; simp [hmkMat_u0, dotProduct_add, dotProduct_smul, hp1_u1, hp1_u2]
        · dsimp only; simp [hmkMat_u2, hVt3]
        · dsimp only; simp [hmkMat_u2, hVt3]
      right_inv := fun cd => by
        apply Subtype.ext; apply Prod.ext
        · rcases cd.2 with ⟨hC, hD, hman⟩
          obtain ⟨α0, hCu1, hv1C⟩ := (mem_centSub_outer hu1 hv1 cd.1.1).mp hC
          have hα : p0 ⬝ᵥ cd.1.1.mulVec u1 = α0 := by
            rw [hCu1, dotProduct_smul, hp0_u1]; simp
          obtain ⟨_, hv2C, _, hCu2⟩ := hLR_decomp cd.1.1 cd.1.2 hman
          apply hmat_eq_of_u
          · simp only [hmkMat_u0, Matrix.cons_val_zero]; rw [hα, hCu1]
          · simp only [hmkMat_u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, add_sub_cancel]
            exact hCu2.symm
          · simp only [hmkMat_u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, add_sub_cancel]
            have hVt_eq : Vt.mulVec (cd.1.1.mulVec u3) =
                ![(p0 ⬝ᵥ cd.1.1.mulVec u1) * (v1 ⬝ᵥ u3),
                  (p1 ⬝ᵥ cd.1.2.mulVec u1) * (v1 ⬝ᵥ u3) + (p1 ⬝ᵥ cd.1.1.mulVec u2) * (v2 ⬝ᵥ u3),
                  v3 ⬝ᵥ cd.1.1.mulVec u3] := by
              rw [hVt_mulVec]
              ext k; fin_cases k
              · change v1 ⬝ᵥ cd.1.1.mulVec u3 = (p0 ⬝ᵥ cd.1.1.mulVec u1) * (v1 ⬝ᵥ u3)
                rw [← vecMul_dotProduct_eq, hv1C, hα, smul_dotProduct, smul_eq_mul]
              · change v2 ⬝ᵥ cd.1.1.mulVec u3 =
                  (p1 ⬝ᵥ cd.1.2.mulVec u1) * (v1 ⬝ᵥ u3) + (p1 ⬝ᵥ cd.1.1.mulVec u2) * (v2 ⬝ᵥ u3)
                rw [← vecMul_dotProduct_eq, hv2C, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
              · rfl
            rw [← hVt_eq, Matrix.mulVec_mulVec, hVti_inv, Matrix.one_mulVec]
        · rcases cd.2 with ⟨hC, hD, hman⟩
          obtain ⟨β0, hDu2, hv2D⟩ := (mem_centSub_outer hu2 hv2 cd.1.2).mp hD
          have hβ : p1 ⬝ᵥ cd.1.2.mulVec u2 = β0 := by
            rw [hDu2, dotProduct_smul, hp1_u2]; simp
          obtain ⟨hv1D, _, hDu1, _⟩ := hLR_decomp cd.1.1 cd.1.2 hman
          apply hmat_eq_of_u
          · simp only [hmkMat_u0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, add_sub_cancel]
            exact hDu1.symm
          · simp only [hmkMat_u1, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hβ, hDu2]
          · simp only [hmkMat_u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, add_sub_cancel]
            have hVt_eq : Vt.mulVec (cd.1.2.mulVec u3) =
                ![(p0 ⬝ᵥ cd.1.1.mulVec u2) * (v2 ⬝ᵥ u3) + (p0 ⬝ᵥ cd.1.2.mulVec u1) * (v1 ⬝ᵥ u3),
                  (p1 ⬝ᵥ cd.1.2.mulVec u2) * (v2 ⬝ᵥ u3),
                  v3 ⬝ᵥ cd.1.2.mulVec u3] := by
              rw [hVt_mulVec]
              ext k; fin_cases k
              · change v1 ⬝ᵥ cd.1.2.mulVec u3 =
                  (p0 ⬝ᵥ cd.1.1.mulVec u2) * (v2 ⬝ᵥ u3) + (p0 ⬝ᵥ cd.1.2.mulVec u1) * (v1 ⬝ᵥ u3)
                rw [← vecMul_dotProduct_eq, hv1D, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
              · change v2 ⬝ᵥ cd.1.2.mulVec u3 = (p1 ⬝ᵥ cd.1.2.mulVec u2) * (v2 ⬝ᵥ u3)
                rw [← vecMul_dotProduct_eq, hv2D, hβ, smul_dotProduct, smul_eq_mul]
              · rfl
            rw [← hVt_eq, Matrix.mulVec_mulVec, hVti_inv, Matrix.one_mulVec] }
  rw [show mdim (outer u1 v1) (outer u2 v2) = Module.finrank K P from e.finrank_eq.symm]
  clear e
  apply finrank_outerIndepParam p q r s
  rintro ⟨hr0, hs0⟩
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨hp0, hq0⟩
  let psi : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun x => ![v1 ⬝ᵥ x, v2 ⬝ᵥ x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hker_le : Module.finrank K (LinearMap.ker psi) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker psi
    have hrange_eq : Module.finrank K (LinearMap.range psi) = 2 := by
      have hsurj : LinearMap.range psi = ⊤ := by
        rw [eq_top_iff]; intro y _
        refine ⟨y 0 • q0 + y 1 • q1, ?_⟩
        ext i; fin_cases i
        · simp [psi, dotProduct_add, dotProduct_smul, hv1_q0, hv1_q1]
        · simp [psi, dotProduct_add, dotProduct_smul, hv2_q0, hv2_q1]
      rw [hsurj, finrank_top, Module.finrank_fin_fun]
    rw [hrange_eq, Module.finrank_fin_fun] at hrn
    omega
  have hspan_le : Submodule.span K (Set.range ![u1, u2]) ≤ LinearMap.ker psi := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · ext j; fin_cases j <;> simp [psi, show v1 ⬝ᵥ u1 = 0 from hp0, show v2 ⬝ᵥ u1 = 0 from hs0]
    · ext j; fin_cases j <;> simp [psi, show v1 ⬝ᵥ u2 = 0 from hr0, show v2 ⬝ᵥ u2 = 0 from hq0]
  have h2 := Submodule.finrank_mono hspan_le
  rw [finrank_span_eq_card hli_u, Fintype.card_fin] at h2
  omega

lemma outer_sq (u v : Fin 3 → K) : outer u v ^ 2 = (v ⬝ᵥ u) • outer u v := by
  ext i j
  simp only [sq, Matrix.mul_apply, Matrix.smul_apply, outer, Matrix.of_apply, dotProduct,
    smul_eq_mul, Fin.sum_univ_three]
  ring

lemma mdim_regular_deg2 {A B : V K} (hA : IsRegular A) (hB : IsDeg2 B) :
    mdim A B = 3 + Module.finrank K (centSub A ⊓ centSub B : Submodule K (V K)) := by
  rcases hB with ⟨lam, u, v, hu, hv, hP⟩
  set P : V K := outer u v
  have hB_eq : B = P + lam • (1 : V K) := by rw [← hP]; abel
  have hcent_eq : centSub B = centSub P := by
    rw [hB_eq, add_comm, centSub_shift]
  rw [hB_eq, mdim_shift_right, ← hB_eq, hcent_eq]
  let phi : (centSub A × centSub P) →ₗ[K] V K :=
    { toFun := fun p => (A * p.2.1 - p.2.1 * A) - (p.1.1 * P - P * p.1.1)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add, add_mul]; abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, RingHom.id_apply,
          mul_smul_comm, smul_mul_assoc, smul_sub] }
  have hker_phi : Module.finrank K (LinearMap.ker phi) = mdim A P := by
    let e : LinearMap.ker phi ≃ₗ[K] maninSub A P :=
      { toFun := fun x => ⟨(x.1.1.1, x.1.2.1), x.1.1.2, x.1.2.2, sub_eq_zero.mp x.2⟩
        invFun := fun x => ⟨(⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2.1⟩), sub_eq_zero.mpr x.2.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  let psi : centSub P →ₗ[K] V K :=
    { toFun := fun D => A * D.1 - D.1 * A
      map_add' := fun D1 D2 => by simp only [Submodule.coe_add, mul_add, add_mul]; abel
      map_smul' := fun r D => by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub] }
  have hker_psi : Module.finrank K (LinearMap.ker psi) =
      Module.finrank K (centSub A ⊓ centSub P : Submodule K (V K)) := by
    let e : LinearMap.ker psi ≃ₗ[K] (centSub A ⊓ centSub P : Submodule K (V K)) :=
      { toFun := fun D => ⟨D.1.1, sub_eq_zero.mp D.2, D.1.2⟩
        invFun := fun D => ⟨⟨D.1, D.2.2⟩, sub_eq_zero.mpr D.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrange_eq : LinearMap.range phi = LinearMap.range psi := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨C, hC⟩, ⟨D, hD⟩⟩, rfl⟩
      obtain ⟨c0, c1, c2, rfl⟩ := (centralizer_regular hA C).mp hC
      set t : K := v ⬝ᵥ u
      have hP2 : P * P = t • P := by simpa [sq] using outer_sq u v
      have hD1_mem : P ∈ centSub P := by change P * P = P * P; rfl
      have hD2_mem : A * P + P * A - t • A ∈ centSub P := by
        change P * (A * P + P * A - t • A) = (A * P + P * A - t • A) * P
        simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          mul_assoc, hP2]
        rw [← mul_assoc P P A, hP2, smul_mul_assoc]
        abel
      refine ⟨⟨D - c1 • P - c2 • (A * P + P * A - t • A),
        (centSub P).sub_mem ((centSub P).sub_mem hD ((centSub P).smul_mem c1 hD1_mem))
          ((centSub P).smul_mem c2 hD2_mem)⟩, ?_⟩
      change A * (D - c1 • P - c2 • (A * P + P * A - t • A)) -
          (D - c1 • P - c2 • (A * P + P * A - t • A)) * A =
        (A * D - D * A) - ((c0 • (1 : V K) + c1 • A + c2 • A ^ 2) * P -
          P * (c0 • (1 : V K) + c1 • A + c2 • A ^ 2))
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        one_mul, mul_one, sq, mul_assoc, smul_add, smul_sub]
      abel
    · rintro _ ⟨D, rfl⟩
      exact ⟨(⟨0, (centSub A).zero_mem⟩, D), by simp [phi, psi]⟩
  have hrn1 := LinearMap.finrank_range_add_finrank_ker phi
  have hrn2 := LinearMap.finrank_range_add_finrank_ker psi
  rw [hrange_eq, hker_phi, Module.finrank_prod, finrank_centSub_regular hA,
      finrank_centSub_rank1 ⟨u, v, hu, hv, rfl⟩] at hrn1
  rw [hker_psi, finrank_centSub_rank1 ⟨u, v, hu, hv, rfl⟩] at hrn2
  omega

lemma mdim_regular_comm {A B : V K} (hA : IsRegular A) (hB : B ∈ centSub A) :
    mdim A B = 6 := by
  have hcomm_cent : ∀ C ∈ centSub A, B * C = C * B := by
    intro C hC
    obtain ⟨c0, c1, c2, rfl⟩ := (centralizer_regular hA C).mp hC
    obtain ⟨b0, b1, b2, rfl⟩ := (centralizer_regular hA B).mp hB
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq, mul_assoc,
      smul_add, smul_smul]
    simp only [mul_comm b0, mul_comm b1, mul_comm b2]
    abel
  let e : maninSub A B ≃ₗ[K] (centSub A × centSub A) :=
    { toFun := fun x =>
        (⟨x.1.1, x.2.1⟩, ⟨x.1.2, by
          have hCB : x.1.1 * B = B * x.1.1 := (hcomm_cent x.1.1 x.2.1).symm
          have h3 := x.2.2.2
          rw [hCB, sub_self] at h3
          exact sub_eq_zero.mp h3⟩)
      invFun := fun p =>
        ⟨(p.1.1, p.2.1), p.1.2, hcomm_cent p.2.1 p.2.2, by
          have h1 : A * p.2.1 = p.2.1 * A := p.2.2
          have h2 : p.1.1 * B = B * p.1.1 := (hcomm_cent p.1.1 p.1.2).symm
          rw [h1, h2, sub_self, sub_self]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := e.finrank_eq
  rw [Module.finrank_prod, finrank_centSub_regular hA] at h
  exact h

lemma mdim_regular_regular {A B : V K} (hA : IsRegular A) (hB : IsRegular B) :
    mdim A B = 6 - Module.finrank K
      (Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K))) := by
  let phi : (centSub A × centSub B) →ₗ[K] V K :=
    { toFun := fun p => (A * p.2.1 - p.2.1 * A) - (p.1.1 * B - B * p.1.1)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add, add_mul]; abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, RingHom.id_apply,
          mul_smul_comm, smul_mul_assoc, smul_sub] }
  have hker_phi : Module.finrank K (LinearMap.ker phi) = mdim A B := by
    let e : LinearMap.ker phi ≃ₗ[K] maninSub A B :=
      { toFun := fun x => ⟨(x.1.1.1, x.1.2.1), x.1.1.2, x.1.2.2, sub_eq_zero.mp x.2⟩
        invFun := fun x => ⟨(⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2.1⟩), sub_eq_zero.mpr x.2.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  set S : Submodule K (V K) :=
    Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K))
  have hrange_eq : LinearMap.range phi = S := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨C, hC⟩, ⟨D, hD⟩⟩, rfl⟩
      obtain ⟨c0, c1, c2, rfl⟩ := (centralizer_regular hA C).mp hC
      obtain ⟨d0, d1, d2, rfl⟩ := (centralizer_regular hB D).mp hD
      have heq : (A * (d0 • (1 : V K) + d1 • B + d2 • B ^ 2) - (d0 • (1 : V K) + d1 • B + d2 • B ^ 2) * A) -
          ((c0 • (1 : V K) + c1 • A + c2 • A ^ 2) * B - B * (c0 • (1 : V K) + c1 • A + c2 • A ^ 2)) =
          (d1 - c1) • (A * B - B * A) + (-c2) • (A ^ 2 * B - B * A ^ 2) + d2 • (A * B ^ 2 - B ^ 2 * A) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
          sub_smul, neg_smul, smul_sub]
        abel
      change (A * (d0 • (1 : V K) + d1 • B + d2 • B ^ 2) - (d0 • (1 : V K) + d1 • B + d2 • B ^ 2) * A) -
          ((c0 • (1 : V K) + c1 • A + c2 • A ^ 2) * B - B * (c0 • (1 : V K) + c1 • A + c2 • A ^ 2)) ∈ S
      rw [heq]
      exact S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
        (S.smul_mem _ (Submodule.subset_span (by simp))))
        (S.smul_mem _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro X (rfl | rfl | rfl)
      · exact ⟨(⟨0, (centSub A).zero_mem⟩, ⟨B, by change B * B = B * B; rfl⟩), by simp [phi]⟩
      · exact ⟨(⟨-(A ^ 2), (centSub A).neg_mem (by change A * A ^ 2 = A ^ 2 * A; simp [sq, mul_assoc])⟩,
          ⟨0, (centSub B).zero_mem⟩), by simp [phi]; abel⟩
      · exact ⟨(⟨0, (centSub A).zero_mem⟩, ⟨B ^ 2, by change B * B ^ 2 = B ^ 2 * B; simp [sq, mul_assoc]⟩),
          by simp [phi]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker phi
  rw [hrange_eq, hker_phi, Module.finrank_prod, finrank_centSub_regular hA, finrank_centSub_regular hB] at hrn
  omega

lemma finrank_span_triple_le (x y z : V K) :
    Module.finrank K (Submodule.span K ({x, y, z} : Set (V K))) ≤ 3 := by
  have hle := finrank_span_le_card (R := K) ({x, y, z} : Set (V K))
  refine le_trans hle ?_
  have h1 : ({x, y, z} : Set (V K)).toFinset = ({x, y, z} : Finset (V K)) := by ext w; simp
  rw [h1]
  calc ({x, y, z} : Finset (V K)).card ≤ ({y, z} : Finset (V K)).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({z} : Finset (V K)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = 3 := by simp

lemma mdim_regular_eq_six_iff {A B : V K} (hA : IsRegular A) :
    mdim A B = 6 ↔ B ∈ centSub A := by
  constructor
  · intro h6
    rcases trichotomy_V B with hB | hB | hB
    · rcases hB with ⟨lam, rfl⟩
      change A * (lam • (1 : V K)) = (lam • (1 : V K)) * A; simp
    · rw [mdim_regular_deg2 hA hB] at h6
      have hdim : Module.finrank K (centSub A ⊓ centSub B : Submodule K (V K)) = 3 := by omega
      have heq : centSub A ⊓ centSub B = centSub A :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hdim, finrank_centSub_regular hA])
      have hA_in : A ∈ centSub A ⊓ centSub B := heq.symm ▸ (by change A * A = A * A; rfl)
      exact (show B * A = A * B from hA_in.2).symm
    · rw [mdim_regular_regular hA hB] at h6
      have hle : Module.finrank K (Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K))) ≤ 3 :=
        finrank_span_triple_le _ _ _
      have h0 : Module.finrank K (Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K))) = 0 := by omega
      have hbot := Submodule.finrank_eq_zero.mp h0
      have hmem : A * B - B * A ∈ (⊥ : Submodule K (V K)) := hbot ▸ Submodule.subset_span (by simp)
      exact sub_eq_zero.mp hmem
  · exact mdim_regular_comm hA

lemma mdim_regular_eq_five_iff {A B : V K} (hA : IsRegular A) :
    mdim A B = 5 ↔ B ∉ centSub A ∧ ∃ P : V K, IsRank1 P ∧ P ∈ centSub A ∧ P ∈ centSub B := by
  constructor
  · intro h5
    have hnot : B ∉ centSub A := by
      intro hmem; have := mdim_regular_comm hA hmem; omega
    refine ⟨hnot, ?_⟩
    rcases trichotomy_V B with hB | hB | hB
    · exfalso; apply hnot
      rcases hB with ⟨lam, rfl⟩; change A * (lam • (1 : V K)) = (lam • (1 : V K)) * A; simp
    · rw [mdim_regular_deg2 hA hB] at h5
      have hdim : Module.finrank K (centSub A ⊓ centSub B : Submodule K (V K)) = 2 := by omega
      set K0 : Submodule K (V K) := centSub A ⊓ centSub B
      have h1_mem : (1 : V K) ∈ K0 := ⟨by change A * 1 = 1 * A; simp, by change B * 1 = 1 * B; simp⟩
      have h1_ne : (1 : V K) ≠ 0 := one_ne_zero
      have hlt : Submodule.span K ({(1 : V K)} : Set (V K)) < K0 := by
        refine lt_of_le_of_ne (Submodule.span_le.mpr (by intro x hx; simp at hx; subst hx; exact h1_mem)) ?_
        intro heq
        have := finrank_span_singleton (K := K) h1_ne
        rw [heq, hdim] at this; omega
      obtain ⟨C, hC_in, hC_not⟩ := SetLike.exists_of_lt hlt
      have hC_not_sc : ¬ IsScalar C := by
        rintro ⟨lam, rfl⟩
        exact hC_not (Submodule.smul_mem _ lam (Submodule.subset_span (Set.mem_singleton _)))
      have hC_not_reg : ¬ IsRegular C := by
        intro hCreg
        have hle : centSub A ≤ centSub C := by
          intro X hX
          obtain ⟨c0, c1, c2, rfl⟩ := (centralizer_regular hA X).mp hX
          obtain ⟨a0, a1, a2, hCa⟩ := (centralizer_regular hA C).mp hC_in.1
          change C * (c0 • (1 : V K) + c1 • A + c2 • A ^ 2) = (c0 • (1 : V K) + c1 • A + c2 • A ^ 2) * C
          rw [hCa]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq, mul_assoc,
            smul_add, smul_smul]
          simp only [mul_comm a0, mul_comm a1, mul_comm a2]; abel
        have heq : centSub A = centSub C :=
          Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_centSub_regular hA, finrank_centSub_regular hCreg])
        exact hnot (heq ▸ (show C * B = B * C from (show B * C = C * B from hC_in.2).symm))
      have hCdeg2 : IsDeg2 C := by
        rcases trichotomy_V C with h | h | h
        · exact (hC_not_sc h).elim
        · exact h
        · exact (hC_not_reg h).elim
      rcases hCdeg2 with ⟨lam, hP⟩
      refine ⟨C - lam • (1 : V K), hP,
        (centSub A).sub_mem hC_in.1 ((centSub A).smul_mem lam (by change A * 1 = 1 * A; simp)),
        (centSub B).sub_mem hC_in.2 ((centSub B).smul_mem lam (by change B * 1 = 1 * B; simp))⟩
    · rw [mdim_regular_regular hA hB] at h5
      set S : Submodule K (V K) :=
        Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K))
      have hle : Module.finrank K S ≤ 3 := finrank_span_triple_le _ _ _
      have h1 : Module.finrank K S = 1 := by omega
      have hAB_ne : A * B - B * A ≠ 0 := fun h0 => hnot (sub_eq_zero.mp h0)
      have hS_eq : Submodule.span K ({A * B - B * A} : Set (V K)) = S :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by intro x hx; simp at hx; subst hx; exact Submodule.subset_span (by simp)))
          (by rw [finrank_span_singleton hAB_ne, h1])
      have hmem : A ^ 2 * B - B * A ^ 2 ∈ Submodule.span K ({A * B - B * A} : Set (V K)) :=
        hS_eq.symm ▸ Submodule.subset_span (by simp)
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨s, hs⟩ := hmem
      exact exists_rank1_centSub_of_comm_sq hA hnot s hs.symm
  · rintro ⟨hnot, P, hP, hPA, hPB⟩
    rcases trichotomy_V B with hB | hB | hB
    · exfalso; apply hnot
      rcases hB with ⟨lam, rfl⟩; change A * (lam • (1 : V K)) = (lam • (1 : V K)) * A; simp
    · rw [mdim_regular_deg2 hA hB]
      set K0 : Submodule K (V K) := centSub A ⊓ centSub B
      have hle : Module.finrank K K0 ≤ 3 :=
        le_trans (Submodule.finrank_mono inf_le_left) (by rw [finrank_centSub_regular hA])
      have hne3 : Module.finrank K K0 ≠ 3 := by
        intro h3
        have heq : K0 = centSub A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h3, finrank_centSub_regular hA])
        have hA_in : A ∈ K0 := heq.symm ▸ (by change A * A = A * A; rfl)
        exact hnot (show A * B = B * A from (show B * A = A * B from hA_in.2).symm)
      have hli : LinearIndependent K ![(1 : V K), P] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : c 0 • (1 : V K) + c 1 • P = 0 := by simpa [Fin.sum_univ_two] using hc
        have hc1 : c 1 = 0 := by
          by_contra h1
          have hPsc : P = (-(c 1)⁻¹ * c 0) • (1 : V K) := by
            have h' : c 1 • P = -(c 0 • (1 : V K)) := eq_neg_of_add_eq_zero_right h0
            calc P = (c 1)⁻¹ • (c 1 • P) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
              _ = (c 1)⁻¹ • (-(c 0 • (1 : V K))) := by rw [h']
              _ = (-(c 1)⁻¹ * c 0) • (1 : V K) := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
          exact isScalar_not_deg2 ⟨-(c 1)⁻¹ * c 0, hPsc⟩ ⟨0, by rw [zero_smul, sub_zero]; exact hP⟩
        rw [hc1, zero_smul, add_zero] at h0
        have hc0 : c 0 = 0 := by have := congrFun (congrFun h0 0) 0; simpa using this
        intro i; fin_cases i
        · exact hc0
        · exact hc1
      have hge2 : 2 ≤ Module.finrank K K0 := by
        have hsp : Submodule.span K (Set.range ![(1 : V K), P]) ≤ K0 := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
          · exact ⟨by change A * 1 = 1 * A; simp, by change B * 1 = 1 * B; simp⟩
          · exact ⟨hPA, hPB⟩
        have := Submodule.finrank_mono hsp
        rw [finrank_span_eq_card hli, Fintype.card_fin] at this
        exact this
      omega
    · rw [mdim_regular_regular hA hB]
      have hAP : A ∈ centSub P := (show A * P = P * A from hPA).symm
      have hBP : B ∈ centSub P := (show B * P = P * B from hPB).symm
      obtain ⟨s, hs⟩ := comm_sq_centSub_rank1 hP hAP hBP
      obtain ⟨t, ht⟩ := comm_sq_centSub_rank1 hP hBP hAP
      have ht' : A * B ^ 2 - B ^ 2 * A = t • (A * B - B * A) := by
        calc A * B ^ 2 - B ^ 2 * A = -(B ^ 2 * A - A * B ^ 2) := (neg_sub _ _).symm
          _ = -(t • (B * A - A * B)) := by rw [ht]
          _ = t • (A * B - B * A) := by rw [← smul_neg, neg_sub]
      have hS_eq : Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K)) =
          Submodule.span K ({A * B - B * A} : Set (V K)) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro X (rfl | rfl | rfl)
          · exact Submodule.subset_span (Set.mem_singleton _)
          · rw [hs]; exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_singleton _))
          · rw [ht']; exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
        · exact Submodule.span_mono (by intro x hx; simp at hx; subst hx; simp)
      have hAB_ne : A * B - B * A ≠ 0 := fun h0 => hnot (sub_eq_zero.mp h0)
      rw [hS_eq, finrank_span_singleton hAB_ne]

lemma mdim_regular_deg2_mem {A B : V K} (hA : IsRegular A) (hB : IsDeg2 B) :
    mdim A B = 4 ∨ mdim A B = 5 ∨ mdim A B = 6 := by
  rw [mdim_regular_deg2 hA hB]
  set K0 : Submodule K (V K) := centSub A ⊓ centSub B
  have hle : Module.finrank K K0 ≤ 3 :=
    le_trans (Submodule.finrank_mono inf_le_left) (by rw [finrank_centSub_regular hA])
  have hge1 : 1 ≤ Module.finrank K K0 := by
    have hsp : Submodule.span K ({(1 : V K)} : Set (V K)) ≤ K0 :=
      Submodule.span_le.mpr (by intro x hx; simp at hx; subst hx; exact ⟨by change A * 1 = 1 * A; simp, by change B * 1 = 1 * B; simp⟩)
    have := Submodule.finrank_mono hsp
    rw [finrank_span_singleton (K := K) (one_ne_zero : (1 : V K) ≠ 0)] at this
    exact this
  omega

lemma deg2_sq_comm {A M : V K} (hM : IsDeg2 M) :
    ∃ α : K, A * M ^ 2 - M ^ 2 * A = α • (A * M - M * A) := by
  rcases hM with ⟨lam, u, v, _, _, hP⟩
  set P : V K := outer u v
  have hM_eq : M = P + lam • (1 : V K) := by rw [← hP]; abel
  set t : K := v ⬝ᵥ u
  have hP2 : P ^ 2 = t • P := outer_sq u v
  refine ⟨t + 2 * lam, ?_⟩
  have hM2 : M ^ 2 = (t + 2 * lam) • M - (lam * t + lam ^ 2) • (1 : V K) := by
    rw [hM_eq]
    calc (P + lam • (1 : V K)) ^ 2
      _ = P ^ 2 + (2 * lam) • P + (lam ^ 2) • (1 : V K) := by
          simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            smul_add, smul_smul, two_mul, add_smul]; abel
      _ = (t + 2 * lam) • (P + lam • (1 : V K)) - (lam * t + lam ^ 2) • (1 : V K) := by
          rw [hP2]
          simp only [smul_add, add_smul, smul_smul, mul_add, add_mul, sq]
          have hring : t * lam + 2 * lam * lam - (lam * t + lam * lam) = lam * lam := by ring
          rw [← sub_eq_zero]
          simp only [sub_eq_add_neg, add_assoc]
          have : (t • P + (2 * lam) • P + (lam * lam) • (1 : V K)) +
              -(t • P + (2 * lam) • P + (t * lam) • (1 : V K) + (2 * lam * lam) • (1 : V K) +
                -((lam * t) • (1 : V K) + (lam * lam) • (1 : V K))) = 0 := by
            have hc1 : (t * lam) • (1 : V K) = (lam * t) • (1 : V K) := by rw [mul_comm]
            have hc2 : (2 * lam * lam) • (1 : V K) = (lam * lam) • (1 : V K) + (lam * lam) • (1 : V K) := by
              rw [← add_smul]; congr 1; ring
            rw [hc1, hc2]; abel
          simpa only [neg_add, neg_neg, add_assoc] using this
  rw [hM2]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
  abel

lemma mdim_regular_regular_eq_four_of_shear {A M : V K} {β : K}
    (hA : IsRegular A) (hM : IsDeg2 M) (h4 : mdim A M = 4) (hβ : β ≠ 0) :
    IsRegular (M + β • A) ∧ mdim A (M + β • A) = 4 := by
  have hmdim : mdim A (M + β • A) = 4 := by
    have h := mdim_shear A (M + β • A) β
    rw [add_sub_cancel_right] at h
    rw [← h, h4]
  refine ⟨?_, hmdim⟩
  rcases trichotomy_V (M + β • A) with hsc | hdeg2 | hreg
  · exfalso
    have h6 := mdim_of_isScalar_right (A := A) hsc
    rw [finrank_centSub_regular hA] at h6
    omega
  · exfalso
    obtain ⟨α1, h1⟩ := deg2_sq_comm (A := A) hM
    obtain ⟨α2, h2⟩ := deg2_sq_comm (A := A) hdeg2
    have hsq_exp : A * (M + β • A) ^ 2 - (M + β • A) ^ 2 * A =
        (A * M ^ 2 - M ^ 2 * A) + β • (A ^ 2 * M - M * A ^ 2) := by
      simp only [sq, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_add, smul_sub]
      abel
    have hcomm_eq : A * (M + β • A) - (M + β • A) * A = A * M - M * A := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; abel
    rw [hsq_exp, h1, hcomm_eq] at h2
    have hA2M : A ^ 2 * M - M * A ^ 2 = (β⁻¹ * (α2 - α1)) • (A * M - M * A) := by
      have h' : β • (A ^ 2 * M - M * A ^ 2) = (α2 - α1) • (A * M - M * A) := by
        rw [sub_smul]
        exact eq_sub_of_add_eq' h2
      calc A ^ 2 * M - M * A ^ 2
        _ = β⁻¹ • (β • (A ^ 2 * M - M * A ^ 2)) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
        _ = β⁻¹ • ((α2 - α1) • (A * M - M * A)) := by rw [h']
        _ = (β⁻¹ * (α2 - α1)) • (A * M - M * A) := by rw [smul_smul]
    have hnot : M ∉ centSub A := by
      intro hmem; have := mdim_regular_comm hA hmem; omega
    obtain ⟨P, hP, hPA, hPM⟩ := exists_rank1_centSub_of_comm_sq hA hnot _ hA2M
    have h5 := (mdim_regular_eq_five_iff hA).mpr ⟨hnot, P, hP, hPA, hPM⟩
    omega
  · exact hreg

lemma mdim_regular_regular_eq_four_iff {A B : V K} (hA : IsRegular A) (hB : IsRegular B) :
    mdim A B = 4 ↔ ∃! p : K × V K, p.1 ≠ 0 ∧ IsDeg2 p.2 ∧ mdim A p.2 = 4 ∧ B = p.2 + p.1 • A := by
  constructor
  · intro h4
    have hnot : B ∉ centSub A := by
      intro hmem; have := mdim_regular_comm hA hmem; omega
    have hnot5 : mdim A B ≠ 5 := by omega
    have hAB_ne : A * B - B * A ≠ 0 := fun h0 => hnot (sub_eq_zero.mp h0)
    have hli : LinearIndependent K ![A * B - B * A, A ^ 2 * B - B * A ^ 2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • (A * B - B * A) + c 1 • (A ^ 2 * B - B * A ^ 2) = 0 := by
        simpa [Fin.sum_univ_two] using hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        have hs : A ^ 2 * B - B * A ^ 2 = (-(c 1)⁻¹ * c 0) • (A * B - B * A) := by
          have h' : c 1 • (A ^ 2 * B - B * A ^ 2) = -(c 0 • (A * B - B * A)) := eq_neg_of_add_eq_zero_right h0
          calc A ^ 2 * B - B * A ^ 2
            _ = (c 1)⁻¹ • (c 1 • (A ^ 2 * B - B * A ^ 2)) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
            _ = (c 1)⁻¹ • (-(c 0 • (A * B - B * A))) := by rw [h']
            _ = (-(c 1)⁻¹ * c 0) • (A * B - B * A) := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
        obtain ⟨P, hP, hPA, hPB⟩ := exists_rank1_centSub_of_comm_sq hA hnot _ hs
        exact hnot5 ((mdim_regular_eq_five_iff hA).mpr ⟨hnot, P, hP, hPA, hPB⟩)
      rw [hc1, zero_smul, add_zero] at h0
      have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hAB_ne
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    set S : Submodule K (V K) :=
      Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K))
    have hS_dim : Module.finrank K S = 2 := by
      have h : mdim A B = 6 - Module.finrank K S := mdim_regular_regular hA hB
      have hle : Module.finrank K S ≤ 3 := finrank_span_triple_le _ _ _
      omega
    have hS_eq : Submodule.span K (Set.range ![A * B - B * A, A ^ 2 * B - B * A ^ 2]) = S :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; fin_cases i <;> exact Submodule.subset_span (by simp)))
        (by rw [finrank_span_eq_card hli, Fintype.card_fin, hS_dim])
    have hmem : A * B ^ 2 - B ^ 2 * A ∈ Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2} : Set (V K)) := by
      have h1 : A * B ^ 2 - B ^ 2 * A ∈ S := Submodule.subset_span (by simp)
      rw [← hS_eq] at h1
      have hrange : Set.range ![A * B - B * A, A ^ 2 * B - B * A ^ 2] = {A * B - B * A, A ^ 2 * B - B * A ^ 2} := by
        ext x; simp; tauto
      rwa [hrange] at h1
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨α, β, hαβ⟩ := hmem
    have hβ_ne : β ≠ 0 := by
      intro hβ0; subst hβ0
      rw [zero_smul, add_zero] at hαβ
      have hB2A : B ^ 2 * A - A * B ^ 2 = α • (B * A - A * B) := by
        calc B ^ 2 * A - A * B ^ 2 = -(A * B ^ 2 - B ^ 2 * A) := (neg_sub _ _).symm
          _ = -(α • (A * B - B * A)) := by rw [← hαβ]
          _ = α • (B * A - A * B) := by rw [← smul_neg, neg_sub]
      have hAnotB : A ∉ centSub B := fun h => hnot (show A * B = B * A from (show B * A = A * B from h).symm)
      obtain ⟨P, hP, hPB, hPA⟩ := exists_rank1_centSub_of_comm_sq hB hAnotB α hB2A
      exact hnot5 ((mdim_regular_eq_five_iff hA).mpr ⟨hnot, P, hP, hPA, hPB⟩)
    set M : V K := B - β • A
    have hM_4 : mdim A M = 4 := by rw [mdim_shear, h4]
    have hM_deg2 : IsDeg2 M := by
      rcases trichotomy_V M with hsc | hdeg2 | hreg
      · exfalso
        have h6 := mdim_of_isScalar_right (A := A) hsc
        rw [finrank_centSub_regular hA] at h6; omega
      · exact hdeg2
      · exfalso
        have hM2A : M ^ 2 * A - A * M ^ 2 = α • (M * A - A * M) := by
          have hAM2 : A * M ^ 2 - M ^ 2 * A = α • (A * M - M * A) := by
            have h1 : A * M ^ 2 - M ^ 2 * A = (A * B ^ 2 - B ^ 2 * A) - β • (A ^ 2 * B - B * A ^ 2) := by
              dsimp [M]; simp only [sq, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_sub]; abel
            have h2 : A * M - M * A = A * B - B * A := by
              dsimp [M]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; abel
            rw [h1, h2, ← hαβ]; abel
          calc M ^ 2 * A - A * M ^ 2 = -(A * M ^ 2 - M ^ 2 * A) := (neg_sub _ _).symm
            _ = -(α • (A * M - M * A)) := by rw [hAM2]
            _ = α • (M * A - A * M) := by rw [← smul_neg, neg_sub]
        have hAnotM : A ∉ centSub M := by
          intro hmem
          have hAB : A * B = B * A := by
            have : A * (B - β • A) = (B - β • A) * A := (show M * A = A * M from hmem).symm
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
            exact sub_left_inj.mp this
          exact hnot hAB
        obtain ⟨P, hP, hPM, hPA⟩ := exists_rank1_centSub_of_comm_sq hreg hAnotM α hM2A
        have hPB : P ∈ centSub B := by
          have hBeq : B = M + β • A := by dsimp [M]; abel
          rw [hBeq]
          change (M + β • A) * P = P * (M + β • A)
          rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              show M * P = P * M from hPM, show A * P = P * A from hPA]
        exact hnot5 ((mdim_regular_eq_five_iff hA).mpr ⟨hnot, P, hP, hPA, hPB⟩)
    refine ⟨(β, M), ⟨hβ_ne, hM_deg2, hM_4, by dsimp [M]; abel⟩, ?_⟩
    rintro ⟨β', M'⟩ ⟨_, hM'_deg2, _, hB_eq⟩
    obtain ⟨α', hα'⟩ := deg2_sq_comm (A := A) hM'_deg2
    have hsq' : A * B ^ 2 - B ^ 2 * A = α' • (A * B - B * A) + β' • (A ^ 2 * B - B * A ^ 2) := by
      have h1 : A * (M' + β' • A) ^ 2 - (M' + β' • A) ^ 2 * A =
          (A * M' ^ 2 - M' ^ 2 * A) + β' • (A ^ 2 * M' - M' * A ^ 2) := by
        simp only [sq, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_add, smul_sub]; abel
      have h2 : A * M' - M' * A = A * B - B * A := by
        rw [hB_eq]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; abel
      have h3 : A ^ 2 * M' - M' * A ^ 2 = A ^ 2 * B - B * A ^ 2 := by
        rw [hB_eq]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc]; abel
      rw [hB_eq, h1, hα', ← hB_eq, h2, h3]
    have hdiff : (α' - α) • (A * B - B * A) + (β' - β) • (A ^ 2 * B - B * A ^ 2) = 0 := by
      rw [sub_smul, sub_smul]
      have hEq : α' • (A * B - B * A) + β' • (A ^ 2 * B - B * A ^ 2) =
          α • (A * B - B * A) + β • (A ^ 2 * B - B * A ^ 2) := by rw [← hsq', hαβ]
      calc (α' • (A * B - B * A) - α • (A * B - B * A)) +
            (β' • (A ^ 2 * B - B * A ^ 2) - β • (A ^ 2 * B - B * A ^ 2))
        _ = (α' • (A * B - B * A) + β' • (A ^ 2 * B - B * A ^ 2)) -
            (α • (A * B - B * A) + β • (A ^ 2 * B - B * A ^ 2)) := by abel
        _ = 0 := sub_eq_zero.mpr hEq
    rw [Fintype.linearIndependent_iff] at hli
    have hc := hli ![α' - α, β' - β] (by simpa [Fin.sum_univ_two] using hdiff)
    have hβ_eq : β' = β := sub_eq_zero.mp (hc 1)
    apply Prod.ext hβ_eq
    subst hβ_eq
    dsimp [M]; rw [hB_eq, add_sub_cancel_right]
  · rintro ⟨⟨β, M⟩, ⟨hβ, hM, h4, rfl⟩, _⟩
    exact (mdim_regular_regular_eq_four_of_shear hA hM h4 hβ).2

lemma mdim_mem_seven (A B : V K) : mdim A B ∈ ({3, 4, 5, 6, 8, 10, 18} : Set ℕ) := by
  rcases trichotomy_V A with hA | hA | hA
  · rw [mdim_of_isScalar_left hA]
    rcases trichotomy_V B with hB | hB | hB
    · rw [finrank_centSub_scalar hB]; simp
    · rw [finrank_centSub_deg2 hB]; simp
    · rw [finrank_centSub_regular hB]; simp
  · rcases trichotomy_V B with hB | hB | hB
    · rw [mdim_of_isScalar_right hB, finrank_centSub_deg2 hA]; simp
    · rcases hA with ⟨lam1, u1, v1, hu1, hv1, hP1⟩
      rcases hB with ⟨lam2, u2, v2, hu2, hv2, hP2⟩
      have hAeq : A = outer u1 v1 + lam1 • (1 : V K) := by rw [← hP1]; abel
      have hBeq : B = outer u2 v2 + lam2 • (1 : V K) := by rw [← hP2]; abel
      rw [hAeq, hBeq, mdim_shift]
      by_cases hliu : LinearIndependent K ![u1, u2]
      · by_cases hliv : LinearIndependent K ![v1, v2]
        · rw [mdim_outer_indep hliu hliv]; split_ifs <;> simp
        · rw [Fintype.linearIndependent_iff] at hliv; push Not at hliv
          obtain ⟨c, hc, i, hi⟩ := hliv
          have h0 : c 0 • v1 + c 1 • v2 = 0 := by simpa [Fin.sum_univ_two] using hc
          have hc1 : c 1 ≠ 0 := by
            intro h1; rw [h1, zero_smul, add_zero] at h0
            have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hv1
            fin_cases i
            · exact hi hc0
            · exact hi h1
          have hv2_eq : v2 = (-(c 1)⁻¹ * c 0) • v1 := by
            have h' : c 1 • v2 = -(c 0 • v1) := eq_neg_of_add_eq_zero_right h0
            calc v2 = (c 1)⁻¹ • (c 1 • v2) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
              _ = (c 1)⁻¹ • (-(c 0 • v1)) := by rw [h']
              _ = (-(c 1)⁻¹ * c 0) • v1 := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
          have hsc_ne : -(c 1)⁻¹ * c 0 ≠ 0 := by intro hz; rw [hz, zero_smul] at hv2_eq; exact hv2 hv2_eq
          have houter : outer u2 v2 = (-(c 1)⁻¹ * c 0) • outer u2 v1 := by
            ext a b; simp [outer, hv2_eq]; ring
          rw [houter, mdim_scale_right _ _ hsc_ne, mdim_outer_parallel_v hv1 hliu]; simp
      · rw [Fintype.linearIndependent_iff] at hliu; push Not at hliu
        obtain ⟨c, hc, i, hi⟩ := hliu
        have h0 : c 0 • u1 + c 1 • u2 = 0 := by simpa [Fin.sum_univ_two] using hc
        have hc1 : c 1 ≠ 0 := by
          intro h1; rw [h1, zero_smul, add_zero] at h0
          have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hu1
          fin_cases i
          · exact hi hc0
          · exact hi h1
        have hu2_eq : u2 = (-(c 1)⁻¹ * c 0) • u1 := by
          have h' : c 1 • u2 = -(c 0 • u1) := eq_neg_of_add_eq_zero_right h0
          calc u2 = (c 1)⁻¹ • (c 1 • u2) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            _ = (c 1)⁻¹ • (-(c 0 • u1)) := by rw [h']
            _ = (-(c 1)⁻¹ * c 0) • u1 := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
        have hsc_ne : -(c 1)⁻¹ * c 0 ≠ 0 := by intro hz; rw [hz, zero_smul] at hu2_eq; exact hu2 hu2_eq
        by_cases hliv : LinearIndependent K ![v1, v2]
        · have houter : outer u2 v2 = (-(c 1)⁻¹ * c 0) • outer u1 v2 := by
            ext a b; simp [outer, hu2_eq]; ring
          rw [houter, mdim_scale_right _ _ hsc_ne, mdim_outer_parallel_u hu1 hliv]; simp
        · rw [Fintype.linearIndependent_iff] at hliv; push Not at hliv
          obtain ⟨d, hd, j, hj⟩ := hliv
          have hd0 : d 0 • v1 + d 1 • v2 = 0 := by simpa [Fin.sum_univ_two] using hd
          have hd1 : d 1 ≠ 0 := by
            intro h1; rw [h1, zero_smul, add_zero] at hd0
            have hd0' : d 0 = 0 := (smul_eq_zero.mp hd0).resolve_right hv1
            fin_cases j
            · exact hj hd0'
            · exact hj h1
          have hv2_eq : v2 = (-(d 1)⁻¹ * d 0) • v1 := by
            have h' : d 1 • v2 = -(d 0 • v1) := eq_neg_of_add_eq_zero_right hd0
            calc v2 = (d 1)⁻¹ • (d 1 • v2) := by rw [smul_smul, inv_mul_cancel₀ hd1, one_smul]
              _ = (d 1)⁻¹ • (-(d 0 • v1)) := by rw [h']
              _ = (-(d 1)⁻¹ * d 0) • v1 := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
          have hsc2_ne : -(d 1)⁻¹ * d 0 ≠ 0 := by intro hz; rw [hz, zero_smul] at hv2_eq; exact hv2 hv2_eq
          rw [mdim_outer_parallel_both hu1 hv1 hsc_ne hsc2_ne hu2_eq hv2_eq]; simp
    · rw [mdim_comm]
      rcases mdim_regular_deg2_mem hB hA with h | h | h <;> simp [h]
  · rcases trichotomy_V B with hB | hB | hB
    · rw [mdim_of_isScalar_right hB, finrank_centSub_regular hA]; simp
    · rcases mdim_regular_deg2_mem hA hB with h | h | h <;> simp [h]
    · rw [mdim_regular_regular hA hB]
      have hle : Module.finrank K (Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K))) ≤ 3 :=
        finrank_span_triple_le _ _ _
      set k := Module.finrank K (Submodule.span K ({A * B - B * A, A ^ 2 * B - B * A ^ 2, A * B ^ 2 - B ^ 2 * A} : Set (V K)))
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with hk | hk | hk | hk <;> simp [hk]

end Basic

/-! ### Part 4: Finite-Field Counting and Exact Strata Cardinalities -/

section Counting

open Classical

variable {K : Type} [Field K] [Fintype K]

lemma card_K_ge_two : 2 ≤ Fintype.card K := by
  have h : 1 < Fintype.card K := Fintype.one_lt_card
  omega

lemma q_sub_one_ne_zero : (Fintype.card K : ℚ) - 1 ≠ 0 := by
  have h : (2 : ℚ) ≤ Fintype.card K := by exact_mod_cast card_K_ge_two (K := K)
  linarith

lemma card_submodule_eq {W : Type} [AddCommGroup W] [Module K W] [Fintype W]
    (S : Submodule K W) :
    (Finset.univ.filter (fun x : W => x ∈ S)).card = Fintype.card K ^ Module.finrank K S := by
  have h1 : (Finset.univ.filter (fun x : W => x ∈ S)).card = Fintype.card S := by
    rw [Fintype.card_subtype]
  rw [h1]
  let b := Module.finBasis K S
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]

lemma card_filter_add_not {α : Type} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

lemma card_filter_ne_q {α : Type} [Fintype α] (a : α) :
    ((Finset.univ.filter (fun x : α => x ≠ a)).card : ℚ) = (Fintype.card α : ℚ) - 1 := by
  have h : Finset.univ.filter (fun x : α => x ≠ a) = Finset.univ.erase a := by
    ext x; simp [Finset.mem_erase]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]

lemma card_nonzero_vec :
    ((Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0)).card : ℚ) = (Fintype.card K : ℚ) ^ 3 - 1 := by
  have heq : Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0) = Finset.univ.erase 0 := by
    ext u; simp [Finset.mem_erase]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨0⟩)]
  simp

lemma card_orth_vec {v : Fin 3 → K} (hv : v ≠ 0) :
    ((Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u = 0)).card : ℚ) = (Fintype.card K : ℚ) ^ 2 := by
  let phi : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun x => v ⬝ᵥ x
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun r x => dotProduct_smul r v x }
  have hsurj : LinearMap.range phi = ⊤ := by
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
    rw [eq_top_iff]; intro a _
    refine ⟨(a * (v k)⁻¹) • Pi.single k 1, ?_⟩
    change v ⬝ᵥ ((a * (v k)⁻¹) • Pi.single k 1) = a
    rw [dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]; field_simp [hk]
  have hker_dim : Module.finrank K (LinearMap.ker phi) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker phi
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega
  have hcard := card_submodule_eq (K := K) (LinearMap.ker phi)
  rw [hker_dim] at hcard
  have hfilt : Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u = 0) =
      Finset.univ.filter (fun u : Fin 3 → K => u ∈ LinearMap.ker phi) := rfl
  rw [hfilt, hcard]
  push_cast; rfl

lemma card_orth_nonzero_vec {v : Fin 3 → K} (hv : v ≠ 0) :
    ((Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0 ∧ v ⬝ᵥ u = 0)).card : ℚ) = (Fintype.card K : ℚ) ^ 2 - 1 := by
  have h1 : (Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0 ∧ v ⬝ᵥ u = 0)).card + 1 =
      (Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u = 0)).card := by
    have hsplit : Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u = 0) =
        insert (0 : Fin 3 → K) (Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0 ∧ v ⬝ᵥ u = 0)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hu : u = 0
      · subst hu; simp
      · simp [hu]
    rw [hsplit, Finset.card_insert_of_notMem (by simp)]
  have h2 : ((Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0 ∧ v ⬝ᵥ u = 0)).card : ℚ) + 1 =
      ((Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u = 0)).card : ℚ) := by exact_mod_cast h1
  rw [card_orth_vec hv] at h2
  linarith

lemma card_nonorth_vec {v : Fin 3 → K} (hv : v ≠ 0) :
    ((Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u ≠ 0)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) ^ 2 := by
  have hcomp := card_filter_add_not (Finset.univ : Finset (Fin 3 → K)) (fun u : Fin 3 → K => v ⬝ᵥ u = 0)
  have hcard : Fintype.card (Fin 3 → K) = Fintype.card K ^ 3 := by simp
  rw [Finset.card_univ, hcard] at hcomp
  have hq : ((Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u = 0)).card : ℚ) +
      ((Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u ≠ 0)).card : ℚ) = (Fintype.card K : ℚ) ^ 3 := by
    exact_mod_cast hcomp
  rw [card_orth_vec hv] at hq
  linarith

lemma card_scalar_q :
    ((Finset.univ.filter (fun A : V K => IsScalar A)).card : ℚ) = Fintype.card K := by
  have hbij : (Finset.univ.filter (fun A : V K => IsScalar A)) =
      Finset.univ.image (fun lam : K => lam • (1 : V K)) := by
    ext A; rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, IsScalar, eq_comm]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have h00 := congrFun (congrFun hab 0) 0
    simpa using h00

lemma outer_eq_iff {u1 v1 u2 v2 : Fin 3 → K} (hu1 : u1 ≠ 0) (hv1 : v1 ≠ 0) :
    outer u1 v1 = outer u2 v2 ↔ ∃ c : K, c ≠ 0 ∧ u2 = c • u1 ∧ v2 = c⁻¹ • v1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, u1 i ≠ 0 := by by_contra hall; push Not at hall; exact hu1 (funext hall)
    obtain ⟨j, hj⟩ : ∃ j, v1 j ≠ 0 := by by_contra hall; push Not at hall; exact hv1 (funext hall)
    set c : K := u2 i * (u1 i)⁻¹
    have hc : c ≠ 0 := by
      intro hc0
      have hu2i : u2 i = 0 := by
        have := congrArg (· * u1 i) hc0
        simpa [c, mul_assoc, inv_mul_cancel₀ hi] using this
      have hij := congrFun (congrFun h i) j
      simp only [outer, Matrix.of_apply, hu2i, zero_mul] at hij
      exact mul_ne_zero hi hj hij
    refine ⟨c, hc, ?_, ?_⟩
    · ext i'
      have h1 := congrFun (congrFun h i') j
      have h2 := congrFun (congrFun h i) j
      simp only [outer, Matrix.of_apply] at h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, c]
      have hv2j : v2 j ≠ 0 := by
        intro hz; rw [hz, mul_zero] at h2; exact mul_ne_zero hi hj h2
      have hmul : u2 i' * (u1 i * v2 j) = u2 i * (u1 i' * v2 j) := by
        linear_combination u1 i * (-h1) + u1 i' * h2
      have hcancel : u2 i' * u1 i = u2 i * u1 i' := mul_right_cancel₀ hv2j (by linear_combination hmul)
      field_simp [hi]; linear_combination hcancel
    · ext j'
      have h1 := congrFun (congrFun h i) j'
      simp only [outer, Matrix.of_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul, c]
      have hu2i : u2 i ≠ 0 := by
        intro hz; apply hc; simp [c, hz]
      field_simp [hi, hu2i]; linear_combination -h1
  · rintro ⟨c, hc, rfl, rfl⟩
    ext i j
    simp only [outer, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hc]

lemma trace_outer (u v : Fin 3 → K) : Matrix.trace (outer u v) = v ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag, outer, Matrix.of_apply, dotProduct, Fin.sum_univ_three]
  ring

lemma card_rank1_fiber (P : V K) (hP : IsRank1 P) :
    ((Finset.univ.filter (fun uv : (Fin 3 → K) × (Fin 3 → K) =>
      uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ outer uv.1 uv.2 = P)).card : ℚ) = (Fintype.card K : ℚ) - 1 := by
  rcases hP with ⟨u0, v0, hu0, hv0, rfl⟩
  have hbij : Finset.univ.filter (fun uv : (Fin 3 → K) × (Fin 3 → K) =>
      uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ outer uv.1 uv.2 = outer u0 v0) =
      (Finset.univ.filter (fun c : K => c ≠ 0)).image (fun c => (c • u0, c⁻¹ • v0)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, hEq⟩
      obtain ⟨c, hc, rfl, rfl⟩ := (outer_eq_iff hu0 hv0).mp hEq.symm
      exact ⟨c, hc, rfl, rfl⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      refine ⟨smul_ne_zero hc hu0, smul_ne_zero (inv_ne_zero hc) hv0, ?_⟩
      exact ((outer_eq_iff hu0 hv0).mpr ⟨c, hc, rfl, rfl⟩).symm
  rw [hbij, Finset.card_image_of_injective]
  · exact card_filter_ne_q (0 : K)
  · intro c1 c2 heq
    have h1 : c1 • u0 = c2 • u0 := congrArg Prod.fst heq
    have h2 : (c1 - c2) • u0 = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hu0)

lemma card_rank1_q :
    ((Finset.univ.filter (fun P : V K => IsRank1 P)).card : ℚ) =
      ((Fintype.card K : ℚ) ^ 3 - 1) * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) := by
  set S := Finset.univ.filter (fun uv : (Fin 3 → K) × (Fin 3 → K) => uv.1 ≠ 0 ∧ uv.2 ≠ 0)
  set T := Finset.univ.filter (fun P : V K => IsRank1 P)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun uv : (Fin 3 → K) × (Fin 3 → K) => outer uv.1 uv.2)
    (s := S) (t := T) (by
      intro ⟨u, v⟩ huv
      simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨u, v, huv.1, huv.2, rfl⟩)
  have hS : (S.card : ℚ) = ((Fintype.card K : ℚ) ^ 3 - 1) ^ 2 := by
    have hprod : S = (Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0)) ×ˢ
        (Finset.univ.filter (fun v : Fin 3 → K => v ≠ 0)) := by
      ext ⟨u, v⟩; simp [S]
    rw [hprod, Finset.card_product]
    push_cast; rw [card_nonzero_vec]; ring
  have hsum : (S.card : ℚ) = (T.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have h1 : (S.card : ℚ) = ∑ P ∈ T, ((S.filter (fun uv => outer uv.1 uv.2 = P)).card : ℚ) := by
      exact_mod_cast hfib
    rw [h1]
    have h2 : ∀ P ∈ T, ((S.filter (fun uv => outer uv.1 uv.2 = P)).card : ℚ) = (Fintype.card K : ℚ) - 1 := by
      intro P hP
      have hP' : IsRank1 P := (Finset.mem_filter.mp hP).2
      have hfeq : S.filter (fun uv => outer uv.1 uv.2 = P) =
          Finset.univ.filter (fun uv : (Fin 3 → K) × (Fin 3 → K) => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ outer uv.1 uv.2 = P) := by
        ext uv; simp [S, and_assoc]
      rw [hfeq, card_rank1_fiber P hP']
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := q_sub_one_ne_zero
  apply mul_right_cancel₀ hq1
  rw [← hsum, hS]; ring

lemma card_rank1_idem_q :
    ((Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) := by
  set S := Finset.univ.filter (fun uv : (Fin 3 → K) × (Fin 3 → K) => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.2 ⬝ᵥ uv.1 ≠ 0)
  set T := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun uv : (Fin 3 → K) × (Fin 3 → K) => outer uv.1 uv.2)
    (s := S) (t := T) (by
      intro ⟨u, v⟩ huv
      simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      exact ⟨⟨u, v, huv.1, huv.2.1, rfl⟩, by rw [trace_outer]; exact huv.2.2⟩)
  have hS : (S.card : ℚ) = ((Fintype.card K : ℚ) ^ 3 - 1) * ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) ^ 2) := by
    have h1 : S.card = ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → K => v ≠ 0),
        (Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u ≠ 0)).card := by
      have hbi : S = (Finset.univ.filter (fun v : Fin 3 → K => v ≠ 0)).biUnion
          (fun v => (Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u ≠ 0)).image (fun u => (u, v))) := by
        ext ⟨u, v⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hv, hvu⟩; exact ⟨v, hv, u, hvu, rfl, rfl⟩
        · rintro ⟨v', hv', u', hvu', rfl, rfl⟩
          refine ⟨?_, hv', hvu'⟩
          intro hu0; rw [hu0, dotProduct_zero] at hvu'; exact hvu' rfl
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro v _
        rw [Finset.card_image_of_injective _ (fun u1 u2 h => congrArg Prod.fst h)]
      · intro v1 _ v2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, _, rfl⟩
        rcases h2 with ⟨_, _, _, h2⟩
        exact hne h2.symm
    have hq : (S.card : ℚ) = ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → K => v ≠ 0),
        ((Finset.univ.filter (fun u : Fin 3 → K => v ⬝ᵥ u ≠ 0)).card : ℚ) := by exact_mod_cast h1
    rw [hq, Finset.sum_congr rfl (fun v hv => card_nonorth_vec (Finset.mem_filter.mp hv).2),
        Finset.sum_const, nsmul_eq_mul, card_nonzero_vec]
  have hsum : (S.card : ℚ) = (T.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have h1 : (S.card : ℚ) = ∑ P ∈ T, ((S.filter (fun uv => outer uv.1 uv.2 = P)).card : ℚ) := by
      exact_mod_cast hfib
    rw [h1]
    have h2 : ∀ P ∈ T, ((S.filter (fun uv => outer uv.1 uv.2 = P)).card : ℚ) = (Fintype.card K : ℚ) - 1 := by
      intro P hP
      have ⟨hP1, hPtr⟩ := (Finset.mem_filter.mp hP).2
      have hfeq : S.filter (fun uv => outer uv.1 uv.2 = P) =
          Finset.univ.filter (fun uv : (Fin 3 → K) × (Fin 3 → K) => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ outer uv.1 uv.2 = P) := by
        ext ⟨u, v⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hu, hv, _⟩, hEq⟩; exact ⟨hu, hv, hEq⟩
        · rintro ⟨hu, hv, hEq⟩
          refine ⟨⟨hu, hv, ?_⟩, hEq⟩
          rw [← trace_outer, hEq]; exact hPtr
      rw [hfeq, card_rank1_fiber P hP1]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := q_sub_one_ne_zero
  apply mul_right_cancel₀ hq1
  rw [← hsum, hS]; ring

lemma card_rank1_nilp_q :
    ((Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)).card : ℚ) =
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) := by
  have hsplit : (Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)).card +
      (Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)).card =
      (Finset.univ.filter (fun P : V K => IsRank1 P)).card := by
    have h := card_filter_add_not (Finset.univ.filter (fun P : V K => IsRank1 P))
      (fun P : V K => Matrix.trace P = 0)
    simp only [Finset.filter_filter] at h
    exact h
  have hq : ((Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)).card : ℚ) +
      ((Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)).card : ℚ) =
      ((Finset.univ.filter (fun P : V K => IsRank1 P)).card : ℚ) := by exact_mod_cast hsplit
  rw [card_rank1_idem_q, card_rank1_q] at hq
  linarith

lemma deg2_shift_unique {lam1 lam2 : K} {P1 P2 : V K}
    (hP1 : IsRank1 P1) (hP2 : IsRank1 P2) (heq : lam1 • (1 : V K) + P1 = lam2 • (1 : V K) + P2) :
    lam1 = lam2 ∧ P1 = P2 := by
  have hlam : lam1 = lam2 := by
    by_contra hne
    rcases hP1 with ⟨u1, v1, _, _, rfl⟩
    rcases hP2 with ⟨u2, v2, _, _, rfl⟩
    let psi : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun x => ![v1 ⬝ᵥ x, v2 ⬝ᵥ x]
        map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
        map_smul' := fun r x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
    have hker_pos : 0 < Module.finrank K (LinearMap.ker psi) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker psi
      have hle : Module.finrank K (LinearMap.range psi) ≤ 2 := by
        calc _ ≤ Module.finrank K (Fin 2 → K) := Submodule.finrank_le _
          _ = 2 := Module.finrank_fin_fun K
      rw [Module.finrank_fin_fun] at hrn; omega
    obtain ⟨x, hx_ker, hx_ne⟩ : ∃ x : Fin 3 → K, x ∈ LinearMap.ker psi ∧ x ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : LinearMap.ker psi = ⊥ := (Submodule.eq_bot_iff _).mpr hall
      rw [hbot, finrank_bot] at hker_pos; omega
    have hv1x : v1 ⬝ᵥ x = 0 := congrFun hx_ker 0
    have hv2x : v2 ⬝ᵥ x = 0 := congrFun hx_ker 1
    have houter_mv : ∀ u v : Fin 3 → K, (outer u v).mulVec x = (v ⬝ᵥ x) • u := by
      intro u v; ext i; simp [outer, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hev := congrArg (fun M : V K => M.mulVec x) heq
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, houter_mv, houter_mv, hv1x, hv2x, zero_smul, zero_smul, add_zero, add_zero] at hev
    have h0 : (lam1 - lam2) • x = 0 := by rw [sub_smul, hev, sub_self]
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hx_ne))
  subst hlam
  exact ⟨rfl, add_left_cancel heq⟩

lemma card_deg2_q :
    ((Finset.univ.filter (fun A : V K => IsDeg2 A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 3 - 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) := by
  set R1 := Finset.univ.filter (fun P : V K => IsRank1 P)
  have hbij : Finset.univ.filter (fun A : V K => IsDeg2 A) =
      ((Finset.univ : Finset K) ×ˢ R1).image (fun p => p.1 • (1 : V K) + p.2) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product, R1]
    constructor
    · rintro ⟨lam, hP⟩
      exact ⟨(lam, A - lam • (1 : V K)), hP, add_sub_cancel _ _⟩
    · rintro ⟨⟨lam, P⟩, hP, rfl⟩
      exact ⟨lam, by rw [add_sub_cancel_left]; exact hP⟩
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ]
    push_cast; rw [card_rank1_q]; ring
  · rintro ⟨lam1, P1⟩ h1 ⟨lam2, P2⟩ h2 heq
    have hP1 : IsRank1 P1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
    have hP2 : IsRank1 P2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
    have ⟨hl, hP⟩ := deg2_shift_unique hP1 hP2 heq
    exact Prod.ext hl hP

lemma card_regular_q :
    ((Finset.univ.filter (fun A : V K => IsRegular A)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 9 - (Fintype.card K : ℚ) -
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 3 - 1) *
          ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) := by
  have hdisj12 : Disjoint (Finset.univ.filter (fun A : V K => IsScalar A))
      (Finset.univ.filter (fun A : V K => IsDeg2 A)) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    exact isScalar_not_deg2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj123 : Disjoint (Finset.univ.filter (fun A : V K => IsScalar A) ∪
      Finset.univ.filter (fun A : V K => IsDeg2 A))
      (Finset.univ.filter (fun A : V K => IsRegular A)) := by
    rw [Finset.disjoint_left]; intro A h12 h3
    have hreg := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact isScalar_not_regular (Finset.mem_filter.mp h1).2 hreg
    · exact isDeg2_not_regular (Finset.mem_filter.mp h2).2 hreg
  have hunion : (Finset.univ.filter (fun A : V K => IsScalar A) ∪
      Finset.univ.filter (fun A : V K => IsDeg2 A)) ∪
      Finset.univ.filter (fun A : V K => IsRegular A) = Finset.univ := by
    ext A; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases trichotomy_V A with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum : (Finset.univ.filter (fun A : V K => IsScalar A)).card +
      (Finset.univ.filter (fun A : V K => IsDeg2 A)).card +
      (Finset.univ.filter (fun A : V K => IsRegular A)).card = Fintype.card K ^ 9 := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123,
        hunion, Finset.card_univ]
    change Fintype.card (Fin 3 → Fin 3 → K) = Fintype.card K ^ 9
    simp; ring
  have hq : ((Finset.univ.filter (fun A : V K => IsScalar A)).card : ℚ) +
      ((Finset.univ.filter (fun A : V K => IsDeg2 A)).card : ℚ) +
      ((Finset.univ.filter (fun A : V K => IsRegular A)).card : ℚ) = (Fintype.card K : ℚ) ^ 9 := by
    exact_mod_cast hsum
  rw [card_scalar_q, card_deg2_q] at hq
  linarith

/-! ### Part 4b: Exact counts inside `centSub E00` and `centSub E02` -/

def Is2x2Rank1 (a b c d : K) : Prop :=
  (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c

lemma card_K_ne_zero :
    ((Finset.univ.filter (fun x : K => x ≠ 0)).card : ℚ) = (Fintype.card K : ℚ) - 1 :=
  card_filter_ne_q (0 : K)

lemma card_2x2_rank1_q :
    ((Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2)).card : ℚ) =
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) := by
  set S := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2)
  set S1 := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 ≠ 0)
  set S2 := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 = 0 ∧ t.2.1 ≠ 0)
  set S3 := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 = 0 ∧ t.2.1 = 0)
  have h1 : (S1.card : ℚ) = ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ) ^ 2 := by
    have hbij : S1 = ((Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K)).image
        (fun p => (p.1, p.2.1, p.2.2, p.2.1 * p.2.2 * p.1⁻¹)) := by
      ext ⟨a, b, c, d⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, and_true,
        Prod.mk.injEq, Is2x2Rank1]
      constructor
      · rintro ⟨⟨_, had⟩, ha⟩
        refine ⟨(a, b, c), ha, rfl, rfl, rfl, ?_⟩
        field_simp [ha]; linear_combination -had
      · rintro ⟨⟨a', b', c'⟩, ha', rfl, rfl, rfl, rfl⟩
        refine ⟨⟨Or.inl ha', ?_⟩, ha'⟩
        field_simp [ha']
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_product, Finset.card_univ]
      push_cast; rw [card_K_ne_zero]; ring
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)
  have h2 : (S2.card : ℚ) = ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ) := by
    have hbij : S2 = ((Finset.univ.filter (fun b : K => b ≠ 0)) ×ˢ (Finset.univ : Finset K)).image
        (fun p => (0, p.1, 0, p.2)) := by
      ext ⟨a, b, c, d⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, and_true,
        Prod.mk.injEq, Is2x2Rank1]
      constructor
      · rintro ⟨⟨_, had⟩, rfl, hb⟩
        rw [zero_mul] at had
        have hc : c = 0 := (mul_eq_zero.mp had.symm).resolve_left hb
        exact ⟨(b, d), hb, rfl, rfl, hc.symm, rfl⟩
      · rintro ⟨⟨b', d'⟩, hb', rfl, rfl, rfl, rfl⟩
        exact ⟨⟨Or.inr (Or.inl hb'), by simp⟩, rfl, hb'⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_K_ne_zero]
    · rintro ⟨b1, d1⟩ _ ⟨b2, d2⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2.2
  have h3 : (S3.card : ℚ) = (Fintype.card K : ℚ) ^ 2 - 1 := by
    have hbij : S3 = (Finset.univ.filter (fun p : K × K => p ≠ (0, 0))).image
        (fun p => (0, 0, p.1, p.2)) := by
      ext ⟨a, b, c, d⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq, Is2x2Rank1]
      constructor
      · rintro ⟨⟨hne, _⟩, rfl, rfl⟩
        refine ⟨(c, d), ?_, rfl, rfl, rfl, rfl⟩
        rintro ⟨rfl, rfl⟩; simp at hne
      · rintro ⟨⟨c', d'⟩, hne, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨?_, by simp⟩, rfl, rfl⟩
        by_contra h; push Not at h; exact hne (Prod.ext h.2.2.1 h.2.2.2)
    rw [hbij, Finset.card_image_of_injOn]
    · have heq : Finset.univ.filter (fun p : K × K => p ≠ (0, 0)) = Finset.univ.erase (0, 0) := by
        ext p; simp [Finset.mem_erase]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨(0, 0)⟩)]
      simp [sq]
    · rintro ⟨c1, d1⟩ _ ⟨c2, d2⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2.1 h.2.2.2
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    exact (Finset.mem_filter.mp ht1).2.2 (Finset.mem_filter.mp ht2).2.2.1
  have hdisj123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro t ht12 ht3
    have ⟨_, h0, h1'⟩ := (Finset.mem_filter.mp ht3).2
    rcases Finset.mem_union.mp ht12 with ht1 | ht2
    · exact (Finset.mem_filter.mp ht1).2.2 h0
    · exact (Finset.mem_filter.mp ht2).2.2.2 h1'
  have hunion : (S1 ∪ S2) ∪ S3 = S := by
    ext t; simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1' : t.1 = 0 <;> by_cases h2' : t.2.1 = 0 <;> simp [h1', h2']
  have hsum : S.card = S1.card + S2.card + S3.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
  have hq : (S.card : ℚ) = (S1.card : ℚ) + (S2.card : ℚ) + (S3.card : ℚ) := by exact_mod_cast hsum
  rw [hq, h1, h2, h3]; ring

lemma card_2x2_rank1_nilp_q :
    ((Finset.univ.filter (fun t : K × K × K × K =>
      Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 = 0)).card : ℚ) =
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) := by
  set S := Finset.univ.filter (fun t : K × K × K × K =>
    Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 = 0)
  set S1 := Finset.univ.filter (fun t : K × K × K × K =>
    Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 = 0 ∧ t.1 ≠ 0)
  set S2 := Finset.univ.filter (fun t : K × K × K × K =>
    Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 = 0 ∧ t.1 = 0 ∧ t.2.1 ≠ 0)
  set S3 := Finset.univ.filter (fun t : K × K × K × K =>
    Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 = 0 ∧ t.1 = 0 ∧ t.2.1 = 0)
  have h1 : (S1.card : ℚ) = ((Fintype.card K : ℚ) - 1) ^ 2 := by
    have hbij : S1 = ((Finset.univ.filter (fun a : K => a ≠ 0)) ×ˢ
        (Finset.univ.filter (fun b : K => b ≠ 0))).image (fun p => (p.1, p.2, -(p.1 ^ 2) * p.2⁻¹, -p.1)) := by
      ext ⟨a, b, c, d⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, Prod.mk.injEq, Is2x2Rank1]
      constructor
      · rintro ⟨⟨_, had⟩, htr, ha⟩
        have hd : d = -a := eq_neg_of_add_eq_zero_right htr
        have hb : b ≠ 0 := by
          intro hb0; rw [hb0, zero_mul, hd, mul_neg] at had
          exact mul_ne_zero ha ha (neg_eq_zero.mp had)
        refine ⟨(a, b), ⟨ha, hb⟩, rfl, rfl, ?_, hd.symm⟩
        field_simp [hb]; linear_combination had - a * htr
      · rintro ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨Or.inl ha', ?_⟩, by ring, ha'⟩
        field_simp [hb']
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product]; push_cast; rw [card_K_ne_zero]; ring
    · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  have h2 : (S2.card : ℚ) = (Fintype.card K : ℚ) - 1 := by
    have hbij : S2 = (Finset.univ.filter (fun b : K => b ≠ 0)).image (fun b => (0, b, 0, 0)) := by
      ext ⟨a, b, c, d⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq, Is2x2Rank1]
      constructor
      · rintro ⟨⟨_, had⟩, htr, rfl, hb⟩
        rw [zero_add] at htr; subst htr; rw [zero_mul] at had
        exact ⟨b, hb, rfl, rfl, ((mul_eq_zero.mp had.symm).resolve_left hb).symm, rfl⟩
      · rintro ⟨b', hb', rfl, rfl, rfl, rfl⟩
        exact ⟨⟨Or.inr (Or.inl hb'), by simp⟩, by simp, rfl, hb'⟩
    rw [hbij, Finset.card_image_of_injOn]
    · exact card_K_ne_zero
    · intro b1 _ b2 _ h; simp only [Prod.mk.injEq] at h; exact h.2.1
  have h3 : (S3.card : ℚ) = (Fintype.card K : ℚ) - 1 := by
    have hbij : S3 = (Finset.univ.filter (fun c : K => c ≠ 0)).image (fun c => (0, 0, c, 0)) := by
      ext ⟨a, b, c, d⟩
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq, Is2x2Rank1]
      constructor
      · rintro ⟨⟨hne, _⟩, htr, rfl, rfl⟩
        rw [zero_add] at htr; subst htr
        have hc : c ≠ 0 := by intro hc0; subst hc0; simp at hne
        exact ⟨c, hc, rfl, rfl, rfl, rfl⟩
      · rintro ⟨c', hc', rfl, rfl, rfl, rfl⟩
        exact ⟨⟨Or.inr (Or.inr (Or.inl hc')), by simp⟩, by simp, rfl, rfl⟩
    rw [hbij, Finset.card_image_of_injOn]
    · exact card_K_ne_zero
    · intro c1 _ c2 _ h; simp only [Prod.mk.injEq] at h; exact h.2.2.1
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    exact (Finset.mem_filter.mp ht1).2.2.2 (Finset.mem_filter.mp ht2).2.2.2.1
  have hdisj123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro t ht12 ht3
    have ⟨_, _, h0, h1'⟩ := (Finset.mem_filter.mp ht3).2
    rcases Finset.mem_union.mp ht12 with ht1 | ht2
    · exact (Finset.mem_filter.mp ht1).2.2.2 h0
    · exact (Finset.mem_filter.mp ht2).2.2.2.2 h1'
  have hunion : (S1 ∪ S2) ∪ S3 = S := by
    ext t; simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1' : t.1 = 0 <;> by_cases h2' : t.2.1 = 0 <;> simp [h1', h2']
  have hsum : S.card = S1.card + S2.card + S3.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]
  have hq : (S.card : ℚ) = (S1.card : ℚ) + (S2.card : ℚ) + (S3.card : ℚ) := by exact_mod_cast hsum
  rw [hq, h1, h2, h3]; ring

lemma card_2x2_rank1_idem_q :
    ((Finset.univ.filter (fun t : K × K × K × K =>
      Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 ≠ 0)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) := by
  have hsplit := card_filter_add_not
    (Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2))
    (fun t : K × K × K × K => t.1 + t.2.2.2 = 0)
  simp only [Finset.filter_filter] at hsplit
  have hq : ((Finset.univ.filter (fun t : K × K × K × K =>
      Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 = 0)).card : ℚ) +
      ((Finset.univ.filter (fun t : K × K × K × K =>
      Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 ≠ 0)).card : ℚ) =
      ((Finset.univ.filter (fun t : K × K × K × K =>
      Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2)).card : ℚ) := by exact_mod_cast hsplit
  rw [card_2x2_rank1_nilp_q, card_2x2_rank1_q] at hq
  linarith

lemma outer_of_2x2_rank1 {a b c d : K} (h : Is2x2Rank1 a b c d) :
    ∃ u1 u2 v1 v2 : K, (u1 ≠ 0 ∨ u2 ≠ 0) ∧ (v1 ≠ 0 ∨ v2 ≠ 0) ∧
      a = u1 * v1 ∧ b = u1 * v2 ∧ c = u2 * v1 ∧ d = u2 * v2 := by
  rcases h with ⟨hne, had⟩
  by_cases ha : a ≠ 0
  · refine ⟨1, c * a⁻¹, a, b, Or.inl one_ne_zero, Or.inl ha, by ring, by ring,
      by field_simp [ha], by field_simp [ha]; linear_combination had⟩
  · push Not at ha; subst ha
    by_cases hb : b ≠ 0
    · refine ⟨1, d * b⁻¹, 0, b, Or.inl one_ne_zero, Or.inr hb, by ring, by ring,
        by rw [mul_zero]; rw [zero_mul] at had; exact (mul_eq_zero.mp had.symm).resolve_left hb,
        by field_simp [hb]⟩
    · push Not at hb; subst hb
      have hcd : c ≠ 0 ∨ d ≠ 0 := by rcases hne with h | h | h | h <;> tauto
      exact ⟨0, 1, c, d, Or.inr one_ne_zero, hcd, by ring, by ring, by ring, by ring⟩

lemma isDeg2_centSub_E00_iff {A : V K} (hA : A ∈ centSub (E00 : V K)) :
    IsDeg2 A ↔ (A 1 1 = A 2 2 ∧ A 1 2 = 0 ∧ A 2 1 = 0 ∧ A 0 0 ≠ A 1 1) ∨
      Is2x2Rank1 (A 1 1 - A 0 0) (A 1 2) (A 2 1) (A 2 2 - A 0 0) := by
  have ⟨h01, h02, h10, h20⟩ := (mem_centSub_E00 A).mp hA
  constructor
  · rintro ⟨lam, u, v, hu, hv, hEq⟩
    by_cases hlam : lam = A 0 0
    · right
      subst hlam
      have h00 : u 0 * v 0 = 0 := by
        have := congrFun (congrFun hEq 0) 0; simpa [outer] using this.symm
      have hu0 : u 0 = 0 := by
        by_contra h0
        have hv0 : v 0 = 0 := (mul_eq_zero.mp h00).resolve_left h0
        have hv1 : v 1 = 0 := by
          have := congrFun (congrFun hEq 0) 1
          simp [outer, h01] at this; exact this.resolve_left h0
        have hv2 : v 2 = 0 := by
          have := congrFun (congrFun hEq 0) 2
          simp [outer, h02] at this; exact this.resolve_left h0
        exact hv (funext fun j => by fin_cases j <;> assumption)
      have hv0 : v 0 = 0 := by
        by_contra h0
        have hu1 : u 1 = 0 := by
          have := congrFun (congrFun hEq 1) 0
          simp [outer, h10] at this; exact this.resolve_right h0
        have hu2 : u 2 = 0 := by
          have := congrFun (congrFun hEq 2) 0
          simp [outer, h20] at this; exact this.resolve_right h0
        exact hu (funext fun i => by fin_cases i <;> assumption)
      have h11 : A 1 1 - A 0 0 = u 1 * v 1 := by simpa [outer] using congrFun (congrFun hEq 1) 1
      have h12 : A 1 2 = u 1 * v 2 := by simpa [outer] using congrFun (congrFun hEq 1) 2
      have h21 : A 2 1 = u 2 * v 1 := by simpa [outer] using congrFun (congrFun hEq 2) 1
      have h22 : A 2 2 - A 0 0 = u 2 * v 2 := by simpa [outer] using congrFun (congrFun hEq 2) 2
      refine ⟨?_, by rw [h11, h12, h21, h22]; ring⟩
      by_contra hall; push Not at hall
      rcases hall with ⟨e1, e2, e3, e4⟩
      have hu12 : u 1 ≠ 0 ∨ u 2 ≠ 0 := by
        by_contra h; push Not at h
        exact hu (funext fun i => by fin_cases i <;> [exact hu0; exact h.1; exact h.2])
      have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra h; push Not at h
        exact hv (funext fun j => by fin_cases j <;> [exact hv0; exact h.1; exact h.2])
      rcases hu12 with h1 | h2 <;> rcases hv12 with k1 | k2
      · exact mul_ne_zero h1 k1 (h11 ▸ e1)
      · exact mul_ne_zero h1 k2 (h12 ▸ e2)
      · exact mul_ne_zero h2 k1 (h21 ▸ e3)
      · exact mul_ne_zero h2 k2 (h22 ▸ e4)
    · left
      have h00 : u 0 * v 0 = A 0 0 - lam := by simpa [outer] using (congrFun (congrFun hEq 0) 0).symm
      have h00_ne : u 0 * v 0 ≠ 0 := by rw [h00]; exact sub_ne_zero.mpr (Ne.symm hlam)
      have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul h00_ne
      have hv0 : v 0 ≠ 0 := right_ne_zero_of_mul h00_ne
      have hv1 : v 1 = 0 := by
        have := congrFun (congrFun hEq 0) 1; simp [outer, h01] at this
        exact this.resolve_left hu0
      have hv2 : v 2 = 0 := by
        have := congrFun (congrFun hEq 0) 2; simp [outer, h02] at this
        exact this.resolve_left hu0
      have h11 : A 1 1 = lam := sub_eq_zero.mp (by simpa [outer, hv1] using congrFun (congrFun hEq 1) 1)
      have h22 : A 2 2 = lam := sub_eq_zero.mp (by simpa [outer, hv2] using congrFun (congrFun hEq 2) 2)
      have h12 : A 1 2 = 0 := by simpa [outer, hv2] using congrFun (congrFun hEq 1) 2
      have h21 : A 2 1 = 0 := by simpa [outer, hv1] using congrFun (congrFun hEq 2) 1
      exact ⟨h11.trans h22.symm, h12, h21, by rw [h11]; exact Ne.symm hlam⟩
  · rintro (⟨h11, h12, h21, hne⟩ | hr1)
    · have he0 : (Pi.single 0 (1 : K) : Fin 3 → K) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      refine ⟨A 1 1, (A 0 0 - A 1 1) • (Pi.single 0 (1 : K) : Fin 3 → K), (Pi.single 0 (1 : K) : Fin 3 → K),
        smul_ne_zero (sub_ne_zero.mpr hne) he0, he0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [outer, Pi.single_apply, h01, h02, h10, h20, h11, h12, h21]
    · obtain ⟨u1, u2, v1, v2, hu, hv, e11, e12, e21, e22⟩ := outer_of_2x2_rank1 hr1
      refine ⟨A 0 0, ![0, u1, u2], ![0, v1, v2], ?_, ?_, ?_⟩
      · intro h; rcases hu with h1 | h2
        · exact h1 (by simpa using congrFun h 1)
        · exact h2 (by simpa using congrFun h 2)
      · intro h; rcases hv with h1 | h2
        · exact h1 (by simpa using congrFun h 1)
        · exact h2 (by simpa using congrFun h 2)
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [outer, h01, h02, h10, h20, e11, e12, e21, e22]

lemma isDeg2_centSub_E02_iff {A : V K} (hA : A ∈ centSub (E02 : V K)) :
    IsDeg2 A ↔ Is2x2Rank1 (A 0 1) (A 0 2) (A 1 1 - A 0 0) (A 1 2) := by
  have ⟨h10, h20, h21, h00⟩ := (mem_centSub_E02 A).mp hA
  constructor
  · rintro ⟨lam, u, v, hu, hv, hEq⟩
    have hlam : lam = A 0 0 := by
      by_contra hne
      have e00 : u 0 * v 0 = A 0 0 - lam := by simpa [outer] using (congrFun (congrFun hEq 0) 0).symm
      have e22 : u 2 * v 2 = A 0 0 - lam := by
        have := (congrFun (congrFun hEq 2) 2).symm; simp [outer, ← h00] at this; exact this
      have e20 : u 2 * v 0 = 0 := by simpa [outer, h20] using (congrFun (congrFun hEq 2) 0).symm
      have hsq : (A 0 0 - lam) * (A 0 0 - lam) = 0 := by
        calc (A 0 0 - lam) * (A 0 0 - lam) = (u 0 * v 0) * (u 2 * v 2) := by rw [e00, e22]
          _ = (u 2 * v 0) * (u 0 * v 2) := by ring
          _ = 0 := by rw [e20, zero_mul]
      exact sub_ne_zero.mpr (Ne.symm hne) (mul_self_eq_zero.mp hsq)
    subst hlam
    have e00 : u 0 * v 0 = 0 := by simpa [outer] using (congrFun (congrFun hEq 0) 0).symm
    have e10 : u 1 * v 0 = 0 := by simpa [outer, h10] using (congrFun (congrFun hEq 1) 0).symm
    have e20 : u 2 * v 0 = 0 := by simpa [outer, h20] using (congrFun (congrFun hEq 2) 0).symm
    have hv0 : v 0 = 0 := by
      by_contra h0
      exact hu (funext fun i => by
        fin_cases i
        · exact (mul_eq_zero.mp e00).resolve_right h0
        · exact (mul_eq_zero.mp e10).resolve_right h0
        · exact (mul_eq_zero.mp e20).resolve_right h0)
    have e21 : u 2 * v 1 = 0 := by simpa [outer, h21] using (congrFun (congrFun hEq 2) 1).symm
    have e22 : u 2 * v 2 = 0 := by
      have := (congrFun (congrFun hEq 2) 2).symm
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← h00, sub_self] at this
      simpa [outer] using this
    have hu2 : u 2 = 0 := by
      by_contra h0
      exact hv (funext fun j => by
        fin_cases j
        · exact hv0
        · exact (mul_eq_zero.mp e21).resolve_left h0
        · exact (mul_eq_zero.mp e22).resolve_left h0)
    have h01 : A 0 1 = u 0 * v 1 := by simpa [outer] using congrFun (congrFun hEq 0) 1
    have h02 : A 0 2 = u 0 * v 2 := by simpa [outer] using congrFun (congrFun hEq 0) 2
    have h11 : A 1 1 - A 0 0 = u 1 * v 1 := by simpa [outer] using congrFun (congrFun hEq 1) 1
    have h12 : A 1 2 = u 1 * v 2 := by simpa [outer] using congrFun (congrFun hEq 1) 2
    refine ⟨?_, by rw [h01, h02, h11, h12]; ring⟩
    by_contra hall; push Not at hall
    rcases hall with ⟨e1, e2, e3, e4⟩
    have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hu (funext fun i => by fin_cases i <;> [exact h.1; exact h.2; exact hu2])
    have hv12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h; push Not at h
      exact hv (funext fun j => by fin_cases j <;> [exact hv0; exact h.1; exact h.2])
    rcases hu01 with h1 | h2 <;> rcases hv12 with k1 | k2
    · exact mul_ne_zero h1 k1 (h01 ▸ e1)
    · exact mul_ne_zero h1 k2 (h02 ▸ e2)
    · exact mul_ne_zero h2 k1 (h11 ▸ e3)
    · exact mul_ne_zero h2 k2 (h12 ▸ e4)
  · intro hr1
    obtain ⟨u0, u1, v1, v2, hu, hv, e01, e02, e11, e12⟩ := outer_of_2x2_rank1 hr1
    refine ⟨A 0 0, ![u0, u1, 0], ![0, v1, v2], ?_, ?_, ?_⟩
    · intro h; rcases hu with h1 | h2
      · exact h1 (by simpa using congrFun h 0)
      · exact h2 (by simpa using congrFun h 1)
    · intro h; rcases hv with h1 | h2
      · exact h1 (by simpa using congrFun h 1)
      · exact h2 (by simpa using congrFun h 2)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [outer, h10, h20, h21, ← h00, e01, e02, e11, e12]

lemma card_centSub_E00_deg2_q :
    ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsDeg2 A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) +
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) := by
  set S := Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsDeg2 A)
  set S1 := Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧
    A 1 1 = A 2 2 ∧ A 1 2 = 0 ∧ A 2 1 = 0 ∧ A 0 0 ≠ A 1 1)
  set S2 := Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧
    Is2x2Rank1 (A 1 1 - A 0 0) (A 1 2) (A 2 1) (A 2 2 - A 0 0))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro A h1 h2
    have ⟨_, h11, h12, h21, hne⟩ := (Finset.mem_filter.mp h1).2
    have ⟨_, _, had⟩ := (Finset.mem_filter.mp h2).2
    rw [h12, h21, mul_zero, ← h11] at had
    exact sub_ne_zero.mpr (Ne.symm hne) (mul_self_eq_zero.mp had)
  have hunion : S1 ∪ S2 = S := by
    ext A; simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hA, h⟩ | ⟨hA, h⟩)
      · exact ⟨hA, (isDeg2_centSub_E00_iff hA).mpr (Or.inl h)⟩
      · exact ⟨hA, (isDeg2_centSub_E00_iff hA).mpr (Or.inr h)⟩
    · rintro ⟨hA, hdeg⟩
      rcases (isDeg2_centSub_E00_iff hA).mp hdeg with h | h
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, h⟩
  have h1 : (S1.card : ℚ) = (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have hbij : S1 = ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun d : K => d ≠ 0))).image
        (fun p => Matrix.of ![![p.1 + p.2, 0, 0], ![0, p.1, 0], ![0, 0, p.1]]) := by
      ext A
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hA, h11, h12, h21, hne⟩
        have ⟨h01, h02, h10, h20⟩ := (mem_centSub_E00 A).mp hA
        refine ⟨(A 1 1, A 0 0 - A 1 1), sub_ne_zero.mpr hne, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20, h11, h12, h21]
      · rintro ⟨⟨b, d⟩, hd, rfl⟩
        refine ⟨(mem_centSub_E00 _).mpr (by simp), by simp, by simp, by simp, ?_⟩
        simp [hd]
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_K_ne_zero]
    · rintro ⟨b1, d1⟩ _ ⟨b2, d2⟩ _ h
      have h11 : b1 = b2 := by simpa using congrFun (congrFun h 1) 1
      have h00 : b1 + d1 = b2 + d2 := by simpa using congrFun (congrFun h 0) 0
      subst h11; exact Prod.ext rfl (add_left_cancel h00)
  have h2 : (S2.card : ℚ) = (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) := by
    set R := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2)
    have hbij : S2 = ((Finset.univ : Finset K) ×ˢ R).image
        (fun p => Matrix.of ![![p.1, 0, 0], ![0, p.1 + p.2.1, p.2.2.1], ![0, p.2.2.2.1, p.1 + p.2.2.2.2]]) := by
      ext A
      simp only [S2, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hA, hr1⟩
        have ⟨h01, h02, h10, h20⟩ := (mem_centSub_E00 A).mp hA
        refine ⟨(A 0 0, A 1 1 - A 0 0, A 1 2, A 2 1, A 2 2 - A 0 0), hr1, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20]
      · rintro ⟨⟨a, x, y, z, w⟩, hr1, rfl⟩
        refine ⟨(mem_centSub_E00 _).mpr (by simp), ?_⟩
        have h11 : (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 1 1 -
            (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 0 0 = x := by simp
        have h22 : (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 2 2 -
            (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 0 0 = w := by simp
        rw [h11, h22]; exact hr1
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_2x2_rank1_q]; ring
    · rintro ⟨a1, x1, y1, z1, w1⟩ _ ⟨a2, x2, y2, z2, w2⟩ _ h
      have ea : a1 = a2 := by simpa using congrFun (congrFun h 0) 0
      subst ea
      have ex : x1 = x2 := by simpa using congrFun (congrFun h 1) 1
      have ey : y1 = y2 := by simpa using congrFun (congrFun h 1) 2
      have ez : z1 = z2 := by simpa using congrFun (congrFun h 2) 1
      have ew : w1 = w2 := by simpa using congrFun (congrFun h 2) 2
      exact Prod.ext rfl (Prod.ext ex (Prod.ext ey (Prod.ext ez ew)))
  have hsum : S.card = S1.card + S2.card := by rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hq : (S.card : ℚ) = (S1.card : ℚ) + (S2.card : ℚ) := by exact_mod_cast hsum
  rw [hq, h1, h2]

lemma card_centSub_E00_reg_q :
    ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1) := by
  have htot : ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K))).card : ℚ) =
      (Fintype.card K : ℚ) ^ 5 := by
    rw [card_submodule_eq, finrank_centSub_E00]; push_cast; rfl
  have hsc : ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsScalar A)).card : ℚ) =
      Fintype.card K := by
    have heq : Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsScalar A) =
        Finset.univ.filter (fun A : V K => IsScalar A) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro ⟨lam, rfl⟩; change (E00 : V K) * (lam • 1) = (lam • 1) * E00; simp
    rw [heq, card_scalar_q]
  set C := Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K))
  have hdisj12 : Disjoint (C.filter IsScalar) (C.filter IsDeg2) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    exact isScalar_not_deg2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj123 : Disjoint (C.filter IsScalar ∪ C.filter IsDeg2) (C.filter IsRegular) := by
    rw [Finset.disjoint_left]; intro A h12 h3
    have hreg := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact isScalar_not_regular (Finset.mem_filter.mp h1).2 hreg
    · exact isDeg2_not_regular (Finset.mem_filter.mp h2).2 hreg
  have hunion : (C.filter IsScalar ∪ C.filter IsDeg2) ∪ C.filter IsRegular = C := by
    ext A; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; rcases trichotomy_V A with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr ⟨h, h3⟩
  have hsum : (C.filter IsScalar).card + (C.filter IsDeg2).card + (C.filter IsRegular).card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123, hunion]
  simp only [C, Finset.filter_filter] at hsum
  have hq : ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsScalar A)).card : ℚ) +
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsDeg2 A)).card : ℚ) +
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A)).card : ℚ) =
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K))).card : ℚ) := by exact_mod_cast hsum
  rw [hsc, card_centSub_E00_deg2_q, htot] at hq
  linarith

lemma card_centSub_E02_deg2_q :
    ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsDeg2 A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) := by
  set S := Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsDeg2 A)
  set R := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2)
  have hbij : S = ((Finset.univ : Finset K) ×ˢ R).image
      (fun p => Matrix.of ![![p.1, p.2.1, p.2.2.1], ![0, p.1 + p.2.2.2.1, p.2.2.2.2], ![0, 0, p.1]]) := by
    ext A
    simp only [S, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hA, hdeg⟩
      have ⟨h10, h20, h21, h00⟩ := (mem_centSub_E02 A).mp hA
      have hr1 := (isDeg2_centSub_E02_iff hA).mp hdeg
      refine ⟨(A 0 0, A 0 1, A 0 2, A 1 1 - A 0 0, A 1 2), hr1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h20, h21, h00]
    · rintro ⟨⟨a, b, c, u, e⟩, hr1, rfl⟩
      have hmem : Matrix.of ![![a, b, c], ![0, a + u, e], ![0, 0, a]] ∈ centSub (E02 : V K) :=
        (mem_centSub_E02 _).mpr (by simp)
      refine ⟨hmem, (isDeg2_centSub_E02_iff hmem).mpr ?_⟩
      have h11 : (Matrix.of ![![a, b, c], ![0, a + u, e], ![0, 0, a]]) 1 1 -
          (Matrix.of ![![a, b, c], ![0, a + u, e], ![0, 0, a]]) 0 0 = u := by simp
      rw [h11]; exact hr1
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_2x2_rank1_q]; ring
  · rintro ⟨a1, b1, c1, u1, e1⟩ _ ⟨a2, b2, c2, u2, e2⟩ _ h
    have ea : a1 = a2 := by simpa using congrFun (congrFun h 0) 0
    subst ea
    have eb : b1 = b2 := by simpa using congrFun (congrFun h 0) 1
    have ec : c1 = c2 := by simpa using congrFun (congrFun h 0) 2
    have eu : u1 = u2 := by simpa using congrFun (congrFun h 1) 1
    have ee : e1 = e2 := by simpa using congrFun (congrFun h 1) 2
    exact Prod.ext rfl (Prod.ext eb (Prod.ext ec (Prod.ext eu ee)))

lemma card_centSub_E02_reg_q :
    ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2 := by
  have htot : ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K))).card : ℚ) =
      (Fintype.card K : ℚ) ^ 5 := by
    rw [card_submodule_eq, finrank_centSub_E02]; push_cast; rfl
  have hsc : ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsScalar A)).card : ℚ) =
      Fintype.card K := by
    have heq : Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsScalar A) =
        Finset.univ.filter (fun A : V K => IsScalar A) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro ⟨lam, rfl⟩; change (E02 : V K) * (lam • 1) = (lam • 1) * E02; simp
    rw [heq, card_scalar_q]
  set C := Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K))
  have hdisj12 : Disjoint (C.filter IsScalar) (C.filter IsDeg2) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    exact isScalar_not_deg2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj123 : Disjoint (C.filter IsScalar ∪ C.filter IsDeg2) (C.filter IsRegular) := by
    rw [Finset.disjoint_left]; intro A h12 h3
    have hreg := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact isScalar_not_regular (Finset.mem_filter.mp h1).2 hreg
    · exact isDeg2_not_regular (Finset.mem_filter.mp h2).2 hreg
  have hunion : (C.filter IsScalar ∪ C.filter IsDeg2) ∪ C.filter IsRegular = C := by
    ext A; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; rcases trichotomy_V A with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr ⟨h, h3⟩
  have hsum : (C.filter IsScalar).card + (C.filter IsDeg2).card + (C.filter IsRegular).card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123, hunion]
  simp only [C, Finset.filter_filter] at hsum
  have hq : ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsScalar A)).card : ℚ) +
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsDeg2 A)).card : ℚ) +
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A)).card : ℚ) =
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K))).card : ℚ) := by exact_mod_cast hsum
  rw [hsc, card_centSub_E02_deg2_q, htot] at hq
  linarith

lemma comm_2x2_rank1_iff {x y z w m1 m2 m3 m4 : K} (hQ : Is2x2Rank1 x y z w) :
    (m1 * x + m2 * z = x * m1 + y * m3 ∧ m1 * y + m2 * w = x * m2 + y * m4 ∧
     m3 * x + m4 * z = z * m1 + w * m3 ∧ m3 * y + m4 * w = z * m2 + w * m4) ↔
    ∃ r s : K, m1 = r + s * x ∧ m2 = s * y ∧ m3 = s * z ∧ m4 = r + s * w := by
  rcases hQ with ⟨hne, hdet⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hy : y ≠ 0
    · refine ⟨m1 - m2 * y⁻¹ * x, m2 * y⁻¹, by ring, by field_simp [hy], ?_, ?_⟩
      · field_simp [hy]; linear_combination -h1
      · field_simp [hy]; linear_combination -h2
    · push Not at hy; subst hy
      by_cases hz : z ≠ 0
      · refine ⟨m1 - m3 * z⁻¹ * x, m3 * z⁻¹, by ring, ?_, by field_simp [hz], ?_⟩
        · have : m2 * z = 0 := by linear_combination h1
          simp [(mul_eq_zero.mp this).resolve_right hz]
        · field_simp [hz]; linear_combination h3
      · push Not at hz; subst hz
        rw [mul_zero] at hdet
        rcases mul_eq_zero.mp hdet with rfl | rfl
        · have hw : w ≠ 0 := by rcases hne with h | h | h | h <;> tauto
          have hm2 : m2 = 0 := (mul_eq_zero.mp (by linear_combination h2 : m2 * w = 0)).resolve_right hw
          have hm3 : m3 = 0 := (mul_eq_zero.mp (by linear_combination -h3 : m3 * w = 0)).resolve_right hw
          exact ⟨m1, (m4 - m1) * w⁻¹, by ring, by simp [hm2], by simp [hm3], by field_simp [hw]; ring⟩
        · have hx : x ≠ 0 := by rcases hne with h | h | h | h <;> tauto
          have hm2 : m2 = 0 := (mul_eq_zero.mp (by linear_combination -h2 : m2 * x = 0)).resolve_right hx
          have hm3 : m3 = 0 := (mul_eq_zero.mp (by linear_combination h3 : m3 * x = 0)).resolve_right hx
          exact ⟨m4, (m1 - m4) * x⁻¹, by field_simp [hx]; ring, by simp [hm2], by simp [hm3], by ring⟩
  · rintro ⟨r, s, rfl, rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring, by ring⟩

lemma isRegular_E00_block_iff {x y z w a' r s : K} (hQ : Is2x2Rank1 x y z w) :
    IsRegular (Matrix.of ![![a', 0, 0], ![0, r + s * x, s * y], ![0, s * z, r + s * w]]) ↔
      s ≠ 0 ∧ a' ≠ r ∧ a' ≠ r + s * (x + w) := by
  set A : V K := Matrix.of ![![a', 0, 0], ![0, r + s * x, s * y], ![0, s * z, r + s * w]]
  rcases hQ with ⟨hne, hdet⟩
  have hQsq : ∀ i j : Fin 3, (A ^ 2) i j =
      (Matrix.of ![![a' ^ 2, 0, 0],
        ![0, r ^ 2 + s * (2 * r + s * (x + w)) * x, s * (2 * r + s * (x + w)) * y],
        ![0, s * (2 * r + s * (x + w)) * z, r ^ 2 + s * (2 * r + s * (x + w)) * w]]) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, A, Matrix.mul_apply, Fin.sum_univ_three] <;>
        first | linear_combination (s ^ 2) * (-hdet) | linear_combination (s ^ 2) * hdet | ring
  constructor
  · intro hreg
    refine ⟨?_, ?_, ?_⟩
    · intro hs0; subst hs0
      have h0 : (a' * r) • (1 : V K) + (-(a' + r)) • A + (1 : K) • A ^ 2 = 0 := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
          smul_eq_mul, hQsq]
        fin_cases i <;> fin_cases j <;> simp [A] <;> ring
      exact one_ne_zero (hreg _ _ _ h0).2.2
    · intro har; subst har
      have h0 : (a' * (a' + s * (x + w))) • (1 : V K) + (-(2 * a' + s * (x + w))) • A + (1 : K) • A ^ 2 = 0 := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
          smul_eq_mul, hQsq]
        fin_cases i <;> fin_cases j <;> simp [A] <;> ring
      exact one_ne_zero (hreg _ _ _ h0).2.2
    · intro har; subst har
      have h0 : (r * (r + s * (x + w))) • (1 : V K) + (-(2 * r + s * (x + w))) • A + (1 : K) • A ^ 2 = 0 := by
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
          smul_eq_mul, hQsq]
        fin_cases i <;> fin_cases j <;> simp [A] <;> ring
      exact one_ne_zero (hreg _ _ _ h0).2.2
  · rintro ⟨hs, har1, har2⟩ c0 c1 c2 hlin
    have e00 : c0 + c1 * a' + c2 * a' ^ 2 = 0 := by
      have := congrFun (congrFun hlin 0) 0
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, hQsq] at this
      simpa [A] using this
    have e11 : (c0 + c1 * r + c2 * r ^ 2) + s * (c1 + c2 * (2 * r + s * (x + w))) * x = 0 := by
      have := congrFun (congrFun hlin 1) 1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, hQsq] at this
      simp only [A, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
        ↓reduceIte, mul_one] at this
      linear_combination this
    have e12 : s * (c1 + c2 * (2 * r + s * (x + w))) * y = 0 := by
      have := congrFun (congrFun hlin 1) 2
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, hQsq] at this
      simp [A] at this
      linear_combination this
    have e21 : s * (c1 + c2 * (2 * r + s * (x + w))) * z = 0 := by
      have := congrFun (congrFun hlin 2) 1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, hQsq] at this
      simp [A] at this
      linear_combination this
    have e22 : (c0 + c1 * r + c2 * r ^ 2) + s * (c1 + c2 * (2 * r + s * (x + w))) * w = 0 := by
      have := congrFun (congrFun hlin 2) 2
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, hQsq] at this
      simp only [A, Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        ↓reduceIte, mul_one] at this
      linear_combination this
    set K1 := c0 + c1 * r + c2 * r ^ 2
    set K2 := s * (c1 + c2 * (2 * r + s * (x + w)))
    have hK2 : K2 = 0 := by
      by_contra hK2_ne
      have hy0 : y = 0 := (mul_eq_zero.mp e12).resolve_left hK2_ne
      have hz0 : z = 0 := (mul_eq_zero.mp e21).resolve_left hK2_ne
      rw [hy0, hz0, mul_zero] at hdet
      have hxw : K2 * (x - w) = 0 := by linear_combination e11 - e22
      have hx_eq_w : x = w := sub_eq_zero.mp ((mul_eq_zero.mp hxw).resolve_left hK2_ne)
      rw [hx_eq_w] at hdet
      have hw0 : w = 0 := mul_self_eq_zero.mp hdet
      rw [hw0] at hx_eq_w
      rcases hne with h | h | h | h
      · exact h hx_eq_w
      · exact h hy0
      · exact h hz0
      · exact h hw0
    have hK1 : K1 = 0 := by linear_combination e11 - x * hK2
    have hlin2 : c1 + c2 * (2 * r + s * (x + w)) = 0 := (mul_eq_zero.mp hK2).resolve_left hs
    have hprod : c2 * (a' - r) * (a' - (r + s * (x + w))) = 0 := by
      linear_combination e00 - hK1 - (a' - r) * hlin2
    have hc2 : c2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr har2))).resolve_right (sub_ne_zero.mpr har1)
    have hc1 : c1 = 0 := by linear_combination hlin2 - (2 * r + s * (x + w)) * hc2
    have hc0 : c0 = 0 := by linear_combination hK1 - r * hc1 - r ^ 2 * hc2
    exact ⟨hc0, hc1, hc2⟩

lemma card_centSub_E00_reg_deg2_comm_q :
    ((Finset.univ.filter (fun p : V K × V K =>
      p.1 ∈ centSub (E00 : V K) ∧ p.2 ∈ centSub (E00 : V K) ∧
      IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) +
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) - 2)) +
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2) := by
  set Bset := Finset.univ.filter (fun B : V K => B ∈ centSub (E00 : V K) ∧ IsDeg2 B)
  set Pset := Finset.univ.filter (fun p : V K × V K =>
    p.1 ∈ centSub (E00 : V K) ∧ p.2 ∈ centSub (E00 : V K) ∧
    IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)
  have hfib : Pset.card = ∑ B ∈ Bset,
      (Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Pset) (t := Bset) (by
      intro ⟨A, B⟩ hAB; simp only [Pset, Bset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
      exact ⟨hAB.2.1, hAB.2.2.2.1⟩)
    rw [h]
    apply Finset.sum_congr rfl; intro B hB
    have ⟨hBc, hBdeg⟩ := (Finset.mem_filter.mp hB).2
    have hbij : Pset.filter (fun p => p.2 = B) =
        (Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).image
          (fun A => (A, B)) := by
      ext ⟨A, B'⟩
      simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hAc, _, hAreg, _, hcomm⟩, rfl⟩; exact ⟨A, ⟨hAc, hAreg, hcomm⟩, rfl, rfl⟩
      · rintro ⟨A', ⟨hAc, hAreg, hcomm⟩, rfl, rfl⟩; exact ⟨⟨hAc, hBc, hAreg, hBdeg, hcomm⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a1 a2 h => congrArg Prod.fst h)]
  -- Partition Bset into B1 (scalar + c•E00), B2a (2x2 rank-1 idem), B2b (2x2 rank-1 nilp)
  set B1 := Bset.filter (fun B => B 1 1 = B 2 2 ∧ B 1 2 = 0 ∧ B 2 1 = 0 ∧ B 0 0 ≠ B 1 1)
  set B2a := Bset.filter (fun B => Is2x2Rank1 (B 1 1 - B 0 0) (B 1 2) (B 2 1) (B 2 2 - B 0 0) ∧
    (B 1 1 - B 0 0) + (B 2 2 - B 0 0) ≠ 0)
  set B2b := Bset.filter (fun B => Is2x2Rank1 (B 1 1 - B 0 0) (B 1 2) (B 2 1) (B 2 2 - B 0 0) ∧
    (B 1 1 - B 0 0) + (B 2 2 - B 0 0) = 0)
  have hB_disj1 : Disjoint B1 B2a := by
    rw [Finset.disjoint_left]; intro B h1 h2
    have ⟨h11, h12, h21, hne⟩ := (Finset.mem_filter.mp h1).2
    have ⟨⟨_, had⟩, _⟩ := (Finset.mem_filter.mp h2).2
    rw [h12, h21, mul_zero, ← h11] at had
    exact sub_ne_zero.mpr (Ne.symm hne) (mul_self_eq_zero.mp had)
  have hB_disj2 : Disjoint (B1 ∪ B2a) B2b := by
    rw [Finset.disjoint_left]; intro B h12 h3
    have ⟨⟨_, had⟩, htr0⟩ := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have ⟨h11, h12', h21, hne⟩ := (Finset.mem_filter.mp h1).2
      rw [h12', h21, mul_zero, ← h11] at had
      exact sub_ne_zero.mpr (Ne.symm hne) (mul_self_eq_zero.mp had)
    · exact (Finset.mem_filter.mp h2).2.2 htr0
  have hB_union : (B1 ∪ B2a) ∪ B2b = Bset := by
    ext B; simp only [B1, B2a, B2b, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      have ⟨hBc, hBdeg⟩ := (Finset.mem_filter.mp h).2
      rcases (isDeg2_centSub_E00_iff hBc).mp hBdeg with h1 | h2
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases htr : (B 1 1 - B 0 0) + (B 2 2 - B 0 0) = 0
        · exact Or.inr ⟨h, h2, htr⟩
        · exact Or.inl (Or.inr ⟨h, h2, htr⟩)
  -- Fiber size for B ∈ B1
  have hfib1 : ∀ B ∈ B1,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1) := by
    intro B hB
    have hBmem : B ∈ Bset := (Finset.mem_filter.mp hB).1
    have hBc : B ∈ centSub (E00 : V K) := (Finset.mem_filter.mp hBmem).2.1
    have ⟨b01, b02, b10, b20⟩ := (mem_centSub_E00 B).mp hBc
    have ⟨h11, h12, h21, _⟩ := (Finset.mem_filter.mp hB).2
    have heq : Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A) =
        Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; refine ⟨h1, h2, ?_⟩
        have ⟨a01, a02, a10, a20⟩ := (mem_centSub_E00 A).mp h1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, a01, a02, a10, a20, b01, b02, b10, b20, h11, h12, h21] <;> ring
    rw [heq, card_centSub_E00_reg_q]
  -- Fiber size for B ∈ B2a or B ∈ B2b
  have hfib2 : ∀ B ∈ Bset, Is2x2Rank1 (B 1 1 - B 0 0) (B 1 2) (B 2 1) (B 2 2 - B 0 0) →
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
      if (B 1 1 - B 0 0) + (B 2 2 - B 0 0) ≠ 0 then
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) - 2)
      else
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2 := by
    intro B hB hQ
    have hBc : B ∈ centSub (E00 : V K) := (Finset.mem_filter.mp hB).2.1
    have ⟨b01, b02, b10, b20⟩ := (mem_centSub_E00 B).mp hBc
    set x := B 1 1 - B 0 0; set y := B 1 2; set z := B 2 1; set w := B 2 2 - B 0 0
    set T := Finset.univ.filter (fun t : K × K × K => t.2.2 ≠ 0 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.1 + t.2.2 * (x + w))
    have hbij : Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A) =
        T.image (fun t => Matrix.of ![![t.1, 0, 0], ![0, t.2.1 + t.2.2 * x, t.2.2 * y], ![0, t.2.2 * z, t.2.1 + t.2.2 * w]]) := by
      ext A
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hAc, hAreg, hcomm⟩
        have ⟨a01, a02, a10, a20⟩ := (mem_centSub_E00 A).mp hAc
        have hcomm2 : A 1 1 * x + A 1 2 * z = x * A 1 1 + y * A 2 1 ∧
            A 1 1 * y + A 1 2 * w = x * A 1 2 + y * A 2 2 ∧
            A 2 1 * x + A 2 2 * z = z * A 1 1 + w * A 2 1 ∧
            A 2 1 * y + A 2 2 * w = z * A 1 2 + w * A 2 2 := by
          have c11 := congrFun (congrFun hcomm 1) 1
          have c12 := congrFun (congrFun hcomm 1) 2
          have c21 := congrFun (congrFun hcomm 2) 1
          have c22 := congrFun (congrFun hcomm 2) 2
          simp only [Matrix.mul_apply, Fin.sum_univ_three, a01, a02, a10, a20, b01, b02, b10, b20,
            mul_zero, zero_mul, zero_add] at c11 c12 c21 c22
          refine ⟨by dsimp [x, y, z, w]; linear_combination c11,
                  by dsimp [x, y, z, w]; linear_combination c12,
                  by dsimp [x, y, z, w]; linear_combination c21,
                  by dsimp [x, y, z, w]; linear_combination c22⟩
        obtain ⟨r, s, h11, h12, h21, h22⟩ := (comm_2x2_rank1_iff hQ).mp hcomm2
        have hAeq : A = Matrix.of ![![A 0 0, 0, 0], ![0, r + s * x, s * y], ![0, s * z, r + s * w]] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [a01, a02, a10, a20, h11, h12, h21, h22]
        rw [hAeq] at hAreg
        exact ⟨(A 0 0, r, s), (isRegular_E00_block_iff hQ).mp hAreg, hAeq.symm⟩
      · rintro ⟨⟨a', r, s⟩, hcond, rfl⟩
        refine ⟨(mem_centSub_E00 _).mpr (by simp), (isRegular_E00_block_iff hQ).mpr hcond, ?_⟩
        have h2 := (comm_2x2_rank1_iff hQ).mpr ⟨r, s, rfl, rfl, rfl, rfl⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Matrix.of_apply,
            Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, b01, b02, b10, b20, mul_zero, zero_mul, zero_add, add_zero] <;>
          first | ring | (dsimp [x, y, z, w] at h2; linear_combination h2.1) |
            (dsimp [x, y, z, w] at h2; linear_combination h2.2.1) |
            (dsimp [x, y, z, w] at h2; linear_combination h2.2.2.1) |
            (dsimp [x, y, z, w] at h2; linear_combination h2.2.2.2)
    rw [hbij, Finset.card_image_of_injOn]
    · -- Count T = {(a', r, s) : s ≠ 0 ∧ a' ≠ r ∧ a' ≠ r + s*(x+w)}
      have hT : (T.card : ℚ) = ∑ rs ∈ (Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun s : K => s ≠ 0)),
          ((Finset.univ.filter (fun a' : K => a' ≠ rs.1 ∧ a' ≠ rs.1 + rs.2 * (x + w))).card : ℚ) := by
        have hbi : T = ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun s : K => s ≠ 0))).biUnion
            (fun rs => (Finset.univ.filter (fun a' : K => a' ≠ rs.1 ∧ a' ≠ rs.1 + rs.2 * (x + w))).image
              (fun a' => (a', rs.1, rs.2))) := by
          ext ⟨a', r, s⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hs, h1, h2⟩; exact ⟨(r, s), hs, a', ⟨h1, h2⟩, rfl, rfl, rfl⟩
          · rintro ⟨⟨r', s'⟩, hs', a'', ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨hs', h1, h2⟩
        have hc : T.card = ∑ rs ∈ (Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun s : K => s ≠ 0)),
            (Finset.univ.filter (fun a' : K => a' ≠ rs.1 ∧ a' ≠ rs.1 + rs.2 * (x + w))).card := by
          rw [hbi, Finset.card_biUnion]
          · apply Finset.sum_congr rfl; intro rs _
            rw [Finset.card_image_of_injective _ (fun a1 a2 h => congrArg Prod.fst h)]
          · intro rs1 _ rs2 _ hne
            dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro ⟨a', r, s⟩ h1 h2
            simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨_, _, _, rfl, rfl⟩
            rcases h2 with ⟨_, _, _, hr, hs⟩
            exact hne (Prod.ext hr.symm hs.symm)
        exact_mod_cast hc
      rw [hT]
      split_ifs with htr
      · have hconst : ∀ rs ∈ (Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun s : K => s ≠ 0)),
            ((Finset.univ.filter (fun a' : K => a' ≠ rs.1 ∧ a' ≠ rs.1 + rs.2 * (x + w))).card : ℚ) =
            (Fintype.card K : ℚ) - 2 := by
          intro ⟨r, s⟩ hrs
          have hs : s ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hrs).2).2
          have hne : r ≠ r + s * (x + w) := by
            intro heq; exact mul_ne_zero hs htr (by linear_combination -heq)
          have heq : Finset.univ.filter (fun a' : K => a' ≠ r ∧ a' ≠ r + s * (x + w)) =
              (Finset.univ.erase r).erase (r + s * (x + w)) := by
            ext a'; simp [Finset.mem_erase, and_comm]
          have hmem : r + s * (x + w) ∈ (Finset.univ : Finset K).erase r :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
          have hcard2 : 2 ≤ Fintype.card K := by
            have := Finset.card_le_univ ({r, r + s * (x + w)} : Finset K)
            rwa [Finset.card_pair hne] at this
          rw [heq, Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ r),
              Finset.card_univ]
          have hsub : (Fintype.card K - 1 - 1 : ℕ) = Fintype.card K - 2 := by omega
          rw [hsub, Nat.cast_sub hcard2]; norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ]
        push_cast; rw [card_K_ne_zero]
      · push Not at htr
        have hconst : ∀ rs ∈ (Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun s : K => s ≠ 0)),
            ((Finset.univ.filter (fun a' : K => a' ≠ rs.1 ∧ a' ≠ rs.1 + rs.2 * (x + w))).card : ℚ) =
            (Fintype.card K : ℚ) - 1 := by
          intro ⟨r, s⟩ _
          have heq : Finset.univ.filter (fun a' : K => a' ≠ r ∧ a' ≠ r + s * (x + w)) =
              Finset.univ.filter (fun a' : K => a' ≠ r) := by ext a'; simp [htr]
          rw [heq]; convert card_filter_ne_q r using 2
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ]
        push_cast; rw [card_K_ne_zero]; ring
    · rintro ⟨a1, r1, s1⟩ _ ⟨a2, r2, s2⟩ _ h
      have ea : a1 = a2 := by simpa using congrFun (congrFun h 0) 0
      have e11 : r1 + s1 * x = r2 + s2 * x := by simpa using congrFun (congrFun h 1) 1
      have e12 : s1 * y = s2 * y := by simpa using congrFun (congrFun h 1) 2
      have e21 : s1 * z = s2 * z := by simpa using congrFun (congrFun h 2) 1
      have e22 : r1 + s1 * w = r2 + s2 * w := by simpa using congrFun (congrFun h 2) 2
      rcases hQ with ⟨hne, hdet⟩
      have es : s1 = s2 := by
        by_contra hsne
        have hy0 : y = 0 := (mul_eq_zero.mp (by linear_combination e12 : (s1 - s2) * y = 0)).resolve_left (sub_ne_zero.mpr hsne)
        have hz0 : z = 0 := (mul_eq_zero.mp (by linear_combination e21 : (s1 - s2) * z = 0)).resolve_left (sub_ne_zero.mpr hsne)
        have hxw : x = w := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination e11 - e22 : (s1 - s2) * (x - w) = 0)).resolve_left (sub_ne_zero.mpr hsne))
        rw [hy0, hz0, mul_zero, hxw] at hdet
        have hw0 : w = 0 := mul_self_eq_zero.mp hdet
        rw [hw0] at hxw
        rcases hne with h | h | h | h
        · exact h hxw
        · exact h hy0
        · exact h hz0
        · exact h hw0
      subst es
      exact Prod.ext ea (Prod.ext (by linear_combination e11) rfl)
  -- Now sum over B1, B2a, B2b and evaluate their cardinalities!
  have hB1_card : (B1.card : ℚ) = (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have hbij : B1 = ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun d : K => d ≠ 0))).image
        (fun p => Matrix.of ![![p.1 + p.2, 0, 0], ![0, p.1, 0], ![0, 0, p.1]]) := by
      ext B; dsimp only [B1, Bset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨hBc, _⟩, h11, h12, h21, hne⟩
        have ⟨b01, b02, b10, b20⟩ := (mem_centSub_E00 B).mp hBc
        refine ⟨(B 1 1, B 0 0 - B 1 1), sub_ne_zero.mpr hne, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [b01, b02, b10, b20, h11, h12, h21]
      · rintro ⟨⟨b, d⟩, hd, rfl⟩
        have hBc : Matrix.of ![![b + d, 0, 0], ![0, b, 0], ![0, 0, b]] ∈ centSub (E00 : V K) :=
          (mem_centSub_E00 _).mpr (by simp)
        refine ⟨⟨hBc, (isDeg2_centSub_E00_iff hBc).mpr (Or.inl ⟨by simp, by simp, by simp, by simp [hd]⟩)⟩,
          by simp, by simp, by simp, by simp [hd]⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_K_ne_zero]
    · rintro ⟨b1, d1⟩ _ ⟨b2, d2⟩ _ h
      have h11 : b1 = b2 := by simpa using congrFun (congrFun h 1) 1
      subst h11; exact Prod.ext rfl (by simpa using congrFun (congrFun h 0) 0)
  have hB2a_card : (B2a.card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) := by
    set R := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 ≠ 0)
    have hbij : B2a = ((Finset.univ : Finset K) ×ˢ R).image
        (fun p => Matrix.of ![![p.1, 0, 0], ![0, p.1 + p.2.1, p.2.2.1], ![0, p.2.2.2.1, p.1 + p.2.2.2.2]]) := by
      ext B; dsimp only [B2a, Bset, R]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨hBc, _⟩, hr1, htr⟩
        have ⟨b01, b02, b10, b20⟩ := (mem_centSub_E00 B).mp hBc
        refine ⟨(B 0 0, B 1 1 - B 0 0, B 1 2, B 2 1, B 2 2 - B 0 0), ⟨hr1, htr⟩, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [b01, b02, b10, b20]
      · rintro ⟨⟨a, x, y, z, w⟩, ⟨hr1, htr⟩, rfl⟩
        have hBc : Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]] ∈ centSub (E00 : V K) :=
          (mem_centSub_E00 _).mpr (by simp)
        have h11 : (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 1 1 -
            (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 0 0 = x := by simp
        have h22 : (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 2 2 -
            (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 0 0 = w := by simp
        refine ⟨⟨hBc, (isDeg2_centSub_E00_iff hBc).mpr (Or.inr (by rw [h11, h22]; exact hr1))⟩,
          by rw [h11, h22]; exact hr1, by rw [h11, h22]; exact htr⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_2x2_rank1_idem_q]; ring
    · rintro ⟨a1, x1, y1, z1, w1⟩ _ ⟨a2, x2, y2, z2, w2⟩ _ h
      have ea : a1 = a2 := by simpa using congrFun (congrFun h 0) 0
      subst ea
      exact Prod.ext rfl (Prod.ext (by simpa using congrFun (congrFun h 1) 1)
        (Prod.ext (by simpa using congrFun (congrFun h 1) 2)
          (Prod.ext (by simpa using congrFun (congrFun h 2) 1)
            (by simpa using congrFun (congrFun h 2) 2))))
  have hB2b_card : (B2b.card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) := by
    set R := Finset.univ.filter (fun t : K × K × K × K => Is2x2Rank1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.1 + t.2.2.2 = 0)
    have hbij : B2b = ((Finset.univ : Finset K) ×ˢ R).image
        (fun p => Matrix.of ![![p.1, 0, 0], ![0, p.1 + p.2.1, p.2.2.1], ![0, p.2.2.2.1, p.1 + p.2.2.2.2]]) := by
      ext B; dsimp only [B2b, Bset, R]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨hBc, _⟩, hr1, htr⟩
        have ⟨b01, b02, b10, b20⟩ := (mem_centSub_E00 B).mp hBc
        refine ⟨(B 0 0, B 1 1 - B 0 0, B 1 2, B 2 1, B 2 2 - B 0 0), ⟨hr1, htr⟩, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [b01, b02, b10, b20]
      · rintro ⟨⟨a, x, y, z, w⟩, ⟨hr1, htr⟩, rfl⟩
        have hBc : Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]] ∈ centSub (E00 : V K) :=
          (mem_centSub_E00 _).mpr (by simp)
        have h11 : (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 1 1 -
            (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 0 0 = x := by simp
        have h22 : (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 2 2 -
            (Matrix.of ![![a, 0, 0], ![0, a + x, y], ![0, z, a + w]]) 0 0 = w := by simp
        refine ⟨⟨hBc, (isDeg2_centSub_E00_iff hBc).mpr (Or.inr (by rw [h11, h22]; exact hr1))⟩,
          by rw [h11, h22]; exact hr1, by rw [h11, h22]; exact htr⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_2x2_rank1_nilp_q]; ring
    · rintro ⟨a1, x1, y1, z1, w1⟩ _ ⟨a2, x2, y2, z2, w2⟩ _ h
      have ea : a1 = a2 := by simpa using congrFun (congrFun h 0) 0
      subst ea
      exact Prod.ext rfl (Prod.ext (by simpa using congrFun (congrFun h 1) 1)
        (Prod.ext (by simpa using congrFun (congrFun h 1) 2)
          (Prod.ext (by simpa using congrFun (congrFun h 2) 1)
            (by simpa using congrFun (congrFun h 2) 2))))
  have hsum_q : (Pset.card : ℚ) = ∑ B ∈ Bset,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) := by
    exact_mod_cast hfib
  have hs1 : ∑ B ∈ B1,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) := by
    rw [Finset.sum_congr rfl hfib1, Finset.sum_const, nsmul_eq_mul, hB1_card]
  have hs2a : ∑ B ∈ B2a,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) - 2)) := by
    have hconst : ∀ B ∈ B2a,
        ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) - 2) := by
      intro B hB
      have h := hfib2 B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2.1
      rw [if_pos (Finset.mem_filter.mp hB).2.2] at h; exact h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hB2a_card]
  have hs2b : ∑ B ∈ B2b,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2) := by
    have hconst : ∀ B ∈ B2b,
        ((Finset.univ.filter (fun A : V K => A ∈ centSub (E00 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2 := by
      intro B hB
      have h := hfib2 B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2.1
      rw [if_neg (not_not.mpr (Finset.mem_filter.mp hB).2.2)] at h; exact h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hB2b_card]
  rw [hsum_q, ← hB_union, Finset.sum_union hB_disj2, Finset.sum_union hB_disj1, hs1, hs2a, hs2b]

lemma isRegular_centSub_E02_iff {A : V K} (hA : A ∈ centSub (E02 : V K)) :
    IsRegular A ↔ A 0 1 * A 1 2 ≠ A 0 2 * (A 1 1 - A 0 0) := by
  have ⟨h10, h20, h21, h00⟩ := (mem_centSub_E02 A).mp hA
  constructor
  · intro hreg heq
    have hnot_sc : ¬ IsScalar A := fun h => isScalar_not_regular h hreg
    have hnot_deg2 : ¬ IsDeg2 A := fun h => isDeg2_not_regular h hreg
    have h0 : A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 1 - A 0 0 = 0 ∧ A 1 2 = 0 := by
      by_contra hne; push Not at hne
      apply hnot_deg2
      rw [isDeg2_centSub_E02_iff hA]
      refine ⟨?_, heq⟩
      by_contra hall; push Not at hall
      exact hne hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
    apply hnot_sc
    refine ⟨A 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h10, h20, h21, ← h00, h0.1, h0.2.1, sub_eq_zero.mp h0.2.2.1, h0.2.2.2]
  · intro hne
    rcases trichotomy_V A with ⟨lam, rfl⟩ | hdeg2 | hreg
    · exfalso; apply hne; simp
    · exfalso; exact hne ((isDeg2_centSub_E02_iff hA).mp hdeg2).2
    · exact hreg

lemma card_centSub_E02_reg_deg2_comm_q :
    ((Finset.univ.filter (fun p : V K × V K =>
      p.1 ∈ centSub (E02 : V K) ∧ p.2 ∈ centSub (E02 : V K) ∧
      IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) +
      (Fintype.card K : ℚ) ^ 3 * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2) := by
  set Bset := Finset.univ.filter (fun B : V K => B ∈ centSub (E02 : V K) ∧ IsDeg2 B)
  set Pset := Finset.univ.filter (fun p : V K × V K =>
    p.1 ∈ centSub (E02 : V K) ∧ p.2 ∈ centSub (E02 : V K) ∧
    IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)
  have hfib : Pset.card = ∑ B ∈ Bset,
      (Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Pset) (t := Bset) (by
      intro ⟨A, B⟩ hAB; simp only [Pset, Bset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
      exact ⟨hAB.2.1, hAB.2.2.2.1⟩)
    rw [h]
    apply Finset.sum_congr rfl; intro B hB
    have ⟨hBc, hBdeg⟩ := (Finset.mem_filter.mp hB).2
    have hbij : Pset.filter (fun p => p.2 = B) =
        (Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A)).image
          (fun A => (A, B)) := by
      ext ⟨A, B'⟩
      simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hAc, _, hAreg, _, hcomm⟩, rfl⟩; exact ⟨A, ⟨hAc, hAreg, hcomm⟩, rfl, rfl⟩
      · rintro ⟨A', ⟨hAc, hAreg, hcomm⟩, rfl, rfl⟩; exact ⟨⟨hAc, hBc, hAreg, hBdeg, hcomm⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a1 a2 h => congrArg Prod.fst h)]
  set B1 := Bset.filter (fun B => B 1 1 = B 0 0 ∧ B 0 1 = 0 ∧ B 1 2 = 0)
  set B2 := Bset.filter (fun B => B 1 1 ≠ B 0 0)
  set B3 := Bset.filter (fun B => B 1 1 = B 0 0 ∧ (B 0 1 ≠ 0 ∨ B 1 2 ≠ 0))
  have hB_disj1 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]; intro B h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
  have hB_disj2 : Disjoint (B1 ∪ B2) B3 := by
    rw [Finset.disjoint_left]; intro B h12 h3
    have ⟨h11, hne⟩ := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have ⟨_, h01, h12'⟩ := (Finset.mem_filter.mp h1).2
      rcases hne with h | h
      · exact h h01
      · exact h h12'
    · exact (Finset.mem_filter.mp h2).2 h11
  have hB_union : (B1 ∪ B2) ∪ B3 = Bset := by
    ext B; simp only [B1, B2, B3, Finset.mem_union, Finset.mem_filter]
    tauto
  have hfib1 : ∀ B ∈ B1,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2 := by
    intro B hB
    have hBc : B ∈ centSub (E02 : V K) := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
    have ⟨b10, b20, b21, b00⟩ := (mem_centSub_E02 B).mp hBc
    have ⟨h11, h01, h12⟩ := (Finset.mem_filter.mp hB).2
    have heq : Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A) =
        Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; refine ⟨h1, h2, ?_⟩
        have ⟨a10, a20, a21, a00⟩ := (mem_centSub_E02 A).mp h1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, a00, b10, b20, b21, b00, h11, h01, h12] <;> ring
    rw [heq, card_centSub_E02_reg_q]
  have hfib3 : ∀ B ∈ B3,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) = 0 := by
    intro B hB
    have hBc : B ∈ centSub (E02 : V K) := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
    have hBdeg : IsDeg2 B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.2
    have ⟨b10, b20, b21, b00⟩ := (mem_centSub_E02 B).mp hBc
    have ⟨h11, hne⟩ := (Finset.mem_filter.mp hB).2
    have hbe0 : B 0 1 * B 1 2 = 0 := by
      have hdet := ((isDeg2_centSub_E02_iff hBc).mp hBdeg).2
      rw [h11, sub_self, mul_zero] at hdet; exact hdet
    have hempty : Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro A hA
      have ⟨hAc, hAreg, hcomm⟩ := (Finset.mem_filter.mp hA).2
      have ⟨a10, a20, a21, a00⟩ := (mem_centSub_E02 A).mp hAc
      have c01 := congrFun (congrFun hcomm 0) 1
      have c12 := congrFun (congrFun hcomm 1) 2
      have c02 := congrFun (congrFun hcomm 0) 2
      simp only [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, ← a00, b10, b20, b21, ← b00, h11,
        mul_zero, zero_mul, add_zero, zero_add] at c01 c12 c02
      have hA_not : A 0 1 * A 1 2 = A 0 2 * (A 1 1 - A 0 0) := by
        rcases hne with hb01 | hb12
        · have hbe : B 1 2 = 0 := (mul_eq_zero.mp hbe0).resolve_left hb01
          have hda : A 1 1 - A 0 0 = 0 := (mul_eq_zero.mp (by linear_combination -c01 : B 0 1 * (A 1 1 - A 0 0) = 0)).resolve_left hb01
          rw [hbe, mul_zero] at c02
          have ha12 : A 1 2 = 0 := (mul_eq_zero.mp (by linear_combination -c02 : B 0 1 * A 1 2 = 0)).resolve_left hb01
          rw [hda, ha12, mul_zero, mul_zero]
        · have hbe : B 0 1 = 0 := (mul_eq_zero.mp hbe0).resolve_right hb12
          have hda : A 1 1 - A 0 0 = 0 := (mul_eq_zero.mp (by linear_combination c12 : B 1 2 * (A 1 1 - A 0 0) = 0)).resolve_left hb12
          rw [hbe, zero_mul] at c02
          have ha01 : A 0 1 = 0 := (mul_eq_zero.mp (by linear_combination c02 : A 0 1 * B 1 2 = 0)).resolve_right hb12
          rw [hda, ha01, zero_mul, mul_zero]
      exact (isRegular_centSub_E02_iff hAc).mp hAreg hA_not
    rw [hempty]; simp
  have hfib2 : ∀ B ∈ B2,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2 := by
    intro B hB
    have hBc : B ∈ centSub (E02 : V K) := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1
    have ⟨b10, b20, b21, b00⟩ := (mem_centSub_E02 B).mp hBc
    have hu : B 1 1 - B 0 0 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hB).2
    set u := B 1 1 - B 0 0; set b := B 0 1; set e := B 1 2
    set T := Finset.univ.filter (fun t : K × K × K => t.2.1 ≠ 0 ∧ t.2.2 ≠ 0)
    have hbij : Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A) =
        T.image (fun t => Matrix.of ![![t.1, b * u⁻¹ * t.2.1, b * e * u⁻¹ * u⁻¹ * t.2.1 + t.2.2],
          ![0, t.1 + t.2.1, e * u⁻¹ * t.2.1], ![0, 0, t.1]]) := by
      ext A
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hAc, hAreg, hcomm⟩
        have ⟨a10, a20, a21, a00⟩ := (mem_centSub_E02 A).mp hAc
        have c01 := congrFun (congrFun hcomm 0) 1
        have c12 := congrFun (congrFun hcomm 1) 2
        simp only [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, ← a00, b10, b20, b21, ← b00,
          mul_zero, zero_mul, add_zero, zero_add] at c01 c12
        have hb' : A 0 1 = b * u⁻¹ * (A 1 1 - A 0 0) := by
          field_simp [hu]; dsimp [b, u]; linear_combination c01
        have he' : A 1 2 = e * u⁻¹ * (A 1 1 - A 0 0) := by
          field_simp [hu]; dsimp [e, u]; linear_combination -c12
        have hdet := (isRegular_centSub_E02_iff hAc).mp hAreg
        rw [hb', he'] at hdet
        have hda : A 1 1 - A 0 0 ≠ 0 := by
          intro h0; rw [h0] at hdet; simp at hdet
        set d' := A 0 2 - b * e * u⁻¹ * u⁻¹ * (A 1 1 - A 0 0)
        have hd' : d' ≠ 0 := by
          intro h0; apply hdet; dsimp [d'] at h0; linear_combination -(A 1 1 - A 0 0) * h0
        refine ⟨(A 0 0, A 1 1 - A 0 0, d'), ⟨hda, hd'⟩, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [a10, a20, a21, a00, hb', he', d']
      · rintro ⟨⟨a', u', d'⟩, ⟨hu', hd'⟩, rfl⟩
        have hAc : Matrix.of ![![a', b * u⁻¹ * u', b * e * u⁻¹ * u⁻¹ * u' + d'],
            ![0, a' + u', e * u⁻¹ * u'], ![0, 0, a']] ∈ centSub (E02 : V K) :=
          (mem_centSub_E02 _).mpr (by simp)
        refine ⟨hAc, (isRegular_centSub_E02_iff hAc).mpr ?_, ?_⟩
        · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, add_sub_cancel_left]
          intro h0
          have : d' * u' = 0 := by linear_combination -h0
          exact mul_ne_zero hd' hu' this
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, b10, b20, b21, ← b00] <;>
            field_simp [hu] <;> (try dsimp only [b, e, u]) <;> ring
    rw [hbij, Finset.card_image_of_injOn]
    · have hprod : T = (Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun u' : K => u' ≠ 0)) ×ˢ
          (Finset.univ.filter (fun d' : K => d' ≠ 0)) := by ext ⟨a', u', d'⟩; simp [T]
      rw [hprod, Finset.card_product, Finset.card_product, Finset.card_univ]
      push_cast; rw [card_K_ne_zero]; ring
    · rintro ⟨a1, u1, d1⟩ _ ⟨a2, u2, d2⟩ _ h
      have ea : a1 = a2 := by simpa using congrFun (congrFun h 0) 0
      subst ea
      have eu : u1 = u2 := by simpa using congrFun (congrFun h 1) 1
      subst eu
      exact Prod.ext rfl (Prod.ext rfl (by simpa using congrFun (congrFun h 0) 2))
  have hB1_card : (B1.card : ℚ) = (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have hbij : B1 = ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun c : K => c ≠ 0))).image
        (fun p => Matrix.of ![![p.1, 0, p.2], ![0, p.1, 0], ![0, 0, p.1]]) := by
      ext B; dsimp only [B1, Bset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨hBc, hBdeg⟩, h11, h01, h12⟩
        have ⟨b10, b20, b21, b00⟩ := (mem_centSub_E02 B).mp hBc
        have hr1 := (isDeg2_centSub_E02_iff hBc).mp hBdeg
        have hc : B 0 2 ≠ 0 := by
          rcases hr1.1 with h | h | h | h
          · exact (h h01).elim
          · exact h
          · exact (h (sub_eq_zero.mpr h11)).elim
          · exact (h h12).elim
        refine ⟨(B 0 0, B 0 2), hc, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [b10, b20, b21, b00, h11, h01, h12]
      · rintro ⟨⟨a, c⟩, hc, rfl⟩
        have hBc : Matrix.of ![![a, 0, c], ![0, a, 0], ![0, 0, a]] ∈ centSub (E02 : V K) :=
          (mem_centSub_E02 _).mpr (by simp)
        refine ⟨⟨hBc, (isDeg2_centSub_E02_iff hBc).mpr ⟨Or.inr (Or.inl (by simpa using hc)), by simp⟩⟩,
          by simp, by simp, by simp⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_K_ne_zero]
    · rintro ⟨a1, c1⟩ _ ⟨a2, c2⟩ _ h
      exact Prod.ext (by simpa using congrFun (congrFun h 0) 0) (by simpa using congrFun (congrFun h 0) 2)
  have hB2_card : (B2.card : ℚ) = (Fintype.card K : ℚ) ^ 3 * ((Fintype.card K : ℚ) - 1) := by
    have hbij : B2 = ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun u : K => u ≠ 0)) ×ˢ
        (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K)).image
        (fun p => Matrix.of ![![p.1, p.2.2.1, p.2.2.1 * p.2.2.2 * p.2.1⁻¹], ![0, p.1 + p.2.1, p.2.2.2], ![0, 0, p.1]]) := by
      ext B; dsimp only [B2, Bset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨hBc, hBdeg⟩, h11⟩
        have ⟨b10, b20, b21, b00⟩ := (mem_centSub_E02 B).mp hBc
        have hdet := ((isDeg2_centSub_E02_iff hBc).mp hBdeg).2
        have hu : B 1 1 - B 0 0 ≠ 0 := sub_ne_zero.mpr h11
        refine ⟨(B 0 0, B 1 1 - B 0 0, B 0 1, B 1 2), hu, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [b10, b20, b21, ← b00]
        field_simp [hu]; linear_combination hdet
      · rintro ⟨⟨a, u, b, e⟩, hu, rfl⟩
        have hBc : Matrix.of ![![a, b, b * e * u⁻¹], ![0, a + u, e], ![0, 0, a]] ∈ centSub (E02 : V K) :=
          (mem_centSub_E02 _).mpr (by simp)
        refine ⟨⟨hBc, (isDeg2_centSub_E02_iff hBc).mpr ⟨Or.inr (Or.inr (Or.inl (by simpa using hu))), ?_⟩⟩, by simp [hu]⟩
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, add_sub_cancel_left]
        field_simp [hu]
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ]
      push_cast; rw [card_K_ne_zero]; ring
    · rintro ⟨a1, u1, b1, e1⟩ _ ⟨a2, u2, b2, e2⟩ _ h
      have ea : a1 = a2 := by simpa using congrFun (congrFun h 0) 0
      subst ea
      exact Prod.ext rfl (Prod.ext (by simpa using congrFun (congrFun h 1) 1)
        (Prod.ext (by simpa using congrFun (congrFun h 0) 1) (by simpa using congrFun (congrFun h 1) 2)))
  have hsum_q : (Pset.card : ℚ) = ∑ B ∈ Bset,
      ((Finset.univ.filter (fun A : V K => A ∈ centSub (E02 : V K) ∧ IsRegular A ∧ A * B = B * A)).card : ℚ) := by
    exact_mod_cast hfib
  rw [hsum_q, ← hB_union, Finset.sum_union hB_disj2, Finset.sum_union hB_disj1]
  rw [Finset.sum_congr rfl hfib1, Finset.sum_const, nsmul_eq_mul, hB1_card]
  rw [Finset.sum_congr rfl hfib2, Finset.sum_const, nsmul_eq_mul, hB2_card]
  rw [Finset.sum_congr rfl hfib3, Finset.sum_const_zero, add_zero]

/-! ### Part 4d: Conjugation transfer and exact strata cardinalities -/

lemma conj_preserves_isRank1 (g : (V K)ˣ) {P : V K} (hP : IsRank1 P) :
    IsRank1 ((g : V K) * P * ((g⁻¹ : (V K)ˣ) : V K)) := by
  rcases hP with ⟨u, v, hu, hv, rfl⟩
  set gi : V K := ((g⁻¹ : (V K)ˣ) : V K)
  have hg1 : (g : V K) * gi = 1 := Units.mul_inv g
  have hg2 : gi * (g : V K) = 1 := Units.inv_mul g
  refine ⟨(g : V K).mulVec u, Matrix.vecMul v gi, ?_, ?_, ?_⟩
  · intro h0
    have : u = 0 := by
      calc u = (gi * (g : V K)).mulVec u := by rw [hg2, Matrix.one_mulVec]
        _ = gi.mulVec ((g : V K).mulVec u) := (Matrix.mulVec_mulVec u gi (g : V K)).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hu this
  · intro h0
    have : v = 0 := by
      calc v = Matrix.vecMul v (gi * (g : V K)) := by rw [hg2, Matrix.vecMul_one]
        _ = Matrix.vecMul (Matrix.vecMul v gi) (g : V K) := (Matrix.vecMul_vecMul v gi (g : V K)).symm
        _ = 0 := by rw [h0, Matrix.zero_vecMul]
    exact hv this
  · rw [mul_outer, outer_mul]

lemma conj_preserves_isDeg2 (g : (V K)ˣ) {A : V K} (hA : IsDeg2 A) :
    IsDeg2 ((g : V K) * A * ((g⁻¹ : (V K)ˣ) : V K)) := by
  rcases hA with ⟨lam, hP⟩
  set gi : V K := ((g⁻¹ : (V K)ˣ) : V K)
  have hg1 : (g : V K) * gi = 1 := Units.mul_inv g
  refine ⟨lam, ?_⟩
  have heq : (g : V K) * A * gi - lam • (1 : V K) = (g : V K) * (A - lam • (1 : V K)) * gi := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hg1]
  rw [heq]
  exact conj_preserves_isRank1 g hP

lemma conj_preserves_isRegular (g : (V K)ˣ) {A : V K} (hA : IsRegular A) :
    IsRegular ((g : V K) * A * ((g⁻¹ : (V K)ˣ) : V K)) := by
  set gi : V K := ((g⁻¹ : (V K)ˣ) : V K)
  have hg1 : (g : V K) * gi = 1 := Units.mul_inv g
  have hg2 : gi * (g : V K) = 1 := Units.inv_mul g
  intro c0 c1 c2 hlin
  have hsq : ((g : V K) * A * gi) ^ 2 = (g : V K) * A ^ 2 * gi := by
    simp only [sq]
    calc (g : V K) * A * gi * ((g : V K) * A * gi)
      _ = (g : V K) * A * (gi * (g : V K)) * A * gi := by simp only [mul_assoc]
      _ = (g : V K) * (A * A) * gi := by rw [hg2, mul_one]; simp only [mul_assoc]
  rw [hsq] at hlin
  have h0 : c0 • (1 : V K) + c1 • A + c2 • A ^ 2 = 0 := by
    have hconj := congrArg (fun X : V K => gi * X * (g : V K)) hlin
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul, mul_one, hg2] at hconj
    have h1 : gi * ((g : V K) * A * gi) * (g : V K) = A := by
      calc gi * ((g : V K) * A * gi) * (g : V K)
        _ = (gi * (g : V K)) * A * (gi * (g : V K)) := by simp only [mul_assoc]
        _ = A := by rw [hg2, one_mul, mul_one]
    have h2 : gi * ((g : V K) * A ^ 2 * gi) * (g : V K) = A ^ 2 := by
      calc gi * ((g : V K) * A ^ 2 * gi) * (g : V K)
        _ = (gi * (g : V K)) * A ^ 2 * (gi * (g : V K)) := by simp only [mul_assoc]
        _ = A ^ 2 := by rw [hg2, one_mul, mul_one]
    rw [h1, h2] at hconj
    exact hconj
  exact hA c0 c1 c2 h0

lemma conj_centSub_counts (g : (V K)ˣ) {P Q : V K} (hPQ : (g : V K) * P * ((g⁻¹ : (V K)ˣ) : V K) = Q) :
    (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card =
      (Finset.univ.filter (fun A : V K => A ∈ centSub Q ∧ IsRegular A)).card ∧
    (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsDeg2 A)).card =
      (Finset.univ.filter (fun A : V K => A ∈ centSub Q ∧ IsDeg2 A)).card ∧
    (Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
      IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card =
    (Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub Q ∧ p.2 ∈ centSub Q ∧
      IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card := by
  set gi : V K := ((g⁻¹ : (V K)ˣ) : V K)
  have hg1 : (g : V K) * gi = 1 := Units.mul_inv g
  have hg2 : gi * (g : V K) = 1 := Units.inv_mul g
  have hmul : ∀ X Y : V K, ((g : V K) * X * gi) * ((g : V K) * Y * gi) = (g : V K) * (X * Y) * gi := by
    intro X Y
    calc ((g : V K) * X * gi) * ((g : V K) * Y * gi)
      _ = (g : V K) * X * (gi * (g : V K)) * Y * gi := by simp only [mul_assoc]
      _ = (g : V K) * (X * Y) * gi := by rw [hg2, mul_one]; simp only [mul_assoc]
  have hconj_inv : ∀ X : V K, gi * ((g : V K) * X * gi) * (g : V K) = X := by
    intro X
    calc gi * ((g : V K) * X * gi) * (g : V K)
      _ = (gi * (g : V K)) * X * (gi * (g : V K)) := by simp only [mul_assoc]
      _ = X := by rw [hg2, one_mul, mul_one]
  have hinv_conj : ∀ X : V K, (g : V K) * (gi * X * (g : V K)) * gi = X := by
    intro X
    calc (g : V K) * (gi * X * (g : V K)) * gi
      _ = ((g : V K) * gi) * X * ((g : V K) * gi) := by simp only [mul_assoc]
      _ = X := by rw [hg1, one_mul, mul_one]
  have hinj : Function.Injective (fun X : V K => (g : V K) * X * gi) :=
    fun X Y h => by dsimp only at h; rw [← hconj_inv X, ← hconj_inv Y, h]
  have hmem_cent : ∀ X : V K, X ∈ centSub P ↔ (g : V K) * X * gi ∈ centSub Q := by
    intro X
    change P * X = X * P ↔ Q * ((g : V K) * X * gi) = ((g : V K) * X * gi) * Q
    rw [← hPQ, hmul, hmul]
    exact ⟨fun h => by rw [h], fun h => hinj h⟩
  have hQP : gi * Q * (g : V K) = P := by rw [← hPQ, hconj_inv]
  have hreg_iff : ∀ X : V K, IsRegular X ↔ IsRegular ((g : V K) * X * gi) := by
    intro X
    refine ⟨conj_preserves_isRegular g, fun h => ?_⟩
    have h' := conj_preserves_isRegular g⁻¹ h
    have heq : ((g⁻¹ : (V K)ˣ) : V K) * ((g : V K) * X * gi) * (((g⁻¹)⁻¹ : (V K)ˣ) : V K) = X := by
      simp only [inv_inv]; exact hconj_inv X
    rwa [heq] at h'
  have hdeg2_iff : ∀ X : V K, IsDeg2 X ↔ IsDeg2 ((g : V K) * X * gi) := by
    intro X
    refine ⟨conj_preserves_isDeg2 g, fun h => ?_⟩
    have h' := conj_preserves_isDeg2 g⁻¹ h
    have heq : ((g⁻¹ : (V K)ˣ) : V K) * ((g : V K) * X * gi) * (((g⁻¹)⁻¹ : (V K)ˣ) : V K) = X := by
      simp only [inv_inv]; exact hconj_inv X
    rwa [heq] at h'
  refine ⟨?_, ?_, ?_⟩
  · have hbij : (Finset.univ.filter (fun A : V K => A ∈ centSub Q ∧ IsRegular A)) =
        (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).image (fun X => (g : V K) * X * gi) := by
      ext Y; rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hYc, hYreg⟩
        refine ⟨gi * Y * (g : V K), ⟨?_, ?_⟩, hinv_conj Y⟩
        · rw [hmem_cent, hinv_conj]; exact hYc
        · rw [hreg_iff, hinv_conj]; exact hYreg
      · rintro ⟨X, ⟨hXc, hXreg⟩, rfl⟩
        exact ⟨(hmem_cent X).mp hXc, (hreg_iff X).mp hXreg⟩
    rw [hbij, Finset.card_image_of_injective _ hinj]
  · have hbij : (Finset.univ.filter (fun A : V K => A ∈ centSub Q ∧ IsDeg2 A)) =
        (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsDeg2 A)).image (fun X => (g : V K) * X * gi) := by
      ext Y; rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hYc, hYdeg⟩
        refine ⟨gi * Y * (g : V K), ⟨?_, ?_⟩, hinv_conj Y⟩
        · rw [hmem_cent, hinv_conj]; exact hYc
        · rw [hdeg2_iff, hinv_conj]; exact hYdeg
      · rintro ⟨X, ⟨hXc, hXdeg⟩, rfl⟩
        exact ⟨(hmem_cent X).mp hXc, (hdeg2_iff X).mp hXdeg⟩
    rw [hbij, Finset.card_image_of_injective _ hinj]
  · have hbij : (Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub Q ∧ p.2 ∈ centSub Q ∧
        IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)) =
        (Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
          IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).image
          (fun p => ((g : V K) * p.1 * gi, (g : V K) * p.2 * gi)) := by
      ext ⟨Y1, Y2⟩; rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨h1c, h2c, h1r, h2d, hcomm⟩
        refine ⟨(gi * Y1 * (g : V K), gi * Y2 * (g : V K)), ⟨?_, ?_, ?_, ?_, ?_⟩, hinv_conj Y1, hinv_conj Y2⟩
        · rw [hmem_cent, hinv_conj]; exact h1c
        · rw [hmem_cent, hinv_conj]; exact h2c
        · rw [hreg_iff, hinv_conj]; exact h1r
        · rw [hdeg2_iff, hinv_conj]; exact h2d
        · apply hinj; dsimp only
          rw [← hmul (gi * Y1 * (g : V K)) (gi * Y2 * (g : V K)),
              ← hmul (gi * Y2 * (g : V K)) (gi * Y1 * (g : V K)), hinv_conj, hinv_conj]
          exact hcomm
      · rintro ⟨⟨X1, X2⟩, ⟨h1c, h2c, h1r, h2d, hcomm⟩, rfl, rfl⟩
        exact ⟨(hmem_cent X1).mp h1c, (hmem_cent X2).mp h2c, (hreg_iff X1).mp h1r,
          (hdeg2_iff X2).mp h2d, by rw [hmul, hmul, hcomm]⟩
    rw [hbij, Finset.card_image_of_injective]
    intro p1 p2 h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (hinj h.1) (hinj h.2)

lemma card_centSub_rank1_idem_counts {P : V K} (hP : IsRank1 P) (htr : Matrix.trace P ≠ 0) :
    ((Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1) ∧
    ((Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsDeg2 A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) +
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) ∧
    ((Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
      IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) +
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) - 2)) +
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2) := by
  rcases hP with ⟨u, v, hu, _, rfl⟩
  have hvu : v ⬝ᵥ u ≠ 0 := by rwa [← trace_outer]
  obtain ⟨g, hg⟩ := conj_rank1_idem hu hvu
  have hc := conj_centSub_counts g hg
  rw [centSub_smul hvu] at hc
  refine ⟨by rw [hc.1]; exact card_centSub_E00_reg_q,
          by rw [hc.2.1]; exact card_centSub_E00_deg2_q,
          by rw [hc.2.2]; exact card_centSub_E00_reg_deg2_comm_q⟩

lemma card_centSub_rank1_nilp_counts {P : V K} (hP : IsRank1 P) (htr : Matrix.trace P = 0) :
    ((Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2 ∧
    ((Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsDeg2 A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1) ∧
    ((Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
      IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) +
      (Fintype.card K : ℚ) ^ 3 * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2) := by
  rcases hP with ⟨u, v, hu, hv, rfl⟩
  have hvu : v ⬝ᵥ u = 0 := by rwa [← trace_outer]
  obtain ⟨g, hg⟩ := conj_rank1_nilp hu hv hvu
  have hc := conj_centSub_counts g hg
  refine ⟨by rw [hc.1]; exact card_centSub_E02_reg_q,
          by rw [hc.2.1]; exact card_centSub_E02_deg2_q,
          by rw [hc.2.2]; exact card_centSub_E02_reg_deg2_comm_q⟩

lemma li_pair_iff_not_parallel {u1 u2 : Fin 3 → K} (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) :
    LinearIndependent K ![u1, u2] ↔ ¬ ∃ c : K, c ≠ 0 ∧ u2 = c • u1 := by
  constructor
  · rintro hli ⟨c, hc, rfl⟩
    rw [Fintype.linearIndependent_iff] at hli
    exact one_ne_zero (hli ![-c, 1] (by simp [Fin.sum_univ_two, neg_smul]) 1)
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • u1 + g 1 • u2 = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hu2_eq : u2 = (-(g 1)⁻¹ * g 0) • u1 := by
        have h' : g 1 • u2 = -(g 0 • u1) := eq_neg_of_add_eq_zero_right h0
        calc u2 = (g 1)⁻¹ • (g 1 • u2) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (g 1)⁻¹ • (-(g 0 • u1)) := by rw [h']
          _ = (-(g 1)⁻¹ * g 0) • u1 := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
      have hne : -(g 1)⁻¹ * g 0 ≠ 0 := by intro hz; rw [hz, zero_smul] at hu2_eq; exact hu2 hu2_eq
      exact hnot ⟨-(g 1)⁻¹ * g 0, hne, hu2_eq⟩
    rw [hg1, zero_smul, add_zero] at h0
    have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right hu1
    intro i; fin_cases i
    · exact hg0
    · exact hg1

lemma mdim_outer_val {u1 v1 u2 v2 : Fin 3 → K} (hu1 : u1 ≠ 0) (hv1 : v1 ≠ 0) (hu2 : u2 ≠ 0) (hv2 : v2 ≠ 0) :
    (mdim (outer u1 v1) (outer u2 v2) = 10 ↔ (∃ c : K, c ≠ 0 ∧ u2 = c • u1) ∧ (∃ d : K, d ≠ 0 ∧ v2 = d • v1)) ∧
    (mdim (outer u1 v1) (outer u2 v2) = 8 ↔
      ((∃ c : K, c ≠ 0 ∧ u2 = c • u1) ∧ LinearIndependent K ![v1, v2]) ∨
      (LinearIndependent K ![u1, u2] ∧ (∃ d : K, d ≠ 0 ∧ v2 = d • v1))) ∧
    (mdim (outer u1 v1) (outer u2 v2) = 6 ↔
      LinearIndependent K ![u1, u2] ∧ LinearIndependent K ![v1, v2] ∧ v1 ⬝ᵥ u2 = 0 ∧ v2 ⬝ᵥ u1 = 0) ∧
    (mdim (outer u1 v1) (outer u2 v2) ∈ ({5, 6, 8, 10} : Finset ℕ)) := by
  by_cases hliu : LinearIndependent K ![u1, u2]
  · have hnotu : ¬ ∃ c : K, c ≠ 0 ∧ u2 = c • u1 := (li_pair_iff_not_parallel hu1 hu2).mp hliu
    by_cases hliv : LinearIndependent K ![v1, v2]
    · have hnotv : ¬ ∃ d : K, d ≠ 0 ∧ v2 = d • v1 := (li_pair_iff_not_parallel hv1 hv2).mp hliv
      have hm := mdim_outer_indep hliu hliv
      rw [hm]; split_ifs with h0
      · exact ⟨by simp [hnotu], by simp [hnotu, hnotv], by simp [hliu, hliv, h0], by simp⟩
      · exact ⟨by simp [hnotu], by simp [hnotu, hnotv], by simp [hliu, hliv, h0], by simp⟩
    · have hparv : ∃ d : K, d ≠ 0 ∧ v2 = d • v1 := by
        by_contra h; exact hliv ((li_pair_iff_not_parallel hv1 hv2).mpr h)
      rcases hparv with ⟨d, hd, hv2_eq⟩
      have houter : outer u2 v2 = d • outer u2 v1 := by ext i j; simp [outer, hv2_eq]; ring
      have hm : mdim (outer u1 v1) (outer u2 v2) = 8 := by
        rw [houter, mdim_scale_right _ _ hd, mdim_outer_parallel_v hv1 hliu]
      rw [hm]
      have hd' : ∃ d : K, d ≠ 0 ∧ v2 = d • v1 := ⟨d, hd, hv2_eq⟩
      exact ⟨by simp [hnotu], by simp [hliu, hd'], by simp [hliv], by simp⟩
  · have hparu : ∃ c : K, c ≠ 0 ∧ u2 = c • u1 := by
      by_contra h; exact hliu ((li_pair_iff_not_parallel hu1 hu2).mpr h)
    rcases hparu with ⟨c, hc, hu2_eq⟩
    have hc' : ∃ c : K, c ≠ 0 ∧ u2 = c • u1 := ⟨c, hc, hu2_eq⟩
    by_cases hliv : LinearIndependent K ![v1, v2]
    · have houter : outer u2 v2 = c • outer u1 v2 := by ext i j; simp [outer, hu2_eq]; ring
      have hm : mdim (outer u1 v1) (outer u2 v2) = 8 := by
        rw [houter, mdim_scale_right _ _ hc, mdim_outer_parallel_u hu1 hliv]
      rw [hm]
      exact ⟨by simp [(li_pair_iff_not_parallel hv1 hv2).mp hliv], by simp [hliv, hc'],
        by simp [hliu], by simp⟩
    · have hparv : ∃ d : K, d ≠ 0 ∧ v2 = d • v1 := by
        by_contra h; exact hliv ((li_pair_iff_not_parallel hv1 hv2).mpr h)
      rcases hparv with ⟨d, hd, hv2_eq⟩
      have hd' : ∃ d : K, d ≠ 0 ∧ v2 = d • v1 := ⟨d, hd, hv2_eq⟩
      have hm : mdim (outer u1 v1) (outer u2 v2) = 10 :=
        mdim_outer_parallel_both hu1 hv1 hc hd hu2_eq hv2_eq
      rw [hm]
      exact ⟨by simp [hc', hd'], by simp [hliu, hliv], by simp [hliu], by simp⟩

lemma mdim_deg2_deg2_mem {A B : V K} (hA : IsDeg2 A) (hB : IsDeg2 B) :
    mdim A B ∈ ({5, 6, 8, 10} : Finset ℕ) := by
  rcases hA with ⟨lam1, u1, v1, hu1, hv1, hP1⟩
  rcases hB with ⟨lam2, u2, v2, hu2, hv2, hP2⟩
  have hAeq : A = outer u1 v1 + lam1 • (1 : V K) := by rw [← hP1]; abel
  have hBeq : B = outer u2 v2 + lam2 • (1 : V K) := by rw [← hP2]; abel
  rw [hAeq, hBeq, mdim_shift]
  exact (mdim_outer_val hu1 hv1 hu2 hv2).2.2.2

lemma card_strata_18_q :
    ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 18)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 := by
  have heq : Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 18) =
      (Finset.univ.filter (fun A : V K => IsScalar A)) ×ˢ (Finset.univ.filter (fun B : V K => IsScalar B)) := by
    ext ⟨A, B⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h18
      rcases trichotomy_V A with hA | hA | hA <;> rcases trichotomy_V B with hB | hB | hB
      · exact ⟨hA, hB⟩
      · rw [mdim_of_isScalar_left hA, finrank_centSub_deg2 hB] at h18; omega
      · rw [mdim_of_isScalar_left hA, finrank_centSub_regular hB] at h18; omega
      · rw [mdim_of_isScalar_right hB, finrank_centSub_deg2 hA] at h18; omega
      · have hm := mdim_deg2_deg2_mem hA hB; rw [h18] at hm; simp at hm
      · rw [mdim_comm] at h18; rcases mdim_regular_deg2_mem hB hA with h | h | h <;> omega
      · rw [mdim_of_isScalar_right hB, finrank_centSub_regular hA] at h18; omega
      · rcases mdim_regular_deg2_mem hA hB with h | h | h <;> omega
      · rw [mdim_regular_regular hA hB] at h18; omega
    · rintro ⟨hA, hB⟩
      rw [mdim_of_isScalar_left hA, finrank_centSub_scalar hB]
  rw [heq, Finset.card_product]
  push_cast; rw [card_scalar_q]; ring

lemma card_deg2_deg2_10_q :
    ((Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 10)).card : ℚ) =
      ((Finset.univ.filter (fun A : V K => IsDeg2 A)).card : ℚ) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1)) := by
  set S := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 10)
  set D := Finset.univ.filter (fun A : V K => IsDeg2 A)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := D) (by
    intro ⟨A, B⟩ hAB; simp only [S, D, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
    exact hAB.1)
  have hq : (S.card : ℚ) = ∑ A ∈ D, ((S.filter (fun X => X.1 = A)).card : ℚ) := by exact_mod_cast hfib
  rw [hq]
  have hconst : ∀ A ∈ D, ((S.filter (fun X => X.1 = A)).card : ℚ) =
      (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    intro A hA
    have hAdeg : IsDeg2 A := (Finset.mem_filter.mp hA).2
    rcases hAdeg with ⟨lam1, u1, v1, hu1, hv1, hP1⟩
    have hAeq : A = outer u1 v1 + lam1 • (1 : V K) := by rw [← hP1]; abel
    have hbij : S.filter (fun X => X.1 = A) =
        ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun t : K => t ≠ 0))).image
          (fun p => (A, p.1 • (1 : V K) + p.2 • outer u1 v1)) := by
      ext ⟨A', B⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hBdeg, h10⟩, rfl⟩
        rcases hBdeg with ⟨lam2, u2, v2, hu2, hv2, hP2⟩
        have hBeq : B = outer u2 v2 + lam2 • (1 : V K) := by rw [← hP2]; abel
        rw [hAeq, hBeq, mdim_shift] at h10
        obtain ⟨⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩ := (mdim_outer_val hu1 hv1 hu2 hv2).1.mp h10
        refine ⟨(lam2, c * d), mul_ne_zero hc hd, rfl, ?_⟩
        rw [hBeq]; ext i j; simp [outer]; ring
      · rintro ⟨⟨lam2, t⟩, ht, rfl, rfl⟩
        have hP2 : IsRank1 (t • outer u1 v1) :=
          ⟨t • u1, v1, smul_ne_zero ht hu1, hv1, by ext i j; simp [outer]; ring⟩
        have hBdeg : IsDeg2 (lam2 • (1 : V K) + t • outer u1 v1) :=
          ⟨lam2, by rw [add_sub_cancel_left]; exact hP2⟩
        refine ⟨⟨⟨lam1, u1, v1, hu1, hv1, hP1⟩, hBdeg, ?_⟩, rfl⟩
        have hBeq : lam2 • (1 : V K) + t • outer u1 v1 = outer (t • u1) v1 + lam2 • (1 : V K) := by
          ext i j; simp [outer]; ring
        rw [hAeq, hBeq, mdim_shift]
        exact mdim_outer_parallel_both hu1 hv1 ht one_ne_zero rfl (one_smul K v1).symm
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_K_ne_zero]
    · rintro ⟨l1, t1⟩ h1 ⟨l2, t2⟩ h2 heq
      have ht1 : t1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
      have ht2 : t2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
      have hB : l1 • (1 : V K) + t1 • outer u1 v1 = l2 • (1 : V K) + t2 • outer u1 v1 := congrArg Prod.snd heq
      have hP1' : IsRank1 (t1 • outer u1 v1) :=
        ⟨t1 • u1, v1, smul_ne_zero ht1 hu1, hv1, by ext i j; simp [outer]; ring⟩
      have hP2' : IsRank1 (t2 • outer u1 v1) :=
        ⟨t2 • u1, v1, smul_ne_zero ht2 hu1, hv1, by ext i j; simp [outer]; ring⟩
      have ⟨hl, hP⟩ := deg2_shift_unique hP1' hP2' hB
      obtain ⟨i, hi⟩ : ∃ i, u1 i ≠ 0 := by by_contra h; push Not at h; exact hu1 (funext h)
      obtain ⟨j, hj⟩ : ∃ j, v1 j ≠ 0 := by by_contra h; push Not at h; exact hv1 (funext h)
      have hij := congrFun (congrFun hP i) j
      simp only [Matrix.smul_apply, outer, Matrix.of_apply, smul_eq_mul] at hij
      exact Prod.ext hl (mul_right_cancel₀ (mul_ne_zero hi hj) (by linear_combination hij))
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

lemma card_strata_10_q :
    ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 10)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 8 + 2 * (Fintype.card K : ℚ) ^ 7 + 2 * (Fintype.card K : ℚ) ^ 6 -
        2 * (Fintype.card K : ℚ) ^ 4 - 2 * (Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) ^ 2 := by
  set S := Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 10)
  set A1 := (Finset.univ.filter (fun A : V K => IsScalar A)) ×ˢ (Finset.univ.filter (fun B : V K => IsDeg2 B))
  set A2 := (Finset.univ.filter (fun A : V K => IsDeg2 A)) ×ˢ (Finset.univ.filter (fun B : V K => IsScalar B))
  set A3 := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 10)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h1 h2
    exact isScalar_not_deg2 (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h12 h3
    have ⟨hAd, hBd, _⟩ := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact isScalar_not_deg2 (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2 hAd
    · exact isScalar_not_deg2 (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2 hBd
  have hunion : (A1 ∪ A2) ∪ A3 = S := by
    ext ⟨A, B⟩
    simp only [S, A1, A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨hA, hB⟩ | ⟨hA, hB⟩) | ⟨_, _, h10⟩)
      · rw [mdim_of_isScalar_left hA, finrank_centSub_deg2 hB]
      · rw [mdim_of_isScalar_right hB, finrank_centSub_deg2 hA]
      · exact h10
    · intro h10
      rcases trichotomy_V A with hA | hA | hA <;> rcases trichotomy_V B with hB | hB | hB
      · rw [mdim_of_isScalar_left hA, finrank_centSub_scalar hB] at h10; omega
      · exact Or.inl (Or.inl ⟨hA, hB⟩)
      · rw [mdim_of_isScalar_left hA, finrank_centSub_regular hB] at h10; omega
      · exact Or.inl (Or.inr ⟨hA, hB⟩)
      · exact Or.inr ⟨hA, hB, h10⟩
      · rw [mdim_comm] at h10; rcases mdim_regular_deg2_mem hB hA with h | h | h <;> omega
      · rw [mdim_of_isScalar_right hB, finrank_centSub_regular hA] at h10; omega
      · rcases mdim_regular_deg2_mem hA hB with h | h | h <;> omega
      · rw [mdim_regular_regular hA hB] at h10; omega
  have hsum : S.card = A1.card + A2.card + A3.card := by
    rw [← hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hq : (S.card : ℚ) = (A1.card : ℚ) + (A2.card : ℚ) + (A3.card : ℚ) := by exact_mod_cast hsum
  rw [hq]
  have hA1 : (A1.card : ℚ) = (Fintype.card K : ℚ) * ((Finset.univ.filter (fun B : V K => IsDeg2 B)).card : ℚ) := by
    rw [Finset.card_product]; push_cast; rw [card_scalar_q]
  have hA2 : (A2.card : ℚ) = ((Finset.univ.filter (fun A : V K => IsDeg2 A)).card : ℚ) * (Fintype.card K : ℚ) := by
    rw [Finset.card_product]; push_cast; rw [card_scalar_q]
  rw [hA1, hA2, card_deg2_deg2_10_q, card_deg2_q]; ring

lemma card_not_parallel_vec {v : Fin 3 → K} (hv : v ≠ 0) :
    ((Finset.univ.filter (fun w : Fin 3 → K => LinearIndependent K ![v, w])).card : ℚ) =
      (Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) := by
  have hspan : (Finset.univ.filter (fun w : Fin 3 → K => w ∈ Submodule.span K ({v} : Set (Fin 3 → K)))).card =
      Fintype.card K := by
    rw [card_submodule_eq, finrank_span_singleton hv, pow_one]
  have hcomp := card_filter_add_not (Finset.univ : Finset (Fin 3 → K))
    (fun w : Fin 3 → K => w ∈ Submodule.span K ({v} : Set (Fin 3 → K)))
  have hnot : Finset.univ.filter (fun w : Fin 3 → K => w ∉ Submodule.span K ({v} : Set (Fin 3 → K))) =
      Finset.univ.filter (fun w : Fin 3 → K => LinearIndependent K ![v, w]) := by
    ext w; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Submodule.mem_span_singleton]
    by_cases hw : w = 0
    · subst hw; constructor
      · intro h; exfalso; exact h ⟨0, zero_smul K v⟩
      · intro hli; exfalso; rw [Fintype.linearIndependent_iff] at hli
        exact one_ne_zero (hli ![0, 1] (by simp [Fin.sum_univ_two]) 1)
    · rw [li_pair_iff_not_parallel hv hw]
      constructor
      · rintro h ⟨c, _, rfl⟩; exact h ⟨c, rfl⟩
      · rintro h ⟨c, rfl⟩
        have hc : c ≠ 0 := by intro hc0; subst hc0; exact hw (zero_smul K v)
        exact h ⟨c, hc, rfl⟩
  rw [hspan, hnot, Finset.card_univ] at hcomp
  have h3 : Fintype.card (Fin 3 → K) = Fintype.card K ^ 3 := by simp
  rw [h3] at hcomp
  have hq : (Fintype.card K : ℚ) +
      ((Finset.univ.filter (fun w : Fin 3 → K => LinearIndependent K ![v, w])).card : ℚ) =
      (Fintype.card K : ℚ) ^ 3 := by exact_mod_cast hcomp
  linarith

lemma card_strata_8_q :
    ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 8)).card : ℚ) =
      2 * (Fintype.card K : ℚ) ^ 10 + 2 * (Fintype.card K : ℚ) ^ 9 -
        4 * (Fintype.card K : ℚ) ^ 7 - 4 * (Fintype.card K : ℚ) ^ 6 +
        2 * (Fintype.card K : ℚ) ^ 4 + 2 * (Fintype.card K : ℚ) ^ 3 := by
  set S := Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 8)
  set D := Finset.univ.filter (fun A : V K => IsDeg2 A)
  have hsub : ∀ X ∈ S, IsDeg2 X.1 ∧ IsDeg2 X.2 := by
    intro ⟨A, B⟩ hAB
    have h8 : mdim A B = 8 := (Finset.mem_filter.mp hAB).2
    rcases trichotomy_V A with hA | hA | hA <;> rcases trichotomy_V B with hB | hB | hB
    · rw [mdim_of_isScalar_left hA, finrank_centSub_scalar hB] at h8; omega
    · rw [mdim_of_isScalar_left hA, finrank_centSub_deg2 hB] at h8; omega
    · rw [mdim_of_isScalar_left hA, finrank_centSub_regular hB] at h8; omega
    · rw [mdim_of_isScalar_right hB, finrank_centSub_deg2 hA] at h8; omega
    · exact ⟨hA, hB⟩
    · rw [mdim_comm] at h8; rcases mdim_regular_deg2_mem hB hA with h | h | h <;> omega
    · rw [mdim_of_isScalar_right hB, finrank_centSub_regular hA] at h8; omega
    · rcases mdim_regular_deg2_mem hA hB with h | h | h <;> omega
    · rw [mdim_regular_regular hA hB] at h8; omega
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := D) (by
    intro X hX; simp only [D, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsub X (Finset.mem_coe.mp hX)).1)
  have hq : (S.card : ℚ) = ∑ A ∈ D, ((S.filter (fun X => X.1 = A)).card : ℚ) := by exact_mod_cast hfib
  rw [hq]
  have hconst : ∀ A ∈ D, ((S.filter (fun X => X.1 = A)).card : ℚ) =
      2 * (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ)) := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨lam1, u1, v1, hu1, hv1, hP1⟩
    have hAeq : A = outer u1 v1 + lam1 • (1 : V K) := by rw [← hP1]; abel
    set F1 := ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun v2 : Fin 3 → K => LinearIndependent K ![v1, v2]))).image
      (fun p => (A, p.1 • (1 : V K) + outer u1 p.2))
    set F2 := ((Finset.univ : Finset K) ×ˢ (Finset.univ.filter (fun u2 : Fin 3 → K => LinearIndependent K ![u1, u2]))).image
      (fun p => (A, p.1 • (1 : V K) + outer p.2 v1))
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro ⟨A', B⟩ h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨⟨l1, v2⟩, hv2, h1eq⟩
      rcases h2 with ⟨⟨l2, u2⟩, hu2, h2eq⟩
      have hliv : LinearIndependent K ![v1, v2] := (Finset.mem_filter.mp (Finset.mem_product.mp hv2).2).2
      have hliu : LinearIndependent K ![u1, u2] := (Finset.mem_filter.mp (Finset.mem_product.mp hu2).2).2
      have hv2_ne : v2 ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliv; exact one_ne_zero (hliv ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
      have hu2_ne : u2 ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliu; exact one_ne_zero (hliu ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
      have hBeq : l1 • (1 : V K) + outer u1 v2 = l2 • (1 : V K) + outer u2 v1 :=
        (congrArg Prod.snd h1eq).trans (congrArg Prod.snd h2eq).symm
      have ⟨_, houter⟩ := deg2_shift_unique ⟨u1, v2, hu1, hv2_ne, rfl⟩ ⟨u2, v1, hu2_ne, hv1, rfl⟩ hBeq
      obtain ⟨c, hc, hu2', _⟩ := (outer_eq_iff hu1 hv2_ne).mp houter
      exact (li_pair_iff_not_parallel hu1 hu2_ne).mp hliu ⟨c, hc, hu2'⟩
    have hunion : F1 ∪ F2 = S.filter (fun X => X.1 = A) := by
      ext ⟨A', B⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro (h1 | h2)
        · rw [Finset.mem_image] at h1
          rcases h1 with ⟨⟨l2, v2⟩, hv2, heq⟩
          have hliv : LinearIndependent K ![v1, v2] := (Finset.mem_filter.mp (Finset.mem_product.mp hv2).2).2
          have hv2_ne : v2 ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliv; exact one_ne_zero (hliv ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨?_, rfl⟩
          have hBeq : l2 • (1 : V K) + outer u1 v2 = outer u1 v2 + l2 • (1 : V K) := add_comm _ _
          rw [hAeq, hBeq, mdim_shift, mdim_outer_parallel_u hu1 hliv]
        · rw [Finset.mem_image] at h2
          rcases h2 with ⟨⟨l2, u2⟩, hu2, heq⟩
          have hliu : LinearIndependent K ![u1, u2] := (Finset.mem_filter.mp (Finset.mem_product.mp hu2).2).2
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨?_, rfl⟩
          have hBeq : l2 • (1 : V K) + outer u2 v1 = outer u2 v1 + l2 • (1 : V K) := add_comm _ _
          rw [hAeq, hBeq, mdim_shift, mdim_outer_parallel_v hv1 hliu]
      · rintro ⟨h8, hA'⟩
        rw [hA'] at h8 ⊢
        have hBdeg : IsDeg2 B := (hsub (A, B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h8⟩)).2
        rcases hBdeg with ⟨lam2, u2, v2, hu2, hv2, hP2⟩
        have hBeq : B = outer u2 v2 + lam2 • (1 : V K) := by rw [← hP2]; abel
        rw [hAeq, hBeq, mdim_shift] at h8
        rcases (mdim_outer_val hu1 hv1 hu2 hv2).2.1.mp h8 with ⟨⟨c, hc, rfl⟩, hliv⟩ | ⟨hliu, ⟨d, hd, rfl⟩⟩
        · left; rw [Finset.mem_image]
          refine ⟨(lam2, c • v2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
            Prod.ext rfl (by rw [hBeq]; ext i j; simp [outer]; ring)⟩
          rw [li_pair_iff_not_parallel hv1 (smul_ne_zero hc hv2)]
          rintro ⟨d, hd, hcv⟩
          apply (li_pair_iff_not_parallel hv1 hv2).mp hliv
          refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_⟩
          calc v2 = c⁻¹ • (c • v2) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
            _ = c⁻¹ • (d • v1) := by rw [hcv]
            _ = (c⁻¹ * d) • v1 := by rw [smul_smul]
        · right; rw [Finset.mem_image]
          refine ⟨(lam2, d • u2), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
            Prod.ext rfl (by rw [hBeq]; ext i j; simp [outer]; ring)⟩
          rw [li_pair_iff_not_parallel hu1 (smul_ne_zero hd hu2)]
          rintro ⟨c, hc, hdu⟩
          apply (li_pair_iff_not_parallel hu1 hu2).mp hliu
          refine ⟨d⁻¹ * c, mul_ne_zero (inv_ne_zero hd) hc, ?_⟩
          calc u2 = d⁻¹ • (d • u2) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
            _ = d⁻¹ • (c • u1) := by rw [hdu]
            _ = (d⁻¹ * c) • u1 := by rw [smul_smul]
    have hF1 : (F1.card : ℚ) = (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ)) := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_not_parallel_vec hv1]
      · rintro ⟨l1, v2⟩ h1 ⟨l2, v2'⟩ h2 heq
        have hliv1 : LinearIndependent K ![v1, v2] := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
        have hliv2 : LinearIndependent K ![v1, v2'] := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
        have hv2_ne : v2 ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliv1; exact one_ne_zero (hliv1 ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
        have hv2'_ne : v2' ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliv2; exact one_ne_zero (hliv2 ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
        have ⟨hl, houter⟩ := deg2_shift_unique ⟨u1, v2, hu1, hv2_ne, rfl⟩ ⟨u1, v2', hu1, hv2'_ne, rfl⟩ (congrArg Prod.snd heq)
        obtain ⟨i, hi⟩ : ∃ i, u1 i ≠ 0 := by by_contra h; push Not at h; exact hu1 (funext h)
        refine Prod.ext hl (funext fun j => mul_left_cancel₀ hi ?_)
        simpa [outer] using congrFun (congrFun houter i) j
    have hF2 : (F2.card : ℚ) = (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ)) := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_univ]; push_cast; rw [card_not_parallel_vec hu1]
      · rintro ⟨l1, u2⟩ h1 ⟨l2, u2'⟩ h2 heq
        have hliu1 : LinearIndependent K ![u1, u2] := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
        have hliu2 : LinearIndependent K ![u1, u2'] := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
        have hu2_ne : u2 ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliu1; exact one_ne_zero (hliu1 ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
        have hu2'_ne : u2' ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliu2; exact one_ne_zero (hliu2 ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
        have ⟨hl, houter⟩ := deg2_shift_unique ⟨u2, v1, hu2_ne, hv1, rfl⟩ ⟨u2', v1, hu2'_ne, hv1, rfl⟩ (congrArg Prod.snd heq)
        obtain ⟨j, hj⟩ : ∃ j, v1 j ≠ 0 := by by_contra h; push Not at h; exact hv1 (funext h)
        refine Prod.ext hl (funext fun i => mul_right_cancel₀ hj ?_)
        simpa [outer] using congrFun (congrFun houter i) j
    have hsum : (S.filter (fun X => X.1 = A)).card = F1.card + F2.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hq' : ((S.filter (fun X => X.1 = A)).card : ℚ) = (F1.card : ℚ) + (F2.card : ℚ) := by exact_mod_cast hsum
    rw [hq', hF1, hF2]; ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_deg2_q]; ring

lemma card_orth_not_parallel {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ((Finset.univ.filter (fun w : Fin 3 → K => LinearIndependent K ![u, w] ∧ v ⬝ᵥ w = 0)).card : ℚ) =
      if v ⬝ᵥ u = 0 then (Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)
      else (Fintype.card K : ℚ) ^ 2 - 1 := by
  split_ifs with hvu
  · have hspan_sub : (Finset.univ.filter (fun w : Fin 3 → K => w ∈ Submodule.span K ({u} : Set (Fin 3 → K)))) ⊆
        Finset.univ.filter (fun w : Fin 3 → K => v ⬝ᵥ w = 0) := by
      intro w hw; rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw.2
      rw [dotProduct_smul, hvu, smul_zero]
    have hcomp := card_filter_add_not (Finset.univ.filter (fun w : Fin 3 → K => v ⬝ᵥ w = 0))
      (fun w : Fin 3 → K => w ∈ Submodule.span K ({u} : Set (Fin 3 → K)))
    have h1 : (Finset.univ.filter (fun w : Fin 3 → K => v ⬝ᵥ w = 0)).filter
        (fun w : Fin 3 → K => w ∈ Submodule.span K ({u} : Set (Fin 3 → K))) =
        Finset.univ.filter (fun w : Fin 3 → K => w ∈ Submodule.span K ({u} : Set (Fin 3 → K))) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hw; exact (Finset.mem_filter.mp (hspan_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))).2
    have h2 : (Finset.univ.filter (fun w : Fin 3 → K => v ⬝ᵥ w = 0)).filter
        (fun w : Fin 3 → K => w ∉ Submodule.span K ({u} : Set (Fin 3 → K))) =
        Finset.univ.filter (fun w : Fin 3 → K => LinearIndependent K ![u, w] ∧ v ⬝ᵥ w = 0) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_span_singleton]
      by_cases hw : w = 0
      · subst hw; constructor
        · rintro ⟨_, h⟩; exfalso; exact h ⟨0, zero_smul K u⟩
        · rintro ⟨hli, _⟩; exfalso; rw [Fintype.linearIndependent_iff] at hli
          exact one_ne_zero (hli ![0, 1] (by simp [Fin.sum_univ_two]) 1)
      · rw [li_pair_iff_not_parallel hu hw]
        constructor
        · rintro ⟨hvw, hnot⟩; refine ⟨?_, hvw⟩; rintro ⟨c, _, rfl⟩; exact hnot ⟨c, rfl⟩
        · rintro ⟨hnot, hvw⟩; refine ⟨hvw, ?_⟩; rintro ⟨c, rfl⟩
          have hc : c ≠ 0 := by intro hc0; subst hc0; exact hw (zero_smul K u)
          exact hnot ⟨c, hc, rfl⟩
    rw [h1, h2, card_submodule_eq, finrank_span_singleton hu, pow_one] at hcomp
    have hq : (Fintype.card K : ℚ) +
        ((Finset.univ.filter (fun w : Fin 3 → K => LinearIndependent K ![u, w] ∧ v ⬝ᵥ w = 0)).card : ℚ) =
        ((Finset.univ.filter (fun w : Fin 3 → K => v ⬝ᵥ w = 0)).card : ℚ) := by exact_mod_cast hcomp
    rw [card_orth_vec hv] at hq
    linarith
  · have heq : Finset.univ.filter (fun w : Fin 3 → K => LinearIndependent K ![u, w] ∧ v ⬝ᵥ w = 0) =
        Finset.univ.filter (fun w : Fin 3 → K => w ≠ 0 ∧ v ⬝ᵥ w = 0) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hli, hvw⟩
        refine ⟨?_, hvw⟩
        intro hw0; subst hw0; rw [Fintype.linearIndependent_iff] at hli
        exact one_ne_zero (hli ![0, 1] (by simp [Fin.sum_univ_two]) 1)
      · rintro ⟨hw, hvw⟩
        refine ⟨(li_pair_iff_not_parallel hu hw).mpr ?_, hvw⟩
        rintro ⟨c, hc, rfl⟩
        rw [dotProduct_smul, smul_eq_mul] at hvw
        exact hvu ((mul_eq_zero.mp hvw).resolve_left hc)
    rw [heq, card_orth_nonzero_vec hv]

lemma card_deg2_deg2_6_q :
    ((Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) ^ 3 - 1) * (Fintype.card K : ℚ) ^ 2 *
        ((Fintype.card K : ℚ) ^ 2 - 1) * ((Fintype.card K : ℚ) + 1) +
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 3 - 1) *
        (Fintype.card K : ℚ) ^ 2 * (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) - 1) := by
  set S := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)
  set D := Finset.univ.filter (fun A : V K => IsDeg2 A)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := D) (by
    intro ⟨A, B⟩ hAB; simp only [S, D, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
    exact hAB.1)
  have hq : (S.card : ℚ) = ∑ A ∈ D, ((S.filter (fun X => X.1 = A)).card : ℚ) := by exact_mod_cast hfib
  -- For fixed A = lam1•1 + P1 (P1 = outer u1 v1), fiber size depends only on trace P1 = 0 vs ≠ 0!
  have hfiber_A : ∀ (lam1 : K) (P1 : V K), IsRank1 P1 →
      ((S.filter (fun X => X.1 = lam1 • (1 : V K) + P1)).card : ℚ) =
      if Matrix.trace P1 = 0 then
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) ^ 2 / ((Fintype.card K : ℚ) - 1)
      else
        (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 2 - 1) ^ 2 / ((Fintype.card K : ℚ) - 1) := by
    intro lam1 P1 hP1
    rcases hP1 with ⟨u1, v1, hu1, hv1, rfl⟩
    set A : V K := lam1 • (1 : V K) + outer u1 v1
    have hAeq : A = outer u1 v1 + lam1 • (1 : V K) := add_comm _ _
    set U2 := Finset.univ.filter (fun u2 : Fin 3 → K => LinearIndependent K ![u1, u2] ∧ v1 ⬝ᵥ u2 = 0)
    set V2 := Finset.univ.filter (fun v2 : Fin 3 → K => LinearIndependent K ![v1, v2] ∧ u1 ⬝ᵥ v2 = 0)
    set Dom := (Finset.univ : Finset K) ×ˢ (U2 ×ˢ V2)
    have hfib2 := Finset.card_eq_sum_card_fiberwise
      (f := fun t : K × (Fin 3 → K) × (Fin 3 → K) => (A, t.1 • (1 : V K) + outer t.2.1 t.2.2))
      (s := Dom) (t := S.filter (fun X => X.1 = A)) (by
        rintro ⟨lam2, u2, v2⟩ ht
        simp only [Dom, U2, V2, S, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and] at ht ⊢
        rcases ht with ⟨⟨hliu, hv1u2⟩, ⟨hliv, hu1v2⟩⟩
        have hu2 : u2 ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliu; exact one_ne_zero (hliu ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
        have hv2 : v2 ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliv; exact one_ne_zero (hliv ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
        have hBdeg : IsDeg2 (lam2 • (1 : V K) + outer u2 v2) :=
          ⟨lam2, by rw [add_sub_cancel_left]; exact ⟨u2, v2, hu2, hv2, rfl⟩⟩
        have hAdeg : IsDeg2 A := ⟨lam1, by dsimp [A]; rw [add_sub_cancel_left]; exact ⟨u1, v1, hu1, hv1, rfl⟩⟩
        refine ⟨⟨hAdeg, hBdeg, ?_⟩, trivial⟩
        have hBeq : lam2 • (1 : V K) + outer u2 v2 = outer u2 v2 + lam2 • (1 : V K) := add_comm _ _
        rw [hAeq, hBeq, mdim_shift, (mdim_outer_val hu1 hv1 hu2 hv2).2.2.1]
        exact ⟨hliu, hliv, hv1u2, by rw [dotProduct_comm]; exact hu1v2⟩)
    have hconst2 : ∀ X ∈ S.filter (fun X => X.1 = A),
        ((Dom.filter (fun t : K × (Fin 3 → K) × (Fin 3 → K) =>
          (A, t.1 • (1 : V K) + outer t.2.1 t.2.2) = X)).card : ℚ) = (Fintype.card K : ℚ) - 1 := by
      intro ⟨A', B⟩ hX
      rw [Finset.mem_filter, Finset.mem_filter] at hX
      rcases hX with ⟨⟨_, _, hBdeg, h6⟩, rfl⟩
      rcases hBdeg with ⟨lam2, u2, v2, hu2, hv2, hP2⟩
      have hBeq : B = lam2 • (1 : V K) + outer u2 v2 := by rw [← hP2]; abel
      have hBeq' : B = outer u2 v2 + lam2 • (1 : V K) := by rw [← hP2]; abel
      rw [hAeq, hBeq', mdim_shift, (mdim_outer_val hu1 hv1 hu2 hv2).2.2.1] at h6
      have hfeq : Dom.filter (fun t : K × (Fin 3 → K) × (Fin 3 → K) =>
          (A, t.1 • (1 : V K) + outer t.2.1 t.2.2) = (A, B)) =
          (Finset.univ.filter (fun c : K => c ≠ 0)).image (fun c => (lam2, c • u2, c⁻¹ • v2)) := by
        ext ⟨l, u, v⟩
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Dom, U2, V2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hliu, _⟩, ⟨hliv, _⟩⟩, hBl⟩
          have hu : u ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliu; exact one_ne_zero (hliu ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
          have hv : v ≠ 0 := by intro h0; rw [Fintype.linearIndependent_iff] at hliv; exact one_ne_zero (hliv ![0, 1] (by simp [Fin.sum_univ_two, h0]) 1)
          rw [hBeq] at hBl
          have ⟨hl, houter⟩ := deg2_shift_unique ⟨u, v, hu, hv, rfl⟩ ⟨u2, v2, hu2, hv2, rfl⟩ hBl
          obtain ⟨c, hc, hu_eq, hv_eq⟩ := (outer_eq_iff hu2 hv2).mp houter.symm
          exact ⟨c, hc, hl.symm, hu_eq.symm, hv_eq.symm⟩
        · rintro ⟨c, hc, rfl, rfl, rfl⟩
          refine ⟨⟨⟨?_, by rw [dotProduct_smul, h6.2.2.1, smul_zero]⟩,
            ⟨?_, by rw [dotProduct_smul, dotProduct_comm, h6.2.2.2, smul_zero]⟩⟩, ?_⟩
          · rw [li_pair_iff_not_parallel hu1 (smul_ne_zero hc hu2)]
            rintro ⟨d, hd, hcu⟩
            apply (li_pair_iff_not_parallel hu1 hu2).mp h6.1
            refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_⟩
            calc u2 = c⁻¹ • (c • u2) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
              _ = c⁻¹ • (d • u1) := by rw [hcu]
              _ = (c⁻¹ * d) • u1 := by rw [smul_smul]
          · rw [li_pair_iff_not_parallel hv1 (smul_ne_zero (inv_ne_zero hc) hv2)]
            rintro ⟨d, hd, hcv⟩
            apply (li_pair_iff_not_parallel hv1 hv2).mp h6.2.1
            refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
            calc v2 = c • (c⁻¹ • v2) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
              _ = c • (d • v1) := by rw [hcv]
              _ = (c * d) • v1 := by rw [smul_smul]
          · rw [hBeq, ((outer_eq_iff hu2 hv2).mpr ⟨c, hc, rfl, rfl⟩).symm]
      rw [hfeq, Finset.card_image_of_injOn]
      · exact card_K_ne_zero
      · rintro c1 _ c2 _ h
        have hu' : c1 • u2 = c2 • u2 := congrArg (fun t => t.2.1) h
        have h0 : (c1 - c2) • u2 = 0 := by rw [sub_smul, hu', sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hu2)
    have hDom_q : (Dom.card : ℚ) =
        ((S.filter (fun X => X.1 = A)).card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
      have h1 : (Dom.card : ℚ) = ∑ X ∈ S.filter (fun X => X.1 = A),
          ((Dom.filter (fun t : K × (Fin 3 → K) × (Fin 3 → K) =>
            (A, t.1 • (1 : V K) + outer t.2.1 t.2.2) = X)).card : ℚ) := by exact_mod_cast hfib2
      rw [h1, Finset.sum_congr rfl hconst2, Finset.sum_const, nsmul_eq_mul]
    have hDom_val : (Dom.card : ℚ) =
        (Fintype.card K : ℚ) * (U2.card : ℚ) * (V2.card : ℚ) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ]; push_cast; ring
    have hU2 : (U2.card : ℚ) = if v1 ⬝ᵥ u1 = 0 then (Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)
        else (Fintype.card K : ℚ) ^ 2 - 1 := card_orth_not_parallel hu1 hv1
    have hV2 : (V2.card : ℚ) = if u1 ⬝ᵥ v1 = 0 then (Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)
        else (Fintype.card K : ℚ) ^ 2 - 1 := card_orth_not_parallel hv1 hu1
    have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := q_sub_one_ne_zero
    rw [trace_outer]
    split_ifs with h0
    · rw [eq_div_iff hq1, ← hDom_q, hDom_val, hU2, hV2, dotProduct_comm u1 v1, if_pos h0]; ring
    · rw [eq_div_iff hq1, ← hDom_q, hDom_val, hU2, hV2, dotProduct_comm u1 v1, if_neg h0]; ring
  -- Sum over D ≃ K × R1, split R1 into nilp (tr = 0) and idem (tr ≠ 0)
  set R1 := Finset.univ.filter (fun P : V K => IsRank1 P)
  have hDbij : D = ((Finset.univ : Finset K) ×ˢ R1).image (fun p => p.1 • (1 : V K) + p.2) := by
    ext A; rw [Finset.mem_filter, Finset.mem_image]
    simp only [R1, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨lam, hP⟩; exact ⟨(lam, A - lam • (1 : V K)), hP, add_sub_cancel _ _⟩
    · rintro ⟨⟨lam, P⟩, hP, rfl⟩; exact ⟨lam, by rw [add_sub_cancel_left]; exact hP⟩
  have hDinj : Set.InjOn (fun p : K × V K => p.1 • (1 : V K) + p.2) ↑((Finset.univ : Finset K) ×ˢ R1) := by
    rintro ⟨l1, P1⟩ h1 ⟨l2, P2⟩ h2 heq
    have hP1 : IsRank1 P1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2).2
    have hP2 : IsRank1 P2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2).2
    have ⟨hl, hP⟩ := deg2_shift_unique hP1 hP2 heq
    exact Prod.ext hl hP
  rw [hq, hDbij, Finset.sum_image hDinj, Finset.sum_product]
  have hinner : ∀ lam : K,
      ∑ P ∈ R1, ((S.filter (fun X => X.1 = lam • (1 : V K) + P)).card : ℚ) =
      ((Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)).card : ℚ) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) ^ 2 / ((Fintype.card K : ℚ) - 1)) +
      ((Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)).card : ℚ) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 2 - 1) ^ 2 / ((Fintype.card K : ℚ) - 1)) := by
    intro lam
    set R0 := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)
    set Rne := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)
    have hdisj : Disjoint R0 Rne := by
      rw [Finset.disjoint_left]; intro P h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hunion : R0 ∪ Rne = R1 := by
      ext P; simp only [R0, Rne, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [← hunion, Finset.sum_union hdisj]
    have h0 : ∑ P ∈ R0, ((S.filter (fun X => X.1 = lam • (1 : V K) + P)).card : ℚ) =
        (R0.card : ℚ) * ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 2 - (Fintype.card K : ℚ)) ^ 2 / ((Fintype.card K : ℚ) - 1)) := by
      rw [Finset.sum_congr rfl (fun P hP => by
            have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
            rw [hfiber_A lam P hP1, if_pos htr]), Finset.sum_const, nsmul_eq_mul]
    have hne : ∑ P ∈ Rne, ((S.filter (fun X => X.1 = lam • (1 : V K) + P)).card : ℚ) =
        (Rne.card : ℚ) * ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) ^ 2 - 1) ^ 2 / ((Fintype.card K : ℚ) - 1)) := by
      rw [Finset.sum_congr rfl (fun P hP => by
            have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
            rw [hfiber_A lam P hP1, if_neg htr]), Finset.sum_const, nsmul_eq_mul]
    rw [h0, hne]
  rw [Finset.sum_congr rfl (fun lam _ => hinner lam), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_rank1_nilp_q, card_rank1_idem_q]
  have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := q_sub_one_ne_zero
  field_simp [hq1]; ring

lemma card_reg_deg2_6_q :
    ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).card : ℚ) =
      (Fintype.card K : ℚ) *
        ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) +
        ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
          ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2)) := by
  set S := Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)
  set D := Finset.univ.filter (fun B : V K => IsDeg2 B)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S) (t := D) (by
    intro ⟨A, B⟩ hAB; simp only [S, D, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
    exact hAB.2.1)
  have hq : (S.card : ℚ) = ∑ B ∈ D, ((S.filter (fun X => X.2 = B)).card : ℚ) := by exact_mod_cast hfib
  set R1 := Finset.univ.filter (fun P : V K => IsRank1 P)
  have hDbij : D = ((Finset.univ : Finset K) ×ˢ R1).image (fun p => p.1 • (1 : V K) + p.2) := by
    ext A; rw [Finset.mem_filter, Finset.mem_image]
    simp only [R1, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨lam, hP⟩; exact ⟨(lam, A - lam • (1 : V K)), hP, add_sub_cancel _ _⟩
    · rintro ⟨⟨lam, P⟩, hP, rfl⟩; exact ⟨lam, by rw [add_sub_cancel_left]; exact hP⟩
  have hDinj : Set.InjOn (fun p : K × V K => p.1 • (1 : V K) + p.2) ↑((Finset.univ : Finset K) ×ˢ R1) := by
    rintro ⟨l1, P1⟩ h1 ⟨l2, P2⟩ h2 heq
    have hP1 : IsRank1 P1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2).2
    have hP2 : IsRank1 P2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2).2
    have ⟨hl, hP⟩ := deg2_shift_unique hP1 hP2 heq
    exact Prod.ext hl hP
  have hfiber : ∀ (lam : K) (P : V K), IsRank1 P →
      (S.filter (fun X => X.2 = lam • (1 : V K) + P)).card =
      (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card := by
    intro lam P hP
    have hBdeg : IsDeg2 (lam • (1 : V K) + P) := ⟨lam, by rw [add_sub_cancel_left]; exact hP⟩
    have hbij : S.filter (fun X => X.2 = lam • (1 : V K) + P) =
        (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).image
          (fun A => (A, lam • (1 : V K) + P)) := by
      ext ⟨A, B⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hAreg, _, h6⟩, rfl⟩
        have hcomm := (mdim_regular_eq_six_iff hAreg).mp h6
        have hAP : A ∈ centSub P := by
          have : A ∈ centSub (lam • (1 : V K) + P) := (show A * _ = _ * A from hcomm).symm
          rwa [centSub_shift] at this
        exact ⟨A, ⟨hAP, hAreg⟩, rfl, rfl⟩
      · rintro ⟨A', ⟨hAP, hAreg⟩, rfl, rfl⟩
        refine ⟨⟨hAreg, hBdeg, (mdim_regular_eq_six_iff hAreg).mpr ?_⟩, rfl⟩
        have : A' ∈ centSub (lam • (1 : V K) + P) := by rwa [centSub_shift]
        exact (show (lam • (1 : V K) + P) * A' = A' * (lam • (1 : V K) + P) from this).symm
    rw [hbij, Finset.card_image_of_injective _ (fun a1 a2 h => congrArg Prod.fst h)]
  rw [hq, hDbij, Finset.sum_image hDinj, Finset.sum_product]
  have hinner : ∀ lam : K,
      ∑ P ∈ R1, ((S.filter (fun X => X.2 = lam • (1 : V K) + P)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) +
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
        ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) := by
    intro lam
    set R0 := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)
    set Rne := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)
    have hdisj : Disjoint R0 Rne := by
      rw [Finset.disjoint_left]; intro P h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hunion : R0 ∪ Rne = R1 := by
      ext P; simp only [R0, Rne, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [← hunion, Finset.sum_union hdisj]
    have h0 : ∑ P ∈ R0, ((S.filter (fun X => X.2 = lam • (1 : V K) + P)).card : ℚ) =
        (R0.card : ℚ) * ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) := by
      have h0c : ∀ P ∈ R0, ((S.filter (fun X => X.2 = lam • (1 : V K) + P)).card : ℚ) =
          (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2 := by
        intro P hP
        have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
        rw [hfiber lam P hP1]; exact (card_centSub_rank1_nilp_counts hP1 htr).1
      rw [Finset.sum_congr rfl h0c, Finset.sum_const, nsmul_eq_mul]
    have hne : ∑ P ∈ Rne, ((S.filter (fun X => X.2 = lam • (1 : V K) + P)).card : ℚ) =
        (Rne.card : ℚ) * ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) := by
      have hnec : ∀ P ∈ Rne, ((S.filter (fun X => X.2 = lam • (1 : V K) + P)).card : ℚ) =
          (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1) := by
        intro P hP
        have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
        rw [hfiber lam P hP1]; exact (card_centSub_rank1_idem_counts hP1 htr).1
      rw [Finset.sum_congr rfl hnec, Finset.sum_const, nsmul_eq_mul]
    rw [h0, hne, card_rank1_nilp_q, card_rank1_idem_q]; ring
  rw [Finset.sum_congr rfl (fun lam _ => hinner lam), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma card_strata_6_q :
    ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 6)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 12 + (Fintype.card K : ℚ) ^ 11 + 2 * (Fintype.card K : ℚ) ^ 10 -
        5 * (Fintype.card K : ℚ) ^ 8 - 4 * (Fintype.card K : ℚ) ^ 7 +
        3 * (Fintype.card K : ℚ) ^ 5 + 2 * (Fintype.card K : ℚ) ^ 4 := by
  set S := Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 6)
  set A1 := Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ mdim X.1 X.2 = 6)
  set A2 := (Finset.univ.filter (fun A : V K => IsScalar A)) ×ˢ (Finset.univ.filter (fun B : V K => IsRegular B))
  set A3 := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsRegular X.2 ∧ mdim X.1 X.2 = 6)
  set A4 := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h1 h2
    exact isScalar_not_regular (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2 (Finset.mem_filter.mp h1).2.1
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h12 h3
    have hAd := (Finset.mem_filter.mp h3).2.1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact isDeg2_not_regular hAd (Finset.mem_filter.mp h1).2.1
    · exact isScalar_not_deg2 (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2 hAd
  have hd1234 : Disjoint ((A1 ∪ A2) ∪ A3) A4 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h123 h4
    have ⟨hAd, hBd, _⟩ := (Finset.mem_filter.mp h4).2
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact isDeg2_not_regular hAd (Finset.mem_filter.mp h1).2.1
      · exact isScalar_not_deg2 (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2 hAd
    · exact isDeg2_not_regular hBd (Finset.mem_filter.mp h3).2.2.1
  have hunion : ((A1 ∪ A2) ∪ A3) ∪ A4 = S := by
    ext ⟨A, B⟩
    simp only [S, A1, A2, A3, A4, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro (((⟨_, h6⟩ | ⟨hA, hB⟩) | ⟨_, _, h6⟩) | ⟨_, _, h6⟩)
      · exact h6
      · rw [mdim_of_isScalar_left hA, finrank_centSub_regular hB]
      · exact h6
      · exact h6
    · intro h6
      rcases trichotomy_V A with hA | hA | hA
      · rcases trichotomy_V B with hB | hB | hB
        · rw [mdim_of_isScalar_left hA, finrank_centSub_scalar hB] at h6; omega
        · rw [mdim_of_isScalar_left hA, finrank_centSub_deg2 hB] at h6; omega
        · exact Or.inl (Or.inl (Or.inr ⟨hA, hB⟩))
      · rcases trichotomy_V B with hB | hB | hB
        · rw [mdim_of_isScalar_right hB, finrank_centSub_deg2 hA] at h6; omega
        · exact Or.inr ⟨hA, hB, h6⟩
        · exact Or.inl (Or.inr ⟨hA, hB, h6⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨hA, h6⟩))
  have hsum : S.card = A1.card + A2.card + A3.card + A4.card := by
    rw [← hunion, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
        Finset.card_union_of_disjoint hd12]
  have hA1 : (A1.card : ℚ) = ((Finset.univ.filter (fun A : V K => IsRegular A)).card : ℚ) * (Fintype.card K : ℚ) ^ 3 := by
    set R := Finset.univ.filter (fun A : V K => IsRegular A)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A1) (t := R) (by
      intro ⟨A, B⟩ hAB; simp only [A1, R, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hAB ⊢
      exact hAB.1)
    have hq : (A1.card : ℚ) = ∑ A ∈ R, ((A1.filter (fun X => X.1 = A)).card : ℚ) := by exact_mod_cast hfib
    rw [hq]
    have hconst : ∀ A ∈ R, ((A1.filter (fun X => X.1 = A)).card : ℚ) = (Fintype.card K : ℚ) ^ 3 := by
      intro A hA
      have hAreg : IsRegular A := (Finset.mem_filter.mp hA).2
      have hbij : A1.filter (fun X => X.1 = A) =
          (Finset.univ.filter (fun B : V K => B ∈ centSub A)).image (fun B => (A, B)) := by
        ext ⟨A', B⟩; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, h6⟩, rfl⟩; exact ⟨B, (mdim_regular_eq_six_iff hAreg).mp h6, rfl, rfl⟩
        · rintro ⟨B', hBc, rfl, rfl⟩; exact ⟨⟨hAreg, (mdim_regular_eq_six_iff hAreg).mpr hBc⟩, rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun b1 b2 h => congrArg Prod.snd h),
          card_submodule_eq, finrank_centSub_regular hAreg]; push_cast; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hA2 : (A2.card : ℚ) = (Fintype.card K : ℚ) * ((Finset.univ.filter (fun B : V K => IsRegular B)).card : ℚ) := by
    rw [Finset.card_product]; push_cast; rw [card_scalar_q]
  have hA3 : (A3.card : ℚ) =
      ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).card : ℚ) := by
    have hbij : A3 = (Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).image
        Prod.swap := by
      ext ⟨A, B⟩; rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hAd, hBr, h6⟩; exact ⟨(B, A), ⟨hBr, hAd, by rw [mdim_comm]; exact h6⟩, rfl⟩
      · rintro ⟨⟨B', A'⟩, ⟨hBr, hAd, h6⟩, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hAd, hBr, by rw [mdim_comm]; exact h6⟩
    rw [hbij, Finset.card_image_of_injective _ Prod.swap_injective]
  have hq : (S.card : ℚ) = (A1.card : ℚ) + (A2.card : ℚ) + (A3.card : ℚ) + (A4.card : ℚ) := by exact_mod_cast hsum
  rw [hq, hA1, hA2, hA3, card_regular_q, card_reg_deg2_6_q, card_deg2_deg2_6_q]
  ring

lemma card_reg_any_5_q :
    ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ mdim X.1 X.2 = 5)).card : ℚ) =
      ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
        ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
          ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) +
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
        ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2)) *
      ((Fintype.card K : ℚ) ^ 5 - (Fintype.card K : ℚ) ^ 3) := by
  set S := Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ mdim X.1 X.2 = 5)
  set R1 := Finset.univ.filter (fun P : V K => IsRank1 P)
  set Inc := Finset.univ.filter (fun t : V K × (V K × V K) =>
    IsRank1 t.1 ∧ IsRegular t.2.1 ∧ t.1 ∈ centSub t.2.1 ∧ t.1 ∈ centSub t.2.2 ∧ t.2.2 ∉ centSub t.2.1)
  -- Double-count Inc: projection to S has fiber size q - 1!
  have hfibS := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Inc) (t := S) (by
    rintro ⟨P, A, B⟩ ht
    simp only [Inc, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨ht.2.1, (mdim_regular_eq_five_iff ht.2.1).mpr ⟨ht.2.2.2.2, P, ht.1, ht.2.2.1, ht.2.2.2.1⟩⟩)
  have hconstS : ∀ X ∈ S, ((Inc.filter (fun t => t.2 = X)).card : ℚ) = (Fintype.card K : ℚ) - 1 := by
    intro ⟨A, B⟩ hX
    have ⟨hAreg, h5⟩ := (Finset.mem_filter.mp hX).2
    obtain ⟨hBnot, P0, hP0, hP0A, hP0B⟩ := (mdim_regular_eq_five_iff hAreg).mp h5
    have hbij : Inc.filter (fun t => t.2 = (A, B)) =
        (Finset.univ.filter (fun c : K => c ≠ 0)).image (fun c => (c • P0, (A, B))) := by
      ext ⟨P, A', B'⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hP, _, hPA, hPB, _⟩, rfl, rfl⟩
        obtain ⟨c, hc, rfl⟩ := unique_rank1_line_centSub hAreg hBnot hP0 hP hP0A hP0B hPA hPB
        exact ⟨c, hc, rfl, rfl, rfl⟩
      · rintro ⟨c, hc, rfl, rfl, rfl⟩
        rcases hP0 with ⟨u, v, hu, hv, rfl⟩
        refine ⟨⟨⟨c • u, v, smul_ne_zero hc hu, hv, by ext i j; simp [outer]; ring⟩,
          hAreg, (centSub A).smul_mem c hP0A, (centSub B).smul_mem c hP0B, hBnot⟩, rfl, rfl⟩
    rw [hbij, Finset.card_image_of_injOn]
    · exact card_K_ne_zero
    · rintro c1 _ c2 _ h
      have hP : c1 • P0 = c2 • P0 := congrArg Prod.fst h
      have h0 : (c1 - c2) • P0 = 0 := by rw [sub_smul, hP, sub_self]
      have hP0_ne : P0 ≠ 0 := by
        rcases hP0 with ⟨u, v, hu, hv, rfl⟩
        intro hz
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h'; push Not at h'; exact hu (funext h')
        obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra h'; push Not at h'; exact hv (funext h')
        exact mul_ne_zero hi hj (by simpa [outer] using congrFun (congrFun hz i) j)
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hP0_ne)
  have hInc1 : (Inc.card : ℚ) = (S.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have hq : (Inc.card : ℚ) = ∑ X ∈ S, ((Inc.filter (fun t => t.2 = X)).card : ℚ) := by exact_mod_cast hfibS
    rw [hq, Finset.sum_congr rfl hconstS, Finset.sum_const, nsmul_eq_mul]
  -- Projection of Inc to R1
  have hfibP := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Inc) (t := R1) (by
    rintro ⟨P, A, B⟩ ht; simp only [Inc, R1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.1)
  have hfiberP : ∀ P ∈ R1, ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
      ((Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card : ℚ) *
        ((Fintype.card K : ℚ) ^ 5 - (Fintype.card K : ℚ) ^ 3) := by
    intro P hP
    have hP1 : IsRank1 P := (Finset.mem_filter.mp hP).2
    set AP := Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)
    have hfibA := Finset.card_eq_sum_card_fiberwise (f := fun t : V K × (V K × V K) => t.2.1)
      (s := Inc.filter (fun t => t.1 = P)) (t := AP) (by
        rintro ⟨P', A, B⟩ ht
        simp only [Inc, AP, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rcases ht with ⟨⟨_, hAreg, hPA, _, _⟩, hP'⟩
        rw [hP'] at hPA
        exact ⟨(show A * P = P * A from hPA).symm, hAreg⟩)
    have hq : ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
        ∑ A ∈ AP, (((Inc.filter (fun t => t.1 = P)).filter (fun t => t.2.1 = A)).card : ℚ) := by
      exact_mod_cast hfibA
    rw [hq]
    have hconstA : ∀ A ∈ AP, (((Inc.filter (fun t => t.1 = P)).filter (fun t => t.2.1 = A)).card : ℚ) =
        (Fintype.card K : ℚ) ^ 5 - (Fintype.card K : ℚ) ^ 3 := by
      intro A hA
      have ⟨hAP, hAreg⟩ := (Finset.mem_filter.mp hA).2
      have hPA : P ∈ centSub A := (show P * A = A * P from hAP).symm
      have hbij : (Inc.filter (fun t => t.1 = P)).filter (fun t => t.2.1 = A) =
          (Finset.univ.filter (fun B : V K => B ∈ centSub P ∧ B ∉ centSub A)).image (fun B => (P, (A, B))) := by
        ext ⟨P', A', B⟩
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _, _, hPB, hBnot⟩, hP'⟩, hA'⟩
          rw [hP'] at hPB; rw [hA'] at hBnot
          exact ⟨B, ⟨(show B * P = P * B from hPB).symm, hBnot⟩, hP'.symm, hA'.symm, rfl⟩
        · rintro ⟨B', ⟨hBP, hBnot⟩, rfl, rfl, rfl⟩
          exact ⟨⟨⟨hP1, hAreg, hPA, (show P * B' = B' * P from hBP).symm, hBnot⟩, rfl⟩, rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun b1 b2 h => congrArg (fun t => t.2.2) h)]
      -- centSub A ≤ centSub P (since A ∈ centSub P and centSub A = K[A])
      have hsub : Finset.univ.filter (fun B : V K => B ∈ centSub A) ⊆
          Finset.univ.filter (fun B : V K => B ∈ centSub P) := by
        intro B hB; rw [Finset.mem_filter] at hB ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨c0, c1, c2, rfl⟩ := (centralizer_regular hAreg B).mp hB.2
        exact (centSub P).add_mem ((centSub P).add_mem ((centSub P).smul_mem c0 (by change P * 1 = 1 * P; simp))
          ((centSub P).smul_mem c1 hAP))
          ((centSub P).smul_mem c2 (by
            change P * A ^ 2 = A ^ 2 * P
            calc P * A ^ 2 = (P * A) * A := by rw [sq, mul_assoc]
              _ = (A * P) * A := by rw [show P * A = A * P from hAP]
              _ = A * (P * A) := by rw [mul_assoc]
              _ = A * (A * P) := by rw [show P * A = A * P from hAP]
              _ = A ^ 2 * P := by rw [sq, mul_assoc]))
      have hcomp := card_filter_add_not (Finset.univ.filter (fun B : V K => B ∈ centSub P))
        (fun B : V K => B ∈ centSub A)
      have h1 : (Finset.univ.filter (fun B : V K => B ∈ centSub P)).filter (fun B : V K => B ∈ centSub A) =
          Finset.univ.filter (fun B : V K => B ∈ centSub A) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hBA; exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA⟩))).2
      have h2 : (Finset.univ.filter (fun B : V K => B ∈ centSub P)).filter (fun B : V K => B ∉ centSub A) =
          Finset.univ.filter (fun B : V K => B ∈ centSub P ∧ B ∉ centSub A) := by
        ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h1, h2, card_submodule_eq, card_submodule_eq, finrank_centSub_regular hAreg, finrank_centSub_rank1 hP1] at hcomp
      have hq' : (Fintype.card K : ℚ) ^ 3 +
          ((Finset.univ.filter (fun B : V K => B ∈ centSub P ∧ B ∉ centSub A)).card : ℚ) =
          (Fintype.card K : ℚ) ^ 5 := by exact_mod_cast hcomp
      linarith
    rw [Finset.sum_congr rfl hconstA, Finset.sum_const, nsmul_eq_mul]
  have hInc2 : (Inc.card : ℚ) = ∑ P ∈ R1, ((Inc.filter (fun t => t.1 = P)).card : ℚ) := by exact_mod_cast hfibP
  set R0 := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)
  set Rne := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)
  have hdisj : Disjoint R0 Rne := by
    rw [Finset.disjoint_left]; intro P h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hunion : R0 ∪ Rne = R1 := by
    ext P; simp only [R0, Rne, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [← hunion, Finset.sum_union hdisj] at hInc2
  have h0 : ∑ P ∈ R0, ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
      (R0.card : ℚ) * ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2 *
        ((Fintype.card K : ℚ) ^ 5 - (Fintype.card K : ℚ) ^ 3)) := by
    rw [Finset.sum_congr rfl (fun P hP => by
          have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
          rw [hfiberP P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1⟩),
              (card_centSub_rank1_nilp_counts hP1 htr).1]), Finset.sum_const, nsmul_eq_mul]
  have hne : ∑ P ∈ Rne, ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
      (Rne.card : ℚ) * ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1) *
        ((Fintype.card K : ℚ) ^ 5 - (Fintype.card K : ℚ) ^ 3)) := by
    rw [Finset.sum_congr rfl (fun P hP => by
          have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
          rw [hfiberP P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1⟩),
              (card_centSub_rank1_idem_counts hP1 htr).1]), Finset.sum_const, nsmul_eq_mul]
  rw [h0, hne, card_rank1_nilp_q, card_rank1_idem_q] at hInc2
  apply mul_right_cancel₀ (q_sub_one_ne_zero (K := K))
  rw [← hInc1, hInc2]; ring

lemma card_reg_deg2_5_q :
    ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
        (((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) *
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) +
            (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1)) -
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
              ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) +
          (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) - 2)) +
          (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2))) +
      ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 + (Fintype.card K : ℚ) + 1) *
        (((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) *
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1)) -
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) +
          (Fintype.card K : ℚ) ^ 3 * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2))) := by
  set S := Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)
  set R1 := Finset.univ.filter (fun P : V K => IsRank1 P)
  set Inc := Finset.univ.filter (fun t : V K × (V K × V K) =>
    IsRank1 t.1 ∧ IsRegular t.2.1 ∧ IsDeg2 t.2.2 ∧
    t.1 ∈ centSub t.2.1 ∧ t.1 ∈ centSub t.2.2 ∧ t.2.2 ∉ centSub t.2.1)
  have hfibS := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Inc) (t := S) (by
    rintro ⟨P, A, B⟩ ht
    simp only [Inc, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨ht.2.1, ht.2.2.1, (mdim_regular_eq_five_iff ht.2.1).mpr ⟨ht.2.2.2.2.2, P, ht.1, ht.2.2.2.1, ht.2.2.2.2.1⟩⟩)
  have hconstS : ∀ X ∈ S, ((Inc.filter (fun t => t.2 = X)).card : ℚ) = (Fintype.card K : ℚ) - 1 := by
    intro ⟨A, B⟩ hX
    have ⟨hAreg, hBdeg, h5⟩ := (Finset.mem_filter.mp hX).2
    obtain ⟨hBnot, P0, hP0, hP0A, hP0B⟩ := (mdim_regular_eq_five_iff hAreg).mp h5
    have hbij : Inc.filter (fun t => t.2 = (A, B)) =
        (Finset.univ.filter (fun c : K => c ≠ 0)).image (fun c => (c • P0, (A, B))) := by
      ext ⟨P, A', B'⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hP, _, _, hPA, hPB, _⟩, rfl, rfl⟩
        obtain ⟨c, hc, rfl⟩ := unique_rank1_line_centSub hAreg hBnot hP0 hP hP0A hP0B hPA hPB
        exact ⟨c, hc, rfl, rfl, rfl⟩
      · rintro ⟨c, hc, rfl, rfl, rfl⟩
        rcases hP0 with ⟨u, v, hu, hv, rfl⟩
        refine ⟨⟨⟨c • u, v, smul_ne_zero hc hu, hv, by ext i j; simp [outer]; ring⟩,
          hAreg, hBdeg, (centSub A).smul_mem c hP0A, (centSub B).smul_mem c hP0B, hBnot⟩, rfl, rfl⟩
    rw [hbij, Finset.card_image_of_injOn]
    · exact card_K_ne_zero
    · rintro c1 _ c2 _ h
      have hP : c1 • P0 = c2 • P0 := congrArg Prod.fst h
      have h0 : (c1 - c2) • P0 = 0 := by rw [sub_smul, hP, sub_self]
      have hP0_ne : P0 ≠ 0 := by
        rcases hP0 with ⟨u, v, hu, hv, rfl⟩
        intro hz
        obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h'; push Not at h'; exact hu (funext h')
        obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by by_contra h'; push Not at h'; exact hv (funext h')
        exact mul_ne_zero hi hj (by simpa [outer] using congrFun (congrFun hz i) j)
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hP0_ne)
  have hInc1 : (Inc.card : ℚ) = (S.card : ℚ) * ((Fintype.card K : ℚ) - 1) := by
    have hq : (Inc.card : ℚ) = ∑ X ∈ S, ((Inc.filter (fun t => t.2 = X)).card : ℚ) := by exact_mod_cast hfibS
    rw [hq, Finset.sum_congr rfl hconstS, Finset.sum_const, nsmul_eq_mul]
  have hfibP := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Inc) (t := R1) (by
    rintro ⟨P, A, B⟩ ht; simp only [Inc, R1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.1)
  have hfiberP : ∀ P ∈ R1, ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
      ((Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card : ℚ) *
        ((Finset.univ.filter (fun B : V K => B ∈ centSub P ∧ IsDeg2 B)).card : ℚ) -
      ((Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
        IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card : ℚ) := by
    intro P hP
    have hP1 : IsRank1 P := (Finset.mem_filter.mp hP).2
    set All := (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)) ×ˢ
        (Finset.univ.filter (fun B : V K => B ∈ centSub P ∧ IsDeg2 B))
    have hcomp := card_filter_add_not All (fun p : V K × V K => p.1 * p.2 = p.2 * p.1)
    have hcomm : All.filter (fun p : V K × V K => p.1 * p.2 = p.2 * p.1) =
        Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
          IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1) := by
      ext ⟨A, B⟩; simp only [All, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
    have hnotcomm : (Inc.filter (fun t => t.1 = P)).card =
        (All.filter (fun p : V K × V K => ¬ p.1 * p.2 = p.2 * p.1)).card := by
      have hbij : Inc.filter (fun t => t.1 = P) =
          (All.filter (fun p : V K × V K => ¬ p.1 * p.2 = p.2 * p.1)).image (fun p => (P, p)) := by
        ext ⟨P', A, B⟩
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
        simp only [All, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hAr, hBd, hPA, hPB, hnot⟩, hP'⟩
          rw [hP'] at hPA hPB
          exact ⟨(A, B), ⟨⟨⟨(show A * P = P * A from hPA).symm, hAr⟩, ⟨(show B * P = P * B from hPB).symm, hBd⟩⟩, hnot⟩,
            Prod.ext hP'.symm rfl⟩
        · rintro ⟨⟨A', B'⟩, ⟨⟨⟨hAP, hAr⟩, ⟨hBP, hBd⟩⟩, hnot⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, hAB⟩
          rcases Prod.mk.inj hAB with ⟨rfl, rfl⟩
          exact ⟨⟨hP1, hAr, hBd, (show P * A' = A' * P from hAP).symm, (show P * B' = B' * P from hBP).symm, hnot⟩, rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun p1 p2 h => congrArg Prod.snd h)]
    have hcomp' : (Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
        IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card +
        (Inc.filter (fun t => t.1 = P)).card =
        (Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card *
        (Finset.univ.filter (fun B : V K => B ∈ centSub P ∧ IsDeg2 B)).card := by
      rw [← hcomm, hnotcomm, ← Finset.card_product]
      convert hcomp using 2 <;> (congr 1; ext p; simp)
    have hq' : ((Finset.univ.filter (fun p : V K × V K => p.1 ∈ centSub P ∧ p.2 ∈ centSub P ∧
        IsRegular p.1 ∧ IsDeg2 p.2 ∧ p.1 * p.2 = p.2 * p.1)).card : ℚ) +
        ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
        ((Finset.univ.filter (fun A : V K => A ∈ centSub P ∧ IsRegular A)).card : ℚ) *
        ((Finset.univ.filter (fun B : V K => B ∈ centSub P ∧ IsDeg2 B)).card : ℚ) := by
      exact_mod_cast hcomp'
    linarith
  have hInc2 : (Inc.card : ℚ) = ∑ P ∈ R1, ((Inc.filter (fun t => t.1 = P)).card : ℚ) := by exact_mod_cast hfibP
  set R0 := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P = 0)
  set Rne := Finset.univ.filter (fun P : V K => IsRank1 P ∧ Matrix.trace P ≠ 0)
  have hdisj : Disjoint R0 Rne := by
    rw [Finset.disjoint_left]; intro P h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hunion : R0 ∪ Rne = R1 := by
    ext P; simp only [R0, Rne, R1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [← hunion, Finset.sum_union hdisj] at hInc2
  have h0 : ∑ P ∈ R0, ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
      (R0.card : ℚ) *
        (((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) *
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1)) -
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) ^ 2) +
          (Fintype.card K : ℚ) ^ 3 * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2))) := by
    rw [Finset.sum_congr rfl (fun P hP => by
          have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
          have hc := card_centSub_rank1_nilp_counts hP1 htr
          rw [hfiberP P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1⟩), hc.1, hc.2.1, hc.2.2]),
        Finset.sum_const, nsmul_eq_mul]
  have hne : ∑ P ∈ Rne, ((Inc.filter (fun t => t.1 = P)).card : ℚ) =
      (Rne.card : ℚ) *
        (((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) *
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) +
            (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) ^ 2 - 1)) -
          ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) *
              ((Fintype.card K : ℚ) ^ 3 - (Fintype.card K : ℚ) - 1)) +
          (Fintype.card K : ℚ) ^ 2 * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) * ((Fintype.card K : ℚ) - 2)) +
          (Fintype.card K : ℚ) * ((Fintype.card K : ℚ) + 1) * ((Fintype.card K : ℚ) - 1) *
            ((Fintype.card K : ℚ) * ((Fintype.card K : ℚ) - 1) ^ 2))) := by
    rw [Finset.sum_congr rfl (fun P hP => by
          have ⟨hP1, htr⟩ := (Finset.mem_filter.mp hP).2
          have hc := card_centSub_rank1_idem_counts hP1 htr
          rw [hfiberP P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP1⟩), hc.1, hc.2.1, hc.2.2]),
        Finset.sum_const, nsmul_eq_mul]
  rw [h0, hne, card_rank1_nilp_q, card_rank1_idem_q] at hInc2
  apply mul_right_cancel₀ (q_sub_one_ne_zero (K := K))
  rw [← hInc1, hInc2]; ring

lemma card_strata_5_q :
    ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 5)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 14 + 2 * (Fintype.card K : ℚ) ^ 13 + 2 * (Fintype.card K : ℚ) ^ 12 -
        3 * (Fintype.card K : ℚ) ^ 11 - 8 * (Fintype.card K : ℚ) ^ 10 - 4 * (Fintype.card K : ℚ) ^ 9 +
        5 * (Fintype.card K : ℚ) ^ 8 + 8 * (Fintype.card K : ℚ) ^ 7 + 2 * (Fintype.card K : ℚ) ^ 6 -
        3 * (Fintype.card K : ℚ) ^ 5 - 2 * (Fintype.card K : ℚ) ^ 4 := by
  set S := Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 5)
  set A1 := Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ mdim X.1 X.2 = 5)
  set A2 := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsRegular X.2 ∧ mdim X.1 X.2 = 5)
  set A3 := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h1 h2
    exact isDeg2_not_regular (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h12 h3
    have ⟨hAd, hBd, _⟩ := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact isDeg2_not_regular hAd (Finset.mem_filter.mp h1).2.1
    · exact isDeg2_not_regular hBd (Finset.mem_filter.mp h2).2.2.1
  have hunion : (A1 ∪ A2) ∪ A3 = S := by
    ext ⟨A, B⟩
    simp only [S, A1, A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨_, h5⟩ | ⟨_, _, h5⟩) | ⟨_, _, h5⟩) <;> exact h5
    · intro h5
      rcases trichotomy_V A with hA | hA | hA
      · rw [mdim_of_isScalar_left hA] at h5; omega
      · rcases trichotomy_V B with hB | hB | hB
        · rw [mdim_of_isScalar_right hB] at h5; omega
        · exact Or.inr ⟨hA, hB, h5⟩
        · exact Or.inl (Or.inr ⟨hA, hB, h5⟩)
      · exact Or.inl (Or.inl ⟨hA, h5⟩)
  have hsum : S.card = A1.card + A2.card + A3.card := by
    rw [← hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hA2 : (A2.card : ℚ) =
      ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)).card : ℚ) := by
    have hbij : A2 = (Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)).image
        Prod.swap := by
      ext ⟨A, B⟩; rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hAd, hBr, h5⟩; exact ⟨(B, A), ⟨hBr, hAd, by rw [mdim_comm]; exact h5⟩, rfl⟩
      · rintro ⟨⟨B', A'⟩, ⟨hBr, hAd, h5⟩, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hAd, hBr, by rw [mdim_comm]; exact h5⟩
    rw [hbij, Finset.card_image_of_injective _ Prod.swap_injective]
  have hA3 : (A3.card : ℚ) =
      ((Finset.univ.filter (fun A : V K => IsDeg2 A)).card : ℚ) ^ 2 -
      ((Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 10)).card : ℚ) -
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 8)).card : ℚ) -
      ((Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).card : ℚ) := by
    set DD := (Finset.univ.filter (fun A : V K => IsDeg2 A)) ×ˢ (Finset.univ.filter (fun B : V K => IsDeg2 B))
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun X : V K × V K => mdim X.1 X.2)
      (s := DD) (t := ({5, 6, 8, 10} : Finset ℕ)) (by
        intro ⟨A, B⟩ hAB
        simp only [DD, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
        exact Finset.mem_coe.mpr (mdim_deg2_deg2_mem hAB.1 hAB.2))
    simp only [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 8, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({8, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({10} : Finset ℕ)),
      Finset.sum_singleton] at hfib
    have h8eq : DD.filter (fun X => mdim X.1 X.2 = 8) = Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 8) := by
      ext ⟨A, B⟩; simp only [DD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h8
      rcases trichotomy_V A with hA | hA | hA <;> rcases trichotomy_V B with hB | hB | hB
      · rw [mdim_of_isScalar_left hA, finrank_centSub_scalar hB] at h8; omega
      · rw [mdim_of_isScalar_left hA, finrank_centSub_deg2 hB] at h8; omega
      · rw [mdim_of_isScalar_left hA, finrank_centSub_regular hB] at h8; omega
      · rw [mdim_of_isScalar_right hB, finrank_centSub_deg2 hA] at h8; omega
      · exact ⟨hA, hB⟩
      · rw [mdim_comm] at h8; rcases mdim_regular_deg2_mem hB hA with h | h | h <;> omega
      · rw [mdim_of_isScalar_right hB, finrank_centSub_regular hA] at h8; omega
      · rcases mdim_regular_deg2_mem hA hB with h | h | h <;> omega
      · rw [mdim_regular_regular hA hB] at h8; omega
    have h5eq : DD.filter (fun X => mdim X.1 X.2 = 5) = A3 := by
      ext ⟨A, B⟩; simp only [DD, A3, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_assoc]
    have h6eq : DD.filter (fun X => mdim X.1 X.2 = 6) =
        Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6) := by
      ext ⟨A, B⟩; simp only [DD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_assoc]
    have h10eq : DD.filter (fun X => mdim X.1 X.2 = 10) =
        Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 10) := by
      ext ⟨A, B⟩; simp only [DD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_assoc]
    rw [h5eq, h6eq, h8eq, h10eq, Finset.card_product] at hfib
    simp only [← add_assoc] at hfib
    have hq' : ((Finset.univ.filter (fun A : V K => IsDeg2 A)).card : ℚ) ^ 2 =
        (A3.card : ℚ) +
        ((Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).card : ℚ) +
        ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 8)).card : ℚ) +
        ((Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 10)).card : ℚ) := by
      rw [sq]; exact_mod_cast hfib
    linarith
  have hq : (S.card : ℚ) = (A1.card : ℚ) + (A2.card : ℚ) + (A3.card : ℚ) := by exact_mod_cast hsum
  rw [hq, hA2, hA3, card_reg_any_5_q, card_reg_deg2_5_q, card_deg2_deg2_10_q, card_deg2_q,
      card_strata_8_q, card_deg2_deg2_6_q]
  ring

lemma card_strata_4_q :
    ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 4)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 16 + 2 * (Fintype.card K : ℚ) ^ 15 + (Fintype.card K : ℚ) ^ 14 -
        4 * (Fintype.card K : ℚ) ^ 13 - 7 * (Fintype.card K : ℚ) ^ 12 - (Fintype.card K : ℚ) ^ 11 +
        6 * (Fintype.card K : ℚ) ^ 10 + 6 * (Fintype.card K : ℚ) ^ 9 -
        3 * (Fintype.card K : ℚ) ^ 7 - (Fintype.card K : ℚ) ^ 6 := by
  set S := Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 4)
  set A1 := Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 4)
  set A2 := Finset.univ.filter (fun X : V K × V K => IsDeg2 X.1 ∧ IsRegular X.2 ∧ mdim X.1 X.2 = 4)
  set A3 := Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsRegular X.2 ∧ mdim X.1 X.2 = 4)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h1 h2
    exact isDeg2_not_regular (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]; intro ⟨A, B⟩ h12 h3
    have ⟨hAr, hBr, _⟩ := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact isDeg2_not_regular (Finset.mem_filter.mp h1).2.2.1 hBr
    · exact isDeg2_not_regular (Finset.mem_filter.mp h2).2.1 hAr
  have hunion : (A1 ∪ A2) ∪ A3 = S := by
    ext ⟨A, B⟩
    simp only [S, A1, A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨_, _, h4⟩ | ⟨_, _, h4⟩) | ⟨_, _, h4⟩) <;> exact h4
    · intro h4
      rcases trichotomy_V A with hA | hA | hA <;> rcases trichotomy_V B with hB | hB | hB
      · rw [mdim_of_isScalar_left hA, finrank_centSub_scalar hB] at h4; omega
      · rw [mdim_of_isScalar_left hA, finrank_centSub_deg2 hB] at h4; omega
      · rw [mdim_of_isScalar_left hA, finrank_centSub_regular hB] at h4; omega
      · rw [mdim_of_isScalar_right hB, finrank_centSub_deg2 hA] at h4; omega
      · have hm := mdim_deg2_deg2_mem hA hB; rw [h4] at hm; simp at hm
      · exact Or.inl (Or.inr ⟨hA, hB, h4⟩)
      · rw [mdim_of_isScalar_right hB, finrank_centSub_regular hA] at h4; omega
      · exact Or.inl (Or.inl ⟨hA, hB, h4⟩)
      · exact Or.inr ⟨hA, hB, h4⟩
  have hsum : S.card = A1.card + A2.card + A3.card := by
    rw [← hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hA2 : (A2.card : ℚ) = (A1.card : ℚ) := by
    have hbij : A2 = A1.image Prod.swap := by
      ext ⟨A, B⟩; rw [Finset.mem_filter, Finset.mem_image]
      simp only [A1, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨hAd, hBr, h4⟩; exact ⟨(B, A), ⟨hBr, hAd, by rw [mdim_comm]; exact h4⟩, rfl⟩
      · rintro ⟨⟨B', A'⟩, ⟨hBr, hAd, h4⟩, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hAd, hBr, by rw [mdim_comm]; exact h4⟩
    rw [hbij, Finset.card_image_of_injective _ Prod.swap_injective]
  have hA3 : (A3.card : ℚ) = ((Fintype.card K : ℚ) - 1) * (A1.card : ℚ) := by
    have hbij : A3 = ((Finset.univ.filter (fun β : K => β ≠ 0)) ×ˢ A1).image
        (fun p => (p.2.1, p.2.2 + p.1 • p.2.1)) := by
      ext ⟨A, B⟩; rw [Finset.mem_filter, Finset.mem_image]
      simp only [A1, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨hAr, hBr, h4⟩
        obtain ⟨⟨β, M⟩, ⟨hβ, hMd, h4M, hBeq⟩, _⟩ := (mdim_regular_regular_eq_four_iff hAr hBr).mp h4
        exact ⟨(β, (A, M)), ⟨hβ, hAr, hMd, h4M⟩, rfl, hBeq.symm⟩
      · rintro ⟨⟨β, A', M⟩, ⟨hβ, hAr, hMd, h4M⟩, rfl, rfl⟩
        have ⟨hreg, h4'⟩ := mdim_regular_regular_eq_four_of_shear hAr hMd h4M hβ
        exact ⟨hAr, hreg, h4'⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_product]; push_cast; rw [card_K_ne_zero]
    · rintro ⟨β1, A1', M1⟩ h1 ⟨β2, A2', M2⟩ h2 heq
      have hβ1 : β1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hβ2 : β2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      have ⟨hA1r, hM1d, h41⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
      have ⟨_, hM2d, h42⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
      rcases Prod.mk.inj heq with ⟨rfl, hBeq⟩
      have ⟨hBreg, hB4⟩ := mdim_regular_regular_eq_four_of_shear hA1r hM1d h41 hβ1
      obtain ⟨p0, _, huniq⟩ := (mdim_regular_regular_eq_four_iff hA1r hBreg).mp hB4
      have hp1 : (β1, M1) = p0 := huniq (β1, M1) ⟨hβ1, hM1d, h41, rfl⟩
      have hp2 : (β2, M2) = p0 := huniq (β2, M2) ⟨hβ2, hM2d, h42, hBeq⟩
      have hpeq := hp1.trans hp2.symm
      rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
      rfl
  have hA1 : (A1.card : ℚ) =
      ((Finset.univ.filter (fun A : V K => IsRegular A)).card : ℚ) *
        ((Finset.univ.filter (fun B : V K => IsDeg2 B)).card : ℚ) -
      ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).card : ℚ) -
      ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)).card : ℚ) := by
    set RD := (Finset.univ.filter (fun A : V K => IsRegular A)) ×ˢ (Finset.univ.filter (fun B : V K => IsDeg2 B))
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun X : V K × V K => mdim X.1 X.2)
      (s := RD) (t := ({4, 5, 6} : Finset ℕ)) (by
        intro ⟨A, B⟩ hAB
        simp only [RD, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
        rcases mdim_regular_deg2_mem hAB.1 hAB.2 with h | h | h <;> simp [h])
    simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton] at hfib
    have h4eq : RD.filter (fun X => mdim X.1 X.2 = 4) = A1 := by
      ext ⟨A, B⟩; simp only [RD, A1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_assoc]
    have h5eq : RD.filter (fun X => mdim X.1 X.2 = 5) =
        Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5) := by
      ext ⟨A, B⟩; simp only [RD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_assoc]
    have h6eq : RD.filter (fun X => mdim X.1 X.2 = 6) =
        Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6) := by
      ext ⟨A, B⟩; simp only [RD, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_assoc]
    rw [h4eq, h5eq, h6eq, Finset.card_product] at hfib
    simp only [← add_assoc] at hfib
    have hq' : ((Finset.univ.filter (fun A : V K => IsRegular A)).card : ℚ) *
        ((Finset.univ.filter (fun B : V K => IsDeg2 B)).card : ℚ) =
        (A1.card : ℚ) +
        ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 5)).card : ℚ) +
        ((Finset.univ.filter (fun X : V K × V K => IsRegular X.1 ∧ IsDeg2 X.2 ∧ mdim X.1 X.2 = 6)).card : ℚ) := by
      exact_mod_cast hfib
    linarith
  have hq : (S.card : ℚ) = (A1.card : ℚ) + (A2.card : ℚ) + (A3.card : ℚ) := by exact_mod_cast hsum
  rw [hq, hA2, hA3, hA1, card_regular_q, card_deg2_q, card_reg_deg2_6_q, card_reg_deg2_5_q]
  ring

lemma card_strata_3_q :
    ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 3)).card : ℚ) =
      (Fintype.card K : ℚ) ^ 18 - (Fintype.card K : ℚ) ^ 16 - 2 * (Fintype.card K : ℚ) ^ 15 -
        2 * (Fintype.card K : ℚ) ^ 14 + 2 * (Fintype.card K : ℚ) ^ 13 + 4 * (Fintype.card K : ℚ) ^ 12 +
        3 * (Fintype.card K : ℚ) ^ 11 - 2 * (Fintype.card K : ℚ) ^ 10 - 4 * (Fintype.card K : ℚ) ^ 9 -
        (Fintype.card K : ℚ) ^ 8 + (Fintype.card K : ℚ) ^ 7 + (Fintype.card K : ℚ) ^ 6 := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun X : V K × V K => mdim X.1 X.2)
    (s := (Finset.univ : Finset (V K × V K))) (t := ({3, 4, 5, 6, 8, 10, 18} : Finset ℕ)) (by
      intro X _
      have hm := mdim_mem_seven X.1 X.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact hm)
  simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 8, 10, 18} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 8, 10, 18} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 8, 10, 18} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({8, 10, 18} : Finset ℕ)),
    Finset.sum_insert (by decide : (8 : ℕ) ∉ ({10, 18} : Finset ℕ)),
    Finset.sum_insert (by decide : (10 : ℕ) ∉ ({18} : Finset ℕ)),
    Finset.sum_singleton] at hfib
  have htot : (Finset.univ : Finset (V K × V K)).card = Fintype.card K ^ 18 := by
    rw [Finset.card_univ, Fintype.card_prod]
    change Fintype.card (Fin 3 → Fin 3 → K) * Fintype.card (Fin 3 → Fin 3 → K) = Fintype.card K ^ 18
    simp; ring
  rw [htot] at hfib
  simp only [← add_assoc] at hfib
  have hq : (Fintype.card K : ℚ) ^ 18 =
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 3)).card : ℚ) +
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 4)).card : ℚ) +
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 5)).card : ℚ) +
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 6)).card : ℚ) +
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 8)).card : ℚ) +
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 10)).card : ℚ) +
      ((Finset.univ.filter (fun X : V K × V K => mdim X.1 X.2 = 18)).card : ℚ) := by
    exact_mod_cast hfib
  rw [card_strata_4_q, card_strata_5_q, card_strata_6_q, card_strata_8_q,
      card_strata_10_q, card_strata_18_q] at hq
  linarith

end Counting

end OMA_mo_468145_R2_H1

theorem OMA.solution : OMA.R_mo_468145_R2.H1 := by
  intro K _ _
  open Classical in
  have hd_eq : ∀ X : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K,
      Module.finrank K (Submodule.span K {Y : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K |
        X.1 * Y.1 = Y.1 * X.1 ∧ X.2 * Y.2 = Y.2 * X.2 ∧ X.1 * Y.2 - Y.2 * X.1 = Y.1 * X.2 - X.2 * Y.1}) =
      OMA_mo_468145_R2_H1.mdim X.1 X.2 := by
    intro X
    have hset : {Y : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K |
        X.1 * Y.1 = Y.1 * X.1 ∧ X.2 * Y.2 = Y.2 * X.2 ∧ X.1 * Y.2 - Y.2 * X.1 = Y.1 * X.2 - X.2 * Y.1} =
        ((OMA_mo_468145_R2_H1.maninSub X.1 X.2 : Submodule K (OMA_mo_468145_R2_H1.V K × OMA_mo_468145_R2_H1.V K)) :
          Set (OMA_mo_468145_R2_H1.V K × OMA_mo_468145_R2_H1.V K)) := by
      ext Y; rfl
    rw [hset, Submodule.span_eq]
    rfl
  refine ⟨?_, ?_⟩
  · intro X
    dsimp only
    rw [hd_eq X]
    have hm := OMA_mo_468145_R2_H1.mdim_mem_seven X.1 X.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hm
  · intro k hk
    have hfilt : (Finset.univ.filter (fun X : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K =>
        Module.finrank K (Submodule.span K {Y : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K |
          X.1 * Y.1 = Y.1 * X.1 ∧ X.2 * Y.2 = Y.2 * X.2 ∧ X.1 * Y.2 - Y.2 * X.1 = Y.1 * X.2 - X.2 * Y.1}) = k)).card =
        (Finset.univ.filter (fun X : OMA_mo_468145_R2_H1.V K × OMA_mo_468145_R2_H1.V K =>
          OMA_mo_468145_R2_H1.mdim X.1 X.2 = k)).card := by
      congr 1; ext X; simp [hd_eq]
    rw [hfilt]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact OMA_mo_468145_R2_H1.card_strata_3_q
    · exact OMA_mo_468145_R2_H1.card_strata_4_q
    · exact OMA_mo_468145_R2_H1.card_strata_5_q
    · exact OMA_mo_468145_R2_H1.card_strata_6_q
    · exact OMA_mo_468145_R2_H1.card_strata_8_q
    · exact OMA_mo_468145_R2_H1.card_strata_10_q
    · exact OMA_mo_468145_R2_H1.card_strata_18_q
