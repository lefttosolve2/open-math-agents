import OMAStatements.S_mo_486492

namespace OMA.S_mo_486492

open scoped BigOperators

/-- Euclidean inner product on quaternions over `R`. -/
private def qDot {R : Type*} [CommRing R] (x y : Quat R) : R :=
  x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK

private lemma conj_imag_self_re {R : Type*} [CommRing R] (u e : Quat R) (he : e.re = 0) :
    (qMul (qMul (qConj u) e) u).re = 0 := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases e with ⟨e0, e1, e2, e3⟩
  dsimp only at he
  subst he
  dsimp only [qMul, qConj]
  ring

private lemma conj_imag_skew_re {R : Type*} [CommRing R] (u v e : Quat R) (he : e.re = 0) :
    (qMul (qMul (qConj u) e) v).re + (qMul (qMul (qConj v) e) u).re = 0 := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  rcases e with ⟨e0, e1, e2, e3⟩
  dsimp only at he
  subst he
  dsimp only [qMul, qConj]
  ring

private lemma sum_skew_zero {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (g : Fin k → Fin k → R),
      (∀ α, g α α = 0) →
      (∀ α β, g α β + g β α = 0) →
      ∑ α : Fin k, ∑ β : Fin k, g α β = 0
  | 0, _, _, _ => by simp
  | k + 1, g, hdiag, hskew => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib]
    have hih : ∑ α : Fin k, ∑ β : Fin k, g α.castSucc β.castSucc = 0 :=
      sum_skew_zero (fun α β => g α.castSucc β.castSucc)
        (fun α => hdiag α.castSucc)
        (fun α β => hskew α.castSucc β.castSucc)
    have hcross :
        (∑ α : Fin k, g α.castSucc (Fin.last k)) +
        (∑ β : Fin k, g (Fin.last k) β.castSucc) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun α _ => hskew α.castSucc (Fin.last k)
    rw [hih, zero_add, hdiag (Fin.last k), add_zero]
    exact hcross

lemma curv_re_zero (R : Type) [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) (U : Fin k → Quat R) (e : Quat R)
    (hf : ∀ α β, f α β = f β α) (he : e.re = 0) :
    (adhmCurvComp k f U e).re = 0 := by
  dsimp only [adhmCurvComp, qSum, qScale]
  refine sum_skew_zero (fun α β => f α β * (qMul (qMul (qConj (U α)) e) (U β)).re) ?_ ?_
  · intro α
    rw [conj_imag_self_re (U α) e he, mul_zero]
  · intro α β
    rw [hf β α, ← mul_add, conj_imag_skew_re (U α) (U β) e he, mul_zero]

private lemma qNormSq_qSum {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → Quat R) :
    qNormSq (qSum v) = ∑ α : Fin k, ∑ β : Fin k, qDot (v α) (v β) := by
  dsimp only [qNormSq, qSum, qDot]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp_rw [← Finset.sum_add_distrib]

private lemma qDot_qSum_left {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → Quat R) (w : Quat R) :
    qDot (qSum v) w = ∑ α : Fin k, qDot (v α) w := by
  dsimp only [qDot, qSum]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib]

private lemma qDot_qSum_right {R : Type*} [CommRing R] {k : ℕ} (w : Quat R) (v : Fin k → Quat R) :
    qDot w (qSum v) = ∑ α : Fin k, qDot w (v α) := by
  dsimp only [qDot, qSum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]

private lemma qDot_qScale_left {R : Type*} [CommRing R] (s : R) (x y : Quat R) :
    qDot (qScale s x) y = s * qDot x y := by
  dsimp only [qDot, qScale]
  ring

private lemma qDot_qScale_right {R : Type*} [CommRing R] (s : R) (x y : Quat R) :
    qDot x (qScale s y) = s * qDot x y := by
  dsimp only [qDot, qScale]
  ring

/-- Universal quaternionic contraction identity for the three imaginary units `i, j, k`. -/
private lemma quat_contraction_identity {R : Type*} [CommRing R] (u₁ u₂ u₃ u₄ : Quat R) :
    qDot (qMul (qMul (qConj u₁) qI) u₂) (qMul (qMul (qConj u₃) qI) u₄) +
    qDot (qMul (qMul (qConj u₁) qJ) u₂) (qMul (qMul (qConj u₃) qJ) u₄) +
    qDot (qMul (qMul (qConj u₁) qK) u₂) (qMul (qMul (qConj u₃) qK) u₄) =
    4 * (qMul (qConj u₁) u₃).re * (qMul (qConj u₂) u₄).re -
      (qMul (qMul (qConj u₄) u₃) (qMul (qConj u₁) u₂)).re := by
  rcases u₁ with ⟨a0, a1, a2, a3⟩
  rcases u₂ with ⟨b0, b1, b2, b3⟩
  rcases u₃ with ⟨c0, c1, c2, c3⟩
  rcases u₄ with ⟨d0, d1, d2, d3⟩
  dsimp only [qDot, qMul, qConj, qI, qJ, qK]
  ring

private lemma herm_im_zero {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) (U : Fin k → Quat R) (hf : ∀ α β, f α β = f β α) :
    let P := qSum fun α : Fin k => qSum fun β : Fin k => qScale (f α β) (qMul (qConj (U α)) (U β))
    P.imI = 0 ∧ P.imJ = 0 ∧ P.imK = 0 := by
  dsimp only [qSum, qScale]
  refine ⟨?_, ?_, ?_⟩
  · refine sum_skew_zero (fun α β => f α β * (qMul (qConj (U α)) (U β)).imI) ?_ ?_
    · intro α
      rcases U α with ⟨a0, a1, a2, a3⟩
      dsimp only [qMul, qConj]
      ring
    · intro α β
      rw [hf β α, ← mul_add]
      have h0 : (qMul (qConj (U α)) (U β)).imI + (qMul (qConj (U β)) (U α)).imI = 0 := by
        rcases U α with ⟨a0, a1, a2, a3⟩
        rcases U β with ⟨b0, b1, b2, b3⟩
        dsimp only [qMul, qConj]
        ring
      rw [h0, mul_zero]
  · refine sum_skew_zero (fun α β => f α β * (qMul (qConj (U α)) (U β)).imJ) ?_ ?_
    · intro α
      rcases U α with ⟨a0, a1, a2, a3⟩
      dsimp only [qMul, qConj]
      ring
    · intro α β
      rw [hf β α, ← mul_add]
      have h0 : (qMul (qConj (U α)) (U β)).imJ + (qMul (qConj (U β)) (U α)).imJ = 0 := by
        rcases U α with ⟨a0, a1, a2, a3⟩
        rcases U β with ⟨b0, b1, b2, b3⟩
        dsimp only [qMul, qConj]
        ring
      rw [h0, mul_zero]
  · refine sum_skew_zero (fun α β => f α β * (qMul (qConj (U α)) (U β)).imK) ?_ ?_
    · intro α
      rcases U α with ⟨a0, a1, a2, a3⟩
      dsimp only [qMul, qConj]
      ring
    · intro α β
      rw [hf β α, ← mul_add]
      have h0 : (qMul (qConj (U α)) (U β)).imK + (qMul (qConj (U β)) (U α)).imK = 0 := by
        rcases U α with ⟨a0, a1, a2, a3⟩
        rcases U β with ⟨b0, b1, b2, b3⟩
        dsimp only [qMul, qConj]
        ring
      rw [h0, mul_zero]

private lemma gram_symm {R : Type*} [CommRing R] (k : ℕ) (U : Fin k → Quat R) (α β : Fin k) :
    gramMatrix k U α β = gramMatrix k U β α := by
  dsimp only [gramMatrix]
  rcases U α with ⟨a0, a1, a2, a3⟩
  rcases U β with ⟨b0, b1, b2, b3⟩
  dsimp only [qMul, qConj]
  ring

private lemma qMul_re_sum_expand {R : Type*} [CommRing R] {k : ℕ}
    (v w : Fin k → Quat R) :
    (qMul (qSum v) (qSum w)).re = ∑ α : Fin k, ∑ β : Fin k, (qMul (v α) (w β)).re := by
  dsimp only [qMul, qSum]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp_rw [← Finset.sum_sub_distrib]

private lemma qMul_re_scale_left {R : Type*} [CommRing R] (s : R) (x y : Quat R) :
    (qMul (qScale s x) y).re = s * (qMul x y).re := by
  dsimp only [qMul, qScale]
  ring

private lemma qMul_re_scale_right {R : Type*} [CommRing R] (s : R) (x y : Quat R) :
    (qMul x (qScale s y)).re = s * (qMul x y).re := by
  dsimp only [qMul, qScale]
  ring

lemma adhm_energy_core_eq (R : Type) [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) (U : Fin k → Quat R) (hf : ∀ α β, f α β = f β α) :
    adhmEnergyCore k f U =
      4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
      (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
  have hexp : ∀ e : Quat R,
      qNormSq (adhmCurvComp k f U e) =
        ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
          f α β * f γ δ *
            qDot (qMul (qMul (qConj (U α)) e) (U β)) (qMul (qMul (qConj (U γ)) e) (U δ)) := by
    intro e
    dsimp only [adhmCurvComp]
    rw [qNormSq_qSum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [qDot_qSum_left]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [qDot_qSum_right]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [qDot_qScale_left, qDot_qScale_right]
    ring
  dsimp only [adhmEnergyCore]
  rw [hexp qI, hexp qJ, hexp qK]
  simp_rw [← Finset.sum_add_distrib]
  have hcombine :
      (∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
        (f α β * f γ δ *
            qDot (qMul (qMul (qConj (U α)) qI) (U β)) (qMul (qMul (qConj (U γ)) qI) (U δ)) +
          f α β * f γ δ *
            qDot (qMul (qMul (qConj (U α)) qJ) (U β)) (qMul (qMul (qConj (U γ)) qJ) (U δ)) +
          f α β * f γ δ *
            qDot (qMul (qMul (qConj (U α)) qK) (U β)) (qMul (qMul (qConj (U γ)) qK) (U δ)))) =
      (∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
        4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α))) -
      (∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
        f α β * f γ δ * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun δ _ => ?_
    have hq := quat_contraction_identity (U α) (U β) (U γ) (U δ)
    have hfg : f γ δ = f δ γ := hf γ δ
    have hga : (qMul (qConj (U α)) (U γ)).re = gramMatrix k U γ α := gram_symm k U α γ
    have hgb : (qMul (qConj (U β)) (U δ)).re = gramMatrix k U β δ := rfl
    rw [← mul_add, ← mul_add, hq, hfg, hga, hgb]
    ring
  rw [hcombine]
  have hterm1 :
      (∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
        4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α))) =
      4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) := by
    dsimp only [matTrace, matMul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    have hswap1 :
        (∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
          4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α))) =
        ∑ δ : Fin k, ∑ β : Fin k, ∑ γ : Fin k,
          4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α)) := by
      calc
        ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
            4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α))
          = ∑ γ : Fin k, ∑ δ : Fin k, ∑ β : Fin k,
              4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α)) := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
        _ = ∑ δ : Fin k, ∑ γ : Fin k, ∑ β : Fin k,
              4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α)) :=
            Finset.sum_comm
        _ = ∑ δ : Fin k, ∑ β : Fin k, ∑ γ : Fin k,
              4 * (f α β * gramMatrix k U β δ * (f δ γ * gramMatrix k U γ α)) := by
            refine Finset.sum_congr rfl fun δ _ => Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
  have hterm2 :
      (∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
        f α β * f γ δ * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re) =
      (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
    let P : Quat R :=
      qSum fun α : Fin k => qSum fun β : Fin k => qScale (f α β) (qMul (qConj (U α)) (U β))
    have him : P.imI = 0 ∧ P.imJ = 0 ∧ P.imK = 0 := herm_im_zero k f U hf
    have hPre : P.re = matTrace k (matMul k f (gramMatrix k U)) := by
      dsimp only [P, qSum, qScale, matTrace, matMul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      congr 1
      exact gram_symm k U α β
    have hPP : (qMul P P).re = (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
      dsimp only [qMul]
      rw [him.1, him.2.1, him.2.2, hPre]
      ring
    rw [← hPP]
    dsimp only [P]
    rw [qMul_re_sum_expand]
    have hswap :
        (∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
          f α β * f γ δ * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re) =
        ∑ δ : Fin k, ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k,
          f δ γ * f α β * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re := by
      calc
        ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k, ∑ δ : Fin k,
            f α β * f γ δ * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re
          = ∑ α : Fin k, ∑ γ : Fin k, ∑ δ : Fin k, ∑ β : Fin k,
              f α β * f γ δ * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => Finset.sum_comm
        _ = ∑ α : Fin k, ∑ δ : Fin k, ∑ γ : Fin k, ∑ β : Fin k,
              f α β * f γ δ * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ δ : Fin k, ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k,
              f α β * f γ δ * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re :=
            Finset.sum_comm
        _ = ∑ δ : Fin k, ∑ α : Fin k, ∑ γ : Fin k, ∑ β : Fin k,
              f δ γ * f α β * (qMul (qMul (qConj (U δ)) (U γ)) (qMul (qConj (U α)) (U β))).re := by
            refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun α _ =>
              Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
            rw [hf δ γ, mul_comm (f α β)]
    rw [hswap]
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun α _ => ?_
    rw [qMul_re_sum_expand]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
    rw [qMul_re_scale_left, qMul_re_scale_right]
    ring
  rw [hterm1, hterm2]

private lemma matMul_assoc {R : Type*} [CommRing R] (k : ℕ)
    (A B C : Fin k → Fin k → R) :
    matMul k (matMul k A B) C = matMul k A (matMul k B C) := by
  funext α β
  dsimp only [matMul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma matMul_orth_left {R : Type*} [CommRing R] (k : ℕ)
    (O M : Fin k → Fin k → R)
    (hO : ∀ α β, matMul k (matTransp k O) O α β = if α = β then 1 else 0) :
    matMul k (matMul k (matTransp k O) O) M = M := by
  funext α β
  dsimp only [matMul]
  have h : ∀ γ, (∑ δ : Fin k, matTransp k O α δ * O δ γ) = if α = γ then 1 else 0 := hO α
  simp_rw [h]
  simp

private lemma matTrace_mul_comm {R : Type*} [CommRing R] (k : ℕ)
    (A B : Fin k → Fin k → R) :
    matTrace k (matMul k A B) = matTrace k (matMul k B A) := by
  dsimp only [matTrace, matMul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _

private lemma gramMatrix_quatVecAct {R : Type*} [CommRing R] (k : ℕ)
    (O : Fin k → Fin k → R) (U : Fin k → Quat R) (α β : Fin k) :
    gramMatrix k (quatVecAct k O U) α β =
      matMul k (matMul k O (gramMatrix k U)) (matTransp k O) α β := by
  dsimp only [gramMatrix, quatVecAct, matMul, matTransp]
  have hconj :
      qConj (qSum fun γ : Fin k => qScale (O α γ) (U γ)) =
      qSum fun γ : Fin k => qScale (O α γ) (qConj (U γ)) := by
    dsimp only [qConj, qSum, qScale]
    simp only [Finset.sum_neg_distrib, mul_neg]
  rw [hconj, qMul_re_sum_expand]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [qMul_re_scale_left, qMul_re_scale_right]
  ring

private lemma matMul_orth_cancel {R : Type*} [CommRing R] (k : ℕ)
    (O A B : Fin k → Fin k → R)
    (hO : ∀ α β, matMul k (matTransp k O) O α β = if α = β then 1 else 0) :
    matMul k (matMul k (matMul k O A) (matTransp k O))
      (matMul k (matMul k O B) (matTransp k O)) =
    matMul k (matMul k O (matMul k A B)) (matTransp k O) := by
  have hmid :
      matMul k (matTransp k O) (matMul k O (matMul k B (matTransp k O))) =
      matMul k B (matTransp k O) := by
    rw [← matMul_assoc, matMul_orth_left k O _ hO]
  simp only [matMul_assoc]
  rw [hmid]

private lemma matTrace_orth_conj {R : Type*} [CommRing R] (k : ℕ)
    (O M : Fin k → Fin k → R)
    (hO : ∀ α β, matMul k (matTransp k O) O α β = if α = β then 1 else 0) :
    matTrace k (matMul k (matMul k O M) (matTransp k O)) = matTrace k M := by
  rw [matTrace_mul_comm, ← matMul_assoc, matMul_orth_left k O M hO]

lemma adhm_energy_orthogonal_inv (R : Type) [CommRing R] (k : ℕ)
    (f O : Fin k → Fin k → R) (U : Fin k → Quat R)
    (hf : ∀ α β, f α β = f β α)
    (hO : ∀ α β, matMul k (matTransp k O) O α β = if α = β then 1 else 0) :
    adhmEnergyCore k (matMul k (matMul k O f) (matTransp k O)) (quatVecAct k O U) =
      adhmEnergyCore k f U := by
  have hf' : ∀ α β,
      matMul k (matMul k O f) (matTransp k O) α β =
      matMul k (matMul k O f) (matTransp k O) β α := by
    intro α β
    dsimp only [matMul, matTransp]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [hf δ γ]
    ring
  rw [adhm_energy_core_eq R k _ _ hf', adhm_energy_core_eq R k f U hf]
  have hG' : gramMatrix k (quatVecAct k O U) =
      matMul k (matMul k O (gramMatrix k U)) (matTransp k O) := by
    funext α β
    exact gramMatrix_quatVecAct k O U α β
  rw [hG']
  have hfG' :
      matMul k (matMul k (matMul k O f) (matTransp k O))
        (matMul k (matMul k O (gramMatrix k U)) (matTransp k O)) =
      matMul k (matMul k O (matMul k f (gramMatrix k U))) (matTransp k O) :=
    matMul_orth_cancel k O f (gramMatrix k U) hO
  rw [hfG']
  have hfG2' :
      matMul k (matMul k (matMul k O (matMul k f (gramMatrix k U))) (matTransp k O))
        (matMul k (matMul k O (matMul k f (gramMatrix k U))) (matTransp k O)) =
      matMul k (matMul k O (matMul k (matMul k f (gramMatrix k U))
        (matMul k f (gramMatrix k U)))) (matTransp k O) :=
    matMul_orth_cancel k O (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U)) hO
  rw [hfG2', matTrace_orth_conj k O _ hO, matTrace_orth_conj k O _ hO]

lemma bpst_k1_density (K : Type) [Field K] (b q : Quat K) (lam : K)
    (hr : qNormSq (qAdd q (qScale (-1) b)) ≠ 0)
    (_hd : lam * lam + qNormSq (qAdd q (qScale (-1) b)) ≠ 0) :
    let rSq := qNormSq (qAdd q (qScale (-1) b))
    let u : Quat K := qScale (lam * rSq⁻¹) (qAdd b (qScale (-1) q))
    let U : Fin 1 → Quat K := fun _ => u
    let f : Fin 1 → Fin 1 → K := fun _ _ => (lam * lam + rSq)⁻¹
    let sigSq : K := (1 + qNormSq u)⁻¹
    sigSq * sigSq * adhmEnergyCore 1 f U =
      3 * lam ^ 4 / (lam * lam + rSq) ^ 4 := by
  intro rSq u U f sigSq
  have hf : ∀ α β : Fin 1, f α β = f β α := fun _ _ => rfl
  rw [adhm_energy_core_eq K 1 f U hf]
  have hr_symm : qNormSq (qAdd b (qScale (-1) q)) = rSq := by
    dsimp only [rSq, qNormSq, qAdd, qScale]
    ring
  have hu_norm : qNormSq u = lam * lam * rSq⁻¹ := by
    have hscale : qNormSq u = (lam * rSq⁻¹) * (lam * rSq⁻¹) * qNormSq (qAdd b (qScale (-1) q)) := by
      dsimp only [u, qNormSq, qScale]
      ring
    rw [hscale, hr_symm]
    calc
      lam * rSq⁻¹ * (lam * rSq⁻¹) * rSq = lam * lam * rSq⁻¹ * (rSq⁻¹ * rSq) := by ring
      _ = lam * lam * rSq⁻¹ * 1 := by rw [inv_mul_cancel₀ hr]
      _ = lam * lam * rSq⁻¹ := mul_one _
  have hG0 : gramMatrix 1 U 0 0 = lam * lam * rSq⁻¹ := by
    have hgu : gramMatrix 1 U 0 0 = qNormSq u := by
      dsimp only [gramMatrix, U, qMul, qConj, qNormSq]
      ring
    rw [hgu, hu_norm]
  have htr1 : matTrace 1 (matMul 1 f (gramMatrix 1 U)) =
      (lam * lam + rSq)⁻¹ * (lam * lam * rSq⁻¹) := by
    simp only [matTrace, matMul, Fin.sum_univ_one, f, hG0]
  have htr2 :
      matTrace 1 (matMul 1 (matMul 1 f (gramMatrix 1 U)) (matMul 1 f (gramMatrix 1 U))) =
      ((lam * lam + rSq)⁻¹ * (lam * lam * rSq⁻¹)) ^ 2 := by
    simp only [matTrace, matMul, Fin.sum_univ_one, f, hG0]
    ring
  have hsig : sigSq = rSq * (lam * lam + rSq)⁻¹ := by
    dsimp only [sigSq]
    rw [hu_norm]
    have hsum : 1 + lam * lam * rSq⁻¹ = (lam * lam + rSq) * rSq⁻¹ := by
      calc
        1 + lam * lam * rSq⁻¹ = rSq * rSq⁻¹ + lam * lam * rSq⁻¹ := by rw [mul_inv_cancel₀ hr]
        _ = (lam * lam + rSq) * rSq⁻¹ := by ring
    rw [hsum, mul_inv, inv_inv, mul_comm]
  rw [htr1, htr2, hsig]
  have hcancel : rSq * rSq⁻¹ = 1 := mul_inv_cancel₀ hr
  rw [div_eq_mul_inv]
  have hpow : ((lam * lam + rSq) ^ 4)⁻¹ = ((lam * lam + rSq)⁻¹) ^ 4 := by
    rw [inv_pow]
  rw [hpow]
  have hcalc :
      rSq * (lam * lam + rSq)⁻¹ * (rSq * (lam * lam + rSq)⁻¹) *
        (4 * ((lam * lam + rSq)⁻¹ * (lam * lam * rSq⁻¹)) ^ 2 -
          ((lam * lam + rSq)⁻¹ * (lam * lam * rSq⁻¹)) ^ 2) =
      3 * lam ^ 4 * ((lam * lam + rSq)⁻¹) ^ 4 * (rSq * rSq⁻¹) * (rSq * rSq⁻¹) := by
    ring
  rw [hcalc, hcancel, mul_one, mul_one]

lemma k2_noncollinear_obstruction :
    let U2 : Fin 2 → Quat ℤ := fun α => if α.1 = 0 then ⟨1, 0, 0, 0⟩ else qI
    let f2 : Fin 2 → Fin 2 → ℤ := fun α β => if α = β then 1 else 0
    adhmEnergyCore 2 f2 U2 = 4 ∧
    3 * (matTrace 2 (matMul 2 f2 (gramMatrix 2 U2))) ^ 2 = 12 := by
  decide

end OMA.S_mo_486492

theorem OMA.solution : type_of% @OMA.S_mo_486492.main :=
  ⟨OMA.S_mo_486492.curv_re_zero,
   OMA.S_mo_486492.adhm_energy_core_eq,
   OMA.S_mo_486492.adhm_energy_orthogonal_inv,
   OMA.S_mo_486492.bpst_k1_density,
   OMA.S_mo_486492.k2_noncollinear_obstruction⟩
