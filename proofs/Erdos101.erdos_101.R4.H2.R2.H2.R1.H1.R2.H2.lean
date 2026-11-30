import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2

/-!
# Affine Bézout for an irreducible equation and an equation of smaller degree

The finite common-zero bound below is the frozen unit12 proof, included in
this file. Its finite degree-space and interpolation argument follows Larry
Guth, The Polynomial Method, MIT 18.S997, Lecture 13, §§1–1.1. Nonzero
polynomials of smaller total degree cannot be divisible by the irreducible
equation, which gives the native R4 cardinality bound.
-/

namespace Erdos101AffineBezout

open EuclideanGeometry MvPolynomial
open scoped BigOperators

private noncomputable def planeDegreeIndices (D : ℕ) :
    {a : Fin 2 →₀ ℕ // a.sum (fun _ n ↦ n) ≤ D} ≃
      Σ i : Fin (D + 1), Fin (D + 1 - (i : ℕ)) where
  toFun a :=
    have ha : a.val 0 + a.val 1 ≤ D := by
      have h := a.property
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
      exact h
    ⟨⟨a.val 0, by omega⟩, ⟨a.val 1, by dsimp; omega⟩⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm ![p.1.val, p.2.val], by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    change p.1.val + p.2.val ≤ D
    have := p.1.isLt
    have := p.2.isLt
    omega⟩
  left_inv a := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv p := by cases p; rfl

theorem twice_finrank_plane_degree (D : ℕ) :
    2 * Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ D) =
      (D + 1) * (D + 2) := by
  classical
  have dim : Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ D) =
      ∑ i ∈ Finset.range (D + 1), (D + 1 - i) := calc
    _ = Nat.card {a : Fin 2 →₀ ℕ // a.sum (fun _ n ↦ n) ≤ D} :=
      Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℝ _)
    _ = Nat.card (Σ i : Fin (D + 1), Fin (D + 1 - (i : ℕ))) := Nat.card_congr (planeDegreeIndices D)
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ D + 1 - i) (D + 1)
  have reflect : (∑ i ∈ Finset.range (D + 1), (D + 1 - i)) =
      ∑ i ∈ Finset.range (D + 2), i := calc
    _ = ∑ i ∈ Finset.range (D + 2), (D + 1 - i) := by
      rw [Finset.sum_range_succ (fun i ↦ D + 1 - i) (D + 1), Nat.sub_self, add_zero]
    _ = _ := Finset.sum_range_reflect (fun i ↦ i) (D + 2)
  rw [dim, reflect, Nat.mul_comm 2 _, Finset.sum_range_id_mul_two]
  exact Nat.mul_comm (D + 2) (D + 1)

noncomputable def evalOn (T : Finset (EuclideanSpace ℝ (Fin 2))) (D : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ D →ₗ[ℝ] ((p : T) → ℝ) :=
  LinearMap.pi fun p =>
    (MvPolynomial.aeval (fun i => (p : EuclideanSpace ℝ (Fin 2)) i)).toLinearMap.comp
      (MvPolynomial.restrictTotalDegree (Fin 2) ℝ D).subtype

@[simp] lemma evalOn_apply (T : Finset (EuclideanSpace ℝ (Fin 2))) (D : ℕ)
    (f : MvPolynomial.restrictTotalDegree (Fin 2) ℝ D) (p : T) :
    evalOn T D f p = MvPolynomial.eval (fun i => (p : EuclideanSpace ℝ (Fin 2)) i)
      (f : MvPolynomial (Fin 2) ℝ) := rfl

lemma evalOn_surjective (T : Finset (EuclideanSpace ℝ (Fin 2))) (D : ℕ) (h : T.card ≤ D) :
    Function.Surjective (evalOn T D) := by
  classical
  intro values
  let coordinates (p : T) (i : Fin 2) : ℝ := (p : EuclideanSpace ℝ (Fin 2)) i
  have existsCoordinate (p q : T) :
      ∃ i : Fin 2, p = q ∨ coordinates p i ≠ coordinates q i := by
    by_cases hpq : p = q
    · exact ⟨0, Or.inl hpq⟩
    · have hfun : coordinates p ≠ coordinates q := fun heq =>
        hpq (Subtype.ext (PiLp.ext (congrFun heq)))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hfun
      exact ⟨i, Or.inr hi⟩
  choose separatingIndex hindex using existsCoordinate
  have hseparatingIndex (p q : T) (hpq : p ≠ q) :
      coordinates p (separatingIndex p q) ≠ coordinates q (separatingIndex p q) :=
    (hindex p q).resolve_left hpq
  let factor (p q : T) : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C ((coordinates p (separatingIndex p q) -
      coordinates q (separatingIndex p q))⁻¹) *
      (MvPolynomial.X (separatingIndex p q) - MvPolynomial.C (coordinates q (separatingIndex p q)))
  let others (p : T) : Finset T := Finset.univ.erase p
  let basis (p : T) : MvPolynomial (Fin 2) ℝ := ∏ q ∈ others p, factor p q
  have factor_degree (p q : T) : (factor p q).totalDegree ≤ 1 := by
    simp only [factor, ← MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_sub_C_le _ _).trans_eq (MvPolynomial.totalDegree_X _))
  have basis_degree (p : T) : (basis p).totalDegree ≤ D := by
    calc
      _ ≤ ∑ q ∈ others p, (factor p q).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _ ∈ others p, (1 : ℕ) := Finset.sum_le_sum fun q _ => factor_degree p q
      _ = (others p).card := by simp
      _ ≤ (Finset.univ : Finset T).card := Finset.card_erase_le
      _ = T.card := by rw [Finset.card_univ, Fintype.card_coe]
      _ ≤ D := h
  have factor_eval (p q r : T) : MvPolynomial.eval (coordinates r) (factor p q) =
      (coordinates p (separatingIndex p q) - coordinates q (separatingIndex p q))⁻¹ *
      (coordinates r (separatingIndex p q) - coordinates q (separatingIndex p q)) := by
    simp only [factor, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have basis_eval_same (p : T) : MvPolynomial.eval (coordinates p) (basis p) = 1 := by
    simp only [basis, MvPolynomial.eval_prod]
    apply Finset.prod_eq_one
    intro q hq
    rw [factor_eval]
    have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (hseparatingIndex p q hpq))
  have basis_eval_ne (p q : T) (hpq : p ≠ q) :
      MvPolynomial.eval (coordinates q) (basis p) = 0 := by
    simp only [basis, MvPolynomial.eval_prod]
    apply Finset.prod_eq_zero (i := q) (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩)
    rw [factor_eval, sub_self, mul_zero]
  let f : MvPolynomial (Fin 2) ℝ := ∑ p : T, MvPolynomial.C (values p) * basis p
  have hf : f.totalDegree ≤ D := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro p _
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (basis_degree p)
  refine ⟨⟨f, (MvPolynomial.mem_restrictTotalDegree (Fin 2) D f).mpr hf⟩, ?_⟩
  funext q
  change MvPolynomial.eval (coordinates q) f = values q
  simp only [f, MvPolynomial.eval_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
  · rw [basis_eval_same, mul_one]
  · intro p _ hpq
    rw [basis_eval_ne p q hpq, mul_zero]

private abbrev R := MvPolynomial (Fin 2) ℝ
private noncomputable abbrev V (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d

private noncomputable def mulTo (P : R) (a b : ℕ) (h : P.totalDegree + a ≤ b) :
    V a →ₗ[ℝ] V b :=
  ((LinearMap.mulLeft ℝ P).comp (V a).subtype).codRestrict (V b) fun f => by
    change P * (f : R) ∈ restrictTotalDegree (Fin 2) ℝ b
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_mul _ _).trans <|
      (Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp f.property) _).trans h

private lemma syzygy {Q P a b : R} (hQ : Prime Q) (hn : ¬ Q ∣ P)
    (h : Q * a + P * b = 0) : ∃ r, a = -P * r ∧ b = Q * r := by
  have hPdvd : Q ∣ P * b := ⟨-a, by simpa only [mul_neg] using eq_neg_of_add_eq_zero_right h⟩
  obtain ⟨r, hr⟩ := (hQ.dvd_mul.mp hPdvd).resolve_left hn
  refine ⟨r, ?_, hr⟩
  have hz : Q * (a + P * r) = 0 := by
    calc
      Q * (a + P * r) = Q * a + P * (Q * r) := by ring
      _ = 0 := by rwa [← hr]
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hQ.ne_zero)

private noncomputable def sumOfMultiples (Q P : R) (D : ℕ)
    (hD : Q.totalDegree + P.totalDegree ≤ D) :
    V (D - Q.totalDegree) × V (D - P.totalDegree) →ₗ[ℝ] V D :=
  (mulTo Q _ _ (by omega)).coprod (mulTo P _ _ (by omega))

private lemma sumOfMultiples_apply (Q P : R) (D : ℕ)
    (hD : Q.totalDegree + P.totalDegree ≤ D)
    (f : V (D - Q.totalDegree) × V (D - P.totalDegree)) :
    (sumOfMultiples Q P D hD f : R) = Q * (f.1 : R) + P * (f.2 : R) :=
  rfl

private lemma ker_finrank_le (Q P : R) (hQ : Prime Q) (hnot : ¬ Q ∣ P)
    (D : ℕ) (hD : Q.totalDegree + P.totalDegree ≤ D) :
    Module.finrank ℝ (sumOfMultiples Q P D hD).ker ≤
      Module.finrank ℝ (V (D - Q.totalDegree - P.totalDegree)) := by
  let multiples := sumOfMultiples Q P D hD
  let givePair : V (D - Q.totalDegree - P.totalDegree) →ₗ[ℝ]
      V (D - Q.totalDegree) × V (D - P.totalDegree) :=
    (mulTo (-P) _ _ (by rw [totalDegree_neg]; omega)).prod (mulTo Q _ _ (by omega))
  let toKernel := givePair.codRestrict multiples.ker fun v => by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change Q * (-P * (v : R)) + P * (Q * (v : R)) = 0
    ring
  have onto : Function.Surjective toKernel := by
    intro f
    have hzero := LinearMap.mem_ker.mp f.property
    have hrel : Q * (f.val.1 : R) + P * (f.val.2 : R) = 0 :=
      congrArg (fun w : V D => (w : R)) hzero
    obtain ⟨g, hleft, hright⟩ := syzygy hQ hnot hrel
    have hg : g.totalDegree ≤ D - Q.totalDegree - P.totalDegree := by
      by_cases hz : g = 0
      · simp [hz]
      · have hright_deg := (mem_restrictTotalDegree _ _ _).mp f.val.2.property
        rw [hright, totalDegree_mul_of_isDomain hQ.ne_zero hz] at hright_deg
        omega
    let v : V (D - Q.totalDegree - P.totalDegree) :=
      ⟨g, (mem_restrictTotalDegree _ _ _).mpr hg⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact hleft.symm
    · apply Subtype.ext
      exact hright.symm
  exact LinearMap.finrank_le_finrank_of_surjective onto

private lemma rank_bound {D m n c vD v₁ v₂ v₀ : ℕ} (hd : m + n ≤ D)
    (hD : 2 * vD = (D + 1) * (D + 2))
    (h₁ : 2 * v₁ = (D - m + 1) * (D - m + 2))
    (h₂ : 2 * v₂ = (D - n + 1) * (D - n + 2))
    (h₀ : 2 * v₀ = (D - m - n + 1) * (D - m - n + 2))
    (hle : c + v₁ + v₂ ≤ vD + v₀) : c ≤ m * n := by
  have hm : m ≤ D := by omega
  have hn : n ≤ D := by omega
  have hnm : n ≤ D - m := by omega
  zify [hm, hn, hnm] at hD h₁ h₂ h₀ hle ⊢
  nlinarith only [hD, h₁, h₂, h₀, hle]

/-- The common zeros of a prime polynomial and a polynomial it does not
divide are bounded by the product of their total degrees. -/
theorem card_common_zeros_le (Q P : R) (T : Finset ℝ²)
    (hQ : Prime Q) (hnot : ¬ Q ∣ P)
    (hzero : ∀ p ∈ T, eval (fun i => p i) Q = 0 ∧ eval (fun i => p i) P = 0) :
    T.card ≤ Q.totalDegree * P.totalDegree := by
  classical
  let D := Q.totalDegree + P.totalDegree + T.card
  have hD : Q.totalDegree + P.totalDegree ≤ D := by dsimp [D]; omega
  have hTD : T.card ≤ D := by dsimp [D]; omega
  let evaluate := evalOn T D
  let multiples := sumOfMultiples Q P D hD
  have hrange : multiples.range ≤ evaluate.ker := by
    rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext p
    change evalOn T D (multiples v) p = 0
    rw [evalOn_apply, sumOfMultiples_apply, map_add, map_mul, map_mul]
    simp only [(hzero p p.property).1, (hzero p p.property).2, zero_mul, add_zero]
  have hker_le := ker_finrank_le Q P hQ hnot D hD
  change Module.finrank ℝ multiples.ker ≤
    Module.finrank ℝ (V (D - Q.totalDegree - P.totalDegree)) at hker_le
  have hrange_le := Submodule.finrank_mono hrange
  have hsum_dim := multiples.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hsum_dim
  have heval_dim := evaluate.finrank_range_add_finrank_ker
  have heval_top : evaluate.range = ⊤ :=
    LinearMap.range_eq_top.mpr (evalOn_surjective T D hTD)
  rw [heval_top, finrank_top, Module.finrank_pi, Fintype.card_coe] at heval_dim
  change T.card + Module.finrank ℝ evaluate.ker = Module.finrank ℝ (V D) at heval_dim
  have hdim : T.card + Module.finrank ℝ (V (D - Q.totalDegree)) +
      Module.finrank ℝ (V (D - P.totalDegree)) ≤
      Module.finrank ℝ (V D) + Module.finrank ℝ (V (D - Q.totalDegree - P.totalDegree)) := by
    rw [add_assoc, ← hsum_dim, ← add_assoc, ← heval_dim]
    exact Nat.add_le_add (Nat.add_le_add_left hrange_le _) hker_le
  exact rank_bound hD (twice_finrank_plane_degree D)
    (twice_finrank_plane_degree (D - Q.totalDegree))
    (twice_finrank_plane_degree (D - P.totalDegree))
    (twice_finrank_plane_degree (D - Q.totalDegree - P.totalDegree)) hdim

end Erdos101AffineBezout

open EuclideanGeometry MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2.H2 := by
  intro F G hF hG hlow T hFzero hGzero
  have hnot : ¬ F ∣ G := fun h => (not_le_of_gt hlow)
    (totalDegree_le_of_dvd_of_isDomain h hG)
  exact Erdos101AffineBezout.card_common_zeros_le F G T hF.prime hnot
    (fun p hp => ⟨hFzero p hp, hGzero p hp⟩)
