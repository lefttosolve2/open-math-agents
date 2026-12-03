import OMAStatements.S_arxiv_2309_01785

/-!
Proof of the full quadratic-automorphism commutation identity.
Source: Clément de Seguins Pazzis, Products of involutions in symplectic
 groups over general fields (I), Lemma 7.3, arXiv:2309.01785v1;
 Linear Algebra and its Applications (2024), pp.441–477,
 DOI 10.1016/j.laa.2024.04.022 (refereed journal).
Uses: #139352, canonical statement by @unbowedgod. No external proof code.

The inverse relations turn the expression into AB+BA+pB+qA+pq1.
Its two commutators cancel by the quadratic relations. This proves the
exact root lemma; it makes no claim about the symplectic optimality
question from the abstract. No nontriviality, dimension or characteristic
restriction is used. The given nonzero-constant hypothesis is redundant
for units, not a reason the target is vacuous.
-/

namespace OMA.Quadratic230901785

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

lemma inverse_relation (a : Rˣ) (p c : K)
    (h : (a : R)^2 + p • (a : R) + c • 1 = 0) :
    c • (↑a⁻¹ : R) = -((a : R) + p • 1) := by
  have h' := congrArg (fun x : R => x * (↑a⁻¹ : R)) h
  simp only [pow_two, add_mul, smul_mul_assoc, mul_assoc, Units.mul_inv,
    mul_one, one_mul, zero_mul] at h'
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using h'

lemma commute_symmetric (A B : R) (p q c : K)
    (h : A^2 + p • A + c • 1 = 0) :
    Commute A (A*B+B*A+p • B+q • A+(p*q) • (1:R)) := by
  have hr := congrArg (fun x : R => x * B) h
  have hl := congrArg (fun x : R => B * x) h
  simp only [pow_two, add_mul, smul_mul_assoc, one_mul, zero_mul] at hr
  simp only [pow_two, mul_add, mul_smul_comm, mul_one, mul_zero] at hl
  change A * _ = _ * A
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul,
    mul_one, mul_assoc] at hr hl ⊢
  linear_combination (norm := module) hr - hl

lemma full_identity (a b : Rˣ) (p q c d : K)
    (ha : (a : R)^2 + p • (a : R) + c • 1 = 0)
    (hb : (b : R)^2 + q • (b : R) + d • 1 = 0) :
    let z := (↑(a*b) : R) + (c*d) • (↑(a*b)⁻¹ : R)
    Commute (a : R) z ∧ Commute (b : R) z := by
  dsimp only
  have hi : (c*d) • (↑(a*b)⁻¹ : R) =
      ((b:R)+q • 1)*((a:R)+p • 1) := by
    calc
      (c*d) • (↑(a*b)⁻¹ : R) =
          (d • (↑b⁻¹ : R)) * (c • (↑a⁻¹ : R)) := by
        simp only [mul_inv_rev, Units.val_mul, smul_mul_assoc,
          mul_smul_comm, smul_smul, mul_comm c d]
      _ = ((b:R)+q • 1)*((a:R)+p • 1) := by
        rw [inverse_relation a p c ha, inverse_relation b q d hb, neg_mul_neg]
  have hz : (↑(a*b) : R) + (c*d) • (↑(a*b)⁻¹ : R) =
      (a:R)*(b:R)+(b:R)*(a:R)+p • (b:R)+q • (a:R)+(p*q) • (1:R) := by
    rw [hi, Units.val_mul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_smul]
    module
  rw [hz]
  constructor
  · exact commute_symmetric (a:R) (b:R) p q c ha
  · convert commute_symmetric (b:R) (a:R) q p d hb using 1 <;> module

end OMA.Quadratic230901785

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  exact OMA.Quadratic230901785.full_identity a b p q c d ha hb

