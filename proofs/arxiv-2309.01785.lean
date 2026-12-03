import OMAStatements.S_arxiv_2309_01785

namespace OMA.X_arxiv_2309_01785

lemma central {K R : Type*} [CommRing K] [Ring R] [Algebra K R]
    (A B : R) (p q c d : K)
    (ha : A*A+p • A = -(c • (1:R))) (hb : B*B+q • B = -(d • (1:R))) :
    Commute A (A*B+(B+q • 1)*(A+p • 1)) ∧ Commute B (A*B+(B+q • 1)*(A+p • 1)) := by
  let Z := A*B+(B+q • 1)*(A+p • 1)
  have scal (r : K) (x : R) : Commute (r • (1:R)) x := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes r x
  constructor
  · change A*Z = Z*A
    apply sub_eq_zero.mp
    calc
      A*Z-Z*A = (A*A+p • A)*B-B*(A*A+p • A) := by
        simp only [Z,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,mul_assoc,smul_add,smul_smul]
        abel
      _ = 0 := by rw [ha]; exact sub_eq_zero.mpr (scal c B).neg_left.eq
  · change B*Z = Z*B
    apply sub_eq_zero.mp
    calc
      B*Z-Z*B = (B*B+q • B)*A-A*(B*B+q • B) := by
        simp only [Z,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,mul_assoc,smul_add,smul_smul]
        abel
      _ = 0 := by rw [hb]; exact sub_eq_zero.mpr (scal d A).neg_left.eq

end OMA.X_arxiv_2309_01785

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  let R := Module.End K V
  let A : R := a
  let B : R := b
  let Ai : R := ↑a⁻¹
  let Bi : R := ↑b⁻¹
  have ha0 : A*A + p • A = -(c • (1 : R)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [A, pow_two] using ha
  have hb0 : B*B + q • B = -(d • (1 : R)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa [B, pow_two] using hb
  have hai : A * Ai = 1 := Units.mul_inv a
  have hbi : B * Bi = 1 := Units.mul_inv b
  have heA : c • Ai = -(A + p • (1 : R)) := by
    have h := congrArg (· * Ai) ha0
    simp only [add_mul, smul_mul_assoc, neg_mul, one_mul, mul_assoc, hai, mul_one] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have heB : d • Bi = -(B + q • (1 : R)) := by
    have h := congrArg (· * Bi) hb0
    simp only [add_mul, smul_mul_assoc, neg_mul, one_mul, mul_assoc, hbi, mul_one] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  let Z : R := A*B + (B + q • (1 : R))*(A + p • (1 : R))
  have hZ : (↑(a*b) : R) + (c*d) • (↑(a*b)⁻¹ : R) = Z := by
    change A*B + (c*d) • (↑(a*b)⁻¹ : R) = Z
    rw [_root_.mul_inv_rev, Units.val_mul]
    change A*B + (c*d) • (Bi * Ai) = Z
    have e : (d • Bi) * (c • Ai) = (c*d) • (Bi * Ai) := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, mul_comm d c]
    rw [← e, heB, heA]
    exact congrArg (fun x : R => A*B+x) (neg_mul_neg (B+q • 1) (A+p • 1))
  change Commute A ((↑(a*b) : R) + (c*d) • (↑(a*b)⁻¹ : R)) ∧
    Commute B ((↑(a*b) : R) + (c*d) • (↑(a*b)⁻¹ : R))
  rw [hZ]
  exact OMA.X_arxiv_2309_01785.central A B p q c d ha0 hb0
