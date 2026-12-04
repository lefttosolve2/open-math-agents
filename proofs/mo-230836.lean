import OMAStatements.S_mo_230836
import Mathlib.Tactic

namespace D8Gauge
open scoped BigOperators

lemma derive_mul {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A*B).map D=A.map D*B+A*B.map D := by
  ext i j
  change D (∑ k,A i k*B k j)=(∑ k,D (A i k)*B k j)+(∑ k,A i k*D (B k j))
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [D.leibniz]
  simp only [smul_eq_mul]
  ring

lemma derive_one {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map D=0 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

lemma whole : ∀ (R : Type) [CommRing R] (D : Derivation ℤ R R) (n : ℕ)
    (x : Matrix (Fin n) (Fin n) R),OMA.S_mo_230836.act D 1 x=x ∧
      ∀ g h : GL (Fin n) R,OMA.S_mo_230836.act D (g*h) x=OMA.S_mo_230836.act D g (OMA.S_mo_230836.act D h x) := by
  intro R _ D n x
  constructor
  · simp [OMA.S_mo_230836.act,derive_one]
  · intro g h
    have hc (M : Matrix (Fin n) (Fin n) R) :
        M*(h : Matrix (Fin n) (Fin n) R)*((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)=M := by
      rw [Matrix.mul_assoc,h.mul_inv,mul_one]
    simp only [OMA.S_mo_230836.act,mul_inv_rev,Units.val_mul]
    rw [derive_mul D]
    simp only [add_mul,mul_add,← Matrix.mul_assoc,hc]
    abel

end D8Gauge

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := D8Gauge.whole
