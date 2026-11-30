import OMAStatements.S_mo_63828

open Polynomial Finset OMA.S_mo_63828
open scoped Polynomial
namespace MO63828
variable {F : Type} [Field F] [Fintype F]

noncomputable def diag (n : ℕ) : P F n →+* F[X] :=
  MvPolynomial.eval₂Hom C (fun ij => if ij.1 = ij.2 then X else 0)

lemma diag_d {n} (A : Matrix (Fin n) (Fin n) F) : diag n (d A) = A.charpoly := by
  rw [d, RingHom.map_det, Matrix.charpoly]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j; simp [Matrix.map_apply, diag, Matrix.charmatrix_apply_eq]
  · simp [Matrix.map_apply, diag, h, Matrix.charmatrix_apply_ne]

end MO63828
open MO63828

theorem OMA.solution : type_of% @OMA.S_mo_63828.main := by
  classical
  intro t
  refine ⟨6*t*t + 3, ?_⟩
  intro F _ _ hq A B _ hmem
  let q := Fintype.card F
  change 6*t*t+3 < q at hq
  let G : F[X] := X^(q-1) - X
  let m := AdjoinRoot.mk G
  let x := AdjoinRoot.root G
  have hq1 : q-1+1=q := by omega
  have hq2 : 1 < q-1 := by omega
  have hx : x^(q-1)=x := by
    have h : m G = 0 := AdjoinRoot.mk_self
    change m ((X:F[X])^(q-1)-X)=0 at h
    simpa [map_sub, map_pow, m, x, sub_eq_zero] using h
  have hx2 : x^q=x^2 := by calc
    x^q = x^(q-1+1) := by rw [hq1]
    _ = x^2 := by rw [pow_succ, hx, pow_two]
  let φ := m.comp (diag (F:=F) (2*t))
  have hle : I F (2*t) ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change φ _ = 0
    by_cases h : i=j
    · simpa [φ, MO63828.diag, h, m, x, q] using (sub_eq_zero.mpr hx)
    · have hh : Fintype.card F - 1 ≠ 0 := by change q-1 ≠ 0; omega
      simp [φ, MO63828.diag, h, zero_pow hh]
  have hz := hle hmem
  change φ _ = 0 at hz
  let a := fun i => (A i).charpoly
  let b := fun i => (B i).charpoly
  change m (diag (2*t) _) = 0 at hz
  simp only [map_mul, map_prod, map_sub, map_pow, map_one, diag_d] at hz
  change (∏ i, m (a i)) * (∏ i, (m (b i) ^ (q-1) - 1)) = 0 at hz
  let c := fun i => (b i).comp (X^2) - b i
  have hc (i) : m (c i) = (m (b i)^(q-1)-1)*m (b i) := by
    have he : m ((b i).comp (X^2)) = m (b i)^q := by
      rw [← map_pow, ← FiniteField.expand_card, expand_eq_comp_X_pow]
      simp only [m, ← AdjoinRoot.aeval_eq, aeval_comp, map_pow, aeval_X]
      rw [show (AdjoinRoot.root G)^q=(AdjoinRoot.root G)^2 from hx2]
    dsimp [c]
    rw [map_sub, he, sub_mul, one_mul, ← pow_succ, hq1]
  let T := (∏ i, a i) * (∏ i, c i)
  have hT : m T = 0 := by
    simp only [T, map_mul, map_prod, hc, prod_mul_distrib, ← mul_assoc, hz, zero_mul]
  have ha (i) : (a i).natDegree = 2*t := by simp [a]
  have hb (i) : (b i).natDegree = 2*t := by simp [b]
  have hdeg (i : Fin t) : (c i).natDegree = 2*t*2 := by
    have ht := i.isLt
    dsimp only [c]
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_comp, hb, natDegree_X_pow]
    rw [natDegree_comp, hb, natDegree_X_pow]; omega
  have hc0 (i : Fin t) : c i ≠ 0 := by
    intro h
    have u := hdeg i
    rw [h, natDegree_zero] at u
    have := i.isLt; omega
  have ha0 (i : Fin t) : a i ≠ 0 := (A i).charpoly_monic.ne_zero
  have hT0 : T ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ha0 i) (prod_ne_zero_iff.mpr fun i _ => hc0 i)
  have hTG := natDegree_le_of_dvd ((AdjoinRoot.mk_eq_zero.mp hT)) hT0
  have hG : G.natDegree = q-1 := by
    dsimp [G]; rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]; simpa using hq2
  rw [hG] at hTG
  have hD : T.natDegree ≤ 6*t*t := by
    calc T.natDegree ≤ (∏ i, a i).natDegree + (∏ i, c i).natDegree := natDegree_mul_le
         _ ≤ (∑ i, (a i).natDegree) + ∑ i, (c i).natDegree := Nat.add_le_add (natDegree_prod_le univ a) (natDegree_prod_le univ c)
         _ = 6*t*t := by simp [ha, hdeg]; ring
  omega
