import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R2
/-! Hyperplane concentration for singular ordered samples. -/

open scoped Matrix
open Matrix
namespace SingularRows

variable {ι W : Type} [DecidableEq ι] [Fintype ι] (v : W → ι → ℝ)

def erased (i : ι) (y : {j : ι // j ≠ i} → W) : Matrix ι ι ℝ :=
  Matrix.of fun j => if h : j = i then 0 else v (y ⟨j,h⟩)

lemma erased_singular (i : ι) (y : {j : ι // j ≠ i} → W) :
    (erased v i y).det = 0 :=
  det_eq_zero_of_row_eq_zero i (by simp [erased])

noncomputable def normal (i : ι) (y : {j : ι // j ≠ i} → W) : ι → ℝ :=
  (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose

lemma pivot (x : ι → W) (h : (Matrix.of fun i j => v (x i) j).det = 0) :
    ∃ i, dotProduct (v (x i)) (normal v i fun j => x j.val) = 0 := by
  let A := Matrix.of fun i j => v (x i) j
  obtain ⟨c, hc, hleft⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hz
    exact hc (funext hz)
  let y : {j : ι // j ≠ i} → W := fun j => x j.val
  let a := normal v i y
  have hz : erased v i y *ᵥ a = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose_spec.2
  have hoff (j : ι) (hj : j ≠ i) : (A *ᵥ a) j = 0 := by
    simpa [Matrix.mulVec, erased, hj, A, y] using congrFun hz j
  have hsum : ∑ j, c j * (A *ᵥ a) j = 0 := by
    change c ⬝ᵥ (A *ᵥ a) = 0
    rw [dotProduct_mulVec, show c ᵥ* A = 0 from hleft, zero_dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hoff j hj]) (by simp)] at hsum
  exact ⟨i,(mul_eq_zero.mp hsum).resolve_left hi⟩
end SingularRows

namespace SingularRows
open scoped Matrix
open Matrix Finset
variable {ι W : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι] [Fintype W]
variable (v : W → ι → ℝ)
open scoped Classical in
lemma packing (δ : ℝ) (hδ : 0 < δ)
    (mass : δ * (Fintype.card W : ℝ) ^ Fintype.card ι ≤
        ((univ.filter (fun x : ι → W => (Matrix.of fun i j => v (x i) j).det = 0)).card : ℝ)) :
    ∃ a : ι → ℝ, a ≠ 0 ∧
      δ / Fintype.card ι * Fintype.card W ≤
       ((univ.filter fun p => dotProduct (v p) a = 0).card : ℝ) := by
  classical
  let n := Fintype.card ι
  let m := Fintype.card W
  let T := δ / n * m
  let E (i : ι) := univ.filter fun x : ι → W =>
    dotProduct (v (x i)) (normal v i fun j => x j.val) = 0
  by_contra! hn
  by_cases hm : m = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have ha : (fun _ : ι => (1:ℝ)) ≠ 0 := fun h => by simpa using congrFun h i
    have hh := hn _ ha
    change Fintype.card W = 0 at hm
    simp [hm] at hh
    exact (Nat.cast_nonneg _).not_gt hh
  have hmain : (univ.filter (fun x : ι → W => (Matrix.of fun i j => v (x i) j).det = 0)) ⊆ univ.biUnion E := by
    intro x hx
    obtain ⟨i, hi⟩ := pivot v x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hcard := (card_le_card hmain).trans (card_biUnion_le)
  have each (i : ι) : ((E i).card : ℝ) < m ^ (n-1) * T := by
    let r (x : ι → W) (j : {j : ι // j ≠ i}) := x j.val
    let F (y : {j : ι // j ≠ i} → W) := univ.filter fun p => dotProduct (v p) (normal v i y) = 0
    have hf (y : {j : ι // j ≠ i} → W) :
        (((E i).filter fun x => r x = y).card : ℝ) < T := by
      have hle : ((E i).filter fun x => r x = y).card ≤ (F y).card := by
        apply card_le_card_of_injOn (fun x => x i)
        · intro x hx
          obtain ⟨hx, hy⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_univ _, hy ▸ (mem_filter.mp hx).2⟩
        · intro x hx z hz h
          apply (Equiv.funSplitAt i W).injective
          exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
      exact (Nat.cast_le.mpr hle).trans_lt (hn _ (Matrix.exists_mulVec_eq_zero_iff.mpr (erased_singular v i y)).choose_spec.1)
    have hcount := card_eq_sum_card_fiberwise (s := E i) (t := univ) (f := r) (fun _ _ => mem_univ _)
    have : Nonempty W := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hm)
    rw [hcount, Nat.cast_sum]
    calc
      _ < ∑ _y : {j : ι // j ≠ i} → W, T :=
        sum_lt_sum_of_nonempty univ_nonempty fun y _ => hf y
      _ = _ := by simp [m,n,Fintype.card_subtype_compl]
  have H : δ * (m : ℝ)^n < ∑ _i : ι, (m:ℝ)^(n-1)*T :=
    (mass.trans (show _ ≤ ∑ i, ((E i).card : ℝ) by exact_mod_cast hcard)).trans_lt
      (by simpa using sum_lt_sum_of_nonempty univ_nonempty (fun i _ => each i))
  have hnpos : 0 < n := Fintype.card_pos
  have hnreal : (n:ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  have hexp : (m:ℝ) ^ n = (m:ℝ)^(n-1)*m := by
    conv_lhs => rw [show n = (n-1)+1 by omega, pow_succ]
  rw [hexp] at H
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  change δ * ((m:ℝ)^(n-1)*m) < (n:ℝ)*((m:ℝ)^(n-1)*(δ/n*m)) at H
  have heq : (n:ℝ)*((m:ℝ)^(n-1)*(δ/n*m)) = δ * ((m:ℝ)^(n-1)*m) := by
    field_simp
  rw [heq] at H
  exact (lt_irrefl _ H)
end SingularRows


namespace IndexedInterpolation
open EuclideanGeometry MvPolynomial
open scoped Classical
-- Uses @proxical, #69165, polynomial_of_coefficients.
lemma polynomial_of_coefficients {d : ℕ} (a : Fin (d + 1) × Fin (d + 1) → ℝ)
    (ha : a ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * d ∧
      ∀ p : ℝ², eval (fun i => p i) F =
        ∑ j, a j * (p 0 ^ (j.1 : ℕ) * p 1 ^ (j.2 : ℕ)) := by
  let e (j : Fin (d + 1) × Fin (d + 1)) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 (j.1 : ℕ) + Finsupp.single 1 (j.2 : ℕ)
  have he : Function.Injective e := by
    intro i j hij
    apply Prod.ext
    · apply Fin.ext
      simpa [e, Finsupp.add_apply, Finsupp.single_apply] using
        congrArg (fun f : Fin 2 →₀ ℕ => f 0) hij
    · apply Fin.ext
      simpa [e, Finsupp.add_apply, Finsupp.single_apply] using
        congrArg (fun f : Fin 2 →₀ ℕ => f 1) hij
  let F : MvPolynomial (Fin 2) ℝ := ∑ j, monomial (e j) (a j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF
    apply ha
    ext j
    have hj := congrArg (coeff (e j)) hF
    simpa [F, coeff_sum, coeff_monomial, he.eq_iff, Finset.sum_ite_eq'] using hj
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro j _
    refine (totalDegree_monomial_le _ _).trans ?_
    change (e j).sum (fun _ n => n) ≤ 2 * d
    dsimp only [e]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    have hj₀ := j.1.isLt
    have hj₁ := j.2.isLt
    omega
  · intro p
    simp only [F, map_sum, eval_monomial, e]
    congr 1
    ext j
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)]
    simp [Finsupp.prod_single_index]

end IndexedInterpolation

open EuclideanGeometry MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R2.H2 := by
  classical
  intro d ρ hρ I A f _ _ mass
  let J := Fin (d+1) × Fin (d+1)
  let v (p : ↥A) (j : J) := f p.val 0 ^ j.1.val * f p.val 1 ^ j.2.val
  have hj : Fintype.card J = (d+1)^2 := by simp [J,pow_two]
  obtain ⟨a,ha,h⟩ := SingularRows.packing v ρ hρ (by
    rw [hj,Fintype.card_coe]
    apply mass.trans_eq
    congr 2)
  obtain ⟨G,hG,hd,he⟩ := IndexedInterpolation.polynomial_of_coefficients a ha
  refine ⟨G,hG,hd,?_⟩
  rw [hj,Fintype.card_coe,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h
  apply h.trans
  exact_mod_cast Finset.card_le_card_of_injOn (fun p : ↥A => p.val) (fun p hp =>
    Finset.mem_filter.mpr ⟨p.property,by
      rw [he]
      simpa only [dotProduct,v,mul_comm] using (Finset.mem_filter.mp hp).2⟩) Subtype.val_injective.injOn
