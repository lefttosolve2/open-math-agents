import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2

/-!
# Sampling from polynomial-zero fibers

This proves H3 of the merged Erdős 101 reducer by bennybuoy,
commit 23f28b4aff3f82fe5ab5b6cc01a18ab12873aa9a.
A single coefficient functional annihilates every sampled row from covered fibers.
-/

namespace Erdos101ZeroFiberSampling

open MvPolynomial
open scoped BigOperators Classical

private noncomputable def rectangleExponent {k : ℕ} (j : Fin k × Fin k) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val

private lemma rectangleExponent_injective (k : ℕ) :
    Function.Injective (@rectangleExponent k) := by
  intro i j h
  have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  exact Prod.ext (Fin.ext (by simpa [rectangleExponent] using h0))
    (Fin.ext (by simpa [rectangleExponent] using h1))

private lemma support_in_rectangle {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hd : F.totalDegree ≤ d) :
    F.support ⊆ (Finset.univ : Finset (Fin (d + 2) × Fin (d + 2))).image rectangleExponent := by
  intro m hm
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  refine Finset.mem_image.mpr ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), Finset.mem_univ _, ?_⟩
  ext i
  fin_cases i <;> simp [rectangleExponent]

private lemma eval_rectangle {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hd : F.totalDegree ≤ d) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x F =
      ∑ j : Fin (d + 2) × Fin (d + 2),
        F.coeff (rectangleExponent j) * (x 0 ^ j.1.val * x 1 ^ j.2.val) := by
  rw [MvPolynomial.eval_eq']
  calc
    (∑ m ∈ F.support, F.coeff m * ∏ i : Fin 2, x i ^ m i) =
        ∑ m ∈ (Finset.univ : Finset (Fin (d + 2) × Fin (d + 2))).image rectangleExponent,
          F.coeff m * ∏ i : Fin 2, x i ^ m i := by
      exact Finset.sum_subset (support_in_rectangle hd) fun m _ hm =>
        by simp [MvPolynomial.notMem_support_iff.mp hm]
    _ = _ := by
      rw [Finset.sum_image (rectangleExponent_injective (d + 2)).injOn]
      simp [Fin.prod_univ_two, rectangleExponent]


private noncomputable def coefficientForm (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    ((Fin k × Fin k) → ℝ) →ₗ[ℝ] ℝ where
  toFun row := ∑ j, F.coeff (rectangleExponent j) * row j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_left_comm]

lemma dependent_evaluation_rows {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d)
    (p : Fin (d + 2) × Fin (d + 2) → (Fin 2 → ℝ))
    (hp : ∀ i, MvPolynomial.eval (p i) F = 0) :
    ¬ LinearIndependent ℝ (fun i (j : Fin (d + 2) × Fin (d + 2)) =>
      p i 0 ^ j.1.val * p i 1 ^ j.2.val) := by
  intro independent
  let form := coefficientForm F (d + 2)
  let row (i : Fin (d + 2) × Fin (d + 2)) (j : Fin (d + 2) × Fin (d + 2)) :=
    p i 0 ^ j.1.val * p i 1 ^ j.2.val
  have full : Submodule.span ℝ (Set.range row) = ⊤ :=
    independent.span_eq_top_of_card_eq_finrank' (by simp)
  have vanishes : Submodule.span ℝ (Set.range row) ≤ form.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (∑ j, F.coeff (rectangleExponent j) * row i j) = 0
    exact (eval_rectangle hd (p i)).symm.trans (hp i)
  rw [full] at vanishes
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ((support_in_rectangle hd) hm)
  let coordinate : (Fin (d + 2) × Fin (d + 2)) → ℝ := Pi.single j 1
  have hz : form coordinate = 0 :=
    LinearMap.mem_ker.mp (vanishes (Submodule.mem_top : coordinate ∈ ⊤))
  apply (MvPolynomial.mem_support_iff.mp hm)
  change (∑ i, F.coeff (rectangleExponent i) * coordinate i) = 0 at hz
  simpa [coordinate, Pi.single_apply, mul_ite] using hz

private lemma ordered_sample_mass (α : Type) (A G : Finset α) (hGA : G ⊆ A) (d : ℕ) (c : ℝ) (hc : 0 < c)
    (hmass : c * A.card ≤ (G.card : ℝ)) :
    let k := d + 2
    let I := Fin k × Fin k
    ∀ B : Finset (I → ↥A),
      (∀ s : I → ↥G, (fun i => (⟨(s i).val, hGA (s i).property⟩ : A)) ∈ B) →
      c ^ (k * k) * (A.card : ℝ) ^ (k * k) ≤ (B.card : ℝ) := by
  intro k I B hB
  let includeSample (s : I → ↥G) (i : I) : A :=
    ⟨(s i).val, hGA (s i).property⟩
  have hinj : Function.Injective includeSample := by
    intro s t hst
    funext i
    exact Subtype.ext (congrArg (fun a : ↥A => a.val) (congrFun hst i))
  have hcount : G.card ^ (k * k) ≤ B.card := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (I → ↥G))) (t := B)
      includeSample (fun s _ => hB s) hinj.injOn
    simpa [I, Fintype.card_fun] using h
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hmass _).trans (by exact_mod_cast hcount)

end Erdos101ZeroFiberSampling

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H3 := by
  intro α A S d c hc F hF hd hmass
  let k := d + 2
  let I := Fin k × Fin k
  let covered := A.filter (fun a => ∀ p ∈ S a, MvPolynomial.eval (fun j => p j) F = 0)
  let dependent := (Finset.univ : Finset (I → ↥A)).filter (fun t =>
    ∀ p : I → ℝ², (∀ i, p i ∈ S (t i).val) →
      ¬ LinearIndependent ℝ (fun i (j : I) => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))
  have hsub : covered ⊆ A := Finset.filter_subset _ _
  refine Erdos101ZeroFiberSampling.ordered_sample_mass α A covered hsub d c hc hmass dependent ?_
  intro t
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro p hp
  apply Erdos101ZeroFiberSampling.dependent_evaluation_rows hF hd (fun i j => p i j)
  intro i
  exact (Finset.mem_filter.mp (t i).property).2 (p i) (hp i)
