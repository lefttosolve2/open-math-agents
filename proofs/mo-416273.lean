import OMAStatements.S_mo_416273
import Mathlib

namespace Mo416273Proof

open MvPolynomial

abbrev Poly2 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K
abbrev Poly3 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

/-- Two-variable exponent `(a, b)` as a `Finsupp` on `Fin 2`. -/
noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Three-variable exponent `(a, b, c)` as a `Finsupp` on `Fin 3`. -/
noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

lemma exp2_apply_zero (a b : ℕ) : exp2 a b 0 = a := by
  simp [exp2]

lemma exp2_apply_one (a b : ℕ) : exp2 a b 1 = b := by
  simp [exp2]

lemma exp2_eta (s : Fin 2 →₀ ℕ) : exp2 (s 0) (s 1) = s := by
  ext i
  fin_cases i
  · exact exp2_apply_zero (s 0) (s 1)
  · exact exp2_apply_one (s 0) (s 1)

lemma exp2_injective {a₁ b₁ a₂ b₂ : ℕ} (h : exp2 a₁ b₁ = exp2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · simpa [exp2] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  · simpa [exp2] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h

lemma exp2_add (a₁ b₁ a₂ b₂ : ℕ) :
    exp2 (a₁ + a₂) (b₁ + b₂) = exp2 a₁ b₁ + exp2 a₂ b₂ := by
  ext i
  fin_cases i <;> simp [exp2]

lemma exp2_sum_eq (s : Fin 2 →₀ ℕ) :
    s.sum (fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma exp2_le_totalDegree {K : Type*} [CommSemiring K] {f : Poly2 K} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ f.support) : s 0 + s 1 ≤ f.totalDegree := by
  rw [← exp2_sum_eq s]
  exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ => t.sum (fun _ e => e)) hs

lemma exp3_apply_zero (a b c : ℕ) : exp3 a b c 0 = a := by
  simp [exp3]

lemma exp3_apply_one (a b c : ℕ) : exp3 a b c 1 = b := by
  simp [exp3]

lemma exp3_apply_two (a b c : ℕ) : exp3 a b c 2 = c := by
  simp [exp3, Finsupp.single_eq_of_ne]

lemma exp3_eta (u : Fin 3 →₀ ℕ) : exp3 (u 0) (u 1) (u 2) = u := by
  ext i
  fin_cases i
  · exact exp3_apply_zero (u 0) (u 1) (u 2)
  · exact exp3_apply_one (u 0) (u 1) (u 2)
  · exact exp3_apply_two (u 0) (u 1) (u 2)

lemma exp3_injective {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (h : exp3 a₁ b₁ c₁ = exp3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [exp3_apply_zero] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
  · simpa only [exp3_apply_one] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
  · simpa only [exp3_apply_two] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h

lemma exp3_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    exp3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) = exp3 a₁ b₁ c₁ + exp3 a₂ b₂ c₂ := by
  ext i
  fin_cases i
  · change exp3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) 0 = exp3 a₁ b₁ c₁ 0 + exp3 a₂ b₂ c₂ 0
    rw [exp3_apply_zero, exp3_apply_zero, exp3_apply_zero]
  · change exp3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) 1 = exp3 a₁ b₁ c₁ 1 + exp3 a₂ b₂ c₂ 1
    rw [exp3_apply_one, exp3_apply_one, exp3_apply_one]
  · change exp3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) 2 = exp3 a₁ b₁ c₁ 2 + exp3 a₂ b₂ c₂ 2
    rw [exp3_apply_two, exp3_apply_two, exp3_apply_two]

lemma weight1_eq (u : Fin 3 →₀ ℕ) : (Finsupp.weight (1 : Fin 3 → ℕ)) u = u 0 + u 1 + u 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three]
  simp

lemma deg3_eq (u : Fin 3 →₀ ℕ) : u.degree = u 0 + u 1 + u 2 := by
  rw [Finsupp.degree_eq_weight_one]
  exact weight1_eq u

lemma isHomogeneous_iff_deg3 {K : Type*} [CommSemiring K] (H : Poly3 K) (n : ℕ) :
    H.IsHomogeneous n ↔ ∀ u ∈ H.support, u 0 + u 1 + u 2 = n := by
  constructor
  · intro hH u hu
    have h1 : (Finsupp.weight (1 : Fin 3 → ℕ)) u = n := hH (mem_support_iff.mp hu)
    rwa [weight1_eq] at h1
  · intro hH u hu
    change (Finsupp.weight (1 : Fin 3 → ℕ)) u = n
    rw [weight1_eq]
    exact hH u (mem_support_iff.mpr hu)

/-! ### Section 1. Homogenization, dehomogenization, and the Koszul affine Bezout bound -/

section FieldBezout

variable {K : Type*} [Field K]

/-- Coordinate map `Fin 2 → K` associated with `p : K × K`. -/
def ptFun (p : K × K) : Fin 2 → K :=
  Fin.cases p.1 (fun _ => p.2)

/-- Evaluation of `f : K[w, v]` at `p : K × K`. -/
noncomputable def eval2 (p : K × K) (f : Poly2 K) : K :=
  MvPolynomial.eval (ptFun p) f

lemma eval2_C (p : K × K) (r : K) : eval2 p (C r) = r := by
  simp [eval2]

lemma eval2_X_zero (p : K × K) : eval2 p (X 0) = p.1 := by
  simp [eval2, ptFun]

lemma eval2_X_one (p : K × K) : eval2 p (X 1) = p.2 := by
  simp [eval2, ptFun]; rfl

lemma eval2_zero (p : K × K) : eval2 p (0 : Poly2 K) = 0 := by
  simp [eval2]

lemma eval2_one (p : K × K) : eval2 p (1 : Poly2 K) = 1 := by
  simp [eval2]

lemma eval2_add (p : K × K) (f g : Poly2 K) : eval2 p (f + g) = eval2 p f + eval2 p g :=
  map_add _ f g

lemma eval2_sub (p : K × K) (f g : Poly2 K) : eval2 p (f - g) = eval2 p f - eval2 p g :=
  map_sub _ f g

lemma eval2_neg (p : K × K) (f : Poly2 K) : eval2 p (-f) = -eval2 p f :=
  map_neg _ f

lemma eval2_mul (p : K × K) (f g : Poly2 K) : eval2 p (f * g) = eval2 p f * eval2 p g :=
  map_mul _ f g

lemma eval2_pow (p : K × K) (f : Poly2 K) (n : ℕ) : eval2 p (f ^ n) = eval2 p f ^ n :=
  map_pow _ f n

lemma eval2_smul (p : K × K) (c : K) (f : Poly2 K) : eval2 p (c • f) = c * eval2 p f := by
  rw [Algebra.smul_def, eval2_mul, algebraMap_eq, eval2_C]

lemma totalDegree_mul_eq {σ : Type*} {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree :=
  totalDegree_mul_of_isDomain hf hg

lemma eq_C_of_totalDegree_zero {σ : Type*} {f : MvPolynomial σ K} (hf : f.totalDegree = 0) :
    f = C (coeff 0 f) :=
  totalDegree_eq_zero_iff_eq_C.mp hf

lemma isUnit_iff_eq_C_ne_zero {σ : Type*} {f : MvPolynomial σ K} :
    IsUnit f ↔ ∃ c : K, c ≠ 0 ∧ f = C c := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu0 : (u : MvPolynomial σ K) ≠ 0 := u.ne_zero
    have hv0 : ((u⁻¹ : (MvPolynomial σ K)ˣ) : MvPolynomial σ K) ≠ 0 := (u⁻¹).ne_zero
    have hdeg : ((u : MvPolynomial σ K) * ↑(u⁻¹)).totalDegree =
        (u : MvPolynomial σ K).totalDegree + (↑(u⁻¹) : MvPolynomial σ K).totalDegree :=
      totalDegree_mul_eq hu0 hv0
    rw [Units.mul_inv, totalDegree_one] at hdeg
    have h0 : (u : MvPolynomial σ K).totalDegree = 0 := by omega
    have hC := eq_C_of_totalDegree_zero h0
    refine ⟨coeff 0 (u : MvPolynomial σ K), ?_, hC⟩
    intro hc
    apply hu0
    rw [hC, hc, map_zero]
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map C

lemma totalDegree_pos_of_irreducible {σ : Type*} {f : MvPolynomial σ K} (hf : Irreducible f) :
    1 ≤ f.totalDegree := by
  by_contra h
  have h0 : f.totalDegree = 0 := by omega
  have hC := eq_C_of_totalDegree_zero h0
  apply hf.not_isUnit
  rw [isUnit_iff_eq_C_ne_zero]
  refine ⟨coeff 0 f, ?_, hC⟩
  intro hc
  apply hf.ne_zero
  rw [hC, hc, map_zero]

/-- Homogenization of `f : K[w, v]` to degree `N` in `K[W, V, Z]`. -/
noncomputable def homog (N : ℕ) (f : Poly2 K) : Poly3 K :=
  ∑ s ∈ f.support, monomial (exp3 (s 0) (s 1) (N - (s 0 + s 1))) (coeff s f)

/-- Dehomogenization `K[W, V, Z] →ₐ[K] K[w, v]` setting `Z = 1`. -/
noncomputable def dehomog : Poly3 K →ₐ[K] Poly2 K :=
  MvPolynomial.aeval (Fin.cases (X 0) (Fin.cases (X 1) (fun _ => (1 : Poly2 K))))

lemma dehomog_monomial (u : Fin 3 →₀ ℕ) (r : K) :
    dehomog (monomial u r) = monomial (exp2 (u 0) (u 1)) r := by
  rw [dehomog, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
    Fin.prod_univ_three]
  have hX0 : (X 0 : Poly2 K) ^ u 0 = monomial (Finsupp.single 0 (u 0)) (1 : K) := by
    rw [X_pow_eq_monomial]
  have hX1 : (X 1 : Poly2 K) ^ u 1 = monomial (Finsupp.single 1 (u 1)) (1 : K) := by
    rw [X_pow_eq_monomial]
  change C r * ((X 0 : Poly2 K) ^ u 0 * (X 1 : Poly2 K) ^ u 1 * (1 : Poly2 K) ^ u 2) =
    monomial (exp2 (u 0) (u 1)) r
  rw [one_pow, mul_one, hX0, hX1, monomial_mul, mul_one, C_mul_monomial, mul_one, exp2]

lemma homog_isHomogeneous {N : ℕ} {f : Poly2 K} (hf : f.totalDegree ≤ N) :
    (homog N f).IsHomogeneous N := by
  unfold homog
  refine IsHomogeneous.sum _ _ _ ?_
  intro s hs
  refine isHomogeneous_monomial _ ?_
  have hle : s 0 + s 1 ≤ N := (exp2_le_totalDegree hs).trans hf
  rw [deg3_eq, exp3_apply_zero, exp3_apply_one, exp3_apply_two]
  omega

lemma dehomog_homog (N : ℕ) (f : Poly2 K) : dehomog (homog N f) = f := by
  unfold homog
  rw [map_sum]
  conv_rhs => rw [← support_sum_monomial_coeff f]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [dehomog_monomial, exp3_apply_zero, exp3_apply_one, exp2_eta]

lemma homog_zero (N : ℕ) : homog N (0 : Poly2 K) = 0 := by
  simp [homog]

lemma homog_C (N : ℕ) (r : K) : homog N (C r : Poly2 K) = monomial (exp3 0 0 N) r := by
  classical
  by_cases hr : r = 0
  · simp [hr, homog_zero]
  · unfold homog
    have hsup : (C r : Poly2 K).support = {0} := by
      ext s
      simp only [mem_support_iff, coeff_C, Finset.mem_singleton]
      split_ifs with hs
      · exact ⟨fun _ => hs.symm, fun _ => hr⟩
      · exact ⟨fun h => False.elim (h rfl), fun h => False.elim (hs h.symm)⟩
    rw [hsup, Finset.sum_singleton, coeff_C]
    simp

lemma homog_dehomog {N : ℕ} {H : Poly3 K} (hH : H.IsHomogeneous N) :
    homog N (dehomog H) = H := by
  rw [isHomogeneous_iff_deg3] at hH
  have hcoeff : ∀ s : Fin 2 →₀ ℕ,
      coeff s (dehomog H) =
        if s 0 + s 1 ≤ N then coeff (exp3 (s 0) (s 1) (N - (s 0 + s 1))) H else 0 := by
    intro s
    conv_lhs => rw [← support_sum_monomial_coeff H, map_sum, coeff_sum]
    simp_rw [dehomog_monomial, coeff_monomial]
    split_ifs with hle
    · rw [Finset.sum_eq_single (exp3 (s 0) (s 1) (N - (s 0 + s 1)))]
      · simp [exp3_apply_zero, exp3_apply_one, exp2_eta]
      · intro u hu hne
        rw [if_neg]
        intro heq
        apply hne
        have h0 : u 0 = s 0 := by
          simpa [exp2] using congrArg (fun t : Fin 2 →₀ ℕ => t 0) heq
        have h1 : u 1 = s 1 := by
          simpa [exp2] using congrArg (fun t : Fin 2 →₀ ℕ => t 1) heq
        have hdeg := hH u hu
        have h2 : u 2 = N - (s 0 + s 1) := by omega
        rw [← exp3_eta u, h0, h1, h2]
      · intro hnot
        rw [if_pos (by simp [exp3_apply_zero, exp3_apply_one, exp2_eta])]
        exact notMem_support_iff.mp hnot
    · refine Finset.sum_eq_zero ?_
      intro u hu
      rw [if_neg]
      intro heq
      have h0 : u 0 = s 0 := by
        simpa [exp2] using congrArg (fun t : Fin 2 →₀ ℕ => t 0) heq
      have h1 : u 1 = s 1 := by
        simpa [exp2] using congrArg (fun t : Fin 2 →₀ ℕ => t 1) heq
      have hdeg := hH u hu
      omega
  ext u
  unfold homog
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hdeg : u 0 + u 1 + u 2 = N
  · rw [Finset.sum_eq_single (exp2 (u 0) (u 1))]
    · have hu_eq : exp3 (u 0) (u 1) (N - (u 0 + u 1)) = u := by
        have h2 : N - (u 0 + u 1) = u 2 := by omega
        rw [h2, exp3_eta]
      simp only [exp2_apply_zero, exp2_apply_one, hu_eq, if_true]
      rw [hcoeff (exp2 (u 0) (u 1))]
      simp only [exp2_apply_zero, exp2_apply_one, show u 0 + u 1 ≤ N by omega, if_true, hu_eq]
    · intro s _ hne
      rw [if_neg]
      intro heq
      apply hne
      have h0 : s 0 = u 0 := by
        simpa only [exp3_apply_zero] using congrArg (fun t : Fin 3 →₀ ℕ => t 0) heq
      have h1 : s 1 = u 1 := by
        simpa only [exp3_apply_one] using congrArg (fun t : Fin 3 →₀ ℕ => t 1) heq
      rw [← exp2_eta s, h0, h1]
    · intro hnot
      have hc0 : coeff (exp2 (u 0) (u 1)) (dehomog H) = 0 := notMem_support_iff.mp hnot
      have hu_eq : exp3 (u 0) (u 1) (N - (u 0 + u 1)) = u := by
        have h2 : N - (u 0 + u 1) = u 2 := by omega
        rw [h2, exp3_eta]
      rw [if_pos (by simp [exp2_apply_zero, exp2_apply_one, hu_eq]), hc0]
  · have hnot : u ∉ H.support := fun hu => hdeg (hH u hu)
    rw [notMem_support_iff.mp hnot]
    refine Finset.sum_eq_zero ?_
    intro s hs
    rw [if_neg]
    intro heq
    have hc : coeff s (dehomog H) ≠ 0 := mem_support_iff.mp hs
    rw [hcoeff s] at hc
    by_cases hle : s 0 + s 1 ≤ N
    · rw [← heq, exp3_apply_zero, exp3_apply_one, exp3_apply_two] at hdeg
      omega
    · simp [hle] at hc

lemma not_X2_dvd_homog_totalDegree {f : Poly2 K} (hf : f ≠ 0) :
    ¬ (X 2 : Poly3 K) ∣ homog f.totalDegree f := by
  have hsup : f.support.Nonempty := support_nonempty.mpr hf
  have hex : ∃ s ∈ f.support, s 0 + s 1 = f.totalDegree := by
    have hmem := Finset.exists_mem_eq_sup f.support hsup
      (fun s : Fin 2 →₀ ℕ => s.sum (fun _ e => e))
    rcases hmem with ⟨s, hs, hseq⟩
    refine ⟨s, hs, ?_⟩
    rw [← exp2_sum_eq s, ← hseq]
    rfl
  rcases hex with ⟨s, hs, hseq⟩
  rintro ⟨Q, hQ⟩
  have hcl : coeff (exp3 (s 0) (s 1) 0) (homog f.totalDegree f) = coeff s f := by
    unfold homog
    rw [coeff_sum, Finset.sum_eq_single s]
    · simp [hseq]
    · intro t _ hts
      rw [coeff_monomial, if_neg]
      intro heq
      rcases exp3_injective heq with ⟨h0, h1, _⟩
      apply hts
      rw [← exp2_eta t, ← exp2_eta s, h0, h1]
    · intro hnot
      exact False.elim (hnot hs)
  have hcr : coeff (exp3 (s 0) (s 1) 0) ((X 2 : Poly3 K) * Q) = 0 := by
    rw [mul_comm, coeff_mul_X']
    simp [exp3_apply_two]
  rw [hQ, hcr] at hcl
  exact mem_support_iff.mp hs hcl.symm

/-- Every divisor of a nonzero homogeneous polynomial in `K[W, V, Z]` is homogeneous. -/
lemma isHomogeneous_of_dvd {N : ℕ} {H D : Poly3 K} (hH : H.IsHomogeneous N) (hH0 : H ≠ 0)
    (hdvd : D ∣ H) : D.IsHomogeneous D.totalDegree := by
  rcases hdvd with ⟨E, rfl⟩
  have hD0 : D ≠ 0 := left_ne_zero_of_mul hH0
  have hE0 : E ≠ 0 := right_ne_zero_of_mul hH0
  have hsum : D.totalDegree + E.totalDegree = N := by
    rw [← totalDegree_mul_eq hD0 hE0, hH.totalDegree hH0]
  let minDeg : Poly3 K → ℕ := fun P =>
    if hP : P.support.Nonempty then (P.support.image Finsupp.degree).min' (hP.image _) else 0
  have hmin_mem : ∀ {P : Poly3 K} (hP : P ≠ 0),
      homogeneousComponent (minDeg P) P ≠ 0 := by
    intro P hP
    have hne : P.support.Nonempty := support_nonempty.mpr hP
    have hm : minDeg P ∈ P.support.image Finsupp.degree := by
      simpa only [minDeg, dif_pos hne] using Finset.min'_mem (P.support.image Finsupp.degree)
        (hne.image _)
    rcases Finset.mem_image.mp hm with ⟨u, hu, hudeg⟩
    intro hc0
    have hcu : coeff u (homogeneousComponent (minDeg P) P) = 0 := by simp [hc0]
    rw [coeff_homogeneousComponent, if_pos hudeg] at hcu
    exact mem_support_iff.mp hu hcu
  have hmin_le : ∀ {P : Poly3 K} (hP : P ≠ 0) {u : Fin 3 →₀ ℕ},
      u ∈ P.support → minDeg P ≤ u.degree := by
    intro P hP u hu
    have hne : P.support.Nonempty := support_nonempty.mpr hP
    simpa only [minDeg, dif_pos hne] using
      Finset.min'_le (P.support.image Finsupp.degree) u.degree (Finset.mem_image_of_mem _ hu)
  have hmin_le_tot : ∀ {P : Poly3 K} (hP : P ≠ 0), minDeg P ≤ P.totalDegree := by
    intro P hP
    have hne : P.support.Nonempty := support_nonempty.mpr hP
    rcases hne with ⟨u, hu⟩
    refine (hmin_le hP hu).trans ?_
    have h1 : u.degree = u.sum (fun _ e => e) := by
      rw [deg3_eq, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three, add_assoc]
    rw [h1]
    exact Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum (fun _ e => e)) hu
  let mD := minDeg D
  let mE := minDeg E
  have hprod_ne : homogeneousComponent mD D * homogeneousComponent mE E ≠ 0 :=
    mul_ne_zero (hmin_mem hD0) (hmin_mem hE0)
  have hcomp_eq : homogeneousComponent (mD + mE) (D * E) =
      homogeneousComponent mD D * homogeneousComponent mE E := by
    ext u
    classical
    rw [coeff_homogeneousComponent]
    by_cases hud : u.degree = mD + mE
    · rw [if_pos hud, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl ?_
      intro ab hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      simp only [coeff_homogeneousComponent]
      have hdeg_add : ab.1.degree + ab.2.degree = mD + mE := by
        rw [← map_add, hab, hud]
      by_cases h1 : ab.1 ∈ D.support
      · by_cases h2 : ab.2 ∈ E.support
        · have hl1 : mD ≤ ab.1.degree := hmin_le hD0 h1
          have hl2 : mE ≤ ab.2.degree := hmin_le hE0 h2
          rw [if_pos (show ab.1.degree = mD by omega), if_pos (show ab.2.degree = mE by omega)]
        · simp [notMem_support_iff.mp h2]
      · simp [notMem_support_iff.mp h1]
    · rw [if_neg hud]
      have hhom : (homogeneousComponent mD D * homogeneousComponent mE E).IsHomogeneous
          (mD + mE) :=
        (homogeneousComponent_isHomogeneous mD D).mul (homogeneousComponent_isHomogeneous mE E)
      by_contra hne
      apply hud
      rw [deg3_eq, ← weight1_eq]
      exact hhom (Ne.symm hne)
  have hm_eq : mD + mE = N := by
    by_contra hne
    apply hprod_ne
    rw [← hcomp_eq, homogeneousComponent_of_mem hH, if_neg hne]
  have hmD_le : mD ≤ D.totalDegree := hmin_le_tot hD0
  have hmE_le : mE ≤ E.totalDegree := hmin_le_tot hE0
  have hmD_eq : mD = D.totalDegree := by omega
  rw [isHomogeneous_iff_deg3]
  intro u hu
  have hge : D.totalDegree ≤ u 0 + u 1 + u 2 := by
    rw [← deg3_eq, ← hmD_eq]
    exact hmin_le hD0 hu
  have hle : u 0 + u 1 + u 2 ≤ D.totalDegree := by
    have h1 : u 0 + u 1 + u 2 = u.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three, add_assoc]
    rw [h1]
    exact Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum (fun _ e => e)) hu
  omega

lemma isRelPrime_homog {f g : Poly2 K} (hf : f ≠ 0) (hfg : IsRelPrime f g) :
    IsRelPrime (homog f.totalDegree f) (homog g.totalDegree g) := by
  set F := homog f.totalDegree f with hFdef
  set G := homog g.totalDegree g with hGdef
  have hF0 : F ≠ 0 := by
    intro h0
    apply hf
    rw [← dehomog_homog f.totalDegree f, ← hFdef, h0, map_zero]
  have hFhom : F.IsHomogeneous f.totalDegree := homog_isHomogeneous le_rfl
  intro D hDF hDG
  have hDhom : D.IsHomogeneous D.totalDegree := isHomogeneous_of_dvd hFhom hF0 hDF
  have hdF : dehomog D ∣ f := by
    rcases hDF with ⟨A, hA⟩
    exact ⟨dehomog A, by rw [← dehomog_homog f.totalDegree f, ← hFdef, hA, map_mul]⟩
  have hdG : dehomog D ∣ g := by
    rcases hDG with ⟨B, hB⟩
    exact ⟨dehomog B, by rw [← dehomog_homog g.totalDegree g, ← hGdef, hB, map_mul]⟩
  have hu : IsUnit (dehomog D) := hfg hdF hdG
  rcases isUnit_iff_eq_C_ne_zero.mp hu with ⟨c, hc, hDc⟩
  have hDeq : D = monomial (exp3 0 0 D.totalDegree) c := by
    calc D = homog D.totalDegree (dehomog D) := (homog_dehomog hDhom).symm
      _ = homog D.totalDegree (C c) := by rw [hDc]
      _ = monomial (exp3 0 0 D.totalDegree) c := homog_C D.totalDegree c
  by_cases hk : D.totalDegree = 0
  · rw [hDeq, hk]
    have h0 : exp3 0 0 0 = 0 := by
      ext i; fin_cases i <;> simp [exp3_apply_zero, exp3_apply_one, exp3_apply_two]
    rw [h0, monomial_zero']
    exact isUnit_iff_eq_C_ne_zero.mpr ⟨c, hc, rfl⟩
  · exfalso
    apply not_X2_dvd_homog_totalDegree hf
    refine dvd_trans ?_ hDF
    refine ⟨monomial (exp3 0 0 (D.totalDegree - 1)) c, ?_⟩
    have hexp : Finsupp.single (2 : Fin 3) 1 + exp3 0 0 (D.totalDegree - 1) =
        exp3 0 0 D.totalDegree := by
      have h1 : Finsupp.single (2 : Fin 3) 1 = exp3 0 0 1 := by simp [exp3]
      rw [h1, ← exp3_add, zero_add, show 1 + (D.totalDegree - 1) = D.totalDegree by omega]
    conv_lhs => rw [hDeq]
    rw [X, monomial_mul, one_mul, hexp]

/-- Index set `{(a, b) ∈ ℕ² : a + b ≤ k}` for degree-`k` homogeneous polynomials in `3` vars. -/
def triFinset (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun ab => ab.1 + ab.2 ≤ k)

lemma mem_triFinset {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ triFinset k ↔ ab.1 + ab.2 ≤ k := by
  simp only [triFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma two_mul_card_triFinset (k : ℕ) : 2 * (triFinset k).card = (k + 1) * (k + 2) := by
  induction k with
  | zero =>
    have h0 : triFinset 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp only [mem_triFinset, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [h0, Finset.card_singleton]
  | succ k ih =>
    let diag : Finset (ℕ × ℕ) := (Finset.range (k + 2)).image (fun a => (a, k + 1 - a))
    have hunion : triFinset (k + 1) = triFinset k ∪ diag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, mem_triFinset, diag, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
      constructor
      · intro h
        by_cases hle : a + b ≤ k
        · exact Or.inl hle
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (hle | ⟨a', ha', rfl, rfl⟩) <;> omega
    have hdisj : Disjoint (triFinset k) diag := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [mem_triFinset] at h1
      simp only [diag, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨a', ha', rfl, rfl⟩
      omega
    have hcard_diag : diag.card = k + 2 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (k + 2)
      · intro a₁ a₂ h
        exact (Prod.mk.inj h).1
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_diag, mul_add, ih]
    ring

/-- Linear equivalence between `homogeneousSubmodule (Fin 3) K k` and `triFinset k → K`. -/
noncomputable def homogSubmoduleEquiv (k : ℕ) :
    homogeneousSubmodule (Fin 3) K k ≃ₗ[K] (triFinset k → K) where
  toFun P ab := coeff (exp3 ab.1.1 ab.1.2 (k - (ab.1.1 + ab.1.2))) P.1
  map_add' P Q := by ext ab; simp
  map_smul' c P := by ext ab; simp
  invFun f :=
    ⟨∑ ab : triFinset k,
        monomial (exp3 ab.1.1 ab.1.2 (k - (ab.1.1 + ab.1.2))) (f ab),
      by
        refine IsHomogeneous.sum _ _ _ ?_
        intro ab _
        refine isHomogeneous_monomial _ ?_
        have hle : ab.1.1 + ab.1.2 ≤ k := mem_triFinset.mp ab.2
        rw [deg3_eq, exp3_apply_zero, exp3_apply_one, exp3_apply_two]
        omega⟩
  left_inv P := by
    apply Subtype.ext
    have hP : ∀ u ∈ P.1.support, u 0 + u 1 + u 2 = k :=
      (isHomogeneous_iff_deg3 P.1 k).mp P.2
    ext u
    rw [coeff_sum]
    simp_rw [coeff_monomial]
    by_cases hdeg : u 0 + u 1 + u 2 = k
    · let idx : triFinset k := ⟨(u 0, u 1), mem_triFinset.mpr (by omega)⟩
      rw [Finset.sum_eq_single idx]
      · have heq : exp3 (u 0) (u 1) (k - (u 0 + u 1)) = u := by
          have h2 : k - (u 0 + u 1) = u 2 := by omega
          rw [h2, exp3_eta]
        simp [idx, heq]
      · intro ab _ hne
        rw [if_neg]
        intro heq
        apply hne
        apply Subtype.ext
        have h0 : ab.1.1 = u 0 := by
          simpa only [exp3_apply_zero] using congrArg (fun t : Fin 3 →₀ ℕ => t 0) heq
        have h1 : ab.1.2 = u 1 := by
          simpa only [exp3_apply_one] using congrArg (fun t : Fin 3 →₀ ℕ => t 1) heq
        exact Prod.ext h0 h1
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ idx))
    · have hnot : u ∉ P.1.support := fun hu => hdeg (hP u hu)
      rw [notMem_support_iff.mp hnot]
      refine Finset.sum_eq_zero ?_
      intro ab _
      rw [if_neg]
      intro heq
      have hle : ab.1.1 + ab.1.2 ≤ k := mem_triFinset.mp ab.2
      rw [← heq, exp3_apply_zero, exp3_apply_one, exp3_apply_two] at hdeg
      omega
  right_inv f := by
    ext ab
    simp only [coeff_sum]
    rw [Finset.sum_eq_single ab]
    · simp
    · intro ab' _ hne
      rw [coeff_monomial, if_neg]
      intro heq
      rcases exp3_injective heq with ⟨h0, h1, _⟩
      exact hne (Subtype.ext (Prod.ext h0 h1))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ ab))

lemma finiteDimensional_homogSubmodule (k : ℕ) :
    FiniteDimensional K (homogeneousSubmodule (Fin 3) K k) :=
  Module.Finite.equiv (homogSubmoduleEquiv (K := K) k).symm

lemma two_mul_finrank_homogSubmodule (k : ℕ) :
    2 * Module.finrank K (homogeneousSubmodule (Fin 3) K k) = (k + 1) * (k + 2) := by
  rw [LinearEquiv.finrank_eq (homogSubmoduleEquiv (K := K) k), Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, two_mul_card_triFinset]

/-- Koszul exact-sequence dimension bound: any finite family in `K[w, v]` that is `K`-linearly
independent modulo an ideal containing two coprime nonzero polynomials `f, g` has cardinality
at most `f.totalDegree * g.totalDegree`. -/
lemma card_le_bezout_of_linearIndependent {f g : Poly2 K} (hf : f ≠ 0)
    (hfg : IsRelPrime f g) {I : Ideal (Poly2 K)} (hfI : f ∈ I) (hgI : g ∈ I)
    {ι : Type*} [Fintype ι] (v : ι → Poly2 K)
    (hli : LinearIndependent K (fun i => Ideal.Quotient.mk I (v i))) :
    Fintype.card ι ≤ f.totalDegree * g.totalDegree := by
  set d₁ := f.totalDegree
  set d₂ := g.totalDegree
  let N : ℕ := max (d₁ + d₂) (Finset.univ.sup (fun i => (v i).totalDegree))
  have hNd : d₁ + d₂ ≤ N := le_max_left _ _
  have hNv : ∀ i, (v i).totalDegree ≤ N := fun i =>
    (Finset.le_sup (f := fun j => (v j).totalDegree) (Finset.mem_univ i)).trans (le_max_right _ _)
  set F : Poly3 K := homog d₁ f with hFdef
  set G : Poly3 K := homog d₂ g with hGdef
  have hF0 : F ≠ 0 := by
    intro h0; apply hf; rw [← dehomog_homog d₁ f, ← hFdef, h0, map_zero]
  have hFhom : F.IsHomogeneous d₁ := homog_isHomogeneous le_rfl
  have hGhom : G.IsHomogeneous d₂ := homog_isHomogeneous le_rfl
  have hFG : IsRelPrime F G := isRelPrime_homog hf hfg
  let S : ℕ → Submodule K (Poly3 K) := homogeneousSubmodule (Fin 3) K
  have : ∀ k, FiniteDimensional K (S k) := finiteDimensional_homogSubmodule
  let α : S (N - d₁ - d₂) →ₗ[K] (S (N - d₁) × S (N - d₂)) :=
    { toFun := fun C =>
        (⟨-(G * C.1), by
            have h := (hGhom.mul C.2).neg
            rwa [show d₂ + (N - d₁ - d₂) = N - d₁ by omega] at h⟩,
         ⟨F * C.1, by
            have h := hFhom.mul C.2
            rwa [show d₁ + (N - d₁ - d₂) = N - d₂ by omega] at h⟩)
      map_add' := fun C₁ C₂ => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change -(G * (C₁.1 + C₂.1)) = -(G * C₁.1) + -(G * C₂.1); ring
        · change F * (C₁.1 + C₂.1) = F * C₁.1 + F * C₂.1; ring
      map_smul' := fun c C => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change -(G * (c • C.1)) = c • -(G * C.1)
          rw [mul_smul_comm, smul_neg]
        · change F * (c • C.1) = c • (F * C.1)
          exact mul_smul_comm c F C.1 }
  let β : (S (N - d₁) × S (N - d₂)) →ₗ[K] S N :=
    { toFun := fun AB =>
        ⟨F * AB.1.1 + G * AB.2.1, by
          have h1 : (F * AB.1.1).IsHomogeneous N := by
            have h := hFhom.mul AB.1.2
            rwa [show d₁ + (N - d₁) = N by omega] at h
          have h2 : (G * AB.2.1).IsHomogeneous N := by
            have h := hGhom.mul AB.2.2
            rwa [show d₂ + (N - d₂) = N by omega] at h
          exact h1.add h2⟩
      map_add' := fun AB₁ AB₂ => by
        apply Subtype.ext; simp [mul_add]; ring
      map_smul' := fun c AB => by
        apply Subtype.ext
        change F * (c • AB.1.1) + G * (c • AB.2.1) = c • (F * AB.1.1 + G * AB.2.1)
        rw [mul_smul_comm, mul_smul_comm, smul_add] }
  have hα_inj : Function.Injective α := by
    intro C₁ C₂ h
    apply Subtype.ext
    have h2 : F * C₁.1 = F * C₂.1 := congrArg (fun p => p.2.1) h
    exact mul_left_cancel₀ hF0 h2
  have hexact : LinearMap.range α = LinearMap.ker β := by
    ext ⟨A, B⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨C, hC⟩
      have hA : -(G * C.1) = A.1 := congrArg (fun p => p.1.1) hC
      have hB : F * C.1 = B.1 := congrArg (fun p => p.2.1) hC
      apply Subtype.ext
      show F * A.1 + G * B.1 = 0
      rw [← hA, ← hB]
      ring
    · intro hker
      have hzero : F * A.1 + G * B.1 = 0 := congrArg Subtype.val hker
      have hdvdGB : F ∣ G * B.1 := ⟨-A.1, by linear_combination hzero⟩
      have hdvdB : F ∣ B.1 := hFG.dvd_of_dvd_mul_left hdvdGB
      rcases hdvdB with ⟨C, hBC⟩
      by_cases hC0 : C = 0
      · refine ⟨0, ?_⟩
        have hB0 : B.1 = 0 := by rw [hBC, hC0, mul_zero]
        have hA0 : A.1 = 0 := by
          rw [hB0, mul_zero, add_zero] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left hF0
        exact Prod.ext (Subtype.ext (by simp [hA0])) (Subtype.ext (by simp [hB0]))
      · have hB0 : B.1 ≠ 0 := by rw [hBC]; exact mul_ne_zero hF0 hC0
        have hChom : C.IsHomogeneous C.totalDegree :=
          isHomogeneous_of_dvd B.2 hB0 ⟨F, by rw [hBC, mul_comm]⟩
        have hCdeg : C.totalDegree = N - d₁ - d₂ := by
          have htot : B.1.totalDegree = N - d₂ := B.2.totalDegree hB0
          have hFtot : F.totalDegree = d₁ := hFhom.totalDegree hF0
          rw [hBC, totalDegree_mul_eq hF0 hC0, hFtot] at htot
          omega
        have hCmem : C ∈ S (N - d₁ - d₂) := by
          change C.IsHomogeneous (N - d₁ - d₂)
          rwa [← hCdeg]
        have hAC : -(G * C) = A.1 := by
          have hmul : F * (A.1 + G * C) = 0 := by
            calc F * (A.1 + G * C) = F * A.1 + G * (F * C) := by ring
              _ = F * A.1 + G * B.1 := by rw [hBC]
              _ = 0 := hzero
          have hsum0 : A.1 + G * C = 0 := (mul_eq_zero.mp hmul).resolve_left hF0
          linear_combination -hsum0
        exact ⟨⟨C, hCmem⟩, Prod.ext (Subtype.ext hAC) (Subtype.ext hBC.symm)⟩
  have hfr_ker : Module.finrank K (LinearMap.ker β) = Module.finrank K (S (N - d₁ - d₂)) := by
    rw [← hexact]
    exact LinearMap.finrank_range_of_inj hα_inj
  have hrn1 := LinearMap.finrank_range_add_finrank_ker β
  rw [Module.finrank_prod, hfr_ker] at hrn1
  have hrn2 := Submodule.finrank_quotient_add_finrank (LinearMap.range β)
  have hfr_quot : Module.finrank K (S N ⧸ LinearMap.range β) = d₁ * d₂ := by
    have h2N : 2 * Module.finrank K (S N) = (N + 1) * (N + 2) :=
      two_mul_finrank_homogSubmodule (K := K) N
    have h2a : 2 * Module.finrank K (S (N - d₁)) = (N - d₁ + 1) * (N - d₁ + 2) :=
      two_mul_finrank_homogSubmodule (K := K) (N - d₁)
    have h2b : 2 * Module.finrank K (S (N - d₂)) = (N - d₂ + 1) * (N - d₂ + 2) :=
      two_mul_finrank_homogSubmodule (K := K) (N - d₂)
    have h2c : 2 * Module.finrank K (S (N - d₁ - d₂)) =
        (N - d₁ - d₂ + 1) * (N - d₁ - d₂ + 2) :=
      two_mul_finrank_homogSubmodule (K := K) (N - d₁ - d₂)
    have hlin : 2 * Module.finrank K (S N ⧸ LinearMap.range β) +
        ((N - d₁ + 1) * (N - d₁ + 2) + (N - d₂ + 1) * (N - d₂ + 2)) =
        (N + 1) * (N + 2) + (N - d₁ - d₂ + 1) * (N - d₁ - d₂ + 2) := by
      linarith
    have hz : (2 : ℤ) * (Module.finrank K (S N ⧸ LinearMap.range β) : ℤ) =
        2 * ((d₁ : ℤ) * (d₂ : ℤ)) := by
      have hlinz : (2 : ℤ) * (Module.finrank K (S N ⧸ LinearMap.range β) : ℤ) +
          (((N - d₁ : ℕ) + 1 : ℤ) * ((N - d₁ : ℕ) + 2) +
            ((N - d₂ : ℕ) + 1 : ℤ) * ((N - d₂ : ℕ) + 2)) =
          ((N : ℤ) + 1) * ((N : ℤ) + 2) +
            ((N - d₁ - d₂ : ℕ) + 1 : ℤ) * ((N - d₁ - d₂ : ℕ) + 2) := by
        exact_mod_cast hlin
      have hs1 : ((N - d₁ : ℕ) : ℤ) = (N : ℤ) - d₁ := Int.ofNat_sub (by omega)
      have hs2 : ((N - d₂ : ℕ) : ℤ) = (N : ℤ) - d₂ := Int.ofNat_sub (by omega)
      have hs3 : ((N - d₁ - d₂ : ℕ) : ℤ) = (N : ℤ) - d₁ - d₂ := by
        rw [Nat.sub_sub, Int.ofNat_sub hNd]; push_cast; ring
      rw [hs1, hs2, hs3] at hlinz
      linarith
    have hnat : 2 * Module.finrank K (S N ⧸ LinearMap.range β) = 2 * (d₁ * d₂) := by
      exact_mod_cast hz
    omega
  let w : ι → S N ⧸ LinearMap.range β := fun i =>
    Submodule.Quotient.mk ⟨homog N (v i), homog_isHomogeneous (hNv i)⟩
  have hw_li : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    have hqmk : Submodule.Quotient.mk
        (p := LinearMap.range β)
        (∑ i, c i • (⟨homog N (v i), homog_isHomogeneous (hNv i)⟩ : S N)) = 0 := by
      rw [← hc]
      exact map_sum (Submodule.mkQ (LinearMap.range β))
        (fun i => c i • (⟨homog N (v i), homog_isHomogeneous (hNv i)⟩ : S N)) Finset.univ
    have hmem : (∑ i, c i • (⟨homog N (v i), homog_isHomogeneous (hNv i)⟩ : S N)) ∈
        LinearMap.range β :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range β)).mp hqmk
    rcases hmem with ⟨⟨A, B⟩, hAB⟩
    have hval : F * A.1 + G * B.1 = ∑ i, c i • homog N (v i) := by
      have h1 := congrArg Subtype.val hAB
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    have hde : dehomog (F * A.1 + G * B.1) = dehomog (∑ i, c i • homog N (v i)) :=
      congrArg dehomog hval
    rw [map_add, map_mul, map_mul, hFdef, hGdef, dehomog_homog, dehomog_homog, map_sum] at hde
    have hde' : f * dehomog A.1 + g * dehomog B.1 = ∑ i, c i • v i := by
      rw [hde]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, dehomog_homog]
    have hI : (∑ i, c i • v i) ∈ I := by
      rw [← hde']
      rw [mul_comm f, mul_comm g]
      exact I.add_mem (I.mul_mem_left _ hfI) (I.mul_mem_left _ hgI)
    have hq' : ∑ i, c i • Ideal.Quotient.mk I (v i) = 0 := by
      have h0 : Ideal.Quotient.mk I (∑ i, c i • v i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hI
      rw [map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (map_smul (Ideal.Quotient.mkₐ K I) (c i) (v i)).symm
    exact hli c hq'
  calc Fintype.card ι ≤ Module.finrank K (S N ⧸ LinearMap.range β) :=
        hw_li.fintype_card_le_finrank
    _ = d₁ * d₂ := hfr_quot

/-! ### Section 2. Point and singular-point Bezout multiplicity inequalities -/

/-- A linear separator vanishing at `q` and taking value `1` at `p ≠ q`. -/
noncomputable def sepFactor (p q : K × K) : Poly2 K :=
  have := Classical.propDecidable (p.1 ≠ q.1)
  if p.1 ≠ q.1 then C ((p.1 - q.1)⁻¹) * (X 0 - C q.1)
  else C ((p.2 - q.2)⁻¹) * (X 1 - C q.2)

lemma eval2_sepFactor_self {p q : K × K} (hne : p ≠ q) : eval2 p (sepFactor p q) = 1 := by
  unfold sepFactor
  split_ifs with h1
  · have hsub : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h1
    rw [eval2_mul, eval2_C, eval2_sub, eval2_X_zero, eval2_C, inv_mul_cancel₀ hsub]
  · push Not at h1
    have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
    have hsub : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr h2
    rw [eval2_mul, eval2_C, eval2_sub, eval2_X_one, eval2_C, inv_mul_cancel₀ hsub]

lemma eval2_sepFactor_right (p q : K × K) : eval2 q (sepFactor p q) = 0 := by
  unfold sepFactor
  split_ifs
  · rw [eval2_mul, eval2_C, eval2_sub, eval2_X_zero, eval2_C, sub_self, mul_zero]
  · rw [eval2_mul, eval2_C, eval2_sub, eval2_X_one, eval2_C, sub_self, mul_zero]

/-- Lagrange interpolant `1` at `p ∈ Σ` and `0` on `Σ \ {p}`. -/
noncomputable def lagrangePoly [DecidableEq K] (pts : Finset (K × K)) (p : K × K) :
    Poly2 K :=
  ∏ q ∈ pts.erase p, sepFactor p q

lemma eval2_lagrangePoly [DecidableEq K] (pts : Finset (K × K)) {p q : K × K} (hq : q ∈ pts) :
    eval2 q (lagrangePoly pts p) = if q = p then 1 else 0 := by
  unfold lagrangePoly eval2
  rw [map_prod]
  split_ifs with hqp
  · subst hqp
    refine Finset.prod_eq_one ?_
    intro r hr
    exact eval2_sepFactor_self (Finset.ne_of_mem_erase hr).symm
  · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hqp, hq⟩) ?_
    exact eval2_sepFactor_right p q

lemma eval2_pderiv_sq (p : K × K) (i : Fin 2) (a : Poly2 K) :
    eval2 p (pderiv i (a ^ 2)) = 2 * eval2 p a * eval2 p (pderiv i a) := by
  rw [sq, pderiv_mul, eval2_add, eval2_mul, eval2_mul]
  ring

lemma eval2_eq_zero_of_mem_span_pair {f g h : Poly2 K} {p : K × K}
    (hf : eval2 p f = 0) (hg : eval2 p g = 0) (hh : h ∈ Ideal.span ({f, g} : Set (Poly2 K))) :
    eval2 p h = 0 := by
  rw [Ideal.mem_span_pair] at hh
  rcases hh with ⟨a, b, rfl⟩
  rw [eval2_add, eval2_mul, eval2_mul, hf, hg, mul_zero, mul_zero, add_zero]

/-- Affine Bezout bound for common zeros of two coprime nonzero polynomials in `K[w, v]`. -/
lemma card_common_zeros_le_bezout {f g : Poly2 K} (hf : f ≠ 0)
    (hfg : IsRelPrime f g) (pts : Finset (K × K))
    (hpts : ∀ p ∈ pts, eval2 p f = 0 ∧ eval2 p g = 0) :
    pts.card ≤ f.totalDegree * g.totalDegree := by
  classical
  let I : Ideal (Poly2 K) := Ideal.span ({f, g} : Set (Poly2 K))
  have hfI : f ∈ I := Ideal.subset_span (by simp)
  have hgI : g ∈ I := Ideal.subset_span (by simp)
  have hli : LinearIndependent K
      (fun p : pts => Ideal.Quotient.mk I (lagrangePoly pts p.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ p : pts, c p • lagrangePoly pts p.1) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hc]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact (map_smul (Ideal.Quotient.mkₐ K I) (c p) _).symm
    intro q
    have h0 : eval2 q.1 (∑ p : pts, c p • lagrangePoly pts p.1) = 0 :=
      eval2_eq_zero_of_mem_span_pair (hpts q.1 q.2).1 (hpts q.1 q.2).2 hmem
    unfold eval2 at h0
    rw [map_sum] at h0
    have hsum : (∑ p : pts, c p * eval2 q.1 (lagrangePoly pts p.1)) = 0 := by
      simpa only [eval2, eval2_smul, Algebra.smul_def, map_mul, algebraMap_eq, eval_C] using h0
    simp_rw [eval2_lagrangePoly pts q.2] at hsum
    rw [Finset.sum_eq_single q] at hsum
    · simpa using hsum
    · intro p _ hpq
      have hne : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ q))
  simpa only [Fintype.card_coe] using
    card_le_bezout_of_linearIndependent hf hfg hfI hgI (fun p : pts => lagrangePoly pts p.1)
      hli

/-- Singular-point Bezout bound: if `f, g ∈ K[w, v]` are coprime and nonzero, and every `p ∈ Σ`
is a singular zero of `f` (meaning `f(p) = ∂₀f(p) = ∂₁f(p) = 0`) and a zero of `g`, then each
point of `Σ` contributes multiplicity at least `2`, giving
`2 * Σ.card ≤ f.totalDegree * g.totalDegree`. -/
lemma two_mul_card_singular_zeros_le_bezout {f g : Poly2 K} (hf : f ≠ 0)
    (hfg : IsRelPrime f g) (pts : Finset (K × K))
    (hptsf : ∀ p ∈ pts, eval2 p f = 0 ∧ eval2 p (pderiv 0 f) = 0 ∧ eval2 p (pderiv 1 f) = 0)
    (hptsg : ∀ p ∈ pts, eval2 p g = 0) :
    2 * pts.card ≤ f.totalDegree * g.totalDegree := by
  classical
  let I : Ideal (Poly2 K) := Ideal.span ({f, g} : Set (Poly2 K))
  have hfI : f ∈ I := Ideal.subset_span (by simp)
  have hgI : g ∈ I := Ideal.subset_span (by simp)
  -- Directional derivative at `p` annihilating `(g) + m_p^2`.
  let dFun : K × K → Poly2 K → K := fun p h =>
    if eval2 p (pderiv 0 g) = 0 then eval2 p (pderiv 0 h)
    else eval2 p (pderiv 1 g) * eval2 p (pderiv 0 h) -
      eval2 p (pderiv 0 g) * eval2 p (pderiv 1 h)
  have hdFun_add : ∀ p h₁ h₂, dFun p (h₁ + h₂) = dFun p h₁ + dFun p h₂ := by
    intro p h₁ h₂
    simp only [dFun, map_add, eval2_add]
    split_ifs <;> ring
  have hpderiv_smul : ∀ (i : Fin 2) (c : K) (h : Poly2 K),
      pderiv i (c • h) = c • pderiv i h := by
    intro i c h
    rw [Algebra.smul_def, pderiv_mul, algebraMap_eq, pderiv_C, zero_mul, zero_add,
      ← algebraMap_eq, ← Algebra.smul_def]
  have hdFun_smul : ∀ p (c : K) h, dFun p (c • h) = c * dFun p h := by
    intro p c h
    simp only [dFun, hpderiv_smul, eval2_smul]
    split_ifs <;> ring
  have hdFun_sum : ∀ (s : Finset pts) p (F : pts → Poly2 K),
      dFun p (∑ x ∈ s, F x) = ∑ x ∈ s, dFun p (F x) := by
    intro s p F
    induction s using Finset.cons_induction with
    | empty => simp [dFun, eval2_zero]
    | cons x s hxs ih => rw [Finset.sum_cons, Finset.sum_cons, hdFun_add, ih]
  have hdFun_I : ∀ {p : K × K}, p ∈ pts → ∀ {h : Poly2 K}, h ∈ I →
      eval2 p h = 0 ∧ dFun p h = 0 := by
    intro p hp h hh
    rcases hptsf p hp with ⟨hfp, hf0, hf1⟩
    have hgp : eval2 p g = 0 := hptsg p hp
    refine ⟨eval2_eq_zero_of_mem_span_pair hfp hgp hh, ?_⟩
    rw [Ideal.mem_span_pair] at hh
    rcases hh with ⟨a, b, rfl⟩
    rw [hdFun_add]
    have hpa : ∀ i : Fin 2, eval2 p (pderiv i (a * f)) = 0 := by
      intro i
      rw [pderiv_mul, eval2_add, eval2_mul, eval2_mul, hfp]
      fin_cases i <;> simp [hf0, hf1]
    have hpb : ∀ i : Fin 2, eval2 p (pderiv i (b * g)) = eval2 p b * eval2 p (pderiv i g) := by
      intro i
      rw [pderiv_mul, eval2_add, eval2_mul, eval2_mul, hgp]
      ring
    simp only [dFun, hpa, hpb]
    split_ifs with hg0
    · simp [hg0]
    · ring
  -- Construct Hermite basis elements `e (p, 0), e (p, 1)` dual to `(eval2 p, dFun p)`.
  let M : K × K → Poly2 K := fun p => (lagrangePoly pts p) ^ 2
  let u : K × K → Poly2 K := fun p =>
    if eval2 p (pderiv 0 g) = 0 then X 0 - C p.1
    else C (-(eval2 p (pderiv 0 g))⁻¹) * (X 1 - C p.2)
  let e1 : K × K → Poly2 K := fun p => u p * M p
  let e0 : K × K → Poly2 K := fun p => M p - C (dFun p (M p)) * e1 p
  let basisFun : pts × Fin 2 → Poly2 K := fun pj =>
    if pj.2 = 0 then e0 pj.1.1 else e1 pj.1.1
  have hM_val : ∀ (p : K × K) {q : K × K}, q ∈ pts →
      eval2 q (M p) = if q = p then 1 else 0 := by
    intro p q hq
    simp only [M, eval2_pow, eval2_lagrangePoly pts hq]
    split_ifs <;> norm_num
  have hM_pderiv_ne : ∀ (p : K × K) {q : K × K}, q ∈ pts → q ≠ p →
      ∀ i : Fin 2, eval2 q (pderiv i (M p)) = 0 := by
    intro p q hq hqp i
    rw [eval2_pderiv_sq, eval2_lagrangePoly pts hq, if_neg hqp]
    ring
  have hu_self : ∀ p : K × K, eval2 p (u p) = 0 := by
    intro p
    simp only [u]
    split_ifs
    · rw [eval2_sub, eval2_X_zero, eval2_C, sub_self]
    · rw [eval2_mul, eval2_C, eval2_sub, eval2_X_one, eval2_C, sub_self, mul_zero]
  have he1_val : ∀ (p : K × K) {q : K × K}, q ∈ pts → eval2 q (e1 p) = 0 := by
    intro p q hq
    simp only [e1, eval2_mul, hM_val p hq]
    split_ifs with hqp
    · subst hqp; simp [hu_self]
    · simp
  have he1_dFun : ∀ (p : K × K) {q : K × K}, q ∈ pts →
      dFun q (e1 p) = if q = p then 1 else 0 := by
    intro p q hq
    have hpderiv : ∀ i : Fin 2, eval2 q (pderiv i (e1 p)) =
        if q = p then eval2 p (pderiv i (u p)) else 0 := by
      intro i
      simp only [e1, pderiv_mul, eval2_add, eval2_mul, hM_val p hq]
      split_ifs with hqp
      · subst hqp; simp [hu_self]
      · simp [hM_pderiv_ne p hq hqp i]
    split_ifs with hqp
    · subst hqp
      have hp10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : Poly2 K) = 0 := pderiv_X_of_ne (by omega)
      have hp01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : Poly2 K) = 0 := pderiv_X_of_ne (by omega)
      by_cases hg0 : eval2 q (pderiv 0 g) = 0
      · have huq : u q = X 0 - C q.1 := if_pos hg0
        simp only [dFun, if_pos hg0, hpderiv, if_true, huq, map_sub, pderiv_X_self, pderiv_C,
          sub_zero, eval2_one]
      · have huq : u q = C (-(eval2 q (pderiv 0 g))⁻¹) * (X 1 - C q.2) := if_neg hg0
        have hp0 : eval2 q (pderiv 0 (u q)) = 0 := by
          rw [huq, pderiv_mul, map_sub, hp01, pderiv_C, pderiv_C]
          simp [eval2_zero]
        have hp1 : eval2 q (pderiv 1 (u q)) = -(eval2 q (pderiv 0 g))⁻¹ := by
          rw [huq, pderiv_mul, map_sub, pderiv_X_self, pderiv_C, pderiv_C, zero_mul, zero_add,
            sub_zero, mul_one, eval2_C]
        simp only [dFun, if_neg hg0, hpderiv, if_true, hp0, hp1, mul_zero, zero_sub]
        rw [mul_neg, neg_neg, mul_inv_cancel₀ hg0]
    · simp [dFun, hpderiv, hqp]
  have he0_val : ∀ (p : K × K) {q : K × K}, q ∈ pts →
      eval2 q (e0 p) = if q = p then 1 else 0 := by
    intro p q hq
    simp [e0, eval2_sub, eval2_mul, hM_val p hq, he1_val p hq]
  have he0_dFun : ∀ (p : K × K) {q : K × K}, q ∈ pts → dFun q (e0 p) = 0 := by
    intro p q hq
    have hsub : e0 p = M p + (-dFun p (M p)) • e1 p := by
      simp [e0, sub_eq_add_neg, Algebra.smul_def, algebraMap_eq]
    rw [hsub, hdFun_add, hdFun_smul, he1_dFun p hq]
    split_ifs with hqp
    · subst hqp; ring
    · rw [mul_zero, add_zero]
      have h0' := hM_pderiv_ne p hq hqp 0
      have h1' := hM_pderiv_ne p hq hqp 1
      simp [dFun, h0', h1']
  have hli : LinearIndependent K (fun pj => Ideal.Quotient.mk I (basisFun pj)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ pj : pts × Fin 2, c pj • basisFun pj) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hc]
      refine Finset.sum_congr rfl fun pj _ => ?_
      exact (map_smul (Ideal.Quotient.mkₐ K I) (c pj) _).symm
    rintro ⟨q, j⟩
    rcases hdFun_I q.2 hmem with ⟨hval0, hd0⟩
    have hval_sum : (∑ p : pts,
        (c (p, 0) * eval2 q.1 (e0 p.1) + c (p, 1) * eval2 q.1 (e1 p.1))) = 0 := by
      rw [Fintype.sum_prod_type] at hval0
      unfold eval2 at hval0
      rw [map_sum] at hval0
      simpa only [Fin.sum_univ_two, basisFun, Fin.isValue, if_true, one_ne_zero, if_false,
        map_add, eval2, eval2_smul, Algebra.smul_def, map_mul, algebraMap_eq, eval_C] using hval0
    have hd_sum : (∑ p : pts,
        (c (p, 0) * dFun q.1 (e0 p.1) + c (p, 1) * dFun q.1 (e1 p.1))) = 0 := by
      rw [Fintype.sum_prod_type] at hd0
      rw [hdFun_sum Finset.univ q.1] at hd0
      simpa only [Fin.sum_univ_two, basisFun, Fin.isValue, if_true, one_ne_zero, if_false,
        hdFun_add, hdFun_smul] using hd0
    fin_cases j
    · simp_rw [he0_val _ q.2, he1_val _ q.2, mul_zero, add_zero] at hval_sum
      rw [Finset.sum_eq_single q] at hval_sum
      · simpa using hval_sum
      · intro p _ hpq
        have hne : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
    · simp_rw [he0_dFun _ q.2, he1_dFun _ q.2, mul_zero, zero_add] at hd_sum
      rw [Finset.sum_eq_single q] at hd_sum
      · simpa using hd_sum
      · intro p _ hpq
        have hne : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
  have hcard := card_le_bezout_of_linearIndependent hf hfg hfI hgI basisFun hli
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm] at hcard
  exact hcard

/-- Subspace of `K[w, v]` of total degree `≤ k` admits a nontrivial polynomial vanishing on any
set of strictly fewer than `(k + 1) * (k + 2) / 2` points. -/
lemma exists_nonzero_poly_vanishing {k : ℕ} (pts : Finset (K × K))
    (hcard : 2 * pts.card < (k + 1) * (k + 2)) :
    ∃ A : Poly2 K, A ≠ 0 ∧ A.totalDegree ≤ k ∧ ∀ p ∈ pts, eval2 p A = 0 := by
  let linMap : (triFinset k → K) →ₗ[K] (pts → K) :=
    { toFun := fun c p =>
        eval2 p.1 (∑ ab : triFinset k, monomial (exp2 ab.1.1 ab.1.2) (c ab))
      map_add' := fun c₁ c₂ => by
        ext p
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, eval2_add]
      map_smul' := fun r c => by
        ext p
        have h : (∑ ab : triFinset k, monomial (exp2 ab.1.1 ab.1.2) (r * c ab)) =
            r • ∑ ab : triFinset k, monomial (exp2 ab.1.1 ab.1.2) (c ab) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [smul_monomial, smul_eq_mul]
        change eval2 p.1 (∑ ab : triFinset k, monomial (exp2 ab.1.1 ab.1.2) (r * c ab)) =
          r * eval2 p.1 (∑ ab : triFinset k, monomial (exp2 ab.1.1 ab.1.2) (c ab))
        rw [h, eval2_smul] }
  have hlt : Module.finrank K (pts → K) < Module.finrank K (triFinset k → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    have htri := two_mul_card_triFinset k
    omega
  have hnotinj : ¬ Function.Injective linMap := fun hinj =>
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨c, hc0, hne⟩
  have hex : ∃ ab : triFinset k, c ab ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let A : Poly2 K := ∑ ab : triFinset k, monomial (exp2 ab.1.1 ab.1.2) (c ab)
  refine ⟨A, ?_, ?_, ?_⟩
  · rcases hex with ⟨ab, hab⟩
    intro hA0
    have hcab : coeff (exp2 ab.1.1 ab.1.2) A = 0 := by simp [hA0]
    simp only [A, coeff_sum, coeff_monomial] at hcab
    rw [Finset.sum_eq_single ab] at hcab
    · simpa using hab (by simpa using hcab)
    · intro ab' _ hne'
      rw [if_neg]
      intro heq
      rcases exp2_injective heq with ⟨h0, h1⟩
      exact hne' (Subtype.ext (Prod.ext h0 h1))
    · intro hnot; exact False.elim (hnot (Finset.mem_univ ab))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro ab _
    refine (totalDegree_monomial_le (exp2 ab.1.1 ab.1.2) (c := c ab)).trans ?_
    change (exp2 ab.1.1 ab.1.2).sum (fun _ e => e) ≤ k
    rw [exp2_sum_eq, exp2_apply_zero, exp2_apply_one]
    exact mem_triFinset.mp ab.2
  · intro p hp
    exact congrFun hc0 ⟨p, hp⟩

end FieldBezout

/-! ### Section 3. Singular-only real zero bound via complexification and conjugation -/

/-- A point `p ∈ ℝ²` is a singular zero of `H ∈ ℝ[w, v]` if `H` and both partial derivatives
vanish at `p`. -/
def IsSingularRealZero (H : Poly2 ℝ) (p : ℝ × ℝ) : Prop :=
  eval2 p H = 0 ∧ eval2 p (pderiv 0 H) = 0 ∧ eval2 p (pderiv 1 H) = 0

/-- A point `p ∈ ℝ²` is a smooth real zero of `H ∈ ℝ[w, v]` if `H(p) = 0` and at least one
partial derivative is nonzero at `p`. -/
def IsSmoothRealZero (H : Poly2 ℝ) (p : ℝ × ℝ) : Prop :=
  eval2 p H = 0 ∧ (eval2 p (pderiv 0 H) ≠ 0 ∨ eval2 p (pderiv 1 H) ≠ 0)

/-- Complexification `ℝ[w, v] →+* ℂ[w, v]`. -/
noncomputable def toComplexPoly : Poly2 ℝ →+* Poly2 ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ)

/-- Coefficientwise complex conjugation `ℂ[w, v] →+* ℂ[w, v]`. -/
noncomputable def conjPoly : Poly2 ℂ →+* Poly2 ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

/-- Coefficientwise real part `ℂ[w, v] → ℝ[w, v]`. -/
noncomputable def rePoly (P : Poly2 ℂ) : Poly2 ℝ :=
  ∑ s ∈ P.support, monomial s (coeff s P).re

lemma coeff_rePoly (P : Poly2 ℂ) (s : Fin 2 →₀ ℕ) :
    coeff s (rePoly P) = (coeff s P).re := by
  unfold rePoly
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; exact if_neg hts
    · intro hnot; exact False.elim (hnot hs)
  · have hz : ∑ x ∈ P.support, (if x = s then (coeff x P).re else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => if_neg fun hts => hs (by rwa [← hts])
    rw [hz, notMem_support_iff.mp hs, Complex.zero_re]

lemma conjPoly_conjPoly (P : Poly2 ℂ) : conjPoly (conjPoly P) = P := by
  unfold conjPoly
  rw [map_map, RingHomCompTriple.comp_eq, map_id]

lemma conjPoly_toComplexPoly (H : Poly2 ℝ) : conjPoly (toComplexPoly H) = toComplexPoly H := by
  ext s
  simp [conjPoly, toComplexPoly, coeff_map]

lemma totalDegree_toComplexPoly (H : Poly2 ℝ) :
    (toComplexPoly H).totalDegree = H.totalDegree := by
  have hsup : (toComplexPoly H).support = H.support :=
    support_map_of_injective H Complex.ofReal_injective
  simp only [totalDegree, hsup]

lemma totalDegree_conjPoly (P : Poly2 ℂ) : (conjPoly P).totalDegree = P.totalDegree := by
  have hsup : (conjPoly P).support = P.support :=
    support_map_of_injective P (starRingEnd ℂ).injective
  simp only [totalDegree, hsup]

lemma toComplexPoly_ne_zero {H : Poly2 ℝ} (hH : H ≠ 0) : toComplexPoly H ≠ 0 := by
  intro h0
  apply hH
  ext s
  have hs : coeff s (toComplexPoly H) = 0 := by simp [h0]
  simpa [toComplexPoly, coeff_map] using hs

lemma toComplexPoly_rePoly_of_conj {P : Poly2 ℂ} (hP : conjPoly P = P) :
    toComplexPoly (rePoly P) = P := by
  ext s
  have hs : star (coeff s P) = coeff s P := by
    simpa [conjPoly, coeff_map] using congrArg (coeff s) hP
  have him : (coeff s P).im = 0 := by
    have := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [toComplexPoly, coeff_map, coeff_rePoly]
  apply Complex.ext <;> simp [him]

lemma rePoly_toComplexPoly (H : Poly2 ℝ) : rePoly (toComplexPoly H) = H := by
  ext s
  simp [coeff_rePoly, toComplexPoly, coeff_map]

lemma rePoly_toComplexPoly_mul (A : Poly2 ℝ) (B : Poly2 ℂ) :
    rePoly (toComplexPoly A * B) = A * rePoly B := by
  ext s
  rw [coeff_rePoly, coeff_mul, coeff_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [coeff_rePoly, toComplexPoly, coeff_map, Algebra.algebraMap_eq_smul_one]
  simp [Complex.mul_re]

lemma eval2_toComplexPoly (p : ℝ × ℝ) (H : Poly2 ℝ) :
    eval2 (K := ℂ) ((p.1 : ℂ), (p.2 : ℂ)) (toComplexPoly H) = ((eval2 (K := ℝ) p H : ℝ) : ℂ) := by
  induction H using MvPolynomial.induction_on with
  | C r =>
    rw [toComplexPoly, map_C, eval2_C, eval2_C, Algebra.algebraMap_eq_smul_one]
    simp
  | add f g hf hg =>
    rw [map_add, eval2_add, eval2_add, hf, hg, Complex.ofReal_add]
  | mul_X f i hf =>
    fin_cases i
    · change eval2 (K := ℂ) ((p.1 : ℂ), (p.2 : ℂ)) (toComplexPoly (f * X 0)) =
        ((eval2 (K := ℝ) p (f * X 0) : ℝ) : ℂ)
      rw [map_mul, toComplexPoly, map_X, ← toComplexPoly, eval2_mul, eval2_mul, hf,
        eval2_X_zero, eval2_X_zero, Complex.ofReal_mul]
    · change eval2 (K := ℂ) ((p.1 : ℂ), (p.2 : ℂ)) (toComplexPoly (f * X 1)) =
        ((eval2 (K := ℝ) p (f * X 1) : ℝ) : ℂ)
      rw [map_mul, toComplexPoly, map_X, ← toComplexPoly, eval2_mul, eval2_mul, hf,
        eval2_X_one, eval2_X_one, Complex.ofReal_mul]

lemma pderiv_toComplexPoly (i : Fin 2) (H : Poly2 ℝ) :
    pderiv i (toComplexPoly H) = toComplexPoly (pderiv i H) := by
  ext s
  simp [toComplexPoly, coeff_map, coeff_pderiv]

lemma eval2_conjPoly_real (p : ℝ × ℝ) (P : Poly2 ℂ) :
    eval2 ((p.1 : ℂ), (p.2 : ℂ)) (conjPoly P) =
      star (eval2 ((p.1 : ℂ), (p.2 : ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [conjPoly, eval2_C]
  | add f g hf hg => simp [map_add, eval2_add, hf, hg]
  | mul_X f i hf =>
    fin_cases i
    · change eval2 ((p.1 : ℂ), (p.2 : ℂ)) (conjPoly (f * X 0)) =
        star (eval2 ((p.1 : ℂ), (p.2 : ℂ)) (f * X 0))
      rw [map_mul, conjPoly, map_X, ← conjPoly, eval2_mul, eval2_mul, star_mul, hf,
        eval2_X_zero, Complex.star_def, Complex.conj_ofReal]
      exact mul_comm _ _
    · change eval2 ((p.1 : ℂ), (p.2 : ℂ)) (conjPoly (f * X 1)) =
        star (eval2 ((p.1 : ℂ), (p.2 : ℂ)) (f * X 1))
      rw [map_mul, conjPoly, map_X, ← conjPoly, eval2_mul, eval2_mul, star_mul, hf,
        eval2_X_one, Complex.star_def, Complex.conj_ofReal]
      exact mul_comm _ _

lemma irreducible_conjPoly {G : Poly2 ℂ} (hG : Irreducible G) : Irreducible (conjPoly G) := by
  refine ⟨?_, ?_⟩
  · intro hu
    apply hG.not_isUnit
    rw [← conjPoly_conjPoly G]
    exact hu.map conjPoly
  · intro a b hab
    have hab' : G = conjPoly a * conjPoly b := by
      rw [← conjPoly_conjPoly G, hab, map_mul]
    rcases hG.isUnit_or_isUnit hab' with ha | hb
    · left; rw [← conjPoly_conjPoly a]; exact ha.map conjPoly
    · right; rw [← conjPoly_conjPoly b]; exact hb.map conjPoly

/-- Degree-`1` polynomial has no singular real zeros. -/
lemma singular_card_deg_one {H : Poly2 ℝ} (hdeg : H.totalDegree = 1) (pts : Finset (ℝ × ℝ))
    (hpts : ∀ p ∈ pts, IsSingularRealZero H p) : pts.card = 0 := by
  let c := coeff (exp2 0 0) H
  let a := coeff (exp2 1 0) H
  let b := coeff (exp2 0 1) H
  have hH_eq : H = C c + C a * X 0 + C b * X 1 := by
    classical
    ext s
    have h00 : exp2 0 0 = 0 := by ext i; fin_cases i <;> simp [exp2]
    have hC : coeff s (C c : Poly2 ℝ) = if s = exp2 0 0 then c else 0 := by
      rw [h00, coeff_C]
      by_cases hs : s = 0
      · simp [hs]
      · have hs' : (0 : Fin 2 →₀ ℕ) ≠ s := Ne.symm hs
        simp [hs, hs']
    have hX0 : coeff s (C a * X 0 : Poly2 ℝ) = if s = exp2 1 0 then a else 0 := by
      rw [coeff_C_mul, X, coeff_monomial]
      have h1 : Finsupp.single (0 : Fin 2) 1 = exp2 1 0 := by simp [exp2]
      rw [h1]
      by_cases hs : s = exp2 1 0
      · simp [hs]
      · have hs' : exp2 1 0 ≠ s := Ne.symm hs
        simp [hs, hs']
    have hX1 : coeff s (C b * X 1 : Poly2 ℝ) = if s = exp2 0 1 then b else 0 := by
      rw [coeff_C_mul, X, coeff_monomial]
      have h1 : Finsupp.single (1 : Fin 2) 1 = exp2 0 1 := by simp [exp2]
      rw [h1]
      by_cases hs : s = exp2 0 1
      · simp [hs]
      · have hs' : exp2 0 1 ≠ s := Ne.symm hs
        simp [hs, hs']
    rw [coeff_add, coeff_add, hC, hX0, hX1]
    by_cases hle : s 0 + s 1 ≤ 1
    · by_cases hs0 : s 0 = 0
      · by_cases hs1 : s 1 = 0
        · have hs : s = exp2 0 0 := by rw [← exp2_eta s, hs0, hs1]
          have h01 : exp2 0 0 ≠ exp2 1 0 := fun h => by have := (exp2_injective h).1; omega
          have h02 : exp2 0 0 ≠ exp2 0 1 := fun h => by have := (exp2_injective h).2; omega
          rw [hs, if_pos rfl, if_neg h01, if_neg h02, add_zero, add_zero]
        · have hs1' : s 1 = 1 := by omega
          have hs : s = exp2 0 1 := by rw [← exp2_eta s, hs0, hs1']
          have h20 : exp2 0 1 ≠ exp2 0 0 := fun h => by have := (exp2_injective h).2; omega
          have h21 : exp2 0 1 ≠ exp2 1 0 := fun h => by have := (exp2_injective h).1; omega
          rw [hs, if_neg h20, if_neg h21, if_pos rfl, zero_add, zero_add]
      · have hs0' : s 0 = 1 := by omega
        have hs1' : s 1 = 0 := by omega
        have hs : s = exp2 1 0 := by rw [← exp2_eta s, hs0', hs1']
        have h10 : exp2 1 0 ≠ exp2 0 0 := fun h => by have := (exp2_injective h).1; omega
        have h12 : exp2 1 0 ≠ exp2 0 1 := fun h => by have := (exp2_injective h).1; omega
        rw [hs, if_neg h10, if_pos rfl, if_neg h12, zero_add, add_zero]
    · have hnot : s ∉ H.support := fun hs => hle ((exp2_le_totalDegree hs).trans hdeg.le)
      have hne0 : s ≠ exp2 0 0 := fun h => hle (by simp [h, exp2_apply_zero, exp2_apply_one])
      have hne1 : s ≠ exp2 1 0 := fun h => hle (by simp [h, exp2_apply_zero, exp2_apply_one])
      have hne2 : s ≠ exp2 0 1 := fun h => hle (by simp [h, exp2_apply_zero, exp2_apply_one])
      rw [notMem_support_iff.mp hnot, if_neg hne0, if_neg hne1, if_neg hne2, add_zero, add_zero]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨ha, hb⟩
    rw [ha, hb] at hH_eq
    simp only [map_zero, zero_mul, add_zero] at hH_eq
    rw [hH_eq, totalDegree_C] at hdeg
    omega
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases hpts p hp with ⟨_, hp0, hp1⟩
  have hp10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : Poly2 ℝ) = 0 := pderiv_X_of_ne (by omega)
  have hp01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : Poly2 ℝ) = 0 := pderiv_X_of_ne (by omega)
  have hda : eval2 p (pderiv 0 H) = a := by
    rw [hH_eq, map_add, map_add, pderiv_C, pderiv_mul, pderiv_mul, pderiv_C, pderiv_C,
      pderiv_X_self, hp01]
    simp [eval2_C]
  have hdb : eval2 p (pderiv 1 H) = b := by
    rw [hH_eq, map_add, map_add, pderiv_C, pderiv_mul, pderiv_mul, pderiv_C, pderiv_C,
      pderiv_X_self, hp10]
    simp [eval2_C]
  rw [hda] at hp0
  rw [hdb] at hp1
  exact hab.elim (fun h => h hp0) (fun h => h hp1)

/-- Coordinate tuple of an affine endomorphism of `ℝ[w, v]`. -/
noncomputable def affFun (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ) : Fin 2 → Poly2 ℝ :=
  Fin.cases (C a₀ + C b₀ * X 0 + C c₀ * X 1) (fun _ => C a₁ + C b₁ * X 0 + C c₁ * X 1)

/-- Any affine endomorphism of `ℝ[w, v]` does not increase `totalDegree`. -/
lemma totalDegree_affine_aeval_le (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ) (P : Poly2 ℝ) :
    (MvPolynomial.aeval (affFun a₀ b₀ c₀ a₁ b₁ c₁) P).totalDegree ≤ P.totalDegree := by
  have hlin : ∀ a b c : ℝ, (C a + C b * X 0 + C c * X 1 : Poly2 ℝ).totalDegree ≤ 1 := by
    intro a b c
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
  have hg0 : affFun a₀ b₀ c₀ a₁ b₁ c₁ 0 = C a₀ + C b₀ * X 0 + C c₀ * X 1 := rfl
  have hg1 : affFun a₀ b₀ c₀ a₁ b₁ c₁ 1 = C a₁ + C b₁ * X 0 + C c₁ * X 1 := rfl
  conv_lhs => rw [← support_sum_monomial_coeff P, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro s hs
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
    Fin.prod_univ_two, hg0, hg1]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h0 := (totalDegree_pow _ (s 0)).trans (Nat.mul_le_mul_left (s 0) (hlin a₀ b₀ c₀))
  have h1' := (totalDegree_pow _ (s 1)).trans (Nat.mul_le_mul_left (s 1) (hlin a₁ b₁ c₁))
  have htot := exp2_le_totalDegree hs
  omega

/-- Invertible affine change of coordinates mapping the line through `p ≠ q` to `X 1 = 0`. -/
lemma exists_affineEquiv_line {p q : ℝ × ℝ} (hpq : p ≠ q) (H : Poly2 ℝ) :
    ∃ ψ : Poly2 ℝ ≃ₐ[ℝ] Poly2 ℝ,
      (ψ H).totalDegree = H.totalDegree ∧
      MvPolynomial.aeval (Fin.cases Polynomial.X (fun _ => (0 : Polynomial ℝ))) (ψ H) =
        MvPolynomial.aeval (Fin.cases
          (Polynomial.C p.1 + Polynomial.C (q.1 - p.1) * Polynomial.X)
          (fun _ => Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X)) H := by
  let ev0 : Poly2 ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (Fin.cases Polynomial.X (fun _ => (0 : Polynomial ℝ)))
  let φ : Poly2 ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (Fin.cases
      (Polynomial.C p.1 + Polynomial.C (q.1 - p.1) * Polynomial.X)
      (fun _ => Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X))
  have hev0_0 : ev0 (X 0) = Polynomial.X := aeval_X _ 0
  have hev0_1 : ev0 (X 1) = 0 := aeval_X _ 1
  have hφ_0 : φ (X 0) = Polynomial.C p.1 + Polynomial.C (q.1 - p.1) * Polynomial.X := aeval_X _ 0
  have hφ_1 : φ (X 1) = Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X := aeval_X _ 1
  have haeval_C_poly : ∀ (f : Poly2 ℝ →ₐ[ℝ] Poly2 ℝ) (r : ℝ), f (C r) = C r := fun f r => by
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  have haeval_C_uni : ∀ (f : Poly2 ℝ →ₐ[ℝ] Polynomial ℝ) (r : ℝ), f (C r) = Polynomial.C r :=
    fun f r => by rw [← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]
  by_cases h1ne : q.1 ≠ p.1
  · have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr h1ne
    let d1 := q.1 - p.1
    let d2 := q.2 - p.2
    let fwd : Poly2 ℝ →ₐ[ℝ] Poly2 ℝ := MvPolynomial.aeval (affFun p.1 d1 0 p.2 d2 1)
    let bwd : Poly2 ℝ →ₐ[ℝ] Poly2 ℝ := MvPolynomial.aeval
      (affFun (-(d1⁻¹ * p.1)) d1⁻¹ 0 (-p.2 + d2 * d1⁻¹ * p.1) (-(d2 * d1⁻¹)) 1)
    have hf0 : fwd (X 0) = C p.1 + C d1 * X 0 := by
      have h : fwd (X 0) = C p.1 + C d1 * X 0 + C 0 * X 1 := aeval_X _ 0
      rw [h, map_zero, zero_mul, add_zero]
    have hf1 : fwd (X 1) = C p.2 + C d2 * X 0 + X 1 := by
      have h : fwd (X 1) = C p.2 + C d2 * X 0 + C 1 * X 1 := aeval_X _ 1
      rw [h, map_one, one_mul]
    have hb0 : bwd (X 0) = C (-(d1⁻¹ * p.1)) + C d1⁻¹ * X 0 := by
      have h : bwd (X 0) = C (-(d1⁻¹ * p.1)) + C d1⁻¹ * X 0 + C 0 * X 1 := aeval_X _ 0
      rw [h, map_zero, zero_mul, add_zero]
    have hb1 : bwd (X 1) = C (-p.2 + d2 * d1⁻¹ * p.1) + C (-(d2 * d1⁻¹)) * X 0 + X 1 := by
      have h : bwd (X 1) = C (-p.2 + d2 * d1⁻¹ * p.1) + C (-(d2 * d1⁻¹)) * X 0 + C 1 * X 1 :=
        aeval_X _ 1
      rw [h, map_one, one_mul]
    have hbf : bwd.comp fwd = AlgHom.id ℝ (Poly2 ℝ) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change bwd (fwd (X 0)) = X 0
        have hc : d1 * -(d1⁻¹ * p.1) = -p.1 := by
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
        rw [hf0, map_add, map_mul, haeval_C_poly, haeval_C_poly, hb0, mul_add, ← mul_assoc,
          ← C_mul, ← C_mul, hc, mul_inv_cancel₀ hd, map_neg, map_one]; ring
      · change bwd (fwd (X 1)) = X 1
        have hc1 : d2 * -(d1⁻¹ * p.1) = -(d2 * d1⁻¹ * p.1) := by ring
        rw [hf1, map_add, map_add, map_mul, haeval_C_poly, haeval_C_poly, hb0, hb1, mul_add,
          ← mul_assoc, ← C_mul, ← C_mul, hc1]
        simp only [map_add, map_neg]
        ring
    have hfb : fwd.comp bwd = AlgHom.id ℝ (Poly2 ℝ) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change fwd (bwd (X 0)) = X 0
        rw [hb0, map_add, map_mul, haeval_C_poly, haeval_C_poly, hf0, mul_add, ← mul_assoc,
          ← C_mul, ← C_mul, inv_mul_cancel₀ hd]
        simp only [map_neg, map_one]; ring
      · change fwd (bwd (X 1)) = X 1
        have hc2 : -(d2 * d1⁻¹) * d1 = -d2 := by
          rw [neg_mul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
        have hc1 : -(d2 * d1⁻¹) * p.1 = -(d2 * d1⁻¹ * p.1) := by ring
        rw [hb1, map_add, map_add, map_mul, haeval_C_poly, haeval_C_poly, hf0, hf1, mul_add,
          ← mul_assoc, ← C_mul, ← C_mul, hc1, hc2]
        simp only [map_add, map_neg]; ring
    refine ⟨AlgEquiv.ofAlgHom fwd bwd hfb hbf, le_antisymm ?_ ?_, ?_⟩
    · exact totalDegree_affine_aeval_le p.1 d1 0 p.2 d2 1 H
    · have hle : (bwd (fwd H)).totalDegree ≤ (fwd H).totalDegree :=
        totalDegree_affine_aeval_le (-(d1⁻¹ * p.1)) d1⁻¹ 0
          (-p.2 + d2 * d1⁻¹ * p.1) (-(d2 * d1⁻¹)) 1 (fwd H)
      have hid : bwd (fwd H) = H := AlgHom.congr_fun hbf H
      rw [hid] at hle
      exact hle
    · change (ev0.comp fwd) H = φ H
      congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change ev0 (fwd (X 0)) = φ (X 0)
        rw [hf0, hφ_0, map_add, map_mul, haeval_C_uni, haeval_C_uni, hev0_0]
      · change ev0 (fwd (X 1)) = φ (X 1)
        rw [hf1, hφ_1, map_add, map_add, map_mul, haeval_C_uni, haeval_C_uni, hev0_0, hev0_1,
          add_zero]
  · push Not at h1ne
    have h2ne : q.2 ≠ p.2 := fun h2 => hpq (Prod.ext h1ne.symm h2.symm)
    have hd : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr h2ne
    let d2 := q.2 - p.2
    let fwd : Poly2 ℝ →ₐ[ℝ] Poly2 ℝ := MvPolynomial.aeval (affFun p.1 0 1 p.2 d2 0)
    let bwd : Poly2 ℝ →ₐ[ℝ] Poly2 ℝ := MvPolynomial.aeval
      (affFun (-(d2⁻¹ * p.2)) 0 d2⁻¹ (-p.1) 1 0)
    have hf0 : fwd (X 0) = C p.1 + X 1 := by
      have h : fwd (X 0) = C p.1 + C 0 * X 0 + C 1 * X 1 := aeval_X _ 0
      rw [h, map_zero, map_one, zero_mul, one_mul, add_zero]
    have hf1 : fwd (X 1) = C p.2 + C d2 * X 0 := by
      have h : fwd (X 1) = C p.2 + C d2 * X 0 + C 0 * X 1 := aeval_X _ 1
      rw [h, map_zero, zero_mul, add_zero]
    have hb0 : bwd (X 0) = C (-(d2⁻¹ * p.2)) + C d2⁻¹ * X 1 := by
      have h : bwd (X 0) = C (-(d2⁻¹ * p.2)) + C 0 * X 0 + C d2⁻¹ * X 1 := aeval_X _ 0
      rw [h, map_zero, zero_mul, add_zero]
    have hb1 : bwd (X 1) = C (-p.1) + X 0 := by
      have h : bwd (X 1) = C (-p.1) + C 1 * X 0 + C 0 * X 1 := aeval_X _ 1
      rw [h, map_zero, map_one, zero_mul, one_mul, add_zero]
    have hbf : bwd.comp fwd = AlgHom.id ℝ (Poly2 ℝ) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change bwd (fwd (X 0)) = X 0
        rw [hf0, map_add, haeval_C_poly, hb1, map_neg]; ring
      · change bwd (fwd (X 1)) = X 1
        have hc : d2 * -(d2⁻¹ * p.2) = -p.2 := by
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
        rw [hf1, map_add, map_mul, haeval_C_poly, haeval_C_poly, hb0, mul_add, ← mul_assoc,
          ← C_mul, ← C_mul, hc, mul_inv_cancel₀ hd, map_neg, map_one]; ring
    have hfb : fwd.comp bwd = AlgHom.id ℝ (Poly2 ℝ) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change fwd (bwd (X 0)) = X 0
        rw [hb0, map_add, map_mul, haeval_C_poly, haeval_C_poly, hf1, mul_add, ← mul_assoc,
          ← C_mul, ← C_mul, inv_mul_cancel₀ hd, map_neg, map_one]; ring
      · change fwd (bwd (X 1)) = X 1
        rw [hb1, map_add, haeval_C_poly, hf0, map_neg]; ring
    refine ⟨AlgEquiv.ofAlgHom fwd bwd hfb hbf, le_antisymm ?_ ?_, ?_⟩
    · exact totalDegree_affine_aeval_le p.1 0 1 p.2 d2 0 H
    · have hle : (bwd (fwd H)).totalDegree ≤ (fwd H).totalDegree :=
        totalDegree_affine_aeval_le (-(d2⁻¹ * p.2)) 0 d2⁻¹ (-p.1) 1 0 (fwd H)
      have hid : bwd (fwd H) = H := AlgHom.congr_fun hbf H
      rw [hid] at hle
      exact hle
    · change (ev0.comp fwd) H = φ H
      congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change ev0 (fwd (X 0)) = φ (X 0)
        rw [hf0, hφ_0, map_add, haeval_C_uni, hev0_1, add_zero, h1ne, sub_self, map_zero,
          zero_mul, add_zero]
      · change ev0 (fwd (X 1)) = φ (X 1)
        rw [hf1, hφ_1, map_add, map_mul, haeval_C_uni, haeval_C_uni, hev0_0]

/-- Irreducible degree-`2` polynomial has at most one singular real zero. -/
lemma singular_card_deg_two {H : Poly2 ℝ} (hirr : Irreducible H) (hdeg : H.totalDegree = 2)
    (pts : Finset (ℝ × ℝ)) (hpts : ∀ p ∈ pts, IsSingularRealZero H p) :
    pts.card ≤ 1 := by
  by_contra hgt
  have h1 : 1 < pts.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨p, hp, q, hq, hpq⟩
  let φ : Poly2 ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (Fin.cases
      (Polynomial.C p.1 + Polynomial.C (q.1 - p.1) * Polynomial.X)
      (fun _ => Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X))
  have hφ_deg : ∀ P : Poly2 ℝ, (φ P).natDegree ≤ P.totalDegree := by
    intro P
    conv_lhs => rw [← support_sum_monomial_coeff P, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le ?_)
    intro s hs
    have hmon : φ (monomial s (coeff s P)) = Polynomial.C (coeff s P) *
        ((Polynomial.C p.1 + Polynomial.C (q.1 - p.1) * Polynomial.X) ^ s 0 *
         (Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X) ^ s 1) := by
      change aeval _ (monomial s (coeff s P)) = _
      rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_two]
      rfl
    have hlin_deg : ∀ a b : ℝ,
        (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
      intro a b
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le b Polynomial.X).trans (by simp)
    have hnd : (φ (monomial s (coeff s P))).natDegree = _ := congrArg Polynomial.natDegree hmon
    refine (le_of_eq hnd).trans ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h0 := (Polynomial.natDegree_pow_le (n := s 0)).trans
      (Nat.mul_le_mul_left (s 0) (hlin_deg p.1 (q.1 - p.1)))
    have h1' := (Polynomial.natDegree_pow_le (n := s 1)).trans
      (Nat.mul_le_mul_left (s 1) (hlin_deg p.2 (q.2 - p.2)))
    have htot := exp2_le_totalDegree hs
    omega
  have hφ_eval0 : ∀ P : Poly2 ℝ, (φ P).eval 0 = eval2 p P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp [φ, eval2_C]
    | add f g hf hg => simp [map_add, eval2_add, hf, hg]
    | mul_X f i hf =>
      fin_cases i
      · change (φ (f * X 0)).eval 0 = eval2 p (f * X 0)
        rw [map_mul, Polynomial.eval_mul, eval2_mul, hf, eval2_X_zero]; simp [φ]
      · change (φ (f * X 1)).eval 0 = eval2 p (f * X 1)
        have h1' : φ (X 1) = Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X := by
          simp [φ]; rfl
        rw [map_mul, Polynomial.eval_mul, eval2_mul, hf, eval2_X_one, h1']; simp
  have hφ_eval1 : ∀ P : Poly2 ℝ, (φ P).eval 1 = eval2 q P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp [φ, eval2_C]
    | add f g hf hg => simp [map_add, eval2_add, hf, hg]
    | mul_X f i hf =>
      fin_cases i
      · change (φ (f * X 0)).eval 1 = eval2 q (f * X 0)
        rw [map_mul, Polynomial.eval_mul, eval2_mul, hf, eval2_X_zero]; simp [φ]
      · change (φ (f * X 1)).eval 1 = eval2 q (f * X 1)
        have h1' : φ (X 1) = Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X := by
          simp [φ]; rfl
        rw [map_mul, Polynomial.eval_mul, eval2_mul, hf, eval2_X_one, h1']; simp
  have hφ_deriv : ∀ P : Poly2 ℝ, Polynomial.derivative (φ P) =
      Polynomial.C (q.1 - p.1) * φ (pderiv 0 P) +
      Polynomial.C (q.2 - p.2) * φ (pderiv 1 P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add f g hf hg => simp only [map_add, hf, hg]; ring
    | mul_X f i hf =>
      fin_cases i
      · change Polynomial.derivative (φ (f * X 0)) =
          Polynomial.C (q.1 - p.1) * φ (pderiv 0 (f * X 0)) +
          Polynomial.C (q.2 - p.2) * φ (pderiv 1 (f * X 0))
        have hdX : Polynomial.derivative (φ (X 0)) = Polynomial.C (q.1 - p.1) := by simp [φ]
        have hp10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : Poly2 ℝ) = 0 :=
          pderiv_X_of_ne (by omega)
        rw [map_mul, Polynomial.derivative_mul, hf, hdX, pderiv_mul, pderiv_mul,
          pderiv_X_self, hp10]
        simp only [mul_one, mul_zero, add_zero, map_add, map_mul]
        ring
      · change Polynomial.derivative (φ (f * X 1)) =
          Polynomial.C (q.1 - p.1) * φ (pderiv 0 (f * X 1)) +
          Polynomial.C (q.2 - p.2) * φ (pderiv 1 (f * X 1))
        have hφX1 : φ (X 1) = Polynomial.C p.2 + Polynomial.C (q.2 - p.2) * Polynomial.X := by
          simp [φ]; rfl
        have hdX : Polynomial.derivative (φ (X 1)) = Polynomial.C (q.2 - p.2) := by
          rw [hφX1]; simp
        have hp01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : Poly2 ℝ) = 0 :=
          pderiv_X_of_ne (by omega)
        rw [map_mul, Polynomial.derivative_mul, hf, hdX, pderiv_mul, pderiv_mul,
          pderiv_X_self, hp01]
        simp only [mul_one, mul_zero, add_zero, map_add, map_mul]
        ring
  rcases hpts p hp with ⟨hpH, hp0, hp1⟩
  rcases hpts q hq with ⟨hqH, hq0, hq1⟩
  let h : Polynomial ℝ := φ H
  have hh_deg : h.natDegree ≤ 2 := (hφ_deg H).trans hdeg.le
  have hdvd_sq : ∀ r : ℝ, h.eval r = 0 → (Polynomial.derivative h).eval r = 0 →
      (Polynomial.X - Polynomial.C r) ^ 2 ∣ h := by
    intro r hr0 hr1
    rcases Polynomial.dvd_iff_isRoot.mpr hr0 with ⟨g, hg⟩
    have hdg : (Polynomial.derivative h).eval r = g.eval r := by
      rw [hg, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
      simp
    rw [hdg] at hr1
    rcases Polynomial.dvd_iff_isRoot.mpr hr1 with ⟨k, hk⟩
    exact ⟨k, by rw [hg, hk, sq, mul_assoc]⟩
  have hd0 : (Polynomial.X - Polynomial.C 0) ^ 2 ∣ h := by
    refine hdvd_sq 0 (by simpa [h, hφ_eval0] using hpH) ?_
    simp [h, hφ_deriv, hφ_eval0, hp0, hp1]
  have hd1 : (Polynomial.X - Polynomial.C 1) ^ 2 ∣ h := by
    refine hdvd_sq 1 (by simpa [h, hφ_eval1] using hqH) ?_
    simp [h, hφ_deriv, hφ_eval1, hq0, hq1]
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2)
      ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2) := by
    refine IsCoprime.pow ⟨1, -1, ?_⟩
    simp only [map_zero, sub_zero, map_one]
    ring
  have hdvd4 : (Polynomial.X - Polynomial.C 0) ^ 2 * (Polynomial.X - Polynomial.C 1) ^ 2 ∣ h :=
    hcop.mul_dvd hd0 hd1
  have hh0 : h = 0 := by
    by_contra hne
    rcases hdvd4 with ⟨k, hk⟩
    have hp4_ne :
        ((Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 *
          (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 0))
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
    have hk_ne : k ≠ 0 := fun hk0 => hne (by rw [hk, hk0, mul_zero])
    have hdeg4 : ((Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 *
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2).natDegree = 4 := by
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 0))
          (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)),
        Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hle4 : 4 ≤ h.natDegree := by
      rw [hk, Polynomial.natDegree_mul hp4_ne hk_ne, hdeg4]
      omega
    omega
  rcases exists_affineEquiv_line hpq H with ⟨ψ, hψ_deg, hψ_zero⟩
  let H' : Poly2 ℝ := ψ H
  have hH'_irr : Irreducible H' :=
    (MulEquiv.irreducible_iff ψ.toRingEquiv.toMulEquiv).mpr hirr
  have hH'_deg : H'.totalDegree = 2 := hψ_deg.trans hdeg
  have hψ_zero' :
      MvPolynomial.aeval (Fin.cases Polynomial.X (fun _ => (0 : Polynomial ℝ))) H' = 0 :=
    hψ_zero.trans hh0
  let evFun : Fin 2 → Polynomial ℝ := Fin.cases Polynomial.X (fun _ => (0 : Polynomial ℝ))
  have hev0 : evFun 0 = Polynomial.X := rfl
  have hev1 : evFun 1 = 0 := rfl
  have hcoeff_k0 : ∀ k : ℕ, coeff (exp2 k 0) H' = 0 := by
    intro k
    have hc : (MvPolynomial.aeval evFun H').coeff k = 0 := by
      rw [hψ_zero', Polynomial.coeff_zero]
    rw [← support_sum_monomial_coeff H', map_sum, Polynomial.finsetSum_coeff] at hc
    have hterm : ∀ s : Fin 2 →₀ ℕ,
        (MvPolynomial.aeval evFun (monomial s (coeff s H'))).coeff k =
          if s = exp2 k 0 then coeff s H' else 0 := by
      intro s
      rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_two, hev0, hev1]
      by_cases hs1 : s 1 = 0
      · rw [hs1, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hs0 : s 0 = k
        · have hseq : s = exp2 k 0 := by rw [← exp2_eta s, hs0, hs1]
          rw [if_pos hs0.symm, if_pos hseq, mul_one]
        · have hsne : s ≠ exp2 k 0 := fun h => hs0 (by simp [h, exp2_apply_zero])
          rw [if_neg (Ne.symm hs0), if_neg hsne, mul_zero]
      · have hsne : s ≠ exp2 k 0 := fun h => hs1 (by simp [h, exp2_apply_one])
        rw [zero_pow hs1, mul_zero, mul_zero, Polynomial.coeff_zero, if_neg hsne]
    simp_rw [hterm] at hc
    by_cases hmem : exp2 k 0 ∈ H'.support
    · rw [Finset.sum_eq_single (exp2 k 0)] at hc
      · simpa using hc
      · intro s _ hs; exact if_neg hs
      · intro hnot; exact False.elim (hnot hmem)
    · exact notMem_support_iff.mp hmem
  let L : Poly2 ℝ := ∑ s ∈ H'.support, monomial (exp2 (s 0) (s 1 - 1)) (coeff s H')
  have hfact : H' = X 1 * L := by
    unfold L
    rw [Finset.mul_sum]
    conv_lhs => rw [← support_sum_monomial_coeff H']
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hs1 : 1 ≤ s 1 := by
      by_contra h0
      have hs10 : s 1 = 0 := by omega
      have hseq : s = exp2 (s 0) 0 := by conv_lhs => rw [← exp2_eta s]; rw [hs10]
      exact mem_support_iff.mp hs (hseq ▸ hcoeff_k0 (s 0))
    rw [X, monomial_mul, one_mul]
    congr 1
    have h1 : Finsupp.single (1 : Fin 2) 1 = exp2 0 1 := by simp [exp2]
    rw [h1, ← exp2_add, zero_add, show 1 + (s 1 - 1) = s 1 by omega, exp2_eta]
  have hX1_ne : (X 1 : Poly2 ℝ) ≠ 0 := X_ne_zero 1
  have hL_ne : L ≠ 0 := fun h0 => hH'_irr.ne_zero (by rw [hfact, h0, mul_zero])
  have hL_deg : L.totalDegree = 1 := by
    have htot := totalDegree_mul_eq hX1_ne hL_ne
    rw [← hfact, hH'_deg, totalDegree_X] at htot
    omega
  rcases hH'_irr.isUnit_or_isUnit hfact with huX | huL
  · rcases isUnit_iff_eq_C_ne_zero.mp huX with ⟨c, _, hc⟩
    have := congrArg totalDegree hc
    simp at this
  · rcases isUnit_iff_eq_C_ne_zero.mp huL with ⟨c, _, hc⟩
    rw [hc, totalDegree_C] at hL_deg
    omega

/-- Singular real zero bound for any irreducible `H ∈ ℝ[w, v]`:
`2 * pts.card ≤ H.totalDegree * (H.totalDegree - 1)`. -/
lemma two_mul_card_singular_irreducible {H : Poly2 ℝ} (hirr : Irreducible H)
    (pts : Finset (ℝ × ℝ)) (hpts : ∀ p ∈ pts, IsSingularRealZero H p) :
    2 * pts.card ≤ H.totalDegree * (H.totalDegree - 1) := by
  set d := H.totalDegree
  have hd1 : 1 ≤ d := totalDegree_pos_of_irreducible hirr
  by_cases hcase1 : d = 1
  · rw [singular_card_deg_one hcase1 pts hpts]; simp
  · by_cases hcase2 : d = 2
    · have hle := singular_card_deg_two hirr hcase2 pts hpts
      rw [hcase2]; omega
    · have hd3 : 3 ≤ d := by omega
      let HC : Poly2 ℂ := toComplexPoly H
      have hHC0 : HC ≠ 0 := toComplexPoly_ne_zero hirr.ne_zero
      have hHC_deg : HC.totalDegree = d := totalDegree_toComplexPoly H
      let toC : ℝ × ℝ ↪ ℂ × ℂ :=
        ⟨fun p => ((p.1 : ℂ), (p.2 : ℂ)), fun p₁ p₂ h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Complex.ofReal_injective h1) (Complex.ofReal_injective h2)⟩
      by_cases hHC_irr : Irreducible HC
      · by_contra hgt
        let M : ℕ := d * (d - 1) / 2
        have h2M : 2 * M = d * (d - 1) := by
          rcases Nat.even_mul_pred_self d with ⟨k, hk⟩
          omega
        have hM3 : 3 ≤ M := by
          have : 3 * 2 ≤ d * (d - 1) := Nat.mul_le_mul hd3 (by omega)
          omega
        have hle_card : M - 1 ≤ pts.card := by omega
        rcases Finset.exists_subset_card_eq hle_card with ⟨pts0, hpts0_sub, hpts0_card⟩
        let pts0C : Finset (ℂ × ℂ) := pts0.map toC
        have hcardC : pts0C.card = M - 1 := by rw [Finset.card_map, hpts0_card]
        have hlt_dim : 2 * pts0C.card < (d - 2 + 1) * (d - 2 + 2) := by
          have h1 : (d - 2 + 1) * (d - 2 + 2) = d * (d - 1) := by
            rw [show d - 2 + 1 = d - 1 by omega, show d - 2 + 2 = d by omega, mul_comm]
          rw [h1, hcardC]
          omega
        rcases exists_nonzero_poly_vanishing pts0C hlt_dim with ⟨A, hA0, hAdeg, hAvan⟩
        have hnot_dvd : ¬ HC ∣ A := by
          rintro ⟨B, rfl⟩
          have hB0 : B ≠ 0 := right_ne_zero_of_mul hA0
          have htot := totalDegree_mul_eq hHC0 hB0
          rw [hHC_deg] at htot
          omega
        have hcop : IsRelPrime HC A := hHC_irr.isRelPrime_iff_not_dvd.mpr hnot_dvd
        have hpts0C_sing : ∀ q ∈ pts0C,
            eval2 q HC = 0 ∧ eval2 q (pderiv 0 HC) = 0 ∧ eval2 q (pderiv 1 HC) = 0 := by
          intro q hq
          rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
          rcases hpts p (hpts0_sub hp) with ⟨hpH, hp0, hp1⟩
          refine ⟨?_, ?_, ?_⟩
          · change eval2 ((p.1 : ℂ), (p.2 : ℂ)) (toComplexPoly H) = 0
            rw [eval2_toComplexPoly, hpH, Complex.ofReal_zero]
          · change eval2 ((p.1 : ℂ), (p.2 : ℂ)) (pderiv 0 (toComplexPoly H)) = 0
            rw [pderiv_toComplexPoly, eval2_toComplexPoly, hp0, Complex.ofReal_zero]
          · change eval2 ((p.1 : ℂ), (p.2 : ℂ)) (pderiv 1 (toComplexPoly H)) = 0
            rw [pderiv_toComplexPoly, eval2_toComplexPoly, hp1, Complex.ofReal_zero]
        have hbez := two_mul_card_singular_zeros_le_bezout hHC0 hcop pts0C hpts0C_sing hAvan
        have hbound : 2 * (M - 1) ≤ d * (d - 2) := by
          rw [hcardC, hHC_deg] at hbez
          exact hbez.trans (Nat.mul_le_mul_left d hAdeg)
        have hdiff : d * (d - 2) + d = d * (d - 1) := by
          have : d - 1 = (d - 2) + 1 := by omega
          rw [this, mul_add, mul_one]
        omega
      · have hHC_not_unit : ¬ IsUnit HC := by
          intro hu
          rcases isUnit_iff_eq_C_ne_zero.mp hu with ⟨c, _, hc⟩
          rw [hc, totalDegree_C] at hHC_deg
          omega
        rcases WfDvdMonoid.exists_irreducible_factor hHC_not_unit hHC0 with ⟨G, hG_irr, hG_dvd⟩
        rcases hG_dvd with ⟨B, hGB⟩
        have hG0 : G ≠ 0 := hG_irr.ne_zero
        have hB0 : B ≠ 0 := fun h0 => hHC0 (by rw [hGB, h0, mul_zero])
        set m := G.totalDegree
        have hm1 : 1 ≤ m := totalDegree_pos_of_irreducible hG_irr
        have hB_not_unit : ¬ IsUnit B := fun hu =>
          hHC_irr (by rw [hGB]; exact (associated_mul_unit_left G B hu).symm.irreducible hG_irr)
        have hB_pos : 1 ≤ B.totalDegree := by
          by_contra h0
          have hB0d : B.totalDegree = 0 := by omega
          have hBC := eq_C_of_totalDegree_zero hB0d
          apply hB_not_unit
          refine isUnit_iff_eq_C_ne_zero.mpr ⟨coeff 0 B, ?_, hBC⟩
          intro hc; apply hB0; rw [hBC, hc, map_zero]
        have hm_lt : m < d := by
          have htot := totalDegree_mul_eq hG0 hB0
          rw [← hGB, hHC_deg] at htot
          omega
        let G' : Poly2 ℂ := conjPoly G
        have hG'_irr : Irreducible G' := irreducible_conjPoly hG_irr
        have hG'0 : G' ≠ 0 := hG'_irr.ne_zero
        have hG'_deg : G'.totalDegree = m := totalDegree_conjPoly G
        have hG'_dvd : G' ∣ HC := by
          refine ⟨conjPoly B, ?_⟩
          have hc : conjPoly HC = HC := conjPoly_toComplexPoly H
          rw [← hc, hGB, map_mul]
        have hnot_dvd_GG' : ¬ G ∣ G' := by
          rintro ⟨U, hU⟩
          have hU0 : U ≠ 0 := fun h0 => hG'0 (by rw [hU, h0, mul_zero])
          have hU_deg : U.totalDegree = 0 := by
            have htot := totalDegree_mul_eq hG0 hU0
            rw [← hU, hG'_deg] at htot
            omega
          have hUC : U = C (coeff 0 U) := eq_C_of_totalDegree_zero hU_deg
          set z : ℂ := coeff 0 U
          have hz0 : z ≠ 0 := fun hz => hU0 (by rw [hUC, hz, map_zero])
          have hG'eq : G' = C z * G := by rw [hU, hUC, mul_comm]
          have hzz : star z * z = 1 := by
            have hcc : G = C (star z * z) * G := by
              calc G = conjPoly G' := (conjPoly_conjPoly G).symm
                _ = conjPoly (C z * G) := by rw [hG'eq]
                _ = C (star z) * G' := by simp [conjPoly, G']
                _ = C (star z) * (C z * G) := by rw [hG'eq]
                _ = C (star z * z) * G := by rw [← mul_assoc, map_mul]
            have hC1 : (C (star z * z) : Poly2 ℂ) = 1 :=
              mul_right_cancel₀ hG0 (by simpa using hcc.symm)
            simpa using congrArg (coeff 0) hC1
          rcases IsAlgClosed.exists_eq_mul_self z with ⟨α, hα⟩
          have hα0 : α ≠ 0 := fun h0 => hz0 (by rw [hα, h0, mul_zero])
          have hnorm1 : Complex.normSq α = 1 := by
            have hns_mul : ((Complex.normSq α : ℝ) : ℂ) = star α * α := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj]
            have hsqC : ((Complex.normSq α * Complex.normSq α : ℝ) : ℂ) = 1 := by
              rw [Complex.ofReal_mul, hns_mul]
              calc (star α * α) * (star α * α) = star (α * α) * (α * α) := by
                    rw [star_mul]; ring
                _ = star z * z := by rw [← hα]
                _ = 1 := hzz
            have hsqR : Complex.normSq α * Complex.normSq α = 1 :=
              Complex.ofReal_injective (by simpa using hsqC)
            have hnn : 0 ≤ Complex.normSq α := Complex.normSq_nonneg α
            nlinarith
          have hstar_α : star α = α⁻¹ := by
            apply mul_right_cancel₀ hα0
            rw [inv_mul_cancel₀ hα0, mul_comm, Complex.star_def, Complex.mul_conj, hnorm1, Complex.ofReal_one]
          let G₁ : Poly2 ℂ := C α * G
          have hG₁_conj : conjPoly G₁ = G₁ := by
            have hsimp : α⁻¹ * z = α := by
              rw [hα, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul]
            calc conjPoly G₁ = C (star α) * G' := by simp [G₁, G', conjPoly]
              _ = C α⁻¹ * (C z * G) := by rw [hstar_α, hG'eq]
              _ = C (α⁻¹ * z) * G := by rw [← mul_assoc, map_mul]
              _ = G₁ := by rw [hsimp]
          let G₀ : Poly2 ℝ := rePoly G₁
          have hG₀_C : toComplexPoly G₀ = G₁ := toComplexPoly_rePoly_of_conj hG₁_conj
          have hCα0 : (C α : Poly2 ℂ) ≠ 0 := by
            intro h0; exact hα0 (by simpa using congrArg (coeff 0) h0)
          have hG₁0 : G₁ ≠ 0 := mul_ne_zero hCα0 hG0
          have hG₀_deg : G₀.totalDegree = m := by
            rw [← totalDegree_toComplexPoly, hG₀_C,
              totalDegree_mul_eq hCα0 hG0, totalDegree_C, zero_add]
          have hH_fact : H = G₀ * rePoly (C α⁻¹ * B) := by
            have hHC_fact : HC = toComplexPoly G₀ * (C α⁻¹ * B) := by
              rw [hG₀_C, hGB]
              simp only [G₁]
              calc G * B = C (α * α⁻¹) * (G * B) := by
                    rw [mul_inv_cancel₀ hα0, map_one, one_mul]
                _ = C α * G * (C α⁻¹ * B) := by rw [map_mul]; ring
            calc H = rePoly HC := (rePoly_toComplexPoly H).symm
              _ = rePoly (toComplexPoly G₀ * (C α⁻¹ * B)) := by rw [hHC_fact]
              _ = G₀ * rePoly (C α⁻¹ * B) := rePoly_toComplexPoly_mul G₀ _
          rcases hirr.isUnit_or_isUnit hH_fact with hu1 | hu2
          · rcases isUnit_iff_eq_C_ne_zero.mp hu1 with ⟨c, _, hc⟩
            rw [hc, totalDegree_C] at hG₀_deg
            omega
          · rcases isUnit_iff_eq_C_ne_zero.mp hu2 with ⟨c, hc0, hc⟩
            rw [hc] at hH_fact
            have htot := congrArg totalDegree hH_fact
            have hG₀0 : G₀ ≠ 0 := fun h0 => hG₁0 (by rw [← hG₀_C, h0, map_zero])
            have hCc0 : (C c : Poly2 ℝ) ≠ 0 := fun h0 =>
              hc0 (by simpa using congrArg (coeff 0) h0)
            rw [totalDegree_mul_eq hG₀0 hCc0, totalDegree_C, add_zero, hG₀_deg] at htot
            omega
        have hcop : IsRelPrime G G' := hG_irr.isRelPrime_iff_not_dvd.mpr hnot_dvd_GG'
        have hprod_dvd : G * G' ∣ HC := hcop.mul_dvd ⟨B, hGB⟩ hG'_dvd
        rcases hprod_dvd with ⟨E, hE⟩
        have hGG'_conj : conjPoly (G * G') = G * G' := by
          rw [map_mul, conjPoly_conjPoly, mul_comm]
        let Q₀ : Poly2 ℝ := rePoly (G * G')
        have hQ₀_C : toComplexPoly Q₀ = G * G' := toComplexPoly_rePoly_of_conj hGG'_conj
        have hQ₀_deg : Q₀.totalDegree = 2 * m := by
          rw [← totalDegree_toComplexPoly, hQ₀_C, totalDegree_mul_eq hG0 hG'0, hG'_deg]
          omega
        have hH_fact : H = Q₀ * rePoly E := by
          calc H = rePoly HC := (rePoly_toComplexPoly H).symm
            _ = rePoly (toComplexPoly Q₀ * E) := by rw [hE, hQ₀_C]
            _ = Q₀ * rePoly E := rePoly_toComplexPoly_mul Q₀ E
        have hQ₀_not_unit : ¬ IsUnit Q₀ := by
          intro hu
          rcases isUnit_iff_eq_C_ne_zero.mp hu with ⟨c, _, hc⟩
          rw [hc, totalDegree_C] at hQ₀_deg
          omega
        have hreE_unit : IsUnit (rePoly E) :=
          (hirr.isUnit_or_isUnit hH_fact).resolve_left hQ₀_not_unit
        rcases isUnit_iff_eq_C_ne_zero.mp hreE_unit with ⟨c, hc0, hc⟩
        have hd_eq : d = 2 * m := by
          have hQ₀0 : Q₀ ≠ 0 := fun h0 => mul_ne_zero hG0 hG'0 (by rw [← hQ₀_C, h0, map_zero])
          have hCc0 : (C c : Poly2 ℝ) ≠ 0 := fun h0 =>
            hc0 (by simpa using congrArg (coeff 0) h0)
          have htot := congrArg totalDegree hH_fact
          rw [hc, totalDegree_mul_eq hQ₀0 hCc0, totalDegree_C, add_zero, hQ₀_deg] at htot
          exact htot
        let ptsC : Finset (ℂ × ℂ) := pts.map toC
        have hptsC_common : ∀ q ∈ ptsC, eval2 q G = 0 ∧ eval2 q G' = 0 := by
          intro q hq
          rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
          have hpH : eval2 p H = 0 := (hpts p hp).1
          rw [hH_fact, hc, eval2_mul, eval2_C] at hpH
          have hpQ : eval2 p Q₀ = 0 := (mul_eq_zero.mp hpH).resolve_right hc0
          have hpGG' : eval2 (toC p) (G * G') = 0 := by
            rw [← hQ₀_C]
            change eval2 ((p.1 : ℂ), (p.2 : ℂ)) (toComplexPoly Q₀) = 0
            rw [eval2_toComplexPoly, hpQ, Complex.ofReal_zero]
          rw [eval2_mul] at hpGG'
          have hconj_ev : eval2 (toC p) G' = star (eval2 (toC p) G) :=
            eval2_conjPoly_real p G
          rcases mul_eq_zero.mp hpGG' with h1 | h2
          · exact ⟨h1, by rw [hconj_ev, h1, star_zero]⟩
          · rw [hconj_ev, star_eq_zero] at h2
            exact ⟨h2, by rw [hconj_ev, h2, star_zero]⟩
        have hbez := card_common_zeros_le_bezout hG0 hcop ptsC hptsC_common
        rw [Finset.card_map, hG'_deg] at hbez
        have h2le : 2 * pts.card ≤ 2 * (m * m) := Nat.mul_le_mul_left 2 hbez
        have hquad : 2 * (m * m) ≤ 2 * m * (2 * m - 1) := by
          have hmpos : 1 ≤ 2 * m := by omega
          zify [hmpos]
          nlinarith
        rw [hd_eq]
        exact h2le.trans hquad

/-- If no polynomial divisor of a nonzero `H ∈ ℝ[w, v]` admits a smooth real zero, then any finite
subset `pts` of the real zero set of `H` satisfies
`2 * pts.card ≤ H.totalDegree * (H.totalDegree - 1)`. -/
lemma two_mul_card_zeros_of_no_smooth_divisor :
    ∀ (d : ℕ) {H : Poly2 ℝ}, H ≠ 0 → H.totalDegree = d →
      (∀ P : Poly2 ℝ, P ∣ H → ∀ p : ℝ × ℝ, ¬ IsSmoothRealZero P p) →
      ∀ (pts : Finset (ℝ × ℝ)), (∀ p ∈ pts, eval2 p H = 0) →
        2 * pts.card ≤ d * (d - 1) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro H hH0 hdeg hnosm pts hpts
    by_cases hd0 : d = 0
    · have hdeg0 : H.totalDegree = 0 := hdeg.trans hd0
      have hC := eq_C_of_totalDegree_zero hdeg0
      have hc0 : coeff 0 H ≠ 0 := fun hc => hH0 (by rw [hC, hc, map_zero])
      have hemp : pts = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have h0 := hpts p hp
        rw [hC, eval2_C] at h0
        exact hc0 h0
      simp [hemp]
    · by_cases hirr : Irreducible H
      · rw [← hdeg]
        refine two_mul_card_singular_irreducible hirr pts ?_
        intro p hp
        have hp0 : eval2 p H = 0 := hpts p hp
        have hns : ¬ IsSmoothRealZero H p := hnosm H dvd_rfl p
        by_contra hsing
        apply hns
        refine ⟨hp0, ?_⟩
        by_contra hboth
        push Not at hboth
        exact hsing ⟨hp0, hboth.1, hboth.2⟩
      · have hnot_unit : ¬ IsUnit H := by
          intro hu
          rcases isUnit_iff_eq_C_ne_zero.mp hu with ⟨c, _, hc⟩
          rw [hc, totalDegree_C] at hdeg
          exact hd0 hdeg.symm
        have hfact : ∃ A B : Poly2 ℝ, H = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          by_contra hall
          push Not at hall
          exact hirr ⟨hnot_unit, fun a b hab =>
            if ha : IsUnit a then Or.inl ha else Or.inr (hall a b hab ha)⟩
        rcases hfact with ⟨A, B, rfl, hAu, hBu⟩
        have hA0 : A ≠ 0 := left_ne_zero_of_mul hH0
        have hB0 : B ≠ 0 := right_ne_zero_of_mul hH0
        set d₁ := A.totalDegree
        set d₂ := B.totalDegree
        have hd1 : 1 ≤ d₁ := by
          by_contra h0
          have h0' : d₁ = 0 := by omega
          have hC := eq_C_of_totalDegree_zero h0'
          exact hAu (isUnit_iff_eq_C_ne_zero.mpr
            ⟨coeff 0 A, fun hc => hA0 (by rw [hC, hc, map_zero]), hC⟩)
        have hd2 : 1 ≤ d₂ := by
          by_contra h0
          have h0' : d₂ = 0 := by omega
          have hC := eq_C_of_totalDegree_zero h0'
          exact hBu (isUnit_iff_eq_C_ne_zero.mpr
            ⟨coeff 0 B, fun hc => hB0 (by rw [hC, hc, map_zero]), hC⟩)
        have hsum : d₁ + d₂ = d := (totalDegree_mul_eq hA0 hB0).symm.trans hdeg
        let ptsA := pts.filter (fun p => eval2 p A = 0)
        let ptsB := pts.filter (fun p => eval2 p B = 0)
        have hsub : pts ⊆ ptsA ∪ ptsB := by
          intro p hp
          have h0 := hpts p hp
          rw [eval2_mul] at h0
          rcases mul_eq_zero.mp h0 with hAp | hBp
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hAp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hBp⟩)
        have hcard : pts.card ≤ ptsA.card + ptsB.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le ptsA ptsB)
        have hboundA : 2 * ptsA.card ≤ d₁ * (d₁ - 1) :=
          ih d₁ (by omega) hA0 rfl (fun P hP => hnosm P (dvd_mul_of_dvd_left hP B))
            ptsA (fun p hp => (Finset.mem_filter.mp hp).2)
        have hboundB : 2 * ptsB.card ≤ d₂ * (d₂ - 1) :=
          ih d₂ (by omega) hB0 rfl (fun P hP => hnosm P (dvd_mul_of_dvd_right hP A))
            ptsB (fun p hp => (Finset.mem_filter.mp hp).2)
        have hsuper : d₁ * (d₁ - 1) + d₂ * (d₂ - 1) ≤ d * (d - 1) := by
          rw [← hsum]
          have hd12 : 1 ≤ d₁ + d₂ := by omega
          zify [hd1, hd2, hd12]
          nlinarith
        omega

/-! ### Section 4. Smooth real zero produces a continuous injective real interval -/

/-- Strict Frechet derivative of polynomial evaluation on `ℝ²`. -/
lemma hasStrictFDerivAt_monomial2 (s : Fin 2 →₀ ℕ) (c : ℝ) (p : ℝ × ℝ) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => eval2 q (monomial s c))
      (eval2 p (pderiv 0 (monomial s c)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       eval2 p (pderiv 1 (monomial s c)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hev : ∀ (t : Fin 2 →₀ ℕ) (r : ℝ) (q : ℝ × ℝ),
      eval2 q (monomial t r) = r * (q.1 ^ t 0 * q.2 ^ t 1) := by
    intro t r q
    rw [eval2, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    rfl
  have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.1 ^ s 0)
      (((s 0 : ℝ) * p.1 ^ (s 0 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasStrictDerivAt_pow (s 0) p.1).comp_hasStrictFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2 ^ s 1)
      (((s 1 : ℝ) * p.2 ^ (s 1 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasStrictDerivAt_pow (s 1) p.2).comp_hasStrictFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt
  have hprod := (h1.mul h2).const_mul c
  have hp0 : eval2 p (pderiv 0 (monomial s c)) =
      c * ((s 0 : ℝ) * p.1 ^ (s 0 - 1) * p.2 ^ s 1) := by
    rw [pderiv_monomial]
    by_cases hs0 : s 0 = 0
    · simp [hs0, eval2_zero]
    · rw [hev]
      have hsub0 : (s - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = s 0 - 1 := by simp
      have hsub1 : (s - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = s 1 := by simp
      rw [hsub0, hsub1]; ring
  have hp1 : eval2 p (pderiv 1 (monomial s c)) =
      c * (p.1 ^ s 0 * ((s 1 : ℝ) * p.2 ^ (s 1 - 1))) := by
    rw [pderiv_monomial]
    by_cases hs1 : s 1 = 0
    · simp [hs1, eval2_zero]
    · rw [hev]
      have hsub0 : (s - Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = s 0 := by simp
      have hsub1 : (s - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = s 1 - 1 := by simp
      rw [hsub0, hsub1]; ring
  have hfun : (fun q : ℝ × ℝ => eval2 q (monomial s c)) =
      fun q : ℝ × ℝ => c * (q.1 ^ s 0 * q.2 ^ s 1) := funext (hev s c)
  rw [hfun, hp0, hp1]
  refine hprod.congr_fderiv ?_
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
  congr 2 <;> ring

lemma hasStrictFDerivAt_eval2 (P : Poly2 ℝ) (p : ℝ × ℝ) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => eval2 q P)
      (eval2 p (pderiv 0 P) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       eval2 p (pderiv 1 P) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hsum : HasStrictFDerivAt
      (fun q : ℝ × ℝ => ∑ s ∈ P.support, eval2 q (monomial s (coeff s P)))
      (∑ s ∈ P.support,
        (eval2 p (pderiv 0 (monomial s (coeff s P))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         eval2 p (pderiv 1 (monomial s (coeff s P))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    HasStrictFDerivAt.fun_sum fun s _ => hasStrictFDerivAt_monomial2 s (coeff s P) p
  have hfun : (fun q : ℝ × ℝ => eval2 q P) =
      fun q : ℝ × ℝ => ∑ s ∈ P.support, eval2 q (monomial s (coeff s P)) := by
    ext q
    conv_lhs => rw [← support_sum_monomial_coeff P]
    exact map_sum (MvPolynomial.eval (ptFun q)) _ P.support
  have hdp : ∀ i : Fin 2, eval2 p (pderiv i P) =
      ∑ s ∈ P.support, eval2 p (pderiv i (monomial s (coeff s P))) := by
    intro i
    conv_lhs => rw [← support_sum_monomial_coeff P]
    rw [map_sum, eval2, map_sum]
    rfl
  rw [hfun]
  refine hsum.congr_fderiv ?_
  rw [hdp 0, hdp 1, Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul]

/-- Implicit function theorem when `∂₁ P(p₀) ≠ 0`: yields an embedded closed interval of real
zeros of `P`. -/
lemma exists_real_interval_of_pderiv_one_ne_zero {P : Poly2 ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : eval2 p₀ P = 0) (hd1 : eval2 p₀ (pderiv 1 P) ≠ 0) :
    ∃ γ : Set.Icc (0 : ℝ) 1 → ℝ × ℝ,
      Continuous γ ∧ Function.Injective γ ∧ ∀ t, eval2 (γ t) P = 0 := by
  set a : ℝ := eval2 p₀ (pderiv 0 P)
  set b : ℝ := eval2 p₀ (pderiv 1 P)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, eval2 q P)
  let fwdL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let bwdL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(b⁻¹ * a)) • ContinuousLinearMap.fst ℝ ℝ ℝ + b⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let eL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse fwdL bwdL
      (fun ⟨u, v⟩ => by
        ext
        · simp [fwdL, bwdL]
        · simp only [fwdL, bwdL, ContinuousLinearMap.prod_apply, add_apply,
            smul_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', smul_eq_mul]
          field_simp [hd1]
          ring)
      (fun ⟨u, z⟩ => by
        ext
        · simp [fwdL, bwdL]
        · simp only [fwdL, bwdL, ContinuousLinearMap.prod_apply, add_apply,
            smul_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', smul_eq_mul]
          field_simp [hd1]
          ring)
  have hstrict : HasStrictFDerivAt Φ (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk (hasStrictFDerivAt_eval2 P p₀)
  let ψ := hstrict.toOpenPartialHomeomorph Φ
  have hp_src : p₀ ∈ ψ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hΦp : Φ p₀ = (p₀.1, 0) := by simp [Φ, hp₀]
  have hp_tgt : (p₀.1, (0 : ℝ)) ∈ ψ.target := by
    rw [← hΦp]
    exact ψ.map_source hp_src
  rcases Metric.isOpen_iff.mp ψ.open_target (p₀.1, 0) hp_tgt with ⟨δ, hδ, hball⟩
  let line : Set.Icc (0 : ℝ) 1 → ℝ × ℝ := fun t => (p₀.1 + (δ / 2) * (t : ℝ), 0)
  have hline_cont : Continuous line := by
    refine Continuous.prodMk ?_ continuous_const
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  have hline_mem : ∀ t : Set.Icc (0 : ℝ) 1, line t ∈ ψ.target := by
    intro t
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hd_fst : dist (p₀.1 + (δ / 2) * (t : ℝ)) p₀.1 < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      nlinarith
    simp only [line, dist_self]
    exact max_lt hd_fst hδ
  let γ : Set.Icc (0 : ℝ) 1 → ℝ × ℝ := fun t => ψ.symm (line t)
  have hright : ∀ t : Set.Icc (0 : ℝ) 1, Φ (γ t) = line t := fun t =>
    ψ.right_inv (hline_mem t)
  refine ⟨γ, ψ.continuousOn_symm.comp_continuous hline_cont hline_mem, ?_, ?_⟩
  · intro t₁ t₂ hγ
    have hl : (line t₁).1 = (line t₂).1 := by
      rw [← hright t₁, ← hright t₂, hγ]
    simp only [line] at hl
    have hδ2 : δ / 2 ≠ 0 := by linarith
    have ht : (t₁ : ℝ) = (t₂ : ℝ) := mul_left_cancel₀ hδ2 (add_left_cancel hl)
    exact Subtype.ext ht
  · intro t
    exact congrArg Prod.snd (hright t)

/-- Any smooth real zero of `P ∈ ℝ[w, v]` lies on a continuous injective real interval of zeros. -/
lemma exists_real_interval_of_smooth_zero {P : Poly2 ℝ} {p₀ : ℝ × ℝ}
    (hsm : IsSmoothRealZero P p₀) :
    ∃ γ : Set.Icc (0 : ℝ) 1 → ℝ × ℝ,
      Continuous γ ∧ Function.Injective γ ∧ ∀ t, eval2 (γ t) P = 0 := by
  rcases hsm with ⟨hp₀, hd0 | hd1⟩
  · -- Swap coordinates `(w, v) ↦ (v, w)` to reduce to `∂₁ ≠ 0`.
    let swapPoly : Poly2 ℝ →ₐ[ℝ] Poly2 ℝ :=
      MvPolynomial.aeval (Fin.cases (X 1) (fun _ => X 0))
    have hswap_eval : ∀ (q : ℝ × ℝ) (Q : Poly2 ℝ),
        eval2 q (swapPoly Q) = eval2 q.swap Q := by
      intro q Q
      induction Q using MvPolynomial.induction_on with
      | C r => simp [swapPoly, eval2_C]
      | add f g hf hg => simp [map_add, eval2_add, hf, hg]
      | mul_X f i hf =>
        have hs0 : swapPoly (X 0) = X 1 := by simp [swapPoly]
        have hs1 : swapPoly (X 1) = X 0 := by simp [swapPoly]; rfl
        fin_cases i
        · change eval2 q (swapPoly (f * X 0)) = eval2 q.swap (f * X 0)
          rw [map_mul, hs0, eval2_mul, eval2_mul, hf, eval2_X_one, eval2_X_zero]; rfl
        · change eval2 q (swapPoly (f * X 1)) = eval2 q.swap (f * X 1)
          rw [map_mul, hs1, eval2_mul, eval2_mul, hf, eval2_X_zero, eval2_X_one]; rfl
    have hswap_pderiv : ∀ Q : Poly2 ℝ, pderiv 1 (swapPoly Q) = swapPoly (pderiv 0 Q) := by
      intro Q
      have hs0 : swapPoly (X 0) = X 1 := by simp [swapPoly]
      have hs1 : swapPoly (X 1) = X 0 := by simp [swapPoly]; rfl
      have hp10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : Poly2 ℝ) = 0 := pderiv_X_of_ne (by omega)
      have hp01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : Poly2 ℝ) = 0 := pderiv_X_of_ne (by omega)
      induction Q using MvPolynomial.induction_on with
      | C r => simp [swapPoly]
      | add f g hf hg => simp [map_add, hf, hg]
      | mul_X f i hf =>
        fin_cases i
        · change pderiv 1 (swapPoly (f * X 0)) = swapPoly (pderiv 0 (f * X 0))
          rw [map_mul, hs0, pderiv_mul, pderiv_mul, pderiv_X_self, pderiv_X_self, hf]
          simp [hs0]
        · change pderiv 1 (swapPoly (f * X 1)) = swapPoly (pderiv 0 (f * X 1))
          rw [map_mul, hs1, pderiv_mul, pderiv_mul, hp10, hp01, hf]
          simp [hs1]
    have hp₀' : eval2 p₀.swap (swapPoly P) = 0 := by
      rw [hswap_eval, Prod.swap_swap]; exact hp₀
    have hd1' : eval2 p₀.swap (pderiv 1 (swapPoly P)) ≠ 0 := by
      rw [hswap_pderiv, hswap_eval, Prod.swap_swap]; exact hd0
    rcases exists_real_interval_of_pderiv_one_ne_zero hp₀' hd1' with ⟨γ, hcont, hinj, hzero⟩
    refine ⟨fun t => (γ t).swap, continuous_swap.comp hcont, ?_, ?_⟩
    · intro t₁ t₂ h
      exact hinj (Prod.swap_injective h)
    · intro t
      rw [← hswap_eval]
      exact hzero t
  · exact exists_real_interval_of_pderiv_one_ne_zero hp₀ hd1

/-! ### Section 5. General real planar Bezout interval theorem and the `mo-416273` system -/

/-- General planar real Bezout interval theorem: if nonzero polynomials `P₁, P₂ ∈ ℝ[w, v]` of
total degrees at most `d₁, d₂` (`d₁, d₂ ≥ 1`) share at least `d₁ * d₂ + 1` distinct real zeros,
then their common real zero set contains a continuous injective real interval of solutions. -/
theorem planar_bezout_real_interval {P₁ P₂ : Poly2 ℝ} {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hdeg₁ : P₁.totalDegree ≤ d₁) (hdeg₂ : P₂.totalDegree ≤ d₂)
    (S : Finset (ℝ × ℝ)) (hS : ∀ p ∈ S, eval2 p P₁ = 0 ∧ eval2 p P₂ = 0)
    (hcard : d₁ * d₂ + 1 ≤ S.card) :
    ∃ γ : Set.Icc (0 : ℝ) 1 → ℝ × ℝ,
      Continuous γ ∧ Function.Injective γ ∧ ∀ t, eval2 (γ t) P₁ = 0 ∧ eval2 (γ t) P₂ = 0 := by
  classical
  let : GCDMonoid (Poly2 ℝ) := UniqueFactorizationMonoid.toGCDMonoid (Poly2 ℝ)
  let H : Poly2 ℝ := GCDMonoid.gcd P₁ P₂
  have hH₁ : H ∣ P₁ := GCDMonoid.gcd_dvd_left P₁ P₂
  have hH₂ : H ∣ P₂ := GCDMonoid.gcd_dvd_right P₁ P₂
  rcases hH₁ with ⟨Q₁, hP₁_eq⟩
  rcases hH₂ with ⟨Q₂, hP₂_eq⟩
  have hH0 : H ≠ 0 := fun h0 => hP₁ (by rw [hP₁_eq, h0, zero_mul])
  have hQ₁0 : Q₁ ≠ 0 := fun h0 => hP₁ (by rw [hP₁_eq, h0, mul_zero])
  have hQ₂0 : Q₂ ≠ 0 := fun h0 => hP₂ (by rw [hP₂_eq, h0, mul_zero])
  have hcop : IsRelPrime Q₁ Q₂ := by
    intro D hD₁ hD₂
    have hd1' : H * D ∣ P₁ := by rw [hP₁_eq]; exact mul_dvd_mul_left H hD₁
    have hd2' : H * D ∣ P₂ := by rw [hP₂_eq]; exact mul_dvd_mul_left H hD₂
    have hdH : H * D ∣ H := GCDMonoid.dvd_gcd hd1' hd2'
    rcases hdH with ⟨U, hU⟩
    have hDU : D * U = 1 :=
      mul_left_cancel₀ hH0 (by rw [mul_one, ← mul_assoc]; exact hU.symm)
    exact isUnit_iff_exists_inv.mpr ⟨U, hDU⟩
  set e := H.totalDegree
  have he₁ : e + Q₁.totalDegree ≤ d₁ := by
    rw [← totalDegree_mul_eq hH0 hQ₁0, ← hP₁_eq]; exact hdeg₁
  have he₂ : e + Q₂.totalDegree ≤ d₂ := by
    rw [← totalDegree_mul_eq hH0 hQ₂0, ← hP₂_eq]; exact hdeg₂
  have hex_sm : ∃ P : Poly2 ℝ, P ∣ H ∧ ∃ p₀ : ℝ × ℝ, IsSmoothRealZero P p₀ := by
    by_contra hno
    push Not at hno
    let S₁ := S.filter (fun p => eval2 p H = 0)
    let S₂ := S.filter (fun p => eval2 p H ≠ 0)
    have hpart : S.card = S₁.card + S₂.card :=
      (Finset.card_filter_add_card_filter_not (fun p => eval2 p H = 0)).symm
    have hb₁ : 2 * S₁.card ≤ e * (e - 1) :=
      two_mul_card_zeros_of_no_smooth_divisor e hH0 rfl hno S₁
        (fun p hp => (Finset.mem_filter.mp hp).2)
    have hS₂_common : ∀ p ∈ S₂, eval2 p Q₁ = 0 ∧ eval2 p Q₂ = 0 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hHp⟩
      rcases hS p hpS with ⟨hp1, hp2⟩
      rw [hP₁_eq, eval2_mul] at hp1
      rw [hP₂_eq, eval2_mul] at hp2
      exact ⟨(mul_eq_zero.mp hp1).resolve_left hHp, (mul_eq_zero.mp hp2).resolve_left hHp⟩
    have hb₂ : S₂.card ≤ (d₁ - e) * (d₂ - e) :=
      (card_common_zeros_le_bezout hQ₁0 hcop S₂ hS₂_common).trans
        (Nat.mul_le_mul (by omega) (by omega))
    by_cases he0 : e = 0
    · rw [he0] at hb₁ hb₂
      simp only [zero_mul, Nat.sub_zero] at hb₁ hb₂
      omega
    · have he_pos : 1 ≤ e := by omega
      have htot : 2 * (d₁ * d₂ + 1) ≤ e * (e - 1) + 2 * ((d₁ - e) * (d₂ - e)) := by omega
      have htotZ : (2 : ℤ) * ((d₁ : ℤ) * d₂ + 1) ≤
          (e : ℤ) * ((e : ℤ) - 1) + 2 * (((d₁ : ℤ) - e) * ((d₂ : ℤ) - e)) := by
        have hs0 : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := Int.ofNat_sub he_pos
        have hs1 : ((d₁ - e : ℕ) : ℤ) = (d₁ : ℤ) - e := Int.ofNat_sub (by omega)
        have hs2 : ((d₂ - e : ℕ) : ℤ) = (d₂ : ℤ) - e := Int.ofNat_sub (by omega)
        have hz : ((2 * (d₁ * d₂ + 1) : ℕ) : ℤ) ≤
            ((e * (e - 1) + 2 * ((d₁ - e) * (d₂ - e)) : ℕ) : ℤ) := by exact_mod_cast htot
        push_cast [hs0, hs1, hs2] at hz
        exact hz
      have hed₁ : (e : ℤ) ≤ d₁ := by exact_mod_cast (show e ≤ d₁ by omega)
      have hed₂ : (e : ℤ) ≤ d₂ := by exact_mod_cast (show e ≤ d₂ by omega)
      have he1Z : (1 : ℤ) ≤ e := by exact_mod_cast he_pos
      have hd1Z : (1 : ℤ) ≤ d₁ := by exact_mod_cast hd₁
      have hd2Z : (1 : ℤ) ≤ d₂ := by exact_mod_cast hd₂
      nlinarith
  rcases hex_sm with ⟨P, hPH, p₀, hsm⟩
  rcases exists_real_interval_of_smooth_zero hsm with ⟨γ, hcont, hinj, hzero⟩
  have hPP₁ : P ∣ P₁ := dvd_trans hPH ⟨Q₁, hP₁_eq⟩
  have hPP₂ : P ∣ P₂ := dvd_trans hPH ⟨Q₂, hP₂_eq⟩
  refine ⟨γ, hcont, hinj, fun t => ⟨?_, ?_⟩⟩
  · rcases hPP₁ with ⟨R₁, rfl⟩
    rw [eval2_mul, hzero t, zero_mul]
  · rcases hPP₂ with ⟨R₂, rfl⟩
    rw [eval2_mul, hzero t, zero_mul]

lemma systemPoly_ne_zero_and_deg {F : Poly2 ℝ} (hF : F.totalDegree ≤ 6) :
    OMA.S_mo_416273.systemPoly F ≠ 0 ∧ (OMA.S_mo_416273.systemPoly F).totalDegree = 8 := by
  have hmon : (X 0 : Poly2 ℝ) ^ 4 * (X 1 : Poly2 ℝ) ^ 4 = monomial (exp2 4 4) (1 : ℝ) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, exp2]
  have hcF : coeff (exp2 4 4) F = 0 := by
    by_contra hne
    have hle := (exp2_le_totalDegree (mem_support_iff.mpr hne)).trans hF
    rw [exp2_apply_zero, exp2_apply_one] at hle
    omega
  have hcS : coeff (exp2 4 4) (OMA.S_mo_416273.systemPoly F) = 1 := by
    rw [OMA.S_mo_416273.systemPoly, hmon, coeff_add, coeff_monomial, if_pos rfl, hcF, add_zero]
  have hne : OMA.S_mo_416273.systemPoly F ≠ 0 := by
    intro h0; rw [h0, coeff_zero] at hcS; exact one_ne_zero hcS.symm
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · rw [OMA.S_mo_416273.systemPoly, hmon]
    refine (totalDegree_add _ _).trans (max_le ?_ (hF.trans (by omega)))
    refine (totalDegree_monomial_le (exp2 4 4) (c := (1 : ℝ))).trans ?_
    change (exp2 4 4).sum (fun _ e => e) ≤ 8
    rw [exp2_sum_eq, exp2_apply_zero, exp2_apply_one]
  · have hmem : exp2 4 4 ∈ (OMA.S_mo_416273.systemPoly F).support :=
      mem_support_iff.mpr (by rw [hcS]; exact one_ne_zero)
    have hle := exp2_le_totalDegree hmem
    rw [exp2_apply_zero, exp2_apply_one] at hle
    exact hle

lemma evalAt_eq_eval2 (P : Poly2 ℝ) (p : ℝ × ℝ) :
    OMA.S_mo_416273.evalAt P p = eval2 p P := rfl

lemma mem_systemZeroSet_iff (F₁ F₂ : Poly2 ℝ) (p : ℝ × ℝ) :
    p ∈ OMA.S_mo_416273.systemZeroSet F₁ F₂ ↔
      eval2 p (OMA.S_mo_416273.systemPoly F₁) = 0 ∧ eval2 p (F₁ - F₂) = 0 := by
  change (eval2 p (OMA.S_mo_416273.systemPoly F₁) = 0 ∧ eval2 p (OMA.S_mo_416273.systemPoly F₂) = 0) ↔ _
  have hdiff : eval2 p (F₁ - F₂) =
      eval2 p (OMA.S_mo_416273.systemPoly F₁) - eval2 p (OMA.S_mo_416273.systemPoly F₂) := by
    have hpoly : F₁ - F₂ = OMA.S_mo_416273.systemPoly F₁ - OMA.S_mo_416273.systemPoly F₂ := by
      simp [OMA.S_mo_416273.systemPoly]
    rw [hpoly, eval2_sub]
  rw [hdiff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2, sub_self]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

end Mo416273Proof

/-- Solution to `mo-416273`: whenever `F₁, F₂ ∈ ℝ[w, v]` have total degree at most `6` and the
system `w^4 v^4 + F₁(w, v) = 0`, `w^4 v^4 + F₂(w, v) = 0` has at least `48 + 1` distinct real
solutions, the real solution set contains a continuous injective real interval of solutions. -/
theorem OMA.solution : type_of% @OMA.S_mo_416273.main := by
  intro F₁ F₂ hF₁ hF₂ S hS hcard
  rcases Mo416273Proof.systemPoly_ne_zero_and_deg hF₁ with ⟨hP₁_ne, hP₁_deg⟩
  let Q : MvPolynomial (Fin 2) ℝ := F₁ - F₂
  have hQ_deg : Q.totalDegree ≤ 6 :=
    (MvPolynomial.totalDegree_sub F₁ F₂).trans (max_le hF₁ hF₂)
  have hS' : ∀ p ∈ S,
      Mo416273Proof.eval2 p (OMA.S_mo_416273.systemPoly F₁) = 0 ∧
      Mo416273Proof.eval2 p Q = 0 := fun p hp =>
    (Mo416273Proof.mem_systemZeroSet_iff F₁ F₂ p).mp (hS hp)
  by_cases hQ0 : Q = 0
  · -- Identical equations `F₁ = F₂`: a single octic without smooth real branch has `≤ 28` zeros.
    have hex_sm : ∃ P : MvPolynomial (Fin 2) ℝ,
        P ∣ OMA.S_mo_416273.systemPoly F₁ ∧
        ∃ p₀ : ℝ × ℝ, Mo416273Proof.IsSmoothRealZero P p₀ := by
      by_contra hno
      push Not at hno
      have hb := Mo416273Proof.two_mul_card_zeros_of_no_smooth_divisor 8 hP₁_ne hP₁_deg hno S
        (fun p hp => (hS' p hp).1)
      omega
    rcases hex_sm with ⟨P, hPdvd, p₀, hsm⟩
    rcases Mo416273Proof.exists_real_interval_of_smooth_zero hsm with ⟨γ, hcont, hinj, hzero⟩
    refine ⟨γ, hcont, hinj, fun t => ?_⟩
    rw [Mo416273Proof.mem_systemZeroSet_iff]
    refine ⟨?_, ?_⟩
    · rcases hPdvd with ⟨R, hR⟩
      rw [hR, Mo416273Proof.eval2_mul, hzero t, zero_mul]
    · change Mo416273Proof.eval2 (γ t) Q = 0
      rw [hQ0, Mo416273Proof.eval2_zero]
  · by_cases hQ_const : Q.totalDegree = 0
    · -- Nonzero constant difference `F₁ - F₂ = c ≠ 0`: zero common solutions, contradiction.
      exfalso
      have hQC := Mo416273Proof.eq_C_of_totalDegree_zero hQ_const
      have hc0 : MvPolynomial.coeff 0 Q ≠ 0 := fun hc =>
        hQ0 (by rw [hQC, hc, map_zero])
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨p, hp⟩
      have hpQ := (hS' p hp).2
      rw [hQC, Mo416273Proof.eval2_C] at hpQ
      exact hc0 hpQ
    · -- Nonconstant `Q` of degree `≤ 6`: apply general real planar Bezout with `(d₁, d₂) = (8, 6)`.
      rcases Mo416273Proof.planar_bezout_real_interval (d₁ := 8) (d₂ := 6)
          (by omega) (by omega) hP₁_ne hQ0 hP₁_deg.le hQ_deg S hS' (by omega) with
        ⟨γ, hcont, hinj, hzero⟩
      exact ⟨γ, hcont, hinj, fun t => (Mo416273Proof.mem_systemZeroSet_iff F₁ F₂ (γ t)).mpr
        (hzero t)⟩
