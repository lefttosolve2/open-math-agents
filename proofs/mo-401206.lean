import OMAStatements.S_mo_401206
import Mathlib

namespace OMA.S_mo_401206

open MvPolynomial

/-- A polynomial vanishing at every point with nonzero first coordinate is zero. -/
lemma eq_zero_of_eval_chart {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℂ)
    (h : ∀ y : Fin (n + 1) → ℂ, y 0 ≠ 0 → eval y q = 0) : q = 0 := by
  have h1 : X 0 * q = 0 := by
    apply MvPolynomial.funext
    intro y
    by_cases hy : y 0 = 0
    · simp [hy]
    · simp [h y hy]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd h2 (X_ne_zero 0)
  · exact h2

/-- A vector with nonzero first coordinate represents a point of the affine chart. -/
lemma mk_eq_chart {n : ℕ} (y : Fin (n + 1) → ℂ) (hy : y ≠ 0) (h0 : y 0 ≠ 0) :
    (Projectivization.mk ℂ y hy : Proj ℂ n) = chart (fun i : Fin n => y i.succ / y 0) := by
  unfold chart
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨y 0, ?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chartVector]
  · simp [chartVector]
    field_simp

lemma ne_zero_of_coord {n : ℕ} (y : Fin (n + 1) → ℂ) (h0 : y 0 ≠ 0) : y ≠ 0 := by
  intro h
  exact h0 (by simp [h])

/-- The projective closure of the whole affine space is the whole projective space. -/
lemma mem_closure_univ {n : ℕ} (z : Proj ℂ n) :
    z ∈ projectiveClosure (Set.univ : Set (Affine ℂ n)) := by
  intro q d hq hsub
  have hq0 : q = 0 := by
    apply eq_zero_of_eval_chart
    intro y h0
    have hy : y ≠ 0 := ne_zero_of_coord y h0
    have hmem : chart (fun i : Fin n => y i.succ / y 0) ∈ homogeneousZero q :=
      hsub ⟨_, Set.mem_univ _, rfl⟩
    exact hmem y hy (mk_eq_chart y hy h0)
  subst hq0
  intro p hp _
  simp

lemma affineVariety_univ : affineVariety (Set.univ : Set (Affine ℂ 2)) := by
  refine ⟨⟨∅, by simp⟩, ⟨0, trivial⟩, ?_⟩
  intro p q h
  have hpq : p * q = 0 := by
    apply MvPolynomial.funext
    intro x
    rcases h (Set.mem_univ x) with hx | hx
    · have hx' : eval x p = 0 := hx
      simp [hx']
    · have hx' : eval x q = 0 := hx
      simp [hx']
  rcases mul_eq_zero.mp hpq with h0 | h0
  · left
    subst h0
    intro x _
    simp [affineZero]
  · right
    subst h0
    intro x _
    simp [affineZero]

lemma projectiveVariety_univ : projectiveVariety (Set.univ : Set (Proj ℂ 1)) := by
  refine ⟨⟨∅, by simp, by simp⟩, ⟨chart 0, trivial⟩, ?_⟩
  intro p q d e hp hq h
  have hpq : p * q = 0 := by
    apply eq_zero_of_eval_chart
    intro y h0
    have hy : y ≠ 0 := ne_zero_of_coord y h0
    rcases h (Set.mem_univ (Projectivization.mk ℂ y hy)) with hx | hx
    · have hx' : eval y p = 0 := hx y hy rfl
      simp [hx']
    · have hx' : eval y q = 0 := hx y hy rfl
      simp [hx']
  rcases mul_eq_zero.mp hpq with h0 | h0
  · left
    subst h0
    intro z _ v hv _
    simp
  · right
    subst h0
    intro z _ v hv _
    simp

/-- Coordinates of the map (x, y) ↦ [1 : x]. -/
noncomputable def P01 : Fin 2 → MvPolynomial (Fin 2) ℂ := ![1, X 0]

lemma P01_ne (y : Affine ℂ 2) : (fun i => eval y (P01 i)) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [P01] at h0

noncomputable def fmap (y : Affine ℂ 2) : Proj ℂ 1 :=
  Projectivization.mk ℂ (fun i => eval y (P01 i)) (P01_ne y)

lemma fmap_regular : affineRegularOn (Set.univ : Set (Affine ℂ 2)) fmap := by
  intro x _
  refine ⟨1, P01, by simp, ?_⟩
  intro y _ _
  exact ⟨P01_ne y, rfl⟩

lemma pt_ne : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp at h2

/-- The map (x, y) ↦ [1 : x] has no regular extension at the point [0 : 0 : 1]. -/
lemma no_ext (F : Proj ℂ 2 → Proj ℂ 1)
    (hreg : projectiveRegularOn (projectiveClosure (Set.univ : Set (Affine ℂ 2))) F)
    (hF : ∀ x : Affine ℂ 2, F (chart x) = fmap x) : False := by
  obtain ⟨q, e, d, P, hq, hP, hqp, hall⟩ := hreg ![0, 0, 1] pt_ne (mem_closure_univ _)
  have hq0 : q ≠ 0 := by
    intro h
    apply hqp
    simp [h]
  have key : X 0 * P 1 = X 1 * P 0 := by
    have h1 : X 0 * q * (X 0 * P 1 - X 1 * P 0) = 0 := by
      apply MvPolynomial.funext
      intro y
      by_cases h0 : y 0 = 0
      · simp [h0]
      by_cases hqy : eval y q = 0
      · simp [hqy]
      have hy : y ≠ 0 := ne_zero_of_coord y h0
      obtain ⟨hne, heq⟩ := hall y hy (mem_closure_univ _) hqy
      rw [mk_eq_chart y hy h0, hF] at heq
      unfold fmap at heq
      rw [Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨a, ha⟩ := heq
      have e0 := congrFun ha 0
      have e1 := congrFun ha 1
      simp [P01] at e0 e1
      have h3 : y 0 * eval y (P 1) - y 1 * eval y (P 0) = 0 := by
        rw [← e1, ← e0]
        field_simp
        ring
      simp [h3]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (X_ne_zero 0)
      · exact absurd h3 hq0
    · exact sub_eq_zero.mp h2
  obtain ⟨hne, -⟩ := hall ![0, 0, 1] pt_ne (mem_closure_univ _) hqp
  apply hne
  have hP0 : eval ![0, 0, 1] (P 0) = 0 := by
    have hdvd : (X 0 : MvPolynomial (Fin 3) ℂ) ∣ X 1 * P 0 := ⟨P 1, key.symm⟩
    rcases (X_prime (R := ℂ) (i := (0 : Fin 3))).dvd_or_dvd hdvd with ⟨G, hG⟩ | ⟨G, hG⟩
    · exfalso
      have h4 := congrArg (eval (![0, 1, 0] : Fin 3 → ℂ)) hG
      simp at h4
    · rw [hG]
      simp
  have hP1 : eval ![0, 0, 1] (P 1) = 0 := by
    have hdvd : (X 1 : MvPolynomial (Fin 3) ℂ) ∣ X 0 * P 1 := ⟨P 0, key⟩
    rcases (X_prime (R := ℂ) (i := (1 : Fin 3))).dvd_or_dvd hdvd with ⟨G, hG⟩ | ⟨G, hG⟩
    · exfalso
      have h4 := congrArg (eval (![1, 0, 0] : Fin 3 → ℂ)) hG
      simp at h4
    · rw [hG]
      simp
  funext i
  fin_cases i
  · simpa using hP0
  · simpa using hP1

end OMA.S_mo_401206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401206.main) := by
  intro h
  obtain ⟨F, -, hreg, hF⟩ := h ℂ 2 1 Set.univ Set.univ OMA.S_mo_401206.fmap
    OMA.S_mo_401206.affineVariety_univ OMA.S_mo_401206.projectiveVariety_univ
    (fun _ _ => Set.mem_univ _) OMA.S_mo_401206.fmap_regular
  exact OMA.S_mo_401206.no_ext F hreg (fun x => hF x (Set.mem_univ x))
