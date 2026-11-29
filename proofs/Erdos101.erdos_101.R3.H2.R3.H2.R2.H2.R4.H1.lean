import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4

open Finset

/-- The map `(x, y) ↦ (x + a y, x + b y)` on the Euclidean plane. -/
noncomputable def OMA.shearMap (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0 + a * p 1, p 0 + b * p 1]
  map_add' p q := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i; fin_cases i <;> simp <;> ring

lemma OMA.shearMap_apply0 (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    OMA.shearMap a b p 0 = p 0 + a * p 1 := by
  simp [OMA.shearMap]

lemma OMA.shearMap_apply1 (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    OMA.shearMap a b p 1 = p 0 + b * p 1 := by
  simp [OMA.shearMap]

/-- For `a ≠ b` the map is injective (its determinant is `b - a`). -/
lemma OMA.shearMap_injective {a b : ℝ} (hab : a ≠ b) :
    Function.Injective (OMA.shearMap a b) := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [OMA.shearMap_apply0, OMA.shearMap_apply1] at h0 h1
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hy : p 1 = q 1 := by
    have : (b - a) * (p 1 - q 1) = 0 := by linear_combination h1 - h0
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hba
    · linarith
  have hx : p 0 = q 0 := by rw [hy] at h0; linarith
  ext i; fin_cases i
  · exact hx
  · exact hy

/-- A slope `c` outside the finite set of bad values separates every pair of distinct points. -/
lemma OMA.separates (S : Finset (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (hc : c ∉ (S ×ˢ S).image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ S) (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∈ S)
    (hpq : p ≠ q) : p 0 + c * p 1 ≠ q 0 + c * q 1 := by
  intro h
  by_cases hv : p 1 = q 1
  · apply hpq
    have hx : p 0 = q 0 := by rw [hv] at h; linarith
    ext i; fin_cases i
    · exact hx
    · exact hv
  · apply hc
    rw [Finset.mem_image]
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have hv' : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hv
    show -(p 0 - q 0) / (p 1 - q 1) = c
    rw [div_eq_iff hv']
    linear_combination -h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H1 := by
  intro S
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
    (insert a ((S ×ˢ S).image (fun pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))))
  have hab : a ≠ b := fun h => hb (h ▸ Finset.mem_insert_self _ _)
  have hbB := fun h => hb (Finset.mem_insert_of_mem h)
  refine ⟨LinearEquiv.ofInjectiveEndo (OMA.shearMap a b) (OMA.shearMap_injective hab), ?_⟩
  intro p hp q hq hpq
  simp only [LinearEquiv.coe_ofInjectiveEndo, OMA.shearMap_apply0, OMA.shearMap_apply1]
  exact ⟨OMA.separates S a ha p hp q hq hpq, OMA.separates S b hbB p hp q hq hpq⟩
