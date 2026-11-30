import OMAReductions.R_Erdos668_erdos_668_parts_i_R1_H2_R1
import Mathlib

/-!
Bridge from coordinate pairs to the Euclidean plane for the unit distance step.
-/

namespace OMA.Aux_Erdos668_erdos_668_parts_i_R1_H2_R1_H1

/-- Coordinates to the Euclidean plane. -/
noncomputable def toE (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]

/-- The Euclidean plane to coordinates. -/
def fromE (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (v 0, v 1)

lemma fromE_toE (p : ℝ × ℝ) : fromE (toE p) = p := by
  simp [fromE, toE]

lemma toE_fromE (v : EuclideanSpace ℝ (Fin 2)) : toE (fromE v) = v := by
  ext i
  fin_cases i <;> simp [fromE, toE]

lemma toE_inj : Function.Injective toE :=
  Function.LeftInverse.injective fromE_toE

lemma fromE_inj : Function.Injective fromE :=
  Function.LeftInverse.injective toE_fromE

lemma dist_sq (v w : EuclideanSpace ℝ (Fin 2)) :
    dist v w ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma dist_eq_one (v w : EuclideanSpace ℝ (Fin 2)) :
    dist v w = 1 ↔ (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 = 1 := by
  have h := dist_sq v w
  have h0 : 0 ≤ dist v w := dist_nonneg
  constructor <;> intro h1 <;> nlinarith

lemma toE_zero : toE ((0 : ℝ), (0 : ℝ)) = 0 := by
  ext i
  fin_cases i <;> simp [toE]

end OMA.Aux_Erdos668_erdos_668_parts_i_R1_H2_R1_H1

open OMA.Aux_Erdos668_erdos_668_parts_i_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H1 := by
  intro h m
  obtain ⟨N, hN⟩ := h m
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨A, hA1, hA2⟩ := hN n hn
  refine ⟨fun i => (A i).map ⟨toE, toE_inj⟩, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_map]
    exact (hA1 i).1
  · exact Finset.mem_map.mpr ⟨_, (hA1 i).2.1, toE_zero⟩
  · intro B hB
    have h1 := (hA1 i).2.2 (B.map ⟨fromE, fromE_inj⟩) (by rw [Finset.card_map]; exact hB)
    refine le_trans ?_ (le_trans h1 ?_)
    · refine Finset.card_le_card_of_injOn (Prod.map fromE fromE) ?_
        (Function.Injective.injOn (fromE_inj.prodMap fromE_inj))
      rintro ⟨v, w⟩ hvw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hvw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.map_apply]
      exact ⟨⟨⟨v, hvw.1.1, rfl⟩, ⟨w, hvw.1.2.1, rfl⟩⟩, (dist_eq_one v w).mp hvw.2⟩
    · refine Finset.card_le_card_of_injOn (Prod.map toE toE) ?_
        (Function.Injective.injOn (toE_inj.prodMap toE_inj))
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.map_apply]
      have hd : dist (toE p) (toE q) = 1 := by
        rw [dist_eq_one]
        simpa [toE] using hpq.2
      refine ⟨⟨⟨p, hpq.1.1, rfl⟩, ⟨q, hpq.1.2, rfl⟩, ?_⟩, hd⟩
      intro heq
      rw [heq, dist_self] at hd
      exact zero_ne_one hd
  · intro i j hij ⟨f, hf⟩
    beta_reduce at hf
    refine hA2 i j hij ⟨fun p => fromE (f (toE p)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      have hmem : f (toE p) ∈ f '' ((((A i).map ⟨toE, toE_inj⟩ : Finset _) : Set _)) :=
        Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [hf] at hmem
      obtain ⟨q, hq, hqe⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hmem)
      have : fromE (f (toE p)) = q := by
        rw [← hqe]
        exact fromE_toE q
      show fromE (f (toE p)) ∈ A j
      rw [this]
      exact hq
    · exact Function.Injective.injOn (fromE_inj.comp (f.injective.comp toE_inj))
    · intro q hq
      have hmem : toE q ∈ ((((A j).map ⟨toE, toE_inj⟩ : Finset _) : Set _)) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [← hf] at hmem
      obtain ⟨v, hv, hve⟩ := hmem
      obtain ⟨p, hp, hpe⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      refine ⟨p, hp, ?_⟩
      have hpe' : toE p = v := hpe
      show fromE (f (toE p)) = q
      rw [hpe', hve]
      exact fromE_toE q
    · intro p _ q _
      have h1 := dist_sq (f (toE p)) (f (toE q))
      have h2 := dist_sq (toE p) (toE q)
      rw [f.dist_eq] at h1
      have h3 : (toE p) 0 = p.1 := by simp [toE]
      have h4 : (toE p) 1 = p.2 := by simp [toE]
      have h5 : (toE q) 0 = q.1 := by simp [toE]
      have h6 : (toE q) 1 = q.2 := by simp [toE]
      rw [h3, h4, h5, h6] at h2
      show ((f (toE p)) 0 - (f (toE q)) 0) ^ 2 + ((f (toE p)) 1 - (f (toE q)) 1) ^ 2 = _
      rw [← h1, h2]
