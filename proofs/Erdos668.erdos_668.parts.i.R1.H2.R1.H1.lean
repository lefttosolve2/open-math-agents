import OMAReductions.R_Erdos668_erdos_668_parts_i_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `Erdos668.erdos_668.parts.i.R1.H2.R1.H1`: translates `ℝ²` unit-distance `offDiag`
counts to algebraic `(p.1 - q.1)^2 + (p.2 - q.2)^2 = 1` product counts on `ℝ × ℝ` and maps
any `IsometryEquiv` to a squared-distance-preserving coordinate bijection. -/

open Filter
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1

private def toEuc (p : ℝ × ℝ) : ℝ² := !₂[p.1, p.2]
private def fromEuc (v : ℝ²) : ℝ × ℝ := (v 0, v 1)

private lemma fromEuc_toEuc (p : ℝ × ℝ) : fromEuc (toEuc p) = p := by
  ext <;> simp [fromEuc, toEuc]

private lemma toEuc_fromEuc (v : ℝ²) : toEuc (fromEuc v) = v := by
  ext i
  fin_cases i <;> simp [fromEuc, toEuc]

private lemma toEuc_inj : Function.Injective toEuc :=
  Function.LeftInverse.injective fromEuc_toEuc

private lemma fromEuc_inj : Function.Injective fromEuc :=
  Function.LeftInverse.injective toEuc_fromEuc

private lemma toEuc_zero : toEuc ((0 : ℝ), (0 : ℝ)) = (0 : ℝ²) := by
  ext i
  fin_cases i <;> simp [toEuc]

private lemma dist_sq_toEuc (p q : ℝ × ℝ) :
    dist (toEuc p) (toEuc q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  simp [toEuc]

private lemma dist_eq_one_iff (p q : ℝ × ℝ) :
    dist (toEuc p) (toEuc q) = 1 ↔ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 := by
  rw [← dist_sq_toEuc]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [dist_nonneg (x := toEuc p) (y := toEuc q)]

private lemma unit_count_eq (S : Finset (ℝ × ℝ)) :
    ((S.image toEuc).offDiag.filter (fun p => dist p.1 p.2 = 1)).card =
      ((S ×ˢ S).filter (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2 = 1)).card := by
  refine Finset.card_bij (fun uv _ => (fromEuc uv.1, fromEuc uv.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_filter, Finset.mem_offDiag] at huv
    obtain ⟨⟨hu, hv, _⟩, hd⟩ := huv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    rw [fromEuc_toEuc, fromEuc_toEuc]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, (dist_eq_one_iff p q).mp hd⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    exact Prod.ext (fromEuc_inj (congrArg Prod.fst heq)) (fromEuc_inj (congrArg Prod.snd heq))
  · rintro ⟨p, q⟩ hpq
    rw [Finset.mem_filter, Finset.mem_product] at hpq
    obtain ⟨⟨hp, hq⟩, hsq⟩ := hpq
    have hne : toEuc p ≠ toEuc q := by
      intro heq
      have hpq_eq := toEuc_inj heq
      rw [hpq_eq] at hsq
      norm_num at hsq
    refine ⟨(toEuc p, toEuc q), ?_, Prod.ext (fromEuc_toEuc p) (fromEuc_toEuc q)⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq, hne⟩,
       (dist_eq_one_iff p q).mpr hsq⟩

end OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H1 := by
  intro h2 m
  obtain ⟨N, hN⟩ := h2 m
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨A, hAopt, hAinc⟩ := hN n hn
  let A' : Fin m → Finset ℝ² := fun i => (A i).image OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc
  refine ⟨A', ?_, ?_⟩
  · intro i
    obtain ⟨hcard, h0, hmax⟩ := hAopt i
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc_inj, hcard]
    · rw [← OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc_zero]
      exact Finset.mem_image_of_mem _ h0
    · intro B hBcard
      let B0 : Finset (ℝ × ℝ) := B.image OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.fromEuc
      have hB0card : B0.card = n := by
        rw [Finset.card_image_of_injective _ OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.fromEuc_inj, hBcard]
      have hB0img : B0.image OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc = B := by
        ext v
        simp only [B0, Finset.mem_image]
        constructor
        · rintro ⟨p, ⟨w, hw, rfl⟩, rfl⟩
          rwa [OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc_fromEuc]
        · intro hv
          exact ⟨OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.fromEuc v, ⟨v, hv, rfl⟩,
            OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc_fromEuc v⟩
      rw [← hB0img, OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.unit_count_eq,
          OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.unit_count_eq]
      exact hmax B0 hB0card
  · intro i j hij ⟨f, hfimg⟩
    let g : ℝ × ℝ → ℝ × ℝ := fun p =>
      OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.fromEuc (f (OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc p))
    refine hAinc i j hij ⟨g, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro p hp
        have hp' : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc p ∈ (A' i : Set ℝ²) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp))
        have hfp : f (OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc p) ∈ (A' j : Set ℝ²) := by
          rw [← hfimg]; exact ⟨_, hp', rfl⟩
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hfp)
        have hgb : g p = b := by
          dsimp only [g]
          rw [← hbeq, OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.fromEuc_toEuc]
        exact Finset.mem_coe.mpr (hgb ▸ hb)
      · intro p₁ _ p₂ _ heq
        exact OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc_inj
          (f.injective (OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.fromEuc_inj heq))
      · intro b hb
        have hb' : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc b ∈ (A' j : Set ℝ²) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hb))
        rw [← hfimg] at hb'
        obtain ⟨u, hu, hfu⟩ := hb'
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        refine ⟨p, Finset.mem_coe.mpr hp, ?_⟩
        dsimp only [g]
        rw [hfu, OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.fromEuc_toEuc]
    · intro p _ q _
      have h1 : ((g p).1 - (g q).1) ^ 2 + ((g p).2 - (g q).2) ^ 2 =
          dist (OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc (g p))
               (OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc (g q)) ^ 2 :=
        (OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.dist_sq_toEuc (g p) (g q)).symm
      rw [h1]
      dsimp only [g]
      rw [OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc_fromEuc,
          OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.toEuc_fromEuc,
          f.dist_eq,
          OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.dist_sq_toEuc]
