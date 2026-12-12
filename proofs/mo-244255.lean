import OMAStatements.S_mo_244255

open OMA.S_mo_244255 MeasureTheory Filter Topology

namespace OMA.P_mo_244255

theorem swapped {r : ℕ} {j k : ℤ} (h : inside r j k) : inside r k j :=
  ⟨h.2.1, h.1, by simpa only [abs_sub_comm k j] using h.2.2⟩

theorem transpose_refines {r : ℕ} {a : ℕ → ℝ} {B : Table}
    (h : Refines r a B) : Refines r a (transposeTable B) := by
  constructor
  · exact fun j k hjk => h.1 k j (fun hkj => hjk (swapped hkj))
  · intro j k hjk
    unfold transposeTable
    rw [← h.2 k j (swapped hjk)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    ring

theorem linear_refines {r : ℕ} {a : ℕ → ℝ} {B D : Table}
    (hb : Refines r a B) (hd : Refines r a D) (c d : ℝ) :
    Refines r a (fun j k => c * B j k + d * D j k) := by
  constructor
  · intro j k hjk
    simp [hb.1 j k hjk, hd.1 j k hjk]
  · intro j k hjk
    have distribute (p b e : ℝ) : p * (c * b + d * e) = c * (p * b) + d * (p * e) := by
      ring
    simp_rw [distribute, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hb.2 j k hjk, hd.2 j k hjk]

theorem zero_mem (r : ℕ) : (0 : ℤ) ∈ shifts r := by
  have hr : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
  simp [shifts, hr]

theorem coded_sum (r : ℕ) (f : ℤ → ℝ) :
    (∑ j ∈ shifts r, coded j * f j) = f 0 := by
  classical
  rw [Finset.sum_eq_single_of_mem 0 (zero_mem r)]
  · simp [coded]
  · intro j _ hj
    simp [coded, hj]

theorem coded_norm (r : ℕ) (w : ℤ → ℝ) (B : Table) :
    normRow r coded w B = ∑ j ∈ shifts r, w j * B j 0 := by
  unfold normRow
  simp_rw [mul_assoc, ← Finset.mul_sum, coded_sum]

theorem transpose_integral (φ : ℝ → ℝ) (j k : ℤ) :
    transposeTable (coeff φ) j k = ∫ x : ℝ, φ x * φ (x - j) * deriv φ (x - k) := by
  unfold transposeTable coeff
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

theorem output_eq (φ : ℝ → ℝ) (h : Regular φ) :
    output (coeff φ) (coeff φ) = first φ := by
  funext j k
  obtain ⟨hf, hg, hb, ht⟩ := h.2 j k
  let f := fun x : ℝ => deriv φ x * φ (x - j) * φ (x - k)
  let g := fun x : ℝ => φ x * deriv φ (x - j) * φ (x - k)
  let q := fun x : ℝ => φ x * φ (x - j) * deriv φ (x - k)
  have hq : Integrable q := (h.2 k j).2.1.congr (Eventually.of_forall fun x => by
    dsimp [q]
    ring)
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => φ y * φ (y - j) * φ (y - k)) ((f + g + q) x) x := by
    have hs (i : ℤ) : HasDerivAt (fun y : ℝ => φ (y - i)) (deriv φ (x - i)) x := by
      simpa only [mul_one, Function.comp_def] using
        ((h.1 (x - i)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (i : ℝ)))
    have hp := ((h.1 x).hasDerivAt.mul (hs j)).mul (hs k)
    change HasDerivAt (fun y : ℝ => φ y * φ (y - j) * φ (y - k))
      ((deriv φ x * φ (x - j) + φ x * deriv φ (x - j)) * φ (x - k) +
        φ x * φ (x - j) * deriv φ (x - k)) x at hp
    convert hp using 1
    simp only [Pi.add_apply, f, g, q]
    ring
  have hz := integral_of_hasDerivAt_of_tendsto hd ((hf.add hg).add hq) hb ht
  change (∫ x, (f + g + q) x) = (0 : ℝ) - 0 at hz
  have hfi : Integrable f := hf
  have hgi : Integrable g := hg
  rw [integral_add' (hfi.add hgi) hq, integral_add' hfi hgi, sub_zero] at hz
  have hqeq : (∫ x, q x) = coeff φ k j := (transpose_integral φ j k).symm
  change (∫ x, f x) + coeff φ j k + (∫ x, q x) = 0 at hz
  rw [hqeq] at hz
  change -coeff φ j k - coeff φ k j = ∫ x, f x
  linarith

end OMA.P_mo_244255

open OMA.P_mo_244255

theorem OMA.solution : type_of% @OMA.S_mo_244255.main := by
  classical
  intro φ hφ
  have hm (i : ℤ) : momentZero φ i = 1 := by
    rw [momentZero, integral_sub_right_eq_self, hφ]
  refine ⟨fun i => ⟨hm i, ?_⟩, transpose_integral φ, ?_⟩
  · rw [hm]
    by_cases hi : i = 0 <;> simp [coded, hi]
  intro r a w
  refine ⟨fun B => ⟨coded_sum r (fun j => B j 0), ?_, coded_norm r w B, ?_⟩, ?_⟩
  · simp [row, hm]
  · simp [normRow, hm]
  intro h
  have ho := output_eq φ h
  refine ⟨ho, ?_⟩
  by_cases hB : Solves r a w (coeff φ)
  · right
    let B := coeff φ
    have hz : B 0 0 = 0 := (coded_sum r (fun j => B j 0)).symm.trans hB.2.1
    have hc (j : ℤ) : B j 0 + 2 * B 0 j = 0 := by
      have he := congrFun (congrFun ho j) 0
      have heq : first φ j 0 = B 0 j := by
        change (∫ x : ℝ, deriv φ x * φ (x - j) * φ (x - (0 : ℤ))) =
          ∫ x : ℝ, φ x * deriv φ (x - (0 : ℤ)) * φ (x - j)
        push_cast
        simp only [sub_zero]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [heq] at he
      change -B j 0 - B 0 j = B 0 j at he
      linarith
    have hn : (∑ j ∈ shifts r, w j * B j 0) = 1 := (coded_norm r w B).symm.trans hB.2.2
    have hs (c d : ℝ) (hcd : c - d / 2 = 1) :
        Solves r a w (fun j k => c * B j k + d * B k j) := by
      have hcol (j : ℤ) : c * B j 0 + d * B 0 j = B j 0 := by
        have hc' : B 0 j = -(B j 0) / 2 := by linarith [hc j]
        rw [hc', show c * B j 0 + d * (-B j 0 / 2) = (c - d / 2) * B j 0 by ring, hcd, one_mul]
      refine ⟨linear_refines hB.1 (transpose_refines hB.1) c d, ?_, ?_⟩
      · rw [row, coded_sum, hcol, hz]
      · simpa only [coded_norm, hcol] using hn
    refine ⟨_, _, hs 2 2 (by norm_num), hs 0 (-2) (by norm_num), ?_, ?_⟩
    · intro j
      rw [← ho]
      dsimp [output, B]
      ring
    · have hex : ∃ j ∈ shifts r, B j 0 ≠ 0 := by
        by_contra! hh
        have he : (∑ j ∈ shifts r, w j * B j 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hh j hj, mul_zero]
        linarith
      obtain ⟨j, hj, hjn⟩ := hex
      refine ⟨j, 0, ⟨hj, zero_mem r, ?_⟩, fun e => hjn (e ▸ hz), ?_⟩
      · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
        simpa only [sub_zero] using abs_le.mpr ⟨hl, hu⟩
      · rw [← ho]
        change -(2 * B j 0 + 2 * B 0 j) - (0 * B 0 j + (-2) * B j 0) ≠ -B j 0 - B 0 j
        intro he
        apply hjn
        linarith [hc j]
  · exact Or.inl hB
