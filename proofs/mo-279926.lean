import OMAStatements.S_mo_279926

open OMA.S_mo_279926

namespace OMA.P_mo_279926

private def walkSum {k : ℕ} (t : Arc k → ZMod 2) : Walk k → ZMod 2
  | [] => 0
  | (a, _) :: w => t a + walkSum t w

private lemma liftSheet_eq_add_walkSum {k : ℕ} (t : Arc k → ZMod 2) (w : Walk k) (b : ZMod 2) :
    liftSheet t w b = b + walkSum t w := by
  induction w generalizing b with
  | nil => simp [liftSheet, walkSum]
  | cons x w ih =>
    rcases x with ⟨a, s⟩
    simp [liftSheet, walkSum, ih, add_assoc]

private lemma forall_liftSheet_eq_iff {k : ℕ} (t : Arc k → ZMod 2) (w : Walk k) :
    (∀ b, liftSheet t w b = b) ↔ walkSum t w = 0 := by
  simp [liftSheet_eq_add_walkSum]

private def powers2 {k : ℕ} (a : Arc k) : Coord k → ZMod 2 :=
  fun j => (powers a j : ZMod 2)

private def row2 {k : ℕ} (w : Walk k) : Coord k → ZMod 2 :=
  fun j => (row w j : ZMod 2)

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, ← two_mul]
  norm_num
  left
  rfl

private lemma row2_nil {k : ℕ} : row2 (k := k) [] = 0 := by
  ext j
  simp [row2, row]

private lemma row2_cons {k : ℕ} (a : Arc k) (s : Bool) (w : Walk k) :
    row2 ((a, s) :: w) = powers2 a + row2 w := by
  ext j
  cases s with
  | true => simp [row2, powers2, row]
  | false => simp [row2, powers2, row, zmod2_neg_eq]

private lemma row2_triangle {k : ℕ} (i : Fin k) : row2 (triangle i) = 0 := by
  ext j
  simp [row2, triangle, around, row, powers]

private def dualToArc {k : ℕ} (φ : Module.Dual (ZMod 2) (Coord k → ZMod 2)) : Arc k → ZMod 2 :=
  fun a => φ (powers2 a)

private lemma walkSum_dualToArc {k : ℕ} (φ : Module.Dual (ZMod 2) (Coord k → ZMod 2)) (w : Walk k) :
    walkSum (dualToArc φ) w = φ (row2 w) := by
  induction w with
  | nil => simp [walkSum, row2_nil]
  | cons x w ih =>
    rcases x with ⟨a, s⟩
    simp [walkSum, dualToArc, row2_cons, ih, map_add]

private def arcToDual {k : ℕ} (t : Arc k → ZMod 2) : Module.Dual (ZMod 2) (Coord k → ZMod 2) where
  toFun v := ∑ j : Coord k, v j * (if j.2 then t (j.1, .doublePrime) else t (j.1, .z))
  map_add' u v := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

private lemma arcToDual_powers2_z {k : ℕ} (t : Arc k → ZMod 2) (i : Fin k) :
    arcToDual t (powers2 (i, .z)) = t (i, .z) := by
  simp only [arcToDual, LinearMap.coe_mk, AddHom.coe_mk, powers2, powers]
  rw [Finset.sum_eq_single (i, false)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma arcToDual_powers2_doublePrime {k : ℕ} (t : Arc k → ZMod 2) (i : Fin k) :
    arcToDual t (powers2 (i, .doublePrime)) = t (i, .doublePrime) := by
  simp only [arcToDual, LinearMap.coe_mk, AddHom.coe_mk, powers2, powers]
  rw [Finset.sum_eq_single (i, true)]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma arcToDual_powers2_prime {k : ℕ} (t : Arc k → ZMod 2) (i : Fin k) :
    arcToDual t (powers2 (i, .prime)) = -(t (i, .z) + t (i, .doublePrime)) := by
  have h : powers2 (i, .prime) = -(powers2 (i, .z) + powers2 (i, .doublePrime)) := by
    ext j
    simp [powers2, powers]
  rw [h, map_neg, map_add, arcToDual_powers2_z, arcToDual_powers2_doublePrime]

private lemma dualToArc_arcToDual {k : ℕ} (t : Arc k → ZMod 2)
    (ht : ∀ i b, liftSheet t (triangle i) b = b) :
    dualToArc (arcToDual t) = t := by
  ext ⟨i, sh⟩
  cases sh with
  | z => exact arcToDual_powers2_z t i
  | doublePrime => exact arcToDual_powers2_doublePrime t i
  | prime =>
    simp only [dualToArc, arcToDual_powers2_prime]
    have htri := (forall_liftSheet_eq_iff t (triangle i)).mp (ht i)
    simp only [triangle, around, List.map, walkSum, add_zero] at htri
    calc -(t (i, .z) + t (i, .doublePrime))
        = -(t (i, .z) + t (i, .doublePrime)) + (t (i, .z) + (t (i, .prime) + t (i, .doublePrime))) := by
          rw [htri, add_zero]
      _ = t (i, .prime) := by ring

private lemma adjustable_iff_mem_span {k : ℕ} (edges : Fin k → List (Arc k)) (m : Walk k) :
    adjustable edges m ↔
      row2 m ∈ Submodule.span (ZMod 2) (Set.range fun i => row2 (around (edges i))) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun i => -(n i : ZMod 2), ?_⟩
    ext j
    have h0 : ((row m j + ∑ i, n i * row (around (edges i)) j : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hn j)
    push_cast at h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row2]
    calc ∑ i, -(n i : ZMod 2) * (row (around (edges i)) j : ZMod 2)
        = (row m j : ZMod 2) - ((row m j : ZMod 2) + ∑ i, (n i : ZMod 2) * (row (around (edges i)) j : ZMod 2)) := by
          simp [Finset.sum_neg_distrib]
      _ = (row m j : ZMod 2) := by rw [h0, sub_zero]
  · rintro ⟨c, hc⟩
    refine ⟨fun i => -((c i).val : ℤ), fun j => ?_⟩
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    have hcj : ∑ i, c i * row2 (around (edges i)) j = row2 m j := by
      have := congr_fun hc j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    push_cast
    simp only [ZMod.natCast_zmod_val, neg_mul, Finset.sum_neg_distrib]
    change row2 m j + -(∑ i, c i * row2 (around (edges i)) j) = 0
    rw [hcj, add_neg_cancel]

end OMA.P_mo_279926

open OMA.P_mo_279926

theorem OMA.solution : type_of% @OMA.S_mo_279926.main := by
  intro k edges m
  rw [adjustable_iff_mem_span]
  let W : Subspace (ZMod 2) (Coord k → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun i => row2 (around (edges i)))
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (row2 m)]
  have hmem : ∀ φ : Module.Dual (ZMod 2) (Coord k → ZMod 2),
      φ ∈ W.dualAnnihilator ↔ ∀ i, φ (row2 (around (edges i))) = 0 := by
    intro φ
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h i
      exact h _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro h v hv
      refine Submodule.span_induction ?_ (map_zero φ) (fun x y _ _ hx hy => by simp [hx, hy])
        (fun a x _ hx => by simp [hx]) hv
      rintro _ ⟨i, rfl⟩
      exact h i
  constructor
  · intro h t ⟨htri, hedge⟩
    rw [forall_liftSheet_eq_iff]
    have hdual : dualToArc (arcToDual t) = t := dualToArc_arcToDual t htri
    rw [← hdual, walkSum_dualToArc]
    apply h (arcToDual t)
    rw [hmem]
    intro i
    rw [← walkSum_dualToArc, hdual, ← forall_liftSheet_eq_iff]
    exact hedge i
  · intro h φ hφ
    rw [← walkSum_dualToArc, ← forall_liftSheet_eq_iff]
    apply h (dualToArc φ)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [forall_liftSheet_eq_iff, walkSum_dualToArc, row2_triangle, map_zero]
    · rw [forall_liftSheet_eq_iff, walkSum_dualToArc]
      exact (hmem φ).mp hφ i
