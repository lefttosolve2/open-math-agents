import OMAStatements.S_mo_254409

/-!
A closed uncountable planar set contains a copy of the Cantor space. Map this
copy onto a cube by Hausdorff–Alexandroff and extend the cube-valued map by
Tietze. Use its coordinates as imaginary parts of unit complex numbers. The
imaginary-part projection of the resulting total space contains the cube, so
the cube's dimension is a lower bound for the dimension of the total space.
-/

open Set MeasureTheory
open scoped ENNReal unitInterval

noncomputable section

namespace OMA.S_mo_254409

private theorem continuous_phase : Continuous phase := by
  have hreal : Continuous (fun a : I => Real.sqrt (1 - (a : ℝ) ^ 2)) :=
    (continuous_const.sub (continuous_subtype_val.pow 2)).sqrt
  change Continuous (fun a : I => Complex.mk (Real.sqrt (1 - (a : ℝ) ^ 2)) (a : ℝ))
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp hreal).add
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)

private theorem norm_phase (a : I) : ‖phase a‖ = 1 := by
  have ha : (a : ℝ) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg a.property.1 (sub_nonneg.mpr a.property.2)]
  have hs := Real.sq_sqrt (sub_nonneg.mpr ha)
  have hn : Complex.normSq (phase a) = 1 := by
    simp only [phase, Complex.normSq_apply, ← sq]
    linarith only [hs]
  rw [Complex.norm_def, hn, Real.sqrt_one]

private theorem isometry_rotateFiber {k : ℕ} [NeZero k] (u : Fin k → I) :
    Isometry (rotateFiber u) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [rotateFiber, dist_eq_norm, ← mul_sub, norm_phase]

private theorem continuous_placement {k : ℕ} [NeZero k] {B F : Set ℂ}
    (u : C(ℂ, Fin k → I)) : Continuous (placement (B := B) (F := F) u) := by
  have hb : Continuous (fun p : B × F => (p.1 : ℂ)) := continuous_subtype_val.comp continuous_fst
  have hf : Continuous (fun p : B × F => (p.2 : ℂ)) := continuous_subtype_val.comp continuous_snd
  have hu (i : Fin k) : Continuous (fun p : B × F => phase (u p.1 i)) :=
    continuous_phase.comp ((continuous_apply i).comp (u.continuous.comp hb))
  exact hb.prodMk (((hu 0).mul hf).prodMk (continuous_pi hu))

private theorem injective_placement {k : ℕ} [NeZero k] {B F : Set ℂ}
    (u : C(ℂ, Fin k → I)) : Function.Injective (placement (B := B) (F := F) u) := by
  rintro ⟨b, z⟩ ⟨b', z'⟩ hp
  have hb : b = b' := Subtype.ext (congrArg Prod.fst hp)
  subst b'
  exact Prod.ext rfl (Subtype.ext ((isometry_rotateFiber (u b)).injective (congrArg Prod.snd hp)))

private theorem exists_cube_map {B : Set ℂ} (hB : IsClosed B) (hBu : ¬B.Countable) (k : ℕ) :
    ∃ u : C(ℂ, Fin k → I), Set.SurjOn u B univ := by
  obtain ⟨e, hsub, hcont, hinj⟩ := hB.exists_nat_bool_injection_of_not_countable hBu
  obtain ⟨g, hg, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact (Fin k → I)
  obtain ⟨u, hu⟩ := (⟨g, hg⟩ : C((ℕ → Bool), Fin k → I)).exists_extension'
    (hcont.isClosedEmbedding hinj)
  refine ⟨u, ?_⟩
  intro y _
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨e x, hsub (mem_range_self x), congrFun hu x⟩

private def readCube {k : ℕ} (x : ℂ × (ℂ × (Fin k → ℂ))) : Fin k → ℝ :=
  fun i => (x.2.2 i).im

private theorem lipschitz_readCube (k : ℕ) : LipschitzWith 1 (readCube (k := k)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  calc
    dist (readCube x i) (readCube y i) ≤ dist (x.2.2 i) (y.2.2 i) := by
      simpa [readCube, Real.dist_eq, Complex.dist_eq] using
        Complex.abs_im_le_norm (x.2.2 i - y.2.2 i)
    _ ≤ dist x.2.2 y.2.2 := dist_le_pi_dist _ _ i
    _ ≤ dist x.2 y.2 := le_max_right _ _
    _ ≤ dist x y := le_max_right _ _

private theorem dimH_total_lower {k : ℕ} [NeZero k] {B F : Set ℂ}
    (hF : F.Nonempty) (u : C(ℂ, Fin k → I)) (hu : Set.SurjOn u B univ) :
    (k : ℝ≥0∞) ≤ dimH (total B F u) := by
  let c : Fin k → ℝ := fun _ => 1 / 2
  have hball : Metric.ball c (1 / 2) ⊆ readCube '' total B F u := by
    intro y hy
    have hcoord (i : Fin k) : dist (y i) (c i) < 1 / 2 :=
      (dist_le_pi_dist y c i).trans_lt (Metric.mem_ball.mp hy)
    let a : Fin k → I := fun i =>
      ⟨y i, by
        have hi := hcoord i
        rw [Real.dist_eq, abs_lt] at hi
        change -(1 / 2 : ℝ) < y i - 1 / 2 ∧ y i - 1 / 2 < 1 / 2 at hi
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩⟩
    obtain ⟨b, hb, hba⟩ := hu (mem_univ a)
    obtain ⟨z, hz⟩ := hF
    refine ⟨placement u (⟨b, hb⟩, ⟨z, hz⟩), mem_range_self _, ?_⟩
    funext i
    change ((u b i : I) : ℝ) = y i
    rw [hba]
  calc
    (k : ℝ≥0∞) = dimH (Metric.ball c (1 / 2)) :=
      (Real.dimH_ball_pi_fin c (by norm_num : (0 : ℝ) < 1 / 2)).symm
    _ ≤ dimH (readCube '' total B F u) := dimH_mono hball
    _ ≤ dimH (total B F u) := (lipschitz_readCube k).dimH_image_le _

private theorem dimH_plane_le (S : Set ℂ) : dimH S ≤ 2 := by
  calc
    dimH S ≤ dimH (univ : Set ℂ) := dimH_mono (subset_univ _)
    _ = 2 := by rw [Real.dimH_univ_eq_finrank, Complex.finrank_real_complex]; norm_num

private theorem dimH_pair_le (S : Set (ℂ × ℂ)) : dimH S ≤ 4 := by
  calc
    dimH S ≤ dimH (univ : Set (ℂ × ℂ)) := dimH_mono (subset_univ _)
    _ = 4 := by
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Complex.finrank_real_complex]
      norm_num

end OMA.S_mo_254409

open OMA.S_mo_254409

theorem OMA.solution : type_of% @OMA.S_mo_254409.main := by
  intro B F hB hBu hF hFn n
  obtain ⟨u, hu⟩ := exists_cube_map hB.isClosed hBu (n + 5)
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let e := ((continuous_placement (B := B) (F := F) u).isClosedEmbedding
    (injective_placement u)).isEmbedding.toHomeomorph
  have hdim : (n + 5 : ℝ≥0∞) ≤ dimH (total B F u) := by
    exact_mod_cast dimH_total_lower hFn u hu
  have hfive : (5 : ℝ≥0∞) ≤ n + 5 := le_add_left le_rfl
  have hfour : (4 : ℝ≥0∞) < dimH (total B F u) :=
    (by norm_num : (4 : ℝ≥0∞) < 5).trans_le (hfive.trans hdim)
  refine ⟨u, fun x => isometry_rotateFiber (u x), ⟨e, fun p => rfl⟩, hdim, ?_, ?_⟩
  · exact (calc
      dimH B + dimH F ≤ 2 + 2 := add_le_add (dimH_plane_le B) (dimH_plane_le F)
      _ = 4 := by norm_num).trans_lt hfour
  · exact (dimH_pair_le _).trans_lt hfour
