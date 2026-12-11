import OMAStatements.S_mo_339767
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct
open OMA.S_mo_339767

/-! ### Section 1: Dehn Invariant Vanishing for Rational Angles & General Rank Bounds -/

private lemma tmul_rat_pi_eq_zero (r : ℝ) (q : ℚ) :
    r ⊗ₜ[ℤ] (QuotientAddGroup.mk ((q : ℝ) * Real.pi) : AngleQuot) = 0 := by
  let d : ℕ := 2 * q.den
  have hd_pos : 0 < d := Nat.mul_pos (by norm_num) q.pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
  have hr : r = ((d : ℤ) : ℤ) • (r / (d : ℝ)) := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ r hd_ne]
  rw [hr, TensorProduct.smul_tmul]
  have hzero : ((d : ℤ) : ℤ) • (QuotientAddGroup.mk ((q : ℝ) * Real.pi) : AngleQuot) = 0 := by
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨q.num, ?_⟩
    dsimp only
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast]
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt q.pos)
    dsimp [d]
    rw [hq]
    push_cast
    field_simp [hqden]
  rw [hzero, TensorProduct.tmul_zero]

private lemma angleSpan_finiteDimensional (T : Tetrahedron) :
    Module.Finite ℚ (Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi})) := by
  have hfin : (Set.range (dihedralAngle T) ∪ {Real.pi}).Finite :=
    (Set.finite_range (dihedralAngle T)).union (Set.finite_singleton Real.pi)
  exact Module.Finite.span_of_finite ℚ hfin

private lemma finrank_span_pi :
    Module.finrank ℚ (Submodule.span ℚ ({Real.pi} : Set ℝ)) = 1 := by
  have hli : LinearIndependent ℚ (fun _ : Fin 1 => Real.pi) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 : (g 0 : ℝ) * Real.pi = 0 := by
      simpa [Fin.sum_univ_one, Rat.smul_def] using hg
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right Real.pi_ne_zero)
  have hrange : Set.range (fun _ : Fin 1 => Real.pi) = {Real.pi} := by
    ext x
    simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_span_pair_eq_two {α : ℝ} (hα : ∀ q : ℚ, α ≠ (q : ℝ) * Real.pi) :
    Module.finrank ℚ (Submodule.span ℚ ({α, Real.pi} : Set ℝ)) = 2 := by
  have hli : LinearIndependent ℚ ![α, Real.pi] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) * α + (g 1 : ℝ) * Real.pi = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have h0r : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h0
      have hq : α = ((-g 1 / g 0 : ℚ) : ℝ) * Real.pi := by
        push_cast
        field_simp [h0r]
        linarith
      exact hα (-g 1 / g 0) hq
    have hg1 : g 1 = 0 := by
      rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
      have h1r : (g 1 : ℝ) = 0 := (mul_eq_zero.mp hsum).resolve_right Real.pi_ne_zero
      exact Rat.cast_eq_zero.mp h1r
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hrange : Set.range (![α, Real.pi] : Fin 2 → ℝ) = {α, Real.pi} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma angleRank_bounds (T : Tetrahedron) :
    1 ≤ angleRank T ∧ angleRank T ≤ 7 := by
  have : Module.Finite ℚ (Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi})) :=
    angleSpan_finiteDimensional T
  constructor
  · have hle : Submodule.span ℚ ({Real.pi} : Set ℝ) ≤
        Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi}) :=
      Submodule.span_mono Set.subset_union_right
    calc 1 = Module.finrank ℚ (Submodule.span ℚ ({Real.pi} : Set ℝ)) := finrank_span_pi.symm
      _ ≤ angleRank T := Submodule.finrank_mono hle
  · let S : Finset ℝ := Finset.univ.image (dihedralAngle T) ∪ {Real.pi}
    have hS : (S : Set ℝ) = Set.range (dihedralAngle T) ∪ {Real.pi} := by
      ext x
      simp [S]
    unfold angleRank
    rw [← hS]
    have hcard : S.card ≤ 7 := by
      calc S.card ≤ (Finset.univ.image (dihedralAngle T)).card + ({Real.pi} : Finset ℝ).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin 6)).card + 1 := by
            have := Finset.card_image_le (f := dihedralAngle T) (s := Finset.univ)
            simpa using Nat.add_le_add_right this 1
        _ = 7 := by norm_num
    exact le_trans (finrank_span_le_card (S : Set ℝ)) (by simpa using hcard)

private lemma angleRank_eq_one_iff (T : Tetrahedron) :
    angleRank T = 1 ↔ ∀ e : Fin 6, ∃ q : ℚ, dihedralAngle T e = (q : ℝ) * Real.pi := by
  have : Module.Finite ℚ (Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi})) :=
    angleSpan_finiteDimensional T
  have hle : Submodule.span ℚ ({Real.pi} : Set ℝ) ≤
      Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi}) :=
    Submodule.span_mono Set.subset_union_right
  constructor
  · intro hr e
    by_contra hnot
    push Not at hnot
    have hle_pair : Submodule.span ℚ ({dihedralAngle T e, Real.pi} : Set ℝ) ≤
        Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi}) := by
      refine Submodule.span_le.mpr ?_
      intro x hx
      rcases hx with rfl | rfl
      · exact Submodule.subset_span (Or.inl ⟨e, rfl⟩)
      · exact Submodule.subset_span (Or.inr rfl)
    have h2 : 2 ≤ angleRank T := by
      calc 2 = Module.finrank ℚ (Submodule.span ℚ ({dihedralAngle T e, Real.pi} : Set ℝ)) :=
            (finrank_span_pair_eq_two hnot).symm
        _ ≤ angleRank T := Submodule.finrank_mono hle_pair
    omega
  · intro hrat
    have hle2 : Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi}) ≤
        Submodule.span ℚ ({Real.pi} : Set ℝ) := by
      refine Submodule.span_le.mpr ?_
      intro x hx
      rcases hx with ⟨e, rfl⟩ | rfl
      · rcases hrat e with ⟨q, hq⟩
        change dihedralAngle T e ∈ Submodule.span ℚ ({Real.pi} : Set ℝ)
        rw [Submodule.mem_span_singleton]
        exact ⟨q, by rw [Rat.smul_def, hq]⟩
      · exact Submodule.subset_span (Set.mem_singleton Real.pi)
    have heq : Submodule.span ℚ (Set.range (dihedralAngle T) ∪ {Real.pi}) =
        Submodule.span ℚ ({Real.pi} : Set ℝ) := le_antisymm hle2 hle
    unfold angleRank
    rw [heq, finrank_span_pi]

private lemma dehnInvariant_eq_zero_of_angleRank_eq_one (T : Tetrahedron) (hr : angleRank T = 1) :
    dehnInvariant T = 0 := by
  have hrat := (angleRank_eq_one_iff T).mp hr
  unfold dehnInvariant
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases hrat e with ⟨q, hq⟩
  rw [hq]
  exact tmul_rat_pi_eq_zero (edgeLength T e) q

/-! ### Section 2: Irrationality of `arccos(1/3) / π` & Non-Vanishing in `ℝ ⊗[ℤ] (ℝ / 2πℤ)` -/

private def chebA : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * chebA (n + 1) - 9 * chebA n

private lemma cos_mul_arccos_one_third (n : ℕ) :
    Real.cos ((n : ℝ) * Real.arccos (1 / 3)) = (chebA n : ℝ) / (3 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebA]
    | 1 =>
      simp only [chebA, Nat.cast_one, one_mul, Int.cast_one, pow_one]
      exact Real.cos_arccos (by norm_num) (by norm_num)
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hcos1 : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
        Real.cos_arccos (by norm_num) (by norm_num)
      have hsum : Real.cos (((m + 2 : ℕ) : ℝ) * Real.arccos (1 / 3)) +
          Real.cos ((m : ℝ) * Real.arccos (1 / 3)) =
          2 * Real.cos (((m + 1 : ℕ) : ℝ) * Real.arccos (1 / 3)) * Real.cos (Real.arccos (1 / 3)) := by
        have h1 : (((m + 2 : ℕ) : ℝ) * Real.arccos (1 / 3)) =
            (((m + 1 : ℕ) : ℝ) * Real.arccos (1 / 3)) + Real.arccos (1 / 3) := by push_cast; ring
        have h2 : ((m : ℝ) * Real.arccos (1 / 3)) =
            (((m + 1 : ℕ) : ℝ) * Real.arccos (1 / 3)) - Real.arccos (1 / 3) := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [hm1, hm0, hcos1] at hsum
      have hcheb : (chebA (m + 2) : ℝ) = 2 * (chebA (m + 1) : ℝ) - 9 * (chebA m : ℝ) := by
        simp only [chebA]
        push_cast
        ring
      rw [hcheb]
      have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
      have hgoal : Real.cos (((m + 2 : ℕ) : ℝ) * Real.arccos (1 / 3)) =
          2 * ((chebA (m + 1) : ℝ) / (3 : ℝ) ^ (m + 1)) * (1 / 3) -
            (chebA m : ℝ) / (3 : ℝ) ^ m := by linarith
      rw [hgoal, pow_succ, pow_succ]
      field_simp [h3]
      ring

private lemma not_three_dvd_chebA : ∀ n : ℕ, 1 ≤ n → ¬ (3 : ℤ) ∣ chebA n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      simp only [chebA]
      omega
    | 2 =>
      simp only [chebA]
      omega
    | m + 3 =>
      have hprev := ih (m + 2) (by omega) (by omega)
      intro hdvd
      have hdef : chebA (m + 3) = 2 * chebA (m + 2) - 9 * chebA (m + 1) := rfl
      rw [hdef] at hdvd
      apply hprev
      have h2 : (3 : ℤ) ∣ 2 * chebA (m + 2) := by
        have h9 : (3 : ℤ) ∣ 9 * chebA (m + 1) := ⟨3 * chebA (m + 1), by ring⟩
        have hadd := dvd_add hdvd h9
        have heq : 2 * chebA (m + 2) - 9 * chebA (m + 1) + 9 * chebA (m + 1) =
            2 * chebA (m + 2) := by ring
        rwa [heq] at hadd
      omega

private lemma arccos_one_third_not_rat_mul_pi (q : ℚ) :
    Real.arccos (1 / 3) ≠ (q : ℝ) * Real.pi := by
  intro hq
  let m : ℕ := 2 * q.den
  have hm_pos : 1 ≤ m := by
    have := q.pos
    omega
  have hm_eq : (m : ℝ) * Real.arccos (1 / 3) = ((q.num : ℝ) * (2 * Real.pi)) := by
    rw [hq]
    have hqr : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt q.pos)
    dsimp [m]
    rw [hqr]
    push_cast
    field_simp [hqden]
  have hcos_one : Real.cos ((m : ℝ) * Real.arccos (1 / 3)) = 1 := by
    rw [hm_eq]
    have h := Real.cos_add_int_mul_two_pi 0 q.num
    simp only [zero_add, Real.cos_zero] at h
    exact h
  rw [cos_mul_arccos_one_third m] at hcos_one
  have h3pos : (3 : ℝ) ^ m ≠ 0 := by positivity
  have heq_real : (chebA m : ℝ) = (3 : ℝ) ^ m := by
    rwa [div_eq_one_iff_eq h3pos] at hcos_one
  have heq_int : chebA m = (3 : ℤ) ^ m := by exact_mod_cast heq_real
  have hdvd : (3 : ℤ) ∣ chebA m := by
    rw [heq_int]
    exact dvd_pow_self 3 (by omega)
  exact not_three_dvd_chebA m hm_pos hdvd

private lemma tmul_ne_zero_of_not_rat_mul_pi {r α : ℝ} (hr : r ≠ 0)
    (hα : ∀ q : ℚ, α ≠ (q : ℝ) * Real.pi) :
    r ⊗ₜ[ℤ] (QuotientAddGroup.mk α : AngleQuot) ≠ 0 := by
  have hli : LinearIndependent ℚ ![α, Real.pi] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℝ) * α + (g 1 : ℝ) * Real.pi = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      have h0r : (g 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h0
      have hq : α = ((-g 1 / g 0 : ℚ) : ℝ) * Real.pi := by
        push_cast
        field_simp [h0r]
        linarith
      exact hα (-g 1 / g 0) hq
    have hg1 : g 1 = 0 := by
      rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hsum
      have h1r : (g 1 : ℝ) = 0 := (mul_eq_zero.mp hsum).resolve_right Real.pi_ne_zero
      exact Rat.cast_eq_zero.mp h1r
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range (![α, Real.pi] : Fin 2 → ℝ))
  let b : Module.Basis (Fin 2) ℚ W := Module.Basis.span hli
  let f₀ : W →ₗ[ℚ] ℚ := b.coord 0
  obtain ⟨f, hf⟩ := LinearMap.exists_extend f₀
  have hf_alpha : f α = 1 := by
    have hmem : α ∈ W := Submodule.subset_span ⟨0, rfl⟩
    have hb0 : (⟨α, hmem⟩ : W) = b 0 := (Module.Basis.span_apply hli 0).symm
    calc f α = (f.comp W.subtype) ⟨α, hmem⟩ := rfl
      _ = f₀ ⟨α, hmem⟩ := by rw [hf]
      _ = b.coord 0 (b 0) := by rw [hb0]
      _ = 1 := by simp
  have hf_pi : f Real.pi = 0 := by
    have hmem : Real.pi ∈ W := Submodule.subset_span ⟨1, rfl⟩
    have hb1 : (⟨Real.pi, hmem⟩ : W) = b 1 := (Module.Basis.span_apply hli 1).symm
    calc f Real.pi = (f.comp W.subtype) ⟨Real.pi, hmem⟩ := rfl
      _ = f₀ ⟨Real.pi, hmem⟩ := by rw [hf]
      _ = b.coord 0 (b 1) := by rw [hb1]
      _ = 0 := by simp
  have hf_ker : ∀ x ∈ AddSubgroup.zmultiples (2 * Real.pi), f x = 0 := by
    rintro x ⟨k, rfl⟩
    dsimp only
    rw [zsmul_eq_mul, show ((k : ℝ) * (2 * Real.pi)) = ((2 * k : ℚ) : ℝ) * Real.pi by push_cast; ring]
    rw [← Rat.smul_def, map_smul, hf_pi, smul_zero]
  let fbar : AngleQuot →+ ℚ :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (2 * Real.pi)) f.toAddMonoidHom hf_ker
  let fbarL : AngleQuot →ₗ[ℤ] ℝ :=
    { toFun := fun y => (fbar y : ℝ)
      map_add' := fun y₁ y₂ => by simp
      map_smul' := fun n y => by simp [zsmul_eq_mul] }
  let B : ℝ →ₗ[ℤ] AngleQuot →ₗ[ℤ] ℝ :=
    { toFun := fun x =>
        { toFun := fun y => x * fbarL y
          map_add' := fun y₁ y₂ => by rw [map_add, mul_add]
          map_smul' := fun n y => by simp [zsmul_eq_mul]; ring }
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun n x => by ext y; simp [zsmul_eq_mul]; ring }
  let L : ℝ ⊗[ℤ] AngleQuot →ₗ[ℤ] ℝ := TensorProduct.lift B
  intro hzero
  have hL0 : L (r ⊗ₜ[ℤ] (QuotientAddGroup.mk α : AngleQuot)) = 0 := by
    rw [hzero, map_zero]
  have hLr : L (r ⊗ₜ[ℤ] (QuotientAddGroup.mk α : AngleQuot)) = r := by
    change r * (fbar (QuotientAddGroup.mk α) : ℝ) = r
    have : fbar (QuotientAddGroup.mk α) = f α := rfl
    rw [this, hf_alpha, Rat.cast_one, mul_one]
  exact hr (hLr.symm.trans hL0)

/-! ### Section 3: Hill's 1-Parameter Family `hillTet c` (Parametric in Opaque `(u, v)`) -/

private def symTet (u v : ℝ) : Tetrahedron :=
  { v0 := (0, 0, 0)
    v1 := (u, v, v)
    v2 := (u + v, u + v, 2 * v)
    v3 := (u + 2 * v, u + 2 * v, u + 2 * v) }

private lemma symTet_normals {u v : ℝ} (hdet : 0 < (u - v) ^ 2 * (u + 2 * v)) :
    isNonDegenerate (symTet u v) ∧
    faceNormal (symTet u v) 0 = (u ^ 2 - v ^ 2, -(u * v) + v ^ 2, -(u * v) + v ^ 2) ∧
    faceNormal (symTet u v) 1 = (-(u ^ 2) - u * v + 2 * v ^ 2, u ^ 2 + u * v - 2 * v ^ 2, 0) ∧
    faceNormal (symTet u v) 2 = (0, -(u ^ 2) - u * v + 2 * v ^ 2, u ^ 2 + u * v - 2 * v ^ 2) ∧
    faceNormal (symTet u v) 3 = (u * v - v ^ 2, u * v - v ^ 2, -(u ^ 2) + v ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold isNonDegenerate det3 dot3 cross3 vecSub symTet
    dsimp only
    have hval : (u - 0) * ((u + v - 0) * (u + 2 * v - 0) - (2 * v - 0) * (u + 2 * v - 0)) +
        (v - 0) * ((2 * v - 0) * (u + 2 * v - 0) - (u + v - 0) * (u + 2 * v - 0)) +
        (v - 0) * ((u + v - 0) * (u + 2 * v - 0) - (u + v - 0) * (u + 2 * v - 0)) =
        (u - v) ^ 2 * (u + 2 * v) := by ring
    linarith
  · unfold faceNormal faceVerts vert symTet cross3 vecSub dot3
    dsimp only
    rw [if_neg (by
      have h : ((u + v - v) * (u + 2 * v - v) - (2 * v - v) * (u + 2 * v - v)) * (0 - u) +
          ((2 * v - v) * (u + 2 * v - u) - (u + v - u) * (u + 2 * v - v)) * (0 - v) +
          ((u + v - u) * (u + 2 * v - v) - (u + v - v) * (u + 2 * v - u)) * (0 - v) =
          -((u - v) ^ 2 * (u + 2 * v)) := by ring
      linarith)]
    ext <;> ring
  · unfold faceNormal faceVerts vert symTet cross3 vecSub dot3
    dsimp only
    rw [if_pos (by
      have h : ((u + v - 0) * (u + 2 * v - 0) - (2 * v - 0) * (u + 2 * v - 0)) * (u - 0) +
          ((2 * v - 0) * (u + 2 * v - 0) - (u + v - 0) * (u + 2 * v - 0)) * (v - 0) +
          ((u + v - 0) * (u + 2 * v - 0) - (u + v - 0) * (u + 2 * v - 0)) * (v - 0) =
          (u - v) ^ 2 * (u + 2 * v) := by ring
      linarith)]
    ext <;> ring
  · unfold faceNormal faceVerts vert symTet cross3 vecSub dot3
    dsimp only
    rw [if_neg (by
      have h : ((v - 0) * (u + 2 * v - 0) - (v - 0) * (u + 2 * v - 0)) * (u + v - 0) +
          ((v - 0) * (u + 2 * v - 0) - (u - 0) * (u + 2 * v - 0)) * (u + v - 0) +
          ((u - 0) * (u + 2 * v - 0) - (v - 0) * (u + 2 * v - 0)) * (2 * v - 0) =
          -((u - v) ^ 2 * (u + 2 * v)) := by ring
      linarith)]
    ext <;> ring
  · unfold faceNormal faceVerts vert symTet cross3 vecSub dot3
    dsimp only
    rw [if_pos (by
      have h : ((v - 0) * (2 * v - 0) - (v - 0) * (u + v - 0)) * (u + 2 * v - 0) +
          ((v - 0) * (u + v - 0) - (u - 0) * (2 * v - 0)) * (u + 2 * v - 0) +
          ((u - 0) * (u + v - 0) - (v - 0) * (u + v - 0)) * (u + 2 * v - 0) =
          (u - v) ^ 2 * (u + 2 * v) := by ring
      linarith)]
    ext <;> ring

private lemma symTet_edges {u v c : ℝ}
    (hnorm_sq : u ^ 2 + 2 * v ^ 2 = 1)
    (hdot_c : 2 * u * v + v ^ 2 = c)
    (hsum_sq : (u + 2 * v) ^ 2 = 1 + 2 * c) :
    edgeLength (symTet u v) 0 = 1 ∧
    edgeLength (symTet u v) 3 = 1 ∧
    edgeLength (symTet u v) 5 = 1 ∧
    edgeLength (symTet u v) 1 = Real.sqrt (2 + 2 * c) ∧
    edgeLength (symTet u v) 4 = Real.sqrt (2 + 2 * c) ∧
    edgeLength (symTet u v) 2 = Real.sqrt (3 + 6 * c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold edgeLength edgePairs vert symTet norm3 dot3 vecSub; dsimp only
    rw [show (u - 0) * (u - 0) + (v - 0) * (v - 0) + (v - 0) * (v - 0) = u ^ 2 + 2 * v ^ 2 by ring,
      hnorm_sq, Real.sqrt_one]
  · unfold edgeLength edgePairs vert symTet norm3 dot3 vecSub; dsimp only
    rw [show (u + v - u) * (u + v - u) + (u + v - v) * (u + v - v) +
        (2 * v - v) * (2 * v - v) = u ^ 2 + 2 * v ^ 2 by ring,
      hnorm_sq, Real.sqrt_one]
  · unfold edgeLength edgePairs vert symTet norm3 dot3 vecSub; dsimp only
    rw [show (u + 2 * v - (u + v)) * (u + 2 * v - (u + v)) +
        (u + 2 * v - (u + v)) * (u + 2 * v - (u + v)) +
        (u + 2 * v - 2 * v) * (u + 2 * v - 2 * v) = u ^ 2 + 2 * v ^ 2 by ring,
      hnorm_sq, Real.sqrt_one]
  · unfold edgeLength edgePairs vert symTet norm3 dot3 vecSub; dsimp only
    rw [show (u + v - 0) * (u + v - 0) + (u + v - 0) * (u + v - 0) +
        (2 * v - 0) * (2 * v - 0) = 2 * (u ^ 2 + 2 * v ^ 2) + 2 * (2 * u * v + v ^ 2) by ring,
      hnorm_sq, hdot_c]; congr 1; ring
  · unfold edgeLength edgePairs vert symTet norm3 dot3 vecSub; dsimp only
    rw [show (u + 2 * v - u) * (u + 2 * v - u) + (u + 2 * v - v) * (u + 2 * v - v) +
        (u + 2 * v - v) * (u + 2 * v - v) = 2 * (u ^ 2 + 2 * v ^ 2) + 2 * (2 * u * v + v ^ 2) by ring,
      hnorm_sq, hdot_c]; congr 1; ring
  · unfold edgeLength edgePairs vert symTet norm3 dot3 vecSub; dsimp only
    rw [show (u + 2 * v - 0) * (u + 2 * v - 0) + (u + 2 * v - 0) * (u + 2 * v - 0) +
        (u + 2 * v - 0) * (u + 2 * v - 0) = 3 * (u + 2 * v) ^ 2 by ring,
      hsum_sq]; congr 1; ring

private lemma symTet_angles {u v c : ℝ}
    (hc1 : -(1 / 2 : ℝ) < c) (hc2 : c < 1)
    (hdet : 0 < (u - v) ^ 2 * (u + 2 * v))
    (hsub_sq : (u - v) ^ 2 = 1 - c)
    (hsum_sq : (u + 2 * v) ^ 2 = 1 + 2 * c)
    (hnorm_sq : u ^ 2 + 2 * v ^ 2 = 1)
    (hdot_c : 2 * u * v + v ^ 2 = c) :
    dihedralAngle (symTet u v) 1 = Real.pi / 2 ∧
    dihedralAngle (symTet u v) 4 = Real.pi / 2 ∧
    dihedralAngle (symTet u v) 2 = Real.pi / 3 ∧
    dihedralAngle (symTet u v) 0 = dihedralAngle (symTet u v) 5 ∧
    dihedralAngle (symTet u v) 3 = Real.pi - 2 * dihedralAngle (symTet u v) 0 ∧
    dihedralAngle (symTet u v) 3 = Real.arccos (-c / (1 + c)) := by
  have h1mc : 0 < 1 - c := by linarith
  have h1p2c : 0 < 1 + 2 * c := by linarith
  have h1pc : 0 < 1 + c := by linarith
  obtain ⟨_, hN0, hN1, hN2, hN3⟩ := symTet_normals hdet
  have hpol_n0 : (u ^ 2 - v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 =
      (1 - c) * (1 + c) := by
    rw [show (u ^ 2 - v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 =
        (u - v) ^ 2 * ((u ^ 2 + 2 * v ^ 2) + (2 * u * v + v ^ 2)) by ring,
      hsub_sq, hnorm_sq, hdot_c]
  have hpol_n1 : (-(u ^ 2) - u * v + 2 * v ^ 2) ^ 2 + (u ^ 2 + u * v - 2 * v ^ 2) ^ 2 =
      2 * (1 - c) * (1 + 2 * c) := by
    rw [show (-(u ^ 2) - u * v + 2 * v ^ 2) ^ 2 + (u ^ 2 + u * v - 2 * v ^ 2) ^ 2 =
        2 * (u - v) ^ 2 * (u + 2 * v) ^ 2 by ring,
      hsub_sq, hsum_sq]
  have hn0_norm : norm3 (faceNormal (symTet u v) 0) = Real.sqrt ((1 - c) * (1 + c)) := by
    rw [hN0]; unfold norm3 dot3; dsimp only
    rw [show (u ^ 2 - v ^ 2) * (u ^ 2 - v ^ 2) + (-(u * v) + v ^ 2) * (-(u * v) + v ^ 2) +
        (-(u * v) + v ^ 2) * (-(u * v) + v ^ 2) =
        (u ^ 2 - v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 by ring, hpol_n0]
  have hn3_norm : norm3 (faceNormal (symTet u v) 3) = Real.sqrt ((1 - c) * (1 + c)) := by
    rw [hN3]; unfold norm3 dot3; dsimp only
    rw [show (u * v - v ^ 2) * (u * v - v ^ 2) + (u * v - v ^ 2) * (u * v - v ^ 2) +
        (-(u ^ 2) + v ^ 2) * (-(u ^ 2) + v ^ 2) =
        (u ^ 2 - v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 + (-(u * v) + v ^ 2) ^ 2 by ring, hpol_n0]
  have hn1_norm : norm3 (faceNormal (symTet u v) 1) = Real.sqrt (2 * (1 - c) * (1 + 2 * c)) := by
    rw [hN1]; unfold norm3 dot3; dsimp only
    rw [show (-(u ^ 2) - u * v + 2 * v ^ 2) * (-(u ^ 2) - u * v + 2 * v ^ 2) +
        (u ^ 2 + u * v - 2 * v ^ 2) * (u ^ 2 + u * v - 2 * v ^ 2) + 0 * 0 =
        (-(u ^ 2) - u * v + 2 * v ^ 2) ^ 2 + (u ^ 2 + u * v - 2 * v ^ 2) ^ 2 by ring, hpol_n1]
  have hn2_norm : norm3 (faceNormal (symTet u v) 2) = Real.sqrt (2 * (1 - c) * (1 + 2 * c)) := by
    rw [hN2]; unfold norm3 dot3; dsimp only
    rw [show 0 * 0 + (-(u ^ 2) - u * v + 2 * v ^ 2) * (-(u ^ 2) - u * v + 2 * v ^ 2) +
        (u ^ 2 + u * v - 2 * v ^ 2) * (u ^ 2 + u * v - 2 * v ^ 2) =
        (-(u ^ 2) - u * v + 2 * v ^ 2) ^ 2 + (u ^ 2 + u * v - 2 * v ^ 2) ^ 2 by ring, hpol_n1]
  have ha1 : dihedralAngle (symTet u v) 1 = Real.pi / 2 := by
    unfold dihedralAngle edgeOpp; dsimp only; rw [hN1, hN3]; unfold dot3; dsimp only
    rw [show -((-(u ^ 2) - u * v + 2 * v ^ 2) * (u * v - v ^ 2) +
        (u ^ 2 + u * v - 2 * v ^ 2) * (u * v - v ^ 2) + 0 * (-(u ^ 2) + v ^ 2)) = 0 by ring,
      zero_div, Real.arccos_zero]
  have ha4 : dihedralAngle (symTet u v) 4 = Real.pi / 2 := by
    unfold dihedralAngle edgeOpp; dsimp only; rw [hN0, hN2]; unfold dot3; dsimp only
    rw [show -((u ^ 2 - v ^ 2) * 0 + (-(u * v) + v ^ 2) * (-(u ^ 2) - u * v + 2 * v ^ 2) +
        (-(u * v) + v ^ 2) * (u ^ 2 + u * v - 2 * v ^ 2)) = 0 by ring,
      zero_div, Real.arccos_zero]
  have ha2 : dihedralAngle (symTet u v) 2 = Real.pi / 3 := by
    unfold dihedralAngle edgeOpp; dsimp only; rw [hn1_norm, hn2_norm, hN1, hN2]; unfold dot3; dsimp only
    have hnum : -((-(u ^ 2) - u * v + 2 * v ^ 2) * 0 +
        (u ^ 2 + u * v - 2 * v ^ 2) * (-(u ^ 2) - u * v + 2 * v ^ 2) +
        0 * (u ^ 2 + u * v - 2 * v ^ 2)) = (1 - c) * (1 + 2 * c) := by
      rw [show -((-(u ^ 2) - u * v + 2 * v ^ 2) * 0 +
          (u ^ 2 + u * v - 2 * v ^ 2) * (-(u ^ 2) - u * v + 2 * v ^ 2) +
          0 * (u ^ 2 + u * v - 2 * v ^ 2)) = (u - v) ^ 2 * (u + 2 * v) ^ 2 by ring,
        hsub_sq, hsum_sq]
    rw [hnum, Real.mul_self_sqrt (by positivity)]
    have hdiv : ((1 - c) * (1 + 2 * c)) / (2 * (1 - c) * (1 + 2 * c)) = 1 / 2 := by
      rw [div_eq_iff (by positivity)]; ring
    rw [hdiv, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hcos_ratio : ((1 - c) * (1 + 2 * c)) /
      (Real.sqrt (2 * (1 - c) * (1 + 2 * c)) * Real.sqrt ((1 - c) * (1 + c))) =
      Real.sqrt ((1 + 2 * c) / (2 * (1 + c))) := by
    have hpos : 0 ≤ ((1 - c) * (1 + 2 * c)) /
        (Real.sqrt (2 * (1 - c) * (1 + 2 * c)) * Real.sqrt ((1 - c) * (1 + c))) := by positivity
    have hsq : (((1 - c) * (1 + 2 * c)) /
        (Real.sqrt (2 * (1 - c) * (1 + 2 * c)) * Real.sqrt ((1 - c) * (1 + c)))) ^ 2 =
        (1 + 2 * c) / (2 * (1 + c)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hne1 : 1 - c ≠ 0 := ne_of_gt h1mc
      have hne2 : 1 + 2 * c ≠ 0 := ne_of_gt h1p2c
      have hne3 : 1 + c ≠ 0 := ne_of_gt h1pc
      field_simp [hne1, hne2, hne3]
    rw [← Real.sqrt_sq hpos, hsq]
  have ha0_eq : dihedralAngle (symTet u v) 0 = Real.arccos (Real.sqrt ((1 + 2 * c) / (2 * (1 + c)))) := by
    unfold dihedralAngle edgeOpp; dsimp only; rw [hn2_norm, hn3_norm, hN2, hN3]; unfold dot3; dsimp only
    have hnum : -(0 * (u * v - v ^ 2) +
        (-(u ^ 2) - u * v + 2 * v ^ 2) * (u * v - v ^ 2) +
        (u ^ 2 + u * v - 2 * v ^ 2) * (-(u ^ 2) + v ^ 2)) = (1 - c) * (1 + 2 * c) := by
      rw [show -(0 * (u * v - v ^ 2) +
          (-(u ^ 2) - u * v + 2 * v ^ 2) * (u * v - v ^ 2) +
          (u ^ 2 + u * v - 2 * v ^ 2) * (-(u ^ 2) + v ^ 2)) =
          (u - v) ^ 2 * (u + 2 * v) ^ 2 by ring, hsub_sq, hsum_sq]
    rw [hnum, hcos_ratio]
  have ha5_eq : dihedralAngle (symTet u v) 5 = Real.arccos (Real.sqrt ((1 + 2 * c) / (2 * (1 + c)))) := by
    unfold dihedralAngle edgeOpp; dsimp only; rw [hn0_norm, hn1_norm, hN0, hN1]; unfold dot3; dsimp only
    have hnum : -((u ^ 2 - v ^ 2) * (-(u ^ 2) - u * v + 2 * v ^ 2) +
        (-(u * v) + v ^ 2) * (u ^ 2 + u * v - 2 * v ^ 2) +
        (-(u * v) + v ^ 2) * 0) = (1 - c) * (1 + 2 * c) := by
      rw [show -((u ^ 2 - v ^ 2) * (-(u ^ 2) - u * v + 2 * v ^ 2) +
          (-(u * v) + v ^ 2) * (u ^ 2 + u * v - 2 * v ^ 2) +
          (-(u * v) + v ^ 2) * 0) = (u - v) ^ 2 * (u + 2 * v) ^ 2 by ring, hsub_sq, hsum_sq]
    rw [hnum, mul_comm (Real.sqrt ((1 - c) * (1 + c))), hcos_ratio]
  have ha05 : dihedralAngle (symTet u v) 0 = dihedralAngle (symTet u v) 5 := ha0_eq.trans ha5_eq.symm
  have ha3_arccos : dihedralAngle (symTet u v) 3 = Real.arccos (-c / (1 + c)) := by
    unfold dihedralAngle edgeOpp; dsimp only; rw [hn0_norm, hn3_norm, hN0, hN3]; unfold dot3; dsimp only
    have hnum : -((u ^ 2 - v ^ 2) * (u * v - v ^ 2) +
        (-(u * v) + v ^ 2) * (u * v - v ^ 2) +
        (-(u * v) + v ^ 2) * (-(u ^ 2) + v ^ 2)) = -c * (1 - c) := by
      rw [show -((u ^ 2 - v ^ 2) * (u * v - v ^ 2) +
          (-(u * v) + v ^ 2) * (u * v - v ^ 2) +
          (-(u * v) + v ^ 2) * (-(u ^ 2) + v ^ 2)) = -(u - v) ^ 2 * (2 * u * v + v ^ 2) by ring,
        hsub_sq, hdot_c]; ring
    rw [hnum, Real.mul_self_sqrt (by positivity)]
    congr 1
    field_simp [ne_of_gt h1mc, ne_of_gt h1pc]
  have ha3_rel : dihedralAngle (symTet u v) 3 = Real.pi - 2 * dihedralAngle (symTet u v) 0 := by
    rw [ha3_arccos, ha0_eq]
    have hr_pos : 0 < (1 + 2 * c) / (2 * (1 + c)) := by positivity
    have hr_lt : (1 + 2 * c) / (2 * (1 + c)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hsqrt_pos : 0 < Real.sqrt ((1 + 2 * c) / (2 * (1 + c))) := Real.sqrt_pos.mpr hr_pos
    have hsqrt_lt : Real.sqrt ((1 + 2 * c) / (2 * (1 + c))) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have ha0_pos : 0 < Real.arccos (Real.sqrt ((1 + 2 * c) / (2 * (1 + c)))) :=
      Real.arccos_pos.mpr hsqrt_lt
    have ha0_lt : Real.arccos (Real.sqrt ((1 + 2 * c) / (2 * (1 + c)))) < Real.pi / 2 :=
      Real.arccos_lt_pi_div_two.mpr hsqrt_pos
    have hcos_eq : Real.cos (Real.pi - 2 * Real.arccos (Real.sqrt ((1 + 2 * c) / (2 * (1 + c))))) =
        -c / (1 + c) := by
      rw [Real.cos_pi_sub, Real.cos_two_mul,
        Real.cos_arccos (by linarith) (le_of_lt hsqrt_lt),
        Real.sq_sqrt (le_of_lt hr_pos)]
      field_simp [ne_of_gt h1pc]
      ring
    rw [← hcos_eq, Real.arccos_cos (by linarith) (by linarith)]
  exact ⟨ha1, ha4, ha2, ha05, ha3_rel, ha3_arccos⟩

private lemma hillTet_properties {c : ℝ} (hc1 : -(1 / 2 : ℝ) < c) (hc2 : c < 1) :
    isNonDegenerate (hillTet c) ∧
    edgeLength (hillTet c) 0 = 1 ∧
    edgeLength (hillTet c) 3 = 1 ∧
    edgeLength (hillTet c) 5 = 1 ∧
    edgeLength (hillTet c) 1 = Real.sqrt (2 + 2 * c) ∧
    edgeLength (hillTet c) 4 = Real.sqrt (2 + 2 * c) ∧
    edgeLength (hillTet c) 2 = Real.sqrt (3 + 6 * c) ∧
    dihedralAngle (hillTet c) 1 = Real.pi / 2 ∧
    dihedralAngle (hillTet c) 4 = Real.pi / 2 ∧
    dihedralAngle (hillTet c) 2 = Real.pi / 3 ∧
    dihedralAngle (hillTet c) 0 = dihedralAngle (hillTet c) 5 ∧
    dihedralAngle (hillTet c) 3 = Real.pi - 2 * dihedralAngle (hillTet c) 0 ∧
    dihedralAngle (hillTet c) 3 = Real.arccos (-c / (1 + c)) ∧
    dehnInvariant (hillTet c) = 0 := by
  have h1mc : 0 < 1 - c := by linarith
  have h1p2c : 0 < 1 + 2 * c := by linarith
  let s1 : ℝ := Real.sqrt (1 - c)
  let s2 : ℝ := Real.sqrt (1 + 2 * c)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr h1mc
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr h1p2c
  have hs1_sq : s1 ^ 2 = 1 - c := Real.sq_sqrt (le_of_lt h1mc)
  have hs2_sq : s2 ^ 2 = 1 + 2 * c := Real.sq_sqrt (le_of_lt h1p2c)
  let u : ℝ := (s2 + 2 * s1) / 3
  let v : ℝ := (s2 - s1) / 3
  have hhill : hillTet c = symTet u v := rfl
  have huv_sub : u - v = s1 := by dsimp [u, v]; ring
  have huv_sum : u + 2 * v = s2 := by dsimp [u, v]; ring
  have hsub_sq : (u - v) ^ 2 = 1 - c := by rw [huv_sub, hs1_sq]
  have hsum_sq : (u + 2 * v) ^ 2 = 1 + 2 * c := by rw [huv_sum, hs2_sq]
  have hnorm_sq : u ^ 2 + 2 * v ^ 2 = 1 := by
    have : u ^ 2 + 2 * v ^ 2 = (s2 ^ 2 + 2 * s1 ^ 2) / 3 := by dsimp [u, v]; ring
    rw [this, hs1_sq, hs2_sq]; ring
  have hdot_c : 2 * u * v + v ^ 2 = c := by
    have : 2 * u * v + v ^ 2 = (s2 ^ 2 - s1 ^ 2) / 3 := by dsimp [u, v]; ring
    rw [this, hs1_sq, hs2_sq]; ring
  have hdet : 0 < (u - v) ^ 2 * (u + 2 * v) := by rw [huv_sub, huv_sum]; positivity
  rw [hhill]
  have hnondeg := (symTet_normals hdet).1
  obtain ⟨he0, he3, he5, he1, he4, he2⟩ := symTet_edges hnorm_sq hdot_c hsum_sq
  obtain ⟨ha1, ha4, ha2, ha05, ha3_rel, ha3_arccos⟩ :=
    symTet_angles hc1 hc2 hdet hsub_sq hsum_sq hnorm_sq hdot_c
  have hdehn : dehnInvariant (symTet u v) = 0 := by
    unfold dehnInvariant
    rw [Fin.sum_univ_six, he0, he1, he2, he3, he4, he5, ha1, ha2, ha4, ← ha05, ha3_rel]
    have hgroup1 :
        (1 : ℝ) ⊗ₜ[ℤ] (QuotientAddGroup.mk (dihedralAngle (symTet u v) 0) : AngleQuot) +
        (1 : ℝ) ⊗ₜ[ℤ] (QuotientAddGroup.mk (Real.pi - 2 * dihedralAngle (symTet u v) 0) : AngleQuot) +
        (1 : ℝ) ⊗ₜ[ℤ] (QuotientAddGroup.mk (dihedralAngle (symTet u v) 0) : AngleQuot) = 0 := by
      rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add,
        ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
      have hpi : dihedralAngle (symTet u v) 0 + (Real.pi - 2 * dihedralAngle (symTet u v) 0) +
          dihedralAngle (symTet u v) 0 = ((1 : ℚ) : ℝ) * Real.pi := by push_cast; ring
      rw [hpi]
      exact tmul_rat_pi_eq_zero 1 1
    have hgroup2 :
        Real.sqrt (2 + 2 * c) ⊗ₜ[ℤ] (QuotientAddGroup.mk (Real.pi / 2) : AngleQuot) = 0 := by
      rw [show Real.pi / 2 = ((1 / 2 : ℚ) : ℝ) * Real.pi by push_cast; ring]
      exact tmul_rat_pi_eq_zero _ (1 / 2)
    have hgroup3 :
        Real.sqrt (3 + 6 * c) ⊗ₜ[ℤ] (QuotientAddGroup.mk (Real.pi / 3) : AngleQuot) = 0 := by
      rw [show Real.pi / 3 = ((1 / 3 : ℚ) : ℝ) * Real.pi by push_cast; ring]
      exact tmul_rat_pi_eq_zero _ (1 / 3)
    rw [hgroup2, hgroup3]
    have hrearr : ∀ a b d : ℝ ⊗[ℤ] AngleQuot, a + 0 + 0 + b + 0 + d = a + b + d := by
      intro a b d; simp [add_assoc]
    rw [hrearr, hgroup1]
  exact ⟨hnondeg, he0, he3, he5, he1, he4, he2, ha1, ha4, ha2, ha05, ha3_rel, ha3_arccos, hdehn⟩

/-! ### Section 4: Exact Angle Ranks of `hillTet 0`, `hillTet (1/2)`, `hillTet (-1/4)` -/

private lemma hillTet_zero_rank :
    isNonDegenerate (hillTet 0) ∧ angleRank (hillTet 0) = 1 ∧ dehnInvariant (hillTet 0) = 0 := by
  have hp := hillTet_properties (c := 0) (by norm_num) (by norm_num)
  have ha3 : dihedralAngle (hillTet 0) 3 = Real.pi / 2 := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    norm_num
  have ha0 : dihedralAngle (hillTet 0) 0 = Real.pi / 4 := by
    have := hp.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  have ha5 : dihedralAngle (hillTet 0) 5 = Real.pi / 4 := by
    rw [← hp.2.2.2.2.2.2.2.2.2.2.1, ha0]
  have hr1 : angleRank (hillTet 0) = 1 := by
    rw [angleRank_eq_one_iff]
    intro e
    fin_cases e
    · exact ⟨1 / 4, by change dihedralAngle (hillTet 0) 0 = _; rw [ha0]; push_cast; ring⟩
    · exact ⟨1 / 2, by change dihedralAngle (hillTet 0) 1 = _; rw [hp.2.2.2.2.2.2.2.1]; push_cast; ring⟩
    · exact ⟨1 / 3, by change dihedralAngle (hillTet 0) 2 = _; rw [hp.2.2.2.2.2.2.2.2.2.1]; push_cast; ring⟩
    · exact ⟨1 / 2, by change dihedralAngle (hillTet 0) 3 = _; rw [ha3]; push_cast; ring⟩
    · exact ⟨1 / 2, by change dihedralAngle (hillTet 0) 4 = _; rw [hp.2.2.2.2.2.2.2.2.1]; push_cast; ring⟩
    · exact ⟨1 / 4, by change dihedralAngle (hillTet 0) 5 = _; rw [ha5]; push_cast; ring⟩
  exact ⟨hp.1, hr1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma hillTet_half_rank :
    angleRank (hillTet (1 / 2)) = 2 ∧ dehnInvariant (hillTet (1 / 2)) = 0 := by
  have hp := hillTet_properties (c := 1 / 2) (by norm_num) (by norm_num)
  have ha3 : dihedralAngle (hillTet (1 / 2)) 3 = Real.pi - Real.arccos (1 / 3) := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hval : -(1 / 2 : ℝ) / (1 + 1 / 2) = -(1 / 3) := by norm_num
    rw [hval, Real.arccos_neg]
  have ha0 : dihedralAngle (hillTet (1 / 2)) 0 = Real.arccos (1 / 3) / 2 := by
    have := hp.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  have ha5 : dihedralAngle (hillTet (1 / 2)) 5 = Real.arccos (1 / 3) / 2 := by
    rw [← hp.2.2.2.2.2.2.2.2.2.2.1, ha0]
  have hspan : Submodule.span ℚ (Set.range (dihedralAngle (hillTet (1 / 2))) ∪ {Real.pi}) =
      Submodule.span ℚ ({Real.arccos (1 / 3), Real.pi} : Set ℝ) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · intro x hx
      have hα_mem : Real.arccos (1 / 3) ∈ Submodule.span ℚ ({Real.arccos (1 / 3), Real.pi} : Set ℝ) :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hπ_mem : Real.pi ∈ Submodule.span ℚ ({Real.arccos (1 / 3), Real.pi} : Set ℝ) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hx with ⟨e, rfl⟩ | rfl
      · fin_cases e
        · change dihedralAngle (hillTet (1 / 2)) 0 ∈ _
          rw [ha0, show Real.arccos (1 / 3) / 2 = (1 / 2 : ℚ) • Real.arccos (1 / 3) by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hα_mem
        · change dihedralAngle (hillTet (1 / 2)) 1 ∈ _
          rw [hp.2.2.2.2.2.2.2.1, show Real.pi / 2 = (1 / 2 : ℚ) • Real.pi by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hπ_mem
        · change dihedralAngle (hillTet (1 / 2)) 2 ∈ _
          rw [hp.2.2.2.2.2.2.2.2.2.1, show Real.pi / 3 = (1 / 3 : ℚ) • Real.pi by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hπ_mem
        · change dihedralAngle (hillTet (1 / 2)) 3 ∈ _
          rw [ha3]
          exact Submodule.sub_mem _ hπ_mem hα_mem
        · change dihedralAngle (hillTet (1 / 2)) 4 ∈ _
          rw [hp.2.2.2.2.2.2.2.2.1, show Real.pi / 2 = (1 / 2 : ℚ) • Real.pi by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hπ_mem
        · change dihedralAngle (hillTet (1 / 2)) 5 ∈ _
          rw [ha5, show Real.arccos (1 / 3) / 2 = (1 / 2 : ℚ) • Real.arccos (1 / 3) by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hα_mem
      · exact hπ_mem
    · intro x hx
      rcases hx with rfl | rfl
      · have h0_mem : dihedralAngle (hillTet (1 / 2)) 0 ∈
            Submodule.span ℚ (Set.range (dihedralAngle (hillTet (1 / 2))) ∪ {Real.pi}) :=
          Submodule.subset_span (Or.inl ⟨0, rfl⟩)
        rw [show Real.arccos (1 / 3) = (2 : ℚ) • dihedralAngle (hillTet (1 / 2)) 0 by
          rw [ha0, Rat.smul_def]; push_cast; ring]
        exact Submodule.smul_mem _ _ h0_mem
      · exact Submodule.subset_span (Or.inr rfl)
  refine ⟨?_, hp.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  unfold angleRank
  rw [hspan]
  exact finrank_span_pair_eq_two arccos_one_third_not_rat_mul_pi

private lemma hillTet_neg_quarter_rank :
    angleRank (hillTet (-(1 / 4))) = 2 ∧ dehnInvariant (hillTet (-(1 / 4))) = 0 := by
  have hp := hillTet_properties (c := -(1 / 4)) (by norm_num) (by norm_num)
  have ha3 : dihedralAngle (hillTet (-(1 / 4))) 3 = Real.arccos (1 / 3) := by
    rw [hp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hval : -(-(1 / 4 : ℝ)) / (1 + -(1 / 4)) = 1 / 3 := by norm_num
    rw [hval]
  have ha0 : dihedralAngle (hillTet (-(1 / 4))) 0 = (Real.pi - Real.arccos (1 / 3)) / 2 := by
    have := hp.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  have ha5 : dihedralAngle (hillTet (-(1 / 4))) 5 = (Real.pi - Real.arccos (1 / 3)) / 2 := by
    rw [← hp.2.2.2.2.2.2.2.2.2.2.1, ha0]
  have hspan : Submodule.span ℚ (Set.range (dihedralAngle (hillTet (-(1 / 4)))) ∪ {Real.pi}) =
      Submodule.span ℚ ({Real.arccos (1 / 3), Real.pi} : Set ℝ) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · intro x hx
      have hα_mem : Real.arccos (1 / 3) ∈ Submodule.span ℚ ({Real.arccos (1 / 3), Real.pi} : Set ℝ) :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hπ_mem : Real.pi ∈ Submodule.span ℚ ({Real.arccos (1 / 3), Real.pi} : Set ℝ) :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hx with ⟨e, rfl⟩ | rfl
      · fin_cases e
        · change dihedralAngle (hillTet (-(1 / 4))) 0 ∈ _
          rw [ha0, show (Real.pi - Real.arccos (1 / 3)) / 2 =
            (1 / 2 : ℚ) • (Real.pi - Real.arccos (1 / 3)) by rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hπ_mem hα_mem)
        · change dihedralAngle (hillTet (-(1 / 4))) 1 ∈ _
          rw [hp.2.2.2.2.2.2.2.1, show Real.pi / 2 = (1 / 2 : ℚ) • Real.pi by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hπ_mem
        · change dihedralAngle (hillTet (-(1 / 4))) 2 ∈ _
          rw [hp.2.2.2.2.2.2.2.2.2.1, show Real.pi / 3 = (1 / 3 : ℚ) • Real.pi by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hπ_mem
        · change dihedralAngle (hillTet (-(1 / 4))) 3 ∈ _
          rw [ha3]
          exact hα_mem
        · change dihedralAngle (hillTet (-(1 / 4))) 4 ∈ _
          rw [hp.2.2.2.2.2.2.2.2.1, show Real.pi / 2 = (1 / 2 : ℚ) • Real.pi by
            rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ hπ_mem
        · change dihedralAngle (hillTet (-(1 / 4))) 5 ∈ _
          rw [ha5, show (Real.pi - Real.arccos (1 / 3)) / 2 =
            (1 / 2 : ℚ) • (Real.pi - Real.arccos (1 / 3)) by rw [Rat.smul_def]; push_cast; ring]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hπ_mem hα_mem)
      · exact hπ_mem
    · intro x hx
      rcases hx with rfl | rfl
      · rw [← ha3]
        exact Submodule.subset_span (Or.inl ⟨3, rfl⟩)
      · exact Submodule.subset_span (Or.inr rfl)
  refine ⟨?_, hp.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  unfold angleRank
  rw [hspan]
  exact finrank_span_pair_eq_two arccos_one_third_not_rat_mul_pi

/-! ### Section 5: Regular Tetrahedron & Hilbert's Third Problem -/

private lemma regularTet_properties :
    isNonDegenerate regularTet ∧
    (∀ e : Fin 6, edgeLength regularTet e = Real.sqrt 2 ∧
      dihedralAngle regularTet e = Real.arccos (1 / 3)) ∧
    angleRank regularTet = 2 ∧
    dehnInvariant regularTet ≠ 0 := by
  have hnondeg : isNonDegenerate regularTet := by
    unfold isNonDegenerate det3 dot3 cross3 vecSub regularTet
    norm_num
  have hN0 : faceNormal regularTet 0 = (1, 1, 1) := by
    unfold faceNormal faceVerts vert regularTet cross3 vecSub dot3
    norm_num
  have hN1 : faceNormal regularTet 1 = (-1, -1, 1) := by
    unfold faceNormal faceVerts vert regularTet cross3 vecSub dot3
    norm_num
  have hN2 : faceNormal regularTet 2 = (-1, 1, -1) := by
    unfold faceNormal faceVerts vert regularTet cross3 vecSub dot3
    norm_num
  have hN3 : faceNormal regularTet 3 = (1, -1, -1) := by
    unfold faceNormal faceVerts vert regularTet cross3 vecSub dot3
    norm_num
  have hedges : ∀ e : Fin 6, edgeLength regularTet e = Real.sqrt 2 ∧
      dihedralAngle regularTet e = Real.arccos (1 / 3) := by
    intro e
    constructor
    · fin_cases e <;>
        (unfold edgeLength edgePairs vert regularTet norm3 dot3 vecSub; norm_num)
    · fin_cases e <;>
        (unfold dihedralAngle edgeOpp; dsimp only;
         simp only [hN0, hN1, hN2, hN3]; unfold norm3 dot3; dsimp only;
         norm_num)
  have hrank : angleRank regularTet = 2 := by
    have hset : Set.range (dihedralAngle regularTet) ∪ {Real.pi} =
        {Real.arccos (1 / 3), Real.pi} := by
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (⟨e, rfl⟩ | rfl)
        · exact Or.inl (hedges e).2
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨0, (hedges 0).2⟩
        · exact Or.inr rfl
    unfold angleRank
    rw [hset]
    exact finrank_span_pair_eq_two arccos_one_third_not_rat_mul_pi
  have hdehn : dehnInvariant regularTet ≠ 0 := by
    unfold dehnInvariant
    have hsum : (∑ e : Fin 6, edgeLength regularTet e ⊗ₜ[ℤ]
        (QuotientAddGroup.mk (dihedralAngle regularTet e) : AngleQuot)) =
        (6 * Real.sqrt 2) ⊗ₜ[ℤ] (QuotientAddGroup.mk (Real.arccos (1 / 3)) : AngleQuot) := by
      rw [Fin.sum_univ_six]
      simp only [(hedges 0).1, (hedges 0).2, (hedges 1).1, (hedges 1).2, (hedges 2).1, (hedges 2).2,
        (hedges 3).1, (hedges 3).2, (hedges 4).1, (hedges 4).2, (hedges 5).1, (hedges 5).2]
      rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
        ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
      congr 1
      ring
    rw [hsum]
    exact tmul_ne_zero_of_not_rat_mul_pi (by positivity) arccos_one_third_not_rat_mul_pi
  exact ⟨hnondeg, hedges, hrank, hdehn⟩

theorem OMA.solution : type_of% @OMA.S_mo_339767.main := by
  refine ⟨fun T => ⟨(angleRank_bounds T).1, (angleRank_bounds T).2,
      angleRank_eq_one_iff T, dehnInvariant_eq_zero_of_angleRank_eq_one T⟩,
    hillTet_zero_rank,
    ⟨fun c hc1 hc2 => by
      have hp := hillTet_properties hc1 hc2
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
     fun c₁ c₂ hc1 hlt hc2 => by
      have hp1 := hillTet_properties hc1 (lt_trans hlt hc2)
      have hp2 := hillTet_properties (lt_trans hc1 hlt) hc2
      rw [hp1.2.1, hp1.2.2.2.2.2.2.1, hp2.2.1, hp2.2.2.2.2.2.2.1, div_one, div_one]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩,
    ⟨hillTet_half_rank, hillTet_neg_quarter_rank⟩,
    regularTet_properties⟩
