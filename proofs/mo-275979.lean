/-
Problem: mo-275979
Title: Sections of forgetful projections between flag manifolds
Source: https://mathoverflow.net/questions/275979
-/

import OMAStatements.S_mo_275979

namespace OMA.P_mo_275979
open OMA.S_mo_275979

/-! ### Explicit S(2, 3, 9) via affine lines in 𝔽₃² -/

private def lineBlock (p d : ZMod 3 × ZMod 3) : Finset (ZMod 3 × ZMod 3) :=
  { p, p + d, p + (2 : ZMod 3) • d }

private def blocksZ3 : Set (Finset (ZMod 3 × ZMod 3)) :=
  { B | ∃ p d : ZMod 3 × ZMod 3, d ≠ 0 ∧ B = lineBlock p d }

private lemma sts_Z3 :
    (∀ B ∈ blocksZ3, B.card = 3) ∧
    (∀ i j : ZMod 3 × ZMod 3, i ≠ j → ∃! B, B ∈ blocksZ3 ∧ i ∈ B ∧ j ∈ B) := by
  constructor
  · rintro B ⟨p, d, hd, rfl⟩
    have h1 : p ≠ p + d := fun h => hd (by
      have := congr_arg (· - p) h
      simpa using this.symm)
    have h2 : p ≠ p + (2 : ZMod 3) • d := fun h => by
      have h2d : (2 : ZMod 3) • d = 0 := by
        have := congr_arg (· - p) h
        simpa using this.symm
      exact hd ((smul_eq_zero.mp h2d).resolve_left (by decide))
    have h3 : p + d ≠ p + (2 : ZMod 3) • d := fun h => by
      have heq : d = (2 : ZMod 3) • d := add_left_cancel h
      have hsub : (2 : ZMod 3) • d - (1 : ZMod 3) • d = 0 := by
        rw [one_smul]; exact sub_eq_zero.mpr heq.symm
      rw [← sub_smul] at hsub
      exact hd ((smul_eq_zero.mp hsub).resolve_left (by decide))
    simp [lineBlock, h1, h2, h3]
  · intro i j hij
    have hmem_iff : ∀ p d x : ZMod 3 × ZMod 3, x ∈ lineBlock p d ↔ ∃ t : ZMod 3, x = p + t • d := by
      intro p d x
      simp only [lineBlock, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨t, rfl⟩
        fin_cases t
        · left; change p + (0 : ZMod 3) • d = p; rw [zero_smul, add_zero]
        · right; left; change p + (1 : ZMod 3) • d = p + d; rw [one_smul]
        · right; right; rfl
    refine ⟨lineBlock i (j - i), ⟨⟨i, j - i, sub_ne_zero.mpr hij.symm, rfl⟩,
      by simp [lineBlock], by simp [lineBlock]⟩, ?_⟩
    rintro B ⟨⟨p, d, hd, rfl⟩, hi, hj⟩
    obtain ⟨ti, hti⟩ := (hmem_iff p d i).mp hi
    obtain ⟨tj, htj⟩ := (hmem_iff p d j).mp hj
    have hne : tj - ti ≠ 0 := by
      intro h0
      have : tj = ti := sub_eq_zero.mp h0
      exact hij (by rw [hti, htj, this])
    have hji : j - i = (tj - ti) • d := by
      rw [hti, htj, sub_smul]; abel
    ext x
    rw [hmem_iff p d x, hmem_iff i (j - i) x]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t - ti) * (tj - ti)⁻¹, ?_⟩
      rw [hji, hti, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, sub_smul]
      abel
    · rintro ⟨s, rfl⟩
      refine ⟨ti + s * (tj - ti), ?_⟩
      rw [hji, hti, smul_smul, add_smul]
      abel

private def equivFin9Z3 : Fin 9 ≃ ZMod 3 × ZMod 3 :=
  (finProdFinEquiv (m := 3) (n := 3)).symm.trans
    (Equiv.prodCongr (ZMod.finEquiv 3).toEquiv (ZMod.finEquiv 3).toEquiv)

private def blocks9 : Set (Finset (Fin 9)) :=
  (fun B : Finset (ZMod 3 × ZMod 3) => B.map equivFin9Z3.symm.toEmbedding) '' blocksZ3

private lemma blocks9_is_sts : IsSteinerTripleSystem 9 blocks9 := by
  obtain ⟨hcard, huniq⟩ := sts_Z3
  refine ⟨?_, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    rw [Finset.card_map, hcard B hB]
  · intro i j hij
    have hij' : equivFin9Z3 i ≠ equivFin9Z3 j := fun h => hij (equivFin9Z3.injective h)
    obtain ⟨B, ⟨hB, hiB, hjB⟩, hBu⟩ := huniq _ _ hij'
    refine ⟨B.map equivFin9Z3.symm.toEmbedding,
      ⟨⟨B, hB, rfl⟩,
       Finset.mem_map.mpr ⟨equivFin9Z3 i, hiB, by simp⟩,
       Finset.mem_map.mpr ⟨equivFin9Z3 j, hjB, by simp⟩⟩, ?_⟩
    rintro _ ⟨⟨B', hB', rfl⟩, hi', hj'⟩
    have hiB' : equivFin9Z3 i ∈ B' := by
      obtain ⟨x, hx, hxi⟩ := Finset.mem_map.mp hi'
      have : x = equivFin9Z3 i := by simpa using congr_arg equivFin9Z3 hxi
      rwa [← this]
    have hjB' : equivFin9Z3 j ∈ B' := by
      obtain ⟨x, hx, hxj⟩ := Finset.mem_map.mp hj'
      have : x = equivFin9Z3 j := by simpa using congr_arg equivFin9Z3 hxj
      rwa [← this]
    rw [hBu B' ⟨hB', hiB', hjB'⟩]

/-! ### Disproof of Q2 -/

private def A4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 1, 0;
     1,  0, 0, 1;
     0,  0, 0, -1;
     0,  0, 1, 0]

private lemma A4_mulVec (v : Fin 4 → ℝ) :
    A4.mulVec v = ![ -v 1 + v 2, v 0 + v 3, -v 3, v 2 ] := by
  ext i
  fin_cases i <;> simp [A4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma A4_no_eig (v : Fin 4 → ℝ) (hv : v ≠ 0) (c : ℝ) : A4.mulVec v ≠ c • v := by
  intro h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  have h3 := congr_fun h 3
  simp only [A4_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3
  have hv23 : v 2 = 0 ∧ v 3 = 0 := by
    have hmul : (c ^ 2 + 1) * v 3 = 0 := by
      calc (c ^ 2 + 1) * v 3 = c * (c * v 3) + v 3 := by ring
        _ = c * v 2 + v 3 := by rw [← h3]
        _ = (-v 3) + v 3 := by rw [← h2]
        _ = 0 := by ring
    have hc : c ^ 2 + 1 ≠ 0 := by positivity
    have hv3 : v 3 = 0 := (mul_eq_zero.mp hmul).resolve_left hc
    exact ⟨by rw [h3, hv3, mul_zero], hv3⟩
  have hv01 : v 0 = 0 ∧ v 1 = 0 := by
    rw [hv23.1, add_zero] at h0
    rw [hv23.2, add_zero] at h1
    have hmul : (c ^ 2 + 1) * v 1 = 0 := by
      calc (c ^ 2 + 1) * v 1 = c * (c * v 1) + v 1 := by ring
        _ = c * v 0 + v 1 := by rw [← h1]
        _ = (-v 1) + v 1 := by rw [← h0]
        _ = 0 := by ring
    have hc : c ^ 2 + 1 ≠ 0 := by positivity
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hc
    exact ⟨by rw [h1, hv1, mul_zero], hv1⟩
  apply hv
  ext i
  fin_cases i <;> simp [hv01.1, hv01.2, hv23.1, hv23.2]

private lemma A4_sq_add_one_mulVec (v : Fin 4 → ℝ) :
    (A4 * A4 + 1).mulVec v = ![ -2 * v 3, 2 * v 2, 0, 0 ] := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, A4_mulVec, A4_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

private lemma A4_poly_zero (v : Fin 4 → ℝ) :
    ((A4 * A4 + 1) * (A4 * A4 + 1)).mulVec v = 0 := by
  rw [← Matrix.mulVec_mulVec, A4_sq_add_one_mulVec, A4_sq_add_one_mulVec]
  ext i
  fin_cases i <;> simp

private lemma dot_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  have hne : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hne
  have hle : v i * v i ≤ ∑ j : Fin n, v j * v j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle

private def rank1Proj {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec u u

private lemma rank1Proj_mulVec {n : ℕ} (u x : Fin n → ℝ) :
    (rank1Proj u).mulVec x = (dotProduct u x) • u := by
  ext i
  simp [rank1Proj, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]

private lemma rank1Proj_transpose {n : ℕ} (u : Fin n → ℝ) :
    (rank1Proj u).transpose = rank1Proj u := by
  ext i j
  simp [rank1Proj, Matrix.vecMulVec_apply, mul_comm]

private lemma rank1Proj_mul {n : ℕ} (u v : Fin n → ℝ) :
    rank1Proj u * rank1Proj v = (dotProduct u v) • Matrix.vecMulVec u v := by
  ext i j
  simp [rank1Proj, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

private lemma rank1Proj_trace {n : ℕ} (u : Fin n → ℝ) :
    (rank1Proj u).trace = dotProduct u u := by
  simp [rank1Proj, Matrix.trace, Matrix.vecMulVec_apply, dotProduct]

private lemma isSubspaceProj_one_eq_rank1 {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsSubspaceProj n 1 P) :
    ∃ u : Fin n → ℝ, dotProduct u u = 1 ∧ P = rank1Proj u := by
  obtain ⟨hT, hIdem, hRank⟩ := hP
  have hne : LinearMap.range P.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hRank
    omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hPv : P.mulVec v = v := by
    obtain ⟨x, rfl⟩ := hv_mem
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hIdem]
  have hdv : 0 < dotProduct v v := dot_self_pos hv0
  let s : ℝ := (Real.sqrt (dotProduct v v))⁻¹
  let u : Fin n → ℝ := s • v
  have hu_dot : dotProduct u u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show s * (s * dotProduct v v) = (s * s) * dotProduct v v by ring]
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt hdv.le, inv_mul_cancel₀ hdv.ne']
  have hu_mem : u ∈ LinearMap.range P.mulVecLin := Submodule.smul_mem _ s hv_mem
  have hPu : P.mulVec u = u := by
    simp only [u, Matrix.mulVec_smul, hPv]
  have hrange : LinearMap.range P.mulVecLin = Submodule.span ℝ {u} := by
    have hle : Submodule.span ℝ {u} ≤ LinearMap.range P.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
    have hfr : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 :=
      finrank_span_singleton (by intro h0; rw [h0, dotProduct_zero] at hu_dot; norm_num at hu_dot)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, hRank])).symm
  refine ⟨u, hu_dot, ?_⟩
  have hmul : ∀ x : Fin n → ℝ, P.mulVec x = (rank1Proj u).mulVec x := by
    intro x
    have hx : P.mulVec x ∈ Submodule.span ℝ {u} := by
      rw [← hrange]; exact ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    have hcx : c = dotProduct u x := by
      have h1 : dotProduct u (P.mulVec x) = c := by
        rw [← hc, dotProduct_smul, hu_dot, smul_eq_mul, mul_one]
      have h2 : dotProduct u (P.mulVec x) = dotProduct (P.transpose.mulVec u) x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hT, hPu] at h2
      linarith
    rw [rank1Proj_mulVec, ← hcx, hc]
  ext i j
  have := congr_fun (hmul (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

private def M4 (P : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 - P) * A4 * P * A4.transpose * (1 - P)

private noncomputable def Q4 (P : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  P + (M4 P).trace⁻¹ • M4 P

private lemma M4_rank1 (u : Fin 4 → ℝ) (hu : dotProduct u u = 1) :
    let w := (1 - rank1Proj u).mulVec (A4.mulVec u)
    M4 (rank1Proj u) = rank1Proj w ∧ dotProduct u w = 0 ∧ 0 < dotProduct w w := by
  intro w
  have hw_eq : w = A4.mulVec u - (dotProduct u (A4.mulVec u)) • u := by
    dsimp only [w]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, rank1Proj_mulVec]
  have huw : dotProduct u w = 0 := by
    rw [hw_eq, dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one, sub_self]
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, dotProduct_zero] at hu; norm_num at hu
  have hw0 : w ≠ 0 := by
    intro h0
    rw [hw_eq, sub_eq_zero] at h0
    exact A4_no_eig u hu0 _ h0
  have hM : M4 (rank1Proj u) = rank1Proj w := by
    let B : Matrix (Fin 4) (Fin 4) ℝ := (1 - rank1Proj u) * A4
    have hBT : B.transpose = A4.transpose * (1 - rank1Proj u) := by
      simp [B, Matrix.transpose_mul, Matrix.transpose_sub, rank1Proj_transpose]
    have hM_eq : M4 (rank1Proj u) = B * rank1Proj u * B.transpose := by
      rw [hBT]
      simp only [M4, B, Matrix.mul_assoc]
    have hBu : B.mulVec u = w := by
      dsimp only [B, w]
      rw [Matrix.mulVec_mulVec]
    rw [hM_eq, ← hBu]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rank1Proj, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct]
    calc ∑ k, (∑ l, B i l * (u l * u k)) * B j k
        = ∑ k, (∑ l, B i l * u l) * (u k * B j k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
      _ = (∑ l, B i l * u l) * (∑ k, B j k * u k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
  exact ⟨hM, huw, dot_self_pos hw0⟩

private lemma Q4_props {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsSubspaceProj 4 1 P) :
    IsSubspaceProj 4 2 (Q4 P) ∧ Q4 P * P = P ∧
    ∀ u : Fin 4 → ℝ, u ≠ 0 → P.mulVec u = u →
      LinearMap.range (Q4 P).mulVecLin = Submodule.span ℝ ({u, A4.mulVec u} : Set (Fin 4 → ℝ)) := by
  obtain ⟨e, he, rfl⟩ := isSubspaceProj_one_eq_rank1 hP
  obtain ⟨hM, hew, hww⟩ := M4_rank1 e he
  set w := (1 - rank1Proj e).mulVec (A4.mulVec e) with hw_def
  have htr : (M4 (rank1Proj e)).trace = dotProduct w w := by rw [hM, rank1Proj_trace]
  let c : ℝ := (Real.sqrt (dotProduct w w))⁻¹
  let f : Fin 4 → ℝ := c • w
  have hf_dot : dotProduct f f = 1 := by
    simp only [f, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show c * (c * dotProduct w w) = (c * c) * dotProduct w w by ring]
    simp only [c]
    rw [← mul_inv, Real.mul_self_sqrt hww.le, inv_mul_cancel₀ hww.ne']
  have hef : dotProduct e f = 0 := by simp [f, dotProduct_smul, hew]
  have hfe : dotProduct f e = 0 := by rw [dotProduct_comm, hef]
  have hQ_eq : Q4 (rank1Proj e) = rank1Proj e + rank1Proj f := by
    rw [Q4, htr, hM]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rank1Proj,
      Matrix.vecMulVec_apply, f, Pi.smul_apply, c]
    have hsq : (Real.sqrt (dotProduct w w))⁻¹ * (Real.sqrt (dotProduct w w))⁻¹ =
        (dotProduct w w)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hww.le]
    congr 1
    calc (dotProduct w w)⁻¹ * (w i * w j)
        = ((Real.sqrt (dotProduct w w))⁻¹ * (Real.sqrt (dotProduct w w))⁻¹) * (w i * w j) := by
            rw [hsq]
      _ = (Real.sqrt (dotProduct w w))⁻¹ * w i * ((Real.sqrt (dotProduct w w))⁻¹ * w j) := by
            ring
  have hQT : (Q4 (rank1Proj e)).transpose = Q4 (rank1Proj e) := by
    rw [hQ_eq, Matrix.transpose_add, rank1Proj_transpose, rank1Proj_transpose]
  have hQIdem : Q4 (rank1Proj e) * Q4 (rank1Proj e) = Q4 (rank1Proj e) := by
    rw [hQ_eq, add_mul, mul_add, mul_add, rank1Proj_mul, rank1Proj_mul, rank1Proj_mul,
      rank1Proj_mul, he, hef, hfe, hf_dot]
    simp [rank1Proj]
  have hQP : Q4 (rank1Proj e) * rank1Proj e = rank1Proj e := by
    rw [hQ_eq, add_mul, rank1Proj_mul, rank1Proj_mul, he, hfe]
    simp [rank1Proj]
  have hrange_ef : LinearMap.range (Q4 (rank1Proj e)).mulVecLin =
      Submodule.span ℝ ({e, f} : Set (Fin 4 → ℝ)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change (Q4 (rank1Proj e)).mulVec x ∈ _
      rw [hQ_eq, Matrix.add_mulVec, rank1Proj_mulVec, rank1Proj_mulVec]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro y (hy | hy)
      · rw [hy]
        refine ⟨e, ?_⟩
        change (Q4 (rank1Proj e)).mulVec e = e
        rw [hQ_eq, Matrix.add_mulVec, rank1Proj_mulVec, rank1Proj_mulVec, he, hfe]
        simp
      · rw [hy]
        refine ⟨f, ?_⟩
        change (Q4 (rank1Proj e)).mulVec f = f
        rw [hQ_eq, Matrix.add_mulVec, rank1Proj_mulVec, rank1Proj_mulVec, hef, hf_dot]
        simp
  have hlin : LinearIndependent ℝ ![e, f] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congr_arg (dotProduct e) hg
    have h1 := congr_arg (dotProduct f) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      dotProduct_add, dotProduct_smul, he, hef, hfe, hf_dot, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, dotProduct_zero] at h0 h1
    fin_cases i <;> assumption
  have hrank : Module.finrank ℝ (LinearMap.range (Q4 (rank1Proj e)).mulVecLin) = 2 := by
    rw [hrange_ef]
    have hset : ({e, f} : Set (Fin 4 → ℝ)) = Set.range ![e, f] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [hset, finrank_span_eq_card hlin, Fintype.card_fin]
  refine ⟨⟨hQT, hQIdem, hrank⟩, hQP, fun u hu0 hPu => ?_⟩
  rw [hrange_ef]
  let α0 : ℝ := dotProduct e u
  have hu_span : u = α0 • e := by
    have := rank1Proj_mulVec e u
    rw [hPu] at this
    exact this
  have hdu : α0 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hu_span; exact hu0 hu_span
  have hspan_ef_ew : Submodule.span ℝ ({e, f} : Set (Fin 4 → ℝ)) =
      Submodule.span ℝ ({e, w} : Set (Fin 4 → ℝ)) := by
    have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hww)
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro y (hy | hy)
      · rw [hy]; exact Submodule.subset_span (by simp)
      · rw [hy]; exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
    · rintro y (hy | hy)
      · rw [hy]; exact Submodule.subset_span (by simp)
      · rw [hy]
        have hw_f : w = c⁻¹ • f := by simp [f, smul_smul, inv_mul_cancel₀ hc0]
        rw [hw_f]
        exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (by simp))
  have hw_eq : w = A4.mulVec e - (dotProduct e (A4.mulVec e)) • e := by
    rw [hw_def, Matrix.sub_mulVec, Matrix.one_mulVec, rank1Proj_mulVec]
  have he_u : e = α0⁻¹ • u := by
    calc e = (α0⁻¹ * α0) • e := by rw [inv_mul_cancel₀ hdu, one_smul]
      _ = α0⁻¹ • (α0 • e) := by rw [smul_smul]
      _ = α0⁻¹ • u := by rw [← hu_span]
  rw [hspan_ef_ew]
  apply le_antisymm <;> rw [Submodule.span_le]
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [he_u]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hw_eq]
      have hAe : A4.mulVec e = α0⁻¹ • A4.mulVec u := by
        rw [he_u, Matrix.mulVec_smul]
      rw [hAe, he_u]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · rw [hu_span]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hAu : A4.mulVec u = α0 • (w + (dotProduct e (A4.mulVec e)) • e) := by
        rw [hu_span, Matrix.mulVec_smul, hw_eq, sub_add_cancel]
      rw [hAu]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

private lemma A4_no_inv_3 (W : Submodule ℝ (Fin 4 → ℝ))
    (hdim : Module.finrank ℝ W = 3) (hinv : ∀ w ∈ W, A4.mulVec w ∈ W) : False := by
  let V : Submodule ℝ (Fin 4 → ℝ) :=
    { carrier := { x | x 2 = 0 ∧ x 3 = 0 }
      add_mem' := fun ⟨a2, a3⟩ ⟨b2, b3⟩ => ⟨by simp [a2, b2], by simp [a3, b3]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c _ ⟨a2, a3⟩ => ⟨by simp [a2], by simp [a3]⟩ }
  have hV_eq : V = Submodule.span ℝ ({ ![1, 0, 0, 0], ![0, 1, 0, 0] } : Set (Fin 4 → ℝ)) := by
    apply le_antisymm
    · intro x ⟨hx2, hx3⟩
      have hx : x = x 0 • ![1, 0, 0, 0] + x 1 • ![0, 1, 0, 0] := by
        ext i; fin_cases i <;> simp [hx2, hx3]
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro y (rfl | rfl) <;> exact ⟨rfl, rfl⟩
  have hV_dim : Module.finrank ℝ V = 2 := by
    rw [hV_eq]
    have hli : LinearIndependent ℝ ![ (![1, 0, 0, 0] : Fin 4 → ℝ), ![0, 1, 0, 0] ] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : g 0 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hg 0
      have h1 : g 1 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hg 1
      fin_cases i
      · exact h0
      · exact h1
    have hset : ({ (![1, 0, 0, 0] : Fin 4 → ℝ), ![0, 1, 0, 0] } : Set (Fin 4 → ℝ)) =
        Set.range ![ ![1, 0, 0, 0], ![0, 1, 0, 0] ] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
  have hV_le : V ≤ W := by
    have hinter_pos : 0 < Module.finrank ℝ ↥(W ⊓ V) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W V
      have h2 : Module.finrank ℝ ↥(W ⊔ V) ≤ 4 := by
        have := Submodule.finrank_le (W ⊔ V)
        simpa [Module.finrank_fin_fun] using this
      omega
    have hWV_ne : (W ⊓ V : Submodule ℝ (Fin 4 → ℝ)) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hinter_pos; omega
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWV_ne
    have hAv : A4.mulVec v ∈ W ⊓ V := by
      refine ⟨hinv v hv_mem.1, ?_⟩
      simp [V, A4_mulVec, hv_mem.2.1, hv_mem.2.2]
    have hli : LinearIndependent ℝ ![v, A4.mulVec v] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hg1 : g 1 = 0
      · rw [hg1, zero_smul, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv0
        fin_cases i <;> assumption
      · exfalso
        have : A4.mulVec v = (-(g 0 / g 1)) • v := by
          have h1 : g 1 • A4.mulVec v = -(g 0 • v) := eq_neg_of_add_eq_zero_right hg
          calc A4.mulVec v = (g 1)⁻¹ • (g 1 • A4.mulVec v) := by
                rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
            _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [h1]
            _ = (-(g 0 / g 1)) • v := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
        exact A4_no_eig v hv0 _ this
    have hspan_le : Submodule.span ℝ ({v, A4.mulVec v} : Set (Fin 4 → ℝ)) ≤ W ⊓ V := by
      rw [Submodule.span_le]
      rintro y (rfl | rfl) <;> assumption
    have hdim_inf : 2 ≤ Module.finrank ℝ ↥(W ⊓ V) := by
      have hfr : Module.finrank ℝ (Submodule.span ℝ ({v, A4.mulVec v} : Set (Fin 4 → ℝ))) = 2 := by
        have hset : ({v, A4.mulVec v} : Set (Fin 4 → ℝ)) = Set.range ![v, A4.mulVec v] := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          tauto
        rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
      rw [← hfr]
      exact Submodule.finrank_mono hspan_le
    have heq : W ⊓ V = V :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right
        (le_antisymm (Submodule.finrank_mono inf_le_right) (by omega))
    exact heq ▸ inf_le_left
  have hnot_le : ¬ W ≤ V := by
    intro hle
    have h1 : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hle
    omega
  obtain ⟨w, hwW, hwV⟩ := SetLike.not_le_iff_exists.mp hnot_le
  have h23 : w 2 ^ 2 + w 3 ^ 2 ≠ 0 := by
    intro h0
    apply hwV
    exact ⟨by nlinarith, by nlinarith⟩
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let d : ℝ := w 2 ^ 2 + w 3 ^ 2
    let a : ℝ := (x 2 * w 2 + x 3 * w 3) / d
    let b : ℝ := (-x 2 * w 3 + x 3 * w 2) / d
    have hrem : x - a • w - b • A4.mulVec w ∈ V := by
      have hd0 : d ≠ 0 := h23
      refine ⟨?_, ?_⟩
      · change x 2 - a * w 2 - b * (A4.mulVec w 2) = 0
        have hAw2 : A4.mulVec w 2 = -w 3 := by simp [A4_mulVec]
        rw [hAw2]
        dsimp only [a, b, d]
        field_simp [hd0]; ring
      · change x 3 - a * w 3 - b * (A4.mulVec w 3) = 0
        have hAw3 : A4.mulVec w 3 = w 2 := by simp [A4_mulVec]
        rw [hAw3]
        dsimp only [a, b, d]
        field_simp [hd0]; ring
    have hremW : x - a • w - b • A4.mulVec w ∈ W := hV_le hrem
    have : x = (x - a • w - b • A4.mulVec w) + a • w + b • A4.mulVec w := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ hremW (Submodule.smul_mem _ _ hwW))
      (Submodule.smul_mem _ _ (hinv w hwW))
  rw [hW_top, finrank_top, Module.finrank_fin_fun] at hdim
  omega

private lemma A4_inv_2_unique (W : Submodule ℝ (Fin 4 → ℝ))
    (hdim : Module.finrank ℝ W = 2) (hinv : ∀ w ∈ W, A4.mulVec w ∈ W) :
    ∀ w ∈ W, w 2 = 0 ∧ w 3 = 0 := by
  intro w hw
  by_contra h
  have h23 : w 2 ≠ 0 ∨ w 3 ≠ 0 := by tauto
  let z : Fin 4 → ℝ := (A4 * A4 + 1).mulVec w
  have hzW : z ∈ W := by
    change (A4 * A4 + 1).mulVec w ∈ W
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    exact Submodule.add_mem _ (hinv _ (hinv w hw)) hw
  have hz_eq : z = ![ -2 * w 3, 2 * w 2, 0, 0 ] := A4_sq_add_one_mulVec w
  have hz0 : z ≠ 0 := by
    intro h0
    rcases h23 with h2 | h3
    · have := congr_fun h0 1; rw [hz_eq] at this; simp at this; exact h2 this
    · have := congr_fun h0 0; rw [hz_eq] at this; simp at this; exact h3 this
  have hAzW : A4.mulVec z ∈ W := hinv z hzW
  have hli : LinearIndependent ℝ ![z, A4.mulVec z, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have hg2 : g 2 = 0 := by
      have c2 := congr_fun hg 2
      have c3 := congr_fun hg 3
      have hz2 : z 2 = 0 := by rw [hz_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_eq]; rfl
      have hAz2 : A4.mulVec z 2 = 0 := by simp [A4_mulVec, hz3]
      have hAz3 : A4.mulVec z 3 = 0 := by simp [A4_mulVec, hz2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hz2, hz3, hAz2, hAz3,
        mul_zero, zero_add] at c2 c3
      rcases h23 with h2 | h3
      · exact (mul_eq_zero.mp c2).resolve_right h2
      · exact (mul_eq_zero.mp c3).resolve_right h3
    rw [hg2, zero_smul, add_zero] at hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hz0
      fin_cases i <;> assumption
    · exfalso
      have : A4.mulVec z = (-(g 0 / g 1)) • z := by
        have h1 : g 1 • A4.mulVec z = -(g 0 • z) := eq_neg_of_add_eq_zero_right hg
        calc A4.mulVec z = (g 1)⁻¹ • (g 1 • A4.mulVec z) := by
              rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
          _ = (g 1)⁻¹ • (-(g 0 • z)) := by rw [h1]
          _ = (-(g 0 / g 1)) • z := by rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
      exact A4_no_eig z hz0 _ this
  have hle : Submodule.span ℝ (Set.range ![z, A4.mulVec z, w]) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · simpa using hzW
    · simpa using hAzW
    · simpa using hw
  have h3 : 3 ≤ Module.finrank ℝ W := by
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  omega

private lemma A4_no_4cycle (u : Fin 4 → (Fin 4 → ℝ)) (hu : LinearIndependent ℝ u)
    (a c : Fin 4 → ℝ) (hc : ∀ i, c i ≠ 0)
    (h0 : A4.mulVec (u 0) = a 0 • u 0 + c 0 • u 1)
    (h1 : A4.mulVec (u 1) = a 1 • u 1 + c 1 • u 2)
    (h2 : A4.mulVec (u 2) = a 2 • u 2 + c 2 • u 3)
    (h3 : A4.mulVec (u 3) = a 3 • u 3 + c 3 • u 0) : False := by
  let v0 := u 0
  let v1 := A4.mulVec v0
  let v2 := A4.mulVec v1
  let v3 := A4.mulVec v2
  let v4 := A4.mulVec v3
  have hv4_min : v4 + (2 : ℝ) • v2 + v0 = 0 := by
    have h := A4_poly_zero v0
    have h1 : (A4 * A4 + 1).mulVec v0 = v2 + v0 := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have h2 : (A4 * A4 + 1).mulVec (v2 + v0) = (v4 + v2) + (v2 + v0) := by
      rw [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, h1, h2] at h
    rw [← h]; ext i; simp; ring
  let s1 := a 0 + a 1 + a 2 + a 3
  let s2 := a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3
  let s3 := a 0 * a 1 * a 2 + a 0 * a 1 * a 3 + a 0 * a 2 * a 3 + a 1 * a 2 * a 3
  let s4 := a 0 * a 1 * a 2 * a 3 - c 0 * c 1 * c 2 * c 3
  have hv4_cyc : v4 - s1 • v3 + s2 • v2 - s3 • v1 + s4 • v0 = 0 := by
    have t0 : v1 - a 0 • v0 = c 0 • u 1 := by
      simp only [v1, v0, h0]; abel
    have t1 : A4.mulVec (u 1) - a 1 • u 1 = c 1 • u 2 := by rw [h1]; abel
    have t2 : A4.mulVec (u 2) - a 2 • u 2 = c 2 • u 3 := by rw [h2]; abel
    have t3 : A4.mulVec (u 3) - a 3 • u 3 = c 3 • u 0 := by rw [h3]; abel
    have q1 : v2 - (a 0 + a 1) • v1 + (a 0 * a 1) • v0 = (c 0 * c 1) • u 2 := by
      have hA : A4.mulVec (v1 - a 0 • v0) - a 1 • (v1 - a 0 • v0) = (c 0 * c 1) • u 2 := by
        rw [t0, Matrix.mulVec_smul, smul_comm (a 1) (c 0), ← smul_sub, t1, smul_smul]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at hA
      rw [← hA]; ext i; simp [v2, v1, v0]; ring
    have q2 : v3 - (a 0 + a 1 + a 2) • v2 + (a 0 * a 1 + a 0 * a 2 + a 1 * a 2) • v1 -
        (a 0 * a 1 * a 2) • v0 = (c 0 * c 1 * c 2) • u 3 := by
      have hA : A4.mulVec (v2 - (a 0 + a 1) • v1 + (a 0 * a 1) • v0) -
          a 2 • (v2 - (a 0 + a 1) • v1 + (a 0 * a 1) • v0) = (c 0 * c 1 * c 2) • u 3 := by
        rw [q1, Matrix.mulVec_smul, smul_comm (a 2) (c 0 * c 1), ← smul_sub, t2, smul_smul]
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul] at hA
      rw [← hA]; ext i; simp [v3, v2, v1, v0, Matrix.mul_assoc]; ring
    have q3 : A4.mulVec (v3 - (a 0 + a 1 + a 2) • v2 +
        (a 0 * a 1 + a 0 * a 2 + a 1 * a 2) • v1 - (a 0 * a 1 * a 2) • v0) -
        a 3 • (v3 - (a 0 + a 1 + a 2) • v2 +
        (a 0 * a 1 + a 0 * a 2 + a 1 * a 2) • v1 - (a 0 * a 1 * a 2) • v0) =
        (c 0 * c 1 * c 2 * c 3) • u 0 := by
      rw [q2, Matrix.mulVec_smul, smul_comm (a 3) (c 0 * c 1 * c 2), ← smul_sub, t3, smul_smul]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul] at q3
    have hzero : (A4.mulVec v3 - (a 0 + a 1 + a 2) • A4.mulVec v2 +
        (a 0 * a 1 + a 0 * a 2 + a 1 * a 2) • A4.mulVec v1 - (a 0 * a 1 * a 2) • A4.mulVec v0) -
        a 3 • (v3 - (a 0 + a 1 + a 2) • v2 +
        (a 0 * a 1 + a 0 * a 2 + a 1 * a 2) • v1 - (a 0 * a 1 * a 2) • v0) -
        (c 0 * c 1 * c 2 * c 3) • v0 = 0 := by
      rw [q3, sub_self]
    rw [← hzero]
    ext i
    simp only [v4, v3, v2, v1, v0, s1, s2, s3, s4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hdiff : s1 • v3 + (2 - s2) • v2 + s3 • v1 + (1 - s4) • v0 = 0 := by
    have hsub := congr_arg₂ (· - ·) hv4_min hv4_cyc
    simp only [sub_self] at hsub
    have : (v4 + (2 : ℝ) • v2 + v0) - (v4 - s1 • v3 + s2 • v2 - s3 • v1 + s4 • v0) =
        s1 • v3 + (2 - s2) • v2 + s3 • v1 + (1 - s4) • v0 := by
      ext i; simp; ring
    rwa [this] at hsub
  have hv1_u : v1 = a 0 • u 0 + c 0 • u 1 := h0
  have hv2_u : v2 = (a 0 * a 0) • u 0 + (a 0 * c 0 + c 0 * a 1) • u 1 + (c 0 * c 1) • u 2 := by
    simp only [v2, hv1_u, Matrix.mulVec_add, Matrix.mulVec_smul, h0, h1]
    ext i; simp; ring
  have hv3_u : v3 = (a 0 ^ 3) • u 0 +
      (a 0 ^ 2 * c 0 + a 0 * c 0 * a 1 + c 0 * a 1 ^ 2) • u 1 +
      (a 0 * c 0 * c 1 + c 0 * a 1 * c 1 + c 0 * c 1 * a 2) • u 2 +
      (c 0 * c 1 * c 2) • u 3 := by
    simp only [v3, hv2_u, Matrix.mulVec_add, Matrix.mulVec_smul, h0, h1, h2]
    ext i; simp; ring
  rw [hv3_u, hv2_u, hv1_u] at hdiff
  let coeff : Fin 4 → ℝ :=
    ![ s1 * a 0 ^ 3 + (2 - s2) * a 0 ^ 2 + s3 * a 0 + (1 - s4),
       s1 * (a 0 ^ 2 * c 0 + a 0 * c 0 * a 1 + c 0 * a 1 ^ 2) +
         (2 - s2) * (a 0 * c 0 + c 0 * a 1) + s3 * c 0,
       s1 * (a 0 * c 0 * c 1 + c 0 * a 1 * c 1 + c 0 * c 1 * a 2) + (2 - s2) * (c 0 * c 1),
       s1 * (c 0 * c 1 * c 2) ]
  have hsum : ∑ i : Fin 4, coeff i • u i = 0 := by
    rw [← hdiff]
    ext k
    simp only [Fin.sum_univ_four, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0]
    ring
  have hcoeff := Fintype.linearIndependent_iff.mp hu coeff hsum
  have hc3 : s1 * (c 0 * c 1 * c 2) = 0 := hcoeff 3
  have hs1 : s1 = 0 :=
    (mul_eq_zero.mp hc3).resolve_right (mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (hc 2))
  have hc2 : s1 * (a 0 * c 0 * c 1 + c 0 * a 1 * c 1 + c 0 * c 1 * a 2) +
      (2 - s2) * (c 0 * c 1) = 0 := hcoeff 2
  rw [hs1, zero_mul, zero_add] at hc2
  have hs2 : s2 = 2 := by
    have : 2 - s2 = 0 := (mul_eq_zero.mp hc2).resolve_right (mul_ne_zero (hc 0) (hc 1))
    linarith
  have hsq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = s1 ^ 2 - 2 * s2 := by
    simp only [s1, s2]; ring
  nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]

private lemma fin4_func_trichotomy (j : Fin 4 → Fin 4) (hj : ∀ i, j i ≠ i) :
    (∃ C : Finset (Fin 4), C.card = 3 ∧ ∀ i ∈ C, j i ∈ C) ∨
    (∃ p q r t : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ t ∧ q ≠ r ∧ q ≠ t ∧ r ≠ t ∧
      j p = q ∧ j q = p ∧ j r = t ∧ j t = r) ∨
    (∃ e : Fin 4 ≃ Fin 4, j (e 0) = e 1 ∧ j (e 1) = e 2 ∧ j (e 2) = e 3 ∧ j (e 3) = e 0) := by
  let b := j 0
  have hb0 : b ≠ 0 := hj 0
  let c := j b
  have hcb : c ≠ b := hj b
  by_cases hc0 : c = 0
  · -- {0, b} is a 2-cycle. Let {r, t} be the complement of {0, b}.
    have hcomp : ((Finset.univ : Finset (Fin 4)) \ {0, b}).card = 2 := by
      simp [Finset.card_sdiff, Finset.card_pair hb0.symm]
    obtain ⟨r, t, hrt, hrt_eq⟩ := Finset.card_eq_two.mp hcomp
    have hr_mem : r ∈ (Finset.univ : Finset (Fin 4)) \ {0, b} := by rw [hrt_eq]; simp
    have ht_mem : t ∈ (Finset.univ : Finset (Fin 4)) \ {0, b} := by rw [hrt_eq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hr_mem ht_mem
    have hmem_all : ∀ x : Fin 4, x = 0 ∨ x = b ∨ x = r ∨ x = t := by
      intro x
      by_cases hx : x ∈ ({0, b} : Finset (Fin 4))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
      · have hx' : x ∈ (Finset.univ : Finset (Fin 4)) \ {0, b} :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [hrt_eq] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'; tauto
    by_cases hjr : j r = 0 ∨ j r = b
    · left
      refine ⟨{0, b, r}, ?_, ?_⟩
      · simp [Finset.card_insert_of_notMem, hb0.symm, Ne.symm hr_mem.1, Ne.symm hr_mem.2]
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with rfl | rfl | rfl
        · right; left; rfl
        · left; exact hc0
        · rcases hjr with h | h <;> [left; (right; left)] <;> exact h
    · have hjr_t : j r = t := by
        rcases hmem_all (j r) with h | h | h | h
        · exact absurd (Or.inl h) hjr
        · exact absurd (Or.inr h) hjr
        · exact absurd h (hj r)
        · exact h
      by_cases hjt : j t = 0 ∨ j t = b
      · left
        refine ⟨{0, b, t}, ?_, ?_⟩
        · simp [Finset.card_insert_of_notMem, hb0.symm, Ne.symm ht_mem.1, Ne.symm ht_mem.2]
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · right; left; rfl
          · left; exact hc0
          · rcases hjt with h | h <;> [left; (right; left)] <;> exact h
      · have hjt_r : j t = r := by
          rcases hmem_all (j t) with h | h | h | h
          · exact absurd (Or.inl h) hjt
          · exact absurd (Or.inr h) hjt
          · exact h
          · exact absurd h (hj t)
        right; left
        exact ⟨0, b, r, t, hb0.symm, Ne.symm hr_mem.1, Ne.symm ht_mem.1,
          Ne.symm hr_mem.2, Ne.symm ht_mem.2, hrt, rfl, hc0, hjr_t, hjt_r⟩
  · -- 0, b, c are 3 distinct elements.
    let d := j c
    have hdc : d ≠ c := hj c
    by_cases hd : d = 0 ∨ d = b
    · left
      refine ⟨{0, b, c}, ?_, ?_⟩
      · simp [Finset.card_insert_of_notMem, hb0.symm, Ne.symm hc0, Ne.symm hcb]
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with rfl | rfl | rfl
        · right; left; rfl
        · right; right; rfl
        · rcases hd with h | h <;> [left; (right; left)] <;> exact h
    · push Not at hd
      have hd0 : d ≠ 0 := hd.1
      have hdb : d ≠ b := hd.2
      have hmem_all : ∀ x : Fin 4, x = 0 ∨ x = b ∨ x = c ∨ x = d := by
        have hcard : ({0, b, c, d} : Finset (Fin 4)).card = 4 := by
          simp [Finset.card_insert_of_notMem, hb0.symm, Ne.symm hc0, Ne.symm hd0,
            Ne.symm hcb, Ne.symm hdb, Ne.symm hdc]
        have huniv : ({0, b, c, d} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard)
        intro x
        have hx : x ∈ ({0, b, c, d} : Finset (Fin 4)) := by rw [huniv]; simp
        simpa using hx
      rcases hmem_all (j d) with hjd | hjd | hjd | hjd
      · right; right
        let f : Fin 4 → Fin 4 := ![0, b, c, d]
        have hfinj : Function.Injective f := by
          intro x y hxy
          fin_cases x <;> fin_cases y <;>
            simp [f, hb0, hb0.symm, hc0, Ne.symm hc0, hd0, hd0.symm, hcb, hcb.symm,
              hdb, hdb.symm, hdc, hdc.symm] at hxy ⊢
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
          rfl, rfl, rfl, hjd⟩
      · left
        refine ⟨{b, c, d}, ?_, ?_⟩
        · simp [Finset.card_insert_of_notMem, Ne.symm hcb, Ne.symm hdb, Ne.symm hdc]
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · right; left; rfl
          · right; right; rfl
          · left; exact hjd
      · left
        refine ⟨{b, c, d}, ?_, ?_⟩
        · simp [Finset.card_insert_of_notMem, Ne.symm hcb, Ne.symm hdb, Ne.symm hdc]
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl | rfl
          · right; left; rfl
          · right; right; rfl
          · right; left; exact hjd
      · exact absurd hjd (hj d)

private theorem not_Q2 : ¬ Q2 := by
  intro hQ2
  let A : Finset ℕ := {1, 4}
  let B : Finset ℕ := {1, 2, 4}
  have hAB : A ⊆ B := by decide
  have h1A : (1 : ℕ) ∈ A := by decide
  have h4A : (4 : ℕ) ∈ A := by decide
  have h2B : (2 : ℕ) ∈ B := by decide
  let s : FlagManifold 4 A → FlagManifold 4 B := fun F =>
    ⟨fun k => if k.1 = 1 then F.1 ⟨1, h1A⟩ else if k.1 = 2 then Q4 (F.1 ⟨1, h1A⟩) else F.1 ⟨4, h4A⟩,
      ⟨fun k => by
        have hk := k.2
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h | h
        · simp only [h, ↓reduceIte]; exact F.2.1 ⟨1, h1A⟩
        · simp only [h, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          exact (Q4_props (F.2.1 ⟨1, h1A⟩)).1
        · simp only [h, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]
          exact F.2.1 ⟨4, h4A⟩,
       fun j k hjk => by
        have hj := j.2; have hk := k.2
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hj hk
        have hP4 : F.1 ⟨4, h4A⟩ = 1 := by
          obtain ⟨_, hIdem, hRank⟩ := F.2.1 ⟨4, h4A⟩
          have htop : LinearMap.range (F.1 ⟨4, h4A⟩).mulVecLin = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hRank, Module.finrank_fin_fun])
          have hmul : ∀ x : Fin 4 → ℝ, (F.1 ⟨4, h4A⟩).mulVec x = x := by
            intro x
            have hx : x ∈ LinearMap.range (F.1 ⟨4, h4A⟩).mulVecLin := by rw [htop]; trivial
            obtain ⟨y, rfl⟩ := hx
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hIdem]
          ext a b
          have := congr_fun (hmul (Pi.single b 1)) a
          simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using this
        rcases hj with hj | hj | hj <;> rcases hk with hk | hk | hk <;>
          simp only [hj, hk, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 1 by omega,
            show (4 : ℕ) ≠ 2 by omega] at hjk ⊢
        · exact (F.2.1 ⟨1, h1A⟩).2.1
        · exact (Q4_props (F.2.1 ⟨1, h1A⟩)).2.1
        · rw [hP4, one_mul]
        · omega
        · exact (Q4_props (F.2.1 ⟨1, h1A⟩)).1.2.1
        · rw [hP4, one_mul]
        · omega
        · omega
        · rw [hP4, one_mul]⟩⟩
  have hcont : Continuous s := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    split_ifs
    · exact (continuous_apply (⟨1, h1A⟩ : A)).comp continuous_subtype_val
    · have hP1 : Continuous (fun F : FlagManifold 4 A => F.1 ⟨1, h1A⟩) :=
        (continuous_apply (⟨1, h1A⟩ : A)).comp continuous_subtype_val
      have hM : Continuous (fun F : FlagManifold 4 A => M4 (F.1 ⟨1, h1A⟩)) := by
        unfold M4
        have hmul : ∀ {f g : FlagManifold 4 A → Matrix (Fin 4) (Fin 4) ℝ},
            Continuous f → Continuous g → Continuous (fun x => f x * g x) := by
          intro f g hf hg
          refine continuous_pi fun i => continuous_pi fun j => ?_
          simp only [Matrix.mul_apply]
          exact continuous_finset_sum _ fun l _ =>
            ((continuous_apply l).comp ((continuous_apply i).comp hf)).mul
              ((continuous_apply j).comp ((continuous_apply l).comp hg))
        have hsub : Continuous (fun F : FlagManifold 4 A =>
            (1 : Matrix (Fin 4) (Fin 4) ℝ) - F.1 ⟨1, h1A⟩) :=
          continuous_const.sub hP1
        exact hmul (hmul (hmul (hmul hsub continuous_const) hP1) continuous_const) hsub
      have htr : Continuous (fun F : FlagManifold 4 A => (M4 (F.1 ⟨1, h1A⟩)).trace) :=
        continuous_finsetSum _ fun i _ =>
          (continuous_apply i).comp ((continuous_apply i).comp hM)
      have htr_ne : ∀ F : FlagManifold 4 A, (M4 (F.1 ⟨1, h1A⟩)).trace ≠ 0 := by
        intro F
        obtain ⟨u, hu, hEq⟩ := isSubspaceProj_one_eq_rank1 (F.2.1 ⟨1, h1A⟩)
        obtain ⟨hMeq, _, hww⟩ := M4_rank1 u hu
        rw [hEq, hMeq, rank1Proj_trace]
        exact hww.ne'
      exact hP1.add ((htr.inv₀ htr_ne).smul hM)
    · exact (continuous_apply (⟨4, h4A⟩ : A)).comp continuous_subtype_val
  have hsec : IsContinuousSection hAB s := by
    refine ⟨hcont, fun F => Subtype.ext (funext fun k => ?_)⟩
    have hk := k.2
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with h | h
    · change (if k.1 = 1 then F.1 ⟨1, h1A⟩
        else if k.1 = 2 then Q4 (F.1 ⟨1, h1A⟩) else F.1 ⟨4, h4A⟩) = F.1 k
      simp only [h, ↓reduceIte]
      exact congr_arg F.1 (Subtype.ext h.symm)
    · change (if k.1 = 1 then F.1 ⟨1, h1A⟩
        else if k.1 = 2 then Q4 (F.1 ⟨1, h1A⟩) else F.1 ⟨4, h4A⟩) = F.1 k
      simp only [h, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]
      exact congr_arg F.1 (Subtype.ext h.symm)
  obtain ⟨b, hb⟩ := hQ2 4 A B hAB s (by decide) h4A (by decide) hsec
  have hstep : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧
      ∃ a c : ℝ, c ≠ 0 ∧ A4.mulVec (b i) = a • b i + c • b j := by
    intro i
    have hbi0 : b i ≠ 0 := b.ne_zero i
    have hd : 0 < dotProduct (b i) (b i) := dot_self_pos hbi0
    let u : Fin 4 → ℝ := (Real.sqrt (dotProduct (b i) (b i)))⁻¹ • b i
    have hu_dot : dotProduct u u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [show (Real.sqrt (dotProduct (b i) (b i)))⁻¹ *
          ((Real.sqrt (dotProduct (b i) (b i)))⁻¹ * dotProduct (b i) (b i)) =
          ((Real.sqrt (dotProduct (b i) (b i)))⁻¹ * (Real.sqrt (dotProduct (b i) (b i)))⁻¹) *
            dotProduct (b i) (b i) by ring]
      rw [← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne']
    have hPu_range : LinearMap.range (rank1Proj u).mulVecLin =
        Submodule.span ℝ (b '' ({i} : Finset (Fin 4))) := by
      have h1 : LinearMap.range (rank1Proj u).mulVecLin = Submodule.span ℝ {u} := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          change (rank1Proj u).mulVec x ∈ _
          rw [rank1Proj_mulVec]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          refine ⟨u, ?_⟩
          change (rank1Proj u).mulVec u = u
          rw [rank1Proj_mulVec, hu_dot, one_smul]
      rw [h1, Finset.coe_singleton, Set.image_singleton]
      have hsc : (Real.sqrt (dotProduct (b i) (b i)))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr hd)
      exact Submodule.span_singleton_smul_eq hsc.isUnit (b i)
    have hP1 : IsSubspaceProj 4 1 (rank1Proj u) := by
      refine ⟨rank1Proj_transpose u, ?_, ?_⟩
      · rw [rank1Proj_mul, hu_dot, one_smul]; rfl
      · rw [hPu_range, Finset.coe_singleton, Set.image_singleton, finrank_span_singleton hbi0]
    have hP4 : IsSubspaceProj 4 4 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      refine ⟨Matrix.transpose_one, one_mul 1, ?_⟩
      have : LinearMap.range (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr fun x => ⟨x, Matrix.one_mulVec x⟩
      rw [this, finrank_top, Module.finrank_fin_fun]
    let Fi : FlagManifold 4 A :=
      ⟨fun k => if k.1 = 1 then rank1Proj u else 1,
        ⟨fun k => by
          have hk := k.2
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with h | h
          · simp [h, hP1]
          · simp [h, show (4 : ℕ) ≠ 1 by omega, hP4],
         fun j k hjk => by
          have hj := j.2; have hk := k.2
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hj hk
          rcases hj with hj | hj <;> rcases hk with hk | hk <;>
            simp only [hj, hk, ↓reduceIte, show (4 : ℕ) ≠ 1 by omega] at hjk ⊢
          · exact hP1.2.1
          · rw [one_mul]
          · omega
          · rw [one_mul]⟩⟩
    have hcoord : IsCoordFlag b Fi := by
      intro k
      have hk := k.2
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h
      · exact ⟨{i}, by simp [Fi, h, hPu_range]⟩
      · refine ⟨Finset.univ, ?_⟩
        simp only [Fi, h, show (4 : ℕ) ≠ 1 by omega, ↓reduceIte, Finset.coe_univ, Set.image_univ]
        rw [b.span_eq]
        exact LinearMap.range_eq_top.mpr fun x => ⟨x, Matrix.one_mulVec x⟩
    obtain ⟨I, hI⟩ := hb Fi hcoord ⟨2, h2B⟩
    have hQ_range : LinearMap.range ((s Fi).1 ⟨2, h2B⟩).mulVecLin =
        Submodule.span ℝ ({b i, A4.mulVec (b i)} : Set (Fin 4 → ℝ)) := by
      have hEq : (s Fi).1 ⟨2, h2B⟩ = Q4 (rank1Proj u) := by simp [s, Fi]
      rw [hEq]
      have hPbi : (rank1Proj u).mulVec (b i) = b i := by
        rw [rank1Proj_mulVec]
        simp only [u, smul_dotProduct, smul_eq_mul, smul_smul]
        rw [show (Real.sqrt (dotProduct (b i) (b i)))⁻¹ * dotProduct (b i) (b i) *
            (Real.sqrt (dotProduct (b i) (b i)))⁻¹ =
            ((Real.sqrt (dotProduct (b i) (b i)))⁻¹ * (Real.sqrt (dotProduct (b i) (b i)))⁻¹) *
              dotProduct (b i) (b i) by ring]
        rw [← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne', one_smul]
      exact (Q4_props hP1).2.2 (b i) hbi0 hPbi
    have hcard : I.card = 2 := by
      have hset : b '' (I : Set (Fin 4)) = Set.range (b ∘ (Subtype.val : I → Fin 4)) := by
        ext x; simp
      have h1 : Module.finrank ℝ (Submodule.span ℝ (b '' (I : Set (Fin 4)))) = I.card := by
        rw [hset, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
          Fintype.card_coe]
      have h2 : Module.finrank ℝ (LinearMap.range ((s Fi).1 ⟨2, h2B⟩).mulVecLin) = 2 :=
        ((s Fi).2.1 ⟨2, h2B⟩).2.2
      rw [hI, h1] at h2
      exact h2
    rw [hQ_range] at hI
    have hiI : i ∈ I := by
      have hmem : b i ∈ Submodule.span ℝ (b '' (I : Set (Fin 4))) := by
        rw [← hI]; exact Submodule.subset_span (by simp)
      by_contra hni
      have hrep := b.linearIndependent.notMem_span_image (s := (I : Set (Fin 4))) hni
      exact hrep hmem
    obtain ⟨j, hjI, hji, hIeq⟩ : ∃ j, j ∈ I ∧ j ≠ i ∧ I = {i, j} := by
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiI
      rcases hiI with rfl | rfl
      · exact ⟨y, by simp, hxy.symm, rfl⟩
      · exact ⟨x, by simp, hxy, Finset.pair_comm x i⟩
    have hAbi : A4.mulVec (b i) ∈ Submodule.span ℝ ({b i, b j} : Set (Fin 4 → ℝ)) := by
      have hmem : A4.mulVec (b i) ∈ Submodule.span ℝ (b '' (I : Set (Fin 4))) := by
        rw [← hI]; exact Submodule.subset_span (by simp)
      simpa [hIeq, Set.image_pair] using hmem
    rw [Submodule.mem_span_pair] at hAbi
    obtain ⟨a, c, hac⟩ := hAbi
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hac
      exact A4_no_eig (b i) hbi0 a hac.symm
    exact ⟨j, hji, a, c, hc0, hac.symm⟩
  choose j hj a c hc hAj using hstep
  rcases fin4_func_trichotomy j hj with
    ⟨C, hCcard, hCclosed⟩ | ⟨p, q, r, t, hpq, hpr, hpt, hqr, hqt, hrt, hjp, hjq, hjr, hjt⟩ |
    ⟨e, he0, he1, he2, he3⟩
  · let W := Submodule.span ℝ (b '' (C : Set (Fin 4)))
    have hWdim : Module.finrank ℝ W = 3 := by
      have hset : b '' (C : Set (Fin 4)) = Set.range (b ∘ (Subtype.val : C → Fin 4)) := by
        ext x; simp
      change Module.finrank ℝ (Submodule.span ℝ (b '' (C : Set (Fin 4)))) = 3
      rw [hset, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
        Fintype.card_coe, hCcard]
    have hWinv : ∀ w ∈ W, A4.mulVec w ∈ W := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, hiC, rfl⟩
        rw [hAj i]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiC, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j i, hCclosed i hiC, rfl⟩))
      · simp
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
    exact A4_no_inv_3 W hWdim hWinv
  · let W1 := Submodule.span ℝ ({b p, b q} : Set (Fin 4 → ℝ))
    let W2 := Submodule.span ℝ ({b r, b t} : Set (Fin 4 → ℝ))
    have hWdim : ∀ x y : Fin 4, x ≠ y →
        Module.finrank ℝ (Submodule.span ℝ ({b x, b y} : Set (Fin 4 → ℝ))) = 2 := by
      intro x y hxy
      have hset : ({b x, b y} : Set (Fin 4 → ℝ)) = Set.range ![b x, b y] := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        tauto
      have hli : LinearIndependent ℝ ![b x, b y] := by
        have hcomp : (![b x, b y] : Fin 2 → (Fin 4 → ℝ)) = b ∘ ![x, y] := by
          ext k; fin_cases k <;> rfl
        rw [hcomp]
        refine b.linearIndependent.comp _ ?_
        intro k l hkl; fin_cases k <;> fin_cases l <;> simp_all
      rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
    have hWinv : ∀ x y : Fin 4, j x = y → j y = x →
        ∀ w ∈ Submodule.span ℝ ({b x, b y} : Set (Fin 4 → ℝ)),
          A4.mulVec w ∈ Submodule.span ℝ ({b x, b y} : Set (Fin 4 → ℝ)) := by
      intro x y hjx hjy w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ (rfl | rfl)
        · rw [hAj x, hjx]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · rw [hAj y, hjy]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · simp
      · intro u v _ _ hu hv; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv
      · intro k u _ hu; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hu
    have h1 := A4_inv_2_unique W1 (hWdim p q hpq) (hWinv p q hjp hjq)
    have h2 := A4_inv_2_unique W2 (hWdim r t hrt) (hWinv r t hjr hjt)
    have hall : ∀ k : Fin 4, (b k) 2 = 0 := by
      intro k
      have hk : k = p ∨ k = q ∨ k = r ∨ k = t := by
        have hcard : ({p, q, r, t} : Finset (Fin 4)).card = 4 := by
          simp [Finset.card_insert_of_notMem, hpq, hpr, hpt, hqr, hqt, hrt]
        have huniv : ({p, q, r, t} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard)
        have hmem : k ∈ ({p, q, r, t} : Finset (Fin 4)) := by rw [huniv]; simp
        simpa using hmem
      rcases hk with hkp | hkq | hkr | hkt
      · rw [hkp]; exact (h1 (b p) (Submodule.subset_span (by simp))).1
      · rw [hkq]; exact (h1 (b q) (Submodule.subset_span (by simp))).1
      · rw [hkr]; exact (h2 (b r) (Submodule.subset_span (by simp))).1
      · rw [hkt]; exact (h2 (b t) (Submodule.subset_span (by simp))).1
    have htop : (![0, 0, 1, 0] : Fin 4 → ℝ) ∈ Submodule.span ℝ (Set.range b) := by
      rw [b.span_eq]; trivial
    have hzero : (![0, 0, 1, 0] : Fin 4 → ℝ) 2 = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
      · rintro _ ⟨k, rfl⟩; exact hall k
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro k x _ hx; simp [hx]
    simp at hzero
  · exact A4_no_4cycle (b ∘ e) (b.linearIndependent.comp e e.injective) (a ∘ e) (c ∘ e)
      (fun i => hc (e i))
      (by simpa [he0] using hAj (e 0))
      (by simpa [he1] using hAj (e 1))
      (by simpa [he2] using hAj (e 2))
      (by simpa [he3] using hAj (e 3))


open MeasureTheory

/-! ### Closed-form radial bump and divergence potential -/

private noncomputable def phiBump (ε s : ℝ) : ℝ :=
  if s < ε ^ 2 then (ε ^ 2 - s) ^ 3 else 0

private noncomputable def cNorm (n : ℕ) (ε : ℝ) : ℝ :=
  let α : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  3 * ε ^ (n + 7) / (α * (α + 1) * (α + 2) * (α + 3))

private noncomputable def gPot (n : ℕ) (ε s : ℝ) : ℝ :=
  let α : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  if s ≤ ε ^ 2 then
    (ε ^ 6 / α - 3 * ε ^ 4 * s / (α + 1) + 3 * ε ^ 2 * s ^ 2 / (α + 2) - s ^ 3 / (α + 3)) / 2
  else
    cNorm n ε * s ^ (-α)

private noncomputable def gPotDeriv (n : ℕ) (ε s : ℝ) : ℝ :=
  let α : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  if s ≤ ε ^ 2 then
    (-3 * ε ^ 4 / (α + 1) + 6 * ε ^ 2 * s / (α + 2) - 3 * s ^ 2 / (α + 3)) / 2
  else
    -α * cNorm n ε * s ^ (-α - 1)

private lemma cNorm_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < cNorm n ε := by
  unfold cNorm
  have hα : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 2 := by positivity
  positivity

private lemma cNorm_scale (n : ℕ) (ε : ℝ) : cNorm n ε = ε ^ (n + 7) * cNorm n 1 := by
  unfold cNorm
  ring

private lemma gPot_val_eq (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let α : ℝ := ((n + 1 : ℕ) : ℝ) / 2
    (ε ^ 6 / α - 3 * ε ^ 4 * ε ^ 2 / (α + 1) + 3 * ε ^ 2 * (ε ^ 2) ^ 2 / (α + 2) -
      (ε ^ 2) ^ 3 / (α + 3)) / 2 = cNorm n ε * (ε ^ 2) ^ (-α) := by
  intro α
  have hα0 : α ≠ 0 := by dsimp [α]; positivity
  have hα1 : α + 1 ≠ 0 := by dsimp [α]; positivity
  have hα2 : α + 2 ≠ 0 := by dsimp [α]; positivity
  have hα3 : α + 3 ≠ 0 := by dsimp [α]; positivity
  have hrpow : (ε ^ 2) ^ (-α) = (ε ^ (n + 1))⁻¹ := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
    have hexp : ((2 : ℕ) : ℝ) * (-α) = -((n + 1 : ℕ) : ℝ) := by dsimp [α]; push_cast; ring
    rw [hexp, Real.rpow_neg hε.le, Real.rpow_natCast]
  rw [hrpow, cNorm]
  have hpow : ε ^ (n + 7) * (ε ^ (n + 1))⁻¹ = ε ^ 6 := by
    rw [show n + 7 = (n + 1) + 6 by omega, pow_add, mul_comm (ε ^ (n + 1)), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), mul_one]
  calc (ε ^ 6 / α - 3 * ε ^ 4 * ε ^ 2 / (α + 1) + 3 * ε ^ 2 * (ε ^ 2) ^ 2 / (α + 2) -
          (ε ^ 2) ^ 3 / (α + 3)) / 2
      = 3 * ε ^ 6 / (α * (α + 1) * (α + 2) * (α + 3)) := by field_simp; ring
    _ = 3 * (ε ^ (n + 7) * (ε ^ (n + 1))⁻¹) / (α * (α + 1) * (α + 2) * (α + 3)) := by
          rw [hpow]
    _ = 3 * ε ^ (n + 7) / (α * (α + 1) * (α + 2) * (α + 3)) * (ε ^ (n + 1))⁻¹ := by ring

private lemma gPot_deriv_eq (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let α : ℝ := ((n + 1 : ℕ) : ℝ) / 2
    (-3 * ε ^ 4 / (α + 1) + 6 * ε ^ 2 * ε ^ 2 / (α + 2) - 3 * (ε ^ 2) ^ 2 / (α + 3)) / 2 =
      -α * cNorm n ε * (ε ^ 2) ^ (-α - 1) := by
  intro α
  have hα0 : α ≠ 0 := by dsimp [α]; positivity
  have hα1 : α + 1 ≠ 0 := by dsimp [α]; positivity
  have hα2 : α + 2 ≠ 0 := by dsimp [α]; positivity
  have hα3 : α + 3 ≠ 0 := by dsimp [α]; positivity
  have hrpow : (ε ^ 2) ^ (-α - 1) = (ε ^ (n + 3))⁻¹ := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
    have hexp : ((2 : ℕ) : ℝ) * (-α - 1) = -((n + 3 : ℕ) : ℝ) := by
      dsimp [α]; push_cast; ring
    rw [hexp, Real.rpow_neg hε.le, Real.rpow_natCast]
  rw [hrpow, cNorm]
  have hpow : ε ^ (n + 7) * (ε ^ (n + 3))⁻¹ = ε ^ 4 := by
    rw [show n + 7 = (n + 3) + 4 by omega, pow_add, mul_comm (ε ^ (n + 3)), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), mul_one]
  calc (-3 * ε ^ 4 / (α + 1) + 6 * ε ^ 2 * ε ^ 2 / (α + 2) - 3 * (ε ^ 2) ^ 2 / (α + 3)) / 2
      = -α * (3 * ε ^ 4) / (α * (α + 1) * (α + 2) * (α + 3)) := by field_simp; ring
    _ = -α * (3 * (ε ^ (n + 7) * (ε ^ (n + 3))⁻¹)) / (α * (α + 1) * (α + 2) * (α + 3)) := by
          rw [hpow]
    _ = -α * (3 * ε ^ (n + 7) / (α * (α + 1) * (α + 2) * (α + 3))) * (ε ^ (n + 3))⁻¹ := by ring

private lemma hasDerivAt_gPot (n : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    HasDerivAt (gPot n ε) (gPotDeriv n ε s) s := by
  let α : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  let p : ℝ → ℝ := fun t =>
    (ε ^ 6 / α - 3 * ε ^ 4 * t / (α + 1) + 3 * ε ^ 2 * t ^ 2 / (α + 2) - t ^ 3 / (α + 3)) / 2
  let p' : ℝ → ℝ := fun t =>
    (-3 * ε ^ 4 / (α + 1) + 6 * ε ^ 2 * t / (α + 2) - 3 * t ^ 2 / (α + 3)) / 2
  let q : ℝ → ℝ := fun t => cNorm n ε * t ^ (-α)
  let q' : ℝ → ℝ := fun t => -α * cNorm n ε * t ^ (-α - 1)
  have hp : ∀ t, HasDerivAt p (p' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => ε ^ 6 / α) 0 t := hasDerivAt_const t _
    have h2 : HasDerivAt (fun x : ℝ => 3 * ε ^ 4 * x / (α + 1)) (3 * ε ^ 4 / (α + 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (3 * ε ^ 4)).div_const (α + 1)
    have h3 : HasDerivAt (fun x : ℝ => 3 * ε ^ 2 * x ^ 2 / (α + 2))
        (6 * ε ^ 2 * t / (α + 2)) t := by
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h3' := (hx2.const_mul (3 * ε ^ 2)).div_const (α + 2)
      have heq : 3 * ε ^ 2 * (2 * t) / (α + 2) = 6 * ε ^ 2 * t / (α + 2) := by ring
      rwa [heq] at h3'
    have h4 : HasDerivAt (fun x : ℝ => x ^ 3 / (α + 3)) (3 * t ^ 2 / (α + 3)) t := by
      have hx3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact hx3.div_const (α + 3)
    have hall := (((h1.sub h2).add h3).sub h4).div_const 2
    have hpeq : ((0 - 3 * ε ^ 4 / (α + 1) + 6 * ε ^ 2 * t / (α + 2) - 3 * t ^ 2 / (α + 3)) / 2) =
        p' t := by dsimp [p']; ring
    rwa [hpeq] at hall
  have hq : ∀ t, 0 < t → HasDerivAt q (q' t) t := by
    intro t ht
    have hr := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := -α)).const_mul (cNorm n ε)
    have hqeq : cNorm n ε * (-α * t ^ (-α - 1)) = q' t := by dsimp [q']; ring
    rwa [hqeq] at hr
  rcases lt_trichotomy s (ε ^ 2) with hlt | rfl | hgt
  · have h_ev : gPot n ε =ᶠ[nhds s] p := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      simp [gPot, p, α, ht.le]
    simpa [gPotDeriv, p', α, hlt.le] using (hp s).congr_of_eventuallyEq h_ev
  · have hval : p (ε ^ 2) = q (ε ^ 2) := gPot_val_eq n hε
    have hder : p' (ε ^ 2) = q' (ε ^ 2) := gPot_deriv_eq n hε
    have hIic : HasDerivWithinAt (gPot n ε) (p' (ε ^ 2)) (Set.Iic (ε ^ 2)) (ε ^ 2) :=
      (hp (ε ^ 2)).hasDerivWithinAt.congr (fun t ht => by
        have ht' : t ≤ ε ^ 2 := ht
        simp [gPot, p, α, ht'])
        (by simp [gPot, p, α])
    have hIci : HasDerivWithinAt (gPot n ε) (p' (ε ^ 2)) (Set.Ici (ε ^ 2)) (ε ^ 2) := by
      rw [hder]
      refine (hq (ε ^ 2) (sq_pos_of_pos hε)).hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · have ht' : ε ^ 2 ≤ t := ht
        rcases eq_or_lt_of_le ht' with rfl | hlt'
        · simpa [gPot, p, q, α] using hval
        · simp [gPot, q, α, not_le.mpr hlt']
      · simpa [gPot, p, q, α] using hval
    have hunion := hIic.union hIci
    rw [Set.Iic_union_Ici] at hunion
    simpa [gPotDeriv, p', α] using hasDerivWithinAt_univ.mp hunion
  · have h_ev : gPot n ε =ᶠ[nhds s] q := by
      filter_upwards [lt_mem_nhds hgt] with t ht
      simp [gPot, q, α, not_le.mpr ht]
    simpa [gPotDeriv, q', α, not_le.mpr hgt] using
      (hq s (lt_trans (sq_pos_of_pos hε) hgt)).congr_of_eventuallyEq h_ev

private lemma gPot_div_eq (n : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    ((n + 1 : ℕ) : ℝ) * gPot n ε s + 2 * s * gPotDeriv n ε s = phiBump ε s := by
  let α : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  have h2α : ((n + 1 : ℕ) : ℝ) = 2 * α := by dsimp [α]; ring
  have hα0 : α ≠ 0 := by dsimp [α]; positivity
  have hα1 : α + 1 ≠ 0 := by dsimp [α]; positivity
  have hα2 : α + 2 ≠ 0 := by dsimp [α]; positivity
  have hα3 : α + 3 ≠ 0 := by dsimp [α]; positivity
  by_cases hle : s ≤ ε ^ 2
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp only [gPot, gPotDeriv, phiBump, le_refl, ↓reduceIte, lt_self_iff_false]
      change ((n + 1 : ℕ) : ℝ) * ((ε ^ 6 / α - 3 * ε ^ 4 * ε ^ 2 / (α + 1) +
        3 * ε ^ 2 * (ε ^ 2) ^ 2 / (α + 2) - (ε ^ 2) ^ 3 / (α + 3)) / 2) +
        2 * ε ^ 2 * ((-3 * ε ^ 4 / (α + 1) + 6 * ε ^ 2 * ε ^ 2 / (α + 2) -
        3 * (ε ^ 2) ^ 2 / (α + 3)) / 2) = 0
      rw [h2α]; field_simp; ring
    · simp only [gPot, gPotDeriv, phiBump, hle, hlt, ↓reduceIte]
      change ((n + 1 : ℕ) : ℝ) * ((ε ^ 6 / α - 3 * ε ^ 4 * s / (α + 1) +
        3 * ε ^ 2 * s ^ 2 / (α + 2) - s ^ 3 / (α + 3)) / 2) +
        2 * s * ((-3 * ε ^ 4 / (α + 1) + 6 * ε ^ 2 * s / (α + 2) -
        3 * s ^ 2 / (α + 3)) / 2) = (ε ^ 2 - s) ^ 3
      rw [h2α]; field_simp; ring
  · have hspos : 0 < s := lt_trans (sq_pos_of_pos hε) (not_le.mp hle)
    simp only [gPot, gPotDeriv, phiBump, hle, not_lt.mpr (not_le.mp hle).le, ↓reduceIte]
    change ((n + 1 : ℕ) : ℝ) * (cNorm n ε * s ^ (-α)) +
      2 * s * (-α * cNorm n ε * s ^ (-α - 1)) = 0
    rw [h2α]
    have hrpow : s * s ^ (-α - 1) = s ^ (-α) := by
      calc s * s ^ (-α - 1) = s ^ (1 : ℝ) * s ^ (-α - 1) := by rw [Real.rpow_one]
        _ = s ^ (1 + (-α - 1)) := (Real.rpow_add hspos 1 (-α - 1)).symm
        _ = s ^ (-α) := by congr 1; ring
    calc 2 * α * (cNorm n ε * s ^ (-α)) + 2 * s * (-α * cNorm n ε * s ^ (-α - 1))
        = 2 * α * cNorm n ε * s ^ (-α) - 2 * α * cNorm n ε * (s * s ^ (-α - 1)) := by ring
      _ = 0 := by rw [hrpow, sub_self]

private noncomputable def VField (n : ℕ) (ε : ℝ) (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (cNorm n ε)⁻¹ • (gPot n ε (dotProduct z z) • z)

private noncomputable def VSph (n : ℕ) (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (dotProduct z z) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) • z

private noncomputable def rhoBump (n : ℕ) (ε : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  (cNorm n ε)⁻¹ * phiBump ε (dotProduct z z)

private lemma VField_eq_VSph {n : ℕ} {ε : ℝ} (hε : 0 < ε) {z : Fin (n + 1) → ℝ}
    (hz : ε ^ 2 ≤ dotProduct z z) : VField n ε z = VSph n z := by
  have hc : cNorm n ε ≠ 0 := (cNorm_pos n hε).ne'
  rcases eq_or_lt_of_le hz with heq | hlt
  · simp only [VField, VSph, gPot, ← heq, le_refl, ↓reduceIte, smul_smul]
    rw [gPot_val_eq n hε, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · simp only [VField, VSph, gPot, not_le.mpr hlt, ↓reduceIte, smul_smul]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private lemma dot_self_nonneg {m : ℕ} (z : Fin m → ℝ) : 0 ≤ dotProduct z z :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)

private lemma hasFDerivAt_dot_self {m : ℕ} (z : Fin m → ℝ) :
    HasFDerivAt (fun x : Fin m → ℝ => dotProduct x x)
      (∑ i : Fin m, (2 * z i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) z := by
  have h := HasFDerivAt.sum (u := Finset.univ)
    (A := fun i : Fin m => fun x : Fin m → ℝ => x i * x i)
    (A' := fun i : Fin m => (2 * z i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
    (fun i _ => by
      have hi : HasFDerivAt (fun x : Fin m → ℝ => x i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt
      have hmul := hi.mul hi
      have heq : z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i +
          z i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i =
          (2 * z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i := by
        ext v; simp; ring
      rwa [heq] at hmul)
  have hfun : (fun x : Fin m → ℝ => dotProduct x x) =
      ∑ i : Fin m, (fun x : Fin m → ℝ => x i * x i) := by
    ext x; simp [dotProduct, Finset.sum_apply]
  rw [hfun]
  exact h

private lemma hasFDerivAt_VField (n : ℕ) {ε : ℝ} (hε : 0 < ε) (z : Fin (n + 1) → ℝ) :
    ∃ L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ),
      HasFDerivAt (VField n ε) L z ∧
      (∑ i : Fin (n + 1), L (Pi.single i 1) i = rhoBump n ε z) := by
  have hdot := hasFDerivAt_dot_self z
  have hg := HasDerivAt.comp_hasFDerivAt (f := fun x : Fin (n + 1) → ℝ => dotProduct x x) z
    (hasDerivAt_gPot n hε (dot_self_nonneg z)) hdot
  let L0 : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    gPot n ε (dotProduct z z) • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ) +
      (gPotDeriv n ε (dotProduct z z) •
        (∑ i : Fin (n + 1), (2 * z i) • ContinuousLinearMap.proj i)).smulRight z
  have h0 : HasFDerivAt (fun x : Fin (n + 1) → ℝ => gPot n ε (dotProduct x x) • x) L0 z :=
    hg.smul (hasFDerivAt_id z)
  refine ⟨(cNorm n ε)⁻¹ • L0, h0.const_smul (cNorm n ε)⁻¹, ?_⟩
  have hsum : ∑ i : Fin (n + 1), L0 (Pi.single i 1) i = phiBump ε (dotProduct z z) := by
    have hterm : ∀ i : Fin (n + 1),
        L0 (Pi.single i 1) i =
          gPot n ε (dotProduct z z) + 2 * (z i * z i) * gPotDeriv n ε (dotProduct z z) := by
      intro i
      simp only [L0, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    simpa [dotProduct] using gPot_div_eq n hε (dot_self_nonneg z)
  simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum,
    rhoBump]

private lemma continuous_gPot (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (gPot n ε) (Set.Ici 0) :=
  fun s hs => (hasDerivAt_gPot n hε hs).continuousAt.continuousWithinAt

private lemma continuous_VField (n : ℕ) {ε : ℝ} (hε : 0 < ε) : Continuous (VField n ε) :=
  continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_VField n hε z).choose_spec.1.continuousAt

private lemma continuous_phiBump (ε : ℝ) : Continuous (phiBump ε) := by
  have h : phiBump ε = fun s => (max (ε ^ 2 - s) 0) ^ 3 := by
    ext s
    unfold phiBump
    split_ifs with hlt
    · rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]; norm_num
  rw [h]
  fun_prop

private lemma continuous_rhoBump (n : ℕ) (ε : ℝ) : Continuous (rhoBump n ε) := by
  unfold rhoBump
  have hdot : Continuous (fun z : Fin (n + 1) → ℝ => dotProduct z z) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  exact continuous_const.mul ((continuous_phiBump ε).comp hdot)

private noncomputable def degConst (n : ℕ) : ℝ :=
  ∫ z : Fin (n + 1) → ℝ, rhoBump n 1 z

private lemma rhoBump_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (z : Fin (n + 1) → ℝ) :
    0 ≤ rhoBump n ε z := by
  unfold rhoBump phiBump
  refine mul_nonneg (inv_nonneg.mpr (cNorm_pos n hε).le) ?_
  split_ifs with hlt
  · exact pow_nonneg (sub_nonneg.mpr hlt.le) 3
  · exact le_refl 0

private lemma rhoBump_eq_zero_of_ge (n : ℕ) {ε : ℝ} {z : Fin (n + 1) → ℝ}
    (hz : ε ^ 2 ≤ dotProduct z z) : rhoBump n ε z = 0 := by
  simp [rhoBump, phiBump, not_lt.mpr hz]

private lemma integrable_rhoBump (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (rhoBump n ε) := by
  refine (continuous_rhoBump n ε).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := fun _ : Fin (n + 1) => -ε) (b := fun _ => ε)) ?_
  intro z hz
  rw [Function.mem_support] at hz
  have hlt : dotProduct z z < ε ^ 2 := by
    by_contra h
    exact hz (rhoBump_eq_zero_of_ge n (not_lt.mp h))
  have habs_all : ∀ i : Fin (n + 1), -ε ≤ z i ∧ z i ≤ ε := fun i => by
    have hle : z i * z i ≤ dotProduct z z :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
    have hsq : z i ^ 2 ≤ ε ^ 2 := by nlinarith
    have habs : |z i| ≤ ε := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hε.le] at this
    exact abs_le.mp habs
  exact ⟨fun i => (habs_all i).1, fun i => (habs_all i).2⟩

private lemma degConst_pos (n : ℕ) : 0 < degConst n := by
  unfold degConst
  let r : ℝ := 1 / (2 * (n + 1 : ℝ))
  have hr : 0 < r := by positivity
  let B : Set (Fin (n + 1) → ℝ) := Set.Icc (fun _ => -r) (fun _ => r)
  have hlow : ∀ z ∈ B, (cNorm n 1)⁻¹ * (1 / 2) ^ 3 ≤ rhoBump n 1 z := by
    intro z hz
    have hdot : dotProduct z z ≤ 1 / 2 := by
      have h1 : dotProduct z z ≤ ∑ _i : Fin (n + 1), r ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [hz.1 i, hz.2 i]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : ((n + 1 : ℕ) : ℝ) * r ^ 2 ≤ 1 / 2 := by
        dsimp [r]
        have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have : ((n + 1 : ℕ) : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 =
            1 / (4 * ((n + 1 : ℕ) : ℝ)) := by field_simp; ring
        rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, this]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hlt : dotProduct z z < 1 ^ 2 := by linarith
    simp only [rhoBump, phiBump, hlt, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (cNorm_pos n one_pos).le)
    have : (1 / 2 : ℝ) ≤ 1 ^ 2 - dotProduct z z := by linarith
    exact pow_le_pow_left₀ (by norm_num) this 3
  have hBmeas : MeasurableSet B := measurableSet_Icc
  have hvol : 0 < (volume B).toReal := by
    rw [show B = Set.Icc (fun _ : Fin (n + 1) => -r) (fun _ => r) from rfl, Real.volume_Icc_pi]
    have hfin : (∏ _i : Fin (n + 1), ENNReal.ofReal (r - -r)) ≠ ⊤ :=
      ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
    have hpos_enn : 0 < ∏ _i : Fin (n + 1), ENNReal.ofReal (r - -r) :=
      pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ =>
        (ENNReal.ofReal_pos.mpr (by linarith)).ne')
    exact ENNReal.toReal_pos hpos_enn.ne' hfin
  have hstep1 : ∫ z in B, rhoBump n 1 z ≤ ∫ z : Fin (n + 1) → ℝ, rhoBump n 1 z :=
    setIntegral_le_integral (integrable_rhoBump n one_pos)
      (Filter.Eventually.of_forall (rhoBump_nonneg n one_pos))
  have hstep2 : ((cNorm n 1)⁻¹ * (1 / 2) ^ 3) * (volume B).toReal ≤ ∫ z in B, rhoBump n 1 z := by
    have hc_int : IntegrableOn (fun _ : Fin (n + 1) → ℝ => (cNorm n 1)⁻¹ * (1 / 2) ^ 3) B := by
      refine integrableOn_const (by
        rw [show B = Set.Icc (fun _ : Fin (n + 1) => -r) (fun _ => r) from rfl, Real.volume_Icc_pi]
        exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    have hle := setIntegral_mono_on hc_int (integrable_rhoBump n one_pos).integrableOn hBmeas hlow
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hle
    exact hle
  have hpos_c : 0 < (cNorm n 1)⁻¹ * (1 / 2) ^ 3 :=
    mul_pos (inv_pos.mpr (cNorm_pos n one_pos)) (by norm_num)
  linarith [mul_pos hpos_c hvol]

private lemma integral_rhoBump (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z : Fin (n + 1) → ℝ, rhoBump n ε z = degConst n := by
  have hscale :=
    MeasureTheory.Measure.integral_comp_smul_of_nonneg volume
      (fun z => rhoBump n ε z) ε (hR := hε.le)
  have hfun : (fun z : Fin (n + 1) → ℝ => rhoBump n ε (ε • z)) =
      fun z => (ε ^ (n + 1))⁻¹ * rhoBump n 1 z := by
    ext z
    have hdot : dotProduct (ε • z) (ε • z) = ε ^ 2 * dotProduct z z := by
      simp [dotProduct_smul, smul_dotProduct, sq, mul_assoc]
    simp only [rhoBump, phiBump, hdot, cNorm_scale n ε]
    have hlt_iff : ε ^ 2 * dotProduct z z < ε ^ 2 ↔ dotProduct z z < 1 ^ 2 := by
      calc ε ^ 2 * dotProduct z z < ε ^ 2
          ↔ ε ^ 2 * dotProduct z z < ε ^ 2 * 1 := by rw [mul_one]
        _ ↔ dotProduct z z < 1 ^ 2 := by
            rw [mul_lt_mul_iff_right₀ (sq_pos_of_pos hε), one_pow]
    by_cases h : dotProduct z z < 1 ^ 2
    · rw [if_pos (hlt_iff.mpr h), if_pos h]
      have hpow : (ε ^ 2 - ε ^ 2 * dotProduct z z) ^ 3 = ε ^ 6 * (1 ^ 2 - dotProduct z z) ^ 3 := by
        ring
      rw [hpow, mul_inv]
      have hε0 : ε ≠ 0 := hε.ne'
      have : (ε ^ (n + 7))⁻¹ * ε ^ 6 = (ε ^ (n + 1))⁻¹ := by
        rw [show n + 7 = (n + 1) + 6 by omega, pow_add, mul_inv]
        field_simp [hε0]
      calc (ε ^ (n + 7))⁻¹ * (cNorm n 1)⁻¹ * (ε ^ 6 * (1 ^ 2 - dotProduct z z) ^ 3)
          = ((ε ^ (n + 7))⁻¹ * ε ^ 6) * ((cNorm n 1)⁻¹ * (1 ^ 2 - dotProduct z z) ^ 3) := by ring
        _ = (ε ^ (n + 1))⁻¹ * ((cNorm n 1)⁻¹ * (1 ^ 2 - dotProduct z z) ^ 3) := by rw [this]
    · rw [if_neg (mt hlt_iff.mp h), if_neg h]; ring
  rw [hfun, integral_const_mul, Module.finrank_fin_fun, smul_eq_mul] at hscale
  have hε0 : (ε ^ (n + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hε.ne')
  exact (mul_left_cancel₀ hε0 hscale).symm

/-! ### Jacobian, determinant derivative, and Piola divergence identity -/

private noncomputable def jacMat {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun r c => fderiv ℝ F x (Pi.single c 1) r

private noncomputable def WField {m : ℕ} (F V : (Fin m → ℝ) → (Fin m → ℝ))
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ((jacMat F x).updateCol i (V (F x))).det

private lemma hasFDerivAt_finset_prod' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y => ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a t ha ih =>
    have ha' := hf a (Finset.mem_insert_self a t)
    have ht' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := ha'.mul ht'
    have hfun : (fun y => ∏ i ∈ insert a t, f i y) = fun y => f a y * ∏ i ∈ t, f i y :=
      funext fun y => Finset.prod_insert ha
    have hder : f a x • (∑ i ∈ t, (∏ j ∈ t.erase i, f j x) • f' i) +
        (∏ i ∈ t, f i x) • f' a =
        ∑ i ∈ insert a t, (∏ j ∈ (insert a t).erase i, f j x) • f' i := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, add_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (by simp [ha]), smul_smul]
    rw [hfun, ← hder]
    exact hmul

private lemma hasFDerivAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (M : E → Matrix (Fin m) (Fin m) ℝ) (M' : Fin m → Fin m → E →L[ℝ] ℝ) (x : E)
    (hM : ∀ r c, HasFDerivAt (fun y => M y r c) (M' r c) x) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun y => (M y).det) L x ∧
      ∀ v, L v = ∑ c : Fin m, ((M x).updateCol c (fun r => M' r c v)).det := by
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      HasFDerivAt (fun y => (Equiv.Perm.sign σ : ℝ) * ∏ c : Fin m, M y (σ c) c)
        ((Equiv.Perm.sign σ : ℝ) •
          ∑ c : Fin m, (∏ k ∈ Finset.univ.erase c, M x (σ k) k) • M' (σ c) c) x := by
    intro σ
    exact (hasFDerivAt_finset_prod' Finset.univ (fun c y => M y (σ c) c)
      (fun c => M' (σ c) c) x (fun c _ => hM (σ c) c)).const_mul _
  let L : E →L[ℝ] ℝ := ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) •
    ∑ c : Fin m, (∏ k ∈ Finset.univ.erase c, M x (σ k) k) • M' (σ c) c
  have hsum : HasFDerivAt
      (∑ σ : Equiv.Perm (Fin m), fun y => (Equiv.Perm.sign σ : ℝ) * ∏ c : Fin m, M y (σ c) c)
      L x := HasFDerivAt.sum (u := Finset.univ) (fun σ _ => hterm σ)
  refine ⟨L, ?_, ?_⟩
  · refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    change (M y).det =
      (∑ σ : Equiv.Perm (Fin m), fun y => (Equiv.Perm.sign σ : ℝ) * ∏ c : Fin m, M y (σ c) c) y
    rw [Matrix.det_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  · intro v
    simp only [L, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, smul_eq_mul]
    calc ∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) * ∑ c : Fin m,
            (∏ k ∈ Finset.univ.erase c, M x (σ k) k) * M' (σ c) c v
        = ∑ σ : Equiv.Perm (Fin m), ∑ c : Fin m,
            (Equiv.Perm.sign σ : ℝ) *
              ((∏ k ∈ Finset.univ.erase c, M x (σ k) k) * M' (σ c) c v) := by
            refine Finset.sum_congr rfl fun σ _ => Finset.mul_sum ..
      _ = ∑ c : Fin m, ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℝ) *
              ∏ k : Fin m, ((M x).updateCol c (fun r => M' r c v)) (σ k) k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun σ _ => ?_
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c), mul_comm]
            simp only [Matrix.updateCol_self]
            congr 1
            refine Finset.prod_congr rfl fun k hk => ?_
            rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]
      _ = ∑ c : Fin m, ((M x).updateCol c (fun r => M' r c v)).det := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp [Units.smul_def, zsmul_eq_mul]

private lemma sum_det_updateCol_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i : Fin m, (A.updateCol i ((B * A).mulVec (Pi.single i 1))).det = A.det * B.trace := by
  have hterm : ∀ i : Fin m,
      (A.updateCol i ((B * A).mulVec (Pi.single i 1))).det = (A.adjugate * (B * A)) i i := by
    intro i
    have h1 : (A.updateCol i ((B * A).mulVec (Pi.single i 1))).det =
        Matrix.cramer A ((B * A).mulVec (Pi.single i 1)) i := rfl
    rw [h1, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec_single]
  simp_rw [hterm]
  change (A.adjugate * (B * A)).trace = A.det * B.trace
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma piola_divergence (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hF : ContDiff ℝ 2 F) (x : Fin (n + 1) → ℝ) :
    ∃ L : Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ,
      (∀ i, HasFDerivAt (fun y => WField F (VField n ε) y i) (L i) x) ∧
      ∑ i : Fin (n + 1), L i (Pi.single i 1) = (jacMat F x).det * rhoBump n ε (F x) := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by simp)
  have hF'_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := (1 : ℕ∞)) (by decide)).differentiable (by simp)
  obtain ⟨LV, hLV, hLV_div⟩ := hasFDerivAt_VField n hε (F x)
  have hVF : HasFDerivAt (fun y => VField n ε (F y)) (LV.comp (fderiv ℝ F x)) x :=
    hLV.comp x (hF1 x).hasFDerivAt
  have hjac : ∀ r c, HasFDerivAt (fun y => jacMat F y r c)
      ((ContinuousLinearMap.proj (R := ℝ) r).comp
        ((ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ) (Pi.single c 1)).comp
          (fderiv ℝ (fderiv ℝ F) x))) x := by
    intro r c
    have h1 := ((hF'_diff x).hasFDerivAt)
    have h2 := (ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ) (Pi.single c 1)).hasFDerivAt.comp x h1
    exact (ContinuousLinearMap.proj (R := ℝ) r).hasFDerivAt.comp x h2
  have hW : ∀ i : Fin (n + 1), ∃ Li : (Fin (n + 1) → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun y => WField F (VField n ε) y i) Li x ∧
      ∀ v, Li v =
        ((jacMat F x).updateCol i (LV (fderiv ℝ F x v))).det +
        ∑ j ∈ Finset.univ.erase i,
          (((jacMat F x).updateCol i (VField n ε (F x))).updateCol j
            (fun r => fderiv ℝ (fderiv ℝ F) x v (Pi.single j 1) r)).det := by
    intro i
    let M : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun y => (jacMat F y).updateCol i (VField n ε (F y))
    let M' : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun r c => if c = i then (ContinuousLinearMap.proj r).comp (LV.comp (fderiv ℝ F x))
        else (ContinuousLinearMap.proj (R := ℝ) r).comp
          ((ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ) (Pi.single c 1)).comp
            (fderiv ℝ (fderiv ℝ F) x))
    have hM : ∀ r c, HasFDerivAt (fun y => M y r c) (M' r c) x := by
      intro r c
      by_cases hci : c = i
      · subst hci
        simp only [M, M', Matrix.updateCol_self, ↓reduceIte]
        exact (ContinuousLinearMap.proj (R := ℝ) r).hasFDerivAt.comp x hVF
      · simp only [M, M', Matrix.updateCol_ne hci, hci, ↓reduceIte]
        exact hjac r c
    obtain ⟨Li, hLi, hLi_eq⟩ := hasFDerivAt_matrix_det M M' x hM
    refine ⟨Li, hLi, fun v => ?_⟩
    rw [hLi_eq v, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp only [M, M', ↓reduceIte, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      congr 1; ext r c; by_cases h : c = i <;> simp [h]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [M, M', hji, ↓reduceIte, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply]
  choose L hL hL_eq using hW
  refine ⟨L, hL, ?_⟩
  simp_rw [hL_eq]
  rw [Finset.sum_add_distrib]
  -- Second double sum cancels by symmetry of second derivative + column swap!
  have hsymm : ∀ i j : Fin (n + 1),
      fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) =
        fderiv ℝ (fderiv ℝ F) x (Pi.single j 1) (Pi.single i 1) := by
    intro i j
    exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)
  have hcancel : ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
      (((jacMat F x).updateCol i (VField n ε (F x))).updateCol j
        (fun r => fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) r)).det = 0 := by
    let T : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
      (((jacMat F x).updateCol i (VField n ε (F x))).updateCol j
        (fun r => fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) r)).det
    have hT_skew : ∀ i j : Fin (n + 1), i ≠ j → T j i = -T i j := by
      intro i j hij
      let A := ((jacMat F x).updateCol i (VField n ε (F x))).updateCol j
        (fun r => fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) r)
      let B := ((jacMat F x).updateCol j (VField n ε (F x))).updateCol i
        (fun r => fderiv ℝ (fderiv ℝ F) x (Pi.single j 1) (Pi.single i 1) r)
      have hBA : B = A.submatrix id (Equiv.swap i j) := by
        ext r c
        simp only [Matrix.submatrix_apply, id_eq]
        by_cases hci : c = i
        · subst hci
          simp only [A, B, Matrix.updateCol_self, Equiv.swap_apply_left]
          exact congr_fun (hsymm j c) r
        · by_cases hcj : c = j
          · subst hcj
            simp only [A, B, Matrix.updateCol_ne hij.symm, Matrix.updateCol_self,
              Equiv.swap_apply_right, Matrix.updateCol_ne hij]
          · simp only [A, B, Matrix.updateCol_ne hci, Matrix.updateCol_ne hcj,
              Equiv.swap_apply_of_ne_of_ne hci hcj]
      change B.det = -A.det
      rw [hBA, Matrix.det_permute', Equiv.Perm.sign_swap hij]
      simp
    have hdouble : (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, T i j) +
        (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, T i j) = 0 := by
      have hswap : ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, T i j =
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, T j i := by
        have h1 : ∀ f : Fin (n + 1) → Fin (n + 1) → ℝ,
            ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, f i j =
              ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if j = i then 0 else f i j := by
          intro f
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase Finset.univ (fun j => if j = i then 0 else f i j)
            (Finset.mem_univ i), if_pos rfl, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_neg (Finset.ne_of_mem_erase hj)]
        rw [h1 T, h1 (fun i j => T j i), Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · simp [h]
        · simp [h, Ne.symm h]
      conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hT_skew i j (Finset.ne_of_mem_erase hj).symm, add_neg_cancel]
    linarith
  rw [hcancel, add_zero]
  -- First sum equals (jacMat F x).det * rhoBump n ε (F x) via trace identity
  let A := jacMat F x
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun r c => LV (Pi.single c 1) r
  have hBA : ∀ i : Fin (n + 1),
      LV (fderiv ℝ F x (Pi.single i 1)) = (B * A).mulVec (Pi.single i 1) := by
    intro i
    have hvec : fderiv ℝ F x (Pi.single i 1) =
        ∑ c : Fin (n + 1), (A c i) • Pi.single c (1 : ℝ) := by
      ext r
      simp [A, jacMat, Pi.single_apply]
    rw [hvec, map_sum]
    ext r
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single,
      op_smul_eq_mul, mul_one, Matrix.col_apply, Matrix.mul_apply, B]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hBtr : B.trace = rhoBump n ε (F x) := hLV_div
  simp_rw [hBA]
  rw [sum_det_updateCol_mul A B, hBtr]

/-! ### Box Divergence Degree Theorem -/

private noncomputable def boxBdryDeg {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) : ℝ :=
  ∑ i : Fin (n + 1),
    ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        WField F (VSph n) (i.insertNth (b i) y) i) -
     (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        WField F (VSph n) (i.insertNth (a i) y) i))

private lemma box_integral_eq_WField_bdry {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hF : ContDiff ℝ 2 F) :
    ∫ x in Set.Icc a b, (jacMat F x).det * rhoBump n ε (F x) =
      ∑ i : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            WField F (VField n ε) (i.insertNth (b i) y) i) -
         (∫ y in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            WField F (VField n ε) (i.insertNth (a i) y) i)) := by
  have hpiola := fun x => piola_divergence n hε hF x
  choose L hL hLdiv using hpiola
  have hF1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hjac_cont : ∀ r c, Continuous (fun x => jacMat F x r c) := fun r c =>
    (continuous_apply r).comp (((ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ)
      (Pi.single c 1)).continuous).comp hF1)
  have hVF_cont : Continuous (fun x => VField n ε (F x)) :=
    (continuous_VField n hε).comp hF.continuous
  have hW_cont : ∀ i, Continuous (fun x => WField F (VField n ε) x i) := by
    intro i
    unfold WField
    refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => ?_)
    by_cases hci : c = i
    · subst hci
      have heq : (fun x => ((jacMat F x).updateCol c (VField n ε (F x))) r c) =
          fun x => VField n ε (F x) r := funext fun x => Matrix.updateCol_self ..
      rw [heq]
      exact (continuous_apply r).comp hVF_cont
    · have heq : (fun x => ((jacMat F x).updateCol i (VField n ε (F x))) r c) =
          fun x => jacMat F x r c := funext fun x => Matrix.updateCol_ne hci ..
      rw [heq]
      exact hjac_cont r c
  have hdet_cont : Continuous (fun x => (jacMat F x).det) :=
    Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => hjac_cont r c)
  have hrhs_cont : Continuous (fun x => (jacMat F x).det * rhoBump n ε (F x)) :=
    hdet_cont.mul ((continuous_rhoBump n ε).comp hF.continuous)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle
    (fun i x => WField F (VField n ε) x i)
    (fun i x => L x i) ∅ Set.countable_empty
    (fun i => (hW_cont i).continuousOn)
    (fun x _ i => hL x i)
    (by
      have heq : (fun x => ∑ i, L x i (Pi.single i 1)) =
          fun x => (jacMat F x).det * rhoBump n ε (F x) := funext hLdiv
      rw [heq]
      exact hrhs_cont.integrableOn_Icc)
  have heq : (fun x => ∑ i, L x i (Pi.single i 1)) =
      fun x => (jacMat F x).det * rhoBump n ε (F x) := funext hLdiv
  exact heq ▸ hdiv

private lemma box_integral_eq_boxBdryDeg {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hF : ContDiff ℝ 2 F)
    (hbdry : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        ε ^ 2 ≤ dotProduct (F (i.insertNth (b i) y)) (F (i.insertNth (b i) y)) ∧
        ε ^ 2 ≤ dotProduct (F (i.insertNth (a i) y)) (F (i.insertNth (a i) y))) :
    ∫ x in Set.Icc a b, (jacMat F x).det * rhoBump n ε (F x) = boxBdryDeg a b F := by
  rw [box_integral_eq_WField_bdry hle hε hF, boxBdryDeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    simp [WField, VField_eq_VSph hε (hbdry i y hy).1]
  · refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    simp [WField, VField_eq_VSph hε (hbdry i y hy).2]

/-! ### Regular-Value Zero-Counting Theorem on a Box -/

private lemma jacMat_det_eq_fderiv_det {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    (jacMat F x).det = (fderiv ℝ F x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin m))]
  congr 1

private lemma box_regular_zero_count {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hlt : ∀ i, a i < b i) {F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hF : ContDiff ℝ 2 F)
    (hbdry0 : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        F (i.insertNth (b i) y) ≠ 0 ∧ F (i.insertNth (a i) y) ≠ 0)
    (hreg : ∀ x ∈ Set.Icc a b, F x = 0 → (jacMat F x).det ≠ 0) :
    ∃ (Z : Finset (Fin (n + 1) → ℝ)),
      (∀ p, p ∈ Z ↔ p ∈ Set.Icc a b ∧ F p = 0) ∧
      boxBdryDeg a b F =
        (∑ p ∈ Z, if 0 < (jacMat F p).det then (1 : ℝ) else -1) * degConst n := by
  have hle : a ≤ b := fun i => (hlt i).le
  -- Every zero in Icc a b actually lies in the open box Ioo_pi
  let openBox : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun i => Set.Ioo (a i) (b i)
  have hopenBox : IsOpen openBox := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hsub_open : ∀ p ∈ Set.Icc a b, F p = 0 → p ∈ openBox := by
    intro p hp hFp i _
    have hlo : a i ≤ p i := hp.1 i
    have hhi : p i ≤ b i := hp.2 i
    refine ⟨lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_⟩
    · intro heq
      let y : Fin n → ℝ := p ∘ i.succAbove
      have hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
        ⟨fun k => hp.1 (i.succAbove k), fun k => hp.2 (i.succAbove k)⟩
      have hpin : i.insertNth (a i) y = p := by
        ext k
        rcases eq_or_ne k i with rfl | hki
        · simp [heq]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp [y]
      exact (hbdry0 i y hy).2 (by rw [hpin, hFp])
    · intro heq
      let y : Fin n → ℝ := p ∘ i.succAbove
      have hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :=
        ⟨fun k => hp.1 (i.succAbove k), fun k => hp.2 (i.succAbove k)⟩
      have hpin : i.insertNth (b i) y = p := by
        ext k
        rcases eq_or_ne k i with rfl | hki
        · simp [heq]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp [y]
      exact (hbdry0 i y hy).1 (by rw [hpin, hFp])
  -- Local diffeomorphism around every zero p ∈ Z_set
  let Zset : Set (Fin (n + 1) → ℝ) := { p ∈ Set.Icc a b | F p = 0 }
  have hZclosed : IsClosed Zset := isClosed_Icc.inter (isClosed_eq hF.continuous continuous_const)
  have hZcompact : IsCompact Zset := isCompact_Icc.of_isClosed_subset hZclosed (fun _ hx => hx.1)
  have hdet_cont : Continuous (fun x => (jacMat F x).det) := by
    have hF1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
    refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => ?_)
    exact (continuous_apply r).comp
      (((ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ) (Pi.single c 1)).continuous).comp hF1)
  have hloc : ∀ p ∈ Zset, ∃ U : Set (Fin (n + 1) → ℝ),
      IsOpen U ∧ p ∈ U ∧ U ⊆ openBox ∧ Set.InjOn F U ∧
      (0 : Fin (n + 1) → ℝ) ∈ interior (F '' U) ∧
      (∀ x ∈ U, (0 < (jacMat F p).det → 0 < (jacMat F x).det) ∧
                ((jacMat F p).det < 0 → (jacMat F x).det < 0)) := by
    intro p ⟨hpIcc, hFp⟩
    have hdet_ne : LinearMap.det (fderiv ℝ F p).toLinearMap ≠ 0 := by
      change (fderiv ℝ F p).det ≠ 0
      rw [← jacMat_det_eq_fderiv_det]; exact hreg p hpIcc hFp
    have hdet_mat : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin (n + 1)))
        (Pi.basisFun ℝ (Fin (n + 1))) (fderiv ℝ F p).toLinearMap).det := by
      rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr hdet_ne
    let eLin : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      (LinearEquiv.ofIsUnitDet hdet_mat).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt F (eLin : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) p := by
      have h1 : HasStrictFDerivAt F (fderiv ℝ F p) p :=
        (hF.contDiffAt.hasStrictFDerivAt (by norm_num))
      have heq : (eLin : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) = fderiv ℝ F p := by
        ext v; rfl
      rwa [heq]
    let φ := hstrict.toOpenPartialHomeomorph F
    let Ssign : Set (Fin (n + 1) → ℝ) :=
      if 0 < (jacMat F p).det then { x | 0 < (jacMat F x).det } else { x | (jacMat F x).det < 0 }
    have hSopen : IsOpen Ssign := by
      dsimp only [Ssign]; split_ifs
      · exact isOpen_lt continuous_const hdet_cont
      · exact isOpen_lt hdet_cont continuous_const
    have hpS : p ∈ Ssign := by
      dsimp only [Ssign]; split_ifs with hpos
      · exact hpos
      · exact lt_of_le_of_ne (not_lt.mp hpos) (hreg p hpIcc hFp)
    let U : Set (Fin (n + 1) → ℝ) := φ.source ∩ openBox ∩ Ssign
    have hUopen : IsOpen U := (φ.open_source.inter hopenBox).inter hSopen
    have hpU : p ∈ U :=
      ⟨⟨hstrict.mem_toOpenPartialHomeomorph_source, hsub_open p hpIcc hFp⟩, hpS⟩
    have hUsub : U ⊆ openBox := fun _ hx => hx.1.2
    have hUinj : Set.InjOn F U := by
      intro x hx y hy hxy
      have hx' : x ∈ φ.source := hx.1.1
      have hy' : y ∈ φ.source := hy.1.1
      have hφx : φ x = F x := hstrict.toOpenPartialHomeomorph_coe ▸ rfl
      have hφy : φ y = F y := hstrict.toOpenPartialHomeomorph_coe ▸ rfl
      exact φ.injOn hx' hy' (by rw [hφx, hφy, hxy])
    have hFU_open : IsOpen (F '' U) := by
      have hEq : F '' U = φ '' U := by
        rw [show (φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) = F from
          hstrict.toOpenPartialHomeomorph_coe]
      rw [hEq]
      exact φ.isOpen_image_iff_of_subset_source (fun _ hx => hx.1.1) |>.mpr hUopen
    have h0_mem : (0 : Fin (n + 1) → ℝ) ∈ interior (F '' U) := by
      rw [hFU_open.interior_eq]
      exact ⟨p, hpU, hFp⟩
    refine ⟨U, hUopen, hpU, hUsub, hUinj, h0_mem, fun x hx => ?_⟩
    have hxS : x ∈ Ssign := hx.2
    dsimp only [Ssign] at hxS
    constructor
    · intro hpos; rw [if_pos hpos] at hxS; exact hxS
    · intro hneg; rw [if_neg (not_lt.mpr hneg.le)] at hxS; exact hxS
  -- Zset is discrete and compact, hence finite!
  have hZfin : Zset.Finite := by
    choose Uloc hUloc_open hpUloc _ hUloc_inj _ _ using hloc
    obtain ⟨t, ht⟩ := hZcompact.elim_finite_subcover (fun p : Zset => Uloc p.1 p.2)
      (fun p => hUloc_open p.1 p.2)
      (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpUloc p hp⟩)
    refine (t.image Subtype.val).finite_toSet.subset fun q hq => ?_
    have hmem := ht hq
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨p, hpt, hqp⟩ := hmem
    have hqp_eq : q = p.1 := hUloc_inj p.1 p.2 hqp (hpUloc p.1 p.2) (by rw [hq.2, p.2.2])
    subst hqp_eq
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hpt, rfl⟩)
  let Z : Finset (Fin (n + 1) → ℝ) := hZfin.toFinset
  have hZmem : ∀ p, p ∈ Z ↔ p ∈ Set.Icc a b ∧ F p = 0 := fun p => by
    simp [Z, Zset]
  -- Choose pairwise disjoint neighborhoods U_p for p ∈ Z
  choose U0 hU0_open hpU0 hU0_sub hU0_inj hU0_zero hU0_sign using hloc
  have hdisj_exist : ∃ U : (Fin (n + 1) → ℝ) → Set (Fin (n + 1) → ℝ),
      (∀ p ∈ Z, IsOpen (U p) ∧ p ∈ U p ∧ U p ⊆ openBox ∧ Set.InjOn F (U p) ∧
        (0 : Fin (n + 1) → ℝ) ∈ interior (F '' U p) ∧
        (∀ x ∈ U p, (0 < (jacMat F p).det → 0 < (jacMat F x).det) ∧
                    ((jacMat F p).det < 0 → (jacMat F x).det < 0))) ∧
      Pairwise (fun p q : Z => Disjoint (U p.1) (U q.1)) := by
    -- Shrink each U0 p by intersecting with a small metric ball around p
    classical
    let r_sep : ℝ :=
      if h : (Z.offDiag).Nonempty then
        ((Z.offDiag.image (fun pq => dist pq.1 pq.2)).min' (h.image _)) / 3
      else 1
    have hr_sep : 0 < r_sep := by
      dsimp only [r_sep]
      split_ifs with h
      · apply div_pos _ (by norm_num)
        rw [Finset.lt_min'_iff]
        intro d hd
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hd
        exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2
      · norm_num
    let U : (Fin (n + 1) → ℝ) → Set (Fin (n + 1) → ℝ) := fun p =>
      if hp : p ∈ Zset then U0 p hp ∩ Metric.ball p r_sep else ∅
    refine ⟨U, ?_, ?_⟩
    · intro p hpZ
      have hp : p ∈ Zset := (hZmem p).mp hpZ
      have hUp_eq : U p = U0 p hp ∩ Metric.ball p r_sep := dif_pos hp
      rw [hUp_eq]
      have hopen : IsOpen (U0 p hp ∩ Metric.ball p r_sep) :=
        (hU0_open p hp).inter Metric.isOpen_ball
      have hmem : p ∈ U0 p hp ∩ Metric.ball p r_sep := ⟨hpU0 p hp, Metric.mem_ball_self hr_sep⟩
      have hsub : U0 p hp ∩ Metric.ball p r_sep ⊆ openBox :=
        Set.inter_subset_left.trans (hU0_sub p hp)
      have hinj : Set.InjOn F (U0 p hp ∩ Metric.ball p r_sep) :=
        (hU0_inj p hp).mono Set.inter_subset_left
      -- Use inverse function theorem open-map property to get 0 ∈ interior (F '' (U0 ∩ ball))
      have hzero : (0 : Fin (n + 1) → ℝ) ∈ interior (F '' (U0 p hp ∩ Metric.ball p r_sep)) := by
        have hdet_ne : LinearMap.det (fderiv ℝ F p).toLinearMap ≠ 0 := by
          change (fderiv ℝ F p).det ≠ 0
          rw [← jacMat_det_eq_fderiv_det]; exact hreg p hp.1 hp.2
        have hdet_mat : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin (n + 1)))
            (Pi.basisFun ℝ (Fin (n + 1))) (fderiv ℝ F p).toLinearMap).det := by
          rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr hdet_ne
        let eLin : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
          (LinearEquiv.ofIsUnitDet hdet_mat).toContinuousLinearEquiv
        have hstrict : HasStrictFDerivAt F
            (eLin : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) p := by
          have h1 : HasStrictFDerivAt F (fderiv ℝ F p) p :=
            hF.contDiffAt.hasStrictFDerivAt (by norm_num)
          have heq : (eLin : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) = fderiv ℝ F p := by
            ext v; rfl
          rwa [heq]
        let φ := hstrict.toOpenPartialHomeomorph F
        let V := φ.source ∩ (U0 p hp ∩ Metric.ball p r_sep)
        have hVopen : IsOpen V := φ.open_source.inter hopen
        have hFVopen : IsOpen (F '' V) := by
          have hEq : F '' V = φ '' V := by
            rw [show (φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) = F from
              hstrict.toOpenPartialHomeomorph_coe]
          rw [hEq]
          exact (φ.isOpen_image_iff_of_subset_source Set.inter_subset_left).mpr hVopen
        have h0FV : (0 : Fin (n + 1) → ℝ) ∈ F '' V :=
          ⟨p, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hmem⟩, hp.2⟩
        exact interior_mono (Set.image_mono Set.inter_subset_right)
          (hFVopen.interior_eq ▸ h0FV)
      exact ⟨hopen, hmem, hsub, hinj, hzero, fun x hx => hU0_sign p hp x hx.1⟩
    · intro ⟨p, hpZ⟩ ⟨q, hqZ⟩ hpq
      have hne : p ≠ q := fun h => hpq (Subtype.ext h)
      have hp : p ∈ Zset := (hZmem p).mp hpZ
      have hq : q ∈ Zset := (hZmem q).mp hqZ
      rw [Set.disjoint_left]
      intro x hxp hxq
      simp only [U, dif_pos hp, dif_pos hq, Set.mem_inter_iff, Metric.mem_ball] at hxp hxq
      have hmem_od : (p, q) ∈ Z.offDiag := Finset.mem_offDiag.mpr ⟨hpZ, hqZ, hne⟩
      have hne_od : Z.offDiag.Nonempty := ⟨(p, q), hmem_od⟩
      have hle_min : (Z.offDiag.image (fun pq => dist pq.1 pq.2)).min' (hne_od.image _) ≤
          dist p q := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(p, q), hmem_od, rfl⟩)
      have h3r : 3 * r_sep ≤ dist p q := by
        dsimp only [r_sep]
        rw [dif_pos hne_od]
        linarith
      have htri : dist p q ≤ dist p x + dist x q := dist_triangle p x q
      rw [dist_comm p x] at htri
      linarith [hxp.2, hxq.2]
  obtain ⟨U, hU, hUdisj⟩ := hdisj_exist
  -- Pick ε > 0 small enough that:
  -- (1) F '' U p contains { z | dot z z < ε^2 } for all p ∈ Z,
  -- (2) dot (F x) (F x) ≥ ε^2 for all x ∈ Icc a b \ ⋃ p ∈ Z, U p (which includes the boundary!).
  let K : Set (Fin (n + 1) → ℝ) := Set.Icc a b \ ⋃ p ∈ Z, U p
  have hKcompact : IsCompact K :=
    isCompact_Icc.diff (isOpen_biUnion fun p hp => (hU p hp).1)
  have hKpos : ∃ δ1 : ℝ, 0 < δ1 ∧ ∀ x ∈ K, δ1 ^ 2 ≤ dotProduct (F x) (F x) := by
    by_cases hKne : K.Nonempty
    · have hdot_cont : Continuous (fun x => dotProduct (F x) (F x)) :=
        continuous_finset_sum _ fun i _ =>
          ((continuous_apply i).comp hF.continuous).mul ((continuous_apply i).comp hF.continuous)
      obtain ⟨x0, hx0K, hx0min⟩ := hKcompact.exists_isMinOn hKne hdot_cont.continuousOn
      have hFx0 : F x0 ≠ 0 := by
        intro h0
        have hx0Z : x0 ∈ Z := (hZmem x0).mpr ⟨hx0K.1, h0⟩
        exact hx0K.2 (Set.mem_biUnion hx0Z (hU x0 hx0Z).2.1)
      have hpos : 0 < dotProduct (F x0) (F x0) := by
        have hne : ∃ i, F x0 i ≠ 0 := by
          by_contra h; exact hFx0 (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
        obtain ⟨i, hi⟩ := hne
        exact lt_of_lt_of_le (mul_self_pos.mpr hi)
          (Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
      refine ⟨Real.sqrt (dotProduct (F x0) (F x0)), Real.sqrt_pos.mpr hpos, fun x hx => ?_⟩
      rw [Real.sq_sqrt hpos.le]
      exact hx0min hx
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hKne⟩
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hKpos
  have hball_exist : ∃ δ2 : ℝ, 0 < δ2 ∧
      ∀ p ∈ Z, ∀ z : Fin (n + 1) → ℝ, dotProduct z z < δ2 ^ 2 → z ∈ F '' U p := by
    have h1 : ∀ p ∈ Z, ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Fin (n + 1) → ℝ) r ⊆ F '' U p := by
      intro p hp
      have hnhds : F '' U p ∈ nhds (0 : Fin (n + 1) → ℝ) :=
        mem_interior_iff_mem_nhds.mp (hU p hp).2.2.2.2.1
      exact Metric.mem_nhds_iff.mp hnhds
    choose r hr_pos hr_sub using h1
    by_cases hZne : Z.Nonempty
    · let rmin := (Z.attach.image fun p => r p.1 p.2).min' (by
        obtain ⟨p, hp⟩ := hZne; exact ⟨r p hp, Finset.mem_image.mpr ⟨⟨p, hp⟩, by simp, rfl⟩⟩)
      have hrmin : 0 < rmin := by
        rw [Finset.lt_min'_iff]
        intro d hd
        obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hd
        exact hr_pos p hp
      refine ⟨rmin, hrmin, fun p hp z hz => ?_⟩
      apply hr_sub p hp
      rw [Metric.mem_ball, dist_zero_right]
      have hle_r : rmin ≤ r p hp :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(⟨p, hp⟩ : { x // x ∈ Z }), by simp, rfl⟩)
      have hnorm_lt : ‖z‖ < rmin := by
        rw [pi_norm_lt_iff hrmin]
        intro i
        have hi : z i ^ 2 ≤ dotProduct z z := by
          change z i ^ 2 ≤ ∑ j : Fin (n + 1), z j * z j
          rw [sq]
          exact Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
        have hsq : z i ^ 2 < rmin ^ 2 := lt_of_le_of_lt hi hz
        have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrmin.le] at this
      exact lt_of_lt_of_le hnorm_lt hle_r
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hZne⟩
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hball_exist
  let ε : ℝ := min δ1 δ2
  have hε : 0 < ε := lt_min hδ1_pos hδ2_pos
  have hbdry_eps : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        ε ^ 2 ≤ dotProduct (F (i.insertNth (b i) y)) (F (i.insertNth (b i) y)) ∧
        ε ^ 2 ≤ dotProduct (F (i.insertNth (a i) y)) (F (i.insertNth (a i) y)) := by
    intro i y hy
    have hmem_K : ∀ c ∈ ({b i, a i} : Set ℝ), i.insertNth c y ∈ K := by
      intro c hc
      have hIcc : i.insertNth c y ∈ Set.Icc a b := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · rcases eq_or_ne k i with hki | hki
          · subst hki
            simp only [Fin.insertNth_apply_same]
            rcases hc with rfl | rfl <;> [exact hle k; exact le_refl _]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
            simpa using hy.1 j
        · rcases eq_or_ne k i with hki | hki
          · subst hki
            simp only [Fin.insertNth_apply_same]
            rcases hc with rfl | rfl <;> [exact le_refl _; exact hle k]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
            simpa using hy.2 j
      refine ⟨hIcc, fun hUmem => ?_⟩
      obtain ⟨p, hpZ, hxp⟩ := Set.mem_iUnion₂.mp hUmem
      have hopen_mem := (hU p hpZ).2.2.1 hxp i (Set.mem_univ i)
      rcases hc with rfl | rfl
      · simp at hopen_mem
      · simp at hopen_mem
    have hε1 : ε ^ 2 ≤ δ1 ^ 2 := pow_le_pow_left₀ hε.le (min_le_left _ _) 2
    exact ⟨le_trans hε1 (hδ1 _ (hmem_K (b i) (by simp))),
           le_trans hε1 (hδ1 _ (hmem_K (a i) (by simp)))⟩
  refine ⟨Z, hZmem, ?_⟩
  rw [← box_integral_eq_boxBdryDeg hle hε hF hbdry_eps]
  -- Split Icc a b into K and disjoint open neighborhoods U p (p ∈ Z)
  have hUsub_Icc : ∀ p ∈ Z, U p ⊆ Set.Icc a b := fun p hp x hx =>
    ⟨fun i => ((hU p hp).2.2.1 hx i (Set.mem_univ i)).1.le,
     fun i => ((hU p hp).2.2.1 hx i (Set.mem_univ i)).2.le⟩
  have hIcc_eq : Set.Icc a b = K ∪ ⋃ p ∈ Z, U p := by
    ext x
    simp only [K, Set.mem_union, Set.mem_diff]
    constructor
    · intro hx; by_cases hu : x ∈ ⋃ p ∈ Z, U p <;> [exact Or.inr hu; exact Or.inl ⟨hx, hu⟩]
    · rintro (⟨hx, _⟩ | hu)
      · exact hx
      · obtain ⟨p, hpZ, hxp⟩ := Set.mem_iUnion₂.mp hu
        exact hUsub_Icc p hpZ hxp
  have hF_int : IntegrableOn (fun x => (jacMat F x).det * rhoBump n ε (F x)) (Set.Icc a b) :=
    (hdet_cont.mul ((continuous_rhoBump n ε).comp hF.continuous)).integrableOn_Icc
  have hK_zero : ∫ x in K, (jacMat F x).det * rhoBump n ε (F x) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hge : ε ^ 2 ≤ dotProduct (F x) (F x) :=
      le_trans (pow_le_pow_left₀ hε.le (min_le_left _ _) 2) (hδ1 x hx)
    rw [rhoBump_eq_zero_of_ge n hge, mul_zero]
  have hKdisj : Disjoint K (⋃ p ∈ Z, U p) := disjoint_sdiff_self_left
  rw [hIcc_eq, setIntegral_union hKdisj
      (MeasurableSet.biUnion Z.countable_toSet fun p hp => (hU p hp).1.measurableSet)
      (hF_int.mono_set (by rw [hIcc_eq]; exact Set.subset_union_left))
      (hF_int.mono_set (by rw [hIcc_eq]; exact Set.subset_union_right)),
    hK_zero, zero_add]
  rw [integral_biUnion_finset Z (fun p hp => (hU p hp).1.measurableSet)
      (fun p hp q hq hpq =>
        hUdisj (show (⟨p, hp⟩ : Z) ≠ ⟨q, hq⟩ from fun h => hpq (congr_arg Subtype.val h)))
      (fun p hp => hF_int.mono_set (hUsub_Icc p hp)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hpZ => ?_
  have hp : p ∈ Zset := (hZmem p).mp hpZ
  have hUmeas : MeasurableSet (U p) := (hU p hpZ).1.measurableSet
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hchvar := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hUmeas
    (fun x _ => (hF1 x).hasFDerivAt.hasFDerivWithinAt) (hU p hpZ).2.2.2.1 (rhoBump n ε)
  have himg_eq : ∫ z in F '' U p, rhoBump n ε z = degConst n := by
    rw [← integral_rhoBump n hε]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    refine rhoBump_eq_zero_of_ge n ?_
    by_contra hlt'
    have hlt2 : dotProduct z z < δ2 ^ 2 :=
      lt_of_lt_of_le (not_le.mp hlt') (pow_le_pow_left₀ hε.le (min_le_right _ _) 2)
    exact hz (hδ2 p hpZ z hlt2)
  rw [himg_eq] at hchvar
  split_ifs with hpos
  · rw [one_mul, hchvar]
    refine setIntegral_congr_fun hUmeas fun x hx => ?_
    have hxpos : 0 < (jacMat F x).det := ((hU p hpZ).2.2.2.2.2 x hx).1 hpos
    rw [smul_eq_mul, ← jacMat_det_eq_fderiv_det, abs_of_pos hxpos]
  · have hneg : (jacMat F p).det < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hreg p hp.1 hp.2)
    rw [neg_one_mul, hchvar, ← integral_neg]
    refine setIntegral_congr_fun hUmeas fun x hx => ?_
    have hxneg : (jacMat F x).det < 0 := ((hU p hpZ).2.2.2.2.2 x hx).2 hneg
    rw [smul_eq_mul, ← jacMat_det_eq_fderiv_det, abs_of_neg hxneg, neg_mul, neg_neg]


/-! ### Smooth approximation on compact subsets of ℝ^m via Stone-Weierstrass -/

private def smoothSubalgebra (m : ℕ) : Subalgebra ℝ C(Fin m → ℝ, ℝ) where
  carrier := { f | ContDiff ℝ ⊤ (f : (Fin m → ℝ) → ℝ) }
  mul_mem' := fun {a b} ha hb => by
    change ContDiff ℝ ⊤ (fun x => a x * b x)
    exact ContDiff.mul ha hb
  one_mem' := by change ContDiff ℝ ⊤ (fun _ => (1 : ℝ)); exact contDiff_const
  add_mem' := fun {a b} ha hb => by
    change ContDiff ℝ ⊤ (fun x => a x + b x)
    exact ContDiff.add ha hb
  zero_mem' := by change ContDiff ℝ ⊤ (fun _ => (0 : ℝ)); exact contDiff_const
  algebraMap_mem' := fun r => by change ContDiff ℝ ⊤ (fun _ => r); exact contDiff_const

private lemma smoothSubalgebra_separates (m : ℕ) : (smoothSubalgebra m).SeparatesPoints := by
  intro x y hxy
  have hi : ∃ i : Fin m, x i ≠ y i := by
    by_contra h
    exact hxy (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hi
  let fi : C(Fin m → ℝ, ℝ) := ⟨fun z => z i, continuous_apply i⟩
  have hfi : fi ∈ smoothSubalgebra m := by
    change ContDiff ℝ ⊤ (fun z : Fin m → ℝ => z i)
    exact contDiff_apply ℝ ℝ i
  exact ⟨fi, ⟨fi, hfi, rfl⟩, hi⟩

private lemma smooth_approx_compact {m : ℕ} {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    {g : (Fin m → ℝ) → ℝ} (hg : ContinuousOn g K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : (Fin m → ℝ) → ℝ, ContDiff ℝ ⊤ f ∧ ∀ x ∈ K, |f x - g x| < δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let res : C(Fin m → ℝ, ℝ) →ₐ[ℝ] C(K, ℝ) :=
    (ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩).toAlgHom
  let AK : Subalgebra ℝ C(K, ℝ) := Subalgebra.map res (smoothSubalgebra m)
  have hsep : AK.SeparatesPoints := by
    intro x y hxy
    obtain ⟨_, ⟨f, hf, rfl⟩, hne⟩ := smoothSubalgebra_separates m (Subtype.coe_ne_coe.mpr hxy)
    exact ⟨res f, ⟨res f, Subalgebra.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩, hne⟩
  have hgK : Continuous (fun x : K => g x.1) := continuousOn_iff_continuous_restrict.mp hg
  obtain ⟨⟨fK, hfK⟩, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints AK hsep
      (fun x : K => g x.1) hgK δ hδ
  obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.mp hfK
  refine ⟨f, hf, fun x hx => ?_⟩
  have h := hnear ⟨x, hx⟩
  simpa [Real.norm_eq_abs, res] using h

private lemma smooth_approx_compact_vec {m k : ℕ} {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    {g : (Fin m → ℝ) → (Fin k → ℝ)} (hg : ContinuousOn g K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : (Fin m → ℝ) → (Fin k → ℝ), ContDiff ℝ ⊤ f ∧
      ∀ x ∈ K, ∀ j : Fin k, |f x j - g x j| < δ := by
  have hcomp : ∀ j : Fin k, ∃ fj : (Fin m → ℝ) → ℝ, ContDiff ℝ ⊤ fj ∧
      ∀ x ∈ K, |fj x - g x j| < δ := fun j =>
    smooth_approx_compact hK ((continuous_apply j).comp_continuousOn hg) hδ
  choose fj hfj hnear using hcomp
  refine ⟨fun x j => fj j x, contDiff_pi.mpr hfj, fun x hx j => hnear j x hx⟩

/-! ### Lifting a continuous rank-1 orthogonal projection over any compact convex set -/

private lemma dot_self_pos' {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < dotProduct v v := by
  have hne : ∃ i, v i ≠ 0 := by
    by_contra h; exact hv (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hne
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))

private lemma exists_unit_vec_of_proj1 {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsSubspaceProj n 1 P) :
    ∃ u : Fin n → ℝ, dotProduct u u = 1 ∧ P.mulVec u = u := by
  obtain ⟨_, hIdem, hRank⟩ := hP
  have hne : LinearMap.range P.mulVecLin ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hRank; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hPv : P.mulVec v = v := by
    obtain ⟨x, rfl⟩ := hv_mem
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hIdem]
  have hdv : 0 < dotProduct v v := dot_self_pos' hv0
  let s : ℝ := (Real.sqrt (dotProduct v v))⁻¹
  refine ⟨s • v, ?_, ?_⟩
  · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show s * (s * dotProduct v v) = (s * s) * dotProduct v v by ring]
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt hdv.le, inv_mul_cancel₀ hdv.ne']
  · rw [Matrix.mulVec_smul, hPv]

private lemma proj_step_pos {P Q : Matrix (Fin 9) (Fin 9) ℝ} {v : Fin 9 → ℝ}
    (hv : dotProduct v v = 1) (hPv : P.mulVec v = v)
    (hdiff : ∀ i j : Fin 9, |Q i j - P i j| < 1 / 324) :
    0 < dotProduct (Q.mulVec v) (Q.mulVec v) := by
  have hv_le : ∀ j : Fin 9, |v j| ≤ 1 := by
    intro j
    have h1 : v j ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ j)
      change v j * v j ≤ dotProduct v v at this
      nlinarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  let d : Fin 9 → ℝ := (Q - P).mulVec v
  have hd_le : ∀ i : Fin 9, |d i| ≤ 1 / 36 := by
    intro i
    change |∑ j : Fin 9, (Q i j - P i j) * v j| ≤ 1 / 36
    calc |∑ j : Fin 9, (Q i j - P i j) * v j|
        ≤ ∑ j : Fin 9, |(Q i j - P i j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 9, (1 / 324 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          calc |Q i j - P i j| * |v j| ≤ (1 / 324) * 1 :=
                mul_le_mul (hdiff i j).le (hv_le j) (abs_nonneg _) (by norm_num)
            _ = 1 / 324 := mul_one _
      _ = 1 / 36 := by norm_num
  have hQv : Q.mulVec v = v + d := by
    dsimp only [d]; rw [Matrix.sub_mulVec, hPv]; abel
  have hvd : |dotProduct v d| ≤ 1 / 4 := by
    change |∑ i : Fin 9, v i * d i| ≤ 1 / 4
    calc |∑ i : Fin 9, v i * d i|
        ≤ ∑ i : Fin 9, |v i * d i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 9, (1 / 36 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          calc |v i| * |d i| ≤ 1 * (1 / 36) :=
                mul_le_mul (hv_le i) (hd_le i) (abs_nonneg _) (by norm_num)
            _ = 1 / 36 := one_mul _
      _ = 1 / 4 := by norm_num
  have hdd : 0 ≤ dotProduct d d := Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)
  have hexp : dotProduct (Q.mulVec v) (Q.mulVec v) =
      dotProduct v v + 2 * dotProduct v d + dotProduct d d := by
    rw [hQv, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm d v]
    ring
  rw [hexp, hv]
  linarith [(abs_le.mp hvd).1]

private theorem lift_rank1_proj_convex {m : ℕ} {K : Set (Fin m → ℝ)}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) {x0 : Fin m → ℝ} (hx0 : x0 ∈ K)
    {P : (Fin m → ℝ) → Matrix (Fin 9) (Fin 9) ℝ} (hPcont : ContinuousOn P K)
    (hP : ∀ x ∈ K, IsSubspaceProj 9 1 (P x)) :
    ∃ w : (Fin m → ℝ) → (Fin 9 → ℝ),
      ContinuousOn w K ∧
      ∀ x ∈ K, dotProduct (w x) (w x) = 1 ∧ (P x).mulVec (w x) = w x := by
  let P' : (Fin m → ℝ) → (Fin 9 → Fin 9 → ℝ) := fun x i j => P x i j
  have hunif : UniformContinuousOn P' K := hKcomp.uniformContinuousOn_of_continuous hPcont
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (1 / 324) (by norm_num)
  obtain ⟨R, hR_sub⟩ := hKcomp.isBounded.subset_ball x0
  let R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let N : ℕ := Nat.ceil (R' / δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_dist : ∀ x ∈ K, dist x x0 / (N : ℝ) < δ := by
    intro x hx
    have hltR : dist x x0 < R' := lt_of_lt_of_le (Metric.mem_ball.mp (hR_sub hx)) (le_max_left _ _)
    have hceil : R' / δ < (N : ℝ) := by
      have := Nat.le_ceil (R' / δ)
      dsimp only [N]; push_cast; linarith
    rw [div_lt_iff₀ hN_real]
    have h1 : R' < δ * (N : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hceil
      linarith
    linarith
  let pt : ℕ → (Fin m → ℝ) → (Fin m → ℝ) := fun k x =>
    (1 - (k : ℝ) / (N : ℝ)) • x0 + ((k : ℝ) / (N : ℝ)) • x
  have hpt_mem : ∀ k ≤ N, ∀ x ∈ K, pt k x ∈ K := by
    intro k hk x hx
    have ht0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_real.le
    have ht1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real).mpr (Nat.cast_le.mpr hk)
    exact hKconv hx0 hx (by linarith) ht0 (by ring)
  have hpt_cont : ∀ k : ℕ, Continuous (pt k) := fun k =>
    continuous_const.add (continuous_id.const_smul ((k : ℝ) / (N : ℝ)))
  have hpt_step : ∀ k : ℕ, ∀ x ∈ K, dist (pt k x) (pt (k + 1) x) < δ := by
    intro k x hx
    have hsub : pt k x - pt (k + 1) x = (1 / (N : ℝ)) • (x0 - x) := by
      ext i
      simp only [pt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
      dist_comm, one_div, inv_mul_eq_div]
    exact hstep_dist x hx
  obtain ⟨u0, hu0_dot, hu0_P⟩ := exists_unit_vec_of_proj1 (hP x0 hx0)
  let normV : (Fin 9 → ℝ) → (Fin 9 → ℝ) := fun v => (Real.sqrt (dotProduct v v))⁻¹ • v
  let wStep : ℕ → (Fin m → ℝ) → (Fin 9 → ℝ) := Nat.rec (fun _ => u0)
    (fun k prev x => normV ((P (pt (k + 1) x)).mulVec (prev x)))
  have hind : ∀ k ≤ N, ContinuousOn (wStep k) K ∧
      ∀ x ∈ K, dotProduct (wStep k x) (wStep k x) = 1 ∧
        (P (pt k x)).mulVec (wStep k x) = wStep k x := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨continuousOn_const, fun x _ => ⟨hu0_dot, ?_⟩⟩
      have h0 : pt 0 x = x0 := by simp [pt]
      simpa [wStep, h0] using hu0_P
    | succ k ih =>
      obtain ⟨hcont_k, hprop_k⟩ := ih (Nat.le_of_succ_le hk)
      have hpos_v : ∀ x ∈ K,
          0 < dotProduct ((P (pt (k + 1) x)).mulVec (wStep k x))
            ((P (pt (k + 1) x)).mulVec (wStep k x)) := by
        intro x hx
        have hmem1 := hpt_mem k (Nat.le_of_succ_le hk) x hx
        have hmem2 := hpt_mem (k + 1) hk x hx
        have hd := hδ_unif _ hmem1 _ hmem2 (hpt_step k x hx)
        have hdiff : ∀ i j : Fin 9, |P (pt (k + 1) x) i j - P (pt k x) i j| < 1 / 324 := by
          intro i j
          have h1 : dist (P' (pt k x) i) (P' (pt (k + 1) x) i) < 1 / 324 :=
            lt_of_le_of_lt (dist_le_pi_dist (P' (pt k x)) (P' (pt (k + 1) x)) i) hd
          have h2 : dist (P' (pt k x) i j) (P' (pt (k + 1) x) i j) < 1 / 324 :=
            lt_of_le_of_lt (dist_le_pi_dist (P' (pt k x) i) (P' (pt (k + 1) x) i) j) h1
          rw [Real.dist_eq, abs_sub_comm] at h2
          exact h2
        exact proj_step_pos (hprop_k x hx).1 (hprop_k x hx).2 hdiff
      have hmv_cont : ContinuousOn (fun x => (P (pt (k + 1) x)).mulVec (wStep k x)) K := by
        have hP_comp : ContinuousOn (fun x => P (pt (k + 1) x)) K :=
          hPcont.comp (hpt_cont (k + 1)).continuousOn (fun x hx => hpt_mem (k + 1) hk x hx)
        refine continuousOn_pi.mpr fun i => ?_
        change ContinuousOn (fun x => ∑ j : Fin 9, P (pt (k + 1) x) i j * wStep k x j) K
        exact continuousOn_finsetSum _ fun j _ =>
          ((continuous_apply j).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hP_comp)).mul
            ((continuous_apply j).comp_continuousOn hcont_k)
      have hdot_cont : ContinuousOn
          (fun x => dotProduct ((P (pt (k + 1) x)).mulVec (wStep k x))
            ((P (pt (k + 1) x)).mulVec (wStep k x))) K :=
        continuousOn_finsetSum _ fun i _ =>
          ((continuous_apply i).comp_continuousOn hmv_cont).mul
            ((continuous_apply i).comp_continuousOn hmv_cont)
      have hsqrt_cont : ContinuousOn
          (fun x => (Real.sqrt (dotProduct ((P (pt (k + 1) x)).mulVec (wStep k x))
            ((P (pt (k + 1) x)).mulVec (wStep k x))))⁻¹) K :=
        (Real.continuous_sqrt.comp_continuousOn hdot_cont).inv₀
          (fun x hx => Real.sqrt_ne_zero'.mpr (hpos_v x hx))
      refine ⟨hsqrt_cont.smul hmv_cont, fun x hx => ?_⟩
      set v := (P (pt (k + 1) x)).mulVec (wStep k x)
      have hv_pos : 0 < dotProduct v v := hpos_v x hx
      refine ⟨?_, ?_⟩
      · change dotProduct (normV v) (normV v) = 1
        simp only [normV, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [show (Real.sqrt (dotProduct v v))⁻¹ *
              ((Real.sqrt (dotProduct v v))⁻¹ * dotProduct v v) =
            ((Real.sqrt (dotProduct v v))⁻¹ * (Real.sqrt (dotProduct v v))⁻¹) *
              dotProduct v v by ring,
          ← mul_inv, Real.mul_self_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
      · change (P (pt (k + 1) x)).mulVec (normV v) = normV v
        simp only [normV, Matrix.mulVec_smul]
        congr 1
        have hIdem := (hP (pt (k + 1) x) (hpt_mem (k + 1) hk x hx)).2.1
        dsimp only [v]
        rw [Matrix.mulVec_mulVec, hIdem]
  obtain ⟨hcont_N, hprop_N⟩ := hind N (le_refl N)
  refine ⟨wStep N, hcont_N, fun x hx => ?_⟩
  have hptN : pt N x = x := by
    simp [pt, div_self hN_real.ne']
  simpa [hptN] using hprop_N x hx


/-! ### Box Homotopy Identity and Even Tangent Field Obstruction on S^7 -/

private def faceHomotopy {n : ℕ}
    (H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ))
    (i : Fin (n + 1)) (c : ℝ) (z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  H (Function.update z i c) (z i)

private lemma hasFDerivAt_update_const {m : ℕ} (i : Fin m) (c : ℝ) (z : Fin m → ℝ) :
    HasFDerivAt (fun x : Fin m → ℝ => Function.update x i c)
      (ContinuousLinearMap.pi fun k =>
        if k = i then (0 : (Fin m → ℝ) →L[ℝ] ℝ) else ContinuousLinearMap.proj (R := ℝ) k) z := by
  rw [hasFDerivAt_pi]
  intro k
  by_cases hki : k = i
  · subst hki
    have hfun : (fun x : Fin m → ℝ => Function.update x k c k) = fun _ => c :=
      funext fun x => Function.update_self k c x
    rw [hfun, if_pos rfl]
    exact hasFDerivAt_const c z
  · have hfun : (fun x : Fin m → ℝ => Function.update x i c k) = fun x => x k :=
      funext fun x => Function.update_of_ne hki c x
    rw [hfun, if_neg hki]
    exact hasFDerivAt_apply k z

private lemma contDiff_faceHomotopy {n : ℕ} {k : WithTop ℕ∞}
    {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : ContDiff ℝ k (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2))
    (i : Fin (n + 1)) (c : ℝ) :
    ContDiff ℝ k (faceHomotopy H i c) := by
  have hupd : ContDiff ℝ k (fun z : Fin (n + 1) → ℝ => Function.update z i c) := by
    rw [contDiff_pi]
    intro r
    by_cases hri : r = i
    · subst hri
      have : (fun z : Fin (n + 1) → ℝ => Function.update z r c r) = fun _ => c :=
        funext fun z => Function.update_self r c z
      rw [this]; exact contDiff_const
    · have : (fun z : Fin (n + 1) → ℝ => Function.update z i c r) = fun z => z r :=
        funext fun z => Function.update_of_ne hri c z
      rw [this]; exact contDiff_apply ℝ ℝ r
  exact hH.comp (hupd.prodMk (contDiff_apply ℝ ℝ i))

private lemma fderiv_faceHomotopy_single {n : ℕ}
    {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : Differentiable ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2))
    (i : Fin (n + 1)) (c : ℝ) (z : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    fderiv ℝ (faceHomotopy H i c) z (Pi.single k 1) =
      if k = i then
        fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2) (Function.update z i c, z i) (0, 1)
      else
        fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2)
          (Function.update z i c, z i) (Pi.single k 1, 0) := by
  let L1 : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun r =>
      if r = i then (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) else ContinuousLinearMap.proj (R := ℝ) r
  have hpair : HasFDerivAt (fun x : Fin (n + 1) → ℝ => (Function.update x i c, x i))
      (L1.prod (ContinuousLinearMap.proj (R := ℝ) i)) z :=
    (hasFDerivAt_update_const i c z).prodMk (hasFDerivAt_apply i z)
  have hcomp : HasFDerivAt (faceHomotopy H i c)
      ((fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2) (Function.update z i c, z i)).comp
        (L1.prod (ContinuousLinearMap.proj (R := ℝ) i))) z := by
    change HasFDerivAt ((fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2) ∘
      (fun x : Fin (n + 1) → ℝ => (Function.update x i c, x i))) _ z
    exact (hH (Function.update z i c, z i)).hasFDerivAt.comp z hpair
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl]
    congr 1
    refine Prod.ext ?_ (by simp)
    ext r
    by_cases hrk : r = k <;> simp [L1, hrk]
  · rw [if_neg hki]
    congr 1
    refine Prod.ext ?_ (by simp [Ne.symm hki])
    ext r
    by_cases hri : r = i
    · subst hri; simp [L1, Ne.symm hki]
    · simp [L1, hri]

private lemma fderiv_slice_eq_prod {n : ℕ}
    {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : Differentiable ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2))
    (x : Fin (n + 1) → ℝ) (s : ℝ) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun y => H y s) x v =
      fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2) (x, s) (v, 0) := by
  have hpair : HasFDerivAt (fun y : Fin (n + 1) → ℝ => (y, s))
      ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod (0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
  have hcomp : HasFDerivAt (fun y => H y s)
      ((fderiv ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2) (x, s)).comp
        ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod 0)) x := by
    change HasFDerivAt ((fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2) ∘
      (fun y : Fin (n + 1) → ℝ => (y, s))) _ x
    exact (hH (x, s)).hasFDerivAt.comp x hpair
  rw [hcomp.fderiv]
  simp

private lemma WField_faceHomotopy_same {n : ℕ}
    {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : Differentiable ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2))
    (i : Fin (n + 1)) (c s : ℝ) (y : Fin n → ℝ) :
    WField (faceHomotopy H i c) (VSph n) (i.insertNth s y) i =
      WField (fun x => H x s) (VSph n) (i.insertNth c y) i := by
  unfold WField
  congr 1
  ext r k
  have hupd : Function.update (i.insertNth (α := fun _ => ℝ) s y) i c =
      i.insertNth (α := fun _ => ℝ) c y := by
    ext q
    by_cases hqi : q = i
    · subst hqi; simp
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hqi
      simp [Function.update_of_ne hqi]
  have hzi : (i.insertNth (α := fun _ => ℝ) s y) i = s :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) i s y
  by_cases hki : k = i
  · subst hki
    simp [Matrix.updateCol_self, faceHomotopy, hupd, hzi]
  · simp only [Matrix.updateCol_ne hki, jacMat]
    rw [fderiv_faceHomotopy_single hH i c (i.insertNth s y) k, if_neg hki, hupd, hzi,
      fderiv_slice_eq_prod hH]

private lemma swap_succAbove_ne {n : ℕ} {i j : Fin (n + 1)} (k : Fin n) :
    Equiv.swap i j (i.succAbove k) ≠ j := by
  intro h
  have h1 := congrArg (Equiv.swap i j) h
  rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
  exact Fin.succAbove_ne i k h1

private lemma swap_succAbove_ne' {n : ℕ} {i j : Fin (n + 1)} (k : Fin n) :
    Equiv.swap i j (j.succAbove k) ≠ i := by
  intro h
  have h1 := congrArg (Equiv.swap i j) h
  rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
  exact Fin.succAbove_ne j k h1

private noncomputable def ridgeEquiv {n : ℕ} {i j : Fin (n + 1)} (_hij : i ≠ j) :
    Fin n ≃ Fin n where
  toFun k := (Fin.exists_succAbove_eq (swap_succAbove_ne (i := i) (j := j) k)).choose
  invFun k := (Fin.exists_succAbove_eq (swap_succAbove_ne' (i := i) (j := j) k)).choose
  left_inv k := by
    apply Fin.succAbove_right_injective (p := i)
    have h1 := (Fin.exists_succAbove_eq (swap_succAbove_ne (i := i) (j := j) k)).choose_spec
    have h2 := (Fin.exists_succAbove_eq
      (swap_succAbove_ne' (i := i) (j := j)
        (Fin.exists_succAbove_eq (swap_succAbove_ne (i := i) (j := j) k)).choose)).choose_spec
    dsimp only at h2 ⊢
    rw [h2, h1, Equiv.swap_apply_self]
  right_inv k := by
    apply Fin.succAbove_right_injective (p := j)
    have h1 := (Fin.exists_succAbove_eq (swap_succAbove_ne' (i := i) (j := j) k)).choose_spec
    have h2 := (Fin.exists_succAbove_eq
      (swap_succAbove_ne (i := i) (j := j)
        (Fin.exists_succAbove_eq (swap_succAbove_ne' (i := i) (j := j) k)).choose)).choose_spec
    dsimp only at h2 ⊢
    rw [h2, h1, Equiv.swap_apply_self]

private lemma succAbove_ridgeEquiv {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) (k : Fin n) :
    j.succAbove (ridgeEquiv hij k) = Equiv.swap i j (i.succAbove k) :=
  (Fin.exists_succAbove_eq (swap_succAbove_ne (i := i) (j := j) k)).choose_spec

private lemma WField_faceHomotopy_swap {n : ℕ}
    {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : Differentiable ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2))
    {i j : Fin (n + 1)} (hij : i ≠ j) (ci cj : ℝ) (y : Fin n → ℝ) :
    WField (faceHomotopy H j cj) (VSph n) (i.insertNth ci (y ∘ ridgeEquiv hij)) i =
      - WField (faceHomotopy H i ci) (VSph n) (j.insertNth cj y) j := by
  let z : Fin (n + 1) → ℝ := j.insertNth cj y
  let z' : Fin (n + 1) → ℝ := i.insertNth ci (y ∘ ridgeEquiv hij)
  have hzi_eq : z' j = z i := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (show j ≠ i from hij.symm)
    have h1 : z' (i.succAbove k) = y (ridgeEquiv hij k) :=
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i ci (y ∘ ridgeEquiv hij) k
    rw [hk] at h1
    have h2 : j.succAbove (ridgeEquiv hij k) = i := by
      rw [succAbove_ridgeEquiv hij k, hk, Equiv.swap_apply_right]
    have h3 : z (j.succAbove (ridgeEquiv hij k)) = y (ridgeEquiv hij k) :=
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j cj y (ridgeEquiv hij k)
    rw [h2] at h3
    rw [h1, h3]
  have hupd_eq : Function.update z' j cj = Function.update z i ci := by
    ext q
    by_cases hqi : q = i
    · subst hqi
      rw [Function.update_of_ne hij cj z', Function.update_self]
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) q ci (y ∘ ridgeEquiv hij)
    · by_cases hqj : q = j
      · subst hqj
        rw [Function.update_self, Function.update_of_ne hij.symm ci z]
        exact (Fin.insertNth_apply_same (α := fun _ => ℝ) q cj y).symm
      · rw [Function.update_of_ne hqj cj z', Function.update_of_ne hqi ci z]
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hqi
        have h1 : z' (i.succAbove k) = y (ridgeEquiv hij k) :=
          Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i ci (y ∘ ridgeEquiv hij) k
        rw [hk] at h1
        have h2 : j.succAbove (ridgeEquiv hij k) = q := by
          rw [succAbove_ridgeEquiv hij k, hk, Equiv.swap_apply_of_ne_of_ne hqi hqj]
        have h3 : z (j.succAbove (ridgeEquiv hij k)) = y (ridgeEquiv hij k) :=
          Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j cj y (ridgeEquiv hij k)
        rw [h2] at h3
        rw [h1, h3]
  have hGeq : faceHomotopy H j cj z' = faceHomotopy H i ci z := by
    simp only [faceHomotopy, hupd_eq, hzi_eq]
  have hmat : ((jacMat (faceHomotopy H j cj) z').updateCol i (VSph n (faceHomotopy H j cj z'))) =
      ((jacMat (faceHomotopy H i ci) z).updateCol j (VSph n (faceHomotopy H i ci z))).submatrix
        id (Equiv.swap i j) := by
    ext r k
    simp only [Matrix.submatrix_apply, id_eq]
    by_cases hki : k = i
    · subst hki
      rw [Matrix.updateCol_self, Equiv.swap_apply_left, Matrix.updateCol_self, hGeq]
    · by_cases hkj : k = j
      · subst hkj
        rw [Matrix.updateCol_ne hij.symm, Equiv.swap_apply_right, Matrix.updateCol_ne hij]
        simp only [jacMat]
        rw [fderiv_faceHomotopy_single hH k cj z' k, if_pos rfl,
            fderiv_faceHomotopy_single hH i ci z i, if_pos rfl, hupd_eq, hzi_eq]
      · rw [Matrix.updateCol_ne hki, Equiv.swap_apply_of_ne_of_ne hki hkj, Matrix.updateCol_ne hkj]
        simp only [jacMat]
        rw [fderiv_faceHomotopy_single hH j cj z' k, if_neg hkj,
            fderiv_faceHomotopy_single hH i ci z k, if_neg hki, hupd_eq, hzi_eq]
  unfold WField
  rw [hmat, Matrix.det_permute' (Equiv.swap i j), Equiv.Perm.sign_swap hij]
  simp [z]

private lemma setIntegral_ridge_cancel {n : ℕ}
    {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : Differentiable ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2))
    (a b : Fin (n + 1) → ℝ) {i j : Fin (n + 1)} (hij : i ≠ j) (ci cj : ℝ) :
    (∫ y' in Set.Icc ((Function.update a j 0) ∘ i.succAbove)
        ((Function.update b j 1) ∘ i.succAbove),
        WField (faceHomotopy H j cj) (VSph n) (i.insertNth ci y') i) =
    - (∫ y in Set.Icc ((Function.update a i 0) ∘ j.succAbove)
        ((Function.update b i 1) ∘ j.succAbove),
        WField (faceHomotopy H i ci) (VSph n) (j.insertNth cj y) j) := by
  let e : Fin n ≃ Fin n := ridgeEquiv hij
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  let Lc : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := L.toContinuousLinearEquiv.toContinuousLinearMap
  have hdet_abs : |Lc.det| = 1 := by
    have hM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) L.toLinearMap =
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id := by
      ext r c
      simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, L,
        LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply, Function.comp_apply, Pi.single_apply]
      by_cases h : e r = c <;> simp [h, eq_comm]
    have hdet : Lc.det = (Equiv.Perm.sign e : ℝ) := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
      change (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        L.toLinearMap).det = _
      rw [hM, Matrix.det_permute, Matrix.det_one, mul_one]
    rw [hdet]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  let S : Set (Fin n → ℝ) :=
    Set.Icc ((Function.update a i 0) ∘ j.succAbove) ((Function.update b i 1) ∘ j.succAbove)
  let S' : Set (Fin n → ℝ) :=
    Set.Icc ((Function.update a j 0) ∘ i.succAbove) ((Function.update b j 1) ∘ i.succAbove)
  have ha_eq : ∀ k, (Function.update a j 0) (i.succAbove k) =
      (Function.update a i 0) (j.succAbove (e k)) := by
    intro k
    rw [succAbove_ridgeEquiv hij k]
    by_cases hkj : i.succAbove k = j
    · rw [hkj, Equiv.swap_apply_right, Function.update_self, Function.update_self]
    · have hki : i.succAbove k ≠ i := Fin.succAbove_ne i k
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
          Function.update_of_ne hkj, Function.update_of_ne hki]
  have hb_eq : ∀ k, (Function.update b j 1) (i.succAbove k) =
      (Function.update b i 1) (j.succAbove (e k)) := by
    intro k
    rw [succAbove_ridgeEquiv hij k]
    by_cases hkj : i.succAbove k = j
    · rw [hkj, Equiv.swap_apply_right, Function.update_self, Function.update_self]
    · have hki : i.succAbove k ≠ i := Fin.succAbove_ne i k
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj,
          Function.update_of_ne hkj, Function.update_of_ne hki]
  have himg : L '' S = S' := by
    ext y'
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨fun k => ?_, fun k => ?_⟩
      · simpa [L, ha_eq k] using hy1 (e k)
      · simpa [L, hb_eq k] using hy2 (e k)
    · intro ⟨hy1, hy2⟩
      refine ⟨L.symm y', ⟨fun m => ?_, fun m => ?_⟩, L.apply_symm_apply y'⟩
      · have h := hy1 (e.symm m)
        simpa [L, ha_eq (e.symm m)] using h
      · have h := hy2 (e.symm m)
        simpa [L, hb_eq (e.symm m)] using h
  change ∫ y' in S', WField (faceHomotopy H j cj) (VSph n) (i.insertNth ci y') i =
    - ∫ y in S, WField (faceHomotopy H i ci) (VSph n) (j.insertNth cj y) j
  rw [← himg]
  have hchange := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (s := S) (f := (L : (Fin n → ℝ) → (Fin n → ℝ)))
    (f' := fun _ => Lc) measurableSet_Icc
    (fun x _ => Lc.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn
    (fun y' => WField (faceHomotopy H j cj) (VSph n) (i.insertNth ci y') i)
  rw [hchange]
  simp_rw [hdet_abs, one_smul]
  have hpt : (fun y => WField (faceHomotopy H j cj) (VSph n) (i.insertNth ci (L y)) i) =
      fun y => - WField (faceHomotopy H i ci) (VSph n) (j.insertNth cj y) j := by
    funext y
    exact WField_faceHomotopy_swap hH hij ci cj y
  rw [hpt, MeasureTheory.integral_neg]

private lemma boxBdryDeg_homotopy {n : ℕ} (a b : Fin (n + 1) → ℝ)
    {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : Differentiable ℝ (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2)) :
    boxBdryDeg a b (fun x => H x 1) - boxBdryDeg a b (fun x => H x 0) =
      ∑ i : Fin (n + 1),
        (boxBdryDeg (Function.update a i 0) (Function.update b i 1) (faceHomotopy H i (b i)) -
         boxBdryDeg (Function.update a i 0) (Function.update b i 1) (faceHomotopy H i (a i))) := by
  let term : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    let ai := Function.update a i 0
    let bi := Function.update b i 1
    ((∫ y in Set.Icc (ai ∘ j.succAbove) (bi ∘ j.succAbove),
        WField (faceHomotopy H i (b i)) (VSph n) (j.insertNth (bi j) y) j) -
     (∫ y in Set.Icc (ai ∘ j.succAbove) (bi ∘ j.succAbove),
        WField (faceHomotopy H i (b i)) (VSph n) (j.insertNth (ai j) y) j)) -
    ((∫ y in Set.Icc (ai ∘ j.succAbove) (bi ∘ j.succAbove),
        WField (faceHomotopy H i (a i)) (VSph n) (j.insertNth (bi j) y) j) -
     (∫ y in Set.Icc (ai ∘ j.succAbove) (bi ∘ j.succAbove),
        WField (faceHomotopy H i (a i)) (VSph n) (j.insertNth (ai j) y) j))
  have hrhs : ∑ i : Fin (n + 1),
        (boxBdryDeg (Function.update a i 0) (Function.update b i 1) (faceHomotopy H i (b i)) -
         boxBdryDeg (Function.update a i 0) (Function.update b i 1) (faceHomotopy H i (a i))) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), term i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [boxBdryDeg, ← Finset.sum_sub_distrib, term]
  rw [hrhs]
  have hsplit : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), term i j =
      (∑ i : Fin (n + 1), term i i) +
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, term i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (term i) (Finset.mem_univ i)]
  rw [hsplit]
  have hdiag : ∑ i : Fin (n + 1), term i i =
      boxBdryDeg a b (fun x => H x 1) - boxBdryDeg a b (fun x => H x 0) := by
    simp only [boxBdryDeg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha' : Function.update a i 0 ∘ i.succAbove = a ∘ i.succAbove := by
      ext k; exact Function.update_of_ne (Fin.succAbove_ne i k) 0 a
    have hb' : Function.update b i 1 ∘ i.succAbove = b ∘ i.succAbove := by
      ext k; exact Function.update_of_ne (Fin.succAbove_ne i k) 1 b
    dsimp only [term]
    simp only [ha', hb', Function.update_self]
    simp_rw [WField_faceHomotopy_same hH]
    ring
  have hskew : ∀ i j : Fin (n + 1), i ≠ j → term j i = - term i j := by
    intro i j hij
    dsimp only [term]
    rw [Function.update_of_ne hij, Function.update_of_ne hij,
        Function.update_of_ne hij.symm, Function.update_of_ne hij.symm]
    rw [setIntegral_ridge_cancel hH a b hij (b i) (b j),
        setIntegral_ridge_cancel hH a b hij (a i) (b j),
        setIntegral_ridge_cancel hH a b hij (b i) (a j),
        setIntegral_ridge_cancel hH a b hij (a i) (a j)]
    ring
  have hoff : ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, term i j = 0 := by
    let S := ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, term i j
    have hS : S = - S := by
      have h1 : S = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i ≠ j then term i j else 0 := by
        dsimp only [S]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [ne_comm]
      have h2 : S = - ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i ≠ j then term i j else 0 := by
        rw [h1]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_pos (Ne.symm hji), if_pos hji, hskew i j (Ne.symm hji)]; ring
      linarith
    linarith
  rw [hdiag, hoff, add_zero]

private lemma boxBdryDeg_eq_of_homotopy_ne_zero {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hlt : ∀ i, a i < b i) {H : (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ)}
    (hH : ContDiff ℝ 2 (fun p : (Fin (n + 1) → ℝ) × ℝ => H p.1 p.2))
    (hHne : ∀ (i : Fin (n + 1)) (y : Fin n → ℝ) (s : ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) → s ∈ Set.Icc (0 : ℝ) 1 →
        H (i.insertNth (b i) y) s ≠ 0 ∧ H (i.insertNth (a i) y) s ≠ 0) :
    boxBdryDeg a b (fun x => H x 1) = boxBdryDeg a b (fun x => H x 0) := by
  have hsub := boxBdryDeg_homotopy a b (hH.differentiable (by simp))
  have hzero : ∀ (i : Fin (n + 1)) (c : ℝ), (c = b i ∨ c = a i) →
      boxBdryDeg (Function.update a i 0) (Function.update b i 1) (faceHomotopy H i c) = 0 := by
    intro i c hc
    have hlt' : ∀ j, Function.update a i 0 j < Function.update b i 1 j := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hlt j]
    have hnozero : ∀ z ∈ Set.Icc (Function.update a i 0) (Function.update b i 1),
        faceHomotopy H i c z ≠ 0 := by
      intro z ⟨hz1, hz2⟩
      let y : Fin n → ℝ := z ∘ i.succAbove
      have hy : y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · have h := hz1 (i.succAbove k)
          rw [Function.update_of_ne (Fin.succAbove_ne i k)] at h
          exact h
        · have h := hz2 (i.succAbove k)
          rw [Function.update_of_ne (Fin.succAbove_ne i k)] at h
          exact h
      have hs : z i ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by simpa using hz1 i, by simpa using hz2 i⟩
      have hupd : Function.update z i c = i.insertNth c y := by
        ext k
        by_cases hki : k = i
        · subst hki; simp
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
          simp [Function.update_of_ne hki, y]
      dsimp only [faceHomotopy]
      rw [hupd]
      rcases hc with rfl | rfl
      · exact (hHne i y (z i) hy hs).1
      · exact (hHne i y (z i) hy hs).2
    obtain ⟨Z, hZmem, hZdeg⟩ := box_regular_zero_count hlt' (contDiff_faceHomotopy hH i c)
      (fun j y hy => by
        have hmem_b : j.insertNth (Function.update b i 1 j) y ∈
            Set.Icc (Function.update a i 0) (Function.update b i 1) := by
          refine ⟨fun k => ?_, fun k => ?_⟩
          · by_cases hkj : k = j
            · subst hkj; simpa using (hlt' k).le
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj; simpa using hy.1 m
          · by_cases hkj : k = j
            · subst hkj; simp
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj; simpa using hy.2 m
        have hmem_a : j.insertNth (Function.update a i 0 j) y ∈
            Set.Icc (Function.update a i 0) (Function.update b i 1) := by
          refine ⟨fun k => ?_, fun k => ?_⟩
          · by_cases hkj : k = j
            · subst hkj; simp
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj; simpa using hy.1 m
          · by_cases hkj : k = j
            · subst hkj; simpa using (hlt' k).le
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj; simpa using hy.2 m
        exact ⟨hnozero _ hmem_b, hnozero _ hmem_a⟩)
      (fun x hx hFx => absurd hFx (hnozero x hx))
    have hZempty : Z = ∅ := by
      ext p; simp only [hZmem, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hFp⟩; exact hnozero p hp hFp
    rw [hZdeg, hZempty, Finset.sum_empty, zero_mul]
  have hrhs0 : ∑ i : Fin (n + 1),
      (boxBdryDeg (Function.update a i 0) (Function.update b i 1) (faceHomotopy H i (b i)) -
       boxBdryDeg (Function.update a i 0) (Function.update b i 1) (faceHomotopy H i (a i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hzero i _ (Or.inl rfl), hzero i _ (Or.inr rfl), sub_self]
  linarith

private lemma boxBdryDeg_id (n : ℕ) :
    boxBdryDeg (fun _ : Fin (n + 1) => (-1 : ℝ)) (fun _ => (1 : ℝ)) id = degConst n := by
  have hjac : ∀ x : Fin (n + 1) → ℝ, jacMat (id : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) x = 1 := by
    intro x; ext r c
    simp [jacMat, fderiv_id, Matrix.one_apply, Pi.single_apply, eq_comm]
  obtain ⟨Z, hZmem, hZdeg⟩ := box_regular_zero_count (n := n)
    (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ)) (fun _ => by norm_num) contDiff_id
    (fun i y _ => by
      refine ⟨?_, ?_⟩
      · intro h; have := congrFun h i; simp at this
      · intro h; have := congrFun h i; simp at this)
    (fun x _ _ => by rw [hjac x, Matrix.det_one]; exact one_ne_zero)
  have hZeq : Z = {0} := by
    ext p
    simp only [hZmem, Finset.mem_singleton, id_eq]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨⟨fun _ => by norm_num, fun _ => by norm_num⟩, rfl⟩
  rw [hZdeg, hZeq, Finset.sum_singleton, hjac 0, Matrix.det_one, if_pos one_pos, one_mul]

/-! ### Case ε = +1: No continuous even tangent unit vector field on S^7 -/

private noncomputable def chiHermite (s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then 0
  else if 3 / 4 ≤ s then 1
  else 6 * (2 * s - 1 / 2) ^ 5 - 15 * (2 * s - 1 / 2) ^ 4 + 10 * (2 * s - 1 / 2) ^ 3

private noncomputable def chiHermite' (s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then 0
  else if 3 / 4 ≤ s then 0
  else 60 * (2 * s - 1 / 2) ^ 4 - 120 * (2 * s - 1 / 2) ^ 3 + 60 * (2 * s - 1 / 2) ^ 2

private noncomputable def chiHermite'' (s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then 0
  else if 3 / 4 ≤ s then 0
  else 480 * (2 * s - 1 / 2) ^ 3 - 720 * (2 * s - 1 / 2) ^ 2 + 240 * (2 * s - 1 / 2)

private lemma chiHermite_le {s : ℝ} (hs : s ≤ 1 / 4) : chiHermite s = 0 := if_pos hs
private lemma chiHermite_ge {s : ℝ} (hs : 3 / 4 ≤ s) : chiHermite s = 1 := by
  dsimp only [chiHermite]; rw [if_neg (by linarith), if_pos hs]
private lemma chiHermite_mid {s : ℝ} (h1 : 1 / 4 < s) (h2 : s < 3 / 4) :
    chiHermite s =
      6 * (2 * s - 1 / 2) ^ 5 - 15 * (2 * s - 1 / 2) ^ 4 + 10 * (2 * s - 1 / 2) ^ 3 := by
  dsimp only [chiHermite]; rw [if_neg (by linarith), if_neg (by linarith)]

private lemma chiHermite'_le {s : ℝ} (hs : s ≤ 1 / 4) : chiHermite' s = 0 := if_pos hs
private lemma chiHermite'_ge {s : ℝ} (hs : 3 / 4 ≤ s) : chiHermite' s = 0 := by
  dsimp only [chiHermite']; rw [if_neg (by linarith), if_pos hs]
private lemma chiHermite'_mid {s : ℝ} (h1 : 1 / 4 < s) (h2 : s < 3 / 4) :
    chiHermite' s =
      60 * (2 * s - 1 / 2) ^ 4 - 120 * (2 * s - 1 / 2) ^ 3 + 60 * (2 * s - 1 / 2) ^ 2 := by
  dsimp only [chiHermite']; rw [if_neg (by linarith), if_neg (by linarith)]

private lemma chiHermite''_le {s : ℝ} (hs : s ≤ 1 / 4) : chiHermite'' s = 0 := if_pos hs
private lemma chiHermite''_ge {s : ℝ} (hs : 3 / 4 ≤ s) : chiHermite'' s = 0 := by
  dsimp only [chiHermite'']; rw [if_neg (by linarith), if_pos hs]
private lemma chiHermite''_mid {s : ℝ} (h1 : 1 / 4 < s) (h2 : s < 3 / 4) :
    chiHermite'' s =
      480 * (2 * s - 1 / 2) ^ 3 - 720 * (2 * s - 1 / 2) ^ 2 + 240 * (2 * s - 1 / 2) := by
  dsimp only [chiHermite'']; rw [if_neg (by linarith), if_neg (by linarith)]

private lemma hasDerivAt_chiHermite (s : ℝ) : HasDerivAt chiHermite (chiHermite' s) s := by
  let p : ℝ → ℝ := fun t =>
    6 * (2 * t - 1 / 2) ^ 5 - 15 * (2 * t - 1 / 2) ^ 4 + 10 * (2 * t - 1 / 2) ^ 3
  let p' : ℝ → ℝ := fun t =>
    60 * (2 * t - 1 / 2) ^ 4 - 120 * (2 * t - 1 / 2) ^ 3 + 60 * (2 * t - 1 / 2) ^ 2
  have hp : ∀ t, HasDerivAt p (p' t) t := by
    intro t
    have hu : HasDerivAt (fun x : ℝ => 2 * x - 1 / 2) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const (1 / 2 : ℝ)
    have h1 := ((hu.pow 5).const_mul 6).sub ((hu.pow 4).const_mul 15)
    have h2 := h1.add ((hu.pow 3).const_mul 10)
    exact h2.congr_deriv (by dsimp only [p']; push_cast; ring)
  by_cases hlt : s < 1 / 4
  · rw [chiHermite'_le hlt.le]
    have hev : chiHermite =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht =>
        chiHermite_le (le_of_lt (show t < 1 / 4 from ht))
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt : 3 / 4 < s
    · rw [chiHermite'_ge hgt.le]
      have hev : chiHermite =ᶠ[nhds s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht =>
          chiHermite_ge (le_of_lt (show 3 / 4 < t from ht))
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h1 : s = 1 / 4
      · subst h1
        rw [hasDerivAt_iff_tendsto_slope_zero, chiHermite_le le_rfl, chiHermite'_le le_rfl]
        have hbd : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
            ‖t⁻¹ • (chiHermite (1 / 4 + t) - 0)‖ ≤ 160 * |t| := by
          have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
          filter_upwards [hball] with t ht
          have htabs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
          by_cases ht0 : t ≤ 0
          · rw [chiHermite_le (by linarith), sub_zero, smul_zero, norm_zero]; positivity
          · push Not at ht0
            rw [chiHermite_mid (by linarith) (by linarith [(abs_lt.mp htabs).2]), sub_zero,
              smul_eq_mul, Real.norm_eq_abs]
            have hsimp : t⁻¹ * (6 * (2 * (1 / 4 + t) - 1 / 2) ^ 5 -
                15 * (2 * (1 / 4 + t) - 1 / 2) ^ 4 + 10 * (2 * (1 / 4 + t) - 1 / 2) ^ 3) =
                t * (192 * t ^ 3 - 240 * t ^ 2 + 80 * t) := by
              field_simp [ht0.ne']; ring
            rw [hsimp, abs_mul]
            have hpoly : |192 * t ^ 3 - 240 * t ^ 2 + 80 * t| ≤ 160 := by
              rw [abs_le]; constructor <;> nlinarith [(abs_lt.mp htabs).2]
            nlinarith [abs_nonneg t]
        have htend : Filter.Tendsto (fun t : ℝ => 160 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds).const_mul 160
        exact squeeze_zero_norm' hbd htend
      · by_cases h2 : s = 3 / 4
        · subst h2
          rw [hasDerivAt_iff_tendsto_slope_zero, chiHermite_ge le_rfl, chiHermite'_ge le_rfl]
          have hbd : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
              ‖t⁻¹ • (chiHermite (3 / 4 + t) - 1)‖ ≤ 160 * |t| := by
            have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
              nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
            filter_upwards [hball] with t ht
            have htabs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
            by_cases ht0 : 0 ≤ t
            · rw [chiHermite_ge (by linarith), sub_self, smul_zero, norm_zero]; positivity
            · push Not at ht0
              rw [chiHermite_mid (by linarith [(abs_lt.mp htabs).1]) (by linarith),
                smul_eq_mul, Real.norm_eq_abs]
              have hsimp : t⁻¹ * (6 * (2 * (3 / 4 + t) - 1 / 2) ^ 5 -
                  15 * (2 * (3 / 4 + t) - 1 / 2) ^ 4 + 10 * (2 * (3 / 4 + t) - 1 / 2) ^ 3 - 1) =
                  t * (192 * t ^ 3 + 240 * t ^ 2 + 80 * t) := by
                rw [inv_mul_eq_iff_eq_mul₀ ht0.ne]; ring
              rw [hsimp, abs_mul]
              have hpoly : |192 * t ^ 3 + 240 * t ^ 2 + 80 * t| ≤ 160 := by
                rw [abs_le]; constructor <;> nlinarith [(abs_lt.mp htabs).1]
              nlinarith [abs_nonneg t]
          have htend : Filter.Tendsto (fun t : ℝ => 160 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
            simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds).const_mul 160
          exact squeeze_zero_norm' hbd htend
        · have hs1 : 1 / 4 < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
          have hs2 : s < 3 / 4 := lt_of_le_of_ne (not_lt.mp hgt) h2
          rw [chiHermite'_mid hs1 hs2]
          have hev : chiHermite =ᶠ[nhds s] p :=
            Filter.eventually_of_mem (Ioo_mem_nhds hs1 hs2) fun t ⟨ht1, ht2⟩ =>
              chiHermite_mid ht1 ht2
          exact (hp s).congr_of_eventuallyEq hev

private lemma hasDerivAt_chiHermite' (s : ℝ) : HasDerivAt chiHermite' (chiHermite'' s) s := by
  let p' : ℝ → ℝ := fun t =>
    60 * (2 * t - 1 / 2) ^ 4 - 120 * (2 * t - 1 / 2) ^ 3 + 60 * (2 * t - 1 / 2) ^ 2
  let p'' : ℝ → ℝ := fun t =>
    480 * (2 * t - 1 / 2) ^ 3 - 720 * (2 * t - 1 / 2) ^ 2 + 240 * (2 * t - 1 / 2)
  have hp' : ∀ t, HasDerivAt p' (p'' t) t := by
    intro t
    have hu : HasDerivAt (fun x : ℝ => 2 * x - 1 / 2) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const (1 / 2 : ℝ)
    have h1 := ((hu.pow 4).const_mul 60).sub ((hu.pow 3).const_mul 120)
    have h2 := h1.add ((hu.pow 2).const_mul 60)
    exact h2.congr_deriv (by dsimp only [p'']; push_cast; ring)
  by_cases hlt : s < 1 / 4
  · rw [chiHermite''_le hlt.le]
    have hev : chiHermite' =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht =>
        chiHermite'_le (le_of_lt (show t < 1 / 4 from ht))
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt : 3 / 4 < s
    · rw [chiHermite''_ge hgt.le]
      have hev : chiHermite' =ᶠ[nhds s] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht =>
          chiHermite'_ge (le_of_lt (show 3 / 4 < t from ht))
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases h1 : s = 1 / 4
      · subst h1
        rw [hasDerivAt_iff_tendsto_slope_zero, chiHermite'_le le_rfl, chiHermite''_le le_rfl]
        have hbd : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
            ‖t⁻¹ • (chiHermite' (1 / 4 + t) - 0)‖ ≤ 1000 * |t| := by
          have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
          filter_upwards [hball] with t ht
          have htabs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
          by_cases ht0 : t ≤ 0
          · rw [chiHermite'_le (by linarith), sub_zero, smul_zero, norm_zero]; positivity
          · push Not at ht0
            rw [chiHermite'_mid (by linarith) (by linarith [(abs_lt.mp htabs).2]), sub_zero,
              smul_eq_mul, Real.norm_eq_abs]
            have hsimp : t⁻¹ * (60 * (2 * (1 / 4 + t) - 1 / 2) ^ 4 -
                120 * (2 * (1 / 4 + t) - 1 / 2) ^ 3 + 60 * (2 * (1 / 4 + t) - 1 / 2) ^ 2) =
                t * (960 * t ^ 2 - 960 * t + 240) := by
              field_simp [ht0.ne']; ring
            rw [hsimp, abs_mul]
            have hpoly : |960 * t ^ 2 - 960 * t + 240| ≤ 1000 := by
              rw [abs_le]; constructor <;> nlinarith [(abs_lt.mp htabs).2]
            nlinarith [abs_nonneg t]
        have htend : Filter.Tendsto (fun t : ℝ => 1000 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
          simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds).const_mul 1000
        exact squeeze_zero_norm' hbd htend
      · by_cases h2 : s = 3 / 4
        · subst h2
          rw [hasDerivAt_iff_tendsto_slope_zero, chiHermite'_ge le_rfl, chiHermite''_ge le_rfl]
          have hbd : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
              ‖t⁻¹ • (chiHermite' (3 / 4 + t) - 0)‖ ≤ 1000 * |t| := by
            have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
              nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
            filter_upwards [hball] with t ht
            have htabs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
            by_cases ht0 : 0 ≤ t
            · rw [chiHermite'_ge (by linarith), sub_zero, smul_zero, norm_zero]; positivity
            · push Not at ht0
              rw [chiHermite'_mid (by linarith [(abs_lt.mp htabs).1]) (by linarith), sub_zero,
                smul_eq_mul, Real.norm_eq_abs]
              have hsimp : t⁻¹ * (60 * (2 * (3 / 4 + t) - 1 / 2) ^ 4 -
                  120 * (2 * (3 / 4 + t) - 1 / 2) ^ 3 + 60 * (2 * (3 / 4 + t) - 1 / 2) ^ 2) =
                  t * (960 * t ^ 2 + 960 * t + 240) := by
                rw [inv_mul_eq_iff_eq_mul₀ ht0.ne]; ring
              rw [hsimp, abs_mul]
              have hpoly : |960 * t ^ 2 + 960 * t + 240| ≤ 1000 := by
                rw [abs_le]; constructor <;> nlinarith [(abs_lt.mp htabs).1]
              nlinarith [abs_nonneg t]
          have htend : Filter.Tendsto (fun t : ℝ => 1000 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
            simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds).const_mul 1000
          exact squeeze_zero_norm' hbd htend
        · have hs1 : 1 / 4 < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
          have hs2 : s < 3 / 4 := lt_of_le_of_ne (not_lt.mp hgt) h2
          rw [chiHermite''_mid hs1 hs2]
          have hev : chiHermite' =ᶠ[nhds s] p' :=
            Filter.eventually_of_mem (Ioo_mem_nhds hs1 hs2) fun t ⟨ht1, ht2⟩ =>
              chiHermite'_mid ht1 ht2
          exact (hp' s).congr_of_eventuallyEq hev

private lemma contDiff_chiHermite : ContDiff ℝ 2 chiHermite := by
  have hd1 : deriv chiHermite = chiHermite' := funext fun s => (hasDerivAt_chiHermite s).deriv
  have hd2 : deriv chiHermite' = chiHermite'' := funext fun s => (hasDerivAt_chiHermite' s).deriv
  have hcont2 : Continuous chiHermite'' := by
    rw [continuous_iff_continuousAt]
    intro s
    let p'' : ℝ → ℝ := fun t =>
      480 * (2 * t - 1 / 2) ^ 3 - 720 * (2 * t - 1 / 2) ^ 2 + 240 * (2 * t - 1 / 2)
    have hp'' : Continuous p'' := by fun_prop
    by_cases hlt : s < 1 / 4
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht =>
          (chiHermite''_le (le_of_lt (show t < 1 / 4 from ht))).symm)
    · by_cases hgt : 3 / 4 < s
      · exact (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht =>
            (chiHermite''_ge (le_of_lt (show 3 / 4 < t from ht))).symm)
      · by_cases h1 : s = 1 / 4
        · subst h1
          rw [ContinuousAt, chiHermite''_le le_rfl]
          have hbd : ∀ᶠ t in nhds (1 / 4 : ℝ), ‖chiHermite'' t‖ ≤ |p'' t| := by
            filter_upwards [Iio_mem_nhds (by norm_num : (1 / 4 : ℝ) < 3 / 4)] with t ht
            by_cases hle : t ≤ 1 / 4
            · rw [chiHermite''_le hle, norm_zero]; exact abs_nonneg _
            · rw [chiHermite''_mid (lt_of_not_ge hle) ht, Real.norm_eq_abs]
          have htend : Filter.Tendsto (fun t => |p'' t|) (nhds (1 / 4 : ℝ)) (nhds 0) := by
            have h0 : (abs ∘ p'') (1 / 4) = 0 := by norm_num [p'']
            have ht := ((continuous_abs.comp hp'').continuousAt (x := (1 / 4 : ℝ))).tendsto
            rw [h0] at ht; exact ht
          exact squeeze_zero_norm' hbd htend
        · by_cases h2 : s = 3 / 4
          · subst h2
            rw [ContinuousAt, chiHermite''_ge le_rfl]
            have hbd : ∀ᶠ t in nhds (3 / 4 : ℝ), ‖chiHermite'' t‖ ≤ |p'' t| := by
              filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 3 / 4)] with t ht
              by_cases hge : 3 / 4 ≤ t
              · rw [chiHermite''_ge hge, norm_zero]; exact abs_nonneg _
              · rw [chiHermite''_mid ht (lt_of_not_ge hge), Real.norm_eq_abs]
            have htend : Filter.Tendsto (fun t => |p'' t|) (nhds (3 / 4 : ℝ)) (nhds 0) := by
              have h0 : (abs ∘ p'') (3 / 4) = 0 := by norm_num [p'']
              have ht := ((continuous_abs.comp hp'').continuousAt (x := (3 / 4 : ℝ))).tendsto
              rw [h0] at ht; exact ht
            exact squeeze_zero_norm' hbd htend
          · have hs1 : 1 / 4 < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h1)
            have hs2 : s < 3 / 4 := lt_of_le_of_ne (not_lt.mp hgt) h2
            exact hp''.continuousAt.congr (Filter.eventually_of_mem (Ioo_mem_nhds hs1 hs2)
              fun t ⟨ht1, ht2⟩ => (chiHermite''_mid ht1 ht2).symm)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_chiHermite s).differentiableAt, by simp, ?_⟩
  rw [hd1, show ((1 : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by rfl,
    contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_chiHermite' s).differentiableAt, by simp, ?_⟩
  rw [hd2, show ((0 : ℕ∞) : WithTop ℕ∞) = 0 by rfl, contDiff_zero]
  exact hcont2

private def firstNonzeroPos {m : ℕ} (p : Fin m → ℝ) : Prop :=
  ∃ i : Fin m, 0 < p i ∧ ∀ j : Fin m, j < i → p j = 0

private lemma firstNonzeroPos_xor {m : ℕ} {p : Fin m → ℝ} (hp : p ≠ 0) :
    (firstNonzeroPos p ∧ ¬ firstNonzeroPos (-p)) ∨
    (¬ firstNonzeroPos p ∧ firstNonzeroPos (-p)) := by
  have hex : ∃ i : Fin m, p i ≠ 0 := by
    by_contra h; exact hp (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  let S : Finset (Fin m) := Finset.univ.filter (fun i => p i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i0 := S.min' hS
  have hi0_ne : p i0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hlt0 : ∀ j : Fin m, j < i0 → p j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact not_le_of_gt hj (Finset.min'_le S j hmem)
  rcases lt_or_gt_of_ne hi0_ne with hneg | hpos
  · right
    refine ⟨?_, ⟨i0, by simp [hneg], fun j hj => by simp [hlt0 j hj]⟩⟩
    rintro ⟨i, hipos, hilt⟩
    rcases lt_trichotomy i i0 with h | rfl | h
    · linarith [hlt0 i h]
    · linarith
    · exact hi0_ne (hilt i0 h)
  · left
    refine ⟨⟨i0, hpos, hlt0⟩, ?_⟩
    rintro ⟨i, hipos, hilt⟩
    rcases lt_trichotomy i i0 with h | rfl | h
    · have := hlt0 i h; simp [this] at hipos
    · simp at hipos; linarith
    · have := hilt i0 h; simp at this; exact hi0_ne this

private lemma no_even_tangent_S7 :
    ¬ ∃ W : (Fin 8 → ℝ) → (Fin 8 → ℝ),
      ContinuousOn W { u : Fin 8 → ℝ | dotProduct u u = 1 } ∧
      (∀ u, dotProduct u u = 1 → W (-u) = W u) ∧
      (∀ u, dotProduct u u = 1 → dotProduct u (W u) = 0) ∧
      (∀ u, dotProduct u u = 1 → dotProduct (W u) (W u) = 1) := by
  rintro ⟨W, hWcont, hWeven, hWorth, hWunit⟩
  let S7 : Set (Fin 8 → ℝ) := { u : Fin 8 → ℝ | dotProduct u u = 1 }
  have hS7_closed : IsClosed S7 :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  have hS7_bdd : Bornology.IsBounded S7 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 8 → ℝ)]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : u i * u i ≤ 1 := by
      have h1 := Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
      change u i * u i ≤ dotProduct u u at h1
      linarith [show dotProduct u u = 1 from hu]
    rw [Real.norm_eq_abs]
    have := Real.sqrt_le_sqrt (show (u i) ^ 2 ≤ 1 by nlinarith)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  have hS7_comp : IsCompact S7 := Metric.isCompact_of_isClosed_isBounded hS7_closed hS7_bdd
  obtain ⟨W0, hW0_smooth, hW0_near⟩ :=
    smooth_approx_compact_vec hS7_comp hWcont (by norm_num : (0 : ℝ) < 1 / 100)
  let W1 : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun u => (1 / 2 : ℝ) • (W0 u + W0 (-u))
  let W2 : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun u => W1 u - (dotProduct u (W1 u)) • u
  have hW1_smooth : ContDiff ℝ ⊤ W1 :=
    (hW0_smooth.add (hW0_smooth.comp contDiff_neg)).const_smul (1 / 2 : ℝ)
  have hdot_smooth : ContDiff ℝ ⊤ (fun u : Fin 8 → ℝ => dotProduct u (W1 u)) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul ((contDiff_apply ℝ ℝ i).comp hW1_smooth)
  have hW2_smooth : ContDiff ℝ ⊤ W2 := hW1_smooth.sub (hdot_smooth.smul contDiff_id)
  have hW2_even : ∀ u, W2 (-u) = W2 u := by
    intro u
    have hW1e : W1 (-u) = W1 u := by dsimp only [W1]; rw [neg_neg, add_comm]
    dsimp only [W2]
    rw [hW1e, neg_dotProduct, neg_smul, smul_neg, neg_neg]
  have hW2_orth : ∀ u ∈ S7, dotProduct u (W2 u) = 0 := by
    intro u hu
    have huu : dotProduct u u = 1 := hu
    simp only [W2, dotProduct_sub, dotProduct_smul, smul_eq_mul, huu, mul_one, sub_self]
  have hW2_norm : ∀ u ∈ S7, (1 / 2 : ℝ) ≤ dotProduct (W2 u) (W2 u) := by
    intro u hu
    have hneg_mem : -u ∈ S7 := by
      change dotProduct (-u) (-u) = 1; simp [show dotProduct u u = 1 from hu]
    have hu_le : ∀ j : Fin 8, |u j| ≤ 1 := by
      intro j
      have h1 := Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ j)
      change u j * u j ≤ dotProduct u u at h1
      have hsq : (u j) ^ 2 ≤ 1 := by nlinarith [show dotProduct u u = 1 from hu]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
    have hW1_near : ∀ j : Fin 8, |W1 u j - W u j| < 1 / 100 := by
      intro j
      have h1 := hW0_near u hu j
      have h2 := hW0_near (-u) hneg_mem j
      rw [hWeven u hu] at h2
      have hdiff : W1 u j - W u j = (1 / 2) * (W0 u j - W u j) + (1 / 2) * (W0 (-u) j - W u j) := by
        simp [W1]; ring
      rw [hdiff]
      calc |(1 / 2) * (W0 u j - W u j) + (1 / 2) * (W0 (-u) j - W u j)|
          ≤ |(1 / 2) * (W0 u j - W u j)| + |(1 / 2) * (W0 (-u) j - W u j)| := abs_add_le _ _
        _ = (1 / 2) * |W0 u j - W u j| + (1 / 2) * |W0 (-u) j - W u j| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ < (1 / 2) * (1 / 100) + (1 / 2) * (1 / 100) := by linarith
        _ = 1 / 100 := by norm_num
    have hdot_le : |dotProduct u (W1 u)| ≤ 8 / 100 := by
      have hrew : dotProduct u (W1 u) = dotProduct u (W1 u - W u) := by
        rw [dotProduct_sub, hWorth u hu, sub_zero]
      rw [hrew]
      change |∑ j : Fin 8, u j * (W1 u j - W u j)| ≤ 8 / 100
      calc |∑ j : Fin 8, u j * (W1 u j - W u j)|
          ≤ ∑ j : Fin 8, |u j * (W1 u j - W u j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 8, (1 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            calc |u j| * |W1 u j - W u j| ≤ 1 * (1 / 100) :=
                  mul_le_mul (hu_le j) (hW1_near j).le (abs_nonneg _) zero_le_one
              _ = 1 / 100 := one_mul _
        _ = 8 / 100 := by norm_num
    have hW2_near : ∀ j : Fin 8, |W2 u j - W u j| ≤ 9 / 100 := by
      intro j
      have hdiff : W2 u j - W u j = (W1 u j - W u j) - dotProduct u (W1 u) * u j := by
        simp [W2]; ring
      rw [hdiff]
      calc |(W1 u j - W u j) - dotProduct u (W1 u) * u j|
          ≤ |W1 u j - W u j| + |dotProduct u (W1 u) * u j| := abs_sub _ _
        _ = |W1 u j - W u j| + |dotProduct u (W1 u)| * |u j| := by rw [abs_mul]
        _ ≤ 1 / 100 + (8 / 100) * 1 := by
            gcongr
            · exact (hW1_near j).le
            · exact hu_le j
        _ = 9 / 100 := by norm_num
    have hd_sq : dotProduct (W2 u - W u) (W2 u - W u) ≤ 8 * (9 / 100 : ℝ) ^ 2 := by
      change ∑ j : Fin 8, (W2 u j - W u j) * (W2 u j - W u j) ≤ 8 * (9 / 100 : ℝ) ^ 2
      calc ∑ j : Fin 8, (W2 u j - W u j) * (W2 u j - W u j)
          ≤ ∑ _j : Fin 8, (9 / 100 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h := hW2_near j
            rw [← abs_mul_abs_self (W2 u j - W u j)]
            nlinarith [abs_nonneg (W2 u j - W u j)]
        _ = 8 * (9 / 100 : ℝ) ^ 2 := by norm_num
    have hineq : (4 / 5 : ℝ) * dotProduct (W u) (W u) -
        4 * dotProduct (W2 u - W u) (W2 u - W u) ≤ dotProduct (W2 u) (W2 u) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (W2 u j - (4 / 5) * W u j)]
    linarith [hWunit u hu, hd_sq, hineq]
  let G1 : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x =>
    chiHermite (dotProduct x x) • W2 ((Real.sqrt (dotProduct x x))⁻¹ • x)
  have hG1_smooth : ContDiff ℝ 2 G1 := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hdot : ContDiff ℝ ⊤ (fun z : Fin 8 → ℝ => dotProduct z z) :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
    by_cases hx : dotProduct x x < 1 / 4
    · have hopen : IsOpen { z : Fin 8 → ℝ | dotProduct z z < 1 / 4 } :=
        isOpen_lt hdot.continuous continuous_const
      have hev : G1 =ᶠ[nhds x] fun _ => (0 : Fin 8 → ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => by
          dsimp only [G1]
          rw [chiHermite_le (le_of_lt (show dotProduct z z < 1 / 4 from hz)), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxpos : 0 < dotProduct x x := by linarith [not_lt.mp hx]
      have hchi : ContDiffAt ℝ 2 (fun z : Fin 8 → ℝ => chiHermite (dotProduct z z)) x :=
        (contDiff_chiHermite.contDiffAt).comp x (hdot.of_le le_top).contDiffAt
      have hsqrt : ContDiffAt ℝ 2 (fun z : Fin 8 → ℝ => (Real.sqrt (dotProduct z z))⁻¹) x := by
        have h1 : ContDiffAt ℝ 2 (fun z : Fin 8 → ℝ => Real.sqrt (dotProduct z z)) x :=
          (ContDiffAt.sqrt contDiffAt_id hxpos.ne').comp x (hdot.of_le le_top).contDiffAt
        exact h1.inv (Real.sqrt_pos.mpr hxpos).ne'
      have hnormed : ContDiffAt ℝ 2 (fun z : Fin 8 → ℝ => (Real.sqrt (dotProduct z z))⁻¹ • z) x :=
        hsqrt.smul contDiffAt_id
      exact hchi.smul ((hW2_smooth.of_le le_top).contDiffAt.comp x hnormed)
  have hG1_even : ∀ x, G1 (-x) = G1 x := by
    intro x
    dsimp only [G1]
    simp only [neg_dotProduct, dotProduct_neg, neg_neg, smul_neg, hW2_even]
  have hG1_zero : G1 0 = 0 := by
    dsimp only [G1]
    rw [zero_dotProduct, chiHermite_le (by norm_num), zero_smul]
  -- Pick regular value c ∈ ball 0 (1/8) \ {0}
  let Scrit : Set (Fin 8 → ℝ) := { x | (fderiv ℝ G1 x).det = 0 }
  have hSard : volume (G1 '' Scrit) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => (hG1_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hx)
  have hbad0 : volume (G1 '' Scrit ∪ {0}) = 0 :=
    le_antisymm ((MeasureTheory.measure_union_le _ _).trans (by
      rw [hSard, MeasureTheory.measure_singleton, add_zero])) bot_le
  have hball_pos : 0 < volume (Metric.ball (0 : Fin 8 → ℝ) (1 / 8)) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
  have hne_good : (Metric.ball (0 : Fin 8 → ℝ) (1 / 8) \ (G1 '' Scrit ∪ {0})).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have := MeasureTheory.measure_mono (μ := (volume : Measure (Fin 8 → ℝ))) hempty
    rw [hbad0] at this
    exact (ne_of_gt hball_pos) (le_antisymm this bot_le)
  obtain ⟨c, hc_ball, hc_good⟩ := hne_good
  have hc_ne0 : c ≠ 0 := fun h => hc_good (Or.inr h)
  have hc_reg : ∀ x, G1 x = c → (jacMat (fun z => G1 z - c) x).det ≠ 0 := by
    intro x hGx hdet
    apply hc_good; left
    refine ⟨x, ?_, hGx⟩
    change (fderiv ℝ G1 x).det = 0
    rw [← jacMat_det_eq_fderiv_det]
    have hfeq : fderiv ℝ (fun z => G1 z - c) x = fderiv ℝ G1 x :=
      ((hG1_smooth.differentiable (by simp) x).hasFDerivAt.sub_const c).fderiv
    have hjeq : jacMat (fun z => G1 z - c) x = jacMat G1 x := by
      ext r k; simp [jacMat, hfeq]
    rwa [← hjeq]
  have hc_dot : dotProduct c c < 1 / 8 := by
    have hci : ∀ k : Fin 8, |c k| < 1 / 8 := by
      intro k
      have := Metric.mem_ball.mp hc_ball
      rw [dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 8)] at this
      simpa [Real.norm_eq_abs] using this k
    change ∑ k : Fin 8, c k * c k < 1 / 8
    calc ∑ k : Fin 8, c k * c k
        < ∑ _k : Fin 8, (1 / 64 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
          have h := hci k
          rw [← abs_mul_abs_self (c k)]
          nlinarith [abs_nonneg (c k)]
      _ = 1 / 8 := by norm_num
  -- Homotopy H(x, s) = (1 - s) • x + s • (G1 x - c) on [-1, 1]^8
  let H : (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ) := fun x s => (1 - s) • x + s • (G1 x - c)
  have hH_smooth : ContDiff ℝ 2 (fun p : (Fin 8 → ℝ) × ℝ => H p.1 p.2) := by
    have h1 : ContDiff ℝ 2 (fun p : (Fin 8 → ℝ) × ℝ => (1 - p.2) • p.1) :=
      (contDiff_const.sub contDiff_snd).smul contDiff_fst
    have h2 : ContDiff ℝ 2 (fun p : (Fin 8 → ℝ) × ℝ => p.2 • (G1 p.1 - c)) :=
      contDiff_snd.smul ((hG1_smooth.comp contDiff_fst).sub contDiff_const)
    exact h1.add h2
  have hbdry_Hne : ∀ (i : Fin 8) (y : Fin 7 → ℝ) (s : ℝ),
      y ∈ Set.Icc ((fun _ : Fin 8 => (-1 : ℝ)) ∘ i.succAbove)
        ((fun _ : Fin 8 => (1 : ℝ)) ∘ i.succAbove) →
      s ∈ Set.Icc (0 : ℝ) 1 →
        H (i.insertNth 1 y) s ≠ 0 ∧ H (i.insertNth (-1) y) s ≠ 0 := by
    intro i y s _ ⟨hs0, hs1⟩
    suffices haux : ∀ x : Fin 8 → ℝ, 1 ≤ dotProduct x x → H x s ≠ 0 by
      refine ⟨haux _ ?_, haux _ ?_⟩
      · have h1 := Finset.single_le_sum
          (fun k _ => mul_self_nonneg (i.insertNth (α := fun _ => ℝ) (1 : ℝ) y k))
          (Finset.mem_univ i)
        change i.insertNth (α := fun _ => ℝ) 1 y i * i.insertNth (α := fun _ => ℝ) 1 y i ≤
          dotProduct (i.insertNth (α := fun _ => ℝ) 1 y) (i.insertNth (α := fun _ => ℝ) 1 y) at h1
        simpa using h1
      · have h1 := Finset.single_le_sum
          (fun k _ => mul_self_nonneg (i.insertNth (α := fun _ => ℝ) (-1 : ℝ) y k))
          (Finset.mem_univ i)
        change i.insertNth (α := fun _ => ℝ) (-1) y i * i.insertNth (α := fun _ => ℝ) (-1) y i ≤
          dotProduct (i.insertNth (α := fun _ => ℝ) (-1) y)
            (i.insertNth (α := fun _ => ℝ) (-1) y) at h1
        simpa using h1
    intro x hxdot hH0
    have hchi1 : chiHermite (dotProduct x x) = 1 := chiHermite_ge (by linarith)
    have hxpos : 0 < dotProduct x x := by linarith
    let u : Fin 8 → ℝ := (Real.sqrt (dotProduct x x))⁻¹ • x
    have hu : u ∈ S7 := by
      change dotProduct u u = 1
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [show (Real.sqrt (dotProduct x x))⁻¹ * ((Real.sqrt (dotProduct x x))⁻¹ * dotProduct x x) =
          ((Real.sqrt (dotProduct x x))⁻¹ * (Real.sqrt (dotProduct x x))⁻¹) *
            dotProduct x x by ring,
          ← mul_inv, Real.mul_self_sqrt hxpos.le, inv_mul_cancel₀ hxpos.ne']
    have hG1x : G1 x = W2 u := by simp [G1, hchi1, u]
    have horth : dotProduct x (G1 x) = 0 := by
      have hx_eq : x = Real.sqrt (dotProduct x x) • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hxpos).ne', one_smul]
      rw [hG1x, hx_eq, smul_dotProduct, smul_eq_mul, hW2_orth u hu, mul_zero]
    have hG1norm : 1 / 2 ≤ dotProduct (G1 x) (G1 x) := by rw [hG1x]; exact hW2_norm u hu
    have heq : (1 - s) • x + s • G1 x = s • c := by
      have h0 : (1 - s) • x + s • G1 x - s • c = 0 := by
        convert hH0 using 1; dsimp only [H]; rw [smul_sub]; abel
      exact sub_eq_zero.mp h0
    have hdot_eq := congrArg (fun v => dotProduct v v) heq
    have hlhs : dotProduct ((1 - s) • x + s • G1 x) ((1 - s) • x + s • G1 x) =
        (1 - s) ^ 2 * dotProduct x x + s ^ 2 * dotProduct (G1 x) (G1 x) := by
      have horth' : dotProduct (G1 x) x = 0 := by rw [dotProduct_comm, horth]
      rw [dotProduct_add, add_dotProduct, add_dotProduct]
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, horth, horth']
      ring
    have hrhs : dotProduct (s • c) (s • c) = s ^ 2 * dotProduct c c := by
      rw [dotProduct_smul, smul_dotProduct]; simp only [smul_eq_mul]; ring
    rw [hlhs, hrhs] at hdot_eq
    have hlo : (1 / 3 : ℝ) ≤ (1 - s) ^ 2 * dotProduct x x + s ^ 2 * dotProduct (G1 x) (G1 x) := by
      nlinarith [sq_nonneg (s - 2 / 3)]
    have hhi : s ^ 2 * dotProduct c c < 1 / 8 := by
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      nlinarith [dot_self_nonneg c]
    linarith
  have hdeg_eq := boxBdryDeg_eq_of_homotopy_ne_zero (n := 7)
    (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ)) (fun _ => by norm_num) hH_smooth hbdry_Hne
  have hH1 : (fun x => H x 1) = fun x => G1 x - c := by funext x; simp [H]
  have hH0 : (fun x => H x 0) = id := by funext x; simp [H]
  rw [hH1, hH0, boxBdryDeg_id] at hdeg_eq
  -- Zero count on F = G1 - c
  let F : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x => G1 x - c
  have hF_smooth : ContDiff ℝ 2 F := hG1_smooth.sub contDiff_const
  obtain ⟨Z, hZmem, hZdeg⟩ := box_regular_zero_count (n := 7)
    (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ)) (fun _ => by norm_num) hF_smooth
    (fun i y hy => by
      have h := hbdry_Hne i y 1 hy ⟨zero_le_one, le_rfl⟩
      simpa [H, F] using h)
    (fun x _ hFx => hc_reg x (sub_eq_zero.mp hFx))
  -- Antipodal symmetry of Z and sign of det DF
  have hF_even : ∀ x, F (-x) = F x := fun x => by simp [F, hG1_even]
  have hdet_even : ∀ p, (jacMat F (-p)).det = (jacMat F p).det := by
    intro p
    have hcomp : HasFDerivAt (fun x => F (-x))
        ((fderiv ℝ F (-p)).comp (-ContinuousLinearMap.id ℝ (Fin 8 → ℝ))) p :=
      (hF_smooth.differentiable (by simp) (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg
    have hcomp' : fderiv ℝ F p =
        (fderiv ℝ F (-p)).comp (-ContinuousLinearMap.id ℝ (Fin 8 → ℝ)) := by
      have heq : F = fun x => F (-x) := funext fun x => (hF_even x).symm
      conv_lhs => rw [heq]
      exact hcomp.fderiv
    have hjac_neg : jacMat F (-p) = - jacMat F p := by
      ext r k
      simp only [jacMat, Matrix.neg_apply, hcomp', ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.id_apply, map_neg, Pi.neg_apply, neg_neg]
    rw [hjac_neg, Matrix.det_neg, Fintype.card_fin]
    norm_num
  have hZ_ne0 : ∀ p ∈ Z, p ≠ 0 := by
    intro p hp h0
    subst h0
    have hF0 : F 0 = 0 := (hZmem 0).mp hp |>.2
    simp only [F, hG1_zero, zero_sub, neg_eq_zero] at hF0
    exact hc_ne0 hF0
  have hZ_neg : ∀ p ∈ Z, -p ∈ Z := by
    intro p hp
    rw [hZmem] at hp ⊢
    refine ⟨⟨fun i => by simp only [Pi.neg_apply]; linarith [hp.1.2 i],
             fun i => by simp only [Pi.neg_apply]; linarith [hp.1.1 i]⟩, ?_⟩
    rw [hF_even, hp.2]
  classical
  let Zpos : Finset (Fin 8 → ℝ) := Z.filter firstNonzeroPos
  let Zneg : Finset (Fin 8 → ℝ) := Zpos.image Neg.neg
  have hdisj : Disjoint Zpos Zneg := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1
    rw [Finset.mem_image] at hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    rw [Finset.mem_filter] at hq
    rcases firstNonzeroPos_xor (hZ_ne0 q hq.1) with ⟨_, hnot⟩ | ⟨hnot, _⟩
    · exact hnot hp1.2
    · exact hnot hq.2
  have hunion : Z = Zpos ∪ Zneg := by
    ext p
    simp only [Finset.mem_union, Zpos, Zneg, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hp
      rcases firstNonzeroPos_xor (hZ_ne0 p hp) with ⟨hpos, _⟩ | ⟨_, hneg⟩
      · exact Or.inl ⟨hp, hpos⟩
      · exact Or.inr ⟨-p, ⟨hZ_neg p hp, hneg⟩, neg_neg p⟩
    · rintro (⟨hp, _⟩ | ⟨q, ⟨hq, _⟩, rfl⟩)
      · exact hp
      · exact hZ_neg q hq
  let sgnZ : (Fin 8 → ℝ) → ℤ := fun p => if 0 < (jacMat F p).det then 1 else -1
  let K : ℤ := ∑ p ∈ Z, sgnZ p
  have hKeven : K = 2 * ∑ p ∈ Zpos, sgnZ p := by
    dsimp only [K]
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
    have hsum_eq : ∑ p ∈ Zpos, sgnZ (-p) = ∑ p ∈ Zpos, sgnZ p :=
      Finset.sum_congr rfl fun p _ => by simp [sgnZ, hdet_even p]
    rw [hsum_eq, two_mul]
  have hKreal : (K : ℝ) = ∑ p ∈ Z, if 0 < (jacMat F p).det then (1 : ℝ) else -1 := by
    dsimp only [K, sgnZ]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> norm_num
  have h1 : (K : ℝ) * degConst 7 = 1 * degConst 7 := by
    rw [hKreal, ← hZdeg, hdeg_eq, one_mul]
  have hK1 : (K : ℝ) = 1 := mul_right_cancel₀ (degConst_pos 7).ne' h1
  have hK1_int : K = 1 := by exact_mod_cast hK1
  omega

/-! ### From a Continuous Section of F(2, 9) → F(2, 3, 9) to S^7 or S^6 × S^1 -/

private lemma sphere_pathConnected {m : ℕ} (hm : 2 ≤ m) :
    IsPathConnected { u : Fin m → ℝ | dotProduct u u = 1 } := by
  let S : Set (Fin m → ℝ) := { u : Fin m → ℝ | dotProduct u u = 1 }
  let e0 : Fin m → ℝ := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin m → ℝ := Pi.single ⟨1, by omega⟩ 1
  have he0 : e0 ∈ S := by
    change dotProduct e0 e0 = 1
    simp [e0, dotProduct, Pi.single_apply]
  have he1 : e1 ∈ S := by
    change dotProduct e1 e1 = 1
    simp [e1, dotProduct, Pi.single_apply]
  have hjoin_of_ne_neg : ∀ u ∈ S, ∀ v ∈ S, u ≠ -v → JoinedIn S u v := by
    intro u hu v hv hne
    have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < dotProduct ((1 - t) • u + t • v) ((1 - t) • u + t • v) := by
      intro t ⟨ht0, ht1⟩
      by_contra hle
      have h0 : dotProduct ((1 - t) • u + t • v) ((1 - t) • u + t • v) = 0 :=
        le_antisymm (not_lt.mp hle) (dot_self_nonneg _)
      have hv0 : (1 - t) • u + t • v = 0 := by
        by_contra hnz; exact (dot_self_pos hnz).ne' h0
      have hdot_uv : dotProduct u v = -1 := by
        have ht_ne0 : t ≠ 0 := by
          intro ht; subst ht; simp at hv0; rw [hv0] at hu
          change dotProduct 0 0 = 1 at hu; simp at hu
        have ht_ne1 : 1 - t ≠ 0 := by
          intro ht; have : t = 1 := by linarith
          subst this; simp at hv0; rw [hv0] at hv
          change dotProduct 0 0 = 1 at hv; simp at hv
        have hdot1 : dotProduct ((1 - t) • u + t • v) u = 0 := by rw [hv0, zero_dotProduct]
        have hdot2 : dotProduct ((1 - t) • u + t • v) v = 0 := by rw [hv0, zero_dotProduct]
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          show dotProduct u u = 1 from hu, dotProduct_comm v u] at hdot1
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          show dotProduct v v = 1 from hv] at hdot2
        nlinarith
      have hsum0 : dotProduct (u + v) (u + v) = 0 := by
        rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm v u,
          show dotProduct u u = 1 from hu, show dotProduct v v = 1 from hv, hdot_uv]
        ring
      have huv0 : u + v = 0 := by
        by_contra hnz; exact (dot_self_pos hnz).ne' hsum0
      exact hne (eq_neg_of_add_eq_zero_left huv0)
    let γ : unitInterval → Fin m → ℝ := fun t =>
      let w := (1 - (t : ℝ)) • u + (t : ℝ) • v
      (Real.sqrt (dotProduct w w))⁻¹ • w
    have hγ_cont : Continuous γ := by
      have hw : Continuous (fun t : unitInterval => (1 - (t : ℝ)) • u + (t : ℝ) • v) :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      have hdot : Continuous (fun t : unitInterval =>
          dotProduct ((1 - (t : ℝ)) • u + (t : ℝ) • v) ((1 - (t : ℝ)) • u + (t : ℝ) • v)) :=
        continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hw).mul ((continuous_apply i).comp hw)
      exact ((Real.continuous_sqrt.comp hdot).inv₀ fun t =>
        (Real.sqrt_pos.mpr (hpos t t.2)).ne').smul hw
    refine ⟨{
      toFun := γ
      continuous_toFun := hγ_cont
      source' := by simp [γ, show dotProduct u u = 1 from hu]
      target' := by simp [γ, show dotProduct v v = 1 from hv] }, fun t => ?_⟩
    change dotProduct (γ t) (γ t) = 1
    dsimp only [γ]
    have hp := hpos t t.2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show (Real.sqrt _)⁻¹ * ((Real.sqrt _)⁻¹ * dotProduct _ _) =
        ((Real.sqrt _)⁻¹ * (Real.sqrt _)⁻¹) * dotProduct _ _ by ring,
        ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨e0, he0, fun u hu => ?_⟩
  by_cases h : u = -e0
  · subst h
    have h1 : JoinedIn S e0 e1 := hjoin_of_ne_neg e0 he0 e1 he1 (by
      intro heq; have := congrFun heq ⟨0, by omega⟩; simp [e0, e1] at this)
    have h2 : JoinedIn S e1 (-e0) := hjoin_of_ne_neg e1 he1 (-e0) (by
      change dotProduct (-e0) (-e0) = 1; simp [show dotProduct e0 e0 = 1 from he0]) (by
      intro heq; rw [neg_neg] at heq; have := congrFun heq ⟨0, by omega⟩; simp [e0, e1] at this)
    exact h1.trans h2
  · exact (hjoin_of_ne_neg u hu e0 he0 h).symm

private lemma continuousOn_two_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} (hA : IsClosed A) (hB : IsClosed B)
    {f : α → β} (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) :
    ContinuousOn f (A ∪ B) := by
  rw [continuousOn_iff_continuous_domRestrict] at hfA hfB ⊢
  rw [continuous_iff_isClosed]
  intro s hs
  have h1 : IsClosed (f ⁻¹' s ∩ A) := by
    have h := (continuous_iff_isClosed.mp hfA) s hs
    rw [isClosed_induced_iff] at h
    obtain ⟨t, ht, hteq⟩ := h
    have heq : f ⁻¹' s ∩ A = t ∩ A := by
      ext x; constructor
      · rintro ⟨hfx, hxA⟩
        have hx : (⟨x, hxA⟩ : A) ∈ A.domRestrict f ⁻¹' s := hfx
        rw [← hteq] at hx; exact ⟨hx, hxA⟩
      · rintro ⟨hxt, hxA⟩
        have hx : (⟨x, hxA⟩ : A) ∈ Subtype.val ⁻¹' t := hxt
        rw [hteq] at hx; exact ⟨hx, hxA⟩
    rw [heq]; exact ht.inter hA
  have h2 : IsClosed (f ⁻¹' s ∩ B) := by
    have h := (continuous_iff_isClosed.mp hfB) s hs
    rw [isClosed_induced_iff] at h
    obtain ⟨t, ht, hteq⟩ := h
    have heq : f ⁻¹' s ∩ B = t ∩ B := by
      ext x; constructor
      · rintro ⟨hfx, hxB⟩
        have hx : (⟨x, hxB⟩ : B) ∈ B.domRestrict f ⁻¹' s := hfx
        rw [← hteq] at hx; exact ⟨hx, hxB⟩
      · rintro ⟨hxt, hxB⟩
        have hx : (⟨x, hxB⟩ : B) ∈ Subtype.val ⁻¹' t := hxt
        rw [hteq] at hx; exact ⟨hx, hxB⟩
    rw [heq]; exact ht.inter hB
  rw [isClosed_induced_iff]
  refine ⟨(f ⁻¹' s ∩ A) ∪ (f ⁻¹' s ∩ B), h1.union h2, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_union, Set.mem_inter_iff]
  rcases hx with hxA | hxB
  · exact ⟨fun h => h.elim And.left And.left, fun h => Or.inl ⟨h, hxA⟩⟩
  · exact ⟨fun h => h.elim And.left And.left, fun h => Or.inr ⟨h, hxB⟩⟩

private lemma const_sign_of_isConnected {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsConnected S) {g : α → ℝ} (hg : ContinuousOn g S)
    (hval : ∀ x ∈ S, g x = 1 ∨ g x = -1) {x0 : α} (hx0 : x0 ∈ S) :
    ∀ x ∈ S, g x = g x0 := by
  have hconn : IsConnected (g '' S) := hS.image g hg
  have hsub : g '' S ⊆ ({1, -1} : Set ℝ) := by
    rintro _ ⟨x, hx, rfl⟩; exact hval x hx
  intro x hx
  by_contra hne
  have h1 : (1 : ℝ) ∈ g '' S ∧ (-1 : ℝ) ∈ g '' S := by
    rcases hval x hx with hx1 | hxm1 <;> rcases hval x0 hx0 with hx01 | hx0m1
    · exact absurd (hx1.trans hx01.symm) hne
    · exact ⟨⟨x, hx, hx1⟩, ⟨x0, hx0, hx0m1⟩⟩
    · exact ⟨⟨x0, hx0, hx01⟩, ⟨x, hx, hxm1⟩⟩
    · exact absurd (hxm1.trans hx0m1.symm) hne
  have h0 : (0 : ℝ) ∈ g '' S :=
    hconn.isPreconnected.Icc_subset h1.2 h1.1 ⟨by norm_num, by norm_num⟩
  rcases hsub h0 with h | h <;> norm_num at h

private lemma unit_vec_eq_sign_smul {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsSubspaceProj n 1 P) {u v : Fin n → ℝ}
    (hu1 : dotProduct u u = 1) (hPu : P.mulVec u = u)
    (hv1 : dotProduct v v = 1) (hPv : P.mulVec v = v) :
    (dotProduct u v = 1 ∧ u = v) ∨ (dotProduct u v = -1 ∧ u = -v) := by
  obtain ⟨_, _, hRank⟩ := hP
  have hu_mem : u ∈ LinearMap.range P.mulVecLin := ⟨u, hPu⟩
  have hv_mem : v ∈ LinearMap.range P.mulVecLin := ⟨v, hPv⟩
  have hv_ne : v ≠ 0 := by intro h; rw [h, zero_dotProduct] at hv1; norm_num at hv1
  have hspan : Submodule.span ℝ ({v} : Set (Fin n → ℝ)) = LinearMap.range P.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hv_mem
    · rw [finrank_span_singleton hv_ne, hRank]
  rw [← hspan, Submodule.mem_span_singleton] at hu_mem
  obtain ⟨c, rfl⟩ := hu_mem
  have hc2 : c ^ 2 = 1 := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hv1] at hu1
    nlinarith
  have hcs : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc2
  rcases hcs with rfl | rfl
  · left; simp [hv1]
  · right; simp [hv1]

private def P2Mat (u v : Fin 9 → ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  rank1Proj u + rank1Proj v

private lemma P2Mat_apply (u v : Fin 9 → ℝ) (i j : Fin 9) :
    P2Mat u v i j = u i * u j + v i * v j := by
  simp [P2Mat, rank1Proj, Matrix.vecMulVec_apply]

private lemma P2Mat_isSubspaceProj {u v : Fin 9 → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) :
    IsSubspaceProj 9 2 (P2Mat u v) := by
  have hvu : dotProduct v u = 0 := by rw [dotProduct_comm, huv]
  refine ⟨?_, ?_, ?_⟩
  · simp [P2Mat, Matrix.transpose_add, rank1Proj_transpose]
  · simp only [P2Mat, Matrix.add_mul, Matrix.mul_add, rank1Proj_mul, hu, hv, huv, hvu,
      one_smul, zero_smul, add_zero, zero_add]
    rfl
  · have hrange : LinearMap.range (P2Mat u v).mulVecLin =
        Submodule.span ℝ ({u, v} : Set (Fin 9 → ℝ)) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change (P2Mat u v).mulVec x ∈ Submodule.span ℝ {u, v}
        simp only [P2Mat, Matrix.add_mulVec, rank1Proj_mulVec]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rw [Submodule.span_le]
        intro w hw
        rcases hw with rfl | rfl
        · refine ⟨w, ?_⟩
          change (P2Mat w v).mulVec w = w
          simp [P2Mat, Matrix.add_mulVec, rank1Proj_mulVec, hu, hvu]
        · refine ⟨w, ?_⟩
          change (P2Mat u w).mulVec w = w
          simp [P2Mat, Matrix.add_mulVec, rank1Proj_mulVec, hv, huv]
    rw [hrange]
    have hli : LinearIndependent ℝ ![u, v] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : dotProduct u (∑ i : Fin 2, c i • ![u, v] i) = 0 := by rw [hc, dotProduct_zero]
      have h2 : dotProduct v (∑ i : Fin 2, c i • ![u, v] i) = 0 := by rw [hc, dotProduct_zero]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hu, hv, huv, hvu, mul_one, mul_zero,
        add_zero, zero_add] at h1 h2
      intro i; fin_cases i <;> assumption
    have hset : ({u, v} : Set (Fin 9 → ℝ)) = Set.range ![u, v] := by
      ext w; simp [eq_comm, or_comm]
    rw [hset, finrank_span_eq_card hli, Fintype.card_fin]

private lemma P2Mat_rot_eq (u v : Fin 9 → ℝ) (r : ℝ) :
    P2Mat (Real.cos r • u + Real.sin r • v) (-Real.sin r • u + Real.cos r • v) = P2Mat u v := by
  ext i j
  simp only [P2Mat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (Real.cos r * u i + Real.sin r * v i) * (Real.cos r * u j + Real.sin r * v j) +
        (-Real.sin r * u i + Real.cos r * v i) * (-Real.sin r * u j + Real.cos r * v j)
      = (Real.sin r ^ 2 + Real.cos r ^ 2) * (u i * u j + v i * v j) := by ring
    _ = u i * u j + v i * v j := by rw [Real.sin_sq_add_cos_sq, one_mul]

private lemma LProj_of_section_props
    {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s)
    {u v : Fin 9 → ℝ} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1)
    (huv : dotProduct u v = 0)
    (F : FlagManifold 9 {2, 9})
    (hF2 : F.1 ⟨2, by simp⟩ = P2Mat u v) :
    let L := (s F).1 ⟨3, by simp⟩ - P2Mat u v
    IsSubspaceProj 9 1 L ∧ L.mulVec u = 0 ∧ L.mulVec v = 0 := by
  dsimp only
  have hsec2 : (s F).1 ⟨2, by simp⟩ = P2Mat u v := by
    have := congrArg (fun G : FlagManifold 9 {2, 9} => G.1 ⟨2, by simp⟩) (hs.2 F)
    simpa [forgetProj, hF2] using this
  let P3 := (s F).1 ⟨3, by simp⟩
  let P2 := P2Mat u v
  have hP3 : IsSubspaceProj 9 3 P3 := (s F).2.1 ⟨3, by simp⟩
  have hP2 : IsSubspaceProj 9 2 P2 := P2Mat_isSubspaceProj hu hv huv
  have hnest : P3 * P2 = P2 := by
    have := (s F).2.2 ⟨2, by simp⟩ ⟨3, by simp⟩ (by norm_num)
    simpa [P3, P2, hsec2] using this
  have hnest' : P2 * P3 = P2 := by
    have := congrArg Matrix.transpose hnest
    rw [Matrix.transpose_mul, hP2.1, hP3.1] at this
    exact this
  have hsym : (P3 - P2).transpose = P3 - P2 := by
    rw [Matrix.transpose_sub, hP3.1, hP2.1]
  have hidem : (P3 - P2) * (P3 - P2) = P3 - P2 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP3.2.1, hP2.2.1, hnest, hnest']
    abel
  have hLP2 : (P3 - P2) * P2 = 0 := by
    rw [Matrix.sub_mul, hnest, hP2.2.1, sub_self]
  have hvu : dotProduct v u = 0 := by rw [dotProduct_comm, huv]
  have hP2u : P2.mulVec u = u := by
    simp [P2, P2Mat, Matrix.add_mulVec, rank1Proj_mulVec, hu, hvu]
  have hP2v : P2.mulVec v = v := by
    simp [P2, P2Mat, Matrix.add_mulVec, rank1Proj_mulVec, hv, huv]
  have hLu : (P3 - P2).mulVec u = 0 := by
    rw [← hP2u, Matrix.mulVec_mulVec, hLP2, Matrix.zero_mulVec]
  have hLv : (P3 - P2).mulVec v = 0 := by
    rw [← hP2v, Matrix.mulVec_mulVec, hLP2, Matrix.zero_mulVec]
  have hrank : Module.finrank ℝ (LinearMap.range (P3 - P2).mulVecLin) = 1 := by
    have hsup : LinearMap.range P2.mulVecLin ⊔ LinearMap.range (P3 - P2).mulVecLin =
        LinearMap.range P3.mulVecLin := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rintro _ ⟨x, rfl⟩
          refine ⟨P2.mulVec x, ?_⟩
          change P3.mulVec (P2.mulVec x) = P2.mulVec x
          rw [Matrix.mulVec_mulVec, hnest]
        · rintro _ ⟨x, rfl⟩
          refine ⟨(P3 - P2).mulVec x, ?_⟩
          change P3.mulVec ((P3 - P2).mulVec x) = (P3 - P2).mulVec x
          rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hP3.2.1, hnest]
      · rintro _ ⟨x, rfl⟩
        have hsum : P3.mulVec x = P2.mulVec x + (P3 - P2).mulVec x := by
          rw [Matrix.sub_mulVec]; abel
        change P3.mulVec x ∈ _
        rw [hsum]
        exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hinf : LinearMap.range P2.mulVecLin ⊓ LinearMap.range (P3 - P2).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      change (P3 - P2).mulVec y = P2.mulVec x at hy
      have h1 : (P3 - P2).mulVec (P2.mulVec x) = P2.mulVec x := by
        rw [← hy, Matrix.mulVec_mulVec, hidem]
      rw [Matrix.mulVec_mulVec, hLP2, Matrix.zero_mulVec] at h1
      exact h1.symm
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range P2.mulVecLin) (LinearMap.range (P3 - P2).mulVecLin)
    rw [hsup, hinf, finrank_bot, add_zero, hP3.2.2, hP2.2.2] at hdim
    omega
  exact ⟨⟨hsym, hidem, hrank⟩, hLu, hLv⟩

private lemma one_isSubspaceProj9 : IsSubspaceProj 9 9 (1 : Matrix (Fin 9) (Fin 9) ℝ) := by
  refine ⟨Matrix.transpose_one, one_mul 1, ?_⟩
  have hr : LinearMap.range (1 : Matrix (Fin 9) (Fin 9) ℝ).mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro x _; exact ⟨x, by simp⟩
  rw [hr, finrank_top, Module.finrank_fin_fun]

private def Ortho9 : Set ((Fin 9 → ℝ) × (Fin 9 → ℝ)) :=
  { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 ∧ dotProduct p.1 p.2 = 0 }

private def mkFlag29 (p : Ortho9) : FlagManifold 9 {2, 9} :=
  ⟨fun k => if k.1 = 2 then P2Mat p.1.1 p.1.2 else 1,
   ⟨fun k => by
      by_cases hk : k.1 = 2
      · simp only [hk, ↓reduceIte]
        exact P2Mat_isSubspaceProj p.2.1 p.2.2.1 p.2.2.2
      · have hk9 : k.1 = 9 := by
          rcases Finset.mem_insert.mp k.2 with h2 | h9
          · exact absurd h2 hk
          · exact Finset.mem_singleton.mp h9
        simp only [hk, ↓reduceIte, hk9]; exact one_isSubspaceProj9,
    fun j k hjk => by
      by_cases hj : j.1 = 2 <;> by_cases hk : k.1 = 2
      · simp only [hj, hk, ↓reduceIte]
        exact (P2Mat_isSubspaceProj p.2.1 p.2.2.1 p.2.2.2).2.1
      · simp [hj, hk]
      · have hj9 : j.1 = 9 := by
          rcases Finset.mem_insert.mp j.2 with h2 | h9
          · exact absurd h2 hj
          · exact Finset.mem_singleton.mp h9
        have hk2 : k.1 = 2 := hk
        omega
      · simp [hj, hk]⟩⟩

private lemma continuous_mkFlag29 : Continuous mkFlag29 := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  by_cases hk : k.1 = 2
  · simp only [hk, ↓reduceIte]
    have h1 : Continuous (fun p : Ortho9 => p.1.1) := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun p : Ortho9 => p.1.2) := continuous_snd.comp continuous_subtype_val
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun p : Ortho9 => P2Mat p.1.1 p.1.2 i j) =
        fun p : Ortho9 => p.1.1 i * p.1.1 j + p.1.2 i * p.1.2 j :=
      funext fun p => P2Mat_apply p.1.1 p.1.2 i j
    rw [heq]
    exact (((continuous_apply i).comp h1).mul ((continuous_apply j).comp h1)).add
      (((continuous_apply i).comp h2).mul ((continuous_apply j).comp h2))
  · simp only [hk, ↓reduceIte]; exact continuous_const

private def Lsub9 (s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}) (p : Ortho9) :
    Matrix (Fin 9) (Fin 9) ℝ :=
  (s (mkFlag29 p)).1 ⟨3, by simp⟩ - P2Mat p.1.1 p.1.2

private lemma continuous_Lsub9 {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s) : Continuous (Lsub9 s) := by
  have h1 : Continuous (fun p : Ortho9 => (s (mkFlag29 p)).1 ⟨3, by simp⟩) :=
    (continuous_apply (⟨3, by simp⟩ : ({2, 3, 9} : Finset ℕ))).comp
      (continuous_subtype_val.comp (hs.1.comp continuous_mkFlag29))
  have h2 : Continuous (fun p : Ortho9 => P2Mat p.1.1 p.1.2) := by
    have ha : Continuous (fun p : Ortho9 => p.1.1) := continuous_fst.comp continuous_subtype_val
    have hb : Continuous (fun p : Ortho9 => p.1.2) := continuous_snd.comp continuous_subtype_val
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have heq : (fun p : Ortho9 => P2Mat p.1.1 p.1.2 i j) =
        fun p : Ortho9 => p.1.1 i * p.1.1 j + p.1.2 i * p.1.2 j :=
      funext fun p => P2Mat_apply p.1.1 p.1.2 i j
    rw [heq]
    exact (((continuous_apply i).comp ha).mul ((continuous_apply j).comp ha)).add
      (((continuous_apply i).comp hb).mul ((continuous_apply j).comp hb))
  exact h1.sub h2

private lemma Lsub9_eq_of_P2 (s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9})
    (p q : Ortho9) (hP2 : P2Mat p.1.1 p.1.2 = P2Mat q.1.1 q.1.2) :
    Lsub9 s p = Lsub9 s q := by
  have hF : mkFlag29 p = mkFlag29 q := by
    apply Subtype.ext; ext k i j
    by_cases hk : k.1 = 2 <;> simp [mkFlag29, hk, hP2]
  simp [Lsub9, hF, hP2]

private lemma Lsub9_props {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s) (p : Ortho9) :
    IsSubspaceProj 9 1 (Lsub9 s p) ∧ (Lsub9 s p).mulVec p.1.1 = 0 ∧ (Lsub9 s p).mulVec p.1.2 = 0 :=
  LProj_of_section_props hs p.2.1 p.2.2.1 p.2.2.2 (mkFlag29 p) (by simp [mkFlag29])

private noncomputable def LOf9 (s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9})
    {m : ℕ} (γ : (Fin m → ℝ) → (Fin 9 → ℝ) × (Fin 9 → ℝ)) (x : Fin m → ℝ) :
    Matrix (Fin 9) (Fin 9) ℝ := by
  classical
  exact if h : γ x ∈ Ortho9 then Lsub9 s ⟨γ x, h⟩ else 0

private lemma LOf9_of_mem (s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9})
    {m : ℕ} (γ : (Fin m → ℝ) → (Fin 9 → ℝ) × (Fin 9 → ℝ)) {x : Fin m → ℝ}
    (hx : γ x ∈ Ortho9) : LOf9 s γ x = Lsub9 s ⟨γ x, hx⟩ := by
  classical
  simp [LOf9, hx]

private lemma continuousOn_LOf9 {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s) {m : ℕ} {K : Set (Fin m → ℝ)}
    (γ : (Fin m → ℝ) → (Fin 9 → ℝ) × (Fin 9 → ℝ))
    (hγ : ContinuousOn γ K) (hmem : ∀ x ∈ K, γ x ∈ Ortho9) :
    ContinuousOn (LOf9 s γ) K := by
  rw [continuousOn_iff_continuous_domRestrict] at hγ ⊢
  have heq : K.domRestrict (LOf9 s γ) =
      fun x : K => Lsub9 s ⟨K.domRestrict γ x, hmem x.1 x.2⟩ := by
    funext x
    exact LOf9_of_mem s γ (hmem x.1 x.2)
  rw [heq]
  exact (continuous_Lsub9 hs).comp (Continuous.subtype_mk hγ _)

private def e9 (k : Fin 9) : Fin 9 → ℝ := Pi.single k 1

private lemma e9_dot (a b : Fin 9) : dotProduct (e9 a) (e9 b) = if a = b then 1 else 0 := by
  simp only [e9, dotProduct, Pi.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : k = a
    · subst hka; simp [hab]
    · simp [hka]

private noncomputable def γRect9 (p : Fin 2 → ℝ) : (Fin 9 → ℝ) × (Fin 9 → ℝ) :=
  let t := p 0; let r := p 1
  (Real.cos (Real.pi * t) • (Real.cos r • e9 6 + Real.sin r • e9 8) +
   Real.sin (Real.pi * t) • (Real.cos r • e9 0 + Real.sin r • e9 7),
   -Real.sin r • e9 6 + Real.cos r • e9 8)

private lemma γRect9_ortho (p : Fin 2 → ℝ) : γRect9 p ∈ Ortho9 := by
  set t := p 0; set r := p 1
  have hct := Real.sin_sq_add_cos_sq (Real.pi * t)
  have hcr := Real.sin_sq_add_cos_sq r
  have h68 : dotProduct (e9 6) (e9 8) = 0 := by rw [e9_dot]; simp
  have h86 : dotProduct (e9 8) (e9 6) = 0 := by rw [e9_dot]; simp
  have h60 : dotProduct (e9 6) (e9 0) = 0 := by rw [e9_dot]; simp
  have h06 : dotProduct (e9 0) (e9 6) = 0 := by rw [e9_dot]; simp
  have h67 : dotProduct (e9 6) (e9 7) = 0 := by rw [e9_dot]; simp
  have h76 : dotProduct (e9 7) (e9 6) = 0 := by rw [e9_dot]; simp
  have h80 : dotProduct (e9 8) (e9 0) = 0 := by rw [e9_dot]; simp
  have h08 : dotProduct (e9 0) (e9 8) = 0 := by rw [e9_dot]; simp
  have h87 : dotProduct (e9 8) (e9 7) = 0 := by rw [e9_dot]; simp
  have h78 : dotProduct (e9 7) (e9 8) = 0 := by rw [e9_dot]; simp
  have h07 : dotProduct (e9 0) (e9 7) = 0 := by rw [e9_dot]; simp
  have h70 : dotProduct (e9 7) (e9 0) = 0 := by rw [e9_dot]; simp
  have h66 : dotProduct (e9 6) (e9 6) = 1 := by rw [e9_dot]; simp
  have h88 : dotProduct (e9 8) (e9 8) = 1 := by rw [e9_dot]; simp
  have h00 : dotProduct (e9 0) (e9 0) = 1 := by rw [e9_dot]; simp
  have h77 : dotProduct (e9 7) (e9 7) = 1 := by rw [e9_dot]; simp
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [γRect9, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_neg, neg_dotProduct, smul_eq_mul, h68, h86, h60, h06, h67, h76, h80, h08,
      h87, h78, h07, h70, h66, h88, h00, h77]
    nlinarith

private lemma γRect9_P2_0 (r : ℝ) :
    P2Mat (γRect9 ![0, r]).1 (γRect9 ![0, r]).2 = P2Mat (e9 6) (e9 8) := by
  simpa [γRect9] using P2Mat_rot_eq (e9 6) (e9 8) r

private lemma γRect9_P2_1 (r : ℝ) :
    P2Mat (γRect9 ![1, r]).1 (γRect9 ![1, r]).2 = P2Mat (e9 6) (e9 8) := by
  have h1 : (γRect9 ![1, r]).1 = -(Real.cos r • e9 6 + Real.sin r • e9 8) := by
    simp [γRect9, Real.cos_pi, Real.sin_pi]; abel
  have h2 : (γRect9 ![1, r]).2 = -Real.sin r • e9 6 + Real.cos r • e9 8 := by simp [γRect9]
  rw [h1, h2]
  have hneg : P2Mat (-(Real.cos r • e9 6 + Real.sin r • e9 8))
      (-Real.sin r • e9 6 + Real.cos r • e9 8) =
      P2Mat (Real.cos r • e9 6 + Real.sin r • e9 8) (-Real.sin r • e9 6 + Real.cos r • e9 8) := by
    ext i j; simp [P2Mat_apply]; ring
  rw [hneg, P2Mat_rot_eq]

private lemma rect_homotopy_lift {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s) :
    ∃ wRect : (Fin 2 → ℝ) → (Fin 9 → ℝ),
      ContinuousOn wRect (Set.Icc ![0, 0] ![1, Real.pi / 2]) ∧
      (∀ p ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, Real.pi / 2],
        dotProduct (wRect p) (wRect p) = 1 ∧ (LOf9 s γRect9 p).mulVec (wRect p) = wRect p) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), wRect ![0, r] = wRect ![0, 0]) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), wRect ![1, r] = wRect ![1, 0]) ∧
      (wRect ![1, 0] = wRect ![0, 0] ∨ wRect ![1, 0] = -wRect ![0, 0]) := by
  have hγRect_cont : Continuous γRect9 := by
    have ht : Continuous (fun p : Fin 2 → ℝ => p 0) := continuous_apply 0
    have hr : Continuous (fun p : Fin 2 → ℝ => p 1) := continuous_apply 1
    refine Continuous.prodMk ?_ ?_
    · exact ((Real.continuous_cos.comp (continuous_const.mul ht)).smul
        (((Real.continuous_cos.comp hr).smul continuous_const).add
         ((Real.continuous_sin.comp hr).smul continuous_const))).add
        ((Real.continuous_sin.comp (continuous_const.mul ht)).smul
        (((Real.continuous_cos.comp hr).smul continuous_const).add
         ((Real.continuous_sin.comp hr).smul continuous_const)))
    · exact (((Real.continuous_sin.comp hr).neg).smul continuous_const).add
        ((Real.continuous_cos.comp hr).smul continuous_const)
  let Krect : Set (Fin 2 → ℝ) := Set.Icc ![0, 0] ![1, Real.pi / 2]
  have hpi2 : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have h00_rect : (![0, 0] : Fin 2 → ℝ) ∈ Krect :=
    ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [hpi2]⟩
  obtain ⟨wRect, hwRect_cont, hwRect_prop⟩ := lift_rank1_proj_convex
    isCompact_Icc (convex_Icc _ _) h00_rect
    (continuousOn_LOf9 hs γRect9 hγRect_cont.continuousOn (fun p _ => γRect9_ortho p))
    (fun p _ => by rw [LOf9_of_mem s γRect9 (γRect9_ortho p)]; exact (Lsub9_props hs _).1)
  have hconst_side : ∀ c : ℝ, c = 0 ∨ c = 1 →
      ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), wRect ![c, r] = wRect ![c, 0] := by
    intro c hc
    have hmem : ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), (![c, r] : Fin 2 → ℝ) ∈ Krect := fun r hr =>
      ⟨fun i => by fin_cases i; rcases hc with rfl | rfl <;> norm_num; exact hr.1,
       fun i => by fin_cases i; rcases hc with rfl | rfl <;> norm_num; exact hr.2⟩
    have hc0 : (![c, 0] : Fin 2 → ℝ) ∈ Krect := hmem 0 ⟨le_rfl, hpi2⟩
    have hLeq : ∀ r, LOf9 s γRect9 ![c, r] = LOf9 s γRect9 ![c, 0] := by
      intro r
      rw [LOf9_of_mem s γRect9 (γRect9_ortho _), LOf9_of_mem s γRect9 (γRect9_ortho _)]
      apply Lsub9_eq_of_P2
      rcases hc with rfl | rfl
      · rw [γRect9_P2_0, γRect9_P2_0]
      · rw [γRect9_P2_1, γRect9_P2_1]
    have hP : IsSubspaceProj 9 1 (LOf9 s γRect9 ![c, 0]) := by
      rw [LOf9_of_mem s γRect9 (γRect9_ortho _)]; exact (Lsub9_props hs _).1
    have hdot_cont : ContinuousOn (fun r : ℝ => dotProduct (wRect ![c, r]) (wRect ![c, 0]))
        (Set.Icc 0 (Real.pi / 2)) := by
      have hpath : ContinuousOn (fun r : ℝ => (![c, r] : Fin 2 → ℝ)) (Set.Icc 0 (Real.pi / 2)) :=
        (continuous_pi fun i => by
          fin_cases i; exact continuous_const; exact continuous_id).continuousOn
      exact continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn (hwRect_cont.comp hpath hmem)).mul
          continuousOn_const
    have hdot_val : ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        dotProduct (wRect ![c, r]) (wRect ![c, 0]) = 1 ∨
        dotProduct (wRect ![c, r]) (wRect ![c, 0]) = -1 := by
      intro r hr
      have hp1 := hwRect_prop ![c, r] (hmem r hr)
      have hp0 := hwRect_prop ![c, 0] hc0
      rw [hLeq r] at hp1
      rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp0.1 hp0.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    intro r hr
    have h1 := const_sign_of_isConnected (isConnected_Icc hpi2) hdot_cont hdot_val
      ⟨le_rfl, hpi2⟩ r hr
    rw [(hwRect_prop ![c, 0] hc0).1] at h1
    have hp1 := hwRect_prop ![c, r] (hmem r hr)
    have hp0 := hwRect_prop ![c, 0] hc0
    rw [hLeq r] at hp1
    rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp0.1 hp0.2 with ⟨_, heq⟩ | ⟨hneg, _⟩
    · exact heq
    · linarith
  have h10_rect : (![1, 0] : Fin 2 → ℝ) ∈ Krect :=
    ⟨fun i => by fin_cases i; norm_num; exact le_rfl,
     fun i => by fin_cases i; norm_num; exact hpi2⟩
  have hLeq10 : LOf9 s γRect9 ![1, 0] = LOf9 s γRect9 ![0, 0] := by
    rw [LOf9_of_mem s γRect9 (γRect9_ortho _), LOf9_of_mem s γRect9 (γRect9_ortho _)]
    exact Lsub9_eq_of_P2 s _ _ (by rw [γRect9_P2_1, γRect9_P2_0])
  have hP00 : IsSubspaceProj 9 1 (LOf9 s γRect9 ![0, 0]) := by
    rw [LOf9_of_mem s γRect9 (γRect9_ortho _)]; exact (Lsub9_props hs _).1
  have hp10 := hwRect_prop ![1, 0] h10_rect
  rw [hLeq10] at hp10
  have hp00 := hwRect_prop ![0, 0] h00_rect
  refine ⟨wRect, hwRect_cont, hwRect_prop, hconst_side 0 (Or.inl rfl),
    hconst_side 1 (Or.inr rfl), ?_⟩
  rcases unit_vec_eq_sign_smul hP00 hp10.1 hp10.2 hp00.1 hp00.2 with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

private lemma section_case_pos {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s)
    {wRect : (Fin 2 → ℝ) → (Fin 9 → ℝ)}
    (hwRect_cont : ContinuousOn wRect (Set.Icc ![0, 0] ![1, Real.pi / 2]))
    (hwRect_prop : ∀ p ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, Real.pi / 2],
      dotProduct (wRect p) (wRect p) = 1 ∧ (LOf9 s γRect9 p).mulVec (wRect p) = wRect p)
    (hε_pos : wRect ![1, 0] = wRect ![0, 0]) :
    ∃ W : (Fin 8 → ℝ) → (Fin 8 → ℝ),
      ContinuousOn W { u : Fin 8 → ℝ | dotProduct u u = 1 } ∧
      (∀ u, dotProduct u u = 1 → W (-u) = W u) ∧
      (∀ u, dotProduct u u = 1 → dotProduct u (W u) = 0) ∧
      (∀ u, dotProduct u u = 1 → dotProduct (W u) (W u) = 1) := by
  have hpi2 : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let D7 : Set (Fin 7 → ℝ) := { y | dotProduct y y ≤ 1 }
  have hD7_closed : IsClosed D7 :=
    isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  have hD7_bdd : Bornology.IsBounded D7 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 7 → ℝ)]
    refine ⟨1, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 := Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
    change y i * y i ≤ dotProduct y y at h1
    have hsq : (y i) ^ 2 ≤ 1 := by nlinarith [show dotProduct y y ≤ 1 from hy]
    rw [Real.norm_eq_abs]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  have hD7_comp : IsCompact D7 := Metric.isCompact_of_isClosed_isBounded hD7_closed hD7_bdd
  have hD7_conv : Convex ℝ D7 := by
    intro x hx y hy a b ha hb hab
    change dotProduct (a • x + b • y) (a • x + b • y) ≤ 1
    have hcs : 2 * dotProduct x y ≤ dotProduct x x + dotProduct y y := by
      have h0 : 0 ≤ dotProduct (x - y) (x - y) := dot_self_nonneg _
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm y x] at h0; linarith
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_comm y x]
    simp only [smul_eq_mul]
    have hx' : dotProduct x x ≤ 1 := hx
    have hy' : dotProduct y y ≤ 1 := hy
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  let hemi7 : (Fin 7 → ℝ) → (Fin 8 → ℝ) := fun y =>
    Fin.snoc y (Real.sqrt (1 - dotProduct y y))
  let γ7 : (Fin 7 → ℝ) → (Fin 9 → ℝ) × (Fin 9 → ℝ) := fun y =>
    (Fin.snoc (hemi7 y) 0, e9 8)
  have hhemi7_dot : ∀ y ∈ D7, dotProduct (hemi7 y) (hemi7 y) = 1 := by
    intro y hy
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [hemi7, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Real.mul_self_sqrt (by linarith [show dotProduct y y ≤ 1 from hy])]
    change dotProduct y y + (1 - dotProduct y y) = 1; ring
  have hγ7_ortho : ∀ y ∈ D7, γ7 y ∈ Ortho9 := by
    intro y hy
    refine ⟨?_, by rw [e9_dot]; norm_num, ?_⟩
    · dsimp only [γ7]
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
      exact hhemi7_dot y hy
    · dsimp only [γ7]
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, e9, Pi.single_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : k.castSucc ≠ (8 : Fin 9) := Fin.castSucc_ne_last k
      simp [hk]
  have hγ7_cont : Continuous γ7 := by
    have hdot : Continuous (fun y : Fin 7 → ℝ => dotProduct y y) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    have hh : Continuous hemi7 := by
      refine continuous_pi fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [hemi7, Fin.snoc_last]
        exact Real.continuous_sqrt.comp (continuous_const.sub hdot)
      · simp only [hemi7, Fin.snoc_castSucc]; exact continuous_apply j
    refine Continuous.prodMk ?_ continuous_const
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact continuous_const
    · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp hh
  obtain ⟨w7, hw7_cont, hw7_prop⟩ := lift_rank1_proj_convex hD7_comp hD7_conv
    (show (0 : Fin 7 → ℝ) ∈ D7 by simp [D7])
    (continuousOn_LOf9 hs γ7 hγ7_cont.continuousOn hγ7_ortho)
    (fun y hy => by rw [LOf9_of_mem s γ7 (hγ7_ortho y hy)]; exact (Lsub9_props hs _).1)
  let Whalf : (Fin 7 → ℝ) → (Fin 8 → ℝ) := fun y k => w7 y k.castSucc
  have hWhalf_cont : ContinuousOn Whalf D7 :=
    continuousOn_pi.mpr fun k => (continuous_apply k.castSucc).comp_continuousOn hw7_cont
  have hw7_last : ∀ y ∈ D7, w7 y 8 = 0 := by
    intro y hy
    have hP := hw7_prop y hy
    have hLv : (LOf9 s γ7 y).mulVec (e9 8) = 0 := by
      rw [LOf9_of_mem s γ7 (hγ7_ortho y hy)]; exact (Lsub9_props hs _).2.2
    have hsym : (LOf9 s γ7 y).transpose = LOf9 s γ7 y := by
      rw [LOf9_of_mem s γ7 (hγ7_ortho y hy)]; exact (Lsub9_props hs _).1.1
    have h0 : dotProduct (e9 8) (w7 y) = 0 := by
      rw [← hP.2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hLv, zero_dotProduct]
    simpa [e9, dotProduct, Pi.single_apply] using h0
  have hWhalf_unit : ∀ y ∈ D7, dotProduct (Whalf y) (Whalf y) = 1 := by
    intro y hy
    have h1 := (hw7_prop y hy).1
    have hlast : Fin.last 8 = (8 : Fin 9) := rfl
    rw [dotProduct, Fin.sum_univ_castSucc, hlast, hw7_last y hy, mul_zero, add_zero] at h1
    exact h1
  have hWhalf_orth : ∀ y ∈ D7, dotProduct (hemi7 y) (Whalf y) = 0 := by
    intro y hy
    have hP := hw7_prop y hy
    have hLu : (LOf9 s γ7 y).mulVec (Fin.snoc (hemi7 y) 0) = 0 := by
      rw [LOf9_of_mem s γ7 (hγ7_ortho y hy)]; exact (Lsub9_props hs _).2.1
    have hsym : (LOf9 s γ7 y).transpose = LOf9 s γ7 y := by
      rw [LOf9_of_mem s γ7 (hγ7_ortho y hy)]; exact (Lsub9_props hs _).1.1
    have h0 : dotProduct (Fin.snoc (hemi7 y) 0) (w7 y) = 0 := by
      rw [← hP.2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hLu, zero_dotProduct]
    rw [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul, add_zero] at h0
    simpa [Whalf, dotProduct] using h0
  -- Compare with r = 0 path on S^6
  let S6 : Set (Fin 7 → ℝ) := { y | dotProduct y y = 1 }
  have hS6_sub : S6 ⊆ D7 := fun y hy => le_of_eq hy
  let yPath : ℝ → (Fin 7 → ℝ) := fun t =>
    Real.cos (Real.pi * t) • Pi.single 6 1 + Real.sin (Real.pi * t) • Pi.single 0 1
  have hyPath_S6 : ∀ t : ℝ, yPath t ∈ S6 := by
    intro t
    change dotProduct (yPath t) (yPath t) = 1
    rw [dotProduct, Fin.sum_univ_seven]
    simp [yPath, Pi.single_apply]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hγ7_path : ∀ t : ℝ, γ7 (yPath t) = γRect9 ![t, 0] := by
    intro t
    refine Prod.ext ?_ (by simp [γ7, γRect9, e9])
    have hlast8 : Fin.last 8 = (8 : Fin 9) := rfl
    have hlast7 : Fin.last 7 = (7 : Fin 8) := rfl
    have hsq : Real.sqrt (1 - dotProduct (yPath t) (yPath t)) = 0 := by
      rw [show dotProduct (yPath t) (yPath t) = 1 from hyPath_S6 t, sub_self, Real.sqrt_zero]
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · dsimp only [γ7, γRect9]
      rw [Fin.snoc_last, hlast8]
      simp [e9]
    · refine Fin.lastCases ?_ (fun m => ?_) j
      · have h7c : (Fin.last 7 : Fin 8).castSucc = (7 : Fin 9) := rfl
        dsimp only [γ7, γRect9, hemi7]
        rw [Fin.snoc_castSucc, Fin.snoc_last, hsq, h7c]
        simp [e9]
      · dsimp only [γ7, γRect9, hemi7]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        fin_cases m <;> simp [yPath, e9, Pi.single_apply]
  have hw7_at_e6 : dotProduct (w7 (-(Pi.single 6 1 : Fin 7 → ℝ))) (w7 (Pi.single 6 1)) = 1 := by
    have hrect_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (![t, 0] : Fin 2 → ℝ) ∈ Set.Icc ![0, 0] ![1, Real.pi / 2] :=
      fun t ht => ⟨fun i => by fin_cases i; exact ht.1; exact le_rfl,
        fun i => by fin_cases i; exact ht.2; exact hpi2⟩
    have hpath_cont : ContinuousOn yPath (Set.Icc 0 1) :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
       ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul
         continuous_const)).continuousOn
    have hrect_cont : ContinuousOn (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (Set.Icc 0 1) :=
      (continuous_pi fun i => by
        fin_cases i; exact continuous_id; exact continuous_const).continuousOn
    have hdot_cont : ContinuousOn (fun t : ℝ => dotProduct (w7 (yPath t)) (wRect ![t, 0]))
        (Set.Icc 0 1) :=
      continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn
          (hw7_cont.comp hpath_cont (fun t _ => hS6_sub (hyPath_S6 t)))).mul
        ((continuous_apply i).comp_continuousOn (hwRect_cont.comp hrect_cont hrect_mem))
    have hdot_val : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dotProduct (w7 (yPath t)) (wRect ![t, 0]) = 1 ∨
        dotProduct (w7 (yPath t)) (wRect ![t, 0]) = -1 := by
      intro t ht
      have hp1 := hw7_prop (yPath t) (hS6_sub (hyPath_S6 t))
      have hp2 := hwRect_prop ![t, 0] (hrect_mem t ht)
      have hLeq : LOf9 s γ7 (yPath t) = LOf9 s γRect9 ![t, 0] := by
        rw [LOf9_of_mem s γ7 (hγ7_ortho _ (hS6_sub (hyPath_S6 t))),
            LOf9_of_mem s γRect9 (γRect9_ortho _)]
        exact Lsub9_eq_of_P2 s _ _ (by dsimp only; rw [hγ7_path t])
      rw [hLeq] at hp1
      have hP : IsSubspaceProj 9 1 (LOf9 s γRect9 ![t, 0]) := by
        rw [LOf9_of_mem s γRect9 (γRect9_ortho _)]; exact (Lsub9_props hs _).1
      rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have h1 := const_sign_of_isConnected (isConnected_Icc zero_le_one) hdot_cont hdot_val
      ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [hε_pos] at h1
    have hy0 : yPath 0 = Pi.single 6 1 := by simp [yPath]
    have hy1 : yPath 1 = -(Pi.single 6 1 : Fin 7 → ℝ) := by simp [yPath, Real.cos_pi, Real.sin_pi]
    rw [hy0, hy1] at h1
    have h00_mem : (![0, 0] : Fin 2 → ℝ) ∈ Set.Icc ![0, 0] ![1, Real.pi / 2] :=
      hrect_mem 0 ⟨le_rfl, zero_le_one⟩
    have hP00 : IsSubspaceProj 9 1 (LOf9 s γRect9 ![0, 0]) := by
      rw [LOf9_of_mem s γRect9 (γRect9_ortho _)]; exact (Lsub9_props hs _).1
    have hp00 := hwRect_prop ![0, 0] h00_mem
    have hp0 := hw7_prop (Pi.single 6 1) (by rw [← hy0]; exact hS6_sub (hyPath_S6 0))
    have hp1 := hw7_prop (-(Pi.single 6 1 : Fin 7 → ℝ)) (by rw [← hy1]; exact hS6_sub (hyPath_S6 1))
    have hL0 : LOf9 s γ7 (Pi.single 6 1) = LOf9 s γRect9 ![0, 0] := by
      rw [← hy0, LOf9_of_mem s γ7 (hγ7_ortho _ (hS6_sub (hyPath_S6 0))),
          LOf9_of_mem s γRect9 (γRect9_ortho _)]
      exact Lsub9_eq_of_P2 s _ _ (by dsimp only; rw [hγ7_path 0])
    have hL1 : LOf9 s γ7 (-(Pi.single 6 1 : Fin 7 → ℝ)) = LOf9 s γRect9 ![0, 0] := by
      rw [← hy1, LOf9_of_mem s γ7 (hγ7_ortho _ (hS6_sub (hyPath_S6 1))),
          LOf9_of_mem s γRect9 (γRect9_ortho _)]
      exact Lsub9_eq_of_P2 s _ _ (by dsimp only; rw [hγ7_path 1, γRect9_P2_1, γRect9_P2_0])
    rw [hL0] at hp0; rw [hL1] at hp1
    rcases unit_vec_eq_sign_smul hP00 hp0.1 hp0.2 hp00.1 hp00.2 with ⟨_, heq0⟩ | ⟨_, heq0⟩ <;>
    rcases unit_vec_eq_sign_smul hP00 hp1.1 hp1.2 hp00.1 hp00.2 with ⟨_, heq1⟩ | ⟨_, heq1⟩
    · rw [heq1, heq0, hp00.1]
    · rw [heq1, heq0, neg_dotProduct, hp00.1] at h1; linarith
    · rw [heq1, heq0, neg_dotProduct, hp00.1] at h1; linarith
    · rw [heq1, heq0, neg_dotProduct, dotProduct_neg, neg_neg, hp00.1]
  have hWhalf_even_S6 : ∀ y ∈ S6, Whalf (-y) = Whalf y := by
    have hneg_S6 : ∀ y ∈ S6, -y ∈ S6 := fun y hy => by
      change dotProduct (-y) (-y) = 1; simp [show dotProduct y y = 1 from hy]
    have hdot_cont : ContinuousOn (fun y : Fin 7 → ℝ => dotProduct (w7 (-y)) (w7 y)) S6 :=
      continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn
          (hw7_cont.comp continuous_neg.continuousOn (fun y hy => hS6_sub (hneg_S6 y hy)))).mul
        ((continuous_apply i).comp_continuousOn (hw7_cont.mono hS6_sub))
    have hL_even : ∀ y ∈ S6, LOf9 s γ7 (-y) = LOf9 s γ7 y := by
      intro y hy
      rw [LOf9_of_mem s γ7 (hγ7_ortho _ (hS6_sub (hneg_S6 y hy))),
          LOf9_of_mem s γ7 (hγ7_ortho _ (hS6_sub hy))]
      apply Lsub9_eq_of_P2
      have hsq : Real.sqrt (1 - dotProduct y y) = 0 := by
        rw [show dotProduct y y = 1 from hy, sub_self, Real.sqrt_zero]
      have hsq' : Real.sqrt (1 - dotProduct (-y) (-y)) = 0 := by
        rw [show dotProduct (-y) (-y) = 1 from hneg_S6 y hy, sub_self, Real.sqrt_zero]
      have hneg_u : (γ7 (-y)).1 = -(γ7 y).1 := by
        ext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · dsimp only [γ7, Pi.neg_apply]
          rw [Fin.snoc_last, Fin.snoc_last, neg_zero]
        · refine Fin.lastCases ?_ (fun m => ?_) j
          · dsimp only [γ7, hemi7, Pi.neg_apply]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, hsq', hsq,
              neg_zero]
          · dsimp only [γ7, hemi7, Pi.neg_apply]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
              Pi.neg_apply]
      rw [hneg_u]
      ext i j; simp [P2Mat_apply, γ7]
    have hdot_val : ∀ y ∈ S6, dotProduct (w7 (-y)) (w7 y) = 1 ∨
        dotProduct (w7 (-y)) (w7 y) = -1 := by
      intro y hy
      have hp1 := hw7_prop (-y) (hS6_sub (hneg_S6 y hy))
      have hp2 := hw7_prop y (hS6_sub hy)
      rw [hL_even y hy] at hp1
      have hP : IsSubspaceProj 9 1 (LOf9 s γ7 y) := by
        rw [LOf9_of_mem s γ7 (hγ7_ortho y (hS6_sub hy))]; exact (Lsub9_props hs _).1
      rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have he6_S6 : (Pi.single 6 1 : Fin 7 → ℝ) ∈ S6 := by
      change dotProduct (Pi.single 6 1 : Fin 7 → ℝ) _ = 1
      simp [dotProduct, Pi.single_apply]
    intro y hy
    have h1 := const_sign_of_isConnected (sphere_pathConnected (by omega)).isConnected
      hdot_cont hdot_val he6_S6 y hy
    rw [hw7_at_e6] at h1
    have hp1 := hw7_prop (-y) (hS6_sub (hneg_S6 y hy))
    have hp2 := hw7_prop y (hS6_sub hy)
    rw [hL_even y hy] at hp1
    have hP : IsSubspaceProj 9 1 (LOf9 s γ7 y) := by
      rw [LOf9_of_mem s γ7 (hγ7_ortho y (hS6_sub hy))]; exact (Lsub9_props hs _).1
    rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨_, heq⟩ | ⟨hneg, _⟩
    · ext k; simp [Whalf, heq]
    · linarith
  -- Glue W on S^7
  let S7 : Set (Fin 8 → ℝ) := { u | dotProduct u u = 1 }
  let proj7 : (Fin 8 → ℝ) → (Fin 7 → ℝ) := fun u k => u k.castSucc
  let W : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun u =>
    if 0 ≤ u 7 then Whalf (proj7 u) else Whalf (-proj7 u)
  have hproj_D7 : ∀ u ∈ S7, proj7 u ∈ D7 := by
    intro u hu
    change dotProduct (proj7 u) (proj7 u) ≤ 1
    have h1 : dotProduct (proj7 u) (proj7 u) + u 7 * u 7 = 1 := by
      have hdot : dotProduct u u = 1 := hu
      have hlast : Fin.last 7 = (7 : Fin 8) := rfl
      rw [dotProduct, Fin.sum_univ_castSucc, hlast] at hdot; exact hdot
    nlinarith [mul_self_nonneg (u 7)]
  have hneg_proj_D7 : ∀ u ∈ S7, -proj7 u ∈ D7 := fun u hu => by
    change dotProduct (-proj7 u) (-proj7 u) ≤ 1
    have h : dotProduct (proj7 u) (proj7 u) ≤ 1 := hproj_D7 u hu
    simpa using h
  have hhemi_eq_pos : ∀ u ∈ S7, 0 ≤ u 7 → hemi7 (proj7 u) = u := by
    intro u hu hu7
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [hemi7, Fin.snoc_last]
      have h1 : 1 - dotProduct (proj7 u) (proj7 u) = (u 7) ^ 2 := by
        have hdot : dotProduct u u = 1 := hu
        have hlast : Fin.last 7 = (7 : Fin 8) := rfl
        rw [dotProduct, Fin.sum_univ_castSucc, hlast] at hdot
        change dotProduct (proj7 u) (proj7 u) + u 7 * u 7 = 1 at hdot
        nlinarith
      rw [h1, Real.sqrt_sq hu7]
      rfl
    · simp [hemi7, proj7]
  have hhemi_eq_neg : ∀ u ∈ S7, u 7 ≤ 0 → hemi7 (-proj7 u) = -u := by
    intro u hu hu7
    have hneg : -u ∈ S7 := by
      change dotProduct (-u) (-u) = 1; simp [show dotProduct u u = 1 from hu]
    exact hhemi_eq_pos (-u) hneg (by simp; linarith)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · change ContinuousOn W S7
    have hS7_closed : IsClosed S7 :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
        continuous_const
    let A : Set (Fin 8 → ℝ) := S7 ∩ { u | 0 ≤ u 7 }
    let B : Set (Fin 8 → ℝ) := S7 ∩ { u | u 7 ≤ 0 }
    have hAB_eq : A ∪ B = S7 := by
      ext u; simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_total 0 (u 7) with h7 | h7
        · exact Or.inl ⟨h, h7⟩
        · exact Or.inr ⟨h, h7⟩
    rw [← hAB_eq]
    refine continuousOn_two_closed
      (hS7_closed.inter (isClosed_le continuous_const (continuous_apply 7)))
      (hS7_closed.inter (isClosed_le (continuous_apply 7) continuous_const)) ?_ ?_
    · refine (hWhalf_cont.comp (continuous_pi fun k => continuous_apply k.castSucc).continuousOn
        (fun u hu => hproj_D7 u hu.1)).congr fun u hu => ?_
      change W u = Whalf (proj7 u)
      dsimp only [W]; rw [if_pos (show 0 ≤ u 7 from hu.2)]
    · refine (hWhalf_cont.comp
        (continuous_neg.comp (continuous_pi fun k => continuous_apply k.castSucc)).continuousOn
        (fun u hu => hneg_proj_D7 u hu.1)).congr fun u hu => ?_
      change W u = Whalf (-proj7 u)
      dsimp only [W]
      by_cases h0 : u 7 = 0
      · have hyS6 : proj7 u ∈ S6 := by
          have hdot : dotProduct u u = 1 := hu.1
          have hlast : Fin.last 7 = (7 : Fin 8) := rfl
          rw [dotProduct, Fin.sum_univ_castSucc, hlast, h0, mul_zero, add_zero] at hdot
          exact hdot
        rw [if_pos (by linarith), hWhalf_even_S6 (proj7 u) hyS6]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (show u 7 ≤ 0 from hu.2) h0))]
  · intro u hu
    dsimp only [W]
    by_cases h0 : u 7 = 0
    · have hyS6 : proj7 u ∈ S6 := by
        have hdot : dotProduct u u = 1 := hu
        have hlast : Fin.last 7 = (7 : Fin 8) := rfl
        rw [dotProduct, Fin.sum_univ_castSucc, hlast, h0, mul_zero, add_zero] at hdot
        exact hdot
      have hneg0 : (-u) 7 = 0 := by simp [h0]
      have hproj_neg : proj7 (-u) = -proj7 u := rfl
      rw [if_pos (by linarith), if_pos (by linarith), hproj_neg, hWhalf_even_S6 (proj7 u) hyS6]
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hproj_neg : proj7 (-u) = -proj7 u := rfl
        rw [if_pos (show 0 ≤ (-u) 7 by simp; linarith), if_neg (not_le.mpr hlt), hproj_neg]
      · have hproj_neg : -proj7 (-u) = proj7 u := by ext k; simp [proj7]
        rw [if_neg (show ¬ 0 ≤ (-u) 7 by simp; linarith), if_pos hgt.le, hproj_neg]
  · intro u hu
    dsimp only [W]; split_ifs with h7
    · have h1 := hWhalf_orth (proj7 u) (hproj_D7 u hu)
      rwa [hhemi_eq_pos u hu h7] at h1
    · have hle : u 7 ≤ 0 := le_of_not_ge h7
      have h := hWhalf_orth (-proj7 u) (hneg_proj_D7 u hu)
      rw [hhemi_eq_neg u hu hle, neg_dotProduct, neg_eq_zero] at h
      exact h
  · intro u hu
    dsimp only [W]; split_ifs
    · exact hWhalf_unit (proj7 u) (hproj_D7 u hu)
    · exact hWhalf_unit (-proj7 u) (hneg_proj_D7 u hu)

private lemma section_case_neg {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s)
    {wRect : (Fin 2 → ℝ) → (Fin 9 → ℝ)}
    (hwRect_cont : ContinuousOn wRect (Set.Icc ![0, 0] ![1, Real.pi / 2]))
    (hwRect_prop : ∀ p ∈ Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, Real.pi / 2],
      dotProduct (wRect p) (wRect p) = 1 ∧ (LOf9 s γRect9 p).mulVec (wRect p) = wRect p)
    (hwRect_0_const : ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), wRect ![0, r] = wRect ![0, 0])
    (hwRect_1_const : ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), wRect ![1, r] = wRect ![1, 0])
    (hε_neg : wRect ![1, 0] = -wRect ![0, 0]) :
    ∃ (h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ) (f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)),
      ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h p.1 p.2)
        { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 } ∧
      ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f p.1 p.2)
        { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 } ∧
      (∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
        h (-u) v = -h u v ∧ h u (-v) = h u v ∧
        f (-u) v = -f u v ∧ f u (-v) = -f u v ∧
        dotProduct u (f u v) = 0 ∧
        (h u v) ^ 2 + dotProduct (f u v) (f u v) = 1) := by
  have hpi2 : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let C7 : Set (Fin 7 → ℝ) :=
    { p | (∑ j : Fin 6, p j.castSucc * p j.castSucc) ≤ 1 ∧ |p 6| ≤ 1 }
  have hC7_closed : IsClosed C7 := by
    have hc1 : Continuous (fun p : Fin 7 → ℝ => ∑ j : Fin 6, p j.castSucc * p j.castSucc) :=
      continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j.castSucc).mul (continuous_apply j.castSucc)
    exact (isClosed_le hc1 continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_apply 6)) continuous_const)
  have hC7_bdd : Bornology.IsBounded C7 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 7 → ℝ)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Real.norm_eq_abs] using hp.2
    · have h1 := Finset.single_le_sum (fun k : Fin 6 => fun _ => mul_self_nonneg (p k.castSucc))
        (Finset.mem_univ j)
      have hsq : (p j.castSucc) ^ 2 ≤ 1 := by nlinarith [hp.1]
      rw [Real.norm_eq_abs]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  have hC7_comp : IsCompact C7 := Metric.isCompact_of_isClosed_isBounded hC7_closed hC7_bdd
  have hC7_conv : Convex ℝ C7 := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · let x' : Fin 6 → ℝ := fun j => x j.castSucc
      let y' : Fin 6 → ℝ := fun j => y j.castSucc
      have hcs : 2 * dotProduct x' y' ≤ dotProduct x' x' + dotProduct y' y' := by
        have h0 : 0 ≤ dotProduct (x' - y') (x' - y') := dot_self_nonneg _
        rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm y' x'] at h0; linarith
      change dotProduct (a • x' + b • y') (a • x' + b • y') ≤ 1
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        dotProduct_smul, smul_dotProduct, dotProduct_comm y' x']
      simp only [smul_eq_mul]
      have hx1 : dotProduct x' x' ≤ 1 := hx.1
      have hy1 : dotProduct y' y' ≤ 1 := hy.1
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * x 6 + b * y 6| ≤ |a * x 6| + |b * y 6| := abs_add_le _ _
        _ = a * |x 6| + b * |y 6| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by gcongr; exact hx.2; exact hy.2
        _ = 1 := by linarith
  let u6 : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun p =>
    Fin.cons (Real.sqrt (1 - ∑ j : Fin 6, p j.castSucc * p j.castSucc))
      (fun j : Fin 6 => p j.castSucc)
  let v2 : (Fin 7 → ℝ) → (Fin 2 → ℝ) := fun p => ![Real.sqrt (1 - (p 6) ^ 2), p 6]
  let embU : (Fin 7 → ℝ) → (Fin 9 → ℝ) := fun u => Fin.append u (0 : Fin 2 → ℝ)
  let embV : (Fin 2 → ℝ) → (Fin 9 → ℝ) := fun v => Fin.append (0 : Fin 7 → ℝ) v
  let γC : (Fin 7 → ℝ) → (Fin 9 → ℝ) × (Fin 9 → ℝ) := fun p => (embU (u6 p), embV (v2 p))
  have hu6_dot : ∀ p ∈ C7, dotProduct (u6 p) (u6 p) = 1 := by
    intro p hp
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [u6, Fin.cons_zero, Fin.cons_succ]
    rw [Real.mul_self_sqrt (by linarith [hp.1])]; ring
  have hv2_dot : ∀ p ∈ C7, dotProduct (v2 p) (v2 p) = 1 := by
    intro p hp
    rw [dotProduct, Fin.sum_univ_two]
    simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hsq : (p 6) ^ 2 ≤ 1 := by
      rw [← sq_abs (p 6)]; nlinarith [hp.2, abs_nonneg (p 6)]
    rw [Real.mul_self_sqrt (by linarith)]; ring
  have hemb_dot_u : ∀ u : Fin 7 → ℝ, dotProduct (embU u) (embU u) = dotProduct u u := by
    intro u
    rw [dotProduct, Fin.sum_univ_add (a := 7) (b := 2)]
    simp [embU, dotProduct]
  have hemb_dot_v : ∀ v : Fin 2 → ℝ, dotProduct (embV v) (embV v) = dotProduct v v := by
    intro v
    rw [dotProduct, Fin.sum_univ_add (a := 7) (b := 2)]
    simp [embV, dotProduct]
  have hemb_orth : ∀ u v, dotProduct (embU u) (embV v) = 0 := by
    intro u v
    rw [dotProduct, Fin.sum_univ_add (a := 7) (b := 2)]
    simp [embU, embV]
  have hγC_ortho : ∀ p ∈ C7, γC p ∈ Ortho9 := fun p hp =>
    ⟨by rw [hemb_dot_u, hu6_dot p hp], by rw [hemb_dot_v, hv2_dot p hp], hemb_orth _ _⟩
  have hγC_cont : Continuous γC := by
    have hu6_c : Continuous u6 := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [u6, Fin.cons_zero]
        exact Real.continuous_sqrt.comp (continuous_const.sub
          (continuous_finsetSum _ fun j _ =>
            (continuous_apply j.castSucc).mul (continuous_apply j.castSucc)))
      · simp only [u6, Fin.cons_succ]; exact continuous_apply j.castSucc
    have hv2_c : Continuous v2 := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply 6).pow 2))
      · exact continuous_apply 6
    have hembU_c : Continuous embU := by
      refine continuous_pi fun i => ?_
      refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun k => ?_) i
      · simp only [embU, Fin.append_left]; exact continuous_apply j
      · simp only [embU, Fin.append_right]; exact continuous_const
    have hembV_c : Continuous embV := by
      refine continuous_pi fun i => ?_
      refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun k => ?_) i
      · simp only [embV, Fin.append_left]; exact continuous_const
      · simp only [embV, Fin.append_right]; exact continuous_apply k
    exact (hembU_c.comp hu6_c).prodMk (hembV_c.comp hv2_c)
  obtain ⟨wC, hwC_cont, hwC_prop⟩ := lift_rank1_proj_convex hC7_comp hC7_conv
    (show (0 : Fin 7 → ℝ) ∈ C7 by simp [C7])
    (continuousOn_LOf9 hs γC hγC_cont.continuousOn hγC_ortho)
    (fun p hp => by rw [LOf9_of_mem s γC (hγC_ortho p hp)]; exact (Lsub9_props hs _).1)
  -- Two paths matching r = 0 and r = π/2
  let pU : ℝ → (Fin 7 → ℝ) := fun t => Real.cos (Real.pi * t) • Pi.single 5 1 + Pi.single 6 1
  let pV : ℝ → (Fin 7 → ℝ) := fun t => Pi.single 5 1 + Real.cos (Real.pi * t) • Pi.single 6 1
  have hpU_C7 : ∀ t : ℝ, pU t ∈ C7 := fun t => by
    refine ⟨?_, by simp [pU]⟩
    have hsum : ∑ j : Fin 6, pU t j.castSucc * pU t j.castSucc = (Real.cos (Real.pi * t)) ^ 2 := by
      rw [Fin.sum_univ_six]; simp [pU, sq]
    rw [hsum]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), sq_nonneg (Real.sin (Real.pi * t))]
  have hpV_C7 : ∀ t : ℝ, pV t ∈ C7 := fun t => by
    refine ⟨?_, by simpa [pV] using Real.abs_cos_le_one (Real.pi * t)⟩
    rw [Fin.sum_univ_six]; simp [pV]
  have hγC_pU : ∀ t ∈ Set.Icc (0 : ℝ) 1, γC (pU t) = γRect9 ![t, 0] := by
    intro t ⟨ht0, ht1⟩
    have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht0)
        (by nlinarith [Real.pi_pos])
    have hsq : Real.sqrt (1 - ∑ j : Fin 6, pU t j.castSucc * pU t j.castSucc) =
        Real.sin (Real.pi * t) := by
      have h1 : 1 - ∑ j : Fin 6, pU t j.castSucc * pU t j.castSucc =
          (Real.sin (Real.pi * t)) ^ 2 := by
        rw [Fin.sum_univ_six]
        simp [pU, Pi.single_apply]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
      rw [h1, Real.sqrt_sq hsin_nn]
    refine Prod.ext ?_ ?_
    · ext k
      refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun r => ?_) k
      · dsimp only [γC, embU]
        rw [Fin.append_left]
        refine Fin.cases ?_ (fun m => ?_) j
        · dsimp only [u6]; rw [Fin.cons_zero, hsq]
          simp [γRect9, e9]
        · dsimp only [u6]; rw [Fin.cons_succ]
          fin_cases m <;> simp [γRect9, pU, e9, Pi.single_apply]
      · dsimp only [γC, embU]
        rw [Fin.append_right]
        fin_cases r <;> simp [γRect9, e9]
    · ext k
      refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun r => ?_) k
      · dsimp only [γC, embV]
        rw [Fin.append_left]
        fin_cases j <;> simp [γRect9, e9]
      · dsimp only [γC, embV]
        rw [Fin.append_right]
        fin_cases r <;> simp [γRect9, v2, pU, e9, Pi.single_apply]
  have hγC_pV_P2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      P2Mat (γC (pV t)).1 (γC (pV t)).2 =
        P2Mat (γRect9 ![t, Real.pi / 2]).1 (γRect9 ![t, Real.pi / 2]).2 := by
    intro t ⟨ht0, ht1⟩
    have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht0)
        (by nlinarith [Real.pi_pos])
    have hsq : Real.sqrt (1 - (pV t 6) ^ 2) = Real.sin (Real.pi * t) := by
      have h1 : 1 - (pV t 6) ^ 2 = (Real.sin (Real.pi * t)) ^ 2 := by
        simp [pV, Pi.single_apply]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
      rw [h1, Real.sqrt_sq hsin_nn]
    have h1 : (γC (pV t)).1 = e9 6 := by
      have hsum : ∑ j : Fin 6, pV t j.castSucc * pV t j.castSucc = 1 := by
        rw [Fin.sum_univ_six]; simp [pV]
      ext k
      refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun r => ?_) k
      · dsimp only [γC, embU]
        rw [Fin.append_left]
        refine Fin.cases ?_ (fun m => ?_) j
        · dsimp only [u6]; rw [Fin.cons_zero, hsum]; simp [e9]
        · dsimp only [u6]; rw [Fin.cons_succ]
          fin_cases m <;> simp [pV, e9, Pi.single_apply]
      · dsimp only [γC, embU]
        rw [Fin.append_right]
        fin_cases r <;> simp [e9]
    have h2 : (γC (pV t)).2 = Real.sin (Real.pi * t) • e9 7 + Real.cos (Real.pi * t) • e9 8 := by
      ext k
      refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun r => ?_) k
      · dsimp only [γC, embV]
        rw [Fin.append_left]
        fin_cases j <;> simp [e9]
      · dsimp only [γC, embV]
        rw [Fin.append_right]
        fin_cases r
        · simp only [v2, Matrix.cons_val_zero, hsq]; simp [e9]
        · simp [v2, pV, e9, Pi.single_apply]
    have h3 : (γRect9 ![t, Real.pi / 2]).1 =
        Real.cos (Real.pi * t) • e9 8 + Real.sin (Real.pi * t) • e9 7 := by
      simp [γRect9, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have h4 : (γRect9 ![t, Real.pi / 2]).2 = -e9 6 := by
      simp [γRect9, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [h1, h2, h3, h4]
    ext i j; simp [P2Mat_apply]; ring
  have hP00 : IsSubspaceProj 9 1 (LOf9 s γRect9 ![0, 0]) := by
    rw [LOf9_of_mem s γRect9 (γRect9_ortho _)]; exact (Lsub9_props hs _).1
  have h00_mem : (![0, 0] : Fin 2 → ℝ) ∈ Set.Icc ![0, 0] ![1, Real.pi / 2] :=
    ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [hpi2]⟩
  have hp00 := hwRect_prop ![0, 0] h00_mem
  have hwC_pU_sign : dotProduct (wC (pU 1)) (wC (pU 0)) = -1 := by
    have hrect_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (![t, 0] : Fin 2 → ℝ) ∈ Set.Icc ![0, 0] ![1, Real.pi / 2] := fun t ht =>
      ⟨fun i => by fin_cases i; exact ht.1; exact le_rfl,
       fun i => by fin_cases i; exact ht.2; exact hpi2⟩
    have hpU_cont : ContinuousOn pU (Set.Icc 0 1) :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
        continuous_const).continuousOn
    have hrect_cont : ContinuousOn (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) (Set.Icc 0 1) :=
      (continuous_pi fun i => by
        fin_cases i; exact continuous_id; exact continuous_const).continuousOn
    have hdot_cont : ContinuousOn (fun t : ℝ => dotProduct (wC (pU t)) (wRect ![t, 0]))
        (Set.Icc 0 1) :=
      continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn (hwC_cont.comp hpU_cont (fun t _ => hpU_C7 t))).mul
        ((continuous_apply i).comp_continuousOn (hwRect_cont.comp hrect_cont hrect_mem))
    have hdot_val : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dotProduct (wC (pU t)) (wRect ![t, 0]) = 1 ∨
        dotProduct (wC (pU t)) (wRect ![t, 0]) = -1 := by
      intro t ht
      have hp1 := hwC_prop (pU t) (hpU_C7 t)
      have hp2 := hwRect_prop ![t, 0] (hrect_mem t ht)
      have hLeq : LOf9 s γC (pU t) = LOf9 s γRect9 ![t, 0] := by
        rw [LOf9_of_mem s γC (hγC_ortho _ (hpU_C7 t)), LOf9_of_mem s γRect9 (γRect9_ortho _)]
        exact Lsub9_eq_of_P2 s _ _ (by dsimp only; rw [hγC_pU t ht])
      rw [hLeq] at hp1
      have hP : IsSubspaceProj 9 1 (LOf9 s γRect9 ![t, 0]) := by
        rw [LOf9_of_mem s γRect9 (γRect9_ortho _)]; exact (Lsub9_props hs _).1
      rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have h1 := const_sign_of_isConnected (isConnected_Icc zero_le_one) hdot_cont hdot_val
      ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [hε_neg] at h1
    have hp1 := hwC_prop (pU 1) (hpU_C7 1)
    have hp0 := hwC_prop (pU 0) (hpU_C7 0)
    have hL0 : LOf9 s γC (pU 0) = LOf9 s γRect9 ![0, 0] := by
      rw [LOf9_of_mem s γC (hγC_ortho _ (hpU_C7 0)), LOf9_of_mem s γRect9 (γRect9_ortho _)]
      exact Lsub9_eq_of_P2 s _ _ (by dsimp only; rw [hγC_pU 0 ⟨le_rfl, zero_le_one⟩])
    have hL1 : LOf9 s γC (pU 1) = LOf9 s γRect9 ![0, 0] := by
      rw [LOf9_of_mem s γC (hγC_ortho _ (hpU_C7 1)), LOf9_of_mem s γRect9 (γRect9_ortho _)]
      exact Lsub9_eq_of_P2 s _ _
        (by dsimp only; rw [hγC_pU 1 ⟨zero_le_one, le_rfl⟩, γRect9_P2_1, γRect9_P2_0])
    rw [hL1] at hp1; rw [hL0] at hp0
    rcases unit_vec_eq_sign_smul hP00 hp0.1 hp0.2 hp00.1 hp00.2 with ⟨_, heq0⟩ | ⟨_, heq0⟩ <;>
    rcases unit_vec_eq_sign_smul hP00 hp1.1 hp1.2 hp00.1 hp00.2 with ⟨_, heq1⟩ | ⟨_, heq1⟩
    · rw [heq1, heq0, dotProduct_neg, hp00.1] at h1; linarith
    · rw [heq1, heq0, neg_dotProduct, hp00.1]
    · rw [heq1, heq0, dotProduct_neg, hp00.1]
    · simp only [heq1, heq0, neg_dotProduct, dotProduct_neg, neg_neg, hp00.1] at h1; linarith
  have hwC_pV_sign : dotProduct (wC (pV 1)) (wC (pV 0)) = -1 := by
    have hrect_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (![t, Real.pi / 2] : Fin 2 → ℝ) ∈ Set.Icc ![0, 0] ![1, Real.pi / 2] := fun t ht =>
      ⟨fun i => by fin_cases i; exact ht.1; exact hpi2,
       fun i => by fin_cases i; exact ht.2; exact le_rfl⟩
    have hpV_cont : ContinuousOn pV (Set.Icc 0 1) :=
      (continuous_const.add
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
          continuous_const)).continuousOn
    have hrect_cont : ContinuousOn (fun t : ℝ => (![t, Real.pi / 2] : Fin 2 → ℝ)) (Set.Icc 0 1) :=
      (continuous_pi fun i => by
        fin_cases i; exact continuous_id; exact continuous_const).continuousOn
    have hdot_cont : ContinuousOn (fun t : ℝ => dotProduct (wC (pV t)) (wRect ![t, Real.pi / 2]))
        (Set.Icc 0 1) :=
      continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn (hwC_cont.comp hpV_cont (fun t _ => hpV_C7 t))).mul
        ((continuous_apply i).comp_continuousOn (hwRect_cont.comp hrect_cont hrect_mem))
    have hLeq_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, LOf9 s γC (pV t) = LOf9 s γRect9 ![t, Real.pi / 2] := by
      intro t ht
      rw [LOf9_of_mem s γC (hγC_ortho _ (hpV_C7 t)), LOf9_of_mem s γRect9 (γRect9_ortho _)]
      exact Lsub9_eq_of_P2 s _ _ (hγC_pV_P2 t ht)
    have hdot_val : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dotProduct (wC (pV t)) (wRect ![t, Real.pi / 2]) = 1 ∨
        dotProduct (wC (pV t)) (wRect ![t, Real.pi / 2]) = -1 := by
      intro t ht
      have hp1 := hwC_prop (pV t) (hpV_C7 t)
      have hp2 := hwRect_prop ![t, Real.pi / 2] (hrect_mem t ht)
      rw [hLeq_t t ht] at hp1
      have hP : IsSubspaceProj 9 1 (LOf9 s γRect9 ![t, Real.pi / 2]) := by
        rw [LOf9_of_mem s γRect9 (γRect9_ortho _)]; exact (Lsub9_props hs _).1
      rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have h1 := const_sign_of_isConnected (isConnected_Icc zero_le_one) hdot_cont hdot_val
      ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [hwRect_1_const (Real.pi / 2) ⟨hpi2, le_rfl⟩,
        hwRect_0_const (Real.pi / 2) ⟨hpi2, le_rfl⟩, hε_neg] at h1
    have hp1 := hwC_prop (pV 1) (hpV_C7 1)
    have hp0 := hwC_prop (pV 0) (hpV_C7 0)
    have hL0 : LOf9 s γC (pV 0) = LOf9 s γRect9 ![0, 0] := by
      rw [hLeq_t 0 ⟨le_rfl, zero_le_one⟩, LOf9_of_mem s γRect9 (γRect9_ortho _),
          LOf9_of_mem s γRect9 (γRect9_ortho _)]
      exact Lsub9_eq_of_P2 s _ _ (by rw [γRect9_P2_0, γRect9_P2_0])
    have hL1 : LOf9 s γC (pV 1) = LOf9 s γRect9 ![0, 0] := by
      rw [hLeq_t 1 ⟨zero_le_one, le_rfl⟩, LOf9_of_mem s γRect9 (γRect9_ortho _),
          LOf9_of_mem s γRect9 (γRect9_ortho _)]
      exact Lsub9_eq_of_P2 s _ _ (by rw [γRect9_P2_1, γRect9_P2_0])
    rw [hL1] at hp1; rw [hL0] at hp0
    rcases unit_vec_eq_sign_smul hP00 hp0.1 hp0.2 hp00.1 hp00.2 with ⟨_, heq0⟩ | ⟨_, heq0⟩ <;>
    rcases unit_vec_eq_sign_smul hP00 hp1.1 hp1.2 hp00.1 hp00.2 with ⟨_, heq1⟩ | ⟨_, heq1⟩
    · rw [heq1, heq0, dotProduct_neg, hp00.1] at h1; linarith
    · rw [heq1, heq0, neg_dotProduct, hp00.1]
    · rw [heq1, heq0, dotProduct_neg, hp00.1]
    · simp only [heq1, heq0, neg_dotProduct, dotProduct_neg, neg_neg, hp00.1] at h1; linarith
  -- Propagate signs across v-boundary and u-boundary of C7
  let D6 : Set (Fin 6 → ℝ) := { y | dotProduct y y ≤ 1 }
  have hD6_conv : Convex ℝ D6 := by
    intro x hx y hy a b ha hb hab
    change dotProduct (a • x + b • y) (a • x + b • y) ≤ 1
    have hcs : 2 * dotProduct x y ≤ dotProduct x x + dotProduct y y := by
      have h0 : 0 ≤ dotProduct (x - y) (x - y) := dot_self_nonneg _
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm y x] at h0; linarith
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_comm y x]
    simp only [smul_eq_mul]
    have hx' : dotProduct x x ≤ 1 := hx
    have hy' : dotProduct y y ≤ 1 := hy
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  have hsnoc_C7 : ∀ y ∈ D6, ∀ t : ℝ, |t| ≤ 1 → Fin.snoc (α := fun _ => ℝ) y t ∈ C7 := by
    intro y hy t ht
    have hy' : dotProduct y y ≤ 1 := hy
    have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
    refine ⟨by simpa [dotProduct] using hy', ?_⟩
    rw [← hlast6, Fin.snoc_last]
    exact ht
  have hwC_v_bdry : ∀ y ∈ D6, wC (Fin.snoc y (-1)) = -wC (Fin.snoc y 1) := by
    have hsnoc_cont : ∀ c : ℝ,
        Continuous (fun y : Fin 6 → ℝ => Fin.snoc (α := fun _ => ℝ) y c) := fun c =>
      continuous_pi fun i => Fin.lastCases
        (by simpa only [Fin.snoc_last] using (continuous_const : Continuous fun _ : Fin 6 → ℝ => c))
        (fun j => by simpa only [Fin.snoc_castSucc] using continuous_apply j) i
    have hdot_cont : ContinuousOn (fun y : Fin 6 → ℝ =>
        dotProduct (wC (Fin.snoc y (-1))) (wC (Fin.snoc y 1))) D6 :=
      continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn
          (hwC_cont.comp (hsnoc_cont (-1)).continuousOn
            (fun y hy => hsnoc_C7 y hy (-1) (by norm_num)))).mul
        ((continuous_apply i).comp_continuousOn
          (hwC_cont.comp (hsnoc_cont 1).continuousOn
            (fun y hy => hsnoc_C7 y hy 1 (by norm_num))))
    have hL_v : ∀ y ∈ D6, LOf9 s γC (Fin.snoc y (-1)) = LOf9 s γC (Fin.snoc y 1) := by
      intro y hy
      rw [LOf9_of_mem s γC (hγC_ortho _ (hsnoc_C7 y hy (-1) (by norm_num))),
          LOf9_of_mem s γC (hγC_ortho _ (hsnoc_C7 y hy 1 (by norm_num)))]
      apply Lsub9_eq_of_P2
      have h1 : (γC (Fin.snoc y (-1))).1 = (γC (Fin.snoc y 1)).1 := by
        ext k; simp [γC, embU, u6]
      have h2 : (γC (Fin.snoc y (-1))).2 = -(γC (Fin.snoc y 1)).2 := by
        have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
        ext k
        refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun r => ?_) k
        · dsimp only [γC, embV, Pi.neg_apply]; rw [Fin.append_left, Fin.append_left]; simp
        · dsimp only [γC, embV, Pi.neg_apply]; rw [Fin.append_right, Fin.append_right]
          fin_cases r
          · simp only [v2, ← hlast6, Fin.snoc_last]; simp
          · simp only [v2, ← hlast6, Fin.snoc_last]; simp
      rw [h1, h2]
      ext i j; simp [P2Mat_apply]
    have hdot_val : ∀ y ∈ D6,
        dotProduct (wC (Fin.snoc y (-1))) (wC (Fin.snoc y 1)) = 1 ∨
        dotProduct (wC (Fin.snoc y (-1))) (wC (Fin.snoc y 1)) = -1 := by
      intro y hy
      have hp1 := hwC_prop (Fin.snoc y (-1)) (hsnoc_C7 y hy (-1) (by norm_num))
      have hp2 := hwC_prop (Fin.snoc y 1) (hsnoc_C7 y hy 1 (by norm_num))
      rw [hL_v y hy] at hp1
      have hP : IsSubspaceProj 9 1 (LOf9 s γC (Fin.snoc y 1)) := by
        rw [LOf9_of_mem s γC (hγC_ortho _ (hsnoc_C7 y hy 1 (by norm_num)))]
        exact (Lsub9_props hs _).1
      rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    let y0 : Fin 6 → ℝ := Pi.single 5 1
    have hy0_D6 : y0 ∈ D6 := by
      change dotProduct y0 y0 ≤ 1; simp [y0, dotProduct, Pi.single_apply]
    have hpV0_eq : Fin.snoc y0 1 = pV 0 := by
      have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
      ext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, hlast6]; simp [pV]
      · rw [Fin.snoc_castSucc]; fin_cases j <;> simp [y0, pV, Pi.single_apply]
    have hpV1_eq : Fin.snoc y0 (-1) = pV 1 := by
      have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
      ext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, hlast6]; simp [pV, Real.cos_pi]
      · rw [Fin.snoc_castSucc]; fin_cases j <;> simp [y0, pV, Pi.single_apply]
    intro y hy
    have h1 := const_sign_of_isConnected (hD6_conv.isConnected ⟨y0, hy0_D6⟩)
      hdot_cont hdot_val hy0_D6 y hy
    rw [hpV1_eq, hpV0_eq, hwC_pV_sign] at h1
    have hp1 := hwC_prop (Fin.snoc y (-1)) (hsnoc_C7 y hy (-1) (by norm_num))
    have hp2 := hwC_prop (Fin.snoc y 1) (hsnoc_C7 y hy 1 (by norm_num))
    rw [hL_v y hy] at hp1
    have hP : IsSubspaceProj 9 1 (LOf9 s γC (Fin.snoc y 1)) := by
      rw [LOf9_of_mem s γC (hγC_ortho _ (hsnoc_C7 y hy 1 (by norm_num)))]
      exact (Lsub9_props hs _).1
    rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨hpos, _⟩ | ⟨_, heq⟩
    · linarith
    · exact heq
  let S5 : Set (Fin 6 → ℝ) := { y | dotProduct y y = 1 }
  have hS5_conn : IsConnected (S5 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (sphere_pathConnected (by omega)).isConnected.prod (isConnected_Icc (by norm_num))
  have hwC_u_bdry : ∀ y ∈ S5, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      wC (Fin.snoc (-y) t) = -wC (Fin.snoc y t) := by
    have hsnoc_pair : Continuous (fun q : (Fin 6 → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) q.1 q.2) :=
      continuous_pi fun i => Fin.lastCases
        (by simp only [Fin.snoc_last]; exact continuous_snd)
        (fun j => by
          simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst) i
    have hsnoc_neg : Continuous
        (fun q : (Fin 6 → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) (-q.1) q.2) :=
      continuous_pi fun i => Fin.lastCases
        (by simp only [Fin.snoc_last]; exact continuous_snd)
        (fun j => by
          simp only [Fin.snoc_castSucc, Pi.neg_apply]
          exact ((continuous_apply j).comp continuous_fst).neg) i
    have hmem_pos : ∀ q ∈ S5 ×ˢ Set.Icc (-1 : ℝ) 1, Fin.snoc q.1 q.2 ∈ C7 := fun q ⟨hy, ht⟩ =>
      hsnoc_C7 q.1 (le_of_eq hy) q.2 (abs_le.mpr ht)
    have hmem_neg : ∀ q ∈ S5 ×ˢ Set.Icc (-1 : ℝ) 1, Fin.snoc (-q.1) q.2 ∈ C7 := fun q ⟨hy, ht⟩ =>
      hsnoc_C7 (-q.1) (by
        change dotProduct (-q.1) (-q.1) ≤ 1; simp [show dotProduct q.1 q.1 = 1 from hy])
        q.2 (abs_le.mpr ht)
    have hdot_cont : ContinuousOn (fun q : (Fin 6 → ℝ) × ℝ =>
        dotProduct (wC (Fin.snoc (-q.1) q.2)) (wC (Fin.snoc q.1 q.2)))
        (S5 ×ˢ Set.Icc (-1 : ℝ) 1) :=
      continuousOn_finsetSum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn
          (hwC_cont.comp hsnoc_neg.continuousOn hmem_neg)).mul
        ((continuous_apply i).comp_continuousOn
          (hwC_cont.comp hsnoc_pair.continuousOn hmem_pos))
    have hL_u : ∀ q ∈ S5 ×ˢ Set.Icc (-1 : ℝ) 1,
        LOf9 s γC (Fin.snoc (-q.1) q.2) = LOf9 s γC (Fin.snoc q.1 q.2) := by
      intro q hq
      rw [LOf9_of_mem s γC (hγC_ortho _ (hmem_neg q hq)),
          LOf9_of_mem s γC (hγC_ortho _ (hmem_pos q hq))]
      apply Lsub9_eq_of_P2
      have hsq : Real.sqrt (1 - dotProduct q.1 q.1) = 0 := by
        rw [show dotProduct q.1 q.1 = 1 from hq.1, sub_self, Real.sqrt_zero]
      have hsq' : Real.sqrt (1 - dotProduct (-q.1) (-q.1)) = 0 := by
        rw [show dotProduct (-q.1) (-q.1) = 1 by simp [show dotProduct q.1 q.1 = 1 from hq.1],
          sub_self, Real.sqrt_zero]
      have h1 : (γC (Fin.snoc (-q.1) q.2)).1 = -(γC (Fin.snoc q.1 q.2)).1 := by
        ext k
        refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun r => ?_) k
        · refine Fin.cases ?_ (fun m => ?_) j
          · simp only [γC, embU, u6, Fin.append_left, Fin.cons_zero, Fin.snoc_castSucc,
              Pi.neg_apply]
            change Real.sqrt (1 - dotProduct (-q.1) (-q.1)) = -Real.sqrt (1 - dotProduct q.1 q.1)
            rw [hsq', hsq, neg_zero]
          · simp [γC, embU, u6]
        · simp [γC, embU]
      have h2 : (γC (Fin.snoc (-q.1) q.2)).2 = (γC (Fin.snoc q.1 q.2)).2 := by
        have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
        ext k
        refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun r => ?_) k
        · dsimp only [γC, embV]; rw [Fin.append_left, Fin.append_left]
        · dsimp only [γC, embV]; rw [Fin.append_right, Fin.append_right]
          fin_cases r
          · simp only [v2, Matrix.cons_val_zero, ← hlast6, Fin.snoc_last]
          · simp only [v2, Matrix.cons_val_one, ← hlast6, Fin.snoc_last]
      rw [h1, h2]
      ext i j; simp [P2Mat_apply]
    have hdot_val : ∀ q ∈ S5 ×ˢ Set.Icc (-1 : ℝ) 1,
        dotProduct (wC (Fin.snoc (-q.1) q.2)) (wC (Fin.snoc q.1 q.2)) = 1 ∨
        dotProduct (wC (Fin.snoc (-q.1) q.2)) (wC (Fin.snoc q.1 q.2)) = -1 := by
      intro q hq
      have hp1 := hwC_prop (Fin.snoc (-q.1) q.2) (hmem_neg q hq)
      have hp2 := hwC_prop (Fin.snoc q.1 q.2) (hmem_pos q hq)
      rw [hL_u q hq] at hp1
      have hP : IsSubspaceProj 9 1 (LOf9 s γC (Fin.snoc q.1 q.2)) := by
        rw [LOf9_of_mem s γC (hγC_ortho _ (hmem_pos q hq))]; exact (Lsub9_props hs _).1
      rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    let q0 : (Fin 6 → ℝ) × ℝ := (Pi.single 5 1, 1)
    have hq0_mem : q0 ∈ S5 ×ˢ Set.Icc (-1 : ℝ) 1 :=
      ⟨by change dotProduct q0.1 q0.1 = 1; simp [q0, dotProduct, Pi.single_apply],
       ⟨by norm_num, le_rfl⟩⟩
    have hpU0_eq : Fin.snoc q0.1 q0.2 = pU 0 := by
      have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
      ext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, hlast6]; simp [q0, pU]
      · rw [Fin.snoc_castSucc]; fin_cases j <;> simp [q0, pU, Pi.single_apply]
    have hpU1_eq : Fin.snoc (-q0.1) q0.2 = pU 1 := by
      have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
      ext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, hlast6]; simp [q0, pU]
      · rw [Fin.snoc_castSucc]; fin_cases j <;> simp [q0, pU, Real.cos_pi, Pi.single_apply]
    intro y hy t ht
    have h1 := const_sign_of_isConnected hS5_conn hdot_cont hdot_val hq0_mem (y, t) ⟨hy, ht⟩
    dsimp only at h1
    rw [hpU1_eq, hpU0_eq, hwC_pU_sign] at h1
    have hp1 := hwC_prop (Fin.snoc (-y) t) (hmem_neg (y, t) ⟨hy, ht⟩)
    have hp2 := hwC_prop (Fin.snoc y t) (hmem_pos (y, t) ⟨hy, ht⟩)
    rw [hL_u (y, t) ⟨hy, ht⟩] at hp1
    have hP : IsSubspaceProj 9 1 (LOf9 s γC (Fin.snoc y t)) := by
      rw [LOf9_of_mem s γC (hγC_ortho _ (hmem_pos (y, t) ⟨hy, ht⟩))]
      exact (Lsub9_props hs _).1
    rcases unit_vec_eq_sign_smul hP hp1.1 hp1.2 hp2.1 hp2.2 with ⟨hpos, _⟩ | ⟨_, heq⟩
    · linarith
    · exact heq
  -- Glue wC to wHalf and wFull
  let tail6 : (Fin 7 → ℝ) → (Fin 6 → ℝ) := fun u j => u j.succ
  let wHalf : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 9 → ℝ) := fun u v =>
    if 0 ≤ v 0 then wC (Fin.snoc (tail6 u) (v 1)) else -wC (Fin.snoc (tail6 u) (-v 1))
  let wFull : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 9 → ℝ) := fun u v =>
    if 0 ≤ u 0 then wHalf u v else -wHalf (-u) v
  let S6S1 : Set ((Fin 7 → ℝ) × (Fin 2 → ℝ)) :=
    { q | dotProduct q.1 q.1 = 1 ∧ dotProduct q.2 q.2 = 1 }
  have htail_D6 : ∀ u : Fin 7 → ℝ, dotProduct u u = 1 → tail6 u ∈ D6 := by
    intro u hu
    change dotProduct (tail6 u) (tail6 u) ≤ 1
    rw [dotProduct, Fin.sum_univ_succ] at hu
    dsimp only [dotProduct, tail6]
    nlinarith [mul_self_nonneg (u 0)]
  have hv1_abs : ∀ v : Fin 2 → ℝ, dotProduct v v = 1 → |v 1| ≤ 1 := by
    intro v hv
    rw [dotProduct, Fin.sum_univ_two] at hv
    have hsq : (v 1) ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg (v 0)]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  have hv0_zero_v1 : ∀ v : Fin 2 → ℝ, dotProduct v v = 1 → v 0 = 0 → v 1 = 1 ∨ v 1 = -1 := by
    intro v hv hv0
    rw [dotProduct, Fin.sum_univ_two, hv0, mul_zero, zero_add] at hv
    exact sq_eq_one_iff.mp (by rw [sq]; exact hv)
  have hwHalf_v_neg : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
      wHalf u (-v) = -wHalf u v := by
    intro u v hu hv
    have hD6 : tail6 u ∈ D6 := htail_D6 u hu
    dsimp only [wHalf]
    by_cases hv0 : v 0 = 0
    · have hnv0 : (-v) 0 = 0 := by simp [hv0]
      rcases hv0_zero_v1 v hv hv0 with hv1 | hv1
      · rw [if_pos (by linarith), if_pos (by linarith)]
        simp only [Pi.neg_apply, hv1, hwC_v_bdry (tail6 u) hD6]
      · rw [if_pos (by linarith), if_pos (by linarith)]
        simp only [Pi.neg_apply, hv1, neg_neg, hwC_v_bdry (tail6 u) hD6]
    · rcases lt_or_gt_of_ne hv0 with hlt | hgt
      · rw [if_pos (show 0 ≤ (-v) 0 by simp; linarith), if_neg (not_le.mpr hlt), neg_neg]
        rfl
      · rw [if_neg (show ¬ 0 ≤ (-v) 0 by simp; linarith), if_pos hgt.le]
        simp only [Pi.neg_apply, neg_neg]
  have hwHalf_u_bdry : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 → u 0 = 0 →
      wHalf (-u) v = -wHalf u v := by
    intro u v hu hv hu0
    have hS5 : tail6 u ∈ S5 := by
      change dotProduct (tail6 u) (tail6 u) = 1
      rw [dotProduct, Fin.sum_univ_succ, hu0, mul_zero, zero_add] at hu; exact hu
    have htneg : tail6 (-u) = -tail6 u := rfl
    have hv1 := abs_le.mp (hv1_abs v hv)
    dsimp only [wHalf]; split_ifs
    · rw [htneg, hwC_u_bdry (tail6 u) hS5 (v 1) hv1]
    · rw [htneg, hwC_u_bdry (tail6 u) hS5 (-v 1) ⟨by linarith [hv1.2], by linarith [hv1.1]⟩,
        neg_neg]
  have hwFull_u_neg : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
      wFull (-u) v = -wFull u v := by
    intro u v hu hv
    dsimp only [wFull]
    by_cases hu0 : u 0 = 0
    · have hnu0 : (-u) 0 = 0 := by simp [hu0]
      rw [if_pos (by linarith), if_pos (by linarith), hwHalf_u_bdry u v hu hv hu0]
    · rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · rw [if_pos (show 0 ≤ (-u) 0 by simp; linarith), if_neg (not_le.mpr hlt), neg_neg]
      · rw [if_neg (show ¬ 0 ≤ (-u) 0 by simp; linarith), if_pos hgt.le, neg_neg]
  have hwFull_v_neg : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
      wFull u (-v) = -wFull u v := by
    intro u v hu hv
    have hnu : dotProduct (-u) (-u) = 1 := by simp [hu]
    dsimp only [wFull]; split_ifs
    · exact hwHalf_v_neg u v hu hv
    · rw [hwHalf_v_neg (-u) v hnu hv, neg_neg]
  have hS6S1_closed : IsClosed S6S1 :=
    (isClosed_eq (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_fst))
      continuous_const).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).mul ((continuous_apply i).comp continuous_snd))
      continuous_const)
  have hwHalf_cont : ContinuousOn (fun q : (Fin 7 → ℝ) × (Fin 2 → ℝ) => wHalf q.1 q.2) S6S1 := by
    let A := S6S1 ∩ { q | 0 ≤ q.2 0 }
    let B := S6S1 ∩ { q | q.2 0 ≤ 0 }
    have hAB_eq : A ∪ B = S6S1 := by
      ext q; simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_total 0 (q.2 0) with h0 | h0
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h0⟩
    rw [← hAB_eq]
    have hsnoc1 : Continuous
        (fun q : (Fin 7 → ℝ) × (Fin 2 → ℝ) => Fin.snoc (α := fun _ => ℝ) (tail6 q.1) (q.2 1)) :=
      continuous_pi fun i => Fin.lastCases
        (by simp only [Fin.snoc_last]; exact (continuous_apply (1 : Fin 2)).comp continuous_snd)
        (fun j => by
          simp only [Fin.snoc_castSucc, tail6]
          exact (continuous_apply j.succ).comp continuous_fst) i
    have hsnoc2 : Continuous
        (fun q : (Fin 7 → ℝ) × (Fin 2 → ℝ) => Fin.snoc (α := fun _ => ℝ) (tail6 q.1) (-q.2 1)) :=
      continuous_pi fun i => Fin.lastCases
        (by
          simp only [Fin.snoc_last]
          exact ((continuous_apply (1 : Fin 2)).comp continuous_snd).neg)
        (fun j => by
          simp only [Fin.snoc_castSucc, tail6]
          exact (continuous_apply j.succ).comp continuous_fst) i
    refine continuousOn_two_closed
      (hS6S1_closed.inter (isClosed_le continuous_const ((continuous_apply 0).comp continuous_snd)))
      (hS6S1_closed.inter
        (isClosed_le ((continuous_apply 0).comp continuous_snd) continuous_const)) ?_ ?_
    · refine (hwC_cont.comp hsnoc1.continuousOn
        (fun q hq => hsnoc_C7 _ (htail_D6 _ hq.1.1) _ (hv1_abs _ hq.1.2))).congr fun q hq => ?_
      dsimp only [wHalf, Function.comp_apply]; rw [if_pos (show 0 ≤ q.2 0 from hq.2)]
    · refine ((hwC_cont.comp hsnoc2.continuousOn
        (fun q hq => hsnoc_C7 _ (htail_D6 _ hq.1.1) _ (by simpa using hv1_abs _ hq.1.2))).neg).congr
        fun q hq => ?_
      dsimp only [wHalf, Function.comp_apply, Pi.neg_apply]
      by_cases h0 : q.2 0 = 0
      · rcases hv0_zero_v1 q.2 hq.1.2 h0 with hv1 | hv1
        · rw [if_pos (by linarith), hv1, hwC_v_bdry _ (htail_D6 _ hq.1.1), neg_neg]
        · rw [if_pos (by linarith), hv1, neg_neg, hwC_v_bdry _ (htail_D6 _ hq.1.1)]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (show q.2 0 ≤ 0 from hq.2) h0))]
  have hwFull_cont : ContinuousOn (fun q : (Fin 7 → ℝ) × (Fin 2 → ℝ) => wFull q.1 q.2) S6S1 := by
    let A := S6S1 ∩ { q | 0 ≤ q.1 0 }
    let B := S6S1 ∩ { q | q.1 0 ≤ 0 }
    have hAB_eq : A ∪ B = S6S1 := by
      ext q; simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_total 0 (q.1 0) with h0 | h0
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h0⟩
    rw [← hAB_eq]
    refine continuousOn_two_closed
      (hS6S1_closed.inter (isClosed_le continuous_const ((continuous_apply 0).comp continuous_fst)))
      (hS6S1_closed.inter
        (isClosed_le ((continuous_apply 0).comp continuous_fst) continuous_const)) ?_ ?_
    · exact (hwHalf_cont.mono (fun _ h => h.1)).congr fun q hq => by
        dsimp only [wFull]; rw [if_pos (show 0 ≤ q.1 0 from hq.2)]
    · refine ((hwHalf_cont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
        (fun q hq => ⟨by simp [hq.1.1], hq.1.2⟩)).neg).congr fun q hq => ?_
      change wFull q.1 q.2 = -wHalf (-q.1) q.2
      dsimp only [wFull]
      by_cases h0 : q.1 0 = 0
      · rw [if_pos (by linarith), hwHalf_u_bdry q.1 q.2 hq.1.1 hq.1.2 h0, neg_neg]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (show q.1 0 ≤ 0 from hq.2) h0))]
  -- Orthogonality & unit norm of wFull
  have hwC_orth : ∀ p ∈ C7,
      dotProduct (wC p) (wC p) = 1 ∧
      dotProduct (embU (u6 p)) (wC p) = 0 ∧
      dotProduct (embV (v2 p)) (wC p) = 0 := by
    intro p hp
    have hP := hwC_prop p hp
    have hprops := Lsub9_props hs ⟨γC p, hγC_ortho p hp⟩
    have hsym : (LOf9 s γC p).transpose = LOf9 s γC p := by
      rw [LOf9_of_mem s γC (hγC_ortho p hp)]; exact hprops.1.1
    have hLu : (LOf9 s γC p).mulVec (embU (u6 p)) = 0 := by
      rw [LOf9_of_mem s γC (hγC_ortho p hp)]; exact hprops.2.1
    have hLv : (LOf9 s γC p).mulVec (embV (v2 p)) = 0 := by
      rw [LOf9_of_mem s γC (hγC_ortho p hp)]; exact hprops.2.2
    refine ⟨hP.1, ?_, ?_⟩
    · rw [← hP.2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hLu, zero_dotProduct]
    · rw [← hP.2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hLv, zero_dotProduct]
  have hu6_eq : ∀ u : Fin 7 → ℝ, dotProduct u u = 1 → 0 ≤ u 0 →
      ∀ t : ℝ, u6 (Fin.snoc (tail6 u) t) = u := by
    intro u hu hu0 t
    ext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [u6, Fin.cons_zero, Fin.snoc_castSucc]
      have h1 : 1 - ∑ j : Fin 6, tail6 u j * tail6 u j = (u 0) ^ 2 := by
        rw [dotProduct, Fin.sum_univ_succ] at hu
        have hsq : u 0 * u 0 + ∑ j : Fin 6, tail6 u j * tail6 u j = 1 := hu
        rw [sq]; linarith [hsq]
      rw [h1, Real.sqrt_sq hu0]
    · simp [u6, tail6]
  have hv2_eq : ∀ v : Fin 2 → ℝ, dotProduct v v = 1 → 0 ≤ v 0 →
      ∀ y : Fin 6 → ℝ, v2 (Fin.snoc y (v 1)) = v := by
    intro v hv hv0 y
    have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
    ext k; fin_cases k
    · change Real.sqrt (1 - (Fin.snoc (α := fun _ => ℝ) y (v 1) (Fin.last 6)) ^ 2) = v 0
      rw [Fin.snoc_last]
      have h1 : 1 - (v 1) ^ 2 = (v 0) ^ 2 := by
        rw [dotProduct, Fin.sum_univ_two] at hv
        rw [sq, sq]; linarith [hv]
      rw [h1, Real.sqrt_sq hv0]
    · change Fin.snoc (α := fun _ => ℝ) y (v 1) (Fin.last 6) = v 1
      rw [Fin.snoc_last]
  have hwHalf_orth : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 → 0 ≤ u 0 →
      dotProduct (wHalf u v) (wHalf u v) = 1 ∧
      dotProduct (embU u) (wHalf u v) = 0 ∧
      dotProduct (embV v) (wHalf u v) = 0 := by
    intro u v hu hv hu0
    dsimp only [wHalf]; split_ifs with hv0
    · have hp := hsnoc_C7 (tail6 u) (htail_D6 u hu) (v 1) (hv1_abs v hv)
      have h := hwC_orth _ hp
      rwa [hu6_eq u hu hu0, hv2_eq v hv hv0] at h
    · have hnv : dotProduct (-v) (-v) = 1 := by simp [hv]
      have hnv0 : 0 ≤ (-v) 0 := by simp; linarith
      have hp := hsnoc_C7 (tail6 u) (htail_D6 u hu) ((-v) 1) (hv1_abs (-v) hnv)
      have h := hwC_orth _ hp
      rw [hu6_eq u hu hu0, hv2_eq (-v) hnv hnv0] at h
      refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
      have hembneg : embV (-v) = -embV v := by
        ext k
        refine Fin.addCases (m := 7) (n := 2) (fun j => by simp [embV]) (fun r => by simp [embV]) k
      rw [hembneg, neg_dotProduct, neg_eq_zero] at h
      simpa using h.2.2
  have hwFull_orth : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
      dotProduct (wFull u v) (wFull u v) = 1 ∧
      dotProduct (embU u) (wFull u v) = 0 ∧
      dotProduct (embV v) (wFull u v) = 0 := by
    intro u v hu hv
    dsimp only [wFull]; split_ifs with hu0
    · exact hwHalf_orth u v hu hv hu0
    · have hnu : dotProduct (-u) (-u) = 1 := by simp [hu]
      have hnu0 : 0 ≤ (-u) 0 := by simp; linarith
      have h := hwHalf_orth (-u) v hnu hv hnu0
      have hembneg : embU (-u) = -embU u := by
        ext k
        refine Fin.addCases (m := 7) (n := 2) (fun j => by simp [embU]) (fun r => by simp [embU]) k
      rw [hembneg, neg_dotProduct, neg_eq_zero] at h
      exact ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2⟩
  -- Extract h and f
  let h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v =>
    -(v 1) * wFull u v 7 + (v 0) * wFull u v 8
  let f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ) := fun u v j =>
    wFull u v (Fin.castAdd 2 j)
  refine ⟨h, f, ?_, ?_, ?_⟩
  · exact (((((continuous_apply 1).comp continuous_snd).neg).continuousOn).mul
      ((continuous_apply 7).comp_continuousOn hwFull_cont)).add
      ((((continuous_apply 0).comp continuous_snd).continuousOn).mul
      ((continuous_apply 8).comp_continuousOn hwFull_cont))
  · exact continuousOn_pi.mpr fun j =>
      (continuous_apply (Fin.castAdd 2 j)).comp_continuousOn hwFull_cont
  · intro u v hu hv
    have ho := hwFull_orth u v hu hv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [h]; rw [hwFull_u_neg u v hu hv]; simp; ring
    · dsimp only [h]; rw [hwFull_v_neg u v hu hv]; simp
    · ext j; dsimp only [f]; rw [hwFull_u_neg u v hu hv]; simp
    · ext j; dsimp only [f]; rw [hwFull_v_neg u v hu hv]; simp
    · have h1 := ho.2.1
      rw [dotProduct, Fin.sum_univ_add (a := 7) (b := 2)] at h1
      simp only [embU, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at h1
      exact h1
    · have h1 := ho.1
      have h2 := ho.2.2
      rw [dotProduct, Fin.sum_univ_add (a := 7) (b := 2), Fin.sum_univ_two] at h1
      rw [dotProduct, Fin.sum_univ_add (a := 7) (b := 2)] at h2
      simp only [embV, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Fin.sum_univ_two] at h2
      rw [dotProduct, Fin.sum_univ_two] at hv
      have h7 : Fin.natAdd 7 (0 : Fin 2) = 7 := rfl
      have h8 : Fin.natAdd 7 (1 : Fin 2) = 8 := rfl
      rw [h7, h8] at h1 h2
      have hh2 : (h u v) ^ 2 = wFull u v 7 * wFull u v 7 + wFull u v 8 * wFull u v 8 := by
        dsimp only [h]; nlinarith [hv, h2]
      rw [hh2]
      change (wFull u v 7 * wFull u v 7 + wFull u v 8 * wFull u v 8) +
        ∑ j : Fin 7, wFull u v (Fin.castAdd 2 j) * wFull u v (Fin.castAdd 2 j) = 1
      linarith [h1]

private theorem section_to_cases
    {hAB : ({2, 9} : Finset ℕ) ⊆ {2, 3, 9}}
    {s : FlagManifold 9 {2, 9} → FlagManifold 9 {2, 3, 9}}
    (hs : IsContinuousSection hAB s) :
    (∃ W : (Fin 8 → ℝ) → (Fin 8 → ℝ),
      ContinuousOn W { u : Fin 8 → ℝ | dotProduct u u = 1 } ∧
      (∀ u, dotProduct u u = 1 → W (-u) = W u) ∧
      (∀ u, dotProduct u u = 1 → dotProduct u (W u) = 0) ∧
      (∀ u, dotProduct u u = 1 → dotProduct (W u) (W u) = 1)) ∨
    (∃ (h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ) (f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)),
      ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h p.1 p.2)
        { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 } ∧
      ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f p.1 p.2)
        { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 } ∧
      (∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
        h (-u) v = -h u v ∧ h u (-v) = h u v ∧
        f (-u) v = -f u v ∧ f u (-v) = -f u v ∧
        dotProduct u (f u v) = 0 ∧
        (h u v) ^ 2 + dotProduct (f u v) (f u v) = 1)) := by
  obtain ⟨wRect, hcont, hprop, h0, h1, hε | hε⟩ := rect_homotopy_lift hs
  · exact Or.inl (section_case_pos hs hcont hprop hε)
  · exact Or.inr (section_case_neg hs hcont hprop h0 h1 hε)

/-! ### Case ε = -1: No continuous equivariant (h, f) on S^6 × S^1 -/

private def A7 (u : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, -u 2, u 1, -u 4, u 3, -u 6, u 5]

private def B7 (u : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![u 5, u 3, -u 4, -u 1, u 2, -u 0, 0]

private def h0Ref (u : Fin 7 → ℝ) (_ : Fin 2 → ℝ) : ℝ := u 0

private def f0Ref (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) : Fin 7 → ℝ :=
  v 0 • A7 u + v 1 • B7 u

private lemma A7_orth (u : Fin 7 → ℝ) : dotProduct u (A7 u) = 0 := by
  simp only [dotProduct, Fin.sum_univ_seven, A7, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
  ring

private lemma B7_orth (u : Fin 7 → ℝ) : dotProduct u (B7 u) = 0 := by
  simp only [dotProduct, Fin.sum_univ_seven, B7, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
  ring

private lemma f0Ref_orth (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) : dotProduct u (f0Ref u v) = 0 := by
  simp [f0Ref, dotProduct_add, dotProduct_smul, A7_orth, B7_orth]

private lemma A7_neg (u : Fin 7 → ℝ) : A7 (-u) = -A7 u := by
  ext i; fin_cases i <;> simp [A7]

private lemma B7_neg (u : Fin 7 → ℝ) : B7 (-u) = -B7 u := by
  ext i; fin_cases i <;> simp [B7]

private lemma h0Ref_symm (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    h0Ref (-u) v = -h0Ref u v ∧ h0Ref u (-v) = h0Ref u v := by
  simp [h0Ref]

private lemma f0Ref_symm (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    f0Ref (-u) v = -f0Ref u v ∧ f0Ref u (-v) = -f0Ref u v := by
  constructor
  · simp [f0Ref, A7_neg, B7_neg, smul_neg]; abel
  · simp [f0Ref, neg_smul]; abel

private lemma h0f0_zeros {u : Fin 7 → ℝ} {v : Fin 2 → ℝ}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1)
    (hh : h0Ref u v = 0) (hf : f0Ref u v = 0) :
    (∀ j : Fin 6, u j.castSucc = 0) ∧ u 6 ^ 2 = 1 ∧ v 0 = 0 := by
  have hu0 : u 0 = 0 := hh
  have hv1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [dotProduct, Fin.sum_univ_two] at hv; nlinarith
  have hfc : ∀ i : Fin 7, f0Ref u v i = 0 := fun i => congrFun hf i
  have hf0 : v 1 * u 5 = 0 := by simpa [f0Ref, A7, B7] using hfc 0
  have hf6 : v 0 * u 5 = 0 := by simpa [f0Ref, A7, B7] using hfc 6
  have hu5 : u 5 = 0 := by
    have hsq : (v 0 ^ 2 + v 1 ^ 2) * u 5 ^ 2 = 0 := by
      calc (v 0 ^ 2 + v 1 ^ 2) * u 5 ^ 2 = (v 0 * u 5) ^ 2 + (v 1 * u 5) ^ 2 := by ring
        _ = 0 := by rw [hf6, hf0]; norm_num
    rw [hv1, one_mul] at hsq
    exact sq_eq_zero_iff.mp hsq
  have hf5 : -(v 0 * u 6) = 0 := by simpa [f0Ref, A7, B7, hu0] using hfc 5
  have hf1 : -(v 0 * u 2) + v 1 * u 3 = 0 := by simpa [f0Ref, A7, B7] using hfc 1
  have hf2 : v 0 * u 1 - v 1 * u 4 = 0 := by
    have := hfc 2; simp only [f0Ref, A7, B7, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at this; linarith
  have hf3 : -(v 0 * u 4) - v 1 * u 1 = 0 := by
    have := hfc 3; simp only [f0Ref, A7, B7, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at this; linarith
  have hf4 : v 0 * u 3 + v 1 * u 2 = 0 := by
    have := hfc 4; simp only [f0Ref, A7, B7, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at this; linarith
  have hu23 : u 2 ^ 2 + u 3 ^ 2 = 0 := by
    have hsq : (v 0 ^ 2 + v 1 ^ 2) * (u 2 ^ 2 + u 3 ^ 2) =
        (-(v 0 * u 2) + v 1 * u 3) ^ 2 + (v 0 * u 3 + v 1 * u 2) ^ 2 := by ring
    rw [hv1, one_mul, hf1, hf4] at hsq; norm_num at hsq; exact hsq
  have hu14 : u 1 ^ 2 + u 4 ^ 2 = 0 := by
    have hsq : (v 0 ^ 2 + v 1 ^ 2) * (u 1 ^ 2 + u 4 ^ 2) =
        (v 0 * u 1 - v 1 * u 4) ^ 2 + (-(v 0 * u 4) - v 1 * u 1) ^ 2 := by ring
    rw [hv1, one_mul, hf2, hf3] at hsq; norm_num at hsq; exact hsq
  have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 4)]
  have hu4 : u 4 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 4)]
  have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
  have hu3 : u 3 = 0 := by nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
  have hu6_sq : u 6 ^ 2 = 1 := by
    rw [dotProduct, Fin.sum_univ_seven] at hu
    simp only [hu0, hu1, hu2, hu3, hu4, hu5, mul_zero, zero_add] at hu
    nlinarith
  have hv0 : v 0 = 0 := by
    have hu6_ne : u 6 ≠ 0 := by intro h; rw [h] at hu6_sq; norm_num at hu6_sq
    exact (mul_eq_zero.mp (neg_eq_zero.mp hf5)).resolve_right hu6_ne
  refine ⟨fun j => by fin_cases j <;> assumption, hu6_sq, hv0⟩

/-! ### Pullback Map from S^6 × S^1 to [-1, 1]^7 -/

private def q6 (x : Fin 6 → ℝ) : ℝ :=
  (∏ j : Fin 6, (1 - (x j) ^ 2)) ^ 2

private lemma q6_nonneg (x : Fin 6 → ℝ) : 0 ≤ q6 x := sq_nonneg _

private lemma q6_zero : q6 0 = 1 := by simp [q6]

private lemma q6_neg (x : Fin 6 → ℝ) : q6 (-x) = q6 x := by simp [q6]

private lemma q6_eq_zero_iff (x : Fin 6 → ℝ) : q6 x = 0 ↔ ∃ j : Fin 6, (x j) ^ 2 = 1 := by
  simp only [q6, sq_eq_zero_iff, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩

private lemma denom6_pos (x : Fin 6 → ℝ) : 0 < dotProduct x x + (q6 x) ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp [q6_zero]
  · linarith [dot_self_pos hx, sq_nonneg (q6 x)]

private noncomputable def psi6 (x : Fin 6 → ℝ) : Fin 7 → ℝ :=
  (Real.sqrt (dotProduct x x + (q6 x) ^ 2))⁻¹ • Fin.snoc x (q6 x)

private lemma contDiffAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) x) :
    ContDiffAt ℝ k (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y :=
      funext fun y => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma psi6_dot (x : Fin 6 → ℝ) : dotProduct (psi6 x) (psi6 x) = 1 := by
  have hd : 0 < dotProduct x x + (q6 x) ^ 2 := denom6_pos x
  have hsn : dotProduct (Fin.snoc (α := fun _ => ℝ) x (q6 x))
      (Fin.snoc (α := fun _ => ℝ) x (q6 x)) =
      dotProduct x x + (q6 x) ^ 2 := by
    rw [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last]
    simp [dotProduct, sq]
  simp only [psi6, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsn]
  rw [show (Real.sqrt _)⁻¹ * ((Real.sqrt _)⁻¹ * (dotProduct x x + q6 x ^ 2)) =
      ((Real.sqrt _)⁻¹ * (Real.sqrt _)⁻¹) * (dotProduct x x + q6 x ^ 2) by ring,
      ← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne']

private lemma psi6_last_nonneg (x : Fin 6 → ℝ) : 0 ≤ psi6 x 6 := by
  have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
  rw [← hlast6]
  simp only [psi6, Pi.smul_apply, Fin.snoc_last, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (q6_nonneg x)

private lemma psi6_zero : psi6 0 = Pi.single 6 1 := by
  have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (Real.sqrt (dotProduct (0 : Fin 6 → ℝ) 0 + (q6 0) ^ 2))⁻¹ *
      Fin.snoc (α := fun _ => ℝ) (0 : Fin 6 → ℝ) (q6 0) (Fin.last 6) =
      (Pi.single (M := fun _ => ℝ) (6 : Fin 7) (1 : ℝ)) (Fin.last 6)
    rw [Fin.snoc_last, hlast6]; simp [q6_zero]
  · change (Real.sqrt (dotProduct (0 : Fin 6 → ℝ) 0 + (q6 0) ^ 2))⁻¹ *
      Fin.snoc (α := fun _ => ℝ) (0 : Fin 6 → ℝ) (q6 0) j.castSucc =
      (Pi.single (M := fun _ => ℝ) (6 : Fin 7) (1 : ℝ)) j.castSucc
    rw [Fin.snoc_castSucc, Pi.single_eq_of_ne (show j.castSucc ≠ 6 from by
      rw [← hlast6]; exact Fin.castSucc_ne_last j)]
    simp

private lemma contDiff_q6 : ContDiff ℝ ⊤ q6 := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (contDiffAt_finset_prod fun j _ =>
    (contDiff_const.sub ((contDiff_apply ℝ ℝ j).pow 2)).contDiffAt).pow 2

private lemma contDiff_psi6 : ContDiff ℝ ⊤ psi6 := by
  have hdot : ContDiff ℝ ⊤ (fun x : Fin 6 → ℝ => dotProduct x x) :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).mul (contDiff_apply ℝ ℝ j)
  have hden : ContDiff ℝ ⊤ (fun x : Fin 6 → ℝ => dotProduct x x + (q6 x) ^ 2) :=
    hdot.add (contDiff_q6.pow 2)
  have hinv : ContDiff ℝ ⊤ (fun x : Fin 6 → ℝ => (Real.sqrt (dotProduct x x + (q6 x) ^ 2))⁻¹) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have h1 : ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ => Real.sqrt (dotProduct y y + (q6 y) ^ 2)) x :=
      (ContDiffAt.sqrt contDiffAt_id (denom6_pos x).ne').comp x hden.contDiffAt
    exact h1.inv (Real.sqrt_pos.mpr (denom6_pos x)).ne'
  have hsnoc : ContDiff ℝ ⊤ (fun x : Fin 6 → ℝ => Fin.snoc (α := fun _ => ℝ) x (q6 x)) := by
    rw [contDiff_pi]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using contDiff_q6
    · simpa only [Fin.snoc_castSucc] using contDiff_apply ℝ ℝ j
  exact hinv.smul hsnoc

private noncomputable def vS1 (t : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (Real.pi * t / 2), Real.cos (Real.pi * t / 2)]

private lemma vS1_dot (t : ℝ) : dotProduct (vS1 t) (vS1 t) = 1 := by
  rw [dotProduct, Fin.sum_univ_two]
  simp only [vS1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h := Real.sin_sq_add_cos_sq (Real.pi * t / 2); nlinarith

private lemma vS1_zero : vS1 0 = ![0, 1] := by simp [vS1]

private lemma vS1_neg_one : vS1 (-1) = -vS1 1 := by
  ext i; fin_cases i
  · simp [vS1, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  · simp [vS1, neg_div, Real.cos_neg, Real.cos_pi_div_two]

private lemma contDiff_vS1 : ContDiff ℝ ⊤ vS1 := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · exact Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 2)
  · exact Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)

private noncomputable def frame6 (u : Fin 7 → ℝ) (j : Fin 6) : Fin 7 → ℝ :=
  Pi.single j.castSucc 1 - (u j.castSucc / (1 + u 6)) • (u + Pi.single 6 1)

private lemma frame6_dot_apply {u w : Fin 7 → ℝ} (huw : dotProduct u w = 0) (j : Fin 6) :
    dotProduct (frame6 u j) w = w j.castSucc - (u j.castSucc / (1 + u 6)) * w 6 := by
  simp only [frame6, sub_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul, huw, zero_add]
  have h1 : dotProduct (Pi.single j.castSucc (1 : ℝ) : Fin 7 → ℝ) w = w j.castSucc := by
    simp [dotProduct, Pi.single_apply]
  have h2 : dotProduct (Pi.single (6 : Fin 7) (1 : ℝ)) w = w 6 := by
    simp [dotProduct, Pi.single_apply]
  rw [h1, h2]

private lemma frame6_parseval {u w : Fin 7 → ℝ} (hu : dotProduct u u = 1)
    (h1u : 1 + u 6 ≠ 0) (huw : dotProduct u w = 0) :
    (∑ j : Fin 6, (dotProduct (frame6 u j) w) ^ 2) = dotProduct w w := by
  simp_rw [frame6_dot_apply huw, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
  have hw_sum : ∑ j : Fin 6, (w j.castSucc) ^ 2 = dotProduct w w - (w 6) ^ 2 := by
    have h1 : dotProduct w w = (∑ j : Fin 6, w j.castSucc * w j.castSucc) + w 6 * w 6 := by
      rw [dotProduct, Fin.sum_univ_castSucc, hlast6]
    simp_rw [sq]; linarith
  have hu_sum : ∑ j : Fin 6, (u j.castSucc) ^ 2 = 1 - (u 6) ^ 2 := by
    rw [dotProduct, Fin.sum_univ_castSucc, hlast6] at hu
    simp_rw [sq]; linarith
  have huw_sum : ∑ j : Fin 6, u j.castSucc * w j.castSucc = -(u 6 * w 6) := by
    rw [dotProduct, Fin.sum_univ_castSucc, hlast6] at huw; linarith
  have hmid : ∑ j : Fin 6, 2 * w j.castSucc * (u j.castSucc / (1 + u 6) * w 6) =
      2 * (w 6 / (1 + u 6)) * (-(u 6 * w 6)) := by
    rw [← huw_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsq : ∑ j : Fin 6, (u j.castSucc / (1 + u 6) * w 6) ^ 2 =
      (w 6 / (1 + u 6)) ^ 2 * (1 - (u 6) ^ 2) := by
    rw [← hu_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hw_sum, hmid, hsq]
  field_simp [h1u]
  ring

private lemma contDiff_frame6_psi6 (j : Fin 6) :
    ContDiff ℝ ⊤ (fun x : Fin 6 → ℝ => frame6 (psi6 x) j) := by
  have hden : ∀ x, 1 + psi6 x 6 ≠ 0 := fun x => by linarith [psi6_last_nonneg x]
  have hdiv : ContDiff ℝ ⊤ (fun x : Fin 6 → ℝ => psi6 x j.castSucc / (1 + psi6 x 6)) :=
    ((contDiff_apply ℝ ℝ j.castSucc).comp contDiff_psi6).div
      (contDiff_const.add ((contDiff_apply ℝ ℝ 6).comp contDiff_psi6)) hden
  exact contDiff_const.sub (hdiv.smul (contDiff_psi6.add contDiff_const))

private noncomputable def pullback7
    (h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ))
    (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let x : Fin 6 → ℝ := fun j => z j.castSucc
  let u := psi6 x
  let v := vS1 (z 6)
  Fin.cons (h u v) (fun j : Fin 6 => dotProduct (frame6 u j) (f u v))

private lemma pullback7_dot {h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)}
    (horth : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 → dotProduct u (f u v) = 0)
    (z : Fin 7 → ℝ) :
    let x : Fin 6 → ℝ := fun j => z j.castSucc
    dotProduct (pullback7 h f z) (pullback7 h f z) =
      (h (psi6 x) (vS1 (z 6))) ^ 2 +
        dotProduct (f (psi6 x) (vS1 (z 6))) (f (psi6 x) (vS1 (z 6))) := by
  dsimp only
  let x : Fin 6 → ℝ := fun j => z j.castSucc
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [pullback7, Fin.cons_zero, Fin.cons_succ]
  have h1u : 1 + psi6 x 6 ≠ 0 := by linarith [psi6_last_nonneg x]
  have hpar := frame6_parseval (psi6_dot x) h1u
    (horth (psi6 x) (vS1 (z 6)) (psi6_dot x) (vS1_dot (z 6)))
  simp_rw [← sq]
  rw [hpar]

private lemma contDiff_pullback7 {h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)}
    (hh : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h p.1 p.2))
    (hf : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f p.1 p.2)) :
    ContDiff ℝ ⊤ (pullback7 h f) := by
  have hx : ContDiff ℝ ⊤ (fun z : Fin 7 → ℝ => (fun j : Fin 6 => z j.castSucc)) :=
    contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ j.castSucc
  have hu : ContDiff ℝ ⊤ (fun z : Fin 7 → ℝ => psi6 (fun j => z j.castSucc)) :=
    contDiff_psi6.comp hx
  have hv : ContDiff ℝ ⊤ (fun z : Fin 7 → ℝ => vS1 (z 6)) :=
    contDiff_vS1.comp (contDiff_apply ℝ ℝ 6)
  have hf' : ContDiff ℝ ⊤ (fun z : Fin 7 → ℝ => f (psi6 (fun j => z j.castSucc)) (vS1 (z 6))) :=
    hf.comp (hu.prodMk hv)
  rw [contDiff_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [pullback7, Fin.cons_zero]
    exact hh.comp (hu.prodMk hv)
  · simp only [pullback7, Fin.cons_succ]
    exact ContDiff.sum fun k _ =>
      ((contDiff_apply ℝ ℝ k).comp ((contDiff_frame6_psi6 j).comp hx)).mul
      ((contDiff_apply ℝ ℝ k).comp hf')

/-! ### Boundary Transformation Matrices Dflip7 and Mrefl7 -/

private def Dflip7 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal (Fin.cons 1 (fun _ : Fin 6 => (-1 : ℝ)))

private lemma Dflip7_det : Dflip7.det = 1 := by
  rw [Dflip7, Matrix.det_diagonal, Fin.prod_univ_succ]
  norm_num

private lemma Dflip7_mulVec_dot (w : Fin 7 → ℝ) :
    dotProduct (Dflip7.mulVec w) (Dflip7.mulVec w) = dotProduct w w := by
  simp only [Dflip7, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma VSph_Dflip7 (w : Fin 7 → ℝ) :
    VSph 6 (Dflip7.mulVec w) = Dflip7.mulVec (VSph 6 w) := by
  dsimp only [VSph]
  rw [Dflip7_mulVec_dot, Matrix.mulVec_smul]

private lemma pullback7_t_flip
    {h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)}
    (hhv : ∀ u v, h u (-v) = h u v) (hfv : ∀ u v, f u (-v) = -f u v)
    (z : Fin 7 → ℝ) :
    pullback7 h f (Function.update z 6 (-1)) =
      Dflip7.mulVec (pullback7 h f (Function.update z 6 1)) := by
  have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
  have hx : (fun j : Fin 6 => Function.update z 6 (-1) j.castSucc) =
      (fun j : Fin 6 => Function.update z 6 1 j.castSucc) := by
    ext j
    have hne : j.castSucc ≠ (6 : Fin 7) := by rw [← hlast6]; exact Fin.castSucc_ne_last j
    simp [Function.update_of_ne hne]
  have h6m : Function.update z 6 (-1) 6 = -1 := Function.update_self 6 (-1) z
  have h6p : Function.update z 6 1 6 = 1 := Function.update_self 6 1 z
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [pullback7, Dflip7, Matrix.mulVec_diagonal, hx, vS1_neg_one, hhv]
  · simp [pullback7, Dflip7, Matrix.mulVec_diagonal, hx, vS1_neg_one, hfv, dotProduct_neg]

private def Mrefl7 (y : Fin 6 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r c =>
    Fin.cases (Fin.cases (-1) (fun _ => 0) c)
      (fun j => Fin.cases 0 (fun k => 2 * y j * y k - if j = k then 1 else 0) c) r

private lemma Mrefl7_det {y : Fin 6 → ℝ} (hy : dotProduct y y = 1) : (Mrefl7 y).det = 1 := by
  let R : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ := fun v =>
    (2 : ℝ) • rank1Proj v - 1
  have hblock : ∀ v : Fin 6 → ℝ, (Mrefl7 v).det = -(R v).det := by
    intro v
    rw [Matrix.det_succ_row_zero]
    rw [Fin.sum_univ_succ]
    have hrest : ∑ j : Fin 6, (-1 : ℝ) ^ (j.succ : ℕ) * Mrefl7 v 0 j.succ *
        ((Mrefl7 v).submatrix Fin.succ j.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Mrefl7]
    rw [hrest, add_zero]
    have hsub : (Mrefl7 v).submatrix Fin.succ (0 : Fin 7).succAbove = R v := by
      ext j k
      simp [Mrefl7, R, rank1Proj, Matrix.vecMulVec_apply, Matrix.one_apply]
      ring
    rw [hsub]
    simp [Mrefl7]
  rw [hblock y]
  -- Prove (R v).det = -1 on S^5 via connectedness + R^2 = 1
  let S5 : Set (Fin 6 → ℝ) := { v | dotProduct v v = 1 }
  have hR_sq : ∀ v ∈ S5, R v * R v = 1 := by
    intro v hv
    dsimp only [R]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      rank1Proj_mul, show dotProduct v v = 1 from hv, one_smul, smul_smul, mul_one, one_mul]
    ext i j
    by_cases hij : i = j <;>
      simp [hij, rank1Proj, Matrix.vecMulVec_apply, Matrix.one_apply] <;> ring
  have hR_det_val : ∀ v ∈ S5, (R v).det = 1 ∨ (R v).det = -1 := by
    intro v hv
    have h1 : (R v).det ^ 2 = 1 := by
      rw [sq, ← Matrix.det_mul, hR_sq v hv, Matrix.det_one]
    exact sq_eq_one_iff.mp h1
  have hR_cont : Continuous (fun v : Fin 6 → ℝ => (R v).det) := by
    refine Continuous.matrix_det (continuous_pi fun j => continuous_pi fun k => ?_)
    have heq : (fun v : Fin 6 → ℝ => R v j k) =
        fun v => 2 * (v j * v k) - if j = k then 1 else 0 := by
      funext v; simp [R, rank1Proj, Matrix.vecMulVec_apply, Matrix.one_apply]
    rw [heq]
    exact (continuous_const.mul ((continuous_apply j).mul (continuous_apply k))).sub
      continuous_const
  let e0 : Fin 6 → ℝ := Pi.single 0 1
  have he0_S5 : e0 ∈ S5 := by
    change dotProduct e0 e0 = 1; simp [e0, dotProduct, Pi.single_apply]
  have hR_e0 : (R e0).det = -1 := by
    have hdiag : R e0 = Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ℝ) else -1) := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [R, e0, rank1Proj, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.diagonal_apply,
          Pi.single_apply] <;> norm_num
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_six]
    simp
  have hconst := const_sign_of_isConnected (sphere_pathConnected (by omega)).isConnected
    hR_cont.continuousOn hR_det_val he0_S5 y hy
  rw [hconst, hR_e0, neg_neg]

private lemma pullback7_neg_x
    {h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ}
    {f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)}
    (hhu : ∀ u v, h (-u) v = -h u v) (hfu : ∀ u v, f (-u) v = -f u v)
    (horth : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 → dotProduct u (f u v) = 0)
    {x : Fin 6 → ℝ} (hx : x ≠ 0) (hq : q6 x = 0) (t : ℝ) :
    let y : Fin 6 → ℝ := (Real.sqrt (dotProduct x x))⁻¹ • x
    pullback7 h f (Fin.snoc (-x) t) = (Mrefl7 y).mulVec (pullback7 h f (Fin.snoc x t)) := by
  dsimp only
  let y : Fin 6 → ℝ := (Real.sqrt (dotProduct x x))⁻¹ • x
  have hxpos : 0 < dotProduct x x := dot_self_pos hx
  have hy_dot : dotProduct y y = 1 := by
    simp only [y, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show (Real.sqrt _)⁻¹ * ((Real.sqrt _)⁻¹ * dotProduct x x) =
        ((Real.sqrt _)⁻¹ * (Real.sqrt _)⁻¹) * dotProduct x x by ring,
        ← mul_inv, Real.mul_self_sqrt hxpos.le, inv_mul_cancel₀ hxpos.ne']
  have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
  have hpsi_pos : psi6 x = Fin.snoc y 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Real.sqrt (dotProduct x x + (q6 x) ^ 2))⁻¹ *
        Fin.snoc (α := fun _ => ℝ) x (q6 x) (Fin.last 6) =
        Fin.snoc (α := fun _ => ℝ) y 0 (Fin.last 6)
      rw [Fin.snoc_last, Fin.snoc_last, hq, mul_zero]
    · simp [psi6, hq, y]
  have hpsi_neg : psi6 (-x) = -psi6 x := by
    have hqn : q6 (-x) = 0 := by rw [q6_neg, hq]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Real.sqrt (dotProduct (-x) (-x) + (q6 (-x)) ^ 2))⁻¹ *
        Fin.snoc (α := fun _ => ℝ) (-x) (q6 (-x)) (Fin.last 6) =
        -((Real.sqrt (dotProduct x x + (q6 x) ^ 2))⁻¹ *
        Fin.snoc (α := fun _ => ℝ) x (q6 x) (Fin.last 6))
      rw [Fin.snoc_last, Fin.snoc_last, hq, hqn, mul_zero, mul_zero, neg_zero]
    · simp [psi6, hq, hqn]
  have hu : dotProduct (psi6 x) (psi6 x) = 1 := psi6_dot x
  have hv : dotProduct (vS1 t) (vS1 t) = 1 := vS1_dot t
  set w := f (psi6 x) (vS1 t)
  have huw : dotProduct (psi6 x) w = 0 := horth _ _ hu hv
  have hyw : ∑ k : Fin 6, y k * w k.castSucc = 0 := by
    have h1 := huw
    rw [hpsi_pos, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul, add_zero] at h1
    simpa using h1
  have hsnoc_t1 : Fin.snoc (α := fun _ => ℝ) (-x) t 6 = t := by rw [← hlast6, Fin.snoc_last]
  have hsnoc_t2 : Fin.snoc (α := fun _ => ℝ) x t 6 = t := by rw [← hlast6, Fin.snoc_last]
  have hsnoc_x1 : (fun j : Fin 6 => Fin.snoc (α := fun _ => ℝ) (-x) t j.castSucc) = -x := by
    ext j; simp
  have hsnoc_x2 : (fun j : Fin 6 => Fin.snoc (α := fun _ => ℝ) x t j.castSucc) = x := by
    ext j; simp
  ext r
  refine Fin.cases ?_ (fun j => ?_) r
  · simp only [pullback7, hsnoc_x1, hsnoc_x2, hsnoc_t1, hsnoc_t2, Fin.cons_zero, hpsi_neg, hhu]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp [Mrefl7]
  · simp only [pullback7, hsnoc_x1, hsnoc_x2, hsnoc_t1, hsnoc_t2, Fin.cons_succ, hpsi_neg, hfu]
    have hnu : dotProduct (-psi6 x) (-w) = 0 := by simp [huw]
    change dotProduct (frame6 (-psi6 x) j) (-w) = _
    rw [frame6_dot_apply hnu j]
    have h6 : psi6 x 6 = 0 := by rw [hpsi_pos, ← hlast6, Fin.snoc_last]
    have hj_u : psi6 x j.castSucc = y j := by rw [hpsi_pos, Fin.snoc_castSucc]
    simp only [Pi.neg_apply, h6, hj_u, neg_zero, add_zero, div_one, neg_mul, mul_neg,
      sub_neg_eq_add]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [Mrefl7, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
      Fin.cons_succ, zero_mul, zero_add]
    have hterm : ∀ k : Fin 6, dotProduct (frame6 (psi6 x) k) w = w k.castSucc - y k * w 6 := by
      intro k
      rw [frame6_dot_apply huw k, h6, add_zero, div_one, hpsi_pos, Fin.snoc_castSucc]
    have hgoal_rew : -w j.castSucc + -(y j * w 6) = -w j.castSucc - y j * w 6 := by ring
    rw [hgoal_rew]
    change -w j.castSucc - y j * w 6 =
      ∑ k : Fin 6, (2 * y j * y k - if j = k then 1 else 0) * dotProduct (frame6 (psi6 x) k) w
    simp_rw [hterm]
    have hexp : ∑ k : Fin 6, (2 * y j * y k - if j = k then 1 else 0) * (w k.castSucc - y k * w 6) =
        2 * y j * (∑ k : Fin 6, y k * w k.castSucc) -
        2 * y j * w 6 * (∑ k : Fin 6, y k * y k) - (w j.castSucc - y j * w 6) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hA : ∑ k : Fin 6, 2 * y j * y k * (w k.castSucc - y k * w 6) =
          2 * y j * (∑ k : Fin 6, y k * w k.castSucc) -
          2 * y j * w 6 * (∑ k : Fin 6, y k * y k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hA]
    rw [hexp, hyw, show (∑ k : Fin 6, y k * y k) = 1 from hy_dot]
    ring

/-! ### Reference Map F0: Unique Zero at 0 with det(DF0 0) = -π / 2 -/

private noncomputable def F0Ref : (Fin 7 → ℝ) → (Fin 7 → ℝ) := pullback7 h0Ref f0Ref

private lemma contDiff_F0Ref : ContDiff ℝ ⊤ F0Ref := by
  have hh : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h0Ref p.1 p.2) :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_fst
  have hf : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f0Ref p.1 p.2) := by
    have hA : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => A7 p.1) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const
      · exact ((contDiff_apply ℝ ℝ 2).comp contDiff_fst).neg
      · exact (contDiff_apply ℝ ℝ 1).comp contDiff_fst
      · exact ((contDiff_apply ℝ ℝ 4).comp contDiff_fst).neg
      · exact (contDiff_apply ℝ ℝ 3).comp contDiff_fst
      · exact ((contDiff_apply ℝ ℝ 6).comp contDiff_fst).neg
      · exact (contDiff_apply ℝ ℝ 5).comp contDiff_fst
    have hB : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => B7 p.1) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (contDiff_apply ℝ ℝ 5).comp contDiff_fst
      · exact (contDiff_apply ℝ ℝ 3).comp contDiff_fst
      · exact ((contDiff_apply ℝ ℝ 4).comp contDiff_fst).neg
      · exact ((contDiff_apply ℝ ℝ 1).comp contDiff_fst).neg
      · exact (contDiff_apply ℝ ℝ 2).comp contDiff_fst
      · exact ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).neg
      · exact contDiff_const
    exact (((contDiff_apply ℝ ℝ 0).comp contDiff_snd).smul hA).add
      (((contDiff_apply ℝ ℝ 1).comp contDiff_snd).smul hB)
  exact contDiff_pullback7 hh hf

private lemma F0Ref_zero_iff {z : Fin 7 → ℝ}
    (hz : z ∈ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))) :
    F0Ref z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    let x : Fin 6 → ℝ := fun j => z j.castSucc
    have hdot := pullback7_dot (h := h0Ref) (f := f0Ref) (fun u v _ _ => f0Ref_orth u v) z
    change dotProduct (F0Ref z) (F0Ref z) =
      (h0Ref (psi6 x) (vS1 (z 6))) ^ 2 +
        dotProduct (f0Ref (psi6 x) (vS1 (z 6))) (f0Ref (psi6 x) (vS1 (z 6))) at hdot
    rw [h0, zero_dotProduct] at hdot
    have hh : h0Ref (psi6 x) (vS1 (z 6)) = 0 := by
      nlinarith [sq_nonneg (h0Ref (psi6 x) (vS1 (z 6))),
        dot_self_nonneg (f0Ref (psi6 x) (vS1 (z 6)))]
    have hf : f0Ref (psi6 x) (vS1 (z 6)) = 0 := by
      by_contra hne
      have := dot_self_pos hne
      nlinarith [sq_nonneg (h0Ref (psi6 x) (vS1 (z 6)))]
    obtain ⟨hux, _, hv0⟩ := h0f0_zeros (psi6_dot x) (vS1_dot (z 6)) hh hf
    have hsc_pos : 0 < (Real.sqrt (dotProduct x x + (q6 x) ^ 2))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (denom6_pos x))
    have hx0 : ∀ j : Fin 6, z j.castSucc = 0 := by
      intro j
      have hj := hux j
      simp only [psi6, Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul, x] at hj
      exact (mul_eq_zero.mp hj).resolve_left hsc_pos.ne'
    have ht0 : z 6 = 0 := by
      have hsin : Real.sin (Real.pi * z 6 / 2) = 0 := by simpa [vS1] using hv0
      have hlo : -Real.pi / 2 ≤ Real.pi * z 6 / 2 := by nlinarith [Real.pi_pos, hz.1 6]
      have hhi : Real.pi * z 6 / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hz.2 6]
      have harg : Real.pi * z 6 / 2 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [Real.pi_pos])
          linarith
        · have := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [Real.pi_pos])
          linarith
      nlinarith [Real.pi_pos]
    ext i
    refine Fin.lastCases ht0 hx0 i
  · rintro rfl
    have hx : (fun j : Fin 6 => (0 : Fin 7 → ℝ) j.castSucc) = (0 : Fin 6 → ℝ) := rfl
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change h0Ref (psi6 (fun j : Fin 6 => (0 : Fin 7 → ℝ) j.castSucc)) (vS1 0) = 0
      rw [hx, psi6_zero]; simp [h0Ref]
    · change dotProduct (frame6 (psi6 (fun j : Fin 6 => (0 : Fin 7 → ℝ) j.castSucc)) j)
        (f0Ref (psi6 (fun j : Fin 6 => (0 : Fin 7 → ℝ) j.castSucc)) (vS1 0)) = 0
      rw [hx, psi6_zero, vS1_zero]
      have hf0 : f0Ref (Pi.single 6 1) ![0, 1] = 0 := by
        ext k; fin_cases k <;> simp [f0Ref, A7, B7]
      rw [hf0, dotProduct_zero]

private lemma F0Ref_jac_zero : (jacMat F0Ref 0).det = -Real.pi / 2 := by
  have hq6_deriv : HasFDerivAt q6 (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (0 : Fin 6 → ℝ) := by
    have h1j : ∀ j : Fin 6,
        HasFDerivAt (fun x : Fin 6 → ℝ => 1 - (x j) ^ 2) (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) 0 := by
      intro j
      have hj : HasFDerivAt (fun x : Fin 6 → ℝ => x j) (ContinuousLinearMap.proj (R := ℝ) j) 0 :=
        hasFDerivAt_apply j 0
      have hsq : HasFDerivAt (fun x : Fin 6 → ℝ => (x j) ^ 2) (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) 0 :=
        (hj.pow 2).congr_fderiv (by ext v; simp)
      exact ((hasFDerivAt_const (1 : ℝ) (0 : Fin 6 → ℝ)).sub hsq).congr_fderiv (by simp)
    have hprod : HasFDerivAt (fun x : Fin 6 → ℝ => ∏ j : Fin 6, (1 - (x j) ^ 2))
        (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (0 : Fin 6 → ℝ) := by
      have h1 := hasFDerivAt_finset_prod' (s := (Finset.univ : Finset (Fin 6)))
        (f := fun j (x : Fin 6 → ℝ) => 1 - (x j) ^ 2)
        (f' := fun _ => (0 : (Fin 6 → ℝ) →L[ℝ] ℝ)) (x := (0 : Fin 6 → ℝ)) (fun j _ => h1j j)
      exact h1.congr_fderiv (by simp)
    exact (hprod.pow 2).congr_fderiv (by simp)
  have hden_deriv : HasFDerivAt (fun x : Fin 6 → ℝ => dotProduct x x + (q6 x) ^ 2)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) 0 := by
    have hd := hasFDerivAt_dot_self (0 : Fin 6 → ℝ)
    have hd0 : ∑ i : Fin 6, (2 * (0 : Fin 6 → ℝ) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) i = 0 := by
      ext v; simp
    rw [hd0] at hd
    exact (hd.add (hq6_deriv.pow 2)).congr_fderiv (by ext v; simp)
  have hinv_deriv : HasFDerivAt (fun x : Fin 6 → ℝ => (Real.sqrt (dotProduct x x + (q6 x) ^ 2))⁻¹)
      (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹) (-(1 / 2)) 1 :=
      ((Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)).inv
        (by norm_num : Real.sqrt 1 ≠ 0)).congr_deriv (by norm_num)
    have hval1 : dotProduct (0 : Fin 6 → ℝ) 0 + (q6 0) ^ 2 = 1 := by simp [q6_zero]
    have h1' : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹) (-(1 / 2))
        (dotProduct (0 : Fin 6 → ℝ) 0 + (q6 0) ^ 2) := by
      rw [hval1]; exact h1
    have hc := h1'.comp_hasFDerivAt (0 : Fin 6 → ℝ) hden_deriv
    exact hc.congr_fderiv (by ext v; simp)
  let Lsnoc : (Fin 6 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      Fin.lastCases (0 : (Fin 6 → ℝ) →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj (R := ℝ) j) i
  have hsnoc_deriv :
      HasFDerivAt (fun x : Fin 6 → ℝ => Fin.snoc (α := fun _ => ℝ) x (q6 x)) Lsnoc 0 := by
    rw [hasFDerivAt_pi]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Fin.lastCases_last]; exact hq6_deriv
    · simp only [Fin.snoc_castSucc, Fin.lastCases_castSucc]; exact hasFDerivAt_apply j 0
  have hpsi_deriv : HasFDerivAt psi6 Lsnoc 0 := by
    have h := hinv_deriv.smul hsnoc_deriv
    exact h.congr_fderiv (by ext v i; simp [q6_zero])
  have hvS1_deriv : HasDerivAt vS1 ![Real.pi / 2, 0] 0 := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).div_const 2).congr_deriv (by ring)
      have h2 := (Real.hasDerivAt_sin (Real.pi * 0 / 2)).comp (0 : ℝ) h1
      exact h2.congr_deriv (by simp)
    · have h1 : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).div_const 2).congr_deriv (by ring)
      have h2 := (Real.hasDerivAt_cos (Real.pi * 0 / 2)).comp (0 : ℝ) h1
      exact h2.congr_deriv (by simp)
  let Lx : (Fin 7 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) j.castSucc
  have hx_deriv : HasFDerivAt (fun z : Fin 7 → ℝ => (fun j : Fin 6 => z j.castSucc)) Lx 0 := by
    rw [hasFDerivAt_pi]; intro j; exact hasFDerivAt_apply j.castSucc 0
  have hu_deriv :
      HasFDerivAt (fun z : Fin 7 → ℝ => psi6 (fun j => z j.castSucc)) (Lsnoc.comp Lx) 0 :=
    HasFDerivAt.comp (f := fun z : Fin 7 → ℝ => fun j : Fin 6 => z j.castSucc) (g := psi6)
      (0 : Fin 7 → ℝ) hpsi_deriv hx_deriv
  have hv_deriv : HasFDerivAt (fun z : Fin 7 → ℝ => vS1 (z 6))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (![Real.pi / 2, 0] : Fin 2 → ℝ)).comp
        (ContinuousLinearMap.proj (R := ℝ) 6)) 0 :=
    HasFDerivAt.comp (f := fun z : Fin 7 → ℝ => z 6) (g := vS1) (0 : Fin 7 → ℝ)
      hvS1_deriv.hasFDerivAt (hasFDerivAt_apply (6 : Fin 7) (0 : Fin 7 → ℝ))
  let L0 : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun dz =>
    ![dz 0, dz 5, dz 3, -dz 4, -dz 1, dz 2, -dz 0 - (Real.pi / 2) * dz 6]
  have hF0_deriv : ∀ dz : Fin 7 → ℝ, fderiv ℝ F0Ref 0 dz = L0 dz := by
    have hrow0 : HasFDerivAt (fun z => F0Ref z 0) (ContinuousLinearMap.proj (R := ℝ) 0) 0 := by
      have h := HasFDerivAt.comp (f := fun z : Fin 7 → ℝ => psi6 (fun j => z j.castSucc))
        (g := fun u : Fin 7 → ℝ => u 0) (0 : Fin 7 → ℝ)
        (hasFDerivAt_apply (0 : Fin 7) (psi6 0)) hu_deriv
      have heq : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 7)).comp (Lsnoc.comp Lx) =
          ContinuousLinearMap.proj (R := ℝ) 0 := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Lsnoc,
          ContinuousLinearMap.pi_apply, show (0 : Fin 7) = (0 : Fin 6).castSucc from rfl,
          Fin.lastCases_castSucc, Lx]
      rw [heq] at h
      exact h
    have hf0_at0 : f0Ref (psi6 0) (vS1 0) = 0 := by
      ext k; fin_cases k <;> simp [psi6_zero, vS1_zero, f0Ref, A7, B7]
    let LA7 : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) := LinearMap.toContinuousLinearMap {
      toFun := A7
      map_add' := fun a b => by ext i; fin_cases i <;> simp [A7] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [A7] <;> ring }
    let LB7 : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) := LinearMap.toContinuousLinearMap {
      toFun := B7
      map_add' := fun a b => by ext i; fin_cases i <;> simp [B7] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [B7] <;> ring }
    have hfv0 : HasFDerivAt (fun z : Fin 7 → ℝ => vS1 (z 6) 0)
        ((Real.pi / 2) • ContinuousLinearMap.proj (R := ℝ) 6) 0 := by
      have h := HasFDerivAt.comp (f := fun z : Fin 7 → ℝ => vS1 (z 6))
        (g := fun v : Fin 2 → ℝ => v 0) (0 : Fin 7 → ℝ)
        (hasFDerivAt_apply (0 : Fin 2) (vS1 0)) hv_deriv
      exact h.congr_fderiv (by ext v; simp; ring)
    have hfv1 : HasFDerivAt (fun z : Fin 7 → ℝ => vS1 (z 6) 1)
        (0 : (Fin 7 → ℝ) →L[ℝ] ℝ) 0 := by
      have h := HasFDerivAt.comp (f := fun z : Fin 7 → ℝ => vS1 (z 6))
        (g := fun v : Fin 2 → ℝ => v 1) (0 : Fin 7 → ℝ)
        (hasFDerivAt_apply (1 : Fin 2) (vS1 0)) hv_deriv
      exact h.congr_fderiv (by ext v; simp)
    have hA_comp : HasFDerivAt (fun z : Fin 7 → ℝ => A7 (psi6 (fun j => z j.castSucc)))
        (LA7.comp (Lsnoc.comp Lx)) 0 := LA7.hasFDerivAt.comp (0 : Fin 7 → ℝ) hu_deriv
    have hB_comp : HasFDerivAt (fun z : Fin 7 → ℝ => B7 (psi6 (fun j => z j.castSucc)))
        (LB7.comp (Lsnoc.comp Lx)) 0 := LB7.hasFDerivAt.comp (0 : Fin 7 → ℝ) hu_deriv
    have hf0_deriv := (hfv0.smul hA_comp).add (hfv1.smul hB_comp)
    let Lf0 : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
      (vS1 (0 : ℝ) 0 • LA7.comp (Lsnoc.comp Lx) +
        ((Real.pi / 2) • ContinuousLinearMap.proj (R := ℝ) 6).smulRight (A7 (psi6 0))) +
      (vS1 (0 : ℝ) 1 • LB7.comp (Lsnoc.comp Lx) +
        (0 : (Fin 7 → ℝ) →L[ℝ] ℝ).smulRight (B7 (psi6 0)))
    have hrow_succ : ∀ j : Fin 6, ∀ dz : Fin 7 → ℝ,
        fderiv ℝ (fun z => F0Ref z j.succ) 0 dz =
          ((Real.pi / 2) * dz 6) * A7 (Pi.single 6 1) j.castSucc +
            B7 (Fin.snoc (α := fun _ => ℝ) (fun m => dz m.castSucc) 0) j.castSucc := by
      intro j dz
      have hfr_diff : DifferentiableAt ℝ
          (fun z : Fin 7 → ℝ => frame6 (psi6 (fun m => z m.castSucc)) j) 0 :=
        ((contDiff_frame6_psi6 j).comp
          (contDiff_pi.mpr fun m => contDiff_apply ℝ ℝ m.castSucc)).differentiable (by simp) 0
      have hdot_deriv : HasFDerivAt
          (fun z : Fin 7 → ℝ => dotProduct (frame6 (psi6 (fun m => z m.castSucc)) j)
            (f0Ref (psi6 (fun m => z m.castSucc)) (vS1 (z 6))))
          (∑ k : Fin 7,
            frame6 (psi6 0) j k • ((ContinuousLinearMap.proj (R := ℝ) k).comp Lf0)) 0 := by
        have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 7))) fun k _ =>
          (((hasFDerivAt_apply k (frame6 (psi6 0) j)).comp (0 : Fin 7 → ℝ) hfr_diff.hasFDerivAt).mul
            ((hasFDerivAt_apply k (f0Ref (psi6 0) (vS1 0))).comp (0 : Fin 7 → ℝ) hf0_deriv))
        exact hsum.congr_fderiv (by
          ext v
          simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
            Pi.add_apply, Pi.smul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk0 : vS1 (0 : ℝ) 0 * A7 (psi6 0) k + vS1 (0 : ℝ) 1 * B7 (psi6 0) k = 0 :=
            congrFun hf0_at0 k
          change frame6 (psi6 0) j k * ((ContinuousLinearMap.proj (R := ℝ) k).comp Lf0) v +
            (vS1 (0 : ℝ) 0 * A7 (psi6 0) k + vS1 (0 : ℝ) 1 * B7 (psi6 0) k) * _ = _
          rw [hk0, zero_mul, add_zero])
      have hfeq : (fun z => F0Ref z j.succ) =
          fun z => dotProduct (frame6 (psi6 (fun m => z m.castSucc)) j)
            (f0Ref (psi6 (fun m => z m.castSucc)) (vS1 (z 6))) := rfl
      rw [hfeq, hdot_deriv.fderiv]
      have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
      have hne6 : j.castSucc ≠ (6 : Fin 7) := by rw [← hlast6]; exact Fin.castSucc_ne_last j
      have hfr0 : frame6 (psi6 0) j = Pi.single j.castSucc 1 := by
        ext k; rw [psi6_zero]
        simp [frame6, Pi.single_apply, hne6]
      have hLsnoc : Lsnoc (Lx dz) = Fin.snoc (α := fun _ => ℝ) (fun m => dz m.castSucc) 0 := by
        ext k; refine Fin.lastCases ?_ (fun m => ?_) k
        · dsimp only [Lsnoc, Lx]
          rw [ContinuousLinearMap.pi_apply, Fin.lastCases_last, Fin.snoc_last]; rfl
        · dsimp only [Lsnoc, Lx]
          rw [ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc, Fin.snoc_castSucc]; rfl
      simp only [sum_apply, hfr0, Pi.single_apply, smul_apply, smul_eq_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Lf0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.zero_apply, vS1_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add, one_mul,
        psi6_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LA7, LB7,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hLsnoc]
    intro dz
    ext i
    have hi : fderiv ℝ F0Ref 0 dz i = fderiv ℝ (fun z => F0Ref z i) 0 dz := by
      have h := (HasFDerivAt.comp (f := F0Ref) (g := fun u : Fin 7 → ℝ => u i) (0 : Fin 7 → ℝ)
        (hasFDerivAt_apply i (F0Ref 0))
        (contDiff_F0Ref.differentiable (by simp) 0).hasFDerivAt).fderiv
      exact (congrArg (fun L : (Fin 7 → ℝ) →L[ℝ] ℝ => L dz) h).symm
    rw [hi]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hrow0.fderiv]; simp [L0]
    · rw [hrow_succ j dz]
      let w : Fin 7 → ℝ := Fin.snoc (α := fun _ => ℝ) (fun m => dz m.castSucc) 0
      have hw0 : w 0 = dz 0 := Fin.snoc_castSucc _ _ 0
      have hw1 : w 1 = dz 1 := Fin.snoc_castSucc _ _ 1
      have hw2 : w 2 = dz 2 := Fin.snoc_castSucc _ _ 2
      have hw3 : w 3 = dz 3 := Fin.snoc_castSucc _ _ 3
      have hw4 : w 4 = dz 4 := Fin.snoc_castSucc _ _ 4
      have hw5 : w 5 = dz 5 := Fin.snoc_castSucc _ _ 5
      have hw6 : w 6 = 0 := Fin.snoc_last _ _
      change ((Real.pi / 2) * dz 6) * A7 (Pi.single 6 1) j.castSucc + B7 w j.castSucc = L0 dz j.succ
      fin_cases j <;> simp [L0, A7, B7, hw0, hw1, hw2, hw3, hw4, hw5, hw6] <;> ring
  let M : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun r c : Fin 7 => L0 (Pi.single c 1) r
  have hmat : jacMat F0Ref 0 = M := by
    ext r c; simp [jacMat, M, hF0_deriv]
  rw [hmat]
  let ρ : Equiv.Perm (Fin 7) :=
    Equiv.swap 1 5 * Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 4
  have hsign : Equiv.Perm.sign ρ = 1 := by
    simp [ρ, Equiv.Perm.sign_swap]
  let N : Matrix (Fin 7) (Fin 7) ℝ := M.submatrix ρ id
  have hN_det : N.det = M.det := by
    rw [← Matrix.det_transpose N, show N.transpose = M.transpose.submatrix id ρ from rfl,
      Matrix.det_permute' ρ M.transpose, hsign, Matrix.det_transpose]; simp
  have hN_low : ∀ r c : Fin 7, r < c → N r c = 0 := by
    intro r c hrc
    fin_cases r <;> fin_cases c <;>
      simp [N, M, L0, ρ, Equiv.swap_apply_def, Pi.single_apply] at hrc ⊢
  have hN_prod : N.det = ∏ c : Fin 7, N c c := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
    · simp
    · intro τ _ hτ
      have hne : (Finset.univ.filter fun c : Fin 7 => τ c ≠ c).Nonempty := by
        by_contra hemp
        apply hτ; refine Equiv.ext fun c => ?_
        by_contra hc
        exact hemp ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
      let c := (Finset.univ.filter fun k : Fin 7 => τ k ≠ k).max' hne
      have hc_mem : τ c ≠ c := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hlt : τ c < c := by
        rcases lt_or_gt_of_ne hc_mem with h | h
        · exact h
        · exfalso
          have hnot : τ c ∉ Finset.univ.filter (fun k : Fin 7 => τ k ≠ k) :=
            fun hm => not_le_of_gt h (Finset.le_max' _ _ hm)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          exact hc_mem (τ.injective hnot)
      rw [Finset.prod_eq_zero (f := fun i : Fin 7 => N (τ i) i) (Finset.mem_univ c)
        (hN_low (τ c) c hlt), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hN_det, hN_prod, Fin.prod_univ_seven]
  simp [N, M, L0, ρ, Equiv.swap_apply_def, Pi.single_apply]
  ring

/-! ### Parametric Perturbation E7 and General Parametric Sard Lemma -/

private abbrev PIdx := Fin 6 ⊕ (Fin 6 × Fin 2 × Fin 7)

private def Eh (idx : PIdx) (u : Fin 7 → ℝ) (_ : Fin 2 → ℝ) : ℝ :=
  match idx with
  | .inl j => u j.castSucc
  | .inr _ => 0

private def Ef (idx : PIdx) (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) : Fin 7 → ℝ :=
  match idx with
  | .inl _ => 0
  | .inr (j, a, k) => (u j.castSucc * v a) • (Pi.single k 1 - u k • u)

private lemma Eh_symm (idx : PIdx) (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    Eh idx (-u) v = -Eh idx u v ∧ Eh idx u (-v) = Eh idx u v := by
  cases idx <;> simp [Eh]

private lemma Ef_symm (idx : PIdx) (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) :
    Ef idx (-u) v = -Ef idx u v ∧ Ef idx u (-v) = -Ef idx u v := by
  cases idx with
  | inl j => simp [Ef]
  | inr p =>
    rcases p with ⟨j, a, k⟩
    constructor
    · ext r; simp [Ef]
    · ext r; simp [Ef]

private lemma Ef_orth (idx : PIdx) (u : Fin 7 → ℝ) (v : Fin 2 → ℝ) (hu : dotProduct u u = 1) :
    dotProduct u (Ef idx u v) = 0 := by
  cases idx with
  | inl j => simp [Ef]
  | inr p =>
    rcases p with ⟨j, a, k⟩
    simp only [Ef, dotProduct_smul, dotProduct_sub, smul_eq_mul, hu, mul_one]
    have h1 : dotProduct u (Pi.single k (1 : ℝ)) = u k := by simp [dotProduct, Pi.single_apply]
    rw [h1, sub_self, mul_zero]

private noncomputable def E7 (idx : PIdx) : (Fin 7 → ℝ) → (Fin 7 → ℝ) :=
  pullback7 (Eh idx) (Ef idx)

private lemma contDiff_E7 (idx : PIdx) : ContDiff ℝ ⊤ (E7 idx) := by
  refine contDiff_pullback7 ?_ ?_
  · cases idx with
    | inl j => exact (contDiff_apply ℝ ℝ j.castSucc).comp contDiff_fst
    | inr _ => exact contDiff_const
  · cases idx with
    | inl _ => exact contDiff_const
    | inr p =>
      rcases p with ⟨j, a, k⟩
      exact (((contDiff_apply ℝ ℝ j.castSucc).comp contDiff_fst).mul
        ((contDiff_apply ℝ ℝ a).comp contDiff_snd)).smul
        (contDiff_const.sub (((contDiff_apply ℝ ℝ k).comp contDiff_fst).smul contDiff_fst))

private def chartIdx (i : Fin 6) (a : Fin 2) : Fin 7 → PIdx :=
  Fin.cases (.inl i) (fun m : Fin 6 => .inr (i, a, i.castSucc.succAbove m))

private lemma chartIdx_injective (i : Fin 6) (a : Fin 2) : Function.Injective (chartIdx i a) := by
  intro c1 c2
  refine Fin.cases ?_ (fun m1 => ?_) c1 <;> refine Fin.cases ?_ (fun m2 => ?_) c2 <;> intro h
  · rfl
  · simp [chartIdx] at h
  · simp [chartIdx] at h
  · simp only [chartIdx, Fin.cases_succ, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
    rw [Fin.succAbove_right_injective h]

private noncomputable def chartMat (i : Fin 6) (a : Fin 2) (z : Fin 7 → ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r c =>
    (z i.castSucc * (1 - z i.castSucc)) * E7 (chartIdx i a c) (Function.update z i.castSucc 1) r

private lemma chartMat_det_ne_zero (i : Fin 6) (a : Fin 2) {z : Fin 7 → ℝ}
    (hs0 : 0 < z i.castSucc) (hs1 : z i.castSucc < 1) (hva : vS1 (z 6) a ≠ 0) :
    (chartMat i a z).det ≠ 0 := by
  intro hdet
  obtain ⟨d, hd_ne, hd0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let s : ℝ := z i.castSucc
  have hss : s * (1 - s) ≠ 0 := mul_ne_zero hs0.ne' (by linarith)
  let x : Fin 6 → ℝ := fun j => Function.update z i.castSucc 1 j.castSucc
  have hxi : x i = 1 := by simp [x]
  let u : Fin 7 → ℝ := psi6 x
  have hui : u i.castSucc ≠ 0 := by
    simp only [u, psi6, Pi.smul_apply, Fin.snoc_castSucc, hxi, smul_eq_mul, mul_one]
    exact inv_ne_zero (Real.sqrt_pos.mpr (denom6_pos x)).ne'
  have ht : Function.update z i.castSucc 1 6 = z 6 :=
    Function.update_of_ne (Fin.castSucc_ne_last i).symm 1 z
  -- Row 0 gives d 0 = 0
  have hd_zero0 : d 0 = 0 := by
    have hrow0 := congrFun hd0 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hrow0
    have hrest : ∑ m : Fin 6, chartMat i a z 0 m.succ * d m.succ = 0 :=
      Finset.sum_eq_zero fun m _ => by
        simp [chartMat, chartIdx, E7, pullback7, Eh]
    rw [hrest, add_zero] at hrow0
    have h00 : chartMat i a z 0 0 = s * (1 - s) * u i.castSucc := by
      simp [chartMat, chartIdx, E7, pullback7, Eh, s, u, x]
    rw [h00] at hrow0
    exact (mul_eq_zero.mp hrow0).resolve_left (mul_ne_zero hss hui)
  -- Rows 1..6 give frame6 u k ⬝ᵥ w = 0 for w = ∑ m, d m.succ • (e_{k_m} - u_{k_m} u)
  let w : Fin 7 → ℝ := ∑ m : Fin 6, d m.succ •
    (Pi.single (i.castSucc.succAbove m) 1 - u (i.castSucc.succAbove m) • u)
  have huw : dotProduct u w = 0 := by
    simp only [w, dotProduct_sum, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h1 : dotProduct u (Pi.single (i.castSucc.succAbove m) (1 : ℝ)) =
        u (i.castSucc.succAbove m) := by
      simp [dotProduct, Pi.single_apply]
    have huu : dotProduct u u = 1 := psi6_dot x
    rw [h1, huu, mul_one, sub_self, mul_zero]
  have hfw : ∀ k : Fin 6, dotProduct (frame6 u k) w = 0 := by
    intro k
    have hrow := congrFun hd0 k.succ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hd_zero0, mul_zero, zero_add] at hrow
    have hrew : ∑ m : Fin 6, chartMat i a z k.succ m.succ * d m.succ =
        (s * (1 - s) * (u i.castSucc * vS1 (z 6) a)) * dotProduct (frame6 u k) w := by
      simp only [w, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [chartMat, Matrix.of_apply, chartIdx, Fin.cases_succ, E7, pullback7, Fin.cons_succ,
        Ef, ht, dotProduct_smul, smul_eq_mul, s, u, x]
      ring
    rw [hrew] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (mul_ne_zero hss (mul_ne_zero hui hva))
  have hw0 : w = 0 := by
    have hpar := frame6_parseval (psi6_dot x) (by linarith [psi6_last_nonneg x]) huw
    have hdot0 : dotProduct w w = 0 := by
      rw [← hpar]; exact Finset.sum_eq_zero fun k _ => by rw [hfw k]; norm_num
    by_contra hne
    exact (dot_self_pos hne).ne' hdot0
  -- Evaluate w at i.castSucc to kill the u-coefficient
  have hcoeff : ∑ m : Fin 6, d m.succ * u (i.castSucc.succAbove m) = 0 := by
    have hwi := congrFun hw0 i.castSucc
    simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
      Pi.zero_apply] at hwi
    have hne_i : ∀ m : Fin 6, i.castSucc ≠ i.castSucc.succAbove m := fun m h =>
      Fin.succAbove_ne i.castSucc m h.symm
    have hrew : ∑ m : Fin 6, d m.succ *
          ((if i.castSucc = i.castSucc.succAbove m then (1 : ℝ) else 0) -
        u (i.castSucc.succAbove m) * u i.castSucc) =
        -(∑ m : Fin 6, d m.succ * u (i.castSucc.succAbove m)) * u i.castSucc := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => by rw [if_neg (hne_i m)]; ring
    rw [hrew] at hwi
    exact neg_eq_zero.mp ((mul_eq_zero.mp hwi).resolve_right hui)
  have hd_succ0 : ∀ m : Fin 6, d m.succ = 0 := by
    intro m
    have hwm := congrFun hw0 (i.castSucc.succAbove m)
    simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
      Pi.zero_apply] at hwm
    have hrew : ∑ r : Fin 6, d r.succ *
          ((if i.castSucc.succAbove m = i.castSucc.succAbove r then (1 : ℝ) else 0) -
           u (i.castSucc.succAbove r) * u (i.castSucc.succAbove m)) =
        d m.succ - (∑ r : Fin 6, d r.succ * u (i.castSucc.succAbove r)) *
          u (i.castSucc.succAbove m) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Fin.succAbove_right_inj, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, hcoeff, zero_mul, sub_zero] at hwm
    exact hwm
  apply hd_ne
  ext c; refine Fin.cases hd_zero0 hd_succ0 c

private lemma contDiffAt_matrix_inv_mulVec {m : ℕ} {n : WithTop ℕ∞}
    {A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {b : (Fin m → ℝ) → (Fin m → ℝ)} {z : Fin m → ℝ}
    (hA : ∀ r c, ContDiffAt ℝ ⊤ (fun y => A y r c) z)
    (hb : ContDiffAt ℝ n b z) (hdet : (A z).det ≠ 0) :
    ContDiffAt ℝ n (fun y => (A y)⁻¹.mulVec (b y)) z := by
  have hdet_cd : ContDiffAt ℝ ⊤ (fun y => (A y).det) z := by
    have heq : (fun y => (A y).det) = fun y => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin m, A y (σ r) r := by
      funext y
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffAt.sum fun σ _ =>
      contDiffAt_const.mul (contDiffAt_finset_prod fun r _ => hA (σ r) r)
  have hadj_cd : ∀ r c, ContDiffAt ℝ ⊤ (fun y => (A y).adjugate r c) z := by
    intro r c
    have heq : (fun y => (A y).adjugate r c) = fun y =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, ((A y).updateRow c (Pi.single r 1)) (σ k) k := by
      funext y
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_finset_prod fun k _ => ?_)
    by_cases hkc : σ k = c
    · have hf : (fun y => ((A y).updateRow c (Pi.single r 1)) (σ k) k) =
          fun _ => (Pi.single r (1 : ℝ) : Fin m → ℝ) k := by
        funext y; rw [hkc, Matrix.updateRow_self]
      rw [hf]; exact contDiffAt_const
    · have hf : (fun y => ((A y).updateRow c (Pi.single r 1)) (σ k) k) = fun y => A y (σ k) k := by
        funext y; exact congrFun (Matrix.updateRow_ne hkc) k
      rw [hf]; exact hA (σ k) k
  rw [contDiffAt_pi]
  intro r
  have heq : (fun y => (A y)⁻¹.mulVec (b y) r) =
      fun y => ((A y).det)⁻¹ * ∑ c : Fin m, (A y).adjugate r c * b y c := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact ((hdet_cd.of_le le_top).inv hdet).mul
    (ContDiffAt.sum fun c _ =>
      ((hadj_cd r c).of_le le_top).mul (((contDiffAt_apply ℝ ℝ c (b z)).of_le le_top).comp z hb))

-- General Parametric Sard Lemma for both interior singular zeros and codimension-1 boundary zeros
private lemma param_sard_singular_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G0 : (Fin 7 → ℝ) → (Fin 7 → ℝ)} {B : ι → (Fin 7 → ℝ) → (Fin 7 → ℝ)}
    (hG0 : ContDiff ℝ 2 G0) (hB : ∀ idx, ContDiff ℝ ⊤ (B idx))
    {eIdx : Fin 7 → ι} (heIdx : Function.Injective eIdx)
    {W K : Set (Fin 7 → ℝ)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hA_det : ∀ z ∈ W, (Matrix.of fun r c => B (eIdx c) z r).det ≠ 0) :
    volume { lam : ι → ℝ | lam ∈ Metric.closedBall 0 1 ∧
      ∃ z ∈ K,
        (G0 z + ∑ idx : ι, lam idx • B idx z = 0) ∧
        (jacMat (fun y => G0 y + ∑ idx : ι, lam idx • B idx y) z).det = 0 } = 0 := by
  let G : (ι → ℝ) → (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun lam z =>
    G0 z + ∑ idx : ι, lam idx • B idx z
  let A : (Fin 7 → ℝ) → Matrix (Fin 7) (Fin 7) ℝ := fun z =>
    Matrix.of fun r c => B (eIdx c) z r
  let S : Finset ι := Finset.univ.image eIdx
  let p : ι → Prop := fun idx => idx ∉ S
  let Bad : Set (ι → ℝ) := { lam | lam ∈ Metric.closedBall 0 1 ∧
    ∃ z ∈ K, G lam z = 0 ∧ (jacMat (G lam) z).det = 0 }
  -- Prove Bad is compact, hence measurable
  have hBad_meas : MeasurableSet Bad := by
    let Pset : Set ((ι → ℝ) × (Fin 7 → ℝ)) :=
      (Metric.closedBall 0 1 ×ˢ K) ∩
      { q | G q.1 q.2 = 0 ∧ (jacMat (G q.1) q.2).det = 0 }
    have hG_cont : Continuous (fun q : (ι → ℝ) × (Fin 7 → ℝ) => G q.1 q.2) :=
      (hG0.continuous.comp continuous_snd).add
        (continuous_finsetSum _ fun idx _ =>
          ((continuous_apply idx).comp continuous_fst).smul
            ((hB idx).continuous.comp continuous_snd))
    have hjac_cont : Continuous (fun q : (ι → ℝ) × (Fin 7 → ℝ) => (jacMat (G q.1) q.2).det) := by
      have hfd : ∀ lam z, fderiv ℝ (G lam) z =
          fderiv ℝ G0 z + ∑ idx : ι, lam idx • fderiv ℝ (B idx) z := by
        intro lam z
        have h1 : HasFDerivAt (fun y => ∑ idx : ι, lam idx • B idx y)
            (∑ idx : ι, lam idx • fderiv ℝ (B idx) z) z :=
          HasFDerivAt.fun_sum fun idx _ =>
            ((hB idx).differentiable (by simp) z).hasFDerivAt.const_smul (lam idx)
        exact ((hG0.differentiable (by simp) z).hasFDerivAt.add h1).fderiv
      refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c => ?_)
      have heq : (fun q : (ι → ℝ) × (Fin 7 → ℝ) => jacMat (G q.1) q.2 r c) =
          fun q => (fderiv ℝ G0 q.2 (Pi.single c 1)) r +
            ∑ idx : ι, q.1 idx * (fderiv ℝ (B idx) q.2 (Pi.single c 1)) r := by
        funext q
        simp only [jacMat, hfd, add_apply, sum_apply, smul_apply, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      have hG0_1 : Continuous (fderiv ℝ G0) := hG0.continuous_fderiv (by norm_num)
      have hB_1 : ∀ idx, Continuous (fderiv ℝ (B idx)) := fun idx =>
        (hB idx).continuous_fderiv (by simp)
      exact ((continuous_apply r).comp (((ContinuousLinearMap.apply ℝ (Fin 7 → ℝ)
          (Pi.single c 1)).continuous).comp (hG0_1.comp continuous_snd))).add
        (continuous_finsetSum _ fun idx _ =>
          ((continuous_apply idx).comp continuous_fst).mul
          ((continuous_apply r).comp (((ContinuousLinearMap.apply ℝ (Fin 7 → ℝ)
            (Pi.single c 1)).continuous).comp ((hB_1 idx).comp continuous_snd))))
    have hP_closed : IsClosed { q : (ι → ℝ) × (Fin 7 → ℝ) |
        G q.1 q.2 = 0 ∧ (jacMat (G q.1) q.2).det = 0 } :=
      (isClosed_eq hG_cont continuous_const).inter (isClosed_eq hjac_cont continuous_const)
    have hP_comp : IsCompact Pset :=
      ((isCompact_closedBall (0 : ι → ℝ) 1).prod hK).inter_right hP_closed
    have hBad_eq : Bad = Prod.fst '' Pset := by
      ext lam
      simp only [Bad, Pset, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
        Prod.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hb, z, hz, hg, hd⟩ => ⟨z, ⟨hb, hz⟩, hg, hd⟩,
        fun ⟨z, ⟨hb, hz⟩, hg, hd⟩ => ⟨hb, z, hz, hg, hd⟩⟩
    rw [hBad_eq]
    exact (hP_comp.image continuous_fst).isClosed.measurableSet
  -- Split ι into Subtype p (= Sᶜ) and { idx // ¬ p idx } (= S ≃ Fin 7)
  let eProd := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  have hmp := (MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm eProd
  change volume Bad = 0
  rw [← hmp.measure_preimage hBad_meas.nullMeasurableSet]
  have hmeas' : MeasurableSet (eProd.symm ⁻¹' Bad) := eProd.symm.measurable hBad_meas
  change (volume.prod volume) (eProd.symm ⁻¹' Bad) = 0
  rw [MeasureTheory.Measure.measure_prod_null hmeas']
  filter_upwards with nu
  -- Build equivalence eS : Fin 7 ≃ { idx // ¬ p idx }
  let eS : Fin 7 ≃ { idx // ¬ p idx } :=
    { toFun := fun c => ⟨eIdx c, by simp [p, S]⟩
      invFun := fun x => (Finset.mem_image.mp (not_not.mp x.2)).choose
      left_inv := fun c => by
        have hspec :=
          (Finset.mem_image.mp (not_not.mp (show ¬ p (eIdx c) by simp [p, S]))).choose_spec
        exact heIdx hspec.2
      right_inv := fun x => by
        apply Subtype.ext
        exact (Finset.mem_image.mp (not_not.mp x.2)).choose_spec.2 }
  let L : ({ idx // ¬ p idx } → ℝ) ≃L[ℝ] (Fin 7 → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eS).toContinuousLinearEquiv
  let Gnu : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun z =>
    G0 z + ∑ c : Subtype p, nu c • B c.1 z
  let Psi : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun z => -((A z)⁻¹.mulVec (Gnu z))
  let PsiSub : ({ idx // ¬ p idx } → ℝ) → ({ idx // ¬ p idx } → ℝ) := fun w => L.symm (Psi (L w))
  let Scrit : Set ({ idx // ¬ p idx } → ℝ) :=
    { w | L w ∈ W ∧ (fderiv ℝ PsiSub w).det = 0 }
  -- Prove (Prod.mk nu ⁻¹' (eProd.symm ⁻¹' Bad)) ⊆ PsiSub '' Scrit
  have hsub : Prod.mk nu ⁻¹' (eProd.symm ⁻¹' Bad) ⊆ PsiSub '' Scrit := by
    intro mu hmu
    have hlam : eProd.symm (nu, mu) ∈ Bad := hmu
    let lam := eProd.symm (nu, mu)
    obtain ⟨_, z, hzK, hGz, hdetz⟩ := hlam
    have hzW : z ∈ W := hKW hzK
    -- Express G lam y = Gnu y + (A y).mulVec (L mu)
    have hG_split : ∀ y, G lam y = Gnu y + (A y).mulVec (L mu) := by
      intro y
      dsimp only [G, Gnu, A]
      rw [add_assoc]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
      congr 1
      · rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun _ => by simp)
          (fun idx => lam idx • B idx y)]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlc : lam c.1 = nu c := by
          dsimp only [lam, eProd]
          simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, c.2]
        rw [hlc]
      · have hfilt : Finset.univ.filter (fun idx => ¬ p idx) = S := by
          ext idx; simp [p]
        rw [hfilt, Finset.sum_image (fun _ _ _ _ h => heIdx h)]
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          smul_eq_mul, L, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.funCongrLeft_apply,
          LinearMap.funLeft_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlc : lam (eIdx c) = mu (eS c) := by
          have hnp : ¬ p (eIdx c) := by simp [p, S]
          dsimp only [lam, eProd, eS]
          simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hnp]
        rw [hlc, mul_comm]
    have hmu_eq : L mu = Psi z := by
      have h0 : Gnu z + (A z).mulVec (L mu) = 0 := by rw [← hG_split z]; exact hGz
      have h1 : (A z).mulVec (L mu) = -Gnu z := eq_neg_of_add_eq_zero_right h0
      have h2 := congrArg (A z)⁻¹.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA_det z hzW)),
        Matrix.one_mulVec, Matrix.mulVec_neg] at h2
      exact h2
    have hPsi_diff : DifferentiableAt ℝ Psi z := by
      have hGnu_cd : ContDiff ℝ 2 Gnu :=
        hG0.add (ContDiff.sum fun c _ => ((hB c.1).of_le le_top).const_smul (nu c))
      have hA_cd : ∀ r c, ContDiffAt ℝ ⊤ (fun y => A y r c) z := fun r c =>
        ((contDiff_apply ℝ ℝ r).comp (hB (eIdx c))).contDiffAt
      have hinv := contDiffAt_matrix_inv_mulVec hA_cd hGnu_cd.contDiffAt (hA_det z hzW)
      exact hinv.neg.differentiableAt (by norm_num)
    -- Differentiate Gnu y + (A y).mulVec (Psi y) = 0 at y = z
    have hId0 : ∀ᶠ y in nhds z, Gnu y + (A y).mulVec (Psi y) = 0 := by
      filter_upwards [hW.mem_nhds hzW] with y hy
      dsimp only [Psi]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hA_det y hy)), Matrix.one_mulVec,
        add_neg_cancel]
    have hjac_rel : jacMat (G lam) z + A z * jacMat Psi z = 0 := by
      have hdiff_G : DifferentiableAt ℝ (G lam) z :=
        (hG0.differentiable (by simp) z).add
          (DifferentiableAt.fun_sum fun idx _ =>
            (differentiableAt_const (lam idx)).smul ((hB idx).differentiable (by simp) z))
      have hdiff_diff : HasFDerivAt (fun y => (A y).mulVec (Psi y - L mu))
          (LinearMap.toContinuousLinearMap (A z).mulVecLin |>.comp (fderiv ℝ Psi z)) z := by
        have hpi : HasFDerivAt (fun y r => ∑ c : Fin 7, A y r c * (Psi y c - L mu c))
            (ContinuousLinearMap.pi fun r => ∑ c : Fin 7,
              (A z r c • ((ContinuousLinearMap.proj (R := ℝ) c).comp (fderiv ℝ Psi z)) +
               (Psi z c - L mu c) • fderiv ℝ (fun y => A y r c) z)) z :=
          hasFDerivAt_pi.mpr fun r => HasFDerivAt.fun_sum fun c _ =>
            ((((contDiff_apply ℝ ℝ r).comp (hB (eIdx c))).differentiable
              (by simp) z).hasFDerivAt).mul
              (((hasFDerivAt_apply c (Psi z)).comp z hPsi_diff.hasFDerivAt).sub_const (L mu c))
        exact hpi.congr_fderiv (by
          ext v r
          simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
            Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sum_apply, add_apply, smul_apply,
            hmu_eq, sub_self, zero_smul, add_zero, smul_eq_mul])
      have hsum_eq : (fun y => Gnu y + (A y).mulVec (Psi y)) =
          fun y => G lam y + (A y).mulVec (Psi y - L mu) := by
        funext y; rw [hG_split y, Matrix.mulVec_sub]; abel
      have h0_fd : HasFDerivAt (fun y => Gnu y + (A y).mulVec (Psi y))
          (0 : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)) z :=
        (hasFDerivAt_const (0 : Fin 7 → ℝ) z).congr_of_eventuallyEq hId0
      rw [hsum_eq] at h0_fd
      have h0_fd' : HasFDerivAt (fun y => G lam y + (A y).mulVec (Psi y - L mu))
          (fderiv ℝ (G lam) z +
            (LinearMap.toContinuousLinearMap (A z).mulVecLin).comp (fderiv ℝ Psi z)) z :=
        hdiff_G.hasFDerivAt.add hdiff_diff
      have hfd_eq := h0_fd'.unique h0_fd
      ext r c
      have := congrFun (congrArg
        (fun M : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) => M (Pi.single c 1)) hfd_eq) r
      simpa [jacMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hPsi_det : (fderiv ℝ Psi z).det = 0 := by
      rw [← jacMat_det_eq_fderiv_det]
      have h1 : A z * jacMat Psi z = -jacMat (G lam) z := eq_neg_of_add_eq_zero_right hjac_rel
      have h2 := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_neg, hdetz, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left (hA_det z hzW)
    refine ⟨L.symm z, ⟨by simpa using hzW, ?_⟩, ?_⟩
    · have hfd : fderiv ℝ PsiSub (L.symm z) =
          (L.symm : (Fin 7 → ℝ) →L[ℝ] ({ idx // ¬ p idx } → ℝ)).comp
            ((fderiv ℝ Psi z).comp (L : ({ idx // ¬ p idx } → ℝ) →L[ℝ] (Fin 7 → ℝ))) := by
        have hPsi_fd : HasFDerivAt Psi (fderiv ℝ Psi (L (L.symm z))) (L (L.symm z)) := by
          rw [L.apply_symm_apply]; exact hPsi_diff.hasFDerivAt
        have hcomp : HasFDerivAt PsiSub
            ((L.symm : _ →L[ℝ] _).comp ((fderiv ℝ Psi (L (L.symm z))).comp (L : _ →L[ℝ] _)))
            (L.symm z) :=
          L.symm.hasFDerivAt.comp (L.symm z) (hPsi_fd.comp (L.symm z) L.hasFDerivAt)
        simpa using hcomp.fderiv
      rw [hfd]
      change LinearMap.det (L.symm.toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ Psi z).toLinearMap ∘ₗ
        L.symm.toLinearEquiv.symm.toLinearMap) = 0
      rw [LinearMap.det_conj]
      exact hPsi_det
    · dsimp only [PsiSub]
      rw [L.apply_symm_apply, ← hmu_eq, L.symm_apply_apply]
  have hSard : volume (PsiSub '' Scrit) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ PsiSub) (fun w hw => ?_) (fun w hw => hw.2)
    have hGnu_cd : ContDiff ℝ 2 Gnu :=
      hG0.add (ContDiff.sum fun c _ => ((hB c.1).of_le le_top).const_smul (nu c))
    have hA_cd : ∀ r c, ContDiffAt ℝ ⊤ (fun y => A y r c) (L w) := fun r c =>
      ((contDiff_apply ℝ ℝ r).comp (hB (eIdx c))).contDiffAt
    have hPsi_diff : DifferentiableAt ℝ Psi (L w) :=
      (contDiffAt_matrix_inv_mulVec hA_cd hGnu_cd.contDiffAt
        (hA_det (L w) hw.1)).neg.differentiableAt (by norm_num)
    exact (L.symm.differentiableAt.comp w
      (hPsi_diff.comp w L.differentiableAt)).hasFDerivAt.hasFDerivWithinAt
  exact MeasureTheory.measure_mono_null hsub hSard

private lemma param_sard_codim1_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G0 : (Fin 7 → ℝ) → (Fin 7 → ℝ)} {B : ι → (Fin 7 → ℝ) → (Fin 7 → ℝ)}
    (hG0 : ContDiff ℝ 2 G0) (hB : ∀ idx, ContDiff ℝ ⊤ (B idx))
    {eIdx : Fin 7 → ι} (heIdx : Function.Injective eIdx)
    {W K : Set (Fin 7 → ℝ)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (rFix : Fin 7) (cFix : ℝ)
    (hKfix : ∀ z ∈ K, z rFix = cFix)
    (hWupd : ∀ z ∈ W, Function.update z rFix cFix ∈ W)
    (hA_det : ∀ z ∈ W, (Matrix.of fun r c => B (eIdx c) z r).det ≠ 0) :
    volume { lam : ι → ℝ | lam ∈ Metric.closedBall 0 1 ∧
      ∃ z ∈ K, G0 z + ∑ idx : ι, lam idx • B idx z = 0 } = 0 := by
  let G : (ι → ℝ) → (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun lam z =>
    G0 z + ∑ idx : ι, lam idx • B idx z
  let A : (Fin 7 → ℝ) → Matrix (Fin 7) (Fin 7) ℝ := fun z =>
    Matrix.of fun r c => B (eIdx c) z r
  let S : Finset ι := Finset.univ.image eIdx
  let p : ι → Prop := fun idx => idx ∉ S
  let Bad : Set (ι → ℝ) := { lam | lam ∈ Metric.closedBall 0 1 ∧ ∃ z ∈ K, G lam z = 0 }
  have hBad_meas : MeasurableSet Bad := by
    let Pset : Set ((ι → ℝ) × (Fin 7 → ℝ)) :=
      (Metric.closedBall 0 1 ×ˢ K) ∩ { q | G q.1 q.2 = 0 }
    have hG_cont : Continuous (fun q : (ι → ℝ) × (Fin 7 → ℝ) => G q.1 q.2) :=
      (hG0.continuous.comp continuous_snd).add
        (continuous_finsetSum _ fun idx _ =>
          ((continuous_apply idx).comp continuous_fst).smul
            ((hB idx).continuous.comp continuous_snd))
    have hP_comp : IsCompact Pset :=
      ((isCompact_closedBall (0 : ι → ℝ) 1).prod hK).inter_right
        (isClosed_eq hG_cont continuous_const)
    have hBad_eq : Bad = Prod.fst '' Pset := by
      ext lam
      simp only [Bad, Pset, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
        Prod.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hb, z, hz, hg⟩ => ⟨z, ⟨hb, hz⟩, hg⟩, fun ⟨z, ⟨hb, hz⟩, hg⟩ => ⟨hb, z, hz, hg⟩⟩
    rw [hBad_eq]
    exact (hP_comp.image continuous_fst).isClosed.measurableSet
  let eProd := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  have hmp := (MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm eProd
  change volume Bad = 0
  rw [← hmp.measure_preimage hBad_meas.nullMeasurableSet]
  have hmeas' : MeasurableSet (eProd.symm ⁻¹' Bad) := eProd.symm.measurable hBad_meas
  change (volume.prod volume) (eProd.symm ⁻¹' Bad) = 0
  rw [MeasureTheory.Measure.measure_prod_null hmeas']
  filter_upwards with nu
  let eS : Fin 7 ≃ { idx // ¬ p idx } :=
    { toFun := fun c => ⟨eIdx c, by simp [p, S]⟩
      invFun := fun x => (Finset.mem_image.mp (not_not.mp x.2)).choose
      left_inv := fun c => by
        have hspec :=
          (Finset.mem_image.mp (not_not.mp (show ¬ p (eIdx c) by simp [p, S]))).choose_spec
        exact heIdx hspec.2
      right_inv := fun x => by
        apply Subtype.ext
        exact (Finset.mem_image.mp (not_not.mp x.2)).choose_spec.2 }
  let L : ({ idx // ¬ p idx } → ℝ) ≃L[ℝ] (Fin 7 → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ eS).toContinuousLinearEquiv
  let Gnu : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun z =>
    G0 z + ∑ c : Subtype p, nu c • B c.1 z
  let Psi : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun z => -((A z)⁻¹.mulVec (Gnu z))
  let upd : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun z => Function.update z rFix cFix
  let PsiPad : (Fin 7 → ℝ) → (Fin 7 → ℝ) := Psi ∘ upd
  let PsiSub : ({ idx // ¬ p idx } → ℝ) → ({ idx // ¬ p idx } → ℝ) := fun w => L.symm (PsiPad (L w))
  let Wsub : Set ({ idx // ¬ p idx } → ℝ) := { w | L w ∈ W }
  have hsub : Prod.mk nu ⁻¹' (eProd.symm ⁻¹' Bad) ⊆ PsiSub '' Wsub := by
    intro mu hmu
    let lam := eProd.symm (nu, mu)
    obtain ⟨_, z, hzK, hGz⟩ := hmu
    have hzW : z ∈ W := hKW hzK
    have hG_split : G lam z = Gnu z + (A z).mulVec (L mu) := by
      dsimp only [G, Gnu, A]
      rw [add_assoc]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
      congr 1
      · rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun _ => by simp)
          (fun idx => lam idx • B idx z)]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlc : lam c.1 = nu c := by
          dsimp only [lam, eProd]
          simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, c.2]
        rw [hlc]
      · have hfilt : Finset.univ.filter (fun idx => ¬ p idx) = S := by ext idx; simp [p]
        rw [hfilt, Finset.sum_image (fun _ _ _ _ h => heIdx h)]
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          smul_eq_mul, L, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.funCongrLeft_apply,
          LinearMap.funLeft_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlc : lam (eIdx c) = mu (eS c) := by
          have hnp : ¬ p (eIdx c) := by simp [p, S]
          dsimp only [lam, eProd, eS]
          simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hnp]
        rw [hlc, mul_comm]
    have hmu_eq : L mu = Psi z := by
      have h0 : Gnu z + (A z).mulVec (L mu) = 0 := by rw [← hG_split]; exact hGz
      have h1 : (A z).mulVec (L mu) = -Gnu z := eq_neg_of_add_eq_zero_right h0
      have h2 := congrArg (A z)⁻¹.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA_det z hzW)),
        Matrix.one_mulVec, Matrix.mulVec_neg] at h2
      exact h2
    refine ⟨L.symm z, by simpa [Wsub] using hzW, ?_⟩
    dsimp only [PsiSub, PsiPad, upd, Function.comp_apply]
    rw [L.apply_symm_apply, show Function.update z rFix cFix = z by
      rw [← hKfix z hzK, Function.update_eq_self], ← hmu_eq, L.symm_apply_apply]
  have hGnu_cd : ContDiff ℝ 2 Gnu :=
    hG0.add (ContDiff.sum fun c _ => ((hB c.1).of_le le_top).const_smul (nu c))
  have hPsi_diff_at : ∀ z ∈ W, DifferentiableAt ℝ Psi z := fun z hz => by
    have hA_cd : ∀ r c, ContDiffAt ℝ ⊤ (fun y => A y r c) z := fun r c =>
      ((contDiff_apply ℝ ℝ r).comp (hB (eIdx c))).contDiffAt
    exact (contDiffAt_matrix_inv_mulVec hA_cd hGnu_cd.contDiffAt
      (hA_det z hz)).neg.differentiableAt (by norm_num)
  have hPad_fd_at : ∀ w ∈ Wsub, HasFDerivAt PsiPad
      ((fderiv ℝ Psi (upd (L w))).comp
        (ContinuousLinearMap.pi fun k =>
          if k = rFix then (0 : (Fin 7 → ℝ) →L[ℝ] ℝ) else ContinuousLinearMap.proj (R := ℝ) k))
      (L w) := fun w hw =>
    (hPsi_diff_at (upd (L w)) (hWupd (L w) hw)).hasFDerivAt.comp (L w)
      (hasFDerivAt_update_const rFix cFix (L w))
  have hSard : volume (PsiSub '' Wsub) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fderiv ℝ PsiSub) (fun w hw => ?_) (fun w hw => ?_)
    · exact (L.symm.hasFDerivAt.comp w
        ((hPad_fd_at w hw).comp w L.hasFDerivAt)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    · have hPad_fd := hPad_fd_at w hw
      have hPad_det : (fderiv ℝ PsiPad (L w)).det = 0 := by
        rw [← jacMat_det_eq_fderiv_det]
        apply Matrix.det_eq_zero_of_column_eq_zero rFix
        intro r
        simp only [jacMat, hPad_fd.fderiv, ContinuousLinearMap.comp_apply]
        have h0 : (ContinuousLinearMap.pi fun k =>
            if k = rFix then (0 : (Fin 7 → ℝ) →L[ℝ] ℝ) else ContinuousLinearMap.proj (R := ℝ) k)
            (Pi.single rFix 1) = 0 := by
          ext k; by_cases hk : k = rFix <;> simp [hk, Ne.symm]
        rw [h0, map_zero, Pi.zero_apply]
      have hfd : fderiv ℝ PsiSub w =
          (L.symm : _ →L[ℝ] _).comp ((fderiv ℝ PsiPad (L w)).comp (L : _ →L[ℝ] _)) := by
        rw [hPad_fd.fderiv]
        exact (L.symm.hasFDerivAt.comp w (hPad_fd.comp w L.hasFDerivAt)).fderiv
      rw [hfd]
      change LinearMap.det (L.symm.toLinearEquiv.toLinearMap ∘ₗ
        (fderiv ℝ PsiPad (L w)).toLinearMap ∘ₗ L.symm.toLinearEquiv.symm.toLinearMap) = 0
      rw [LinearMap.det_conj]
      exact hPad_det
  exact MeasureTheory.measure_mono_null hsub hSard

/-! ### Main Contradiction for Case ε = -1 -/

private lemma smooth_equivariant_S6_S1
    {h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ} {f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)}
    (hh_cont : ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h p.1 p.2)
      { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 })
    (hf_cont : ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f p.1 p.2)
      { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 })
    (hsymm : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
      h (-u) v = -h u v ∧ h u (-v) = h u v ∧
      f (-u) v = -f u v ∧ f u (-v) = -f u v ∧
      dotProduct u (f u v) = 0 ∧
      (h u v) ^ 2 + dotProduct (f u v) (f u v) = 1) :
    ∃ (h1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ) (f1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)),
      ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h1 p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f1 p.1 p.2) ∧
      (∀ u v, h1 (-u) v = -h1 u v ∧ h1 u (-v) = h1 u v) ∧
      (∀ u v, f1 (-u) v = -f1 u v ∧ f1 u (-v) = -f1 u v) ∧
      (∀ u v, dotProduct u u = 1 → dotProduct v v = 1 → dotProduct u (f1 u v) = 0) ∧
      (∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
        (1 / 2 : ℝ) ≤ (h1 u v) ^ 2 + dotProduct (f1 u v) (f1 u v)) := by
  let split9 : (Fin 9 → ℝ) → (Fin 7 → ℝ) × (Fin 2 → ℝ) :=
    fun w => (fun j => w (Fin.castAdd 2 j), fun k => w (Fin.natAdd 7 k))
  let K9 : Set (Fin 9 → ℝ) :=
    { w | dotProduct (split9 w).1 (split9 w).1 = 1 ∧ dotProduct (split9 w).2 (split9 w).2 = 1 }
  have hsplit_cont : Continuous split9 :=
    (continuous_pi fun j => continuous_apply (Fin.castAdd 2 j)).prodMk
      (continuous_pi fun k => continuous_apply (Fin.natAdd 7 k))
  have hK9_closed : IsClosed K9 :=
    (isClosed_eq (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_fst.comp hsplit_cont)).mul
      ((continuous_apply j).comp (continuous_fst.comp hsplit_cont))) continuous_const).inter
    (isClosed_eq (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (continuous_snd.comp hsplit_cont)).mul
      ((continuous_apply k).comp (continuous_snd.comp hsplit_cont))) continuous_const)
  have hK9_bdd : Bornology.IsBounded K9 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 9 → ℝ)]
    refine ⟨1, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : (w i) ^ 2 ≤ 1 := by
      refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun k => ?_) i
      · have h1 := Finset.single_le_sum
          (fun m : Fin 7 => fun _ => mul_self_nonneg (w (Fin.castAdd 2 m)))
          (Finset.mem_univ j)
        change w (Fin.castAdd 2 j) * w (Fin.castAdd 2 j) ≤
          dotProduct (split9 w).1 (split9 w).1 at h1
        nlinarith [hw.1]
      · have h1 := Finset.single_le_sum
          (fun m : Fin 2 => fun _ => mul_self_nonneg (w (Fin.natAdd 7 m)))
          (Finset.mem_univ k)
        change w (Fin.natAdd 7 k) * w (Fin.natAdd 7 k) ≤ dotProduct (split9 w).2 (split9 w).2 at h1
        nlinarith [hw.2]
    rw [Real.norm_eq_abs]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  have hK9_comp : IsCompact K9 := Metric.isCompact_of_isClosed_isBounded hK9_closed hK9_bdd
  obtain ⟨hA9, hhA9_cd, hhA9_near⟩ := smooth_approx_compact hK9_comp
    (hh_cont.comp hsplit_cont.continuousOn (fun _ hw => hw)) (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨fA9, hfA9_cd, hfA9_near⟩ := smooth_approx_compact_vec hK9_comp
    (hf_cont.comp hsplit_cont.continuousOn (fun _ hw => hw)) (by norm_num : (0 : ℝ) < 1 / 100)
  let hA : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v => hA9 (Fin.append u v)
  let fA : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ) := fun u v => fA9 (Fin.append u v)
  let h1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v =>
    (1 / 4 : ℝ) * (hA u v - hA (-u) v + hA u (-v) - hA (-u) (-v))
  let fS : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ) := fun u v =>
    (1 / 4 : ℝ) • (fA u v - fA (-u) v - fA u (-v) + fA (-u) (-v))
  let f1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ) := fun u v =>
    fS u v - (dotProduct u (fS u v)) • u
  have happ_cd : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => Fin.append p.1 p.2) := by
    rw [contDiff_pi]
    intro i; refine Fin.addCases (m := 7) (n := 2) (fun j => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]; exact (contDiff_apply ℝ ℝ j).comp contDiff_fst
    · simp only [Fin.append_right]; exact (contDiff_apply ℝ ℝ k).comp contDiff_snd
  have hhA_cd : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => hA p.1 p.2) :=
    hhA9_cd.comp happ_cd
  have hfA_cd : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => fA p.1 p.2) :=
    hfA9_cd.comp happ_cd
  have hh1_cd : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h1 p.1 p.2) :=
    contDiff_const.mul (((hhA_cd.sub (hhA_cd.comp (contDiff_fst.neg.prodMk contDiff_snd))).add
      (hhA_cd.comp (contDiff_fst.prodMk contDiff_snd.neg))).sub
      (hhA_cd.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)))
  have hfS_cd : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => fS p.1 p.2) :=
    (((hfA_cd.sub (hfA_cd.comp (contDiff_fst.neg.prodMk contDiff_snd))).sub
      (hfA_cd.comp (contDiff_fst.prodMk contDiff_snd.neg))).add
      (hfA_cd.comp (contDiff_fst.neg.prodMk contDiff_snd.neg))).const_smul (1 / 4 : ℝ)
  have hf1_cd : ContDiff ℝ ⊤ (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f1 p.1 p.2) :=
    hfS_cd.sub ((ContDiff.sum fun j _ =>
      ((contDiff_apply ℝ ℝ j).comp contDiff_fst).mul ((contDiff_apply ℝ ℝ j).comp hfS_cd)).smul
      contDiff_fst)
  have hh1_symm : ∀ u v, h1 (-u) v = -h1 u v ∧ h1 u (-v) = h1 u v := fun u v => by
    constructor <;> (dsimp only [h1]; simp; ring)
  have hf1_symm : ∀ u v, f1 (-u) v = -f1 u v ∧ f1 u (-v) = -f1 u v := fun u v => by
    have hfSu : fS (-u) v = -fS u v := by ext j; simp [fS]; ring
    have hfSv : fS u (-v) = -fS u v := by ext j; simp [fS]; ring
    constructor
    · dsimp only [f1]; rw [hfSu, neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]; abel
    · dsimp only [f1]; rw [hfSv, dotProduct_neg, neg_smul]; abel
  have hf1_orth : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 → dotProduct u (f1 u v) = 0 := by
    intro u v hu _
    simp [f1, dotProduct_sub, dotProduct_smul, hu]
  have h1f1_pos : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
      (1 / 2 : ℝ) ≤ (h1 u v) ^ 2 + dotProduct (f1 u v) (f1 u v) := by
    intro u v hu hv
    have happ_mem : ∀ (u' : Fin 7 → ℝ) (v' : Fin 2 → ℝ),
        dotProduct u' u' = 1 → dotProduct v' v' = 1 → (Fin.append u' v' : Fin 9 → ℝ) ∈ K9 :=
      fun u' v' hu' hv' => by
        refine ⟨?_, ?_⟩
        · have : (split9 (Fin.append u' v')).1 = u' := by ext j; simp [split9]
          rw [this]; exact hu'
        · have : (split9 (Fin.append u' v')).2 = v' := by ext k; simp [split9]
          rw [this]; exact hv'
    have hsplit_app : ∀ (u' : Fin 7 → ℝ) (v' : Fin 2 → ℝ), split9 (Fin.append u' v') = (u', v') :=
      fun u' v' => Prod.ext (by ext j; simp [split9]) (by ext k; simp [split9])
    have hnu : dotProduct (-u) (-u) = 1 := by simp [hu]
    have hnv : dotProduct (-v) (-v) = 1 := by simp [hv]
    have hs := hsymm u v hu hv
    have hs_nv := hsymm u (-v) hu hnv
    have hhA_1 : |hA u v - h u v| < 1 / 100 := by
      simpa [hA, hsplit_app] using hhA9_near _ (happ_mem u v hu hv)
    have hhA_2 : |hA (-u) v - (-h u v)| < 1 / 100 := by
      have := hhA9_near _ (happ_mem (-u) v hnu hv)
      simpa [hA, hsplit_app, hs.1] using this
    have hhA_3 : |hA u (-v) - h u v| < 1 / 100 := by
      have := hhA9_near _ (happ_mem u (-v) hu hnv)
      simpa [hA, hsplit_app, hs.2.1] using this
    have hhA_4 : |hA (-u) (-v) - (-h u v)| < 1 / 100 := by
      have := hhA9_near _ (happ_mem (-u) (-v) hnu hnv)
      simpa [hA, hsplit_app, hs_nv.1, hs.2.1] using this
    have hh1_near : |h1 u v - h u v| < 1 / 100 := by
      have hd : h1 u v - h u v = (1 / 4) * ((hA u v - h u v) - (hA (-u) v - (-h u v)) +
          (hA u (-v) - h u v) - (hA (-u) (-v) - (-h u v))) := by dsimp only [h1]; ring
      rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have htri : |(hA u v - h u v) - (hA (-u) v - (-h u v)) +
            (hA u (-v) - h u v) - (hA (-u) (-v) - (-h u v))| ≤
          |hA u v - h u v| + |hA (-u) v - (-h u v)| + |hA u (-v) - h u v| +
            |hA (-u) (-v) - (-h u v)| := by
        calc _ ≤ |(hA u v - h u v) - (hA (-u) v - (-h u v)) + (hA u (-v) - h u v)| +
              |hA (-u) (-v) - (-h u v)| := abs_sub _ _
          _ ≤ |(hA u v - h u v) - (hA (-u) v - (-h u v))| + |hA u (-v) - h u v| +
              |hA (-u) (-v) - (-h u v)| := by gcongr; exact abs_add_le _ _
          _ ≤ |hA u v - h u v| + |hA (-u) v - (-h u v)| + |hA u (-v) - h u v| +
              |hA (-u) (-v) - (-h u v)| := by gcongr; exact abs_sub _ _
      linarith
    have hfS_near : ∀ j : Fin 7, |fS u v j - f u v j| < 1 / 100 := by
      intro j
      have hfA_1 : |fA u v j - f u v j| < 1 / 100 := by
        simpa [fA, hsplit_app] using hfA9_near _ (happ_mem u v hu hv) j
      have hfA_2 : |fA (-u) v j - (-f u v j)| < 1 / 100 := by
        have := hfA9_near _ (happ_mem (-u) v hnu hv) j
        simpa [fA, hsplit_app, hs.2.2.1] using this
      have hfA_3 : |fA u (-v) j - (-f u v j)| < 1 / 100 := by
        have := hfA9_near _ (happ_mem u (-v) hu hnv) j
        simpa [fA, hsplit_app, hs.2.2.2.1] using this
      have hfA_4 : |fA (-u) (-v) j - f u v j| < 1 / 100 := by
        have := hfA9_near _ (happ_mem (-u) (-v) hnu hnv) j
        simpa [fA, hsplit_app, hs_nv.2.2.1, hs.2.2.2.1] using this
      have hd : fS u v j - f u v j = (1 / 4) * ((fA u v j - f u v j) - (fA (-u) v j - (-f u v j)) -
          (fA u (-v) j - (-f u v j)) + (fA (-u) (-v) j - f u v j)) := by simp [fS]; ring
      rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have htri : |(fA u v j - f u v j) - (fA (-u) v j - (-f u v j)) -
            (fA u (-v) j - (-f u v j)) + (fA (-u) (-v) j - f u v j)| ≤
          |fA u v j - f u v j| + |fA (-u) v j - (-f u v j)| +
          |fA u (-v) j - (-f u v j)| + |fA (-u) (-v) j - f u v j| := by
        calc _ ≤ |(fA u v j - f u v j) - (fA (-u) v j - (-f u v j)) -
              (fA u (-v) j - (-f u v j))| + |fA (-u) (-v) j - f u v j| := abs_add_le _ _
          _ ≤ |(fA u v j - f u v j) - (fA (-u) v j - (-f u v j))| +
              |fA u (-v) j - (-f u v j)| + |fA (-u) (-v) j - f u v j| := by
                gcongr; exact abs_sub _ _
          _ ≤ _ := by gcongr; exact abs_sub _ _
      linarith
    have hu_le : ∀ j : Fin 7, |u j| ≤ 1 := by
      intro j
      have h1 := Finset.single_le_sum (fun m _ => mul_self_nonneg (u m)) (Finset.mem_univ j)
      change u j * u j ≤ dotProduct u u at h1
      have := Real.sqrt_le_sqrt (show (u j) ^ 2 ≤ 1 by nlinarith [hu])
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
    have hdot_le : |dotProduct u (fS u v)| ≤ 7 / 100 := by
      have hrew : dotProduct u (fS u v) = dotProduct u (fS u v - f u v) := by
        rw [dotProduct_sub, hs.2.2.2.2.1, sub_zero]
      rw [hrew]
      change |∑ j : Fin 7, u j * (fS u v j - f u v j)| ≤ 7 / 100
      calc |∑ j : Fin 7, u j * (fS u v j - f u v j)|
          ≤ ∑ j : Fin 7, |u j * (fS u v j - f u v j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 7, (1 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            calc |u j| * |fS u v j - f u v j| ≤ 1 * (1 / 100) :=
                  mul_le_mul (hu_le j) (hfS_near j).le (abs_nonneg _) zero_le_one
              _ = 1 / 100 := one_mul _
        _ = 7 / 100 := by norm_num
    have hf1_near : ∀ j : Fin 7, |f1 u v j - f u v j| ≤ 8 / 100 := by
      intro j
      have hd : f1 u v j - f u v j = (fS u v j - f u v j) - dotProduct u (fS u v) * u j := by
        simp [f1]; ring
      rw [hd]
      calc |(fS u v j - f u v j) - dotProduct u (fS u v) * u j|
          ≤ |fS u v j - f u v j| + |dotProduct u (fS u v) * u j| := abs_sub _ _
        _ = |fS u v j - f u v j| + |dotProduct u (fS u v)| * |u j| := by rw [abs_mul]
        _ ≤ 1 / 100 + (7 / 100) * 1 := by
            gcongr
            · exact (hfS_near j).le
            · exact hu_le j
        _ = 8 / 100 := by norm_num
    have hdiff_sq :
        (h1 u v - h u v) ^ 2 + dotProduct (f1 u v - f u v) (f1 u v - f u v) ≤ 1 / 20 := by
      have hh_sq : (h1 u v - h u v) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs (h1 u v - h u v)]; nlinarith [hh1_near, abs_nonneg (h1 u v - h u v)]
      have hf_sq : dotProduct (f1 u v - f u v) (f1 u v - f u v) ≤ 7 * (8 / 100 : ℝ) ^ 2 := by
        change ∑ j : Fin 7, (f1 u v j - f u v j) * (f1 u v j - f u v j) ≤ 7 * (8 / 100 : ℝ) ^ 2
        calc ∑ j : Fin 7, (f1 u v j - f u v j) * (f1 u v j - f u v j)
            ≤ ∑ _j : Fin 7, (8 / 100 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← abs_mul_abs_self (f1 u v j - f u v j)]
              nlinarith [hf1_near j, abs_nonneg (f1 u v j - f u v j)]
          _ = 7 * (8 / 100 : ℝ) ^ 2 := by norm_num
      linarith [hh_sq, hf_sq]
    have hineq : ∀ a b : ℝ, (4 / 5 : ℝ) * a ^ 2 - 4 * (b - a) ^ 2 ≤ b ^ 2 := fun a b => by
      nlinarith [sq_nonneg (b - (4 / 5) * a)]
    have hsum_ineq : (4 / 5 : ℝ) * ((h u v) ^ 2 + dotProduct (f u v) (f u v)) -
        4 * ((h1 u v - h u v) ^ 2 + dotProduct (f1 u v - f u v) (f1 u v - f u v)) ≤
        (h1 u v) ^ 2 + dotProduct (f1 u v) (f1 u v) := by
      have hf_ineq : (4 / 5 : ℝ) * dotProduct (f u v) (f u v) -
          4 * dotProduct (f1 u v - f u v) (f1 u v - f u v) ≤ dotProduct (f1 u v) (f1 u v) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have := hineq (f u v j) (f1 u v j)
        simp only [Pi.sub_apply] at *; nlinarith
      linarith [hineq (h u v) (h1 u v), hf_ineq]
    linarith [hs.2.2.2.2.2, hdiff_sq, hsum_ineq]
  exact ⟨h1, f1, hh1_cd, hf1_cd, hh1_symm, hf1_symm, hf1_orth, h1f1_pos⟩

private noncomputable def HlamS6 (F1 : (Fin 7 → ℝ) → (Fin 7 → ℝ))
    (lam : PIdx → ℝ) (z : Fin 7 → ℝ) (s : ℝ) : Fin 7 → ℝ :=
  (1 - s) • F0Ref z + s • F1 z + (s * (1 - s)) • ∑ idx : PIdx, lam idx • E7 idx z

private def boxAS6 (i : Fin 6) : Fin 7 → ℝ :=
  Function.update (fun _ => (-1 : ℝ)) i.castSucc 0

private def boxBS6 (i : Fin 6) : Fin 7 → ℝ :=
  Function.update (fun _ => (1 : ℝ)) i.castSucc 1

private def KsideS6 : Set (Fin 7 → ℝ) :=
  Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) ∩ { z | ∃ i : Fin 6, |z i.castSucc| = 1 }

private def BadFaceS6 (F1 : (Fin 7 → ℝ) → (Fin 7 → ℝ)) (i : Fin 6) : Set (PIdx → ℝ) :=
  { lam | lam ∈ Metric.closedBall 0 1 ∧
    ((∃ (r : Fin 7) (y : Fin 6 → ℝ),
        y ∈ Set.Icc (boxAS6 i ∘ r.succAbove) (boxBS6 i ∘ r.succAbove) ∧
        (faceHomotopy (HlamS6 F1 lam) i.castSucc 1 (r.insertNth (boxBS6 i r) y) = 0 ∨
         faceHomotopy (HlamS6 F1 lam) i.castSucc 1 (r.insertNth (boxAS6 i r) y) = 0)) ∨
     (∃ z ∈ Set.Icc (boxAS6 i) (boxBS6 i),
        faceHomotopy (HlamS6 F1 lam) i.castSucc 1 z = 0 ∧
        (jacMat (faceHomotopy (HlamS6 F1 lam) i.castSucc 1) z).det = 0)) }

private lemma contDiff_update_one (i : Fin 6) :
    ContDiff ℝ ⊤ (fun z : Fin 7 → ℝ => Function.update z i.castSucc (1 : ℝ)) := by
  rw [contDiff_pi]; intro r
  by_cases hri : r = i.castSucc
  · subst hri
    have : (fun z : Fin 7 → ℝ => Function.update z i.castSucc (1 : ℝ) i.castSucc) = fun _ => 1 :=
      funext fun z => Function.update_self i.castSucc (1 : ℝ) z
    rw [this]; exact contDiff_const
  · have : (fun z : Fin 7 → ℝ => Function.update z i.castSucc (1 : ℝ) r) = fun z => z r :=
      funext fun z => Function.update_of_ne hri (1 : ℝ) z
    rw [this]; exact contDiff_apply ℝ ℝ r

private lemma s6s1_face_bad_null
    {F1 : (Fin 7 → ℝ) → (Fin 7 → ℝ)} (hF1_cd : ContDiff ℝ ⊤ F1)
    {η : ℝ} (hη_pos : 0 < η)
    (hHlam_ends : ∀ (lam : PIdx → ℝ), lam ∈ Metric.closedBall 0 1 →
      ∀ z ∈ KsideS6, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s ≤ η ∨ 1 - η ≤ s) → HlamS6 F1 lam z s ≠ 0)
    (i : Fin 6) :
    volume (BadFaceS6 F1 i) = 0 := by
  let G0Face : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun z =>
    (1 - z i.castSucc) • F0Ref (Function.update z i.castSucc 1) +
    (z i.castSucc) • F1 (Function.update z i.castSucc 1)
  let BFace : PIdx → (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun idx z =>
    (z i.castSucc * (1 - z i.castSucc)) • E7 idx (Function.update z i.castSucc 1)
  have hface_eq : ∀ lam z, faceHomotopy (HlamS6 F1 lam) i.castSucc 1 z =
      G0Face z + ∑ idx : PIdx, lam idx • BFace idx z := by
    intro lam z
    simp only [faceHomotopy, HlamS6, G0Face, BFace, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => by rw [smul_comm]
  have hG0Face_cd : ContDiff ℝ 2 G0Face :=
    (((contDiff_const.sub (contDiff_apply ℝ ℝ i.castSucc)).smul
      (contDiff_F0Ref.comp (contDiff_update_one i))).add
      ((contDiff_apply ℝ ℝ i.castSucc).smul (hF1_cd.comp (contDiff_update_one i)))).of_le le_top
  have hBFace_cd : ∀ idx : PIdx, ContDiff ℝ ⊤ (BFace idx) := fun idx =>
    ((contDiff_apply ℝ ℝ i.castSucc).mul (contDiff_const.sub (contDiff_apply ℝ ℝ i.castSucc))).smul
      ((contDiff_E7 idx).comp (contDiff_update_one i))
  let w6Low : Fin 3 → ℝ := fun c => match c with | 0 => 1 / 4 | 1 => -5 / 4 | 2 => -3 / 4
  let w6High : Fin 3 → ℝ := fun c => match c with | 0 => 5 / 4 | 1 => -1 / 4 | 2 => 3 / 4
  let k6Low : Fin 3 → ℝ := fun c => match c with | 0 => 1 / 2 | 1 => -1 | 2 => -1 / 2
  let k6High : Fin 3 → ℝ := fun c => match c with | 0 => 1 | 1 => -1 / 2 | 2 => 1 / 2
  let aChart : Fin 3 → Fin 2 := fun c => match c with | 0 => 0 | 1 => 0 | 2 => 1
  let Wchart : Fin 3 → Set (Fin 7 → ℝ) := fun c =>
    Set.univ.pi fun k =>
      if k = i.castSucc then Set.Ioo (η / 2) (1 - η / 2)
      else if k = 6 then Set.Ioo (w6Low c) (w6High c)
      else Set.Ioo (-2) 2
  let Kchart : Fin 3 → Set (Fin 7 → ℝ) := fun c =>
    Set.univ.pi fun k =>
      if k = i.castSucc then Set.Icc η (1 - η)
      else if k = 6 then Set.Icc (k6Low c) (k6High c)
      else Set.Icc (-1) 1
  have hW_open : ∀ c : Fin 3, IsOpen (Wchart c) := fun c =>
    isOpen_set_pi Set.finite_univ fun k _ => by
      by_cases h1 : k = i.castSucc
      · rw [if_pos h1]; exact isOpen_Ioo
      · rw [if_neg h1]
        by_cases h2 : k = 6
        · rw [if_pos h2]; exact isOpen_Ioo
        · rw [if_neg h2]; exact isOpen_Ioo
  have hK_comp : ∀ c : Fin 3, IsCompact (Kchart c) := fun c =>
    isCompact_univ_pi fun k => by
      by_cases h1 : k = i.castSucc
      · rw [if_pos h1]; exact isCompact_Icc
      · rw [if_neg h1]
        by_cases h2 : k = 6
        · rw [if_pos h2]; exact isCompact_Icc
        · rw [if_neg h2]; exact isCompact_Icc
  have hKW : ∀ c : Fin 3, Kchart c ⊆ Wchart c := by
    intro c z hz k _
    have hk := hz k (Set.mem_univ k)
    dsimp only [Kchart, Wchart] at hk ⊢
    by_cases h1 : k = i.castSucc
    · rw [if_pos h1] at hk ⊢; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    · rw [if_neg h1] at hk ⊢
      by_cases h2 : k = 6
      · rw [if_pos h2] at hk ⊢
        fin_cases c <;>
          (dsimp only [k6Low, k6High, w6Low, w6High] at hk ⊢
           exact ⟨by linarith [hk.1], by linarith [hk.2]⟩)
      · rw [if_neg h2] at hk ⊢; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hA_det : ∀ c : Fin 3, ∀ z ∈ Wchart c,
      (Matrix.of fun r m => BFace (chartIdx i (aChart c) m) z r).det ≠ 0 := by
    intro c z hz
    have hi_mem := hz i.castSucc (Set.mem_univ _)
    have h6_mem := hz 6 (Set.mem_univ _)
    have hne6 : (6 : Fin 7) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    dsimp only [Wchart] at hi_mem h6_mem
    rw [if_pos rfl] at hi_mem
    rw [if_neg hne6, if_pos rfl] at h6_mem
    fin_cases c
    · dsimp only [aChart, w6Low, w6High] at h6_mem ⊢
      refine chartMat_det_ne_zero i 0 (by linarith [hi_mem.1]) (by linarith [hi_mem.2]) ?_
      simp only [vS1, Matrix.cons_val_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, h6_mem.1])
        (by nlinarith [Real.pi_pos, h6_mem.2])).ne'
    · dsimp only [aChart, w6Low, w6High] at h6_mem ⊢
      refine chartMat_det_ne_zero i 0 (by linarith [hi_mem.1]) (by linarith [hi_mem.2]) ?_
      simp only [vS1, Matrix.cons_val_zero]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, h6_mem.2])
        (by nlinarith [Real.pi_pos, h6_mem.1])).ne
    · dsimp only [aChart, w6Low, w6High] at h6_mem ⊢
      refine chartMat_det_ne_zero i 1 (by linarith [hi_mem.1]) (by linarith [hi_mem.2]) ?_
      simp only [vS1, Matrix.cons_val_one]
      exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, h6_mem.1],
        by nlinarith [Real.pi_pos, h6_mem.2]⟩).ne'
  let BadSing : Fin 3 → Set (PIdx → ℝ) := fun c =>
    { lam | lam ∈ Metric.closedBall 0 1 ∧
      ∃ z ∈ Kchart c, G0Face z + ∑ idx, lam idx • BFace idx z = 0 ∧
        (jacMat (fun y => G0Face y + ∑ idx, lam idx • BFace idx y) z).det = 0 }
  have hBadSing_null : ∀ c : Fin 3, volume (BadSing c) = 0 := fun c =>
    param_sard_singular_null hG0Face_cd hBFace_cd (chartIdx_injective i (aChart c))
      (hW_open c) (hK_comp c) (hKW c) (hA_det c)
  let cVal : Bool → ℝ := fun b => if b then 1 else -1
  let Kbdry : Fin 3 → Fin 7 → Bool → Set (Fin 7 → ℝ) := fun c r b =>
    Kchart c ∩ { z | z r = cVal b }
  let BadBdry : Fin 3 → Fin 7 → Bool → Set (PIdx → ℝ) := fun c r b =>
    { lam | lam ∈ Metric.closedBall 0 1 ∧
      ∃ z ∈ Kbdry c r b, G0Face z + ∑ idx, lam idx • BFace idx z = 0 }
  have hBadBdry_null : ∀ (c : Fin 3) (r : Fin 7) (b : Bool), r ≠ i.castSucc →
      volume (BadBdry c r b) = 0 := by
    intro c r b hri
    by_cases hemp : Kbdry c r b = ∅
    · have h0 : BadBdry c r b = ∅ := by
        ext lam
        simp only [BadBdry, hemp, Set.mem_empty_iff_false, false_and, exists_false, and_false,
          Set.mem_ofPred_eq]
      rw [h0, MeasureTheory.measure_empty]
    · refine param_sard_codim1_null hG0Face_cd hBFace_cd (chartIdx_injective i (aChart c))
        (hW_open c) ((hK_comp c).inter_right (isClosed_eq (continuous_apply r) continuous_const))
        ((Set.inter_subset_left).trans (hKW c)) r (cVal b) (fun _ h => h.2) ?_ (hA_det c)
      obtain ⟨z0, hz0K, hz0r⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hz0W : z0 ∈ Wchart c := hKW c hz0K
      intro z hz k _
      by_cases hkr : k = r
      · subst hkr
        rw [Function.update_self, ← hz0r]
        exact hz0W k (Set.mem_univ _)
      · rw [Function.update_of_ne hkr]
        exact hz k (Set.mem_univ _)
  have hsub_union : BadFaceS6 F1 i ⊆
      (⋃ c : Fin 3, BadSing c) ∪
      (⋃ c : Fin 3, ⋃ r ∈ Finset.univ.erase i.castSucc, ⋃ b : Bool, BadBdry c r b) := by
    intro lam ⟨hlam_ball, hbad⟩
    have hcover : ∀ z ∈ Set.Icc (boxAS6 i) (boxBS6 i),
        faceHomotopy (HlamS6 F1 lam) i.castSucc 1 z = 0 → ∃ c : Fin 3, z ∈ Kchart c := by
      intro z hz hFz0
      have hupd_Kside : Function.update z i.castSucc 1 ∈ KsideS6 := by
        refine ⟨⟨fun k => ?_, fun k => ?_⟩, ⟨i, by simp⟩⟩
        · by_cases hki : k = i.castSucc
          · subst hki; simp
          · simpa [boxAS6, Function.update_of_ne hki] using hz.1 k
        · by_cases hki : k = i.castSucc
          · subst hki; simp
          · simpa [boxBS6, Function.update_of_ne hki] using hz.2 k
      have hs_mem : z i.castSucc ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by simpa [boxAS6] using hz.1 i.castSucc, by simpa [boxBS6] using hz.2 i.castSucc⟩
      have hs_mid : z i.castSucc ∈ Set.Icc η (1 - η) := by
        by_contra hnot
        have hend : z i.castSucc ≤ η ∨ 1 - η ≤ z i.castSucc := by
          rw [Set.mem_Icc, not_and_or] at hnot
          rcases hnot with h1 | h2
          · exact Or.inl (le_of_not_ge h1)
          · exact Or.inr (le_of_not_ge h2)
        exact hHlam_ends lam hlam_ball _ hupd_Kside _ hs_mem hend hFz0
      have hne6 : (6 : Fin 7) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      have h6_mem : z 6 ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨by simpa [boxAS6, Function.update_of_ne hne6] using hz.1 6,
         by simpa [boxBS6, Function.update_of_ne hne6] using hz.2 6⟩
      by_cases h6p : 1 / 2 ≤ z 6
      · refine ⟨0, fun k _ => ?_⟩
        dsimp only [Kchart, k6Low, k6High]; split_ifs with hki hk6
        · subst hki; exact hs_mid
        · subst hk6; exact ⟨h6p, h6_mem.2⟩
        · exact ⟨by simpa [boxAS6, Function.update_of_ne hki] using hz.1 k,
                 by simpa [boxBS6, Function.update_of_ne hki] using hz.2 k⟩
      · by_cases h6m : z 6 ≤ -1 / 2
        · refine ⟨1, fun k _ => ?_⟩
          dsimp only [Kchart, k6Low, k6High]; split_ifs with hki hk6
          · subst hki; exact hs_mid
          · subst hk6; exact ⟨h6_mem.1, h6m⟩
          · exact ⟨by simpa [boxAS6, Function.update_of_ne hki] using hz.1 k,
                   by simpa [boxBS6, Function.update_of_ne hki] using hz.2 k⟩
        · refine ⟨2, fun k _ => ?_⟩
          dsimp only [Kchart, k6Low, k6High]; split_ifs with hki hk6
          · subst hki; exact hs_mid
          · subst hk6; exact ⟨by linarith, by linarith⟩
          · exact ⟨by simpa [boxAS6, Function.update_of_ne hki] using hz.1 k,
                   by simpa [boxBS6, Function.update_of_ne hki] using hz.2 k⟩
    rcases hbad with ⟨r, y, hy, hFz | hFz⟩ | ⟨z, hz, hFz, hdet⟩
    · right
      have hmem_Icc : r.insertNth (boxBS6 i r) y ∈ Set.Icc (boxAS6 i) (boxBS6 i) := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · by_cases hkr : k = r
          · subst hkr; simp only [Fin.insertNth_apply_same, boxAS6, boxBS6]
            by_cases hki : k = i.castSucc <;> simp [hki] <;> norm_num
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr; simpa using hy.1 m
        · by_cases hkr : k = r
          · subst hkr; simp
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr; simpa using hy.2 m
      obtain ⟨c, hc⟩ := hcover _ hmem_Icc hFz
      have hri : r ≠ i.castSucc := by
        intro heq; subst heq
        have h1 : (i.castSucc.insertNth (α := fun _ => ℝ) (boxBS6 i i.castSucc) y)
            i.castSucc = 1 := by
          simp [boxBS6]
        have h2 := hc i.castSucc (Set.mem_univ _)
        dsimp only [Kchart] at h2; rw [if_pos rfl] at h2; linarith [h1, h2.2, hη_pos]
      refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩, Set.mem_iUnion.mpr ⟨true, hlam_ball,
          r.insertNth (boxBS6 i r) y,
          ⟨hc, by simp [cVal, boxBS6, Function.update_of_ne hri]⟩, ?_⟩⟩⟩⟩
      rw [← hface_eq]; exact hFz
    · right
      have hmem_Icc : r.insertNth (boxAS6 i r) y ∈ Set.Icc (boxAS6 i) (boxBS6 i) := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · by_cases hkr : k = r
          · subst hkr; simp
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr; simpa using hy.1 m
        · by_cases hkr : k = r
          · subst hkr; simp only [Fin.insertNth_apply_same, boxAS6, boxBS6]
            by_cases hki : k = i.castSucc <;> simp [hki] <;> norm_num
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr; simpa using hy.2 m
      obtain ⟨c, hc⟩ := hcover _ hmem_Icc hFz
      have hri : r ≠ i.castSucc := by
        intro heq; subst heq
        have h1 : (i.castSucc.insertNth (α := fun _ => ℝ) (boxAS6 i i.castSucc) y)
            i.castSucc = 0 := by
          simp [boxAS6]
        have h2 := hc i.castSucc (Set.mem_univ _)
        dsimp only [Kchart] at h2; rw [if_pos rfl] at h2; linarith [h1, h2.1, hη_pos]
      refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩, Set.mem_iUnion.mpr ⟨false, hlam_ball,
          r.insertNth (boxAS6 i r) y,
          ⟨hc, by simp [cVal, boxAS6, Function.update_of_ne hri]⟩, ?_⟩⟩⟩⟩
      rw [← hface_eq]; exact hFz
    · left
      obtain ⟨c, hc⟩ := hcover z hz hFz
      refine Set.mem_iUnion.mpr ⟨c, hlam_ball, z, hc, ?_, ?_⟩
      · rw [← hface_eq]; exact hFz
      · have heq : (fun y => G0Face y + ∑ idx, lam idx • BFace idx y) =
            faceHomotopy (HlamS6 F1 lam) i.castSucc 1 := funext fun y => (hface_eq lam y).symm
        rw [heq]; exact hdet
  refine MeasureTheory.measure_mono_null hsub_union ?_
  refine MeasureTheory.measure_union_null (MeasureTheory.measure_iUnion_null hBadSing_null) ?_
  refine MeasureTheory.measure_iUnion_null fun c => ?_
  refine MeasureTheory.measure_iUnion_null fun r => ?_
  refine MeasureTheory.measure_iUnion_null fun hr => ?_
  exact MeasureTheory.measure_iUnion_null fun b => hBadBdry_null c r b (Finset.mem_erase.mp hr).1

private lemma s6s1_face_deg_even
    {h1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ} {f1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)}
    (hh1_symm : ∀ u v, h1 (-u) v = -h1 u v ∧ h1 u (-v) = h1 u v)
    (hf1_symm : ∀ u v, f1 (-u) v = -f1 u v ∧ f1 u (-v) = -f1 u v)
    (hf1_orth : ∀ u v, dotProduct u u = 1 → dotProduct v v = 1 → dotProduct u (f1 u v) = 0)
    {lam : PIdx → ℝ} (hlam_cball : lam ∈ Metric.closedBall 0 1)
    (hH_cd : ContDiff ℝ 2 (fun q : (Fin 7 → ℝ) × ℝ => HlamS6 (pullback7 h1 f1) lam q.1 q.2))
    (i : Fin 6) (hgood_i : lam ∉ BadFaceS6 (pullback7 h1 f1) i) :
    ∃ k : ℤ,
      boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy (HlamS6 (pullback7 h1 f1) lam) i.castSucc 1) -
      boxBdryDeg (boxAS6 i) (boxBS6 i)
        (faceHomotopy (HlamS6 (pullback7 h1 f1) lam) i.castSucc (-1)) =
        (2 * (k : ℝ)) * degConst 6 := by
  let H := HlamS6 (pullback7 h1 f1) lam
  have hlt_i : ∀ r : Fin 7, boxAS6 i r < boxBS6 i r := fun r => by
    by_cases hri : r = i.castSucc <;> simp [boxAS6, boxBS6, hri] <;> norm_num
  have hbdry1 : ∀ (r : Fin 7) (y : Fin 6 → ℝ),
      y ∈ Set.Icc (boxAS6 i ∘ r.succAbove) (boxBS6 i ∘ r.succAbove) →
        faceHomotopy H i.castSucc 1 (r.insertNth (boxBS6 i r) y) ≠ 0 ∧
        faceHomotopy H i.castSucc 1 (r.insertNth (boxAS6 i r) y) ≠ 0 := by
    intro r y hy
    refine ⟨fun h0 => hgood_i ⟨hlam_cball, Or.inl ⟨r, y, hy, Or.inl h0⟩⟩,
            fun h0 => hgood_i ⟨hlam_cball, Or.inl ⟨r, y, hy, Or.inr h0⟩⟩⟩
  have hreg1 : ∀ z ∈ Set.Icc (boxAS6 i) (boxBS6 i),
      faceHomotopy H i.castSucc 1 z = 0 →
        (jacMat (faceHomotopy H i.castSucc 1) z).det ≠ 0 :=
    fun z hz h0 hdet => hgood_i ⟨hlam_cball, Or.inr ⟨z, hz, h0, hdet⟩⟩
  obtain ⟨Z1, hZ1_mem, hZ1_deg⟩ := box_regular_zero_count hlt_i
    (contDiff_faceHomotopy hH_cd i.castSucc 1) hbdry1 hreg1
  let Ti : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
    ContinuousLinearMap.pi fun r =>
      if r = i.castSucc ∨ r = 6 then ContinuousLinearMap.proj (R := ℝ) r
      else -ContinuousLinearMap.proj (R := ℝ) r
  have hTi_inv : ∀ z, Ti (Ti z) = z := fun z => by
    ext r; dsimp only [Ti]; simp only [ContinuousLinearMap.pi_apply]
    by_cases hr : r = i.castSucc ∨ r = 6 <;> simp [hr]
  have hTi_box : ∀ z, z ∈ Set.Icc (boxAS6 i) (boxBS6 i) ↔ Ti z ∈ Set.Icc (boxAS6 i) (boxBS6 i) := by
    intro z
    have hfwd : ∀ w, w ∈ Set.Icc (boxAS6 i) (boxBS6 i) → Ti w ∈ Set.Icc (boxAS6 i) (boxBS6 i) := by
      intro w ⟨hw1, hw2⟩
      refine ⟨fun r => ?_, fun r => ?_⟩
      · dsimp only [Ti]; simp only [ContinuousLinearMap.pi_apply]
        split_ifs with hr
        · exact hw1 r
        · simp only [neg_apply, ContinuousLinearMap.proj_apply]
          have hri : r ≠ i.castSucc := fun h => hr (Or.inl h)
          have h1w := hw1 r; have h2w := hw2 r
          simp only [boxAS6, boxBS6, Function.update_of_ne hri] at h1w h2w ⊢
          linarith
      · dsimp only [Ti]; simp only [ContinuousLinearMap.pi_apply]
        split_ifs with hr
        · exact hw2 r
        · simp only [neg_apply, ContinuousLinearMap.proj_apply]
          have hri : r ≠ i.castSucc := fun h => hr (Or.inl h)
          have h1w := hw1 r; have h2w := hw2 r
          simp only [boxAS6, boxBS6, Function.update_of_ne hri] at h1w h2w ⊢
          linarith
    exact ⟨hfwd z, fun h => by rw [← hTi_inv z]; exact hfwd (Ti z) h⟩
  have hTi_det : (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 7)) (Pi.basisFun ℝ (Fin 7))
      Ti.toLinearMap).det = -1 := by
    have hdiag : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 7)) (Pi.basisFun ℝ (Fin 7)) Ti.toLinearMap =
        Matrix.diagonal fun r : Fin 7 => if r = i.castSucc ∨ r = 6 then (1 : ℝ) else -1 := by
      ext r c
      simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
        ContinuousLinearMap.coe_coe, Ti, ContinuousLinearMap.pi_apply, Matrix.diagonal_apply]
      by_cases hr : r = i.castSucc ∨ r = 6
      · rw [if_pos hr, if_pos hr]
        by_cases hrc : r = c <;> simp [hrc, Pi.single_apply]
      · rw [if_neg hr, if_neg hr]
        by_cases hrc : r = c <;> simp [hrc, Pi.single_apply]
    rw [hdiag, Matrix.det_diagonal]
    fin_cases i <;> simp [Fin.prod_univ_seven]
  let xOf : (Fin 7 → ℝ) → (Fin 6 → ℝ) := fun z j => Function.update z i.castSucc 1 j.castSucc
  let yOf : (Fin 7 → ℝ) → (Fin 6 → ℝ) := fun z =>
    (Real.sqrt (dotProduct (xOf z) (xOf z)))⁻¹ • xOf z
  have hxOf_ne : ∀ z, xOf z ≠ 0 := fun z h0 => by
    have := congrFun h0 i; simp [xOf] at this
  have hxOf_q6 : ∀ z, q6 (xOf z) = 0 := fun z =>
    (q6_eq_zero_iff (xOf z)).mpr ⟨i, by simp [xOf]⟩
  have hyOf_dot : ∀ z, dotProduct (yOf z) (yOf z) = 1 := fun z => by
    have hp := dot_self_pos (hxOf_ne z)
    simp only [yOf, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show (Real.sqrt _)⁻¹ * ((Real.sqrt _)⁻¹ * dotProduct (xOf z) (xOf z)) =
        ((Real.sqrt _)⁻¹ * (Real.sqrt _)⁻¹) * dotProduct (xOf z) (xOf z) by ring,
        ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hrel : ∀ z, faceHomotopy H i.castSucc (-1) (Ti z) =
      (Mrefl7 (yOf z)).mulVec (faceHomotopy H i.castSucc 1 z) := by
    intro z
    have hupd1 : Function.update z i.castSucc 1 = Fin.snoc (α := fun _ => ℝ) (xOf z) (z 6) := by
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last]; exact Function.update_of_ne (Fin.castSucc_ne_last i).symm _ _
      · rw [Fin.snoc_castSucc]
    have hupd2 : Function.update (Ti z) i.castSucc (-1) =
        Fin.snoc (α := fun _ => ℝ) (-xOf z) (z 6) := by
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]; simp [Ti]
      · rw [Fin.snoc_castSucc, Pi.neg_apply]
        by_cases hji : j = i
        · subst hji; simp [xOf]
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective 6 h)
          have hne6 : j.castSucc ≠ (6 : Fin 7) := Fin.castSucc_ne_last j
          simp [Ti, xOf, Function.update_of_ne hne, hji, hne6]
    have hzi : (Ti z) i.castSucc = z i.castSucc := by simp [Ti]
    simp only [faceHomotopy, H, HlamS6, F0Ref, E7, hupd1, hupd2, hzi, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_sum]
    rw [pullback7_neg_x (fun u v => (h0Ref_symm u v).1) (fun u v => (f0Ref_symm u v).1)
          (fun u v _ _ => f0Ref_orth u v) (hxOf_ne z) (hxOf_q6 z),
        pullback7_neg_x (fun u v => (hh1_symm u v).1) (fun u v => (hf1_symm u v).1)
          hf1_orth (hxOf_ne z) (hxOf_q6 z)]
    congr 2
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    exact pullback7_neg_x (fun u v => (Eh_symm idx u v).1) (fun u v => (Ef_symm idx u v).1)
      (fun u v hu _ => Ef_orth idx u v hu) (hxOf_ne z) (hxOf_q6 z) (z 6)
  have hM_inj : ∀ z v, (Mrefl7 (yOf z)).mulVec v = 0 → v = 0 := fun z v hv => by
    by_contra hne
    have hdet0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩
    rw [Mrefl7_det (hyOf_dot z)] at hdet0
    norm_num at hdet0
  have hzero_iff : ∀ z, faceHomotopy H i.castSucc (-1) (Ti z) = 0 ↔
      faceHomotopy H i.castSucc 1 z = 0 := fun z =>
    ⟨fun h => hM_inj z _ (by rw [← hrel z]; exact h),
     fun h => by rw [hrel z, h, Matrix.mulVec_zero]⟩
  have hdet_rel : ∀ p, faceHomotopy H i.castSucc 1 p = 0 →
      (jacMat (faceHomotopy H i.castSucc (-1)) (Ti p)).det =
      -(jacMat (faceHomotopy H i.castSucc 1) p).det := by
    intro p hp0
    have hG2_cd := contDiff_faceHomotopy hH_cd i.castSucc (-1)
    have hG1_cd := contDiff_faceHomotopy hH_cd i.castSucc 1
    have hM_diff : ∀ r c, DifferentiableAt ℝ (fun z => Mrefl7 (yOf z) r c) p := by
      have hy_cd : ContDiff ℝ ⊤ yOf := by
        have hx_cd : ContDiff ℝ ⊤ xOf := contDiff_pi.mpr fun j =>
          (contDiff_apply ℝ ℝ j.castSucc).comp (contDiff_update_one i)
        have hdot_cd : ContDiff ℝ ⊤ (fun z => dotProduct (xOf z) (xOf z)) :=
          ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).comp hx_cd).mul
            ((contDiff_apply ℝ ℝ j).comp hx_cd)
        have hinv_cd : ContDiff ℝ ⊤ (fun z => (Real.sqrt (dotProduct (xOf z) (xOf z)))⁻¹) := by
          rw [contDiff_iff_contDiffAt]; intro z
          have hp' := dot_self_pos (hxOf_ne z)
          exact ((ContDiffAt.sqrt contDiffAt_id hp'.ne').comp z hdot_cd.contDiffAt).inv
            (Real.sqrt_pos.mpr hp').ne'
        exact hinv_cd.smul hx_cd
      intro r c
      refine Fin.cases ?_ (fun j => ?_) r <;> refine Fin.cases ?_ (fun k => ?_) c
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · exact differentiableAt_const _
      · have heq : (fun z => Mrefl7 (yOf z) j.succ k.succ) =
            fun z => 2 * yOf z j * yOf z k - if j = k then 1 else 0 := rfl
        rw [heq]
        exact (((contDiff_const.mul ((contDiff_apply ℝ ℝ j).comp hy_cd)).mul
          ((contDiff_apply ℝ ℝ k).comp hy_cd)).sub contDiff_const).differentiable (by simp) p
    have hLHS : HasFDerivAt (fun z => faceHomotopy H i.castSucc (-1) (Ti z))
        ((fderiv ℝ (faceHomotopy H i.castSucc (-1)) (Ti p)).comp Ti) p :=
      (hG2_cd.differentiable (by simp) (Ti p)).hasFDerivAt.comp p Ti.hasFDerivAt
    have hRHS : HasFDerivAt (fun z => (Mrefl7 (yOf z)).mulVec (faceHomotopy H i.castSucc 1 z))
        ((LinearMap.toContinuousLinearMap (Mrefl7 (yOf p)).mulVecLin).comp
          (fderiv ℝ (faceHomotopy H i.castSucc 1) p)) p := by
      have hpi : HasFDerivAt
          (fun z r => ∑ c : Fin 7, Mrefl7 (yOf z) r c * faceHomotopy H i.castSucc 1 z c)
          (ContinuousLinearMap.pi fun r => ∑ c : Fin 7,
            (Mrefl7 (yOf p) r c •
              ((ContinuousLinearMap.proj (R := ℝ) c).comp
                (fderiv ℝ (faceHomotopy H i.castSucc 1) p)) +
             faceHomotopy H i.castSucc 1 p c • fderiv ℝ (fun z => Mrefl7 (yOf z) r c) p)) p :=
        hasFDerivAt_pi.mpr fun r => HasFDerivAt.fun_sum fun c _ =>
          (hM_diff r c).hasFDerivAt.mul
            (HasFDerivAt.comp (f := faceHomotopy H i.castSucc 1) (g := fun v : Fin 7 → ℝ => v c)
              p (hasFDerivAt_apply c _) (hG1_cd.differentiable (by simp) p).hasFDerivAt)
      exact hpi.congr_fderiv (by
        ext v r
        simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sum_apply, add_apply, smul_apply,
          hp0, Pi.zero_apply, zero_smul, add_zero, smul_eq_mul])
    have hfun_eq : (fun z => faceHomotopy H i.castSucc (-1) (Ti z)) =
        fun z => (Mrefl7 (yOf z)).mulVec (faceHomotopy H i.castSucc 1 z) := funext hrel
    rw [hfun_eq] at hLHS
    have hfd_eq := hLHS.unique hRHS
    have hdet_eq := congrArg ContinuousLinearMap.det hfd_eq
    change LinearMap.det
        ((fderiv ℝ (faceHomotopy H i.castSucc (-1)) (Ti p)).toLinearMap.comp Ti.toLinearMap) =
      LinearMap.det ((Mrefl7 (yOf p)).mulVecLin.comp
        (fderiv ℝ (faceHomotopy H i.castSucc 1) p).toLinearMap)
      at hdet_eq
    rw [LinearMap.det_comp, LinearMap.det_comp] at hdet_eq
    have hTi_d : LinearMap.det Ti.toLinearMap = -1 := by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 7))]; exact hTi_det
    have hM_d : LinearMap.det (Mrefl7 (yOf p)).mulVecLin = 1 := by
      have htoM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 7)) (Pi.basisFun ℝ (Fin 7))
          (Mrefl7 (yOf p)).mulVecLin = Mrefl7 (yOf p) := by
        ext r c; simp [LinearMap.toMatrix_apply, Matrix.mulVec_single]
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 7)), htoM, Mrefl7_det (hyOf_dot p)]
    change (fderiv ℝ (faceHomotopy H i.castSucc (-1)) (Ti p)).det * LinearMap.det Ti.toLinearMap =
      LinearMap.det (Mrefl7 (yOf p)).mulVecLin *
        (fderiv ℝ (faceHomotopy H i.castSucc 1) p).det at hdet_eq
    rw [hTi_d, hM_d, ← jacMat_det_eq_fderiv_det, ← jacMat_det_eq_fderiv_det] at hdet_eq
    linarith
  have hbdry2 : ∀ (r : Fin 7) (y : Fin 6 → ℝ),
      y ∈ Set.Icc (boxAS6 i ∘ r.succAbove) (boxBS6 i ∘ r.succAbove) →
        faceHomotopy H i.castSucc (-1) (r.insertNth (boxBS6 i r) y) ≠ 0 ∧
        faceHomotopy H i.castSucc (-1) (r.insertNth (boxAS6 i r) y) ≠ 0 := by
    intro r y hy
    have hTi_face : ∀ c : ℝ, (c = boxBS6 i r ∨ c = boxAS6 i r) →
        faceHomotopy H i.castSucc (-1) (r.insertNth c y) ≠ 0 := by
      intro c hc h0
      have h1 : faceHomotopy H i.castSucc 1 (Ti (r.insertNth c y)) = 0 := by
        rw [← hzero_iff, hTi_inv]; exact h0
      let y' : Fin 6 → ℝ := (Ti (r.insertNth c y)) ∘ r.succAbove
      have hmem_Icc : r.insertNth c y ∈ Set.Icc (boxAS6 i) (boxBS6 i) := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · by_cases hkr : k = r
          · subst hkr; simp only [Fin.insertNth_apply_same]
            rcases hc with rfl | rfl
            · exact (hlt_i k).le
            · exact le_rfl
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr; simpa using hy.1 m
        · by_cases hkr : k = r
          · subst hkr; simp only [Fin.insertNth_apply_same]
            rcases hc with rfl | rfl
            · exact le_rfl
            · exact (hlt_i k).le
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr; simpa using hy.2 m
      have hTi_mem := (hTi_box _).mp hmem_Icc
      have hy' : y' ∈ Set.Icc (boxAS6 i ∘ r.succAbove) (boxBS6 i ∘ r.succAbove) :=
        ⟨fun m => hTi_mem.1 (r.succAbove m), fun m => hTi_mem.2 (r.succAbove m)⟩
      have hTi_eq : Ti (r.insertNth c y) = r.insertNth ((Ti (r.insertNth c y)) r) y' := by
        ext k
        by_cases hkr : k = r
        · subst hkr; simp
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkr; simp [y']
      rw [hTi_eq] at h1
      have hval : (Ti (r.insertNth c y)) r = boxBS6 i r ∨
          (Ti (r.insertNth c y)) r = boxAS6 i r := by
        dsimp only [Ti]; simp only [ContinuousLinearMap.pi_apply, Fin.insertNth_apply_same]
        split_ifs with hr
        · simpa using hc
        · simp only [neg_apply, ContinuousLinearMap.proj_apply]
          have hri : r ≠ i.castSucc := fun h => hr (Or.inl h)
          rcases hc with rfl | rfl
          · right; simp [boxAS6, boxBS6, Function.update_of_ne hri]
          · left; simp [boxAS6, boxBS6, Function.update_of_ne hri]
      rcases hval with hv | hv
      · rw [hv] at h1; exact (hbdry1 r y' hy').1 h1
      · rw [hv] at h1; exact (hbdry1 r y' hy').2 h1
    exact ⟨hTi_face _ (Or.inl rfl), hTi_face _ (Or.inr rfl)⟩
  have hreg2 : ∀ z ∈ Set.Icc (boxAS6 i) (boxBS6 i),
      faceHomotopy H i.castSucc (-1) z = 0 →
        (jacMat (faceHomotopy H i.castSucc (-1)) z).det ≠ 0 := by
    intro z hz h0
    have h1 : faceHomotopy H i.castSucc 1 (Ti z) = 0 := by
      rw [← hzero_iff, hTi_inv]; exact h0
    have hdet := hdet_rel (Ti z) h1
    rw [hTi_inv] at hdet
    rw [hdet]
    exact neg_ne_zero.mpr (hreg1 (Ti z) ((hTi_box z).mp hz) h1)
  obtain ⟨Z2, hZ2_mem, hZ2_deg⟩ := box_regular_zero_count hlt_i
    (contDiff_faceHomotopy hH_cd i.castSucc (-1)) hbdry2 hreg2
  classical
  have hZ2_eq : Z2 = Z1.image Ti := by
    ext q
    simp only [hZ2_mem, Finset.mem_image, hZ1_mem]
    constructor
    · intro ⟨hq, h0⟩
      refine ⟨Ti q, ⟨(hTi_box q).mp hq, (hzero_iff (Ti q)).mp (by rwa [hTi_inv])⟩, hTi_inv q⟩
    · rintro ⟨p, ⟨hp, h0⟩, rfl⟩
      exact ⟨(hTi_box p).mp hp, (hzero_iff p).mpr h0⟩
  have hTi_inj : Function.Injective Ti := fun a b h => by
    have := congrArg Ti h; rwa [hTi_inv, hTi_inv] at this
  have hsum2 :
      (∑ q ∈ Z2, if 0 < (jacMat (faceHomotopy H i.castSucc (-1)) q).det then (1 : ℝ) else -1) =
      -(∑ p ∈ Z1, if 0 < (jacMat (faceHomotopy H i.castSucc 1) p).det then (1 : ℝ) else -1) := by
    rw [hZ2_eq, Finset.sum_image (fun _ _ _ _ h => hTi_inj h), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 := (hZ1_mem p).mp hp
    have hne := hreg1 p hp0.1 hp0.2
    rw [hdet_rel p hp0.2]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [if_pos (by linarith), if_neg (not_lt.mpr hneg.le)]; norm_num
    · rw [if_neg (by linarith), if_pos hpos]
  let ki : ℤ := ∑ p ∈ Z1, if 0 < (jacMat (faceHomotopy H i.castSucc 1) p).det then 1 else -1
  have hki_real : (ki : ℝ) =
      ∑ p ∈ Z1, if 0 < (jacMat (faceHomotopy H i.castSucc 1) p).det then (1 : ℝ) else -1 := by
    dsimp only [ki]; push_cast
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> norm_num
  refine ⟨ki, ?_⟩
  rw [hZ1_deg, hZ2_deg, hsum2, ← hki_real]
  ring

private lemma boxBdryDeg_F0Ref :
    boxBdryDeg (fun _ : Fin 7 => (-1 : ℝ)) (fun _ => (1 : ℝ)) F0Ref = -degConst 6 := by
  obtain ⟨Z, hZmem, hZdeg⟩ := box_regular_zero_count (n := 6)
    (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ)) (fun _ => by norm_num)
    (contDiff_F0Ref.of_le le_top)
    (fun i y hy => by
      have hmem_b : i.insertNth (1 : ℝ) y ∈ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · by_cases hki : k = i
          · subst hki; simp
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki; simpa using hy.1 m
        · by_cases hki : k = i
          · subst hki; simp
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki; simpa using hy.2 m
      have hmem_a : i.insertNth (-1 : ℝ) y ∈ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
        refine ⟨fun k => ?_, fun k => ?_⟩
        · by_cases hki : k = i
          · subst hki; simp
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki; simpa using hy.1 m
        · by_cases hki : k = i
          · subst hki; simp
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki; simpa using hy.2 m
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h0 := (F0Ref_zero_iff hmem_b).mp h; have := congrFun h0 i; simp at this
      · have h0 := (F0Ref_zero_iff hmem_a).mp h; have := congrFun h0 i; simp at this)
    (fun x hx hFx => by
      rw [(F0Ref_zero_iff hx).mp hFx, F0Ref_jac_zero]
      linarith [Real.pi_pos])
  have hZeq : Z = {0} := by
    ext p; simp only [hZmem, Finset.mem_singleton]
    exact ⟨fun ⟨hp, h0⟩ => (F0Ref_zero_iff hp).mp h0,
      fun h => by subst h; exact ⟨⟨fun _ => by norm_num, fun _ => by norm_num⟩,
        (F0Ref_zero_iff ⟨fun _ => by norm_num, fun _ => by norm_num⟩).mpr rfl⟩⟩
  rw [hZdeg, hZeq, Finset.sum_singleton, F0Ref_jac_zero, if_neg (by linarith [Real.pi_pos])]
  ring

private lemma s6s1_face6_zero
    {h1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ} {f1 : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)}
    (hh1_symm : ∀ u v, h1 (-u) v = -h1 u v ∧ h1 u (-v) = h1 u v)
    (hf1_symm : ∀ u v, f1 (-u) v = -f1 u v ∧ f1 u (-v) = -f1 u v)
    (lam : PIdx → ℝ)
    (hH_cd : ContDiff ℝ 2 (fun q : (Fin 7 → ℝ) × ℝ => HlamS6 (pullback7 h1 f1) lam q.1 q.2)) :
    boxBdryDeg (Function.update (fun _ : Fin 7 => (-1 : ℝ)) 6 0)
      (Function.update (fun _ : Fin 7 => (1 : ℝ)) 6 1)
      (faceHomotopy (HlamS6 (pullback7 h1 f1) lam) 6 1) -
    boxBdryDeg (Function.update (fun _ : Fin 7 => (-1 : ℝ)) 6 0)
      (Function.update (fun _ : Fin 7 => (1 : ℝ)) 6 1)
      (faceHomotopy (HlamS6 (pullback7 h1 f1) lam) 6 (-1)) = 0 := by
  let H := HlamS6 (pullback7 h1 f1) lam
  have hG6 : ∀ z, faceHomotopy H 6 (-1) z = Dflip7.mulVec (faceHomotopy H 6 1 z) := by
    intro z
    simp only [faceHomotopy, H, HlamS6, F0Ref, E7, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_sum]
    rw [pullback7_t_flip (fun u v => (h0Ref_symm u v).2) (fun u v => (f0Ref_symm u v).2),
        pullback7_t_flip (fun u v => (hh1_symm u v).2) (fun u v => (hf1_symm u v).2)]
    congr 2
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    exact pullback7_t_flip (fun u v => (Eh_symm idx u v).2) (fun u v => (Ef_symm idx u v).2) z
  have hW6 : ∀ z k, WField (faceHomotopy H 6 (-1)) (VSph 6) z k =
      WField (faceHomotopy H 6 1) (VSph 6) z k := by
    intro z k
    have hfd : fderiv ℝ (faceHomotopy H 6 (-1)) z =
        (LinearMap.toContinuousLinearMap Dflip7.mulVecLin).comp
          (fderiv ℝ (faceHomotopy H 6 1) z) := by
      have hfun : faceHomotopy H 6 (-1) = fun y => Dflip7.mulVec (faceHomotopy H 6 1 y) :=
        funext hG6
      rw [hfun]
      exact ((LinearMap.toContinuousLinearMap Dflip7.mulVecLin).hasFDerivAt.comp z
        ((contDiff_faceHomotopy hH_cd 6 1).differentiable (by simp) z).hasFDerivAt).fderiv
    have hmat : (jacMat (faceHomotopy H 6 (-1)) z).updateCol k
          (VSph 6 (faceHomotopy H 6 (-1) z)) =
        Dflip7 * ((jacMat (faceHomotopy H 6 1) z).updateCol k
          (VSph 6 (faceHomotopy H 6 1 z))) := by
      ext r c
      by_cases hck : c = k
      · subst hck
        rw [Matrix.updateCol_self, hG6 z, VSph_Dflip7, Matrix.mul_apply]
        simp [Matrix.mulVec, dotProduct]
      · rw [Matrix.updateCol_ne hck, Matrix.mul_apply]
        simp only [jacMat, hfd, ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
          dotProduct, Matrix.updateCol_ne hck]
    unfold WField
    rw [hmat, Matrix.det_mul, Dflip7_det, one_mul]
  have hdeg_eq6 :
      boxBdryDeg (Function.update (fun _ : Fin 7 => (-1 : ℝ)) 6 0)
        (Function.update (fun _ : Fin 7 => (1 : ℝ)) 6 1) (faceHomotopy H 6 (-1)) =
      boxBdryDeg (Function.update (fun _ : Fin 7 => (-1 : ℝ)) 6 0)
        (Function.update (fun _ : Fin 7 => (1 : ℝ)) 6 1) (faceHomotopy H 6 1) := by
    simp only [boxBdryDeg, hW6]
  rw [hdeg_eq6, sub_self]

private lemma no_equivariant_S6_S1 :
    ¬ ∃ (h : (Fin 7 → ℝ) → (Fin 2 → ℝ) → ℝ) (f : (Fin 7 → ℝ) → (Fin 2 → ℝ) → (Fin 7 → ℝ)),
      ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => h p.1 p.2)
        { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 } ∧
      ContinuousOn (fun p : (Fin 7 → ℝ) × (Fin 2 → ℝ) => f p.1 p.2)
        { p | dotProduct p.1 p.1 = 1 ∧ dotProduct p.2 p.2 = 1 } ∧
      (∀ u v, dotProduct u u = 1 → dotProduct v v = 1 →
        h (-u) v = -h u v ∧ h u (-v) = h u v ∧
        f (-u) v = -f u v ∧ f u (-v) = -f u v ∧
        dotProduct u (f u v) = 0 ∧
        (h u v) ^ 2 + dotProduct (f u v) (f u v) = 1) := by
  rintro ⟨h, f, hh_cont, hf_cont, hsymm⟩
  obtain ⟨h1, f1, hh1_cd, hf1_cd, hh1_symm, hf1_symm, hf1_orth, h1f1_pos⟩ :=
    smooth_equivariant_S6_S1 hh_cont hf_cont hsymm
  let F1 : (Fin 7 → ℝ) → (Fin 7 → ℝ) := pullback7 h1 f1
  have hF1_cd : ContDiff ℝ ⊤ F1 := contDiff_pullback7 hh1_cd hf1_cd
  have hF1_ne : ∀ z : Fin 7 → ℝ, F1 z ≠ 0 := by
    intro z h0
    have hdot := pullback7_dot (h := h1) hf1_orth z
    change dotProduct (F1 z) (F1 z) = _ at hdot
    rw [h0, zero_dotProduct] at hdot
    have := h1f1_pos (psi6 fun j => z j.castSucc) (vS1 (z 6)) (psi6_dot _) (vS1_dot _)
    linarith
  have hdeg_F0 : boxBdryDeg (fun _ : Fin 7 => (-1 : ℝ)) (fun _ => (1 : ℝ)) F0Ref = -degConst 6 :=
    boxBdryDeg_F0Ref
  have hdeg_F1 : boxBdryDeg (fun _ : Fin 7 => (-1 : ℝ)) (fun _ => (1 : ℝ)) F1 = 0 := by
    obtain ⟨Z, hZmem, hZdeg⟩ := box_regular_zero_count (n := 6)
      (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ)) (fun _ => by norm_num)
      (hF1_cd.of_le le_top)
      (fun i y _ => ⟨hF1_ne _, hF1_ne _⟩)
      (fun x _ hFx => absurd hFx (hF1_ne x))
    have hZeq : Z = ∅ := by
      ext p; simp only [hZmem, Finset.notMem_empty, iff_false]
      rintro ⟨_, h0⟩; exact hF1_ne p h0
    rw [hZdeg, hZeq, Finset.sum_empty, zero_mul]
  have hKside_closed : IsClosed KsideS6 := by
    have h2 : { z : Fin 7 → ℝ | ∃ i : Fin 6, |z i.castSucc| = 1 } =
        ⋃ i : Fin 6, { z : Fin 7 → ℝ | |z i.castSucc| = 1 } := by ext z; simp
    exact isClosed_Icc.inter (h2 ▸ isClosed_iUnion_of_finite fun i : Fin 6 =>
      isClosed_eq (continuous_abs.comp (continuous_apply i.castSucc)) continuous_const)
  have hKside_comp : IsCompact KsideS6 :=
    isCompact_Icc.of_isClosed_subset hKside_closed (fun _ h => h.1)
  have hKside_ne : KsideS6.Nonempty :=
    ⟨Pi.single 0 1,
      ⟨fun k => by fin_cases k <;> simp <;> norm_num,
       fun k => by fin_cases k <;> simp <;> norm_num⟩,
      ⟨0, by simp⟩⟩
  have hF0_side_pos : ∀ z ∈ KsideS6, 0 < ‖F0Ref z‖ := fun z hz => by
    rw [norm_pos_iff]
    intro h0
    have hz0 := (F0Ref_zero_iff hz.1).mp h0
    obtain ⟨i, hi⟩ := hz.2
    rw [hz0] at hi; simp at hi
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hKside_comp.exists_isMinOn hKside_ne
    (continuous_norm.comp contDiff_F0Ref.continuous).continuousOn
  have hm0 : 0 < ‖F0Ref z0‖ := hF0_side_pos z0 hz0_mem
  obtain ⟨z1, hz1_mem, hz1_min⟩ := hKside_comp.exists_isMinOn hKside_ne
    (continuous_norm.comp hF1_cd.continuous).continuousOn
  have hm1 : 0 < ‖F1 z1‖ := norm_pos_iff.mpr (hF1_ne z1)
  let boundFun : (Fin 7 → ℝ) → ℝ := fun z =>
    ‖F1 z - F0Ref z‖ + ∑ idx : PIdx, ‖E7 idx z‖
  have hbound_cont : Continuous boundFun :=
    (continuous_norm.comp (hF1_cd.continuous.sub contDiff_F0Ref.continuous)).add
      (continuous_finsetSum _ fun idx _ => continuous_norm.comp (contDiff_E7 idx).continuous)
  obtain ⟨zM, _, hzM_max⟩ := hKside_comp.exists_isMaxOn hKside_ne hbound_cont.continuousOn
  let M : ℝ := max (boundFun zM) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let η : ℝ := min (1 / 4) (min ‖F0Ref z0‖ ‖F1 z1‖ / (2 * M))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (lt_min hm0 hm1) (by linarith))
  have hHlam_ends : ∀ (lam : PIdx → ℝ), lam ∈ Metric.closedBall 0 1 →
      ∀ z ∈ KsideS6, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s ≤ η ∨ 1 - η ≤ s) → HlamS6 F1 lam z s ≠ 0 := by
    intro lam hlam z hz s ⟨hs0, hs1⟩ hend h0
    have hlam_le : ∀ idx : PIdx, |lam idx| ≤ 1 := fun idx => by
      have h := Metric.mem_closedBall.mp hlam
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at h
      simpa [Real.norm_eq_abs] using h idx
    have hE_le : ‖∑ idx : PIdx, lam idx • E7 idx z‖ ≤ ∑ idx : PIdx, ‖E7 idx z‖ := by
      calc ‖∑ idx : PIdx, lam idx • E7 idx z‖
          ≤ ∑ idx : PIdx, ‖lam idx • E7 idx z‖ := norm_sum_le _ _
        _ ≤ ∑ idx : PIdx, ‖E7 idx z‖ := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hlam_le idx)
    have hBz : boundFun z ≤ M := (hzM_max hz).trans (le_max_left _ _)
    rcases hend with hs_lo | hs_hi
    · have hdiff : F0Ref z =
          -(s • (F1 z - F0Ref z) + (s * (1 - s)) • ∑ idx, lam idx • E7 idx z) := by
        have hrew : HlamS6 F1 lam z s = F0Ref z + (s • (F1 z - F0Ref z) +
            (s * (1 - s)) • ∑ idx, lam idx • E7 idx z) := by
          ext k; simp only [HlamS6, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew] at h0; exact eq_neg_of_add_eq_zero_left h0
      have hE_s : (s * (1 - s)) * ‖∑ idx, lam idx • E7 idx z‖ ≤ s * ∑ idx, ‖E7 idx z‖ :=
        (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hE_le hs0)
      have hnorm : ‖F0Ref z‖ ≤ η * M := by
        rw [hdiff, norm_neg]
        have h1 : ‖s • (F1 z - F0Ref z) + (s * (1 - s)) • ∑ idx, lam idx • E7 idx z‖ ≤
            s * ‖F1 z - F0Ref z‖ + (s * (1 - s)) * ‖∑ idx, lam idx • E7 idx z‖ := by
          calc _ ≤ ‖s • (F1 z - F0Ref z)‖ + ‖(s * (1 - s)) • ∑ idx, lam idx • E7 idx z‖ :=
                norm_add_le _ _
            _ = _ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg hs0, abs_of_nonneg (mul_nonneg hs0 (by linarith))]
        have h2 : s * boundFun z ≤ η * M :=
          mul_le_mul hs_lo hBz (by positivity) hη_pos.le
        dsimp only [boundFun] at h2
        linarith
      have hmin : ‖F0Ref z0‖ ≤ ‖F0Ref z‖ := hz0_min hz
      have hηM : η * M ≤ ‖F0Ref z0‖ / 2 := by
        have h1 : η ≤ ‖F0Ref z0‖ / (2 * M) :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith))
        have h2 := mul_le_mul_of_nonneg_right h1 hM_pos.le
        have hsimp : ‖F0Ref z0‖ / (2 * M) * M = ‖F0Ref z0‖ / 2 := by field_simp [hM_pos.ne']
        linarith
      linarith
    · have hdiff : F1 z =
          -((1 - s) • (F0Ref z - F1 z) + (s * (1 - s)) • ∑ idx, lam idx • E7 idx z) := by
        have hrew : HlamS6 F1 lam z s = F1 z + ((1 - s) • (F0Ref z - F1 z) +
            (s * (1 - s)) • ∑ idx, lam idx • E7 idx z) := by
          ext k; simp only [HlamS6, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew] at h0; exact eq_neg_of_add_eq_zero_left h0
      have hE_s : (s * (1 - s)) * ‖∑ idx, lam idx • E7 idx z‖ ≤ (1 - s) * ∑ idx, ‖E7 idx z‖ :=
        (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hE_le (by linarith))
      have hnorm : ‖F1 z‖ ≤ η * M := by
        rw [hdiff, norm_neg]
        have h1 : ‖(1 - s) • (F0Ref z - F1 z) + (s * (1 - s)) • ∑ idx, lam idx • E7 idx z‖ ≤
            (1 - s) * ‖F1 z - F0Ref z‖ + (s * (1 - s)) * ‖∑ idx, lam idx • E7 idx z‖ := by
          calc _ ≤ ‖(1 - s) • (F0Ref z - F1 z)‖ + ‖(s * (1 - s)) • ∑ idx, lam idx • E7 idx z‖ :=
                norm_add_le _ _
            _ = _ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev,
                  abs_of_nonneg (by linarith), abs_of_nonneg (mul_nonneg hs0 (by linarith))]
        have h2 : (1 - s) * boundFun z ≤ η * M :=
          mul_le_mul (by linarith) hBz (by positivity) hη_pos.le
        dsimp only [boundFun] at h2
        linarith
      have hmin : ‖F1 z1‖ ≤ ‖F1 z‖ := hz1_min hz
      have hηM : η * M ≤ ‖F1 z1‖ / 2 := by
        have h1 : η ≤ ‖F1 z1‖ / (2 * M) :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith))
        have h2 := mul_le_mul_of_nonneg_right h1 hM_pos.le
        have hsimp : ‖F1 z1‖ / (2 * M) * M = ‖F1 z1‖ / 2 := by field_simp [hM_pos.ne']
        linarith
      linarith
  have hall_null : volume (⋃ i : Fin 6, BadFaceS6 F1 i) = 0 :=
    MeasureTheory.measure_iUnion_null fun i => s6s1_face_bad_null hF1_cd hη_pos hHlam_ends i
  have hball_pos : 0 < volume (Metric.ball (0 : PIdx → ℝ) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr one_pos)
  have hex_good : (Metric.ball (0 : PIdx → ℝ) 1 \ ⋃ i : Fin 6, BadFaceS6 F1 i).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have := MeasureTheory.measure_mono (μ := (volume : Measure (PIdx → ℝ))) hemp
    rw [hall_null] at this
    exact (ne_of_gt hball_pos) (le_antisymm this bot_le)
  obtain ⟨lam, hlam_ball, hlam_good⟩ := hex_good
  have hlam_cball : lam ∈ Metric.closedBall 0 1 := Metric.ball_subset_closedBall hlam_ball
  let H : (Fin 7 → ℝ) → ℝ → (Fin 7 → ℝ) := HlamS6 F1 lam
  have hH_cd : ContDiff ℝ 2 (fun q : (Fin 7 → ℝ) × ℝ => H q.1 q.2) := by
    have h1 : ContDiff ℝ ⊤ (fun q : (Fin 7 → ℝ) × ℝ => (1 - q.2) • F0Ref q.1) :=
      (contDiff_const.sub contDiff_snd).smul (contDiff_F0Ref.comp contDiff_fst)
    have h2 : ContDiff ℝ ⊤ (fun q : (Fin 7 → ℝ) × ℝ => q.2 • F1 q.1) :=
      contDiff_snd.smul (hF1_cd.comp contDiff_fst)
    have h3 : ContDiff ℝ ⊤ (fun q : (Fin 7 → ℝ) × ℝ =>
        (q.2 * (1 - q.2)) • ∑ idx : PIdx, lam idx • E7 idx q.1) :=
      (contDiff_snd.mul (contDiff_const.sub contDiff_snd)).smul
        (ContDiff.sum fun idx _ => ((contDiff_E7 idx).comp contDiff_fst).const_smul (lam idx))
    exact ((h1.add h2).add h3).of_le le_top
  have hhom := boxBdryDeg_homotopy (fun _ : Fin 7 => (-1 : ℝ)) (fun _ => (1 : ℝ))
    (hH_cd.differentiable (by simp))
  have hH1 : (fun x => H x 1) = F1 := by funext x; simp [H, HlamS6]
  have hH0 : (fun x => H x 0) = F0Ref := by funext x; simp [H, HlamS6]
  rw [hH1, hH0, hdeg_F1, hdeg_F0, zero_sub, neg_neg, Fin.sum_univ_castSucc] at hhom
  have hi6_zero := s6s1_face6_zero hh1_symm hf1_symm lam hH_cd
  have hlast6 : Fin.last 6 = (6 : Fin 7) := rfl
  rw [hlast6, hi6_zero, add_zero] at hhom
  have hi_even : ∀ i : Fin 6, ∃ k : ℤ,
      boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc 1) -
      boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc (-1)) =
        (2 * (k : ℝ)) * degConst 6 := fun i =>
    s6s1_face_deg_even hh1_symm hf1_symm hf1_orth hlam_cball hH_cd i
      (fun hm => hlam_good (Set.mem_iUnion.mpr ⟨i, hm⟩))
  choose kFace hkFace using hi_even
  have hsum_even : ∑ i : Fin 6,
      (boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc 1) -
       boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc (-1))) =
      (2 * ((∑ i : Fin 6, kFace i : ℤ) : ℝ)) * degConst 6 := by
    have h1 : ∑ i : Fin 6,
        (boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc 1) -
         boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc (-1))) =
        ∑ i : Fin 6, (2 * (kFace i : ℝ)) * degConst 6 :=
      Finset.sum_congr rfl fun i _ => hkFace i
    rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast; rfl
  change degConst 6 = ∑ i : Fin 6,
      (boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc 1) -
       boxBdryDeg (boxAS6 i) (boxBS6 i) (faceHomotopy H i.castSucc (-1))) at hhom
  rw [hsum_even] at hhom
  have h1 : (1 : ℝ) * degConst 6 = (2 * ((∑ i : Fin 6, kFace i : ℤ) : ℝ)) * degConst 6 := by
    linarith
  have h2 : (1 : ℝ) = 2 * ((∑ i : Fin 6, kFace i : ℤ) : ℝ) :=
    mul_right_cancel₀ (degConst_pos 6).ne' h1
  have h3 : (1 : ℤ) = 2 * ∑ i : Fin 6, kFace i := by exact_mod_cast h2
  omega

private theorem not_Q1 : ¬ Q1 := by
  intro hQ1
  obtain ⟨_, s, _, hs, _⟩ := hQ1 9 blocks9 (by norm_num) blocks9_is_sts
  rcases section_to_cases hs with hpos | hneg
  · exact no_even_tangent_S7 hpos
  · exact no_equivariant_S6_S1 hneg

end OMA.P_mo_275979

theorem OMA.solution : type_of% @OMA.S_mo_275979.main :=
  ⟨OMA.P_mo_275979.not_Q1, OMA.P_mo_275979.not_Q2⟩
