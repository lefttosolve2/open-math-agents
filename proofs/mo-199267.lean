import OMAStatements.S_mo_199267
import Mathlib

namespace OMA.MO199267
open OMA.S_mo_199267 Matrix

variable {n : ℕ}

theorem lap_herm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    (lap G d).IsHermitian := by
  unfold lap
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  simp only [Matrix.conjTranspose, SimpleGraph.transpose_adjMatrix]
  congr 1

theorem row_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (i : Fin n) : ∑ j, G.adjMatrix ℝ i j = d := by
  have h := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hreg (v := i)
  simpa [Matrix.mulVec, dotProduct] using h

theorem col_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (hreg : G.IsRegularOfDegree d) (j : Fin n) : ∑ i, G.adjMatrix ℝ i j = d := by
  rw [← row_sum G d hreg j]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j
  · simp [h, h.symm]
  · have h' : ¬ G.Adj j i := fun h'' => h h''.symm
    simp [h, h']

theorem quad_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (x : Fin n → ℝ) :
    x ⬝ᵥ (lap G d *ᵥ x) = ∑ i, x i ^ 2 - (d : ℝ)⁻¹ * ∑ i, ∑ j, x i * G.adjMatrix ℝ i j * x j := by
  simp only [lap, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  congr 1
  · simp [dotProduct, sq]
  · congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring

theorem quad_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (lap G d *ᵥ x) := by
  rw [quad_eq]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∑ i, ∑ j, x i * G.adjMatrix ℝ i j * x j ≤ d * ∑ i, x i ^ 2 := by
    have h1 : ∀ i j, x i * G.adjMatrix ℝ i j * x j ≤
        G.adjMatrix ℝ i j * x i ^ 2 / 2 + G.adjMatrix ℝ i j * x j ^ 2 / 2 := by
      intro i j
      have hA : 0 ≤ G.adjMatrix ℝ i j := by
        simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      nlinarith [mul_nonneg hA (sq_nonneg (x i - x j))]
    calc ∑ i, ∑ j, x i * G.adjMatrix ℝ i j * x j
        ≤ ∑ i, ∑ j, (G.adjMatrix ℝ i j * x i ^ 2 / 2 + G.adjMatrix ℝ i j * x j ^ 2 / 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h1 i j))
      _ = (∑ i, x i ^ 2 * (∑ j, G.adjMatrix ℝ i j)) / 2 +
          (∑ j, x j ^ 2 * (∑ i, G.adjMatrix ℝ i j)) / 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
          congr 1
          · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)); ring
      _ = d * ∑ i, x i ^ 2 := by
          simp only [row_sum G d hreg, col_sum G d hreg]
          rw [Finset.mul_sum]
          have : ∑ i, x i ^ 2 * (d : ℝ) = ∑ i, (d : ℝ) * x i ^ 2 :=
            Finset.sum_congr rfl (fun i _ => mul_comm _ _)
          linarith
  have : (d : ℝ)⁻¹ * ∑ i, ∑ j, x i * G.adjMatrix ℝ i j * x j ≤ ∑ i, x i ^ 2 := by
    rw [inv_mul_le_iff₀ hdpos]; exact key
  linarith

/-- orthonormal eigenvectors as plain functions -/
noncomputable def u (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (i : Fin n) :
    Fin n → ℝ :=
  WithLp.ofLp ((lap_herm G d).eigenvectorBasis i)

theorem u_orth (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (i j : Fin n) :
    u G d i ⬝ᵥ u G d j = if i = j then 1 else 0 := by
  have h := (lap_herm G d).eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  have := h j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simp only [star_trivial] at this
  simp only [u]
  rw [this]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem u_comp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (x : Fin n → ℝ) :
    x = ∑ i, (u G d i ⬝ᵥ x) • u G d i := by
  have h := (lap_herm G d).eigenvectorBasis.sum_repr' (WithLp.toLp 2 x)
  have h2 := congrArg WithLp.ofLp h
  rw [WithLp.ofLp_sum] at h2
  simp only [WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] at h2
  calc x = ∑ i, (x ⬝ᵥ u G d i) • u G d i := h2.symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by rw [dotProduct_comm])

theorem u_eig (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (i : Fin n) :
    lap G d *ᵥ u G d i = (lap_herm G d).eigenvalues i • u G d i :=
  (lap_herm G d).mulVec_eigenvectorBasis i

theorem dot_expand (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (a b : Fin n → ℝ) :
    (∑ i, a i • u G d i) ⬝ᵥ (∑ j, b j • u G d j) = ∑ i, a i * b i := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, u_orth,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

theorem lap_expand (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (a : Fin n → ℝ) :
    lap G d *ᵥ (∑ i, a i • u G d i) = ∑ i, ((lap_herm G d).eigenvalues i * a i) • u G d i := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_smul, u_eig, smul_smul, mul_comm]

theorem u_mem (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) (lam : ℝ) (i : Fin n)
    (hi : (lap_herm G d).eigenvalues i < lam) : u G d i ∈ W G d lam := by
  unfold W
  refine Submodule.mem_iSup_of_mem ((lap_herm G d).eigenvalues i) ?_
  refine Submodule.mem_iSup_of_mem hi ?_
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, u_eig]

/-- the cut formula -/
theorem cut_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    (cut G S : ℝ) = ∑ i, ∑ j, (if i ∈ S then (1 : ℝ) else 0) * G.adjMatrix ℝ i j *
      (1 - if j ∈ S then 1 else 0) := by
  unfold cut
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S), ∑ j, (if i ∈ S then (1 : ℝ) else 0) *
      G.adjMatrix ℝ i j * (1 - if j ∈ S then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    simp only [Finset.mem_filter] at hi
    simp [hi.2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ∈ S), (if i ∈ S then (1 : ℝ) else 0) *
      G.adjMatrix ℝ i j * (1 - if j ∈ S then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    simp only [Finset.mem_filter] at hj
    simp [hj.2]
  rw [h1, zero_add]
  have hc : Finset.univ.filter (fun j => j ∉ S) = Sᶜ := by
    ext j; simp
  rw [hc]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_compl] at hj
  simp [hi, hj, SimpleGraph.adjMatrix_apply]

end OMA.MO199267

open OMA.S_mo_199267 OMA.MO199267 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_199267.main := by
  intro n G _ d hd hreg lam C δ hlam0 _hlam1 hW S hS hSδ
  obtain ⟨ev, hev⟩ : ∃ ev : Fin n → ℝ, ev = (lap_herm G d).eigenvalues := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin n → ℝ, f = fun i => if i ∈ S then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, c = fun i => u G d i ⬝ᵥ f := ⟨_, rfl⟩
  obtain ⟨lc, hlc⟩ : ∃ lc : Fin n → ℝ, lc = fun i => if ev i < lam then c i else 0 := ⟨_, rfl⟩
  obtain ⟨hc', hhc⟩ : ∃ hc' : Fin n → ℝ, hc' = fun i => if ev i < lam then 0 else c i :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin n → ℝ, g = ∑ i, lc i • u G d i := ⟨_, rfl⟩
  have hfexp : f = ∑ i, c i • u G d i := by rw [hc]; exact u_comp G d f
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (S.card : ℝ) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; exact_mod_cast hS.card_pos
  have hsn_le : s ≤ n := by
    rw [hs]; exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hspos hsn_le
  -- quadratic form in the eigenbasis
  have hQf : f ⬝ᵥ (lap G d *ᵥ f) = ∑ i, ev i * c i ^ 2 := by
    conv_lhs => rw [hfexp]
    rw [lap_expand, dot_expand, ← hev]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hQg : 0 ≤ ∑ i, ev i * lc i ^ 2 := by
    have := quad_nonneg G d hd hreg g
    rw [hg, lap_expand, dot_expand, ← hev] at this
    calc (0 : ℝ) ≤ _ := this
      _ = _ := Finset.sum_congr rfl (fun i _ => by ring)
  have hff : f ⬝ᵥ f = s := by
    rw [hs, hf]; simp [dotProduct]
  have hff2 : f ⬝ᵥ f = ∑ i, c i ^ 2 := by
    conv_lhs => rw [hfexp]
    rw [dot_expand]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hgg : g ⬝ᵥ g = ∑ i, lc i ^ 2 := by
    rw [hg, dot_expand]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hfg : f ⬝ᵥ g = ∑ i, lc i ^ 2 := by
    rw [hfexp, hg, dot_expand]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hlc]; simp only; split_ifs <;> ring
  have hpt1 : ∀ i, c i ^ 2 = lc i ^ 2 + hc' i ^ 2 := by
    intro i; rw [hlc, hhc]; simp only; split_ifs <;> ring
  have hpt2 : ∀ i, ev i * lc i ^ 2 + lam * hc' i ^ 2 ≤ ev i * c i ^ 2 := by
    intro i; rw [hlc, hhc]; simp only
    split_ifs with h
    · simp
    · push_neg at h
      nlinarith [sq_nonneg (c i)]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = g ⬝ᵥ g := ⟨_, rfl⟩
  have hQ : lam * (s - a) ≤ f ⬝ᵥ (lap G d *ᵥ f) := by
    rw [hQf]
    have e1 : s - a = ∑ i, hc' i ^ 2 := by
      rw [← hff, hff2, ha, hgg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by rw [hpt1 i]; ring)
    rw [e1, Finset.mul_sum]
    calc ∑ i, lam * hc' i ^ 2 ≤ ∑ i, (ev i * lc i ^ 2 + lam * hc' i ^ 2) := by
          rw [Finset.sum_add_distrib]; linarith
      _ ≤ ∑ i, ev i * c i ^ 2 := Finset.sum_le_sum (fun i _ => hpt2 i)
  -- Hölder-type step
  have hfg' : f ⬝ᵥ g = ∑ i ∈ S, g i := by
    rw [hf]; simp only [dotProduct, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have ha_eq : a = ∑ i ∈ S, g i := by rw [ha, hgg, ← hfg, hfg']
  have hg2 : ∑ i, g i ^ 2 = a := by
    rw [ha]; simp [dotProduct, sq]
  have ha0 : 0 ≤ a := by rw [← hg2]; positivity
  have gmem : g ∈ W G d lam := by
    rw [hg]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases h : ev i < lam
    · exact Submodule.smul_mem _ _ (u_mem G d lam i (hev ▸ h))
    · have : lc i = 0 := by rw [hlc]; simp [h]
      rw [this, zero_smul]; exact Submodule.zero_mem _
  have hW' := hW g gmem
  rw [hg2] at hW'
  have cs1 := sq_sum_le_card_mul_sum_sq (s := S) (f := g)
  have cs2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => g i ^ 2)
  have h4 : a ^ 4 ≤ s ^ 3 * ∑ i, g i ^ 4 := by
    have e1 : a ^ 2 ≤ s * ∑ i ∈ S, g i ^ 2 := by rw [ha_eq, hs]; exact cs1
    have e2 : (∑ i ∈ S, g i ^ 2) ^ 2 ≤ s * ∑ i ∈ S, g i ^ 4 := by
      rw [hs]
      calc (∑ i ∈ S, g i ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (g i ^ 2) ^ 2 := cs2
        _ = _ := by congr 1; exact Finset.sum_congr rfl (fun i _ => by ring)
    have hsub : ∑ i ∈ S, g i ^ 4 ≤ ∑ i, g i ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ ≤ (s * ∑ i ∈ S, g i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg a) e1 2
      _ = s ^ 2 * (∑ i ∈ S, g i ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 * (s * ∑ i ∈ S, g i ^ 4) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ ≤ s ^ 2 * (s * ∑ i, g i ^ 4) := by gcongr
      _ = s ^ 3 * ∑ i, g i ^ 4 := by ring
  have hW2 : ∑ i, g i ^ 4 ≤ C * a ^ 2 / n := by
    have := mul_le_mul_of_nonneg_right hW' hnpos.le
    calc ∑ i, g i ^ 4 = (∑ i, g i ^ 4) / n * n := by field_simp
      _ ≤ C * (a / n) ^ 2 * n := this
      _ = C * a ^ 2 / n := by field_simp
  have hsn : s / n ≤ δ := by rw [div_le_iff₀ hnpos]; rw [hs]; exact hSδ
  have hδ : 0 ≤ δ := by
    by_contra hneg
    have : δ * n < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hnpos
    rw [← hs] at hSδ
    linarith
  have hakey : a ≤ s * Real.sqrt (C * δ) := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have ha2 : 0 < a ^ 2 := by positivity
      have h5' : a ^ 2 * a ^ 2 ≤ (s ^ 3 * C / n) * a ^ 2 := by
        have := h4.trans (mul_le_mul_of_nonneg_left hW2 (by positivity))
        calc a ^ 2 * a ^ 2 = a ^ 4 := by ring
          _ ≤ s ^ 3 * (C * a ^ 2 / n) := this
          _ = _ := by ring
      have h5 : a ^ 2 ≤ s ^ 3 * C / n := le_of_mul_le_mul_right h5' ha2
      have hC : 0 ≤ C := by
        by_contra hneg
        push_neg at hneg
        have : s ^ 3 * C / n < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) hnpos
        linarith
      have h6 : a ^ 2 ≤ s ^ 2 * (C * δ) := by
        calc a ^ 2 ≤ s ^ 3 * C / n := h5
          _ = s ^ 2 * C * (s / n) := by field_simp
          _ ≤ s ^ 2 * C * δ := mul_le_mul_of_nonneg_left hsn (by positivity)
          _ = _ := by ring
      calc a ≤ Real.sqrt (s ^ 2 * (C * δ)) := (Real.le_sqrt ha0 (mul_nonneg (sq_nonneg s) (mul_nonneg hC hδ))).mpr h6
        _ = s * Real.sqrt (C * δ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hspos.le]
  -- the quadratic form of the indicator is the cut over d
  have hQcut : f ⬝ᵥ (lap G d *ᵥ f) = (cut G S : ℝ) / d := by
    have hcut : (cut G S : ℝ) = ∑ i, ∑ j, f i * G.adjMatrix ℝ i j * (1 - f j) := by
      rw [cut_eq, hf]
    rw [quad_eq, hcut]
    have hrow : ∑ i, ∑ j, f i * G.adjMatrix ℝ i j * (1 - f j) =
        ∑ i, f i * d - ∑ i, ∑ j, f i * G.adjMatrix ℝ i j * f j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← row_sum G d hreg i, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hsq : ∑ i, f i ^ 2 = ∑ i, f i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hf]; simp only; split_ifs <;> norm_num
    rw [hrow, hsq, ← Finset.sum_mul]
    field_simp
  have hB : s * (lam * (1 - Real.sqrt (C * δ))) ≤ (cut G S : ℝ) / d := by
    rw [← hQcut]
    calc s * (lam * (1 - Real.sqrt (C * δ))) = lam * (s - s * Real.sqrt (C * δ)) := by ring
      _ ≤ lam * (s - a) := mul_le_mul_of_nonneg_left (by linarith) hlam0
      _ ≤ _ := hQ
  unfold φ
  have hcut0 : (0 : ℝ) ≤ cut G S := Nat.cast_nonneg _
  have hcutB : d * (s * (lam * (1 - Real.sqrt (C * δ)))) ≤ (cut G S : ℝ) := by
    rw [le_div_iff₀ hdpos] at hB; linarith
  rw [← hs]
  rcases le_or_gt (lam * (1 - Real.sqrt (C * δ))) 0 with hB0 | hB0
  · calc lam * (1 - Real.sqrt (C * δ)) ≤ 0 := hB0
      _ ≤ _ := div_nonneg hcut0 (mul_nonneg hdpos.le (le_min hspos.le (by linarith)))
  · have hcutpos : 0 < (cut G S : ℝ) := lt_of_lt_of_le (by positivity) hcutB
    have hm_pos : 0 < min s ((n : ℝ) - s) := by
      apply lt_min hspos
      by_contra hcon
      push_neg at hcon
      have hcard : S.card = n := by
        have : (S.card : ℝ) = n := by rw [← hs]; linarith
        exact_mod_cast this
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcard])
      have : cut G S = 0 := by simp [cut, hSu]
      rw [this] at hcutpos; simp at hcutpos
    rw [le_div_iff₀ (by positivity)]
    calc lam * (1 - Real.sqrt (C * δ)) * (d * min s ((n : ℝ) - s))
        ≤ lam * (1 - Real.sqrt (C * δ)) * (d * s) := by
          gcongr; exact min_le_left _ _
      _ ≤ _ := by linarith
