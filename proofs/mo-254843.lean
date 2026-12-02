import OMAStatements.S_mo_254843
import Mathlib

namespace SB
open MeasureTheory OMA.S_mo_254843

-- Mathlib lemmas this step needs: Metric.infDist, Submodule.orthogonal, OrthonormalBasis,
-- LinearIsometryEquiv.measurePreserving, MeasureTheory.measurePreserving_piFinSuccAbove,
-- lintegral_le / setLIntegral, InnerProductSpace.volume_ball, Real.continuous_rpow_const.

/-- Slab upper bound: points of the unit ball within `δ` of a subspace of dimension `≤ k`. -/
lemma slab_upper (m k : ℕ) (hk : k < m) : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Submodule ℝ (E m)), Module.finrank ℝ V ≤ k → ∀ δ : ℝ, 0 < δ →
      volume {x : E m | ‖x‖ ≤ 1 ∧ Metric.infDist x (V : Set (E m)) < δ}
        ≤ ENNReal.ofReal (C * δ ^ (m - k)) := by
  classical
  refine ⟨2 ^ m, by positivity, ?_⟩
  intro V hV δ hδ
  set k' := Module.finrank ℝ V with hk'
  have hk'm : k' ≤ m := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le V
  let std := stdOrthonormalBasis ℝ V
  let w : Fin k' → E m := fun i => (std i : E m)
  have hw : Orthonormal ℝ w := (V.subtypeₗᵢ.orthonormal_comp_iff).2 std.orthonormal
  let v : Fin k' ⊕ Fin (m-k') → E m := Sum.elim w 0
  let s : Set (Fin k' ⊕ Fin (m-k')) := Set.range Sum.inl
  have hs : Orthonormal ℝ (s.restrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, j, rfl⟩
      exact hw.1 j
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
      have : i ≠ j := fun h => hne (by subst h; rfl)
      exact hw.2 this
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := E m) (ι := Fin k' ⊕ Fin (m-k'))
    (by simp only [finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin]; omega) hs
  have hbV : ∀ j : Fin k', b (Sum.inl j) = w j := fun j => hb (Sum.inl j) ⟨j, rfl⟩
  have horth : ∀ j : Fin (m-k'), ∀ y ∈ V, @inner ℝ _ _ (b (Sum.inr j)) y = 0 := by
    intro j y hy
    have h := std.sum_repr ⟨y, hy⟩
    have h2 : ((⟨y, hy⟩ : V) : E m) = ∑ l, (std.repr ⟨y, hy⟩ l) • (std l : E m) := by
      nth_rewrite 1 [← h]
      first | (rw [Submodule.coe_sum]; rfl) | simp | (push_cast; rfl)
    have h3 : y = ∑ l, (std.repr ⟨y, hy⟩ l) • (std l : E m) := h2
    rw [h3, inner_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [inner_smul_right, show (std l : E m) = b (Sum.inl l) from (hbV l).symm]
    have := b.orthonormal.2
      (show (Sum.inr j : Fin k' ⊕ Fin (m-k')) ≠ Sum.inl l from Sum.inr_ne_inl)
    rw [this, mul_zero]
  set t : ℝ := min δ 1 with ht
  have ht0 : 0 ≤ t := le_min hδ.le zero_le_one
  let I : Fin k' ⊕ Fin (m-k') → Set ℝ :=
    Sum.elim (fun _ => Set.Icc (-1) 1) (fun _ => Set.Icc (-t) t)
  have hpi : MeasurableSet (Set.univ.pi I) :=
    MeasurableSet.univ_pi fun i => by cases i <;> exact measurableSet_Icc
  obtain ⟨f, hf, hf2⟩ : ∃ f : EuclideanSpace ℝ (Fin k' ⊕ Fin (m-k')) ≃ᵐ (Fin k' ⊕ Fin (m-k') → ℝ),
      MeasureTheory.MeasurePreserving f volume volume ∧ ∀ y i, f y i = y i :=
    by
      first
      | exact ⟨_, PiLp.volume_preserving_ofLp (Fin k' ⊕ Fin (m-k')), fun _ _ => rfl⟩
      | exact ⟨(MeasurableEquiv.toLp 2 (Fin k' ⊕ Fin (m-k') → ℝ)).symm, PiLp.volume_preserving_ofLp _, fun _ _ => rfl⟩
      | exact ⟨_, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k' ⊕ Fin (m-k'))), fun _ _ => rfl⟩
  let B : Set (EuclideanSpace ℝ (Fin k' ⊕ Fin (m-k'))) := f ⁻¹' (Set.univ.pi I)
  have hBm : MeasurableSet B := f.measurable hpi
  have hsub : {x : E m | ‖x‖ ≤ 1 ∧ Metric.infDist x (V : Set (E m)) < δ} ⊆ b.repr ⁻¹' B := by
    rintro x ⟨hx1, hx2⟩
    have hco : ∀ i, |@inner ℝ _ _ (b i) x| ≤ 1 := fun i =>
      (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hx1)
    simp only [B, Set.mem_preimage, Set.mem_univ_pi]
    intro i
    rw [hf2, b.repr_apply_apply]
    rcases i with i | j
    · exact abs_le.1 (hco _)
    · obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff ⟨0, Submodule.zero_mem _⟩).1 hx2
      have h1 : @inner ℝ _ _ (b (Sum.inr j)) x = @inner ℝ _ _ (b (Sum.inr j)) (x - y) := by
        rw [inner_sub_right, horth j y hy, sub_zero]
      have h2 : |@inner ℝ _ _ (b (Sum.inr j)) x| < δ := by
        rw [h1]
        refine lt_of_le_of_lt (abs_real_inner_le_norm _ _) ?_
        rw [b.orthonormal.1, one_mul, ← dist_eq_norm]
        exact hd
      exact abs_le.1 (le_min h2.le (hco _))
  have hBvol : volume B ≤ ENNReal.ofReal (2 ^ m * δ ^ (m - k)) := by
    rw [hf.measure_preimage hpi.nullMeasurableSet, volume_pi_pi, Fintype.prod_sum_type]
    simp only [I, Sum.elim_inl, Sum.elim_inr, Real.volume_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : (1:ℝ) - -1 = 2 := by norm_num
    have e2 : t - -t = 2 * t := by ring
    rw [e1, e2, mul_pow, ← mul_assoc, ← pow_add, show k' + (m - k') = m by omega]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc t ^ (m - k') ≤ t ^ (m - k) := pow_le_pow_of_le_one ht0 (min_le_right _ _) (by omega)
      _ ≤ δ ^ (m - k) := pow_le_pow_left₀ ht0 (min_le_left _ _) _
  calc volume {x : E m | ‖x‖ ≤ 1 ∧ Metric.infDist x (V : Set (E m)) < δ}
      ≤ volume (b.repr ⁻¹' B) := measure_mono hsub
    _ = volume B := b.repr.measurePreserving.measure_preimage hBm.nullMeasurableSet
    _ ≤ _ := hBvol

/-- Slab lower bound: points of the `ρ`-ball within `δ` of a subspace of dimension `≥ k`. -/
lemma slab_lower (m k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hk : k ≤ m) : ∃ c : ℝ, 0 < c ∧
    ∀ (V : Submodule ℝ (E m)), k ≤ Module.finrank ℝ V → ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      ENNReal.ofReal (c * δ ^ (m - k))
        ≤ volume {x : E m | ‖x‖ ≤ ρ ∧ Metric.infDist x (V : Set (E m)) < δ} := by
  classical
  refine ⟨(2*ρ/(m+1))^k * (2/(m+1))^(m-k), by positivity, ?_⟩
  intro V hV δ hδ hδρ
  let std := stdOrthonormalBasis ℝ V
  let w : Fin k → E m := fun i => (std (Fin.castLE hV i) : E m)
  have hw : Orthonormal ℝ w :=
    (V.subtypeₗᵢ.orthonormal_comp_iff).2 (std.orthonormal.comp _ (Fin.castLE_injective hV))
  let v : Fin k ⊕ Fin (m-k) → E m := Sum.elim w 0
  let s : Set (Fin k ⊕ Fin (m-k)) := Set.range Sum.inl
  have hs : Orthonormal ℝ (s.restrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, j, rfl⟩
      exact hw.1 j
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
      have : i ≠ j := fun h => hne (by subst h; rfl)
      exact hw.2 this
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := E m) (ι := Fin k ⊕ Fin (m-k))
    (by simp only [finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin]; omega) hs
  have hbV : ∀ j : Fin k, b (Sum.inl j) ∈ V := fun j => by
    have := hb (Sum.inl j) ⟨j, rfl⟩
    rw [this]
    exact (std (Fin.castLE hV j)).2
  have hcard : (Finset.univ : Finset (Fin k ⊕ Fin (m-k))).card = m := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  let a : ℝ := ρ / (m+1)
  let t : ℝ := δ / (m+1)
  have hta : t ≤ a := div_le_div_of_nonneg_right hδρ hm.le
  let I : Fin k ⊕ Fin (m-k) → Set ℝ := Sum.elim (fun _ => Set.Ioo (-a) a) (fun _ => Set.Ioo (-t) t)
  have hpi : MeasurableSet (Set.univ.pi I) :=
    MeasurableSet.univ_pi fun i => by cases i <;> exact measurableSet_Ioo
  obtain ⟨f, hf, hf2⟩ : ∃ f : EuclideanSpace ℝ (Fin k ⊕ Fin (m-k)) ≃ᵐ (Fin k ⊕ Fin (m-k) → ℝ),
      MeasureTheory.MeasurePreserving f volume volume ∧ ∀ y i, f y i = y i :=
    by
      first
      | exact ⟨_, PiLp.volume_preserving_ofLp (Fin k ⊕ Fin (m-k)), fun _ _ => rfl⟩
      | exact ⟨(MeasurableEquiv.toLp 2 (Fin k ⊕ Fin (m-k) → ℝ)).symm, PiLp.volume_preserving_ofLp _, fun _ _ => rfl⟩
      | exact ⟨_, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k ⊕ Fin (m-k))), fun _ _ => rfl⟩
      | exact?
  let B : Set (EuclideanSpace ℝ (Fin k ⊕ Fin (m-k))) := f ⁻¹' (Set.univ.pi I)
  have hBm : MeasurableSet B := f.measurable hpi
  have hBvol : volume B = ENNReal.ofReal (2*a)^k * ENNReal.ofReal (2*t)^(m-k) := by
    rw [hf.measure_preimage hpi.nullMeasurableSet, volume_pi_pi, Fintype.prod_sum_type]
    simp [I, Real.volume_Ioo, two_mul]
  have hnorm : ∀ (x : E m) (S : Finset (Fin k ⊕ Fin (m-k))) (M : ℝ),
      (∀ i ∈ S, |@inner ℝ _ _ (b i) x| ≤ M) →
      ‖∑ i ∈ S, (@inner ℝ _ _ (b i) x) • b i‖ ≤ S.card * M := by
    intro x S M h
    calc ‖∑ i ∈ S, (@inner ℝ _ _ (b i) x) • b i‖
        ≤ ∑ i ∈ S, ‖(@inner ℝ _ _ (b i) x) • b i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, M := Finset.sum_le_sum fun i hi => by
          rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]; exact h i hi
      _ = S.card * M := by simp
  have hsub : b.repr ⁻¹' B ⊆ {x : E m | ‖x‖ ≤ ρ ∧ Metric.infDist x (V : Set (E m)) < δ} := by
    intro x hx
    have hx2 : ∀ i, @inner ℝ _ _ (b i) x ∈ I i := by
      intro i
      have := hx
      simp only [B, Set.mem_preimage, Set.mem_univ_pi] at this
      have h := this i
      rw [hf2] at h
      first
      | exact h
      | (rw [b.repr_apply_apply] at h; exact h)
    have hxa : ∀ i, |@inner ℝ _ _ (b i) x| ≤ a := by
      intro i
      have h := hx2 i
      rcases i with i | i
      · exact abs_le.2 ⟨h.1.le, h.2.le⟩
      · exact (abs_le.2 ⟨h.1.le, h.2.le⟩).trans hta
    have hxt : ∀ j : Fin (m-k), |@inner ℝ _ _ (b (Sum.inr j)) x| ≤ t := by
      intro j
      have h := hx2 (Sum.inr j)
      exact abs_le.2 ⟨h.1.le, h.2.le⟩
    have hsum0 := b.sum_repr' x
    have hsum := hsum0
    rw [Fintype.sum_sum_type] at hsum
    constructor
    · have h1 := hnorm x Finset.univ a (fun i _ => hxa i)
      rw [hsum0, hcard] at h1
      refine h1.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hm]
      nlinarith
    · let v0 : E m := ∑ j : Fin k, (@inner ℝ _ _ (b (Sum.inl j)) x) • b (Sum.inl j)
      have hv0 : v0 ∈ V := Submodule.sum_mem _ fun j _ => V.smul_mem _ (hbV j)
      have hxv : x - v0 = ∑ j : Fin (m-k), (@inner ℝ _ _ (b (Sum.inr j)) x) • b (Sum.inr j) := by
        rw [sub_eq_iff_eq_add']; exact hsum.symm
      have hR : ‖x - v0‖ ≤ ((m-k : ℕ) : ℝ) * t := by
        rw [hxv]
        calc _ ≤ ∑ j : Fin (m-k), ‖(@inner ℝ _ _ (b (Sum.inr j)) x) • b (Sum.inr j)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin (m-k), t := Finset.sum_le_sum fun j _ => by
              rw [norm_smul, b.orthonormal.1 _, mul_one, Real.norm_eq_abs]; exact hxt j
          _ = _ := by simp
      have hle : Metric.infDist x (V : Set (E m)) ≤ dist x v0 := Metric.infDist_le_dist_of_mem hv0
      rw [dist_eq_norm] at hle
      have hmk : ((m-k : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (Nat.sub_le _ _)
      have ht : 0 ≤ t := by positivity
      have h3 : (m:ℝ) * t < δ := by
        show (m:ℝ) * (δ / (m+1)) < δ
        rw [← mul_div_assoc, div_lt_iff₀ hm]; nlinarith
      calc _ ≤ _ := hle
        _ ≤ _ := hR
        _ ≤ (m:ℝ) * t := mul_le_mul_of_nonneg_right hmk ht
        _ < δ := h3
  have hfin : ENNReal.ofReal ((2*ρ/(m+1))^k * (2/(m+1))^(m-k) * δ ^ (m - k))
      = ENNReal.ofReal (2*a)^k * ENNReal.ofReal (2*t)^(m-k) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [a, t]
    ring
  calc _ = volume B := by rw [hfin, hBvol]
    _ = volume (b.repr ⁻¹' B) := (b.repr.measurePreserving.measure_preimage hBm.nullMeasurableSet).symm
    _ ≤ _ := measure_mono hsub

/-- Row-distance: a small singular value puts some row near the span of the others. -/
lemma region_subset (n m : ℕ) (r : ℝ) (hr : 0 < r) :
    region n m r ⊆ ⋃ i : Fin n, {A : Rows n m | (∀ j, ‖A j‖ ≤ 1) ∧
      Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < Real.sqrt n * r} := by
  intro A ⟨h1, u, hu⟩
  have hA : ∀ j, ‖A j‖ ≤ 1 := by
    intro j
    have := h1 (EuclideanSpace.single j 1)
    simpa [combine, EuclideanSpace.norm_single] using this
  have hu0 : 0 < ‖u‖ := by
    by_contra h
    have : ‖u‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this] at hu
    simp at hu
    linarith [norm_nonneg (combine A u)]
  haveI : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ‖u‖ = 0 := by simp [EuclideanSpace.norm_eq]
    linarith
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => |u j|)
  have hnorm : ‖u‖ ≤ Real.sqrt n * |u i| := by
    rw [EuclideanSpace.norm_eq]
    have : (Real.sqrt n * |u i|) = Real.sqrt (n * (u i)^2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    rw [this]
    apply Real.sqrt_le_sqrt
    calc ∑ j, ‖u j‖^2 ≤ ∑ _j : Fin n, (u i)^2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [Real.norm_eq_abs, ← sq_abs (u i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi j) 2
      _ = n * (u i)^2 := by simp
  have hui : u i ≠ 0 := by
    intro h
    rw [h] at hnorm
    simp at hnorm
    rw [hnorm] at hu0
    simp at hu0
  have huipos : 0 < |u i| := abs_pos.2 hui
  refine Set.mem_iUnion.2 ⟨i, hA, ?_⟩
  set w : E m := ∑ j ∈ Finset.univ.erase i, (-(u j / u i)) • A j with hw
  have hmem : w ∈ (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) := by
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨j, by simpa using (Finset.ne_of_mem_erase hj), rfl⟩
  have heq : A i - w = (u i)⁻¹ • combine A u := by
    unfold combine
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw, smul_add, Finset.smul_sum]
    have : ∀ j ∈ Finset.univ.erase i, (u i)⁻¹ • u j • A j = -((-(u j / u i)) • A j) := by
      intro j _
      rw [smul_smul, ← neg_smul, neg_neg]; congr 1; field_simp
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, smul_smul, inv_mul_cancel₀ hui, one_smul, sub_eq_add_neg]
  calc Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m))
      ≤ dist (A i) w := Metric.infDist_le_dist_of_mem hmem
    _ = ‖(u i)⁻¹ • combine A u‖ := by rw [dist_eq_norm, heq]
    _ = ‖combine A u‖ / |u i| := by rw [norm_smul, norm_inv, Real.norm_eq_abs]; ring
    _ < r * ‖u‖ / |u i| := by gcongr
    _ ≤ r * (Real.sqrt n * |u i|) / |u i| := by gcongr
    _ = Real.sqrt n * r := by field_simp

/-- Fubini over the rows, upper bound (uses `slab_upper` with `k = n - 1`). -/
lemma fubini_upper (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) (i : Fin n) : ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ →
      volume {A : Rows n m | (∀ j, ‖A j‖ ≤ 1) ∧
        Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < δ}
        ≤ ENNReal.ofReal (C * δ ^ (m - n + 1)) := by
  cases n with
  | zero => omega
  | succ n' =>
  obtain ⟨C0, hC0, hs⟩ := slab_upper m n' (by omega)
  have hexp : m - n' = m - (n' + 1) + 1 := by omega
  set Bset : Set (Fin n' → E m) := {B | ∀ j, ‖B j‖ ≤ 1} with hB
  have hBc : IsClosed Bset := by
    simp only [hB, Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have hBsub : Bset ⊆ Metric.closedBall 0 1 := by
    intro B hB'
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact hB'
  have hBfin : volume Bset < ⊤ :=
    lt_of_le_of_lt (measure_mono hBsub) measure_closedBall_lt_top
  refine ⟨C0 * (volume Bset).toReal + C0, by positivity, fun δ hδ => ?_⟩
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n'+1) => E m) i with he
  have hmp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (n'+1) => E m) i
  set T : Set (E m × (Fin n' → E m)) := {p | p.2 ∈ Bset ∧ ‖p.1‖ ≤ 1 ∧
    Metric.infDist p.1 (Submodule.span ℝ (Set.range p.2) : Set (E m)) < δ} with hT
  have hW : IsOpen {p : E m × (Fin n' → E m) |
      Metric.infDist p.1 (Submodule.span ℝ (Set.range p.2) : Set (E m)) < δ} := by
    have : {p : E m × (Fin n' → E m) |
      Metric.infDist p.1 (Submodule.span ℝ (Set.range p.2) : Set (E m)) < δ} =
        ⋃ c : Fin n' → ℝ, {p | ‖p.1 - ∑ j, c j • p.2 j‖ < δ} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      rw [Metric.infDist_lt_iff ⟨0, Submodule.zero_mem _⟩]
      constructor
      · rintro ⟨y, hy, hd⟩
        have hy' : y ∈ Submodule.span ℝ (Set.range p.2) := hy
        rw [Submodule.mem_span_range_iff_exists_fun] at hy'
        obtain ⟨c, rfl⟩ := hy'
        exact ⟨c, by rwa [dist_eq_norm] at hd⟩
      · rintro ⟨c, hc⟩
        refine ⟨∑ j, c j • p.2 j, ?_, by rwa [dist_eq_norm]⟩
        exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, rfl⟩
    rw [this]
    exact isOpen_iUnion fun c => isOpen_lt (by fun_prop) continuous_const
  have hTm : MeasurableSet T := by
    have h1 : MeasurableSet {p : E m × (Fin n' → E m) | p.2 ∈ Bset} :=
      measurable_snd hBc.measurableSet
    have h2 : MeasurableSet {p : E m × (Fin n' → E m) | ‖p.1‖ ≤ 1} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact h1.inter (h2.inter hW.measurableSet)
  have hsub : {A : Rows (n'+1) m | (∀ j, ‖A j‖ ≤ 1) ∧
        Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < δ} ⊆ e ⁻¹' T := by
    rintro A ⟨h1, h2⟩
    have hr : A '' {i}ᶜ = Set.range (fun j => A (i.succAbove j)) := by
      rw [← Fin.range_succAbove, ← Set.range_comp]; rfl
    rw [hr] at h2
    refine ⟨fun j => h1 _, h1 i, ?_⟩
    exact h2
  calc volume {A : Rows (n'+1) m | (∀ j, ‖A j‖ ≤ 1) ∧
        Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < δ}
      ≤ volume (e ⁻¹' T) := measure_mono hsub
    _ = volume T := hmp.measure_preimage_equiv T
    _ = ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' T) := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
    _ ≤ ∫⁻ y, Bset.indicator (fun _ => ENNReal.ofReal (C0 * δ ^ (m - n'))) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Bset
        · rw [Set.indicator_of_mem hy]
          have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range y)) ≤ n' := by
            have h := finrank_range_le_card (R := ℝ) y
            rw [Fintype.card_fin] at h
            exact h
          refine le_trans (measure_mono ?_) (hs _ hfin δ hδ)
          intro x hx
          exact ⟨hx.2.1, hx.2.2⟩
        · rw [Set.indicator_of_notMem hy]
          have : (fun x => (x, y)) ⁻¹' T = ∅ := by
            ext x; simp [hT, hy]
          rw [this]; simp
    _ = ENNReal.ofReal (C0 * δ ^ (m - n')) * volume Bset := by
        rw [lintegral_indicator_const hBc.measurableSet]
    _ ≤ ENNReal.ofReal ((C0 * (volume Bset).toReal + C0) * δ ^ (m - (n' + 1) + 1)) := by
        rw [← hexp, ← ENNReal.ofReal_toReal hBfin.ne, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [ENNReal.ofReal_toReal hBfin.ne]
        have : 0 ≤ δ ^ (m - n') := by positivity
        nlinarith [mul_nonneg hC0.le this]

/-- Rows of norm `≤ 1/n` with row `i` within `r` of the span of the others lie in the region. -/
lemma combine_add' {n m : ℕ} (A : Rows n m) (u v : E n) :
    combine A (u + v) = combine A u + combine A v := by
  simp [combine, add_smul, Finset.sum_add_distrib]

lemma combine_smul' {n m : ℕ} (A : Rows n m) (c : ℝ) (u : E n) :
    combine A (c • u) = c • combine A u := by
  simp [combine, Finset.smul_sum, mul_smul]

lemma combine_single' {n m : ℕ} (A : Rows n m) (i : Fin n) :
    combine A (EuclideanSpace.single i (1:ℝ)) = A i := by
  simp [combine, EuclideanSpace.single_apply]

lemma span_rep {n m : ℕ} (A : Rows n m) (i : Fin n) (w : E m)
    (hw : w ∈ Submodule.span ℝ (A '' {i}ᶜ)) : ∃ v : E n, v i = 0 ∧ combine A v = w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨EuclideanSpace.single j 1, ?_, combine_single' A j⟩
    simp [EuclideanSpace.single_apply]
    intro h; exact hj h.symm
  | zero => exact ⟨0, by simp, by simp [combine]⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, h1, h2⟩ := hx
    obtain ⟨v', h1', h2'⟩ := hy
    exact ⟨v + v', by simp [h1, h1'], by rw [combine_add', h2, h2']⟩
  | smul c x _ hx =>
    obtain ⟨v, h1, h2⟩ := hx
    exact ⟨c • v, by simp [h1], by rw [combine_smul', h2]⟩

/-- Rows of norm `≤ 1/n` with row `i` within `r` of the span of the others lie in the region. -/
lemma region_supset (n m : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (i : Fin n) :
    {A : Rows n m | (∀ j, ‖A j‖ ≤ 1 / n) ∧
      Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < r} ⊆ region n m r := by
  intro A ⟨hA, hd⟩
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · intro u
    calc ‖combine A u‖ ≤ ∑ j, ‖u j • A j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ‖u‖ * (1 / n) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul]
          exact mul_le_mul (by simpa using PiLp.norm_apply_le u j) (hA j) (norm_nonneg _) (norm_nonneg _)
      _ = ‖u‖ := by
          simp; field_simp
  · obtain ⟨w, hw, hlt⟩ := (Metric.infDist_lt_iff ⟨0, Submodule.zero_mem _⟩).1 hd
    obtain ⟨v, hv0, hv⟩ := span_rep A i w hw
    refine ⟨EuclideanSpace.single i 1 - v, ?_⟩
    have hc : combine A (EuclideanSpace.single i 1 - v) = A i - w := by
      rw [sub_eq_add_neg, combine_add', ← neg_one_smul ℝ v, combine_smul', hv, combine_single']
      simp [sub_eq_add_neg]
    have h1 : (1:ℝ) ≤ ‖EuclideanSpace.single i (1:ℝ) - v‖ := by
      have := PiLp.norm_apply_le (EuclideanSpace.single i (1:ℝ) - v) i
      simpa [hv0] using this
    rw [hc, ← dist_eq_norm]
    nlinarith

/-- Fubini over the rows, lower bound (uses `slab_lower` with `k = n - 1`, others independent
on a set of positive measure). -/
lemma fubini_lower (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) (i : Fin n) : ∃ c : ℝ, 0 < c ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ENNReal.ofReal (c * δ ^ (m - n + 1)) ≤
      volume {A : Rows n m | (∀ j, ‖A j‖ ≤ 1 / n) ∧
        Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < δ} := by
  cases n with
  | zero => omega
  | succ n' =>
  have hnpos : (0:ℝ) < ((n'+1 : ℕ) : ℝ) := by positivity
  have hcast : ((n'+1 : ℕ) : ℝ) = (n':ℝ) + 1 := by push_cast; ring
  set ρ : ℝ := 1 / ((n'+1 : ℕ) : ℝ) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hnpos, hcast]; linarith [(Nat.cast_nonneg n' : (0:ℝ) ≤ n')]
  obtain ⟨c0, hc0, hs⟩ := slab_lower m n' ρ hρpos (by omega)
  have hexp : m - (n' + 1) + 1 = m - n' := by omega
  set a : ℝ := ρ / 2 with ha
  set ε : ℝ := a / (2 * ((n':ℝ) + 1)) with hε
  have hapos : 0 < a := by positivity
  have hεpos : 0 < ε := by positivity
  have hεa : ε ≤ a := div_le_self hapos.le (by linarith [(Nat.cast_nonneg n' : (0:ℝ) ≤ n')])
  have hnε : (n':ℝ) * ε < a := by
    rw [hε, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hle : n' ≤ m := by omega
  let w : Fin n' → E m := fun l => EuclideanSpace.basisFun (Fin m) ℝ (Fin.castLE hle l)
  have hw : Orthonormal ℝ w :=
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.comp _ (Fin.castLE_injective hle)
  let y0 : Fin n' → E m := fun l => a • w l
  set G : Set (Fin n' → E m) := Metric.ball y0 ε with hG
  have hGm : MeasurableSet G := Metric.isOpen_ball.measurableSet
  have hGpos : 0 < volume G := Metric.measure_ball_pos _ _ hεpos
  have hGfin : volume G < ⊤ := measure_ball_lt_top
  have hd : ∀ y ∈ G, ∀ l, ‖y l - y0 l‖ < ε := fun y hy l => by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (dist_le_pi_dist y y0 l) hy
  have hGnorm : ∀ y ∈ G, ∀ j, ‖y j‖ ≤ ρ := by
    intro y hy j
    have h1 := hd y hy j
    have h2 : ‖y0 j‖ = a := by
      simp only [y0, norm_smul, hw.1 j, mul_one, Real.norm_of_nonneg hapos.le]
    have h3 := norm_sub_norm_le (y j) (y0 j)
    linarith
  have hGli : ∀ y ∈ G, LinearIndependent ℝ y := by
    intro y hy
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    haveI : Nonempty (Fin n') := ⟨j⟩
    obtain ⟨j0, hj0⟩ := Finite.exists_max (fun l => |g l|)
    have hyl : ∀ l, @inner ℝ _ _ (w j0) (y l)
        = a * (if j0 = l then 1 else 0) + @inner ℝ _ _ (w j0) (y l - y0 l) := by
      intro l
      have : y l = a • w l + (y l - y0 l) := by simp only [y0]; abel
      conv_lhs => rw [this]
      rw [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp hw]
    have hsum : ∑ l, g l * @inner ℝ _ _ (w j0) (y l) = 0 := by
      have := congrArg (fun v => @inner ℝ _ _ (w j0) v) hg
      simpa [inner_sum, inner_smul_right] using this
    have h1 : ∑ l, g l * (a * (if j0 = l then (1:ℝ) else 0)) = a * g j0 := by
      rw [Finset.sum_eq_single j0]
      · rw [if_pos rfl]; ring
      · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun l _ => by rw [hyl l, mul_add]), Finset.sum_add_distrib, h1]
      at hsum
    have hbound : |∑ l, g l * @inner ℝ _ _ (w j0) (y l - y0 l)| ≤ n' * (|g j0| * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l, |g l * @inner ℝ _ _ (w j0) (y l - y0 l)| ≤ ∑ _l : Fin n', |g j0| * ε := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            refine mul_le_mul (hj0 l) ?_ (abs_nonneg _) (abs_nonneg _)
            refine (abs_real_inner_le_norm _ _).trans ?_
            rw [hw.1 j0, one_mul]; exact (hd y hy l).le
        _ = n' * (|g j0| * ε) := by simp
    have hag : |a * g j0| ≤ n' * (|g j0| * ε) := by
      have : a * g j0 = -∑ l, g l * @inner ℝ _ _ (w j0) (y l - y0 l) := by linarith
      rw [this, abs_neg]; exact hbound
    rw [abs_mul, abs_of_pos hapos] at hag
    have hg0 : |g j0| = 0 := by
      by_contra hne
      have hp : 0 < |g j0| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      nlinarith
    have := hj0 j
    exact abs_eq_zero.1 (le_antisymm (this.trans hg0.le) (abs_nonneg _))
  refine ⟨c0 * ρ ^ (m - n') * (volume G).toReal,
    by have := ENNReal.toReal_pos hGpos.ne' hGfin.ne; positivity, fun δ hδ hδ1 => ?_⟩
  have hδρ : δ * ρ ≤ ρ := by nlinarith
  have hδρ' : δ * ρ ≤ δ := by nlinarith
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n'+1) => E m) i with he
  have hmp : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin (n'+1) => E m) i
  set T : Set (E m × (Fin n' → E m)) := {p | p.2 ∈ G ∧ ‖p.1‖ ≤ ρ ∧
    Metric.infDist p.1 (Submodule.span ℝ (Set.range p.2) : Set (E m)) < δ} with hT
  have hW : IsOpen {p : E m × (Fin n' → E m) |
      Metric.infDist p.1 (Submodule.span ℝ (Set.range p.2) : Set (E m)) < δ} := by
    have : {p : E m × (Fin n' → E m) |
      Metric.infDist p.1 (Submodule.span ℝ (Set.range p.2) : Set (E m)) < δ} =
        ⋃ c : Fin n' → ℝ, {p | ‖p.1 - ∑ j, c j • p.2 j‖ < δ} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      rw [Metric.infDist_lt_iff ⟨0, Submodule.zero_mem _⟩]
      constructor
      · rintro ⟨y, hy, hd⟩
        have hy' : y ∈ Submodule.span ℝ (Set.range p.2) := hy
        rw [Submodule.mem_span_range_iff_exists_fun] at hy'
        obtain ⟨c, rfl⟩ := hy'
        exact ⟨c, by rwa [dist_eq_norm] at hd⟩
      · rintro ⟨c, hc⟩
        refine ⟨∑ j, c j • p.2 j, ?_, by rwa [dist_eq_norm]⟩
        exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, rfl⟩
    rw [this]
    exact isOpen_iUnion fun c => isOpen_lt (by fun_prop) continuous_const
  have hTm : MeasurableSet T := by
    have h1 : MeasurableSet {p : E m × (Fin n' → E m) | p.2 ∈ G} :=
      measurable_snd hGm
    have h2 : MeasurableSet {p : E m × (Fin n' → E m) | ‖p.1‖ ≤ ρ} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact h1.inter (h2.inter hW.measurableSet)
  have hsub : e ⁻¹' T ⊆ {A : Rows (n'+1) m | (∀ j, ‖A j‖ ≤ 1 / ((n'+1 : ℕ) : ℝ)) ∧
        Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < δ} := by
    rintro A ⟨h1, h2, h3⟩
    have hr : A '' {i}ᶜ = Set.range (fun j => A (i.succAbove j)) := by
      rw [← Fin.range_succAbove, ← Set.range_comp]; rfl
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; exact h2
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact hGnorm _ h1 k
    · rw [hr]; exact h3
  calc ENNReal.ofReal (c0 * ρ ^ (m - n') * (volume G).toReal * δ ^ (m - (n' + 1) + 1))
      = ENNReal.ofReal (c0 * (δ * ρ) ^ (m - n')) * volume G := by
        rw [hexp]
        conv_rhs => rw [← ENNReal.ofReal_toReal hGfin.ne]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ∫⁻ y, G.indicator (fun _ => ENNReal.ofReal (c0 * (δ * ρ) ^ (m - n'))) y :=
        (lintegral_indicator_const hGm _).symm
    _ ≤ ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' T) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ G
        · rw [Set.indicator_of_mem hy]
          have hfin : n' ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range y)) := by
            have := finrank_span_eq_card (hGli y hy)
            rw [Fintype.card_fin] at this
            omega
          refine le_trans (hs _ hfin (δ * ρ) (by positivity) hδρ) (measure_mono ?_)
          intro x hx
          exact ⟨hy, hx.1, lt_of_lt_of_le hx.2 hδρ'⟩
        · rw [Set.indicator_of_notMem hy]; exact zero_le
    _ = volume T := by rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
    _ = volume (e ⁻¹' T) := (hmp.measure_preimage_equiv T).symm
    _ ≤ _ := measure_mono hsub

lemma upper_bound (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ r : ℝ, 0 < r → volume (region n m r) ≤ ENNReal.ofReal (C * r ^ (m - n + 1)) := by
  choose C hC hb using fun i : Fin n => fubini_upper n m hn hnm i
  refine ⟨∑ i, C i * Real.sqrt n ^ (m - n + 1) + 1, ?_, fun r hr => ?_⟩
  · have : 0 ≤ ∑ i, C i * Real.sqrt n ^ (m - n + 1) :=
      Finset.sum_nonneg fun i _ => by have := hC i; positivity
    linarith
  calc volume (region n m r)
      ≤ volume (⋃ i : Fin n, {A : Rows n m | (∀ j, ‖A j‖ ≤ 1) ∧
          Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < Real.sqrt n * r}) :=
        measure_mono (region_subset n m r hr)
    _ ≤ ∑ i : Fin n, volume {A : Rows n m | (∀ j, ‖A j‖ ≤ 1) ∧
          Metric.infDist (A i) (Submodule.span ℝ (A '' {i}ᶜ) : Set (E m)) < Real.sqrt n * r} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin n, ENNReal.ofReal (C i * (Real.sqrt n * r) ^ (m - n + 1)) := by
        gcongr with i
        exact hb i _ (by have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn); positivity)
    _ = ENNReal.ofReal (∑ i : Fin n, C i * (Real.sqrt n * r) ^ (m - n + 1)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _; have := hC i; positivity
    _ ≤ ENNReal.ofReal ((∑ i, C i * Real.sqrt n ^ (m - n + 1) + 1) * r ^ (m - n + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [add_mul, Finset.sum_mul]
        have : 0 ≤ r ^ (m - n + 1) := by positivity
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by simpa using this))
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow]; ring

lemma lower_bound (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) : ∃ c : ℝ, 0 < c ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r ^ (m - n + 1)) ≤ volume (region n m r) := by
  obtain ⟨c, hc, hb⟩ := fubini_lower n m hn hnm ⟨0, hn⟩
  exact ⟨c, hc, fun r hr hr1 =>
    (hb r hr hr1).trans (measure_mono (region_supset n m hn r hr ⟨0, hn⟩))⟩

end SB

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_254843.main := by
  intro n m hn hnm
  set k : ℕ := m - n + 1 with hkdef
  have hk : ((m : ℝ) - (n : ℝ) + 1) = (k : ℝ) := by
    rw [hkdef]; push_cast [Nat.cast_sub hnm]; ring
  rw [hk]
  constructor
  · obtain ⟨C, hC, hb⟩ := SB.upper_bound n m hn hnm
    refine ⟨C, 1, hC, one_pos, fun r hr _ => ?_⟩
    rw [Real.rpow_natCast]; exact hb r hr
  · rintro d ⟨C', ε, hC', hε, hb⟩
    by_contra hd
    push_neg at hd
    obtain ⟨c, hc, hl⟩ := SB.lower_bound n m hn hnm
    have hpos : 0 ≤ d - k := by linarith
    have hcont : Filter.Tendsto (fun r : ℝ => r ^ (d - k)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have := ((Real.continuous_rpow_const hpos).tendsto 0)
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0), C' * r ^ (d - k) < c := by
      have := hcont.const_mul C'
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds hc)
    have h2 : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0), r < min ε 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_min hε one_pos))
    have h3 : ∀ᶠ r in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr1, hr2, hr3⟩ := (h1.and (h2.and h3)).exists
    have hrε : r < ε := lt_of_lt_of_le hr2 (min_le_left _ _)
    have hr1' : r ≤ 1 := (lt_of_lt_of_le hr2 (min_le_right _ _)).le
    have hle := (hl r hr3 hr1').trans (hb r hr3 hrε)
    have hCr : 0 ≤ C' * r ^ d := mul_nonneg hC'.le (Real.rpow_nonneg hr3.le d)
    rw [ENNReal.ofReal_le_ofReal_iff hCr] at hle
    have hsplit : r ^ d = r ^ (d - k) * r ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr3]; congr 1; ring
    rw [hsplit] at hle
    have hrk : 0 < r ^ k := pow_pos hr3 k
    have : c ≤ C' * r ^ (d - k) := by
      by_contra h; push_neg at h
      have := mul_lt_mul_of_pos_right h hrk
      linarith
    linarith
