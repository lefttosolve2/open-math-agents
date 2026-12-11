import OMAStatements.S_mo_249807
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.Topology.PartitionOfUnity

namespace OMA.P_mo_249807

open Filter Function MeasureTheory OMA.S_mo_249807

universe u

/-! ### Part 1: The space $Z = (\bigoplus_{n \ge 0} \ell_1^{n+1})_{\ell_\infty}$ embeds
1-complemented into $(c_0(\ell_1))_U$ for any nonprincipal ultrafilter $U$ on
$\mathrm{ULift}\,\mathbb{N}$ -/

private abbrev Block (n : ℕ) : Type := lp (fun _ : Fin (n + 1) => ℝ) 1

private abbrev ZSpace : Type := lp (fun n : ℕ => Block n) ⊤

private lemma block_norm_eq_sum {n : ℕ} (x : Block n) :
    ‖x‖ = ∑ j : Fin (n + 1), |x j| := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ENNReal)) (by norm_num) x
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs] at h
  rw [h, tsum_fintype]

private noncomputable def singleBlock (n : ℕ) (j : Fin (n + 1)) : Block n :=
  lp.single 1 j (1 : ℝ)

private lemma singleBlock_apply (n : ℕ) (j k : Fin (n + 1)) :
    singleBlock n j k = if k = j then 1 else 0 := by
  simp [singleBlock, Pi.single_apply]

private lemma norm_singleBlock (n : ℕ) (j : Fin (n + 1)) :
    ‖singleBlock n j‖ = 1 := by
  rw [block_norm_eq_sum, Finset.sum_eq_single j]
  · simp [singleBlock_apply]
  · intro k _ hk; simp [singleBlock_apply, hk]
  · intro h; exact (h (Finset.mem_univ j)).elim

private noncomputable def singleZ (n : ℕ) (j : Fin (n + 1)) : ZSpace :=
  lp.single ⊤ n (singleBlock n j)

private lemma singleZ_apply_self (n : ℕ) (j : Fin (n + 1)) :
    singleZ n j n j = 1 := by
  have h : singleZ n j n = singleBlock n j := by simp [singleZ]
  rw [h, singleBlock_apply, if_pos rfl]

private noncomputable def padBlock {n : ℕ} (x : Block n) : l1Space :=
  ⟨fun k => if hk : k < n + 1 then x ⟨k, hk⟩ else 0, by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [hk]⟩

private lemma norm_padBlock {n : ℕ} (x : Block n) : ‖padBlock x‖ = ‖x‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ENNReal)) (by norm_num) (padBlock x)
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs] at h
  rw [h, block_norm_eq_sum, tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_bij (fun k hk => (⟨k, Finset.mem_range.mp hk⟩ : Fin (n + 1)))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa [Fin.ext_iff] using h)
      (fun j _ => ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩) (fun k hk => ?_)
    have hklt : k < n + 1 := Finset.mem_range.mp hk
    change |if h0 : k < n + 1 then x ⟨k, h0⟩ else 0| = |x ⟨k, hklt⟩|
    rw [dif_pos hklt]
  · intro k hk
    rw [Finset.mem_range] at hk
    change |if h0 : k < n + 1 then x ⟨k, h0⟩ else 0| = 0
    simp [hk]

private lemma padBlock_add {n : ℕ} (x y : Block n) :
    padBlock (x + y) = padBlock x + padBlock y := by
  ext k
  change (if hk : k < n + 1 then (x + y) ⟨k, hk⟩ else 0) =
    (if hk : k < n + 1 then x ⟨k, hk⟩ else 0) + (if hk : k < n + 1 then y ⟨k, hk⟩ else 0)
  split_ifs <;> simp

private lemma padBlock_smul {n : ℕ} (c : ℝ) (x : Block n) :
    padBlock (c • x) = c • padBlock x := by
  ext k
  change (if hk : k < n + 1 then (c • x) ⟨k, hk⟩ else 0) =
    c * (if hk : k < n + 1 then x ⟨k, hk⟩ else 0)
  split_ifs <;> simp

private noncomputable def truncSeq (z : ZSpace) (N : ℕ) : c0L1 :=
  ⟨⟨fun n => if n ≤ N then padBlock (z n) else 0, by
      refine memℓp_infty ⟨‖z‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      split_ifs
      · rw [norm_padBlock]
        exact lp.norm_apply_le_norm (by norm_num) z n
      · rw [norm_zero]
        exact norm_nonneg z⟩, by
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn => ?_
    have hnot : ¬ n ≤ N := by omega
    change ‖if n ≤ N then padBlock (z n) else (0 : l1Space)‖ = 0
    simp [hnot]⟩

private lemma norm_truncSeq_le (z : ZSpace) (N : ℕ) : ‖truncSeq z N‖ ≤ ‖z‖ := by
  change ‖(truncSeq z N).1‖ ≤ ‖z‖
  refine lp.norm_le_of_forall_le (norm_nonneg z) fun n => ?_
  change ‖if n ≤ N then padBlock (z n) else (0 : l1Space)‖ ≤ ‖z‖
  split_ifs
  · rw [norm_padBlock]
    exact lp.norm_apply_le_norm (by norm_num) z n
  · exact norm_zero.trans_le (norm_nonneg z)

private noncomputable def embedRaw (z : ZSpace) : lp (fun _ : ULift.{u} ℕ => c0L1) ⊤ :=
  ⟨fun i => truncSeq z i.down,
    memℓp_infty ⟨‖z‖, by rintro _ ⟨i, rfl⟩; exact norm_truncSeq_le z i.down⟩⟩

private noncomputable def embedToUltra (U : Ultrafilter (ULift.{u} ℕ)) :
    ZSpace →L[ℝ] BanachUltrapower c0L1 U :=
  (LinearMap.mkContinuous
    { toFun := fun z => Submodule.Quotient.mk (embedRaw z)
      map_add' := fun z w => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; ext i n k
        change ((if n ≤ i.down then padBlock ((z + w) n) else 0) : l1Space) k =
          ((if n ≤ i.down then padBlock (z n) else 0) : l1Space) k +
            ((if n ≤ i.down then padBlock (w n) else 0) : l1Space) k
        split_ifs with h
        · rw [lp.coeFn_add, Pi.add_apply, padBlock_add]; rfl
        · simp
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; ext i n k
        change ((if n ≤ i.down then padBlock ((c • z) n) else 0) : l1Space) k =
          c * ((if n ≤ i.down then padBlock (z n) else 0) : l1Space) k
        split_ifs with h
        · rw [lp.coeFn_smul, Pi.smul_apply, padBlock_smul]; rfl
        · simp }
    1 fun z => by
      rw [one_mul]
      refine (Submodule.Quotient.norm_mk_le _ _).trans ?_
      exact lp.norm_le_of_forall_le (norm_nonneg z) fun i => norm_truncSeq_le z i.down)

private lemma ultra_exists_lim {I : Type u} (U : Ultrafilter I) (g : I → ℝ) (R : ℝ)
    (hg : ∀ i, |g i| ≤ R) : ∃ r : ℝ, Tendsto g (U : Filter I) (nhds r) := by
  have hmem : Set.Icc (-R) R ∈ (U.map g : Filter ℝ) :=
    Filter.mem_map.mpr (Filter.univ_mem' fun i => abs_le.mp (hg i))
  rcases isCompact_Icc.ultrafilter_le_nhds' (U.map g) hmem with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

private noncomputable def ulim {I : Type u} (U : Ultrafilter I) (g : I → ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, Tendsto g (U : Filter I) (nhds r) then Classical.choose h else 0

private lemma tendsto_ulim {I : Type u} (U : Ultrafilter I) (g : I → ℝ) (R : ℝ)
    (hg : ∀ i, |g i| ≤ R) : Tendsto g (U : Filter I) (nhds (ulim U g)) := by
  classical
  have h := ultra_exists_lim U g R hg
  rw [ulim, dif_pos h]
  exact Classical.choose_spec h

private lemma ulim_eq_of_tendsto {I : Type u} (U : Ultrafilter I) {g : I → ℝ} {r : ℝ}
    (hr : Tendsto g (U : Filter I) (nhds r)) : ulim U g = r := by
  classical
  have : (U : Filter I).NeBot := U.neBot
  have h : ∃ x : ℝ, Tendsto g (U : Filter I) (nhds x) := ⟨r, hr⟩
  rw [ulim, dif_pos h]
  exact tendsto_nhds_unique (Classical.choose_spec h) hr

private lemma coord_abs_le (f : lp (fun _ : ULift.{u} ℕ => c0L1) ⊤)
    (i : ULift.{u} ℕ) (n k : ℕ) : |((f i).1 n) k| ≤ ‖f‖ := by
  have h1 : |((f i).1 n) k| ≤ ‖(f i).1 n‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) ((f i).1 n) k
  have h2 : ‖(f i).1 n‖ ≤ ‖f i‖ :=
    lp.norm_apply_le_norm (by norm_num) (f i).1 n
  have h3 : ‖f i‖ ≤ ‖f‖ := lp.norm_apply_le_norm (by norm_num) f i
  exact (h1.trans h2).trans h3

private lemma sum_coord_abs_le_cell (x : c0L1) (n : ℕ) :
    ∑ j : Fin (n + 1), |(x.1 n) j.1| ≤ ‖x‖ := by
  have h1 : ∑ j : Fin (n + 1), |(x.1 n) j.1| ≤ ‖x.1 n‖ := by
    have hnorm := lp.norm_eq_tsum_rpow (p := (1 : ENNReal)) (by norm_num) (x.1 n)
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    have hsum : Summable (fun k : ℕ => |(x.1 n) k|) := by
      simpa [Real.norm_eq_abs] using (x.1 n).2.summable one_pos
    have heq : ∑ j : Fin (n + 1), |(x.1 n) j.1| =
        ∑ k ∈ Finset.range (n + 1), |(x.1 n) k| :=
      Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_range.mpr j.2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [heq]
    exact hsum.sum_le_tsum (Finset.range (n + 1)) fun _ _ => abs_nonneg _
  exact h1.trans (lp.norm_apply_le_norm (by norm_num) x.1 n)

private noncomputable def projBlock (U : Ultrafilter (ULift.{u} ℕ))
    (f : lp (fun _ : ULift.{u} ℕ => c0L1) ⊤) (n : ℕ) : Block n :=
  ⟨fun j => ulim U (fun i => ((f i).1 n) j.1),
    memℓp_gen (hasSum_fintype _).summable⟩

private lemma norm_projBlock_le (U : Ultrafilter (ULift.{u} ℕ))
    (f : lp (fun _ : ULift.{u} ℕ => c0L1) ⊤) (n : ℕ) :
    ‖projBlock U f n‖ ≤ ‖f‖ := by
  have : (U : Filter (ULift.{u} ℕ)).NeBot := U.neBot
  rw [block_norm_eq_sum]
  have ht : Tendsto (fun i => ∑ j : Fin (n + 1), |((f i).1 n) j.1|) (U : Filter _)
      (nhds (∑ j : Fin (n + 1), |projBlock U f n j|)) :=
    tendsto_finsetSum _ fun j _ =>
      (tendsto_ulim U _ ‖f‖ (fun i => coord_abs_le f i n j.1)).abs
  exact le_of_tendsto' ht fun i =>
    (sum_coord_abs_le_cell (f i) n).trans (lp.norm_apply_le_norm (by norm_num) f i)

private noncomputable def projRawLM (U : Ultrafilter (ULift.{u} ℕ)) :
    lp (fun _ : ULift.{u} ℕ => c0L1) ⊤ →ₗ[ℝ] ZSpace where
  toFun f := ⟨fun n => projBlock U f n,
    memℓp_infty ⟨‖f‖, by rintro _ ⟨n, rfl⟩; exact norm_projBlock_le U f n⟩⟩
  map_add' f g := by
    ext n j
    exact ulim_eq_of_tendsto U
      ((tendsto_ulim U _ ‖f‖ (fun i => coord_abs_le f i n j.1)).add
        (tendsto_ulim U _ ‖g‖ (fun i => coord_abs_le g i n j.1)))
  map_smul' c f := by
    ext n j
    exact ulim_eq_of_tendsto U
      ((tendsto_ulim U _ ‖f‖ (fun i => coord_abs_le f i n j.1)).const_mul c)

private lemma projRawLM_ker (U : Ultrafilter (ULift.{u} ℕ)) :
    ultraNullSubmodule c0L1 U ≤ LinearMap.ker (projRawLM U) := fun f hf => by
  ext n j
  change ulim U (fun i => ((f i).1 n) j.1) = 0
  refine ulim_eq_of_tendsto U (squeeze_zero_norm (fun i => ?_) hf)
  rw [Real.norm_eq_abs]
  have h1 : |((f i).1 n) j.1| ≤ ‖(f i).1 n‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) ((f i).1 n) j.1
  exact h1.trans (lp.norm_apply_le_norm (by norm_num) (f i).1 n)

private noncomputable def projFromUltra (U : Ultrafilter (ULift.{u} ℕ)) :
    BanachUltrapower c0L1 U →L[ℝ] ZSpace :=
  LinearMap.mkContinuous
    ((ultraNullSubmodule c0L1 U).liftQ (projRawLM U) (projRawLM_ker U))
    1 fun q => by
      rw [one_mul]
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      rcases Submodule.Quotient.norm_mk_lt q hε with ⟨f, rfl, hf⟩
      have hle : ‖projRawLM U f‖ ≤ ‖f‖ :=
        lp.norm_le_of_forall_le (norm_nonneg f) fun n => norm_projBlock_le U f n
      exact hle.trans_lt hf

private lemma proj_comp_embed (U : Ultrafilter (ULift.{u} ℕ))
    (hU : (U : Filter (ULift.{u} ℕ)) ≤ Filter.cofinite) (z : ZSpace) :
    projFromUltra U (embedToUltra U z) = z := by
  ext n j
  have hfin : ({ i : ULift.{u} ℕ | i.down < n } : Set (ULift.{u} ℕ)).Finite :=
    (Set.finite_lt_nat n).preimage ULift.down_injective.injOn
  have hev : (fun _ : ULift.{u} ℕ => z n j) =ᶠ[(U : Filter _)]
      (fun i : ULift.{u} ℕ => (((embedRaw z i).1 n) j.1 : ℝ)) := by
    filter_upwards [hU hfin.compl_mem_cofinite] with i hi
    have hle : n ≤ i.down := not_lt.mp hi
    change z n j = ((if n ≤ i.down then padBlock (z n) else 0) : l1Space) j.1
    rw [if_pos hle]
    change z n j = (if hk : j.1 < n + 1 then z n ⟨j.1, hk⟩ else 0)
    rw [dif_pos j.2]
  exact ulim_eq_of_tendsto U (tendsto_const_nhds.congr' hev)

/-! ### Part 2: Fourth-moment Khintchine inequality and partition-of-unity bound on $C(K)$ -/

private def rsign (b : Bool) : ℝ := if b then 1 else -1

private lemma khintchine_moments :
    ∀ (M : ℕ) (b : Fin M → ℝ),
      (∑ η : Fin M → Bool, (∑ i : Fin M, rsign (η i) * b i) ^ 2 =
        (2 : ℝ) ^ M * ∑ i : Fin M, (b i) ^ 2) ∧
      (∑ η : Fin M → Bool, (∑ i : Fin M, rsign (η i) * b i) ^ 4 ≤
        3 * (2 : ℝ) ^ M * (∑ i : Fin M, (b i) ^ 2) ^ 2)
  | 0, _ => by simp
  | M + 1, b => by
    obtain ⟨ih2, ih4⟩ := khintchine_moments M (fun i => b i.succ)
    set S : ℝ := ∑ i : Fin M, (b i.succ) ^ 2
    set X : (Fin M → Bool) → ℝ := fun η => ∑ i : Fin M, rsign (η i) * b i.succ
    have hcard : (∑ _ : Fin M → Bool, (1 : ℝ)) = (2 : ℝ) ^ M := by simp
    have hsplit : ∀ k : ℕ,
        ∑ η : Fin (M + 1) → Bool, (∑ i : Fin (M + 1), rsign (η i) * b i) ^ k =
        ∑ η : Fin M → Bool, ((b 0 + X η) ^ k + (-b 0 + X η) ^ k) := fun k => by
      rw [← (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (M + 1) => Bool)) _)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hsumEq : (∑ x : Fin M, (if η x = true then (1 : ℝ) else -1) * b x.succ) = X η := rfl
      simp [Fin.sum_univ_succ, rsign, ← hsumEq]
    constructor
    · rw [hsplit 2, Fin.sum_univ_succ]
      have halg : ∀ η, (b 0 + X η) ^ 2 + (-b 0 + X η) ^ 2 =
          2 * (b 0) ^ 2 * 1 + 2 * (X η) ^ 2 := fun _ => by ring
      simp_rw [halg, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hcard, ih2]
      change 2 * b 0 ^ 2 * 2 ^ M + 2 * (2 ^ M * S) = 2 ^ (M + 1) * (b 0 ^ 2 + S)
      ring
    · rw [hsplit 4, Fin.sum_univ_succ]
      have halg : ∀ η, (b 0 + X η) ^ 4 + (-b 0 + X η) ^ 4 =
          2 * (b 0) ^ 4 * 1 + 12 * (b 0) ^ 2 * (X η) ^ 2 + 2 * (X η) ^ 4 := fun _ => by ring
      simp_rw [halg, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hcard, ih2]
      have h0 : 0 ≤ (2 : ℝ) ^ M * (b 0) ^ 4 := by positivity
      have h2p : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by ring
      have hih4 : ∑ η, X η ^ 4 ≤ 3 * (2 : ℝ) ^ M * S ^ 2 := ih4
      change 2 * b 0 ^ 4 * 2 ^ M + 12 * b 0 ^ 2 * (2 ^ M * S) + 2 * ∑ η, X η ^ 4 ≤
        3 * 2 ^ (M + 1) * (b 0 ^ 2 + S) ^ 2
      rw [h2p]
      nlinarith

private lemma khintchine_l1 {M : ℕ} (b : Fin M → ℝ) :
    (2 : ℝ) ^ M * Real.sqrt (∑ i : Fin M, (b i) ^ 2) ≤
      Real.sqrt 3 * ∑ η : Fin M → Bool, |∑ i : Fin M, rsign (η i) * b i| := by
  obtain ⟨hm2, hm4⟩ := khintchine_moments M b
  set S : ℝ := ∑ i : Fin M, (b i) ^ 2
  set X : (Fin M → Bool) → ℝ := fun η => ∑ i : Fin M, rsign (η i) * b i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hSz : S = 0
  · rw [hSz, Real.sqrt_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
  have hcs1 : (∑ η, (X η) ^ 2) ^ 2 ≤ (∑ η, |X η|) * (∑ η, |X η| ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M → Bool))
      (fun η => Real.sqrt |X η|) (fun η => |X η| * Real.sqrt |X η|)
    have hl : ∀ η, Real.sqrt |X η| * (|X η| * Real.sqrt |X η|) = (X η) ^ 2 := fun η => by
      have hs : Real.sqrt |X η| * Real.sqrt |X η| = |X η| := Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |X η| * (|X η| * Real.sqrt |X η|)
          = |X η| * (Real.sqrt |X η| * Real.sqrt |X η|) := by ring
        _ = |X η| ^ 2 := by rw [hs, sq]
        _ = (X η) ^ 2 := sq_abs _
    have hr1 : ∀ η, (Real.sqrt |X η|) ^ 2 = |X η| := fun η => Real.sq_sqrt (abs_nonneg _)
    have hr2 : ∀ η, (|X η| * Real.sqrt |X η|) ^ 2 = |X η| ^ 3 := fun η => by
      calc (|X η| * Real.sqrt |X η|) ^ 2 = |X η| ^ 2 * (Real.sqrt |X η|) ^ 2 := by ring
        _ = |X η| ^ 3 := by rw [hr1]; ring
    simpa only [hl, hr1, hr2] using h
  have hcs2 : (∑ η, |X η| ^ 3) ^ 2 ≤ (∑ η, (X η) ^ 2) * (∑ η, (X η) ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M → Bool))
      (fun η => |X η|) (fun η => (X η) ^ 2)
    have hl : ∀ η, |X η| * (X η) ^ 2 = |X η| ^ 3 := fun η => by
      rw [← sq_abs (X η)]; ring
    have hr1 : ∀ η, |X η| ^ 2 = (X η) ^ 2 := fun η => sq_abs (X η)
    have hr2 : ∀ η, ((X η) ^ 2) ^ 2 = (X η) ^ 4 := fun _ => by ring
    simpa only [hl, hr1, hr2] using h
  have h1pos : 0 ≤ ∑ η, |X η| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpow4 : (∑ η, (X η) ^ 2) ^ 4 ≤
      (∑ η, |X η|) ^ 2 * ((∑ η, (X η) ^ 2) * (∑ η, (X η) ^ 4)) := by
    calc (∑ η, (X η) ^ 2) ^ 4 = ((∑ η, (X η) ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ η, |X η|) * (∑ η, |X η| ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = (∑ η, |X η|) ^ 2 * (∑ η, |X η| ^ 3) ^ 2 := by ring
      _ ≤ (∑ η, |X η|) ^ 2 * ((∑ η, (X η) ^ 2) * (∑ η, (X η) ^ 4)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  have hpow4b : ((2 : ℝ) ^ M * S) ^ 4 ≤
      (∑ η, |X η|) ^ 2 * (((2 : ℝ) ^ M * S) * (3 * (2 : ℝ) ^ M * S ^ 2)) := by
    rw [← hm2]
    refine hpow4.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left hm4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfactor : 0 < ((2 : ℝ) ^ M) ^ 2 * S ^ 3 := by positivity
  have hsq : ((2 : ℝ) ^ M * Real.sqrt S) ^ 2 ≤
      (Real.sqrt 3 * ∑ η, |X η|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hS0, mul_pow, Real.sq_sqrt (by norm_num)]
    refine le_of_mul_le_mul_right ?_ hfactor
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) h1pos)

private lemma cK_functional_sum_le {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {M : ℕ} (ψ : Fin M → (C(K, ℝ) →L[ℝ] ℝ)) {B0 : ℝ} (hB0 : 0 ≤ B0)
    (hψ : ∀ g : C(K, ℝ), ∑ i : Fin M, |ψ i g| ≤ B0 * ‖g‖) :
    ∑ i : Fin M, ‖ψ i‖ ≤ Real.sqrt (3 * (M : ℝ)) * B0 := by
  by_cases hM : M = 0
  · subst hM; simp
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := δ / (2 * (M : ℝ) * (1 + B0))
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hex : ∀ i : Fin M, ∃ g : C(K, ℝ), ‖g‖ ≤ 1 ∧ ‖ψ i‖ - ε ≤ ψ i g := fun i => by
    by_cases h0 : ‖ψ i‖ = 0
    · exact ⟨0, by simp, by simp [h0, hε.le]⟩
    have hpos : 0 < ‖ψ i‖ := lt_of_le_of_ne (norm_nonneg (ψ i)) (Ne.symm h0)
    have hlt : max 0 (‖ψ i‖ - ε) < ‖ψ i‖ := max_lt hpos (by linarith)
    have hex1 : ∃ g : C(K, ℝ), ‖g‖ ≤ 1 ∧ max 0 (‖ψ i‖ - ε) < |ψ i g| := by
      by_contra hno
      have hbd : ‖ψ i‖ ≤ max 0 (‖ψ i‖ - ε) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun g => ?_
        by_cases hgz : ‖g‖ = 0
        · simp [norm_eq_zero.mp hgz]
        · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hgz)
          let g1 : C(K, ℝ) := (‖g‖⁻¹ : ℝ) • g
          have hg1n : ‖g1‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hgz]
          have hle : |ψ i g1| ≤ max 0 (‖ψ i‖ - ε) :=
            not_lt.mp fun hgt => hno ⟨g1, hg1n, hgt⟩
          have : |ψ i g1| = ‖g‖⁻¹ * |ψ i g| := by
            simp [g1, abs_mul, abs_of_pos hgpos]
          rw [this, inv_mul_le_iff₀ hgpos] at hle
          simpa [Real.norm_eq_abs, mul_comm] using hle
      linarith
    rcases hex1 with ⟨g, hgn, hgv⟩
    rcases le_total 0 (ψ i g) with hgp | hgn2
    · refine ⟨g, hgn, ?_⟩
      have h1 : ‖ψ i‖ - ε < |ψ i g| := (le_max_right _ _).trans_lt hgv
      rw [abs_of_nonneg hgp] at h1
      exact h1.le
    · refine ⟨-g, by simpa using hgn, ?_⟩
      have : ‖ψ i‖ - ε < |ψ i g| := (le_max_right _ _).trans_lt hgv
      rw [abs_of_nonpos hgn2] at this
      rw [map_neg]; linarith
  choose g hg1 hgv using hex
  let V : K → Set K := fun t => { x : K | ∀ i : Fin M, |g i x - g i t| < ε }
  have hVopen : ∀ t : K, IsOpen (V t) := fun t => by
    have : V t = ⋂ i : Fin M, { x : K | |g i x - g i t| < ε } := by ext x; simp [V]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (((g i).continuous.sub continuous_const).abs) continuous_const
  rcases isCompact_univ.elim_finite_subcover V hVopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, fun i => by simpa [V] using hε⟩) with ⟨F, hFcov⟩
  have hcov : (Set.univ : Set K) ⊆ ⋃ q : ↥F, V q.1 := fun x hx => by
    rcases Set.mem_iUnion₂.mp (hFcov hx) with ⟨q, hq, hxq⟩
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
  rcases PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun q : ↥F => V q.1) (fun q => hVopen q.1) (locallyFinite_of_finite _) hcov with ⟨ρ, hρ⟩
  have hρsum : ∀ x : K, ∑ q : ↥F, ρ q x = 1 := fun x => by
    rw [← ρ.sum_finsupport (Set.mem_univ x)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
    simpa using hq
  let gApprox : Fin M → C(K, ℝ) := fun i => ∑ q : ↥F, g i q.1 • ρ q
  have hdiff : ∀ i : Fin M, ‖g i - gApprox i‖ ≤ ε := fun i => by
    refine ContinuousMap.norm_le _ hε.le |>.mpr fun x => ?_
    have hx : (g i - gApprox i) x = ∑ q : ↥F, ρ q x * (g i x - g i q.1) := by
      simp only [gApprox, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hρsum x, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun q _ => mul_comm _ _
    rw [Real.norm_eq_abs, hx]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ q : ↥F, |ρ q x * (g i x - g i q.1)|
        ≤ ∑ q : ↥F, ρ q x * ε := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hqz : ρ q x = 0
          · simp [hqz]
          · rw [abs_mul, abs_of_nonneg (ρ.nonneg q x)]
            have hxV : x ∈ V q.1 := hρ q (subset_closure hqz)
            exact mul_le_mul_of_nonneg_left (hxV i).le (ρ.nonneg q x)
      _ = ε := by rw [← Finset.sum_mul, hρsum x, one_mul]
  let a : Fin M → ↥F → ℝ := fun i q => ψ i (ρ q)
  have hmain : ∑ i : Fin M, ψ i (gApprox i) ≤ Real.sqrt (3 * (M : ℝ)) * B0 := by
    have h1 : ∑ i : Fin M, ψ i (gApprox i) ≤ ∑ q : ↥F, ∑ i : Fin M, |a i q| := by
      simp only [gApprox, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have hgq : |g i q.1| ≤ 1 := (ContinuousMap.norm_coe_le_norm (g i) q.1).trans (hg1 i)
      exact (mul_le_mul_of_nonneg_right hgq (abs_nonneg _)).trans (one_mul _).le
    have h2 : ∀ q : ↥F, ∑ i : Fin M, |a i q| ≤
        Real.sqrt (M : ℝ) * Real.sqrt (∑ i : Fin M, (a i q) ^ 2) := fun q => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
        (fun _ => (1 : ℝ)) (fun i => |a i q|)
      simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
      rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
      exact Real.le_sqrt_of_sq_le hcs
    have h3 : (2 : ℝ) ^ M * ∑ q : ↥F, Real.sqrt (∑ i : Fin M, (a i q) ^ 2) ≤
        Real.sqrt 3 * ((2 : ℝ) ^ M * B0) := by
      calc (2 : ℝ) ^ M * ∑ q : ↥F, Real.sqrt (∑ i : Fin M, (a i q) ^ 2)
          = ∑ q : ↥F, (2 : ℝ) ^ M * Real.sqrt (∑ i : Fin M, (a i q) ^ 2) := Finset.mul_sum ..
        _ ≤ ∑ q : ↥F, Real.sqrt 3 *
              ∑ η : Fin M → Bool, |∑ i : Fin M, rsign (η i) * a i q| :=
            Finset.sum_le_sum fun q _ => khintchine_l1 (fun i => a i q)
        _ = Real.sqrt 3 *
              ∑ η : Fin M → Bool, ∑ q : ↥F, |∑ i : Fin M, rsign (η i) * a i q| := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ Real.sqrt 3 * ∑ _ : Fin M → Bool, B0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ => ?_)
              (Real.sqrt_nonneg _)
            let σ : ↥F → ℝ := fun q =>
              if 0 ≤ ∑ i : Fin M, rsign (η i) * a i q then 1 else -1
            let hη : C(K, ℝ) := ∑ q : ↥F, σ q • ρ q
            have hhη : ‖hη‖ ≤ 1 := by
              refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
              simp only [hη, ContinuousMap.coe_sum, Finset.sum_apply,
                ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hterm : ∀ q : ↥F, |σ q * ρ q x| = ρ q x := fun q => by
                rw [abs_mul, abs_of_nonneg (ρ.nonneg q x)]
                have hσ : |σ q| = 1 := by dsimp [σ]; split_ifs <;> norm_num
                rw [hσ, one_mul]
              simp_rw [hterm, hρsum x, le_rfl]
            have heq : ∑ q : ↥F, |∑ i : Fin M, rsign (η i) * a i q| =
                ∑ i : Fin M, rsign (η i) * ψ i hη := by
              have hsq : ∀ q : ↥F, |∑ i : Fin M, rsign (η i) * a i q| =
                  σ q * ∑ i : Fin M, rsign (η i) * a i q := fun q => by
                dsimp [σ]
                split_ifs with h0
                · rw [one_mul, abs_of_nonneg h0]
                · rw [abs_of_neg (lt_of_not_ge h0)]; ring
              simp_rw [hsq, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [hη, a, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            rw [heq]
            calc ∑ i : Fin M, rsign (η i) * ψ i hη
                ≤ ∑ i : Fin M, |ψ i hη| := Finset.sum_le_sum fun i _ => by
                  refine (le_abs_self _).trans ?_
                  rw [abs_mul]
                  have hrs : |rsign (η i)| = 1 := by dsimp [rsign]; split_ifs <;> norm_num
                  rw [hrs, one_mul]
              _ ≤ B0 * ‖hη‖ := hψ hη
              _ ≤ B0 := (mul_le_mul_of_nonneg_left hhη hB0).trans (mul_one B0).le
        _ = Real.sqrt 3 * ((2 : ℝ) ^ M * B0) := by simp
    have h3b : ∑ q : ↥F, Real.sqrt (∑ i : Fin M, (a i q) ^ 2) ≤ Real.sqrt 3 * B0 :=
      le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)
    calc ∑ i : Fin M, ψ i (gApprox i)
        ≤ ∑ q : ↥F, Real.sqrt (M : ℝ) * Real.sqrt (∑ i : Fin M, (a i q) ^ 2) :=
          h1.trans (Finset.sum_le_sum fun q _ => h2 q)
      _ = Real.sqrt (M : ℝ) * ∑ q : ↥F, Real.sqrt (∑ i : Fin M, (a i q) ^ 2) :=
          (Finset.mul_sum ..).symm
      _ ≤ Real.sqrt (M : ℝ) * (Real.sqrt 3 * B0) :=
          mul_le_mul_of_nonneg_left h3b (Real.sqrt_nonneg _)
      _ = Real.sqrt (3 * (M : ℝ)) * B0 := by
          rw [Real.sqrt_mul (by norm_num)]; ring
  have herr : ∑ i : Fin M, ‖ψ i‖ ≤ ∑ i : Fin M, ψ i (gApprox i) +
      (M : ℝ) * ε * (1 + B0) := by
    have hpt : ∀ i : Fin M, ‖ψ i‖ ≤ ψ i (gApprox i) + ε + B0 * ε := fun i => by
      have hnb : ‖ψ i‖ ≤ B0 := by
        refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun f => ?_
        rw [Real.norm_eq_abs]
        exact (Finset.single_le_sum (fun j _ => abs_nonneg (ψ j f))
          (Finset.mem_univ i)).trans (hψ f)
      have hd : ψ i (g i) - ψ i (gApprox i) ≤ B0 * ε := by
        rw [← map_sub]
        refine (le_abs_self _).trans ?_
        calc |ψ i (g i - gApprox i)| ≤ ‖ψ i‖ * ‖g i - gApprox i‖ := (ψ i).le_opNorm _
          _ ≤ B0 * ε := mul_le_mul hnb (hdiff i) (norm_nonneg _) hB0
      linarith [hgv i]
    calc ∑ i : Fin M, ‖ψ i‖
        ≤ ∑ i : Fin M, (ψ i (gApprox i) + (ε + B0 * ε)) :=
          Finset.sum_le_sum fun i _ => by linarith [hpt i]
      _ = ∑ i : Fin M, ψ i (gApprox i) + (M : ℝ) * ε * (1 + B0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  have hεval : (M : ℝ) * ε * (1 + B0) = δ / 2 := by
    dsimp [ε]
    have hne : 2 * (M : ℝ) * (1 + B0) ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-! ### Part 3: Rosenthal lemma for finitely additive scalar set functions -/

private noncomputable def semivar (ν : Set ℕ → ℝ) (S : Set ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (T : Fin k → Set ℕ),
    (∀ a, T a ⊆ S) ∧ Pairwise (Disjoint on T) ∧ r = ∑ a, |ν (T a)| }

private lemma semivar_bddAbove {ν : Set ℕ → ℝ} {C0 : ℝ}
    (hν : ∀ (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν (T a)| ≤ C0)
    (S : Set ℕ) : BddAbove { r : ℝ | ∃ (k : ℕ) (T : Fin k → Set ℕ),
      (∀ a, T a ⊆ S) ∧ Pairwise (Disjoint on T) ∧ r = ∑ a, |ν (T a)| } :=
  ⟨C0, by rintro _ ⟨k, T, _, hpd, rfl⟩; exact hν k T hpd⟩

private lemma semivar_nonempty (ν : Set ℕ → ℝ) (S : Set ℕ) :
    { r : ℝ | ∃ (k : ℕ) (T : Fin k → Set ℕ),
      (∀ a, T a ⊆ S) ∧ Pairwise (Disjoint on T) ∧ r = ∑ a, |ν (T a)| }.Nonempty :=
  ⟨0, 0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

private lemma abs_le_semivar {ν : Set ℕ → ℝ} {C0 : ℝ}
    (hν : ∀ (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν (T a)| ≤ C0)
    {T S : Set ℕ} (hTS : T ⊆ S) : |ν T| ≤ semivar ν S :=
  le_csSup (semivar_bddAbove hν S)
    ⟨1, fun _ => T, fun _ => hTS, fun a b h => (h (Subsingleton.elim a b)).elim, by simp⟩

private lemma semivar_mono {ν : Set ℕ → ℝ} {C0 : ℝ}
    (hν : ∀ (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν (T a)| ≤ C0)
    {S1 S2 : Set ℕ} (h : S1 ⊆ S2) : semivar ν S1 ≤ semivar ν S2 :=
  csSup_le (semivar_nonempty ν S1) fun _ ⟨k, T, hT, hpd, hr⟩ =>
    le_csSup (semivar_bddAbove hν S2) ⟨k, T, fun a => (hT a).trans h, hpd, hr⟩

private lemma sum_semivar_le {ν : Set ℕ → ℝ} {C0 : ℝ}
    (hν : ∀ (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν (T a)| ≤ C0)
    {K : ℕ} (P : Fin K → Set ℕ) (hP : Pairwise (Disjoint on P)) :
    ∑ r : Fin K, semivar ν (P r) ≤ C0 := by
  by_cases hK : K = 0
  · subst hK; simpa using hν 0 Fin.elim0 (fun a => a.elim0)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hex : ∀ r : Fin K, ∃ (k : ℕ) (T : Fin k → Set ℕ),
      (∀ a, T a ⊆ P r) ∧ Pairwise (Disjoint on T) ∧
      semivar ν (P r) - δ / (K : ℝ) < ∑ a, |ν (T a)| := fun r => by
    rcases exists_lt_of_lt_csSup (semivar_nonempty ν (P r))
      (sub_lt_self (semivar ν (P r)) (div_pos hδ hKpos)) with ⟨_, ⟨k, T, hT, hpd, rfl⟩, hlt⟩
    exact ⟨k, T, hT, hpd, hlt⟩
  choose k T hT hpd hlt using hex
  let e : (Σ r : Fin K, Fin (k r)) ≃ Fin (Fintype.card (Σ r : Fin K, Fin (k r))) :=
    Fintype.equivFin _
  let U : Fin (Fintype.card (Σ r : Fin K, Fin (k r))) → Set ℕ :=
    fun idx => T (e.symm idx).1 (e.symm idx).2
  have hUpd : Pairwise (Disjoint on U) := fun i j hij => by
    have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
    cases hi : e.symm i with
    | mk r1 a =>
      cases hj : e.symm j with
      | mk r2 b =>
        rw [hi, hj] at hne
        dsimp only [U, Function.onFun]
        rw [hi, hj]
        by_cases hr : r1 = r2
        · subst hr
          exact hpd r1 (fun hab => hne (congr_arg (Sigma.mk r1) hab))
        · exact (hP hr).mono (hT r1 a) (hT r2 b)
  have hsum : ∑ r : Fin K, ∑ a : Fin (k r), |ν (T r a)| = ∑ idx, |ν (U idx)| := by
    rw [← Fintype.sum_sigma (f := fun p : Σ r : Fin K, Fin (k r) => |ν (T p.1 p.2)|)]
    exact Fintype.sum_equiv e _ _ fun p => by dsimp only [U]; rw [e.symm_apply_apply]
  have htot : ∑ r : Fin K, (semivar ν (P r) - δ / (K : ℝ)) ≤ C0 :=
    (Finset.sum_le_sum fun r _ => (hlt r).le).trans (hsum ▸ hν _ U hUpd)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ δ hKpos.ne'] at htot
  linarith

private lemma split_infinite_set {M : Set ℕ} (hM : M.Infinite) {K : ℕ} (hK : 0 < K)
    (ν : Set ℕ → ℝ) {C0 ε : ℝ}
    (hν : ∀ (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν (T a)| ≤ C0)
    (hKC : C0 < (K : ℝ) * ε) :
    ∃ M1 : Set ℕ, M1 ⊆ M ∧ M1.Infinite ∧ semivar ν M1 < ε := by
  let enum : ℕ → ℕ := Nat.nth (· ∈ M)
  have henum_mem : ∀ m, enum m ∈ M := fun m => Nat.nth_mem_of_infinite hM m
  have henum_inj : Injective enum := (Nat.nth_strictMono hM).injective
  let P : Fin K → Set ℕ := fun r => Set.range fun q : ℕ => enum (q * K + r.1)
  have hPsub : ∀ r, P r ⊆ M := by rintro r _ ⟨q, rfl⟩; exact henum_mem _
  have hPinf : ∀ r, (P r).Infinite := fun r =>
    Set.infinite_range_of_injective fun q1 q2 h => by
      have h1 : q1 * K + r.1 = q2 * K + r.1 := henum_inj h
      exact Nat.eq_of_mul_eq_mul_right hK (Nat.add_right_cancel h1)
  have hPpd : Pairwise (Disjoint on P) := fun r1 r2 hr => by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨q1, rfl⟩ ⟨q2, heq⟩
    have h1 : (q1 * K + r1.1) % K = (q2 * K + r2.1) % K :=
      congr_arg (· % K) (henum_inj heq.symm)
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt r1.2, Nat.mod_eq_of_lt r2.2] at h1
    exact hr (Fin.ext h1)
  have hsum : ∑ r : Fin K, semivar ν (P r) < ∑ _ : Fin K, ε := by
    have : ∑ _ : Fin K, ε = (K : ℝ) * ε := by simp
    rw [this]
    exact (sum_semivar_le hν P hPpd).trans_lt hKC
  rcases Finset.exists_lt_of_sum_lt hsum with ⟨r, _, hr⟩
  exact ⟨P r, hPsub r, hPinf r, hr⟩

private lemma rosenthal_chain (ν : ℕ → Set ℕ → ℝ) {C0 ε : ℝ} (hC0 : 0 < C0) (hε : 0 < ε)
    (hν : ∀ d (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν d (T a)| ≤ C0) :
    ∃ (d : ℕ → ℕ) (M : ℕ → Set ℕ), StrictMono d ∧ (∀ j, M (j + 1) ⊆ M j) ∧
      (∀ j, d (j + 1) ∈ M j) ∧ (∀ j, semivar (ν (d j)) (M j) < ε / 2) := by
  let _ := hC0
  let K : ℕ := Nat.ceil (2 * C0 / ε) + 1
  have hK : 0 < K := Nat.succ_pos _
  have hKC : C0 < (K : ℝ) * (ε / 2) := by
    have h1 : 2 * C0 / ε < (K : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self (Nat.ceil (2 * C0 / ε)))
    have h2 : 2 * C0 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  have hstep : ∀ (p : ℕ × { S : Set ℕ // S.Infinite }),
      ∃ (q : ℕ × { S : Set ℕ // S.Infinite }),
        p.1 < q.1 ∧ q.1 ∈ p.2.1 ∧ q.2.1 ⊆ p.2.1 ∧ semivar (ν q.1) q.2.1 < ε / 2 := fun p => by
    rcases p.2.2.exists_gt p.1 with ⟨dn, hdnM, hdnGt⟩
    have htail : (p.2.1 \ Set.Iic dn).Infinite := p.2.2.sdiff (Set.finite_le_nat dn)
    rcases split_infinite_set htail hK (ν dn) (hν dn) hKC with ⟨M1, hM1sub, hM1inf, hM1var⟩
    exact ⟨(dn, ⟨M1, hM1inf⟩), hdnGt, hdnM, hM1sub.trans Set.sdiff_subset, hM1var⟩
  choose nxt hnxt using hstep
  have h0inf : (Set.Ioi (0 : ℕ)).Infinite := Set.Ioi_infinite 0
  rcases split_infinite_set h0inf hK (ν 0) (hν 0) hKC with ⟨M0, _, hM0inf, hM0var⟩
  let seq : ℕ → ℕ × { S : Set ℕ // S.Infinite } := fun j => nxt^[j] (0, ⟨M0, hM0inf⟩)
  have hsucc : ∀ j, seq (j + 1) = nxt (seq j) := fun j => Function.iterate_succ_apply' nxt j _
  refine ⟨fun j => (seq j).1, fun j => (seq j).2.1,
    strictMono_nat_of_lt_succ fun j => by rw [hsucc]; exact (hnxt (seq j)).1,
    fun j => by dsimp only; rw [hsucc]; exact (hnxt (seq j)).2.2.1,
    fun j => by dsimp only; rw [hsucc]; exact (hnxt (seq j)).2.1,
    fun j => ?_⟩
  cases j with
  | zero => exact hM0var
  | succ j => dsimp only; rw [hsucc]; exact (hnxt (seq j)).2.2.2

private lemma exists_good_head {S : Set ℕ} (hS : S.Infinite) (d : ℕ → ℕ) (hd : Injective d)
    (ν : ℕ → Set ℕ → ℝ) {C0 δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ m (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν m (T a)| ≤ C0) :
    ∃ a ∈ S, ({ j ∈ S | a < j ∧ |ν (d j) {d a}| < δ }).Infinite := by
  by_contra hall
  let N : ℕ := Nat.ceil (C0 / δ) + 1
  let b : Fin N → ℕ := fun u => Nat.nth (· ∈ S) u.1
  have hbS : ∀ u, b u ∈ S := fun u => Nat.nth_mem_of_infinite hS u.1
  have hbinj : Injective b := fun u1 u2 h =>
    Fin.ext ((Nat.nth_strictMono hS).injective h)
  have hfin : ∀ u : Fin N, ({ j ∈ S | b u < j ∧ |ν (d j) {d (b u)}| < δ }).Finite := fun u =>
    Set.not_infinite.mp fun hinf => hall ⟨b u, hbS u, hinf⟩
  let bad : Set ℕ := (⋃ u : Fin N, { j ∈ S | j ≤ b u }) ∪
    (⋃ u : Fin N, { j ∈ S | b u < j ∧ |ν (d j) {d (b u)}| < δ })
  have hbadFin : bad.Finite :=
    (Set.finite_iUnion fun u => (Set.finite_le_nat (b u)).subset fun _ h => h.2).union
      (Set.finite_iUnion hfin)
  rcases (hS.sdiff hbadFin).nonempty with ⟨j, hjS, hjnot⟩
  have hge : ∀ u : Fin N, δ ≤ |ν (d j) {d (b u)}| := fun u => by
    have hgt : b u < j := not_le.mp fun hle =>
      hjnot (Or.inl (Set.mem_iUnion.mpr ⟨u, hjS, hle⟩))
    exact not_lt.mp fun hlt =>
      hjnot (Or.inr (Set.mem_iUnion.mpr ⟨u, hjS, hgt, hlt⟩))
  have hpd : Pairwise (Disjoint on (fun u : Fin N => ({d (b u)} : Set ℕ))) := fun u1 u2 hu =>
    Set.disjoint_singleton.mpr (hd.ne (hbinj.ne hu))
  have hle : (N : ℝ) * δ ≤ C0 := by
    calc (N : ℝ) * δ = ∑ _ : Fin N, δ := by simp
      _ ≤ ∑ u : Fin N, |ν (d j) {d (b u)}| := Finset.sum_le_sum fun u _ => hge u
      _ ≤ C0 := hν (d j) N _ hpd
  have hgt : C0 < (N : ℝ) * δ := by
    have h1 : C0 / δ < (N : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    exact (div_lt_iff₀ hδ).mp h1
  linarith

private noncomputable def thinStep (d : ℕ → ℕ) (hd : Injective d)
    (ν : ℕ → Set ℕ → ℝ) (C0 ε : ℝ) (hε : 0 < ε)
    (hν : ∀ m (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν m (T a)| ≤ C0) :
    ℕ → ℕ × { S : Set ℕ // S.Infinite }
  | 0 =>
    have hex := exists_good_head Set.infinite_univ d hd ν
      (by positivity : 0 < ε / (2 : ℝ) ^ 2) hν
    let a0 := Classical.choose hex
    let hspec := Classical.choose_spec hex
    (a0, ⟨{ j ∈ Set.univ | a0 < j ∧ |ν (d j) {d a0}| < ε / (2 : ℝ) ^ 2 }, hspec.2⟩)
  | t + 1 =>
    let prev := thinStep d hd ν C0 ε hε hν t
    have hδ : 0 < ε / (2 : ℝ) ^ (t + 3) := by positivity
    have hex := exists_good_head prev.2.2 d hd ν hδ hν
    let at1 := Classical.choose hex
    let hspec := Classical.choose_spec hex
    (at1, ⟨{ j ∈ prev.2.1 | at1 < j ∧ |ν (d j) {d at1}| < ε / (2 : ℝ) ^ (t + 3) }, hspec.2⟩)

private lemma rosenthal_lemma (ν : ℕ → Set ℕ → ℝ) {C0 ε : ℝ} (hC0 : 0 < C0) (hε : 0 < ε)
    (hadd : ∀ m (S T : Set ℕ), Disjoint S T → ν m (S ∪ T) = ν m S + ν m T)
    (hν : ∀ m (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) → ∑ a, |ν m (T a)| ≤ C0) :
    ∃ D : Set ℕ, D.Infinite ∧ ∀ m ∈ D, |ν m (D \ {m})| < ε := by
  obtain ⟨d, M, hd_mono, hMsub, hd_mem, hMvar⟩ := rosenthal_chain ν hC0 hε hν
  have hMchain : ∀ {j l}, j < l → d l ∈ M j := by
    intro j l hjl
    have hsub : ∀ p q, p ≤ q → M q ⊆ M p := fun p q hpq => by
      induction hpq with
      | refl => exact Set.Subset.rfl
      | @step q _ ihq => exact (hMsub q).trans ihq
    exact hsub j (l - 1) (by omega)
      (by simpa [show l - 1 + 1 = l by omega] using hd_mem (l - 1))
  let th := thinStep d hd_mono.injective ν C0 ε hε hν
  let a : ℕ → ℕ := fun t => (th t).1
  let S : ℕ → Set ℕ := fun t => (th t).2.1
  have hSsub : ∀ t, S (t + 1) ⊆ S t := fun t _ hx => hx.1
  have ha_mem : ∀ t, a (t + 1) ∈ S t := fun t =>
    (Classical.choose_spec (exists_good_head (th t).2.2 d hd_mono.injective ν
      (by positivity : 0 < ε / (2 : ℝ) ^ (t + 3)) hν)).1
  have hSprop : ∀ t j, j ∈ S t → a t < j ∧ |ν (d j) {d (a t)}| < ε / (2 : ℝ) ^ (t + 2) := by
    intro t j hj
    cases t with
    | zero => exact hj.2
    | succ t => exact hj.2
  have hSchain : ∀ {u t}, u < t → a t ∈ S u := by
    intro u t hut
    have hsub : ∀ p q, p ≤ q → S q ⊆ S p := fun p q hpq => by
      induction hpq with
      | refl => exact Set.Subset.rfl
      | @step q _ ihq => exact (hSsub q).trans ihq
    exact hsub u (t - 1) (by omega) (by simpa [show t - 1 + 1 = t by omega] using ha_mem (t - 1))
  have ha_mono : StrictMono a := fun u t hut => (hSprop u (a t) (hSchain hut)).1
  let c : ℕ → ℕ := fun t => d (a t)
  have hc_mono : StrictMono c := hd_mono.comp ha_mono
  have hν0 : ∀ m, ν m ∅ = 0 := fun m => by
    have := hadd m ∅ ∅ (Set.disjoint_empty ∅)
    simp at this; linarith
  have hνfin : ∀ m (F : Finset ℕ), |ν m ((F.image c : Finset ℕ) : Set ℕ)| ≤
      ∑ u ∈ F, |ν m {c u}| := fun m F => by
    classical
    induction F using Finset.induction_on with
    | empty => simp [hν0 m]
    | @insert u F hu ih =>
      rw [Finset.image_insert, Finset.coe_insert, Set.insert_eq,
        hadd m {c u} _ (Set.disjoint_singleton_left.mpr fun hmem => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨v, hv, hvu⟩
          exact hu (hc_mono.injective hvu ▸ hv)),
        Finset.sum_insert hu]
      exact (abs_add_le _ _).trans (add_le_add_right ih _)
  refine ⟨Set.range c, Set.infinite_range_of_injective hc_mono.injective, ?_⟩
  rintro _ ⟨t, rfl⟩
  let head : Set ℕ := ((Finset.range t).image c : Finset ℕ)
  let tail : Set ℕ := { x | ∃ u, t < u ∧ c u = x }
  have hsplit : Set.range c \ {c t} = head ∪ tail := by
    ext x; constructor
    · rintro ⟨⟨u, rfl⟩, hne⟩
      have hut : u ≠ t := fun h => hne (by simp [h])
      rcases lt_or_gt_of_ne hut with hlt | hgt
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hlt, rfl⟩))
      · exact Or.inr ⟨u, hgt, rfl⟩
    · rintro (hx | ⟨u, hgt, rfl⟩)
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
        have hlt : u < t := Finset.mem_range.mp hu
        exact ⟨⟨u, rfl⟩, by simp [hc_mono.injective.ne hlt.ne]⟩
      · exact ⟨⟨u, rfl⟩, by simp [hc_mono.injective.ne hgt.ne']⟩
  have hdisj : Disjoint head tail := Set.disjoint_left.mpr fun x hx1 hx2 => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx1) with ⟨u1, hu1, rfl⟩
    rcases hx2 with ⟨u2, hu2, heq⟩
    have := hc_mono.injective heq
    have := Finset.mem_range.mp hu1
    omega
  have hhead : |ν (c t) head| ≤ ε / 2 := by
    calc |ν (c t) head| ≤ ∑ u ∈ Finset.range t, |ν (c t) {c u}| := hνfin (c t) (Finset.range t)
      _ ≤ ∑ u ∈ Finset.range t, ε / (2 : ℝ) ^ (u + 2) := Finset.sum_le_sum fun u hu =>
          (hSprop u (a t) (hSchain (Finset.mem_range.mp hu))).2.le
      _ ≤ ε / 2 := by
          have hgeom : ∀ r : ℕ, ∑ u ∈ Finset.range r, (1 : ℝ) / (2 : ℝ) ^ (u + 2) =
              1 / 2 - 1 / (2 : ℝ) ^ (r + 1) := fun r => by
            induction r with
            | zero => norm_num
            | succ r ih => rw [Finset.sum_range_succ, ih]; ring
          have hrew : ∑ u ∈ Finset.range t, ε / (2 : ℝ) ^ (u + 2) =
              ε * ∑ u ∈ Finset.range t, (1 : ℝ) / (2 : ℝ) ^ (u + 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          rw [hrew, hgeom t]
          have : 0 < ε * (1 / (2 : ℝ) ^ (t + 1)) := by positivity
          linarith
  have htailSub : tail ⊆ M (a t) := by
    rintro _ ⟨u, hgt, rfl⟩
    exact hMchain (ha_mono hgt)
  have htail : |ν (c t) tail| < ε / 2 :=
    (abs_le_semivar (hν (c t)) htailSub).trans_lt (hMvar (a t))
  rw [hsplit, hadd (c t) head tail hdisj]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-! ### Part 4: Separable sub-$\sigma$-algebra projection and finite-rank approximations on
$L_1(\mu)$ -/

private def boolAtom {Ω : Type u} (E : ℕ → Set Ω) (d : ℕ) (β : Fin d → Bool) : Set Ω :=
  ⋂ k : Fin d, if β k then E k.1 else (E k.1)ᶜ

private def nzAtoms (d : ℕ) : Finset (Fin d → Bool) :=
  Finset.univ.filter fun β => ∃ k : Fin d, β k = true

private lemma measurableSet_boolAtom {Ω : Type u} [MeasurableSpace Ω] {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (d : ℕ) (β : Fin d → Bool) :
    MeasurableSet (boolAtom E d β) :=
  MeasurableSet.iInter fun k => by split_ifs; exacts [hE k.1, (hE k.1).compl]

private lemma measure_boolAtom_ne_top {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} (hEf : ∀ k, μ (E k) ≠ ⊤) {d : ℕ} {β : Fin d → Bool}
    (hβ : β ∈ nzAtoms d) : μ (boolAtom E d β) ≠ ⊤ := by
  rcases (Finset.mem_filter.mp hβ).2 with ⟨k, hk⟩
  refine ne_top_of_le_ne_top (hEf k.1) (measure_mono fun ω hω => ?_)
  have := Set.mem_iInter.mp hω k
  simpa [hk] using this

private lemma disjoint_boolAtom {Ω : Type u} (E : ℕ → Set Ω) (d : ℕ)
    {β1 β2 : Fin d → Bool} (hne : β1 ≠ β2) :
    Disjoint (boolAtom E d β1) (boolAtom E d β2) := by
  refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
  have : ∃ k : Fin d, β1 k ≠ β2 k := not_forall.mp fun h => hne (funext h)
  rcases this with ⟨k, hk⟩
  have hk1 := Set.mem_iInter.mp h1 k
  have hk2 := Set.mem_iInter.mp h2 k
  cases h1b : β1 k <;> cases h2b : β2 k
  · exact hk (h1b.trans h2b.symm)
  · simp [h1b] at hk1; simp [h2b] at hk2; exact hk1 hk2
  · simp [h1b] at hk1; simp [h2b] at hk2; exact hk2 hk1
  · exact hk (h1b.trans h2b.symm)

private noncomputable def atomOf {Ω : Type u} (E : ℕ → Set Ω) (d : ℕ) (ω : Ω) :
    Fin d → Bool := by
  classical exact fun k => if ω ∈ E k.1 then true else false

private lemma mem_boolAtom_iff {Ω : Type u} (E : ℕ → Set Ω) (d : ℕ) (β : Fin d → Bool)
    (ω : Ω) : ω ∈ boolAtom E d β ↔ atomOf E d ω = β := by
  classical
  simp only [boolAtom, Set.mem_iInter, atomOf, funext_iff]
  refine forall_congr' fun k => ?_
  cases β k <;> simp

private lemma l1_norm_eq_integral_norm {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (v : Lp ℝ 1 μ) : ‖v‖ = ∫ ω, ‖v ω‖ ∂μ := by
  rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable v),
    eLpNorm_one_eq_lintegral_enorm]

private noncomputable def setIntCLM {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Set Ω) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ ω in S, v ω ∂μ
      map_add' := fun v w => by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add v w))]
        exact integral_add (L1.integrable_coeFn v).integrableOn (L1.integrable_coeFn w).integrableOn
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c v))]
        exact integral_smul c _ }
    1 fun v => by
      rw [one_mul, Real.norm_eq_abs, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [l1_norm_eq_integral_norm]
      exact setIntegral_le_integral (L1.integrable_coeFn v).norm
        (Eventually.of_forall fun _ => norm_nonneg _)

private noncomputable def posAtoms {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Set Ω) (d : ℕ) : Finset (Fin d → Bool) := by
  classical exact (nzAtoms d).filter fun β => μ (boolAtom E d β) ≠ 0

private noncomputable def atomUnit {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    (d : ℕ) (β : Fin d → Bool) : Lp ℝ 1 μ :=
  if hβ : β ∈ nzAtoms d then
    indicatorConstLp 1 (measurableSet_boolAtom hE d β) (measure_boolAtom_ne_top hEf hβ)
      (μ.real (boolAtom E d β))⁻¹
  else 0

private lemma norm_atomUnit {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    {d : ℕ} {β : Fin d → Bool} (hβ : β ∈ posAtoms μ E d) :
    ‖atomUnit μ hE hEf d β‖ = 1 := by
  classical
  obtain ⟨hnz, hne0⟩ := Finset.mem_filter.mp hβ
  have hpos : 0 < μ.real (boolAtom E d β) :=
    ENNReal.toReal_pos hne0 (measure_boolAtom_ne_top hEf hnz)
  rw [atomUnit, dif_pos hnz, norm_indicatorConstLp one_ne_zero ENNReal.coe_ne_top]
  simp [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private noncomputable def finProj {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    (d : ℕ) : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  ∑ β ∈ posAtoms μ E d, (setIntCLM μ (boolAtom E d β)).smulRight (atomUnit μ hE hEf d β)

private lemma smul_indicatorConstLp_eq {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) (c a : ℝ) :
    c • indicatorConstLp (μ := μ) 1 hs hμs a = indicatorConstLp 1 hs hμs (c * a) := by
  ext1
  filter_upwards [Lp.coeFn_smul c (indicatorConstLp (μ := μ) 1 hs hμs a),
    indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs) (hμs := hμs) (c := a),
    indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs) (hμs := hμs) (c := c * a)]
    with ω h1 h2 h3
  rw [h1, Pi.smul_apply, h2, h3]
  by_cases hω : ω ∈ s <;> simp [hω]

private lemma norm_finProj_apply_le {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    (d : ℕ) (v : Lp ℝ 1 μ) : ‖finProj μ hE hEf d v‖ ≤ ‖v‖ := by
  classical
  simp only [finProj, sum_apply, ContinuousLinearMap.smulRight_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ β ∈ posAtoms μ E d, ‖setIntCLM μ (boolAtom E d β) v • atomUnit μ hE hEf d β‖
      ≤ ∑ β ∈ posAtoms μ E d, ∫ ω in boolAtom E d β, ‖v ω‖ ∂μ := by
        refine Finset.sum_le_sum fun β hβ => ?_
        rw [norm_smul, norm_atomUnit μ hE hEf hβ, mul_one]
        exact norm_integral_le_integral_norm _
    _ = ∫ ω in ⋃ β ∈ posAtoms μ E d, boolAtom E d β, ‖v ω‖ ∂μ := by
        refine (integral_biUnion_finset (posAtoms μ E d)
          (fun β _ => measurableSet_boolAtom hE d β)
          (fun β1 _ β2 _ hne => disjoint_boolAtom E d hne)
          (fun β _ => (L1.integrable_coeFn v).norm.integrableOn)).symm
    _ ≤ ‖v‖ := by
        rw [l1_norm_eq_integral_norm]
        exact setIntegral_le_integral (L1.integrable_coeFn v).norm
          (Eventually.of_forall fun _ => norm_nonneg _)

private lemma finProj_atom {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    {d : ℕ} {γ : Fin d → Bool} (hγ : γ ∈ nzAtoms d) :
    finProj μ hE hEf d
      (indicatorConstLp 1 (measurableSet_boolAtom hE d γ) (measure_boolAtom_ne_top hEf hγ) 1) =
    indicatorConstLp 1 (measurableSet_boolAtom hE d γ) (measure_boolAtom_ne_top hEf hγ) 1 := by
  classical
  set w := indicatorConstLp 1 (measurableSet_boolAtom hE d γ)
    (measure_boolAtom_ne_top hEf hγ) (1 : ℝ)
  by_cases h0 : μ (boolAtom E d γ) = 0
  · have hw0 : w = 0 := norm_eq_zero.mp (by
      rw [norm_indicatorConstLp one_ne_zero ENNReal.coe_ne_top]
      simp [Measure.real, h0])
    simp [hw0]
  have hγpos : γ ∈ posAtoms μ E d := Finset.mem_filter.mpr ⟨hγ, h0⟩
  simp only [finProj, sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [Finset.sum_eq_single γ]
  · have hint : setIntCLM μ (boolAtom E d γ) w = μ.real (boolAtom E d γ) := by
      change ∫ ω in boolAtom E d γ, w ω ∂μ = μ.real (boolAtom E d γ)
      rw [integral_congr_ae (ae_restrict_of_ae (indicatorConstLp_coeFn (p := 1))),
        setIntegral_indicator (measurableSet_boolAtom hE d γ), Set.inter_self, setIntegral_const,
        smul_eq_mul, mul_one]
    have hpos : 0 < μ.real (boolAtom E d γ) :=
      ENNReal.toReal_pos h0 (measure_boolAtom_ne_top hEf hγ)
    rw [hint, atomUnit, dif_pos hγ, smul_indicatorConstLp_eq,
      mul_inv_cancel₀ hpos.ne']
  · intro β _ hne
    have hint : setIntCLM μ (boolAtom E d β) w = 0 := by
      change ∫ ω in boolAtom E d β, w ω ∂μ = 0
      rw [integral_congr_ae (ae_restrict_of_ae (indicatorConstLp_coeFn (p := 1))),
        setIntegral_indicator (measurableSet_boolAtom hE d γ),
        (disjoint_boolAtom E d hne).inter_eq, setIntegral_empty]
    rw [hint, zero_smul]
  · intro hnot; exact (hnot hγpos).elim

private lemma indicatorConstLp_biUnion_finset {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} [DecidableEq ι] (G : Finset ι) (S : ι → Set Ω)
    (hS : ∀ i ∈ G, MeasurableSet (S i)) (hSf : ∀ i ∈ G, μ (S i) ≠ ⊤)
    (hpd : (G : Set ι).PairwiseDisjoint S)
    (hU : MeasurableSet (⋃ i ∈ G, S i)) (hUf : μ (⋃ i ∈ G, S i) ≠ ⊤) :
    indicatorConstLp (μ := μ) 1 hU hUf (1 : ℝ) =
      ∑ i ∈ G.attach, indicatorConstLp 1 (hS i.1 i.2) (hSf i.1 i.2) (1 : ℝ) := by
  induction G using Finset.induction_on with
  | empty =>
    rw [Finset.attach_empty, Finset.sum_empty]
    ext1
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hU) (hμs := hUf)
      (c := (1 : ℝ)), Lp.coeFn_zero ℝ 1 μ] with ω h1 h2
    rw [h1, h2]; simp
  | @insert a G ha ih =>
    have hS1 : ∀ i ∈ G, MeasurableSet (S i) := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hSf1 : ∀ i ∈ G, μ (S i) ≠ ⊤ := fun i hi => hSf i (Finset.mem_insert_of_mem hi)
    have hpd1 : (G : Set ι).PairwiseDisjoint S :=
      hpd.subset (Finset.coe_subset.mpr (Finset.subset_insert a G))
    have hU1 : MeasurableSet (⋃ i ∈ G, S i) := Finset.measurableSet_biUnion G hS1
    have hUf1 : μ (⋃ i ∈ G, S i) ≠ ⊤ :=
      ne_top_of_le_ne_top hUf
        (measure_mono (Set.biUnion_subset_biUnion_left (Finset.subset_insert a G)))
    have hdisj : Disjoint (S a) (⋃ i ∈ G, S i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi =>
        hpd (Finset.mem_insert_self a G) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hhead : indicatorConstLp (μ := μ) 1 hU hUf (1 : ℝ) =
        indicatorConstLp 1 (hS a (Finset.mem_insert_self a G))
          (hSf a (Finset.mem_insert_self a G)) (1 : ℝ) +
        indicatorConstLp 1 hU1 hUf1 (1 : ℝ) := by
      ext1
      filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hU) (hμs := hUf)
          (c := (1 : ℝ)),
        Lp.coeFn_add (indicatorConstLp (μ := μ) 1 (hS a (Finset.mem_insert_self a G))
            (hSf a (Finset.mem_insert_self a G)) (1 : ℝ))
          (indicatorConstLp 1 hU1 hUf1 (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hS a (Finset.mem_insert_self a G))
          (hμs := hSf a (Finset.mem_insert_self a G)) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hU1) (hμs := hUf1) (c := (1 : ℝ))]
        with ω h0 hadd h1 h2
      rw [h0, hadd, Pi.add_apply, h1, h2, Finset.set_biUnion_insert]
      by_cases hωa : ω ∈ S a
      · have hωG : ω ∉ ⋃ i ∈ G, S i := Set.disjoint_left.mp hdisj hωa
        simp [hωa, hωG]
      · by_cases hωG : ω ∈ ⋃ i ∈ G, S i <;> simp [hωa, hωG]
    rw [hhead, ih hS1 hSf1 hpd1 hU1 hUf1, Finset.attach_insert,
      Finset.sum_insert (fun h => by
        rcases Finset.mem_image.mp h with ⟨⟨x, hx⟩, _, hxa⟩
        exact ha (Subtype.mk.inj hxa ▸ hx)),
      Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))]

private def convSet {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤) :
    Set (Lp ℝ 1 μ) :=
  { v | Tendsto (fun d => finProj μ hE hEf d v) atTop (nhds v) }

private lemma convSet_zero {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤) :
    (0 : Lp ℝ 1 μ) ∈ convSet μ hE hEf := by
  simp [convSet]

private lemma convSet_add {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    {v w : Lp ℝ 1 μ} (hv : v ∈ convSet μ hE hEf) (hw : w ∈ convSet μ hE hEf) :
    v + w ∈ convSet μ hE hEf := by
  simpa [convSet, map_add] using hv.add hw

private lemma convSet_smul {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    (c : ℝ) {v : Lp ℝ 1 μ} (hv : v ∈ convSet μ hE hEf) :
    c • v ∈ convSet μ hE hEf := by
  simpa [convSet, map_smul] using hv.const_smul c

private lemma convSet_sub {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    {v w : Lp ℝ 1 μ} (hv : v ∈ convSet μ hE hEf) (hw : w ∈ convSet μ hE hEf) :
    v - w ∈ convSet μ hE hEf := by
  simpa [convSet, map_sub] using hv.sub hw

private lemma isClosed_convSet {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤) :
    IsClosed (convSet μ hE hEf) := by
  rw [← closure_subset_iff_isClosed]
  intro v hv
  rw [Metric.mem_closure_iff] at hv
  change Tendsto (fun d => finProj μ hE hEf d v) atTop (nhds v)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hv (ε / 3) (by linarith) with ⟨w, hw, hvw⟩
  rw [dist_eq_norm] at hvw
  rcases Metric.tendsto_atTop.mp hw (ε / 3) (by linarith) with ⟨N, hN⟩
  refine ⟨N, fun d hd => ?_⟩
  rw [dist_eq_norm]
  have hwd : ‖finProj μ hE hEf d w - w‖ < ε / 3 := by simpa [dist_eq_norm] using hN d hd
  have h1 : ‖finProj μ hE hEf d (v - w)‖ ≤ ‖v - w‖ := norm_finProj_apply_le μ hE hEf d (v - w)
  have htri : ‖finProj μ hE hEf d v - v‖ ≤
      ‖finProj μ hE hEf d (v - w)‖ + ‖finProj μ hE hEf d w - w‖ + ‖w - v‖ := by
    have heq : finProj μ hE hEf d v - v =
        (finProj μ hE hEf d (v - w) + (finProj μ hE hEf d w - w)) + (w - v) := by
      simp [map_sub]
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_sub_rev w v] at htri
  linarith

private lemma ind_in_convSet_of_local {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
    {S : Set Ω} (hS : MeasurableSet S) (hSf : μ S ≠ ⊤) (d0 : ℕ)
    (hsub : S ⊆ ⋃ k < d0, E k)
    (hloc : ∀ ω1 ω2, (∀ k < d0, (ω1 ∈ E k ↔ ω2 ∈ E k)) → ω1 ∈ S → ω2 ∈ S) :
    indicatorConstLp 1 hS hSf (1 : ℝ) ∈ convSet μ hE hEf := by
  classical
  refine tendsto_atTop_of_eventually_const (i₀ := d0) fun d hd => ?_
  let G : Finset (Fin d → Bool) := (nzAtoms d).filter fun β => (boolAtom E d β ∩ S).Nonempty
  have hdecomp : S = ⋃ β ∈ G, boolAtom E d β := by
    ext ω; constructor
    · intro hω
      rcases Set.mem_iUnion₂.mp (hsub hω) with ⟨k, hk, hωk⟩
      have hnz : atomOf E d ω ∈ nzAtoms d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨k, hk.trans_le hd⟩, by simp [atomOf, hωk]⟩
      have hmem : ω ∈ boolAtom E d (atomOf E d ω) := (mem_boolAtom_iff E d _ ω).mpr rfl
      exact Set.mem_iUnion₂.mpr
        ⟨atomOf E d ω, Finset.mem_filter.mpr ⟨hnz, ⟨ω, hmem, hω⟩⟩, hmem⟩
    · intro hω
      rcases Set.mem_iUnion₂.mp hω with ⟨β, hβG, hωβ⟩
      rcases (Finset.mem_filter.mp hβG).2 with ⟨ω0, hω0β, hω0S⟩
      refine hloc ω0 ω (fun k hk => ?_) hω0S
      have h1 := congr_fun ((mem_boolAtom_iff E d β ω0).mp hω0β) ⟨k, hk.trans_le hd⟩
      have h2 := congr_fun ((mem_boolAtom_iff E d β ω).mp hωβ) ⟨k, hk.trans_le hd⟩
      have h12 := h1.trans h2.symm
      dsimp [atomOf] at h12
      by_cases ha : ω0 ∈ E k <;> by_cases hb : ω ∈ E k <;> simp [ha, hb] at h12 ⊢
  have hGnz : ∀ β ∈ G, β ∈ nzAtoms d := fun β hβ => (Finset.mem_filter.mp hβ).1
  have hU : MeasurableSet (⋃ β ∈ G, boolAtom E d β) := hdecomp ▸ hS
  have hUf : μ (⋃ β ∈ G, boolAtom E d β) ≠ ⊤ := hdecomp ▸ hSf
  have heq : indicatorConstLp (μ := μ) 1 hS hSf (1 : ℝ) = indicatorConstLp 1 hU hUf (1 : ℝ) := by
    ext1
    refine indicatorConstLp_coeFn.trans ?_
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hU) (hμs := hUf)
      (c := (1 : ℝ))] with ω hω
    rw [hω, ← hdecomp]
  rw [heq, indicatorConstLp_biUnion_finset μ G (boolAtom E d)
    (fun β _ => measurableSet_boolAtom hE d β)
    (fun β hβ => measure_boolAtom_ne_top hEf (hGnz β hβ))
    (fun β1 _ β2 _ hne => disjoint_boolAtom E d hne) hU hUf, map_sum]
  exact Finset.sum_congr rfl fun β _ => finProj_atom μ hE hEf (hGnz β.1 β.2)

private lemma norm_condExpL1CLM_apply_le {Ω : Type u} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) (ν : Measure Ω) [SigmaFinite (ν.trim hm)] (g : Lp ℝ 1 ν) :
    ‖condExpL1CLM ℝ hm ν g‖ ≤ ‖g‖ := by
  refine Lp.induction (p := 1) (μ := ν) ENNReal.coe_ne_top
    (fun g => ‖condExpL1CLM ℝ hm ν g‖ ≤ ‖g‖) ?_ ?_ ?_ g
  · intro c s hs hνs
    rw [Lp.simpleFunc.coe_indicatorConst, condExpL1CLM_indicatorConstLp hs hνs.ne c,
      norm_indicatorConstLp one_ne_zero ENNReal.coe_ne_top]
    simpa [mul_comm] using norm_condExpInd_apply_le (hm := hm) (μ := ν) (s := s) c
  · intro f1 f2 hf1 hf2 hdisj h1 h2
    rw [map_add]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hi1 : Integrable f1 ν := memLp_one_iff_integrable.mp hf1
    have hi2 : Integrable f2 ν := memLp_one_iff_integrable.mp hf2
    rw [l1_norm_eq_integral_norm, l1_norm_eq_integral_norm, l1_norm_eq_integral_norm,
      integral_congr_ae (hf1.coeFn_toLp.mono fun _ h => congr_arg norm h),
      integral_congr_ae (hf2.coeFn_toLp.mono fun _ h => congr_arg norm h),
      ← integral_add hi1.norm hi2.norm]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_add (hf1.toLp f1) (hf2.toLp f2), hf1.coeFn_toLp, hf2.coeFn_toLp]
      with ω hadd hc1 hc2
    change ‖f1 ω‖ + ‖f2 ω‖ = ‖(hf1.toLp f1 + hf2.toLp f2) ω‖
    rw [hadd, Pi.add_apply, hc1, hc2]
    by_cases hω1 : f1 ω = 0
    · simp [hω1]
    · have hω2 : f2 ω = 0 := Function.notMem_support.mp
        (Set.disjoint_left.mp hdisj (Function.mem_support.mpr hω1))
      simp [hω2]
  · exact isClosed_le (continuous_norm.comp (condExpL1CLM ℝ hm ν).continuous) continuous_norm

private noncomputable def restrictL1CLM {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (U0 : Set Ω) : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 (μ.restrict U0) :=
  LinearMap.mkContinuous
    { toFun := fun v => (Lp.memLp v).restrict U0 |>.toLp v
      map_add' := fun v w => by
        ext1
        refine ((Lp.memLp (v + w)).restrict U0).coeFn_toLp.trans ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add v w),
          ((Lp.memLp v).restrict U0).coeFn_toLp, ((Lp.memLp w).restrict U0).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp v).restrict U0).toLp v) (((Lp.memLp w).restrict U0).toLp w)]
          with ω h1 h2 h3 h4
        rw [h4, Pi.add_apply, h2, h3, h1, Pi.add_apply]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        ext1
        refine ((Lp.memLp (c • v)).restrict U0).coeFn_toLp.trans ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c v),
          ((Lp.memLp v).restrict U0).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp v).restrict U0).toLp v)] with ω h1 h2 h3
        rw [h3, Pi.smul_apply, h2, h1, Pi.smul_apply] }
    1 fun v => by
      change ‖((Lp.memLp v).restrict U0).toLp v‖ ≤ 1 * ‖v‖
      rw [one_mul, l1_norm_eq_integral_norm, l1_norm_eq_integral_norm,
        integral_congr_ae
          (((Lp.memLp v).restrict U0).coeFn_toLp.mono fun _ h => congr_arg norm h)]
      exact setIntegral_le_integral (L1.integrable_coeFn v).norm
        (Eventually.of_forall fun _ => norm_nonneg _)

private lemma memLp_indicator_of_restrict {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {U0 : Set Ω} (hU0 : MeasurableSet U0) (g : Lp ℝ 1 (μ.restrict U0)) :
    MemLp (U0.indicator g) 1 μ := by
  rw [memLp_one_iff_integrable, integrable_indicator_iff hU0]
  exact L1.integrable_coeFn g

private noncomputable def extendL1CLM {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {U0 : Set Ω} (hU0 : MeasurableSet U0) : Lp ℝ 1 (μ.restrict U0) →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_indicator_of_restrict μ hU0 g).toLp (U0.indicator g)
      map_add' := fun g1 g2 => by
        ext1
        refine (memLp_indicator_of_restrict μ hU0 (g1 + g2)).coeFn_toLp.trans ?_
        have hae : U0.indicator (g1 + g2 : Lp ℝ 1 (μ.restrict U0)) =ᵐ[μ]
            U0.indicator g1 + U0.indicator g2 := by
          have h0 := (ae_restrict_iff' hU0).mp (Lp.coeFn_add g1 g2)
          filter_upwards [h0] with ω hω
          by_cases hωU : ω ∈ U0
          · rw [Set.indicator_of_mem hωU, Pi.add_apply, Set.indicator_of_mem hωU,
              Set.indicator_of_mem hωU]
            exact hω hωU
          · simp [Set.indicator_of_notMem hωU]
        filter_upwards [hae, (memLp_indicator_of_restrict μ hU0 g1).coeFn_toLp,
          (memLp_indicator_of_restrict μ hU0 g2).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicator_of_restrict μ hU0 g1).toLp _)
            ((memLp_indicator_of_restrict μ hU0 g2).toLp _)] with ω h1 h2 h3 h4
        rw [h4, Pi.add_apply, h2, h3, h1, Pi.add_apply]
      map_smul' := fun c g => by
        simp only [RingHom.id_apply]
        ext1
        refine (memLp_indicator_of_restrict μ hU0 (c • g)).coeFn_toLp.trans ?_
        have hae : U0.indicator (c • g : Lp ℝ 1 (μ.restrict U0)) =ᵐ[μ]
            c • U0.indicator g := by
          have h0 := (ae_restrict_iff' hU0).mp (Lp.coeFn_smul c g)
          filter_upwards [h0] with ω hω
          by_cases hωU : ω ∈ U0
          · rw [Set.indicator_of_mem hωU, Pi.smul_apply, Set.indicator_of_mem hωU]
            exact hω hωU
          · simp [Set.indicator_of_notMem hωU]
        filter_upwards [hae, (memLp_indicator_of_restrict μ hU0 g).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicator_of_restrict μ hU0 g).toLp _)] with ω h1 h2 h3
        rw [h3, Pi.smul_apply, h2, h1, Pi.smul_apply] }
    1 fun g => by
      change ‖(memLp_indicator_of_restrict μ hU0 g).toLp (U0.indicator g)‖ ≤ 1 * ‖g‖
      rw [one_mul, l1_norm_eq_integral_norm, l1_norm_eq_integral_norm,
        integral_congr_ae
          ((memLp_indicator_of_restrict μ hU0 g).coeFn_toLp.mono fun _ h => congr_arg norm h)]
      have hnorm : (fun ω => ‖U0.indicator g ω‖) = U0.indicator (fun ω => ‖g ω‖) := by
        ext ω; by_cases h : ω ∈ U0 <;> simp [h]
      rw [hnorm, integral_indicator hU0]

private abbrev genMS {Ω : Type u} (E : ℕ → Set Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (Set.range E)

private lemma memLp_indicator_of_trim {Ω : Type u} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    (μ : @Measure Ω m0) {U0 : Set Ω} (hU0 : MeasurableSet[m] U0)
    (u : Lp ℝ 1 ((μ.restrict U0).trim hm)) :
    MemLp (U0.indicator u) 1 μ := by
  have hsm : AEStronglyMeasurable[m] u ((μ.restrict U0).trim hm) := Lp.aestronglyMeasurable u
  rcases hsm with ⟨u0, hu0m, hu0ae⟩
  have hae2 : (u : Ω → ℝ) =ᵐ[μ.restrict U0] u0 := ae_eq_of_ae_eq_trim hu0ae
  have hu0mem : MemLp (U0.indicator u0) 1 μ := by
    rw [memLp_one_iff_integrable, integrable_indicator_iff (hm U0 hU0)]
    refine ⟨(hu0m.mono hm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, ← lintegral_trim hm hu0m.enorm]
    have hlt := (Lp.memLp u).2
    rwa [eLpNorm_one_eq_lintegral_enorm,
      lintegral_congr_ae (hu0ae.mono fun _ h => congr_arg (fun x : ℝ => ‖x‖ₑ) h)] at hlt
  refine hu0mem.ae_eq ?_
  have h0 := (ae_restrict_iff' (hm U0 hU0)).mp hae2.symm
  filter_upwards [h0] with ω hω
  by_cases hωU : ω ∈ U0
  · simp [Set.indicator_of_mem hωU, hω hωU]
  · simp [Set.indicator_of_notMem hωU]

private lemma exists_l1_approximations {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (fam : (Σ n : ℕ, Fin (n + 1)) → C(K, Lp ℝ 1 μ)) :
    ∃ (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k)) (hEf : ∀ k, μ (E k) ≠ ⊤)
      (Pinf : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ),
      (∀ v, ‖Pinf v‖ ≤ ‖v‖) ∧
      (∀ v, Pinf v ∈ convSet μ hE hEf) ∧
      (∀ idx t, Pinf (fam idx t) = fam idx t) := by
  let FinMeas : Type u := { s : Set Ω // MeasurableSet s ∧ μ s ≠ ⊤ }
  have hdense : ∀ (v : Lp ℝ 1 μ) (ε : ℝ), 0 < ε →
      ∃ G : Finset FinMeas, ∃ c : FinMeas → ℝ,
        ‖v - ∑ s ∈ G, c s • indicatorConstLp 1 s.2.1 s.2.2 (1 : ℝ)‖ < ε := by
    let S0 : Submodule ℝ (Lp ℝ 1 μ) := Submodule.span ℝ
      (Set.range fun s : FinMeas => indicatorConstLp 1 s.2.1 s.2.2 (1 : ℝ))
    have hall : ∀ v : Lp ℝ 1 μ, v ∈ S0.topologicalClosure := by
      refine Lp.induction (p := 1) (μ := μ) ENNReal.coe_ne_top
        (fun v => v ∈ S0.topologicalClosure) ?_ ?_ S0.isClosed_topologicalClosure
      · intro c s hs hμs
        refine Submodule.le_topologicalClosure S0 ?_
        rw [Lp.simpleFunc.coe_indicatorConst,
          show c = c * (1 : ℝ) from (mul_one c).symm,
          ← smul_indicatorConstLp_eq μ hs hμs.ne c 1]
        exact S0.smul_mem c (Submodule.subset_span ⟨⟨s, hs, hμs.ne⟩, rfl⟩)
      · intro f1 f2 _ _ _ h1 h2; exact S0.topologicalClosure.add_mem h1 h2
    intro v ε hε
    rcases Metric.mem_closure_iff.mp (hall v) ε hε with ⟨w, hw, hvw⟩
    classical
    rcases (Finsupp.mem_span_range_iff_exists_finsupp).mp hw with ⟨cf, rfl⟩
    refine ⟨cf.support, cf, ?_⟩
    simpa [Finsupp.sum, dist_eq_norm] using hvw
  have hcover : ∀ (idx : Σ n : ℕ, Fin (n + 1)) (r : ℕ),
      ∃ H : Finset FinMeas, ∀ t : K, ∃ w ∈ Submodule.span ℝ
        { indicatorConstLp 1 s.2.1 s.2.2 (1 : ℝ) | s ∈ H },
        ‖fam idx t - w‖ < 1 / ((r : ℝ) + 1) := fun idx r => by
    classical
    have hδ : 0 < 1 / (2 * ((r : ℝ) + 1)) := by positivity
    rcases isCompact_univ.elim_finite_subcover
      (fun x : K => { y : K | ‖fam idx y - fam idx x‖ < 1 / (2 * ((r : ℝ) + 1)) })
      (fun x => isOpen_lt (continuous_norm.comp ((fam idx).continuous.sub continuous_const))
        continuous_const)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, by simpa using hδ⟩) with ⟨F, hF⟩
    choose G c hGc using fun x : K => hdense (fam idx x) _ hδ
    refine ⟨F.biUnion G, fun t => ?_⟩
    rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ t)) with ⟨x, hxF, htx⟩
    have htxlt : ‖fam idx t - fam idx x‖ < 1 / (2 * ((r : ℝ) + 1)) := htx
    refine ⟨∑ s ∈ G x, c x s • indicatorConstLp 1 s.2.1 s.2.2 (1 : ℝ),
      Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨s, Finset.mem_biUnion.mpr ⟨x, hxF, hs⟩, rfl⟩), ?_⟩
    have h1 : ‖fam idx t - ∑ s ∈ G x, c x s • indicatorConstLp 1 s.2.1 s.2.2 (1 : ℝ)‖ ≤
        ‖fam idx t - fam idx x‖ +
        ‖fam idx x - ∑ s ∈ G x, c x s • indicatorConstLp 1 s.2.1 s.2.2 (1 : ℝ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 := hGc x
    have hsum : 1 / (2 * ((r : ℝ) + 1)) + 1 / (2 * ((r : ℝ) + 1)) = 1 / ((r : ℝ) + 1) := by
      have : ((r : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    linarith
  choose H hH using hcover
  let emptyFM : FinMeas := ⟨∅, .empty, by simp⟩
  let allSets : Set FinMeas :=
    insert emptyFM (⋃ p : (Σ n : ℕ, Fin (n + 1)) × ℕ, (H p.1 p.2 : Set FinMeas))
  have hcnt : allSets.Countable :=
    (Set.countable_iUnion fun p : (Σ n : ℕ, Fin (n + 1)) × ℕ =>
      (H p.1 p.2).countable_toSet).insert emptyFM
  rcases hcnt.exists_eq_range ⟨emptyFM, Set.mem_insert _ _⟩ with ⟨enumFM, henumFM⟩
  let E : ℕ → Set Ω := fun k => (enumFM k).1
  have hE : ∀ k, MeasurableSet (E k) := fun k => (enumFM k).2.1
  have hEf : ∀ k, μ (E k) ≠ ⊤ := fun k => (enumFM k).2.2
  have hm0 : genMS E ≤ mΩ :=
    MeasurableSpace.generateFrom_le (by rintro _ ⟨k, rfl⟩; exact hE k)
  have hEm0 : ∀ k, MeasurableSet[genMS E] (E k) := fun k =>
    MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩
  let U0 : Set Ω := ⋃ k : ℕ, E k
  have hU0m0 : MeasurableSet[genMS E] U0 := @MeasurableSet.iUnion Ω ℕ (genMS E) _ E hEm0
  have hU0 : MeasurableSet U0 := hm0 U0 hU0m0
  let μ0 : Measure Ω := μ.restrict U0
  let coverSet : ℕ → Set Ω
    | 0 => U0ᶜ
    | k + 1 => E k
  have hcovm0 : ∀ n, MeasurableSet[genMS E] (coverSet n) := fun n => by
    cases n with
    | zero => exact hU0m0.compl
    | succ k => exact hEm0 k
  have hsig : SigmaFinite (μ0.trim hm0) :=
    ⟨⟨{ set := coverSet
        set_mem := fun _ => trivial
        finite := fun n => by
          rw [trim_measurableSet_eq hm0 (hcovm0 n)]
          cases n with
          | zero =>
            change μ.restrict U0 U0ᶜ < ⊤
            rw [Measure.restrict_apply (hm0 _ hU0m0.compl), Set.compl_inter_self, measure_empty]
            exact ENNReal.zero_lt_top
          | succ k =>
            exact (Measure.restrict_apply_le U0 (E k)).trans_lt (hEf k).lt_top
        spanning := by
          ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          by_cases hω : ω ∈ U0
          · rcases Set.mem_iUnion.mp hω with ⟨k, hk⟩
            exact ⟨k + 1, hk⟩
          · exact ⟨0, hω⟩ }⟩⟩
  let ceCLM : Lp ℝ 1 μ0 →L[ℝ] Lp ℝ 1 μ0 :=
    @condExpL1CLM Ω ℝ _ _ (genMS E) mΩ hm0 μ0 _ hsig
  let Pinf : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
    (extendL1CLM μ hU0).comp (ceCLM.comp (restrictL1CLM μ U0))
  have hPnorm : ∀ v, ‖Pinf v‖ ≤ ‖v‖ := fun v => by
    have h1 : ‖extendL1CLM μ hU0 (ceCLM (restrictL1CLM μ U0 v))‖ ≤
        ‖ceCLM (restrictL1CLM μ U0 v)‖ := by
      simpa using (extendL1CLM μ hU0).le_of_opNorm_le
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) _
    have h2 := @norm_condExpL1CLM_apply_le Ω (genMS E) mΩ hm0 μ0 hsig (restrictL1CLM μ U0 v)
    have h3 : ‖restrictL1CLM μ U0 v‖ ≤ ‖v‖ := by
      simpa using (restrictL1CLM μ U0).le_of_opNorm_le
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) v
    exact h1.trans (h2.trans h3)
  have hPfixE : ∀ k, Pinf (indicatorConstLp 1 (hE k) (hEf k) (1 : ℝ)) =
      indicatorConstLp 1 (hE k) (hEf k) (1 : ℝ) := fun k => by
    set ek := indicatorConstLp 1 (hE k) (hEf k) (1 : ℝ)
    have hsm : AEStronglyMeasurable[genMS E] (restrictL1CLM μ U0 ek) μ0 := by
      have hsm0 : StronglyMeasurable[genMS E] ((E k).indicator fun _ => (1 : ℝ)) :=
        stronglyMeasurable_const.indicator (hEm0 k)
      refine hsm0.aestronglyMeasurable.congr ?_
      refine Filter.EventuallyEq.trans
        (ae_restrict_of_ae (indicatorConstLp_coeFn (μ := μ) (p := 1)
          (hs := hE k) (hμs := hEf k) (c := (1 : ℝ))).symm)
        (((Lp.memLp ek).restrict U0).coeFn_toLp).symm
    have hce : ceCLM (restrictL1CLM μ U0 ek) = restrictL1CLM μ U0 ek :=
      @condExpL1CLM_of_aestronglyMeasurable' Ω ℝ _ _ (genMS E) mΩ μ0 hm0 hsig _ _ hsm
    change extendL1CLM μ hU0 (ceCLM (restrictL1CLM μ U0 ek)) = ek
    rw [hce]
    ext1
    refine (memLp_indicator_of_restrict μ hU0 (restrictL1CLM μ U0 ek)).coeFn_toLp.trans ?_
    have hsub : E k ⊆ U0 := Set.subset_iUnion E k
    have haeU : U0.indicator (restrictL1CLM μ U0 ek) =ᵐ[μ]
        (E k).indicator (fun _ => (1 : ℝ)) := by
      have h1 : ∀ᵐ ω ∂μ, ω ∈ U0 →
          (restrictL1CLM μ U0 ek : Ω → ℝ) ω = (E k).indicator (fun _ => (1 : ℝ)) ω :=
        (ae_restrict_iff' hU0).mp
          ((((Lp.memLp ek).restrict U0).coeFn_toLp).trans
            (ae_restrict_of_ae indicatorConstLp_coeFn))
      filter_upwards [h1] with ω hω
      by_cases hωU : ω ∈ U0
      · rw [Set.indicator_of_mem hωU, hω hωU]
      · have hωE : ω ∉ E k := fun h => hωU (hsub h)
        simp [hωU, hωE]
    exact haeU.trans indicatorConstLp_coeFn.symm
  have hPfixFam : ∀ idx t, Pinf (fam idx t) = fam idx t := fun idx t => by
    let Espan : Submodule ℝ (Lp ℝ 1 μ) := Submodule.span ℝ
      (Set.range fun k : ℕ => indicatorConstLp 1 (hE k) (hEf k) (1 : ℝ))
    have hmem : fam idx t ∈ Espan.topologicalClosure := by
      change fam idx t ∈ closure (Espan : Set (Lp ℝ 1 μ))
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℕ := Nat.ceil (1 / ε)
      have hr : 1 / ((r : ℝ) + 1) < ε := by
        have h1 : 1 / ε < (r : ℝ) + 1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
        rw [div_lt_iff₀ (by positivity), mul_comm]
        exact (div_lt_iff₀ hε).mp h1
      rcases hH idx r t with ⟨w, hw, htw⟩
      have hwE : w ∈ Espan := Submodule.span_mono (by
        rintro _ ⟨s, hs, rfl⟩
        have hsAll : s ∈ allSets :=
          Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨(idx, r), hs⟩)
        rw [henumFM] at hsAll
        rcases hsAll with ⟨k, hk⟩
        exact ⟨k, by dsimp [E]; simp [hk]⟩) hw
      exact ⟨w, hwE, by rw [dist_eq_norm]; exact htw.trans hr⟩
    have hfix : ∀ v ∈ Espan.topologicalClosure, Pinf v = v := by
      intro v hv
      have hcl : IsClosed { x : Lp ℝ 1 μ | Pinf x = x } :=
        isClosed_eq Pinf.continuous continuous_id
      refine closure_minimal ?_ hcl hv
      intro x hx
      refine Submodule.span_induction ?_ (map_zero Pinf)
        (fun a b _ _ ha hb => by
          have ha1 : Pinf a = a := ha
          have hb1 : Pinf b = b := hb
          change Pinf (a + b) = a + b
          rw [map_add, ha1, hb1])
        (fun c a _ ha => by
          have ha1 : Pinf a = a := ha
          change Pinf (c • a) = c • a
          rw [map_smul, ha1]) hx
      rintro _ ⟨k, rfl⟩
      exact hPfixE k
    exact hfix _ hmem
  -- Show that indicatorConstLp of (S ∩ U0) lies in convSet for every m0-measurable S with μ0 S < ⊤
  let chunk : ℕ → Set Ω := fun q => E q \ ⋃ k < q, E k
  have hchunkM : ∀ q, MeasurableSet (chunk q) := fun q =>
    (hE q).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hE k)
  have hchunkF : ∀ q, μ (chunk q) ≠ ⊤ := fun q =>
    ne_top_of_le_ne_top (hEf q) (measure_mono Set.sdiff_subset)
  have hchunkDisj : Pairwise (Disjoint on chunk) := fun q1 q2 hne => by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.2 (Set.mem_iUnion₂.mpr ⟨q1, hlt, h1.1⟩)
    · exact h1.2 (Set.mem_iUnion₂.mpr ⟨q2, hgt, h2.1⟩)
  have hchunkUnion : (⋃ q : ℕ, chunk q) = U0 := by
    ext ω; constructor
    · rintro ⟨_, ⟨q, rfl⟩, hω⟩; exact Set.mem_iUnion.mpr ⟨q, hω.1⟩
    · intro hω
      have hex : ∃ k, ω ∈ E k := Set.mem_iUnion.mp hω
      classical
      exact Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, fun hlt => by
        rcases Set.mem_iUnion₂.mp hlt with ⟨k, hk, hωk⟩
        exact Nat.find_min hex hk hωk⟩
  let piSys : Set (Set Ω) := { S | ∃ F : Finset ℕ, F.Nonempty ∧ S = ⋂ k ∈ F, E k }
  have hpi : IsPiSystem piSys := by
    rintro _ ⟨F1, hF1, rfl⟩ _ ⟨F2, hF2, rfl⟩ _
    classical
    refine ⟨F1 ∪ F2, hF1.mono Finset.subset_union_left, ?_⟩
    ext ω; simp [or_imp, forall_and]
  have hm0pi : genMS E = MeasurableSpace.generateFrom piSys := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨k, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{k}, Finset.singleton_nonempty k, by simp⟩
    · rintro _ ⟨F, _, rfl⟩
      exact @Finset.measurableSet_biInter Ω ℕ (genMS E) _ F fun k _ => hEm0 k
  have hchunkInd : ∀ (q : ℕ) (S : Set Ω) (hSm : MeasurableSet[genMS E] S),
      indicatorConstLp 1 ((hm0 S hSm).inter (hchunkM q))
        (ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)) (1 : ℝ) ∈
      convSet μ hE hEf := fun q => by
    refine @MeasurableSpace.induction_on_inter Ω (genMS E)
      (fun S hSm => indicatorConstLp 1 ((hm0 S hSm).inter (hchunkM q))
        (ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)) (1 : ℝ) ∈
        convSet μ hE hEf) piSys hm0pi hpi ?_ ?_ ?_ ?_
    · have h0 : indicatorConstLp (μ := μ) 1
          ((hm0 ∅ (@MeasurableSet.empty Ω (genMS E))).inter (hchunkM q))
          (ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)) (1 : ℝ) = 0 := by
        ext1
        filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1)
          (hs := (hm0 ∅ (@MeasurableSet.empty Ω (genMS E))).inter (hchunkM q))
          (hμs := ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right))
          (c := (1 : ℝ)), Lp.coeFn_zero ℝ 1 μ] with ω h1 h2
        rw [h1, h2]; simp
      rw [h0]; exact convSet_zero μ hE hEf
    · rintro _ ⟨F, _, rfl⟩
      let d0 : ℕ := max (F.sup id) q + 1
      have hFl : ∀ k ∈ F, k < d0 := fun k hk =>
        Nat.lt_succ_of_le ((Finset.le_sup (f := id) hk).trans (le_max_left _ _))
      have hql : q < d0 := Nat.lt_succ_of_le (le_max_right _ _)
      refine ind_in_convSet_of_local μ hE hEf _ _ d0
        (fun ω hω => Set.mem_iUnion₂.mpr ⟨q, hql, hω.2.1⟩)
        (fun ω1 ω2 hiff hω1 => ⟨?_, (hiff q hql).mp hω1.2.1, fun hlt => hω1.2.2 ?_⟩)
      · exact Set.mem_iInter₂.mpr fun k hk =>
          (hiff k (hFl k hk)).mp (Set.mem_iInter₂.mp hω1.1 k hk)
      · rcases Set.mem_iUnion₂.mp hlt with ⟨k, hk, hω2k⟩
        exact Set.mem_iUnion₂.mpr ⟨k, hk, (hiff k (hk.trans hql)).mpr hω2k⟩
    · intro S hSm ih
      have hchConv : indicatorConstLp 1 (hchunkM q) (hchunkF q) (1 : ℝ) ∈ convSet μ hE hEf :=
        ind_in_convSet_of_local μ hE hEf _ _ (q + 1)
          (fun ω hω => Set.mem_iUnion₂.mpr ⟨q, Nat.lt_succ_self q, hω.1⟩)
          (fun ω1 ω2 hiff hω1 => ⟨(hiff q (Nat.lt_succ_self q)).mp hω1.1, fun hlt => hω1.2 <| by
            rcases Set.mem_iUnion₂.mp hlt with ⟨k, hk, hω2k⟩
            exact Set.mem_iUnion₂.mpr ⟨k, hk, (hiff k (Nat.lt_succ_of_lt hk)).mpr hω2k⟩⟩)
      have heq : indicatorConstLp (μ := μ) 1
          ((hm0 Sᶜ hSm.compl).inter (hchunkM q))
          (ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)) (1 : ℝ) =
        indicatorConstLp 1 (hchunkM q) (hchunkF q) (1 : ℝ) -
        indicatorConstLp 1 ((hm0 S hSm).inter (hchunkM q))
          (ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)) (1 : ℝ) := by
        ext1
        refine indicatorConstLp_coeFn.trans ?_
        filter_upwards [indicatorConstLp_coeFn (p := 1) (s := chunk q)
            (hs := hchunkM q) (hμs := hchunkF q) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (s := S ∩ chunk q)
            (hs := (hm0 S hSm).inter (hchunkM q))
            (hμs := ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right))
            (c := (1 : ℝ)),
          Lp.coeFn_sub (indicatorConstLp 1 (hchunkM q) (hchunkF q) (1 : ℝ))
            (indicatorConstLp 1 ((hm0 S hSm).inter (hchunkM q))
              (ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)) (1 : ℝ))]
          with ω h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2]
        by_cases hωc : ω ∈ chunk q <;> by_cases hωS : ω ∈ S <;> simp [hωc, hωS]
      rw [heq]
      exact convSet_sub μ hE hEf hchConv ih
    · intro f hpd hfm ih
      let T : ℕ → Set Ω := fun i => f i ∩ chunk q
      have hTm : ∀ i, MeasurableSet (T i) := fun i => (hm0 _ (hfm i)).inter (hchunkM q)
      have hTf : ∀ i, μ (T i) ≠ ⊤ := fun i =>
        ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)
      have hTpd : Pairwise (Disjoint on T) := fun i j hij =>
        (hpd hij).mono Set.inter_subset_left Set.inter_subset_left
      let part : ℕ → Lp ℝ 1 μ := fun N =>
        ∑ i ∈ Finset.range N, indicatorConstLp 1 (hTm i) (hTf i) (1 : ℝ)
      have hpartMem : ∀ N, part N ∈ convSet μ hE hEf := fun N => by
        induction N with
        | zero => simpa [part] using convSet_zero μ hE hEf
        | succ N ihN =>
          rw [show part (N + 1) = part N + indicatorConstLp 1 (hTm N) (hTf N) (1 : ℝ) from
            Finset.sum_range_succ _ N]
          exact convSet_add μ hE hEf ihN (ih N)
      set target := indicatorConstLp (μ := μ) 1
        ((hm0 (⋃ i, f i) (@MeasurableSet.iUnion Ω ℕ (genMS E) _ f hfm)).inter (hchunkM q))
        (ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)) (1 : ℝ)
      refine (isClosed_convSet μ hE hEf).mem_of_tendsto (b := (atTop : Filter ℕ)) ?_
        (Eventually.of_forall hpartMem)
      have hnorm : ∀ N, ‖target - part N‖ = μ.real (⋃ i, ⋃ (_ : N ≤ i), T i) := fun N => by
        let rem : Set Ω := ⋃ i, ⋃ (_ : N ≤ i), T i
        have hremM : MeasurableSet rem :=
          MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hTm i
        have hremF : μ rem ≠ ⊤ := ne_top_of_le_ne_top (hchunkF q) (measure_mono <| by
          rintro ω ⟨_, ⟨i, rfl⟩, _, ⟨_, rfl⟩, hω⟩; exact hω.2)
        have hsubEq : target - part N = indicatorConstLp 1 hremM hremF (1 : ℝ) := by
          have hUpM : MeasurableSet (⋃ i ∈ Finset.range N, T i) :=
            Finset.measurableSet_biUnion _ fun i _ => hTm i
          have hUpF : μ (⋃ i ∈ Finset.range N, T i) ≠ ⊤ :=
            ne_top_of_le_ne_top (hchunkF q) (measure_mono <| by
              rintro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨i, _, hi⟩; exact hi.2)
          have hpartEq : part N = indicatorConstLp 1 hUpM hUpF (1 : ℝ) := by
            rw [indicatorConstLp_biUnion_finset μ (Finset.range N) T
              (fun i _ => hTm i) (fun i _ => hTf i) (fun i _ j _ hij => hTpd hij) hUpM hUpF]
            exact (Finset.sum_attach (Finset.range N)
              (fun i => indicatorConstLp 1 (hTm i) (hTf i) (1 : ℝ))).symm
          rw [hpartEq]
          ext1
          refine (Lp.coeFn_sub _ _).trans ?_
          filter_upwards [indicatorConstLp_coeFn (p := 1) (s := (⋃ i, f i) ∩ chunk q)
              (hs := (hm0 (⋃ i, f i)
                (@MeasurableSet.iUnion Ω ℕ (genMS E) _ f hfm)).inter (hchunkM q))
              (hμs := ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right))
              (c := (1 : ℝ)),
            indicatorConstLp_coeFn (p := 1) (hs := hUpM) (hμs := hUpF) (c := (1 : ℝ)),
            indicatorConstLp_coeFn (p := 1) (hs := hremM) (hμs := hremF) (c := (1 : ℝ))]
            with ω h1 h2 h3
          rw [Pi.sub_apply, h1, h2, h3]
          by_cases hωT : ∃ i, ω ∈ T i
          · rcases hωT with ⟨i, hi⟩
            have huniq : ∀ j, ω ∈ T j → j = i := fun j hj =>
              by_contra fun hne => Set.disjoint_left.mp (hTpd hne) hj hi
            have hin : ω ∈ (⋃ k, f k) ∩ chunk q := ⟨Set.mem_iUnion.mpr ⟨i, hi.1⟩, hi.2⟩
            by_cases hiN : i < N
            · have hin1 : ω ∈ ⋃ k ∈ Finset.range N, T k :=
                Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hiN, hi⟩
              have hnot2 : ω ∉ rem := fun hr => by
                rcases Set.mem_iUnion₂.mp hr with ⟨j, hjN, hj⟩
                have := huniq j hj; omega
              rw [Set.indicator_of_mem hin, Set.indicator_of_mem hin1,
                Set.indicator_of_notMem hnot2, sub_self]
            · have hnot1 : ω ∉ ⋃ k ∈ Finset.range N, T k := fun hr => by
                rcases Set.mem_iUnion₂.mp hr with ⟨j, hjN, hj⟩
                have := huniq j hj; have := Finset.mem_range.mp hjN; omega
              have hin2 : ω ∈ rem := Set.mem_iUnion₂.mpr ⟨i, not_lt.mp hiN, hi⟩
              rw [Set.indicator_of_mem hin, Set.indicator_of_notMem hnot1,
                Set.indicator_of_mem hin2, sub_zero]
          · have h0 : ω ∉ (⋃ k, f k) ∩ chunk q := fun h => by
              rcases Set.mem_iUnion.mp h.1 with ⟨i, hi⟩; exact hωT ⟨i, hi, h.2⟩
            have h01 : ω ∉ ⋃ k ∈ Finset.range N, T k := fun h => by
              rcases Set.mem_iUnion₂.mp h with ⟨i, _, hi⟩; exact hωT ⟨i, hi⟩
            have h02 : ω ∉ rem := fun h => by
              rcases Set.mem_iUnion₂.mp h with ⟨i, _, hi⟩; exact hωT ⟨i, hi⟩
            rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h01,
              Set.indicator_of_notMem h02, sub_self]
        rw [hsubEq, norm_indicatorConstLp one_ne_zero ENNReal.coe_ne_top]
        simp [rem]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hanti : Antitone (fun N : ℕ => ⋃ i, ⋃ (_ : N ≤ i), T i) := fun N1 N2 h12 ω hω => by
        rcases Set.mem_iUnion₂.mp hω with ⟨i, hi, hωi⟩
        exact Set.mem_iUnion₂.mpr ⟨i, h12.trans hi, hωi⟩
      have hempty : (⋂ N : ℕ, ⋃ i, ⋃ (_ : N ≤ i), T i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
          not_forall]
        by_cases hex : ∃ i, ω ∈ T i
        · rcases hex with ⟨i, hi⟩
          refine ⟨i + 1, fun ⟨j, hj, hjT⟩ => ?_⟩
          have : j = i := by_contra fun hne => Set.disjoint_left.mp (hTpd hne) hjT hi
          omega
        · exact ⟨0, fun ⟨j, _, hjT⟩ => hex ⟨j, hjT⟩⟩
      have htend := tendsto_measure_iInter_atTop
        (fun N => (MeasurableSet.iUnion fun i =>
          MeasurableSet.iUnion fun _ => hTm i).nullMeasurableSet)
        hanti ⟨0, ne_top_of_le_ne_top (hchunkF q) (measure_mono <| by
          rintro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨i, _, hi⟩; exact hi.2)⟩
      rw [hempty, measure_empty] at htend
      have hreal : Tendsto (fun N => μ.real (⋃ i, ⋃ (_ : N ≤ i), T i)) atTop (nhds 0) :=
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).congr fun _ => rfl
      refine hreal.congr fun N => ?_
      rw [norm_sub_rev, hnorm N]
  have hU0Ind : ∀ (S : Set Ω) (hSm : MeasurableSet[genMS E] S) (hSf : μ (S ∩ U0) ≠ ⊤),
      indicatorConstLp 1 ((hm0 S hSm).inter hU0) hSf (1 : ℝ) ∈ convSet μ hE hEf := by
    intro S hSm hSf
    let T : ℕ → Set Ω := fun q => S ∩ chunk q
    have hTm : ∀ q, MeasurableSet (T q) := fun q => (hm0 S hSm).inter (hchunkM q)
    have hTf : ∀ q, μ (T q) ≠ ⊤ := fun q =>
      ne_top_of_le_ne_top (hchunkF q) (measure_mono Set.inter_subset_right)
    have hTpd : Pairwise (Disjoint on T) := fun q1 q2 hne =>
      (hchunkDisj hne).mono Set.inter_subset_right Set.inter_subset_right
    let part : ℕ → Lp ℝ 1 μ := fun Q =>
      ∑ q ∈ Finset.range Q, indicatorConstLp 1 (hTm q) (hTf q) (1 : ℝ)
    have hpartMem : ∀ Q, part Q ∈ convSet μ hE hEf := fun Q => by
      induction Q with
      | zero => simpa [part] using convSet_zero μ hE hEf
      | succ Q ihQ =>
        rw [show part (Q + 1) = part Q + indicatorConstLp 1 (hTm Q) (hTf Q) (1 : ℝ) from
          Finset.sum_range_succ _ Q]
        exact convSet_add μ hE hEf ihQ (hchunkInd Q S hSm)
    set target := indicatorConstLp 1 ((hm0 S hSm).inter hU0) hSf (1 : ℝ)
    refine (isClosed_convSet μ hE hEf).mem_of_tendsto (b := (atTop : Filter ℕ)) ?_
      (Eventually.of_forall hpartMem)
    have hnorm : ∀ Q, ‖target - part Q‖ = μ.real (⋃ q, ⋃ (_ : Q ≤ q), T q) := fun Q => by
      let rem : Set Ω := ⋃ q, ⋃ (_ : Q ≤ q), T q
      have hremM : MeasurableSet rem :=
        MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hTm q
      have hremSub : rem ⊆ S ∩ U0 := by
        rintro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨q, _, hq⟩
        exact ⟨hq.1, hchunkUnion ▸ Set.mem_iUnion.mpr ⟨q, hq.2⟩⟩
      have hremF : μ rem ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hremSub)
      have hUpM : MeasurableSet (⋃ q ∈ Finset.range Q, T q) :=
        Finset.measurableSet_biUnion _ fun q _ => hTm q
      have hUpF : μ (⋃ q ∈ Finset.range Q, T q) ≠ ⊤ :=
        ne_top_of_le_ne_top hSf (measure_mono <| by
          rintro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨q, _, hq⟩
          exact ⟨hq.1, hchunkUnion ▸ Set.mem_iUnion.mpr ⟨q, hq.2⟩⟩)
      have hpartEq : part Q = indicatorConstLp 1 hUpM hUpF (1 : ℝ) := by
        rw [indicatorConstLp_biUnion_finset μ (Finset.range Q) T
          (fun q _ => hTm q) (fun q _ => hTf q) (fun q1 _ q2 _ hne => hTpd hne) hUpM hUpF]
        exact (Finset.sum_attach (Finset.range Q)
          (fun q => indicatorConstLp 1 (hTm q) (hTf q) (1 : ℝ))).symm
      have hsubEq : target - part Q = indicatorConstLp 1 hremM hremF (1 : ℝ) := by
        rw [hpartEq]; ext1
        refine (Lp.coeFn_sub _ _).trans ?_
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := (hm0 S hSm).inter hU0)
            (hμs := hSf) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (hs := hUpM) (hμs := hUpF) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (hs := hremM) (hμs := hremF) (c := (1 : ℝ))]
          with ω h1 h2 h3
        rw [Pi.sub_apply, h1, h2, h3]
        by_cases hω : ω ∈ S ∩ U0
        · rcases Set.mem_iUnion.mp (hchunkUnion.symm ▸ hω.2) with ⟨q, hq⟩
          have hqT : ω ∈ T q := ⟨hω.1, hq⟩
          have huniq : ∀ r, ω ∈ T r → r = q := fun r hr =>
            by_contra fun hne => Set.disjoint_left.mp (hTpd hne) hr hqT
          by_cases hqQ : q < Q
          · have h1m : ω ∈ ⋃ r ∈ Finset.range Q, T r :=
              Set.mem_iUnion₂.mpr ⟨q, Finset.mem_range.mpr hqQ, hqT⟩
            have h2m : ω ∉ rem := fun hr => by
              rcases Set.mem_iUnion₂.mp hr with ⟨r, hrQ, hrT⟩
              have := huniq r hrT; omega
            rw [Set.indicator_of_mem hω, Set.indicator_of_mem h1m,
              Set.indicator_of_notMem h2m, sub_self]
          · have h1m : ω ∉ ⋃ r ∈ Finset.range Q, T r := fun hr => by
              rcases Set.mem_iUnion₂.mp hr with ⟨r, hrQ, hrT⟩
              have := huniq r hrT; have := Finset.mem_range.mp hrQ; omega
            have h2m : ω ∈ rem := Set.mem_iUnion₂.mpr ⟨q, not_lt.mp hqQ, hqT⟩
            rw [Set.indicator_of_mem hω, Set.indicator_of_notMem h1m,
              Set.indicator_of_mem h2m, sub_zero]
        · have h1m : ω ∉ ⋃ r ∈ Finset.range Q, T r := fun hr => by
            rcases Set.mem_iUnion₂.mp hr with ⟨r, _, hrT⟩
            exact hω ⟨hrT.1, hchunkUnion ▸ Set.mem_iUnion.mpr ⟨r, hrT.2⟩⟩
          have h2m : ω ∉ rem := fun hr => hω (hremSub hr)
          rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem h1m,
            Set.indicator_of_notMem h2m, sub_self]
      rw [hsubEq, norm_indicatorConstLp one_ne_zero ENNReal.coe_ne_top]; simp [rem]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hanti : Antitone (fun Q : ℕ => ⋃ q, ⋃ (_ : Q ≤ q), T q) := fun Q1 Q2 h12 ω hω => by
      rcases Set.mem_iUnion₂.mp hω with ⟨q, hq, hωq⟩
      exact Set.mem_iUnion₂.mpr ⟨q, h12.trans hq, hωq⟩
    have hempty : (⋂ Q : ℕ, ⋃ q, ⋃ (_ : Q ≤ q), T q) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
        not_forall]
      by_cases hex : ∃ q, ω ∈ T q
      · rcases hex with ⟨q, hq⟩
        refine ⟨q + 1, fun ⟨r, hr, hrT⟩ => ?_⟩
        have : r = q := by_contra fun hne => Set.disjoint_left.mp (hTpd hne) hrT hq
        omega
      · exact ⟨0, fun ⟨r, _, hrT⟩ => hex ⟨r, hrT⟩⟩
    have htend := tendsto_measure_iInter_atTop
      (fun Q => (MeasurableSet.iUnion fun q =>
        MeasurableSet.iUnion fun _ => hTm q).nullMeasurableSet)
      hanti ⟨0, ne_top_of_le_ne_top hSf (measure_mono <| by
        rintro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨q, _, hq⟩
        exact ⟨hq.1, hchunkUnion ▸ Set.mem_iUnion.mpr ⟨q, hq.2⟩⟩)⟩
    rw [hempty, measure_empty] at htend
    have hreal : Tendsto (fun Q => μ.real (⋃ q, ⋃ (_ : Q ≤ q), T q)) atTop (nhds 0) :=
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).congr fun _ => rfl
    exact hreal.congr fun Q => by rw [norm_sub_rev, hnorm Q]
  -- Embed Lp ℝ 1 (μ0.trim hm0) into Lp ℝ 1 μ and deduce range(Pinf) ⊆ convSet
  let νtrim : @Measure Ω (genMS E) := μ0.trim hm0
  let embTrim : Lp ℝ 1 νtrim →L[ℝ] Lp ℝ 1 μ :=
    LinearMap.mkContinuous
      { toFun := fun u => (memLp_indicator_of_trim hm0 μ hU0m0 u).toLp (U0.indicator u)
        map_add' := fun u1 u2 => by
          ext1
          refine (memLp_indicator_of_trim hm0 μ hU0m0 (u1 + u2)).coeFn_toLp.trans ?_
          have hae0 : ((u1 + u2 : Lp ℝ 1 νtrim) : Ω → ℝ) =ᵐ[μ0]
              (u1 : Ω → ℝ) + (u2 : Ω → ℝ) :=
            ae_eq_of_ae_eq_trim (Lp.coeFn_add u1 u2)
          have hae : U0.indicator (u1 + u2 : Lp ℝ 1 νtrim) =ᵐ[μ]
              U0.indicator u1 + U0.indicator u2 := by
            have h0 := (ae_restrict_iff' hU0).mp hae0
            filter_upwards [h0] with ω hω
            by_cases hωU : ω ∈ U0
            · rw [Set.indicator_of_mem hωU, Pi.add_apply, Set.indicator_of_mem hωU,
                Set.indicator_of_mem hωU]
              exact hω hωU
            · simp [Set.indicator_of_notMem hωU]
          filter_upwards [hae, (memLp_indicator_of_trim hm0 μ hU0m0 u1).coeFn_toLp,
            (memLp_indicator_of_trim hm0 μ hU0m0 u2).coeFn_toLp,
            Lp.coeFn_add ((memLp_indicator_of_trim hm0 μ hU0m0 u1).toLp _)
              ((memLp_indicator_of_trim hm0 μ hU0m0 u2).toLp _)] with ω h1 h2 h3 h4
          rw [h4, Pi.add_apply, h2, h3, h1, Pi.add_apply]
        map_smul' := fun c u => by
          simp only [RingHom.id_apply]
          ext1
          refine (memLp_indicator_of_trim hm0 μ hU0m0 (c • u)).coeFn_toLp.trans ?_
          have hae0 : ((c • u : Lp ℝ 1 νtrim) : Ω → ℝ) =ᵐ[μ0] c • (u : Ω → ℝ) :=
            ae_eq_of_ae_eq_trim (Lp.coeFn_smul c u)
          have hae : U0.indicator (c • u : Lp ℝ 1 νtrim) =ᵐ[μ] c • U0.indicator u := by
            have h0 := (ae_restrict_iff' hU0).mp hae0
            filter_upwards [h0] with ω hω
            by_cases hωU : ω ∈ U0
            · rw [Set.indicator_of_mem hωU, Pi.smul_apply, Set.indicator_of_mem hωU]
              exact hω hωU
            · simp [Set.indicator_of_notMem hωU]
          filter_upwards [hae, (memLp_indicator_of_trim hm0 μ hU0m0 u).coeFn_toLp,
            Lp.coeFn_smul c ((memLp_indicator_of_trim hm0 μ hU0m0 u).toLp _)] with ω h1 h2 h3
          rw [h3, Pi.smul_apply, h2, h1, Pi.smul_apply] }
      1 fun u => by
        change ‖(memLp_indicator_of_trim hm0 μ hU0m0 u).toLp (U0.indicator u)‖ ≤ 1 * ‖u‖
        rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
          eLpNorm_one_eq_lintegral_enorm]
        rcases Lp.aestronglyMeasurable u with ⟨u0, hu0m, hu0ae⟩
        have hae2 : (u : Ω → ℝ) =ᵐ[μ0] u0 := ae_eq_of_ae_eq_trim hu0ae
        have hlhs :
            ∫⁻ ω, ‖((memLp_indicator_of_trim hm0 μ hU0m0 u).toLp (U0.indicator u)) ω‖ₑ ∂μ =
            ∫⁻ ω, ‖u0 ω‖ₑ ∂μ0 := by
          rw [lintegral_congr_ae ((memLp_indicator_of_trim hm0 μ hU0m0 u).coeFn_toLp.mono
            fun _ h => congr_arg (fun x : ℝ => ‖x‖ₑ) h)]
          have h1 : (fun ω => ‖U0.indicator u ω‖ₑ) = U0.indicator (fun ω => ‖u ω‖ₑ) := by
            ext ω; by_cases h : ω ∈ U0 <;> simp [h]
          rw [h1, lintegral_indicator hU0]
          exact lintegral_congr_ae (hae2.mono fun _ h => congr_arg (fun x : ℝ => ‖x‖ₑ) h)
        have hrhs : ∫⁻ ω, ‖u ω‖ₑ ∂νtrim = ∫⁻ ω, ‖u0 ω‖ₑ ∂μ0 := by
          rw [lintegral_congr_ae (hu0ae.mono fun _ h => congr_arg (fun x : ℝ => ‖x‖ₑ) h),
            lintegral_trim hm0 hu0m.enorm]
        rw [hlhs, hrhs]
  have hembMem : ∀ u : Lp ℝ 1 νtrim, embTrim u ∈ convSet μ hE hEf := by
    refine @Lp.induction Ω ℝ (genMS E) _ 1 νtrim _ ENNReal.coe_ne_top
      (fun u => embTrim u ∈ convSet μ hE hEf) ?_ ?_
      ((isClosed_convSet μ hE hEf).preimage embTrim.continuous)
    · intro c S hSm hSf
      have hSUf : μ (S ∩ U0) ≠ ⊤ := by
        have hne : νtrim S ≠ ⊤ := hSf.ne
        rwa [trim_measurableSet_eq hm0 hSm, Measure.restrict_apply (hm0 S hSm)] at hne
      have heq : embTrim
          (indicatorConstLp (m := genMS E) (μ := νtrim) 1 hSm hSf.ne c) =
          c • indicatorConstLp 1 ((hm0 S hSm).inter hU0) hSUf (1 : ℝ) := by
        ext1
        refine (memLp_indicator_of_trim hm0 μ hU0m0 _).coeFn_toLp.trans ?_
        have hae0 := ae_eq_of_ae_eq_trim
          (indicatorConstLp_coeFn (m := genMS E) (μ := νtrim) (p := 1)
            (hs := hSm) (hμs := hSf.ne) (c := c))
        have hae1 : U0.indicator
            ((indicatorConstLp (m := genMS E) (μ := νtrim) 1 hSm hSf.ne c :
              Lp ℝ 1 νtrim) : Ω → ℝ) =ᵐ[μ]
            (S ∩ U0).indicator (fun _ => c) := by
          have h0 : ∀ᵐ ω ∂μ, ω ∈ U0 →
              (indicatorConstLp (m := genMS E) (μ := νtrim) 1 hSm hSf.ne c : Ω → ℝ) ω =
                S.indicator (fun _ => c) ω := (ae_restrict_iff' hU0).mp hae0
          filter_upwards [h0] with ω hω
          by_cases hωU : ω ∈ U0
          · rw [Set.indicator_of_mem hωU, hω hωU]
            by_cases hωS : ω ∈ S <;> simp [hωS, hωU]
          · simp [hωU]
        refine hae1.trans ?_
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := (hm0 S hSm).inter hU0)
            (hμs := hSUf) (c := (1 : ℝ)),
          Lp.coeFn_smul c (indicatorConstLp 1 ((hm0 S hSm).inter hU0) hSUf (1 : ℝ))]
          with ω h1 h2
        rw [h2, Pi.smul_apply, h1]
        by_cases h : ω ∈ S ∩ U0 <;> simp [h]
      have hcoe := @Lp.simpleFunc.coe_indicatorConst Ω ℝ (genMS E) _ 1 νtrim S hSm hSf.ne c
      rw [hcoe, heq]
      exact convSet_smul μ hE hEf c (hU0Ind S hSm hSUf)
    · intro f1 f2 _ _ _ h1 h2
      rw [map_add]; exact convSet_add μ hE hEf h1 h2
  have hPrange : ∀ v, Pinf v ∈ convSet μ hE hEf := fun v => by
    set g : Lp ℝ 1 μ0 := ceCLM (restrictL1CLM μ U0 v)
    have hgm : AEStronglyMeasurable[genMS E] g μ0 :=
      @aestronglyMeasurable_condExpL1CLM Ω ℝ _ _ (genMS E) mΩ μ0 hm0 hsig _ (restrictL1CLM μ U0 v)
    rcases hgm with ⟨g0, hg0m, hg0ae⟩
    have hg0mem : MemLp g0 1 νtrim := by
      refine ⟨hg0m.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_one_eq_lintegral_enorm, lintegral_trim hm0 hg0m.enorm,
        ← lintegral_congr_ae (hg0ae.mono fun _ h => congr_arg (fun x : ℝ => ‖x‖ₑ) h),
        ← eLpNorm_one_eq_lintegral_enorm]
      exact (Lp.memLp g).2
    let u : Lp ℝ 1 νtrim := hg0mem.toLp g0
    have heq : Pinf v = embTrim u := by
      change extendL1CLM μ hU0 g = embTrim u
      ext1
      refine (memLp_indicator_of_restrict μ hU0 g).coeFn_toLp.trans ?_
      have huae : (u : Ω → ℝ) =ᵐ[μ0] g :=
        (ae_eq_of_ae_eq_trim hg0mem.coeFn_toLp).trans hg0ae.symm
      have hind : U0.indicator (g : Ω → ℝ) =ᵐ[μ] U0.indicator (u : Ω → ℝ) := by
        have h0 := (ae_restrict_iff' hU0).mp huae.symm
        filter_upwards [h0] with ω hω
        by_cases hωU : ω ∈ U0
        · simp [Set.indicator_of_mem hωU, hω hωU]
        · simp [Set.indicator_of_notMem hωU]
      exact hind.trans (memLp_indicator_of_trim hm0 μ hU0m0 u).coeFn_toLp.symm
    rw [heq]
    exact hembMem u
  exact ⟨E, hE, hEf, Pinf, hPnorm, hPrange, hPfixFam⟩

/-! ### Part 5: No retraction from $C(K, L_1(\mu))$ onto $Z$, and final disproof -/

private noncomputable def chooseLevel (C : ℝ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => Nat.ceil (48 * C ^ 4 * (s 0 : ℝ) ^ 2) + 1
  | d + 1 => max (chooseLevel C s d + 1) (Nat.ceil (48 * C ^ 4 * (s (d + 1) : ℝ) ^ 2) + 1)

private lemma chooseLevel_strictMono (C : ℝ) (s : ℕ → ℕ) : StrictMono (chooseLevel C s) :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma chooseLevel_bound (C : ℝ) (s : ℕ → ℕ) (d : ℕ) :
    48 * C ^ 4 * (s d : ℝ) ^ 2 < ((chooseLevel C s d : ℝ) + 1) := by
  have hle : Nat.ceil (48 * C ^ 4 * (s d : ℝ) ^ 2) + 1 ≤ chooseLevel C s d := by
    cases d with
    | zero => exact le_rfl
    | succ _ => exact le_max_right _ _
  have h1 : 48 * C ^ 4 * (s d : ℝ) ^ 2 ≤ (Nat.ceil (48 * C ^ 4 * (s d : ℝ) ^ 2) : ℝ) :=
    Nat.le_ceil _
  have h2 : ((Nat.ceil (48 * C ^ 4 * (s d : ℝ) ^ 2) : ℝ) + 1) ≤ (chooseLevel C s d : ℝ) := by
    exact_mod_cast hle
  linarith

private noncomputable def zOfSetCell (n : ℕ → ℕ) (idx : (d : ℕ) → Fin (n d + 1))
    (S : Set ℕ) (m : ℕ) : Block m := by
  classical
  exact if h : ∃ d, d ∈ S ∧ n d = m then
    singleBlock m (Fin.cast (by rw [(Classical.choose_spec h).2]) (idx (Classical.choose h)))
  else 0

private lemma norm_zOfSetCell_le (n : ℕ → ℕ) (idx : (d : ℕ) → Fin (n d + 1))
    (S : Set ℕ) (m : ℕ) : ‖zOfSetCell n idx S m‖ ≤ 1 := by
  classical
  dsimp only [zOfSetCell]
  split_ifs
  · exact (norm_singleBlock _ _).le
  · exact (norm_zero : ‖(0 : Block m)‖ = 0).trans_le zero_le_one

private noncomputable def zOfSet (n : ℕ → ℕ) (idx : (d : ℕ) → Fin (n d + 1)) (S : Set ℕ) :
    ZSpace :=
  ⟨zOfSetCell n idx S,
    memℓp_infty ⟨1, by rintro _ ⟨m, rfl⟩; exact norm_zOfSetCell_le n idx S m⟩⟩

private lemma norm_zOfSet_le (n : ℕ → ℕ) (idx : (d : ℕ) → Fin (n d + 1)) (S : Set ℕ) :
    ‖zOfSet n idx S‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun m => norm_zOfSetCell_le n idx S m

private lemma zOfSet_singleton {n : ℕ → ℕ} (idx : (d : ℕ) → Fin (n d + 1))
    (d : ℕ) : zOfSet n idx {d} = singleZ (n d) (idx d) := by
  classical
  ext m j
  have hlhs : zOfSet n idx {d} m = zOfSetCell n idx {d} m := rfl
  rw [hlhs]
  dsimp only [zOfSetCell]
  have hsingle : singleZ (n d) (idx d) m = Pi.single (M := fun r => Block r) (n d)
      (singleBlock (n d) (idx d)) m := by simp [singleZ]
  rw [hsingle]
  by_cases hex : ∃ d0, d0 ∈ ({d} : Set ℕ) ∧ n d0 = m
  · rw [dif_pos hex]
    obtain ⟨hmem, heq⟩ := Classical.choose_spec hex
    have hd0 : Classical.choose hex = d := Set.mem_singleton_iff.mp hmem
    have hmn : m = n d := heq.symm.trans (congr_arg n hd0)
    subst hmn
    have hfin : Fin.cast (by rw [(Classical.choose_spec hex).2]) (idx (Classical.choose hex)) =
        idx d := by
      apply Fin.ext
      rw [Fin.val_cast]
      exact congr_arg (fun r => (idx r).1) hd0
    rw [hfin, Pi.single_eq_same]
  · rw [dif_neg hex, Pi.single_eq_of_ne (fun hm => hex ⟨d, rfl, hm.symm⟩)]

private lemma zOfSet_disjoint_union {n : ℕ → ℕ} (hn : Injective n)
    (idx : (d : ℕ) → Fin (n d + 1)) {S T : Set ℕ} (hST : Disjoint S T) :
    zOfSet n idx (S ∪ T) = zOfSet n idx S + zOfSet n idx T := by
  classical
  ext m j
  change zOfSetCell n idx (S ∪ T) m j = zOfSetCell n idx S m j + zOfSetCell n idx T m j
  dsimp only [zOfSetCell]
  by_cases hS : ∃ d, d ∈ S ∧ n d = m
  · rcases hS with ⟨d, hdS, hdm⟩
    have hT : ¬ ∃ d2, d2 ∈ T ∧ n d2 = m := fun ⟨d2, hd2T, hd2m⟩ =>
      Set.disjoint_left.mp hST hdS (hn (hdm.trans hd2m.symm) ▸ hd2T)
    have hU : ∃ d2, d2 ∈ S ∪ T ∧ n d2 = m := ⟨d, Or.inl hdS, hdm⟩
    have hS1 : ∃ d2, d2 ∈ S ∧ n d2 = m := ⟨d, hdS, hdm⟩
    rw [dif_pos hU, dif_pos hS1, dif_neg hT]
    have hcU : Classical.choose hU = d := hn ((Classical.choose_spec hU).2.trans hdm.symm)
    have hcS : Classical.choose hS1 = d := hn ((Classical.choose_spec hS1).2.trans hdm.symm)
    have hfin : (Fin.cast (by rw [(Classical.choose_spec hU).2]) (idx (Classical.choose hU))) =
        (Fin.cast (by rw [(Classical.choose_spec hS1).2]) (idx (Classical.choose hS1))) := by
      apply Fin.ext
      simp only [Fin.val_cast]
      exact congr_arg (fun r => (idx r).1) (hcU.trans hcS.symm)
    simp [hfin]
  · by_cases hT : ∃ d, d ∈ T ∧ n d = m
    · rcases hT with ⟨d, hdT, hdm⟩
      have hU : ∃ d2, d2 ∈ S ∪ T ∧ n d2 = m := ⟨d, Or.inr hdT, hdm⟩
      have hT1 : ∃ d2, d2 ∈ T ∧ n d2 = m := ⟨d, hdT, hdm⟩
      rw [dif_pos hU, dif_neg hS, dif_pos hT1]
      have hcU : Classical.choose hU = d := hn ((Classical.choose_spec hU).2.trans hdm.symm)
      have hcT : Classical.choose hT1 = d := hn ((Classical.choose_spec hT1).2.trans hdm.symm)
      have hfin : (Fin.cast (by rw [(Classical.choose_spec hU).2]) (idx (Classical.choose hU))) =
          (Fin.cast (by rw [(Classical.choose_spec hT1).2]) (idx (Classical.choose hT1))) := by
        apply Fin.ext
        simp only [Fin.val_cast]
        exact congr_arg (fun r => (idx r).1) (hcU.trans hcT.symm)
      simp [hfin]
    · have hU : ¬ ∃ d, d ∈ S ∪ T ∧ n d = m := fun ⟨d, hd, hdm⟩ =>
        hd.elim (fun hs => hS ⟨d, hs, hdm⟩) (fun ht => hT ⟨d, ht, hdm⟩)
      rw [dif_neg hU, dif_neg hS, dif_neg hT]; simp

private lemma norm_signed_sum_zOfSet_le {n : ℕ → ℕ} (hn : Injective n)
    (idx : (d : ℕ) → Fin (n d + 1)) {k : ℕ} (T : Fin k → Set ℕ)
    (hpd : Pairwise (Disjoint on T)) (σ : Fin k → ℝ) (hσ : ∀ a, |σ a| ≤ 1) :
    ‖∑ a : Fin k, σ a • zOfSet n idx (T a)‖ ≤ 1 := by
  classical
  refine lp.norm_le_of_forall_le zero_le_one fun m => ?_
  have hsum : ∀ (F : Finset (Fin k)),
      (∑ a ∈ F, σ a • zOfSet n idx (T a)) m = ∑ a ∈ F, σ a • zOfSet n idx (T a) m := fun F => by
    induction F using Finset.induction_on with
    | empty => rfl
    | @insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, ih]
  rw [hsum Finset.univ]
  by_cases hex : ∃ a : Fin k, ∃ d, d ∈ T a ∧ n d = m
  · rcases hex with ⟨a0, d0, hd0, hdm⟩
    rw [Finset.sum_eq_single a0]
    · rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖zOfSet n idx (T a0) m‖ ≤ 1 := norm_zOfSetCell_le n idx (T a0) m
      exact (mul_le_mul (hσ a0) h1 (norm_nonneg _) zero_le_one).trans (one_mul 1).le
    · intro a _ hne
      have hnot : ¬ ∃ d, d ∈ T a ∧ n d = m := fun ⟨d, hd, hdm2⟩ =>
        Set.disjoint_left.mp (hpd hne) hd (hn (hdm2.trans hdm.symm) ▸ hd0)
      have hz : zOfSet n idx (T a) m = 0 := by
        change zOfSetCell n idx (T a) m = 0; simp [zOfSetCell, hnot]
      rw [hz, smul_zero]
    · intro h; exact (h (Finset.mem_univ a0)).elim
  · have h0 : ∀ a : Fin k, zOfSet n idx (T a) m = 0 := fun a => by
      have hnot : ¬ ∃ d, d ∈ T a ∧ n d = m := fun h => hex ⟨a, h⟩
      change zOfSetCell n idx (T a) m = 0; simp [zOfSetCell, hnot]
    simp [h0]

private lemma no_retraction_from_C_L1 {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ZSpace →L[ℝ] C(K, Lp ℝ 1 μ)) (B : C(K, Lp ℝ 1 μ) →L[ℝ] ZSpace)
    (hBA : ∀ z, B (A z) = z) : False := by
  let C : ℝ := max (max ‖A‖ ‖B‖) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hAnorm : ‖A‖ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBnorm : ‖B‖ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨E, hE, hEf, Pinf, hPnorm, hPrange, hPfix⟩ :=
    exists_l1_approximations μ (fun p : Σ m : ℕ, Fin (m + 1) => A (singleZ p.1 p.2))
  let coordCLM : ∀ (m : ℕ), Fin (m + 1) → (C(K, Lp ℝ 1 μ) →L[ℝ] ℝ) := fun m j =>
    LinearMap.mkContinuous
      { toFun := fun f => (B f m) j
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
      C fun f => by
        rw [Real.norm_eq_abs]
        have h1 : |(B f m) j| ≤ ‖B f m‖ := by
          simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (B f m) j
        have h2 : ‖B f m‖ ≤ ‖B f‖ := lp.norm_apply_le_norm (by norm_num) (B f) m
        exact (h1.trans h2).trans ((B.le_opNorm f).trans
          (mul_le_mul_of_nonneg_right hBnorm (norm_nonneg f)))
  have hcoordSum : ∀ (m : ℕ) (f : C(K, Lp ℝ 1 μ)),
      ∑ j : Fin (m + 1), |coordCLM m j f| ≤ C * ‖f‖ := fun m f => by
    change ∑ j : Fin (m + 1), |(B f m) j| ≤ C * ‖f‖
    rw [← block_norm_eq_sum]
    exact (lp.norm_apply_le_norm (by norm_num) (B f) m).trans
      ((B.le_opNorm f).trans (mul_le_mul_of_nonneg_right hBnorm (norm_nonneg f)))
  have hcoordNorm : ∀ (m : ℕ) (j : Fin (m + 1)) (f : C(K, Lp ℝ 1 μ)),
      |coordCLM m j f| ≤ C * ‖f‖ := fun m j f =>
    (Finset.single_le_sum (fun i _ => abs_nonneg (coordCLM m i f))
      (Finset.mem_univ j)).trans (hcoordSum m f)
  let s : ℕ → ℕ := fun d => (posAtoms μ E d).card
  let n : ℕ → ℕ := chooseLevel C s
  have hn : StrictMono n := chooseLevel_strictMono C s
  let embAtom : ∀ (d : ℕ), (Fin d → Bool) → (C(K, ℝ) →L[ℝ] C(K, Lp ℝ 1 μ)) := fun d β =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (atomUnit μ hE hEf d β)).compLeftContinuous ℝ K
  have hembAtom_le : ∀ {d : ℕ} {β : Fin d → Bool}, β ∈ posAtoms μ E d →
      ∀ g : C(K, ℝ), ‖embAtom d β g‖ ≤ ‖g‖ := fun hβ g => by
    refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun t => ?_
    change ‖g t • atomUnit μ hE hEf _ _‖ ≤ ‖g‖
    rw [norm_smul, norm_atomUnit μ hE hEf hβ, mul_one]
    exact ContinuousMap.norm_coe_le_norm g t
  have hpick : ∀ d : ℕ, ∃ j : Fin (n d + 1),
      ∀ f : C(K, Lp ℝ 1 μ), ‖f‖ ≤ C →
        |coordCLM (n d) j ((finProj μ hE hEf d).compLeftContinuous ℝ K f)| ≤ 1 / 4 := fun d => by
    let M : ℕ := n d + 1
    have hMgt : 48 * C ^ 4 * (s d : ℝ) ^ 2 < (M : ℝ) := by
      simpa [M, n] using chooseLevel_bound C s d
    have hβbd : ∀ β ∈ posAtoms μ E d,
        ∑ j : Fin M, ‖(coordCLM (n d) j).comp (embAtom d β)‖ ≤
          Real.sqrt (3 * (M : ℝ)) * C := fun β hβ =>
      cK_functional_sum_le (fun j => (coordCLM (n d) j).comp (embAtom d β)) hCpos.le fun g =>
        (hcoordSum (n d) (embAtom d β g)).trans
          (mul_le_mul_of_nonneg_left (hembAtom_le hβ g) hCpos.le)
    have htot : ∑ j : Fin M, ∑ β ∈ posAtoms μ E d,
        ‖(coordCLM (n d) j).comp (embAtom d β)‖ < ∑ _ : Fin M, (1 / (4 * C)) := by
      rw [Finset.sum_comm]
      have h1 : ∑ β ∈ posAtoms μ E d, ∑ j : Fin M,
          ‖(coordCLM (n d) j).comp (embAtom d β)‖ ≤
          (s d : ℝ) * (Real.sqrt (3 * (M : ℝ)) * C) := by
        refine (Finset.sum_le_sum hβbd).trans ?_
        simp [s]
      have h2 : ∑ _ : Fin M, (1 / (4 * C)) = (M : ℝ) / (4 * C) := by
        simp [div_eq_mul_inv]
      rw [h2]
      refine h1.trans_lt ?_
      have hposR : 0 < (M : ℝ) / (4 * C) := by positivity
      have hsq : ((s d : ℝ) * (Real.sqrt (3 * (M : ℝ)) * C)) ^ 2 <
          ((M : ℝ) / (4 * C)) ^ 2 := by
        have h3 : ((s d : ℝ) * (Real.sqrt (3 * (M : ℝ)) * C)) ^ 2 =
            3 * (M : ℝ) * C ^ 2 * (s d : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [h3, div_pow]
        have hden : (0 : ℝ) < (4 * C) ^ 2 := by positivity
        rw [lt_div_iff₀ hden]
        have hMpos : (0 : ℝ) < M := by positivity
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hposR.le hsq
    rcases Finset.exists_lt_of_sum_lt htot with ⟨j, _, hj⟩
    refine ⟨j, fun f hf => ?_⟩
    have hdecomp : (finProj μ hE hEf d).compLeftContinuous ℝ K f =
        ∑ β ∈ posAtoms μ E d,
          embAtom d β ((setIntCLM μ (boolAtom E d β)).compLeftContinuous ℝ K f) := by
      refine ContinuousMap.ext fun t => ?_
      change finProj μ hE hEf d (f t) = _
      simp only [finProj, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hdecomp, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ β ∈ posAtoms μ E d,
          |((coordCLM (n d) j).comp (embAtom d β))
            ((setIntCLM μ (boolAtom E d β)).compLeftContinuous ℝ K f)|
        ≤ ∑ β ∈ posAtoms μ E d,
            ‖(coordCLM (n d) j).comp (embAtom d β)‖ * C := by
          refine Finset.sum_le_sum fun β _ => ?_
          refine (((coordCLM (n d) j).comp (embAtom d β)).le_opNorm _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (ContinuousMap.norm_le _ hCpos.le).mpr fun t => ?_
          have h1 : ‖setIntCLM μ (boolAtom E d β) (f t)‖ ≤ ‖f t‖ := by
            simpa using (setIntCLM μ (boolAtom E d β)).le_of_opNorm_le
              (LinearMap.mkContinuous_norm_le _ zero_le_one _) (f t)
          exact h1.trans ((ContinuousMap.norm_coe_le_norm f t).trans hf)
      _ = (∑ β ∈ posAtoms μ E d, ‖(coordCLM (n d) j).comp (embAtom d β)‖) * C :=
          (Finset.sum_mul ..).symm
      _ ≤ (1 / (4 * C)) * C := mul_le_mul_of_nonneg_right hj.le hCpos.le
      _ = 1 / 4 := by field_simp [hCpos.ne']
  choose idx hidx using hpick
  let Atilde : ZSpace →L[ℝ] C(K, Lp ℝ 1 μ) := (Pinf.compLeftContinuous ℝ K).comp A
  have hAtilde_le : ∀ z : ZSpace, ‖Atilde z‖ ≤ C * ‖z‖ := fun z => by
    refine (ContinuousMap.norm_le _ (mul_nonneg hCpos.le (norm_nonneg z))).mpr fun t => ?_
    exact (hPnorm (A z t)).trans ((ContinuousMap.norm_coe_le_norm (A z) t).trans
      ((A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg z))))
  let ν : ℕ → Set ℕ → ℝ := fun d S => coordCLM (n d) (idx d) (Atilde (zOfSet n idx S))
  have hνadd : ∀ d (S T : Set ℕ), Disjoint S T → ν d (S ∪ T) = ν d S + ν d T :=
    fun d S T hST => by simp only [ν, zOfSet_disjoint_union hn.injective idx hST, map_add]
  have hνsv : ∀ d (k : ℕ) (T : Fin k → Set ℕ), Pairwise (Disjoint on T) →
      ∑ a, |ν d (T a)| ≤ C ^ 2 := fun d k T hpd => by
    let σ : Fin k → ℝ := fun a => if 0 ≤ ν d (T a) then 1 else -1
    have hσ : ∀ a, |σ a| ≤ 1 := fun a => by dsimp [σ]; split_ifs <;> norm_num
    have heq : ∑ a : Fin k, |ν d (T a)| =
        coordCLM (n d) (idx d) (Atilde (∑ a : Fin k, σ a • zOfSet n idx (T a))) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      change |ν d (T a)| = σ a * ν d (T a)
      dsimp [σ]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    rw [heq]
    refine (le_abs_self _).trans ?_
    calc |coordCLM (n d) (idx d) (Atilde (∑ a, σ a • zOfSet n idx (T a)))|
        ≤ C * ‖Atilde (∑ a, σ a • zOfSet n idx (T a))‖ := hcoordNorm _ _ _
      _ ≤ C * (C * ‖∑ a, σ a • zOfSet n idx (T a)‖) :=
          mul_le_mul_of_nonneg_left (hAtilde_le _) hCpos.le
      _ ≤ C * (C * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (norm_signed_sum_zOfSet_le hn.injective idx T hpd σ hσ) hCpos.le) hCpos.le
      _ = C ^ 2 := by ring
  have hνdiag : ∀ d, ν d {d} = 1 := fun d => by
    have hfix : Atilde (singleZ (n d) (idx d)) = A (singleZ (n d) (idx d)) :=
      ContinuousMap.ext fun t => hPfix ⟨n d, idx d⟩ t
    simp only [ν, zOfSet_singleton idx d, hfix]
    change (B (A (singleZ (n d) (idx d))) (n d)) (idx d) = 1
    rw [hBA, singleZ_apply_self]
  obtain ⟨D, hDinf, hDsmall⟩ :=
    rosenthal_lemma ν (sq_pos_of_pos hCpos) (by norm_num : (0 : ℝ) < 1 / 4) hνadd hνsv
  let fStar : C(K, Lp ℝ 1 μ) := Atilde (zOfSet n idx D)
  have hfStar_le : ‖fStar‖ ≤ C :=
    (hAtilde_le _).trans ((mul_le_mul_of_nonneg_left (norm_zOfSet_le n idx D) hCpos.le).trans
      (mul_one C).le)
  -- Uniform convergence of finProj d ∘ fStar to fStar on compact K
  have hunif : ∃ N0 : ℕ, ∀ d, N0 ≤ d →
      ‖(finProj μ hE hEf d).compLeftContinuous ℝ K fStar - fStar‖ ≤ 1 / (4 * C) := by
    let δ : ℝ := 1 / (4 * C)
    have hδ : 0 < δ := by positivity
    rcases isCompact_univ.elim_finite_subcover
      (fun x : K => { y : K | ‖fStar y - fStar x‖ < δ / 3 })
      (fun x => isOpen_lt (continuous_norm.comp (fStar.continuous.sub continuous_const))
        continuous_const)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, by simpa using hδ⟩) with ⟨F, hF⟩
    have hpt : ∀ x : K, ∃ N : ℕ, ∀ d, N ≤ d → ‖finProj μ hE hEf d (fStar x) - fStar x‖ < δ / 3 :=
      fun x => by
        have hx : fStar x ∈ convSet μ hE hEf := hPrange (A (zOfSet n idx D) x)
        rcases Metric.tendsto_atTop.mp hx (δ / 3) (by linarith) with ⟨N, hN⟩
        exact ⟨N, fun d hd => by simpa [dist_eq_norm] using hN d hd⟩
    choose N hN using hpt
    refine ⟨F.sup N, fun d hd => (ContinuousMap.norm_le _ hδ.le).mpr fun y => ?_⟩
    rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ y)) with ⟨x, hxF, hyx⟩
    have hyxlt : ‖fStar y - fStar x‖ < δ / 3 := hyx
    have hxd : ‖finProj μ hE hEf d (fStar x) - fStar x‖ < δ / 3 :=
      hN x d ((Finset.le_sup hxF).trans hd)
    have h1 : ‖finProj μ hE hEf d (fStar y - fStar x)‖ ≤ ‖fStar y - fStar x‖ :=
      norm_finProj_apply_le μ hE hEf d _
    change ‖finProj μ hE hEf d (fStar y) - fStar y‖ ≤ δ
    have htri : ‖finProj μ hE hEf d (fStar y) - fStar y‖ ≤
        ‖finProj μ hE hEf d (fStar y - fStar x)‖ +
        ‖finProj μ hE hEf d (fStar x) - fStar x‖ + ‖fStar x - fStar y‖ := by
      have heq : finProj μ hE hEf d (fStar y) - fStar y =
          (finProj μ hE hEf d (fStar y - fStar x) +
            (finProj μ hE hEf d (fStar x) - fStar x)) + (fStar x - fStar y) := by
        simp [map_sub]
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev (fStar x) (fStar y)] at htri
    linarith
  rcases hunif with ⟨N0, hN0⟩
  rcases hDinf.exists_gt N0 with ⟨d, hdD, hdgt⟩
  have hlow : 3 / 4 < ν d D := by
    have hsplit : D = {d} ∪ (D \ {d}) := by
      ext x; by_cases hx : x = d <;> simp [hx, hdD]
    have h1 : ν d D = ν d {d} + ν d (D \ {d}) := by
      conv_lhs => rw [hsplit]
      exact hνadd d {d} (D \ {d}) (Set.disjoint_singleton_left.mpr fun h => h.2 rfl)
    have h2 := (abs_lt.mp (hDsmall d hdD)).1
    linarith [hνdiag d]
  have hhigh : ν d D ≤ 1 / 2 := by
    set g : C(K, Lp ℝ 1 μ) := (finProj μ hE hEf d).compLeftContinuous ℝ K fStar
    have hsplit : ν d D = coordCLM (n d) (idx d) g + coordCLM (n d) (idx d) (fStar - g) := by
      change coordCLM (n d) (idx d) fStar = _
      rw [← map_add, add_sub_cancel]
    have h1 : |coordCLM (n d) (idx d) g| ≤ 1 / 4 := hidx d fStar hfStar_le
    have h2 : |coordCLM (n d) (idx d) (fStar - g)| ≤ 1 / 4 := by
      calc |coordCLM (n d) (idx d) (fStar - g)|
          ≤ C * ‖fStar - g‖ := hcoordNorm _ _ _
        _ = C * ‖g - fStar‖ := by rw [norm_sub_rev]
        _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left (hN0 d hdgt.le) hCpos.le
        _ = 1 / 4 := by field_simp [hCpos.ne']
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
  linarith

private theorem not_ultrapowersC0L1Complemented : ¬ UltrapowersC0L1Complemented.{u} := by
  intro hall
  have hne : (Filter.cofinite : Filter (ULift.{u} ℕ)).NeBot := Filter.cofinite_neBot
  rcases Ultrafilter.exists_le (Filter.cofinite : Filter (ULift.{u} ℕ)) with ⟨U, hU⟩
  rcases hall (ULift.{u} ℕ) U with ⟨K, tK, cK, h2K, Ω, mΩ, μ, M, _, P, hP, ⟨e⟩⟩
  let A : ZSpace →L[ℝ] C(K, Lp ℝ 1 μ) :=
    M.subtypeL.comp (e.toContinuousLinearMap.comp (embedToUltra U))
  let B : C(K, Lp ℝ 1 μ) →L[ℝ] ZSpace :=
    (projFromUltra U).comp (e.symm.toContinuousLinearMap.comp P)
  refine no_retraction_from_C_L1 μ A B fun z => ?_
  simp only [A, B, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
    hP]
  change projFromUltra U (e.symm (e (embedToUltra U z))) = z
  rw [e.symm_apply_apply]
  exact proj_comp_embed U hU z

end OMA.P_mo_249807

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249807.main) :=
  fun h => OMA.P_mo_249807.not_ultrapowersC0L1Complemented h.1
