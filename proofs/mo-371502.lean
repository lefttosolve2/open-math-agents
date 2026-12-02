import OMAStatements.S_mo_371502

/-!
Disproof of the selection principle for Borel density neighborhoods of a
Lebesgue null set `A ⊆ (0, 1)`.

We take a dense `G_delta` null set `A = ⋂ k, U k` in `(0, 1)` and a countable
dense sequence `x : ℕ → (0, 1) \ A`. Using dyadic shells around each `z`, we
define `Eset z ⊆ (0, 1)` which contains a Euclidean open neighborhood of every
point `a ∈ A` (as `a ≠ z`), while having Lebesgue density `0` at `z`. Setting
`B n = (⋂ k ≤ n, Eset (x k)) \ range x`, each `B n` is a Borel density
neighborhood of `A`.

If compact sets `K n ⊆ B n` existed with `K_union = ⋃ n, K n`, then at every
`x m` the finite union `⋃ k < m, K k` is compact and misses `x m`, so inside a
small neighborhood of `x m` the set `K_union` lies inside `Eset (x m)` and
therefore has density `0` at `x m`. By continuity of the fixed-radius density
averages `f n t`, the sets `{t | ∃ n ≥ N, f n t < 1 / 2}` are open and dense
in `(0, 1)`. Baire category then yields a point `a ∈ A` where `f n a < 1 / 2`
infinitely often, contradicting `K_union` being a density neighborhood of `A`.
-/

namespace Mo371502Disproof

open OMA.S_mo_371502 MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Dense `G_delta` null set `A` -/

abbrev Rat01 := {q : ℚ // (0 : ℚ) < q ∧ q < 1}

instance : Nonempty Rat01 := ⟨⟨1 / 2, by norm_num⟩⟩

noncomputable def qseq : ℕ → Rat01 :=
  Classical.choose (exists_surjective_nat Rat01)

lemma qseq_surj : Function.Surjective qseq :=
  Classical.choose_spec (exists_surjective_nat Rat01)

noncomputable def r (m : ℕ) : ℝ :=
  ((qseq m).1 : ℝ)

lemma r_mem_Ioo (m : ℕ) : r m ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := (qseq m).2
  exact ⟨by simp only [r]; exact_mod_cast h.1, by simp only [r]; exact_mod_cast h.2⟩

lemma r_dense_Ioo {u v : ℝ} (huv : u < v) (h0 : 0 ≤ u) (h1 : v ≤ 1) :
    ∃ m : ℕ, r m ∈ Set.Ioo u v := by
  obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn huv
  have hq0 : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt h0 hqu
    exact_mod_cast this
  have hq1 : q < 1 := by
    have : (q : ℝ) < 1 := lt_of_lt_of_le hqv h1
    exact_mod_cast this
  obtain ⟨m, hm⟩ := qseq_surj ⟨q, hq0, hq1⟩
  refine ⟨m, ?_⟩
  have hrm : r m = (q : ℝ) := by simp [r, hm]
  rw [hrm]
  exact ⟨hqu, hqv⟩

noncomputable def U (k : ℕ) : Set ℝ :=
  Set.Ioo 0 1 ∩ ⋃ m : ℕ, Set.Ioo (r m - (2⁻¹ : ℝ) ^ (k + m + 3)) (r m + (2⁻¹ : ℝ) ^ (k + m + 3))

lemma isOpen_U (k : ℕ) : IsOpen (U k) :=
  isOpen_Ioo.inter (isOpen_iUnion fun _ => isOpen_Ioo)

lemma measurableSet_U (k : ℕ) : MeasurableSet (U k) :=
  (isOpen_U k).measurableSet

lemma U_subset_Ioo (k : ℕ) : U k ⊆ Set.Ioo 0 1 :=
  Set.inter_subset_left

lemma U_antitone : Antitone U := by
  intro k₁ k₂ hk y hy
  refine ⟨hy.1, ?_⟩
  rcases Set.mem_iUnion.mp hy.2 with ⟨m, hm⟩
  refine Set.mem_iUnion.mpr ⟨m, ?_⟩
  have hpow : (2⁻¹ : ℝ) ^ (k₂ + m + 3) ≤ (2⁻¹ : ℝ) ^ (k₁ + m + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

lemma U_dense_Ioo (k : ℕ) {u v : ℝ} (huv : u < v) (h0 : 0 ≤ u) (h1 : v ≤ 1) :
    ∃ y ∈ U k, y ∈ Set.Ioo u v := by
  obtain ⟨m, hm⟩ := r_dense_Ioo huv h0 h1
  refine ⟨r m, ⟨r_mem_Ioo m, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩, hm⟩
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + m + 3) := by positivity
  exact ⟨by linarith, by linarith⟩

lemma tsum_half_pow_ennreal : (∑' m : ℕ, (2⁻¹ : ENNReal) ^ m) = 2 := by
  rw [ENNReal.tsum_geometric]
  have h2 : (2⁻¹ : ENNReal) + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have h12 : (1 : ENNReal) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add (by norm_num) h2.symm
  rw [h12, inv_inv]

lemma volume_U_le (k : ℕ) : volume (U k) ≤ (2⁻¹ : ENNReal) ^ k := by
  have hsub : volume (U k) ≤
      volume (⋃ m : ℕ, Set.Ioo (r m - (2⁻¹ : ℝ) ^ (k + m + 3)) (r m + (2⁻¹ : ℝ) ^ (k + m + 3))) :=
    measure_mono Set.inter_subset_right
  refine hsub.trans ((measure_iUnion_le _).trans ?_)
  have hterm : ∀ m : ℕ,
      volume (Set.Ioo (r m - (2⁻¹ : ℝ) ^ (k + m + 3)) (r m + (2⁻¹ : ℝ) ^ (k + m + 3))) =
        (2⁻¹ : ENNReal) ^ (k + 2) * (2⁻¹ : ENNReal) ^ m := by
    intro m
    rw [Real.volume_Ioo]
    have hlen : (r m + (2⁻¹ : ℝ) ^ (k + m + 3)) - (r m - (2⁻¹ : ℝ) ^ (k + m + 3)) =
        (2⁻¹ : ℝ) ^ (k + m + 2) := by
      rw [show k + m + 3 = (k + m + 2) + 1 by omega, pow_succ]
      ring
    rw [hlen, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
    rw [show k + m + 2 = (k + 2) + m by omega, pow_add]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, tsum_half_pow_ennreal]
  calc
    (2⁻¹ : ENNReal) ^ (k + 2) * 2
      = (2⁻¹ : ENNReal) ^ k * (2⁻¹ * 2⁻¹ * 2) := by
          rw [pow_add, pow_two]; ring
    _ = (2⁻¹ : ENNReal) ^ k * 2⁻¹ := by
          rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    _ ≤ (2⁻¹ : ENNReal) ^ k * 1 := by
          gcongr; norm_num
    _ = (2⁻¹ : ENNReal) ^ k := mul_one _

noncomputable def A : Set ℝ :=
  ⋂ k : ℕ, U k

lemma A_subset : A ⊆ Set.Ioo 0 1 :=
  (Set.iInter_subset U 0).trans (U_subset_Ioo 0)

lemma volume_A : volume A = 0 := by
  rw [← le_zero_iff]
  have hle : ∀ k : ℕ, volume A ≤ (2⁻¹ : ENNReal) ^ k := fun k =>
    (measure_mono (Set.iInter_subset U k)).trans (volume_U_le k)
  have ht : Tendsto (fun k : ℕ => (2⁻¹ : ENNReal) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hle)

/-! ### Countable dense sequence `x` outside `A` -/

abbrev Pair01 := {p : ℚ × ℚ // (0 : ℚ) < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

instance : Nonempty Pair01 := ⟨⟨(1 / 4, 3 / 4), by norm_num⟩⟩

noncomputable def pseq : ℕ → Pair01 :=
  Classical.choose (exists_surjective_nat Pair01)

lemma pseq_surj : Function.Surjective pseq :=
  Classical.choose_spec (exists_surjective_nat Pair01)

lemma exists_not_mem_A_Ioo (p : Pair01) :
    (Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) \ A).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  have hvol : volume (Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)) ≤ volume A := measure_mono h
  rw [volume_A, Real.volume_Ioo] at hvol
  have hp : (p.1.1 : ℝ) < (p.1.2 : ℝ) := by exact_mod_cast p.2.2.1
  have hpos : 0 < ENNReal.ofReal ((p.1.2 : ℝ) - (p.1.1 : ℝ)) :=
    ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)
  exact absurd (le_antisymm hvol bot_le) hpos.ne'

noncomputable def x (n : ℕ) : ℝ :=
  Classical.choose (exists_not_mem_A_Ioo (pseq n))

lemma x_mem_Ioo_pseq (n : ℕ) : x n ∈ Set.Ioo ((pseq n).1.1 : ℝ) ((pseq n).1.2 : ℝ) :=
  (Classical.choose_spec (exists_not_mem_A_Ioo (pseq n))).1

lemma x_not_mem_A (n : ℕ) : x n ∉ A :=
  (Classical.choose_spec (exists_not_mem_A_Ioo (pseq n))).2

lemma x_mem_Ioo (n : ℕ) : x n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp := (pseq n).2
  have hx := x_mem_Ioo_pseq n
  have h0 : (0 : ℝ) < ((pseq n).1.1 : ℝ) := by exact_mod_cast hp.1
  have h1 : ((pseq n).1.2 : ℝ) < 1 := by exact_mod_cast hp.2.2
  exact ⟨lt_trans h0 hx.1, lt_trans hx.2 h1⟩

lemma x_dense_Ioo {u v : ℝ} (huv : u < v) (h0 : 0 ≤ u) (h1 : v ≤ 1) :
    ∃ n : ℕ, x n ∈ Set.Ioo u v := by
  obtain ⟨q₁, hq₁u, hq₁v⟩ := exists_rat_btwn huv
  obtain ⟨q₂, hq₂₁, hq₂v⟩ := exists_rat_btwn hq₁v
  have hq0 : (0 : ℚ) < q₁ := by
    have : (0 : ℝ) < (q₁ : ℝ) := lt_of_le_of_lt h0 hq₁u
    exact_mod_cast this
  have hq12 : q₁ < q₂ := by exact_mod_cast hq₂₁
  have hq21 : q₂ < 1 := by
    have : (q₂ : ℝ) < 1 := lt_of_lt_of_le hq₂v h1
    exact_mod_cast this
  obtain ⟨n, hn⟩ := pseq_surj ⟨(q₁, q₂), hq0, hq12, hq21⟩
  refine ⟨n, ?_⟩
  have hxn := x_mem_Ioo_pseq n
  rw [hn] at hxn
  exact ⟨lt_trans hq₁u hxn.1, lt_trans hxn.2 hq₂v⟩

/-! ### Shell complements `Eset` and neighborhoods `B n` -/

noncomputable def shell (z : ℝ) (j : ℕ) : Set ℝ :=
  {y : ℝ | (2⁻¹ : ℝ) ^ (j + 1) ≤ |y - z| ∧ |y - z| ≤ (2⁻¹ : ℝ) ^ j}

lemma isClosed_shell (z : ℝ) (j : ℕ) : IsClosed (shell z j) := by
  have hcont : Continuous (fun y : ℝ => |y - z|) := (continuous_id.sub continuous_const).abs
  exact (isClosed_Ici.preimage hcont).inter (isClosed_Iic.preimage hcont)

lemma measurableSet_shell (z : ℝ) (j : ℕ) : MeasurableSet (shell z j) :=
  (isClosed_shell z j).measurableSet

noncomputable def Cset (z : ℝ) : Set ℝ :=
  Set.Ioo 0 1 ∩ ({z} ∪ ⋃ j : ℕ, shell z j \ U (2 * j))

noncomputable def Eset (z : ℝ) : Set ℝ :=
  Set.Ioo 0 1 \ Cset z

noncomputable def B (n : ℕ) : Set ℝ :=
  (⋂ k ≤ n, Eset (x k)) \ Set.range x

lemma measurableSet_Cset (z : ℕ → ℝ) (k : ℕ) : MeasurableSet (Cset (z k)) := by
  refine measurableSet_Ioo.inter ((MeasurableSet.singleton _).union ?_)
  exact MeasurableSet.iUnion fun j => (measurableSet_shell _ j).diff (measurableSet_U _)

lemma measurableSet_Eset (z : ℝ) : MeasurableSet (Eset z) := by
  refine measurableSet_Ioo.diff (measurableSet_Ioo.inter ((MeasurableSet.singleton z).union ?_))
  exact MeasurableSet.iUnion fun j => (measurableSet_shell z j).diff (measurableSet_U _)

lemma measurableSet_B (n : ℕ) : MeasurableSet (B n) := by
  refine (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_Eset (x k)).diff ?_
  exact (Set.countable_range x).measurableSet

lemma B_subset_Ioo (n : ℕ) : B n ⊆ Set.Ioo 0 1 := by
  intro y hy
  have hy0 := Set.mem_iInter.mp hy.1 0
  have hy0' := Set.mem_iInter.mp hy0 (Nat.zero_le n)
  exact hy0'.1

lemma exists_open_nhd_Eset {z a : ℝ} (ha : a ∈ A) (hne : a ≠ z) :
    ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧ V ⊆ Eset z := by
  set d : ℝ := |a - z|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (half_pos hd_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
  let V : Set ℝ := Set.Ioo (a - d / 2) (a + d / 2) ∩ Set.Ioo 0 1 ∩ U (2 * J)
  refine ⟨V, (isOpen_Ioo.inter isOpen_Ioo).inter (isOpen_U (2 * J)), ?_, ?_⟩
  · refine ⟨⟨⟨by linarith, by linarith⟩, A_subset ha⟩, Set.mem_iInter.mp ha (2 * J)⟩
  · intro y hy
    refine ⟨hy.1.2, ?_⟩
    rintro ⟨_, hyC⟩
    have hy_dist : d / 2 < |y - z| := by
      have hya : |y - a| < d / 2 := abs_lt.mpr ⟨by linarith [hy.1.1.1], by linarith [hy.1.1.2]⟩
      have htri : d ≤ |y - z| + |y - a| := by
        calc d = |(a - y) + (y - z)| := by dsimp [d]; ring_nf
          _ ≤ |a - y| + |y - z| := abs_add_le _ _
          _ = |y - a| + |y - z| := by rw [abs_sub_comm]
          _ = |y - z| + |y - a| := add_comm _ _
      linarith
    rcases hyC with hyz | hy_shell
    · rw [Set.mem_singleton_iff] at hyz
      subst hyz
      simp only [sub_self, abs_zero] at hy_dist
      linarith
    · rcases Set.mem_iUnion.mp hy_shell with ⟨j, hy_mem_shell, hy_not_U⟩
      by_cases hj : J ≤ j
      · have hpow : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ J :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        have hle : |y - z| ≤ (2⁻¹ : ℝ) ^ j := hy_mem_shell.2
        linarith
      · have hj' : 2 * j ≤ 2 * J := by omega
        exact hy_not_U (U_antitone hj' hy.2)

lemma isDensityNhd_B (n : ℕ) : IsDensityNhd (B n) A := by
  refine ⟨measurableSet_B n, B_subset_Ioo n, ?_⟩
  intro a ha
  have hopen_k : ∀ k : ℕ, ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧ V ⊆ Eset (x k) := by
    intro k
    have hne : a ≠ x k := fun h => x_not_mem_A k (h ▸ ha)
    exact exists_open_nhd_Eset ha hne
  choose V hV_open hVa hV_sub using hopen_k
  let Vint : Set ℝ := ⋂ k ∈ Finset.range (n + 1), V k
  have hVint_open : IsOpen Vint := isOpen_biInter_finset fun k _ => hV_open k
  have ha_Vint : a ∈ Vint := Set.mem_iInter₂.mpr fun k _ => hVa k
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hVint_open a ha_Vint
  have hIcc_sub : ∀ ε ∈ Set.Ioo 0 δ,
      Set.Icc (a - ε) (a + ε) \ Set.range x ⊆ B n ∩ Set.Icc (a - ε) (a + ε) := by
    intro ε hε y hy
    refine ⟨⟨?_, hy.2⟩, hy.1⟩
    refine Set.mem_iInter₂.mpr fun k hk => ?_
    have hy_ball : y ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1.1, hε.2], by linarith [hy.1.2, hε.2]⟩
    have hy_Vint : y ∈ Vint := hδ_sub hy_ball
    exact hV_sub k (Set.mem_iInter₂.mp hy_Vint k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hvol_eq : ∀ ε ∈ Set.Ioo 0 δ,
      (volume (B n ∩ Set.Icc (a - ε) (a + ε))).toReal / (2 * ε) = 1 := by
    intro ε hε
    have hlo : volume (Set.Icc (a - ε) (a + ε) \ Set.range x) ≤
        volume (B n ∩ Set.Icc (a - ε) (a + ε)) := measure_mono (hIcc_sub ε hε)
    have hhi : volume (B n ∩ Set.Icc (a - ε) (a + ε)) ≤ volume (Set.Icc (a - ε) (a + ε)) :=
      measure_mono Set.inter_subset_right
    have hnull : volume (Set.range x) = 0 := (Set.countable_range x).measure_zero volume
    have hdiff : volume (Set.Icc (a - ε) (a + ε) \ Set.range x) = volume (Set.Icc (a - ε) (a + ε)) :=
      measure_sdiff_null hnull
    rw [hdiff] at hlo
    have heq : volume (B n ∩ Set.Icc (a - ε) (a + ε)) = volume (Set.Icc (a - ε) (a + ε)) :=
      le_antisymm hhi hlo
    rw [heq, Real.volume_Icc]
    have hlen : (a + ε) - (a - ε) = 2 * ε := by ring
    rw [hlen, ENNReal.toReal_ofReal (by linarith [hε.1])]
    exact div_self (by linarith [hε.1])
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (volume (B n ∩ Set.Icc (a - ε) (a + ε))).toReal / (2 * ε) = 1 :=
    eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ_pos, fun ε hε hε_pos => hvol_eq ε ⟨hε_pos, by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε; exact hε⟩⟩)
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

lemma exists_dyadic_bracket {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ J : ℕ, (2⁻¹ : ℝ) ^ (J + 1) < ε ∧ ε ≤ (2⁻¹ : ℝ) ^ J := by
  have hex : ∃ n : ℕ, (2⁻¹ : ℝ) ^ n < ε :=
    exists_pow_lt_of_lt_one hε0 (by norm_num : (2⁻¹ : ℝ) < 1)
  classical
  set n := Nat.find hex
  have hn_lt : (2⁻¹ : ℝ) ^ n < ε := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero] at hn_lt
    linarith
  refine ⟨n - 1, ?_, ?_⟩
  · rwa [show n - 1 + 1 = n by omega]
  · by_contra hlt
    push Not at hlt
    have hmin := Nat.find_min hex (m := n - 1) (by omega)
    exact hmin hlt

lemma tendsto_Eset_zero (z : ℝ) :
    Tendsto (fun ε : ℝ => (volume (Eset z ∩ Set.Icc (z - ε) (z + ε))).toReal / (2 * ε))
      (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (volume (Eset z ∩ Set.Icc (z - ε) (z + ε))).toReal / (2 * ε) ≤ 4 * ε := by
    intro ε hε
    obtain ⟨J, hJ_lo, hJ_hi⟩ := exists_dyadic_bracket hε.1 hε.2
    have hcov : Eset z ∩ Set.Icc (z - ε) (z + ε) ⊆ ⋃ j : ℕ, U (2 * (J + j)) := by
      intro y ⟨hyE, hyIcc⟩
      have hyIoo : y ∈ Set.Ioo 0 1 := hyE.1
      have hy_not_C : y ∉ Cset z := hyE.2
      have hy_ne : y ≠ z := fun h => hy_not_C ⟨hyIoo, Or.inl h⟩
      have hy_dist_pos : 0 < |y - z| := abs_pos.mpr (sub_ne_zero.mpr hy_ne)
      have hy_dist_le : |y - z| ≤ (2⁻¹ : ℝ) ^ J := by
        have : |y - z| ≤ ε := abs_le.mpr ⟨by linarith [hyIcc.1], by linarith [hyIcc.2]⟩
        linarith
      have hm_exists : ∃ m : ℕ, J ≤ m ∧ y ∈ shell z m := by
        by_cases heq : |y - z| = (2⁻¹ : ℝ) ^ J
        · refine ⟨J, le_rfl, ?_, heq.le⟩
          rw [heq, pow_succ]
          nlinarith [show (0 : ℝ) < (2⁻¹ : ℝ) ^ J by positivity]
        · have hlt : |y - z| < (2⁻¹ : ℝ) ^ J := lt_of_le_of_ne hy_dist_le heq
          have hex2 : ∃ k : ℕ, (2⁻¹ : ℝ) ^ k ≤ |y - z| :=
            (exists_pow_lt_of_lt_one hy_dist_pos (by norm_num : (2⁻¹ : ℝ) < 1)).imp fun _ h => h.le
          classical
          set k := Nat.find hex2
          have hk_le : (2⁻¹ : ℝ) ^ k ≤ |y - z| := Nat.find_spec hex2
          have hk_gt : J < k := by
            by_contra hle
            push Not at hle
            have hpow : (2⁻¹ : ℝ) ^ J ≤ (2⁻¹ : ℝ) ^ k :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
            linarith
          have hk_prev : |y - z| < (2⁻¹ : ℝ) ^ (k - 1) := by
            by_contra hge
            push Not at hge
            exact Nat.find_min hex2 (m := k - 1) (by omega) hge
          refine ⟨k - 1, by omega, ?_, hk_prev.le⟩
          rwa [show k - 1 + 1 = k by omega]
      obtain ⟨m, hm_ge, hm_shell⟩ := hm_exists
      have hyU : y ∈ U (2 * m) := by
        by_contra hnotU
        exact hy_not_C ⟨hyIoo, Or.inr (Set.mem_iUnion.mpr ⟨m, hm_shell, hnotU⟩)⟩
      refine Set.mem_iUnion.mpr ⟨m - J, ?_⟩
      rwa [show J + (m - J) = m by omega]
    have hvol : volume (Eset z ∩ Set.Icc (z - ε) (z + ε)) ≤
        ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ (2 * J)) := by
      refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
      have hterm : ∀ j : ℕ, volume (U (2 * (J + j))) ≤ (2⁻¹ : ENNReal) ^ (2 * J) * (2⁻¹ : ENNReal) ^ j := by
        intro j
        refine (volume_U_le (2 * (J + j))).trans ?_
        rw [show 2 * (J + j) = 2 * J + 2 * j by omega, pow_add]
        have hle_j : (2⁻¹ : ENNReal) ^ (2 * j) ≤ (2⁻¹ : ENNReal) ^ j :=
          pow_le_pow_right_of_le_one' (by norm_num) (by omega)
        exact mul_le_mul_right hle_j _
      calc
        ∑' j : ℕ, volume (U (2 * (J + j)))
          ≤ ∑' j : ℕ, (2⁻¹ : ENNReal) ^ (2 * J) * (2⁻¹ : ENNReal) ^ j :=
              ENNReal.tsum_le_tsum hterm
        _ = (2⁻¹ : ENNReal) ^ (2 * J) * ∑' j : ℕ, (2⁻¹ : ENNReal) ^ j := ENNReal.tsum_mul_left
        _ = (2⁻¹ : ENNReal) ^ (2 * J) * 2 := by rw [tsum_half_pow_ennreal]
        _ = ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ (2 * J)) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
                ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
    have htoReal : (volume (Eset z ∩ Set.Icc (z - ε) (z + ε))).toReal ≤ 2 * (2⁻¹ : ℝ) ^ (2 * J) := by
      have hfin : ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ (2 * J)) ≠ ⊤ := ENNReal.ofReal_ne_top
      calc
        (volume (Eset z ∩ Set.Icc (z - ε) (z + ε))).toReal
          ≤ (ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ (2 * J))).toReal :=
              ENNReal.toReal_mono hfin hvol
        _ = 2 * (2⁻¹ : ℝ) ^ (2 * J) := ENNReal.toReal_ofReal (by positivity)
    have h2pow : (2⁻¹ : ℝ) ^ (2 * J) = ((2⁻¹ : ℝ) ^ J) ^ 2 := by
      rw [show 2 * J = J * 2 by ring, pow_mul]
    have hdenom : (2⁻¹ : ℝ) ^ J < 2 * ε := by
      have : (2⁻¹ : ℝ) ^ (J + 1) = (2⁻¹ : ℝ) ^ J / 2 := by rw [pow_succ]; ring
      linarith
    have hpos_J : 0 < (2⁻¹ : ℝ) ^ J := by positivity
    calc
      (volume (Eset z ∩ Set.Icc (z - ε) (z + ε))).toReal / (2 * ε)
        ≤ (2 * (2⁻¹ : ℝ) ^ (2 * J)) / (2 * ε) := by
            exact div_le_div_of_nonneg_right htoReal (by linarith [hε.1])
      _ ≤ (2 * (2⁻¹ : ℝ) ^ (2 * J)) / ((2⁻¹ : ℝ) ^ J) := by
            exact div_le_div_of_nonneg_left (by positivity) hpos_J hdenom.le
      _ = 2 * (2⁻¹ : ℝ) ^ J := by
            rw [h2pow, sq]
            field_simp [hpos_J.ne']
      _ = 4 * ((2⁻¹ : ℝ) ^ (J + 1)) := by
            rw [pow_succ]; ring
      _ ≤ 4 * ε := by linarith
  have h_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ (volume (Eset z ∩ Set.Icc (z - ε) (z + ε))).toReal / (2 * ε) :=
    eventually_nhdsWithin_of_forall fun ε hε =>
      div_nonneg ENNReal.toReal_nonneg (by linarith [Set.mem_Ioi.mp hε])
  have h_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (volume (Eset z ∩ Set.Icc (z - ε) (z + ε))).toReal / (2 * ε) ≤ 4 * ε :=
    eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨1, one_pos, fun ε hε hε_pos => hbound ε ⟨hε_pos, by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε; exact hε⟩⟩)
  have h4 : Tendsto (fun ε : ℝ => 4 * ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 4 * ε) (𝓝 0) (𝓝 (4 * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 h_nn h_le

/-! ### Continuity of fixed-radius density averages and Baire category contradiction -/

lemma volume_inter_Icc_continuous (K : Set ℝ) {r0 : ℝ} (_hr0 : 0 < r0) :
    Continuous (fun t : ℝ => (volume (K ∩ Set.Icc (t - r0) (t + r0))).toReal) := by
  have h_diff_vol : ∀ t₁ t₂ : ℝ,
      volume (K ∩ Set.Icc (t₁ - r0) (t₁ + r0)) ≤
        volume (K ∩ Set.Icc (t₂ - r0) (t₂ + r0)) + ENNReal.ofReal (2 * |t₁ - t₂|) := by
    intro t₁ t₂
    let I₁ := Set.Icc (t₁ - r0) (t₁ + r0)
    let I₂ := Set.Icc (t₂ - r0) (t₂ + r0)
    let J₁ := Set.Icc (min (t₁ - r0) (t₂ - r0)) (max (t₁ - r0) (t₂ - r0))
    let J₂ := Set.Icc (min (t₁ + r0) (t₂ + r0)) (max (t₁ + r0) (t₂ + r0))
    have hsub : K ∩ I₁ ⊆ (K ∩ I₂) ∪ (J₁ ∪ J₂) := by
      intro y ⟨hyK, hy1⟩
      by_cases hy2 : y ∈ I₂
      · exact Or.inl ⟨hyK, hy2⟩
      · refine Or.inr ?_
        simp only [I₂, Set.mem_Icc, not_and_or, not_le] at hy2
        rcases hy2 with hlt | hgt
        · left
          refine ⟨le_trans (min_le_left _ _) hy1.1, le_trans hlt.le (le_max_right _ _)⟩
        · right
          refine ⟨le_trans (min_le_right _ _) hgt.le, le_trans hy1.2 (le_max_left _ _)⟩
    have hJ₁ : volume J₁ = ENNReal.ofReal |t₁ - t₂| := by
      rw [Real.volume_Icc, max_sub_min_eq_abs]
      congr 1
      rw [show (t₂ - r0) - (t₁ - r0) = -(t₁ - t₂) by ring, abs_neg]
    have hJ₂ : volume J₂ = ENNReal.ofReal |t₁ - t₂| := by
      rw [Real.volume_Icc, max_sub_min_eq_abs]
      congr 1
      rw [show (t₂ + r0) - (t₁ + r0) = -(t₁ - t₂) by ring, abs_neg]
    calc
      volume (K ∩ I₁) ≤ volume ((K ∩ I₂) ∪ (J₁ ∪ J₂)) := measure_mono hsub
      _ ≤ volume (K ∩ I₂) + volume (J₁ ∪ J₂) := measure_union_le _ _
      _ ≤ volume (K ∩ I₂) + (volume J₁ + volume J₂) := by gcongr; exact measure_union_le _ _
      _ = volume (K ∩ I₂) + ENNReal.ofReal (2 * |t₁ - t₂|) := by
            rw [hJ₁, hJ₂, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), two_mul]
  have hfin : ∀ t : ℝ, volume (K ∩ Set.Icc (t - r0) (t + r0)) ≠ ⊤ := by
    intro t
    have hle : volume (K ∩ Set.Icc (t - r0) (t + r0)) ≤ volume (Set.Icc (t - r0) (t + r0)) :=
      measure_mono Set.inter_subset_right
    rw [Real.volume_Icc] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hLip : ∀ t₁ t₂ : ℝ,
      |(volume (K ∩ Set.Icc (t₁ - r0) (t₁ + r0))).toReal -
          (volume (K ∩ Set.Icc (t₂ - r0) (t₂ + r0))).toReal| ≤ 2 * |t₁ - t₂| := by
    intro t₁ t₂
    have h12 : (volume (K ∩ Set.Icc (t₁ - r0) (t₁ + r0))).toReal ≤
        (volume (K ∩ Set.Icc (t₂ - r0) (t₂ + r0))).toReal + 2 * |t₁ - t₂| := by
      have hm := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfin t₂, ENNReal.ofReal_ne_top⟩) (h_diff_vol t₁ t₂)
      rwa [ENNReal.toReal_add (hfin t₂) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (abs_nonneg _))] at hm
    have h21 : (volume (K ∩ Set.Icc (t₂ - r0) (t₂ + r0))).toReal ≤
        (volume (K ∩ Set.Icc (t₁ - r0) (t₁ + r0))).toReal + 2 * |t₁ - t₂| := by
      have hm := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfin t₁, ENNReal.ofReal_ne_top⟩) (h_diff_vol t₂ t₁)
      rw [ENNReal.toReal_add (hfin t₁) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (abs_nonneg _)), abs_sub_comm] at hm
      exact hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / 2, half_pos hε, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  calc
    |(volume (K ∩ Set.Icc (s - r0) (s + r0))).toReal -
        (volume (K ∩ Set.Icc (t - r0) (t + r0))).toReal|
      ≤ 2 * |s - t| := hLip s t
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

lemma dense_of_Iio_Ioi_dense_Ioo {S : Set ℝ}
    (h_lo : Set.Iio 0 ⊆ S) (h_hi : Set.Ioi 1 ⊆ S)
    (h_mid : ∀ u v : ℝ, u < v → 0 ≤ u → v ≤ 1 → ∃ y ∈ S, y ∈ Set.Ioo u v) :
    Dense S := by
  rw [Metric.dense_iff]
  intro t ε hε
  by_cases ht0 : t < 0
  · exact ⟨t, by simp [hε], h_lo ht0⟩
  by_cases ht1 : 1 < t
  · exact ⟨t, by simp [hε], h_hi ht1⟩
  push Not at ht0 ht1
  set u := max 0 (t - ε / 2)
  set v := min 1 (t + ε / 2)
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨y, hyS, hyIoo⟩ := h_mid u v huv (le_max_left _ _) (min_le_left _ _)
  refine ⟨y, ?_, hyS⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hu : t - ε / 2 ≤ u := le_max_right _ _
  have hv : v ≤ t + ε / 2 := min_le_right _ _
  exact ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩

end Mo371502Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371502.main) := by
  intro hmain
  open Mo371502Disproof MeasureTheory Filter Topology in
  obtain ⟨K, hK, hK_nhd⟩ := hmain A B A_subset volume_A isDensityNhd_B
  let K_union : Set ℝ := ⋃ n : ℕ, K n
  -- Step 1: `K_union` has density 0 at every `x m`
  have hK_zero : ∀ m : ℕ,
      Tendsto (fun ε : ℝ => (volume (K_union ∩ Set.Icc (x m - ε) (x m + ε))).toReal / (2 * ε))
        (𝓝[>] 0) (𝓝 0) := by
    intro m
    let F : Set ℝ := ⋃ k ∈ Finset.range m, K k
    have hF_compact : IsCompact F :=
      (Finset.range m).isCompact_biUnion fun k _ => (hK k).1
    have hx_not_F : x m ∉ F := by
      intro hxF
      rcases Set.mem_iUnion₂.mp hxF with ⟨k, _, hxk⟩
      have hB : x m ∈ B k := (hK k).2 hxk
      exact hB.2 ⟨m, rfl⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.isOpen_iff.mp hF_compact.isClosed.isOpen_compl (x m) hx_not_F
    have hsub : ∀ ε ∈ Set.Ioo 0 δ,
        K_union ∩ Set.Icc (x m - ε) (x m + ε) ⊆ Eset (x m) ∩ Set.Icc (x m - ε) (x m + ε) := by
      intro ε hε y ⟨hyK, hyIcc⟩
      refine ⟨?_, hyIcc⟩
      rcases Set.mem_iUnion.mp hyK with ⟨n, hyn⟩
      have hmn : m ≤ n := by
        by_contra hlt
        push Not at hlt
        have hy_ball : y ∈ Metric.ball (x m) δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hyIcc.1, hε.2], by linarith [hyIcc.2, hε.2]⟩
        have hy_not_F : y ∉ F := hδ_ball hy_ball
        exact hy_not_F (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, hyn⟩)
      have hyB : y ∈ B n := (hK n).2 hyn
      exact Set.mem_iInter₂.mp hyB.1 m hmn
    have h_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 ≤ (volume (K_union ∩ Set.Icc (x m - ε) (x m + ε))).toReal / (2 * ε) :=
      eventually_nhdsWithin_of_forall fun ε hε =>
        div_nonneg ENNReal.toReal_nonneg (by linarith [Set.mem_Ioi.mp hε])
    have h_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (volume (K_union ∩ Set.Icc (x m - ε) (x m + ε))).toReal / (2 * ε) ≤
        (volume (Eset (x m) ∩ Set.Icc (x m - ε) (x m + ε))).toReal / (2 * ε) := by
      refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, ?_⟩)
      intro ε hε hε_pos
      have hε0 : 0 < ε := Set.mem_Ioi.mp hε_pos
      have hε_lt : ε < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε; exact hε
      have hvol_le : volume (K_union ∩ Set.Icc (x m - ε) (x m + ε)) ≤
          volume (Eset (x m) ∩ Set.Icc (x m - ε) (x m + ε)) :=
        measure_mono (hsub ε ⟨hε0, hε_lt⟩)
      have hfin : volume (Eset (x m) ∩ Set.Icc (x m - ε) (x m + ε)) ≠ ⊤ := by
        have h1 : volume (Eset (x m) ∩ Set.Icc (x m - ε) (x m + ε)) ≤
            volume (Set.Icc (x m - ε) (x m + ε)) := measure_mono Set.inter_subset_right
        rw [Real.volume_Icc] at h1
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
      exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hvol_le) (by linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_Eset_zero (x m))
      h_nn h_le
  -- Step 2: Fixed-radius continuous density averages
  let f : ℕ → ℝ → ℝ := fun n t =>
    (volume (K_union ∩ Set.Icc (t - 1 / ((n : ℝ) + 1)) (t + 1 / ((n : ℝ) + 1)))).toReal /
      (2 * (1 / ((n : ℝ) + 1)))
  have hf_cont : ∀ n : ℕ, Continuous (f n) := fun n =>
    (volume_inter_Icc_continuous K_union (by positivity)).div_const _
  have hrad_tendsto : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
  -- Step 3: Baire category sets
  let W : ℕ → Set ℝ := fun k => U k ∪ Set.Iio 0 ∪ Set.Ioi 1
  let H : ℕ → Set ℝ := fun N => {t : ℝ | ∃ n ≥ N, f n t < 1 / 2} ∪ Set.Iio 0 ∪ Set.Ioi 1
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k =>
    ((isOpen_U k).union isOpen_Iio).union isOpen_Ioi
  have hH_open : ∀ N : ℕ, IsOpen (H N) := by
    intro N
    have hset : {t : ℝ | ∃ n ≥ N, f n t < 1 / 2} = ⋃ n ≥ N, (f n) ⁻¹' Set.Iio (1 / 2) := by
      ext t; simp
    dsimp only [H]
    rw [hset]
    refine ((isOpen_iUnion fun n => isOpen_iUnion fun _ =>
      isOpen_Iio.preimage (hf_cont n)).union isOpen_Iio).union isOpen_Ioi
  have hW_dense : ∀ k : ℕ, Dense (W k) := by
    intro k
    refine dense_of_Iio_Ioi_dense_Ioo
      (fun t ht => Or.inl (Or.inr ht)) (fun t ht => Or.inr ht) ?_
    intro u v huv h0 h1
    obtain ⟨y, hyU, hyIoo⟩ := U_dense_Ioo k huv h0 h1
    exact ⟨y, Or.inl (Or.inl hyU), hyIoo⟩
  have hH_dense : ∀ N : ℕ, Dense (H N) := by
    intro N
    refine dense_of_Iio_Ioi_dense_Ioo
      (fun t ht => Or.inl (Or.inr ht)) (fun t ht => Or.inr ht) ?_
    intro u v huv h0 h1
    obtain ⟨m, hmIoo⟩ := x_dense_Ioo huv h0 h1
    have hf_lim : Tendsto (fun n : ℕ => f n (x m)) atTop (𝓝 0) :=
      (hK_zero m).comp hrad_tendsto
    have hev : ∀ᶠ n in atTop, f n (x m) < 1 / 2 :=
      hf_lim.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨n, hfn, hnN⟩ := (hev.and (eventually_ge_atTop N)).exists
    exact ⟨x m, Or.inl (Or.inl ⟨n, hnN, hfn⟩), hmIoo⟩
  let Gseq : ℕ → Set ℝ := fun k => if k % 2 = 0 then W (k / 2) else H (k / 2)
  have hG_open : ∀ k : ℕ, IsOpen (Gseq k) := by
    intro k; dsimp only [Gseq]; split_ifs
    · exact hW_open (k / 2)
    · exact hH_open (k / 2)
  have hG_dense : ∀ k : ℕ, Dense (Gseq k) := by
    intro k; dsimp only [Gseq]; split_ifs
    · exact hW_dense (k / 2)
    · exact hH_dense (k / 2)
  have h_dense_inter : Dense (⋂ k : ℕ, Gseq k) :=
    dense_iInter_of_isOpen_nat hG_open hG_dense
  obtain ⟨a, ha_Ioo, ha_inter⟩ :=
    h_dense_inter.inter_open_nonempty (Set.Ioo 0 1) isOpen_Ioo ⟨1 / 2, by norm_num⟩
  have ha_A : a ∈ A := by
    refine Set.mem_iInter.mpr fun k => ?_
    have haG : a ∈ Gseq (2 * k) := Set.mem_iInter.mp ha_inter (2 * k)
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [Gseq, hmod, ↓reduceIte, hdiv] at haG
    rcases haG with (haU | ha_lt) | ha_gt
    · exact haU
    · exact absurd ha_lt (not_lt_of_ge ha_Ioo.1.le)
    · exact absurd ha_gt (not_lt_of_ge ha_Ioo.2.le)
  have ha_H : ∀ N : ℕ, ∃ n ≥ N, f n a < 1 / 2 := by
    intro N
    have haG : a ∈ Gseq (2 * N + 1) := Set.mem_iInter.mp ha_inter (2 * N + 1)
    have hmod : (2 * N + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * N + 1) / 2 = N := by omega
    simp only [Gseq, hmod, ↓reduceIte, hdiv] at haG
    rcases haG with (ha_ex | ha_lt) | ha_gt
    · exact ha_ex
    · exact absurd ha_lt (not_lt_of_ge ha_Ioo.1.le)
    · exact absurd ha_gt (not_lt_of_ge ha_Ioo.2.le)
  have ha_tendsto : Tendsto (fun n : ℕ => f n a) atTop (𝓝 1) :=
    (hK_nhd.2.2 a ha_A).comp hrad_tendsto
  have hev_gt : ∀ᶠ n in atTop, (1 / 2 : ℝ) < f n a :=
    ha_tendsto.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_gt
  obtain ⟨n, hnN, hfn_lt⟩ := ha_H N
  linarith [hN n hnN]
