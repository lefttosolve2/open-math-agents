import OMAStatements.S_mo_386445

/-!
# Proof of MathOverflow 386445: Inequality for the Lupas q-transform functions

For `0 < q < 1`, `m ≥ 2`, `k ≥ 1`, and `x ≥ 0`, we prove `l (m * k) x q ≤ l k x (q ^ m)`.

The proof establishes Euler's q-exponential identity `φ p x = ∑' j, p ^ (j * (j - 1) / 2) / (p; p)_j * x ^ j`
via the finite q-binomial theorem and monotone convergence, expresses `(l r x p)⁻¹` as a nonnegative
series, drops the initial `(m - 1) * k` terms of `(l (m * k) x q)⁻¹`, and compares the shifted
terms pointwise against `(l k x (q ^ m))⁻¹` in the two ranges `j ≥ k` and `j < k`.
-/

namespace OMA.Mo386445

open Finset Filter Topology

private def qPoch (p : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, (1 - p ^ i)

private lemma qPoch_zero (p : ℝ) : qPoch p 0 = 1 := by
  simp [qPoch]

private lemma qPoch_succ (p : ℝ) (n : ℕ) :
    qPoch p (n + 1) = qPoch p n * (1 - p ^ (n + 1)) := by
  unfold qPoch
  have h1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [h1, Finset.prod_insert h2, mul_comm]

private lemma qPoch_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) : 0 < qPoch p n := by
  induction n with
  | zero => rw [qPoch_zero]; exact zero_lt_one
  | succ n ih =>
    rw [qPoch_succ]
    apply mul_pos ih
    have : p ^ (n + 1) < 1 := pow_lt_one₀ hp0.le hp1 (Nat.succ_ne_zero n)
    linarith

private lemma qPoch_add (p : ℝ) (r d : ℕ) :
    qPoch p (r + d) = qPoch p r * ∏ i ∈ Finset.Icc 1 d, (1 - p ^ (r + i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, qPoch_succ, ih, mul_assoc]
    congr 1
    have h1 : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : d + 1 ∉ Finset.Icc 1 d := by simp
    rw [h1, Finset.prod_insert h2, mul_comm, add_assoc]

private lemma qPoch_sub_prod (p : ℝ) {r d : ℕ} (hd : d ≤ r) :
    qPoch p r = qPoch p (r - d) * ∏ i ∈ Finset.range d, (1 - p ^ (r - i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : d ≤ r := Nat.le_of_succ_le hd
    rw [ih hd']
    have hsub : r - d = (r - (d + 1)) + 1 := by omega
    rw [hsub, qPoch_succ, mul_assoc, Finset.prod_range_succ]
    have h1 : r - (d + 1) + 1 = r - d := by omega
    rw [h1, mul_comm (1 - p ^ (r - d))]

private noncomputable def eulerCoeff (p : ℝ) (j : ℕ) : ℝ :=
  p ^ (j * (j - 1) / 2) / qPoch p j

private noncomputable def finCoeff (p : ℝ) (N j : ℕ) : ℝ :=
  qPoch p N / (qPoch p j * qPoch p (N - j)) * p ^ (j * (j - 1) / 2)

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  have h1 : 2 * ((j + 1) * j / 2) = (j + 1) * j := by
    simpa [Nat.add_sub_cancel] using two_mul_tri (j + 1)
  rw [h1, mul_add, two_mul_tri]
  rcases j with _ | j
  · simp
  · rw [Nat.add_sub_cancel]; ring

private lemma finCoeff_zero (p : ℝ) {N : ℕ} (hp0 : 0 < p) (hp1 : p < 1) :
    finCoeff p N 0 = 1 := by
  unfold finCoeff
  have hpos := (qPoch_pos hp0 hp1 N).ne'
  simp [qPoch_zero, hpos]

private lemma finCoeff_self (p : ℝ) {N : ℕ} (hp0 : 0 < p) (hp1 : p < 1) :
    finCoeff p N N = p ^ (N * (N - 1) / 2) := by
  unfold finCoeff
  have hpos := (qPoch_pos hp0 hp1 N).ne'
  simp [qPoch_zero, hpos]

private lemma finCoeff_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N j : ℕ}
    (hj : j < N) :
    finCoeff p (N + 1) (j + 1) = finCoeff p N (j + 1) + p ^ N * finCoeff p N j := by
  unfold finCoeff
  have hsub1 : N + 1 - (j + 1) = N - j := by omega
  have hsub2 : N - j = (N - (j + 1)) + 1 := by omega
  rw [hsub1, qPoch_succ p N]
  have hpos_j := (qPoch_pos hp0 hp1 j).ne'
  have hpos_j1 := (qPoch_pos hp0 hp1 (j + 1)).ne'
  have hpos_Nj := (qPoch_pos hp0 hp1 (N - j)).ne'
  have hpos_Nj1 := (qPoch_pos hp0 hp1 (N - (j + 1))).ne'
  have hqNj : qPoch p (N - j) = qPoch p (N - (j + 1)) * (1 - p ^ (N - j)) := by
    conv_lhs => rw [hsub2]
    rw [qPoch_succ, ← hsub2]
  have hqj1 : qPoch p (j + 1) = qPoch p j * (1 - p ^ (j + 1)) := qPoch_succ p j
  have htri : (j + 1) * (j + 1 - 1) / 2 = j * (j - 1) / 2 + j := by
    simpa using tri_succ j
  have hpow : p ^ N * p ^ (j * (j - 1) / 2) =
      p ^ (N - j) * p ^ ((j + 1) * (j + 1 - 1) / 2) := by
    rw [htri, ← pow_add, ← pow_add]
    congr 1; omega
  have hpow2 : p ^ (N - j) * p ^ (j + 1) = p ^ (N + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [mul_left_comm (p ^ N), hpow]
  rw [hqNj] at hpos_Nj ⊢
  rw [hqj1] at hpos_j1 ⊢
  have hne1 : (1 - p ^ (N - j)) ≠ 0 := by
    have : p ^ (N - j) < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
    linarith
  have hne2 : (1 - p ^ (j + 1)) ≠ 0 := by
    have : p ^ (j + 1) < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
    linarith
  field_simp [hpos_j, hpos_Nj1, hne1, hne2]
  rw [← hpow2]
  ring

private lemma finite_qbinom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + p ^ j * x) =
      ∑ j ∈ Finset.range (N + 1), finCoeff p N j * x ^ j := by
  induction N with
  | zero =>
    simp [finCoeff_zero p hp0 hp1]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul]
    rw [Finset.sum_range_succ' (fun j => finCoeff p N j * x ^ j)]
    rw [Finset.sum_range_succ (fun j => finCoeff p N j * x ^ j * (p ^ N * x))]
    rw [Finset.sum_range_succ' (fun j => finCoeff p (N + 1) j * x ^ j)]
    rw [Finset.sum_range_succ (fun j => finCoeff p (N + 1) (j + 1) * x ^ (j + 1))]
    rw [finCoeff_zero p hp0 hp1, finCoeff_zero p hp0 hp1]
    rw [finCoeff_self p hp0 hp1, finCoeff_self p hp0 hp1]
    have htop : p ^ (N * (N - 1) / 2) * x ^ N * (p ^ N * x) =
        p ^ ((N + 1) * (N + 1 - 1) / 2) * x ^ (N + 1) := by
      have htri : (N + 1) * (N + 1 - 1) / 2 = N * (N - 1) / 2 + N := by
        simpa using tri_succ N
      rw [htri, pow_add, pow_succ]
      ring
    have hmid :
        (∑ j ∈ Finset.range N, finCoeff p N (j + 1) * x ^ (j + 1)) +
          ∑ j ∈ Finset.range N, finCoeff p N j * x ^ j * (p ^ N * x) =
        ∑ j ∈ Finset.range N, finCoeff p (N + 1) (j + 1) * x ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [finCoeff_succ hp0 hp1 (Finset.mem_range.mp hj), pow_succ]
      ring
    linarith

private lemma finCoeff_le_eulerCoeff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N j : ℕ}
    (hj : j ≤ N) :
    finCoeff p N j ≤ eulerCoeff p j := by
  unfold finCoeff eulerCoeff
  rw [qPoch_sub_prod p hj]
  have hpos_j := qPoch_pos hp0 hp1 j
  have hpos_Nj := qPoch_pos hp0 hp1 (N - j)
  have hprod_le : ∏ i ∈ Finset.range j, (1 - p ^ (N - i)) ≤ 1 := by
    refine Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_)
    · have : p ^ (N - i) ≤ 1 := pow_le_one₀ hp0.le hp1.le
      linarith
    · have : 0 ≤ p ^ (N - i) := pow_nonneg hp0.le _
      linarith
  have hrew :
      qPoch p (N - j) * (∏ i ∈ Finset.range j, (1 - p ^ (N - i))) /
        (qPoch p j * qPoch p (N - j)) * p ^ (j * (j - 1) / 2) =
      (∏ i ∈ Finset.range j, (1 - p ^ (N - i))) * (p ^ (j * (j - 1) / 2) / qPoch p j) := by
    field_simp [hpos_j.ne', hpos_Nj.ne']
  rw [hrew]
  have ha_nn : 0 ≤ p ^ (j * (j - 1) / 2) / qPoch p j :=
    div_nonneg (pow_nonneg hp0.le _) hpos_j.le
  calc (∏ i ∈ Finset.range j, (1 - p ^ (N - i))) * (p ^ (j * (j - 1) / 2) / qPoch p j)
      ≤ 1 * (p ^ (j * (j - 1) / 2) / qPoch p j) := mul_le_mul_of_nonneg_right hprod_le ha_nn
    _ = p ^ (j * (j - 1) / 2) / qPoch p j := one_mul _

private lemma tendsto_finCoeff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    Tendsto (fun N => finCoeff p N j) atTop (nhds (eulerCoeff p j)) := by
  have hprod : Tendsto (fun N => ∏ i ∈ Finset.range j, (1 - p ^ (N - i))) atTop (nhds 1) := by
    have h1 : (1 : ℝ) = ∏ _i ∈ Finset.range j, (1 : ℝ) := by simp
    rw [h1]
    refine tendsto_finsetProd _ fun i _ => ?_
    have hp_lim : Tendsto (fun N => p ^ (N - i)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).comp
        (tendsto_sub_atTop_nat i)
    simpa using tendsto_const_nhds.sub hp_lim
  have hev : ∀ᶠ N in atTop,
      finCoeff p N j =
        (∏ i ∈ Finset.range j, (1 - p ^ (N - i))) * eulerCoeff p j := by
    filter_upwards [eventually_ge_atTop j] with N hN
    unfold finCoeff eulerCoeff
    rw [qPoch_sub_prod p hN]
    have hpos_j := (qPoch_pos hp0 hp1 j).ne'
    have hpos_Nj := (qPoch_pos hp0 hp1 (N - j)).ne'
    field_simp [hpos_j, hpos_Nj]
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  simpa using hprod.mul_const (eulerCoeff p j)

private lemma summable_eulerCoeff_mul_pow {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    Summable (fun j : ℕ => eulerCoeff p j * x ^ j) := by
  have hlim : Tendsto (fun j : ℕ => p ^ j * x / (1 - p)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1).mul_const x).div_const (1 - p)
  obtain ⟨N, hN⟩ := (tendsto_order.mp hlim).2 (1 / 2) (by norm_num) |>.exists_forall_of_atTop
  rw [← summable_nat_add_iff N]
  have hstep : ∀ k : ℕ,
      eulerCoeff p (k + N) * x ^ (k + N) ≤
        (eulerCoeff p N * x ^ N) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrec : eulerCoeff p (k + 1 + N) * x ^ (k + 1 + N) =
          (eulerCoeff p (k + N) * x ^ (k + N)) * (p ^ (k + N) * x / (1 - p ^ (k + N + 1))) := by
        unfold eulerCoeff
        have hidx : k + 1 + N = (k + N) + 1 := by omega
        rw [hidx, qPoch_succ, pow_succ x (k + N)]
        have htri : (k + N + 1) * (k + N + 1 - 1) / 2 = (k + N) * (k + N - 1) / 2 + (k + N) := by
          simpa using tri_succ (k + N)
        rw [htri, pow_add]
        have hpos1 := (qPoch_pos hp0 hp1 (k + N)).ne'
        have hpos2 : (1 - p ^ (k + N + 1)) ≠ 0 := by
          have : p ^ (k + N + 1) < 1 := pow_lt_one₀ hp0.le hp1 (Nat.succ_ne_zero _)
          linarith
        field_simp [hpos1, hpos2]
      rw [hrec]
      have hratio : p ^ (k + N) * x / (1 - p ^ (k + N + 1)) ≤ 1 / 2 := by
        have h1 : 1 - p ≤ 1 - p ^ (k + N + 1) := by
          have : p ^ (k + N + 1) ≤ p ^ 1 := pow_le_pow_of_le_one hp0.le hp1.le (by omega)
          simpa using sub_le_sub_left this 1
        have h2 : 0 < 1 - p := sub_pos.mpr hp1
        have h3 : p ^ (k + N) * x / (1 - p ^ (k + N + 1)) ≤ p ^ (k + N) * x / (1 - p) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hp0.le _) hx) h2 h1
        exact h3.trans (hN (k + N) (by omega)).le
      have hnn : 0 ≤ eulerCoeff p (k + N) * x ^ (k + N) :=
        mul_nonneg (div_nonneg (pow_nonneg hp0.le _) (qPoch_pos hp0 hp1 _).le) (pow_nonneg hx _)
      calc (eulerCoeff p (k + N) * x ^ (k + N)) * (p ^ (k + N) * x / (1 - p ^ (k + N + 1)))
          ≤ (eulerCoeff p (k + N) * x ^ (k + N)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hratio hnn
        _ ≤ (eulerCoeff p N * x ^ N * (1 / 2) ^ k) * (1 / 2) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = eulerCoeff p N * x ^ N * (1 / 2) ^ (k + 1) := by rw [pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun k => ?_) hstep ?_
  · exact mul_nonneg (div_nonneg (pow_nonneg hp0.le _) (qPoch_pos hp0 hp1 _).le) (pow_nonneg hx _)
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma hasProd_of_tendsto_range {f : ℕ → ℝ} (hf : ∀ j, 1 ≤ f j) {L : ℝ}
    (hL : Tendsto (fun N => ∏ j ∈ Finset.range N, f j) atTop (nhds L)) :
    HasProd f L := by
  have hmono : Monotone (fun N => ∏ j ∈ Finset.range N, f j) := by
    refine monotone_nat_of_le_succ fun N => ?_
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ j ∈ Finset.range N, f j :=
      Finset.prod_nonneg fun j _ => (zero_le_one.trans (hf j))
    exact le_mul_of_one_le_right hnn (hf N)
  have hleL : ∀ N, ∏ j ∈ Finset.range N, f j ≤ L := fun N =>
    ge_of_tendsto hL (eventually_ge_atTop N |>.mono fun M hM => hmono hM)
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL) ε hε
  refine ⟨Finset.range N, fun s hs => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, s ⊆ Finset.range M := by
    refine ⟨s.sup id + 1, fun a ha => Finset.mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
  have hsub_le : ∀ {a b : Finset ℕ}, a ⊆ b → ∏ j ∈ a, f j ≤ ∏ j ∈ b, f j := fun hab => by
    rw [← Finset.prod_sdiff hab]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => zero_le_one.trans (hf j))
      (Finset.one_le_prod fun j _ => hf j)
  have hlow : ∏ j ∈ Finset.range N, f j ≤ ∏ j ∈ s, f j := hsub_le hs
  have hhigh : ∏ j ∈ s, f j ≤ ∏ j ∈ Finset.range M, f j := hsub_le hM
  have hdistN : dist (∏ j ∈ Finset.range N, f j) L < ε := hN N le_rfl
  rw [Real.dist_eq] at hdistN ⊢
  have h1 : ∏ j ∈ s, f j ≤ L := hhigh.trans (hleL M)
  have h2 : ∏ j ∈ Finset.range N, f j ≤ L := hleL N
  rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hdistN
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

private lemma phi_eq_tsum {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    OMA.S_mo_386445.φ p x = ∑' j : ℕ, eulerCoeff p j * x ^ j := by
  have hsumm := summable_eulerCoeff_mul_pow hp0 hp1 hx
  set S := ∑' j : ℕ, eulerCoeff p j * x ^ j
  set P : ℕ → ℝ := fun N => ∏ j ∈ Finset.range N, (1 + p ^ j * x)
  have hf1 : ∀ j : ℕ, 1 ≤ 1 + p ^ j * x := fun j =>
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg hp0.le _) hx)
  have hP_mono : Monotone P := by
    refine monotone_nat_of_le_succ fun N => ?_
    change ∏ j ∈ Finset.range N, (1 + p ^ j * x) ≤ ∏ j ∈ Finset.range (N + 1), (1 + p ^ j * x)
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ j ∈ Finset.range N, (1 + p ^ j * x) :=
      Finset.prod_nonneg fun j _ => zero_le_one.trans (hf1 j)
    exact le_mul_of_one_le_right hnn (hf1 N)
  have hP_le : ∀ N, P N ≤ S := by
    intro N
    change ∏ j ∈ Finset.range N, (1 + p ^ j * x) ≤ S
    rw [finite_qbinom hp0 hp1 x N]
    calc ∑ j ∈ Finset.range (N + 1), finCoeff p N j * x ^ j
        ≤ ∑ j ∈ Finset.range (N + 1), eulerCoeff p j * x ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_right
            (finCoeff_le_eulerCoeff hp0 hp1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (pow_nonneg hx _)
      _ ≤ S := hsumm.sum_le_tsum _ (fun j _ =>
          mul_nonneg (div_nonneg (pow_nonneg hp0.le _) (qPoch_pos hp0 hp1 _).le) (pow_nonneg hx _))
  have hbdd : BddAbove (Set.range P) := ⟨S, by rintro _ ⟨N, rfl⟩; exact hP_le N⟩
  have hP_lim : Tendsto P atTop (nhds (⨆ N, P N)) := tendsto_atTop_ciSup hP_mono hbdd
  have hphi : OMA.S_mo_386445.φ p x = ⨆ N, P N := (hasProd_of_tendsto_range hf1 hP_lim).tprod_eq
  rw [hphi]
  apply le_antisymm
  · exact le_of_tendsto hP_lim (Eventually.of_forall hP_le)
  · have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range M, eulerCoeff p j * x ^ j ≤ ⨆ N, P N := by
      intro M
      have hlimM : Tendsto (fun N => ∑ j ∈ Finset.range M, finCoeff p N j * x ^ j)
          atTop (nhds (∑ j ∈ Finset.range M, eulerCoeff p j * x ^ j)) :=
        tendsto_finsetSum _ fun j _ => (tendsto_finCoeff hp0 hp1 j).mul_const _
      refine le_of_tendsto hlimM ?_
      filter_upwards [eventually_ge_atTop M] with N hN
      have hsub : Finset.range M ⊆ Finset.range (N + 1) :=
        Finset.range_mono (by omega)
      have h1 : ∑ j ∈ Finset.range M, finCoeff p N j * x ^ j ≤ P N := by
        change ∑ j ∈ Finset.range M, finCoeff p N j * x ^ j ≤
          ∏ j ∈ Finset.range N, (1 + p ^ j * x)
        rw [finite_qbinom hp0 hp1 x N]
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_
        unfold finCoeff
        exact mul_nonneg (mul_nonneg
          (div_nonneg (qPoch_pos hp0 hp1 _).le
            (mul_nonneg (qPoch_pos hp0 hp1 _).le (qPoch_pos hp0 hp1 _).le))
          (pow_nonneg hp0.le _)) (pow_nonneg hx _)
      exact h1.trans (le_ciSup hbdd N)
    exact le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

private lemma phi_pos {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    0 < OMA.S_mo_386445.φ p x := by
  rw [phi_eq_tsum hp0 hp1 hx]
  have hsumm := summable_eulerCoeff_mul_pow hp0 hp1 hx
  have h0 : (1 : ℝ) ≤ ∑' j : ℕ, eulerCoeff p j * x ^ j := by
    have hge := hsumm.le_tsum 0 (fun j _ =>
      mul_nonneg (div_nonneg (pow_nonneg hp0.le _) (qPoch_pos hp0 hp1 _).le) (pow_nonneg hx _))
    simpa [eulerCoeff, qPoch_zero] using hge
  linarith

private lemma tri_add_eq (r d : ℕ) :
    (r + d) * (r + d - 1) / 2 = r * (r - 1) / 2 + r * d + d * (d - 1) / 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  rw [two_mul_tri, mul_add, mul_add, two_mul_tri, two_mul_tri]
  rcases r with _ | r <;> rcases d with _ | d
  · simp
  · simp
  · simp
  · have hsub : r + 1 + (d + 1) - 1 = r + d + 1 := by omega
    rw [hsub, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring

private lemma tri_sub_eq {r d : ℕ} (hd : d ≤ r) :
    (r - d) * (r - d - 1) / 2 + r * d = r * (r - 1) / 2 + d * (d + 1) / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  have hd2 : 2 * (d * (d + 1) / 2) = d * (d + 1) := by
    simpa [mul_comm, Nat.add_sub_cancel] using two_mul_tri (d + 1)
  rw [mul_add, mul_add, two_mul_tri, two_mul_tri, hd2]
  rcases d with _ | d <;> rcases j with _ | j
  · simp
  · simp
  · simp; ring
  · have hsub : d + 1 + (j + 1) - 1 = d + j + 1 := by omega
    rw [hsub, Nat.add_sub_cancel]
    ring

private noncomputable def invTerm (p : ℝ) (r : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (qPoch p r / (p ^ (r * (r - 1) / 2) * x ^ r)) * (eulerCoeff p j * x ^ j)

private lemma invTerm_le_of_ge {q x : ℝ} {m k j : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hx : 0 < x) (hjk : k ≤ j) :
    invTerm (q ^ m) k x j ≤ invTerm q (m * k) x (j + (m - 1) * k) := by
  have hqm0 : 0 < q ^ m := pow_pos hq0 m
  have hqm1 : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hmk : (m - 1) * k + k = m * k := by
    calc (m - 1) * k + k = (m - 1 + 1) * k := by ring
      _ = m * k := by rw [Nat.sub_add_cancel (by omega)]
  unfold invTerm eulerCoeff
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hidx : k + d + (m - 1) * k = m * k + d := by omega
  rw [hidx, qPoch_add (q ^ m) k d, qPoch_add q (m * k) d, tri_add_eq k d, tri_add_eq (m * k) d]
  have hpos1 := (qPoch_pos hqm0 hqm1 k).ne'
  have hpos2 := (qPoch_pos hq0 hq1 (m * k)).ne'
  have hL :
      qPoch (q ^ m) k / ((q ^ m) ^ (k * (k - 1) / 2) * x ^ k) *
        ((q ^ m) ^ (k * (k - 1) / 2 + k * d + d * (d - 1) / 2) /
          (qPoch (q ^ m) k * ∏ i ∈ Finset.Icc 1 d, (1 - (q ^ m) ^ (k + i))) * x ^ (k + d)) =
      (q ^ (m * k * d) * x ^ d) *
        (q ^ (m * (d * (d - 1) / 2)) / ∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * (k + i)))) := by
    have hprod : ∏ i ∈ Finset.Icc 1 d, (1 - (q ^ m) ^ (k + i)) =
        ∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * (k + i))) := by
      refine Finset.prod_congr rfl fun i _ => ?_; rw [← pow_mul]
    rw [hprod, pow_add, pow_add, ← pow_mul, ← pow_mul, ← pow_mul, pow_add x k d]
    have hqne1 := (pow_pos hq0 (m * (k * (k - 1) / 2))).ne'
    have hxne := (pow_pos hx k).ne'
    have hprne : (∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * (k + i)))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have h1 : 1 ≤ m * (k + i) := by have := (Finset.mem_Icc.mp hi).1; nlinarith
      have : q ^ (m * (k + i)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      linarith
    field_simp [hpos1, hqne1, hxne, hprne]
    ring
  have hR :
      qPoch q (m * k) / (q ^ (m * k * (m * k - 1) / 2) * x ^ (m * k)) *
        (q ^ (m * k * (m * k - 1) / 2 + m * k * d + d * (d - 1) / 2) /
          (qPoch q (m * k) * ∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * k + i))) * x ^ (m * k + d)) =
      (q ^ (m * k * d) * x ^ d) *
        (q ^ (d * (d - 1) / 2) / ∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * k + i))) := by
    rw [pow_add, pow_add, pow_add x (m * k) d]
    have hqne1 := (pow_pos hq0 (m * k * (m * k - 1) / 2)).ne'
    have hxne := (pow_pos hx (m * k)).ne'
    have hprne : (∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * k + i))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      have := (Finset.mem_Icc.mp hi).1
      have : q ^ (m * k + i) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      linarith
    field_simp [hpos2, hqne1, hxne, hprne]
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hx.le _))
  have hnum : q ^ (m * (d * (d - 1) / 2)) ≤ q ^ (d * (d - 1) / 2) :=
    pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_left _ (by omega))
  have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * k + i)) := by
    refine Finset.prod_pos fun i hi => ?_
    have := (Finset.mem_Icc.mp hi).1
    have : q ^ (m * k + i) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    linarith
  have hden_le : ∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * k + i)) ≤
      ∏ i ∈ Finset.Icc 1 d, (1 - q ^ (m * (k + i))) := by
    refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
    · have := (Finset.mem_Icc.mp hi).1
      have : q ^ (m * k + i) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      linarith
    · have hi1 := (Finset.mem_Icc.mp hi).1
      have hexp : m * k + i ≤ m * (k + i) := by nlinarith
      have := pow_le_pow_of_le_one hq0.le hq1.le hexp
      linarith
  exact div_le_div₀ (pow_nonneg hq0.le _) hnum hden_pos hden_le

private lemma invTerm_le_of_lt {q x : ℝ} {m k j : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hx : 0 < x) (hjk : j < k) :
    invTerm (q ^ m) k x j ≤ invTerm q (m * k) x (j + (m - 1) * k) := by
  have hqm0 : 0 < q ^ m := pow_pos hq0 m
  have hqm1 : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hmk : (m - 1) * k + k = m * k := by
    calc (m - 1) * k + k = (m - 1 + 1) * k := by ring
      _ = m * k := by rw [Nat.sub_add_cancel (by omega)]
  unfold invTerm eulerCoeff
  set d := k - j
  have hd_le : d ≤ k := Nat.sub_le k j
  have hd_le_mk : d ≤ m * k := hd_le.trans (Nat.le_mul_of_pos_left k (by omega))
  have hj_eq : j = k - d := by omega
  have hj_shift : j + (m - 1) * k = m * k - d := by omega
  rw [hj_shift, hj_eq]
  have hpos1 := (qPoch_pos hqm0 hqm1 (k - d)).ne'
  have hpos2 := (qPoch_pos hq0 hq1 (m * k - d)).ne'
  have ht1 := tri_sub_eq hd_le
  have ht2 := tri_sub_eq hd_le_mk
  have hL :
      qPoch (q ^ m) k / ((q ^ m) ^ (k * (k - 1) / 2) * x ^ k) *
        ((q ^ m) ^ ((k - d) * (k - d - 1) / 2) / qPoch (q ^ m) (k - d) * x ^ (k - d)) =
      (q ^ (m * k * d) * x ^ d)⁻¹ *
        ((∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i)))) * q ^ (m * (d * (d + 1) / 2))) := by
    rw [qPoch_sub_prod (q ^ m) hd_le]
    have hprod : ∏ i ∈ Finset.range d, (1 - (q ^ m) ^ (k - i)) =
        ∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i))) := by
      refine Finset.prod_congr rfl fun i _ => ?_; rw [← pow_mul]
    rw [hprod]
    have hpow_q : (q ^ m) ^ ((k - d) * (k - d - 1) / 2) * q ^ (m * k * d) =
        (q ^ m) ^ (k * (k - 1) / 2) * q ^ (m * (d * (d + 1) / 2)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc m * ((k - d) * (k - d - 1) / 2) + m * k * d
          = m * ((k - d) * (k - d - 1) / 2 + k * d) := by ring
        _ = m * (k * (k - 1) / 2 + d * (d + 1) / 2) := by rw [ht1]
        _ = m * (k * (k - 1) / 2) + m * (d * (d + 1) / 2) := by ring
    have hpow_x : x ^ (k - d) * x ^ d = x ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hd_le]
    have hqne1 := (pow_pos hqm0 (k * (k - 1) / 2)).ne'
    have hqne2 := (pow_pos hq0 (m * k * d)).ne'
    have hxne1 := (pow_pos hx k).ne'
    have hxne2 := (pow_pos hx d).ne'
    field_simp [hpos1, hqne1, hqne2, hxne1, hxne2]
    calc (∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i)))) *
            (q ^ m) ^ ((k - d) * (k - d - 1) / 2) * x ^ (k - d) * q ^ (m * k * d) * x ^ d
        = (∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i)))) *
            ((q ^ m) ^ ((k - d) * (k - d - 1) / 2) * q ^ (m * k * d)) *
            (x ^ (k - d) * x ^ d) := by ring
      _ = (∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i)))) *
            ((q ^ m) ^ (k * (k - 1) / 2) * q ^ (m * (d * (d + 1) / 2))) * x ^ k := by
            rw [hpow_q, hpow_x]
      _ = (∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i)))) *
            (q ^ m) ^ (k * (k - 1) / 2) * x ^ k * q ^ (m * (d * (d + 1) / 2)) := by ring
  have hR :
      qPoch q (m * k) / (q ^ (m * k * (m * k - 1) / 2) * x ^ (m * k)) *
        (q ^ ((m * k - d) * (m * k - d - 1) / 2) / qPoch q (m * k - d) * x ^ (m * k - d)) =
      (q ^ (m * k * d) * x ^ d)⁻¹ *
        ((∏ i ∈ Finset.range d, (1 - q ^ (m * k - i))) * q ^ (d * (d + 1) / 2)) := by
    rw [qPoch_sub_prod q hd_le_mk]
    have hpow_q : q ^ ((m * k - d) * (m * k - d - 1) / 2) * q ^ (m * k * d) =
        q ^ (m * k * (m * k - 1) / 2) * q ^ (d * (d + 1) / 2) := by
      rw [← pow_add, ← pow_add, ht2]
    have hpow_x : x ^ (m * k - d) * x ^ d = x ^ (m * k) := by
      rw [← pow_add, Nat.sub_add_cancel hd_le_mk]
    have hqne1 := (pow_pos hq0 (m * k * (m * k - 1) / 2)).ne'
    have hqne2 := (pow_pos hq0 (m * k * d)).ne'
    have hxne1 := (pow_pos hx (m * k)).ne'
    have hxne2 := (pow_pos hx d).ne'
    field_simp [hpos2, hqne1, hqne2, hxne1, hxne2]
    calc (∏ i ∈ Finset.range d, (1 - q ^ (m * k - i))) *
            q ^ ((m * k - d) * (m * k - d - 1) / 2) * x ^ (m * k - d) * q ^ (m * k * d) * x ^ d
        = (∏ i ∈ Finset.range d, (1 - q ^ (m * k - i))) *
            (q ^ ((m * k - d) * (m * k - d - 1) / 2) * q ^ (m * k * d)) *
            (x ^ (m * k - d) * x ^ d) := by ring
      _ = (∏ i ∈ Finset.range d, (1 - q ^ (m * k - i))) *
            (q ^ (m * k * (m * k - 1) / 2) * q ^ (d * (d + 1) / 2)) * x ^ (m * k) := by
            rw [hpow_q, hpow_x]
      _ = (∏ i ∈ Finset.range d, (1 - q ^ (m * k - i))) *
            q ^ (m * k * (m * k - 1) / 2) * x ^ (m * k) * q ^ (d * (d + 1) / 2) := by ring
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hx.le _)))
  have hprod_le : ∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i))) ≤
      ∏ i ∈ Finset.range d, (1 - q ^ (m * k - i)) := by
    refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
    · have hi' : i < d := Finset.mem_range.mp hi
      have hki : 1 ≤ k - i := by omega
      have hmki : 1 ≤ m * (k - i) := by nlinarith
      have : q ^ (m * (k - i)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      linarith
    · have hi' : i < d := Finset.mem_range.mp hi
      have hexp : m * (k - i) ≤ m * k - i := by
        have : m * i ≥ i := Nat.le_mul_of_pos_left i (by omega)
        have : m * (k - i) = m * k - m * i := Nat.mul_sub_left_distrib m k i
        omega
      have := pow_le_pow_of_le_one hq0.le hq1.le hexp
      linarith
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range d, (1 - q ^ (m * (k - i))) := by
    refine Finset.prod_nonneg fun i _ => ?_
    have : q ^ (m * (k - i)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    linarith
  have hpow_le : q ^ (m * (d * (d + 1) / 2)) ≤ q ^ (d * (d + 1) / 2) :=
    pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_mul_of_pos_left _ (by omega))
  exact mul_le_mul hprod_le hpow_le (pow_nonneg hq0.le _) (hprod_nn.trans hprod_le)

private lemma invTerm_le {q x : ℝ} {m k : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hx : 0 < x) (j : ℕ) :
    invTerm (q ^ m) k x j ≤ invTerm q (m * k) x (j + (m - 1) * k) := by
  by_cases hjk : k ≤ j
  · exact invTerm_le_of_ge hq0 hq1 hm hk hx hjk
  · push Not at hjk
    exact invTerm_le_of_lt hq0 hq1 hm hk hx hjk

private lemma l_inv_eq_tsum {p x : ℝ} {r : ℕ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) :
    (OMA.S_mo_386445.l r x p)⁻¹ = ∑' j : ℕ, invTerm p r x j := by
  unfold OMA.S_mo_386445.l invTerm
  rw [tsum_mul_left, ← phi_eq_tsum hp0 hp1 hx.le]
  change (p ^ (r * (r - 1) / 2) * x ^ r / (qPoch p r * OMA.S_mo_386445.φ p x))⁻¹ =
    qPoch p r / (p ^ (r * (r - 1) / 2) * x ^ r) * OMA.S_mo_386445.φ p x
  rw [inv_div]
  ring

end OMA.Mo386445

theorem OMA.solution : type_of% @OMA.S_mo_386445.main := by
  intro q m k x hq0 hq1 hm hk hx
  rcases hx.eq_or_lt with rfl | hxpos
  · unfold OMA.S_mo_386445.l
    have h1 : m * k ≠ 0 := by nlinarith
    have h2 : k ≠ 0 := by omega
    simp [zero_pow h1, zero_pow h2]
  · have hqm0 : 0 < q ^ m := pow_pos hq0 m
    have hqm1 : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have hl1_pos : 0 < OMA.S_mo_386445.l (m * k) x q := by
      unfold OMA.S_mo_386445.l
      exact div_pos (mul_pos (pow_pos hq0 _) (pow_pos hxpos _))
        (mul_pos (OMA.Mo386445.qPoch_pos hq0 hq1 _) (OMA.Mo386445.phi_pos hq0 hq1 hxpos.le))
    have hl2_pos : 0 < OMA.S_mo_386445.l k x (q ^ m) := by
      unfold OMA.S_mo_386445.l
      exact div_pos (mul_pos (pow_pos hqm0 _) (pow_pos hxpos _))
        (mul_pos (OMA.Mo386445.qPoch_pos hqm0 hqm1 _) (OMA.Mo386445.phi_pos hqm0 hqm1 hxpos.le))
    have hinv : (OMA.S_mo_386445.l k x (q ^ m))⁻¹ ≤ (OMA.S_mo_386445.l (m * k) x q)⁻¹ := by
      rw [OMA.Mo386445.l_inv_eq_tsum hqm0 hqm1 hxpos, OMA.Mo386445.l_inv_eq_tsum hq0 hq1 hxpos]
      have hsumm1 : Summable (OMA.Mo386445.invTerm (q ^ m) k x) :=
        (OMA.Mo386445.summable_eulerCoeff_mul_pow hqm0 hqm1 hxpos.le).mul_left _
      have hsumm2 : Summable (OMA.Mo386445.invTerm q (m * k) x) :=
        (OMA.Mo386445.summable_eulerCoeff_mul_pow hq0 hq1 hxpos.le).mul_left _
      have hsumm2_shift :
          Summable (fun j => OMA.Mo386445.invTerm q (m * k) x (j + (m - 1) * k)) :=
        (summable_nat_add_iff ((m - 1) * k)).mpr hsumm2
      calc ∑' j : ℕ, OMA.Mo386445.invTerm (q ^ m) k x j
          ≤ ∑' j : ℕ, OMA.Mo386445.invTerm q (m * k) x (j + (m - 1) * k) :=
            hsumm1.tsum_le_tsum (OMA.Mo386445.invTerm_le hq0 hq1 hm hk hxpos) hsumm2_shift
        _ ≤ ∑' j : ℕ, OMA.Mo386445.invTerm q (m * k) x j := by
            have hsplit := hsumm2.sum_add_tsum_nat_add ((m - 1) * k)
            have hnn : 0 ≤ ∑ i ∈ Finset.range ((m - 1) * k),
                OMA.Mo386445.invTerm q (m * k) x i := by
              refine Finset.sum_nonneg fun i _ => ?_
              unfold OMA.Mo386445.invTerm OMA.Mo386445.eulerCoeff
              exact mul_nonneg
                (div_nonneg (OMA.Mo386445.qPoch_pos hq0 hq1 _).le
                  (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hxpos.le _)))
                (mul_nonneg
                  (div_nonneg (pow_nonneg hq0.le _) (OMA.Mo386445.qPoch_pos hq0 hq1 _).le)
                  (pow_nonneg hxpos.le _))
            linarith
    exact (inv_le_inv₀ hl2_pos hl1_pos).mp hinv
