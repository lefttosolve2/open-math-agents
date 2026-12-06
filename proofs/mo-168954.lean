import OMAStatements.S_mo_168954

/-!
# Proof of MathOverflow 168954

We refute the universal claim by constructing a subspace `X` of `lp (fun _ : ℕ => ℝ) ⊤`
formed from triangles `C n` between `0`, `u n = e (2n)`, and `v n = e (2n + 1)`, bridged by
segments `B n` from `r n • u n` to `r n • u (n + 1)` with `r n = (1/4)^(n+1)`:

* `X` is a subtype of a `MetricSpace`, hence `[T3Space X]`.
* `u : ℕ → X` is injective, hence `[Infinite X]`.
* Every point connects to `0`, hence `[ConnectedSpace X]`.
* Around `0`, the balls of radius `2 * (1/4)^(N+1)` miss all earlier bridges `B k` (`k < N`)
  and include `B n` (`n ≥ N`) entirely, while around any `x ≠ 0` a small ball meets only
  segments containing `x`, yielding `[LocallyConnectedSpace X]`.
* Removing any point `x : X` leaves a path-connected complement `{x}ᶜ` (using the other
  side of the triangle `C n`, or avoiding at least one side of `B m`).
* Any open basis set `U` containing `0` inside `Metric.ball 0 (1/2)` must contain both
  `B (n - 1)` and `B n` for large `n ≥ 1`, disconnecting `Uᶜ` across coordinate block `n`.
-/

namespace OMA.P_mo_168954

open Filter
open scoped Topology

private abbrev E : Type := lp (fun _ : ℕ => ℝ) ⊤

private noncomputable def u (n : ℕ) : E := lp.single ⊤ (2 * n) (1 : ℝ)
private noncomputable def v (n : ℕ) : E := lp.single ⊤ (2 * n + 1) (1 : ℝ)
private noncomputable def r (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ (n + 1)
private noncomputable def p (n : ℕ) : E := r n • u n
private noncomputable def q (n : ℕ) : E := r n • u (n + 1)

private noncomputable def S1 (n : ℕ) : Set E := segment ℝ 0 (u n)
private noncomputable def S2 (n : ℕ) : Set E := segment ℝ (u n) (v n)
private noncomputable def S3 (n : ℕ) : Set E := segment ℝ 0 (v n)
private noncomputable def B (n : ℕ) : Set E := segment ℝ (p n) (q n)

private noncomputable def Seg (n : ℕ) : Fin 4 → Set E
  | 0 => S1 n
  | 1 => S2 n
  | 2 => S3 n
  | 3 => B n

private def XSet : Set E :=
  {x : E | ∃ n : ℕ, x ∈ S1 n ∨ x ∈ S2 n ∨ x ∈ S3 n ∨ x ∈ B n}

section Basic

private lemma add_apply (x y : E) (j : ℕ) : (x + y : E) j = x j + y j := rfl
private lemma smul_apply (c : ℝ) (x : E) (j : ℕ) : (c • x : E) j = c * x j := rfl
private lemma zero_apply (j : ℕ) : (0 : E) j = 0 := rfl

private lemma ext_E {x y : E} (h : ∀ j, x j = y j) : x = y := by
  ext j
  exact h j

private lemma r_pos (n : ℕ) : 0 < r n := by
  unfold r
  positivity

private lemma r_le_quarter (n : ℕ) : r n ≤ 1 / 4 := by
  unfold r
  exact pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)

private lemma u_apply (n j : ℕ) : (u n : E) j = if j = 2 * n then 1 else 0 := by
  rw [u, lp.single_apply]
  by_cases h : j = 2 * n
  · subst h; simp
  · simp [h]

private lemma v_apply (n j : ℕ) : (v n : E) j = if j = 2 * n + 1 then 1 else 0 := by
  rw [v, lp.single_apply]
  by_cases h : j = 2 * n + 1
  · subst h; simp
  · simp [h]

private lemma norm_u (n : ℕ) : ‖u n‖ = 1 := by
  rw [u, lp.norm_single (by simp : (0 : ENNReal) < ⊤)]
  norm_num

private lemma norm_v (n : ℕ) : ‖v n‖ = 1 := by
  rw [v, lp.norm_single (by simp : (0 : ENNReal) < ⊤)]
  norm_num

private lemma coord_le_norm (x : E) (j : ℕ) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) x j

private lemma coord_sub_le_dist (x y : E) (j : ℕ) : |x j - y j| ≤ dist x y := by
  rw [dist_eq_norm]
  have h := coord_le_norm (x - y) j
  simpa [lp.coeFn_sub] using h

private lemma isClosed_segment_E (a b : E) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image ℝ a b]
  have hc : Continuous (fun θ : ℝ => (1 - θ) • a + θ • b) := by fun_prop
  exact (isCompact_Icc.image hc).isClosed

private lemma isPreconnected_of_base {T : Set E} (b : E)
    (hpiece : ∀ y ∈ T, ∃ P : Set E, IsPreconnected P ∧ b ∈ P ∧ y ∈ P ∧ P ⊆ T) :
    IsPreconnected T := by
  by_cases hne : T.Nonempty
  · choose P hP using hpiece
    have hEq : T = ⋃ y : T, P y.1 y.2 := by
      ext z
      rw [Set.mem_iUnion]
      constructor
      · intro hz
        exact ⟨⟨z, hz⟩, (hP z hz).2.2.1⟩
      · rintro ⟨⟨w, hw⟩, hzP⟩
        exact (hP w hw).2.2.2 hzP
    rw [hEq]
    refine isPreconnected_iUnion ⟨b, Set.mem_iInter.mpr fun y => (hP y.1 y.2).2.1⟩ ?_
    intro y
    exact (hP y.1 y.2).1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact isPreconnected_empty

private lemma mem_S1_iff (n : ℕ) (x : E) :
    x ∈ S1 n ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • u n := by
  rw [S1, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp⟩

private lemma mem_S3_iff (n : ℕ) (x : E) :
    x ∈ S3 n ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • v n := by
  rw [S3, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp⟩

private lemma mem_S2_iff (n : ℕ) (x : E) :
    x ∈ S2 n ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = (1 - t) • u n + t • v n := by
  rw [S2, segment_eq_image]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, h.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

private lemma mem_B_iff (n : ℕ) (x : E) :
    x ∈ B n ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, x = (1 - t) • p n + t • q n := by
  rw [B, segment_eq_image]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, h.symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩

private lemma zero_mem_S1 (n : ℕ) : (0 : E) ∈ S1 n := left_mem_segment ℝ 0 (u n)
private lemma u_mem_S1 (n : ℕ) : u n ∈ S1 n := right_mem_segment ℝ 0 (u n)
private lemma zero_mem_S3 (n : ℕ) : (0 : E) ∈ S3 n := left_mem_segment ℝ 0 (v n)
private lemma v_mem_S3 (n : ℕ) : v n ∈ S3 n := right_mem_segment ℝ 0 (v n)
private lemma u_mem_S2 (n : ℕ) : u n ∈ S2 n := left_mem_segment ℝ (u n) (v n)
private lemma v_mem_S2 (n : ℕ) : v n ∈ S2 n := right_mem_segment ℝ (u n) (v n)
private lemma p_mem_B (n : ℕ) : p n ∈ B n := left_mem_segment ℝ (p n) (q n)
private lemma q_mem_B (n : ℕ) : q n ∈ B n := right_mem_segment ℝ (p n) (q n)

private lemma p_mem_S1 (n : ℕ) : p n ∈ S1 n := by
  rw [mem_S1_iff]
  refine ⟨r n, ⟨(r_pos n).le, (r_le_quarter n).trans (by norm_num)⟩, rfl⟩

private lemma q_mem_S1 (n : ℕ) : q n ∈ S1 (n + 1) := by
  rw [mem_S1_iff]
  refine ⟨r n, ⟨(r_pos n).le, (r_le_quarter n).trans (by norm_num)⟩, rfl⟩

private lemma zero_mem_XSet : (0 : E) ∈ XSet := ⟨0, Or.inl (zero_mem_S1 0)⟩
private lemma u_mem_XSet (n : ℕ) : u n ∈ XSet := ⟨n, Or.inl (u_mem_S1 n)⟩
private lemma S1_sub_XSet (n : ℕ) : S1 n ⊆ XSet := fun _ hx => ⟨n, Or.inl hx⟩
private lemma S2_sub_XSet (n : ℕ) : S2 n ⊆ XSet := fun _ hx => ⟨n, Or.inr (Or.inl hx)⟩
private lemma S3_sub_XSet (n : ℕ) : S3 n ⊆ XSet := fun _ hx => ⟨n, Or.inr (Or.inr (Or.inl hx))⟩
private lemma B_sub_XSet (n : ℕ) : B n ⊆ XSet := fun _ hx => ⟨n, Or.inr (Or.inr (Or.inr hx))⟩

private lemma Seg_sub_XSet (n : ℕ) (i : Fin 4) : Seg n i ⊆ XSet := by
  fin_cases i
  · exact S1_sub_XSet n
  · exact S2_sub_XSet n
  · exact S3_sub_XSet n
  · exact B_sub_XSet n

private lemma convex_Seg (n : ℕ) (i : Fin 4) : Convex ℝ (Seg n i) := by
  fin_cases i
  · exact convex_segment _ _
  · exact convex_segment _ _
  · exact convex_segment _ _
  · exact convex_segment _ _

private lemma isClosed_Seg (n : ℕ) (i : Fin 4) : IsClosed (Seg n i) := by
  fin_cases i
  · exact isClosed_segment_E _ _
  · exact isClosed_segment_E _ _
  · exact isClosed_segment_E _ _
  · exact isClosed_segment_E _ _

private lemma S1_coord_eq_zero {n j : ℕ} (hj : j ≠ 2 * n) {x : E} (hx : x ∈ S1 n) : x j = 0 := by
  rcases (mem_S1_iff n x).mp hx with ⟨t, _, rfl⟩
  rw [smul_apply, u_apply, if_neg hj, mul_zero]

private lemma S3_coord_eq_zero {n j : ℕ} (hj : j ≠ 2 * n + 1) {x : E} (hx : x ∈ S3 n) : x j = 0 := by
  rcases (mem_S3_iff n x).mp hx with ⟨t, _, rfl⟩
  rw [smul_apply, v_apply, if_neg hj, mul_zero]

private lemma S2_coord_eq_zero {n j : ℕ} (hj1 : j ≠ 2 * n) (hj2 : j ≠ 2 * n + 1)
    {x : E} (hx : x ∈ S2 n) : x j = 0 := by
  rcases (mem_S2_iff n x).mp hx with ⟨t, _, rfl⟩
  rw [add_apply, smul_apply, smul_apply, u_apply, v_apply, if_neg hj1, if_neg hj2]
  ring

private lemma B_coord_eq_zero {n j : ℕ} (hj1 : j ≠ 2 * n) (hj2 : j ≠ 2 * (n + 1))
    {x : E} (hx : x ∈ B n) : x j = 0 := by
  rcases (mem_B_iff n x).mp hx with ⟨t, _, rfl⟩
  rw [add_apply, smul_apply, smul_apply, p, q, smul_apply, smul_apply, u_apply, u_apply,
    if_neg hj1, if_neg hj2]
  ring

private lemma Seg_coord_eq_zero {n j : ℕ} (i : Fin 4) (hj : 2 * n + 2 < j) {x : E}
    (hx : x ∈ Seg n i) : x j = 0 := by
  fin_cases i
  · exact S1_coord_eq_zero (by omega) hx
  · exact S2_coord_eq_zero (by omega) (by omega) hx
  · exact S3_coord_eq_zero (by omega) hx
  · exact B_coord_eq_zero (by omega) (by omega) hx

private lemma Seg_coord_eq_zero_of_lt {n m j : ℕ} (i : Fin 4) (hj : j ≤ 2 * n + 2)
    (hm : n + 2 ≤ m) {x : E} (hx : x ∈ Seg m i) : x j = 0 := by
  fin_cases i
  · exact S1_coord_eq_zero (by omega) hx
  · exact S2_coord_eq_zero (by omega) (by omega) hx
  · exact S3_coord_eq_zero (by omega) hx
  · exact B_coord_eq_zero (by omega) (by omega) hx

private lemma S2_coord_sum {n : ℕ} {x : E} (hx : x ∈ S2 n) :
    x (2 * n) + x (2 * n + 1) = 1 ∧ 0 ≤ x (2 * n) ∧ 0 ≤ x (2 * n + 1) := by
  rcases (mem_S2_iff n x).mp hx with ⟨t, ht, rfl⟩
  have h2n : 2 * n ≠ 2 * n + 1 := by omega
  have h1 : ((1 - t) • u n + t • v n : E) (2 * n) = 1 - t := by
    rw [add_apply, smul_apply, smul_apply, u_apply, v_apply, if_pos rfl, if_neg h2n]
    ring
  have h2 : ((1 - t) • u n + t • v n : E) (2 * n + 1) = t := by
    rw [add_apply, smul_apply, smul_apply, u_apply, v_apply, if_neg h2n.symm, if_pos rfl]
    ring
  rw [h1, h2]
  exact ⟨by ring, by linarith [ht.2], ht.1⟩

private lemma norm_ge_half_of_mem_S2 {n : ℕ} {x : E} (hx : x ∈ S2 n) : (1 / 2 : ℝ) ≤ ‖x‖ := by
  rcases S2_coord_sum hx with ⟨hsum, ha, hb⟩
  have hle1 := coord_le_norm x (2 * n)
  have hle2 := coord_le_norm x (2 * n + 1)
  rw [abs_of_nonneg ha] at hle1
  rw [abs_of_nonneg hb] at hle2
  linarith

private lemma B_coord_sum {n : ℕ} {x : E} (hx : x ∈ B n) :
    x (2 * n) + x (2 * (n + 1)) = r n ∧ 0 ≤ x (2 * n) ∧ 0 ≤ x (2 * (n + 1)) := by
  rcases (mem_B_iff n x).mp hx with ⟨t, ht, rfl⟩
  have hne : 2 * n ≠ 2 * (n + 1) := by omega
  have h1 : ((1 - t) • p n + t • q n : E) (2 * n) = (1 - t) * r n := by
    rw [add_apply, smul_apply, smul_apply, p, q, smul_apply, smul_apply, u_apply, u_apply,
      if_pos rfl, if_neg hne]
    ring
  have h2 : ((1 - t) • p n + t • q n : E) (2 * (n + 1)) = t * r n := by
    rw [add_apply, smul_apply, smul_apply, p, q, smul_apply, smul_apply, u_apply, u_apply,
      if_neg hne.symm, if_pos rfl]
    ring
  rw [h1, h2]
  have hr0 := (r_pos n).le
  exact ⟨by ring, mul_nonneg (by linarith [ht.2]) hr0, mul_nonneg ht.1 hr0⟩

private lemma norm_B_bounds {n : ℕ} {x : E} (hx : x ∈ B n) :
    r n / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ r n := by
  constructor
  · rcases B_coord_sum hx with ⟨hsum, ha, hb⟩
    have hle1 := coord_le_norm x (2 * n)
    have hle2 := coord_le_norm x (2 * (n + 1))
    rw [abs_of_nonneg ha] at hle1
    rw [abs_of_nonneg hb] at hle2
    linarith
  · rcases (mem_B_iff n x).mp hx with ⟨t, ht, rfl⟩
    have hp : ‖p n‖ = r n := by
      rw [p, norm_smul, norm_u, Real.norm_of_nonneg (r_pos n).le, mul_one]
    have hq : ‖q n‖ = r n := by
      rw [q, norm_smul, norm_u, Real.norm_of_nonneg (r_pos n).le, mul_one]
    calc
      ‖(1 - t) • p n + t • q n‖ ≤ ‖(1 - t) • p n‖ + ‖t • q n‖ := norm_add_le _ _
      _ = (1 - t) * r n + t * r n := by
          rw [norm_smul, norm_smul, hp, hq, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1]
      _ = r n := by ring

end Basic

section Connectedness

private lemma isPreconnected_XSet : IsPreconnected XSet := by
  refine isPreconnected_of_base 0 fun y hy => ?_
  rcases hy with ⟨n, hy | hy | hy | hy⟩
  · exact ⟨S1 n, (convex_segment _ _).isPreconnected, zero_mem_S1 n, hy, S1_sub_XSet n⟩
  · refine ⟨S1 n ∪ S2 n, ?_, Or.inl (zero_mem_S1 n), Or.inr hy,
      Set.union_subset (S1_sub_XSet n) (S2_sub_XSet n)⟩
    exact (convex_segment _ _).isPreconnected.union (u n) (u_mem_S1 n) (u_mem_S2 n)
      (convex_segment _ _).isPreconnected
  · exact ⟨S3 n, (convex_segment _ _).isPreconnected, zero_mem_S3 n, hy, S3_sub_XSet n⟩
  · refine ⟨S1 n ∪ B n, ?_, Or.inl (zero_mem_S1 n), Or.inr hy,
      Set.union_subset (S1_sub_XSet n) (B_sub_XSet n)⟩
    exact (convex_segment _ _).isPreconnected.union (p n) (p_mem_S1 n) (p_mem_B n)
      (convex_segment _ _).isPreconnected

private lemma isPreconnected_XSet_diff_zero : IsPreconnected (XSet \ {(0 : E)}) := by
  let Cplus : ℕ → Set E := fun n =>
    ((fun t : ℝ => t • u n) '' Set.Ioc 0 1) ∪ S2 n ∪ ((fun t : ℝ => t • v n) '' Set.Ioc 0 1)
  have hCplus_sub : ∀ n, Cplus n ⊆ XSet \ {(0 : E)} := by
    intro n x hx
    refine ⟨?_, ?_⟩
    · rcases hx with (⟨t, ht, rfl⟩ | hx2) | ⟨t, ht, rfl⟩
      · exact S1_sub_XSet n ((mem_S1_iff n _).mpr ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)
      · exact S2_sub_XSet n hx2
      · exact S3_sub_XSet n ((mem_S3_iff n _).mpr ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩)
    · intro hx0
      subst hx0
      rcases hx with (⟨t, ht, heq⟩ | hx2) | ⟨t, ht, heq⟩
      · have h0 := congrArg (fun f : E => f (2 * n)) heq
        rw [smul_apply, zero_apply, u_apply, if_pos rfl, mul_one] at h0
        linarith [ht.1]
      · have hsum := (S2_coord_sum hx2).1
        rw [zero_apply, zero_apply] at hsum
        norm_num at hsum
      · have h0 := congrArg (fun f : E => f (2 * n + 1)) heq
        rw [smul_apply, zero_apply, v_apply, if_pos rfl, mul_one] at h0
        linarith [ht.1]
  have hCplus_pre : ∀ n, IsPreconnected (Cplus n) := by
    intro n
    have h1 : IsPreconnected ((fun t : ℝ => t • u n) '' Set.Ioc 0 1) :=
      isPreconnected_Ioc.image _ (by fun_prop)
    have h3 : IsPreconnected ((fun t : ℝ => t • v n) '' Set.Ioc 0 1) :=
      isPreconnected_Ioc.image _ (by fun_prop)
    have hu1 : u n ∈ (fun t : ℝ => t • u n) '' Set.Ioc 0 1 := ⟨1, ⟨by norm_num, le_rfl⟩, one_smul _ _⟩
    have hv3 : v n ∈ (fun t : ℝ => t • v n) '' Set.Ioc 0 1 := ⟨1, ⟨by norm_num, le_rfl⟩, one_smul _ _⟩
    exact (h1.union (u n) hu1 (u_mem_S2 n) (convex_segment _ _).isPreconnected).union (v n)
      (Or.inr (v_mem_S2 n)) hv3 h3
  have hB_sub : ∀ n, B n ⊆ XSet \ {(0 : E)} := by
    intro n x hx
    refine ⟨B_sub_XSet n hx, ?_⟩
    intro hx0
    subst hx0
    have hsum := (B_coord_sum hx).1
    rw [zero_apply, zero_apply] at hsum
    linarith [r_pos n]
  let Chain : ℕ → Set E := Nat.rec (Cplus 0) fun m acc => acc ∪ B m ∪ Cplus (m + 1)
  have hChain_prop : ∀ m, IsPreconnected (Chain m) ∧ u 0 ∈ Chain m ∧
      (∀ k ≤ m, Cplus k ⊆ Chain m) ∧ (∀ k < m, B k ⊆ Chain m) ∧ Chain m ⊆ XSet \ {(0 : E)} := by
    intro m
    induction m with
    | zero =>
      refine ⟨hCplus_pre 0, Or.inl (Or.inl ⟨1, ⟨by norm_num, le_rfl⟩, one_smul _ _⟩), ?_, ?_, hCplus_sub 0⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; exact Set.Subset.rfl
      · intro k hk; omega
    | succ m ih =>
      rcases ih with ⟨hpre, hu0, hC, hB, hsub⟩
      have hp_mem : p m ∈ Cplus m :=
        Or.inl (Or.inl ⟨r m, ⟨r_pos m, (r_le_quarter m).trans (by norm_num)⟩, rfl⟩)
      have hq_mem : q m ∈ Cplus (m + 1) :=
        Or.inl (Or.inl ⟨r m, ⟨r_pos m, (r_le_quarter m).trans (by norm_num)⟩, rfl⟩)
      have hpre1 : IsPreconnected (Chain m ∪ B m) :=
        hpre.union (p m) (hC m le_rfl hp_mem) (p_mem_B m) (convex_segment _ _).isPreconnected
      have hpre2 : IsPreconnected (Chain m ∪ B m ∪ Cplus (m + 1)) :=
        hpre1.union (q m) (Or.inr (q_mem_B m)) hq_mem (hCplus_pre (m + 1))
      refine ⟨hpre2, Or.inl (Or.inl hu0), ?_, ?_, ?_⟩
      · intro k hk
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact Set.subset_union_right
        · exact (hC k (by omega)).trans (Set.subset_union_left.trans Set.subset_union_left)
      · intro k hk
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · exact Set.subset_union_right.trans Set.subset_union_left
        · exact (hB k hlt).trans (Set.subset_union_left.trans Set.subset_union_left)
      · exact Set.union_subset (Set.union_subset hsub (hB_sub m)) (hCplus_sub (m + 1))
  refine isPreconnected_of_base (u 0) fun y hy => ?_
  rcases hy with ⟨⟨n, hy | hy | hy | hy⟩, hy0⟩
  · refine ⟨Chain n, (hChain_prop n).1, (hChain_prop n).2.1, ?_, (hChain_prop n).2.2.2.2⟩
    rcases (mem_S1_iff n y).mp hy with ⟨t, ht, rfl⟩
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact False.elim (hy0 (zero_smul _ _))
      · exact hlt
    exact (hChain_prop n).2.2.1 n le_rfl (Or.inl (Or.inl ⟨t, ⟨ht0, ht.2⟩, rfl⟩))
  · exact ⟨Chain n, (hChain_prop n).1, (hChain_prop n).2.1,
      (hChain_prop n).2.2.1 n le_rfl (Or.inl (Or.inr hy)), (hChain_prop n).2.2.2.2⟩
  · refine ⟨Chain n, (hChain_prop n).1, (hChain_prop n).2.1, ?_, (hChain_prop n).2.2.2.2⟩
    rcases (mem_S3_iff n y).mp hy with ⟨t, ht, rfl⟩
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact False.elim (hy0 (zero_smul _ _))
      · exact hlt
    exact (hChain_prop n).2.2.1 n le_rfl (Or.inr ⟨t, ⟨ht0, ht.2⟩, rfl⟩)
  · exact ⟨Chain (n + 1), (hChain_prop (n + 1)).1, (hChain_prop (n + 1)).2.1,
      (hChain_prop (n + 1)).2.2.2.1 n (Nat.lt_succ_self n) hy, (hChain_prop (n + 1)).2.2.2.2⟩

private lemma isPreconnected_XSet_diff_nonzero {x : E} (hx0 : x ≠ 0) :
    IsPreconnected (XSet \ {x}) := by
  have hS1_piece : ∀ m (y : E), y ∈ S1 m → y ≠ x →
      ∃ P : Set E, IsPreconnected P ∧ 0 ∈ P ∧ y ∈ P ∧ P ⊆ XSet \ {x} := by
    intro m y hy hyx
    by_cases hx_seg : x ∈ segment ℝ 0 y
    · rcases (mem_S1_iff m y).mp hy with ⟨ty, hty, rfl⟩
      have hx_S1 : x ∈ S1 m := (convex_segment (0 : E) (u m)).segment_subset (zero_mem_S1 m)
        hy hx_seg
      rcases (mem_S1_iff m x).mp hx_S1 with ⟨tx, htx, hxeq⟩
      have htx_pos : 0 < tx := by
        rcases eq_or_lt_of_le htx.1 with h0 | hlt
        · rw [hxeq, ← h0, zero_smul] at hx0; exact False.elim (hx0 rfl)
        · exact hlt
      have htx_lt_ty : tx < ty := by
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨s, hs, hsx⟩
        have hc := congrArg (fun f : E => f (2 * m)) hsx
        rw [add_apply, smul_apply, smul_apply, smul_apply, zero_apply, u_apply, if_pos rfl,
          hxeq, smul_apply, u_apply, if_pos rfl] at hc
        have htx_eq : tx = s * ty := by linarith
        rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · rw [one_mul] at htx_eq
          exact False.elim (hyx (by rw [hxeq, htx_eq]))
        · have hty_pos : 0 < ty := by
            rcases eq_or_lt_of_le hty.1 with h0 | hlt
            · rw [← h0, mul_zero] at htx_eq; linarith [htx_pos]
            · exact hlt
          nlinarith
      refine ⟨segment ℝ (ty • u m) (u m) ∪ S2 m ∪ S3 m, ?_, Or.inr (zero_mem_S3 m),
        Or.inl (Or.inl (left_mem_segment ℝ _ _)), ?_⟩
      · exact ((convex_segment _ _).isPreconnected.union (u m) (right_mem_segment ℝ _ _)
          (u_mem_S2 m) (convex_segment _ _).isPreconnected).union (v m)
          (Or.inr (v_mem_S2 m)) (v_mem_S3 m) (convex_segment _ _).isPreconnected
      · intro w hw
        refine ⟨?_, ?_⟩
        · rcases hw with (hw1 | hw2) | hw3
          · exact S1_sub_XSet m ((convex_segment (0 : E) (u m)).segment_subset hy (u_mem_S1 m) hw1)
          · exact S2_sub_XSet m hw2
          · exact S3_sub_XSet m hw3
        · intro hwx
          rw [hwx] at hw
          rcases hw with (hw1 | hw2) | hw3
          · rw [segment_eq_image] at hw1
            rcases hw1 with ⟨s, hs, heq⟩
            have hc := congrArg (fun f : E => f (2 * m)) heq
            rw [add_apply, smul_apply, smul_apply, smul_apply, u_apply, if_pos rfl, hxeq,
              smul_apply, u_apply, if_pos rfl] at hc
            nlinarith [hs.1, hs.2, hty.2]
          · have hsum := (S2_coord_sum hw2).1
            have h2m : 2 * m ≠ 2 * m + 1 := by omega
            rw [hxeq, smul_apply, smul_apply, u_apply, u_apply, if_pos rfl, if_neg h2m.symm] at hsum
            linarith [hty.2]
          · have hc := S3_coord_eq_zero (by omega : 2 * m ≠ 2 * m + 1) hw3
            rw [hxeq, smul_apply, u_apply, if_pos rfl] at hc
            linarith
    · refine ⟨segment ℝ 0 y, (convex_segment _ _).isPreconnected, left_mem_segment ℝ 0 y,
        right_mem_segment ℝ 0 y, fun w hw => ⟨?_, fun hwx => hx_seg (hwx ▸ hw)⟩⟩
      exact S1_sub_XSet m ((convex_segment (0 : E) (u m)).segment_subset (zero_mem_S1 m) hy hw)
  have hS3_piece : ∀ m (y : E), y ∈ S3 m → y ≠ x →
      ∃ P : Set E, IsPreconnected P ∧ 0 ∈ P ∧ y ∈ P ∧ P ⊆ XSet \ {x} := by
    intro m y hy hyx
    by_cases hx_seg : x ∈ segment ℝ 0 y
    · rcases (mem_S3_iff m y).mp hy with ⟨ty, hty, rfl⟩
      have hx_S3 : x ∈ S3 m := (convex_segment (0 : E) (v m)).segment_subset (zero_mem_S3 m)
        hy hx_seg
      rcases (mem_S3_iff m x).mp hx_S3 with ⟨tx, htx, hxeq⟩
      have htx_pos : 0 < tx := by
        rcases eq_or_lt_of_le htx.1 with h0 | hlt
        · rw [hxeq, ← h0, zero_smul] at hx0; exact False.elim (hx0 rfl)
        · exact hlt
      have htx_lt_ty : tx < ty := by
        rw [segment_eq_image] at hx_seg
        rcases hx_seg with ⟨s, hs, hsx⟩
        have hc := congrArg (fun f : E => f (2 * m + 1)) hsx
        rw [add_apply, smul_apply, smul_apply, smul_apply, zero_apply, v_apply, if_pos rfl,
          hxeq, smul_apply, v_apply, if_pos rfl] at hc
        have htx_eq : tx = s * ty := by linarith
        rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · rw [one_mul] at htx_eq
          exact False.elim (hyx (by rw [hxeq, htx_eq]))
        · have hty_pos : 0 < ty := by
            rcases eq_or_lt_of_le hty.1 with h0 | hlt
            · rw [← h0, mul_zero] at htx_eq; linarith [htx_pos]
            · exact hlt
          nlinarith
      refine ⟨segment ℝ (ty • v m) (v m) ∪ S2 m ∪ S1 m, ?_, Or.inr (zero_mem_S1 m),
        Or.inl (Or.inl (left_mem_segment ℝ _ _)), ?_⟩
      · exact ((convex_segment _ _).isPreconnected.union (v m) (right_mem_segment ℝ _ _)
          (v_mem_S2 m) (convex_segment _ _).isPreconnected).union (u m)
          (Or.inr (u_mem_S2 m)) (u_mem_S1 m) (convex_segment _ _).isPreconnected
      · intro w hw
        refine ⟨?_, ?_⟩
        · rcases hw with (hw3 | hw2) | hw1
          · exact S3_sub_XSet m ((convex_segment (0 : E) (v m)).segment_subset hy (v_mem_S3 m) hw3)
          · exact S2_sub_XSet m hw2
          · exact S1_sub_XSet m hw1
        · intro hwx
          rw [hwx] at hw
          rcases hw with (hw3 | hw2) | hw1
          · rw [segment_eq_image] at hw3
            rcases hw3 with ⟨s, hs, heq⟩
            have hc := congrArg (fun f : E => f (2 * m + 1)) heq
            rw [add_apply, smul_apply, smul_apply, smul_apply, v_apply, if_pos rfl, hxeq,
              smul_apply, v_apply, if_pos rfl] at hc
            nlinarith [hs.1, hs.2, hty.2]
          · have hsum := (S2_coord_sum hw2).1
            have h2m : 2 * m ≠ 2 * m + 1 := by omega
            rw [hxeq, smul_apply, smul_apply, v_apply, v_apply, if_neg h2m, if_pos rfl] at hsum
            linarith [hty.2]
          · have hc := S1_coord_eq_zero (by omega : 2 * m + 1 ≠ 2 * m) hw1
            rw [hxeq, smul_apply, v_apply, if_pos rfl] at hc
            linarith
    · refine ⟨segment ℝ 0 y, (convex_segment _ _).isPreconnected, left_mem_segment ℝ 0 y,
        right_mem_segment ℝ 0 y, fun w hw => ⟨?_, fun hwx => hx_seg (hwx ▸ hw)⟩⟩
      exact S3_sub_XSet m ((convex_segment (0 : E) (v m)).segment_subset (zero_mem_S3 m) hy hw)
  refine isPreconnected_of_base 0 fun y hy => ?_
  rcases hy with ⟨⟨n, hy | hy | hy | hy⟩, hyx⟩
  · exact hS1_piece n y hy hyx
  · by_cases hx2 : x ∈ S2 n
    · rcases (mem_S2_iff n y).mp hy with ⟨ty, hty, rfl⟩
      rcases (mem_S2_iff n x).mp hx2 with ⟨tx, htx, hxeq⟩
      have hne_t : ty ≠ tx := by
        intro heq; subst heq; exact hyx hxeq.symm
      have h2n : 2 * n ≠ 2 * n + 1 := by omega
      rcases lt_or_gt_of_ne hne_t with hlt | hgt
      · refine ⟨segment ℝ (u n) ((1 - ty) • u n + ty • v n) ∪ S1 n, ?_,
          Or.inr (zero_mem_S1 n), Or.inl (right_mem_segment ℝ _ _), ?_⟩
        · exact (convex_segment _ _).isPreconnected.union (u n) (left_mem_segment ℝ _ _)
            (u_mem_S1 n) (convex_segment _ _).isPreconnected
        · intro w hw
          refine ⟨?_, ?_⟩
          · rcases hw with hseg | hs1
            · exact S2_sub_XSet n ((convex_segment (u n) (v n)).segment_subset (u_mem_S2 n) hy hseg)
            · exact S1_sub_XSet n hs1
          · intro hwx
            rw [hwx] at hw
            rcases hw with hseg | hs1
            · rw [segment_eq_image] at hseg
              rcases hseg with ⟨s, hs, heq⟩
              have hc := congrArg (fun f : E => f (2 * n + 1)) heq
              rw [add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
                u_apply, v_apply, if_neg h2n.symm, if_pos rfl, hxeq, add_apply, smul_apply,
                smul_apply, u_apply, v_apply, if_neg h2n.symm, if_pos rfl] at hc
              nlinarith [hs.1, hs.2, hty.1]
            · have hc := S1_coord_eq_zero h2n.symm hs1
              rw [hxeq, add_apply, smul_apply, smul_apply, u_apply, v_apply, if_neg h2n.symm,
                if_pos rfl] at hc
              linarith [hty.1]
      · refine ⟨segment ℝ ((1 - ty) • u n + ty • v n) (v n) ∪ S3 n, ?_,
          Or.inr (zero_mem_S3 n), Or.inl (left_mem_segment ℝ _ _), ?_⟩
        · exact (convex_segment _ _).isPreconnected.union (v n) (right_mem_segment ℝ _ _)
            (v_mem_S3 n) (convex_segment _ _).isPreconnected
        · intro w hw
          refine ⟨?_, ?_⟩
          · rcases hw with hseg | hs3
            · exact S2_sub_XSet n ((convex_segment (u n) (v n)).segment_subset hy (v_mem_S2 n) hseg)
            · exact S3_sub_XSet n hs3
          · intro hwx
            rw [hwx] at hw
            rcases hw with hseg | hs3
            · rw [segment_eq_image] at hseg
              rcases hseg with ⟨s, hs, heq⟩
              have hc := congrArg (fun f : E => f (2 * n + 1)) heq
              rw [add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
                u_apply, v_apply, if_neg h2n.symm, if_pos rfl, hxeq, add_apply, smul_apply,
                smul_apply, u_apply, v_apply, if_neg h2n.symm, if_pos rfl] at hc
              nlinarith [hs.1, hs.2, hty.2]
            · have hc := S3_coord_eq_zero h2n hs3
              rw [hxeq, add_apply, smul_apply, smul_apply, u_apply, v_apply, if_pos rfl,
                if_neg h2n] at hc
              linarith [hty.2]
    · by_cases hx1 : x ∈ S1 n
      · have hx3 : x ∉ S3 n := by
          intro h3
          apply hx0
          refine ext_E fun j => ?_
          by_cases hj : j = 2 * n
          · subst hj; exact S3_coord_eq_zero (by omega) h3
          · exact S1_coord_eq_zero hj hx1
        exact ⟨S2 n ∪ S3 n, (convex_segment _ _).isPreconnected.union (v n) (v_mem_S2 n)
          (v_mem_S3 n) (convex_segment _ _).isPreconnected, Or.inr (zero_mem_S3 n), Or.inl hy,
          fun w hw => ⟨Set.union_subset (S2_sub_XSet n) (S3_sub_XSet n) hw, fun hwx => by
            rw [hwx] at hw; exact hw.elim hx2 hx3⟩⟩
      · exact ⟨S2 n ∪ S1 n, (convex_segment _ _).isPreconnected.union (u n) (u_mem_S2 n)
          (u_mem_S1 n) (convex_segment _ _).isPreconnected, Or.inr (zero_mem_S1 n), Or.inl hy,
          fun w hw => ⟨Set.union_subset (S2_sub_XSet n) (S1_sub_XSet n) hw, fun hwx => by
            rw [hwx] at hw; exact hw.elim hx2 hx1⟩⟩
  · exact hS3_piece n y hy hyx
  · by_cases hyp : y = p n
    · subst hyp; exact hS1_piece n (p n) (p_mem_S1 n) hyx
    · by_cases hyq : y = q n
      · subst hyq; exact hS1_piece (n + 1) (q n) (q_mem_S1 n) hyx
      · let P1 : Set E := segment ℝ (p n) y ∪ S1 n
        let P2 : Set E := segment ℝ y (q n) ∪ S1 (n + 1)
        by_cases hxP1 : x ∈ P1
        · refine ⟨P2, (convex_segment _ _).isPreconnected.union (q n) (right_mem_segment ℝ _ _)
            (q_mem_S1 n) (convex_segment _ _).isPreconnected, Or.inr (zero_mem_S1 (n + 1)),
            Or.inl (left_mem_segment ℝ _ _), fun w hw => ⟨?_, ?_⟩⟩
          · rcases hw with hseg | hs1
            · exact B_sub_XSet n ((convex_segment (p n) (q n)).segment_subset hy (q_mem_B n) hseg)
            · exact S1_sub_XSet (n + 1) hs1
          · intro hwx
            rw [hwx] at hw
            rcases (mem_B_iff n y).mp hy with ⟨ty, hty, rfl⟩
            have hty0 : 0 < ty := by
              rcases eq_or_lt_of_le hty.1 with h0 | hlt
              · rw [← h0] at hyp; simp at hyp
              · exact hlt
            have hty1 : ty < 1 := by
              rcases eq_or_lt_of_le hty.2 with rfl | hlt
              · simp at hyq
              · exact hlt
            have h2ne : 2 * n ≠ 2 * (n + 1) := by omega
            rcases hxP1 with hxseg1 | hxs1
            · rw [segment_eq_image] at hxseg1
              rcases hxseg1 with ⟨s1, hs1, hs1eq⟩
              have hx_c1 : x (2 * n) = (1 - s1 * ty) * r n := by
                have hc := congrArg (fun f : E => f (2 * n)) hs1eq
                rw [add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
                  p, q, smul_apply, smul_apply, u_apply, u_apply, if_pos rfl, if_neg h2ne] at hc
                linarith
              have hx_c2 : x (2 * (n + 1)) = s1 * ty * r n := by
                have hc := congrArg (fun f : E => f (2 * (n + 1))) hs1eq
                rw [add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
                  p, q, smul_apply, smul_apply, u_apply, u_apply, if_neg h2ne.symm, if_pos rfl] at hc
                linarith
              rcases hw with hxseg2 | hxs2
              · rw [segment_eq_image] at hxseg2
                rcases hxseg2 with ⟨s2, hs2, hs2eq⟩
                have hc2 := congrArg (fun f : E => f (2 * (n + 1))) hs2eq
                rw [add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
                  p, q, smul_apply, smul_apply, u_apply, u_apply, if_neg h2ne.symm, if_pos rfl] at hc2
                have hseq : s1 * ty * r n = ((1 - s2) * ty + s2) * r n := by linarith
                have hseq' : s1 * ty = (1 - s2) * ty + s2 := mul_right_cancel₀ (r_pos n).ne' hseq
                have hs1_1 : s1 = 1 := by nlinarith [hs1.2, hs2.1, hty1]
                rw [hs1_1] at hs1eq
                simp only [sub_self, zero_smul, zero_add, one_smul] at hs1eq
                exact hyx hs1eq
              · have hc1 := S1_coord_eq_zero h2ne hxs2
                rw [hc1] at hx_c1
                have h10 : 1 - s1 * ty = 0 := (mul_eq_zero.mp hx_c1.symm).resolve_right (r_pos n).ne'
                nlinarith [hs1.2, hty1]
            · have hx_c2 : x (2 * (n + 1)) = 0 := S1_coord_eq_zero h2ne.symm hxs1
              rcases hw with hxseg2 | hxs2
              · rw [segment_eq_image] at hxseg2
                rcases hxseg2 with ⟨s2, hs2, hs2eq⟩
                have hc2 := congrArg (fun f : E => f (2 * (n + 1))) hs2eq
                rw [add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
                  p, q, smul_apply, smul_apply, u_apply, u_apply, if_neg h2ne.symm, if_pos rfl] at hc2
                rw [hx_c2] at hc2
                have hc2' : ((1 - s2) * ty + s2) * r n = 0 := by linarith
                have hc2'' : (1 - s2) * ty + s2 = 0 := (mul_eq_zero.mp hc2').resolve_right (r_pos n).ne'
                nlinarith [hs2.1, hs2.2, hty0]
              · apply hx0
                refine ext_E fun j => ?_
                by_cases hj : j = 2 * n
                · subst hj; exact S1_coord_eq_zero h2ne hxs2
                · exact S1_coord_eq_zero hj hxs1
        · refine ⟨P1, (convex_segment _ _).isPreconnected.union (p n) (left_mem_segment ℝ _ _)
            (p_mem_S1 n) (convex_segment _ _).isPreconnected, Or.inr (zero_mem_S1 n),
            Or.inl (right_mem_segment ℝ _ _), fun w hw => ⟨?_, fun hwx => hxP1 (hwx ▸ hw)⟩⟩
          rcases hw with hseg | hs1
          · exact B_sub_XSet n ((convex_segment (p n) (q n)).segment_subset (p_mem_B n) hy hseg)
          · exact S1_sub_XSet n hs1

end Connectedness

section LocalConnectedness

private lemma exists_ball_avoiding_Seg (K : ℕ) (x : E) :
    ∃ δ > 0, ∀ m < K, ∀ i : Fin 4, x ∉ Seg m i → Disjoint (Metric.ball x δ) (Seg m i) := by
  induction K with
  | zero => exact ⟨1, one_pos, fun m hm => False.elim (Nat.not_lt_zero m hm)⟩
  | succ k ih =>
    rcases ih with ⟨δ0, hδ0, havoid⟩
    have hstep : ∀ i : Fin 4, ∃ d > 0, x ∉ Seg k i → Disjoint (Metric.ball x d) (Seg k i) := by
      intro i
      by_cases hxk : x ∈ Seg k i
      · exact ⟨1, one_pos, fun h => False.elim (h hxk)⟩
      · obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp (isClosed_Seg k i).isOpen_compl x hxk
        refine ⟨d, hd, fun _ => ?_⟩
        rw [Set.disjoint_iff_inter_eq_empty]
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hyb hyS
        exact hball hyb hyS
    choose d hd hdisj using hstep
    let δ : ℝ := min δ0 (min (d 0) (min (d 1) (min (d 2) (d 3))))
    have hδ_pos : 0 < δ := lt_min hδ0 (lt_min (hd 0) (lt_min (hd 1) (lt_min (hd 2) (hd 3))))
    refine ⟨δ, hδ_pos, fun m hm i hxm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact (havoid m hlt i hxm).mono_left (Metric.ball_subset_ball (min_le_left _ _))
    · have hd_le : δ ≤ d i := by
        fin_cases i
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _)))
      exact (hdisj i hxm).mono_left (Metric.ball_subset_ball hd_le)

private lemma locallyConnected_X : LocallyConnectedSpace XSet := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hballU⟩
  by_cases hx0 : (x : E) = 0
  · have htend : Tendsto (fun N : ℕ => 2 * (1 / 4 : ℝ) ^ (N + 1)) atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      have h' := (h.mul_const (1 / 4 : ℝ)).const_mul 2
      rw [zero_mul, mul_zero] at h'
      exact h'.congr fun N => by rw [pow_succ]
    obtain ⟨N0, hN0⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    let N : ℕ := max 1 N0
    let δ : ℝ := 2 * (1 / 4 : ℝ) ^ (N + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_ε : δ < ε := hN0 N (le_max_right 1 N0)
    have hδ_le_eighth : δ ≤ 1 / 8 := by
      have h1 : (1 / 4 : ℝ) ^ (N + 1) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := le_max_left 1 N0; omega)
      dsimp [δ]
      linarith
    refine ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ_pos, ?_,
      (Metric.ball_subset_ball hδ_lt_ε.le).trans hballU⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' (Metric.ball x δ) = XSet ∩ Metric.ball (0 : E) δ := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨w, hw⟩, hwdist, rfl⟩
        exact ⟨hw, by simpa [Subtype.dist_eq, hx0] using hwdist⟩
      · rintro ⟨hy, hydist⟩
        exact ⟨⟨y, hy⟩, by simpa [Subtype.dist_eq, hx0] using hydist, rfl⟩
    rw [himg]
    refine isPreconnected_of_base 0 fun y ⟨hyX, hyball⟩ => ?_
    rw [Metric.mem_ball, dist_zero_right] at hyball
    rcases hyX with ⟨m, hy | hy | hy | hy⟩
    · refine ⟨S1 m ∩ Metric.ball 0 δ, ((convex_segment _ _).inter (convex_ball _ _)).isPreconnected,
        ⟨zero_mem_S1 m, Metric.mem_ball_self hδ_pos⟩, ⟨hy, by simpa [Metric.mem_ball, dist_zero_right]⟩,
        fun w hw => ⟨S1_sub_XSet m hw.1, hw.2⟩⟩
    · exfalso
      have hhalf := norm_ge_half_of_mem_S2 hy
      linarith
    · refine ⟨S3 m ∩ Metric.ball 0 δ, ((convex_segment _ _).inter (convex_ball _ _)).isPreconnected,
        ⟨zero_mem_S3 m, Metric.mem_ball_self hδ_pos⟩, ⟨hy, by simpa [Metric.mem_ball, dist_zero_right]⟩,
        fun w hw => ⟨S3_sub_XSet m hw.1, hw.2⟩⟩
    · have hNm : N ≤ m := by
        by_contra hlt
        have hmN : m + 1 ≤ N := by omega
        have hlo := (norm_B_bounds hy).1
        have hδeq : δ = r (N - 1) / 2 := by
          have hN1 : 1 ≤ N := le_max_left 1 N0
          simp only [δ, r, Nat.sub_add_cancel hN1]
          rw [pow_succ']
          ring
        have hpow2 : r (N - 1) / 2 ≤ r m / 2 := by
          unfold r
          have hN1 : 1 ≤ N := le_max_left 1 N0
          have hle : m + 1 ≤ N - 1 + 1 := by omega
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) hle
          linarith
        linarith
      have hr_lt_δ : r m < δ := by
        have hle : (1 / 4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ (N + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hNm)
        have hpos : 0 < (1 / 4 : ℝ) ^ (N + 1) := by positivity
        dsimp [δ, r] at *
        linarith
      refine ⟨segment ℝ 0 (p m) ∪ B m, ?_, Or.inl (left_mem_segment ℝ 0 (p m)), Or.inr hy,
        fun w hw => ?_⟩
      · exact (convex_segment _ _).isPreconnected.union (p m) (right_mem_segment ℝ 0 (p m))
          (p_mem_B m) (convex_segment _ _).isPreconnected
      · rcases hw with h0p | hB
        · refine ⟨S1_sub_XSet m ((convex_segment (0 : E) (u m)).segment_subset (zero_mem_S1 m)
            (p_mem_S1 m) h0p), ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          rw [segment_eq_image] at h0p
          rcases h0p with ⟨t, ht, rfl⟩
          have hp_norm : ‖p m‖ = r m := by
            rw [p, norm_smul, norm_u, Real.norm_of_nonneg (r_pos m).le, mul_one]
          calc
            ‖(1 - t) • (0 : E) + t • p m‖ = t * r m := by
              rw [smul_zero, zero_add, norm_smul, hp_norm, Real.norm_of_nonneg ht.1]
            _ ≤ r m := mul_le_of_le_one_left (r_pos m).le ht.2
            _ < δ := hr_lt_δ
        · refine ⟨B_sub_XSet m hB, ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          exact (norm_B_bounds hB).2.trans_lt hr_lt_δ
  · have hx_seg : ∃ (n : ℕ) (i : Fin 4), (x : E) ∈ Seg n i := by
      rcases x.2 with ⟨n, h | h | h | h⟩
      · exact ⟨n, 0, h⟩
      · exact ⟨n, 1, h⟩
      · exact ⟨n, 2, h⟩
      · exact ⟨n, 3, h⟩
    rcases hx_seg with ⟨n, i0, hxn⟩
    have hj_ex : ∃ j ≤ 2 * n + 2, (x : E) j ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hx0
      refine ext_E fun j => ?_
      by_cases hj : j ≤ 2 * n + 2
      · exact hno j hj
      · exact Seg_coord_eq_zero i0 (by omega) hxn
    obtain ⟨j, hj_le, hj_ne⟩ := hj_ex
    obtain ⟨δ0, hδ0, havoid⟩ := exists_ball_avoiding_Seg (n + 2) x
    let δ : ℝ := min ε (min |(x : E) j| δ0)
    have hδ_pos : 0 < δ := lt_min hε (lt_min (abs_pos.mpr hj_ne) hδ0)
    refine ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ_pos, ?_,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hballU⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' (Metric.ball x δ) = XSet ∩ Metric.ball (x : E) δ := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨w, hw⟩, hwdist, rfl⟩
        exact ⟨hw, by simpa [Subtype.dist_eq] using hwdist⟩
      · rintro ⟨hy, hydist⟩
        exact ⟨⟨y, hy⟩, by simpa [Subtype.dist_eq] using hydist, rfl⟩
    rw [himg]
    refine isPreconnected_of_base (x : E) fun y ⟨hyX, hyball⟩ => ?_
    rw [Metric.mem_ball] at hyball
    have hy_seg : ∃ (m : ℕ) (i : Fin 4), y ∈ Seg m i := by
      rcases hyX with ⟨m, h | h | h | h⟩
      · exact ⟨m, 0, h⟩
      · exact ⟨m, 1, h⟩
      · exact ⟨m, 2, h⟩
      · exact ⟨m, 3, h⟩
    rcases hy_seg with ⟨m, i, hym⟩
    have hm_lt : m < n + 2 := by
      by_contra hm_ge
      have hy0 : y j = 0 := Seg_coord_eq_zero_of_lt i hj_le (by omega) hym
      have hdist := coord_sub_le_dist y x j
      rw [hy0, zero_sub, abs_neg] at hdist
      have hle_δ : δ ≤ |(x : E) j| := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hx_in : (x : E) ∈ Seg m i := by
      by_contra hx_not
      have hdisj := havoid m hm_lt i hx_not
      have hyb : y ∈ Metric.ball (x : E) δ0 :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (Metric.mem_ball.mpr hyball)
      exact Set.disjoint_left.mp hdisj hyb hym
    refine ⟨segment ℝ (x : E) y, (convex_segment _ _).isPreconnected, left_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _, fun w hw => ⟨?_, ?_⟩⟩
    · exact Seg_sub_XSet m i ((convex_Seg m i).segment_subset hx_in hym hw)
    · exact (convex_ball (x : E) δ).segment_subset (Metric.mem_ball_self hδ_pos)
        (Metric.mem_ball.mpr hyball) hw

end LocalConnectedness

end OMA.P_mo_168954

open Filter
open scoped Topology
open OMA.P_mo_168954

/-- Proof of `OMA.S_mo_168954.main` via the bridged triangle bouquet counterexample in `ℓ^∞`. -/
theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  intro hall
  have hinf : Infinite XSet := by
    refine Infinite.of_injective (fun n : ℕ => ⟨u n, u_mem_XSet n⟩) ?_
    intro m n hmn
    have heq := congrArg (fun x : XSet => (x : E) (2 * m)) hmn
    simp only [u_apply, ↓reduceIte] at heq
    by_contra hne
    have hne2 : 2 * m ≠ 2 * n := by omega
    simp [hne2] at heq
  have hconn : ConnectedSpace XSet := by
    refine @ConnectedSpace.mk XSet _ ⟨?_⟩ ⟨⟨0, zero_mem_XSet⟩⟩
    have huniv : (Subtype.val '' (Set.univ : Set XSet)) = XSet := by simp
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, huniv]
    exact isPreconnected_XSet
  have hloc : LocallyConnectedSpace XSet := locallyConnected_X
  have hnocut : ∀ x : XSet, IsConnected ({x}ᶜ : Set XSet) := by
    intro x
    refine ⟨?_, ?_⟩
    · by_cases hx0 : (x : E) = 0
      · refine ⟨⟨u 0, u_mem_XSet 0⟩, fun h => ?_⟩
        have hc := congrArg (fun y : XSet => (y : E) 0) h
        simp [hx0, u_apply] at hc
      · refine ⟨⟨0, zero_mem_XSet⟩, fun h => hx0 (congrArg Subtype.val h).symm⟩
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have himg : Subtype.val '' ({x}ᶜ : Set XSet) = XSet \ {(x : E)} := by
        ext y
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff]
        constructor
        · rintro ⟨⟨w, hw⟩, hwx, rfl⟩
          exact ⟨hw, fun h => hwx (Subtype.ext h)⟩
        · rintro ⟨hy, hyx⟩
          exact ⟨⟨y, hy⟩, fun h => hyx (congrArg Subtype.val h), rfl⟩
      rw [himg]
      by_cases hx0 : (x : E) = 0
      · rw [hx0]; exact isPreconnected_XSet_diff_zero
      · exact isPreconnected_XSet_diff_nonzero hx0
  obtain ⟨Bset, hbasis, hBprop⟩ := hall XSet hnocut
  let p0 : XSet := ⟨0, zero_mem_XSet⟩
  have hball_open : IsOpen (Metric.ball p0 (1 / 2 : ℝ)) := Metric.isOpen_ball
  obtain ⟨U, hUB, hp0U, hU_sub⟩ :=
    hbasis.exists_subset_of_mem_open (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) hball_open
  have hU_open : IsOpen U := hbasis.isOpen hUB
  obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.mp hU_open p0 hp0U
  have htend : Tendsto (fun n : ℕ => r n) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
    have h' := h.mul_const (1 / 4 : ℝ)
    rw [zero_mul] at h'
    exact h'.congr fun k => by unfold r; rw [pow_succ]
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  let n : ℕ := N + 1
  have hn1 : 1 ≤ n := by omega
  have hr_n1 : r (n - 1) < ε := hN N le_rfl
  have hr_n : r n < ε := hN n (Nat.le_succ N)
  have hcoord_cont : ∀ j : ℕ, Continuous (fun y : XSet => (y : E) j) := by
    intro j
    rw [Metric.continuous_iff]
    intro a δ hδ
    refine ⟨δ, hδ, fun b hba => ?_⟩
    rw [Real.dist_eq]
    exact (coord_sub_le_dist (b : E) (a : E) j).trans_lt (by simpa [Subtype.dist_eq] using hba)
  let O1 : Set XSet := {y : XSet | (y : E) (2 * n) ≠ 0 ∨ (y : E) (2 * n + 1) ≠ 0}
  let O2 : Set XSet := ⋃ (k : ℕ) (_ : k ≠ n),
    {y : XSet | (y : E) (2 * k) ≠ 0 ∨ (y : E) (2 * k + 1) ≠ 0}
  have hO1_open : IsOpen O1 :=
    (isOpen_ne.preimage (hcoord_cont (2 * n))).union
      (isOpen_ne.preimage (hcoord_cont (2 * n + 1)))
  have hO2_open : IsOpen O2 :=
    isOpen_iUnion fun k => isOpen_iUnion fun _ =>
      (isOpen_ne.preimage (hcoord_cont (2 * k))).union
        (isOpen_ne.preimage (hcoord_cont (2 * k + 1)))
  have hcov : Uᶜ ⊆ O1 ∪ O2 := by
    intro y hyU
    have hy0 : (y : E) ≠ 0 := fun h0 => hyU (by
      have : y = p0 := Subtype.ext h0
      subst this
      exact hp0U)
    have hne : ∃ k : ℕ, (y : E) (2 * k) ≠ 0 ∨ (y : E) (2 * k + 1) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hy0
      refine ext_E fun j => ?_
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · exact (hnone k).1
      · exact (hnone k).2
    rcases hne with ⟨k, hk⟩
    by_cases hkn : k = n
    · subst hkn; exact Or.inl hk
    · refine Or.inr ?_
      simp only [O2, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨k, hkn, hk⟩
  have hne1 : (Uᶜ ∩ O1).Nonempty := by
    refine ⟨⟨u n, u_mem_XSet n⟩, fun hmem => ?_, ?_⟩
    · have hball := hU_sub hmem
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_u] at hball
      norm_num at hball
    · simp [O1, u_apply]
  have hne2 : (Uᶜ ∩ O2).Nonempty := by
    refine ⟨⟨u 0, u_mem_XSet 0⟩, fun hmem => ?_, ?_⟩
    · have hball := hU_sub hmem
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_u] at hball
      norm_num at hball
    · simp only [O2, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨0, by omega, Or.inl (by simp [u_apply])⟩
  have hUc_pre : IsPreconnected Uᶜ := (hBprop U hUB).2
  obtain ⟨w, hwU, hw1, hw2⟩ := hUc_pre O1 O2 hO1_open hO2_open hcov hne1 hne2
  simp only [O2, Set.mem_iUnion, Set.mem_ofPred_eq] at hw2
  rcases hw2 with ⟨k, hkn, hk⟩
  rcases w.2 with ⟨m, hwm | hwm | hwm | hwm⟩
  · by_cases hmn : m = n
    · subst hmn
      rcases hk with h2k | h2k1
      · exact h2k (S1_coord_eq_zero (by omega) hwm)
      · exact h2k1 (S1_coord_eq_zero (by omega) hwm)
    · rcases hw1 with h2n | h2n1
      · exact h2n (S1_coord_eq_zero (by omega) hwm)
      · exact h2n1 (S1_coord_eq_zero (by omega) hwm)
  · by_cases hmn : m = n
    · subst hmn
      rcases hk with h2k | h2k1
      · exact h2k (S2_coord_eq_zero (by omega) (by omega) hwm)
      · exact h2k1 (S2_coord_eq_zero (by omega) (by omega) hwm)
    · rcases hw1 with h2n | h2n1
      · exact h2n (S2_coord_eq_zero (by omega) (by omega) hwm)
      · exact h2n1 (S2_coord_eq_zero (by omega) (by omega) hwm)
  · by_cases hmn : m = n
    · subst hmn
      rcases hk with h2k | h2k1
      · exact h2k (S3_coord_eq_zero (by omega) hwm)
      · exact h2k1 (S3_coord_eq_zero (by omega) hwm)
    · rcases hw1 with h2n | h2n1
      · exact h2n (S3_coord_eq_zero (by omega) hwm)
      · exact h2n1 (S3_coord_eq_zero (by omega) hwm)
  · by_cases hmn : m = n
    · subst hmn
      apply hwU
      apply hball_U
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact (norm_B_bounds hwm).2.trans_lt hr_n
    · by_cases hmn1 : m = n - 1
      · subst hmn1
        apply hwU
        apply hball_U
        rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
        exact (norm_B_bounds hwm).2.trans_lt hr_n1
      · rcases hw1 with h2n | h2n1
        · exact h2n (B_coord_eq_zero (by omega) (by omega) hwm)
        · exact h2n1 (B_coord_eq_zero (by omega) (by omega) hwm)
