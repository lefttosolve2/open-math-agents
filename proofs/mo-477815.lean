import OMAStatements.S_mo_477815

open scoped BigOperators
open OMA.S_mo_477815

namespace OMA.QuadraticInequations

lemma positive_dot_of_no_relation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι → ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ j, (∑ i, w i * row i j) = 0) → False) :
    ∃ v : ι → ℝ, ∀ i, 0 < ∑ j, row i j * v j := by
  classical
  have hout : (0 : ι → ℝ) ∉ convexHull ℝ (Set.range row) := by
    rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨t, w, hw, hsum, hcomb⟩
    rw [t.affineCombination_eq_linear_combination row w hsum] at hcomb
    let weights : ι → ℝ := fun i => if i ∈ t then w i else 0
    refine h weights (fun i => by by_cases hi : i ∈ t <;> simp [weights, hi, hw]) ?_ ?_
    · simpa [weights, ← Finset.sum_filter] using hsum
    · intro j
      have hj := congrFun hcomb j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      simpa [weights, ite_mul, ← Finset.sum_filter] using hj
  obtain ⟨f, c, hc, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((Set.finite_range row).isCompact_convexHull ℝ).isClosed hout
  refine ⟨fun j => f (Pi.single j 1), fun i => ?_⟩
  have hi := hc.trans (hf (row i) (subset_convexHull ℝ _ (Set.mem_range_self i)))
  have hrow : (∑ j, row i j • Pi.single j (1 : ℝ)) = row i := by
    calc
      _ = ∑ j, Pi.single j (row i j) :=
        Finset.sum_congr rfl fun j _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      _ = row i := LinearMap.sum_single_apply (fun _ : ι => ℝ) (row i)
  have hdot : f (row i) = ∑ j, row i j * f (Pi.single j 1) := by
    conv_lhs => rw [← hrow]
    simp only [map_sum, map_smul, smul_eq_mul]
  simpa only [map_zero, hdot] using hi

lemma exists_log_direction {n : ℕ} [Nonempty (Fin n)]
    {d : Fin n → ℕ} {B : Fin n → Fin n → ℕ} {s : Fin n → ℝ}
    (hconn : ∀ i j, Relation.ReflTransGen (fun k l => 0 < B k l) i j)
    (hs : feasible d B s) :
    ∃ v : Fin n → ℝ, ∀ i, (∑ j, (B i j : ℝ) * v j) < (d i : ℝ) * v i := by
  let row : Fin n → Fin n → ℝ :=
    fun i j => (if i = j then (d j : ℝ) else 0) - (B i j : ℝ)
  have hrow (w : Fin n → ℝ) (j : Fin n) :
      (∑ i, w i * row i j) = (d j : ℝ) * w j - ∑ i, (B i j : ℝ) * w i := by
    simp [row, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_comm]
  obtain ⟨v, hv⟩ := positive_dot_of_no_relation row (fun w hw hsum hann => by
    have heq (j : Fin n) : (d j : ℝ) * w j = ∑ i, (B i j : ℝ) * w i := by
      apply sub_eq_zero.mp
      rw [← hrow, hann]
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra! hn
      have hz : (∑ i, w i) = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hn i) (hw i)
      rw [hsum] at hz
      exact one_ne_zero hz
    have hstep {j k : Fin n} (hj : 0 < w j) (hjk : 0 < B j k) : 0 < w k := by
      by_contra! hk
      have hterm : (B j k : ℝ) * w j ≤ ∑ l, (B l k : ℝ) * w l :=
        Finset.single_le_sum (f := fun l => (B l k : ℝ) * w l)
          (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hw l)) (Finset.mem_univ j)
      rw [← heq, le_antisymm hk (hw k), mul_zero] at hterm
      exact (not_lt_of_ge hterm) (mul_pos (Nat.cast_pos.mpr hjk) hj)
    have hwpos (j : Fin n) : 0 < w j := by
      induction hconn i j with
      | refl => exact hi
      | tail _ hlast ih => exact hstep ih hlast
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ
      (fun j => w j / s j) Finset.univ_nonempty
    let r := w k / s k
    have hr : 0 < r := div_pos (hwpos k) (hs k).1
    have hre : r * s k = w k := div_mul_cancel₀ _ (hs k).1.ne'
    have hmin (j : Fin n) : r * s j ≤ w j :=
      (le_div_iff₀ (hs j).1).mp (hk j (Finset.mem_univ j))
    have hle : r * (∑ j, (B j k : ℝ) * s j) ≤ ∑ j, (B j k : ℝ) * w j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc, mul_comm r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmin j) (Nat.cast_nonneg _)
    apply (lt_irrefl ((d k : ℝ) * w k))
    calc
      (d k : ℝ) * w k = r * ((d k : ℝ) * s k) := by rw [← hre]; ring
      _ < r * (∑ j, (B j k : ℝ) * s j) := mul_lt_mul_of_pos_left (hs k).2 hr
      _ ≤ ∑ j, (B j k : ℝ) * w j := hle
      _ = _ := (heq k).symm)
  refine ⟨v, fun i => sub_pos.mp ?_⟩
  simpa [row, sub_mul, Finset.sum_sub_distrib, ite_mul] using hv i

lemma realize_scaled_slack {n : ℕ} [Nonempty (Fin n)]
    {d : Fin n → ℕ} {B : Fin n → Fin n → ℕ} {a s u : Fin n → ℝ}
    (hd : ∀ i, d i = 1 ∨ d i = 2) (ha : ∀ i, 0 < a i) (hs : feasible d B s)
    (hu : ∀ i, 0 < u i) (hstrict : ∀ i, (∏ j, u j ^ B i j) < u i ^ d i) :
    ∃ x, (∀ i, 0 < x i) ∧ feasible d B (slack d B a x) := by
  classical
  let product (x : Fin n → ℝ) (i : Fin n) := ∏ j, x j ^ B i j
  let weight (i : Fin n) := s i / a i
  have hweight i : 0 < weight i := div_pos (hs i).1 (ha i)
  let ratio (i : Fin n) := (u i ^ d i - product u i) / weight i
  have hratio i : 0 < ratio i := div_pos (sub_pos.mpr (hstrict i)) (hweight i)
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  let scale := ratio k
  have hscale : 0 < scale := hratio k
  let target (x : Fin n → ℝ) (i : Fin n) := scale * weight i + product x i
  let update (x : Fin n → ℝ) (i : Fin n) :=
    if d i = 1 then target x i else Real.sqrt (target x i)
  have htarget_mono {x y : Fin n → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (i : Fin n) :
      target x i ≤ target y i := by
    exact add_le_add le_rfl (Finset.prod_le_prod
      (fun j _ => pow_nonneg (hx j) _) (fun j _ => pow_le_pow_left₀ (hx j) (hxy j) _))
  have htarget_pos {x : Fin n → ℝ} (hx : 0 ≤ x) (i : Fin n) : 0 < target x i :=
    add_pos_of_pos_of_nonneg (mul_pos hscale (hweight i))
      (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)
  have htarget_upper (i : Fin n) : target u i ≤ u i ^ d i := by
    have hi := (le_div_iff₀ (hweight i)).mp (hmin i (Finset.mem_univ i))
    change scale * weight i ≤ u i ^ d i - product u i at hi
    exact le_sub_iff_add_le.mp hi
  have hupdate_pos {x : Fin n → ℝ} (hx : 0 ≤ x) (i : Fin n) : 0 < update x i := by
    by_cases hi : d i = 1
    · simpa only [update, if_pos hi] using htarget_pos hx i
    · simpa only [update, if_neg hi] using Real.sqrt_pos.2 (htarget_pos hx i)
  have hupdate_mono {x y : Fin n → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      update x ≤ update y := by
    intro i
    by_cases hi : d i = 1
    · simpa only [update, if_pos hi] using htarget_mono hx hxy i
    · simpa only [update, if_neg hi] using Real.sqrt_le_sqrt (htarget_mono hx hxy i)
  have hupdate_upper : update u ≤ u := by
    intro i
    change update u i ≤ u i
    rcases hd i with h | h
    · simpa [update, h] using htarget_upper i
    · have ht : target u i ≤ u i ^ 2 := by simpa only [h] using htarget_upper i
      simpa [update, h] using Real.sqrt_le_iff.mpr ⟨(hu i).le, ht⟩
  have : Fact ((0 : Fin n → ℝ) ≤ u) := ⟨fun i => (hu i).le⟩
  let F : Set.Icc (0 : Fin n → ℝ) u →o Set.Icc (0 : Fin n → ℝ) u :=
    { toFun := fun x => ⟨update x, fun i => (hupdate_pos x.2.1 i).le,
        (hupdate_mono x.2.1 x.2.2).trans hupdate_upper⟩
      monotone' := fun x y hxy => hupdate_mono x.2.1 hxy }
  let x : Fin n → ℝ := F.lfp.val
  have hx : 0 ≤ x := F.lfp.2.1
  have hfixed (i : Fin n) : update x i = x i :=
    congrArg (fun z : Set.Icc (0 : Fin n → ℝ) u => z.val i) F.map_lfp
  have hpower (i : Fin n) : x i ^ d i = target x i := by
    rw [← hfixed i]
    rcases hd i with h | h
    · simp [update, h]
    · simpa [update, h] using Real.sq_sqrt (htarget_pos hx i).le
  have hslack : slack d B a x = fun i => scale * s i := by
    funext i
    unfold slack
    rw [hpower i]
    change a i * (scale * (s i / a i) + product x i - product x i) = scale * s i
    rw [add_sub_cancel_right, mul_left_comm, mul_div_cancel₀ _ (ha i).ne']
  refine ⟨x, fun i => hfixed i ▸ hupdate_pos hx i, ?_⟩
  rw [hslack]
  intro i
  refine ⟨mul_pos hscale (hs i).1, ?_⟩
  calc
    (d i : ℝ) * (scale * s i) = scale * ((d i : ℝ) * s i) := by ring
    _ < scale * (∑ j, (B j i : ℝ) * s j) := mul_lt_mul_of_pos_left (hs i).2 hscale
    _ = ∑ j, (B j i : ℝ) * (scale * s j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

end OMA.QuadraticInequations

theorem OMA.solution : type_of% @OMA.S_mo_477815.main := by
  intro n d B a hadm ha hfeasible
  cases n with
  | zero =>
      exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n =>
      obtain ⟨s, hs⟩ := hfeasible
      have hd (i : Fin (n + 1)) : d i = 1 ∨ d i = 2 :=
        ((hadm.1 i).2).imp And.left And.left
      obtain ⟨v, hv⟩ := OMA.QuadraticInequations.exists_log_direction hadm.2 hs
      refine OMA.QuadraticInequations.realize_scaled_slack (u := fun i => Real.exp (v i))
        hd ha hs (fun i => Real.exp_pos (v i)) (fun i => ?_)
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      exact Real.exp_lt_exp.mpr (hv i)
