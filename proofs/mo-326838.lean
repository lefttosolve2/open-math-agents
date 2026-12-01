import OMAStatements.S_mo_326838
import Mathlib

/-!
The game in which the larger integer wins, on `ℓ¹`.  Let `Δ ⊆ ℓ¹` be the probability vectors: closed,
convex, bounded, and not compact (`e_n` has no convergent subsequence, since a limit would have
all coordinates `0` and total mass `1`).  Put `s(i,j) = 1` if `i < j`, `-1` if `j < i`, `0` else,
`d_i(y) = ∑_j y_j s(i,j)` and `f(x,y) = ∑_i x_i d_i(y)`, bilinear with `|f(x,y)| ≤ ‖x‖ ‖y‖`.
For each `x ∈ Δ`, `f(x, e_J) ≥ 2 ∑_{i<J} x_i - 1 → 1`, so `inf_x sup_y f ≥ 1`; for each `y ∈ Δ`,
`f(e_I, y) ≤ 1 - 2 ∑_{j<I} y_j → -1`, so `sup_y inf_x f ≤ -1`.
-/

namespace OMA.S_mo_326838.Proof

open Filter Topology

abbrev L1 := lp (fun _ : ℕ => ℝ) 1

theorem abs_summable (x : L1) : Summable fun i => |x i| := by
  have := (lp.memℓp x).summable (by norm_num : 0 < (1 : ENNReal).toReal)
  simpa using this

theorem tsum_abs (x : L1) : ∑' i, |x i| = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp

theorem summable_mul_bdd (x : L1) (c : ℕ → ℝ) (C : ℝ) (hc : ∀ i, |c i| ≤ C) :
    Summable fun i => x i * c i := by
  apply Summable.of_norm_bounded (g := fun i => C * |x i|) ((abs_summable x).mul_left C)
  intro i
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

theorem abs_tsum_mul_le (x : L1) (c : ℕ → ℝ) (C : ℝ) (hc : ∀ i, |c i| ≤ C) :
    |∑' i, x i * c i| ≤ C * ‖x‖ := by
  rw [← tsum_abs x, ← tsum_mul_left]
  calc |∑' i, x i * c i| ≤ ∑' i, |x i * c i| := by
        have := norm_tsum_le_tsum_norm (summable_mul_bdd x c C hc).norm
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' i, C * |x i| := by
        apply Summable.tsum_le_tsum _ (summable_mul_bdd x c C hc).abs
          ((abs_summable x).mul_left C)
        intro i
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

def s (i j : ℕ) : ℝ := if i < j then 1 else if j < i then -1 else 0

theorem abs_s (i j : ℕ) : |s i j| ≤ 1 := by
  unfold s; split_ifs <;> norm_num

noncomputable def d (y : L1) (i : ℕ) : ℝ := ∑' j, y j * s i j

theorem abs_d (y : L1) (i : ℕ) : |d y i| ≤ ‖y‖ := by
  have := abs_tsum_mul_le y (s i) 1 (abs_s i)
  rw [one_mul] at this
  exact this

theorem d_add (y y' : L1) (i : ℕ) : d (y + y') i = d y i + d y' i := by
  unfold d
  rw [← Summable.tsum_add (summable_mul_bdd y _ 1 (abs_s i)) (summable_mul_bdd y' _ 1 (abs_s i))]
  congr 1; funext j
  rw [lp.coeFn_add, Pi.add_apply, add_mul]

theorem d_smul (c : ℝ) (y : L1) (i : ℕ) : d (c • y) i = c * d y i := by
  unfold d
  rw [← tsum_mul_left]
  congr 1; funext j
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

noncomputable def F (x y : L1) : ℝ := ∑' i, x i * d y i

theorem abs_F (x y : L1) : |F x y| ≤ ‖y‖ * ‖x‖ := abs_tsum_mul_le x (d y) ‖y‖ (abs_d y)

noncomputable def Lx (x : L1) : L1 →ₗ[ℝ] ℝ where
  toFun y := F x y
  map_add' y y' := by
    unfold F
    rw [← Summable.tsum_add (summable_mul_bdd x _ _ (abs_d y)) (summable_mul_bdd x _ _ (abs_d y'))]
    congr 1; funext i
    rw [d_add, mul_add]
  map_smul' c y := by
    unfold F
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    congr 1; funext i
    rw [d_smul]; ring

noncomputable def Ly (y : L1) : L1 →ₗ[ℝ] ℝ where
  toFun x := F x y
  map_add' x x' := by
    unfold F
    rw [← Summable.tsum_add (summable_mul_bdd x _ _ (abs_d y)) (summable_mul_bdd x' _ _ (abs_d y))]
    congr 1; funext i
    rw [lp.coeFn_add, Pi.add_apply, add_mul]
  map_smul' c x := by
    unfold F
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    congr 1; funext i
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem Lx_cont (x : L1) : Continuous (Lx x) := by
  apply AddMonoidHomClass.continuous_of_bound (Lx x) ‖x‖
  intro y
  rw [Real.norm_eq_abs, mul_comm]
  exact abs_F x y

theorem Ly_cont (y : L1) : Continuous (Ly y) := by
  apply AddMonoidHomClass.continuous_of_bound (Ly y) ‖y‖
  intro x
  rw [Real.norm_eq_abs]
  exact abs_F x y

/-- The total-mass functional. -/
noncomputable def T : L1 →ₗ[ℝ] ℝ where
  toFun x := ∑' i, x i * 1
  map_add' x x' := by
    rw [← Summable.tsum_add (summable_mul_bdd x _ 1 (fun _ => by norm_num))
      (summable_mul_bdd x' _ 1 (fun _ => by norm_num))]
    congr 1; funext i
    rw [lp.coeFn_add, Pi.add_apply, add_mul]
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    congr 1; funext i
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem T_cont : Continuous T := by
  apply AddMonoidHomClass.continuous_of_bound T 1
  intro x
  rw [Real.norm_eq_abs]
  exact abs_tsum_mul_le x (fun _ => 1) 1 (fun _ => by norm_num)

theorem coord_cont (i : ℕ) : Continuous fun x : L1 => x i := by
  have : (fun x : L1 => x i) = fun x : L1 => (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i) x := by
    funext x; rfl
  rw [this]
  exact ContinuousLinearMap.continuous _

def Δ : Set L1 := {x | (∀ i, 0 ≤ x i) ∧ T x = 1}

noncomputable def e (n : ℕ) : L1 := lp.single 1 n 1

theorem e_apply (n j : ℕ) : e n j = if j = n then 1 else 0 := by
  unfold e
  rw [lp.single_apply, Pi.single_apply]

theorem tsum_mul_e (c : ℕ → ℝ) (n : ℕ) : ∑' j, e n j * c j = c n := by
  rw [tsum_eq_single n]
  · rw [e_apply, if_pos rfl, one_mul]
  · intro j hj; rw [e_apply, if_neg hj, zero_mul]

theorem e_mem (n : ℕ) : e n ∈ Δ := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [e_apply]; split_ifs <;> norm_num
  · show ∑' i, e n i * 1 = 1
    exact tsum_mul_e (fun _ => 1) n

theorem T_eq (x : L1) : T x = ∑' i, x i := by
  show ∑' i, x i * 1 = _
  simp

theorem partial_tendsto (x : L1) (hx : x ∈ Δ) :
    Tendsto (fun J => ∑ i ∈ Finset.range J, x i) atTop (𝓝 1) := by
  have hs : Summable fun i => x i := (abs_summable x).of_abs
  have := hs.hasSum.tendsto_sum_nat
  rw [← T_eq, hx.2] at this
  exact this

theorem tsum_split (x : L1) (J : ℕ) :
    ∑' i, x i * (2 * (if i < J then 1 else 0) - 1) = 2 * ∑ i ∈ Finset.range J, x i - T x := by
  have hs : Summable fun i => x i := (abs_summable x).of_abs
  have h1 : Summable fun i => x i * (2 * (if i < J then 1 else 0)) :=
    summable_mul_bdd x _ 2 (fun i => by split_ifs <;> norm_num)
  have e1 : (fun i => x i * (2 * (if i < J then 1 else 0) - 1))
      = fun i => x i * (2 * (if i < J then 1 else 0)) - x i := by
    funext i; ring
  rw [e1, Summable.tsum_sub h1 hs, T_eq]
  congr 1
  rw [tsum_eq_sum (s := Finset.range J)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_pos hi]; ring
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg hi]; ring

theorem lower (x : L1) (hx : x ∈ Δ) (J : ℕ) :
    2 * ∑ i ∈ Finset.range J, x i - 1 ≤ F x (e J) := by
  have hd : ∀ i, d (e J) i = s i J := by
    intro i
    unfold d
    exact tsum_mul_e (s i) J
  unfold F
  simp only [hd]
  rw [← hx.2, ← tsum_split]
  apply Summable.tsum_le_tsum _ (summable_mul_bdd x _ 1 (fun i => by split_ifs <;> norm_num))
    (summable_mul_bdd x _ 1 (fun i => abs_s i J))
  intro i
  apply mul_le_mul_of_nonneg_left _ (hx.1 i)
  unfold s
  split_ifs <;> norm_num

theorem upper (y : L1) (hy : y ∈ Δ) (I : ℕ) :
    F (e I) y ≤ 1 - 2 * ∑ j ∈ Finset.range I, y j := by
  have hF : F (e I) y = d y I := by
    unfold F
    exact tsum_mul_e (d y) I
  rw [hF]
  unfold d
  have h := tsum_split y I
  rw [hy.2] at h
  have : ∑' j, y j * s I j ≤ ∑' j, y j * (-(2 * (if j < I then 1 else 0) - 1)) := by
    apply Summable.tsum_le_tsum _ (summable_mul_bdd y _ 1 (fun i => abs_s I i))
      (summable_mul_bdd y _ 1 (fun i => by split_ifs <;> norm_num))
    intro j
    apply mul_le_mul_of_nonneg_left _ (hy.1 j)
    unfold s
    split_ifs <;> first | omega | norm_num
  have e2 : ∑' j, y j * (-(2 * (if j < I then 1 else 0) - 1))
      = -(∑' j, y j * (2 * (if j < I then 1 else 0) - 1)) := by
    rw [← tsum_neg]; congr 1; funext j; ring
  rw [e2, h] at this
  linarith

end OMA.S_mo_326838.Proof

open Filter Topology OMA.S_mo_326838.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326838.main) := by
  intro h
  have hconv : Convex ℝ Δ := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · show 0 ≤ (a • x + b • y) i
      rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.1 i; have := hy.1 i
      positivity
    · rw [map_add, map_smul, map_smul, hx.2, hy.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
  have hclosed : IsClosed Δ := by
    have : Δ = (⋂ i, {x : L1 | 0 ≤ x i}) ∩ {x | T x = 1} := by
      ext x; simp [Δ]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (coord_cont i)).inter
      (isClosed_eq T_cont continuous_const)
  have hbdd : Bornology.IsVonNBounded ℝ Δ := by
    rw [NormedSpace.isVonNBounded_iff]
    apply (Metric.isBounded_closedBall (x := (0 : L1)) (r := 1)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, ← tsum_abs]
    have : (fun i => |x i|) = fun i => x i := by funext i; exact abs_of_nonneg (hx.1 i)
    rw [this, ← T_eq, hx.2]
  have hnc : ¬ IsCompact Δ := by
    intro hc
    obtain ⟨a, ha, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := e) e_mem
    have hzero : ∀ i, a i = 0 := by
      intro i
      have h1 := ((coord_cont i).tendsto a).comp hlim
      have h2 : ∀ᶠ k in atTop, (fun x : L1 => x i) ((e ∘ φ) k) = 0 := by
        rw [eventually_atTop]
        refine ⟨i + 1, fun k hk => ?_⟩
        simp only [Function.comp_apply]
        rw [e_apply, if_neg]
        have : k ≤ φ k := hφ.id_le k
        omega
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun k hk => hk.symm))
    have := ha.2
    rw [T_eq] at this
    simp [hzero] at this
  have key := h L1 L1 Δ Δ hconv hconv hclosed hclosed hbdd hbdd hnc hnc
    (fun x y => F x y)
    (fun x => ⟨(Lx_cont x).comp continuous_subtype_val, Lx x, fun y => rfl⟩)
    (fun y => ⟨(Ly_cont y).comp continuous_subtype_val, Ly y, fun x => rfl⟩)
  -- `inf sup ≥ 1`
  have hL : (1 : EReal) ≤ ⨅ x : Δ, ⨆ y : Δ, ((F x y : ℝ) : EReal) := by
    apply le_iInf
    intro x
    apply le_of_forall_lt
    intro c hc
    induction c using EReal.rec with
    | bot =>
      have h0 := le_iSup (fun y : Δ => ((F x y : ℝ) : EReal)) (⟨e 0, e_mem 0⟩ : Δ)
      exact lt_of_lt_of_le (EReal.bot_lt_coe (F x (e 0))) h0
    | top => exact absurd hc (by simp)
    | coe r =>
      have hr : r < 1 := by exact_mod_cast hc
      have ht := (partial_tendsto x x.2).const_mul 2 |>.sub_const 1
      norm_num at ht
      obtain ⟨J, hJ⟩ := (ht.eventually (lt_mem_nhds hr)).exists
      have h1 : (r : EReal) < ((2 * ∑ i ∈ Finset.range J, (x : L1) i - 1 : ℝ) : EReal) := by
        exact_mod_cast hJ
      have h2 : ((2 * ∑ i ∈ Finset.range J, (x : L1) i - 1 : ℝ) : EReal)
          ≤ ((F x (e J) : ℝ) : EReal) := by exact_mod_cast lower x x.2 J
      have h3 := le_iSup (fun y : Δ => ((F x y : ℝ) : EReal)) (⟨e J, e_mem J⟩ : Δ)
      exact lt_of_lt_of_le h1 (h2.trans h3)
  -- `sup inf ≤ -1`
  have hR : ⨆ y : Δ, ⨅ x : Δ, ((F x y : ℝ) : EReal) ≤ -1 := by
    apply iSup_le
    intro y
    apply le_of_forall_gt
    intro c hc
    induction c using EReal.rec with
    | top =>
      have h0 := iInf_le (fun x : Δ => ((F x y : ℝ) : EReal)) (⟨e 0, e_mem 0⟩ : Δ)
      exact lt_of_le_of_lt h0 (EReal.coe_lt_top (F (e 0) y))
    | bot => exact absurd hc (by simp)
    | coe r =>
      have hc' : ((-1 : ℝ) : EReal) < (r : EReal) := by simpa using hc
      have hr : (-1 : ℝ) < r := EReal.coe_lt_coe_iff.mp hc'
      have ht := ((partial_tendsto y y.2).const_mul 2).const_sub 1
      norm_num at ht
      obtain ⟨I, hI⟩ := (ht.eventually (gt_mem_nhds hr)).exists
      have h0 := iInf_le (fun x : Δ => ((F x y : ℝ) : EReal)) (⟨e I, e_mem I⟩ : Δ)
      have h1 : ((F (e I) y : ℝ) : EReal)
          ≤ ((1 - 2 * ∑ j ∈ Finset.range I, (y : L1) j : ℝ) : EReal) := by
        exact_mod_cast upper y y.2 I
      have h2 : ((1 - 2 * ∑ j ∈ Finset.range I, (y : L1) j : ℝ) : EReal) < (r : EReal) := by
        exact_mod_cast hI
      exact lt_of_le_of_lt (h0.trans h1) h2
  rw [key] at hL
  have h11 := hL.trans hR
  have h12 : ((1 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := by simpa using h11
  have h13 := EReal.coe_le_coe_iff.mp h12
  norm_num at h13
