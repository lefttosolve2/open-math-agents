import OMAStatements.S_mo_473307

open Filter Set Function
open scoped Topology ContDiff

namespace OMA.Mo473307Analytic

noncomputable section

private def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private def term (q : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  weight n * (1 - Real.cos (2 * Real.pi * q n * x))

private theorem weight_summable : Summable weight := by
  exact summable_geometric_of_norm_lt_one (by norm_num)

private theorem term_nonneg (q : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    0 ≤ term q n x := by
  exact mul_nonneg (by unfold weight; positivity)
    (sub_nonneg.mpr (Real.cos_le_one _))

private theorem term_le (q : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    term q n x ≤ 2 * weight n := by
  unfold term
  calc
    _ ≤ weight n * 2 := mul_le_mul_of_nonneg_left
      (by linarith [Real.neg_one_le_cos (2*Real.pi*q n*x)]) (by unfold weight; positivity)
    _ = _ := mul_comm _ _

private theorem h_summable (q : ℕ → ℕ) (x : ℝ) : Summable (fun n => term q n x) := by
  exact (weight_summable.mul_left (2 : ℝ)).of_norm_bounded (fun n => by
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg q n x)]
    exact term_le q n x)

private def transfer (q : ℕ → ℕ) (x : ℝ) : ℝ := ∑' n, term q n x

private theorem transfer_continuous (q : ℕ → ℕ) : Continuous (transfer q) := by
  unfold transfer
  apply continuous_tsum (u := fun n => 2 * weight n)
  · intro n
    unfold term
    fun_prop
  · exact weight_summable.mul_left 2
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg q n x)]
    exact term_le q n x

private theorem transfer_periodic (q : ℕ → ℕ) : Periodic (transfer q) 1 := by
  intro x
  unfold transfer
  apply tsum_congr
  intro n
  unfold term
  rw [show 2 * Real.pi * (q n : ℝ) * (x + 1) =
      2 * Real.pi * (q n : ℝ) * x + (q n : ℤ) * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi]

private theorem not_diff_transfer (q : ℕ → ℕ) (hq : ∀ n, 4 ^ n + 1 ≤ q n) :
    ¬ DifferentiableAt ℝ (transfer q) 0 := by
  intro hd
  let l := deriv (transfer q) 0
  have hl : HasDerivAt (transfer q) l 0 := hd.hasDerivAt
  let t (n : ℕ) : ℝ := (2 * q n : ℝ)⁻¹
  have hqpos (n : ℕ) : (0 : ℝ) < q n := by
    have : 0 < q n := (Nat.zero_lt_succ (4^n)).trans_le (hq n)
    exact_mod_cast this
  have htpos (n : ℕ) : 0 < t n := by dsimp [t]; exact inv_pos.mpr (mul_pos (by norm_num) (hqpos n))
  have hq4 (n : ℕ) : (4 : ℝ) ^ n ≤ q n := by
    exact_mod_cast (show 4 ^ n ≤ q n by have := hq n; omega)
  have hqinf : Tendsto (fun n => (q n : ℝ)) atTop atTop :=
    tendsto_atTop_mono hq4 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (2 * q n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith [hqpos n]) hqinf
    exact tendsto_inv_atTop_zero.comp h2
  have htr : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall htpos⟩
  have hzero : transfer q 0 = 0 := by simp [transfer, term]
  have hconv : Tendsto (fun n => (t n)⁻¹ * transfer q (t n)) atTop (𝓝 l) := by
    simpa [hzero, smul_eq_mul, Function.comp_def] using hl.tendsto_slope_zero_right.comp htr
  have hb (n : ℕ) : 4 * (2 : ℝ)^n ≤ (t n)⁻¹ * transfer q (t n) := by
    have ht : term q n (t n) = 2 * weight n := by
      unfold term t
      rw [show 2 * Real.pi * (q n : ℝ) * (2 * (q n : ℝ))⁻¹ = Real.pi by
        field_simp [(hqpos n).ne'], Real.cos_pi]
      ring
    have hlo : 2 * weight n ≤ transfer q (t n) := by
      rw [← ht]
      exact (h_summable q (t n)).le_tsum n (fun i _ => term_nonneg q i (t n))
    have hm1 := mul_le_mul_of_nonneg_right (hq4 n) (show 0 ≤ weight n by unfold weight; positivity)
    have hm2 := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 * q n by positivity)
    have he : (4 : ℝ)^n * weight n = (2 : ℝ)^n := by
      unfold weight
      rw [← mul_pow]
      norm_num
    rw [show (t n)⁻¹ = 2 * (q n : ℝ) by simp [t]]
    linarith
  have hlim := tendsto_atTop_mono hb (Tendsto.const_mul_atTop (show (0:ℝ)<4 by norm_num)
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)))
  have hlow := (tendsto_atTop.1 hlim) (l + 1)
  have hhigh := hconv.eventually_lt_const (show l < l + 1 by linarith)
  obtain ⟨n, h₁, h₂⟩ := (hlow.and hhigh).exists
  exact (not_lt_of_ge h₁) h₂

private lemma iterated_sin (m : ℕ) :
    iteratedDeriv m Real.sin = fun x => Real.sin (x + m * (Real.pi / 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have H : HasDerivAt (fun y : ℝ => Real.sin (y + m * (Real.pi / 2)))
        (Real.cos (x + m * (Real.pi / 2))) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).add_const (m * (Real.pi / 2))).sin
    rw [H.deriv, ← Real.sin_add_pi_div_two]
    congr 1
    push_cast
    ring

private theorem smooth_shift (α : ℝ) (q : ℕ → ℕ) (p : ℕ → ℤ)
    (hq : ∀ n, 1 ≤ q n)
    (hclose : ∀ n, |α - (p n : ℝ) / q n| < 1 / (q n : ℝ) ^ (n+3)) :
    ContDiff ℝ ∞ (fun x => transfer q (x+α) - transfer q x) := by
  let a (n : ℕ) : ℝ := 2 * Real.pi * q n
  let b (n : ℕ) : ℝ := Real.pi * q n * α
  let c (n : ℕ) : ℝ := 2 * weight n * Real.sin (b n)
  let F (n : ℕ) (x : ℝ) := c n * Real.sin (a n * x + b n)
  have hq1 (n : ℕ) : (1 : ℝ) ≤ q n := by exact_mod_cast hq n
  have hqpos (n : ℕ) : (0 : ℝ) < q n := by linarith [hq1 n]
  have hEq (n : ℕ) (x : ℝ) : term q n (x+α) - term q n x = F n x := by
    have ht (u v : ℝ) : Real.cos u - Real.cos (u+2*v) =
        2 * Real.sin v * Real.sin (u+v) := by
      calc
        _ = Real.cos ((u+v)-v) - Real.cos ((u+v)+v) := by
          congr 1 <;> congr 1 <;> ring
        _ = _ := by simp only [Real.cos_sub, Real.cos_add]; ring
    unfold term F c a b
    rw [show 2 * Real.pi * (q n : ℝ) * (x + α) =
      2 * Real.pi * (q n : ℝ) * x + 2 * (Real.pi * q n * α) by ring]
    calc
      _ = weight n * (Real.cos (2*Real.pi*q n*x) -
          Real.cos (2*Real.pi*q n*x + 2*(Real.pi*q n*α))) := by ring
      _ = _ := by rw [ht]; ring
  have hsumEq : (fun x => transfer q (x+α) - transfer q x) = fun x => ∑' i, F i x := by
    funext x
    unfold transfer
    rw [← (h_summable q (x+α)).tsum_sub (h_summable q x)]
    apply tsum_congr
    intro n
    exact hEq n x
  rw [hsumEq]
  have hS (n : ℕ) : |Real.sin (b n)| ≤ Real.pi / (q n : ℝ) ^ (n+2) := by
    have h := hclose n
    have he : |b n - (p n : ℝ) * Real.pi| =
        (q n : ℝ) * Real.pi * |α - (p n : ℝ) / q n| := by
      rw [← abs_of_pos (mul_pos (hqpos n) Real.pi_pos), ← abs_mul]
      congr 1
      dsimp [b]
      field_simp [(hqpos n).ne']
    have hsin : |Real.sin (b n)| = |Real.sin (b n - (p n : ℝ) * Real.pi)| := by
      conv_lhs => rw [show b n = (b n - (p n : ℝ) * Real.pi) + (p n : ℝ) * Real.pi by ring]
      have hn : |(-1 : ℝ) ^ p n| = 1 := by
        rw [← Real.norm_eq_abs, norm_zpow]
        simp
      rw [Real.sin_add_int_mul_pi, abs_mul, hn, one_mul]
    rw [hsin]
    apply (Real.abs_sin_le_abs).trans
    rw [he]
    have H := mul_lt_mul_of_pos_left h (mul_pos (hqpos n) Real.pi_pos)
    apply H.le.trans_eq
    rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
    field_simp [(hqpos n).ne']
  apply contDiff_tsum_of_eventually (N := ⊤) (v := fun m n => (2 * Real.pi)^(m+1) * weight n)
  · intro n
    dsimp [F]
    fun_prop
  · intro m _
    exact weight_summable.mul_left _
  · intro m _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop m] with n hn x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hs : ContDiff ℝ m (fun y => Real.sin (y + b n)) := by fun_prop
    rw [show F n = (fun y => c n * Real.sin (a n * y + b n)) by rfl,
      iteratedDeriv_const_mul_field (c n) (fun y => Real.sin (a n * y + b n)),
      iteratedDeriv_comp_const_mul hs (a n), iteratedDeriv_comp_add_const, iterated_sin]
    change ‖c n * (a n ^ m * Real.sin (a n*x + b n + m * (Real.pi/2)))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul (a n ^ m)]
    have hB : |Real.sin (a n*x + b n + m * (Real.pi/2))| ≤ 1 :=
      abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    have hc : |c n| ≤ (2 * Real.pi) * weight n / (q n : ℝ) ^ (n+2) := by
      dsimp [c]
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * weight n by unfold weight; positivity)]
      have H := mul_le_mul_of_nonneg_left (hS n)
        (show 0 ≤ 2 * weight n by unfold weight; positivity)
      exact H.trans_eq (by simp only [div_eq_mul_inv]; ring)
    have ha0 : 0 ≤ a n := by dsimp [a]; positivity
    have hpow : (q n : ℝ)^m ≤ (q n : ℝ)^(n+2) :=
      pow_le_pow_right₀ (hq1 n) (by omega)
    calc
      _ ≤ |c n| * (a n ^ m) := by
        rw [abs_of_nonneg (pow_nonneg ha0 _)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg (c n))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (pow_nonneg ha0 m)
      _ ≤ (2 * Real.pi * weight n / (q n : ℝ)^(n+2)) * a n^m :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg ha0 _)
      _ ≤ (2 * Real.pi)^(m+1) * weight n := by
        dsimp [a]
        rw [mul_pow, pow_succ (2 * Real.pi) m]
        have hp : 0 < (q n : ℝ)^(n+2) := pow_pos (hqpos n) _
        calc
          _ = ((2 * Real.pi)^m * (2 * Real.pi) * weight n) *
              ((q n : ℝ)^m / (q n : ℝ)^(n+2)) := by ring
          _ ≤ _ := by
            have hd := (div_le_one hp).2 hpow
            simpa using mul_le_mul_of_nonneg_left hd
              (show 0 ≤ (2 * Real.pi)^m * (2 * Real.pi) * weight n by unfold weight; positivity)

theorem exists_transfer :
    ∃ α : ℝ, Irrational α ∧ ∃ h : ℝ → ℝ,
      Periodic h 1 ∧ Continuous h ∧ ContDiff ℝ ∞ (fun x => h (x+α) - h x) ∧
        ¬ DifferentiableAt ℝ h 0 := by
  let α := liouvilleNumber 10
  have ha : Liouville α := liouville_liouvilleNumber (by norm_num)
  have H : ∀ n : ℕ, ∃ q : ℕ, ∃ p : ℤ, 4^n+1 ≤ q ∧
      |α - (p : ℝ) / q| < 1 / (q : ℝ) ^ (n+3) := by
    intro n
    obtain ⟨q, hq, p, _, hp⟩ :=
      ((eventually_ge_atTop (4^n+1)).and_frequently (ha.frequently_exists_num (n+3))).exists
    exact ⟨q, p, hq, hp⟩
  choose q p hq hclose using H
  exact ⟨α, ha.irrational, transfer q, transfer_periodic q, transfer_continuous q,
    smooth_shift α q p (fun n => Nat.succ_le_of_lt ((Nat.zero_lt_succ (4^n)).trans_le (hq n))) hclose, not_diff_transfer q hq⟩

end

end OMA.Mo473307Analytic

namespace OMA.Mo473307Geometry

open Set Filter Topology
open scoped ContDiff

open OMA.S_mo_473307

private lemma dense_good_shifts {α : ℝ} (hα : Irrational α)
    {h : ℝ → ℝ} (hp : Function.Periodic h 1)
    (hg : ContDiff ℝ ∞ (fun x => h (x + α) - h x)) :
    Dense {d : ℝ | ∀ x, DifferentiableAt ℝ h (x + d) ↔ DifferentiableAt ℝ h x} := by
  let G : AddSubgroup ℝ := {
    carrier := {d | ∀ x, DifferentiableAt ℝ h (x + d) ↔ DifferentiableAt ℝ h x}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb x
      rw [← add_assoc, hb (x + a), ha x]
    neg_mem' := by
      intro a ha x
      have e := (ha (x + -a)).symm
      simpa only [neg_add_cancel_right] using e
  }
  have hdα : α ∈ G := by
    intro x
    rw [← differentiableAt_comp_add_const]
    have gd : DifferentiableAt ℝ (fun y => h (y + α) - h y) x :=
      (hg.differentiable (by simp)) x
    constructor
    · intro hh
      have e : (fun y => h (y + α) - (h (y + α) - h y)) = h := by
        funext y
        ring
      rw [← e]
      exact hh.sub gd
    · intro hh
      have e : (fun y => h (y + α) - h y + h y) = fun y => h (y + α) := by
        funext y
        ring
      rw [← e]
      exact gd.add hh
  have hd1 : (1 : ℝ) ∈ G := by
    intro x
    rw [← differentiableAt_comp_add_const, show (fun y => h (y + 1)) = h from funext hp]
  refine ((dense_addSubgroupClosure_pair_iff (a := α) (b := (1 : ℝ))).2
    (by simpa using hα)).mono ?_
  exact (AddSubgroup.closure_le G).2 (pair_subset_iff.2 ⟨hdα, hd1⟩)

private lemma no_diff_open {h : ℝ → ℝ}
    (hdense : Dense {d : ℝ | ∀ x, DifferentiableAt ℝ h (x + d) ↔ DifferentiableAt ℝ h x})
    (hzero : ¬ DifferentiableAt ℝ h 0) {U : Set ℝ} (hU : IsOpen U) (hUn : U.Nonempty)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ h x) : False := by
  obtain ⟨x, hxU, hx⟩ := hdense.inter_open_nonempty U hU hUn
  exact hzero ((by simpa only [zero_add] using hx 0 : DifferentiableAt ℝ h x ↔
    DifferentiableAt ℝ h 0).mp (hd x hxU))

private lemma no_smooth_graph {h : ℝ → ℝ} {a b c : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo a b))
    (heq : ∀ t ∈ Ioo a b, (γ t).2 = c + h (γ t).1)
    (hlocal : ∀ U : Set ℝ, IsOpen U → U.Nonempty →
      (∀ x ∈ U, DifferentiableAt ℝ h x) → False) :
    ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, γ t = γ u := by
  intro t ht u hu
  by_contra hne
  let x : ℝ → ℝ := fun s => (γ s).1
  let y : ℝ → ℝ := fun s => (γ s).2
  have hx : ContDiffOn ℝ 1 x (Ioo a b) := contDiff_fst.contDiffOn.comp hγ (mapsTo_univ _ _)
  have hy : ContDiffOn ℝ 1 y (Ioo a b) := contDiff_snd.contDiffOn.comp hγ (mapsTo_univ _ _)
  have hxne : x t ≠ x u := by
    intro he
    apply hne
    exact Prod.ext he (by rw [heq t ht, heq u hu]; exact congrArg (fun w => c + h w) he)
  have step : ∀ r s : ℝ, r ∈ Ioo a b → s ∈ Ioo a b → r < s → x r ≠ x s →
      ∃ q ∈ Ioo a b, deriv x q ≠ 0 := by
    intro r s hr hs hrs hne'
    have hIcc : Icc r s ⊆ Ioo a b := fun z hz =>
      ⟨lt_of_lt_of_le hr.1 hz.1, lt_of_le_of_lt hz.2 hs.2⟩
    obtain ⟨q, hq, he⟩ := exists_deriv_eq_slope x hrs
      (hx.continuousOn.mono hIcc)
      ((hx.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hIcc))
    exact ⟨q, hIcc (Ioo_subset_Icc_self hq),
      he ▸ div_ne_zero (sub_ne_zero.mpr hne'.symm) (sub_ne_zero.mpr hrs.ne')⟩
  obtain ⟨q, hq, hqne⟩ : ∃ q ∈ Ioo a b, deriv x q ≠ 0 := by
    rcases lt_trichotomy t u with h | h | h
    · exact step t u ht hu h hxne
    · exact (hxne (congrArg x h)).elim
    · exact step u t hu ht h hxne.symm
  let I := Ioo a b ∩ (deriv x) ⁻¹' ({0}ᶜ : Set ℝ)
  have hIo : IsOpen I :=
    (hx.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).isOpen_inter_preimage
      isOpen_Ioo isClosed_singleton.isOpen_compl
  have hqI : q ∈ I := ⟨hq, hqne⟩
  have hstrict (z : ℝ) (hz : z ∈ I) : HasStrictDerivAt x (deriv x z) z :=
    (hx.contDiffAt (isOpen_Ioo.mem_nhds hz.1)).hasStrictDerivAt
    (by norm_num)
  have hxp : IsOpen (x '' I) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z, hz, rfl⟩
    rw [← (hstrict z hz).map_nhds_eq hz.2]
    exact Filter.mem_map.mpr (Filter.mem_of_superset (hIo.mem_nhds hz)
      fun p hp => mem_image_of_mem _ hp)
  refine hlocal (x '' I) hxp ⟨x q, mem_image_of_mem _ hqI⟩ ?_
  rintro w ⟨z, hz, rfl⟩
  have hyz := (hy.contDiffAt (isOpen_Ioo.mem_nhds hz.1)).differentiableAt (by norm_num)
  let D := (hstrict z hz).hasStrictFDerivAt_equiv hz.2
  let l := D.localInverse _ _ _
  have hinv : DifferentiableAt ℝ l (x z) := D.to_localInverse.differentiableAt
  have hlz : l (x z) = z := D.localInverse_apply_image
  have hcomp : DifferentiableAt ℝ (fun w => y (l w) - c) (x z) := by
    apply DifferentiableAt.sub _ (differentiableAt_const _)
    have hyz' : DifferentiableAt ℝ y (l (x z)) := by rw [hlz]; exact hyz
    exact hyz'.comp (x z) hinv
  apply hcomp.congr_of_eventuallyEq
  have hev : ∀ᶠ p in 𝓝 z, h (x p) = y (l (x p)) - c := by
    filter_upwards [isOpen_Ioo.mem_nhds hz.1, D.eventually_left_inverse] with p hp hleft
    rw [show l (x p) = p from hleft]
    change h (γ p).1 = (γ p).2 - c
    rw [heq p hp]
    ring
  have hmm : ∀ᶠ w in map x (𝓝 z), h w = y (l w) - c := Filter.eventually_map.mpr hev
  rwa [(hstrict z hz).map_nhds_eq hz.2] at hmm

private def shear (d : Base → ℝ) (hd : Continuous d) : Cylinder ≃ₜ Cylinder where
  toFun z := (z.1, z.2 + d z.1)
  invFun z := (z.1, z.2 - d z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hd.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hd.comp continuous_fst))

private def rotation (α : ℝ) : Cylinder ≃ₜ Cylinder where
  toFun z := (z.1 + α, z.2)
  invFun z := (z.1 - α, z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk continuous_snd

theorem from_transfer_function (α : ℝ) (hα : Irrational α) (h : ℝ → ℝ)
    (hp : Function.Periodic h 1) (hc : Continuous h)
    (hg : ContDiff ℝ ∞ (fun x => h (x + α) - h x))
    (hzero : ¬ DifferentiableAt ℝ h 0) : Target := by
  let d : Base → ℝ := hp.lift
  have hd_coe (x : ℝ) : d (x : Base) = h x := hp.lift_coe x
  have hd : Continuous d := by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    convert hc using 1
    exact funext hd_coe
  let H := shear d hd
  let R := rotation α
  let F := (H.symm.trans R).trans H
  refine ⟨F, H, ?_, ?_, ?_⟩
  · refine ⟨fun z => (z.1 + α, z.2 + (h (z.1 + α) - h z.1)), ?_, ?_⟩
    · exact (contDiff_fst.add contDiff_const).prodMk
        (contDiff_snd.add (hg.comp contDiff_fst))
    · intro z
      apply Prod.ext
      · rfl
      · change z.2 + (h (z.1 + α) - h z.1) = z.2 - d z.1 + d (z.1 + (α : Base))
        rw [← AddCircle.coe_add, hd_coe, hd_coe]
        ring
  · refine ⟨fun z => (z.1 - α, z.2 - (h (z.1 - α + α) - h (z.1 - α))), ?_, ?_⟩
    · exact (contDiff_fst.sub contDiff_const).prodMk
        (contDiff_snd.sub (hg.comp (contDiff_fst.sub contDiff_const)))
    · intro z
      apply Prod.ext
      · rfl
      · change z.2 - (h (z.1 - α + α) - h (z.1 - α)) =
          z.2 - d z.1 + d (z.1 - (α : Base))
        rw [sub_add_cancel, ← AddCircle.coe_sub, hd_coe, hd_coe]
        ring
  · intro p
    let b := H.symm p
    let o0 : ℕ → Cylinder := fun n => (b.1 + n • (α : Base), b.2)
    let o : ℕ → Cylinder := H ∘ o0
    have hO : IsOrbit F p o := by
      constructor
      · change H (b.1 + (0 : ℕ) • (α : Base), b.2) = p
        simp [b]
      · intro n
        change H (R (H.symm (H (o0 n)))) = H (o0 (n + 1))
        rw [H.symm_apply_apply]
        congr 1
        apply Prod.ext
        · change b.1 + n • (α : Base) + α = b.1 + (n + 1) • (α : Base)
          simp [add_nsmul, add_assoc]
        · rfl
    have hrot : DenseRange (fun n : ℕ => n • (α : Base)) :=
      denseRange_zsmul_iff_nsmul.mp
        (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hα))
    have hrot' : DenseRange (fun n : ℕ => b.1 + n • (α : Base)) := by
      have hh := (Homeomorph.addLeft b.1).image_closure (range (fun n : ℕ => n • (α : Base)))
      rw [hrot.closure_range, image_univ,
        (Homeomorph.addLeft b.1).surjective.range_eq, ← range_comp] at hh
      exact dense_iff_closure_eq.mpr hh.symm
    have enum : closure (range o0) = univ ×ˢ {b.2} := by
      let g : Base → Cylinder := fun w => (w, b.2)
      have hgc : Continuous g := continuous_id.prodMk continuous_const
      have he : range o0 = g '' range (fun n : ℕ => b.1 + n • (α : Base)) := by
        rw [← range_comp]
        rfl
      have hgu : univ ×ˢ {b.2} = g '' univ := by
        ext ⟨x, y⟩
        simp [g, eq_comm]
      apply subset_antisymm
      · have heq : univ ×ˢ {b.2} = {z : Cylinder | z.2 = b.2} := by ext; simp
        rw [heq]
        exact closure_minimal (by rintro _ ⟨n, rfl⟩; rfl)
          (isClosed_eq continuous_snd continuous_const)
      · rw [hgu, he, ← hrot'.closure_range]
        exact image_closure_subset_closure_image hgc
    have hclosure : closure (range o) = H '' (univ ×ˢ {b.2}) := by
      rw [show range o = H '' range o0 by rw [← range_comp],
        ← H.image_closure, enum]
    refine ⟨o, hO, hclosure, ?_⟩
    intro a b' γ hγ hmaps
    refine no_smooth_graph (h := h) (c := b.2) hγ ?_ ?_
    · intro t ht
      have hm := hmaps ht
      rw [hclosure] at hm
      obtain ⟨w, hw, he⟩ := hm
      have hw1 : w.1 = ((γ t).1 : Base) := congrArg Prod.fst he
      have hw2 : w.2 = b.2 := hw.2
      have hy := congrArg Prod.snd he
      change w.2 + d w.1 = (γ t).2 at hy
      rw [hw1, hw2, hd_coe] at hy
      exact hy.symm
    · intro U hU hUn hUd
      exact no_diff_open (dense_good_shifts hα hp hg) hzero hU hUn hUd

end OMA.Mo473307Geometry


/-- The example is the Liouville skew product on the cylinder. -/
theorem OMA.solution : type_of% @OMA.S_mo_473307.main := by
  obtain ⟨α, hα, h, hp, hc, hg, hzero⟩ := OMA.Mo473307Analytic.exists_transfer
  exact OMA.Mo473307Geometry.from_transfer_function α hα h hp hc hg hzero
