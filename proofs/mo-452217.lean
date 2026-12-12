import OMAStatements.S_mo_452217

open Filter Set
open scoped ENNReal Topology RealInnerProductSpace

namespace OMA.S_mo_452217

noncomputable section

private theorem q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

private theorem q_le_one (n : ℕ) : q n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

@[simp] private theorem value_a (u : H) : value u a = u.1 := rfl
@[simp] private theorem value_b (u : H) : value u b = u.2.1 := rfl
@[simp] private theorem value_leaf (u : H) (n : ℕ) :
    value u (leaf n) = u.2.2 n / q n ^ 2 := rfl

private theorem all_vertices (P : X → Prop) (ha : P a) (hb : P b)
    (hl : ∀ n, P (leaf n)) : ∀ x, P x := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact ha
  | coe k => cases k with
    | zero => exact hb
    | succ n => exact hl n

private theorem mem_sq {f : ℕ → ℝ} :
    Memℓp f 2 ↔ Summable (fun n => f n ^ 2) := by
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simp [Real.norm_eq_abs, sq_abs]

private theorem sum_q : Summable q := by
  apply summable_geometric_of_norm_lt_one
  norm_num

private theorem sum_q_sq : Summable (fun n => q n ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) sum_q
  nlinarith [q_pos n, q_le_one n, mul_nonneg (q_pos n).le (sub_nonneg.mpr (q_le_one n))]

private def Q : S := ⟨q, mem_sq.mpr sum_q_sq⟩

private theorem mem_of_bound (f : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ n, |f n| ≤ K * q n) : Memℓp f 2 := by
  rw [mem_sq]
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (sum_q_sq.mul_left (K ^ 2))
  intro n
  have h := mul_nonneg (sub_nonneg.mpr (hf n)) (add_nonneg (mul_nonneg hK (q_pos n).le) (abs_nonneg (f n)))
  simpa only [mul_pow, sq_abs] using (show |f n| ^ 2 ≤ (K * q n) ^ 2 by nlinarith only [h])

private theorem norm_le_of_pointwise {u v : S} (h : ∀ n, |u n| ≤ |v n|) :
    ‖u‖ ≤ ‖v‖ := by
  exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simpa [Real.norm_eq_abs] using h)

private def encode (f : X → ℝ) (K : ℝ) (hK : 0 ≤ K) (hf : ∀ x, |f x| ≤ K) : F := by
  let u : H := (f a, f b, ⟨fun n => q n ^ 2 * f (leaf n), mem_of_bound _ K hK (by
    intro n
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      q n ^ 2 * |f (leaf n)| ≤ q n ^ 2 * K := mul_le_mul_of_nonneg_left (hf _) (sq_nonneg _)
      _ ≤ K * q n := by
        rw [mul_comm _ K]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (q_pos n).le (sub_nonneg.mpr (q_le_one n))]) hK)⟩)
  have hv : ∀ x, value u x = f x := by
    apply all_vertices <;> simp [u]
    intro n
    field_simp [(q_pos n).ne']
  have he (x : X) : Memℓp (edge x u) 2 := by
    apply mem_of_bound _ (2 * K) (by positivity)
    intro n
    rw [edge, hv, hv, abs_mul, abs_of_pos (q_pos n), mul_comm (2 * K)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hf x, hf (leaf n)])) (q_pos n).le
  exact ⟨(u, ⟨_, he a⟩, ⟨_, he b⟩), ⟨fun _ => rfl, fun _ => rfl⟩⟩

@[simp] private theorem encode_value (f : X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x, |f x| ≤ K) (x : X) : value (encode f K hK hf).1.1 x = f x := by
  refine all_vertices (fun x => value (encode f K hK hf).1.1 x = f x) rfl rfl (fun n => ?_) x
  change q n ^ 2 * f (leaf n) / q n ^ 2 = _
  field_simp [(q_pos n).ne']

private theorem continuous_eval (n : ℕ) : Continuous (fun z : S => z n) :=
  (continuous_apply n).comp lp.uniformContinuous_coe.continuous

private theorem value_continuous (x : X) : Continuous (fun u : H => value u x) := by
  apply all_vertices (fun x => Continuous (fun u : H => value u x))
    continuous_fst (continuous_fst.comp continuous_snd) _ x
  intro n
  exact ((continuous_eval n).comp (continuous_snd.comp continuous_snd)).div_const _

private theorem graph_closed : IsClosed formGraph := by
  change IsClosed ({p : Ambient | ∀ n, p.2.1 n = edge a p.1 n} ∩
    {p : Ambient | ∀ n, p.2.2 n = edge b p.1 n})
  apply IsClosed.inter
  · rw [show {p : Ambient | ∀ n, p.2.1 n = edge a p.1 n} =
      ⋂ n, {p : Ambient | p.2.1 n = edge a p.1 n} by ext; simp]
    exact isClosed_iInter fun n => isClosed_eq
      ((continuous_eval n).comp (continuous_fst.comp continuous_snd))
      (continuous_const.mul (((value_continuous (leaf n)).sub (value_continuous a)).comp continuous_fst))
  · rw [show {p : Ambient | ∀ n, p.2.2 n = edge b p.1 n} =
      ⋂ n, {p : Ambient | p.2.2 n = edge b p.1 n} by ext; simp]
    exact isClosed_iInter fun n => isClosed_eq
      ((continuous_eval n).comp (continuous_snd.comp continuous_snd))
      (continuous_const.mul (((value_continuous (leaf n)).sub (value_continuous b)).comp continuous_fst))

private def test (n : ℕ) : F := by
  refine ⟨((0, 0, lp.single 2 n (q n ^ 2)), lp.single 2 n (q n), lp.single 2 n (q n)), ?_⟩
  constructor <;> intro k <;> by_cases h : k = n
  all_goals simp [edge, h, (q_pos _).ne']

private theorem leaf_action {u w : H} (hw : (u, w) ∈ genGraph) (n : ℕ) :
    2 * value u (leaf n) - u.1 - u.2.1 = w.2.2 n := by
  obtain ⟨v, hv, he⟩ := hw
  have h := he (test n)
  change ⟪v.1.2.1, lp.single 2 n (q n)⟫ + ⟪v.1.2.2, lp.single 2 n (q n)⟫ =
    w.1 * 0 + w.2.1 * 0 + ⟪w.2.2, lp.single 2 n (q n ^ 2)⟫ at h
  rw [lp.inner_single_right, lp.inner_single_right, lp.inner_single_right,
    v.2.1 n, v.2.2 n, hv] at h
  simp only [edge, value_a, value_b, real_inner_comm, Real.inner_apply, mul_zero, add_zero, zero_add] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 (q_pos n).ne')
  linear_combination h

private theorem leaf_limit {u w : H} (hw : (u, w) ∈ genGraph) :
    Tendsto (fun n => value u (leaf n)) atTop (𝓝 ((u.1 + u.2.1) / 2)) := by
  have ht : Tendsto (fun n => w.2.2 n) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n => ‖w.2.2 n‖ ^ (2 : ℝ≥0∞).toReal) cofinite (𝓝 0) :=
      ((lp.memℓp w.2.2).summable (by norm_num)).tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hnorm
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hnorm
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def, Real.rpow_natCast, Real.sqrt_sq_eq_abs] using hsqrt
  have hb : (fun n => value u (leaf n)) = fun n => (w.2.2 n + u.1 + u.2.1) / 2 := by
    funext n
    linarith [leaf_action hw n]
  rw [hb]
  have h₁ : Tendsto (fun _ : ℕ => u.1) atTop (𝓝 u.1) := tendsto_const_nhds
  have h₂ : Tendsto (fun _ : ℕ => u.2.1) atTop (𝓝 u.2.1) := tendsto_const_nhds
  simpa using ((ht.add h₁).add h₂).div_const (2 : ℝ)

private theorem square_forces {u z : H} (hu : u ∈ dom) (hz : z ∈ dom)
    (hm : mul u u z) : u.1 = u.2.1 := by
  obtain ⟨⟨u', w⟩, h, rfl⟩ := hu
  obtain ⟨⟨z', wz⟩, h', rfl⟩ := hz
  have he : (fun n => value u' (leaf n) * value u' (leaf n)) =
      (fun n => value z' (leaf n)) := funext fun n => (hm (leaf n)).symm
  have ht := (leaf_limit h).mul (leaf_limit h)
  rw [he] at ht
  have hmean := tendsto_nhds_unique ht (leaf_limit h')
  have hA := hm a
  have hB := hm b
  simp only [value_a, value_b] at hA hB
  rw [hA, hB] at hmean
  nlinarith [sq_nonneg (u'.1 - u'.2.1)]

private def Q2 : S := ⟨fun n => q n ^ 2, mem_of_bound _ 1 zero_le_one
  (fun n => by
    rw [abs_of_nonneg (sq_nonneg _), one_mul]
    nlinarith [mul_nonneg (q_pos n).le (sub_nonneg.mpr (q_le_one n))])⟩

private def trim (u v : S) (s : Finset ℕ) : S :=
  v + ∑ n ∈ s, lp.single 2 n ((u - v) n)

private theorem trim_apply (u v : S) (s : Finset ℕ) (n : ℕ) :
    trim u v s n = if n ∈ s then u n else v n := by
  simp only [trim, lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, lp.coeFn_single,
    lp.coeFn_sub, Pi.sub_apply]
  split <;> simp_all

private theorem trim_limit (u v : S) : Tendsto (trim u v) atTop (𝓝 u) := by
  have ht : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, lp.single 2 n ((u - v) n))
      atTop (𝓝 (u - v)) := lp.hasSum_single (by norm_num) (u - v)
  have h := (tendsto_const_nhds (x := v)).add ht
  rwa [add_comm v, sub_add_cancel] at h

private theorem cont_of_eventually (u : H) (s : Finset ℕ)
    (h : ∀ n ∉ s, value u (leaf n) = u.1) : Continuous (value u) := by
  rw [OnePoint.continuous_iff_from_nat]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_gt_atTop (s.sup id + 1)] with k hk hk'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply Eq.symm
  apply h
  intro hn
  have hh := Finset.le_sup (f := id) hn
  simp only [id_eq] at hh
  omega

private def trimForm (u : F) (s : Finset ℕ) : F := by
  let A := u.1.1.1
  let B := u.1.1.2.1
  let U : H := (A, B, trim u.1.1.2.2 (A • Q2) s)
  refine ⟨(U, trim u.1.2.1 0 s, trim u.1.2.2 ((A - B) • Q) s), ?_⟩
  constructor <;> intro n
  · by_cases h : n ∈ s
    · simpa [U, A, edge, trim_apply, h] using u.2.1 n
    · simp [U, A, edge, trim_apply, h, Q2, (q_pos n).ne']
  · by_cases h : n ∈ s
    · simpa [U, B, edge, trim_apply, h] using u.2.2 n
    · simp [U, A, B, edge, trim_apply, h, Q, Q2, (q_pos n).ne', mul_comm]

private theorem dense_cont : Dense {u : F | Continuous (value u.1.1)} := by
  intro u
  have ht : Tendsto (trimForm u) atTop (𝓝 u) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (trim_limit _ _)) |>.prodMk_nhds
        ((trim_limit _ _).prodMk_nhds (trim_limit _ _))
  apply mem_closure_of_tendsto ht
  apply Eventually.of_forall
  intro s
  apply cont_of_eventually _ s
  intro n hn
  change trim u.1.1.2.2 (u.1.1.1 • Q2) s n / q n ^ 2 = u.1.1.1
  simp [trim_apply, hn, Q2, (q_pos n).ne']

private def hTrim (u : H) (s : Finset ℕ) : F := by
  let f : X → ℝ := OnePoint.rec u.1 (fun k => match k with
    | 0 => u.2.1
    | n + 1 => if n ∈ s then value u (leaf n) else 0)
  let K := max (max |u.1| |u.2.1|) (∑ n ∈ s, |value u (leaf n)|)
  have hK : 0 ≤ K := (abs_nonneg u.1).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine encode f K hK (all_vertices _ ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) fun n => ?_)
  change |if n ∈ s then value u (leaf n) else 0| ≤ K
  split
  · exact (Finset.single_le_sum (fun j _ => abs_nonneg (value u (leaf j))) ‹n ∈ s›).trans (le_max_right _ _)
  · simpa using hK

private theorem dense_form : Dense (Set.range fun u : F => u.1.1) := by
  intro u
  have he (s) : (hTrim u s).1.1 = (u.1, u.2.1, trim u.2.2 0 s) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Subtype.ext
    funext n
    change q n ^ 2 * (if n ∈ s then value u (leaf n) else 0) =
      trim u.2.2 0 s n
    rw [trim_apply]
    split
    · rw [value_leaf]
      field_simp [(q_pos n).ne']
    · simp
  apply mem_closure_of_tendsto (f := fun s => (hTrim u s).1.1) (b := atTop)
  · simp_rw [he]
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (trim_limit _ _))
  · exact Eventually.of_forall fun s => ⟨hTrim u s, rfl⟩

private theorem continuous_in_form (f : C(X, ℝ)) : ∃ u : F, value u.1.1 = f := by
  refine ⟨encode f ‖f‖ (norm_nonneg _) (fun x => ?_), funext (encode_value _ _ _ _)⟩
  simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x

private theorem clip_bound (x : ℝ) : |clip x| ≤ 1 := by
  rw [abs_of_nonneg (le_min (le_max_left _ _) zero_le_one)]
  exact min_le_right _ _

private theorem clip_diff (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  unfold clip
  rw [max_comm 0 x, max_comm 0 y]
  exact (abs_inf_sub_inf_le_abs (max x 0) (max y 0) 1).trans (abs_sup_sub_sup_le_abs x y 0)

private theorem markov (u : F) : ∃ v : F,
    (∀ x, value v.1.1 x = clip (value u.1.1 x)) ∧ energy v v ≤ energy u u := by
  let v := encode (fun x => clip (value u.1.1 x)) 1 zero_le_one (fun _ => clip_bound _)
  have hv : ∀ x, value v.1.1 x = clip (value u.1.1 x) := encode_value _ _ _ _
  refine ⟨v, hv, ?_⟩
  have hA : ‖v.1.2.1‖ ≤ ‖u.1.2.1‖ := norm_le_of_pointwise fun n => by
    rw [v.2.1 n, u.2.1 n, edge, edge, hv, hv, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (clip_diff _ _) (abs_nonneg _)
  have hB : ‖v.1.2.2‖ ≤ ‖u.1.2.2‖ := norm_le_of_pointwise fun n => by
    rw [v.2.2 n, u.2.2 n, edge, edge, hv, hv, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (clip_diff _ _) (abs_nonneg _)
  simpa [energy, real_inner_self_eq_norm_sq] using
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hA 2) (pow_le_pow_left₀ (norm_nonneg _) hB 2))

private def vertexEquiv : Bool ⊕ ℕ ≃ X where
  toFun := Sum.elim (fun t => if t then a else b) leaf
  invFun := OnePoint.rec (.inl true) (fun k => match k with
    | 0 => .inl false
    | n + 1 => .inr n)
  left_inv := by intro x; rcases x with (t | n); · cases t <;> rfl
                 · rfl
  right_inv := all_vertices _ rfl rfl (fun _ => rfl)

private theorem hasSum_vertices (f : X → ℝ) {z : ℝ}
    (hz : HasSum (fun n => f (leaf n)) z) : HasSum f (f a + f b + z) := by
  apply (vertexEquiv.hasSum_iff).mp
  apply HasSum.sum _ hz
  change HasSum (fun t : Bool => f (vertexEquiv (.inl t))) (f a + f b)
  simpa [Fintype.sum_bool, vertexEquiv, add_comm] using
    hasSum_fintype (fun t : Bool => f (vertexEquiv (.inl t)))

private def leafEnergy (u v : F) (n : ℕ) : ℝ :=
  u.1.2.1 n * v.1.2.1 n + u.1.2.2 n * v.1.2.2 n

private theorem edge_hasSum (z w : S) : HasSum (fun n => z n * w n) ⟪z, w⟫ := by
  simpa [Real.inner_apply, mul_comm] using lp.hasSum_inner (𝕜 := ℝ) z w

private theorem energy_hasSum (u v : F) : HasSum (leafEnergy u v) (energy u v) :=
  (edge_hasSum u.1.2.1 v.1.2.1).add (edge_hasSum u.1.2.2 v.1.2.2)

private theorem gamma_bound (u v : F) : Summable (fun x => |gammaMass u v x|) ∧
    (∑' x, |gammaMass u v x|) ≤
      2 * (‖u.1.2.1‖ * ‖v.1.2.1‖ + ‖u.1.2.2‖ * ‖v.1.2.2‖) := by
  have hconj : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  obtain ⟨hA, hAb⟩ := lp.tsum_mul_le_mul_norm hconj u.1.2.1 v.1.2.1
  obtain ⟨hB, hBb⟩ := lp.tsum_mul_le_mul_norm hconj u.1.2.2 v.1.2.2
  have hd (n : ℕ) : |leafEnergy u v n| ≤ ‖u.1.2.1 n‖ * ‖v.1.2.1 n‖ +
      ‖u.1.2.2 n‖ * ‖v.1.2.2 n‖ := by
    simpa [leafEnergy, abs_mul, Real.norm_eq_abs] using
      abs_add_le (u.1.2.1 n * v.1.2.1 n) (u.1.2.2 n * v.1.2.2 n)
  have hs : Summable (fun n => |leafEnergy u v n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hd (hA.add hB)
  have ht := hasSum_vertices (fun x => |gammaMass u v x|) hs.hasSum
  refine ⟨ht.summable, ?_⟩
  rw [ht.tsum_eq]
  have htail := hs.tsum_le_tsum hd (hA.add hB)
  rw [hA.tsum_add hB] at htail
  linarith [abs_real_inner_le_norm u.1.2.1 v.1.2.1,
    abs_real_inner_le_norm u.1.2.2 v.1.2.2,
    show |gammaMass u v a| = |⟪u.1.2.1, v.1.2.1⟫| from rfl,
    show |gammaMass u v b| = |⟪u.1.2.2, v.1.2.2⟫| from rfl]

private theorem bounded_mul (u v : F) (hu : bounded u.1.1) (hv : bounded v.1.1) :
    ∃ w : F, mul u.1.1 v.1.1 w.1.1 := by
  obtain ⟨K, hK⟩ := hu
  obtain ⟨L, hL⟩ := hv
  have hK' := (abs_nonneg _).trans (hK a)
  have hL' := (abs_nonneg _).trans (hL a)
  have hm (x : X) : |value u.1.1 x * value v.1.1 x| ≤ K * L := by
    rw [abs_mul]
    exact mul_le_mul (hK x) (hL x) (abs_nonneg _) hK'
  exact ⟨encode _ _ (mul_nonneg hK' hL') hm, encode_value _ _ _ _⟩

set_option maxHeartbeats 900000 in
private theorem gamma_identity (f g h : F) (hf : bounded f.1.1) (hg : bounded g.1.1)
    (hh : bounded h.1.1) :
    ∃ fh gh fg : F, mul f.1.1 h.1.1 fh.1.1 ∧ mul g.1.1 h.1.1 gh.1.1 ∧
      mul f.1.1 g.1.1 fg.1.1 ∧
      energy fh g + energy gh f - energy h fg = ∑' x, value h.1.1 x * gammaMass f g x := by
  obtain ⟨fh, hfh⟩ := bounded_mul f h hf hh
  obtain ⟨gh, hgh⟩ := bounded_mul g h hg hh
  obtain ⟨fg, hfg⟩ := bounded_mul f g hf hg
  refine ⟨fh, gh, fg, hfh, hgh, hfg, ?_⟩
  have hp (n : ℕ) : leafEnergy fh g n + leafEnergy gh f n - leafEnergy h fg n -
      value h.1.1 a * (f.1.2.1 n * g.1.2.1 n) -
      value h.1.1 b * (f.1.2.2 n * g.1.2.2 n) =
      value h.1.1 (leaf n) * leafEnergy f g n := by
    unfold leafEnergy
    rw [fh.2.1 n, fh.2.2 n, gh.2.1 n, gh.2.2 n, fg.2.1 n, fg.2.2 n,
      f.2.1 n, f.2.2 n, g.2.1 n, g.2.2 n, h.2.1 n, h.2.2 n]
    simp only [mul] at hfh hgh hfg
    simp only [edge, hfh, hgh, hfg]
    ring
  have he := ((energy_hasSum fh g).add (energy_hasSum gh f)).sub (energy_hasSum h fg)
  have ha := (edge_hasSum f.1.2.1 g.1.2.1).mul_left (value h.1.1 a)
  have hb := (edge_hasSum f.1.2.2 g.1.2.2).mul_left (value h.1.1 b)
  have hs : HasSum (fun n => value h.1.1 (leaf n) * gammaMass f g (leaf n))
      (energy fh g + energy gh f - energy h fg -
        value h.1.1 a * gammaMass f g a - value h.1.1 b * gammaMass f g b) := by
    exact ((he.sub ha).sub hb).congr_fun (fun n => (hp n).symm)
  rw [(hasSum_vertices _ hs).tsum_eq]
  ring

private def counterexample : F := by
  refine ⟨((1, -1, 0), -Q, Q), ?_⟩
  constructor <;> intro n
  · change (-Q : S) n = edge a (1, -1, 0) n
    simp only [lp.coeFn_neg, Pi.neg_apply]
    simp [edge, Q]
  · simp [edge, Q]

private def conductance : ℝ := ∑' n, q n ^ 2

private def counterAction : H := (conductance, -conductance, 0)

private theorem counter_in_graph : (counterexample.1.1, counterAction) ∈ genGraph := by
  refine ⟨counterexample, rfl, fun v => ?_⟩
  have h := sum_q_sq.hasSum.mul_left (v.1.1.1 - v.1.1.2.1)
  have hv (n : ℕ) : (v.1.1.1 - v.1.1.2.1) * q n ^ 2 = leafEnergy counterexample v n := by
    unfold leafEnergy
    rw [v.2.1 n, v.2.2 n]
    change (v.1.1.1 - v.1.1.2.1) * q n ^ 2 =
      (-Q : S) n * edge a v.1.1 n + Q n * edge b v.1.1 n
    simp only [lp.coeFn_neg, Pi.neg_apply, edge, value_a, value_b]
    change _ = -q n * (q n * (value v.1.1 (leaf n) - v.1.1.1)) +
      q n * (q n * (value v.1.1 (leaf n) - v.1.1.2.1))
    ring
  have he := h.congr_fun (fun n => (hv n).symm)
  have hEq := (energy_hasSum counterexample v).unique he
  rw [hEq]
  simp [l2Inner, counterAction, conductance]
  ring

private theorem counter_bounded : bounded counterexample.1.1 := by
  refine ⟨1, all_vertices _ ?_ ?_ (fun n => ?_)⟩
  · norm_num [counterexample]
  · norm_num [counterexample]
  · simp [counterexample]

private theorem counter_not_algebra : ¬ Algebra {u ∈ dom | bounded u} := by
  intro h
  have hd : counterexample.1.1 ∈ dom := ⟨_, counter_in_graph, rfl⟩
  obtain ⟨z, hz, hm⟩ := h _ ⟨hd, counter_bounded⟩ _ ⟨hd, counter_bounded⟩
  have he := square_forces hd hz.1 hm
  norm_num [counterexample] at he

private theorem no_algebra_core : ¬ ∃ C : Set H, Algebra C ∧ Core C := by
  rintro ⟨C, ha, hc⟩
  let T : Set (H × H) := {p | p.1.1 = p.1.2.1}
  have ht : IsClosed T :=
    isClosed_eq (continuous_fst.comp continuous_fst)
      (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hsub : {p : H × H | p ∈ genGraph ∧ p.1 ∈ C} ⊆ T := by
    intro p hp
    obtain ⟨z, hz, hm⟩ := ha _ hp.2 _ hp.2
    exact square_forces (hc.1 hp.2) (hc.1 hz) hm
  have hcontra : (counterexample.1.1, counterAction) ∈ T :=
    closure_minimal hsub ht (hc.2 counter_in_graph)
  change (1 : ℝ) = -1 at hcontra
  norm_num at hcontra

private theorem real_embedding : ∃ e : X → ℝ, Continuous e ∧ Function.Injective e := by
  let e : X → ℝ := OnePoint.rec (0 : ℝ) q
  have hp : StrictAnti q := strictAnti_nat_of_succ_lt fun n => by
    change (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n
    rw [pow_succ]
    have h := q_pos n
    change 0 < (1 / 2 : ℝ) ^ n at h
    linarith
  refine ⟨e, OnePoint.continuous_iff_from_nat e |>.mpr ?_, ?_⟩
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro x y
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => simp
      | coe n => exact fun h => False.elim ((q_pos n).ne' h.symm)
    | coe m =>
      induction y using OnePoint.rec with
      | infty => exact fun h => False.elim ((q_pos m).ne' h)
      | coe n => exact fun h => congrArg OnePoint.some (hp.injective h)

private theorem mass_pos : ∀ x, 0 < mass x :=
  all_vertices _ zero_lt_one zero_lt_one fun n => pow_pos (q_pos n) 4

private theorem mass_sum : Summable mass := by
  have hs : Summable (fun n => mass (leaf n)) := by
    apply Summable.of_nonneg_of_le (fun n => (mass_pos (leaf n)).le) _ sum_q_sq
    intro n
    change q n ^ 4 ≤ q n ^ 2
    exact pow_le_pow_of_le_one (q_pos n).le (q_le_one n) (by norm_num)
  exact (hasSum_vertices _ hs.hasSum).summable

private theorem weighted_space (f : X → ℝ) :
    Summable (fun x => mass x * f x ^ 2) ↔ ∃ u : H, value u = f := by
  have hleaf : Function.Injective leaf := OnePoint.coe_injective.comp Nat.succ_injective
  constructor
  · intro hf
    have hs : Summable (fun n => (q n ^ 2 * f (leaf n)) ^ 2) := by
      apply (hf.comp_injective hleaf).congr
      intro n
      change q n ^ 4 * f (leaf n) ^ 2 = _
      ring
    let u : H := (f a, f b, ⟨_, mem_sq.mpr hs⟩)
    refine ⟨u, funext (all_vertices (fun x => value u x = f x) rfl rfl fun n => ?_)⟩
    change q n ^ 2 * f (leaf n) / q n ^ 2 = _
    field_simp [(q_pos n).ne']
  · rintro ⟨u, rfl⟩
    have hs := mem_sq.mp (lp.memℓp u.2.2)
    have hm : Summable (fun n => mass (leaf n) * value u (leaf n) ^ 2) := by
      apply hs.congr
      intro n
      change _ = q n ^ 4 * (u.2.2 n / q n ^ 2) ^ 2
      field_simp [(q_pos n).ne']
    exact (hasSum_vertices _ hm.hasSum).summable

set_option maxHeartbeats 600000 in
private theorem weighted_inner (u v : H) :
    l2Inner u v = ∑' x, mass x * value u x * value v x := by
  let f (x : X) := mass x * value u x * value v x
  have h := edge_hasSum u.2.2 v.2.2
  have he (n : ℕ) : f (leaf n) = u.2.2 n * v.2.2 n := by
    change q n ^ 4 * (u.2.2 n / q n ^ 2) * (v.2.2 n / q n ^ 2) = _
    field_simp [(q_pos n).ne'] <;> ring
  have ht := hasSum_vertices f (h.congr_fun he)
  change l2Inner u v = ∑' x, f x
  rw [ht.tsum_eq]
  change _ = 1 * u.1 * v.1 + 1 * u.2.1 * v.2.1 + ⟪u.2.2, v.2.2⟫
  simp [l2Inner]

private theorem graph_linear : ∃ V : Submodule ℝ Ambient, (V : Set Ambient) = formGraph := by
  have h_add (u v : H) : ∀ x, value (u + v) x = value u x + value v x :=
    all_vertices _ rfl rfl (fun n => by simp [add_div])
  have h_smul (r : ℝ) (u : H) : ∀ x, value (r • u) x = r * value u x :=
    all_vertices _ rfl rfl (fun n => by simp [mul_div_assoc, smul_eq_mul])
  refine ⟨{ carrier := formGraph, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }, rfl⟩
  · intro u v hu hv
    constructor <;> intro n
    · change u.2.1 n + v.2.1 n = edge a (u.1 + v.1) n
      rw [hu.1 n, hv.1 n]
      simp only [edge, h_add]
      ring
    · change u.2.2 n + v.2.2 n = edge b (u.1 + v.1) n
      rw [hu.2 n, hv.2 n]
      simp only [edge, h_add]
      ring
  · constructor <;> intro n <;> simp [edge]
  · intro r u hu
    constructor <;> intro n
    · change r * u.2.1 n = edge a (r • u.1) n
      rw [hu.1 n]
      simp only [edge, h_smul]
      ring
    · change r * u.2.2 n = edge b (r • u.1) n
      rw [hu.2 n]
      simp only [edge, h_smul]
      ring

private theorem energy_nonneg (u : F) : 0 ≤ energy u u := by
  rw [energy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  positivity

section LOne

open MeasureTheory
open scoped Interval

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

private theorem dense_essentially_bounded :
    Dense {f : LOne μ | ∃ K, hasEssentialBound f K} := by
  apply (Lp.simpleFunc.dense (E := ℝ) (p := 1) (μ := μ) (by norm_num)).mono
  intro f hf
  let g : Lp.simpleFunc ℝ 1 μ := ⟨f, hf⟩
  let s := Lp.simpleFunc.toSimpleFunc g
  refine ⟨∑ v ∈ s.range, |v|, ?_⟩
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun g] with x hx
  change s x = f x at hx
  rw [← hx]
  exact Finset.single_le_sum (fun v _ => abs_nonneg v) (s.mem_range_self x)

private theorem closed_essential_bound [IsFiniteMeasure μ] (K : ℝ) :
    IsClosed {f : LOne μ | hasEssentialBound f K} := by
  let constant (c : ℝ) : LOne μ := (memLp_const c).toLp (fun _ : α => c)
  have hconst (c : ℝ) : constant c =ᵐ[μ] (fun _ : α => c) :=
    (memLp_const c).coeFn_toLp
  suffices he : {f : LOne μ | hasEssentialBound f K} =
      Icc (constant (-K)) (constant K) by
    rw [he]
    exact isClosed_Icc
  ext f
  change hasEssentialBound f K ↔ constant (-K) ≤ f ∧ f ≤ constant K
  rw [← Lp.coeFn_le, ← Lp.coeFn_le]
  constructor
  · intro hf
    constructor
    · filter_upwards [hf, hconst (-K)] with x hx hc
      exact hc.trans_le (abs_le.mp hx).1
    · filter_upwards [hf, hconst K] with x hx hc
      exact (abs_le.mp hx).2.trans_eq hc.symm
  · rintro ⟨hlo, hhi⟩
    filter_upwards [hlo, hhi, hconst (-K), hconst K] with x hx hy hl hu
    exact abs_le.mpr ⟨hl.symm.trans_le hx, hy.trans_eq hu⟩

private theorem convex_essential_bound (K : ℝ) :
    Convex ℝ {f : LOne μ | hasEssentialBound f K} := by
  intro f hf g hg c d hc hd hcd
  change hasEssentialBound f K at hf
  change hasEssentialBound g K at hg
  change hasEssentialBound (c • f + d • g) K
  filter_upwards [hf, hg, Lp.coeFn_add (c • f) (d • g), Lp.coeFn_smul c f,
    Lp.coeFn_smul d g] with x hfx hgx hadd h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd h₁ h₂
  rw [hadd, h₁, h₂]
  calc
    |c * f x + d * g x| ≤ |c * f x| + |d * g x| := abs_add_le _ _
    _ ≤ K := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      calc
        c * |f x| + d * |g x| ≤ c * K + d * K :=
          add_le_add (mul_le_mul_of_nonneg_left hfx hc) (mul_le_mul_of_nonneg_left hgx hd)
        _ = K := by rw [← add_mul, hcd, one_mul]

private def orbitMean (T : LOneMarkovSemigroup μ) (s : ℝ) (f : LOne μ) : LOne μ :=
  s⁻¹ • ∫ x in 0..s, T.op x f

private theorem orbitMean_bound [IsFiniteMeasure μ] (T : LOneMarkovSemigroup μ)
    {s : ℝ} (hs : 0 < s) {f : LOne μ} {K : ℝ} (hf : hasEssentialBound f K) :
    hasEssentialBound (orbitMean T s f) K := by
  have hmeasure : volume (Ioc 0 s) ≠ 0 := by simp [Real.volume_Ioc, hs]
  have hmem : ∀ᵐ x ∂volume.restrict (Ioc 0 s),
      T.op x f ∈ {g : LOne μ | hasEssentialBound g K} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact T.preserves_bound hx.1.le hf
  have hav := (convex_essential_bound (μ := μ) K).set_average_mem
    (closed_essential_bound K) hmeasure (by simp [Real.volume_Ioc]) hmem
    ((T.orbit_continuous f).intervalIntegrable 0 s).1
  simpa only [setAverage_eq, Real.volume_real_Ioc_of_le hs.le, sub_zero,
    orbitMean, intervalIntegral.integral_of_le hs.le, mem_ofPred_eq] using hav

private theorem orbitMean_continuous (T : LOneMarkovSemigroup μ) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (orbitMean T s) := by
  have hc : LipschitzWith ⟨s, hs⟩ (fun f : LOne μ => ∫ x in 0..s, T.op x f) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      ((T.orbit_continuous f).intervalIntegrable 0 s)
      ((T.orbit_continuous g).intervalIntegrable 0 s), dist_eq_norm]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := fun x => T.op x f - T.op x g) (C := ‖f - g‖)
      (fun x hx => by
        rw [← map_sub]
        rw [uIoc_of_le hs] at hx
        exact T.contraction hx.1.le (f - g))
    change _ ≤ s * ‖f - g‖
    rw [mul_comm]
    simpa only [sub_zero, abs_of_nonneg hs] using h
  exact (continuous_const : Continuous (fun _ : LOne μ => (s⁻¹ : ℝ))).smul hc.continuous

private theorem interval_mean_tendsto (g : ℝ → LOne μ) (hg : Continuous g) :
    Tendsto (fun t : ℝ => t⁻¹ • ∫ x in 0..t, g x) (𝓝[>] 0) (𝓝 (g 0)) := by
  have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  simpa using h.tendsto_slope_zero_right

/-- A short time average belongs to the positive generator domain. -/
private theorem orbitMean_in_graph (T : LOneMarkovSemigroup μ) {s : ℝ}
    (hs : 0 < s) (f : LOne μ) :
    (orbitMean T s f, s⁻¹ • (f - T.op s f)) ∈ lOneGenGraph T := by
  let g (r : ℝ) := T.op r f
  have hg : Continuous g := T.orbit_continuous f
  have hi (r t : ℝ) : IntervalIntegrable g volume r t := hg.intervalIntegrable r t
  have h₀ : Tendsto (fun t : ℝ => t⁻¹ • ∫ x in 0..t, g x) (𝓝[>] 0) (𝓝 f) := by
    simpa only [g, T.at_zero] using interval_mean_tendsto g hg
  have hₛ : Tendsto (fun t : ℝ => t⁻¹ • ∫ x in s..s + t, g x) (𝓝[>] 0)
      (𝓝 (g s)) := by
    simpa only [intervalIntegral.integral_comp_add_left, add_zero] using
      interval_mean_tendsto (fun x => g (s + x)) (hg.comp (continuous_const.add continuous_id))
  change Tendsto (fun t : ℝ => t⁻¹ • (orbitMean T s f - T.op t (orbitMean T s f)))
    (𝓝[>] 0) (𝓝 (s⁻¹ • (f - g s)))
  refine (tendsto_const_nhds.smul (h₀.sub hₛ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have ht' : 0 ≤ t := (show 0 < t from ht).le
  have htranslate : T.op t (∫ x in 0..s, g x) = ∫ x in t..s + t, g x := by
    calc
      T.op t (∫ x in 0..s, g x) = ∫ x in 0..s, T.op t (g x) :=
        ((T.op t).intervalIntegral_comp_comm (hi 0 s)).symm
      _ = ∫ x in 0..s, g (t + x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hs.le] at hx
        exact (T.at_add ht' hx.1 f).symm
      _ = ∫ x in t..s + t, g x := by
        rw [intervalIntegral.integral_comp_add_left, add_zero, add_comm t s]
  have hsplit : (∫ x in 0..s, g x) - (∫ x in t..s + t, g x) =
      (∫ x in 0..t, g x) - (∫ x in s..s + t, g x) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (s + t))
    have hb := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (s + t))
    calc
      _ = ((∫ x in 0..s, g x) + ∫ x in s..s + t, g x) -
          ((∫ x in t..s + t, g x) + ∫ x in s..s + t, g x) := by abel
      _ = _ := by rw [ha, ← hb]; abel
  symm
  change t⁻¹ • (s⁻¹ • (∫ x in 0..s, g x) - T.op t (s⁻¹ • ∫ x in 0..s, g x)) =
    s⁻¹ • (t⁻¹ • (∫ x in 0..t, g x) - t⁻¹ • ∫ x in s..s + t, g x)
  calc
    _ = t⁻¹ • (s⁻¹ • ((∫ x in 0..s, g x) - (∫ x in t..s + t, g x))) := by
      simp only [map_smul, htranslate, smul_sub]
    _ = _ := by
      rw [hsplit, ← smul_sub]
      exact smul_comm (t⁻¹ : ℝ) (s⁻¹ : ℝ) _

private theorem lOne_bounded_graph_dense (α : Type) [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (T : LOneMarkovSemigroup μ) : boundedGraphDense T := by
  let B := {p : LOne μ × LOne μ | p ∈ lOneGenGraph T ∧ ∃ K, hasEssentialBound p.1 K}
  intro p hp
  change p ∈ closure B
  let G (s : ℝ) (f : LOne μ) := (orbitMean T s f, s⁻¹ • (f - T.op s f))
  have hG (s : ℝ) (hs : 0 < s) (f : LOne μ) : G s f ∈ closure B := by
    have hcont : Continuous (G s) := (orbitMean_continuous T hs.le).prodMk
      ((continuous_const : Continuous (fun _ : LOne μ => (s⁻¹ : ℝ))).smul
        (continuous_id.sub (T.op s).continuous))
    have hsub : {v : LOne μ | ∃ K, hasEssentialBound v K} ⊆ G s ⁻¹' closure B := by
      rintro v ⟨K, hK⟩
      exact subset_closure ⟨orbitMean_in_graph T hs v, K, orbitMean_bound T hs hK⟩
    exact closure_minimal hsub (isClosed_closure.preimage hcont) (dense_essentially_bounded f)
  have h₁ : Tendsto (fun s => orbitMean T s p.1) (𝓝[>] 0) (𝓝 p.1) := by
    simpa only [orbitMean, T.at_zero] using
      interval_mean_tendsto (fun x => T.op x p.1) (T.orbit_continuous p.1)
  have h₂ : Tendsto (fun s : ℝ => s⁻¹ • (p.1 - T.op s p.1)) (𝓝[>] 0) (𝓝 p.2) := hp
  apply isClosed_closure.mem_of_tendsto (f := fun s => G s p.1) (h₁.prodMk_nhds h₂)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  exact hG s hs p.1

end LOne

end

end OMA.S_mo_452217

open OMA.S_mo_452217

theorem OMA.solution : type_of% @OMA.S_mo_452217.main :=
  ⟨real_embedding, mass_pos, mass_sum, weighted_space, weighted_inner, graph_linear,
    energy_nonneg, graph_closed, dense_form, dense_cont, continuous_in_form, markov, gamma_bound,
    gamma_identity, counter_not_algebra, no_algebra_core, lOne_bounded_graph_dense⟩
