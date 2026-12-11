import OMAStatements.S_mo_61907

namespace P

open Topology Set Filter Metric TopologicalSpace Function

abbrev T := AddCircle (1 : ℝ)
abbrev M := Fin 5 → T
abbrev V := Fin 5 → ℝ
abbrev I := unitInterval

def pr (x : V) : M := fun j => (x j : T)

lemma cont_pr : Continuous pr :=
  continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j)

lemma coe_int (k : ℤ) : ((k : ℝ) : T) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp⟩

lemma dist_pr_le (x y : V) : dist (pr x) (pr y) ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).2 fun j => by
    rw [pr, pr, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    exact le_trans (by simpa [Real.dist_eq] using round_le (x j - y j) 0) (dist_le_pi_dist x y j)

lemma exists_lift (a : M) (x : V) : ∃ b : V, pr b = a ∧ dist x b ≤ dist (pr x) a := by
  have h : ∀ j, ∃ b : ℝ, (b : T) = a j ∧ |x j - b| = dist (pr x j) (a j) := fun j => by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (a j)
    refine ⟨c + (round (x j - c) : ℤ), by rw [AddCircle.coe_add, coe_int, add_zero, hc], ?_⟩
    rw [← hc, pr, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, sub_add_eq_sub_sub]
  choose b hb hd using h
  exact ⟨b, funext hb, (dist_pi_le_iff dist_nonneg).2 fun j => by rw [Real.dist_eq, hd j]; exact dist_le_pi_dist (pr x) a j⟩

def grid (m : ℕ) : Set V := {x | ∃ j, ∀ i ≠ j, ∃ k : ℤ, (m : ℝ) * x i = k}
def vert (m : ℕ) : Set V := {x | ∀ i, ∃ k : ℤ, (m : ℝ) * x i = k}

lemma exists_vert {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 / (m : ℝ) < r) (b : V) :
    ∃ z ∈ vert m, dist z b < r := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨fun j => (round ((m : ℝ) * b j) : ℝ) / m, fun j => ⟨_, by field_simp⟩,
    (dist_pi_lt_iff (lt_trans (by positivity) hr)).2 fun j => ?_⟩
  rw [Real.dist_eq, abs_sub_comm, show b j - (round ((m : ℝ) * b j) : ℝ) / m =
    ((m : ℝ) * b j - round ((m : ℝ) * b j)) / m by field_simp, abs_div, abs_of_pos hm']
  exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right hm').2 (by linarith [abs_sub_round ((m : ℝ) * b j)])) hr

lemma path_exists {K : Set M} (hKc : IsCompact K) (hK : IsConnected K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ 1 / (m : ℝ) < δ ∧ ∃ γ : C(I, V), (∀ s, γ s ∈ grid m) ∧
      (∀ s, ∃ a ∈ K, dist (pr (γ s)) a < δ) ∧ (∀ a ∈ K, ∃ s, dist (pr (γ s)) a < δ) := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  let m : ℕ := n + 1
  have hm : 0 < m := Nat.succ_pos n
  have hmr : 1 / (m : ℝ) < δ / 2 := by simpa [m] using hn
  refine ⟨m, hm, by linarith, ?_⟩
  let Y : Set V := grid m ∩ {x | ∃ a ∈ K, dist (pr x) a < δ}
  obtain ⟨a₀, ha₀⟩ := hK.nonempty
  obtain ⟨b₀, hb₀, -⟩ := exists_lift a₀ 0
  obtain ⟨z₀, hz₀, hz₀b⟩ := exists_vert hm hmr b₀
  have hz₀a : dist (pr z₀) a₀ < δ / 2 := hb₀ ▸ lt_of_le_of_lt (dist_pr_le z₀ b₀) hz₀b
  have hz₀Y : z₀ ∈ Y := ⟨⟨0, fun i _ => hz₀ i⟩, a₀, ha₀, by linarith⟩
  let S : Set V := {z ∈ vert m | JoinedIn Y z₀ z}
  let U : Set M := ⋃ z ∈ S, ball (pr z) (δ / 2)
  let W : Set M := ⋃ a ∈ K \ U, ball a (δ / 2)
  have hsub : K ⊆ U := fun a ha => by_contra fun haU => by
    obtain ⟨x, -, hxU, hxW⟩ := hK.isPreconnected U W
      (isOpen_biUnion fun _ _ => isOpen_ball) (isOpen_biUnion fun _ _ => isOpen_ball)
      (fun y hy => if h : y ∈ U then Or.inl h else Or.inr (mem_biUnion ⟨hy, h⟩ (mem_ball_self (half_pos hδ))))
      ⟨a₀, ha₀, mem_biUnion ⟨hz₀, JoinedIn.refl hz₀Y⟩ (by rwa [mem_ball, dist_comm])⟩
      ⟨a, ha, mem_biUnion ⟨ha, haU⟩ (mem_ball_self (half_pos hδ))⟩
    obtain ⟨z, ⟨hz, hzj⟩, hxz⟩ := mem_iUnion₂.1 hxU
    obtain ⟨a', ⟨ha'K, ha'U⟩, hxa'⟩ := mem_iUnion₂.1 hxW
    obtain ⟨b, hb, hzb⟩ := exists_lift a' z
    obtain ⟨z', hz', hz'b⟩ := exists_vert hm hmr b
    have hzb' : z ∈ ball b δ := lt_of_le_of_lt hzb (by
      have := dist_triangle (pr z) x a'; rw [mem_ball, dist_comm] at hxz; rw [mem_ball] at hxa'; linarith)
    have hz'b' : z' ∈ ball b δ := mem_ball.2 (by linarith)
    let w (k : ℕ) : V := fun i => if (i : ℕ) < k then z' i else z i
    have hw : ∀ k, w k ∈ ball b δ := fun k => by
      rw [mem_ball, dist_pi_lt_iff hδ] at hzb' hz'b' ⊢; intro i; dsimp [w]; split_ifs; exacts [hz'b' i, hzb' i]
    have hY : grid m ∩ ball b δ ⊆ Y := fun y ⟨hyg, hyb⟩ => ⟨hyg, a', ha'K, hb ▸ lt_of_le_of_lt (dist_pr_le y b) hyb⟩
    have hjw : ∀ k ≤ 5, JoinedIn Y z (w k) := fun k => by
      induction k with
      | zero => exact fun _ => JoinedIn.refl (hY ⟨⟨0, fun i _ => hz i⟩, hzb'⟩)
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (JoinedIn.ofLine (f := fun τ : ℝ => (1 - τ) • w k + τ • w (k + 1))
          (by fun_prop) (by simp) (by simp) ?_)
        rintro _ ⟨τ, hτ, rfl⟩
        refine hY ⟨⟨⟨k, hk⟩, fun i hi => ?_⟩,
          convex_ball b δ (hw k) (hw (k + 1)) (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)⟩
        have hne : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        dsimp only; rw [show ((1 - τ) • w k + τ • w (k + 1)) i = w k i by simp [w, le_iff_lt_or_eq, hne]; split_ifs <;> ring]
        dsimp [w]; split_ifs; exacts [hz' i, hz i]
    exact ha'U (mem_biUnion ⟨hz', hzj.trans ((funext fun i => if_pos i.2 : w 5 = z') ▸ hjw 5 le_rfl)⟩
      (by rw [mem_ball, dist_comm, ← hb]; exact lt_of_le_of_lt (dist_pr_le z' b) hz'b))
  obtain ⟨t, hcov⟩ := hKc.elim_finite_subcover (fun z : S => ball (pr z.1) (δ / 2))
    (fun _ => isOpen_ball) (by simpa only [iUnion_coe_set] using hsub)
  let p : Fin (t.card + 1) → V := Fin.cons z₀ fun i => (t.equivFin.symm i).1.1
  obtain ⟨γ, hγ, hγp⟩ := (isPathConnected_pathComponentIn hz₀Y).exists_path_through_family p
    (Fin.cases (mem_pathComponentIn_self hz₀Y) fun i => (t.equivFin.symm i).1.2.2)
  have hγY : ∀ s, γ s ∈ Y := fun s => pathComponentIn_subset (hγ (mem_range_self s))
  refine ⟨γ.toContinuousMap, fun s => (hγY s).1, fun s => (hγY s).2, fun a ha => ?_⟩
  obtain ⟨z, hzt, haz⟩ := mem_iUnion₂.1 (hcov ha)
  obtain ⟨s, hs⟩ := hγp (t.equivFin ⟨z, hzt⟩).succ
  exact ⟨s, by rw [show pr (γ.toContinuousMap s) = pr z.1 from congrArg pr (by simpa [p] using hs), dist_comm]; exact lt_trans haz (half_lt_self hδ)⟩

def Q (q : ℕ) (S : Finset (Fin 5)) (x : M) : M :=
  fun j => if j ∈ S then 0 else if j = 0 then q • x j else x j

def inS (S : Finset (Fin 5)) (v : V) : M := fun j => if j ∈ S then (v j : T) else 0
def e0 (τ : T) : M := Pi.single 0 τ

noncomputable def P0 : C(I, V) :=
  ⟨fun s j => if j = 1 ∨ j = 4 then (s : ℝ) / 2 else 0,
    continuous_pi fun j => by split_ifs <;> fun_prop⟩

noncomputable def c0 (s : I) : M := pr (P0 s)

lemma shear_exists (q : ℕ) (S : Finset (Fin 5)) (B B' : C(I, V))
    (hB : ∀ s j, j ∉ S → B' s j = B s j)
    (hA1 : Injective fun s => Q q S (c0 s)) (hB1 : Injective fun s => Q q S (pr (B s)))
    (hAB : ∀ s s', Q q S (c0 s) ≠ Q q S (pr (B s'))) :
    ∃ ψ : M ≃ₜ M, (∀ s, ψ (c0 s) = c0 s) ∧ (∀ s, ψ (pr (B s)) = pr (B' s)) ∧
      ∀ x τ, q • τ = 0 → ψ (x + e0 τ) = ψ x + e0 τ := by
  have hQc : Continuous (Q q S) := continuous_pi fun j => by
    unfold Q; split_ifs; exacts [continuous_const, (continuous_apply j).nsmul q, continuous_apply j]
  have hSc : Continuous (inS S) := continuous_pi fun j => by
    unfold inS; split_ifs; exacts [(AddCircle.continuous_mk' 1).comp (continuous_apply j), continuous_const]
  have hei : Injective (Sum.elim (fun s => Q q S (c0 s)) (fun s => Q q S (pr (B s)))) := by
    rintro (s | s) (s' | s') h
    exacts [congrArg _ (hA1 h), absurd h (hAB _ _), absurd h.symm (hAB _ _), congrArg _ (hB1 h)]
  obtain ⟨W, hW⟩ := ContinuousMap.exists_extension'
    ((Continuous.sumElim (hQc.comp (cont_pr.comp P0.continuous)) (hQc.comp (cont_pr.comp B.continuous))).isClosedEmbedding hei)
    ⟨Sum.elim (fun _ => 0) (fun s => B' s - B s), Continuous.sumElim continuous_const (B'.continuous.sub B.continuous)⟩
  have hW' := congrFun hW
  let ψ : M ≃ₜ M :=
    { toFun x := x + inS S (W (Q q S x)), invFun x := x - inS S (W (Q q S x))
      left_inv x := by
        have : Q q S (x + inS S (W (Q q S x))) = Q q S x := funext fun j => by simp only [Q, inS, Pi.add_apply]; split_ifs <;> simp
        dsimp only; rw [this, add_sub_cancel_right]
      right_inv x := by
        have : Q q S (x - inS S (W (Q q S x))) = Q q S x := funext fun j => by simp only [Q, inS, Pi.sub_apply]; split_ifs <;> simp
        dsimp only; rw [this, sub_add_cancel]
      continuous_toFun := continuous_id.add (hSc.comp (W.continuous.comp hQc))
      continuous_invFun := continuous_id.sub (hSc.comp (W.continuous.comp hQc)) }
  refine ⟨ψ,
    fun s => by change c0 s + inS S (W (Q q S (c0 s))) = c0 s; rw [show W (Q q S (c0 s)) = 0 from hW' (.inl s)]; funext j; simp [inS],
    fun s => by
      change pr (B s) + inS S (W (Q q S (pr (B s)))) = pr (B' s)
      rw [show W (Q q S (pr (B s))) = B' s - B s from hW' (.inr s)]; funext j
      by_cases hj : j ∈ S
      · simp only [Pi.add_apply, inS, hj, if_true, pr, Pi.sub_apply]; rw [← AddCircle.coe_add, add_sub_cancel]
      · simp [inS, hj, pr, hB s j hj],
    fun x τ hτ => by
      have : Q q S (x + e0 τ) = Q q S x := funext fun j => by
        simp only [Q, e0, Pi.add_apply]; split_ifs with _ hj
        · rfl
        · subst hj; simp [smul_add, hτ]
        · simp [Pi.single_eq_of_ne hj]
      change x + e0 τ + inS S (W (Q q S (x + e0 τ))) = x + inS S (W (Q q S x)) + e0 τ; rw [this]; abel⟩

lemma coe_zero {u : ℝ} (h1 : |u| < 1) (h : (u : T) = 0) : u = 0 := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
  simp only [zsmul_eq_mul, mul_one] at hn; rw [← hn, abs_lt] at h1
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast h1.2
    have : -1 < n := by exact_mod_cast h1.1
    omega
  simp [← hn, this]

lemma m_coe_zero {m : ℕ} (hm : 0 < m) {x d : ℝ} {k : ℤ} (hmx : (m : ℝ) * x = k)
    (h : ((x + d / (4 * m) : ℝ) : T) = 0) (hd : |d| < 4) : d = 0 := by
  have h1 := congrArg (m • ·) h
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [smul_zero, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_add, hmx,
    show (m : ℝ) * (d / (4 * m)) = d / 4 by field_simp, AddCircle.coe_add, coe_int, zero_add] at h1
  linarith [coe_zero (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith) h1]

lemma half_inj {s s' : I} (h : (((s : ℝ) / 2 : ℝ) : T) = (((s' : ℝ) / 2 : ℝ) : T)) : s = s' := by
  have := coe_zero (abs_lt.2 ⟨by linarith [s.2.1, s'.2.2], by linarith [s.2.2, s'.2.1]⟩)
    (by rw [AddCircle.coe_sub, h, sub_self] : (((s : ℝ) / 2 - (s' : ℝ) / 2 : ℝ) : T) = 0)
  exact Subtype.ext (by linarith)

lemma key {q : ℕ} (hq : 0 < q) {K : Set M} (hKc : IsCompact K) (hK : IsConnected K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : M ≃ₜ M, (∀ s, ψ (c0 s) = c0 s) ∧ (∀ x τ, q • τ = 0 → ψ (x + e0 τ) = ψ x + e0 τ) ∧
      (∀ s, ∃ a ∈ K, dist (ψ.symm (c0 s + e0 ((1 / (2 * (q : ℝ)) : ℝ) : T))) a < δ) ∧
      (∀ a ∈ K, ∃ s, dist (ψ.symm (c0 s + e0 ((1 / (2 * (q : ℝ)) : ℝ) : T))) a < δ) := by
  obtain ⟨m, hm, hmδ, γ, hγ, hγK, hKγ⟩ := path_exists hKc hK (half_pos hδ)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let t0 : ℝ := 1 / (2 * (q : ℝ))
  let d (s : I) : ℝ := (1 + (s : ℝ)) / (4 * m)
  have hdc : Continuous d := (continuous_const.add continuous_subtype_val).div_const _
  let P1 : C(I, V) := P0 + ContinuousMap.const I (Pi.single 0 t0)
  let P2 : C(I, V) := ⟨fun s j => if j = 0 then t0 else if j = 4 then (s : ℝ) / 2 else γ s j + d s,
    continuous_pi fun j => by split_ifs; exacts [continuous_const, continuous_subtype_val.div_const 2, ((continuous_apply j).comp γ.continuous).add hdc]⟩
  let P4 : C(I, V) := γ + ⟨fun s _ => d s, continuous_pi fun _ => hdc⟩
  obtain ⟨χ, hχ0, hχ1, hχ2⟩ := shear_exists q {0, 4} P4 P2
    (fun s j hj => by fin_cases j <;> simp_all [P2, P4])
    (fun s s' h => half_inj (by simpa [Q, c0, pr, P0] using congrFun h 1))
    (fun s s' h => by
      obtain ⟨j, hj⟩ := hγ s; obtain ⟨j', hj'⟩ := hγ s'
      obtain ⟨i, hi, hij, hij'⟩ := (by decide : ∀ j j' : Fin 5, ∃ i, (i = 1 ∨ i = 2 ∨ i = 3) ∧ i ≠ j ∧ i ≠ j') j j'
      obtain ⟨k, hk⟩ := hj i hij; obtain ⟨k', hk'⟩ := hj' i hij'
      have h0 := congrFun h i
      have h1 : ((γ s i + d s : ℝ) : T) = ((γ s' i + d s' : ℝ) : T) := by
        rcases hi with rfl | rfl | rfl <;> simpa [Q, pr, P4] using h0
      have hd := m_coe_zero hm (show (m : ℝ) * (γ s i - γ s' i) = (k - k' : ℤ) by push_cast; linarith)
        (by rw [show γ s i - γ s' i + ((s : ℝ) - s') / (4 * m) = (γ s i + d s) - (γ s' i + d s') by dsimp [d]; ring,
          AddCircle.coe_sub, h1, sub_self])
        (abs_lt.2 ⟨by linarith [s.2.1, s'.2.2], by linarith [s.2.2, s'.2.1]⟩)
      exact Subtype.ext (by linarith))
    (fun _ s' h => by
      obtain ⟨j', hj'⟩ := hγ s'
      obtain ⟨i, hi, hij'⟩ := (by decide : ∀ j' : Fin 5, ∃ i, (i = 2 ∨ i = 3) ∧ i ≠ j') j'
      obtain ⟨k', hk'⟩ := hj' i hij'
      have h0 := (congrFun h i).symm
      have h1 : ((γ s' i + d s' : ℝ) : T) = 0 := by rcases hi with rfl | rfl <;> simpa [Q, c0, pr, P0, P4] using h0
      linarith [m_coe_zero hm hk' h1 (abs_lt.2 ⟨by linarith [s'.2.1], by linarith [s'.2.2]⟩), s'.2.1])
  obtain ⟨φ, hφ0, hφ1, hφ2⟩ := shear_exists q {1, 2, 3} P2 P1
    (fun s j hj => by fin_cases j <;> simp_all [P0, P1, P2])
    (fun s s' h => half_inj (by simpa [Q, c0, pr, P0] using congrFun h 4))
    (fun s s' h => half_inj (by simpa [Q, pr, P2] using congrFun h 4))
    (fun _ _ h => by
      have h1 : (q : ℕ) • ((t0 : ℝ) : T) = 0 := by simpa [Q, c0, pr, P0, P2] using (congrFun h 0).symm
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, show (q : ℝ) * t0 = 1 / 2 by dsimp [t0]; field_simp] at h1
      linarith [coe_zero (by norm_num) h1])
  let ψ := χ.trans φ
  have hP4 : ∀ s, ψ.symm (c0 s + e0 (t0 : T)) = pr (P4 s) := fun s => by
    rw [ψ.symm_apply_eq, Homeomorph.trans_apply, hχ1, hφ1]; funext j; fin_cases j <;> simp [c0, P0, P1, pr, e0]
  have htri : ∀ s a, dist (pr (γ s)) a < δ / 2 → dist (ψ.symm (c0 s + e0 (t0 : T))) a < δ := fun s a hd => by
    have hdist : dist (pr (P4 s)) (pr (γ s)) < δ / 2 :=
      lt_of_le_of_lt (dist_pr_le _ _) ((dist_pi_lt_iff (half_pos hδ)).2 fun j => by
        rw [Real.dist_eq]; dsimp [P4]; rw [add_sub_cancel_left, abs_of_nonneg (by dsimp [d]; positivity [s.2.1])]
        exact lt_of_le_of_lt ((div_le_div_iff₀ (by positivity) hm').2 (by nlinarith [s.2.2])) hmδ)
    rw [hP4]; linarith [dist_triangle (pr (P4 s)) (pr (γ s)) a]
  exact ⟨ψ, fun s => by simp [ψ, hχ0, hφ0], fun x τ hτ => by simp [ψ, hχ2 x τ hτ, hφ2 _ τ hτ],
    fun s => let ⟨a, ha, hd⟩ := hγK s; ⟨a, ha, htri s a hd⟩,
    fun a ha => let ⟨s, hd⟩ := hKγ a ha; ⟨s, htri s a hd⟩⟩

def conj (h : M ≃ₜ M) (τ : T) : C(M, M) :=
  ⟨fun x => h (h.symm x + e0 τ), h.continuous.comp (h.symm.continuous.add continuous_const)⟩

lemma conj_comp (h : M ≃ₜ M) (τ σ : T) : (conj h τ).comp (conj h σ) = conj h (σ + τ) := by
  ext1 x; simp [conj, e0, Pi.single_add, add_assoc]

lemma conj_zero (h : M ≃ₜ M) : conj h 0 = .id M := by ext1 x; simp [conj, e0]

lemma cont_conj (h : M ≃ₜ M) : Continuous (conj h) :=
  (⟨fun p : T × M => h (h.symm p.2 + e0 p.1), h.continuous.comp ((h.symm.continuous.comp continuous_snd).add
    ((continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop).comp continuous_fst))⟩ : C(T × M, M)).curry.continuous

def pair (h : M ≃ₜ M) (τ : T) : C(M, M) × C(M, M) := (conj h τ, conj h (-τ))

def iter (f : C(M, M)) : ℕ → C(M, M)
  | 0 => .id M
  | n + 1 => f.comp (iter f n)

lemma iter_apply (f : C(M, M)) : ∀ n x, iter f n x = f^[n] x
  | 0, _ => rfl
  | n + 1, x => by rw [iterate_succ_apply', ← iter_apply f n x]; rfl

lemma iter_conj (h : M ≃ₜ M) (τ : T) : ∀ n, iter (conj h τ) n = conj h (n • τ)
  | 0 => by rw [zero_smul, conj_zero]; rfl
  | n + 1 => by change (conj h τ).comp (iter (conj h τ) n) = _; rw [iter_conj h τ n, conj_comp, succ_nsmul]

noncomputable def mapSeg (g : C(M, M)) : NonemptyCompacts M :=
  ⟨⟨range (g ∘ c0), isCompact_range (g.continuous.comp (cont_pr.comp P0.continuous))⟩, range_nonempty _⟩

def S0 : Set (C(M, M) × C(M, M)) :=
  {p | ∃ h : M ≃ₜ M, (∀ s, h (c0 s) = c0 s) ∧ ∃ t : ℚ, p = pair h (t : ℝ)}

abbrev KK := {K : NonemptyCompacts M // IsConnected (K : Set M)}

instance : Nonempty KK := ⟨⟨{0}, by simp [isConnected_singleton]⟩⟩

lemma dense_aux (K : KK) {ε : ℝ} (hε : 0 < ε) :
    S0 ⊆ closure (S0 ∩ ⋃ N : ℕ, {p : C(M, M) × C(M, M) | dist (mapSeg (iter p.1 N)) K.1 < ε}) := by
  rintro _ ⟨h, hh, t, rfl⟩
  let q : ℕ := t.den
  have hq : 0 < q := t.den_pos
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have ht : (t : ℝ) = (t.num : ℝ) / q := by exact_mod_cast (Rat.num_div_den t).symm
  obtain ⟨δ, hδ, hhδ⟩ := uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous h.continuous) (ε / 2) (half_pos hε)
  obtain ⟨ψ, hψ0, hψ1, hψ2, hψ3⟩ := key hq (K.1.isCompact.image h.symm.continuous)
    (K.2.image _ h.symm.continuous.continuousOn) hδ
  let h' : M ≃ₜ M := ψ.symm.trans h
  have hh'c : ∀ s, h' (c0 s) = c0 s := fun s => by
    change h (ψ.symm (c0 s)) = c0 s; rw [ψ.symm_apply_eq.2 (hψ0 s).symm, hh]
  have hconj : ∀ τ, q • τ = 0 → conj h' τ = conj h τ := fun τ hτ => by
    ext1 x; change h (ψ.symm (ψ (h.symm x) + e0 τ)) = h (h.symm x + e0 τ)
    rw [ψ.symm_apply_eq.2 (hψ1 _ τ hτ).symm]
  have ht1 : q • ((t : ℝ) : T) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ht, mul_div_cancel₀ _ hq0, coe_int]
  let α (n : ℕ) : ℚ := t + (2 * (q : ℚ) * q)⁻¹ * (1 / (n + 1))
  have hα : Tendsto (fun n : ℕ => (((α n : ℚ) : ℝ) : T)) atTop (𝓝 ((t : ℝ) : T)) :=
    (AddCircle.continuous_mk' 1).continuousAt.tendsto.comp <| by
      simpa [α] using (tendsto_const_nhds (x := (t : ℝ))).add
        ((tendsto_const_nhds (x := (2 * (q : ℝ) * q)⁻¹)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [← show pair h' (t : ℝ) = pair h (t : ℝ) from Prod.ext (hconj _ ht1) (hconj _ (by rw [smul_neg, ht1, neg_zero]))]
  refine mem_closure_of_tendsto (((cont_conj h').prodMk ((cont_conj h').comp continuous_neg)).continuousAt.tendsto.comp hα)
    (Eventually.of_forall fun n => ⟨⟨h', hh'c, α n, rfl⟩, mem_iUnion.2 ⟨(n + 1) * q, ?_⟩⟩)
  have hN : ((n + 1) * q) • (((α n : ℚ) : ℝ) : T) = ((1 / (2 * (q : ℝ)) : ℝ) : T) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
      show (((n + 1) * q : ℕ) : ℝ) * (α n : ℝ) = (((n + 1) * t.num : ℤ) : ℝ) + 1 / (2 * (q : ℝ)) by
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp [α]; push_cast; rw [ht]; field_simp,
      AddCircle.coe_add, coe_int, zero_add]
  change hausdorffDist (range (iter (conj h' _) ((n + 1) * q) ∘ c0)) (K.1 : Set M) < ε
  rw [show range (iter (conj h' _) ((n + 1) * q) ∘ c0) =
      range fun s => h (ψ.symm (c0 s + e0 ((1 / (2 * (q : ℝ)) : ℝ) : T))) from by
    congr 1; funext s; simp only [comp_apply, iter_conj, hN]
    change h (ψ.symm (ψ (h.symm (c0 s)) + _)) = _; rw [h.symm_apply_eq.2 (hh s).symm, hψ0]]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (r := ε / 2) (by linarith) ?_ ?_) (half_lt_self hε)
  · rintro _ ⟨s, rfl⟩; obtain ⟨_, ⟨b, hb, rfl⟩, hd⟩ := hψ2 s
    exact ⟨b, hb, by simpa using (hhδ hd).le⟩
  · intro b hb; obtain ⟨s, hd⟩ := hψ3 _ ⟨b, hb, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, by rw [dist_comm]; simpa using (hhδ hd).le⟩

noncomputable abbrev charted : ChartedSpace (EuclideanSpace ℝ (Fin 5)) M where
  atlas := univ
  chartAt x := open Classical in (OpenPartialHomeomorph.pi fun j =>
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (if x j = 0 then 1 / 2 else 0)).symm).transHomeomorph
      (EuclideanSpace.equiv (Fin 5) ℝ).symm.toHomeomorph
  mem_chart_source x j _ h := by
    classical
    split_ifs at h with hx
    · exact absurd (coe_zero (by norm_num) (hx ▸ (mem_singleton_iff.1 h).symm)) (by norm_num)
    · exact hx (by simpa using mem_singleton_iff.1 h)
  chart_mem_atlas _ := mem_univ _

end P

theorem OMA.solution : type_of% @OMA.S_mo_61907.main := by
  open P Topology Set Filter Metric TopologicalSpace Function in
  let X := closure S0
  have : Nonempty X := ⟨⟨_, subset_closure ⟨Homeomorph.refl M, fun _ => rfl, 0, rfl⟩⟩⟩
  have : CompleteSpace X := isClosed_closure.completeSpace_coe
  have hsegc : ∀ N, Continuous fun f : C(M, M) => mapSeg (iter f N) := fun N =>
    (LipschitzWith.mk_one (f := mapSeg) fun g g' => hausdorffDist_le_of_mem_dist dist_nonneg
      (by rintro _ ⟨s, rfl⟩; exact ⟨_, ⟨s, rfl⟩, ContinuousMap.dist_apply_le_dist (c0 s)⟩)
      (by rintro _ ⟨s, rfl⟩; exact ⟨_, ⟨s, rfl⟩, by rw [dist_comm]; exact ContinuousMap.dist_apply_le_dist (c0 s)⟩)).continuous.comp
      (Nat.rec continuous_const (fun _ ih => continuous_id.compCM ih) N)
  let W (i : ℕ × ℕ) : Set (C(M, M) × C(M, M)) :=
    ⋃ N : ℕ, {p | dist (mapSeg (iter p.1 N)) (denseSeq KK i.1).1 < 1 / ((i.2 : ℝ) + 1)}
  have hU : ∀ i, IsOpen ((Subtype.val : X → _) ⁻¹' W i) := fun i =>
    (isOpen_iUnion fun N => (isOpen_lt ((hsegc N).dist continuous_const) continuous_const).preimage continuous_fst).preimage continuous_subtype_val
  have hD : ∀ i, Dense ((Subtype.val : X → _) ⁻¹' W i) := fun i => dense_iff_inter_open.2 fun U hUo ⟨⟨x, hx⟩, hxU⟩ => by
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
    obtain ⟨p0, hp0V, hp0S⟩ := mem_closure_iff.1 hx V hVo hxU
    obtain ⟨q, hqV, hqS, hqW⟩ := mem_closure_iff.1 (dense_aux (denseSeq KK i.1) (show (0 : ℝ) < 1 / ((i.2 : ℝ) + 1) by positivity) hp0S) V hVo hp0V
    exact ⟨⟨q, subset_closure hqS⟩, hqV, hqW⟩
  obtain ⟨⟨p, hp⟩, hpW⟩ := (dense_iInter_of_isOpen hU hD).nonempty
  have hinv : p.1.comp p.2 = .id M ∧ p.2.comp p.1 = .id M :=
    closure_minimal (by rintro _ ⟨h, -, t, rfl⟩; exact ⟨by simp [pair, conj_comp, conj_zero], by simp [pair, conj_comp, conj_zero]⟩)
      ((isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)) hp
  let f : M ≃ₜ M := ⟨⟨p.1, p.2, fun x => congrArg (· x) hinv.2, fun x => congrArg (· x) hinv.1⟩, p.1.continuous, p.2.continuous⟩
  refine ⟨5, M, inferInstance, inferInstance, charted, f, c0,
    ((cont_pr.comp P0.continuous).isClosedEmbedding fun _ _ h => half_inj (congrFun h 1)).isEmbedding, ?_⟩
  intro A hA0 hA ε hε
  let K : KK := ⟨⟨⟨closure A, isClosed_closure.isCompact⟩, hA0.closure⟩, hA.closure⟩
  obtain ⟨n, hn⟩ := (denseRange_denseSeq KK).exists_dist_lt K (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N, hN⟩ := mem_iUnion.1 (show p ∈ W (n, k) from mem_iInter.1 hpW (n, k))
  refine ⟨N, ?_⟩
  rw [show f^[N] '' range c0 = (mapSeg (iter p.1 N) : Set M) from by
    rw [← range_comp]; exact congrArg range (funext fun s => (iter_apply p.1 N (c0 s)).symm),
    ← hausdorffDist_closure₂]
  have hN' : dist (mapSeg (iter p.1 N)) (denseSeq KK n).1 < 1 / ((k : ℝ) + 1) := hN
  have hn' : dist (denseSeq KK n).1 K.1 < ε / 2 := by rw [dist_comm]; exact hn
  exact lt_of_le_of_lt (dist_triangle (mapSeg (iter p.1 N)) (denseSeq KK n).1 K.1) (by linarith)
