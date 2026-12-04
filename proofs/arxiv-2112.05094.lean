import OMAStatements.S_arxiv_2112_05094

-- Credit: @pankajarm (maha2)
-- Proof of Borodin-Kopecka (arXiv:2112.05094) Corollary 2.1 (and Amemiya-Ando)

namespace OMA.P_arxiv_2112_05094

open Filter Topology
open scoped InnerProductSpace

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Variational inequality for metric projection onto a convex set. -/
private lemma proj_inner_le_zero {C : Set H} (hC : Convex ℝ C) {x p : H}
    (hp : p ∈ C) (hmin : ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖) :
    ∀ y ∈ C, ⟪x - p, y - p⟫_ℝ ≤ 0 := by
  have : Nonempty C := ⟨⟨p, hp⟩⟩
  have heq : ‖x - p‖ = ⨅ w : C, ‖x - w‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => hmin w.1 w.2
    · exact ciInf_le (f := fun w : C => ‖x - w.1‖)
        ⟨(0 : ℝ), fun _ ⟨_, h⟩ => h ▸ norm_nonneg _⟩ ⟨p, hp⟩
  exact (norm_eq_iInf_iff_real_inner_le_zero hC hp).mp heq

/-- Closed convex sets in a real Hilbert space are weakly sequentially closed. -/
private lemma mem_of_weak_tendsto {C : Set H} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {z : ℕ → H} {w : H}
    (hz : ∀ n, z n ∈ C)
    (hw : ∀ v : H, Tendsto (fun n => ⟪z n, v⟫_ℝ) atTop (𝓝 ⟪w, v⟫_ℝ)) :
    w ∈ C := by
  obtain ⟨p, hpC, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv w
  have hvar : ∀ y ∈ C, ⟪w - p, y - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hpC).mp hpmin
  have hle : ∀ n, ⟪w - p, z n - p⟫_ℝ ≤ 0 := fun n => hvar (z n) (hz n)
  have htend : Tendsto (fun n => ⟪w - p, z n - p⟫_ℝ) atTop (𝓝 ⟪w - p, w - p⟫_ℝ) := by
    have h1 : Tendsto (fun n => ⟪z n, w - p⟫_ℝ) atTop (𝓝 ⟪w, w - p⟫_ℝ) := hw (w - p)
    have h2 : Tendsto (fun n => ⟪z n, w - p⟫_ℝ - ⟪p, w - p⟫_ℝ) atTop
        (𝓝 (⟪w, w - p⟫_ℝ - ⟪p, w - p⟫_ℝ)) := h1.sub tendsto_const_nhds
    have heq_lim : ⟪w, w - p⟫_ℝ - ⟪p, w - p⟫_ℝ = ⟪w - p, w - p⟫_ℝ :=
      (inner_sub_left w p (w - p)).symm
    rw [heq_lim] at h2
    exact h2.congr fun n => by rw [← inner_sub_left, real_inner_comm]
  have hnonpos : ⟪w - p, w - p⟫_ℝ ≤ 0 := le_of_tendsto htend (Eventually.of_forall hle)
  have hsq : ‖w - p‖ ^ 2 ≤ 0 := by
    rwa [real_inner_self_eq_norm_sq] at hnonpos
  have hzero : ‖w - p‖ = 0 := by nlinarith [norm_nonneg (w - p)]
  have hwp : w = p := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact hwp ▸ hpC

/-- Diagonal extraction for a bounded sequence of real-valued functions on `ℕ`. -/
private lemma exists_subseq_tendsto_all {f : ℕ → ℕ → ℝ} {B : ℝ}
    (hf : ∀ m n, |f m n| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∃ L : ℝ, Tendsto (fun k => f m (φ k)) atTop (𝓝 L) := by
  classical
  have step : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℝ, Tendsto (fun k => f m (ψ (σ k))) atTop (𝓝 L) := by
    intro m ψ _
    have hmem : ∀ k, f m (ψ k) ∈ Set.Icc (-B) B := fun k => abs_le.mp (hf m (ψ k))
    obtain ⟨L, _, σ, hσ, hL⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨σ, hσ, L, hL⟩
  let build : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      let σ := Classical.choose (step m prev.1 prev.2)
      let hσ := (Classical.choose_spec (step m prev.1 prev.2)).1
      ⟨prev.1 ∘ σ, prev.2.comp hσ⟩
  have hbuild_tend : ∀ m, ∃ L : ℝ, Tendsto (fun k => f m ((build (m + 1)).1 k)) atTop (𝓝 L) := by
    intro m
    exact (Classical.choose_spec (step m (build m).1 (build m).2)).2
  have hsub : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build n).1 = (build m).1 ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n hmn ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      let σ := Classical.choose (step n (build n).1 (build n).2)
      let hσ := (Classical.choose_spec (step n (build n).1 (build n).2)).1
      refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
      change (build n).1 ∘ σ = (build m).1 ∘ (τ ∘ σ)
      rw [heq]
      rfl
  let φ : ℕ → ℕ := fun k => (build k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (build k).1 k < (build (k + 1)).1 (k + 1)
    let σ := Classical.choose (step k (build k).1 (build k).2)
    let hσ : StrictMono σ := (Classical.choose_spec (step k (build k).1 (build k).2)).1
    have hle : k + 1 ≤ σ (k + 1) := hσ.id_le (k + 1)
    exact (build k).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle)
  refine ⟨φ, hφ_mono, fun m => ?_⟩
  obtain ⟨L, hL⟩ := hbuild_tend m
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨max N (m + 1), fun k hk => ?_⟩
  have hmk : m + 1 ≤ k := le_of_max_le_right hk
  have hNk : N ≤ k := le_of_max_le_left hk
  obtain ⟨τ, hτ, heq⟩ := hsub (m + 1) k hmk
  have hφk : φ k = (build (m + 1)).1 (τ k) := by
    change (build k).1 k = _
    rw [heq]
    rfl
  rw [hφk]
  exact hN (τ k) (le_trans hNk (hτ.id_le k))

/-- Every bounded sequence in a real Hilbert space has a weakly convergent subsequence. -/
private lemma exists_subseq_weak_tendsto (x : ℕ → H) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ n, ‖x n‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : H,
      ∀ v : H, Tendsto (fun k => ⟪x (φ k), v⟫_ℝ) atTop (𝓝 ⟪w, v⟫_ℝ) := by
  classical
  have hbound : ∀ m n, |⟪x n, x m⟫_ℝ| ≤ B * B := fun m n => by
    calc |⟪x n, x m⟫_ℝ| ≤ ‖x n‖ * ‖x m‖ := abs_real_inner_le_norm (x n) (x m)
      _ ≤ B * B := mul_le_mul (hx n) (hx m) (norm_nonneg _) hB
  obtain ⟨φ, hφ, hconv_x⟩ := exists_subseq_tendsto_all (f := fun m n => ⟪x n, x m⟫_ℝ) hbound
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  let Sbar : Submodule ℝ H := S.topologicalClosure
  have hconv_S : ∀ v ∈ S, ∃ L : ℝ, Tendsto (fun k => ⟪x (φ k), v⟫_ℝ) atTop (𝓝 L) := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨m, rfl⟩
      exact hconv_x m
    · exact ⟨0, by simp⟩
    · rintro u₁ u₂ _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
      refine ⟨L₁ + L₂, ?_⟩
      simpa [inner_add_right] using hL₁.add hL₂
    · rintro c u _ ⟨L, hL⟩
      refine ⟨c * L, ?_⟩
      simpa [inner_smul_right] using hL.const_mul c
  have hconv_Sbar : ∀ v ∈ Sbar, ∃ L : ℝ, Tendsto (fun k => ⟪x (φ k), v⟫_ℝ) atTop (𝓝 L) := by
    intro v hv
    have hcauchy : CauchySeq (fun k => ⟪x (φ k), v⟫_ℝ) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hv_cl : v ∈ closure (S : Set H) := hv
      rw [Metric.mem_closure_iff] at hv_cl
      obtain ⟨u, huS, hdist⟩ := hv_cl (ε / (3 * (B + 1))) (by positivity)
      obtain ⟨Lu, hLu⟩ := hconv_S u huS
      have hcu : CauchySeq (fun k => ⟪x (φ k), u⟫_ℝ) := hLu.cauchySeq
      rw [Metric.cauchySeq_iff] at hcu
      obtain ⟨N, hN⟩ := hcu (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdu : ‖v - u‖ < ε / (3 * (B + 1)) := by rwa [← dist_eq_norm]
      have h1 : |⟪x (φ m), v - u⟫_ℝ| ≤ B * ‖v - u‖ := by
        calc |⟪x (φ m), v - u⟫_ℝ| ≤ ‖x (φ m)‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
          _ ≤ B * ‖v - u‖ := mul_le_mul_of_nonneg_right (hx _) (norm_nonneg _)
      have h2 : |⟪x (φ n), v - u⟫_ℝ| ≤ B * ‖v - u‖ := by
        calc |⟪x (φ n), v - u⟫_ℝ| ≤ ‖x (φ n)‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
          _ ≤ B * ‖v - u‖ := mul_le_mul_of_nonneg_right (hx _) (norm_nonneg _)
      have hBmul : B * ‖v - u‖ < ε / 3 := by
        have hlt : B * ‖v - u‖ < (B + 1) * (ε / (3 * (B + 1))) := by
          calc B * ‖v - u‖ ≤ (B + 1) * ‖v - u‖ := by nlinarith [norm_nonneg (v - u)]
            _ < (B + 1) * (ε / (3 * (B + 1))) := mul_lt_mul_of_pos_left hdu (by linarith)
        have hpos : (B + 1 : ℝ) ≠ 0 := by linarith
        have heq : (B + 1) * (ε / (3 * (B + 1))) = ε / 3 := by field_simp [hpos]
        linarith
      have h3 : |⟪x (φ m), u⟫_ℝ - ⟪x (φ n), u⟫_ℝ| < ε / 3 := by
        simpa [Real.dist_eq] using hN m hm n hn
      rw [Real.dist_eq]
      have hsplit : ⟪x (φ m), v⟫_ℝ - ⟪x (φ n), v⟫_ℝ =
          ⟪x (φ m), v - u⟫_ℝ + (⟪x (φ m), u⟫_ℝ - ⟪x (φ n), u⟫_ℝ) - ⟪x (φ n), v - u⟫_ℝ := by
        simp only [inner_sub_right]
        ring
      rw [hsplit]
      have htri := abs_sub (⟪x (φ m), v - u⟫_ℝ + (⟪x (φ m), u⟫_ℝ - ⟪x (φ n), u⟫_ℝ))
        ⟪x (φ n), v - u⟫_ℝ
      have htri2 := abs_add_le ⟪x (φ m), v - u⟫_ℝ (⟪x (φ m), u⟫_ℝ - ⟪x (φ n), u⟫_ℝ)
      linarith
    exact cauchySeq_tendsto_of_complete hcauchy
  have : CompleteSpace Sbar := isClosed_closure.completeSpace_coe
  have hconv_all : ∀ v : H, ∃ L : ℝ, Tendsto (fun k => ⟪x (φ k), v⟫_ℝ) atTop (𝓝 L) := by
    intro v
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Sbar.exists_add_mem_mem_orthogonal v
    obtain ⟨L, hL⟩ := hconv_Sbar v₁ hv₁
    refine ⟨L, ?_⟩
    have horth : ∀ k, ⟪x (φ k), v₂⟫_ℝ = 0 := fun k => by
      have hmem : x (φ k) ∈ Sbar :=
        S.le_topologicalClosure (Submodule.subset_span ⟨φ k, rfl⟩)
      exact hv₂ (x (φ k)) hmem
    refine hL.congr fun k => ?_
    rw [inner_add_right, horth k, add_zero]
  let Lfun : H → ℝ := fun v => Classical.choose (hconv_all v)
  have hLfun : ∀ v : H, Tendsto (fun k => ⟪x (φ k), v⟫_ℝ) atTop (𝓝 (Lfun v)) :=
    fun v => Classical.choose_spec (hconv_all v)
  let fLin : H →ₗ[ℝ] ℝ :=
    { toFun := Lfun
      map_add' := fun u v => by
        have h1 : Tendsto (fun k => ⟪x (φ k), u + v⟫_ℝ) atTop (𝓝 (Lfun u + Lfun v)) := by
          simpa [inner_add_right] using (hLfun u).add (hLfun v)
        exact tendsto_nhds_unique (hLfun (u + v)) h1
      map_smul' := fun c u => by
        have h1 : Tendsto (fun k => ⟪x (φ k), c • u⟫_ℝ) atTop (𝓝 (c * Lfun u)) := by
          simpa [inner_smul_right] using (hLfun u).const_mul c
        exact tendsto_nhds_unique (hLfun (c • u)) h1 }
  let fCont : StrongDual ℝ H := fLin.mkContinuous B fun v => by
    have hle : ∀ k, ‖⟪x (φ k), v⟫_ℝ‖ ≤ B * ‖v‖ := fun k => by
      rw [Real.norm_eq_abs]
      calc |⟪x (φ k), v⟫_ℝ| ≤ ‖x (φ k)‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (hx _) (norm_nonneg _)
    exact le_of_tendsto (hLfun v).norm (Eventually.of_forall hle)
  let w : H := (InnerProductSpace.toDual ℝ H).symm fCont
  refine ⟨φ, hφ, w, fun v => ?_⟩
  have hwv : ⟪w, v⟫_ℝ = Lfun v := by
    have h : (InnerProductSpace.toDual ℝ H w) v = fCont v :=
      congr_arg (fun g : StrongDual ℝ H => g v)
        ((InnerProductSpace.toDual ℝ H).apply_symm_apply fCont)
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  rw [hwv]
  exact hLfun v

/-- Finite pigeonhole: a sequence into a finite set has a constant subsequence. -/
private lemma exists_subseq_const_of_mem_finset {α : Type*} {S : Finset α} {g : ℕ → α}
    (hg : ∀ n, g n ∈ S) :
    ∃ a ∈ S, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ t, g (σ t) = a := by
  classical
  obtain ⟨⟨a, haS⟩, hfib⟩ := Finite.exists_infinite_fiber (fun n : ℕ => (⟨g n, hg n⟩ : S))
  have hfib' : (Set.ofPred (fun n : ℕ => g n = a)).Infinite := by
    refine (Set.infinite_coe_iff.mp hfib).mono ?_
    intro n hn
    exact congr_arg Subtype.val hn
  refine ⟨a, haS, Nat.nth (fun n => g n = a), ?_, ?_⟩
  · exact Nat.nth_strictMono hfib'
  · intro t
    exact Nat.nth_mem_of_infinite hfib' t

/-- Basic telescoping sum for consecutive differences. -/
private lemma sum_Ico_sub_eq {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

omit [CompleteSpace H] in
/-- Weak limits of a bounded sequence after shifting by a norm-zero perturbation agree. -/
private lemma weak_tendsto_of_norm_sub_tendsto_zero {u v : ℕ → H} {w : H}
    (hu : ∀ z : H, Tendsto (fun n => ⟪u n, z⟫_ℝ) atTop (𝓝 ⟪w, z⟫_ℝ))
    (hdiff : Tendsto (fun n => ‖u n - v n‖) atTop (𝓝 0)) :
    ∀ z : H, Tendsto (fun n => ⟪v n, z⟫_ℝ) atTop (𝓝 ⟪w, z⟫_ℝ) := by
  intro z
  have hsub : Tendsto (fun n => ⟪u n - v n, z⟫_ℝ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hdiff ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdiff (ε / (‖z‖ + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : ‖u n - v n‖ < ε / (‖z‖ + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
    rw [Real.dist_eq, sub_zero]
    calc |⟪u n - v n, z⟫_ℝ| ≤ ‖u n - v n‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u n - v n‖ * (‖z‖ + 1) := by nlinarith [norm_nonneg (u n - v n)]
      _ < (ε / (‖z‖ + 1)) * (‖z‖ + 1) := by nlinarith [norm_nonneg z]
      _ = ε := by
        have hpos : (‖z‖ + 1 : ℝ) ≠ 0 := by linarith [norm_nonneg z]
        field_simp [hpos]
  have hres := (hu z).sub hsub
  simp only [sub_zero] at hres
  refine hres.congr fun n => ?_
  rw [inner_sub_left]
  ring

end Helpers

section MainProof

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma weak_limits_eq_zero
    (K : ℕ) (hK : 2 ≤ K) (A : Fin K → Set H)
    (hclosed : ∀ k, IsClosed (A k)) (hconv : ∀ k, Convex ℝ (A k))
    (hinter : (⋂ k, A k) = {0})
    (i : ℕ → Fin K) (hfreq : ∀ (k : Fin K) (N : ℕ), ∃ n ≥ N, i n = k)
    (x : ℕ → H)
    (hproj : ∀ n, x (n + 1) ∈ A (i (n + 1)) ∧ ∀ y ∈ A (i (n + 1)), ‖x n - x (n + 1)‖ ≤ ‖x n - y‖)
    (hwin : ∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) :
    OMA.S_arxiv_2112_05094.weakLimits x = {0} := by
  classical
  have hzero_mem : ∀ k, (0 : H) ∈ A k := by
    intro k
    have h0 : (0 : H) ∈ ⋂ j, A j := by rw [hinter]; exact Set.mem_singleton 0
    exact Set.mem_iInter.mp h0 k
  have hvar : ∀ n, ∀ y ∈ A (i (n + 1)), ⟪x n - x (n + 1), y - x (n + 1)⟫_ℝ ≤ 0 := fun n =>
    proj_inner_le_zero (hconv (i (n + 1))) (hproj n).1 (hproj n).2
  have hinner_nonneg : ∀ n, 0 ≤ ⟪x n - x (n + 1), x (n + 1)⟫_ℝ := fun n => by
    have h0 := hvar n 0 (hzero_mem (i (n + 1)))
    rw [zero_sub, inner_neg_right] at h0
    linarith
  have hnorm_id : ∀ n, ‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2 =
      ‖x n - x (n + 1)‖ ^ 2 + 2 * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ := fun n => by
    have h : x n = (x n - x (n + 1)) + x (n + 1) := by abel
    conv_lhs => rw [h]
    rw [norm_add_sq_real]
    ring
  have hnorm_anti : Antitone (fun n => ‖x n‖ ^ 2) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h1 := hnorm_id n
    have h2 := hinner_nonneg n
    nlinarith [sq_nonneg ‖x n - x (n + 1)‖]
  have hnorm_bound : ∀ n, ‖x n‖ ≤ ‖x 0‖ := fun n => by
    have hsq : ‖x n‖ ^ 2 ≤ ‖x 0‖ ^ 2 := hnorm_anti (Nat.zero_le n)
    nlinarith [norm_nonneg (x n), norm_nonneg (x 0)]
  have hnorm_conv : ∃ L : ℝ, Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 L) := by
    refine ⟨⨅ n, ‖x n‖ ^ 2, tendsto_atTop_ciInf hnorm_anti ⟨0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact sq_nonneg _
  obtain ⟨Lnorm, hLnorm⟩ := hnorm_conv
  have hstep_zero : Tendsto (fun n => ‖x n - x (n + 1)‖) atTop (𝓝 0) := by
    have hsq_tend : Tendsto (fun n => ‖x n - x (n + 1)‖ ^ 2) atTop (𝓝 0) := by
      have hdiff_tend : Tendsto (fun n => ‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2) atTop (𝓝 0) := by
        simpa using hLnorm.sub (hLnorm.comp (tendsto_add_atTop_nat 1))
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hdiff_tend
      have h1 := hnorm_id n
      have h2 := hinner_nonneg n
      linarith
    have hsqrt := hsq_tend.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  -- Key weak-internal-point telescoping estimate on a block [p, q]
  have hblock_est : ∀ (S : Finset (Fin K)) (a : H), (∀ k ∈ S, a ∈ A k) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : ℕ, p ≤ q → (∀ n ∈ Finset.Icc p q, i n ∈ S) →
        |⟪x p - x q, a⟫_ℝ| ≤ C * (‖x p‖ ^ 2 - ‖x q‖ ^ 2) := by
    intro S a haS
    have hl : ∀ k : Fin K, ∃ l : ℝ, 0 < l ∧ (k ∈ S → (-l) • a ∈ A k) := by
      intro k
      by_cases hk : k ∈ S
      · obtain ⟨l, hlpos, hla⟩ := hwin k a (haS k hk)
        exact ⟨l, hlpos, fun _ => hla⟩
      · exact ⟨1, one_pos, fun h => absurd h hk⟩
    let lfun : Fin K → ℝ := fun k => Classical.choose (hl k)
    have hlpos : ∀ k, 0 < lfun k := fun k => (Classical.choose_spec (hl k)).1
    have hlam : ∀ k ∈ S, (-lfun k) • a ∈ A k := fun k hk => (Classical.choose_spec (hl k)).2 hk
    let C : ℝ := ∑ k ∈ S, max 1 (1 / lfun k)
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => le_trans zero_le_one (le_max_left _ _)
    refine ⟨C / 2, by linarith, fun p q hpq hS => ?_⟩
    have hstep_est : ∀ n ∈ Finset.Ico p q,
        |⟪x n - x (n + 1), a⟫_ℝ| ≤ C * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ := by
      intro n hn
      have hn1_mem : n + 1 ∈ Finset.Icc p q := by
        rw [Finset.mem_Ico] at hn
        rw [Finset.mem_Icc]
        omega
      have hkS : i (n + 1) ∈ S := hS (n + 1) hn1_mem
      have hle_C : max 1 (1 / lfun (i (n + 1))) ≤ C :=
        Finset.single_le_sum (f := fun k => max 1 (1 / lfun k))
          (fun k _ => le_trans zero_le_one (le_max_left _ _)) hkS
      have hpos_val : ⟪x n - x (n + 1), a⟫_ℝ ≤ ⟪x n - x (n + 1), x (n + 1)⟫_ℝ := by
        have hv := hvar n a (haS (i (n + 1)) hkS)
        rw [inner_sub_right] at hv
        linarith
      have hneg_val : -⟪x n - x (n + 1), a⟫_ℝ ≤ (1 / lfun (i (n + 1))) * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ := by
        have hv := hvar n ((-lfun (i (n + 1))) • a) (hlam (i (n + 1)) hkS)
        rw [inner_sub_right, inner_smul_right] at hv
        have hlp : 0 < lfun (i (n + 1)) := hlpos (i (n + 1))
        have hmul : lfun (i (n + 1)) * (-⟪x n - x (n + 1), a⟫_ℝ) ≤ ⟪x n - x (n + 1), x (n + 1)⟫_ℝ := by
          linarith
        calc -⟪x n - x (n + 1), a⟫_ℝ
            = (1 / lfun (i (n + 1))) * (lfun (i (n + 1)) * (-⟪x n - x (n + 1), a⟫_ℝ)) := by
              field_simp [hlp.ne']
          _ ≤ (1 / lfun (i (n + 1))) * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
      have habs : |⟪x n - x (n + 1), a⟫_ℝ| ≤ max 1 (1 / lfun (i (n + 1))) * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ := by
        rw [abs_le]
        constructor
        · have h1 : (1 / lfun (i (n + 1))) * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ ≤
              max 1 (1 / lfun (i (n + 1))) * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hinner_nonneg n)
          linarith
        · have h1 : 1 * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ ≤
              max 1 (1 / lfun (i (n + 1))) * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hinner_nonneg n)
          linarith
      exact le_trans habs (mul_le_mul_of_nonneg_right hle_C (hinner_nonneg n))
    have htele : ⟪x p - x q, a⟫_ℝ = ∑ n ∈ Finset.Ico p q, ⟪x n - x (n + 1), a⟫_ℝ := by
      have h := sum_Ico_sub_eq (f := fun n => ⟪x n, a⟫_ℝ) hpq
      simp only [inner_sub_left] at h ⊢
      exact h.symm
    rw [htele]
    calc |∑ n ∈ Finset.Ico p q, ⟪x n - x (n + 1), a⟫_ℝ|
        ≤ ∑ n ∈ Finset.Ico p q, |⟪x n - x (n + 1), a⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico p q, C * ⟪x n - x (n + 1), x (n + 1)⟫_ℝ :=
          Finset.sum_le_sum hstep_est
      _ ≤ ∑ n ∈ Finset.Ico p q, (C / 2) * (‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hid := hnorm_id n
          nlinarith [sq_nonneg ‖x n - x (n + 1)‖, hC0]
      _ = (C / 2) * ∑ n ∈ Finset.Ico p q, (‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = (C / 2) * (‖x p‖ ^ 2 - ‖x q‖ ^ 2) := by
          rw [sum_Ico_sub_eq hpq]
  -- Core finite induction on the size of the visited index set S
  have hmain_ind : ∀ m : ℕ, ∀ (S : Finset (Fin K)), S.card = m → S.Nonempty →
      ∀ (p q : ℕ → ℕ) (u v : H),
        (∀ j, 1 ≤ p j) →
        Tendsto p atTop atTop →
        (∀ j, p j ≤ q j) →
        (∀ j, (Finset.Icc (p j) (q j)).image i = S) →
        (∀ z : H, Tendsto (fun j => ⟪x (p j), z⟫_ℝ) atTop (𝓝 ⟪u, z⟫_ℝ)) →
        (∀ z : H, Tendsto (fun j => ⟪x (q j), z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ)) →
        u = v ∧ ∀ k ∈ S, u ∈ A k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hScard hSne p q u v hp_pos hp_tend hpq hvis hu hv
      by_cases hm1 : m = 1
      · -- Base case: S is a singleton {k0}
        rw [hm1] at hScard
        obtain ⟨k0, rfl⟩ := Finset.card_eq_one.mp hScard
        have hx_const : ∀ j d, p j + d ≤ q j → x (p j + d) = x (p j) := by
          intro j d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            have hprev : x (p j + d) = x (p j) := ihd (by omega)
            have hp_mem : i (p j) = k0 := by
              have : i (p j) ∈ ({k0} : Finset (Fin K)) := by
                rw [← hvis j]
                exact Finset.mem_image.mpr ⟨p j, Finset.mem_Icc.mpr ⟨le_rfl, hpq j⟩, rfl⟩
              exact Finset.mem_singleton.mp this
            have hnext_mem : i (p j + d + 1) = k0 := by
              have : i (p j + d + 1) ∈ ({k0} : Finset (Fin K)) := by
                rw [← hvis j]
                exact Finset.mem_image.mpr ⟨p j + d + 1, Finset.mem_Icc.mpr ⟨by omega, hd⟩, rfl⟩
              exact Finset.mem_singleton.mp this
            have hxpA : x (p j) ∈ A k0 := by
              have h1 := (hproj (p j - 1)).1
              have hsub : p j - 1 + 1 = p j := by have := hp_pos j; omega
              rw [hsub, hp_mem] at h1
              exact h1
            have hmin := (hproj (p j + d)).2 (x (p j)) (by rw [hnext_mem]; exact hxpA)
            rw [hprev] at hmin
            have hdist0 : ‖x (p j) - x (p j + d + 1)‖ = 0 := by
              have h0 : ‖x (p j) - x (p j)‖ = 0 := by simp
              linarith [norm_nonneg (x (p j) - x (p j + d + 1))]
            exact (sub_eq_zero.mp (norm_eq_zero.mp hdist0)).symm
        have hxeq : ∀ j, x (q j) = x (p j) := fun j => by
          have h := hx_const j (q j - p j) (by have := hpq j; omega)
          rwa [Nat.add_sub_of_le (hpq j)] at h
        have huv : u = v := by
          apply ext_inner_right ℝ
          intro z
          have hv' : Tendsto (fun j => ⟪x (p j), z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ) := by
            simpa [hxeq] using hv z
          exact tendsto_nhds_unique (hu z) hv'
        have huA : u ∈ A k0 := by
          refine mem_of_weak_tendsto (hclosed k0) (hconv k0) ⟨0, hzero_mem k0⟩ (fun j => ?_) hu
          have hp_mem : i (p j) = k0 := by
            have : i (p j) ∈ ({k0} : Finset (Fin K)) := by
              rw [← hvis j]
              exact Finset.mem_image.mpr ⟨p j, Finset.mem_Icc.mpr ⟨le_rfl, hpq j⟩, rfl⟩
            exact Finset.mem_singleton.mp this
          have h1 := (hproj (p j - 1)).1
          have hsub : p j - 1 + 1 = p j := by have := hp_pos j; omega
          rw [hsub, hp_mem] at h1
          exact h1
        exact ⟨huv, fun k hk => by rw [Finset.mem_singleton.mp hk]; exact huA⟩
      · -- Inductive step: 2 ≤ m
        have hm2 : 2 ≤ m := by
          have hpos : 0 < m := hScard ▸ hSne.card_pos
          omega
        -- Claim A: ∀ k ∈ S, u ∈ A k
        have huS : ∀ k ∈ S, u ∈ A k := by
          have hex_r : ∀ j, ∃ r ∈ Finset.Icc (p j) (q j),
              (Finset.Icc (p j) r).image i = S ∧
              ∀ r' ∈ Finset.Icc (p j) (q j), (Finset.Icc (p j) r').image i = S → r ≤ r' := by
            intro j
            let T := (Finset.Icc (p j) (q j)).filter fun r => (Finset.Icc (p j) r).image i = S
            have hTne : T.Nonempty := ⟨q j, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hpq j, le_rfl⟩, hvis j⟩⟩
            let r := T.min' hTne
            have hrT : r ∈ T := Finset.min'_mem T hTne
            exact ⟨r, (Finset.mem_filter.mp hrT).1, (Finset.mem_filter.mp hrT).2,
              fun r' hr'1 hr'2 => Finset.min'_le T r' (Finset.mem_filter.mpr ⟨hr'1, hr'2⟩)⟩
          let r : ℕ → ℕ := fun j => Classical.choose (hex_r j)
          have hr_mem : ∀ j, r j ∈ Finset.Icc (p j) (q j) := fun j => (Classical.choose_spec (hex_r j)).1
          have hr_vis : ∀ j, (Finset.Icc (p j) (r j)).image i = S := fun j => (Classical.choose_spec (hex_r j)).2.1
          have hr_min : ∀ j r', r' ∈ Finset.Icc (p j) (q j) → (Finset.Icc (p j) r').image i = S → r j ≤ r' :=
            fun j => (Classical.choose_spec (hex_r j)).2.2
          have hr_gt : ∀ j, p j < r j := by
            intro j
            have hle : p j ≤ r j := (Finset.mem_Icc.mp (hr_mem j)).1
            by_contra hnot
            have heq : r j = p j := by omega
            have h1 := hr_vis j
            rw [heq, Finset.Icc_self, Finset.image_singleton] at h1
            have hcard : S.card = 1 := by rw [← h1]; simp
            omega
          have hr_prev_vis : ∀ j, (Finset.Icc (p j) (r j - 1)).image i = S.erase (i (r j)) := by
            intro j
            have hgt := hr_gt j
            have hle_q := (Finset.mem_Icc.mp (hr_mem j)).2
            have hIcc : Finset.Icc (p j) (r j) = insert (r j) (Finset.Icc (p j) (r j - 1)) := by
              ext t
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have himg : S = insert (i (r j)) ((Finset.Icc (p j) (r j - 1)).image i) := by
              rw [← hr_vis j, hIcc, Finset.image_insert]
            have hnotmem : i (r j) ∉ (Finset.Icc (p j) (r j - 1)).image i := by
              intro hmem
              have heqS : (Finset.Icc (p j) (r j - 1)).image i = S := by
                rw [himg, Finset.insert_eq_of_mem hmem]
              have hle := hr_min j (r j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) heqS
              omega
            rw [himg, Finset.erase_insert hnotmem]
          have hir_mem : ∀ j, i (r j) ∈ S := fun j => by
            rw [← hr_vis j]
            exact Finset.mem_image.mpr ⟨r j, Finset.mem_Icc.mpr ⟨(hr_gt j).le, le_rfl⟩, rfl⟩
          obtain ⟨kStar, hkStarS, σ, hσ, hσ_eq⟩ := exists_subseq_const_of_mem_finset hir_mem
          obtain ⟨τ, hτ, w, hw⟩ := exists_subseq_weak_tendsto (fun t => x (r (σ t) - 1))
            (norm_nonneg (x 0)) (fun t => hnorm_bound _)
          let ρ : ℕ → ℕ := σ ∘ τ
          have hρ : StrictMono ρ := hσ.comp hτ
          have hS'_card : (S.erase kStar).card = m - 1 := by
            rw [Finset.card_erase_of_mem hkStarS, hScard]
          have hS'_ne : (S.erase kStar).Nonempty := Finset.card_pos.mp (by omega)
          have hIH := ih (m - 1) (by omega) (S.erase kStar) hS'_card hS'_ne
            (fun t => p (ρ t)) (fun t => r (ρ t) - 1) u w
            (fun t => hp_pos (ρ t))
            (hp_tend.comp hρ.tendsto_atTop)
            (fun t => by have := hr_gt (ρ t); omega)
            (fun t => by rw [hr_prev_vis (ρ t), show i (r (ρ t)) = kStar from hσ_eq (τ t)])
            (fun z => (hu z).comp hρ.tendsto_atTop)
            hw
          have huw : u = w := hIH.1
          have hdiff_tend : Tendsto (fun t => ‖x (r (ρ t) - 1) - x (r (ρ t))‖) atTop (𝓝 0) := by
            have hr_tend : Tendsto (fun t => r (ρ t) - 1) atTop atTop :=
              tendsto_atTop_mono (fun t => by
                change p (ρ t) ≤ r (ρ t) - 1
                have := hr_gt (ρ t); omega)
                (hp_tend.comp hρ.tendsto_atTop)
            have h := hstep_zero.comp hr_tend
            refine h.congr fun t => ?_
            have h1 : r (ρ t) - 1 + 1 = r (ρ t) := by
              have := hr_gt (ρ t); have := hp_pos (ρ t); omega
            simp only [Function.comp_apply, h1]
          have hxr_weak : ∀ z : H, Tendsto (fun t => ⟪x (r (ρ t)), z⟫_ℝ) atTop (𝓝 ⟪u, z⟫_ℝ) := by
            rw [huw]
            exact weak_tendsto_of_norm_sub_tendsto_zero hw hdiff_tend
          have hukStar : u ∈ A kStar := by
            refine mem_of_weak_tendsto (hclosed kStar) (hconv kStar) ⟨0, hzero_mem kStar⟩
              (fun t => ?_) hxr_weak
            have h1 := (hproj (r (ρ t) - 1)).1
            have hsub : r (ρ t) - 1 + 1 = r (ρ t) := by
              have := hr_gt (ρ t); have := hp_pos (ρ t); omega
            rw [hsub, show i (r (ρ t)) = kStar from hσ_eq (τ t)] at h1
            exact h1
          intro k hkS
          by_cases hkk : k = kStar
          · exact hkk ▸ hukStar
          · exact hIH.2 k (Finset.mem_erase.mpr ⟨hkk, hkS⟩)
        -- Claim B: ∀ k ∈ S, v ∈ A k (symmetric)
        have hvS : ∀ k ∈ S, v ∈ A k := by
          have hex_s : ∀ j, ∃ s ∈ Finset.Icc (p j) (q j),
              (Finset.Icc s (q j)).image i = S ∧
              ∀ s' ∈ Finset.Icc (p j) (q j), (Finset.Icc s' (q j)).image i = S → s' ≤ s := by
            intro j
            let T := (Finset.Icc (p j) (q j)).filter fun s => (Finset.Icc s (q j)).image i = S
            have hTne : T.Nonempty := ⟨p j, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨le_rfl, hpq j⟩, hvis j⟩⟩
            let s := T.max' hTne
            have hsT : s ∈ T := Finset.max'_mem T hTne
            exact ⟨s, (Finset.mem_filter.mp hsT).1, (Finset.mem_filter.mp hsT).2,
              fun s' hs'1 hs'2 => Finset.le_max' T s' (Finset.mem_filter.mpr ⟨hs'1, hs'2⟩)⟩
          let s : ℕ → ℕ := fun j => Classical.choose (hex_s j)
          have hs_mem : ∀ j, s j ∈ Finset.Icc (p j) (q j) := fun j => (Classical.choose_spec (hex_s j)).1
          have hs_vis : ∀ j, (Finset.Icc (s j) (q j)).image i = S := fun j => (Classical.choose_spec (hex_s j)).2.1
          have hs_max : ∀ j s', s' ∈ Finset.Icc (p j) (q j) → (Finset.Icc s' (q j)).image i = S → s' ≤ s j :=
            fun j => (Classical.choose_spec (hex_s j)).2.2
          have hs_lt : ∀ j, s j < q j := by
            intro j
            have hle : s j ≤ q j := (Finset.mem_Icc.mp (hs_mem j)).2
            by_contra hnot
            have heq : s j = q j := by omega
            have h1 := hs_vis j
            rw [heq, Finset.Icc_self, Finset.image_singleton] at h1
            have hcard : S.card = 1 := by rw [← h1]; simp
            omega
          have hs_next_vis : ∀ j, (Finset.Icc (s j + 1) (q j)).image i = S.erase (i (s j)) := by
            intro j
            have hlt := hs_lt j
            have hge_p := (Finset.mem_Icc.mp (hs_mem j)).1
            have hIcc : Finset.Icc (s j) (q j) = insert (s j) (Finset.Icc (s j + 1) (q j)) := by
              ext t
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have himg : S = insert (i (s j)) ((Finset.Icc (s j + 1) (q j)).image i) := by
              rw [← hs_vis j, hIcc, Finset.image_insert]
            have hnotmem : i (s j) ∉ (Finset.Icc (s j + 1) (q j)).image i := by
              intro hmem
              have heqS : (Finset.Icc (s j + 1) (q j)).image i = S := by
                rw [himg, Finset.insert_eq_of_mem hmem]
              have hle := hs_max j (s j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) heqS
              omega
            rw [himg, Finset.erase_insert hnotmem]
          have his_mem : ∀ j, i (s j) ∈ S := fun j => by
            rw [← hs_vis j]
            exact Finset.mem_image.mpr ⟨s j, Finset.mem_Icc.mpr ⟨le_rfl, (hs_lt j).le⟩, rfl⟩
          obtain ⟨lStar, hlStarS, σ, hσ, hσ_eq⟩ := exists_subseq_const_of_mem_finset his_mem
          obtain ⟨τ, hτ, w, hw⟩ := exists_subseq_weak_tendsto (fun t => x (s (σ t) + 1))
            (norm_nonneg (x 0)) (fun t => hnorm_bound _)
          let ρ : ℕ → ℕ := σ ∘ τ
          have hρ : StrictMono ρ := hσ.comp hτ
          have hS'_card : (S.erase lStar).card = m - 1 := by
            rw [Finset.card_erase_of_mem hlStarS, hScard]
          have hS'_ne : (S.erase lStar).Nonempty := Finset.card_pos.mp (by omega)
          have hIH := ih (m - 1) (by omega) (S.erase lStar) hS'_card hS'_ne
            (fun t => s (ρ t) + 1) (fun t => q (ρ t)) w v
            (fun t => by omega)
            (tendsto_atTop_mono (fun t => by
              change p (ρ t) ≤ s (ρ t) + 1
              have := (Finset.mem_Icc.mp (hs_mem (ρ t))).1; omega)
              (hp_tend.comp hρ.tendsto_atTop))
            (fun t => by have := hs_lt (ρ t); omega)
            (fun t => by rw [hs_next_vis (ρ t), show i (s (ρ t)) = lStar from hσ_eq (τ t)])
            hw
            (fun z => (hv z).comp hρ.tendsto_atTop)
          have hwv : w = v := hIH.1
          have hdiff_tend : Tendsto (fun t => ‖x (s (ρ t) + 1) - x (s (ρ t))‖) atTop (𝓝 0) := by
            have hs_tend : Tendsto (fun t => s (ρ t)) atTop atTop :=
              tendsto_atTop_mono (fun t => (Finset.mem_Icc.mp (hs_mem (ρ t))).1)
                (hp_tend.comp hρ.tendsto_atTop)
            have h := hstep_zero.comp hs_tend
            refine h.congr fun t => ?_
            simp only [Function.comp_apply, norm_sub_rev]
          have hxs_weak : ∀ z : H, Tendsto (fun t => ⟪x (s (ρ t)), z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ) := by
            rw [← hwv]
            exact weak_tendsto_of_norm_sub_tendsto_zero hw hdiff_tend
          have hvlStar : v ∈ A lStar := by
            refine mem_of_weak_tendsto (hclosed lStar) (hconv lStar) ⟨0, hzero_mem lStar⟩
              (fun t => ?_) hxs_weak
            have hs_pos : 1 ≤ s (ρ t) := le_trans (hp_pos (ρ t)) (Finset.mem_Icc.mp (hs_mem (ρ t))).1
            have h1 := (hproj (s (ρ t) - 1)).1
            have hsub : s (ρ t) - 1 + 1 = s (ρ t) := by omega
            rw [hsub, show i (s (ρ t)) = lStar from hσ_eq (τ t)] at h1
            exact h1
          intro k hkS
          by_cases hkl : k = lStar
          · exact hkl ▸ hvlStar
          · rw [← hwv]
            exact hIH.2 k (Finset.mem_erase.mpr ⟨hkl, hkS⟩)
        -- Claim C: u = v using weak-internal-point telescoping on a = u and a = v
        have hinner_eq : ∀ a : H, (∀ k ∈ S, a ∈ A k) → ⟪u - v, a⟫_ℝ = 0 := by
          intro a haS
          obtain ⟨C, hC0, hCest⟩ := hblock_est S a haS
          have hzero : Tendsto (fun j => ⟪x (p j) - x (q j), a⟫_ℝ) atTop (𝓝 0) := by
            have hq_tend : Tendsto q atTop atTop := tendsto_atTop_mono hpq hp_tend
            have hnorm_diff : Tendsto (fun j => C * (‖x (p j)‖ ^ 2 - ‖x (q j)‖ ^ 2)) atTop (𝓝 0) := by
              have hd : Tendsto (fun j => ‖x (p j)‖ ^ 2 - ‖x (q j)‖ ^ 2) atTop (𝓝 (Lnorm - Lnorm)) :=
                (hLnorm.comp hp_tend).sub (hLnorm.comp hq_tend)
              rw [sub_self] at hd
              simpa using hd.const_mul C
            have habs_tend : Tendsto (fun j => |⟪x (p j) - x (q j), a⟫_ℝ|) atTop (𝓝 0) := by
              refine squeeze_zero (fun j => abs_nonneg _) (fun j => hCest (p j) (q j) (hpq j) ?_) hnorm_diff
              intro n hn
              rw [← hvis j]
              exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
            exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tend)
          have hlim : Tendsto (fun j => ⟪x (p j) - x (q j), a⟫_ℝ) atTop (𝓝 ⟪u - v, a⟫_ℝ) := by
            simpa [inner_sub_left] using (hu a).sub (hv a)
          exact tendsto_nhds_unique hlim hzero
        have h1 := hinner_eq u huS
        have h2 := hinner_eq v hvS
        have hsq : ‖u - v‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_right, h1, h2, sub_self]
        have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact ⟨huv, huS⟩
  -- Deduce weakLimits x = {0}
  ext w
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, hφ, hφ_lim⟩
    let p : ℕ → ℕ := fun j => φ (j + 1)
    have hp_pos : ∀ j, 1 ≤ p j := fun j =>
      le_trans (Nat.succ_le_succ (Nat.zero_le j)) (hφ.id_le (j + 1))
    have hp_tend : Tendsto p atTop atTop :=
      hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    have hu : ∀ z : H, Tendsto (fun j => ⟪x (p j), z⟫_ℝ) atTop (𝓝 ⟪w, z⟫_ℝ) := fun z =>
      (hφ_lim z).comp (tendsto_add_atTop_nat 1)
    have hex_q : ∀ j, ∃ q ≥ p j, (Finset.Icc (p j) q).image i = Finset.univ := by
      intro j
      have hf : ∀ k : Fin K, ∃ n ≥ p j, i n = k := fun k => hfreq k (p j)
      let f : Fin K → ℕ := fun k => Classical.choose (hf k)
      let q := Finset.univ.sup f
      have hKpos : 0 < K := by omega
      let k0 : Fin K := ⟨0, hKpos⟩
      have hpq : p j ≤ q := le_trans (Classical.choose_spec (hf k0)).1
        (Finset.le_sup (f := f) (Finset.mem_univ k0))
      refine ⟨q, hpq, ?_⟩
      ext k
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, iff_true]
      exact ⟨f k, ⟨(Classical.choose_spec (hf k)).1, Finset.le_sup (f := f) (Finset.mem_univ k)⟩,
        (Classical.choose_spec (hf k)).2⟩
    let q : ℕ → ℕ := fun j => Classical.choose (hex_q j)
    have hpq : ∀ j, p j ≤ q j := fun j => (Classical.choose_spec (hex_q j)).1
    have hq_vis : ∀ j, (Finset.Icc (p j) (q j)).image i = Finset.univ := fun j =>
      (Classical.choose_spec (hex_q j)).2
    obtain ⟨τ, hτ, v, hv⟩ := exists_subseq_weak_tendsto (fun j => x (q j))
      (norm_nonneg (x 0)) (fun j => hnorm_bound _)
    have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hres := hmain_ind K Finset.univ (by simp) huniv_ne
      (fun t => p (τ t)) (fun t => q (τ t)) w v
      (fun t => hp_pos (τ t))
      (hp_tend.comp hτ.tendsto_atTop)
      (fun t => hpq (τ t))
      (fun t => hq_vis (τ t))
      (fun z => (hu z).comp hτ.tendsto_atTop)
      hv
    have hw_inter : w ∈ ⋂ k, A k := Set.mem_iInter.mpr fun k => hres.2 k (Finset.mem_univ k)
    rw [hinter] at hw_inter
    exact Set.mem_singleton_iff.mp hw_inter
  · rintro rfl
    obtain ⟨φ, hφ, w, hw⟩ := exists_subseq_weak_tendsto x (norm_nonneg (x 0)) hnorm_bound
    have hw0 : w = 0 := by
      -- Reuse the forward direction on w
      let p : ℕ → ℕ := fun j => φ (j + 1)
      have hp_pos : ∀ j, 1 ≤ p j := fun j =>
        le_trans (Nat.succ_le_succ (Nat.zero_le j)) (hφ.id_le (j + 1))
      have hp_tend : Tendsto p atTop atTop :=
        hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
      have hu : ∀ z : H, Tendsto (fun j => ⟪x (p j), z⟫_ℝ) atTop (𝓝 ⟪w, z⟫_ℝ) := fun z =>
        (hw z).comp (tendsto_add_atTop_nat 1)
      have hex_q : ∀ j, ∃ q ≥ p j, (Finset.Icc (p j) q).image i = Finset.univ := by
        intro j
        have hf : ∀ k : Fin K, ∃ n ≥ p j, i n = k := fun k => hfreq k (p j)
        let f : Fin K → ℕ := fun k => Classical.choose (hf k)
        let q := Finset.univ.sup f
        let k0 : Fin K := ⟨0, by omega⟩
        refine ⟨q, le_trans (Classical.choose_spec (hf k0)).1 (Finset.le_sup (f := f) (Finset.mem_univ k0)), ?_⟩
        ext k
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, iff_true]
        exact ⟨f k, ⟨(Classical.choose_spec (hf k)).1, Finset.le_sup (f := f) (Finset.mem_univ k)⟩,
          (Classical.choose_spec (hf k)).2⟩
      let q : ℕ → ℕ := fun j => Classical.choose (hex_q j)
      obtain ⟨τ, hτ, v, hv⟩ := exists_subseq_weak_tendsto (fun j => x (q j))
        (norm_nonneg (x 0)) (fun j => hnorm_bound _)
      have hres := hmain_ind K Finset.univ (by simp) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun t => p (τ t)) (fun t => q (τ t)) w v
        (fun t => hp_pos (τ t))
        (hp_tend.comp hτ.tendsto_atTop)
        (fun t => (Classical.choose_spec (hex_q (τ t))).1)
        (fun t => (Classical.choose_spec (hex_q (τ t))).2)
        (fun z => (hu z).comp hτ.tendsto_atTop)
        hv
      have hw_inter : w ∈ ⋂ k, A k := Set.mem_iInter.mpr fun k => hres.2 k (Finset.mem_univ k)
      rw [hinter] at hw_inter
      exact Set.mem_singleton_iff.mp hw_inter
    exact ⟨φ, hφ, hw0 ▸ hw⟩

end MainProof

end OMA.P_arxiv_2112_05094

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_05094.main := by
  intro H _ _ _ K hK A hclosed hconv hinter i hfreq x hproj
  constructor
  · intro hwin
    exact OMA.P_arxiv_2112_05094.weak_limits_eq_zero K hK A hclosed hconv hinter i hfreq x hproj hwin
  · intro hsub v
    have hwin : ∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k := by
      intro k a ha
      obtain ⟨S, _, hAS⟩ := hsub k
      rw [hAS] at ha ⊢
      exact ⟨1, one_pos, S.smul_mem (-1 : ℝ) ha⟩
    have hW := OMA.P_arxiv_2112_05094.weak_limits_eq_zero K hK A hclosed hconv hinter i hfreq x hproj hwin
    -- Boundedness of x
    have hzero_mem : ∀ k, (0 : H) ∈ A k := fun k => by
      have h0 : (0 : H) ∈ ⋂ j, A j := by rw [hinter]; exact Set.mem_singleton 0
      exact Set.mem_iInter.mp h0 k
    have hnorm_anti : Antitone (fun n => ‖x n‖ ^ 2) := by
      refine antitone_nat_of_succ_le fun n => ?_
      have h0 := OMA.P_arxiv_2112_05094.proj_inner_le_zero (hconv (i (n + 1))) (hproj n).1 (hproj n).2
        0 (hzero_mem (i (n + 1)))
      rw [zero_sub, inner_neg_right] at h0
      have h : x n = (x n - x (n + 1)) + x (n + 1) := by abel
      have hid : ‖x n‖ ^ 2 - ‖x (n + 1)‖ ^ 2 =
          ‖x n - x (n + 1)‖ ^ 2 + 2 * inner ℝ (x n - x (n + 1)) (x (n + 1)) := by
        conv_lhs => rw [h]
        rw [norm_add_sq_real]
        ring
      nlinarith [sq_nonneg ‖x n - x (n + 1)‖]
    have hnorm_bound : ∀ n, ‖x n‖ ≤ ‖x 0‖ := fun n => by
      have hsq : ‖x n‖ ^ 2 ≤ ‖x 0‖ ^ 2 := hnorm_anti (Nat.zero_le n)
      nlinarith [norm_nonneg (x n), norm_nonneg (x 0)]
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq_bad⟩ := hnot
    -- Extract a strictly increasing sequence of bad indices
    let bad : ℕ → ℕ :=
      Nat.rec (Classical.choose (hfreq_bad 0)) fun _ prev =>
        Classical.choose (hfreq_bad (prev + 1))
    have hbad_mono : StrictMono bad := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      have h := (Classical.choose_spec (hfreq_bad (bad k + 1))).1
      change bad k < Classical.choose (hfreq_bad (bad k + 1))
      omega
    have hbad_far : ∀ k, ε ≤ |inner ℝ (x (bad k)) v| := by
      intro k
      cases k with
      | zero =>
        change ε ≤ |inner ℝ (x (Classical.choose (hfreq_bad 0))) v|
        simpa [Real.dist_eq] using (Classical.choose_spec (hfreq_bad 0)).2
      | succ k =>
        change ε ≤ |inner ℝ (x (Classical.choose (hfreq_bad (bad k + 1)))) v|
        simpa [Real.dist_eq] using (Classical.choose_spec (hfreq_bad (bad k + 1))).2
    obtain ⟨σ, hσ, w, hw⟩ := OMA.P_arxiv_2112_05094.exists_subseq_weak_tendsto
      (fun k => x (bad k)) (norm_nonneg (x 0)) (fun k => hnorm_bound _)
    have hw_mem : w ∈ OMA.S_arxiv_2112_05094.weakLimits x :=
      ⟨bad ∘ σ, hbad_mono.comp hσ, hw⟩
    rw [hW] at hw_mem
    have hw0 : w = 0 := Set.mem_singleton_iff.mp hw_mem
    have htend0 : Filter.Tendsto (fun k => |inner ℝ (x (bad (σ k))) v|) Filter.atTop (nhds 0) := by
      have h := (hw v).abs
      simpa [hw0] using h
    have hge : ε ≤ 0 := ge_of_tendsto' htend0 fun k => hbad_far (σ k)
    linarith
