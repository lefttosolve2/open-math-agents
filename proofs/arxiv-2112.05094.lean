import OMAStatements.S_arxiv_2112_05094
import Mathlib

namespace OMA.Proof2112
open Filter Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- weak limit of `y` along the ultrafilter `U`. -/
def IsWL (U : Ultrafilter ℕ) (y : ℕ → H) (w : H) : Prop :=
  ∀ v : H, Tendsto (fun n => inner ℝ (y n) v) (U : Filter ℕ) (𝓝 (inner ℝ w v))

lemma real_lim_exists (U : Ultrafilter ℕ) (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C) :
    ∃ l, Tendsto f (U : Filter ℕ) (𝓝 l) := by
  have hc : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  have hle : (U.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [le_principal_iff]
    refine Filter.mem_map.2 (Filter.univ_mem' fun n => ?_)
    have := hf n
    exact ⟨by linarith [neg_abs_le (f n)], by linarith [le_abs_self (f n)]⟩
  obtain ⟨l, -, hl⟩ := hc.ultrafilter_le_nhds (U.map f) hle
  exact ⟨l, hl⟩

lemma IsWL.exists (U : Ultrafilter ℕ) {y : ℕ → H} (C : ℝ) (hy : ∀ n, ‖y n‖ ≤ C) :
    ∃ w, IsWL U y w := by
  have hlim : ∀ v : H, ∃ l, Tendsto (fun n => inner ℝ (y n) v) (U : Filter ℕ) (𝓝 l) := by
    intro v
    refine real_lim_exists U _ (C * ‖v‖) fun n => ?_
    calc |inner ℝ (y n) v| ≤ ‖y n‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ C * ‖v‖ := by gcongr; exact hy n
  choose L hL using hlim
  have hadd : ∀ v₁ v₂, L (v₁ + v₂) = L v₁ + L v₂ := by
    intro v₁ v₂
    have h1 : Tendsto (fun n => inner ℝ (y n) (v₁ + v₂)) (U : Filter ℕ) (𝓝 (L v₁ + L v₂)) := by
      simp only [inner_add_right]; exact (hL v₁).add (hL v₂)
    exact tendsto_nhds_unique (hL _) h1
  have hsmul : ∀ (c : ℝ) v, L (c • v) = c * L v := by
    intro c v
    have h1 : Tendsto (fun n => inner ℝ (y n) (c • v)) (U : Filter ℕ) (𝓝 (c * L v)) := by
      simp only [inner_smul_right]; exact (hL v).const_mul c
    exact tendsto_nhds_unique (hL _) h1
  have hbd : ∀ v, ‖L v‖ ≤ C * ‖v‖ := by
    intro v
    have : Tendsto (fun n => |inner ℝ (y n) v|) (U : Filter ℕ) (𝓝 |L v|) := (hL v).abs
    rw [Real.norm_eq_abs]
    refine le_of_tendsto this (Filter.Eventually.of_forall fun n => ?_)
    calc |inner ℝ (y n) v| ≤ ‖y n‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ C * ‖v‖ := by gcongr; exact hy n
  let ℓ : H →L[ℝ] ℝ := LinearMap.mkContinuous ⟨⟨L, hadd⟩, hsmul⟩ C hbd
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hL v

lemma IsWL.unique {U : Ultrafilter ℕ} {y : ℕ → H} {w w' : H} (h : IsWL U y w) (h' : IsWL U y w') :
    w = w' := by
  have : ∀ v, inner ℝ w v = inner ℝ w' v := fun v => tendsto_nhds_unique (h v) (h' v)
  have h2 : inner ℝ (w - w') (w - w') = 0 := by rw [inner_sub_left, this (w - w'), sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)

lemma IsWL.congr {U : Ultrafilter ℕ} {y z : ℕ → H} {w : H} (h : IsWL U y w)
    (hz : ∀ᶠ n in (U : Filter ℕ), y n = z n) : IsWL U z w := fun v =>
  (h v).congr' (hz.mono fun n hn => by rw [hn])

lemma IsWL.of_small {U : Ultrafilter ℕ} {y z : ℕ → H} {w : H} (h : IsWL U y w)
    (hz : Tendsto (fun n => ‖y n - z n‖) (U : Filter ℕ) (𝓝 0)) : IsWL U z w := by
  intro v
  have h1 : Tendsto (fun n => inner ℝ (y n - z n) v) (U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hz.mul_const ‖v‖)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (y n - z n) v
  have h2 := (h v).sub h1
  simp only [sub_zero] at h2
  refine h2.congr (fun n => ?_)
  simp [inner_sub_left]

lemma IsWL.mem {U : Ultrafilter ℕ} {y : ℕ → H} {w : H} {A : Set H} (hA : IsClosed A)
    (hc : Convex ℝ A) (h : IsWL U y w) (hy : ∀ᶠ n in (U : Filter ℕ), y n ∈ A) : w ∈ A := by
  by_contra hw
  obtain ⟨f, c, hfc, hcA⟩ := geometric_hahn_banach_point_closed hc hA hw
  -- f : H →L[ℝ] ℝ, f w < c < f a
  let v := (InnerProductSpace.toDual ℝ H).symm f
  have hv : ∀ z, inner ℝ z v = f z := by
    intro z
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have h1 : Tendsto (fun n => inner ℝ (y n) v) (U : Filter ℕ) (𝓝 (inner ℝ w v)) := h v
  rw [hv] at h1
  have h3 : ∀ᶠ n in (U : Filter ℕ), c < inner ℝ (y n) v := hy.mono fun n hn => by rw [hv]; exact hcA _ hn
  have := ge_of_tendsto h1 (h3.mono fun n hn => hn.le)
  linarith

/-- weak convergence to zero from ultrafilter limits. -/
lemma weak_conv_of_wl (x : ℕ → H) (C : ℝ) (hC : ∀ n, ‖x n‖ ≤ C)
    (h0 : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ w, IsWL U x w → w = 0) (v : H) :
    Tendsto (fun n => inner ℝ (x n) v) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hinf : ∀ N, ∃ n ≥ N, ε ≤ |inner ℝ (x n) v| := by
    intro N
    obtain ⟨n, hn, h⟩ := hcon N
    exact ⟨n, hn, by simpa [Real.dist_eq] using h⟩
  have hne : NeBot (atTop ⊓ 𝓟 {n | ε ≤ |inner ℝ (x n) v|}) := by
    rw [inf_principal_neBot_iff]
    intro s hs
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hs
    obtain ⟨n, hn, h⟩ := hinf N
    exact ⟨n, hN n hn, h⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {n | ε ≤ |inner ℝ (x n) v|})
  have hUa : (U : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have hUs : {n | ε ≤ |inner ℝ (x n) v|} ∈ (U : Filter ℕ) :=
    hU (mem_inf_of_right (mem_principal_self _))
  obtain ⟨w, hw⟩ := IsWL.exists U C hC
  have := h0 U hUa w hw
  subst this
  have h1 := hw v
  simp only [inner_zero_left] at h1
  have h2 : Tendsto (fun n => |inner ℝ (x n) v|) (U : Filter ℕ) (𝓝 0) := by simpa using h1.abs
  have h4 : ∀ᶠ n in (U : Filter ℕ), |inner ℝ (x n) v| < ε := (h2.eventually (gt_mem_nhds hε))
  obtain ⟨n, hn1, hn2⟩ := (Filter.Eventually.and (show ∀ᶠ n in (U : Filter ℕ), ε ≤ |inner ℝ (x n) v| from hUs) h4).exists
  exact absurd hn1 (not_le.2 hn2)

structure Setup (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : ℕ) where
  A : Fin K → Set H
  cl : ∀ k, IsClosed (A k)
  cv : ∀ k, Convex ℝ (A k)
  zero : ∀ k, (0 : H) ∈ A k
  i : ℕ → Fin K
  inf : ∀ (k : Fin K) (N : ℕ), ∃ n ≥ N, i n = k
  x : ℕ → H
  mem : ∀ n, x (n + 1) ∈ A (i (n + 1))
  near : ∀ n, ∀ y ∈ A (i (n + 1)), ‖x n - x (n + 1)‖ ≤ ‖x n - y‖

namespace Setup
variable {K : ℕ} (S : Setup H K)

lemma var_ineq (n : ℕ) (y : H) (hy : y ∈ S.A (S.i (n + 1))) :
    inner ℝ (S.x n - S.x (n + 1)) (y - S.x (n + 1)) ≤ 0 := by
  have hv := S.mem n
  have hne : Nonempty (S.A (S.i (n + 1))) := ⟨⟨_, hv⟩⟩
  have : ‖S.x n - S.x (n + 1)‖ = ⨅ w : S.A (S.i (n + 1)), ‖S.x n - w‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => S.near n w w.2
    · exact ciInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ norm_nonneg _⟩ (⟨S.x (n + 1), hv⟩ : S.A (S.i (n + 1)))
  exact (norm_eq_iInf_iff_real_inner_le_zero (S.cv _) hv).1 this y hy

lemma pyth (n : ℕ) (y : H) (hy : y ∈ S.A (S.i (n + 1))) :
    ‖S.x n - S.x (n + 1)‖ ^ 2 + ‖S.x (n + 1) - y‖ ^ 2 ≤ ‖S.x n - y‖ ^ 2 := by
  have h1 := S.var_ineq n y hy
  have h2 : S.x n - y = (S.x n - S.x (n + 1)) + (S.x (n + 1) - y) := by abel
  have h3 : inner ℝ (S.x n - S.x (n + 1)) (S.x (n + 1) - y) =
      - inner ℝ (S.x n - S.x (n + 1)) (y - S.x (n + 1)) := by
    rw [← inner_neg_right]; congr 1; abel
  rw [h2, norm_add_sq_real, h3]
  linarith

lemma sq_drop (n : ℕ) : ‖S.x n - S.x (n + 1)‖ ^ 2 ≤ ‖S.x n‖ ^ 2 - ‖S.x (n + 1)‖ ^ 2 := by
  have := S.pyth n 0 (S.zero _)
  simp only [sub_zero] at this
  linarith

lemma norm_succ_le (n : ℕ) : ‖S.x (n + 1)‖ ≤ ‖S.x n‖ := by
  have := S.sq_drop n
  have h0 : 0 ≤ ‖S.x n - S.x (n + 1)‖ ^ 2 := sq_nonneg _
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h (norm_nonneg _) (two_ne_zero)
  linarith

lemma norm_anti : Antitone fun n => ‖S.x n‖ := antitone_nat_of_succ_le S.norm_succ_le

lemma norm_le (n : ℕ) : ‖S.x n‖ ≤ ‖S.x 0‖ := S.norm_anti (Nat.zero_le n)

lemma step_ineq (n : ℕ) (a : H) (ha : a ∈ S.A (S.i (n + 1))) :
    ‖S.x (n + 1)‖ ^ 2 - ‖S.x n‖ ^ 2 ≤ 2 * inner ℝ (S.x (n + 1) - S.x n) a := by
  have h := S.pyth n a ha
  have h2 : ‖S.x (n + 1) - a‖ ^ 2 ≤ ‖S.x n - a‖ ^ 2 := by
    have := sq_nonneg ‖S.x n - S.x (n + 1)‖
    linarith
  rw [norm_sub_sq_real, norm_sub_sq_real] at h2
  rw [inner_sub_left]
  linarith

lemma stretch (I : Finset (Fin K)) (a : H) (ha : ∀ k ∈ I, a ∈ S.A k) (n : ℕ) :
    ∀ d : ℕ, (∀ t, n < t → t ≤ n + d → S.i t ∈ I) →
      ‖S.x (n + d)‖ ^ 2 - ‖S.x n‖ ^ 2 ≤ 2 * inner ℝ (S.x (n + d) - S.x n) a := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hI
    have h1 := ih fun t h1 h2 => hI t h1 (by omega)
    have h2 := S.step_ineq (n + d) a (ha _ (hI (n + d + 1) (by omega) le_rfl))
    have h3 : inner ℝ (S.x (n + (d + 1)) - S.x n) a =
        inner ℝ (S.x (n + d + 1) - S.x (n + d)) a + inner ℝ (S.x (n + d) - S.x n) a := by
      rw [← inner_add_left]; congr 1; rw [← add_assoc]; abel
    rw [h3, ← add_assoc]
    linarith


lemma mem_pos (t : ℕ) (ht : 0 < t) : S.x t ∈ S.A (S.i t) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  exact S.mem m

lemma norm_sq_tendsto : ∃ R2 : ℝ, Tendsto (fun n => ‖S.x n‖ ^ 2) atTop (𝓝 R2) := by
  have hanti : Antitone fun n => ‖S.x n‖ ^ 2 := fun a b hab =>
    pow_le_pow_left₀ (norm_nonneg _) (S.norm_anti hab) 2
  exact ⟨_, tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨_, h⟩ => h ▸ sq_nonneg _⟩⟩

/-- key lemma: along a window family with indices in `I`, `⟪w' - w, a⟫ ≥ 0` for `a` in all `A k`, `k ∈ I`. -/
lemma key (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (I : Finset (Fin K))
    (g f : ℕ → ℕ) (hg : ∀ n, n ≤ g n) (hgf : ∀ n, g n < f n)
    (win : ∀ n t, g n < t → t < f n → S.i t ∈ I) {w w' : H}
    (hw : IsWL U (fun n => S.x (g n)) w) (hw' : IsWL U (fun n => S.x (f n)) w')
    (a : H) (ha : ∀ k ∈ I, a ∈ S.A k) : 0 ≤ inner ℝ (w' - w) a := by
  obtain ⟨R2, hR⟩ := S.norm_sq_tendsto
  have hgt : Tendsto g (U : Filter ℕ) atTop :=
    tendsto_atTop_mono hg (tendsto_id.mono_left hU)
  have hft : Tendsto (fun n => f n - 1) (U : Filter ℕ) atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hgt
    have := hgf n; omega
  have hft' : Tendsto f (U : Filter ℕ) atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hgt
    have := hgf n; omega
  have h1 : Tendsto (fun n => ‖S.x (g n)‖ ^ 2) (U : Filter ℕ) (𝓝 R2) := hR.comp hgt
  have h2 : Tendsto (fun n => ‖S.x (f n - 1)‖ ^ 2) (U : Filter ℕ) (𝓝 R2) := hR.comp hft
  have h3 : Tendsto (fun n => ‖S.x (f n)‖ ^ 2) (U : Filter ℕ) (𝓝 R2) := hR.comp hft'
  -- small step at the end of the window
  have hsq : Tendsto (fun n => ‖S.x (f n - 1) - S.x (f n)‖ ^ 2) (U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) (by simpa using h2.sub h3)
    have hf1 : f n - 1 + 1 = f n := by have := hgf n; omega
    have := S.sq_drop (f n - 1)
    rwa [hf1] at this
  have hs : Tendsto (fun n => ‖S.x (f n - 1) - S.x (f n)‖) (U : Filter ℕ) (𝓝 0) := by
    have := hsq.sqrt
    simp only [Real.sqrt_zero] at this
    refine this.congr (fun n => ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have hlow : Tendsto (fun n => (‖S.x (f n - 1)‖ ^ 2 - ‖S.x (g n)‖ ^ 2) / 2
        - ‖S.x (f n - 1) - S.x (f n)‖ * ‖a‖) (U : Filter ℕ) (𝓝 0) := by
    have := ((h2.sub h1).div_const 2).sub (hs.mul_const ‖a‖)
    simpa using this
  have hlim : Tendsto (fun n => inner ℝ (S.x (f n) - S.x (g n)) a) (U : Filter ℕ)
      (𝓝 (inner ℝ (w' - w) a)) := by
    have := (hw' a).sub (hw a)
    simpa [inner_sub_left] using this
  refine le_of_tendsto_of_tendsto' hlow hlim (fun n => ?_)
  have hf1 : g n + (f n - 1 - g n) = f n - 1 := by have := hgf n; omega
  have hst := S.stretch I a ha (g n) (f n - 1 - g n) (by
    intro t h1 h2
    exact win n t h1 (by have := hgf n; omega))
  rw [hf1] at hst
  have hcs : inner ℝ (S.x (f n - 1) - S.x (f n)) a ≤ ‖S.x (f n - 1) - S.x (f n)‖ * ‖a‖ := by
    have := abs_real_inner_le_norm (S.x (f n - 1) - S.x (f n)) a
    linarith [le_abs_self (inner ℝ (S.x (f n - 1) - S.x (f n)) a)]
  have hsplit : inner ℝ (S.x (f n) - S.x (g n)) a =
      inner ℝ (S.x (f n - 1) - S.x (g n)) a - inner ℝ (S.x (f n - 1) - S.x (f n)) a := by
    rw [← inner_sub_left]; congr 1; abel
  rw [hsplit]
  linarith

/-- common scaling for finitely many weak internal points -/
lemma common_scale (hW : ∀ k, ∀ a ∈ S.A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ S.A k)
    (I : Finset (Fin K)) (b : H) (hb : ∀ k ∈ I, b ∈ S.A k) :
    ∃ l : ℝ, 0 < l ∧ ∀ k ∈ I, (-l) • b ∈ S.A k := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert p I hp ih =>
    obtain ⟨l1, hl1, h1⟩ := ih fun k hk => hb k (Finset.mem_insert_of_mem hk)
    obtain ⟨l2, hl2, h2⟩ := hW p b (hb p (Finset.mem_insert_self _ _))
    refine ⟨min l1 l2, lt_min hl1 hl2, ?_⟩
    have key : ∀ k, ∀ l l' : ℝ, 0 < l' → l' ≤ l → (-l) • b ∈ S.A k → (-l') • b ∈ S.A k := by
      intro k l l' hl' hle hmem
      have hl : 0 < l := lt_of_lt_of_le hl' hle
      have := (S.cv k).smul_mem_of_zero_mem (S.zero k) hmem
        (show l' / l ∈ Set.Icc (0 : ℝ) 1 from ⟨by positivity, (div_le_one hl).2 hle⟩)
      convert this using 1
      rw [smul_smul]; congr 1; field_simp
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact key _ _ _ (lt_min hl1 hl2) (min_le_right _ _) h2
    · exact key _ _ _ (lt_min hl1 hl2) (min_le_left _ _) (h1 k hk)


lemma pigeon (U : Ultrafilter ℕ) {y : ℕ → H} {v z : H} (q : ℕ → Fin K)
    (hy : ∀ᶠ n in (U : Filter ℕ), y n ∈ S.A (q n) ∧ z ∉ S.A (q n)) (h : IsWL U y v) : v ≠ z := by
  classical
  have hex : ∃ p, ∀ᶠ n in (U : Filter ℕ), q n = p := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ p, ∀ᶠ n in (U : Filter ℕ), q n ≠ p := hcon
    have h2 := Filter.eventually_all.2 h1
    obtain ⟨n, hn⟩ := h2.exists
    exact hn (q n) rfl
  obtain ⟨p, hp⟩ := hex
  have hmem : v ∈ S.A p := IsWL.mem (S.cl p) (S.cv p) h (by
    filter_upwards [hy, hp] with n h1 h2
    rw [← h2]; exact h1.1)
  intro hvz
  obtain ⟨n, h1, h2⟩ := (hy.and hp).exists
  apply h1.2
  rw [h2, ← hvz]
  exact hmem

structure Triple (U : Ultrafilter ℕ) (I : Finset (Fin K)) (g f : ℕ → ℕ) (w w' : H) : Prop where
  hg : ∀ n, n ≤ g n
  hgf : ∀ n, g n < f n
  win : ∀ n t, g n < t → t < f n → S.i t ∈ I
  hw : IsWL U (fun n => S.x (g n)) w
  hw' : IsWL U (fun n => S.x (f n)) w'
  hne : w ≠ w'

theorem no_triple (hW : ∀ k, ∀ a ∈ S.A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ S.A k)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∀ (c : ℕ) (I : Finset (Fin K)), I.card = c → ∀ (g f : ℕ → ℕ) (w w' : H),
      Triple S U I g f w w' → False := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro I hc g f w w' T
  by_cases h1 : ∀ k ∈ I, w' ∈ S.A k
  · by_cases h2 : ∀ k ∈ I, w ∈ S.A k
    · have hk1 := S.key U hU I g f T.hg T.hgf T.win T.hw T.hw' w h2
      obtain ⟨l, hl, hb⟩ := S.common_scale hW I w' h1
      have hk2 := S.key U hU I g f T.hg T.hgf T.win T.hw T.hw' ((-l) • w') hb
      rw [inner_smul_right] at hk2
      have h3 : inner ℝ (w' - w) w' ≤ 0 := by nlinarith
      have hz : inner ℝ (w' - w) (w' - w) ≤ 0 := by rw [inner_sub_right]; linarith
      have := real_inner_self_nonpos.1 hz
      exact T.hne (sub_eq_zero.1 this).symm
    · -- shrink the end of the windows
      push Not at h2
      obtain ⟨p, hpI, hpw⟩ := h2
      let Q : ℕ → ℕ → Prop := fun n t => g n < t ∧ t < f n ∧ w ∉ S.A (S.i t)
      let μ : ℕ → ℕ := fun n => if h : ∃ t, Q n t then Nat.find h else f n
      have hμ1 : ∀ n, (∃ t, Q n t) → Q n (μ n) := by
        intro n h
        simp only [μ, dif_pos h]
        exact Nat.find_spec h
      have hμ2 : ∀ n, (∃ t, Q n t) → ∀ t, g n < t → t < μ n → w ∈ S.A (S.i t) := by
        intro n h t ht1 ht2
        by_contra hcon
        have hQ : Q n t := ⟨ht1, lt_trans ht2 (hμ1 n h).2.1, hcon⟩
        have : μ n ≤ t := by
          simp only [μ, dif_pos h]
          exact Nat.find_min' h hQ
        omega
      have hμ3 : ∀ n, ¬ (∃ t, Q n t) → μ n = f n := by
        intro n h
        simp only [μ, dif_neg h]
      have hμf : ∀ n, μ n ≤ f n := by
        intro n
        by_cases h : ∃ t, Q n t
        · exact (hμ1 n h).2.1.le
        · exact (hμ3 n h).le
      have hgμ : ∀ n, g n < μ n := by
        intro n
        by_cases h : ∃ t, Q n t
        · exact (hμ1 n h).1
        · rw [hμ3 n h]; exact T.hgf n
      have hnoQ : ∀ n, ¬ (∃ t, Q n t) → ∀ t, g n < t → t < f n → w ∈ S.A (S.i t) := by
        intro n h t ht1 ht2
        by_contra hcon
        exact h ⟨t, ht1, ht2, hcon⟩
      obtain ⟨w2, hw2⟩ := IsWL.exists U ‖S.x 0‖ (fun n : ℕ => S.norm_le (μ n))
      have hne : w ≠ w2 := by
        by_cases hE : ∀ᶠ n in (U : Filter ℕ), ∃ t, Q n t
        · refine (S.pigeon U (fun n => S.i (μ n)) ?_ hw2).symm
          filter_upwards [hE] with n hn
          have := hμ1 n hn
          exact ⟨S.mem_pos _ (by have := this.1; omega), this.2.2⟩
        · have hE' : ∀ᶠ n in (U : Filter ℕ), ¬ ∃ t, Q n t := Ultrafilter.eventually_not.2 hE
          have hq : IsWL U (fun n => S.x (f n)) w2 :=
            hw2.congr (hE'.mono fun n hn => by simp only [hμ3 n hn])
          have := hq.unique T.hw'
          rw [this]; exact T.hne
      refine ih (I.filter (fun k => w ∈ S.A k)).card ?_ _ rfl g μ w w2 ⟨T.hg, hgμ, ?_, T.hw, hw2, hne⟩
      · rw [← hc]
        exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hpI, hpw⟩)
      · intro n t ht1 ht2
        have ht3 : t < f n := lt_of_lt_of_le ht2 (hμf n)
        refine Finset.mem_filter.2 ⟨T.win n t ht1 ht3, ?_⟩
        by_cases h : ∃ t, Q n t
        · exact hμ2 n h t ht1 ht2
        · exact hnoQ n h t ht1 ht3
  · -- shrink the start of the windows
    push Not at h1
    obtain ⟨p, hpI, hpw⟩ := h1
    let P : ℕ → ℕ → Prop := fun n t => g n < t ∧ t < f n ∧ w' ∉ S.A (S.i t)
    let ν : ℕ → ℕ := fun n => if h : ∃ t, P n t then Nat.findGreatest (P n) (f n) else g n
    have hν1 : ∀ n, (∃ t, P n t) → P n (ν n) := by
      intro n h
      obtain ⟨t, ht⟩ := h
      have h' : ∃ t, P n t := ⟨t, ht⟩
      simp only [ν, dif_pos h']
      exact Nat.findGreatest_spec (P := P n) ht.2.1.le ht
    have hν2 : ∀ n, (∃ t, P n t) → ∀ t, ν n < t → t < f n → w' ∈ S.A (S.i t) := by
      intro n h t ht1 ht2
      by_contra hcon
      have hP : P n t := ⟨lt_trans (hν1 n h).1 ht1, ht2, hcon⟩
      have : t ≤ ν n := by
        simp only [ν, dif_pos h]
        exact Nat.le_findGreatest ht2.le hP
      omega
    have hν3 : ∀ n, ¬ (∃ t, P n t) → ν n = g n := by
      intro n h
      simp only [ν, dif_neg h]
    have hgν : ∀ n, g n ≤ ν n := by
      intro n
      by_cases h : ∃ t, P n t
      · exact (hν1 n h).1.le
      · exact (hν3 n h).ge
    have hνf : ∀ n, ν n < f n := by
      intro n
      by_cases h : ∃ t, P n t
      · exact (hν1 n h).2.1
      · rw [hν3 n h]; exact T.hgf n
    have hnoP : ∀ n, ¬ (∃ t, P n t) → ∀ t, g n < t → t < f n → w' ∈ S.A (S.i t) := by
      intro n h t ht1 ht2
      by_contra hcon
      exact h ⟨t, ht1, ht2, hcon⟩
    obtain ⟨w2, hw2⟩ := IsWL.exists U ‖S.x 0‖ (fun n : ℕ => S.norm_le (ν n))
    have hne : w2 ≠ w' := by
      by_cases hE : ∀ᶠ n in (U : Filter ℕ), ∃ t, P n t
      · refine S.pigeon U (fun n => S.i (ν n)) ?_ hw2
        filter_upwards [hE] with n hn
        have := hν1 n hn
        exact ⟨S.mem_pos _ (by have := this.1; omega), this.2.2⟩
      · have hE' : ∀ᶠ n in (U : Filter ℕ), ¬ ∃ t, P n t := Ultrafilter.eventually_not.2 hE
        have hq : IsWL U (fun n => S.x (g n)) w2 :=
          hw2.congr (hE'.mono fun n hn => by simp only [hν3 n hn])
        have := hq.unique T.hw
        rw [this]; exact T.hne
    refine ih (I.filter (fun k => w' ∈ S.A k)).card ?_ _ rfl ν f w2 w'
      ⟨fun n => (T.hg n).trans (hgν n), hνf, ?_, hw2, T.hw', hne⟩
    · rw [← hc]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hpI, hpw⟩)
    · intro n t ht1 ht2
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · by_cases h : ∃ t, P n t
        · exact T.win n t (lt_of_le_of_lt (hgν n) ht1 |> fun h' => lt_of_le_of_lt (hgν n) ht1) ht2
        · exact T.win n t (lt_of_le_of_lt (hgν n) ht1) ht2
      · by_cases h : ∃ t, P n t
        · exact hν2 n h t ht1 ht2
        · exact hnoP n h t (lt_of_le_of_lt (hgν n) ht1) ht2

theorem wl_zero (hW : ∀ k, ∀ a ∈ S.A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ S.A k)
    (hint : ∀ w : H, (∀ k, w ∈ S.A k) → w = 0)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) {w : H} (h : IsWL U S.x w) : w = 0 := by
  classical
  by_contra hw0
  have hq : ∃ q, w ∉ S.A q := by
    by_contra hcon
    push Not at hcon
    exact hw0 (hint w hcon)
  obtain ⟨q, hq⟩ := hq
  have hex : ∀ n, ∃ t, n < t ∧ w ∉ S.A (S.i t) := by
    intro n
    obtain ⟨t, ht, hti⟩ := S.inf q (n + 1)
    exact ⟨t, by omega, by rw [hti]; exact hq⟩
  let f : ℕ → ℕ := fun n => Nat.find (hex n)
  have hf1 : ∀ n, n < f n ∧ w ∉ S.A (S.i (f n)) := fun n => Nat.find_spec (hex n)
  have hf2 : ∀ n t, n < t → t < f n → w ∈ S.A (S.i t) := by
    intro n t ht1 ht2
    by_contra hcon
    exact Nat.find_min (hex n) ht2 ⟨ht1, hcon⟩
  obtain ⟨w', hw'⟩ := IsWL.exists U ‖S.x 0‖ (fun n : ℕ => S.norm_le (f n))
  have hne : w' ≠ w := by
    refine S.pigeon U (fun n => S.i (f n)) ?_ hw'
    exact Filter.Eventually.of_forall fun n =>
      ⟨S.mem_pos _ (by have := (hf1 n).1; omega), (hf1 n).2⟩
  exact S.no_triple hW U hU _ (I := Finset.univ.filter (fun k => w ∈ S.A k)) rfl (fun n => n) f w w'
    ⟨fun n => le_rfl, fun n => (hf1 n).1, fun n t ht1 ht2 => Finset.mem_filter.2 ⟨Finset.mem_univ _, hf2 n t ht1 ht2⟩,
      h, hw', hne.symm⟩

end Setup

theorem weak_conv_all {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ℕ} (S : Setup H K) (hW : ∀ k, ∀ a ∈ S.A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ S.A k)
    (hint : ∀ w : H, (∀ k, w ∈ S.A k) → w = 0) (v : H) :
    Tendsto (fun n => inner ℝ (S.x n) v) atTop (𝓝 0) :=
  weak_conv_of_wl S.x ‖S.x 0‖ S.norm_le (fun U hU _ hw => S.wl_zero hW hint U hU hw) v

end OMA.Proof2112

open OMA.Proof2112 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_05094.main := by
  intro H _ _ _ K _ A hcl hcv hint i hi x hx
  have h0 : ∀ k, (0 : H) ∈ A k := by
    intro k
    have : (0 : H) ∈ ⋂ k, A k := by rw [hint]; exact rfl
    exact Set.mem_iInter.1 this k
  let S : Setup H K := ⟨A, hcl, hcv, h0, i, hi, x, fun n => (hx n).1, fun n => (hx n).2⟩
  have hint' : ∀ w : H, (∀ k, w ∈ S.A k) → w = 0 := by
    intro w hw
    have : w ∈ ⋂ k, A k := Set.mem_iInter.2 hw
    rw [hint] at this
    simpa using this
  have key : (∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) →
      ∀ v : H, Tendsto (fun n => inner ℝ (x n) v) atTop (𝓝 0) :=
    fun hW v => weak_conv_all S hW hint' v
  refine ⟨fun hW => ?_, fun hsub v => key ?_ v⟩
  · have hw := key hW
    ext w
    constructor
    · rintro ⟨φ, hφ, hlim⟩
      have h1 : ∀ v : H, inner ℝ w v = 0 := fun v =>
        tendsto_nhds_unique (hlim v) ((hw v).comp hφ.tendsto_atTop)
      have := h1 w
      simpa using this
    · intro hw0
      rw [Set.mem_singleton_iff] at hw0
      subst hw0
      exact ⟨id, strictMono_id, fun v => by simpa using hw v⟩
  · intro k a ha
    obtain ⟨T, -, hT⟩ := hsub k
    rw [hT] at ha ⊢
    exact ⟨1, one_pos, T.smul_mem _ ha⟩
