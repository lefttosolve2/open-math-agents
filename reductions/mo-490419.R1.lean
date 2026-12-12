import OMAStatements.S_mo_490419
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-
An inward radial shell with an embedded Kuperberg plug has a trapped trajectory
and no periodic orbit contained in the shell. Copies scaled by r in space and
r² in inverse time have cubic velocity, so they agree with the same radial field
at the seams. The proof below establishes the dynamical consequences of these
copies for the resulting flow.

For the plug, see K. Kuperberg, A smooth counterexample to the Seifert conjecture,
Ann. of Math. 140 (1994), 723–732, and Hurder–Rechtman, arXiv:1607.00731.
-/

namespace OMA.R_mo_490419_R1

open Filter Metric Set SignType
open scoped Topology RealInnerProductSpace
open OMA.S_mo_490419

private theorem radius_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by
  positivity

private theorem radius_step (n : ℕ) : 2 * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by
  rw [pow_succ]
  ring

private theorem radius_tendsto : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem exists_radius_lt {a : ℝ} (ha : 0 < a) : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < a :=
  ((tendsto_order.1 radius_tendsto).2 a ha).exists

private theorem radius_cover {a : ℝ} (ha : 0 < a) (h₁ : a < 1) :
    ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ a ∧ a < (1 / 2 : ℝ) ^ n := by
  classical
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ a := (exists_radius_lt ha).imp fun _ h => h.le
  cases hn : Nat.find hex with
  | zero =>
    have h := Nat.find_spec hex
    rw [hn] at h
    norm_num at h
    exact (not_le_of_gt h₁ h).elim
  | succ n =>
    refine ⟨n, hn ▸ Nat.find_spec hex, ?_⟩
    apply lt_of_not_ge
    apply Nat.find_min hex
    omega

private theorem norm_scale {r : ℝ} (hr : 0 ≤ r) (x : Space) :
    ‖r • x‖ = r * ‖x‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem normalize_shell {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : r ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r) :
    1 ≤ ‖r⁻¹ • x‖ ∧ ‖r⁻¹ • x‖ ≤ 2 := by
  constructor <;> rw [norm_scale (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
  · exact (le_div_iff₀ hr).2 (by simpa using hx.1)
  · simpa using (div_le_iff₀ hr).2 hx.2

private theorem normalized_boundary {V W : Space → Space}
    (hV : ∃ ε > (0 : ℝ), ∀ y : Space, (1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2) →
      (‖y‖ < 1 + ε ∨ 2 - ε < ‖y‖) → V y = (-‖y‖ ^ 2) • y)
    {r : ℝ} (hr : 0 < r)
    (hW : ∀ y : Space, (r ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * r) → W y = r ^ 3 • V (r⁻¹ • y))
    {x : Space} (hx : ‖x‖ = r) : W x = (-r ^ 2) • x := by
  have hn : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_scale (inv_nonneg.mpr hr.le), hx]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨ε, hε, hV⟩ := hV
  have hshell : 1 ≤ ‖r⁻¹ • x‖ ∧ ‖r⁻¹ • x‖ ≤ 2 := by
    rw [hn]
    norm_num
  have hv := hV _ hshell (Or.inl (by rw [hn]; linarith))
  rw [hW x ⟨hx.ge, by linarith⟩, hv, hn]
  simp only [one_pow, smul_smul]
  congr 1
  change r ^ 3 * (-1 * r⁻¹) = -(r ^ 2)
  field_simp

private theorem forward_barrier {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (hcross : ∀ s, f s = c → ∀ᶠ u in 𝓝 s, u < s → c < f u)
    {t : ℝ} (h₀ : f 0 < c) (ht : 0 ≤ t) : f t < c := by
  by_contra! hbad
  have hcompact : IsCompact (Icc (0 : ℝ) t ∩ f ⁻¹' {c}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht hf.continuousOn ⟨h₀.le, hbad⟩
  obtain ⟨s₀, hs₀, hleast⟩ := hcompact.exists_isLeast ⟨s, hs, hfs⟩
  have hfs₀ : f s₀ = c := hs₀.2
  have hs₀pos : 0 < s₀ := lt_of_le_of_ne hs₀.1.1 (by
    intro heq
    rw [← heq] at hfs₀
    exact h₀.ne hfs₀)
  have hleft : ∀ᶠ u in 𝓝[<] s₀, 0 < u ∧ u < s₀ ∧ c < f u := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hs₀pos),
      self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hcross s₀ hfs₀)] with u hu hus hcu
    exact ⟨hu, hus, hcu hus⟩
  obtain ⟨u, hu, hus, hcu⟩ := hleft.exists
  obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc hu.le hf.continuousOn ⟨h₀.le, hcu.le⟩
  exact (not_le_of_gt (hv.2.trans_lt hus)) (hleast ⟨⟨hv.1, hv.2.trans (hus.le.trans hs₀.1.2)⟩, hfv⟩)

private theorem boundary_sign {φ : Flow} {W : Space → Space}
    (hflow : ∀ x t, HasDerivAt (fun s => φ s x) (W (φ t x)) t)
    {r : ℝ} (hr : 0 < r) (hW : ∀ x, ‖x‖ = r → W x = (-r ^ 2) • x)
    {x : Space} {t : ℝ} (hx : ‖φ t x‖ = r) :
    ∀ᶠ s in 𝓝 t, (s < t → r ^ 2 < ‖φ s x‖ ^ 2) ∧
      (t < s → ‖φ s x‖ ^ 2 < r ^ 2) := by
  have hd := HasDerivAt.inner ℝ (hflow x t) (hflow x t)
  rw [hW _ hx] at hd
  simp only [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hx] at hd
  have hd' := hd.sub_const (r ^ 2)
  have hz : (fun s => ‖φ s x‖ ^ 2 - r ^ 2) t = 0 := by simp [hx]
  have hderiv : deriv (fun s => ‖φ s x‖ ^ 2 - r ^ 2) t < 0 := by
    rw [show deriv (fun s => ‖φ s x‖ ^ 2 - r ^ 2) t =
      -r ^ 2 * r ^ 2 + -r ^ 2 * r ^ 2 by
      simpa only [real_inner_self_eq_norm_sq] using hd'.deriv]
    have hpos : 0 < r ^ 2 * r ^ 2 := by positivity
    linarith
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg hderiv hz] with s hs
  constructor
  · intro hst
    have hsign : sign (‖φ s x‖ ^ 2 - r ^ 2) = 1 := by
      simpa only [sign_pos (sub_pos.mpr hst)] using hs
    exact sub_pos.mp (sign_eq_one_iff.mp hsign)
  · intro hts
    have hsign : sign (‖φ s x‖ ^ 2 - r ^ 2) = -1 := by
      simpa only [sign_neg (sub_neg.mpr hts)] using hs
    exact sub_neg.mp (sign_eq_neg_one_iff.mp hsign)

private theorem trajectory_rescale {φ : Flow} {V W : Space → Space}
    (hflow : ∀ x t, HasDerivAt (fun s => φ s x) (W (φ t x)) t)
    {r : ℝ} (hr : 0 < r)
    (hW : ∀ y : Space, (r ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * r) → W y = r ^ 3 • V (r⁻¹ • y))
    {x : Space} (hx : ∀ t, r < ‖φ t x‖ ∧ ‖φ t x‖ < 2 * r) :
    let γ := fun t : ℝ => r⁻¹ • φ ((r ^ 2)⁻¹ * t) x
    (∀ t, 1 < ‖γ t‖ ∧ ‖γ t‖ < 2) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  dsimp only
  constructor
  · intro t
    have h := hx ((r ^ 2)⁻¹ * t)
    constructor <;> rw [norm_scale (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    · exact (lt_div_iff₀ hr).2 (by simpa using h.1)
    · simpa using (div_lt_iff₀ hr).2 h.2
  · intro t
    have h := hx ((r ^ 2)⁻¹ * t)
    have hd := (hflow x ((r ^ 2)⁻¹ * t)).scomp t
      ((hasDerivAt_id' t).const_mul ((r ^ 2)⁻¹))
    simp only [mul_one, Function.comp_def] at hd
    have hd' := hd.const_smul r⁻¹
    rwa [hW _ ⟨h.1.le, h.2.le⟩, smul_smul, smul_smul,
      show r⁻¹ * (r ^ 2)⁻¹ * r ^ 3 = 1 by field_simp, one_smul] at hd'

private theorem trapped_rescale {φ : Flow} {V W : Space → Space}
    (huniq : ∀ γ : ℝ → Space, (∀ t ≥ 0, HasDerivAt γ (W (γ t)) t) →
      ∀ t ≥ 0, φ t (γ 0) = γ t)
    {r : ℝ} (hr : 0 < r)
    (hW : ∀ y : Space, (r ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * r) → W y = r ^ 3 • V (r⁻¹ • y))
    {γ : ℝ → Space}
    (hγ : ∀ t ≥ 0, (1 < ‖γ t‖ ∧ ‖γ t‖ < 2) ∧ HasDerivAt γ (V (γ t)) t) :
    ∃ x, ∀ t ≥ 0, r < ‖φ t x‖ ∧ ‖φ t x‖ < 2 * r := by
  let δ : ℝ → Space := fun t => r • γ (r ^ 2 * t)
  have hδ (t : ℝ) (ht : 0 ≤ t) : r < ‖δ t‖ ∧ ‖δ t‖ < 2 * r := by
    have h := (hγ (r ^ 2 * t) (mul_nonneg (sq_nonneg _) ht)).1
    change r < ‖r • γ (r ^ 2 * t)‖ ∧ ‖r • γ (r ^ 2 * t)‖ < 2 * r
    rw [norm_scale hr.le]
    constructor
    · simpa using mul_lt_mul_of_pos_left h.1 hr
    · simpa [mul_comm r] using mul_lt_mul_of_pos_left h.2 hr
  have hδ' (t : ℝ) (ht : 0 ≤ t) : HasDerivAt δ (W (δ t)) t := by
    have hd := (hγ (r ^ 2 * t) (mul_nonneg (sq_nonneg _) ht)).2.scomp t
      ((hasDerivAt_id' t).const_mul (r ^ 2))
    simp only [mul_one, Function.comp_def] at hd
    have hs := hδ t ht
    rw [hW (δ t) ⟨hs.1.le, hs.2.le⟩]
    change HasDerivAt δ (r ^ 3 • V (r⁻¹ • (r • γ (r ^ 2 * t)))) t
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, pow_succ', ← smul_smul]
    exact hd.const_smul r
  exact ⟨δ 0, fun t ht => huniq δ hδ' t ht ▸ hδ t ht⟩

-- Place an aperiodic plug in a radial flow box of the unit shell.
def H1 : Prop :=
  ∃ V : Space → Space, ContDiff ℝ 1 V ∧
    (∃ ε > (0 : ℝ), ∀ x : Space, (1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) →
      (‖x‖ < 1 + ε ∨ 2 - ε < ‖x‖) → V x = (-‖x‖ ^ 2) • x) ∧
    (∀ x, (1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) → V x ≠ 0) ∧
    (∃ γ : ℝ → Space, ∀ t ≥ 0,
      (1 < ‖γ t‖ ∧ ‖γ t‖ < 2) ∧ HasDerivAt γ (V (γ t)) t) ∧
    (∀ γ : ℝ → Space, (∀ t, 1 < ‖γ t‖ ∧ ‖γ t‖ < 2) →
      (∀ t, HasDerivAt γ (V (γ t)) t) → ∀ T > 0, γ T ≠ γ 0)

-- Glue cubic rescalings and extend outside the outer shell with a cutoff.
def H2 : Prop :=
  ∀ V : Space → Space, ContDiff ℝ 1 V →
    (∃ ε > (0 : ℝ), ∀ x : Space, (1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2) →
      (‖x‖ < 1 + ε ∨ 2 - ε < ‖x‖) → V x = (-‖x‖ ^ 2) • x) →
    ∃ W : Space → Space, ContDiff ℝ 1 W ∧ (∃ M : ℝ, ∀ x, ‖W x‖ ≤ M) ∧ W 0 = 0 ∧
      ∀ (n : ℕ) (x : Space), let r := (1 / 2 : ℝ) ^ n
        (r ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r) → W x = r ^ 3 • V (r⁻¹ • x)

-- Bounded C¹ vector fields have global C¹ flows, with forward uniqueness.
def H3 : Prop :=
  ∀ W : Space → Space, ContDiff ℝ 1 W → (∃ M : ℝ, ∀ x, ‖W x‖ ≤ M) →
    ∃ φ : Flow, IsC1Flow φ ∧
      (∀ x t, HasDerivAt (fun s => φ s x) (W (φ t x)) t) ∧
      (∀ γ : ℝ → Space, (∀ t ≥ 0, HasDerivAt γ (W (γ t)) t) →
        ∀ t ≥ 0, φ t (γ 0) = γ t)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_490419.main := by
  intro h1 h2 h3
  let radius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hradius (n : ℕ) : 2 * radius (n + 1) = radius n := radius_step n
  obtain ⟨V, hVc, hVrad, hVnz, ⟨γ, hγ⟩, haperiodic⟩ := h1
  obtain ⟨W, hWc, hWb, hW⟩ := h2 V hVc hVrad
  have hscaled (n : ℕ) (x : Space) (hx : radius n ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * radius n) :
      W x = radius n ^ 3 • V ((radius n)⁻¹ • x) := hW.2 n x hx
  have hboundary (n : ℕ) (x : Space) (hx : ‖x‖ = radius n) :
      W x = (-radius n ^ 2) • x := normalized_boundary hVrad (radius_pos n) (hscaled n) hx
  obtain ⟨φ, hφ, hode, huniq⟩ := h3 W hWc hWb
  have hzero := hφ.2.1
  have hadd := hφ.2.2
  have horigin : Stationary φ 0 := by
    have hpos : ∀ t ≥ 0, φ t 0 = 0 :=
      huniq (fun _ => 0) fun t _ => by rw [hW.1]; exact hasDerivAt_const t 0
    intro t
    obtain ht | ht := le_total 0 t
    · exact hpos t ht
    · have h := hadd t (-t) 0
      simpa only [add_neg_cancel, hzero, hpos (-t) (neg_nonneg.mpr ht)] using h.symm
  have hinward (n : ℕ) (x : Space) {t : ℝ} (hx : ‖x‖ < radius n) (ht : 0 ≤ t) :
      ‖φ t x‖ < radius n := by
    have hcont : Continuous fun u : ℝ => ‖φ u x‖ ^ 2 :=
      (continuous_iff_continuousAt.mpr fun u => (hode x u).continuousAt).norm.pow 2
    have hs := forward_barrier hcont (c := radius n ^ 2) (t := t) (by
      intro u hu
      have heq : ‖φ u x‖ = radius n := by
        have hp := radius_pos n
        nlinarith [norm_nonneg (φ u x)]
      exact (boundary_sign hode (radius_pos n) (hboundary n) heq).mono
        fun _ hh => hh.1) (by rw [hzero]; exact pow_lt_pow_left₀ hx (norm_nonneg _) (by decide)) ht
    by_contra! hout
    exact (not_le_of_gt hs) (pow_le_pow_left₀ (radius_pos n).le hout _)
  have hnoSphere (n : ℕ) (x : Space) {T : ℝ} (hT : 0 < T) (hret : φ T x = x) :
      ‖x‖ ≠ radius n := by
    intro hx
    have hr := radius_pos n
    have he : ‖φ 0 x‖ = radius n := by rw [hzero, hx]
    have hnear : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ u < T ∧ ‖φ u x‖ ^ 2 < radius n ^ 2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hT),
        nhdsWithin_le_nhds (boundary_sign hode hr (hboundary n) he)]
        with u hu huT hz
      exact ⟨hu, huT, hz.2 hu⟩
    obtain ⟨u, _, huT, hu⟩ := hnear.exists
    have hu' : ‖φ u x‖ < radius n := by
      by_contra! hh
      exact (not_le_of_gt hu) (pow_le_pow_left₀ hr.le hh _)
    have h := hinward n (φ u x) hu' (sub_nonneg.mpr huT.le)
    rw [← hadd, sub_add_cancel, hret, hx] at h
    exact (lt_irrefl _ h)
  refine ⟨φ, 0, hφ, horigin, ⟨1, zero_lt_one, ?_⟩, ?_, ?_, ⟨1, zero_lt_one, ?_⟩⟩
  · intro x hx hstat
    have hx₁ : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    by_contra hne
    obtain ⟨n, hn, hn'⟩ := radius_cover (norm_pos_iff.mpr hne) hx₁
    have hs : radius (n + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * radius (n + 1) :=
      ⟨hn, by rw [hradius]; exact hn'.le⟩
    have hz : W x = 0 := by
      have h := hode x 0
      rw [show (fun s => φ s x) = fun _ => x from funext hstat, hzero] at h
      exact h.unique (hasDerivAt_const 0 x)
    have hV := hVnz _ (normalize_shell (radius_pos _) hs)
    rw [hscaled _ _ hs] at hz
    exact hV ((smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (radius_pos _).ne'))
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_radius_lt hε
    refine ⟨radius n, radius_pos n, ?_⟩
    intro x hx t ht
    have hx' : ‖x‖ < radius n := by simpa [mem_ball, dist_zero_right] using hx
    simpa [mem_ball, dist_zero_right] using (hinward n x hx' ht).trans hn
  · rintro ⟨ε, hε, hattr⟩
    obtain ⟨n, hn⟩ := exists_radius_lt hε
    obtain ⟨x, hx⟩ := trapped_rescale huniq (radius_pos (n + 1)) (hscaled (n + 1)) hγ
    have hxε : x ∈ ball 0 ε := by
      have h := (hx 0 le_rfl).2
      change ‖φ 0 x‖ < 2 * radius (n + 1) at h
      rw [hzero, hradius] at h
      simpa [mem_ball, dist_zero_right] using h.trans hn
    have hsmall := (Metric.tendsto_nhds.1 (hattr x hxε)) (radius (n + 1)) (radius_pos _)
    obtain ⟨t, ht, hsmall⟩ := (eventually_ge_atTop (0 : ℝ)).and hsmall |>.exists
    rw [dist_zero_right] at hsmall
    exact (not_lt_of_gt (hx t ht).1) hsmall
  · rintro x hx ⟨hnstat, T, hT, hret⟩
    have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr fun he => hnstat (he ▸ horigin)
    have hx₁ : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    obtain ⟨n, hn, hn'⟩ := radius_cover hx₀ hx₁
    have hall (m : ℕ) (t : ℝ) : ‖φ t x‖ ≠ radius m :=
      hnoSphere m (φ t x) hT (by rw [← hadd, add_comm T t, hadd, hret])
    have hf : Continuous fun t : ℝ => ‖φ t x‖ :=
      (continuous_iff_continuousAt.mpr fun t => (hode x t).continuousAt).norm
    have hs (t : ℝ) : radius (n + 1) < ‖φ t x‖ ∧ ‖φ t x‖ < 2 * radius (n + 1) := by
      constructor
      · by_contra! hb
        have hc : radius (n + 1) ≤ ‖φ 0 x‖ := by rw [hzero]; exact hn
        obtain ⟨u, hu⟩ := intermediate_value_univ t 0 hf ⟨hb, hc⟩
        exact hall _ _ hu
      · rw [hradius]
        by_contra! hb
        have hc : ‖φ 0 x‖ ≤ radius n := by rw [hzero]; exact hn'.le
        obtain ⟨u, hu⟩ := intermediate_value_univ 0 t hf ⟨hc, hb⟩
        exact hall _ _ hu
    obtain ⟨hpath, hderiv⟩ :=
      trajectory_rescale hode (radius_pos (n + 1)) (hscaled (n + 1)) hs
    let r := radius (n + 1)
    have hr : 0 < r := radius_pos _
    have hr2 : 0 < r ^ 2 := by positivity
    apply haperiodic _ hpath hderiv (r ^ 2 * T) (mul_pos hr2 hT)
    change r⁻¹ • φ ((r ^ 2)⁻¹ * (r ^ 2 * T)) x = r⁻¹ • φ ((r ^ 2)⁻¹ * 0) x
    rw [show (r ^ 2)⁻¹ * (r ^ 2 * T) = T by rw [← mul_assoc, inv_mul_cancel₀ hr2.ne', one_mul],
      mul_zero, hret, hzero]

end OMA.R_mo_490419_R1
