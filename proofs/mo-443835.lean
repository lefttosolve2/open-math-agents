import OMAStatements.S_mo_443835
import Mathlib

open OMA.S_mo_443835

theorem mo443835_sd {h : ℝ → ℝ} {a : ℝ} (hmax : IsLocalMax h a) (hc : ContinuousAt h a) :
    deriv (deriv h) a ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have hconst : h =ᶠ[nhds a] fun _ => h a :=
    (Filter.Eventually.and hmax hmin).mono fun y hy => le_antisymm hy.1 hy.2
  have h2 : deriv (deriv h) a = deriv (deriv (fun _ : ℝ => h a)) a := hconst.deriv.deriv_eq
  simp at h2
  linarith

theorem mo443835_1d {g W F : ℝ → ℝ} {c t₀ : ℝ}
    (hW : ∀ t, HasDerivAt W (2 * t) t) (hWpos : 0 < W t₀)
    (hF : ∀ t, F t = W t * deriv g t)
    (hg : ∀ᶠ t in nhds t₀, DifferentiableAt ℝ g t)
    (hFd : DifferentiableAt ℝ F t₀)
    (hmax : IsLocalMax (fun t => g t + c * Real.log (W t)) t₀) :
    deriv F t₀ ≤ -(2 * c) := by
  have hpos : ∀ᶠ t in nhds t₀, 0 < W t := (hW t₀).continuousAt.eventually (lt_mem_nhds hWpos)
  have hd : ∀ t, DifferentiableAt ℝ g t → 0 < W t →
      HasDerivAt (fun t => g t + c * Real.log (W t)) (deriv g t + c * (2 * t / W t)) t := by
    intro t h1 h2
    exact h1.hasDerivAt.add (((hW t).log h2.ne').const_mul c)
  have hder : deriv (fun t => g t + c * Real.log (W t)) =ᶠ[nhds t₀]
      fun t => (F t + 2 * c * t) / W t := by
    filter_upwards [hg, hpos] with t h1 h2
    rw [(hd t h1 h2).deriv, hF t, eq_div_iff h2.ne', add_mul, mul_assoc c,
      div_mul_cancel₀ _ h2.ne']
    ring
  have hg0 : DifferentiableAt ℝ g t₀ := hg.self_of_nhds
  have h0 : deriv (fun t => g t + c * Real.log (W t)) t₀ = 0 := hmax.deriv_eq_zero
  have hk0 : F t₀ + 2 * c * t₀ = 0 := by
    have e : deriv (fun t => g t + c * Real.log (W t)) t₀ = (F t₀ + 2 * c * t₀) / W t₀ :=
      hder.self_of_nhds
    rw [h0] at e
    exact (div_eq_zero_iff.mp e.symm).resolve_right hWpos.ne'
  have hd2 : HasDerivAt (fun t => (F t + 2 * c * t) / W t)
      (((deriv F t₀ + 2 * c) * W t₀ - (F t₀ + 2 * c * t₀) * (2 * t₀)) / W t₀ ^ 2) t₀ := by
    have hk : HasDerivAt (fun t => F t + 2 * c * t) (deriv F t₀ + 2 * c) t₀ := by
      have h9 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) t₀ := by
        simpa using (hasDerivAt_id' t₀).const_mul (2 * c)
      exact hFd.hasDerivAt.add h9
    exact hk.div (hW t₀) hWpos.ne'
  have hsd : deriv (deriv (fun t => g t + c * Real.log (W t))) t₀ ≤ 0 :=
    mo443835_sd hmax (hd t₀ hg0 hWpos).continuousAt
  rw [hder.deriv_eq, hd2.deriv, hk0] at hsd
  have hW2 : 0 < W t₀ ^ 2 := by positivity
  rw [div_le_iff₀ hW2] at hsd
  have h5 : (deriv F t₀ + 2 * c) * W t₀ ≤ 0 := by linarith
  by_contra hcon
  push Not at hcon
  have := mul_pos (by linarith : 0 < deriv F t₀ + 2 * c) hWpos
  linarith

theorem mo443835_wpos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
  unfold weight
  by_contra h
  have h0 : ∑ i, x i ^ 2 = 0 :=
    le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  apply hx
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp h0 i (Finset.mem_univ i)
  simpa using this

theorem mo443835_wupd {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    weight (Function.update x i t) = t ^ 2 + (weight x - x i ^ 2) := by
  have e1 := Finset.add_sum_erase Finset.univ (fun j => Function.update x i t j ^ 2)
    (Finset.mem_univ i)
  have e2 := Finset.add_sum_erase Finset.univ (fun j => x j ^ 2) (Finset.mem_univ i)
  have e3 : ∑ j ∈ Finset.univ.erase i, Function.update x i t j ^ 2 =
      ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at e1
  unfold weight
  linarith

theorem mo443835_locmax {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (hΩ : IsOpen Ω)
    (h1 : ∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i))
    (h2 : ∀ x ∈ Ω, x ≠ 0 → -(∑ i, deriv (coordLine (flux u i) x i) (x i)) / weight x ≤ 0)
    (c : ℝ) (hc : 0 < c) (x : Fin n → ℝ) (hx : x ∈ Ω) (hx0 : x ≠ 0)
    (hmax : IsLocalMax (fun y => u y + c * Real.log (weight y)) x) : False := by
  have hwpos : 0 < weight x := mo443835_wpos hx0
  have key : ∀ i, deriv (coordLine (flux u i) x i) (x i) ≤ -(2 * c) := by
    intro i
    have hgl : ∀ t, coordLine u (Function.update x i t) i = coordLine u x i := by
      intro t; funext s; simp [coordLine]
    have hcu : Continuous (fun t : ℝ => Function.update x i t) :=
      continuous_const.update i continuous_id
    have hself : Function.update x i (x i) = x := Function.update_eq_self i x
    refine mo443835_1d (g := coordLine u x i) (W := fun t => weight (Function.update x i t))
      (c := c) ?_ ?_ ?_ ?_ (h1 x hx hx0 i).2 ?_
    · intro t
      have e : (fun t => weight (Function.update x i t)) =
          fun t => t ^ 2 + (weight x - x i ^ 2) := funext (mo443835_wupd x i)
      rw [e]
      simpa using (hasDerivAt_pow 2 t).add_const (weight x - x i ^ 2)
    · show 0 < weight (Function.update x i (x i))
      rw [hself]; exact hwpos
    · intro t
      show weight (Function.update x i t) *
        deriv (coordLine u (Function.update x i t) i) (Function.update x i t i) = _
      rw [hgl t, Function.update_self]
    · have hopen : IsOpen (Ω ∩ {y | y ≠ 0}) := hΩ.inter isOpen_ne
      have hmem : Function.update x i (x i) ∈ Ω ∩ {y | y ≠ 0} := by
        rw [hself]; exact ⟨hx, hx0⟩
      filter_upwards [hcu.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with t ht
      have h3 := (h1 (Function.update x i t) ht.1 ht.2 i).1
      rw [hgl t, Function.update_self] at h3
      exact h3
    · have hm : IsLocalMax (fun y => u y + c * Real.log (weight y))
          (Function.update x i (x i)) := by
        rw [hself]; exact hmax
      exact hm.comp_continuous hcu.continuousAt
  have hs : ∑ i, deriv (coordLine (flux u i) x i) (x i) ≤ ∑ _i : Fin n, -(2 * c) :=
    Finset.sum_le_sum fun i _ => key i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h3 := h2 x hx hx0
  rw [div_le_iff₀ hwpos, zero_mul] at h3
  nlinarith [mul_pos hn hc]

theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  intro n _ Ω u hΩ hbdd hcont h1 h2 hfr
  have hwc : Continuous (weight : (Fin n → ℝ) → ℝ) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have main1 : ∀ x ∈ Ω, x ≠ 0 → u x ≤ 0 := by
    intro x₁ hx₁ hx₁0
    by_contra hpos
    push Not at hpos
    obtain ⟨M, hM⟩ := hK.bddAbove_image hwc.continuousOn
    obtain ⟨U, hU⟩ := hK.bddAbove_image hcont
    have hw₁ : 0 < weight x₁ := mo443835_wpos hx₁0
    have hx₁c : x₁ ∈ closure Ω := subset_closure hx₁
    have hw₁M : weight x₁ ≤ M := hM ⟨x₁, hx₁c, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = Real.log M - Real.log (weight x₁) := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := by rw [hL]; exact sub_nonneg.mpr (Real.log_le_log hw₁ hw₁M)
    obtain ⟨c, hc⟩ : ∃ c, c = u x₁ / (L + 1) := ⟨_, rfl⟩
    have hcpos : 0 < c := by rw [hc]; exact div_pos hpos (by linarith)
    have hcL : c * L + c = u x₁ := by
      have : c * (L + 1) = u x₁ := by rw [hc]; exact div_mul_cancel₀ _ (by linarith)
      linarith
    obtain ⟨E, hE⟩ : ∃ E, E = (u x₁ + c * Real.log (weight x₁) - U) / c - 1 := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (weight x₁) (Real.exp E) := ⟨_, rfl⟩
    have hδpos : 0 < δ := by rw [hδ]; exact lt_min hw₁ (Real.exp_pos _)
    have hδw : δ ≤ weight x₁ := by rw [hδ]; exact min_le_left _ _
    have hδlog : c * Real.log δ < u x₁ + c * Real.log (weight x₁) - U := by
      have h3 : Real.log δ ≤ E := by
        have := Real.log_le_log hδpos (by rw [hδ]; exact min_le_right _ _ : δ ≤ Real.exp E)
        rwa [Real.log_exp] at this
      have h4 : c * Real.log δ ≤ c * E := mul_le_mul_of_nonneg_left h3 hcpos.le
      have h5 : c * E = u x₁ + c * Real.log (weight x₁) - U - c := by
        rw [hE]; field_simp
      linarith
    have hKc : IsCompact (closure Ω ∩ {y | δ ≤ weight y}) :=
      hK.inter_right (isClosed_le continuous_const hwc)
    have hx₁K : x₁ ∈ closure Ω ∩ {y | δ ≤ weight y} := ⟨hx₁c, hδw⟩
    have hvc : ContinuousOn (fun y => u y + c * Real.log (weight y))
        (closure Ω ∩ {y | δ ≤ weight y}) :=
      (hcont.mono Set.inter_subset_left).add (continuousOn_const.mul
        (hwc.continuousOn.log fun y hy => (lt_of_lt_of_le hδpos hy.2).ne'))
    obtain ⟨x₀, hx₀K, hx₀max⟩ := hKc.exists_isMaxOn ⟨x₁, hx₁K⟩ hvc
    have hv1 : u x₁ + c * Real.log (weight x₁) ≤ u x₀ + c * Real.log (weight x₀) :=
      isMaxOn_iff.mp hx₀max x₁ hx₁K
    have hδ₀ : δ ≤ weight x₀ := hx₀K.2
    have hw₀ : 0 < weight x₀ := lt_of_lt_of_le hδpos hδ₀
    by_cases hx₀Ω : x₀ ∈ Ω
    · rcases eq_or_lt_of_le hδ₀ with heq | hlt
      · have h6 : u x₀ ≤ U := hU ⟨x₀, hx₀K.1, rfl⟩
        have heq' : weight x₀ = δ := heq.symm
        rw [heq'] at hv1
        linarith
      · have hx₀0 : x₀ ≠ 0 := by
          intro h
          rw [h] at hw₀
          simp [weight] at hw₀
        have hopen : IsOpen (Ω ∩ {y | δ < weight y}) :=
          hΩ.inter (isOpen_lt continuous_const hwc)
        have hloc : IsLocalMax (fun y => u y + c * Real.log (weight y)) x₀ := by
          filter_upwards [hopen.mem_nhds ⟨hx₀Ω, hlt⟩] with y hy
          have hy2 : δ ≤ weight y := le_of_lt (show δ < weight y from hy.2)
          exact isMaxOn_iff.mp hx₀max y ⟨subset_closure hy.1, hy2⟩
        exact mo443835_locmax Ω u hΩ h1 h2 c hcpos x₀ hx₀Ω hx₀0 hloc
    · have hfr0 : x₀ ∈ frontier Ω := ⟨hx₀K.1, by rwa [hΩ.interior_eq]⟩
      have hu0 : u x₀ = 0 := hfr x₀ hfr0
      have hwM : weight x₀ ≤ M := hM ⟨x₀, hx₀K.1, rfl⟩
      have hlog : Real.log (weight x₀) ≤ Real.log M := Real.log_le_log hw₀ hwM
      have h7 : c * Real.log (weight x₀) ≤ c * Real.log M :=
        mul_le_mul_of_nonneg_left hlog hcpos.le
      have h8 : c * L = c * Real.log M - c * Real.log (weight x₁) := by rw [hL]; ring
      rw [hu0] at hv1
      linarith
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    by_contra hpos
    push Not at hpos
    have hcu : ContinuousAt u 0 :=
      hcont.continuousAt (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure)
    have hev : ∀ᶠ y in nhds (0 : Fin n → ℝ), y ∈ Ω ∧ 0 < u y :=
      (hΩ.eventually_mem hx).and (hcu.eventually (lt_mem_nhds hpos))
    have ht : Filter.Tendsto (fun s : ℝ => (Pi.single (0 : Fin n) s : Fin n → ℝ))
        (nhds 0) (nhds 0) := by
      have := (continuous_single (A := fun _ : Fin n => ℝ) (0 : Fin n)).tendsto 0
      simpa using this
    have hev' := ht.eventually hev
    obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
      ((hev'.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0))).exists
    have hne : (Pi.single (0 : Fin n) s : Fin n → ℝ) ≠ 0 := by
      intro h
      apply hs0
      have := congrFun h 0
      simpa using this
    linarith [main1 _ hs1 hne]
  · exact main1 x hx hx0
