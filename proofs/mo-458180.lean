import OMAStatements.S_mo_458180
import Mathlib

open Filter Topology ZeroAtInfty ZeroAtInftyContinuousMap ComplexConjugate

namespace OMA.Aux458180

open OMA.S_mo_458180

-- an element of C₀(ℕ, ℂ) from a function tending to zero
noncomputable def mk (g : ℕ → ℂ) (h : Tendsto g (cocompact ℕ) (𝓝 0)) : C₀(ℕ, ℂ) :=
  ⟨⟨g, continuous_of_discreteTopology⟩, h⟩

@[simp] lemma mk_apply (g : ℕ → ℂ) (h : Tendsto g (cocompact ℕ) (𝓝 0)) (n : ℕ) :
    mk g h n = g n := rfl

lemma tendsto_comp (g : ℂ → ℂ) (hg : Continuous g) (hg0 : g 0 = 0) (a : C₀(ℕ, ℂ)) :
    Tendsto (fun n => g (a n)) (cocompact ℕ) (𝓝 0) := by
  have h := (hg.tendsto 0).comp (zero_at_infty a)
  rw [hg0] at h
  exact h

lemma nn_conj_mul (c : ℂ) : 0 ≤ (conj c * c).re ∧ (conj c * c).im = 0 := by
  constructor
  · simp [Complex.mul_re]; nlinarith [sq_nonneg c.re, sq_nonneg c.im]
  · simp [Complex.mul_im]; ring

-- the character at n of the unitization
noncomputable def phi (n : ℕ) (x : Unitization ℂ C₀(ℕ, ℂ)) : ℂ := x.fst + x.snd n

lemma fst_sub' (x y : Unitization ℂ C₀(ℕ, ℂ)) : (x - y).fst = x.fst - y.fst := rfl

lemma snd_sub' (x y : Unitization ℂ C₀(ℕ, ℂ)) : (x - y).snd = x.snd - y.snd := rfl

lemma phi_sub (n : ℕ) (x y : Unitization ℂ C₀(ℕ, ℂ)) : phi n (x - y) = phi n x - phi n y := by
  simp only [phi, fst_sub', snd_sub', ZeroAtInftyContinuousMap.sub_apply]
  ring

lemma phi_inr (n : ℕ) (a : C₀(ℕ, ℂ)) : phi n (a : Unitization ℂ C₀(ℕ, ℂ)) = a n := by
  simp [phi]

lemma phi_star_mul (n : ℕ) (z : Unitization ℂ C₀(ℕ, ℂ)) :
    phi n (star z * z) = conj (phi n z) * phi n z := by
  simp only [phi, Unitization.fst_mul, Unitization.snd_mul, Unitization.fst_star,
    Unitization.snd_star, ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
    ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply, smul_eq_mul, map_add]
  simp only [Complex.star_def]
  ring

lemma U_le_imp {x y : Unitization ℂ C₀(ℕ, ℂ)} (h : LE' x y) (n : ℕ) :
    0 ≤ (phi n y - phi n x).re ∧ (phi n y - phi n x).im = 0 := by
  obtain ⟨z, hz⟩ := h
  rw [← phi_sub, hz, phi_star_mul]
  exact nn_conj_mul _

lemma U_sq (d : Unitization ℂ C₀(ℕ, ℂ)) (h0 : 0 ≤ d.fst.re) (h0' : d.fst.im = 0)
    (h : ∀ n, 0 ≤ (phi n d).re ∧ (phi n d).im = 0) :
    ∃ z : Unitization ℂ C₀(ℕ, ℂ), d = star z * z := by
  have key : ∀ n, 0 ≤ d.fst.re + (d.snd n).re ∧ (d.snd n).im = 0 := by
    intro n
    obtain ⟨h1, h2⟩ := h n
    simp only [phi, Complex.add_re, Complex.add_im, h0', zero_add] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨Unitization.inl ((Real.sqrt d.fst.re : ℝ) : ℂ) +
    ((mk _ (tendsto_comp (fun z : ℂ => ((Real.sqrt (d.fst.re + z.re)
      - Real.sqrt d.fst.re : ℝ) : ℂ)) (by fun_prop) (by simp) d.snd) : C₀(ℕ, ℂ)) :
      Unitization ℂ C₀(ℕ, ℂ)), ?_⟩
  apply Unitization.ext
  · simp only [Unitization.fst_mul, Unitization.fst_star, Unitization.fst_add,
      Unitization.fst_inl, Unitization.fst_inr, add_zero]
    apply Complex.ext
    · simp [Real.mul_self_sqrt h0]
    · simpa using h0'
  · ext n
    obtain ⟨h1, h2⟩ := key n
    simp only [Unitization.snd_mul, Unitization.fst_star, Unitization.snd_star,
      Unitization.fst_add, Unitization.snd_add,
      Unitization.fst_inl, Unitization.fst_inr, Unitization.snd_inl, Unitization.snd_inr,
      ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
      ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply, smul_eq_mul,
      mk_apply, add_zero, zero_add, star_add, star_zero]
    apply Complex.ext
    · simp
      nlinarith [Real.mul_self_sqrt h1, Real.mul_self_sqrt h0]
    · simp [h2]

lemma U_le_of {x y : Unitization ℂ C₀(ℕ, ℂ)} (h0 : 0 ≤ (y.fst - x.fst).re)
    (h0' : (y.fst - x.fst).im = 0)
    (h : ∀ n, 0 ≤ (phi n y - phi n x).re ∧ (phi n y - phi n x).im = 0) : LE' x y := by
  apply U_sq (y - x) h0 h0'
  intro n
  rw [phi_sub]
  exact h n

-- finitely supported constant function
noncomputable def ind (S : Finset ℕ) (c : ℂ) : C₀(ℕ, ℂ) :=
  mk (fun n => if n ∈ S then c else 0) (by
    rw [Filter.cocompact_eq_cofinite]
    apply tendsto_nhds_of_eventually_eq
    rw [Filter.eventually_cofinite]
    exact S.finite_toSet.subset (fun n hn => by
      by_contra h'
      rw [Finset.mem_coe] at h'
      exact hn (if_neg h')))

lemma ind_apply (S : Finset ℕ) (c : ℂ) (n : ℕ) : ind S c n = if n ∈ S then c else 0 := rfl

lemma ind_sa (S : Finset ℕ) (r : ℝ) :
    IsSelfAdjoint ((ind S (r : ℂ) : C₀(ℕ, ℂ)) : Unitization ℂ C₀(ℕ, ℂ)) := by
  apply IsSelfAdjoint.inr
  ext n
  rw [ZeroAtInftyContinuousMap.star_apply, ind_apply]
  split_ifs <;> simp

lemma norm_ind_le (S : Finset ℕ) :
    ‖((ind S 1 : C₀(ℕ, ℂ)) : Unitization ℂ C₀(ℕ, ℂ))‖ ≤ 1 := by
  rw [Unitization.norm_inr, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le zero_le_one]
  intro n
  show ‖(if n ∈ S then (1 : ℂ) else 0)‖ ≤ 1
  split_ifs <;> simp

lemma not_mc : ¬ MonotoneComplete (Unitization ℂ C₀(ℕ, ℂ)) := by
  intro h
  obtain ⟨s, hs, hub, hlub⟩ := h ℕ
    (fun k => ((ind ((Finset.range k).filter Even) 1 : C₀(ℕ, ℂ)) : Unitization ℂ C₀(ℕ, ℂ)))
    (fun k => by simpa using ind_sa ((Finset.range k).filter Even) 1)
    (fun i j hij => by
      apply U_le_of
      · simp
      · simp
      · intro n
        rw [phi_inr, phi_inr, ind_apply, ind_apply]
        by_cases h1 : n ∈ (Finset.range i).filter Even
        · have h2 : n ∈ (Finset.range j).filter Even := by
            simp only [Finset.mem_filter, Finset.mem_range] at h1 ⊢
            exact ⟨by omega, h1.2⟩
          simp [h1, h2]
        · by_cases h2 : n ∈ (Finset.range j).filter Even <;> simp [h1, h2])
    ⟨1, fun k => norm_ind_le _⟩
  -- consequences of the upper bound property
  have hφ : ∀ k n, 0 ≤ (phi n s - ind ((Finset.range k).filter Even) 1 n).re ∧
      (phi n s - ind ((Finset.range k).filter Even) 1 n).im = 0 := by
    intro k n
    have := U_le_imp (hub k) n
    rw [phi_inr] at this
    exact this
  have hφ0 : ∀ n, 0 ≤ (phi n s).re ∧ (phi n s).im = 0 := by
    intro n
    have := hφ 0 n
    simpa [ind_apply] using this
  have hφ1 : ∀ n, Even n → 1 ≤ (phi n s).re := by
    intro n hn
    have := (hφ (n + 1) n).1
    have hmem : n ∈ (Finset.range (n + 1)).filter Even := by simp [hn]
    rw [ind_apply, if_pos hmem] at this
    simpa using this
  have hfst : (s.fst).im = 0 := by
    have h1 : (star s).fst = s.fst := by rw [hs.star_eq]
    rw [Unitization.fst_star] at h1
    exact Complex.conj_eq_iff_im.1 h1
  -- the sequence part of `s` is eventually small
  have hz : Tendsto (fun n => s.snd n) atTop (𝓝 0) := by
    have := zero_at_infty s.snd
    rwa [cocompact_eq_atTop] at this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz (1 / 4) (by norm_num)
  have hsmall : ∀ n, N ≤ n → |(s.snd n).re| < 1 / 4 := by
    intro n hn
    have := hN n hn
    rw [dist_zero_right] at this
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) this
  have hl : 3 / 4 < (s.fst).re := by
    have h1 := hφ1 (2 * N) (by simp)
    have h2 := abs_lt.1 (hsmall (2 * N) (by omega))
    simp only [phi, Complex.add_re] at h1
    linarith [h2.1, h2.2]
  have hm : 1 / 2 < (phi (2 * N + 1) s).re := by
    have h2 := abs_lt.1 (hsmall (2 * N + 1) (by omega))
    simp only [phi, Complex.add_re]
    linarith [h2.1, h2.2]
  -- a strictly smaller upper bound
  have hodd : ∀ k, 2 * N + 1 ∉ (Finset.range k).filter Even := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact absurd hk.2 (by simp)
  have ht : IsSelfAdjoint
      (s - ((ind {2 * N + 1} ((1 / 2 : ℝ) : ℂ) : C₀(ℕ, ℂ)) : Unitization ℂ C₀(ℕ, ℂ))) :=
    hs.sub (ind_sa _ _)
  have hub' : ∀ k, LE' ((ind ((Finset.range k).filter Even) 1 : C₀(ℕ, ℂ)) : Unitization ℂ C₀(ℕ, ℂ))
      (s - ((ind {2 * N + 1} ((1 / 2 : ℝ) : ℂ) : C₀(ℕ, ℂ)) : Unitization ℂ C₀(ℕ, ℂ))) := by
    intro k
    apply U_le_of
    · simp only [fst_sub', Unitization.fst_inr, sub_zero]
      linarith
    · simp only [fst_sub', Unitization.fst_inr, sub_zero]
      exact hfst
    · intro n
      rw [phi_sub, phi_inr, phi_inr, ind_apply, ind_apply]
      by_cases hn : n = 2 * N + 1
      · subst hn
        rw [if_neg (hodd k)]
        have := hφ0 (2 * N + 1)
        simp only [Finset.mem_singleton, if_true, sub_zero, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨by linarith, this.2⟩
      · have h1 : n ∉ ({2 * N + 1} : Finset ℕ) := by simpa using hn
        rw [if_neg h1, sub_zero]
        have := hφ k n
        rw [ind_apply] at this
        exact this
  have hfin := (U_le_imp (hlub _ ht hub') (2 * N + 1)).1
  rw [phi_sub, phi_inr, ind_apply] at hfin
  simp at hfin
  linarith

lemma sq_iff (d : C₀(ℕ, ℂ)) :
    (∃ z : C₀(ℕ, ℂ), d = star z * z) ↔ ∀ n, 0 ≤ (d n).re ∧ (d n).im = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ n
    simp only [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply]
    exact nn_conj_mul _
  · intro h
    refine ⟨mk _ (tendsto_comp (fun z : ℂ => ((Real.sqrt z.re : ℝ) : ℂ)) (by fun_prop)
      (by simp) d), ?_⟩
    ext n
    obtain ⟨h1, h2⟩ := h n
    simp only [ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.star_apply, mk_apply]
    apply Complex.ext
    · simp [Real.mul_self_sqrt h1]
    · simpa using h2

lemma le_iff (a b : C₀(ℕ, ℂ)) :
    LE' a b ↔ ∀ n, 0 ≤ (b n - a n).re ∧ (b n - a n).im = 0 := by
  have h := sq_iff (b - a)
  simp only [ZeroAtInftyContinuousMap.sub_apply] at h
  exact h

lemma im_eq_zero_of_sa {a : C₀(ℕ, ℂ)} (h : IsSelfAdjoint a) (n : ℕ) : (a n).im = 0 := by
  have h1 := DFunLike.congr_fun h.star_eq n
  rw [ZeroAtInftyContinuousMap.star_apply] at h1
  exact Complex.conj_eq_iff_im.1 h1

lemma tendsto_re (a : C₀(ℕ, ℂ)) : Tendsto (fun n => (a n).re) (cocompact ℕ) (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (zero_at_infty a)
  rw [Complex.zero_re] at h
  exact h

lemma propStar : PropStar C₀(ℕ, ℂ) := by
  intro ι _ _ _ f b hf hb hmono hbd
  have hre : ∀ i n, (f i n).im = 0 := fun i n => im_eq_zero_of_sa (hf i) n
  have hle : ∀ i n, (f i n).re ≤ (b n).re := fun i n => by
    have := ((le_iff _ _).1 (hbd i) n).1
    simpa using this
  have hbdd : ∀ n, BddAbove (Set.range fun i => (f i n).re) := fun n =>
    ⟨(b n).re, by rintro _ ⟨i, rfl⟩; exact hle i n⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hS1 : ∀ i n, (f i n).re ≤ ⨆ j, (f j n).re := fun i n => le_ciSup (hbdd n) i
  have hS2 : ∀ n, (⨆ j, (f j n).re) ≤ (b n).re := fun n => ciSup_le (fun i => hle i n)
  have ht : Tendsto (fun n => (((⨆ j, (f j n).re) : ℝ) : ℂ)) (cocompact ℕ) (𝓝 0) := by
    have h3 : Tendsto (fun n => ⨆ j, (f j n).re) (cocompact ℕ) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_re (f i₀)) (tendsto_re b) (hS1 i₀) hS2
    have h4 := (Complex.continuous_ofReal.tendsto 0).comp h3
    rw [Complex.ofReal_zero] at h4
    exact h4
  refine ⟨mk _ ht, ?_, ?_, ?_⟩
  · ext n
    simp
  · intro i
    rw [le_iff]
    intro n
    simp only [mk_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [hS1 i n], by rw [hre i n]; simp⟩
  · intro t _ hub
    rw [le_iff]
    intro n
    simp only [mk_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · have : (⨆ j, (f j n).re) ≤ (t n).re := ciSup_le fun i => by
        have := ((le_iff _ _).1 (hub i) n).1
        simpa using this
      linarith
    · have := ((le_iff _ _).1 (hub i₀) n).2
      simp only [Complex.sub_im, hre i₀ n] at this
      simpa using this

end OMA.Aux458180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458180.main) := by
  intro h
  exact OMA.Aux458180.not_mc (h C₀(ℕ, ℂ) OMA.Aux458180.propStar)
