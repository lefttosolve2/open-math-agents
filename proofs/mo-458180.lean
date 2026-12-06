import OMAStatements.S_mo_458180

/-!
# Disproof of Monotone Completeness of Unitization under Property `(*)` (`mo-458180`)

We refute `OMA.S_mo_458180.main` using `A := ZeroAtInftyContinuousMap ℕ ℂ` (`c₀`),
confirming Jochen Glück's counterexample:
1. On `A`, `LE' a b` for self-adjoint elements coincides with pointwise ordering of real
   parts, so every order-bounded increasing net has a pointwise supremum in `A` (by the
   squeeze theorem), establishing `PropStar A`.
2. In `Unitization ℂ A` (`c`), the increasing norm-bounded sequence `u k = (0, 1_{even ≤ 2k})`
   has no supremum: any upper bound `s = (λ, a)` satisfies `λ = 1` (by comparing with
   `(1, 0)` and evaluating at `2k`), while comparing with `(1, -1_{2k+1})` forces
   `Re(a (2k+1)) ≤ -1` for all `k`, contradicting `a n → 0`.
-/

namespace OMA.Proof_mo_458180

open Filter Topology
open OMA.S_mo_458180

abbrev C0 := ZeroAtInftyContinuousMap ℕ ℂ

private theorem cocompact_nat_le_atTop : Filter.cocompact ℕ ≤ Filter.atTop := by
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨N, hN⟩
  rw [Filter.mem_cocompact]
  exact ⟨Set.Iio N, (Set.finite_Iio N).isCompact, fun x hx => hN x (not_lt.mp hx)⟩

private theorem atTop_le_cocompact_nat : Filter.atTop ≤ Filter.cocompact ℕ := by
  intro s hs
  rw [Filter.mem_cocompact] at hs
  rcases hs with ⟨K, hK, hKs⟩
  have hsub := hK.elim_finite_subcover (fun n : ℕ => ({n} : Set ℕ))
    (fun _ => isOpen_discrete _) (fun n _ => Set.mem_iUnion.mpr ⟨n, rfl⟩)
  rcases hsub with ⟨t, ht⟩
  refine Filter.mem_atTop_sets.mpr ⟨t.sup id + 1, fun n hn => hKs fun hnK => ?_⟩
  have hmem := ht hnK
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hmem
  rcases hmem with ⟨i, hi, rfl⟩
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hi
  omega

private def mkC0 (f : ℕ → ℂ) (hf : Tendsto f atTop (𝓝 0)) : C0 where
  toContinuousMap := ⟨f, continuous_of_discreteTopology⟩
  zero_at_infty' := hf.mono_left cocompact_nat_le_atTop

private theorem C0_tendsto (a : C0) : Tendsto a atTop (𝓝 0) :=
  a.zero_at_infty'.mono_left atTop_le_cocompact_nat

private theorem C0_re_tendsto (a : C0) : Tendsto (fun n => (a n).re) atTop (𝓝 0) := by
  convert (Complex.continuous_re.tendsto 0).comp (C0_tendsto a) <;> simp

private theorem C0_isSelfAdjoint_iff (a : C0) : IsSelfAdjoint a ↔ ∀ n : ℕ, (a n).im = 0 := by
  rw [IsSelfAdjoint, DFunLike.ext_iff]
  refine forall_congr' fun n => ?_
  change star (a n) = a n ↔ (a n).im = 0
  exact Complex.conj_eq_iff_im

private theorem C0_le'_iff {a b : C0} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    LE' a b ↔ ∀ n : ℕ, (a n).re ≤ (b n).re := by
  rw [C0_isSelfAdjoint_iff] at ha hb
  constructor
  · rintro ⟨z, hz⟩ n
    have hre := congr_arg (fun g : C0 => (g n).re) hz
    change (b n).re - (a n).re = (star (z n) * z n).re at hre
    have hsq : (star (z n) * z n).re = (z n).re ^ 2 + (z n).im ^ 2 := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    nlinarith [sq_nonneg (z n).re, sq_nonneg (z n).im]
  · intro hle
    have hdiff_lim : Tendsto (fun n => (b n).re - (a n).re) atTop (𝓝 0) := by
      simpa using (C0_re_tendsto b).sub (C0_re_tendsto a)
    have hsq_lim : Tendsto (fun n => Real.sqrt ((b n).re - (a n).re)) atTop (𝓝 0) := by
      convert (Real.continuous_sqrt.tendsto 0).comp hdiff_lim <;> simp
    have hz_lim : Tendsto (fun n => (Real.sqrt ((b n).re - (a n).re) : ℂ)) atTop (𝓝 0) := by
      convert (Complex.continuous_ofReal.tendsto 0).comp hsq_lim <;> simp
    refine ⟨mkC0 _ hz_lim, DFunLike.ext _ _ fun n => Complex.ext ?_ ?_⟩
    · have hnn : 0 ≤ (b n).re - (a n).re := sub_nonneg.mpr (hle n)
      simp [mkC0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Real.mul_self_sqrt hnn]
    · simp [mkC0, hb n, ha n]

private theorem C0_propStar : PropStar C0 := by
  intro ι _ _ hne f b hf_sa hb_sa hf_mono hf_le
  haveI : Nonempty ι := hne
  obtain ⟨i₀⟩ := hne
  have hle_pt : ∀ i (n : ℕ), (f i n).re ≤ (b n).re := fun i n =>
    (C0_le'_iff (hf_sa i) hb_sa).mp (hf_le i) n
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun i => (f i n).re) := fun n =>
    ⟨(b n).re, by rintro _ ⟨i, rfl⟩; exact hle_pt i n⟩
  have hs_lim : Tendsto (fun n => ((⨆ i, (f i n).re : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hre_lim : Tendsto (fun n => ⨆ i, (f i n).re) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (C0_re_tendsto (f i₀)) (C0_re_tendsto b)
        (fun n => le_ciSup (hbdd n) i₀) (fun n => ciSup_le fun i => hle_pt i n)
    convert (Complex.continuous_ofReal.tendsto 0).comp hre_lim <;> simp
  let s : C0 := mkC0 _ hs_lim
  have hs_sa : IsSelfAdjoint s :=
    (C0_isSelfAdjoint_iff s).mpr fun n => Complex.ofReal_im (⨆ i, (f i n).re)
  refine ⟨s, hs_sa, ?_, ?_⟩
  · intro i
    exact (C0_le'_iff (hf_sa i) hs_sa).mpr fun n => le_ciSup (hbdd n) i
  · intro t ht_sa ht_ub
    refine (C0_le'_iff hs_sa ht_sa).mpr fun n => ciSup_le fun i => ?_
    exact (C0_le'_iff (hf_sa i) ht_sa).mp (ht_ub i) n

private noncomputable def ev (n : ℕ) (x : Unitization ℂ C0) : ℂ := x.toProd.1 + x.toProd.2 n

private theorem ev_sub (n : ℕ) (x y : Unitization ℂ C0) :
    ev n (x - y) = ev n x - ev n y := by
  simp [ev, sub_eq_add_neg]
  ring

private theorem ev_mul (n : ℕ) (x y : Unitization ℂ C0) :
    ev n (x * y) = ev n x * ev n y := by
  simp only [ev, Unitization.fst_mul, Unitization.snd_mul]
  change x.toProd.1 * y.toProd.1 + (x.toProd.1 * y.toProd.2 n + y.toProd.1 * x.toProd.2 n +
    x.toProd.2 n * y.toProd.2 n) = (x.toProd.1 + x.toProd.2 n) * (y.toProd.1 + y.toProd.2 n)
  ring

private theorem ev_star (n : ℕ) (x : Unitization ℂ C0) :
    ev n (star x) = star (ev n x) := by
  simp only [ev, Unitization.fst_star, Unitization.snd_star]
  change star x.toProd.1 + star (x.toProd.2 n) = star (x.toProd.1 + x.toProd.2 n)
  rw [star_add]

private theorem ev_re_le_of_le' {x y : Unitization ℂ C0} (h : LE' x y) (n : ℕ) :
    (ev n x).re ≤ (ev n y).re := by
  rcases h with ⟨z, hz⟩
  have h1 := congr_arg (ev n) hz
  rw [ev_sub, ev_mul, ev_star] at h1
  have hre := congr_arg Complex.re h1
  rw [Complex.sub_re] at hre
  have hsq : (star (ev n z) * ev n z).re = (ev n z).re ^ 2 + (ev n z).im ^ 2 := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  nlinarith [sq_nonneg (ev n z).re, sq_nonneg (ev n z).im]

private theorem tendsto_zero_of_eventually_zero (f : ℕ → ℂ) (N : ℕ)
    (h : ∀ n : ℕ, N < n → f n = 0) : Tendsto f atTop (𝓝 0) :=
  tendsto_atTop_of_eventually_const fun _ hn => h _ hn

private noncomputable def evenInd (k : ℕ) : C0 :=
  mkC0 (fun n => if Even n ∧ n ≤ 2 * k then 1 else 0)
    (tendsto_zero_of_eventually_zero _ (2 * k) fun n hn => by simp [hn.not_ge])

private noncomputable def oddBump (m : ℕ) : C0 :=
  mkC0 (fun n => if n = m then -1 else 0)
    (tendsto_zero_of_eventually_zero _ m fun n hn => by simp [hn.ne'])

end OMA.Proof_mo_458180

open Filter Topology OMA.S_mo_458180 OMA.Proof_mo_458180 in
/-- Refutes `OMA.S_mo_458180.main` with `A = c₀` (`ZeroAtInftyContinuousMap ℕ ℂ`), which
satisfies `PropStar A` while its unitization fails `MonotoneComplete`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458180.main) := by
  intro hmain
  have hmc : MonotoneComplete (Unitization ℂ C0) := hmain C0 C0_propStar
  let u : ℕ → Unitization ℂ C0 := fun k => Unitization.inr (evenInd k)
  have hu_sa : ∀ k : ℕ, IsSelfAdjoint (u k) := by
    intro k
    refine Unitization.ext ?_ ?_
    · simp [u]
    · ext n
      simp only [u, Unitization.snd_star]
      change star (evenInd k n) = evenInd k n
      by_cases h : Even n ∧ n ≤ 2 * k <;> simp [evenInd, mkC0, h]
  have hu_mono : ∀ k l : ℕ, k ≤ l → LE' (u k) (u l) := by
    intro k l hkl
    let d : C0 := mkC0 (fun n => if Even n ∧ 2 * k < n ∧ n ≤ 2 * l then 1 else 0)
      (tendsto_zero_of_eventually_zero _ (2 * l) fun n hn => by simp [hn.not_ge])
    refine ⟨Unitization.inr d, Unitization.ext ?_ ?_⟩
    · simp [u, sub_eq_add_neg, Unitization.fst_mul]
    · ext n
      simp [u, sub_eq_add_neg, Unitization.snd_mul, evenInd, d, mkC0]
      by_cases he : Even n
      · by_cases h1 : n ≤ 2 * k
        · have h2 : n ≤ 2 * l := h1.trans (Nat.mul_le_mul_left 2 hkl)
          simp [he, h1, h2, h1.not_gt]
        · by_cases h2 : n ≤ 2 * l
          · simp [he, h1, h2, lt_of_not_ge h1]
          · simp [he, h1, h2]
      · simp [he]
  have hu_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖u k‖ ≤ C := by
    refine ⟨1, fun k => ?_⟩
    change ‖Unitization.inr (evenInd k)‖ ≤ 1
    rw [Unitization.norm_inr]
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun n => ?_
    change ‖evenInd k n‖ ≤ 1
    by_cases h : Even n ∧ n ≤ 2 * k <;> simp [evenInd, mkC0, h]
  rcases hmc ℕ u hu_sa hu_mono hu_bdd with ⟨s, hs_sa, hs_ub, hs_lub⟩
  have hone_sa : IsSelfAdjoint (1 : Unitization ℂ C0) := by
    refine Unitization.ext (by simp) (by simp)
  have hone_le : ∀ k : ℕ, LE' (u k) (1 : Unitization ℂ C0) := by
    intro k
    refine ⟨(1 : Unitization ℂ C0) - u k, Unitization.ext ?_ ?_⟩
    · simp [u, sub_eq_add_neg, Unitization.fst_mul]
    · ext n
      simp [u, sub_eq_add_neg, Unitization.snd_mul, evenInd, mkC0]
      by_cases h : Even n ∧ n ≤ 2 * k <;> simp [h]
  have hs_le_one : LE' s (1 : Unitization ℂ C0) := hs_lub 1 hone_sa hone_le
  have hs1_le : s.toProd.1.re ≤ 1 := by
    have hev : ∀ n : ℕ, s.toProd.1.re + (s.toProd.2 n).re ≤ 1 := fun n => by
      have h := ev_re_le_of_le' hs_le_one n
      simpa [ev] using h
    have hlim : Tendsto (fun n => s.toProd.1.re + (s.toProd.2 n).re) atTop
        (𝓝 (s.toProd.1.re + 0)) :=
      tendsto_const_nhds.add (C0_re_tendsto s.toProd.2)
    simpa using le_of_tendsto hlim (Eventually.of_forall hev)
  have h1_le_s1 : 1 ≤ s.toProd.1.re := by
    have hev : ∀ k : ℕ, 1 ≤ s.toProd.1.re + (s.toProd.2 (2 * k)).re := fun k => by
      have h := ev_re_le_of_le' (hs_ub k) (2 * k)
      have hevk : (ev (2 * k) (u k)).re = 1 := by
        simp [ev, u, evenInd, mkC0]
      rw [hevk] at h
      simpa [ev] using h
    have hlim : Tendsto (fun k => s.toProd.1.re + (s.toProd.2 (2 * k)).re) atTop
        (𝓝 (s.toProd.1.re + 0)) := by
      have hsub : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
      exact tendsto_const_nhds.add ((C0_re_tendsto s.toProd.2).comp hsub)
    simpa using ge_of_tendsto hlim (Eventually.of_forall hev)
  have hodd_le : ∀ k : ℕ, (s.toProd.2 (2 * k + 1)).re ≤ -1 := by
    intro k
    let m := 2 * k + 1
    let t : Unitization ℂ C0 := 1 + Unitization.inr (oddBump m)
    have ht_sa : IsSelfAdjoint t := by
      refine Unitization.ext ?_ ?_
      · simp [t]
      · ext n
        simp [t, oddBump, mkC0]
        by_cases h : n = m <;> simp [h]
    have ht_ub : ∀ j : ℕ, LE' (u j) t := by
      intro j
      refine ⟨t - u j, Unitization.ext ?_ ?_⟩
      · simp [t, u, sub_eq_add_neg, Unitization.fst_mul]
      · ext n
        simp [t, u, sub_eq_add_neg, Unitization.snd_mul, oddBump, evenInd, mkC0]
        by_cases hm : n = m
        · have he : ¬ Even m := by intro ⟨q, hq⟩; omega
          simp [hm, he]
        · by_cases he : Even n ∧ n ≤ 2 * j <;> simp [hm, he]
    have hst := ev_re_le_of_le' (hs_lub t ht_sa ht_ub) m
    have hevt : (ev m t).re = 0 := by
      simp [ev, t, oddBump, mkC0]
    have hevs : (ev m s).re = s.toProd.1.re + (s.toProd.2 m).re := by
      simp [ev]
    linarith
  have hodd_lim : Tendsto (fun k => (s.toProd.2 (2 * k + 1)).re) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
    exact (C0_re_tendsto s.toProd.2).comp hsub
  have hle_zero : (0 : ℝ) ≤ -1 := le_of_tendsto hodd_lim (Eventually.of_forall hodd_le)
  norm_num at hle_zero
