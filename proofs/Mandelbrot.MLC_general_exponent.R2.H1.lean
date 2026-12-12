import OMAReductions.R_Mandelbrot_MLC_general_exponent_R2

/-!
# Periodic critical points near the boundary

Suppose a disk around a boundary parameter x contains no center. The
functions uₖ(c) = d⁻ᵏ log |f_c^[k](0)| are harmonic there for positive k.
They have a common upper bound A, and at any nearby escaping parameter y
they eventually stay above some ε > 0. Applying Harnack to A − uₖ around y
gives a common lower bound −3A on a smaller disk around x.

Fix a block length m. By compactness, two iterates separated by at most m
steps cannot both be arbitrarily close to zero on that smaller disk. In a
sufficiently late block of m terms, all except possibly one therefore
satisfy uₖ ≥ −1/m. Thus a fixed additive constant, independent of m, makes
the block sum nonnegative. At x the resulting harmonic function remains
bounded independently of m. At y it exceeds mε, contradicting Harnack
for a sufficiently long block.
-/

open Metric Set InnerProductSpace Filter
noncomputable section
namespace CenterApproximation

/-- Only the easy half of Harnack's inequality on a half-radius disk is needed. -/
private lemma harnack {f : ℂ → ℝ} {x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall x r)) (hn : ∀ z ∈ closedBall x r, 0 ≤ f z)
    (hy : dist y x < r/2) : f y ≤ 4*f x := by
  have hxy : y ∈ ball x r := mem_ball.mpr (by linarith)
  have hs : ContinuousOn f (sphere x r) := hf.continuousOn.mono sphere_subset_closedBall
  have hden (z : ℂ) (hz : z ∈ sphere x r) : r/2 < ‖z-x-(y-x)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    rw [mem_sphere] at hz
    linarith [dist_triangle z y x]
  have hk : ContinuousOn (poissonKernel x y) (sphere x r) := by
    unfold poissonKernel
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · exact fun z hz => pow_ne_zero _ (lt_trans (by positivity) (hden z hz)).ne'
  have hi : CircleIntegrable (poissonKernel x y • f) x r :=
    ContinuousOn.circleIntegrable hr.le (hk.smul hs)
  have hj : CircleIntegrable ((4:ℝ) • f) x r :=
    ContinuousOn.circleIntegrable hr.le (continuousOn_const.smul hs)
  have hle : Real.circleAverage (poissonKernel x y • f) x r ≤
      Real.circleAverage ((4:ℝ) • f) x r := by
    apply Real.circleAverage_mono hi hj
    intro z hz
    rw [abs_of_pos hr] at hz
    simp only [Pi.smul_apply, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hn z (sphere_subset_closedBall hz))
    have hd := hden z hz
    have hp : 0 < ‖z-x-(y-x)‖ := by linarith
    rw [poissonKernel_def, div_le_iff₀ (by positivity)]
    rw [← dist_eq_norm z x, mem_sphere.mp hz]
    nlinarith [sq_nonneg ‖y-x‖]
  have he : Real.circleAverage f x r = f x :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by simpa [abs_of_pos hr] using hf)
  rw [hf.circleAverage_poissonKernel_smul hxy, Real.circleAverage_smul,
    smul_eq_mul, he] at hle
  exact hle

private def it (d k : ℕ) (c z : ℂ) := (fun w : ℂ => w^d+c)^[k] z
private def orbit (d k : ℕ) (c : ℂ) := it d k c 0
private def u (d k : ℕ) (c : ℂ) := Real.log ‖orbit d k c‖ / (d:ℝ)^k

private lemma step (d k : ℕ) (c z : ℂ) : it d (k+1) c z = (it d k c z)^d + c :=
  Function.iterate_succ_apply' _ _ _

private lemma orbit_step (d k : ℕ) (c : ℂ) : orbit d (k+1) c = (orbit d k c)^d + c :=
  step d k c 0

private lemma it_cont (d k : ℕ) : Continuous (fun s : ℂ × ℂ => it d k s.1 s.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    simp only [step]
    exact (ih.pow d).add continuous_fst

private lemma harmonic {d k : ℕ} {s : Set ℂ} (hz : ∀ c ∈ s, orbit d k c ≠ 0) :
    HarmonicOnNhd (u d k) s := by
  intro z h
  have ha : AnalyticAt ℂ (orbit d k) z := by
    clear hz
    induction k with
    | zero => exact analyticAt_const
    | succ k ih =>
      rw [show orbit d (k+1) = fun c => (orbit d k c)^d + c by funext c; exact orbit_step d k c]
      exact (ih.pow _).add analyticAt_id
  have hu : u d k = ((d:ℝ)^k)⁻¹ • (fun c => Real.log ‖orbit d k c‖) := by
    ext c
    simp [u, div_eq_mul_inv, mul_comm]
  rw [hu]
  exact (ha.harmonicAt_log_norm (hz z h)).const_smul

private lemma upper {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : ‖c‖ ≤ 3) (k : ℕ)
    (hn : orbit d k c ≠ 0) : u d k c ≤ Real.log 4 := by
  have hb (i : ℕ) : ‖orbit d i c‖ ≤ (4:ℝ)^(d^i-1) := by
    induction i with
    | zero => simp [orbit, it]
    | succ i ih =>
      let a := (4:ℝ)^(d^i-1)
      have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
      have he : (d^i-1)*d+1 ≤ d^(i+1)-1 := by
        rw [pow_succ, Nat.sub_mul, one_mul]
        have hh : 1 ≤ d^i := one_le_pow₀ (by omega)
        have := Nat.mul_le_mul_right d hh
        omega
      rw [orbit_step]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      calc
        _ ≤ a^d+3 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) ih _) hc
        _ ≤ a^d*4 := by linarith [show 1 ≤ a^d from one_le_pow₀ ha]
        _ = (4:ℝ)^((d^i-1)*d+1) := by rw [pow_succ, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply (div_le_iff₀ (pow_pos hd' k)).2
  have hh : ‖orbit d k c‖ ≤ (4:ℝ)^(d^k) :=
    (hb k).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  rw [← Nat.cast_pow, mul_comm, ← Real.log_pow]
  exact Real.log_le_log (norm_pos_iff.mpr hn) hh

private lemma escape {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : ‖c‖ ≤ 3)
    (j : ℕ) (hj : 4 ≤ ‖orbit d j c‖) (k : ℕ) (hk : j ≤ k) :
    Real.log 2 / (d:ℝ)^j ≤ u d k c := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hb (l : ℕ) : 2*(2:ℝ)^(d^l) ≤ ‖orbit d (j+l) c‖ := by
    induction l with
    | zero => norm_num; exact hj
    | succ l ih =>
      let a := (2:ℝ)^(d^l)
      have h1 : 1 ≤ d^l := one_le_pow₀ (by omega)
      have ha : 2 ≤ a := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h1
      have ha' : 2 ≤ a^d := by
        have := pow_le_pow_right₀ (by linarith : 1 ≤ a) (by omega : 1 ≤ d)
        rw [pow_one] at this
        exact ha.trans this
      have h2 : (4:ℝ) ≤ 2^d := by
        exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) hd)
      rw [show j+l.succ = j+l+1 by omega, orbit_step, pow_succ d l, pow_mul]
      have ht := pow_le_pow_left₀ (by positivity) ih d
      rw [mul_pow] at ht
      have hh := norm_sub_norm_le ((orbit d (j+l) c)^d) (-c)
      rw [norm_neg, norm_pow, sub_neg_eq_add] at hh
      have hh' : 4*a^d ≤ ‖orbit d (j+l) c‖^d :=
        (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ht
      change 2*a^d ≤ _
      linarith
  unfold u
  rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have hlt : (2:ℝ)^(d^i) ≤ ‖orbit d (j+i) c‖ := by
    linarith [hb i, pow_pos (by norm_num : (0:ℝ)<2) (d^i)]
  have hh := Real.log_le_log (by positivity) hlt
  rw [Real.log_pow, Nat.cast_pow] at hh
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (d:ℝ)^j by positivity)]

/-- On a compact set containing no center there is a uniform lower bound
for the sum of the distances from zero at two times with a fixed lag. -/
private lemma separated {S : Set ℂ} (hs : IsCompact S) (hne : S.Nonempty)
    (d k : ℕ) (h : ∀ c ∈ S, orbit d k c ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ S, ∀ z : ℂ, δ ≤ ‖z‖ + ‖it d k c z‖ := by
  let T := S ×ˢ closedBall (0:ℂ) 1
  let f (p : ℂ × ℂ) := ‖p.2‖ + ‖it d k p.1 p.2‖
  have ht : IsCompact T := hs.prod (isCompact_closedBall _ _)
  have hn : T.Nonempty := hne.prod ⟨0, mem_closedBall_self (by norm_num)⟩
  have hc : Continuous f := continuous_snd.norm.add (it_cont d k).norm
  obtain ⟨p, hp, hmin⟩ := ht.exists_isMinOn hn hc.continuousOn
  have hp' : 0 < f p := by
    by_cases h0 : p.2 = 0
    · unfold f
      rw [h0, norm_zero, zero_add]
      exact norm_pos_iff.mpr (h p.1 hp.1)
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h0) (norm_nonneg _)
  refine ⟨min 1 (f p), by positivity, ?_⟩
  intro c hc z
  by_cases hz : ‖z‖ ≤ 1
  · have ht' : (c,z) ∈ T := ⟨hc, by simpa [mem_closedBall] using hz⟩
    exact (min_le_right _ _).trans (hmin ht')
  · exact (min_le_left _ _).trans ((le_of_not_ge hz).trans (le_add_of_nonneg_right (norm_nonneg _)))

private lemma gaps {S : Set ℂ} (hs : IsCompact S) (hne : S.Nonempty)
    {d : ℕ} (h : ∀ k, 0 < k → ∀ c ∈ S, orbit d k c ≠ 0) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i < j → j ≤ m → ∀ K, ∀ c ∈ S,
      δ ≤ ‖orbit d (K+i) c‖ + ‖orbit d (K+j) c‖ := by
  have hsep (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k, 0 < k → k ≤ n → ∀ c ∈ S, ∀ z,
      δ ≤ ‖z‖ + ‖it d k c z‖ := by
    induction n with
    | zero => exact ⟨1, by norm_num, fun k hk h0 => by omega⟩
    | succ n ih =>
      obtain ⟨a,ha,ha'⟩ := ih
      obtain ⟨b,hb,hb'⟩ := separated hs hne d (n+1) (h _ (by omega))
      refine ⟨min a b, by positivity, ?_⟩
      intro k hk hk' c hc z
      rcases hk'.eq_or_lt with rfl | hlt
      · exact (min_le_right _ _).trans (hb' c hc z)
      · exact (min_le_left _ _).trans (ha' k hk (by omega) c hc z)
  obtain ⟨δ,hδ,hsep'⟩ := hsep m
  refine ⟨δ,hδ,?_⟩
  intro i j hij hj K c hc
  have hcomp : orbit d (K+j) c = it d (j-i) c (orbit d (K+i) c) := by
    unfold orbit it
    rw [← Function.iterate_add_apply, show j-i+(K+i)=K+j by omega]
  rw [hcomp]
  exact hsep' (j-i) (by omega) (by omega) c hc _

private lemma block_nonneg {m d K : ℕ} (hm : 0 < m) {c : ℂ} {δ : ℝ}
    (hsep : ∀ i j, i < j → j ≤ m → δ ≤ ‖orbit d (K+i) c‖ + ‖orbit d (K+j) c‖)
    (hlo : ∀ i, -3*Real.log 4 ≤ u d (K+i) c)
    (hok : ∀ i, δ/2 ≤ ‖orbit d (K+i) c‖ → -(1/(m:ℝ)) ≤ u d (K+i) c) :
    0 ≤ 3*Real.log 4 + 1 + ∑ i ∈ Finset.range m, u d (K+i) c := by
  have hm' : (0:ℝ) < m := by positivity
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (Finset.range m)
    (fun i => ‖orbit d (K+i) c‖) (Finset.nonempty_range_iff.mpr hm.ne')
  have hh : ∀ i ∈ (Finset.range m).erase a, -(1/(m:ℝ)) ≤ u d (K+i) c := by
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    apply hok
    have h1 := hmin i hi
    have h2 := Finset.mem_range.mp hi
    have h3 := Finset.mem_range.mp ha
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hsep i a hlt h3.le]
    · linarith [hsep a i hgt h2.le]
  have hsum : -1 ≤ ∑ i ∈ (Finset.range m).erase a, u d (K+i) c := by
    refine le_trans ?_ (Finset.sum_le_sum hh)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha, Finset.card_range,
      mul_neg, ← mul_div_assoc, mul_one, neg_le_neg_iff, div_le_one hm']
    exact_mod_cast Nat.sub_le m 1
  rw [← Finset.add_sum_erase _ _ ha]
  linarith [hlo a]

private lemma harmonic_block {d K m : ℕ} {S : Set ℂ}
    (h : ∀ i : ℕ, ∀ c ∈ S, orbit d (K+i) c ≠ 0) :
    HarmonicOnNhd (fun c => 3*Real.log 4 + 1 + ∑ i ∈ Finset.range m, u d (K+i) c) S := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ, ← add_assoc]
    exact ih.add (harmonic (h m))

/-- A late block has tiny per-term errors both for bounded orbits and
for all terms in the block except the possible near-return. -/
private lemma late {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (δ : ℝ) (j : ℕ) :
    ∃ K : ℕ, 0 < K ∧ j ≤ K ∧ ∀ i : ℕ,
      -(1/(m:ℝ)) ≤ Real.log (δ/2) / (d:ℝ)^(K+i) ∧
      Real.log 2 / (d:ℝ)^(K+i) ≤ 1/(m:ℝ) := by
  have ht (a : ℝ) : Tendsto (fun k : ℕ => a/(d:ℝ)^k) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < d)))
  have h1 := (ht (Real.log (δ/2))).eventually
    (lt_mem_nhds (show -(1/(m:ℝ)) < 0 by simp [hm]))
  have h2 := (ht (Real.log 2)).eventually
    (gt_mem_nhds (show 0 < 1/(m:ℝ) by positivity))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨k+j+1,by omega,by omega,?_⟩
  intro i
  obtain ⟨ha,hb⟩ := hk (k+j+1+i) (by omega)
  exact ⟨ha.le,hb.le⟩

private lemma no_disk {d : ℕ} (hd : 2 ≤ d) {x y : ℂ} {r : ℝ}
    (hr : 0 < r) (hy : dist y x < r/2)
    (hx : ∀ k, ‖orbit d k x‖ ≤ 2)
    (he : ∃ j, 4 ≤ ‖orbit d j y‖)
    (hb : ∀ c ∈ closedBall y (4*r), ‖c‖ ≤ 3)
    (hz : ∀ k, 0 < k → ∀ c ∈ closedBall y (4*r), orbit d k c ≠ 0) : False := by
  have hdy : y ∈ closedBall y (4*r) := mem_closedBall_self (by positivity)
  have hxy : ∀ c ∈ closedBall x r, dist c y < (4*r)/2 := by
    intro c hc
    linarith [dist_triangle c x y, dist_comm x y, mem_closedBall.mp hc]
  have hsub : closedBall x r ⊆ closedBall y (4*r) :=
    fun c hc => mem_closedBall.mpr (by linarith [hxy c hc])
  obtain ⟨j,hj⟩ := he
  let A := Real.log 4
  let ε := Real.log 2 / (d:ℝ)^j
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he' : 0 < ε := div_pos (Real.log_pos (by norm_num)) (pow_pos hd' _)
  have ha : 0 < A := Real.log_pos (by norm_num)
  have hey (k : ℕ) (hk : j ≤ k) : ε ≤ u d k y := escape hd (hb y hdy) j hj k hk
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(3*A+2)/ε)
  have hm' := (div_lt_iff₀ he').mp hm
  have hm0 : 0 < m := by
    exact_mod_cast (lt_trans (by positivity) hm : (0:ℝ) < m)
  have hsmall (k : ℕ) (hk : 0 < k) (c : ℂ) (hc : c ∈ closedBall x r) :=
    hz k hk c (hsub hc)
  obtain ⟨δ,_hδ,hsep⟩ := gaps (isCompact_closedBall x r)
    ⟨x,mem_closedBall_self hr.le⟩ hsmall m
  obtain ⟨K,hK,hjK,hgood⟩ := late hd hm0 δ j
  let F := fun c => 3*A+1+∑ i ∈ Finset.range m, u d (K+i) c
  have hF : HarmonicOnNhd F (closedBall x r) :=
    harmonic_block (fun i => hsmall (K+i) (by omega))
  have hpos (c : ℂ) (hc : c ∈ closedBall x r) : 0 ≤ F c := by
    apply block_nonneg hm0 (fun i j hij hj => hsep i j hij hj K c hc)
    · intro i
      let G := (fun _ : ℂ => A) - u d (K+i)
      have hg : HarmonicOnNhd G (closedBall y (4*r)) :=
        (harmonicOnNhd_const _).sub (harmonic (hz (K+i) (by omega)))
      have hg' : ∀ z ∈ closedBall y (4*r), 0 ≤ G z :=
        fun z h => sub_nonneg.mpr (upper hd (hb z h) _ (hz (K+i) (by omega) z h))
      have hh := harnack (by positivity) hg hg' (hxy c hc)
      change A-u d (K+i) c ≤ 4*(A-u d (K+i) y) at hh
      change -3*A ≤ _
      linarith [hey (K+i) (by omega)]
    · intro i hi
      exact (hgood i).1.trans (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) hi) (pow_pos hd' _).le)
  have hfy : (m:ℝ)*ε ≤ F y := by
    have hs : ∑ _i ∈ Finset.range m, ε ≤ ∑ i ∈ Finset.range m, u d (K+i) y :=
      Finset.sum_le_sum fun i _ => hey _ (by omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    unfold F
    linarith
  have hfx : F x ≤ 3*A+2 := by
    have hxk (i : ℕ) : u d (K+i) x ≤ 1/(m:ℝ) := by
      have hx' := hsmall (K+i) (by omega) x (mem_closedBall_self hr.le)
      apply le_trans _ (hgood i).2
      exact div_le_div_of_nonneg_right (Real.log_le_log (norm_pos_iff.mpr hx') (hx _))
        (pow_pos hd' _).le
    have hs := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hxk i)
    have hmne : (m:ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hmne] at hs
    unfold F
    linarith
  linarith [harnack hr hF hpos hy]

end CenterApproximation

open Mandelbrot CenterApproximation OMA.R_Mandelbrot_MLC_general_exponent_R2

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R2.H1 := by
  intro d hd x hx t ht
  by_contra h
  let r := min (t/8) (1/8)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ t/8 := min_le_left _ _
  have hr2 : r ≤ 1/8 := min_le_right _ _
  have hxm : x ∈ multibrotSet d :=
    by simpa only [(multibrot_compact hd).isClosed.closure_eq] using frontier_subset_closure hx
  have hx2 : ‖x‖ ≤ 2 := by
    simpa [zero_pow (show d ≠ 0 by omega)] using orbit_bound hd hxm 1
  have hx' : x ∈ closure (multibrotSet d)ᶜ := frontier_subset_closure (by rw [frontier_compl]; exact hx)
  obtain ⟨y,hy,hdist⟩ := Metric.mem_closure_iff.mp hx' (r/2) (by positivity)
  rw [dist_comm] at hdist
  have hesc : Tendsto (orbit d · y) atTop (Bornology.cobounded ℂ) := by
    exact not_not.mp hy
  have hfar := tendsto_norm_cobounded_atTop.comp hesc
  obtain ⟨j,hj⟩ := (hfar.eventually (eventually_ge_atTop 4)).exists
  have hdisk (c : ℂ) (hc : c ∈ closedBall y (4*r)) : dist c x ≤ 5*r := by
    linarith [dist_triangle c y x, mem_closedBall.mp hc]
  refine no_disk hd hr hdist (orbit_bound hd hxm) ⟨j,hj⟩ ?_ ?_
  · intro c hc
    have htri := dist_triangle c x 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith [hdisk c hc]
  · intro k hk c hc he
    exact h ⟨c,k,hk,he,by linarith [hdisk c hc]⟩

end
