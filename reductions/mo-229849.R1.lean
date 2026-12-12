import OMAStatements.S_mo_229849

/-!
# The pizza lemma, removing all seven vertex singularities

Two inputs remain. H1 is the sector construction with matching on open
sides. No derivative estimate is required at any vertex. H2 is local
geometry of the *target* disk alone, independent of the analytic arcs.

The analytic difficulty when an arc is tangent to the rim is that even
the first derivatives of a sector map may blow up near a vertex. We
postcompose with a radial homeomorphism in each target chart. Its weights
are chosen after seeing the singularity, using a series of smooth maps
vanishing near it. The proof needs no rate of approach to a vertex.
-/

open Set Metric Filter
open scoped Topology ContDiff
open OMA.S_mo_229849

namespace OMA.R_mo_229849_R1

/-- Positive summable coefficients with a twice differentiable weighted sum.
The derivative majorants use the smooth-series method of Mathlib's
Analysis/Calculus/BumpFunction/FiniteDimension. -/
lemma weights (f : ℕ → ℂ → ℂ) (sm : ∀ i, ContDiff ℝ 2 (f i))
    (cp : ∀ i, HasCompactSupport (f i)) :
    ∃ c : ℕ → ℝ, (∀ i, 0 < c i) ∧ Summable c ∧
      ContDiff ℝ 2 (fun z => ∑' i, c i • f i z) := by
  have bound (i : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, k ≤ 2 →
      ∀ z, ‖iteratedFDeriv ℝ k (f i) z‖ ≤ M := by
    have one (k : ℕ) : ∃ a : ℝ, k ≤ 2 →
        ∀ z, ‖iteratedFDeriv ℝ k (f i) z‖ ≤ a := by
      by_cases h : k ≤ 2
      · have b : BddAbove (range fun z => ‖iteratedFDeriv ℝ k (f i) z‖) := by
          apply ((sm i).continuous_iteratedFDeriv (by exact_mod_cast h)).norm.bddAbove_range_of_hasCompactSupport
          exact HasCompactSupport.comp_left ((cp i).iteratedFDeriv k) norm_zero
        obtain ⟨a, ha⟩ := b
        exact ⟨a, fun _ z => ha (mem_range_self z)⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose a ba using one
    refine ⟨max 1 (max (a 0) (max (a 1) (a 2))), le_max_left _ _, ?_⟩
    intro k hk z
    refine (ba k hk z).trans ((show a k ≤ max (a 0) (max (a 1) (a 2)) from ?_).trans
      (le_max_right _ _))
    interval_cases k <;> simp
  choose M m b using bound
  let g := fun i : ℕ => ((1:ℝ)/2)^i
  have gs : Summable g := summable_geometric_two
  have gp (i : ℕ) : 0 < g i := by unfold g; positivity
  have mp (i : ℕ) : 0 < M i := lt_of_lt_of_le zero_lt_one (m _)
  let c := fun i => g i / M i
  have pos (i : ℕ) : 0 < c i := div_pos (gp _) (mp _)
  have eq (i : ℕ) : c i * M i = g i := div_mul_cancel₀ _ (mp i).ne'
  have cs : Summable c := Summable.of_nonneg_of_le (fun i => (pos i).le)
    (fun i => by nlinarith [pos i, eq i, m i]) gs
  refine ⟨c, pos, cs, ?_⟩
  apply contDiff_tsum (𝕜 := ℝ) (N := 2) (f := fun i => c i • f i) (v := fun _ => g)
    (fun i => (sm i).const_smul (c i)) (fun _ _ => gs)
  intro k i z hk
  have h2 : k ≤ 2 := by exact_mod_cast hk
  rw [iteratedFDeriv_const_smul_apply, norm_smul, Real.norm_of_nonneg (pos i).le]
  · exact (mul_le_mul_of_nonneg_left (b i k h2 z) (pos i).le).trans (eq i).le
  · exact (sm i).contDiffAt.of_le (by exact_mod_cast h2)


lemma profile {r : ℝ} {b : ℕ → ℝ → ℝ} (c : ℕ → ℝ)
    (pos : ∀ i, 0 < c i) (cs : Summable c)
    (sm : ∀ n, ContDiff ℝ 2 (b n)) (mn : ∀ n, Monotone (b n))
    (nn : ∀ n t, 0 ≤ b n t) (le : ∀ n t, b n t ≤ 1)
    (zero : ∀ n, b n 0 = 0) (one : ∀ n, b n r = 1)
    (tail : ∀ x : ℝ, 0 < x → ∃ N : ℕ, ∀ i ≥ N, b i x = 1) :
    ∃ u : ℝ → ℝ, Continuous u ∧ Monotone u ∧ u 0 = 0 ∧
      (∀ t > 0, 0 < u t ∧ ContDiffAt ℝ 2 u t) ∧ (∀ t ≥ r, u t = 1) ∧
      ∀ t, u t = (∑' i, c i * b i t) / (∑' i, c i) := by
  let a := fun n t => c n * b n t
  have np (n t) : 0 ≤ a n t := mul_nonneg (pos n).le (nn n t)
  have cap (n t) : a n t ≤ c n := mul_le_of_le_one_right (pos n).le (le n t)
  have sa (t : ℝ) : Summable fun n => a n t :=
    Summable.of_nonneg_of_le (fun n => np n _) (fun n => cap n _) cs
  have sc : 0 < ∑' i, c i := cs.tsum_pos (fun n => (pos n).le) 0 (pos _)
  let g := fun t => ∑' n, a n t
  have gc : Continuous g :=
    continuous_tsum (fun n => continuous_const.mul (sm n).continuous) cs
      (fun n t => (Real.norm_of_nonneg (np n t)).le.trans (cap n t))
  refine ⟨fun t => g t / (∑' i, c i), gc.div_const _, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro x y xy
    exact div_le_div_of_nonneg_right
      (Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (mn n xy) (pos n).le)
        (sa x) (sa y)) sc.le
  · simp [g, a, zero]
  · intro t tp
    obtain ⟨N, hN⟩ := tail (t / 2) (by positivity)
    have key (i : ℕ) (hi : N ≤ i) (s : ℝ) (hs : t / 2 < s) : a i s = c i := by
      have e := le_antisymm (le i s) ((hN i hi).symm.le.trans (mn i hs.le))
      simp [a, e]
    refine ⟨div_pos ((sa _).tsum_pos (fun n => np n t) N ?_) sc, ?_⟩
    · rw [key _ le_rfl _ (by linarith)]
      exact pos _
    · apply ContDiffAt.div_const
      have smf : ContDiffAt ℝ 2
          (fun x => (∑ i ∈ Finset.range N, a i x) + ∑' i, c (i+N)) t :=
        (ContDiffAt.sum (fun i _ => contDiffAt_const.mul (sm i).contDiffAt)).add contDiffAt_const
      apply smf.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds (show t / 2 < t by linarith)] with x hx
      change (∑' i, a i x) = _
      rw [← (sa x).sum_add_tsum_nat_add N]
      exact congrArg (_ + ·) (tsum_congr (fun n => key _ (Nat.le_add_left _ _) _ hx))
  · intro t ht
    have e (i : ℕ) : b i t = 1 := le_antisymm (le i t) ((one i).symm.le.trans (mn i ht))
    simpa [g, a, e] using div_self sc.ne'

/-- A radial postcomposition can absorb an isolated singularity of any
severity. Only continuity *at* a and punctured C² regularity are needed. -/
lemma radial {a : ℂ} {Z : ℂ → ℂ} (cont : ContinuousAt Z a) (zero : Z a = 0)
    (smooth : ∀ᶠ y in 𝓝[≠] a, ContDiffAt ℝ 2 Z y) {r : ℝ} (rp : 0 < r) :
    ∃ u : ℝ → ℝ, Continuous u ∧ Monotone u ∧ u 0 = 0 ∧
      (∀ t > 0, 0 < u t ∧ ContDiffAt ℝ 2 u t) ∧ (∀ t ≥ r, u t = 1) ∧
      ContDiffAt ℝ 2 (fun z => u ‖Z z‖ • Z z) a := by
  let l := fun n : ℕ => (n : ℝ) + 2 / r
  have lp (n : ℕ) : 0 < l n := by unfold l; positivity
  let b := fun n t => Real.smoothTransition (l n * t - 1)
  have sm (n : ℕ) : ContDiff ℝ 2 (b n) :=
    (Real.smoothTransition.contDiff (n := 2)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have mn (n : ℕ) : Monotone (b n) := fun _ _ h =>
    Real.smoothTransition.monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left h (lp n).le) _)
  have nn (n t) : 0 ≤ b n t := Real.smoothTransition.nonneg _
  have le (n t) : b n t ≤ 1 := Real.smoothTransition.le_one _
  have bz (n) : b n 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  have br (n) : b n r = 1 := by
    apply Real.smoothTransition.one_of_one_le
    unfold l
    rw [add_mul, div_mul_cancel₀ _ rp.ne']
    nlinarith [show 0 ≤ (n:ℝ) * r by positivity]
  have tail (t : ℝ) (tp : 0 < t) : ∃ N : ℕ, ∀ i ≥ N, b i t = 1 := by
    obtain ⟨N, hn⟩ := exists_nat_gt (2 / t)
    refine ⟨N, fun i hi => Real.smoothTransition.one_of_one_le ?_⟩
    have h : 2 / t < l i :=
      hn.trans_le ((show (N:ℝ) ≤ i by exact_mod_cast hi).trans
        (le_add_of_nonneg_right (by positivity)))
    linarith [(div_lt_iff₀ tp).mp h]
  obtain ⟨ρ, ρp, sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp smooth)
  let η : ContDiffBump a := ⟨ρ/3, ρ/2, by linarith, by linarith⟩
  let f := fun n => (η : ℂ → ℝ) • (fun z => b n ‖Z z‖ • Z z)
  have cp (n) : HasCompactSupport (f n) := η.hasCompactSupport.smul_right
  have sf (n) : ContDiff ℝ 2 (f n) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have van : ContDiffAt ℝ 2 (fun _ : ℂ => (0:ℂ)) z := contDiffAt_const
    by_cases hz : z ∈ tsupport (η : ℂ → ℝ)
    · rw [η.tsupport_eq, mem_closedBall] at hz
      have near : z ∈ ball a ρ :=
        mem_ball.mpr (hz.trans_lt (show ρ/2 < ρ by linarith))
      have good : z ≠ a → ContDiffAt ℝ 2 Z z := sub near
      by_cases h0 : Z z = 0
      · have cz : ContinuousAt Z z := by
          by_cases e : z = a
          · exact e.symm ▸ cont
          · exact (good e).continuousAt
        have h : ContinuousAt (fun w => l n * ‖Z w‖ - 1) z :=
          (continuousAt_const.mul cz.norm).sub continuousAt_const
        apply van.congr_of_eventuallyEq
        filter_upwards [h.eventually (gt_mem_nhds (show l n * ‖Z z‖ - 1 < 0 by simp [h0]))]
          with w hw
        have e : b n ‖Z w‖ = 0 := Real.smoothTransition.zero_of_nonpos (le_of_lt hw)
        simp [f, e]
      · have sz := good (by rintro rfl; contradiction)
        exact η.contDiff.contDiffAt.smul (((sm n).contDiffAt.comp z (sz.norm ℝ h0)).smul sz)
    · apply van.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
      simp [f, image_eq_zero_of_notMem_tsupport hw]
  obtain ⟨c, pos, cs, fs⟩ := weights f sf cp
  obtain ⟨u, uc, um, uz, up, ur, ueq⟩ := profile c pos cs sm mn nn le bz br tail
  refine ⟨u, uc, um, uz, up, ur, ?_⟩
  apply (fs.contDiffAt.const_smul (∑' i, c i)⁻¹).congr_of_eventuallyEq
  filter_upwards [η.eventuallyEq_one] with z hz
  have ss : Summable fun n => c n * b n ‖Z z‖ :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (pos n).le (nn n _))
      (fun n => mul_le_of_le_one_right (pos n).le (le n _)) cs
  rw [ueq, div_eq_inv_mul, mul_smul, ← ss.tsum_smul_const]
  simp [f, show η z = 1 from hz, mul_smul]

/-- Make smooth maps on the sectors with common boundary values and
flatten the normal coordinate on each open side. Singularities at the
vertices are allowed, with a punctured extension also at the rim. -/
def H1 : Prop :=
  ∀ a : Fin 6 → ℝ → ℂ, Pizza a →
    ∃ (h : Disk ≃ₜ Disk) (F : ℂ → ℂ),
      (∀ x : Disk, F x = (h x : ℂ)) ∧ F 0 = 0 ∧
      (∀ i, (F ∘ a i) '' Icc 0 1 = segment ℝ 0 (direction i)) ∧
      ∀ x ∈ Disk, ContinuousAt F x ∧
        (F x ∉ insert 0 (range direction) → ContDiffAt ℝ 2 F x) ∧
        ∀ᶠ y in 𝓝[≠] x, ContDiffAt ℝ 2 F y

/-- Radial changes of coordinates in small target charts. The intended
charts are Cartesian at the center and (angle difference, signed depth)
at a rim point. Use disjoint neighborhoods, and extend by the identity. -/
def H2 : Prop :=
  ∀ b ∈ insert 0 (range direction), ∃ r : ℝ, 0 < r ∧ ∃ Φ Ψ : ℂ → ℂ,
    Φ b = 0 ∧ ContDiffAt ℝ 2 Φ b ∧ ContDiffAt ℝ 2 Ψ 0 ∧
    ∀ u : ℝ → ℝ, Continuous u → Monotone u → u 0 = 0 →
    (∀ t > 0, 0 < u t ∧ ContDiffAt ℝ 2 u t) → (∀ t ≥ r, u t = 1) →
    ∃ (k : Disk ≃ₜ Disk) (G : ℂ → ℂ),
      (∀ x : Disk, G x = (k x : ℂ)) ∧ G 0 = 0 ∧
      (∀ i, G '' segment ℝ 0 (direction i) = segment ℝ 0 (direction i)) ∧
      (∀ z ∈ Disk, z ≠ b → ContDiffAt ℝ 2 G z) ∧
      (∀ z ∈ insert 0 (range direction), z ≠ b → G =ᶠ[𝓝 z] id) ∧
      G =ᶠ[𝓝 b] fun z => Ψ (u ‖Φ z‖ • Φ z)

lemma finish (charts : H2) (a : Fin 6 → ℝ → ℂ)
    (S : Set ℂ) (fin : S.Finite) (sub : S ⊆ insert 0 (range direction))
    (h : Disk ≃ₜ Disk) (F : ℂ → ℂ)
    (compat : ∀ x : Disk, F x = (h x : ℂ)) (zero : F 0 = 0)
    (side : ∀ i, (F ∘ a i) '' Icc 0 1 = segment ℝ 0 (direction i))
    (reg : ∀ x ∈ Disk, ContinuousAt F x ∧
      (F x ∉ S → ContDiffAt ℝ 2 F x) ∧ ∀ᶠ y in 𝓝[≠] x, ContDiffAt ℝ 2 F y) :
    ∃ (k : Disk ≃ₜ Disk) (G : ℂ → ℂ), ContDiffOn ℝ 2 G Disk ∧
      (∀ x : Disk, G x = (k x : ℂ)) ∧ G 0 = 0 ∧
      ∀ i, (G ∘ a i) '' Icc 0 1 = segment ℝ 0 (direction i) := by
  induction S, fin using Set.Finite.induction_on generalizing h F with
  | empty =>
    exact ⟨h, F, fun x hx => ((reg x hx).2.1 (notMem_empty _)).contDiffWithinAt,
      compat, zero, side⟩
  | @insert b S hbs _ ih =>
    have ss : S ⊆ insert 0 (range direction) := (subset_insert b S).trans sub
    by_cases ex : ∃ x ∈ Disk, F x = b
    case neg =>
      refine ih ss h F compat zero side (fun x hx => ⟨(reg x hx).1, ?_, (reg x hx).2.2⟩)
      exact fun hn => (reg x hx).2.1 (by
        rintro (e|s)
        · exact ex ⟨x,hx,e⟩
        · exact hn s)
    obtain ⟨p, hp, fp⟩ := ex
    have uniq (x) (hx : x ∈ Disk) (fx : F x = b) : x = p := by
      have heq : h ⟨x,hx⟩ = h ⟨p,hp⟩ := by
        apply Subtype.ext
        rw [← compat, ← compat]
        exact fx.trans fp.symm
      exact congrArg Subtype.val (h.injective heq)
    obtain ⟨r, rp, Φ, Ψ, bz, df, dg, chart⟩ := charts b (sub (mem_insert _ _))
    have ct : Tendsto F (𝓝 p) (𝓝 b) := fp ▸ (reg p hp).1.tendsto
    have lim : ContinuousAt (Φ ∘ F) p := (fp.symm ▸ df.continuousAt).comp (reg p hp).1
    have ev : ∀ᶠ y in 𝓝[≠] p, ContDiffAt ℝ 2 (Φ ∘ F) y := by
      filter_upwards [(reg p hp).2.2,
        (ct.eventually (df.eventually (by decide))).filter_mono nhdsWithin_le_nhds]
        with y fy gy
      exact gy.comp y fy
    have z : (Φ ∘ F) p = 0 := by simp [fp, bz]
    obtain ⟨u, uc, um, uz, up, ur, sm⟩ := radial lim z ev rp
    obtain ⟨k, G, kg, gz, gs, gd, gi, eq⟩ := chart u uc um uz up ur
    have atp : ContDiffAt ℝ 2 (G ∘ F) p := by
      have dp : ContDiffAt ℝ 2 Ψ (u ‖(Φ ∘ F) p‖ • (Φ ∘ F) p) := by
        rw [z, smul_zero]
        exact dg
      exact (dp.comp p sm).congr_of_eventuallyEq (eq.comp_tendsto ct)
    apply ih ss (h.trans k) (G ∘ F)
    · exact fun x => (congrArg G (compat x)).trans (kg (h x))
    · simp [zero, gz]
    · intro i
      rw [Function.comp_assoc, Set.image_comp, side, gs]
    · intro x hx
      obtain ⟨cx, dx, px⟩ := reg x hx
      by_cases inside : F x ∈ S
      · have e : G ∘ F =ᶠ[𝓝 x] F :=
          (gi _ (ss inside) (fun h' => hbs (h' ▸ inside))).comp_tendsto cx.tendsto
        refine ⟨cx.congr e.symm, fun hn => (hn (e.eq_of_nhds.symm ▸ inside)).elim, ?_⟩
        filter_upwards [px, e.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with y hy ey
        exact hy.congr_of_eventuallyEq ey
      have good : ContDiffAt ℝ 2 (G ∘ F) x := by
        by_cases e : F x = b
        · exact (uniq x hx e).symm ▸ atp
        · have mem : F x ∈ Disk := (compat ⟨x,hx⟩).symm ▸ (h ⟨x,hx⟩).property
          exact (gd _ mem e).comp x (dx (by simp [e, inside]))
      exact ⟨good.continuousAt, fun _ => good,
        (good.eventually (by decide)).filter_mono nhdsWithin_le_nhds⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_229849.main := by
  intro sectors charts a ha
  obtain ⟨h, F, e, z, s, reg⟩ := sectors a ha
  exact finish charts a _ ((finite_range direction).insert 0) (Subset.refl _) h F e z s reg

end OMA.R_mo_229849_R1
