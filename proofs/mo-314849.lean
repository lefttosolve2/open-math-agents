import OMAStatements.S_mo_314849
import Mathlib

-- Problem: mo-314849
-- Upstream: https://mathoverflow.net/questions/314849
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_314849
open OMA.S_mo_314849 MeasureTheory Filter Topology
noncomputable section

abbrev C (f : Field) := ContDiff ℝ 1 f
variable {f g a b c : Field} {i : Fin 3}

lemma dc (h : C f) (i : Fin 3) : Continuous (D i f) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma ds (h : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (D i f) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport f) h
  intro z hz
  by_contra hn
  exact hz (by simp [D, fderiv_of_notMem_tsupport ℝ hn])

lemma integ (hf : Continuous f) (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun z => f z * g z) :=
  (hf.mul hg).integrable_of_hasCompactSupport hs.mul_left

lemma ibp (h : C f) (i : Fin 3) : Grad i f (D i f) := by
  intro φ ht
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integ (dc h i) ht.1.continuous ht.2.1)
    (integ h.continuous (dc ht.1 i) (ds ht.2.1 i))
    (integ h.continuous ht.1.continuous ht.2.1)
    (fun z _ => h.differentiable one_ne_zero z) (fun z _ => ht.1.differentiable one_ne_zero z)

def R (a b c : Field) := ∀ z, D 0 a z + D 1 b z + D 2 c z = 0

lemma projects (n : ℕ) (h : R a b c) : Projects n a b c := by
  intro t _ ψ _
  simp [h _]

lemma balance (ha : C a) (hb : C b) (hc : C c) (h : R a b c) : Balance a b c := by
  intro φ ht
  rw [ibp ha 0 φ ht, ibp hb 1 φ ht, ibp hc 2 φ ht, ← neg_add, ← neg_add,
    ← integral_add (integ (dc ha 0) ht.1.continuous ht.2.1)
      (integ (dc hb 1) ht.1.continuous ht.2.1),
    ← integral_add (f := fun z => D 0 a z * φ z + D 1 b z * φ z) ((integ (dc ha 0) ht.1.continuous ht.2.1).add
      (integ (dc hb 1) ht.1.continuous ht.2.1)) (integ (dc hc 2) ht.1.continuous ht.2.1)]
  simp [← add_mul, h _]

lemma da (i : Fin 3) (hf : C f) (hg : C g) (z : Space) :
    D i (fun x => f x + g x) z = D i f z + D i g z := by
  simp [D, fderiv_fun_add (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]

lemma dsub (i : Fin 3) (hf : C f) (hg : C g) (z : Space) :
    D i (fun x => f x - g x) z = D i f z - D i g z := by
  simp [D, fderiv_fun_sub (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]

lemma dm (i : Fin 3) (hf : C f) (hg : C g) (z : Space) :
    D i (fun x => f x * g x) z = f z * D i g z + g z * D i f z := by
  simp [D, fderiv_fun_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]

lemma dx (i j : Fin 3) (z : Space) : D i (fun x => x j) z = (Pi.single i 1 : Space) j := by
  simp [D, (hasFDerivAt_apply (𝕜 := ℝ) j z).fderiv]

lemma dk (i : Fin 3) (r : ℝ) (z : Space) : D i (fun _ => r) z = 0 := by simp [D]

lemma dsum (i : Fin 3) (n : ℕ) (m : Modes) (hm : ∀ j, C (m j)) (z : Space) :
    D i (part n m) z = ∑ j ∈ Finset.range n, D i (m j) z := by
  have e : part n m = fun x => ∑ j ∈ Finset.range n, m j x := by ext; simp [part]
  rw [e]
  simp [D, fderiv_fun_sum (A := m) (fun j _ => (hm j).differentiable one_ne_zero z)]

lemma cp (n : ℕ) (m : Modes) (hm : ∀ j, C (m j)) : C (part n m) := by
  unfold part C
  rw [show (∑ j ∈ Finset.range n, m j) = fun x => ∑ j ∈ Finset.range n, m j x by ext; simp]
  exact ContDiff.sum (fun j _ => hm j)


lemma dcos (i : Fin 3) (hf : C f) (z : Space) :
    D i (fun x => Real.cos (f x)) z = -Real.sin (f z) * D i f z := by
  simp [D, (hf.differentiable one_ne_zero z).hasFDerivAt.cos.fderiv]

lemma dsin (i : Fin 3) (hf : C f) (z : Space) :
    D i (fun x => Real.sin (f x)) z = Real.cos (f z) * D i f z := by
  simp [D, (hf.differentiable one_ne_zero z).hasFDerivAt.sin.fderiv]

lemma dexp (i : Fin 3) (hf : C f) (z : Space) :
    D i (fun x => Real.exp (f x)) z = Real.exp (f z) * D i f z := by
  simp [D, (hf.differentiable one_ne_zero z).hasFDerivAt.exp.fderiv]

variable (n : ℕ) (A B W : Seq)
lemma modes (hw : ∀ j, 1 ≤ W j) (z : Space) :
    D 0 (part n (prim B W)) z = part n (shear B W) z ∧
    D 0 (part n (twice B W)) z = part n (prim B W) z ∧
    D 0 (part n (heat A)) z + part n (OMA.S_mo_314849.slope A) z = D 2 (part n (OMA.S_mo_314849.slope A)) z ∧
    D 2 (part n (heat A)) z = part n (OMA.S_mo_314849.slope A) z := by
  have hp : ∀ j, C (prim B W j) := by unfold C prim; fun_prop
  have ht : ∀ j, C (twice B W j) := by unfold C twice; fun_prop
  have hh : ∀ j, C (heat A j) := by unfold C heat; fun_prop
  have hs : ∀ j, C (OMA.S_mo_314849.slope A j) := by unfold C OMA.S_mo_314849.slope; fun_prop
  rw [dsum _ _ _ hp, dsum _ _ _ ht, dsum _ _ _ hh, dsum _ _ _ hs, dsum _ _ _ hh]
  simp only [part, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply Finset.sum_congr rfl
    intro j _
    have hw' : 0 < W j := lt_of_lt_of_le zero_lt_one (hw j)
    delta prim twice shear heat OMA.S_mo_314849.slope
    simp (disch := unfold C; fun_prop) only [dm, dsub,
      dsin, dcos, dexp, dk, dx, Pi.single_apply]
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide]
    field_simp
    <;> ring



lemma spatial (z : Space) :
    D 1 (part n (shear B W)) z = 0 ∧ D 2 (part n (shear B W)) z = 0 ∧
    D 1 (part n (prim B W)) z = 0 ∧ D 2 (part n (prim B W)) z = 0 ∧
    D 1 (part n (twice B W)) z = 0 ∧ D 2 (part n (twice B W)) z = 0 ∧
    D 1 (part n (heat A)) z = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [dsum _ _ _ (by unfold C; delta shear prim twice heat; fun_prop)]
    apply Finset.sum_eq_zero
    intro j _
    delta prim twice shear heat
    simp (disch := unfold C; fun_prop) only [dm, dsub,
      dsin, dcos, dexp, dk, dx, Pi.single_apply]
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide]

def Strong (F : Flow) :=
  D 1 F.v = 0 ∧ D 2 F.v = F.c ∧ D 1 F.u = 1 ∧ D 2 F.u = F.g ∧
  R 0 F.v 1 ∧ R 0 (F.v * F.v + (F.p - F.u)) (F.v - F.c) ∧
  R 0 F.v (1 + (F.p - F.u)) ∧ R F.u (F.v * F.u - 1) (F.u - F.g)



lemma strongAux (s l r h d : Space → ℝ) (cs : C s) (cl : C l) (cr : C r) (ch : C h) (cd : C d)
    (ht : ∀ z, D 0 l z = s z ∧ D 0 r z = l z ∧ D 0 h z + d z = D 2 d z ∧ D 2 h z = d z)
    (hx : ∀ z, D 1 s z = 0 ∧ D 2 s z = 0 ∧ D 1 l z = 0 ∧ D 2 l z = 0 ∧
      D 1 r z = 0 ∧ D 2 r z = 0 ∧ D 1 h z = 0) : Strong (assemble s l r h d) := by
  unfold C at *
  unfold Strong R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first | funext z | intro z
    obtain ⟨hl, hr, hh, hd⟩ := ht z
    obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := hx z
    simp only [assemble, Pi.mul_def, Pi.add_def, Pi.sub_def, Pi.one_def, Pi.zero_def, sq]
    simp (disch := unfold C; first | assumption | fun_prop) only [da, dm, dsub, dk, dx, Pi.single_apply,
      hl, hr, ← hh, hd, a1,a2,a3,a4,a5,a6,a7]
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide] <;> ring



lemma trials :
    let F := spectral (part n) A B W
    Trial n F.v ∧ Trial n F.p ∧ Trial n F.u := by
  intro F
  have aux (q : Field) (hq : ∀ z, q z = q ![z 0, 0, 0]) :
      Trial n (fun z => F.u z - q z * z 1) := by
    intro t
    let w : Space := ![t,0,0]
    refine ⟨t^2 + 2*t + part n (twice B W) w, 1 - q w,
      -2*t - (t + part n (prim B W) w), 1,
      fun j => A j * Real.exp (-(k j)^2*t) * Real.cos (k j*t),
      fun j => -(A j * Real.exp (-(k j)^2*t) * Real.sin (k j*t)), ?_⟩
    intro z hz
    have e : part n (heat A) z = ∑ j ∈ Finset.range n,
        (A j * Real.exp (-(k j)^2*t) * Real.cos (k j*t) * Real.sin (k j*z 2) +
        -(A j * Real.exp (-(k j)^2*t) * Real.sin (k j*t)) * Real.cos (k j*z 2)) := by
      rw [part, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp only [heat, hz, mul_sub, Real.sin_sub]
      ring
    dsimp [F, spectral, assemble]
    rw [e, hq z]
    simp [part, prim, twice, hz, w]
    ring
  refine ⟨?_, aux (fun z => 1 + part n (shear B W) z) (by intro z; simp [part, shear]), ?_⟩
  · intro t
    refine ⟨t, 0, 1 + part n (shear B W) ![t,0,0], 0, 0, 0, ?_⟩
    intro z hz
    simp [F, spectral, assemble, part, shear, hz]
  · simpa using aux 0 (by intro; rfl)



lemma finishStrong (F : Flow) (hv : C F.v) (hu : C F.u) (hc : C F.c) (hp : C F.p)
    (hg : C F.g) (h : Strong F) : Galerkin n F ∧ Weak F := by
  obtain ⟨e1,e2,e3,e4,r1,r2,r3,r4⟩ := h
  have cz : C 0 := contDiff_const
  have co : C 1 := contDiff_const
  exact ⟨⟨projects n r1, projects n r2, projects n r3, projects n r4⟩,
    e1 ▸ ibp hv 1, e2 ▸ ibp hv 2, e3 ▸ ibp hu 1, e4 ▸ ibp hu 2,
    balance cz hv co r1, balance cz ((hv.mul hv).add (hp.sub hu)) (hv.sub hc) r2,
    balance cz hv (co.add (hp.sub hu)) r3,
    balance hu ((hv.mul hu).sub co) (hu.sub hg) r4⟩

lemma smoothAux (s l r h d : Space → ℝ) (cs : C s) (cl : C l) (cr : C r) (ch : C h) (cd : C d)
    (hs : Strong (assemble s l r h d)) :
    Galerkin n (assemble s l r h d) ∧ Weak (assemble s l r h d) := by
  refine finishStrong n _ ?_ ?_ ?_ ?_ ?_ hs
  all_goals
    unfold C at *
    dsimp [assemble]
    fun_prop

lemma finiteFlow (hw : ∀ j, 1 ≤ W j) :
    Galerkin n (spectral (part n) A B W) ∧ Weak (spectral (part n) A B W) := by
  have cs := cp n (shear B W) (by unfold C shear; fun_prop)
  have cl := cp n (prim B W) (by unfold C prim; fun_prop)
  have cr := cp n (twice B W) (by unfold C twice; fun_prop)
  have ch := cp n (heat A) (by unfold C heat; fun_prop)
  have cd := cp n (OMA.S_mo_314849.slope A) (by unfold C OMA.S_mo_314849.slope; fun_prop)
  exact smoothAux n _ _ _ _ _ cs cl cr ch cd
    (strongAux _ _ _ _ _ cs cl cr ch cd (modes n A B W hw) (spatial n A B W))

abbrev H := {z : Space | 0 ≤ z 0}
structure Good (u : Modes) (v : Field) : Prop where
  ct : ∀ n, Continuous (u n)
  lim : ∀ z ∈ H, Tendsto (fun n => u n z) atTop (𝓝 (v z))
  cv : ContinuousOn v H
  bd : ∃ m : Field, Continuous m ∧ ∀ n, ∀ z ∈ H, |u n z| ≤ m z

variable {u w : Modes}

lemma fixed (hf : Continuous f) : Good (fun _ => f) f :=
  ⟨fun _ => hf, fun _ _ => tendsto_const_nhds, hf.continuousOn,
   fun z => |f z|, hf.abs, fun _ _ _ => le_rfl⟩

lemma Good.add (x : Good u f) (y : Good w g) :
    Good (fun n z => u n z + w n z) (fun z => f z + g z) := by
  obtain ⟨m, hm, bm⟩ := x.bd
  obtain ⟨l, hl, bl⟩ := y.bd
  exact ⟨fun n => (x.ct n).add (y.ct n), fun z hz => (x.lim z hz).add (y.lim z hz),
    x.cv.add y.cv, _, hm.add hl, fun n z hz =>
    (abs_add_le _ _).trans (add_le_add (bm n z hz) (bl n z hz))⟩

lemma Good.sub (x : Good u f) (y : Good w g) :
    Good (fun n z => u n z - w n z) (fun z => f z - g z) := by
  obtain ⟨m, hm, bm⟩ := x.bd
  obtain ⟨l, hl, bl⟩ := y.bd
  exact ⟨fun n => (x.ct n).sub (y.ct n), fun z hz => (x.lim z hz).sub (y.lim z hz),
    x.cv.sub y.cv, _, hm.add hl, fun n z hz =>
    (abs_sub _ _).trans (add_le_add (bm n z hz) (bl n z hz))⟩



lemma Good.mul (x : Good u f) (y : Good w g) :
    Good (fun n z => u n z * w n z) (fun z => f z * g z) := by
  obtain ⟨m, hm, bm⟩ := x.bd
  obtain ⟨l, hl, bl⟩ := y.bd
  refine ⟨fun n => (x.ct n).mul (y.ct n), fun z hz => (x.lim z hz).mul (y.lim z hz),
    x.cv.mul y.cv, _, hm.mul hl, ?_⟩
  intro n z hz
  rw [abs_mul]
  exact mul_le_mul (bm n z hz) (bl n z hz) (abs_nonneg _) ((abs_nonneg _).trans (bm n z hz))

lemma Good.testing (x : Good u f) (φ : Field) (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hz : ∀ z, z ∉ H → φ z = 0) :
    Tendsto (fun n => ∫ z, u n z * φ z) atTop (𝓝 (∫ z, f z * φ z)) := by
  obtain ⟨m, hm, bm⟩ := x.bd
  apply tendsto_integral_of_dominated_convergence (fun z => |m z * φ z|)
  · exact fun n => ((x.ct n).mul hc).aestronglyMeasurable
  · exact (integ hm hc hs).abs
  · intro n
    apply ae_of_all
    intro z
    by_cases h : z ∈ H
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((bm n z h).trans (le_abs_self _)) (abs_nonneg _)
    · simp [hz z h]
  · apply ae_of_all
    intro z
    by_cases h : z ∈ H
    · exact (x.lim z h).mul tendsto_const_nhds
    · simp [hz z h]

lemma Good.pass (x : Good u f) : Pass u f := by
  refine ⟨x.lim, x.cv, fun φ ht i => x.testing _ (dc ht.1 i) (ds ht.2.1 i) ?_⟩
  intro z hz
  have hn : z ∉ tsupport φ := fun h => hz (ht.2.2 z h).le
  simp [D, fderiv_of_notMem_tsupport ℝ hn]


lemma gradLim (x : Good u f) (y : Good w g) (h : ∀ n, Grad i (u n) (w n)) :
    Grad i f g := by
  intro φ ht
  have t := y.testing φ ht.1.continuous ht.2.1 (fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (ht.2.2 z h).le))
  exact tendsto_nhds_unique (x.pass.2.2 φ ht i)
    (t.neg.congr' (Eventually.of_forall fun n => (h n φ ht).symm))

lemma balLim {v : Modes} (x : Good u a) (y : Good w b) (z : Good v c)
    (h : ∀ n, Balance (u n) (w n) (v n)) : Balance a b c := by
  intro φ ht
  exact tendsto_nhds_unique (((x.pass.2.2 φ ht 0).add (y.pass.2.2 φ ht 1)).add
    (z.pass.2.2 φ ht 2)) (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (h n φ ht).symm))

lemma series (m : Modes) (q : Seq) (hq : Summable q)
    (hc : ∀ j, C (m j)) (hb : ∀ j, ∀ z ∈ H, |m j z| ≤ q j) :
    Good (fun n => part n m) (full m) := by
  have t := tendstoUniformlyOn_tsum_nat (f := m) hq (s := H)
    (fun j z h => by rw [Real.norm_eq_abs]; exact hb j z h)
  have e : (fun n => part n m) = fun n z => ∑ j ∈ Finset.range n, m j z := by
    funext n z
    simp [part]
  have ct := fun n => (cp n m hc).continuous
  rw [e]
  have ct : ∀ n, Continuous (fun z => ∑ j ∈ Finset.range n, m j z) := by
    intro n
    rw [← show part n m = fun z => ∑ j ∈ Finset.range n, m j z from congrFun e n]
    exact ct n
  refine ⟨ct, fun _ hz => t.tendsto_at hz, t.continuousOn
    (Frequently.of_forall fun n => (ct n).continuousOn), fun _ => ∑' j, q j, continuous_const, ?_⟩
  intro n z hz
  rw [← Real.norm_eq_abs]
  exact (norm_sum_le_of_le _ (fun j _ => by rw [Real.norm_eq_abs]; exact hb j z hz)).trans
    (hq.sum_le_tsum _ (fun j _ => (abs_nonneg _).trans (hb j z hz)))


lemma small (x y : ℝ) (hy : |y| ≤ 1) : |x*y| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hy

lemma divSmall (x y : ℝ) (hy : 1 ≤ y) : |x/y| ≤ |x| := by
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hy)]
  exact div_le_self (abs_nonneg _) hy

lemma heatSmall (j : ℕ) (z : Space) (hz : z ∈ H) :
    |A j * Real.exp (-(k j)^2 * z 0)| ≤ |A j| := by
  apply small
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hz

def Converges (F : ℕ → Flow) (L : Flow) :=
  Good (fun n => (F n).v) L.v ∧ Good (fun n => (F n).u) L.u ∧
  Good (fun n => (F n).p) L.p ∧ Good (fun n => (F n).c) L.c ∧ Good (fun n => (F n).g) L.g

lemma convergence (ha : Summable (fun j => |A j| * k j))
    (hb : Summable (fun j => |B j|)) (hw : ∀ j, 1 ≤ W j) :
    Converges (fun n => spectral (part n) A B W) (spectral full A B W) := by
  have s := series (shear B W) _ hb (by unfold C shear; fun_prop)
    (fun j z _ => small _ _ (Real.abs_cos_le_one _))
  have l := series (prim B W) _ hb (by unfold C prim; fun_prop)
    (fun j z _ => (small _ _ (Real.abs_sin_le_one _)).trans (divSmall _ _ (hw j)))

  have r : Good (fun n => part n (twice B W)) (full (twice B W)) := by
    apply series _ _ (hb.mul_right 2) (by unfold C twice; fun_prop)
    intro j z _
    rw [twice, abs_mul]
    apply mul_le_mul (divSmall _ _ (one_le_pow₀ (hw j))) _ (abs_nonneg _) (abs_nonneg _)
    exact (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one (W j * z 0)])
  have hk (j : ℕ) : 1 ≤ k j := by unfold k; simp
  have h : Good (fun n => part n (heat A)) (full (heat A)) := by
    apply series _ _ ha (by unfold C heat; fun_prop)
    intro j z hz
    exact ((small _ _ (Real.abs_sin_le_one _)).trans (heatSmall A j z hz)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (hk j))
  have d : Good (fun n => part n (OMA.S_mo_314849.slope A)) (full (OMA.S_mo_314849.slope A)) := by
    apply series _ _ ha (by unfold C OMA.S_mo_314849.slope; fun_prop)
    intro j z hz
    have hj := zero_le_one.trans (hk j)
    rw [OMA.S_mo_314849.slope, abs_mul, abs_of_nonneg hj]
    exact mul_le_mul_of_nonneg_right
      ((small _ _ (Real.abs_cos_le_one _)).trans (heatSmall A j z hz)) hj
  have t := fixed (f := fun z => z 0) (continuous_apply _)
  have x := fixed (f := fun z => z 1) (continuous_apply _)
  have y := fixed (f := fun z => z 2) (continuous_apply _)
  have two := fixed (f := fun _ => 2) continuous_const
  have cc := (fixed (f := fun _ => 1) continuous_const).add s
  have uu := (((((x.add (fixed (f := fun z => (z 2 - z 0)^2) (by fun_prop))).sub
    ((t.add l).mul y)).add (two.mul t)).add r).add h)
  exact ⟨t.add (cc.mul y), uu, uu.sub (cc.mul x), cc, (two.mul (y.sub t)).sub (t.add l) |>.add d⟩


lemma weakLim {F : ℕ → Flow} {L : Flow} (hc : Converges F L) (hw : ∀ n, Weak (F n)) :
    Weak L := by
  obtain ⟨v,u,p,c,g⟩ := hc
  have zero := fixed (f := 0) continuous_const
  have one := fixed (f := 1) continuous_const
  exact ⟨gradLim v zero (fun n => (hw n).1),
    gradLim v c (fun n => (hw n).2.1),
    gradLim u one (fun n => (hw n).2.2.1),
    gradLim u g (fun n => (hw n).2.2.2.1),
    balLim zero v one (fun n => (hw n).2.2.2.2.1),
    balLim zero ((v.mul v).add (p.sub u)) (v.sub c) (fun n => (hw n).2.2.2.2.2.1),
    balLim zero v (one.add (p.sub u)) (fun n => (hw n).2.2.2.2.2.2.1),
    balLim u ((v.mul u).sub one) (u.sub g) (fun n => (hw n).2.2.2.2.2.2.2)⟩


lemma pressure (L : Flow) (hw : Weak L) (hp : ContinuousOn L.p H) (hu : ContinuousOn L.u H) :
    ∃ P : Field → Field, P L.u = L.p ∧
      (∀ U : Field, ContinuousOn U H →
        ContinuousOn (P U) H ∧ Momentum L.v L.c (P U) U) ∧
      ∀ U V : Field, P U - P V = U - V := by
  refine ⟨fun U => L.p - L.u + U, sub_add_cancel _ _, ?_, ?_⟩
  · intro U hU
    refine ⟨(hp.sub hu).add hU, ?_⟩
    unfold Momentum
    rw [add_sub_cancel_right]
    exact ⟨hw.1, hw.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩
  · intro U V
    funext z
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

end
end OMA.Aux_mo_314849

open OMA.S_mo_314849 OMA.Aux_mo_314849

theorem OMA.solution : type_of% @OMA.S_mo_314849.main := by
  intro A B W ha hb hw
  have hc := convergence A B W ha hb hw
  have hL := weakLim hc (fun n => (finiteFlow n A B W hw).2)
  obtain ⟨v,u,p,c,g⟩ := hc
  refine ⟨fun n => spectral (part n) A B W, spectral full A B W, ?_, rfl, ?_,
    v.pass, u.pass, p.pass, c.pass, g.pass, (v.mul v).pass, (v.mul u).pass,
    hL, ?_, pressure _ hL p.cv u.cv⟩
  · intro n
    obtain ⟨tv,tp,tu⟩ := trials n A B W
    obtain ⟨fg,fw⟩ := finiteFlow n A B W hw
    refine ⟨rfl, tv, tp, tu, fg, fw, ?_⟩
    intro z hz
    simp [spectral, assemble, part, prim, twice, heat, hz]
  · intro z hz
    simp [spectral, assemble, full, prim, twice, heat, hz]
  · intro v c p U
    simp [Momentum]


