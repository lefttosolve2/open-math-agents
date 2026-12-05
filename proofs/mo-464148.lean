import OMAStatements.S_mo_464148

/-!
Proof of `OMA.S_mo_464148.main`: the heart curve `(x² + y² − 1)³ = x² y³` is the catacaustic of a
plane curve for a point light source, both for reflected rays and for whole reflected lines.

Construction. `Γ φ = (ts³ sin³ φ, (ts² sin² φ + cos φ · ts · rq φ) / 2)` is a global smooth
parametrisation of the heart, `Γ' = sin • Bf` with `Bf` nowhere zero. With the unit field
`T = Bf / |Bf|`, signed length `σ` and a constant `c` larger than `σ + |Γ − L|` on a compact
interval, the mirror is the classical string construction
`C = Q + s • T`, `Q = Γ − (σ − c) • T`, `s = −|Q − L|² / (2 T·(Q − L))`.
At every parameter where the direction of `T` is not stationary, the reflected ray is the tangent
line of the heart at `Γ φ`, the unique characteristic point is `Γ φ`, and it lies at the positive
distance `c + s − σ` along the ray; `C' = 0` exactly at the finitely many stationary parameters.
-/

section PartBase

/-! Ported from the HeartCaustic development (generic string construction and heart chart facts). -/

namespace HeartRival


/-- Euclidean dot product on `ℝ × ℝ`. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Planar cross product (signed area) on `ℝ × ℝ`. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Direction of the ray leaving a mirror with tangent `T` when light arrives along `d`:
the reflection of `d` in the line spanned by `T`. -/
noncomputable def refl (d T : ℝ × ℝ) : ℝ × ℝ := (2 * dot d T / dot T T) • T - d

/-- The heart curve `(x² + y² − 1)³ = x² y³`. -/
def heart : Set (ℝ × ℝ) := {p | (p.1 ^ 2 + p.2 ^ 2 - 1) ^ 3 = p.1 ^ 2 * p.2 ^ 3}

/-- Direction of the reflected ray at parameter `s` of the arc `C`, light source `L`. -/
noncomputable def rayDir (C : ℝ → ℝ × ℝ) (L : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  refl (C s - L) (deriv C s)




open Filter Topology

/-- Rotation by +90°. -/
def J (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

section GenDefs

variable (γ T : ℝ → ℝ × ℝ) (σ κ lam : ℝ → ℝ) (L : ℝ × ℝ) (c : ℝ)

/-- Orthotomic (involute of the caustic). -/
def Qf (s : ℝ) : ℝ × ℝ := γ s - (σ s - c) • T s

/-- `h = T · (Q − L)`. -/
def hf (s : ℝ) : ℝ := dot (T s) (Qf γ T σ c s - L)

/-- `sc = −|Q − L|² / (2h)`. -/
noncomputable def scf (s : ℝ) : ℝ :=
  -(dot (Qf γ T σ c s - L) (Qf γ T σ c s - L)) / (2 * hf γ T σ L c s)

/-- The mirror curve. -/
noncomputable def Cf (s : ℝ) : ℝ × ℝ := Qf γ T σ c s + scf γ T σ L c s • T s

/-- Hypotheses on an open parameter set `U`. -/
structure Good (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  unit : ∀ s ∈ U, dot (T s) (T s) = 1
  dγ : ∀ s ∈ U, HasDerivAt γ (lam s • T s) s
  dσ : ∀ s ∈ U, HasDerivAt σ (lam s) s
  dT : ∀ s ∈ U, HasDerivAt T (κ s • J (T s)) s
  κcont : ContinuousOn κ U
  bound : ∀ s ∈ U, 0 < c - σ s ∧ dot (γ s - L) (γ s - L) < (c - σ s) ^ 2
  cdγ : ContDiffOn ℝ 2 γ U
  cdT : ContDiffOn ℝ 2 T U
  cdσ : ContDiffOn ℝ 2 σ U

end GenDefs

section GenAlg


open Filter Topology

variable (γ T : ℝ → ℝ × ℝ) (σ κ lam : ℝ → ℝ) (L : ℝ × ℝ) (c : ℝ)

variable {γ T σ κ lam L c} {U : Set ℝ}

lemma hf_eq_aux (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    hf γ T σ L c s = (c - σ s) + dot (T s) (γ s - L) := by
  have hu := hG.unit s hs
  unfold dot at hu
  unfold hf Qf dot
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (c - σ s) * hu

lemma W_eq_aux (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    dot (Qf γ T σ c s - L) (Qf γ T σ c s - L) =
      dot (γ s - L) (γ s - L) + 2 * (c - σ s) * dot (T s) (γ s - L) + (c - σ s) ^ 2 := by
  have hu := hG.unit s hs
  unfold dot at hu
  unfold Qf dot
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (c - σ s) ^ 2 * hu

lemma cs_aux (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) (v : ℝ × ℝ) :
    (dot (T s) v) ^ 2 ≤ dot v v := by
  have hu := hG.unit s hs
  unfold dot at hu ⊢
  nlinarith [sq_nonneg ((T s).1 * v.2 - (T s).2 * v.1), sq_nonneg (v.1), sq_nonneg v.2]

lemma hf_pos (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    0 < hf γ T σ L c s := by
  rw [hf_eq_aux hG hs]
  obtain ⟨hA, hlt⟩ := hG.bound s hs
  have hcs := cs_aux hG hs (γ s - L)
  by_contra hcon
  push Not at hcon
  generalize dot (T s) (γ s - L) = b at *
  generalize dot (γ s - L) (γ s - L) = e at *
  nlinarith

lemma W_pos_aux (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    0 < dot (Qf γ T σ c s - L) (Qf γ T σ c s - L) := by
  have h := hf_pos hG hs
  have hcs := cs_aux hG hs (Qf γ T σ c s - L)
  have : hf γ T σ L c s = dot (T s) (Qf γ T σ c s - L) := rfl
  rw [← this] at hcs
  nlinarith

lemma scf_neg (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    scf γ T σ L c s < 0 := by
  have h := hf_pos hG hs
  have hW := W_pos_aux hG hs
  unfold scf
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

lemma front_pos (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    0 < c + scf γ T σ L c s - σ s := by
  have h := hf_pos hG hs
  have hW := W_eq_aux hG hs
  have hh := hf_eq_aux hG hs
  obtain ⟨hA, hlt⟩ := hG.bound s hs
  have : scf γ T σ L c s = -(dot (Qf γ T σ c s - L) (Qf γ T σ c s - L)) / (2 * hf γ T σ L c s) := rfl
  rw [this, hW]
  rw [hh] at h ⊢
  generalize dot (T s) (γ s - L) = b at *
  generalize dot (γ s - L) (γ s - L) = e at *
  have h2 : 0 < 2 * (c - σ s + b) := by linarith
  have : 0 < c - σ s - (e + 2 * (c - σ s) * b + (c - σ s) ^ 2) / (2 * (c - σ s + b)) := by
    rw [sub_pos, div_lt_iff₀ h2]
    nlinarith
  have e2 : c + -(e + 2 * (c - σ s) * b + (c - σ s) ^ 2) / (2 * (c - σ s + b)) - σ s
      = c - σ s - (e + 2 * (c - σ s) * b + (c - σ s) ^ 2) / (2 * (c - σ s + b)) := by ring
  rw [e2]; exact this

lemma gamma_sub_C (s : ℝ) :
    γ s - Cf γ T σ L c s = -(c + scf γ T σ L c s - σ s) • T s := by
  unfold Cf Qf
  ext <;> simp <;> ring

lemma dist_eq (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    dot (Cf γ T σ L c s - L) (Cf γ T σ L c s - L) =
      dot (Cf γ T σ L c s - Qf γ T σ c s) (Cf γ T σ L c s - Qf γ T σ c s) := by
  have h := hf_pos hG hs
  have hsc : scf γ T σ L c s * (2 * hf γ T σ L c s) =
      -(dot (Qf γ T σ c s - L) (Qf γ T σ c s - L)) := by
    unfold scf; field_simp
  have hh : hf γ T σ L c s = dot (T s) (Qf γ T σ c s - L) := rfl
  rw [hh] at hsc
  unfold Cf
  generalize scf γ T σ L c s = sc at *
  generalize Qf γ T σ c s = q at *
  unfold dot at hsc ⊢
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, add_sub_cancel_left] at hsc ⊢
  linear_combination hsc

lemma C_ne_L (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    Cf γ T σ L c s ≠ L := by
  intro hC
  have hd := dist_eq hG hs
  have hu := hG.unit s hs
  have hneg := scf_neg hG hs
  have : Cf γ T σ L c s - Qf γ T σ c s = scf γ T σ L c s • T s := by
    unfold Cf; abel
  rw [this] at hd
  rw [hC, sub_self] at hd
  unfold dot at hd hu
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd
  have : scf γ T σ L c s ^ 2 = 0 := by linear_combination -hd - (scf γ T σ L c s ^ 2) * hu
  have := pow_eq_zero_iff (two_ne_zero) |>.mp this
  linarith

end GenAlg

section GenDeriv


open Filter Topology

variable {γ T : ℝ → ℝ × ℝ} {σ κ lam : ℝ → ℝ} {L : ℝ × ℝ} {c : ℝ} {U : Set ℝ}

lemma hd_fst {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun t => (u t).1) u'.1 s :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := u s)).comp_hasDerivAt s hu

lemma hd_snd {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun t => (u t).2) u'.2 s :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := u s)).comp_hasDerivAt s hu

lemma hasDerivAt_dot' {u v : ℝ → ℝ × ℝ} {u' v' : ℝ × ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => dot (u t) (v t)) (dot u' (v s) + dot (u s) v') s := by
  unfold dot
  have := ((hd_fst hu).mul (hd_fst hv)).add ((hd_snd hu).mul (hd_snd hv))
  refine HasDerivAt.congr_deriv this ?_
  ring

lemma dot_comb (t w : ℝ × ℝ) (a b : ℝ) :
    dot (a • J t + b • t) w = a * dot (J t) w + b * dot t w := by
  simp only [dot, J, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma hasDerivAt_Q (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    HasDerivAt (Qf γ T σ c) (-((σ s - c) * κ s) • J (T s)) s := by
  have h1 := hG.dγ s hs
  have h2 := ((hG.dσ s hs).sub_const c).smul (hG.dT s hs)
  have := h1.sub h2
  refine HasDerivAt.congr_deriv this ?_
  module

lemma exists_V (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    ∃ V : ℝ × ℝ, HasDerivAt (Cf γ T σ L c) (κ s • V) s ∧
      dot V (J (T s)) = c + scf γ T σ L c s - σ s ∧
      dot V (Qf γ T σ c s - L) = 0 := by
  have hQ := hasDerivAt_Q hG hs
  have hT := hG.dT s hs
  have hh : 0 < dot (T s) (Qf γ T σ c s - L) := hf_pos hG hs
  have hu := hG.unit s hs
  have hw : HasDerivAt (fun t => Qf γ T σ c t - L) (-((σ s - c) * κ s) • J (T s)) s :=
    hQ.sub_const L
  have hN := hasDerivAt_dot' hw hw
  have hH := hasDerivAt_dot' hT hw
  have hne : (2:ℝ) * dot (T s) (Qf γ T σ c s - L) ≠ 0 := by positivity
  have hsc := (hN.neg).div (hH.const_mul 2) hne
  have hsc' : HasDerivAt (scf γ T σ L c) _ s := hsc
  have hC := hQ.add (hsc'.smul hT)
  set w := Qf γ T σ c s - L with hwdef
  set t := T s with htdef
  set m := σ s - c with hm
  set k := κ s with hk
  have hdJ : dot (J t) (J t) = 1 := by
    simp only [dot, J] at hu ⊢; linarith
  have htJ : dot t (J t) = 0 := by simp only [dot, J]; ring
  have hJt : dot (J t) t = 0 := by simp only [dot, J]; ring
  set h := dot t w with hhdef
  set N := dot w w with hNdef
  set D := dot (J t) w with hDdef
  refine ⟨(c + scf γ T σ L c s - σ s) • J t + (D * (2 * m * h + N) / (2 * h ^ 2)) • t,
    ?_, ?_, ?_⟩
  · refine HasDerivAt.congr_deriv hC ?_
    have e1 : dot (-(m * k) • J t) w = -(m * k) * D := by
      simp only [dot, J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hDdef]; ring
    have e2 : dot w (-(m * k) • J t) = -(m * k) * D := by
      simp only [dot, J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hDdef]; ring
    have e3 : dot (k • J t) w = k * D := by
      simp only [dot, J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hDdef]; ring
    have e4 : dot t (-(m * k) • J t) = 0 := by
      simp only [dot, J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hh0 : h ≠ 0 := hh.ne'
    have key : ∀ X : ℝ, X = k * (D * (2 * m * h + N) / (2 * h ^ 2)) →
        -(m * k) • J t + (scf γ T σ L c s • k • J t + X • t) =
          k • ((c + scf γ T σ L c s - σ s) • J t + (D * (2 * m * h + N) / (2 * h ^ 2)) • t) := by
      intro X hX
      rw [hX, hm]
      module
    refine key _ ?_
    simp only [e1, e2, e3, e4, Pi.neg_apply]
    field_simp
    ring
  · rw [dot_comb, hdJ, htJ]
    ring
  · rw [dot_comb]
    have hsc_def : scf γ T σ L c s = -N / (2 * h) := rfl
    have hh0 : h ≠ 0 := hh.ne'
    rw [hsc_def, hm]
    field_simp
    ring

lemma hasDerivAt_C (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    ∃ V : ℝ × ℝ, HasDerivAt (Cf γ T σ L c) (κ s • V) s ∧
      dot V (J (T s)) = c + scf γ T σ L c s - σ s := by
  obtain ⟨V, h1, h2, -⟩ := exists_V hG hs
  exact ⟨V, h1, h2⟩

lemma deriv_C_perp (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) :
    dot (deriv (Cf γ T σ L c) s) (Qf γ T σ c s - L) = 0 := by
  obtain ⟨V, h1, -, h3⟩ := exists_V hG hs
  rw [h1.deriv]
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have : V.1 * (Qf γ T σ c s - L).1 + V.2 * (Qf γ T σ c s - L).2 = 0 := h3
  calc _ = κ s * (V.1 * (Qf γ T σ c s - L).1 + V.2 * (Qf γ T σ c s - L).2) := by ring
    _ = 0 := by rw [this]; ring

lemma cd_dot {f g : ℝ → ℝ × ℝ} {V : Set ℝ} (hf : ContDiffOn ℝ 2 f V) (hg : ContDiffOn ℝ 2 g V) :
    ContDiffOn ℝ 2 (fun t => dot (f t) (g t)) V := by
  unfold dot
  have h1 : ContDiffOn ℝ 2 (fun t => (f t).1) V := contDiff_fst.comp_contDiffOn hf
  have h2 : ContDiffOn ℝ 2 (fun t => (f t).2) V := contDiff_snd.comp_contDiffOn hf
  have h3 : ContDiffOn ℝ 2 (fun t => (g t).1) V := contDiff_fst.comp_contDiffOn hg
  have h4 : ContDiffOn ℝ 2 (fun t => (g t).2) V := contDiff_snd.comp_contDiffOn hg
  exact (h1.mul h3).add (h2.mul h4)

theorem contDiffOn_C (hG : Good γ T σ κ lam L c U) : ContDiffOn ℝ 2 (Cf γ T σ L c) U := by
  have hQ : ContDiffOn ℝ 2 (Qf γ T σ c) U := by
    show ContDiffOn ℝ 2 (fun t => γ t - (σ t - c) • T t) U
    exact hG.cdγ.sub ((hG.cdσ.sub contDiffOn_const).smul hG.cdT)
  have hQL : ContDiffOn ℝ 2 (fun t => Qf γ T σ c t - L) U := hQ.sub contDiffOn_const
  have hh : ContDiffOn ℝ 2 (hf γ T σ L c) U := cd_dot hG.cdT hQL
  have hsc : ContDiffOn ℝ 2 (scf γ T σ L c) U := by
    show ContDiffOn ℝ 2 (fun t => -(dot (Qf γ T σ c t - L) (Qf γ T σ c t - L)) /
      (2 * hf γ T σ L c t)) U
    exact (cd_dot hQL hQL).neg.div (contDiffOn_const.mul hh)
      (fun t ht => by have := hf_pos hG ht; positivity)
  show ContDiffOn ℝ 2 (fun t => Qf γ T σ c t + scf γ T σ L c t • T t) U
  exact hQ.add (hsc.smul hG.cdT)
end GenDeriv

section GenChar


open Filter Topology

variable (γ T : ℝ → ℝ × ℝ) (σ κ lam : ℝ → ℝ) (L : ℝ × ℝ) (c : ℝ)
variable {γ T σ κ lam L c} {U : Set ℝ}

lemma real_refl_aux (a b p q x y : ℝ) (h1 : a * p + b * q = 0) (hV : a ^ 2 + b ^ 2 ≠ 0)
    (hw : p ^ 2 + q ^ 2 ≠ 0) (h : 2 * (x * p + y * q) = p * p + q * q) :
    2 * (x * a + y * b) / (a * a + b * b) * a = 2 * x - p ∧
    2 * (x * a + y * b) / (a * a + b * b) * b = 2 * y - q := by
  have hV' : a * a + b * b ≠ 0 := by rwa [← sq, ← sq]
  have h' : p * (2 * x - p) + q * (2 * y - q) = 0 := by linear_combination h
  have hp : p * (a * (2 * y - q) - b * (2 * x - p)) = 0 := by
    linear_combination (2 * y - q) * h1 - b * h'
  have hq : q * (a * (2 * y - q) - b * (2 * x - p)) = 0 := by
    linear_combination a * h' - (2 * x - p) * h1
  have hX : a * (2 * y - q) - b * (2 * x - p) = 0 := by
    have : (p ^ 2 + q ^ 2) * (a * (2 * y - q) - b * (2 * x - p)) = 0 := by
      linear_combination p * hp + q * hq
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hw
    · exact h0
  set k := 2 * (x * a + y * b) / (a * a + b * b) with hk
  have hk' : k * (a * a + b * b) = 2 * (x * a + y * b) := by
    rw [hk]; field_simp
  constructor
  · apply mul_right_cancel₀ hV'
    linear_combination a * hk' + b * hX + a * h1
  · apply mul_right_cancel₀ hV'
    linear_combination b * hk' - a * hX + b * h1

lemma refl_eq_aux (d V w : ℝ × ℝ) (hVw : dot V w = 0) (hV : V ≠ 0) (hw : w ≠ 0)
    (h : 2 * dot d w = dot w w) : refl d V = d - w := by
  obtain ⟨a, b⟩ := V
  obtain ⟨p, q⟩ := w
  obtain ⟨x, y⟩ := d
  simp only [dot] at hVw h
  have hV1 : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    apply hV
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb]
  have hw1 : p ^ 2 + q ^ 2 ≠ 0 := by
    intro h0
    apply hw
    have ha : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hb : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    simp [ha, hb]
  obtain ⟨e1, e2⟩ := real_refl_aux a b p q x y hVw hV1 hw1 h
  simp only [refl, dot, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul]
  ext
  · simp only; linarith
  · simp only; linarith

lemma refl_smul_aux (d V : ℝ × ℝ) {k : ℝ} (hk : k ≠ 0) : refl d (k • V) = refl d V := by
  obtain ⟨a, b⟩ := V
  obtain ⟨x, y⟩ := d
  simp only [refl, dot, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul]
  by_cases h0 : a * a + b * b = 0
  · have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    subst ha hb; simp
  · have h1 : k * a * (k * a) + k * b * (k * b) ≠ 0 := by
      have : k * a * (k * a) + k * b * (k * b) = k ^ 2 * (a * a + b * b) := by ring
      rw [this]; exact mul_ne_zero (pow_ne_zero 2 hk) h0
    ext
    · simp only; field_simp
    · simp only; field_simp

lemma cross_c3 (T V : ℝ × ℝ) (s k ρ : ℝ) :
    cross (s • T) (k • V + ρ • J T) = s * (k * dot V (J T) + ρ * dot T T) := by
  simp only [cross, dot, J, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

lemma cross_c4 (T : ℝ × ℝ) (x y : ℝ) : cross (x • T) (y • T) = 0 := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma cross_c6 (T V : ℝ × ℝ) (s k : ℝ) :
    cross (k • V) (s • T) = -(k * s * dot V (J T)) := by
  simp only [cross, dot, J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma rayDir_eventuallyEq (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) (hκ : κ s ≠ 0) :
    rayDir (Cf γ T σ L c) L =ᶠ[𝓝 s] fun u => Cf γ T σ L c u - Qf γ T σ c u := by
  have hopen : U ∈ 𝓝 s := hG.isOpen.mem_nhds hs
  have hκc : ContinuousAt κ s := hG.κcont.continuousAt hopen
  have hne : ∀ᶠ u in 𝓝 s, κ u ≠ 0 := hκc.eventually_ne hκ
  filter_upwards [hopen, hne] with u hu hku
  obtain ⟨V, hV, hVd⟩ := hasDerivAt_C hG hu
  have hd : deriv (Cf γ T σ L c) u = κ u • V := hV.deriv
  have hVne : V ≠ 0 := by
    intro h0
    have := front_pos hG hu
    rw [h0] at hVd
    simp [dot] at hVd
    linarith
  have hperp := deriv_C_perp hG hu
  rw [hd] at hperp
  have hVw : dot V (Qf γ T σ c u - L) = 0 := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hperp ⊢
    have : κ u * (V.1 * (Qf γ T σ c u - L).1 + V.2 * (Qf γ T σ c u - L).2) = 0 := by
      linear_combination hperp
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hku
    · exact h0
  have hwne : Qf γ T σ c u - L ≠ 0 := by
    intro h0
    have := hf_pos hG hu
    simp only [hf, h0, dot] at this
    simp at this
  have hdist := dist_eq hG hu
  have hh : 2 * dot (Cf γ T σ L c u - L) (Qf γ T σ c u - L) = dot (Qf γ T σ c u - L) (Qf γ T σ c u - L) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hdist ⊢
    nlinarith [hdist]
  unfold rayDir
  rw [hd, refl_smul_aux _ _ hku, refl_eq_aux _ _ _ hVw hVne hwne hh]
  abel

end GenChar


noncomputable def nrm (v : ℝ × ℝ) : ℝ := Real.sqrt (dot v v)

lemma dot_self_nonneg' (v : ℝ × ℝ) : 0 ≤ dot v v := by
  unfold dot; nlinarith [sq_nonneg v.1, sq_nonneg v.2]


lemma dot_self_pos' {v : ℝ × ℝ} (h : v ≠ 0) : 0 < dot v v := by
  unfold dot
  rcases v with ⟨x, y⟩
  by_contra hh
  apply h
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  simp [hx, hy]


lemma nrm_sq' (v : ℝ × ℝ) : nrm v ^ 2 = dot v v :=
  Real.sq_sqrt (dot_self_nonneg' v)


lemma nrm_pos' {v : ℝ × ℝ} (h : v ≠ 0) : 0 < nrm v :=
  Real.sqrt_pos.mpr (dot_self_pos' h)




open Set

def Δ (t : ℝ) : ℝ := 4 + t ^ 4 - 4 * t ^ 6

noncomputable def g (ε t : ℝ) : ℝ × ℝ := (t ^ 3, (t ^ 2 + ε * Real.sqrt (Δ t)) / 2)


section HeartA


open Set

lemma g_mem_heart {ε t : ℝ} (hε : ε = 1 ∨ ε = -1) (hΔ : 0 ≤ Δ t) : g ε t ∈ heart := by
  have hs : Real.sqrt (Δ t) ^ 2 = Δ t := Real.sq_sqrt hΔ
  have key : (t ^ 3) ^ 2 + ((t ^ 2 + ε * Real.sqrt (Δ t)) / 2) ^ 2 - 1
      = t ^ 2 * ((t ^ 2 + ε * Real.sqrt (Δ t)) / 2) := by
    unfold Δ at hs ⊢
    rcases hε with rfl | rfl
    · linear_combination (1 / 4) * hs
    · linear_combination (1 / 4) * hs
  show ((t ^ 3) ^ 2 + ((t ^ 2 + ε * Real.sqrt (Δ t)) / 2) ^ 2 - 1) ^ 3
      = (t ^ 3) ^ 2 * ((t ^ 2 + ε * Real.sqrt (Δ t)) / 2) ^ 3
  rw [key]; ring

lemma heart_subset_charts {p : ℝ × ℝ} (hp : p ∈ heart) :
    ∃ ε t, (ε = 1 ∨ ε = -1) ∧ 0 ≤ Δ t ∧ p = g ε t := by
  obtain ⟨x, y⟩ := p
  have hp' : (x ^ 2 + y ^ 2 - 1) ^ 3 = x ^ 2 * y ^ 3 := hp
  have hcube : ∀ x : ℝ, ∃ t : ℝ, t ^ 3 = x := by
    intro x
    rcases le_total 0 x with hx | hx
    · refine ⟨x ^ ((1:ℝ) / 3), ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    · refine ⟨-((-x) ^ ((1:ℝ) / 3)), ?_⟩
      have h0 : (0:ℝ) ≤ -x := by linarith
      have : ((-x) ^ ((1:ℝ) / 3)) ^ 3 = -x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
      calc (-((-x) ^ ((1:ℝ) / 3))) ^ 3 = -(((-x) ^ ((1:ℝ) / 3)) ^ 3) := by ring
        _ = x := by rw [this]; ring
  obtain ⟨t, rfl⟩ := hcube x
  have hinj : (t ^ 3) ^ 2 + y ^ 2 - 1 = t ^ 2 * y := by
    have h3 : ((t ^ 3) ^ 2 + y ^ 2 - 1) ^ 3 = (t ^ 2 * y) ^ 3 := by rw [hp']; ring
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective h3
  have hD : Δ t = (2 * y - t ^ 2) ^ 2 := by
    unfold Δ; linear_combination (-4) * hinj
  have hD0 : 0 ≤ Δ t := by rw [hD]; positivity
  have hsq : Real.sqrt (Δ t) = |2 * y - t ^ 2| := by rw [hD]; exact Real.sqrt_sq_eq_abs _
  rcases le_total 0 (2 * y - t ^ 2) with h | h
  · refine ⟨1, t, Or.inl rfl, hD0, ?_⟩
    rw [g, hsq, abs_of_nonneg h]; ext <;> simp <;> ring
  · refine ⟨-1, t, Or.inr rfl, hD0, ?_⟩
    rw [g, hsq, abs_of_nonpos h]; ext <;> simp <;> ring

lemma exists_tstar : ∃ ts : ℝ, 1 < ts ∧ ts < 11 / 10 ∧ ∀ t, 0 < Δ t ↔ |t| < ts := by
  have hc : ContinuousOn Δ (Icc 1 (11 / 10)) := by
    unfold Δ; fun_prop
  have h1 : Δ 1 = 1 := by unfold Δ; norm_num
  have h2 : Δ (11 / 10) < 0 := by unfold Δ; norm_num
  obtain ⟨s, ⟨hs1, hs2⟩, h0⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 11 / 10) hc
    (show (0:ℝ) ∈ Icc (Δ (11 / 10)) (Δ 1) from ⟨h2.le, by rw [h1]; norm_num⟩)
  have hs1' : 1 < s := by
    rcases hs1.lt_or_eq with h | h
    · exact h
    · rw [← h] at h0; rw [h1] at h0; norm_num at h0
  have hs2' : s < 11 / 10 := by
    rcases hs2.lt_or_eq with h | h
    · exact h
    · rw [h] at h0; linarith
  refine ⟨s, hs1', hs2', fun t => ?_⟩
  unfold Δ at h0
  have key : Δ t = (t ^ 2 - s ^ 2) * ((t ^ 2 + s ^ 2) - 4 * (t ^ 4 + t ^ 2 * s ^ 2 + s ^ 4)) := by
    unfold Δ; linear_combination h0
  have hB : (t ^ 2 + s ^ 2) - 4 * (t ^ 4 + t ^ 2 * s ^ 2 + s ^ 4) < 0 := by
    have : 1 < s ^ 2 := by nlinarith
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), mul_nonneg (sq_nonneg t) (sq_nonneg s)]
  have hiff : |t| < s ↔ t ^ 2 < s ^ 2 := by
    rw [sq_lt_sq, abs_of_pos (by linarith : (0:ℝ) < s)]
  rw [hiff, key]
  constructor
  · intro h
    by_contra hh
    push Not at hh
    nlinarith
  · intro h
    nlinarith

lemma contDiffOn_g {ε : ℝ} {U : Set ℝ} (hU : ∀ t ∈ U, 0 < Δ t) (hUo : IsOpen U) :
    ContDiffOn ℝ ⊤ (g ε) U := by
  have hΔ : ContDiff ℝ ⊤ Δ := by unfold Δ; fun_prop
  have hsq : ContDiffOn ℝ ⊤ (fun t => Real.sqrt (Δ t)) U :=
    hΔ.contDiffOn.sqrt (fun t ht => (hU t ht).ne')
  unfold g
  refine ContDiffOn.prodMk (by fun_prop) ?_
  exact ((contDiff_id.pow 2).contDiffOn.add (contDiffOn_const.mul hsq)).div_const 2

lemma deriv_g_ne_zero {ε t : ℝ} (ht : t ≠ 0) (hΔ : 0 < Δ t) : deriv (g ε) t ≠ 0 := by
  have hΔd : DifferentiableAt ℝ Δ t := by unfold Δ; fun_prop
  have hsd : DifferentiableAt ℝ (fun t => Real.sqrt (Δ t)) t := hΔd.sqrt hΔ.ne'
  have h2 : DifferentiableAt ℝ (fun t => (t ^ 2 + ε * Real.sqrt (Δ t)) / 2) t := by
    fun_prop
  have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have h := h1.prodMk h2.hasDerivAt
  have : deriv (g ε) t = (3 * t ^ 2, deriv (fun t => (t ^ 2 + ε * Real.sqrt (Δ t)) / 2) t) :=
    h.deriv
  rw [this]
  intro h0
  have := congrArg Prod.fst h0
  simp at this
  exact ht this
end HeartA

section HeartFlat


open Set Polynomial

lemma hf_hasDerivAt_Δ (t : ℝ) : HasDerivAt Δ (4 * t ^ 3 - 24 * t ^ 5) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have h2 : HasDerivAt (fun x : ℝ => x ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
  have h := (h1.const_add 4).sub (h2.const_mul 4)
  have h' : HasDerivAt Δ (4 * t ^ 3 - 4 * (6 * t ^ 5)) t := h
  exact h'.congr_deriv (by ring)

noncomputable def hfD1 (ε t : ℝ) : ℝ × ℝ :=
  (3 * t ^ 2, t + ε * (t ^ 3 * (1 - 6 * t ^ 2)) / Real.sqrt (Δ t))

noncomputable def hfD2 (ε t : ℝ) : ℝ × ℝ :=
  (6 * t, 1 + (ε * (3 * t ^ 2 - 30 * t ^ 4) * Real.sqrt (Δ t)
      - ε * (t ^ 3 * (1 - 6 * t ^ 2)) * ((4 * t ^ 3 - 24 * t ^ 5) / (2 * Real.sqrt (Δ t))))
      / Real.sqrt (Δ t) ^ 2)

lemma hf_hasDerivAt_sqrt {t : ℝ} (h : 0 < Δ t) :
    HasDerivAt (fun s => Real.sqrt (Δ s)) ((4 * t ^ 3 - 24 * t ^ 5) / (2 * Real.sqrt (Δ t))) t :=
  (hf_hasDerivAt_Δ t).sqrt h.ne'

lemma hf_hasDerivAt_g {ε t : ℝ} (h : 0 < Δ t) : HasDerivAt (g ε) (hfD1 ε t) t := by
  have hs := hf_hasDerivAt_sqrt h
  have h1 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have h2 : HasDerivAt (fun s : ℝ => (s ^ 2 + ε * Real.sqrt (Δ s)) / 2)
      ((2 * t + ε * ((4 * t ^ 3 - 24 * t ^ 5) / (2 * Real.sqrt (Δ t)))) / 2) t := by
    have := ((hasDerivAt_pow 2 t).add (hs.const_mul ε)).div_const 2
    simpa using this
  have := h1.prodMk h2
  have e : (2 * t + ε * ((4 * t ^ 3 - 24 * t ^ 5) / (2 * Real.sqrt (Δ t)))) / 2 =
      t + ε * (t ^ 3 * (1 - 6 * t ^ 2)) / Real.sqrt (Δ t) := by
    have : Real.sqrt (Δ t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    field_simp
    ring
  rw [e] at this
  exact this

lemma hf_hasDerivAt_D1 {ε t : ℝ} (h : 0 < Δ t) : HasDerivAt (hfD1 ε) (hfD2 ε t) t := by
  have hs := hf_hasDerivAt_sqrt h
  have hne : Real.sqrt (Δ t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h1 : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (6 * t) t := by
    have := (hasDerivAt_pow 2 t).const_mul 3
    refine HasDerivAt.congr_deriv this ?_
    push_cast; ring_nf
  have hn : HasDerivAt (fun s : ℝ => ε * (s ^ 3 * (1 - 6 * s ^ 2)))
      (ε * (3 * t ^ 2 - 30 * t ^ 4)) t := by
    have h3 := hasDerivAt_pow 3 t
    have h2 := ((hasDerivAt_pow 2 t).const_mul 6)
    have := (h3.mul (h2.const_sub 1)).const_mul ε
    refine HasDerivAt.congr_deriv this ?_
    push_cast; ring_nf
  have h2 : HasDerivAt (fun s : ℝ => s + ε * (s ^ 3 * (1 - 6 * s ^ 2)) / Real.sqrt (Δ s))
      (1 + (ε * (3 * t ^ 2 - 30 * t ^ 4) * Real.sqrt (Δ t)
      - ε * (t ^ 3 * (1 - 6 * t ^ 2)) * ((4 * t ^ 3 - 24 * t ^ 5) / (2 * Real.sqrt (Δ t))))
      / Real.sqrt (Δ t) ^ 2) t := by
    exact (hasDerivAt_id t).add (hn.div hs hne)
  exact h1.prodMk h2

lemma hf_deriv_g {ε t : ℝ} (h : 0 < Δ t) : deriv (g ε) t = hfD1 ε t :=
  (hf_hasDerivAt_g h).deriv

lemma hf_deriv_deriv_g {ε t : ℝ} (h : 0 < Δ t) : deriv (deriv (g ε)) t = hfD2 ε t := by
  have hopen : IsOpen {s : ℝ | 0 < Δ s} := by
    have : Continuous Δ := by unfold Δ; fun_prop
    exact isOpen_lt continuous_const this
  have hev : deriv (g ε) =ᶠ[nhds t] hfD1 ε := by
    filter_upwards [hopen.mem_nhds h] with s hs using hf_deriv_g hs
  rw [hev.deriv_eq]
  exact (hf_hasDerivAt_D1 h).deriv

lemma hf_cross {ε t : ℝ} (h : 0 < Δ t) :
    cross (deriv (g ε) t) (deriv (deriv (g ε)) t) * Real.sqrt (Δ t) ^ 3 =
      ε * (3 * t ^ 4 * (2 * t ^ 6 - t ^ 4 - 72 * t ^ 2 + 4))
        + Real.sqrt (Δ t) * (3 * t ^ 2 * (4 * t ^ 6 - t ^ 4 - 4)) := by
  rw [hf_deriv_g h, hf_deriv_deriv_g h]
  have hne : Real.sqrt (Δ t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hsq : Real.sqrt (Δ t) ^ 2 = Δ t := Real.sq_sqrt h.le
  unfold cross hfD1 hfD2
  simp only
  generalize Real.sqrt (Δ t) = R at *
  field_simp
  unfold Δ at hsq
  linear_combination (-6 * t ^ 2 * R + 6 * ε * t ^ 4 - 108 * ε * t ^ 6) * hsq

lemma finite_flat {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    {t : ℝ | t ≠ 0 ∧ 0 < Δ t ∧ cross (deriv (g ε) t) (deriv (deriv (g ε)) t) = 0}.Finite := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with h | h <;> simp [h]
  let p : ℝ[X] := 64 * X ^ 18 - 44 * X ^ 16 + 8 * X ^ 14 - 480 * X ^ 12 + 256 * X ^ 10
    + 5164 * X ^ 8 - 384 * X ^ 6 - 32 * X ^ 4 - 64
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp [p] at this
  refine (Polynomial.finite_setOfPred_isRoot hp0).subset ?_
  rintro t ⟨ht, hΔ, hc⟩
  have key := hf_cross (ε := ε) hΔ
  rw [hc, zero_mul] at key
  have hsq : Real.sqrt (Δ t) ^ 2 = Δ t := Real.sq_sqrt hΔ.le
  have h1 : (ε * (3 * t ^ 4 * (2 * t ^ 6 - t ^ 4 - 72 * t ^ 2 + 4))) ^ 2 =
      Δ t * (3 * t ^ 2 * (4 * t ^ 6 - t ^ 4 - 4)) ^ 2 := by
    have e : ε * (3 * t ^ 4 * (2 * t ^ 6 - t ^ 4 - 72 * t ^ 2 + 4)) =
        -(Real.sqrt (Δ t) * (3 * t ^ 2 * (4 * t ^ 6 - t ^ 4 - 4))) := by linarith
    rw [e, neg_sq, mul_pow, hsq]
  have h2 : 9 * t ^ 4 * (64 * t ^ 18 - 44 * t ^ 16 + 8 * t ^ 14 - 480 * t ^ 12 + 256 * t ^ 10
      + 5164 * t ^ 8 - 384 * t ^ 6 - 32 * t ^ 4 - 64) = 0 := by
    unfold Δ at h1
    linear_combination h1 - (3 * t ^ 4 * (2 * t ^ 6 - t ^ 4 - 72 * t ^ 2 + 4)) ^ 2 * hε2
  have h3 : 9 * t ^ 4 ≠ 0 := by positivity
  have h4 := (mul_eq_zero.1 h2).resolve_left h3
  simp only [mem_ofPred_eq, IsRoot, p]
  simpa using h4
end HeartFlat


end HeartRival

end PartBase

section PartDefs2

/-! Global parametrisation of the heart and the frame of a nonvanishing field. Definitions only. -/

namespace HeartRival

/-- The widest-point parameter of the chart `x = t³`: `Δ t > 0 ↔ |t| < ts`. -/
noncomputable def ts : ℝ := Classical.choose exists_tstar

lemma ts_spec : 1 < ts ∧ ts < 11 / 10 ∧ ∀ t, 0 < Δ t ↔ |t| < ts := Classical.choose_spec exists_tstar

/-- `SS = ts²`. -/
noncomputable def SS : ℝ := ts ^ 2

/-- Cofactor of `Δ`: `Δ t = (SS - t²) * qh (t²)`. -/
noncomputable def qh (s : ℝ) : ℝ := 4 * s ^ 2 + (4 * SS - 1) * s + (4 * SS - 1) * SS

/-- `√(qh (SS sin² φ))`, so that `√(Δ (ts sin φ)) = ts |cos φ| rq φ`. -/
noncomputable def rq (φ : ℝ) : ℝ := Real.sqrt (qh (SS * Real.sin φ ^ 2))

/-- Global smooth parametrisation of the heart: `Γ φ = g (sign (cos φ)) (ts sin φ)`. -/
noncomputable def Γ (φ : ℝ) : ℝ × ℝ :=
  (ts ^ 3 * Real.sin φ ^ 3, (SS * Real.sin φ ^ 2 + Real.cos φ * (ts * rq φ)) / 2)

/-- The field with `Γ' φ = sin φ • Bf φ`; it never vanishes. -/
noncomputable def Bf (φ : ℝ) : ℝ × ℝ :=
  (3 * ts ^ 3 * Real.sin φ * Real.cos φ,
   (2 * SS * Real.cos φ - ts * rq φ
      + ts * SS * Real.cos φ ^ 2 * (8 * SS * Real.sin φ ^ 2 + (4 * SS - 1)) / rq φ) / 2)

section Frame

variable (B : ℝ → ℝ × ℝ) (f : ℝ → ℝ)

/-- Unit field along `B`. -/
noncomputable def frT (φ : ℝ) : ℝ × ℝ := (1 / nrm (B φ)) • B φ

/-- Signed speed of a curve with velocity `f • B`. -/
noncomputable def frLam (φ : ℝ) : ℝ := f φ * nrm (B φ)

/-- Angular speed of the direction of `B`. -/
noncomputable def frκ (φ : ℝ) : ℝ := cross (B φ) (deriv B φ) / dot (B φ) (B φ)

/-- Signed length. -/
noncomputable def frσ (φ : ℝ) : ℝ := ∫ u in (0 : ℝ)..φ, frLam B f u

end Frame

end HeartRival

end PartDefs2

section PartGlobal

/-! Facts about the global parametrisation `Γ` of the heart. -/

open scoped ContDiff

namespace HeartRival

lemma ts_pos : 0 < ts := by linarith [ts_spec.1]

lemma Δ_ts : Δ ts = 0 := by
  obtain ⟨h1, -, h3⟩ := ts_spec
  have hle : Δ ts ≤ 0 := by
    by_contra h
    have h' := (h3 ts).1 (not_le.1 h)
    rw [abs_of_pos (by linarith)] at h'
    exact lt_irrefl _ h'
  have hge : 0 ≤ Δ ts := by
    have hc : Continuous Δ := by unfold Δ; fun_prop
    have ht : Filter.Tendsto Δ (nhdsWithin ts (Set.Iio ts)) (nhds (Δ ts)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < ts by linarith)] with t ht
    exact ((h3 t).2 (by rw [abs_of_pos ht.1]; exact ht.2)).le
  exact le_antisymm hle hge

lemma SS_gt_one : 1 < SS := by
  unfold SS; nlinarith [ts_spec.1]

lemma SS_cubic : 4 * SS ^ 3 - SS ^ 2 = 4 := by
  have h := Δ_ts
  unfold Δ at h
  unfold SS
  linear_combination -h

lemma Δ_factor (t : ℝ) : Δ t = (SS - t ^ 2) * qh (t ^ 2) := by
  unfold Δ qh
  linear_combination -SS_cubic

lemma qh_pos {s : ℝ} (hs : 0 ≤ s) : 0 < qh s := by
  have h := SS_gt_one
  unfold qh
  have h1 : 0 < (4 * SS - 1) * SS := mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ (4 * SS - 1) * s := mul_nonneg (by linarith) hs
  nlinarith [sq_nonneg s]

lemma qh_sin_pos (φ : ℝ) : 0 < qh (SS * Real.sin φ ^ 2) :=
  qh_pos (mul_nonneg (by linarith [SS_gt_one]) (sq_nonneg _))

lemma rq_pos (φ : ℝ) : 0 < rq φ := Real.sqrt_pos.2 (qh_sin_pos φ)

lemma rq_sq (φ : ℝ) : rq φ ^ 2 = qh (SS * Real.sin φ ^ 2) :=
  Real.sq_sqrt (qh_sin_pos φ).le

lemma Δ_ts_sin (φ : ℝ) : Δ (ts * Real.sin φ) = (ts * Real.cos φ * rq φ) ^ 2 := by
  have h1 : (ts * Real.sin φ) ^ 2 = SS * Real.sin φ ^ 2 := by unfold SS; ring
  rw [Δ_factor, h1, ← rq_sq]
  unfold SS
  linear_combination (-(ts ^ 2 * rq φ ^ 2)) * Real.sin_sq_add_cos_sq φ

lemma sqrt_Δ_ts_sin (φ : ℝ) :
    Real.sqrt (Δ (ts * Real.sin φ)) = ts * |Real.cos φ| * rq φ := by
  rw [Δ_ts_sin, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_pos ts_pos, abs_of_pos (rq_pos φ)]

lemma Γ_eq_g_one {φ : ℝ} (h : 0 ≤ Real.cos φ) : Γ φ = g 1 (ts * Real.sin φ) := by
  unfold Γ g
  rw [sqrt_Δ_ts_sin, abs_of_nonneg h]
  unfold SS
  simp only [Prod.mk.injEq]
  constructor <;> ring

lemma Γ_eq_g_neg_one {φ : ℝ} (h : Real.cos φ ≤ 0) : Γ φ = g (-1) (ts * Real.sin φ) := by
  unfold Γ g
  rw [sqrt_Δ_ts_sin, abs_of_nonpos h]
  unfold SS
  simp only [Prod.mk.injEq]
  constructor <;> ring

lemma Γ_mem_heart (φ : ℝ) : Γ φ ∈ heart := by
  have hΔ : 0 ≤ Δ (ts * Real.sin φ) := by rw [Δ_ts_sin]; positivity
  rcases le_total 0 (Real.cos φ) with h | h
  · rw [Γ_eq_g_one h]; exact g_mem_heart (Or.inl rfl) hΔ
  · rw [Γ_eq_g_neg_one h]; exact g_mem_heart (Or.inr rfl) hΔ

lemma heart_subset_Γ {p : ℝ × ℝ} (hp : p ∈ heart) :
    ∃ φ ∈ Set.Icc (-(Real.pi / 2)) (3 * Real.pi / 2), Γ φ = p := by
  obtain ⟨ε, t, hε, hΔ, rfl⟩ := heart_subset_charts hp
  have hts := ts_pos
  have hsq : t ^ 2 ≤ ts ^ 2 := by
    rw [Δ_factor] at hΔ
    by_contra h
    have h' : SS < t ^ 2 := not_le.1 h
    have hq := qh_pos (sq_nonneg t)
    nlinarith
  have habs : |t| ≤ ts := by
    have := sq_le_sq.1 hsq
    rwa [abs_of_pos hts] at this
  have h1 : -1 ≤ t / ts := by rw [le_div_iff₀ hts]; linarith [neg_abs_le t]
  have h2 : t / ts ≤ 1 := by rw [div_le_iff₀ hts]; linarith [le_abs_self t]
  have hsin : Real.sin (Real.arcsin (t / ts)) = t / ts := Real.sin_arcsin h1 h2
  have hmul : ts * (t / ts) = t := by field_simp
  have hpi := Real.pi_pos
  rcases hε with rfl | rfl
  · refine ⟨Real.arcsin (t / ts), ⟨Real.neg_pi_div_two_le_arcsin _, ?_⟩, ?_⟩
    · linarith [Real.arcsin_le_pi_div_two (t / ts)]
    · rw [Γ_eq_g_one (Real.cos_arcsin_nonneg _), hsin, hmul]
  · refine ⟨Real.pi - Real.arcsin (t / ts), ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.arcsin_le_pi_div_two (t / ts)]
    · linarith [Real.neg_pi_div_two_le_arcsin (t / ts)]
    · have hc : Real.cos (Real.pi - Real.arcsin (t / ts)) ≤ 0 := by
        rw [Real.cos_pi_sub]; linarith [Real.cos_arcsin_nonneg (t / ts)]
      rw [Γ_eq_g_neg_one hc, Real.sin_pi_sub, hsin, hmul]

lemma contDiff_rq : ContDiff ℝ ∞ rq := by
  have h : ContDiff ℝ ∞ (fun φ : ℝ => qh (SS * Real.sin φ ^ 2)) := by
    unfold qh; fun_prop
  exact h.sqrt (fun φ => (qh_sin_pos φ).ne')

lemma contDiff_Γ : ContDiff ℝ ∞ Γ := by
  have hr := contDiff_rq
  unfold Γ
  exact ContDiff.prodMk (by fun_prop) (by fun_prop)

lemma contDiff_Bf : ContDiff ℝ ∞ Bf := by
  have hr := contDiff_rq
  have hd : ContDiff ℝ ∞ (fun φ : ℝ => ts * SS * Real.cos φ ^ 2
      * (8 * SS * Real.sin φ ^ 2 + (4 * SS - 1)) / rq φ) :=
    ContDiff.div (by fun_prop) hr (fun φ => (rq_pos φ).ne')
  unfold Bf
  exact ContDiff.prodMk (by fun_prop) (by fun_prop)

lemma hasDerivAt_rq (φ : ℝ) :
    HasDerivAt rq (SS * Real.sin φ * Real.cos φ * (8 * SS * Real.sin φ ^ 2 + (4 * SS - 1))
      / rq φ) φ := by
  have hs : HasDerivAt (fun x => SS * Real.sin x ^ 2)
      (SS * (2 * Real.sin φ * Real.cos φ)) φ := by
    have := ((Real.hasDerivAt_sin φ).pow 2).const_mul SS
    refine this.congr_deriv ?_
    push_cast; ring
  have hq : HasDerivAt (fun x => qh (SS * Real.sin x ^ 2))
      ((8 * (SS * Real.sin φ ^ 2) + (4 * SS - 1)) * (SS * (2 * Real.sin φ * Real.cos φ))) φ := by
    unfold qh
    have := (((hs.pow 2).const_mul 4).add (hs.const_mul (4 * SS - 1))).add_const
      ((4 * SS - 1) * SS)
    refine this.congr_deriv ?_
    push_cast; ring
  have h2 : HasDerivAt rq _ φ := hq.sqrt (qh_sin_pos φ).ne'
  refine h2.congr_deriv ?_
  have hr : Real.sqrt (qh (SS * Real.sin φ ^ 2)) = rq φ := rfl
  rw [hr]
  have := (rq_pos φ).ne'
  field_simp

lemma hasDerivAt_Γ (φ : ℝ) : HasDerivAt Γ (Real.sin φ • Bf φ) φ := by
  have hr := hasDerivAt_rq φ
  have hrq := (rq_pos φ).ne'
  have h1 : HasDerivAt (fun x => ts ^ 3 * Real.sin x ^ 3)
      (ts ^ 3 * (3 * Real.sin φ ^ 2 * Real.cos φ)) φ := by
    have := ((Real.hasDerivAt_sin φ).pow 3).const_mul (ts ^ 3)
    refine this.congr_deriv ?_
    push_cast; ring
  have hs : HasDerivAt (fun x => SS * Real.sin x ^ 2)
      (SS * (2 * Real.sin φ * Real.cos φ)) φ := by
    have := ((Real.hasDerivAt_sin φ).pow 2).const_mul SS
    refine this.congr_deriv ?_
    push_cast; ring
  have h2 := (hs.add ((Real.hasDerivAt_cos φ).mul (hr.const_mul ts))).div_const 2
  have h := h1.prodMk h2
  have h' : HasDerivAt Γ _ φ := h
  refine h'.congr_deriv ?_
  unfold Bf
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · ring
  · field_simp
    ring

lemma Bf_ne_zero (φ : ℝ) : Bf φ ≠ 0 := by
  intro h
  have hts := ts_pos
  have hrq := rq_pos φ
  have hSS := SS_gt_one
  have h1 : 3 * ts ^ 3 * Real.sin φ * Real.cos φ = 0 := congrArg Prod.fst h
  have h2 : (2 * SS * Real.cos φ - ts * rq φ
      + ts * SS * Real.cos φ ^ 2 * (8 * SS * Real.sin φ ^ 2 + (4 * SS - 1)) / rq φ) / 2 = 0 :=
    congrArg Prod.snd h
  have h3 : Real.sin φ = 0 ∨ Real.cos φ = 0 := by
    have h30 : (3 * ts ^ 3 : ℝ) ≠ 0 := by positivity
    rcases mul_eq_zero.1 h1 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h30
      · exact Or.inl h
    · exact Or.inr h
  rcases h3 with hs | hc
  · have hc2 : Real.cos φ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq φ
      rw [hs] at this
      linarith
    have hq : rq φ ^ 2 = (4 * SS - 1) * SS := by
      rw [rq_sq, hs]; unfold qh; ring
    rw [hs, hc2] at h2
    have e : ts * SS * 1 * (8 * SS * 0 ^ 2 + (4 * SS - 1)) / rq φ = ts * rq φ := by
      rw [div_eq_iff hrq.ne']
      linear_combination (-ts) * hq
    rw [e] at h2
    have h4 : SS * Real.cos φ = 0 := by linarith
    have h5 : Real.cos φ = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · exact h
    rw [h5] at hc2
    norm_num at hc2
  · rw [hc] at h2
    have h5 : (2 * SS * 0 - ts * rq φ
        + ts * SS * 0 ^ 2 * (8 * SS * Real.sin φ ^ 2 + (4 * SS - 1)) / rq φ) / 2
        = -(ts * rq φ) / 2 := by ring
    rw [h5] at h2
    have := mul_pos hts hrq
    linarith

end HeartRival

end PartGlobal

section PartFrameB

/-! The frame `frT, frLam, frκ, frσ` of a smooth nonvanishing field satisfies `Good`. -/

open scoped ContDiff

namespace HeartRival

variable {γ B : ℝ → ℝ × ℝ} {f : ℝ → ℝ}

private lemma cd_dotBB (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (fun φ => dot (B φ) (B φ)) := by
  unfold dot
  exact (hB.fst.mul hB.fst).add (hB.snd.mul hB.snd)

private lemma cd_nrmB (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) :
    ContDiff ℝ ∞ (fun φ => nrm (B φ)) := by
  unfold nrm
  exact (cd_dotBB hB).sqrt (fun φ => (dot_self_pos' (hB0 φ)).ne')

lemma contDiff_frT (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) : ContDiff ℝ ∞ (frT B) := by
  show ContDiff ℝ ∞ (fun φ => (1 / nrm (B φ)) • B φ)
  exact (contDiff_const.div (cd_nrmB hB hB0) (fun φ => (nrm_pos' (hB0 φ)).ne')).smul hB

private lemma cd_frLam (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (frLam B f) := by
  show ContDiff ℝ ∞ (fun φ => f φ * nrm (B φ))
  exact hf.mul (cd_nrmB hB hB0)

private lemma hasDerivAt_frσ (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) (hf : ContDiff ℝ ∞ f)
    (φ : ℝ) : HasDerivAt (frσ B f) (frLam B f φ) φ := by
  have hc : Continuous (frLam B f) := (cd_frLam hB hB0 hf).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma contDiff_frσ (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (frσ B f) := by
  have hd : deriv (frσ B f) = frLam B f :=
    funext fun φ => (hasDerivAt_frσ hB hB0 hf φ).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun φ => (hasDerivAt_frσ hB hB0 hf φ).differentiableAt, cd_frLam hB hB0 hf⟩

private lemma hasDerivAt_B (hB : ContDiff ℝ ∞ B) (s : ℝ) : HasDerivAt B (deriv B s) s :=
  (contDiff_infty_iff_deriv.1 hB).1.differentiableAt.hasDerivAt

private lemma hasDerivAt_nrmB (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) (s : ℝ) :
    HasDerivAt (fun φ => nrm (B φ)) (dot (B s) (deriv B s) / nrm (B s)) s := by
  have hd := hasDerivAt_B hB s
  have h3 := hasDerivAt_dot' hd hd
  have hp : dot (B s) (B s) ≠ 0 := (dot_self_pos' (hB0 s)).ne'
  have h4 := h3.sqrt hp
  have hn : Real.sqrt (dot (B s) (B s)) ≠ 0 := (nrm_pos' (hB0 s)).ne'
  unfold nrm
  refine h4.congr_deriv ?_
  have e : dot (deriv B s) (B s) = dot (B s) (deriv B s) := by unfold dot; ring
  rw [e]
  field_simp
  ring

private lemma frame_unit' (hB0 : ∀ φ, B φ ≠ 0) (s : ℝ) : dot (frT B s) (frT B s) = 1 := by
  have hn := nrm_pos' (hB0 s)
  have hsq := nrm_sq' (B s)
  unfold frT
  unfold dot at hsq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  generalize nrm (B s) = n at *
  field_simp
  linear_combination -hsq

private lemma frame_dT' (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) (s : ℝ) :
    HasDerivAt (frT B) (frκ B s • J (frT B s)) s := by
  have hn := nrm_pos' (hB0 s)
  have hsq := nrm_sq' (B s)
  have hd := hasDerivAt_B hB s
  have hn' := hasDerivAt_nrmB hB hB0 s
  have hc : HasDerivAt (fun φ => 1 / nrm (B φ))
      ((0 * nrm (B s) - 1 * (dot (B s) (deriv B s) / nrm (B s))) / nrm (B s) ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).div hn' hn.ne'
  have h := hc.smul hd
  have h' : HasDerivAt (frT B) _ s := h
  refine h'.congr_deriv ?_
  unfold frκ frT
  rw [← hsq]
  generalize nrm (B s) = n at *
  unfold dot at hsq
  ext
  · simp only [J, cross, dot, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, smul_eq_mul]
    field_simp
    linear_combination (deriv B s).1 * hsq
  · simp only [J, cross, dot, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    field_simp
    linear_combination (deriv B s).2 * hsq

private lemma frame_κcont' (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) : Continuous (frκ B) := by
  have hd : Continuous B := hB.continuous
  have hdd : Continuous (deriv B) := (contDiff_infty_iff_deriv.1 hB).2.continuous
  show Continuous (fun φ => cross (B φ) (deriv B φ) / dot (B φ) (B φ))
  unfold cross dot
  refine Continuous.div ?_ ?_ ?_
  · exact (hd.fst.mul hdd.snd).sub (hd.snd.mul hdd.fst)
  · exact (hd.fst.mul hd.fst).add (hd.snd.mul hd.snd)
  · intro s
    exact (dot_self_pos' (hB0 s)).ne'

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

theorem frame_good' {a b : ℝ} {L : ℝ × ℝ} {c : ℝ}
    (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hγ : ∀ φ, HasDerivAt γ (f φ • B φ) φ) (hγc : ContDiff ℝ ∞ γ)
    (hbound : ∀ s ∈ Set.Ioo a b, 0 < c - frσ B f s ∧
      dot (γ s - L) (γ s - L) < (c - frσ B f s) ^ 2) :
    Good γ (frT B) (frσ B f) (frκ B) (frLam B f) L c (Set.Ioo a b) where
  isOpen := isOpen_Ioo
  unit := fun s _ => frame_unit' hB0 s
  dγ := by
    intro s _
    refine (hγ s).congr_deriv ?_
    have hn := nrm_pos' (hB0 s)
    unfold frLam frT
    rw [smul_smul]
    congr 1
    field_simp
  dσ := fun s _ => hasDerivAt_frσ hB hB0 hf s
  dT := fun s _ => frame_dT' hB hB0 s
  κcont := (frame_κcont' hB hB0).continuousOn
  bound := hbound
  cdγ := (hγc.of_le two_le_infty).contDiffOn
  cdT := ((contDiff_frT hB hB0).of_le two_le_infty).contDiffOn
  cdσ := ((contDiff_frσ hB hB0 hf).of_le two_le_infty).contDiffOn

lemma exists_bound (hB : ContDiff ℝ ∞ B) (hB0 : ∀ φ, B φ ≠ 0) (hf : ContDiff ℝ ∞ f)
    (hγc : Continuous γ) (a b : ℝ) (L : ℝ × ℝ) :
    ∃ c : ℝ, ∀ s ∈ Set.Icc a b, 0 < c - frσ B f s ∧
      dot (γ s - L) (γ s - L) < (c - frσ B f s) ^ 2 := by
  have hσc : Continuous (frσ B f) := (contDiff_frσ hB hB0 hf).continuous
  have hw : Continuous (fun s => γ s - L) := hγc.sub continuous_const
  have hnc : Continuous (fun s => nrm (γ s - L)) := by
    unfold nrm dot
    exact Real.continuous_sqrt.comp ((hw.fst.mul hw.fst).add (hw.snd.mul hw.snd))
  have hF : ContinuousOn (fun s => frσ B f s + nrm (γ s - L)) (Set.Icc a b) :=
    (hσc.add hnc).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hF
  refine ⟨M + 1, fun s hs => ?_⟩
  have h1 : frσ B f s + nrm (γ s - L) ≤ M := hM (Set.mem_image_of_mem _ hs)
  have h0 : 0 ≤ nrm (γ s - L) := Real.sqrt_nonneg _
  have hsq := nrm_sq' (γ s - L)
  refine ⟨by linarith, ?_⟩
  rw [← hsq]
  exact pow_lt_pow_left₀ (by linarith) h0 two_ne_zero

end HeartRival

end PartFrameB

section PartSing

/-! The direction of `Bf` is stationary at only finitely many parameters of a bounded interval. -/

namespace HeartRival

open Filter Topology Set

private lemma sing_SS_gt_one : 1 < SS := by
  have := ts_spec.1
  unfold SS
  nlinarith

private lemma sing_qh_pos (φ : ℝ) : 0 < qh (SS * Real.sin φ ^ 2) := by
  have h := sing_SS_gt_one
  have hs : 0 ≤ SS * Real.sin φ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h1 : 0 < 4 * SS - 1 := by linarith
  have h2 := mul_nonneg h1.le hs
  have h3 : 0 < (4 * SS - 1) * SS := mul_pos h1 (by linarith)
  unfold qh
  nlinarith [sq_nonneg (SS * Real.sin φ ^ 2)]

private lemma rq_ne_zero (φ : ℝ) : rq φ ≠ 0 := (Real.sqrt_pos.2 (sing_qh_pos φ)).ne'

private lemma analyticAt_rq (φ : ℝ) : AnalyticAt ℝ rq φ := by
  have hq : AnalyticAt ℝ (fun φ => qh (SS * Real.sin φ ^ 2)) φ := by
    unfold qh
    fun_prop
  have h : rq = fun φ => Real.exp (Real.log (qh (SS * Real.sin φ ^ 2)) / 2) := by
    funext x
    unfold rq
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (sing_qh_pos x)]
    congr 1
    ring
  rw [h]
  exact ((hq.log (sing_qh_pos φ)).div_const).rexp

private lemma analyticAt_Bf (φ : ℝ) : AnalyticAt ℝ Bf φ := by
  have hr := analyticAt_rq φ
  have hr0 := rq_ne_zero φ
  unfold Bf
  refine AnalyticAt.prod ?_ ?_
  · fun_prop
  · fun_prop (disch := exact hr0)

private lemma analyticAt_N (φ : ℝ) : AnalyticAt ℝ (fun φ => cross (Bf φ) (deriv Bf φ)) φ := by
  have hB := analyticAt_Bf φ
  have hD := hB.deriv
  have h1 : AnalyticAt ℝ (fun φ => (Bf φ).1) φ := analyticAt_fst.comp hB
  have h2 : AnalyticAt ℝ (fun φ => (Bf φ).2) φ := analyticAt_snd.comp hB
  have h3 : AnalyticAt ℝ (fun φ => (deriv Bf φ).1) φ := analyticAt_fst.comp hD
  have h4 : AnalyticAt ℝ (fun φ => (deriv Bf φ).2) φ := analyticAt_snd.comp hD
  unfold cross
  exact (h1.mul h4).sub (h2.mul h3)

private lemma N_zero_ne : cross (Bf 0) (deriv Bf 0) ≠ 0 := by
  have hB := (analyticAt_Bf 0).differentiableAt.hasDerivAt
  have h1 := hd_fst hB
  have h2 : HasDerivAt (fun t => (Bf t).1) (3 * ts ^ 3) 0 := by
    have e : (fun t => (Bf t).1) = fun t => 3 * ts ^ 3 * Real.sin t * Real.cos t := rfl
    rw [e]
    have := ((Real.hasDerivAt_sin 0).const_mul (3 * ts ^ 3)).mul (Real.hasDerivAt_cos 0)
    refine HasDerivAt.congr_deriv this ?_
    simp
  have h3 : (deriv Bf 0).1 = 3 * ts ^ 3 := h1.unique h2
  have hB0 : (Bf 0).1 = 0 := by simp [Bf]
  have hB2 : (Bf 0).2 ≠ 0 := fun h => Bf_ne_zero 0 (Prod.ext hB0 h)
  have hts : ts ≠ 0 := by have := ts_spec.1; linarith
  unfold cross
  rw [hB0, h3]
  simp only [zero_mul, zero_sub, ne_eq, neg_eq_zero]
  exact mul_ne_zero hB2 (mul_ne_zero (by norm_num) (pow_ne_zero 3 hts))

lemma finite_κ_zero (a b : ℝ) : {φ : ℝ | φ ∈ Set.Ioo a b ∧ frκ Bf φ = 0}.Finite := by
  have hNa : AnalyticOnNhd ℝ (fun φ => cross (Bf φ) (deriv Bf φ)) univ :=
    fun φ _ => analyticAt_N φ
  have hiso : ∀ x : ℝ, ∀ᶠ z in 𝓝[≠] x, cross (Bf z) (deriv Bf z) ≠ 0 := by
    intro x
    rcases (hNa x (mem_univ x)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := hNa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) h
      exact N_zero_ne (this (mem_univ 0))
    · exact h
  by_contra hinf
  have hinf' : {φ : ℝ | φ ∈ Set.Ioo a b ∧ frκ Bf φ = 0}.Infinite := hinf
  obtain ⟨x, -, hx⟩ := hinf'.exists_accPt_of_subset_isCompact (isCompact_Icc (a := a) (b := b))
    (fun φ h => Ioo_subset_Icc_self h.1)
  have hfreq : ∃ᶠ z in 𝓝[≠] x, z ∈ {φ : ℝ | φ ∈ Set.Ioo a b ∧ frκ Bf φ = 0} :=
    accPt_iff_frequently_nhdsNE.mp hx
  apply hfreq
  filter_upwards [hiso x] with z hz hzS
  have hd : dot (Bf z) (Bf z) ≠ 0 := (dot_self_pos' (Bf_ne_zero z)).ne'
  have h0 := hzS.2
  unfold frκ at h0
  rcases div_eq_zero_iff.1 h0 with h | h
  exacts [hz h, hd h]

end HeartRival

end PartSing

section PartBridge

/-! From the generic string construction in `ℝ × ℝ` to the definitions of `OMA.S_mo_464148`. -/

open OMA.S_mo_464148
open scoped ContDiff
open Filter Topology

namespace HeartRival

/-- `ℝ × ℝ` into the Euclidean plane. -/
noncomputable def emb (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]

@[simp] lemma emb_apply_zero (p : ℝ × ℝ) : emb p 0 = p.1 := rfl

@[simp] lemma emb_apply_one (p : ℝ × ℝ) : emb p 1 = p.2 := rfl

lemma emb_plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma emb_add (u v : ℝ × ℝ) : emb (u + v) = emb u + emb v := by
  apply emb_plane_ext <;> simp

lemma emb_smul (a : ℝ) (u : ℝ × ℝ) : emb (a • u) = a • emb u := by
  apply emb_plane_ext <;> simp

lemma emb_neg (u : ℝ × ℝ) : emb (-u) = -emb u := by
  apply emb_plane_ext <;> simp

lemma emb_sub (u v : ℝ × ℝ) : emb (u - v) = emb u - emb v := by
  apply emb_plane_ext <;> simp

@[simp] lemma emb_zero : emb 0 = 0 := by
  apply emb_plane_ext <;> simp

lemma emb_injective : Function.Injective emb := by
  intro u v h
  have h0 : emb u 0 = emb v 0 := by rw [h]
  have h1 : emb u 1 = emb v 1 := by rw [h]
  exact Prod.ext h0 h1

lemma inner_emb (u v : ℝ × ℝ) : inner ℝ (emb u) (emb v) = dot u v := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_emb_sq (u : ℝ × ℝ) : ‖emb u‖ ^ 2 = dot u u := by
  rw [← real_inner_self_eq_norm_sq, inner_emb]

/-- `emb` as a continuous linear map. -/
noncomputable def embL : (ℝ × ℝ) →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := emb
      map_add' := emb_add
      map_smul' := fun a u => by simpa using emb_smul a u }

lemma embL_apply (p : ℝ × ℝ) : embL p = emb p := rfl

lemma hasDerivAt_emb {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt u u' t) :
    HasDerivAt (fun s => emb (u s)) (emb u') t :=
  embL.hasFDerivAt.comp_hasDerivAt t h

lemma contDiffOn_emb {n : WithTop ℕ∞} {u : ℝ → ℝ × ℝ} {V : Set ℝ} (h : ContDiffOn ℝ n u V) :
    ContDiffOn ℝ n (fun s => emb (u s)) V :=
  embL.contDiff.comp_contDiffOn h

lemma continuous_emb : Continuous emb := embL.continuous

lemma emb_mem_heartCurve (p : ℝ × ℝ) : emb p ∈ heartCurve ↔ p ∈ heart := Iff.rfl

lemma exists_emb_eq (q : Plane) : ∃ p : ℝ × ℝ, emb p = q :=
  ⟨(q 0, q 1), emb_plane_ext rfl rfl⟩

lemma isClosed_heartCurve : IsClosed heartCurve := by
  have h0 : Continuous fun p : Plane => p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun p : Plane => p 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact isClosed_eq (((h0.pow 2).add (h1.pow 2)).sub continuous_const |>.pow 3)
    ((h0.pow 2).mul (h1.pow 3))

/-- The reflection formula of the target statement, transported through `emb`. -/
lemma emb_refl (d w : ℝ × ℝ) :
    (2 * inner ℝ (emb d) (emb w) / ‖emb w‖ ^ 2) • emb w - emb d = emb (refl d w) := by
  rw [inner_emb, norm_emb_sq, ← emb_smul, ← emb_sub]
  rfl

private lemma refl_smul_left (a : ℝ) (d w : ℝ × ℝ) : refl (a • d) w = a • refl d w := by
  ext <;> simp [refl, dot] <;> ring

private lemma cdI_dot {f g : ℝ → ℝ × ℝ} {V : Set ℝ} (hf : ContDiffOn ℝ ∞ f V)
    (hg : ContDiffOn ℝ ∞ g V) : ContDiffOn ℝ ∞ (fun t => dot (f t) (g t)) V := by
  unfold dot
  have h1 : ContDiffOn ℝ ∞ (fun t => (f t).1) V := contDiff_fst.comp_contDiffOn hf
  have h2 : ContDiffOn ℝ ∞ (fun t => (f t).2) V := contDiff_snd.comp_contDiffOn hf
  have h3 : ContDiffOn ℝ ∞ (fun t => (g t).1) V := contDiff_fst.comp_contDiffOn hg
  have h4 : ContDiffOn ℝ ∞ (fun t => (g t).2) V := contDiff_snd.comp_contDiffOn hg
  exact (h1.mul h3).add (h2.mul h4)

section

variable {γ T : ℝ → ℝ × ℝ} {σ κ lam : ℝ → ℝ} {L : ℝ × ℝ} {c : ℝ} {U : Set ℝ}

theorem bridge_contDiffOn (hG : Good γ T σ κ lam L c U) (hγ : ContDiffOn ℝ ∞ γ U)
    (hT : ContDiffOn ℝ ∞ T U) (hσ : ContDiffOn ℝ ∞ σ U) :
    ContDiffOn ℝ ∞ (fun s => emb (Cf γ T σ L c s)) U := by
  have hQ : ContDiffOn ℝ ∞ (Qf γ T σ c) U := by
    show ContDiffOn ℝ ∞ (fun t => γ t - (σ t - c) • T t) U
    exact hγ.sub ((hσ.sub contDiffOn_const).smul hT)
  have hQL : ContDiffOn ℝ ∞ (fun t => Qf γ T σ c t - L) U := hQ.sub contDiffOn_const
  have hh : ContDiffOn ℝ ∞ (hf γ T σ L c) U := cdI_dot hT hQL
  have hsc : ContDiffOn ℝ ∞ (scf γ T σ L c) U := by
    show ContDiffOn ℝ ∞ (fun t => -(dot (Qf γ T σ c t - L) (Qf γ T σ c t - L)) /
      (2 * hf γ T σ L c t)) U
    exact (cdI_dot hQL hQL).neg.div (contDiffOn_const.mul hh)
      (fun t ht => by have := hf_pos hG ht; positivity)
  have hC : ContDiffOn ℝ ∞ (Cf γ T σ L c) U := by
    show ContDiffOn ℝ ∞ (fun t => Qf γ T σ c t + scf γ T σ L c t • T t) U
    exact hQ.add (hsc.smul hT)
  exact contDiffOn_emb hC

theorem bridge_deriv (hG : Good γ T σ κ lam L c U) {t : ℝ} (ht : t ∈ U) :
    deriv (fun s => emb (Cf γ T σ L c s)) t = 0 ↔ κ t = 0 := by
  obtain ⟨V, hV, hVJ, -⟩ := exists_V hG ht
  have hpos := front_pos hG ht
  have hVne : V ≠ 0 := by
    intro h0
    rw [h0] at hVJ
    simp [dot] at hVJ
    linarith
  rw [(hasDerivAt_emb hV).deriv]
  constructor
  · intro h
    have h' : κ t • V = 0 := emb_injective (by rw [h, emb_zero])
    exact (smul_eq_zero.1 h').resolve_right hVne
  · intro h
    rw [h, zero_smul, emb_zero]

theorem bridge_ne (hG : Good γ T σ κ lam L c U) {t : ℝ} (ht : t ∈ U) :
    emb (Cf γ T σ L c t) ≠ emb L :=
  fun h => C_ne_L hG ht (emb_injective h)

/-- At a parameter of `U` with `κ ≠ 0` the reflected direction of the target statement is
`-T`. -/
lemma reflDir_emb (hG : Good γ T σ κ lam L c U) {s : ℝ} (hs : s ∈ U) (hκ : κ s ≠ 0) :
    reflDir (fun s => emb (Cf γ T σ L c s)) (emb L) s = emb (-(T s)) := by
  obtain ⟨V, hV, -, -⟩ := exists_V hG hs
  have hd : deriv (fun s => emb (Cf γ T σ L c s)) s = emb (deriv (Cf γ T σ L c) s) := by
    rw [(hasDerivAt_emb hV).deriv, hV.deriv]
  have hray : rayDir (Cf γ T σ L c) L s = Cf γ T σ L c s - Qf γ T σ c s :=
    (rayDir_eventuallyEq hG hs hκ).self_of_nhds
  have hCQ : Cf γ T σ L c s - Qf γ T σ c s = scf γ T σ L c s • T s := by
    unfold Cf; abel
  have hneg := scf_neg hG hs
  have hu := hG.unit s hs
  have hn : ‖emb (Cf γ T σ L c s - L)‖ = -scf γ T σ L c s := by
    have h2 : ‖emb (Cf γ T σ L c s - L)‖ ^ 2 = (scf γ T σ L c s) ^ 2 := by
      rw [norm_emb_sq, dist_eq hG hs, hCQ]
      simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hu ⊢
      linear_combination (scf γ T σ L c s) ^ 2 * hu
    have h0 := norm_nonneg (emb (Cf γ T σ L c s - L))
    have h3 : (‖emb (Cf γ T σ L c s - L)‖ + scf γ T σ L c s) *
        (‖emb (Cf γ T σ L c s - L)‖ - scf γ T σ L c s) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  have hrefl : refl (Cf γ T σ L c s - L) (deriv (Cf γ T σ L c) s) = scf γ T σ L c s • T s := by
    rw [← hCQ, ← hray]
    rfl
  have hinv : (-scf γ T σ L c s)⁻¹ * scf γ T σ L c s = -1 := by
    have : scf γ T σ L c s ≠ 0 := hneg.ne
    field_simp
  show (2 * inner ℝ (‖emb (Cf γ T σ L c s) - emb L‖⁻¹ • (emb (Cf γ T σ L c s) - emb L))
      (deriv (fun s => emb (Cf γ T σ L c s)) s) /
        ‖deriv (fun s => emb (Cf γ T σ L c s)) s‖ ^ 2) •
      deriv (fun s => emb (Cf γ T σ L c s)) s -
      ‖emb (Cf γ T σ L c s) - emb L‖⁻¹ • (emb (Cf γ T σ L c s) - emb L) = emb (-(T s))
  rw [hd, ← emb_sub, hn, ← emb_smul (-scf γ T σ L c s)⁻¹, emb_refl, refl_smul_left, hrefl,
    smul_smul, hinv,
    neg_one_smul]

/-- At a parameter with `κ t ≠ 0` the only characteristic point is the caustic point `γ t`,
at the positive distance `c + scf t - σ t` along the reflected ray. -/
theorem bridge_char (hG : Good γ T σ κ lam L c U) {t : ℝ} (ht : t ∈ U) (hκ : κ t ≠ 0)
    (α : ℝ) (p : Plane) :
    IsCharPoint (fun s => emb (Cf γ T σ L c s)) (emb L) t α p ↔
      (α = c + scf γ T σ L c t - σ t ∧ p = emb (γ t)) := by
  have hopen : U ∈ 𝓝 t := hG.isOpen.mem_nhds ht
  have hκc : ContinuousAt κ t := hG.κcont.continuousAt hopen
  have hne : ∀ᶠ u in 𝓝 t, κ u ≠ 0 := hκc.eventually_ne hκ
  have hev : reflDir (fun s => emb (Cf γ T σ L c s)) (emb L) =ᶠ[𝓝 t] fun s => emb (-(T s)) := by
    filter_upwards [hopen, hne] with s hs hks using reflDir_emb hG hs hks
  have hR : HasDerivAt (reflDir (fun s => emb (Cf γ T σ L c s)) (emb L))
      (emb (-(κ t • J (T t)))) t :=
    (hasDerivAt_emb (hG.dT t ht).neg).congr_of_eventuallyEq hev
  have hRt : reflDir (fun s => emb (Cf γ T σ L c s)) (emb L) t = emb (-(T t)) :=
    reflDir_emb hG ht hκ
  obtain ⟨V, hV, hVJ, -⟩ := exists_V hG ht
  have hdm : deriv (fun s => emb (Cf γ T σ L c s)) t = emb (κ t • V) :=
    (hasDerivAt_emb hV).deriv
  have hu := hG.unit t ht
  have hpγ : emb (Cf γ T σ L c t) + (c + scf γ T σ L c t - σ t) • emb (-(T t)) = emb (γ t) := by
    rw [← emb_smul, ← emb_add]
    congr 1
    rw [smul_neg, ← neg_smul, ← gamma_sub_C]
    abel
  simp only [dot, J] at hVJ hu
  constructor
  · rintro ⟨hp, r', hr', β, hβ⟩
    have hp' : p = emb (Cf γ T σ L c t) +
        α • reflDir (fun s => emb (Cf γ T σ L c s)) (emb L) t := hp
    have hr'eq : r' = emb (-(κ t • J (T t))) := hr'.unique hR
    rw [hdm, hr'eq, hRt, ← emb_smul, ← emb_add, ← emb_smul] at hβ
    have hβ' := emb_injective hβ
    have h1 := congrArg Prod.fst hβ'
    have h2 := congrArg Prod.snd hβ'
    simp only [J, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
      Prod.snd_neg, smul_eq_mul] at h1 h2
    have hα : κ t * (c + scf γ T σ L c t - σ t - α) = 0 := by
      linear_combination (-(T t).2) * h1 + (T t).1 * h2 - κ t * hVJ + α * κ t * hu
    have hαeq : α = c + scf γ T σ L c t - σ t := by
      have := (mul_eq_zero.1 hα).resolve_left hκ
      linarith
    refine ⟨hαeq, ?_⟩
    rw [hp', hRt, hαeq, hpγ]
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, emb (-(κ t • J (T t))), hR, -(κ t * (V.1 * (T t).1 + V.2 * (T t).2)), ?_⟩
    · show emb (γ t) = emb (Cf γ T σ L c t) +
        (c + scf γ T σ L c t - σ t) • reflDir (fun s => emb (Cf γ T σ L c s)) (emb L) t
      rw [hRt, hpγ]
    · rw [hdm, hRt, ← emb_smul, ← emb_add, ← emb_smul]
      congr 1
      ext
      · simp only [J, Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul]
        linear_combination -(κ t * (T t).2) * hVJ - κ t * V.1 * hu
      · simp only [J, Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul]
        linear_combination κ t * (T t).1 * hVJ - κ t * V.2 * hu

end

end HeartRival

end PartBridge

section PartFinal

/-! Assembly: the string-construction mirror of the global heart parametrisation proves `main`. -/

open OMA.S_mo_464148
open scoped ContDiff

namespace HeartRival

/-- An open interval minus a finite set is dense in the interval. -/
private lemma mem_closure_Ioo_diff_finite {a b x : ℝ} (hx : x ∈ Set.Ioo a b) {F : Set ℝ}
    (hF : F.Finite) : x ∈ closure (Set.Ioo a b \ F) := by
  have hd : Dense (Set.univ \ F) := dense_univ.sdiff_finite hF
  have h := hd.open_subset_closure_inter isOpen_Ioo hx
  refine closure_mono ?_ h
  rintro t ⟨ht, -, hn⟩
  exact ⟨ht, hn⟩

private lemma Ioo_sub : Set.Ioo (-2 : ℝ) 5 ⊆ Set.Ioo (-3) 6 :=
  Set.Ioo_subset_Ioo (by norm_num) (by norm_num)

/-- The mirror is a plane curve on `[-2, 5]`. -/
private lemma mirror_isPlaneCurve {c : ℝ}
    (hG : Good Γ (frT Bf) (frσ Bf Real.sin) (frκ Bf) (frLam Bf Real.sin) (0, 0) c
      (Set.Ioo (-3) 6)) :
    IsPlaneCurve (fun s => emb (Cf Γ (frT Bf) (frσ Bf Real.sin) (0, 0) c s)) (-2) 5 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · refine (bridge_contDiffOn hG contDiff_Γ.contDiffOn
      (contDiff_frT contDiff_Bf Bf_ne_zero).contDiffOn
      (contDiff_frσ contDiff_Bf Bf_ne_zero Real.contDiff_sin).contDiffOn).mono ?_
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine (finite_κ_zero (-2) 5).subset ?_
    rintro t ⟨ht, hd⟩
    exact ⟨ht, (bridge_deriv hG (Ioo_sub ht)).1 hd⟩

/-- The catacaustic of the mirror is the heart curve, for every set `A` of admissible distances
that contains the positive reals. -/
private lemma mirror_catacaustic {c : ℝ}
    (hG : Good Γ (frT Bf) (frσ Bf Real.sin) (frκ Bf) (frLam Bf Real.sin) (0, 0) c
      (Set.Ioo (-3) 6)) {A : Set ℝ} (hA : Set.Ioi 0 ⊆ A) :
    catacaustic (fun s => emb (Cf Γ (frT Bf) (frσ Bf Real.sin) (0, 0) c s)) (emb (0, 0))
      (-2) 5 A = heartCurve := by
  have hset : {p | ∃ t ∈ Set.Ioo (-2 : ℝ) 5,
        deriv (fun s => emb (Cf Γ (frT Bf) (frσ Bf Real.sin) (0, 0) c s)) t ≠ 0 ∧
        (fun s => emb (Cf Γ (frT Bf) (frσ Bf Real.sin) (0, 0) c s)) t ≠ emb (0, 0) ∧
        ∃ α ∈ A, IsCharPoint (fun s => emb (Cf Γ (frT Bf) (frσ Bf Real.sin) (0, 0) c s))
          (emb (0, 0)) t α p} =
      (fun t => emb (Γ t)) '' {t | t ∈ Set.Ioo (-2 : ℝ) 5 ∧ frκ Bf t ≠ 0} := by
    ext p
    constructor
    · rintro ⟨t, ht, hd, -, α, -, hchar⟩
      have hκ : frκ Bf t ≠ 0 := fun h => hd ((bridge_deriv hG (Ioo_sub ht)).2 h)
      exact ⟨t, ⟨ht, hκ⟩, ((bridge_char hG (Ioo_sub ht) hκ α p).1 hchar).2.symm⟩
    · rintro ⟨t, ⟨ht, hκ⟩, rfl⟩
      exact ⟨t, ht, fun h => hκ ((bridge_deriv hG (Ioo_sub ht)).1 h), bridge_ne hG (Ioo_sub ht),
        _, hA (front_pos hG (Ioo_sub ht)), (bridge_char hG (Ioo_sub ht) hκ _ _).2 ⟨rfl, rfl⟩⟩
  unfold catacaustic
  rw [hset]
  apply subset_antisymm
  · refine closure_minimal ?_ isClosed_heartCurve
    rintro _ ⟨t, -, rfl⟩
    exact (emb_mem_heartCurve _).2 (Γ_mem_heart t)
  · intro q hq
    obtain ⟨p, rfl⟩ := exists_emb_eq q
    obtain ⟨φ, hφ, rfl⟩ := heart_subset_Γ ((emb_mem_heartCurve p).1 hq)
    have hφ' : φ ∈ Set.Ioo (-2 : ℝ) 5 :=
      ⟨by linarith [hφ.1, Real.pi_lt_four], by linarith [hφ.2, Real.pi_lt_d2]⟩
    have hcl : φ ∈ closure {t | t ∈ Set.Ioo (-2 : ℝ) 5 ∧ frκ Bf t ≠ 0} := by
      refine closure_mono ?_ (mem_closure_Ioo_diff_finite hφ' (finite_κ_zero (-2) 5))
      rintro t ⟨ht, hn⟩
      exact ⟨ht, fun h => hn ⟨ht, h⟩⟩
    exact image_closure_subset_closure_image (continuous_emb.comp contDiff_Γ.continuous)
      ⟨φ, hcl, rfl⟩

end HeartRival

open HeartRival in
theorem OMA.solution : type_of% @OMA.S_mo_464148.main := by
  obtain ⟨c, hc⟩ := exists_bound (γ := Γ) contDiff_Bf Bf_ne_zero Real.contDiff_sin
    contDiff_Γ.continuous (-3) 6 (0, 0)
  have hG : Good Γ (frT Bf) (frσ Bf Real.sin) (frκ Bf) (frLam Bf Real.sin) (0, 0) c
      (Set.Ioo (-3) 6) :=
    frame_good' contDiff_Bf Bf_ne_zero Real.contDiff_sin hasDerivAt_Γ contDiff_Γ
      (fun s hs => hc s (Set.Ioo_subset_Icc_self hs))
  exact ⟨fun s => emb (Cf Γ (frT Bf) (frσ Bf Real.sin) (0, 0) c s), -2, 5, emb (0, 0),
    mirror_isPlaneCurve hG, mirror_catacaustic hG Set.Ioi_subset_Ici_self,
    mirror_catacaustic hG (Set.subset_univ _)⟩

end PartFinal
