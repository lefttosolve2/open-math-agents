import OMAStatements.S_mo_320243

open OMA.S_mo_320243

abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

def gco (σ : ZMod 2) (k : ℤ) (t : ℝ) : ℝ := if σ = 0 then t + 4 * k else 4 * k + 2 - t

lemma gco_dist (σ : ZMod 2) (k : ℤ) (a b : ℝ) : (gco σ k a - gco σ k b) ^ 2 = (a - b) ^ 2 := by
  unfold gco; split_ifs <;> ring

abbrev Par (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ℤ)

def gmap (n : ℕ) (p : Par n) (x : EE n) : EE n :=
  WithLp.toLp 2 (fun i => gco (p.1 i) (p.2 i) (x i))

def ginvp (n : ℕ) (p : Par n) : Par n := (p.1, fun i => if p.1 i = 0 then -p.2 i else p.2 i)

lemma gco_inv (σ : ZMod 2) (k : ℤ) (t : ℝ) :
    gco σ (if σ = 0 then -k else k) (gco σ k t) = t := by
  unfold gco; split_ifs <;> push_cast <;> ring

lemma gco_inv' (σ : ZMod 2) (k : ℤ) (t : ℝ) :
    gco σ k (gco σ (if σ = 0 then -k else k) t) = t := by
  unfold gco; split_ifs <;> push_cast <;> ring

def gequiv (n : ℕ) (p : Par n) : EE n ≃ᵢ EE n where
  toFun := gmap n p
  invFun := gmap n (ginvp n p)
  left_inv x := by
    ext i
    simp only [gmap, ginvp, PiLp.toLp_apply, gco_inv]
  right_inv x := by
    ext i
    simp only [gmap, ginvp, PiLp.toLp_apply, gco_inv']
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [gmap, PiLp.toLp_apply, Real.dist_eq, sq_abs, gco_dist]

lemma gequiv_apply (n : ℕ) (p : Par n) (x : EE n) (i : Fin n) :
    gequiv n p x i = gco (p.1 i) (p.2 i) (x i) := rfl

lemma gco_mul (σ σ' : ZMod 2) (k k' : ℤ) (t : ℝ) :
    gco σ k (gco σ' k' t) = gco (σ + σ') (if σ = 0 then k + k' else k - k') t := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold gco
  rcases h σ with rfl | rfl <;> rcases h σ' with rfl | rfl <;> simp [h11] <;> ring

def mulp (n : ℕ) (p q : Par n) : Par n :=
  (fun i => p.1 i + q.1 i, fun i => if p.1 i = 0 then p.2 i + q.2 i else p.2 i - q.2 i)

lemma gequiv_mul (n : ℕ) (p q : Par n) : gequiv n p * gequiv n q = gequiv n (mulp n p q) := by
  ext x i
  simp only [IsometryEquiv.mul_apply, gequiv_apply, mulp, gco_mul]

lemma gequiv_inv (n : ℕ) (p : Par n) : (gequiv n p)⁻¹ = gequiv n (ginvp n p) :=
  IsometryEquiv.ext fun _ => rfl

lemma gequiv_one (n : ℕ) : (1 : EE n ≃ᵢ EE n) = gequiv n (0, 0) := by
  ext x i
  simp [gequiv_apply, gco]

def Gam (n : ℕ) : Subgroup (EE n ≃ᵢ EE n) where
  carrier := {f | ∃ p : Par n, ∑ i, p.1 i = 0 ∧ f = gequiv n p}
  mul_mem' := by
    rintro f g ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨mulp n p q, ?_, gequiv_mul n p q⟩
    simp only [mulp, Finset.sum_add_distrib, hp, hq, add_zero]
  one_mem' := ⟨(0, 0), by simp, gequiv_one n⟩
  inv_mem' := by
    rintro f ⟨p, hp, rfl⟩
    exact ⟨ginvp n p, hp, gequiv_inv n p⟩

lemma gam_finite (n : ℕ) (K L : Set (EE n)) (hK : IsCompact K) (hL : IsCompact L) :
    {g : EE n ≃ᵢ EE n | g ∈ Gam n ∧ ((fun x => g x) '' K ∩ L).Nonempty}.Finite := by
  obtain ⟨R1, hR1⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R2, hR2⟩ := hL.isBounded.exists_norm_le
  set B : ℕ := ⌈R1 + R2 + 2⌉₊ with hB
  have hBge : R1 + R2 + 2 ≤ B := Nat.le_ceil _
  let S : Set (Par n) := Set.univ ×ˢ Set.pi Set.univ (fun _ => Set.Icc (-(B : ℤ)) B)
  have hS : S.Finite :=
    Set.Finite.prod Set.finite_univ (Set.Finite.pi (fun _ => Set.finite_Icc _ _))
  refine (hS.image (gequiv n)).subset ?_
  rintro g ⟨⟨p, -, rfl⟩, y, ⟨x, hxK, rfl⟩, hxL⟩
  refine ⟨p, ⟨Set.mem_univ _, fun i _ => ?_⟩, rfl⟩
  have h1 : |x i| ≤ R1 := by
    have := (PiLp.norm_apply_le x i).trans (hR1 x hxK)
    rwa [Real.norm_eq_abs] at this
  have h2 : |(gequiv n p x) i| ≤ R2 := by
    have := (PiLp.norm_apply_le (gequiv n p x) i).trans (hR2 _ hxL)
    rwa [Real.norm_eq_abs] at this
  rw [gequiv_apply] at h2
  have hk : |(4 : ℝ) * (p.2 i : ℝ)| ≤ B := by
    unfold gco at h2
    rw [abs_le] at h1 h2 ⊢
    split_ifs at h2 <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul] at hk
  have hk' : |(p.2 i : ℝ)| ≤ B := by
    have : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
    rw [this] at hk
    have h0 : (0 : ℝ) ≤ |(p.2 i : ℝ)| := abs_nonneg _
    linarith
  rw [abs_le] at hk'
  constructor
  · exact_mod_cast hk'.1
  · exact_mod_cast hk'.2

noncomputable def sv (n : ℕ) (x : EE n) : Fin n → ℝ := fun i => Real.sin (Real.pi / 2 * x i)
noncomputable def Pp (n : ℕ) (x : EE n) : ℝ := ∏ i, Real.cos (Real.pi / 2 * x i)
noncomputable def Mm (n : ℕ) (x : EE n) : ℝ := ‖sv n x‖
noncomputable def ww (n : ℕ) (x : EE n) : ℝ := (1 - Mm n x) * Real.sign (Pp n x)

lemma sin_gco (σ : ZMod 2) (k : ℤ) (t : ℝ) :
    Real.sin (Real.pi / 2 * gco σ k t) = Real.sin (Real.pi / 2 * t) := by
  unfold gco
  split_ifs
  · have : Real.pi / 2 * (t + 4 * k) = Real.pi / 2 * t + k * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  · have : Real.pi / 2 * (4 * k + 2 - t) = (Real.pi - Real.pi / 2 * t) + k * (2 * Real.pi) := by
      ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]

def eps (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma cos_gco (σ : ZMod 2) (k : ℤ) (t : ℝ) :
    Real.cos (Real.pi / 2 * gco σ k t) = eps σ * Real.cos (Real.pi / 2 * t) := by
  unfold gco eps
  split_ifs
  · have : Real.pi / 2 * (t + 4 * k) = Real.pi / 2 * t + k * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi, one_mul]
  · have : Real.pi / 2 * (4 * k + 2 - t) = (Real.pi - Real.pi / 2 * t) + k * (2 * Real.pi) := by
      ring
    rw [this, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
    ring

lemma eps_add (a b : ZMod 2) : eps (a + b) = eps a * eps b := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold eps
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [h11]

lemma prod_eps (n : ℕ) (σ : Fin n → ZMod 2) : ∏ i, eps (σ i) = eps (∑ i, σ i) := by
  have : ∀ s : Finset (Fin n), ∏ i ∈ s, eps (σ i) = eps (∑ i ∈ s, σ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [eps]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, eps_add]
  exact this _

lemma sv_gam (n : ℕ) {g : EE n ≃ᵢ EE n} (hg : g ∈ Gam n) (x : EE n) : sv n (g x) = sv n x := by
  obtain ⟨p, -, rfl⟩ := hg
  funext i
  simp only [sv, gequiv_apply, sin_gco]

lemma Pp_gam (n : ℕ) {g : EE n ≃ᵢ EE n} (hg : g ∈ Gam n) (x : EE n) : Pp n (g x) = Pp n x := by
  obtain ⟨p, hp, rfl⟩ := hg
  simp only [Pp, gequiv_apply, cos_gco, Finset.prod_mul_distrib, prod_eps, hp]
  simp [eps]

lemma ww_gam (n : ℕ) {g : EE n ≃ᵢ EE n} (hg : g ∈ Gam n) (x : EE n) : ww n (g x) = ww n x := by
  unfold ww Mm
  rw [sv_gam n hg, Pp_gam n hg]

lemma Mm_le_one (n : ℕ) (x : EE n) : Mm n x ≤ 1 := by
  unfold Mm sv
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _

lemma Mm_lt_one (n : ℕ) (x : EE n) (h : ∀ i, Real.cos (Real.pi / 2 * x i) ≠ 0) : Mm n x < 1 := by
  unfold Mm sv
  refine (pi_norm_lt_iff zero_lt_one).2 fun i => ?_
  have hc : 0 < Real.cos (Real.pi / 2 * x i) ^ 2 := by positivity [h i]
  have := Real.sin_sq_add_cos_sq (Real.pi / 2 * x i)
  rw [Real.norm_eq_abs]
  have h1 : Real.sin (Real.pi / 2 * x i) ^ 2 < 1 := by linarith
  exact (sq_lt_one_iff_abs_lt_one _).1 h1

lemma Pp_ne (n : ℕ) (x : EE n) (h : Pp n x ≠ 0) : ∀ i, Real.cos (Real.pi / 2 * x i) ≠ 0 := by
  intro i hi
  apply h
  unfold Pp
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

lemma Mm_add_abs (n : ℕ) (x : EE n) : Mm n x + |ww n x| = 1 := by
  by_cases hP : Pp n x = 0
  · have hM : Mm n x = 1 := by
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp (show ∏ i, Real.cos (Real.pi / 2 * x i) = 0
        from hP)
      have h1 := Real.sin_sq_add_cos_sq (Real.pi / 2 * x i)
      rw [hi] at h1
      have h2 : |Real.sin (Real.pi / 2 * x i)| = 1 := by
        have : |Real.sin (Real.pi / 2 * x i)| ^ 2 = 1 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg (Real.sin (Real.pi / 2 * x i))]
      have h3 : ‖sv n x i‖ ≤ ‖sv n x‖ := norm_le_pi_norm (sv n x) i
      have h4 : ‖sv n x i‖ = 1 := by simpa [sv, Real.norm_eq_abs] using h2
      exact le_antisymm (Mm_le_one n x) (h4 ▸ h3)
    have hw : ww n x = 0 := by unfold ww; rw [hP, Real.sign_zero, mul_zero]
    rw [hw, hM]; simp
  · have hM := Mm_lt_one n x (Pp_ne n x hP)
    have hs : |Real.sign (Pp n x)| = 1 := by
      rcases lt_or_gt_of_ne hP with h | h
      · rw [Real.sign_of_neg h]; simp
      · rw [Real.sign_of_pos h]; simp
    unfold ww
    rw [abs_mul, hs, mul_one, abs_of_pos (by linarith)]
    ring

lemma continuous_coord (n : ℕ) (i : Fin n) : Continuous (fun x : EE n => x i) :=
  (EuclideanSpace.proj i : EE n →L[ℝ] ℝ).continuous

lemma sv_cont (n : ℕ) : Continuous (sv n) :=
  continuous_pi fun i => Real.continuous_sin.comp (continuous_const.mul (continuous_coord n i))

lemma Mm_cont (n : ℕ) : Continuous (Mm n) := continuous_norm.comp (sv_cont n)

lemma Pp_cont (n : ℕ) : Continuous (Pp n) :=
  continuous_finsetProd _ fun i _ =>
    Real.continuous_cos.comp (continuous_const.mul (continuous_coord n i))

lemma ww_zero (n : ℕ) (x : EE n) (h : Pp n x = 0) : ww n x = 0 := by
  unfold ww; rw [h, Real.sign_zero, mul_zero]

lemma ww_cont (n : ℕ) : Continuous (ww n) := by
  rw [continuous_iff_continuousAt]
  intro x0
  have hc : Continuous (fun x => 1 - Mm n x) := continuous_const.sub (Mm_cont n)
  by_cases h0 : Pp n x0 = 0
  · have hw := ww_zero n x0 h0
    have hM : Mm n x0 = 1 := by
      have := Mm_add_abs n x0
      rw [hw] at this
      simpa using this
    unfold ContinuousAt
    rw [hw]
    refine squeeze_zero_norm (a := fun x => 1 - Mm n x) (fun x => ?_) ?_
    · have hs : |Real.sign (Pp n x)| ≤ 1 := by
        rcases lt_trichotomy (Pp n x) 0 with h | h | h
        · rw [Real.sign_of_neg h]; simp
        · rw [h, Real.sign_zero]; simp
        · rw [Real.sign_of_pos h]; simp
      have hM1 := Mm_le_one n x
      rw [Real.norm_eq_abs, ww, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Mm n x)]
      calc (1 - Mm n x) * |Real.sign (Pp n x)| ≤ (1 - Mm n x) * 1 :=
            mul_le_mul_of_nonneg_left hs (by linarith)
        _ = 1 - Mm n x := mul_one _
    · have := hc.tendsto x0
      simpa [hM] using this
  · rcases lt_or_gt_of_ne h0 with h | h
    · have hev : ∀ᶠ x in nhds x0, Pp n x < 0 :=
        (Pp_cont n).continuousAt.eventually (gt_mem_nhds h)
      have : ContinuousAt (fun x => (1 - Mm n x) * (-1)) x0 :=
        (hc.mul continuous_const).continuousAt
      refine this.congr ?_
      filter_upwards [hev] with x hx
      simp [ww, Real.sign_of_neg hx]
    · have hev : ∀ᶠ x in nhds x0, 0 < Pp n x :=
        (Pp_cont n).continuousAt.eventually (lt_mem_nhds h)
      have : ContinuousAt (fun x => (1 - Mm n x) * 1) x0 :=
        (hc.mul continuous_const).continuousAt
      refine this.congr ?_
      filter_upwards [hev] with x hx
      simp [ww, Real.sign_of_pos hx]

noncomputable def vec (n : ℕ) (x : EE n) : EE (n + 1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (sv n x) (ww n x))

lemma vec_castSucc (n : ℕ) (x : EE n) (i : Fin n) : vec n x (Fin.castSucc i) = sv n x i := by
  simp [vec]

lemma vec_last (n : ℕ) (x : EE n) : vec n x (Fin.last n) = ww n x := by
  simp [vec]

lemma vec_cont (n : ℕ) : Continuous (vec n) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp (continuous_pi fun j => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact (ww_cont n).congr fun a => (vec_last n a).symm
  · exact ((continuous_apply i).comp (sv_cont n)).congr fun a => (vec_castSucc n a i).symm

lemma vec_ne (n : ℕ) (x : EE n) : vec n x ≠ 0 := by
  intro h
  have h1 : ∀ i, sv n x i = 0 := fun i => by
    have := congrArg (fun v : EE (n + 1) => v (Fin.castSucc i)) h
    simpa [vec_castSucc] using this
  have h2 : ww n x = 0 := by
    have := congrArg (fun v : EE (n + 1) => v (Fin.last n)) h
    simpa [vec_last] using this
  have h3 : Mm n x = 0 := by
    unfold Mm
    have : sv n x = 0 := funext h1
    rw [this]; simp
  have := Mm_add_abs n x
  rw [h2, h3] at this
  simp at this

noncomputable def Psi (n : ℕ) (x : EE n) : Metric.sphere (0 : EE (n + 1)) 1 :=
  ⟨(‖vec n x‖)⁻¹ • vec n x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vec_ne n x))⟩

lemma Psi_cont (n : ℕ) : Continuous (Psi n) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_norm.comp (vec_cont n)).inv₀ fun x => norm_ne_zero_iff.mpr (vec_ne n x)).smul
    (vec_cont n)

lemma vec_gam (n : ℕ) {g : EE n ≃ᵢ EE n} (hg : g ∈ Gam n) (x : EE n) : vec n (g x) = vec n x := by
  have h1 := sv_gam n hg x
  have h2 := ww_gam n hg x
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [vec_last, vec_last, h2]
  · rw [vec_castSucc, vec_castSucc, h1]

lemma Psi_gam (n : ℕ) {g : EE n ≃ᵢ EE n} (hg : g ∈ Gam n) (x : EE n) : Psi n (g x) = Psi n x := by
  apply Subtype.ext
  simp only [Psi, vec_gam n hg]

lemma Pp_gequiv (n : ℕ) (p : Par n) (x : EE n) :
    Pp n (gequiv n p x) = eps (∑ i, p.1 i) * Pp n x := by
  simp only [Pp, gequiv_apply, cos_gco, Finset.prod_mul_distrib, prod_eps]

lemma coord_exists (a b : ℝ) (h : Real.sin (Real.pi / 2 * a) = Real.sin (Real.pi / 2 * b)) :
    ∃ (σ : ZMod 2) (k : ℤ), b = gco σ k a := by
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp h
  · refine ⟨0, k, ?_⟩
    unfold gco
    rw [if_pos rfl]
    have : Real.pi / 2 * b = Real.pi / 2 * (a + 4 * k) := by rw [hk]; ring
    have h2 := mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) this
    exact h2
  · refine ⟨1, k, ?_⟩
    unfold gco
    rw [if_neg (by decide)]
    have : Real.pi / 2 * b = Real.pi / 2 * (4 * k + 2 - a) := by rw [hk]; ring
    exact mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) this

lemma flip_exists (a : ℝ) (h : Real.cos (Real.pi / 2 * a) = 0) (σ : ZMod 2) (k : ℤ) :
    ∃ k' : ℤ, gco (σ + 1) k' a = gco σ k a := by
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp h
  have ha : a = 2 * m + 1 := by
    have : Real.pi / 2 * a = Real.pi / 2 * (2 * m + 1) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity : Real.pi / 2 ≠ 0) this
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz σ with rfl | rfl
  · refine ⟨m + k, ?_⟩
    unfold gco
    simp only [zero_add, one_ne_zero, if_false, if_true]
    rw [ha]; push_cast; ring
  · refine ⟨k - m, ?_⟩
    unfold gco
    simp only [h11, if_true, one_ne_zero, if_false]
    rw [ha]; push_cast; ring

lemma ww_nonneg (n : ℕ) (x : EE n) (h : 0 ≤ Pp n x) : ww n x = 1 - Mm n x := by
  rcases h.lt_or_eq with h | h
  · unfold ww; rw [Real.sign_of_pos h, mul_one]
  · have h0 : ww n x = 0 := ww_zero n x h.symm
    have := Mm_add_abs n x
    rw [h0] at this
    rw [h0]; simp at this; linarith

lemma ww_nonpos (n : ℕ) (x : EE n) (h : Pp n x ≤ 0) : ww n x = -(1 - Mm n x) := by
  rcases h.lt_or_eq with h | h
  · unfold ww; rw [Real.sign_of_neg h]; ring
  · have h0 : ww n x = 0 := ww_zero n x h
    have := Mm_add_abs n x
    rw [h0] at this
    rw [h0]; simp at this; linarith

lemma vec_eq_of_Psi (n : ℕ) (x y : EE n) (h : Psi n x = Psi n y) : vec n x = vec n y := by
  have h1 : (‖vec n x‖)⁻¹ • vec n x = (‖vec n y‖)⁻¹ • vec n y := congrArg Subtype.val h
  have hx : 0 < ‖vec n x‖ := norm_pos_iff.mpr (vec_ne n x)
  have hy : 0 < ‖vec n y‖ := norm_pos_iff.mpr (vec_ne n y)
  set t : ℝ := ‖vec n x‖ / ‖vec n y‖ with ht
  have htpos : 0 < t := div_pos hx hy
  have h2 : vec n x = t • vec n y := by
    have := congrArg (fun v => ‖vec n x‖ • v) h1
    simp only [smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at this
    rw [this, ht, div_eq_mul_inv]
  have hs : sv n x = t • sv n y := by
    funext i
    have := congrArg (fun v : EE (n + 1) => v (Fin.castSucc i)) h2
    simpa [vec_castSucc] using this
  have hw : ww n x = t * ww n y := by
    have := congrArg (fun v : EE (n + 1) => v (Fin.last n)) h2
    simpa [vec_last] using this
  have hM : Mm n x = t * Mm n y := by
    unfold Mm; rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have h3 : t = 1 := by
    have := Mm_add_abs n x
    have h4 := Mm_add_abs n y
    rw [hM, hw, abs_mul, abs_of_pos htpos] at this
    nlinarith
  rw [h2, h3, one_smul]

lemma Psi_inj (n : ℕ) (x y : EE n) (h : Psi n x = Psi n y) : ∃ g ∈ Gam n, g x = y := by
  have hv := vec_eq_of_Psi n x y h
  have hs : ∀ i, sv n x i = sv n y i := fun i => by
    have := congrArg (fun v : EE (n + 1) => v (Fin.castSucc i)) hv
    simpa [vec_castSucc] using this
  have hw : ww n x = ww n y := by
    have := congrArg (fun v : EE (n + 1) => v (Fin.last n)) hv
    simpa [vec_last] using this
  have hex : ∀ i, ∃ (σ : ZMod 2) (k : ℤ), y i = gco σ k (x i) := fun i =>
    coord_exists (x i) (y i) (hs i)
  choose σ k hσk using hex
  have hy : y = gequiv n (σ, k) x := by
    ext i
    exact hσk i
  have hMM : Mm n x = Mm n y := by
    unfold Mm
    have : sv n x = sv n y := funext hs
    rw [this]
  by_cases hS : ∑ i, σ i = 0
  · exact ⟨gequiv n (σ, k), ⟨(σ, k), hS, rfl⟩, hy.symm⟩
  · -- odd parity: then Pp x = 0
    have hS1 : ∑ i, σ i = 1 := by
      have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact (hz _).resolve_left hS
    have hPy : Pp n y = - Pp n x := by
      rw [hy, Pp_gequiv]
      simp [hS1, eps]
    have hP0 : Pp n x = 0 := by
      by_contra hne
      have hlt := Mm_lt_one n x (Pp_ne n x hne)
      have hsg : Real.sign (Pp n y) = - Real.sign (Pp n x) := by
        rw [hPy]
        rcases lt_or_gt_of_ne hne with h1 | h1
        · rw [Real.sign_of_neg h1, Real.sign_of_pos (by linarith)]
          norm_num
        · rw [Real.sign_of_pos h1, Real.sign_of_neg (by linarith)]
      have h5 : ww n y = - ww n x := by
        unfold ww; rw [← hMM, hsg]; ring
      have h6 : ww n x = 0 := by linarith
      have h7 : ww n x = 0 → False := by
        intro h0
        unfold ww at h0
        rcases mul_eq_zero.mp h0 with h8 | h8
        · linarith
        · rcases lt_or_gt_of_ne hne with h1 | h1
          · rw [Real.sign_of_neg h1] at h8; norm_num at h8
          · rw [Real.sign_of_pos h1] at h8; norm_num at h8
      exact h7 h6
    obtain ⟨i0, -, hi0⟩ := Finset.prod_eq_zero_iff.mp (show ∏ i, Real.cos (Real.pi / 2 * x i) = 0
      from hP0)
    obtain ⟨k', hk'⟩ := flip_exists (x i0) hi0 (σ i0) (k i0)
    refine ⟨gequiv n (fun i => σ i + if i = i0 then 1 else 0,
        fun i => if i = i0 then k' else k i), ⟨_, ?_, rfl⟩, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hS1]
      decide
    · ext i
      rw [gequiv_apply]
      by_cases hi : i = i0
      · subst hi
        simp only [if_true]
        rw [hk', ← hσk]
      · simp only [if_neg hi, add_zero]
        exact (hσk i).symm

lemma sv_gequiv (n : ℕ) (p : Par n) (x : EE n) : sv n (gequiv n p x) = sv n x := by
  funext i
  simp only [sv, gequiv_apply, sin_gco]

lemma Psi_surj (n : ℕ) (hn : 0 < n) (u : Metric.sphere (0 : EE (n + 1)) 1) :
    ∃ x : EE n, Psi n x = u := by
  have hu : ‖(u : EE (n + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  set s' : Fin n → ℝ := fun i => (u : EE (n + 1)) (Fin.castSucc i) with hs'
  set w' : ℝ := (u : EE (n + 1)) (Fin.last n) with hw'
  set ρ : ℝ := ‖s'‖ + |w'| with hρdef
  have hρ : 0 < ρ := by
    by_contra hle
    have h0 : ρ = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hs0 : ‖s'‖ = 0 := by
      have := norm_nonneg s'
      have := abs_nonneg w'
      linarith
    have hw0 : |w'| = 0 := by
      have := norm_nonneg s'
      have := abs_nonneg w'
      linarith
    have : (u : EE (n + 1)) = 0 := by
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using abs_eq_zero.mp hw0
      · have := congrFun (norm_eq_zero.mp hs0) i
        simpa [hs'] using this
    rw [this] at hu
    simp at hu
  have hρ0 : ρ ≠ 0 := hρ.ne'
  set a : Fin n → ℝ := fun i => s' i / ρ with ha
  have hab : ∀ i, -1 ≤ a i ∧ a i ≤ 1 := fun i => by
    have h1 : |s' i| ≤ ‖s'‖ := by
      have := norm_le_pi_norm s' i
      rwa [Real.norm_eq_abs] at this
    have h2 : |s' i| ≤ ρ := by
      have := abs_nonneg w'
      linarith
    have h3 : |a i| ≤ 1 := by
      rw [ha]
      simp only [abs_div, abs_of_pos hρ]
      rw [div_le_one hρ]; exact h2
    exact abs_le.mp h3
  let x0 : EE n := WithLp.toLp 2 (fun i => (2 / Real.pi) * Real.arcsin (a i))
  have hx0 : ∀ i, Real.pi / 2 * x0 i = Real.arcsin (a i) := fun i => by
    show Real.pi / 2 * ((2 / Real.pi) * Real.arcsin (a i)) = _
    field_simp
  have hsv0 : sv n x0 = a := by
    funext i
    simp only [sv, hx0, Real.sin_arcsin (hab i).1 (hab i).2]
  have hP0 : 0 ≤ Pp n x0 := by
    unfold Pp
    exact Finset.prod_nonneg fun i _ => by rw [hx0]; exact Real.cos_arcsin_nonneg _
  have hMa : ‖a‖ = ‖s'‖ / ρ := by
    have : a = ρ⁻¹ • s' := by
      funext i; simp [ha, div_eq_inv_mul]
    rw [this, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_eq_div]
  -- the point x with the right sign
  have hx : ∃ x : EE n, sv n x = a ∧ (0 ≤ w' → 0 ≤ Pp n x) ∧ (w' < 0 → Pp n x ≤ 0) := by
    by_cases hw : 0 ≤ w'
    · exact ⟨x0, hsv0, fun _ => hP0, fun h => absurd h (not_lt.mpr hw)⟩
    · refine ⟨gequiv n (fun i => if i = ⟨0, hn⟩ then 1 else 0, 0) x0, ?_, fun h => absurd h hw,
        fun _ => ?_⟩
      · rw [sv_gequiv, hsv0]
      · rw [Pp_gequiv]
        have : ∑ i : Fin n, (if i = (⟨0, hn⟩ : Fin n) then (1 : ZMod 2) else 0) = 1 := by
          simp
        simp only [this, eps]
        have h1 : (1 : ZMod 2) ≠ 0 := by decide
        rw [if_neg h1]
        linarith
  obtain ⟨x, hxs, hx1, hx2⟩ := hx
  have hMx : Mm n x = ‖s'‖ / ρ := by
    unfold Mm
    rw [hxs, hMa]
  have h1 : 1 - ‖s'‖ / ρ = ρ⁻¹ * |w'| := by
    field_simp
    rw [hρdef]
    ring
  have hww : ww n x = ρ⁻¹ * w' := by
    by_cases hw : 0 ≤ w'
    · rw [ww_nonneg n x (hx1 hw), hMx, h1, abs_of_nonneg hw]
    · push Not at hw
      rw [ww_nonpos n x (hx2 hw), hMx, h1, abs_of_neg hw]
      ring
  have hvec : vec n x = ρ⁻¹ • (u : EE (n + 1)) := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [vec_last, hww]
      simp [hw']
    · rw [vec_castSucc, hxs]
      simp [ha, hs', div_eq_inv_mul]
  refine ⟨x, Subtype.ext ?_⟩
  show (‖vec n x‖)⁻¹ • vec n x = u
  have hn1 : ‖vec n x‖ = ρ⁻¹ := by
    rw [hvec, norm_smul, hu, mul_one, norm_inv, Real.norm_eq_abs, abs_of_pos hρ]
  rw [hn1, hvec, inv_inv, smul_smul, mul_inv_cancel₀ hρ0, one_smul]

lemma compact_quot (n : ℕ) :
    CompactSpace (Quot (fun x y : EE n => ∃ g ∈ Gam n, g x = y)) := by
  let D : Set (EE n) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin n => Set.Icc (-1 : ℝ) 3)
  have hD : IsCompact D :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let f : D → Quot (fun x y : EE n => ∃ g ∈ Gam n, g x = y) := fun x => Quot.mk _ x.1
  have hf : Continuous f := continuous_quot_mk.comp continuous_subtype_val
  refine Function.Surjective.compactSpace hf ?_
  intro q
  induction q using Quot.ind with
  | mk x =>
    let k : Fin n → ℤ := fun i => -⌊(x i + 1) / 4⌋
    have hg : gequiv n (0, k) ∈ Gam n := ⟨(0, k), by simp, rfl⟩
    have hmem : gequiv n (0, k) x ∈ D := by
      refine ⟨(gequiv n (0, k) x).ofLp, fun i _ => ?_, rfl⟩
      have h1 := Int.floor_le ((x i + 1) / 4)
      have h2 := Int.lt_floor_add_one ((x i + 1) / 4)
      have h3 : (gequiv n (0, k) x).ofLp i = x i + 4 * (k i : ℝ) := by
        rw [show (gequiv n (0, k) x).ofLp i = gequiv n (0, k) x i from rfl, gequiv_apply]
        simp [gco]
      rw [h3]
      simp only [k, Int.cast_neg]
      constructor <;> linarith
    exact ⟨⟨_, hmem⟩, (Quot.sound ⟨_, hg, rfl⟩).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_320243.main := by
  intro n hn
  have hn0 : 0 < n := by omega
  refine ⟨Gam n, gam_finite n, ?_⟩
  let F : Quot (fun x y : EE n => ∃ g ∈ Gam n, g x = y) → Metric.sphere (0 : EE (n + 1)) 1 :=
    Quot.lift (Psi n) (by rintro a b ⟨g, hg, rfl⟩; exact (Psi_gam n hg a).symm)
  have hFc : Continuous F := continuous_quot_lift _ (Psi_cont n)
  have hbij : Function.Bijective F := by
    constructor
    · intro p q hpq
      induction p using Quot.ind with
      | mk a =>
        induction q using Quot.ind with
        | mk b =>
          obtain ⟨g, hg, hgab⟩ := Psi_inj n a b hpq
          exact Quot.sound ⟨g, hg, hgab⟩
    · intro u
      obtain ⟨x, hx⟩ := Psi_surj n hn0 u
      exact ⟨Quot.mk _ x, hx⟩
  have := compact_quot n
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij) hFc⟩
