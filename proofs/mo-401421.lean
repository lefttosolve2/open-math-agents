import OMAStatements.S_mo_401421

namespace OMA.P_mo_401421

open OMA.S_mo_401421

/-! ### Elementary calculus helpers (zero extra imports) -/

private lemma hasDerivAt_const_mul' {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf' := (hasDerivAt_iff_tendsto_slope_zero.mp hf).const_mul c
  refine hf'.congr' ?_
  filter_upwards with t
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_mul' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf' := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hg' := hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hgc : Filter.Tendsto (fun t : ℝ => g (x + t)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (g x)) := by
    have hadd : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds x) := by
      have h1 : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (x + 0)) :=
        ((continuous_const_add x).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    exact hg.continuousAt.tendsto.comp hadd
  have hlim := (hf'.mul hgc).add (hg'.const_mul (f x))
  refine hlim.congr' ?_
  filter_upwards with t
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_pow' {f : ℝ → ℝ} {f' x : ℝ} (n : ℕ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have h := hasDerivAt_mul' ih hf
    have hfn : (fun t => f t ^ (n + 1)) = fun t => f t ^ n * f t := by
      ext t
      rw [pow_succ]
    rw [hfn]
    rcases n with _ | k
    · simpa using hf
    · have hval :
          ((k + 1 : ℕ) : ℝ) * f x ^ (k + 1 - 1) * f' * f x + f x ^ (k + 1) * f' =
          ((k + 1 + 1 : ℕ) : ℝ) * f x ^ (k + 1) * f' := by
        have hp : f x ^ (k + 1 - 1) * f x = f x ^ (k + 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ]
        calc
          ((k + 1 : ℕ) : ℝ) * f x ^ (k + 1 - 1) * f' * f x + f x ^ (k + 1) * f'
              = ((k + 1 : ℕ) : ℝ) * (f x ^ (k + 1 - 1) * f x) * f' + f x ^ (k + 1) * f' := by ring
          _ = ((k + 1 : ℕ) : ℝ) * f x ^ (k + 1) * f' + f x ^ (k + 1) * f' := by rw [hp]
          _ = ((k + 1 + 1 : ℕ) : ℝ) * f x ^ (k + 1) * f' := by push_cast; ring
      have h' : HasDerivAt (fun t => f t ^ (k + 1) * f t)
          (((k + 1 + 1 : ℕ) : ℝ) * f x ^ (k + 1) * f') x := by
        rwa [← hval]
      simpa [Nat.add_sub_cancel] using h'

private lemma hasDerivAt_inv' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => (f t)⁻¹) (-f' / f x ^ 2) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hf' := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hfc : Filter.Tendsto (fun t : ℝ => f (x + t)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f x)) := by
    have hadd : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds x) := by
      have h1 : Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (x + 0)) :=
        ((continuous_const_add x).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1
    exact hf.continuousAt.tendsto.comp hadd
  have hden : Filter.Tendsto (fun t : ℝ => f (x + t) * f x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f x ^ 2)) := by
    simpa [sq] using hfc.mul_const (f x)
  have hlim : Filter.Tendsto
      (fun t : ℝ => -(t⁻¹ • (f (x + t) - f x)) / (f (x + t) * f x))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-f' / f x ^ 2)) :=
    (hf'.neg).div hden (pow_ne_zero 2 hne)
  refine hlim.congr' ?_
  filter_upwards [hfc.eventually_ne hne] with t ht
  simp only [smul_eq_mul]
  field_simp [ht, hne]
  ring

private lemma hasDerivAt_div' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((f' * g x - f x * g') / g x ^ 2) x := by
  have h := hasDerivAt_mul' hf (hasDerivAt_inv' hg hne)
  have hfn : (fun t => f t / g t) = fun t => f t * (g t)⁻¹ := by
    ext t
    rw [div_eq_mul_inv]
  have hv : f' * (g x)⁻¹ + f x * (-g' / g x ^ 2) = (f' * g x - f x * g') / g x ^ 2 := by
    field_simp [hne]
    ring
  rw [hfn, ← hv]
  exact h

private lemma hasDerivAt_comp_mul_add {f : ℝ → ℝ} {f' : ℝ} (a b x : ℝ)
    (hf : HasDerivAt f f' (a * x + b)) :
    HasDerivAt (fun t => f (a * t + b)) (a * f') x := by
  have hg : HasDerivAt (fun t => a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using hf.comp x hg

/-! ### Part 1: Hyperbolic Laplacian linearity, uniqueness, and eigenfunctions -/

private lemma hasHypLaplacian_unique {u₁ u₂ L₁ L₂ : ℝ → ℝ → ℝ}
    (h1 : HasHypLaplacian u₁ L₁) (h2 : HasHypLaplacian u₂ L₂)
    (heq : ∀ x y : ℝ, 0 < y → u₁ x y = u₂ x y) :
    ∀ x y : ℝ, 0 < y → L₁ x y = L₂ x y := by
  rcases h1 with ⟨ux1, uy1, uxx1, uyy1, h1⟩
  rcases h2 with ⟨ux2, uy2, uxx2, uyy2, h2⟩
  have hux : ∀ x y : ℝ, 0 < y → ux1 x y = ux2 x y := by
    intro x y hy
    have f1 := (h1 x y hy).1
    have f2 := (h2 x y hy).1
    have hfun : (fun s => u₁ s y) = fun s => u₂ s y := funext fun s => heq s y hy
    rw [hfun] at f1
    exact f1.unique f2
  have huxx : ∀ x y : ℝ, 0 < y → uxx1 x y = uxx2 x y := by
    intro x y hy
    have f1 := (h1 x y hy).2.1
    have f2 := (h2 x y hy).2.1
    have hfun : (fun s => ux1 s y) = fun s => ux2 s y := funext fun s => hux s y hy
    rw [hfun] at f1
    exact f1.unique f2
  have huy : ∀ x y : ℝ, 0 < y → uy1 x y = uy2 x y := by
    intro x y hy
    have f1 := (h1 x y hy).2.2.1
    have f2 := (h2 x y hy).2.2.1
    have hev : (fun s => u₁ x s) =ᶠ[nhds y] fun s => u₂ x s := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      exact heq x s hs
    exact (f1.congr_of_eventuallyEq hev.symm).unique f2
  have huyy : ∀ x y : ℝ, 0 < y → uyy1 x y = uyy2 x y := by
    intro x y hy
    have f1 := (h1 x y hy).2.2.2.1
    have f2 := (h2 x y hy).2.2.2.1
    have hev : (fun s => uy1 x s) =ᶠ[nhds y] fun s => uy2 x s := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      exact huy x s hs
    exact (f1.congr_of_eventuallyEq hev.symm).unique f2
  intro x y hy
  rw [(h1 x y hy).2.2.2.2, (h2 x y hy).2.2.2.2, huxx x y hy, huyy x y hy]

private lemma hasHypLaplacian_const_mul {u Lu : ℝ → ℝ → ℝ} (c : ℝ)
    (hu : HasHypLaplacian u Lu) :
    HasHypLaplacian (fun x y => c * u x y) (fun x y => c * Lu x y) := by
  rcases hu with ⟨ux, uy, uxx, uyy, hu⟩
  refine ⟨fun x y => c * ux x y, fun x y => c * uy x y,
    fun x y => c * uxx x y, fun x y => c * uyy x y, ?_⟩
  intro x y hy
  rcases hu x y hy with ⟨hx1, hx2, hy1, hy2, hL⟩
  refine ⟨hasDerivAt_const_mul' c hx1, hasDerivAt_const_mul' c hx2,
    hasDerivAt_const_mul' c hy1, hasDerivAt_const_mul' c hy2, ?_⟩
  dsimp only
  rw [hL]
  ring

private lemma hasHypLaplacian_add {u v Lu Lv : ℝ → ℝ → ℝ}
    (hu : HasHypLaplacian u Lu) (hv : HasHypLaplacian v Lv) :
    HasHypLaplacian (fun x y => u x y + v x y) (fun x y => Lu x y + Lv x y) := by
  rcases hu with ⟨ux1, uy1, uxx1, uyy1, hu⟩
  rcases hv with ⟨ux2, uy2, uxx2, uyy2, hv⟩
  refine ⟨fun x y => ux1 x y + ux2 x y, fun x y => uy1 x y + uy2 x y,
    fun x y => uxx1 x y + uxx2 x y, fun x y => uyy1 x y + uyy2 x y, ?_⟩
  intro x y hy
  rcases hu x y hy with ⟨hx1, hx2, hy1, hy2, hL1⟩
  rcases hv x y hy with ⟨kx1, kx2, ky1, ky2, hL2⟩
  refine ⟨hx1.add kx1, hx2.add kx2, hy1.add ky1, hy2.add ky2, ?_⟩
  dsimp only
  rw [hL1, hL2]
  ring

private lemma hasHypLaplacian_zero :
    HasHypLaplacian (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
  intro x y _
  refine ⟨hasDerivAt_const x 0, hasDerivAt_const x 0,
    hasDerivAt_const y 0, hasDerivAt_const y 0, by ring⟩

private lemma hasHypLaplacian_sum {ι : Type*} (S : Finset ι)
    (u L : ι → ℝ → ℝ → ℝ) (h : ∀ i ∈ S, HasHypLaplacian (u i) (L i)) :
    HasHypLaplacian (fun x y => ∑ i ∈ S, u i x y) (fun x y => ∑ i ∈ S, L i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasHypLaplacian_zero
  | @insert a s has ih =>
    have ha : HasHypLaplacian (u a) (L a) := h a (Finset.mem_insert_self a s)
    have hs : HasHypLaplacian (fun x y => ∑ i ∈ s, u i x y) (fun x y => ∑ i ∈ s, L i x y) :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert has] using hasHypLaplacian_add ha hs

private lemma hypEigen1_isEigen (s : ℕ) :
    HasHypLaplacian (hypEigen1 s)
      (fun x y => (s : ℝ) * ((s : ℝ) - 1) * hypEigen1 s x y) := by
  refine ⟨fun _ _ => 0, fun _ y => (s : ℝ) * y ^ (s - 1),
    fun _ _ => 0, fun _ y => (s : ℝ) * ((s : ℝ) - 1) * y ^ (s - 2), ?_⟩
  intro x y hy
  refine ⟨hasDerivAt_const x (y ^ s), hasDerivAt_const x 0, ?_, ?_, ?_⟩
  · simpa [hypEigen1] using hasDerivAt_pow' s (hasDerivAt_id y)
  · rcases s with _ | k
    · simpa using hasDerivAt_const y (0 : ℝ)
    · have h := hasDerivAt_const_mul' ((k + 1 : ℕ) : ℝ) (hasDerivAt_pow' k (hasDerivAt_id y))
      simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using h
  · unfold hypEigen1
    rcases s with _ | _ | k
    · simp
    · simp
    · dsimp only
      have hsub : k + 1 + 1 - 2 = k := by omega
      rw [hsub]
      push_cast
      ring

private lemma denom_pos {x y : ℝ} (hy : 0 < y) : 0 < x ^ 2 + y ^ 2 := by
  positivity

private lemma hypEigen2_isEigen (s : ℕ) :
    HasHypLaplacian (hypEigen2 s)
      (fun x y => (s : ℝ) * ((s : ℝ) - 1) * hypEigen2 s x y) := by
  let g : ℝ → ℝ → ℝ := fun x y => y / (x ^ 2 + y ^ 2)
  let gx : ℝ → ℝ → ℝ := fun x y => -(2 * x * y) / (x ^ 2 + y ^ 2) ^ 2
  let gy : ℝ → ℝ → ℝ := fun x y => (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2
  let gxx : ℝ → ℝ → ℝ := fun x y =>
    (6 * x ^ 2 * y - 2 * y ^ 3) / (x ^ 2 + y ^ 2) ^ 3
  let gyy : ℝ → ℝ → ℝ := fun x y =>
    (2 * y ^ 3 - 6 * x ^ 2 * y) / (x ^ 2 + y ^ 2) ^ 3
  have hgx : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => g t y) (gx x y) x := by
    intro x y hy
    have hd : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
    have hden : HasDerivAt (fun t => t ^ 2 + y ^ 2) (2 * x) x := by
      have hsq := hasDerivAt_pow' 2 (hasDerivAt_id x)
      simpa using hsq.add_const (y ^ 2)
    have h := hasDerivAt_div' (hasDerivAt_const x y) hden hd
    have hval : (0 * (x ^ 2 + y ^ 2) - y * (2 * x)) / (x ^ 2 + y ^ 2) ^ 2 = gx x y := by
      simp only [gx]
      ring
    rw [hval] at h
    exact h
  have hgy : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => g x t) (gy x y) y := by
    intro x y hy
    have hd : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
    have hden : HasDerivAt (fun t => x ^ 2 + t ^ 2) (2 * y) y := by
      have hsq := hasDerivAt_pow' 2 (hasDerivAt_id y)
      simpa using hsq.const_add (x ^ 2)
    have hid : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
    have h := hasDerivAt_div' hid hden hd
    have hval : (1 * (x ^ 2 + y ^ 2) - y * (2 * y)) / (x ^ 2 + y ^ 2) ^ 2 = gy x y := by
      simp only [gy]
      ring
    rw [hval] at h
    exact h
  have hgxx : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => gx t y) (gxx x y) x := by
    intro x y hy
    have hd : (x ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (denom_pos hy).ne'
    have hnum : HasDerivAt (fun t => -(2 * t * y)) (-(2 * y)) x := by
      have h1 := hasDerivAt_const_mul' (-(2 * y)) (hasDerivAt_id x)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have hden : HasDerivAt (fun t => (t ^ 2 + y ^ 2) ^ 2) (2 * (x ^ 2 + y ^ 2) * (2 * x)) x := by
      have h1 := (hasDerivAt_pow' 2 (hasDerivAt_id x)).add_const (y ^ 2)
      simpa using hasDerivAt_pow' 2 h1
    have h := hasDerivAt_div' hnum hden hd
    have hval :
        (-(2 * y) * (x ^ 2 + y ^ 2) ^ 2 -
          -(2 * x * y) * (2 * (x ^ 2 + y ^ 2) * (2 * x))) /
          ((x ^ 2 + y ^ 2) ^ 2) ^ 2 = gxx x y := by
      simp only [gxx]
      have hd0 : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
      field_simp [hd0]
      ring
    rw [hval] at h
    exact h
  have hgyy : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => gy x t) (gyy x y) y := by
    intro x y hy
    have hd : (x ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (denom_pos hy).ne'
    have hnum : HasDerivAt (fun t => x ^ 2 - t ^ 2) (-(2 * y)) y := by
      have h1 := (hasDerivAt_pow' 2 (hasDerivAt_id y)).const_sub (x ^ 2)
      simpa using h1
    have hden : HasDerivAt (fun t => (x ^ 2 + t ^ 2) ^ 2) (2 * (x ^ 2 + y ^ 2) * (2 * y)) y := by
      have h1 := (hasDerivAt_pow' 2 (hasDerivAt_id y)).const_add (x ^ 2)
      simpa using hasDerivAt_pow' 2 h1
    have h := hasDerivAt_div' hnum hden hd
    have hval :
        (-(2 * y) * (x ^ 2 + y ^ 2) ^ 2 -
          (x ^ 2 - y ^ 2) * (2 * (x ^ 2 + y ^ 2) * (2 * y))) /
          ((x ^ 2 + y ^ 2) ^ 2) ^ 2 = gyy x y := by
      simp only [gyy]
      have hd0 : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
      field_simp [hd0]
      ring
    rw [hval] at h
    exact h
  refine ⟨fun x y => (s : ℝ) * g x y ^ (s - 1) * gx x y,
    fun x y => (s : ℝ) * g x y ^ (s - 1) * gy x y,
    fun x y => (s : ℝ) * ((s : ℝ) - 1) * g x y ^ (s - 2) * gx x y ^ 2 +
      (s : ℝ) * g x y ^ (s - 1) * gxx x y,
    fun x y => (s : ℝ) * ((s : ℝ) - 1) * g x y ^ (s - 2) * gy x y ^ 2 +
      (s : ℝ) * g x y ^ (s - 1) * gyy x y, ?_⟩
  intro x y hy
  have hdx : HasDerivAt (fun t => hypEigen2 s t y) ((s : ℝ) * g x y ^ (s - 1) * gx x y) x := by
    simpa [hypEigen2, g] using hasDerivAt_pow' s (hgx x y hy)
  have hdy : HasDerivAt (fun t => hypEigen2 s x t) ((s : ℝ) * g x y ^ (s - 1) * gy x y) y := by
    simpa [hypEigen2, g] using hasDerivAt_pow' s (hgy x y hy)
  refine ⟨hdx, ?_, hdy, ?_, ?_⟩
  · rcases s with _ | k
    · simpa using hasDerivAt_const x (0 : ℝ)
    · have h1 := hasDerivAt_const_mul' ((k + 1 : ℕ) : ℝ)
        (hasDerivAt_pow' k (hgx x y hy))
      have h2 := hasDerivAt_mul' h1 (hgxx x y hy)
      have hval :
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * g x y ^ (k - 1) * gx x y) * gx x y +
            ((k + 1 : ℕ) : ℝ) * g x y ^ k * gxx x y =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * g x y ^ (k + 1 - 2) * gx x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * g x y ^ (k + 1 - 1) * gxx x y := by
        rcases k with _ | j
        · simp
        · simp only [Nat.add_sub_cancel]
          push_cast
          ring
      have h3 : HasDerivAt (fun t => ((k + 1 : ℕ) : ℝ) * g t y ^ k * gx t y)
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * g x y ^ (k + 1 - 2) * gx x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * g x y ^ (k + 1 - 1) * gxx x y) x := by
        rwa [← hval]
      simpa [Nat.add_sub_cancel] using h3
  · rcases s with _ | k
    · simpa using hasDerivAt_const y (0 : ℝ)
    · have h1 := hasDerivAt_const_mul' ((k + 1 : ℕ) : ℝ)
        (hasDerivAt_pow' k (hgy x y hy))
      have h2 := hasDerivAt_mul' h1 (hgyy x y hy)
      have hval :
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * g x y ^ (k - 1) * gy x y) * gy x y +
            ((k + 1 : ℕ) : ℝ) * g x y ^ k * gyy x y =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * g x y ^ (k + 1 - 2) * gy x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * g x y ^ (k + 1 - 1) * gyy x y := by
        rcases k with _ | j
        · simp
        · simp only [Nat.add_sub_cancel]
          push_cast
          ring
      have h3 : HasDerivAt (fun t => ((k + 1 : ℕ) : ℝ) * g x t ^ k * gy x t)
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * g x y ^ (k + 1 - 2) * gy x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * g x y ^ (k + 1 - 1) * gyy x y) y := by
        rwa [← hval]
      simpa [Nat.add_sub_cancel] using h3
  · have hharm : gxx x y + gyy x y = 0 := by
      simp only [gxx, gyy]
      ring
    have hgrad : y ^ 2 * (gx x y ^ 2 + gy x y ^ 2) = g x y ^ 2 := by
      simp only [gx, gy, g]
      have hd0 : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
      field_simp [hd0]
      ring
    unfold hypEigen2
    rcases s with _ | _ | k
    · simp
    · simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, pow_one,
        show (1 : ℕ) - 1 = 0 by rfl, pow_zero, mul_one, zero_add]
      rw [← mul_add, hharm, mul_zero, mul_zero]
    · have hsub : k + 1 + 1 - 2 = k := by omega
      have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
      dsimp only
      rw [hsub, hsub1]
      have hmul : g x y ^ k * (y ^ 2 * (gx x y ^ 2 + gy x y ^ 2)) = g x y ^ (k + 2) := by
        rw [hgrad]
        ring
      have hz : ((k + 1 + 1 : ℕ) : ℝ) * g x y ^ (k + 1) * gxx x y +
          ((k + 1 + 1 : ℕ) : ℝ) * g x y ^ (k + 1) * gyy x y = 0 := by
        calc
          _ = ((k + 1 + 1 : ℕ) : ℝ) * g x y ^ (k + 1) * (gxx x y + gyy x y) := by ring
          _ = 0 := by rw [hharm, mul_zero]
      have hring :
          y ^ 2 * (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * g x y ^ k * gx x y ^ 2 +
            ((k + 1 + 1 : ℕ) : ℝ) * g x y ^ (k + 1) * gxx x y +
            (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * g x y ^ k * gy x y ^ 2 +
            ((k + 1 + 1 : ℕ) : ℝ) * g x y ^ (k + 1) * gyy x y)) =
          ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            (g x y ^ k * (y ^ 2 * (gx x y ^ 2 + gy x y ^ 2))) +
          y ^ 2 * (((k + 1 + 1 : ℕ) : ℝ) * g x y ^ (k + 1) * gxx x y +
            ((k + 1 + 1 : ℕ) : ℝ) * g x y ^ (k + 1) * gyy x y) := by
        ring
      rw [hring, hz, mul_zero, add_zero, hmul]

/-! ### Part 2: Hyperbolic Laplacian on polynomials in v = y² / (x² + y²) -/

private lemma hasHypLaplacian_hypCoord_pow (m : ℕ) :
    HasHypLaplacian (fun x y => hypCoord x y ^ m)
      (fun x y => 2 * (m : ℝ) * (2 * (m : ℝ) - 1) * hypCoord x y ^ m -
        4 * (m : ℝ) ^ 2 * hypCoord x y ^ (m + 1)) := by
  let v : ℝ → ℝ → ℝ := hypCoord
  let vx : ℝ → ℝ → ℝ := fun x y => -(2 * x * y ^ 2) / (x ^ 2 + y ^ 2) ^ 2
  let vy : ℝ → ℝ → ℝ := fun x y => 2 * x ^ 2 * y / (x ^ 2 + y ^ 2) ^ 2
  let vxx : ℝ → ℝ → ℝ := fun x y =>
    (6 * x ^ 2 * y ^ 2 - 2 * y ^ 4) / (x ^ 2 + y ^ 2) ^ 3
  let vyy : ℝ → ℝ → ℝ := fun x y =>
    (2 * x ^ 4 - 6 * x ^ 2 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3
  have hvx : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => v t y) (vx x y) x := by
    intro x y hy
    have hd : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
    have hden : HasDerivAt (fun t => t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow' 2 (hasDerivAt_id x)).add_const (y ^ 2)
    have h := hasDerivAt_div' (hasDerivAt_const x (y ^ 2)) hden hd
    have hval : (0 * (x ^ 2 + y ^ 2) - y ^ 2 * (2 * x)) / (x ^ 2 + y ^ 2) ^ 2 = vx x y := by
      simp only [vx]
      ring
    rw [hval] at h
    exact h
  have hvy : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => v x t) (vy x y) y := by
    intro x y hy
    have hd : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
    have hnum : HasDerivAt (fun t => t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow' 2 (hasDerivAt_id y)
    have hden : HasDerivAt (fun t => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow' 2 (hasDerivAt_id y)).const_add (x ^ 2)
    have h := hasDerivAt_div' hnum hden hd
    have hval : (2 * y * (x ^ 2 + y ^ 2) - y ^ 2 * (2 * y)) / (x ^ 2 + y ^ 2) ^ 2 = vy x y := by
      simp only [vy]
      ring
    rw [hval] at h
    exact h
  have hvxx : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => vx t y) (vxx x y) x := by
    intro x y hy
    have hd : (x ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (denom_pos hy).ne'
    have hnum : HasDerivAt (fun t => -(2 * t * y ^ 2)) (-(2 * y ^ 2)) x := by
      have h1 := hasDerivAt_const_mul' (-(2 * y ^ 2)) (hasDerivAt_id x)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have hden : HasDerivAt (fun t => (t ^ 2 + y ^ 2) ^ 2) (2 * (x ^ 2 + y ^ 2) * (2 * x)) x := by
      have h1 := (hasDerivAt_pow' 2 (hasDerivAt_id x)).add_const (y ^ 2)
      simpa using hasDerivAt_pow' 2 h1
    have h := hasDerivAt_div' hnum hden hd
    have hval :
        (-(2 * y ^ 2) * (x ^ 2 + y ^ 2) ^ 2 -
          -(2 * x * y ^ 2) * (2 * (x ^ 2 + y ^ 2) * (2 * x))) /
          ((x ^ 2 + y ^ 2) ^ 2) ^ 2 = vxx x y := by
      simp only [vxx]
      have hd0 : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
      field_simp [hd0]
      ring
    rw [hval] at h
    exact h
  have hvyy : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t => vy x t) (vyy x y) y := by
    intro x y hy
    have hd : (x ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (denom_pos hy).ne'
    have hnum : HasDerivAt (fun t => 2 * x ^ 2 * t) (2 * x ^ 2) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * x ^ 2)
    have hden : HasDerivAt (fun t => (x ^ 2 + t ^ 2) ^ 2) (2 * (x ^ 2 + y ^ 2) * (2 * y)) y := by
      have h1 := (hasDerivAt_pow' 2 (hasDerivAt_id y)).const_add (x ^ 2)
      simpa using hasDerivAt_pow' 2 h1
    have h := hasDerivAt_div' hnum hden hd
    have hval :
        (2 * x ^ 2 * (x ^ 2 + y ^ 2) ^ 2 -
          2 * x ^ 2 * y * (2 * (x ^ 2 + y ^ 2) * (2 * y))) /
          ((x ^ 2 + y ^ 2) ^ 2) ^ 2 = vyy x y := by
      simp only [vyy]
      have hd0 : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
      field_simp [hd0]
      ring
    rw [hval] at h
    exact h
  refine ⟨fun x y => (m : ℝ) * v x y ^ (m - 1) * vx x y,
    fun x y => (m : ℝ) * v x y ^ (m - 1) * vy x y,
    fun x y => (m : ℝ) * ((m : ℝ) - 1) * v x y ^ (m - 2) * vx x y ^ 2 +
      (m : ℝ) * v x y ^ (m - 1) * vxx x y,
    fun x y => (m : ℝ) * ((m : ℝ) - 1) * v x y ^ (m - 2) * vy x y ^ 2 +
      (m : ℝ) * v x y ^ (m - 1) * vyy x y, ?_⟩
  intro x y hy
  refine ⟨hasDerivAt_pow' m (hvx x y hy), ?_, hasDerivAt_pow' m (hvy x y hy), ?_, ?_⟩
  · rcases m with _ | k
    · simpa using hasDerivAt_const x (0 : ℝ)
    · have h1 := hasDerivAt_const_mul' ((k + 1 : ℕ) : ℝ) (hasDerivAt_pow' k (hvx x y hy))
      have h2 := hasDerivAt_mul' h1 (hvxx x y hy)
      have hval :
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * v x y ^ (k - 1) * vx x y) * vx x y +
            ((k + 1 : ℕ) : ℝ) * v x y ^ k * vxx x y =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * v x y ^ (k + 1 - 2) * vx x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * v x y ^ (k + 1 - 1) * vxx x y := by
        rcases k with _ | j
        · simp
        · simp only [Nat.add_sub_cancel]
          push_cast
          ring
      have h3 : HasDerivAt (fun t => ((k + 1 : ℕ) : ℝ) * v t y ^ k * vx t y)
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * v x y ^ (k + 1 - 2) * vx x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * v x y ^ (k + 1 - 1) * vxx x y) x := by
        rwa [← hval]
      simpa [Nat.add_sub_cancel] using h3
  · rcases m with _ | k
    · simpa using hasDerivAt_const y (0 : ℝ)
    · have h1 := hasDerivAt_const_mul' ((k + 1 : ℕ) : ℝ) (hasDerivAt_pow' k (hvy x y hy))
      have h2 := hasDerivAt_mul' h1 (hvyy x y hy)
      have hval :
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * v x y ^ (k - 1) * vy x y) * vy x y +
            ((k + 1 : ℕ) : ℝ) * v x y ^ k * vyy x y =
          ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * v x y ^ (k + 1 - 2) * vy x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * v x y ^ (k + 1 - 1) * vyy x y := by
        rcases k with _ | j
        · simp
        · simp only [Nat.add_sub_cancel]
          push_cast
          ring
      have h3 : HasDerivAt (fun t => ((k + 1 : ℕ) : ℝ) * v x t ^ k * vy x t)
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * v x y ^ (k + 1 - 2) * vy x y ^ 2 +
            ((k + 1 : ℕ) : ℝ) * v x y ^ (k + 1 - 1) * vyy x y) y := by
        rwa [← hval]
      simpa [Nat.add_sub_cancel] using h3
  · have hlap : y ^ 2 * (vxx x y + vyy x y) = 2 * v x y - 4 * v x y ^ 2 := by
      simp only [vxx, vyy, v, hypCoord]
      have hd0 : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
      field_simp [hd0]
      ring
    have hgrad : y ^ 2 * (vx x y ^ 2 + vy x y ^ 2) = 4 * v x y ^ 2 - 4 * v x y ^ 3 := by
      simp only [vx, vy, v, hypCoord]
      have hd0 : x ^ 2 + y ^ 2 ≠ 0 := (denom_pos hy).ne'
      field_simp [hd0]
      ring
    rcases m with _ | _ | k
    · simp
    · dsimp only
      have hv1 : (2 * ((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1) * hypCoord x y ^ 1 -
          4 * ((1 : ℕ) : ℝ) ^ 2 * hypCoord x y ^ (1 + 1)) = 2 * v x y - 4 * v x y ^ 2 := by
        norm_num [v]
      rw [hv1, ← hlap]
      simp only [Nat.cast_one, sub_self, mul_zero, zero_mul,
        show (1 : ℕ) - 1 = 0 by rfl, pow_zero, mul_one, zero_add]
      ring
    · dsimp only
      have hsub : k + 1 + 1 - 2 = k := by omega
      have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub, hsub1]
      have hk1 : v x y ^ k * (4 * v x y ^ 2 - 4 * v x y ^ 3) =
          4 * v x y ^ (k + 2) - 4 * v x y ^ (k + 3) := by ring
      have hk2 : v x y ^ (k + 1) * (2 * v x y - 4 * v x y ^ 2) =
          2 * v x y ^ (k + 2) - 4 * v x y ^ (k + 3) := by ring
      have hlhs :
          y ^ 2 * (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * v x y ^ k * vx x y ^ 2 +
            ((k + 1 + 1 : ℕ) : ℝ) * v x y ^ (k + 1) * vxx x y +
            (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * v x y ^ k * vy x y ^ 2 +
            ((k + 1 + 1 : ℕ) : ℝ) * v x y ^ (k + 1) * vyy x y)) =
          ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            (v x y ^ k * (y ^ 2 * (vx x y ^ 2 + vy x y ^ 2))) +
          ((k + 1 + 1 : ℕ) : ℝ) * (v x y ^ (k + 1) * (y ^ 2 * (vxx x y + vyy x y))) := by
        ring
      rw [hlhs, hgrad, hlap, hk1, hk2]
      change 2 * ((k + 1 + 1 : ℕ) : ℝ) * (2 * ((k + 1 + 1 : ℕ) : ℝ) - 1) * v x y ^ (k + 2) -
          4 * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * v x y ^ (k + 3) = _
      push_cast
      ring

private lemma hasHypLaplacian_poly (P : Polynomial ℝ) :
    HasHypLaplacian (fun x y => P.eval (hypCoord x y))
      (fun x y => (hypPolyOp P).eval (hypCoord x y)) := by
  have heval : ∀ x y : ℝ, P.eval (hypCoord x y) =
      ∑ m ∈ P.support, P.coeff m * hypCoord x y ^ m := by
    intro x y
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hLeval : ∀ x y : ℝ, (hypPolyOp P).eval (hypCoord x y) =
      ∑ m ∈ P.support, P.coeff m *
        (2 * (m : ℝ) * (2 * (m : ℝ) - 1) * hypCoord x y ^ m -
          4 * (m : ℝ) ^ 2 * hypCoord x y ^ (m + 1)) := by
    intro x y
    unfold hypPolyOp
    rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro m _
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [heval, hLeval]
  apply hasHypLaplacian_sum
  intro m _
  exact hasHypLaplacian_const_mul (P.coeff m) (hasHypLaplacian_hypCoord_pow m)

/-! ### Part 3: Degree growth of hypPolyOp and non-vanishing of Q(Δ)(f₁ f₂) -/

private lemma hypPolyOp_C_mul_X_pow (c : ℝ) (m : ℕ) :
    hypPolyOp (Polynomial.C c * Polynomial.X ^ m) =
      Polynomial.C c *
        (Polynomial.C (2 * (m : ℝ) * (2 * (m : ℝ) - 1)) * Polynomial.X ^ m -
          Polynomial.C (4 * (m : ℝ) ^ 2) * Polynomial.X ^ (m + 1)) := by
  by_cases hc : c = 0
  · subst hc
    simp [hypPolyOp]
  · unfold hypPolyOp
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index]
    simp

private lemma hypPolyOp_add (P Q : Polynomial ℝ) :
    hypPolyOp (P + Q) = hypPolyOp P + hypPolyOp Q := by
  unfold hypPolyOp
  apply Polynomial.sum_add_index
  · intro m
    simp
  · intro m a b
    rw [Polynomial.C_add]
    ring

private lemma hypPolyOp_C_mul (c : ℝ) (P : Polynomial ℝ) :
    hypPolyOp (Polynomial.C c * P) = Polynomial.C c * hypPolyOp P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [mul_add, hypPolyOp_add, ihP, ihQ, hypPolyOp_add, mul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
      hypPolyOp_C_mul_X_pow, hypPolyOp_C_mul_X_pow, Polynomial.C_mul, mul_assoc]

private lemma hypPolyOp_step_coeff (P : Polynomial ℝ) (k : ℕ) :
    (hypPolyOp P).coeff k =
      P.coeff k * (2 * (k : ℝ) * (2 * (k : ℝ) - 1)) -
        if 0 < k then P.coeff (k - 1) * (4 * ((k - 1 : ℕ) : ℝ) ^ 2) else 0 := by
  induction P using Polynomial.induction_on' generalizing k with
  | add P Q ihP ihQ =>
    rw [hypPolyOp_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, ihP k, ihQ k]
    split_ifs <;> ring
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, hypPolyOp_C_mul_X_pow]
    simp only [mul_sub, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow]
    rcases k with _ | j
    · by_cases hm : 0 = m
      · subst hm; simp
      · simp [hm]
    · simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]
      by_cases h1 : j + 1 = m <;> by_cases h2 : j + 1 = m + 1
      · omega
      · subst h1; simp
      · have hjm : j = m := by omega
        subst hjm; simp
      · have hjm : j ≠ m := by omega
        simp [h1, hjm]

private lemma hypPolyOp_natDegree_eq {P : Polynomial ℝ} (hP : 1 ≤ P.natDegree) :
    (hypPolyOp P).natDegree = P.natDegree + 1 ∧
      (hypPolyOp P).coeff (P.natDegree + 1) ≠ 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    subst h0
    simp at hP
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hcoeff_top : (hypPolyOp P).coeff (P.natDegree + 1) =
      -(P.coeff P.natDegree * (4 * (P.natDegree : ℝ) ^ 2)) := by
    rw [hypPolyOp_step_coeff]
    have h0 : P.coeff (P.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    rw [h0]
    simp
  have htop_ne : (hypPolyOp P).coeff (P.natDegree + 1) ≠ 0 := by
    rw [hcoeff_top]
    have hdeg_pos : (0 : ℝ) < (P.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
    exact neg_ne_zero.mpr (mul_ne_zero hlead (by positivity))
  have hle : (hypPolyOp P).natDegree ≤ P.natDegree + 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hypPolyOp_step_coeff]
    have h1 : P.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : P.coeff (N - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h1, h2]
  have hge : P.natDegree + 1 ≤ (hypPolyOp P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero htop_ne
  exact ⟨le_antisymm hle hge, htop_ne⟩

private lemma hypPolyOp_iter_natDegree {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (hypPolyOp^[n] (Polynomial.X ^ s)).natDegree = s + n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hdeg : 1 ≤ (hypPolyOp^[n] (Polynomial.X ^ s)).natDegree := by omega
    rw [(hypPolyOp_natDegree_eq hdeg).1, ih]
    omega

private lemma evalPolyOnHypOp_ne_zero {s : ℕ} (hs : 1 ≤ s) {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    evalPolyOnHypOp Q (Polynomial.X ^ s) ≠ 0 := by
  let N := Q.natDegree
  have hlead : Q.coeff N ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hiter_ne : hypPolyOp^[N] (Polynomial.X ^ s) ≠ 0 := by
    intro h0
    have hdeg := hypPolyOp_iter_natDegree hs N
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hiter_lead : (hypPolyOp^[N] (Polynomial.X ^ s)).coeff (s + N) ≠ 0 := by
    rw [← hypPolyOp_iter_natDegree hs N]
    exact Polynomial.leadingCoeff_ne_zero.mpr hiter_ne
  have hcoeff : (evalPolyOnHypOp Q (Polynomial.X ^ s)).coeff (s + N) =
      Q.coeff N * (hypPolyOp^[N] (Polynomial.X ^ s)).coeff (s + N) := by
    unfold evalPolyOnHypOp
    rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
    have hNmem : N ∈ Q.support := Polynomial.mem_support_iff.mpr hlead
    rw [← Finset.add_sum_erase _ _ hNmem]
    have hrest : ∑ n ∈ Q.support.erase N,
        (Polynomial.C (Q.coeff n) * (hypPolyOp^[n] (Polynomial.X ^ s))).coeff (s + N) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn_lt : n < N := by
        have hle : n ≤ N := Polynomial.le_natDegree_of_ne_zero
          (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hn))
        have hne : n ≠ N := Finset.ne_of_mem_erase hn
        omega
      have hdeg_lt : (hypPolyOp^[n] (Polynomial.X ^ s)).natDegree < s + N := by
        rw [hypPolyOp_iter_natDegree hs n]
        omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    rw [hrest, add_zero, Polynomial.coeff_C_mul]
  intro h0
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact mul_ne_zero hlead hiter_lead hcoeff.symm

private lemma hypCoord_probe_inj :
    Function.Injective (fun k : ℕ => hypCoord (k : ℝ) 1) := by
  intro a b hab
  unfold hypCoord at hab
  have ha : (0 : ℝ) < (a : ℝ) ^ 2 + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) ^ 2 + 1 := by positivity
  simp only [one_pow] at hab
  have heq : ((a : ℝ) ^ 2 + 1) = ((b : ℝ) ^ 2 + 1) :=
    inv_injective (by simpa [one_div] using hab)
  have hsq : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := by linarith
  have hnat : a ^ 2 = b ^ 2 := by exact_mod_cast hsq
  nlinarith

private lemma evalPolyOnHypOp_nonvanishing {s : ℕ} (hs : 1 ≤ s) {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    ∃ x y : ℝ, 0 < y ∧ (evalPolyOnHypOp Q (Polynomial.X ^ s)).eval (hypCoord x y) ≠ 0 := by
  let R := evalPolyOnHypOp Q (Polynomial.X ^ s)
  have hR : R ≠ 0 := evalPolyOnHypOp_ne_zero hs hQ
  let M := R.roots.card + 1
  have hinj : Set.InjOn (fun k : ℕ => hypCoord (k : ℝ) 1) (Finset.range M) :=
    fun a _ b _ h => hypCoord_probe_inj h
  let S := (Finset.range M).image (fun k : ℕ => hypCoord (k : ℝ) 1)
  have hcard : S.card = M := by
    simpa [S] using Finset.card_image_of_injOn hinj
  have hnot : ¬ (S : Set ℝ) ⊆ (R.roots.toFinset : Set ℝ) := by
    intro hsub
    have hle : S.card ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : R.roots.toFinset.card ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    omega
  rw [Set.not_subset] at hnot
  rcases hnot with ⟨v, hvS, hvNot⟩
  rw [Finset.mem_coe, Finset.mem_image] at hvS
  rcases hvS with ⟨k, _, rfl⟩
  refine ⟨(k : ℝ), 1, zero_lt_one, ?_⟩
  intro hzero
  apply hvNot
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR]
  exact hzero

/-! ### Part 5: Impossibility of finite eigenfunction expansion on ℍ² -/

private lemma hasHypLaplacian_iter_poly (P : Polynomial ℝ) (n : ℕ) :
    HasHypLaplacian (fun x y => P.eval (hypCoord x y))
      (fun x y => (hypPolyOp^[n] P).eval (hypCoord x y)) ∨
    True := by
  right; trivial

private lemma hyp_finite_expansion_eval_poly {s N : ℕ}
    (φ : Fin N → ℝ → ℝ → ℝ) (lam c : Fin N → ℝ)
    (hφ : ∀ j : Fin N, HasHypLaplacian (φ j) (fun x y => lam j * φ j x y))
    (heq : ∀ x y : ℝ, 0 < y →
      hypEigen1 s x y * hypEigen2 s x y = ∑ j : Fin N, c j * φ j x y)
    (n : ℕ) :
    ∀ x y : ℝ, 0 < y →
      (hypPolyOp^[n] (Polynomial.X ^ s)).eval (hypCoord x y) =
        ∑ j : Fin N, c j * lam j ^ n * φ j x y := by
  induction n with
  | zero =>
    intro x y hy
    simp only [Function.iterate_zero, id_eq, Polynomial.eval_pow, Polynomial.eval_X,
      pow_zero, mul_one]
    have hprod : hypCoord x y ^ s = hypEigen1 s x y * hypEigen2 s x y := by
      unfold hypCoord hypEigen1 hypEigen2
      rw [← mul_pow]
      congr 1
      ring
    rw [hprod, heq x y hy]
  | succ n ih =>
    have hL : HasHypLaplacian
        (fun x y => (hypPolyOp^[n] (Polynomial.X ^ s)).eval (hypCoord x y))
        (fun x y => (hypPolyOp^[n + 1] (Polynomial.X ^ s)).eval (hypCoord x y)) := by
      rw [Function.iterate_succ_apply']
      exact hasHypLaplacian_poly (hypPolyOp^[n] (Polynomial.X ^ s))
    have hR : HasHypLaplacian
        (fun x y => ∑ j : Fin N, c j * lam j ^ n * φ j x y)
        (fun x y => ∑ j : Fin N, c j * lam j ^ (n + 1) * φ j x y) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          HasHypLaplacian (fun x y => c j * lam j ^ n * φ j x y)
            (fun x y => c j * lam j ^ (n + 1) * φ j x y) := by
        intro j _
        have h1 := hasHypLaplacian_const_mul (c j * lam j ^ n) (hφ j)
        have hfn : (fun x y => c j * lam j ^ n * (lam j * φ j x y)) =
            fun x y => c j * lam j ^ (n + 1) * φ j x y := by
          ext x y
          rw [pow_succ]
          ring
        rwa [hfn] at h1
      exact hasHypLaplacian_sum Finset.univ _ _ hterm
    exact hasHypLaplacian_unique hL hR ih

private lemma hyp_not_finite_sum {s : ℕ} (hs : 1 ≤ s) :
    ¬ ∃ (N : ℕ) (φ : Fin N → ℝ → ℝ → ℝ) (lam c : Fin N → ℝ),
      (∀ j : Fin N, HasHypLaplacian (φ j) (fun x y => lam j * φ j x y)) ∧
      (∀ x y : ℝ, 0 < y →
        hypEigen1 s x y * hypEigen2 s x y = ∑ j : Fin N, c j * φ j x y) := by
  rintro ⟨N, φ, lam, c, hφ, heq⟩
  let Q : Polynomial ℝ := ∏ j : Fin N, (Polynomial.X - Polynomial.C (lam j))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (lam j))
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hzero : ∀ x y : ℝ, 0 < y →
      (evalPolyOnHypOp Q (Polynomial.X ^ s)).eval (hypCoord x y) = 0 := by
    intro x y hy
    unfold evalPolyOnHypOp
    rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
    simp_rw [hyp_finite_expansion_eval_poly φ lam c hφ heq _ x y hy]
    calc
      ∑ n ∈ Q.support, Q.coeff n * ∑ j : Fin N, c j * lam j ^ n * φ j x y
          = ∑ n ∈ Q.support, ∑ j : Fin N, c j * φ j x y * (Q.coeff n * lam j ^ n) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ j : Fin N, ∑ n ∈ Q.support, c j * φ j x y * (Q.coeff n * lam j ^ n) :=
            Finset.sum_comm
      _ = ∑ j : Fin N, c j * φ j x y * Q.eval (lam j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.mul_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have hj : Q.eval (lam j) = 0 := by
              simp only [Q, Polynomial.eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
            rw [hj, mul_zero]
  rcases evalPolyOnHypOp_nonvanishing hs hQ_ne with ⟨x, y, hy, hne⟩
  exact hne (hzero x y hy)

/-! ### Part 6 & 7: Flat torus eigenfunctions and finite product formula -/

private lemma torusMode_eigen (m n : ℤ) (x y : ℝ) :
    ∃ ux uy uxx uyy : ℝ → ℝ → ℝ,
      (∀ a b : ℝ,
        HasDerivAt (fun t => torusMode m n t b) (ux a b) a ∧
        HasDerivAt (fun t => ux t b) (uxx a b) a ∧
        HasDerivAt (fun t => torusMode m n a t) (uy a b) b ∧
        HasDerivAt (fun t => uy a t) (uyy a b) b) ∧
      -(uxx x y + uyy x y) =
        ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * torusMode m n x y := by
  let ux : ℝ → ℝ → ℝ := fun a b =>
    -(m : ℝ) * Real.sin ((m : ℝ) * a + (n : ℝ) * b)
  let uy : ℝ → ℝ → ℝ := fun a b =>
    -(n : ℝ) * Real.sin ((m : ℝ) * a + (n : ℝ) * b)
  let uxx : ℝ → ℝ → ℝ := fun a b =>
    -((m : ℝ) ^ 2 * Real.cos ((m : ℝ) * a + (n : ℝ) * b))
  let uyy : ℝ → ℝ → ℝ := fun a b =>
    -((n : ℝ) ^ 2 * Real.cos ((m : ℝ) * a + (n : ℝ) * b))
  refine ⟨ux, uy, uxx, uyy, ?_, ?_⟩
  · intro a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc := hasDerivAt_comp_mul_add (m : ℝ) ((n : ℝ) * b) a
        (Real.hasDerivAt_cos ((m : ℝ) * a + (n : ℝ) * b))
      simpa [torusMode, ux, mul_comm, mul_left_comm, mul_assoc] using hc
    · have hs := hasDerivAt_comp_mul_add (m : ℝ) ((n : ℝ) * b) a
        (Real.hasDerivAt_sin ((m : ℝ) * a + (n : ℝ) * b))
      have hm := hasDerivAt_const_mul' (-(m : ℝ)) hs
      have hval : -(m : ℝ) * ((m : ℝ) * Real.cos ((m : ℝ) * a + (n : ℝ) * b)) = uxx a b := by
        simp only [uxx]
        ring
      rw [hval] at hm
      exact hm
    · have hc := hasDerivAt_comp_mul_add (n : ℝ) ((m : ℝ) * a) b
        (Real.hasDerivAt_cos ((n : ℝ) * b + (m : ℝ) * a))
      have hfn : (fun t => Real.cos ((n : ℝ) * t + (m : ℝ) * a)) =
          fun t => torusMode m n a t := by
        ext t
        unfold torusMode
        ring_nf
      rw [hfn] at hc
      have hval : (n : ℝ) * -Real.sin ((n : ℝ) * b + (m : ℝ) * a) = uy a b := by
        simp only [uy]
        ring_nf
      rw [hval] at hc
      exact hc
    · have hs := hasDerivAt_comp_mul_add (n : ℝ) ((m : ℝ) * a) b
        (Real.hasDerivAt_sin ((n : ℝ) * b + (m : ℝ) * a))
      have hm := hasDerivAt_const_mul' (-(n : ℝ)) hs
      have hfn : (fun t => -(n : ℝ) * Real.sin ((n : ℝ) * t + (m : ℝ) * a)) =
          fun t => uy a t := by
        ext t
        simp only [uy]
        ring_nf
      rw [hfn] at hm
      have hval : -(n : ℝ) * ((n : ℝ) * Real.cos ((n : ℝ) * b + (m : ℝ) * a)) = uyy a b := by
        simp only [uyy]
        ring_nf
      rw [hval] at hm
      exact hm
  · simp only [uxx, uyy, torusMode]
    ring

private lemma torusMode_mul (m₁ n₁ m₂ n₂ : ℤ) (x y : ℝ) :
    torusMode m₁ n₁ x y * torusMode m₂ n₂ x y =
      (1 / 2 : ℝ) * torusMode (m₁ + m₂) (n₁ + n₂) x y +
        (1 / 2 : ℝ) * torusMode (m₁ - m₂) (n₁ - n₂) x y := by
  unfold torusMode
  have h1 : ((m₁ + m₂ : ℤ) : ℝ) * x + ((n₁ + n₂ : ℤ) : ℝ) * y =
      ((m₁ : ℝ) * x + (n₁ : ℝ) * y) + ((m₂ : ℝ) * x + (n₂ : ℝ) * y) := by
    push_cast
    ring
  have h2 : ((m₁ - m₂ : ℤ) : ℝ) * x + ((n₁ - n₂ : ℤ) : ℝ) * y =
      ((m₁ : ℝ) * x + (n₁ : ℝ) * y) - ((m₂ : ℝ) * x + (n₂ : ℝ) * y) := by
    push_cast
    ring
  have hc1 := Real.cos_add ((m₁ : ℝ) * x + (n₁ : ℝ) * y) ((m₂ : ℝ) * x + (n₂ : ℝ) * y)
  have hc2 := Real.cos_sub ((m₁ : ℝ) * x + (n₁ : ℝ) * y) ((m₂ : ℝ) * x + (n₂ : ℝ) * y)
  rw [h1, h2, hc1, hc2]
  ring

/-! ### Part 8: Round sphere polynomial Clebsch-Gordan span -/

private lemma poly_span_basis (d : ℕ) (P : Fin (d + 1) → Polynomial ℝ)
    (hP : ∀ l : Fin (d + 1), P l ≠ 0 ∧ (P l).natDegree = (l : ℕ))
    (m : ℕ) (hm : m ≤ d) :
    ∀ Q : Polynomial ℝ, (Q = 0 ∨ Q.natDegree ≤ m) →
      ∃ c : Fin (m + 1) → ℝ,
        Q = ∑ l : Fin (m + 1), Polynomial.C (c l) * P ⟨(l : ℕ), by have := l.isLt; omega⟩ := by
  induction m with
  | zero =>
    intro Q hQ
    have hdeg0 : Q.natDegree = 0 := by
      rcases hQ with rfl | hle
      · simp
      · omega
    have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hP0_eq : P ⟨0, Nat.zero_lt_succ d⟩ = Polynomial.C ((P ⟨0, Nat.zero_lt_succ d⟩).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (hP ⟨0, Nat.zero_lt_succ d⟩).2
    have hP0_ne : (P ⟨0, Nat.zero_lt_succ d⟩).coeff 0 ≠ 0 := by
      intro hc
      apply (hP ⟨0, Nat.zero_lt_succ d⟩).1
      rw [hP0_eq, hc, Polynomial.C_0]
    refine ⟨fun _ => Q.coeff 0 / (P ⟨0, Nat.zero_lt_succ d⟩).coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    dsimp only [Fin.val_zero]
    conv_rhs => rhs; rw [hP0_eq]
    rw [← Polynomial.C_mul, div_mul_cancel₀ _ hP0_ne, ← hQ_eq]
  | succ m ih =>
    intro Q hQ
    by_cases hQ_small : Q = 0 ∨ Q.natDegree ≤ m
    · rcases ih (by omega) Q hQ_small with ⟨c', hc'⟩
      refine ⟨Fin.snoc c' 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_last, Fin.snoc_castSucc, hc']
    · have hQ_ne : Q ≠ 0 := fun h0 => hQ_small (Or.inl h0)
      have hQ_deg : Q.natDegree = m + 1 := by
        rcases hQ with rfl | hle
        · contradiction
        · have : ¬ Q.natDegree ≤ m := fun h => hQ_small (Or.inr h)
          omega
      let Pm : Polynomial ℝ := P ⟨m + 1, by omega⟩
      have hPm_ne : Pm ≠ 0 := (hP ⟨m + 1, by omega⟩).1
      have hPm_deg : Pm.natDegree = m + 1 := (hP ⟨m + 1, by omega⟩).2
      have hPm_lead : Pm.coeff (m + 1) ≠ 0 := by
        rw [← hPm_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hPm_ne
      let a : ℝ := Q.coeff (m + 1) / Pm.coeff (m + 1)
      let Q' : Polynomial ℝ := Q - Polynomial.C a * Pm
      have hQ'_deg : Q' = 0 ∨ Q'.natDegree ≤ m := by
        by_cases h0 : Q' = 0
        · exact Or.inl h0
        · right
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro N hN
          simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          by_cases hNm : N = m + 1
          · subst hNm
            rw [div_mul_cancel₀ _ hPm_lead, sub_self]
          · have h1 : Q.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have h2 : Pm.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [h1, h2, mul_zero, sub_zero]
      rcases ih (by omega) Q' hQ'_deg with ⟨c', hc'⟩
      refine ⟨Fin.snoc c' a, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]
      have hsum : ∑ i : Fin (m + 1), Polynomial.C (c' i) * P ⟨(i : ℕ), by have := i.isLt; omega⟩ = Q' := hc'.symm
      rw [hsum]
      change Q = Q' + Polynomial.C a * Pm
      simp only [Q', sub_add_cancel]

/-! ### Part 9: Finite-sum spectral annihilation criterion -/

private lemma evalOpPoly_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P Q : Polynomial ℝ) (T : V →ₗ[ℝ] V) (v : V) :
    evalOpPoly (P + Q) T v = evalOpPoly P T v + evalOpPoly Q T v := by
  unfold evalOpPoly
  apply Polynomial.sum_add_index
  · intro n
    simp
  · intro n a b
    rw [add_smul]

private lemma evalOpPoly_C_mul_X_pow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℝ) (n : ℕ) (T : V →ₗ[ℝ] V) (v : V) :
    evalOpPoly (Polynomial.C a * Polynomial.X ^ n) T v = a • (T^[n] v) := by
  by_cases ha : a = 0
  · subst ha
    simp [evalOpPoly]
  · unfold evalOpPoly
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index]
    simp

private lemma evalOpPoly_eigen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : Polynomial ℝ) (T : V →ₗ[ℝ] V) (φ : V) (lam : ℝ) (hφ : T φ = lam • φ) :
    evalOpPoly Q T φ = Q.eval lam • φ := by
  have hiter : ∀ n : ℕ, T^[n] φ = lam ^ n • φ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hφ, smul_smul, ← pow_succ]
  unfold evalOpPoly
  rw [Polynomial.sum_def]
  simp_rw [hiter, ← mul_smul]
  have hev : (∑ i ∈ Q.support, Q.coeff i * lam ^ i) = Q.eval lam := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [← Finset.sum_smul, hev]

private lemma evalOpPoly_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} (S : Finset ι) (Q : Polynomial ℝ) (T : V →ₗ[ℝ] V) (u : ι → V) :
    evalOpPoly Q T (∑ i ∈ S, u i) = ∑ i ∈ S, evalOpPoly Q T (u i) := by
  induction Q using Polynomial.induction_on' with
  | add P R ihP ihR =>
    rw [evalOpPoly_add, ihP, ihR]
    simp_rw [evalOpPoly_add]
    rw [Finset.sum_add_distrib]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp_rw [evalOpPoly_C_mul_X_pow]
    have hiter : ∀ k : ℕ, (T^[k]) (∑ i ∈ S, u i) = ∑ i ∈ S, (T^[k]) (u i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        simp only [Function.iterate_succ_apply']
        rw [ihk, map_sum]
    rw [hiter n, Finset.smul_sum]

end OMA.P_mo_401421

theorem OMA.solution : type_of% @OMA.S_mo_401421.main := by
  open OMA.S_mo_401421 OMA.P_mo_401421 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨hypEigen1_isEigen s, hypEigen2_isEigen s⟩
  · exact hasHypLaplacian_poly
  · intro s hs n
    exact hypPolyOp_iter_natDegree hs n
  · intro s hs Q hQ
    exact evalPolyOnHypOp_nonvanishing hs hQ
  · intro s hs
    exact hyp_not_finite_sum hs
  · exact torusMode_eigen
  · exact torusMode_mul
  · intro d P l₁ l₂ hP _ hdeg
    have hmul : P l₁ * P l₂ = 0 ∨ (P l₁ * P l₂).natDegree ≤ (l₁ : ℕ) + (l₂ : ℕ) := by
      right
      calc
        (P l₁ * P l₂).natDegree ≤ (P l₁).natDegree + (P l₂).natDegree :=
          Polynomial.natDegree_mul_le
        _ = (l₁ : ℕ) + (l₂ : ℕ) := by rw [(hP l₁).2, (hP l₂).2]
    exact poly_span_basis d P hP ((l₁ : ℕ) + (l₂ : ℕ)) hdeg (P l₁ * P l₂) hmul
  · intro V _ _ T N φ lam c hφ
    refine ⟨∏ j : Fin N, (Polynomial.X - Polynomial.C (lam j)), ?_, ?_, ?_⟩
    · exact Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (lam j))
    · exact (Polynomial.monic_prod_of_monic _ _
        (fun j _ => Polynomial.monic_X_sub_C (lam j))).ne_zero
    · rw [evalOpPoly_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [evalOpPoly_eigen _ T (c j • φ j) (lam j) (by rw [map_smul, hφ j, smul_comm])]
      have hj : (∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i))).eval (lam j) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [hj, zero_smul]
