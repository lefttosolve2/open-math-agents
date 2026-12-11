import OMAStatements.S_mo_250904

noncomputable section
open scoped BigOperators
open OMA.S_mo_250904

namespace OMA.MidpointSine

private def angle (N : ℕ) (m : ℝ) : ℝ := Real.pi * m / (2 * N)
private def theta (N : ℕ) (m x : ℝ) : ℝ := Real.pi * m * ((x + 1 / 2) / N)

private theorem theta_add (N : ℕ) (m x : ℝ) :
    theta N m (x + 1) = theta N m x + 2 * angle N m := by
  unfold theta angle
  ring

private theorem theta_sub (N : ℕ) (m x : ℝ) :
    theta N m (x - 1) = theta N m x - 2 * angle N m := by
  unfold theta angle
  ring

private theorem angle_bounds {N : ℕ} (i : Fin N) :
    0 ≤ angle N (i.val + 1) ∧ angle N (i.val + 1) ≤ Real.pi / 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have h : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast (show i.val + 1 ≤ N by omega)
  constructor
  · unfold angle
    positivity
  · unfold angle
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * N)).2
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

private theorem scaled_gamma_bounds {N : ℕ} (i : Fin N) :
    2 * (i.val + 1 : ℝ) ≤ (N : ℝ) * gamma N i ∧
    (N : ℝ) * gamma N i ≤ Real.pi * (i.val + 1 : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨h₀,h₁⟩ := angle_bounds i
  have hl := mul_le_mul_of_nonneg_left (Real.mul_le_sin h₀ h₁) (show 0 ≤ 2 * (N : ℝ) by positivity)
  have hu := mul_le_mul_of_nonneg_left (Real.sin_le h₀) (show 0 ≤ 2 * (N : ℝ) by positivity)
  have e₀ : (2 * (N : ℝ)) * (2 / Real.pi * angle N (i.val + 1)) = 2 * (i.val + 1) := by
    unfold angle
    field_simp [Real.pi_ne_zero, hn.ne']
  have e₁ : (2 * (N : ℝ)) * angle N (i.val + 1) = Real.pi * (i.val + 1) := by
    unfold angle
    field_simp [hn.ne']
  have e : (2 * (N : ℝ)) * Real.sin (angle N (i.val + 1)) = N * gamma N i := by
    unfold angle gamma
    ring
  rw [e₀, e] at hl
  rw [e₁, e] at hu
  exact ⟨hl,hu⟩

private theorem cos_sum_aux {N : ℕ} (hN : 0 < N) (m : ℝ)
    (hz : Real.sin (Real.pi * m) = 0) (ha : Real.sin (angle N m) ≠ 0) :
    ∑ k : Fin N, Real.cos (theta N m k.val) = 0 := by
  let a := angle N m
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have telescope (K : ℕ) :
      (2 * Real.sin a) * ∑ k ∈ Finset.range K, Real.cos (theta N m k) =
        Real.sin (Real.pi * m * (K / N)) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      have hp : Real.pi * m * ((K + 1 : ℝ) / N) = theta N m K + a := by
        unfold theta a angle
        ring
      have hm : Real.pi * m * ((K : ℝ) / N) = theta N m K - a := by
        unfold theta a angle
        ring
      rw [hp, hm, Real.sin_add, Real.sin_sub]
      ring
  have h := telescope N
  rw [div_self hn, mul_one, hz] at h
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.cos (theta N m k))]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero ha)

private theorem cos_sum_nat {N m : ℕ} (hm : 0 < m) (hmN : m < 2 * N) :
    ∑ k : Fin N, Real.cos (theta N m k.val) = 0 := by
  have hn : 0 < N := by omega
  have hnr : (0 : ℝ) < N := by exact_mod_cast hn
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmNr : (m : ℝ) < 2 * N := by exact_mod_cast hmN
  apply cos_sum_aux hn
  · simpa [mul_comm] using Real.sin_nat_mul_pi m
  · apply (Real.sin_pos_of_pos_of_lt_pi (by unfold angle; positivity) _).ne'
    unfold angle
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).2
      (by nlinarith [mul_lt_mul_of_pos_left hmNr Real.pi_pos])

private def mass {N : ℕ} (i : Fin N) : ℝ :=
  if i.val + 1 = N then N else (N : ℝ) / 2

private theorem mode_dot {N : ℕ} (i j : Fin N) :
    ∑ k, mode N i k * mode N j k = if i = j then mass i else 0 := by
  have hn : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have formula :
      2 * ∑ k, mode N i k * mode N j k =
        (∑ k : Fin N, Real.cos (theta N ((i.val : ℝ) - j.val) k.val)) -
        ∑ k : Fin N, Real.cos (theta N ((i.val : ℝ) + j.val + 2) k.val) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    ext k
    have hp : theta N (i.val + j.val + 2) k.val =
        theta N (i.val + 1) k.val + theta N (j.val + 1) k.val := by unfold theta; ring
    have hm : theta N ((i.val : ℝ) - j.val) k.val =
        theta N (i.val + 1) k.val - theta N (j.val + 1) k.val := by unfold theta; ring
    change 2 * (_ * _) = _
    rw [hp, hm, Real.cos_add, Real.cos_sub]
    unfold mode theta OMA.S_mo_250904.midpoint
    ring
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    simp only [sub_self, theta, mul_zero, zero_mul, Real.cos_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at formula
    by_cases he : i.val + 1 = N
    · have her : (i.val : ℝ) + 1 = N := by exact_mod_cast he
      have hs : ∀ k : Fin N,
          Real.cos (Real.pi * (i.val + i.val + 2) * ((k.val + 1 / 2) / N)) = -1 := by
        intro k
        have et : Real.pi * (i.val + i.val + 2) * ((k.val + 1 / 2) / N) =
            Real.pi + (k.val : ℝ) * (2 * Real.pi) := by
          rw [show (i.val : ℝ) + i.val + 2 = 2 * N by linarith]
          field_simp [hn]
          ring
        rw [et, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
      simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at formula
      unfold mass
      rw [if_pos he]
      linarith
    · have hs := cos_sum_nat (N := N) (m := i.val + i.val + 2) (by omega) (by omega)
      push_cast at hs
      unfold theta at hs
      rw [hs] at formula
      unfold mass
      rw [if_neg he]
      linarith
  · rw [if_neg hij]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hp := cos_sum_nat (N := N) (m := i.val + j.val + 2) (by omega) (by omega)
    push_cast at hp
    rw [hp, sub_zero] at formula
    have hm : ∑ k : Fin N, Real.cos (theta N ((i.val : ℝ) - j.val) k.val) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hs := cos_sum_nat (N := N) (m := j.val - i.val) (by omega) (by omega)
        rw [← hs]
        congr 1
        ext k
        rw [Nat.cast_sub (by omega)]
        rw [show theta N ((i.val : ℝ) - j.val) k.val =
          -theta N ((j.val : ℝ) - i.val) k.val by unfold theta; ring, Real.cos_neg]
      · have hs := cos_sum_nat (N := N) (m := i.val - j.val) (by omega) (by omega)
        rwa [Nat.cast_sub (by omega)] at hs
    linarith

private def basis {N : ℕ} (p : Fin N × Fin N) (k l : Fin N) : ℝ :=
  mode N p.1 k * mode N p.2 l

private def delta {N : ℕ} (i : Fin N) : ℝ := ((N : ℝ) * gamma N i)^2

private theorem entry_mode {N : ℕ} (i k : Fin N) :
    entry N (mode N i) k = delta i * mode N i k := by
  let m : ℝ := i.val + 1
  let x : ℝ := k.val
  let a := angle N m
  let t := theta N m x
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  have curr : mode N i k = Real.sin t := rfl
  have left :
      (if h : k.val = 0 then -mode N i k
        else mode N i ⟨k.val - 1, by omega⟩) = Real.sin (t - 2 * a) := by
    split_ifs with h
    · have ht : t - 2 * a = -t := by
        dsimp [t, theta, x, a, angle]
        rw [h]
        push_cast
        ring
      rw [curr, ht, Real.sin_neg]
    · have hk : (↑(k.val - 1) : ℝ) = x - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      change Real.sin (theta N m (↑(k.val - 1))) = _
      rw [hk, theta_sub]
  have right :
      (if h : k.val + 1 < N then mode N i ⟨k.val + 1, h⟩
        else -mode N i k) = Real.sin (t + 2 * a) := by
    split_ifs with h
    · change Real.sin (theta N m (↑(k.val + 1))) = _
      rw [Nat.cast_add, Nat.cast_one, theta_add]
    · have hx : x + 1 = N := by
        dsimp [x]
        exact_mod_cast (show k.val + 1 = N by omega)
      have ht : t + 2 * a = -t + (↑(i.val + 1) : ℝ) * (2 * Real.pi) := by
        dsimp [t, theta, a, angle]
        push_cast
        rw [show x = N - 1 by linarith]
        field_simp [hn]
        ring
      rw [curr, ht, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  unfold entry delta gamma
  rw [left, right, curr, Real.sin_sub, Real.sin_add, Real.cos_two_mul]
  change (N : ℝ)^2 * _ = ((N : ℝ) * (2 * Real.sin a))^2 * Real.sin t
  nlinarith [congrArg (fun v : ℝ => (N : ℝ)^2 * Real.sin t * v) (Real.sin_sq_add_cos_sq a)]

private def dxL (N : ℕ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → Fin N → ℝ) where
  toFun := dx
  map_add' := by
    intro u v
    funext k l
    simp only [dx, entry, Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro c v
    funext k l
    simp only [dx, entry, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def dyL (N : ℕ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → Fin N → ℝ) where
  toFun := dy
  map_add' := by
    intro u v
    funext k l
    simp only [dy, entry, Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro c v
    funext k l
    simp only [dy, entry, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private theorem dxL_basis {N : ℕ} (p : Fin N × Fin N) :
    dxL N (basis p) = delta p.1 • basis p := by
  funext k l
  have h := congrArg (fun t : ℝ => t * mode N p.2 l) (entry_mode p.1 k)
  change entry N (fun i => mode N p.1 i * mode N p.2 l) k =
    delta p.1 * (mode N p.1 k * mode N p.2 l)
  unfold entry at h ⊢
  split_ifs at h ⊢ <;> linarith

private theorem dyL_basis {N : ℕ} (p : Fin N × Fin N) :
    dyL N (basis p) = delta p.2 • basis p := by
  funext k l
  have h := congrArg (fun t : ℝ => mode N p.1 k * t) (entry_mode p.2 l)
  change entry N (fun j => mode N p.1 k * mode N p.2 j) l =
    delta p.2 * (mode N p.1 k * mode N p.2 l)
  unfold entry at h ⊢
  split_ifs at h ⊢ <;> linarith

private theorem sumL_basis {N : ℕ} (p : Fin N × Fin N) :
    (dxL N + dyL N) (basis p) = (delta p.1 + delta p.2) • basis p := by
  rw [LinearMap.add_apply, dxL_basis, dyL_basis, add_smul]

private def stencilL (N : ℕ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] (Fin N → Fin N → ℝ) :=
  (dyL N).comp ((dyL N).comp
    ((dxL N + dyL N).comp ((dxL N + dyL N).comp (dxL N + dyL N))))

private def weight (a b : ℝ) : ℝ := b^2 * (a+b)^3

private theorem stencilL_basis {N : ℕ} (p : Fin N × Fin N) :
    stencilL N (basis p) = weight (delta p.1) (delta p.2) • basis p := by
  simp only [stencilL, LinearMap.comp_apply, sumL_basis, map_smul, dyL_basis, smul_smul]
  congr 1
  unfold weight
  ring

private def dot {N : ℕ} (v w : Fin N → Fin N → ℝ) : ℝ :=
  ∑ k, ∑ l, v k l * w k l

private theorem dot_comm {N : ℕ} (v w : Fin N → Fin N → ℝ) :
    dot v w = dot w v := by simp only [dot, mul_comm]

private def dotL {N : ℕ} (v : Fin N → Fin N → ℝ) : (Fin N → Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun := dot v
  map_add' := by
    intro w z
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c w
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    ext k
    congr 1
    ext l
    ring

private theorem dot_basis {N : ℕ} (p q : Fin N × Fin N) :
    dot (basis p) (basis q) = if p = q then mass p.1 * mass p.2 else 0 := by
  have h :
      dot (basis p) (basis q) =
        (∑ k, mode N p.1 k * mode N q.1 k) *
        (∑ l, mode N p.2 l * mode N q.2 l) := by
    unfold dot
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, basis]
    congr 1
    ext k
    congr 1
    ext l
    ring
  rw [h, mode_dot, mode_dot]
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]

private theorem dot_reconstruct {N : ℕ} (c : Fin N × Fin N → ℝ) (q : Fin N × Fin N) :
    dot (basis q) (∑ p, c p • basis p) = c q * (mass q.1 * mass q.2) := by
  change dotL (basis q) (∑ p, c p • basis p) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  change ∑ p, c p * dot (basis q) (basis p) = _
  simp [dot_basis, mul_ite, Finset.sum_ite_eq]

private theorem reconstruct {f : ℝ × ℝ → ℝ} {T : ∀ N, Fin N → Fin N → ℝ}
    (h : expands f T) (N : ℕ) :
    sample N f = ∑ p : Fin N × Fin N, T N p.1 p.2 • basis p := by
  funext k l
  rw [h N k l]
  simp [basis, Finset.sum_apply, Fintype.sum_prod_type]

private theorem stencil_eq {N : ℕ} {c : Fin N × Fin N → ℝ}
    {v : Fin N → Fin N → ℝ} (hv : v = ∑ p, c p • basis p) :
    stencilEnergy N v =
      (∑ p, c p ^ 2 * weight (delta p.1) (delta p.2) * (mass p.1 * mass p.2)) / (N : ℝ)^2 := by
  unfold stencilEnergy
  change dotL v (stencilL N v) / (N : ℝ)^2 = _
  congr 1
  conv_lhs => arg 2; rw [hv]
  simp only [map_sum, map_smul, stencilL_basis, smul_smul, smul_eq_mul]
  change ∑ p, (c p * weight (delta p.1) (delta p.2)) * dot v (basis p) = _
  congr 1
  ext p
  rw [dot_comm v, hv, dot_reconstruct]
  ring

private theorem weight_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) : weight a b ≤ weight c d := by
  unfold weight
  exact mul_le_mul (pow_le_pow_left₀ hb hbd 2)
    (pow_le_pow_left₀ (add_nonneg ha hb) (add_le_add hac hbd) 3)
    (pow_nonneg (add_nonneg ha hb) 3) (sq_nonneg d)

private theorem weight_scale (s a b : ℝ) : weight (s * a) (s * b) = s^5 * weight a b := by
  unfold weight
  ring

private theorem mass_bounds {N : ℕ} (i : Fin N) :
    (N : ℝ) / 2 ≤ mass i ∧ mass i ≤ N := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  unfold mass
  split_ifs <;> constructor <;> linarith

private def poly {N : ℕ} (i : Fin N) : ℝ := (i.val + 1 : ℝ)^2

private theorem delta_bounds {N : ℕ} (i : Fin N) :
    poly i ≤ delta i ∧ delta i ≤ Real.pi^2 * poly i := by
  obtain ⟨hl,hu⟩ := scaled_gamma_bounds i
  have hi : 0 ≤ (i.val + 1 : ℝ) := by positivity
  unfold poly delta
  constructor
  · exact pow_le_pow_left₀ hi (by linarith) 2
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hu 2

private theorem stencil_bounds {f : ℝ × ℝ → ℝ} {T : ∀ N, Fin N → Fin N → ℝ}
    (h : expands f T) {N : ℕ} (hN : 2 ≤ N) :
    eigenEnergy poly (T N) / 4 ≤ stencilEnergy N (sample N f) ∧
      stencilEnergy N (sample N f) ≤ Real.pi^10 * eigenEnergy poly (T N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [stencil_eq (reconstruct h N)]
  have lower (p : Fin N × Fin N) :
      (T N p.1 p.2 ^ 2 * weight (poly p.1) (poly p.2)) * ((N : ℝ)^2 / 4) ≤
        T N p.1 p.2 ^ 2 * weight (delta p.1) (delta p.2) * (mass p.1 * mass p.2) := by
    have hm₁ := mass_bounds p.1
    have hm₂ := mass_bounds p.2
    have hw := weight_mono (sq_nonneg _) (sq_nonneg _) (delta_bounds p.1).1 (delta_bounds p.2).1
    have hq : (N : ℝ)^2 / 4 = (N / 2) * (N / 2) := by ring
    rw [hq]
    have hhalf : 0 ≤ (N : ℝ) / 2 := by positivity
    have hmass := mul_le_mul hm₁.1 hm₂.1 hhalf (hhalf.trans hm₁.1)
    refine mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hmass
      (mul_nonneg hhalf hhalf) ?_
    unfold weight delta
    positivity
  have upper (p : Fin N × Fin N) :
      T N p.1 p.2 ^ 2 * weight (delta p.1) (delta p.2) * (mass p.1 * mass p.2) ≤
        (Real.pi^10 * (T N p.1 p.2 ^ 2 * weight (poly p.1) (poly p.2))) * (N : ℝ)^2 := by
    have hp : ∀ i : Fin N, 0 ≤ delta i := fun _ => sq_nonneg _
    have hw := weight_mono (hp p.1) (hp p.2) (delta_bounds p.1).2 (delta_bounds p.2).2
    rw [weight_scale] at hw
    have hw' : weight (delta p.1) (delta p.2) ≤
        Real.pi^10 * weight (poly p.1) (poly p.2) := by
      simpa only [← pow_mul] using hw
    have hm : mass p.1 * mass p.2 ≤ (N : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul (mass_bounds p.1).2 (mass_bounds p.2).2
        ((by positivity : (0 : ℝ) ≤ N / 2).trans (mass_bounds p.2).1) hn.le
    calc
      _ ≤ (T N p.1 p.2 ^ 2 * (Real.pi^10 * weight (poly p.1) (poly p.2))) * (N : ℝ)^2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hw' (sq_nonneg _)) hm ?_ ?_
        · have hhalf : 0 ≤ (N : ℝ) / 2 := by positivity
          exact mul_nonneg (hhalf.trans (mass_bounds p.1).1) (hhalf.trans (mass_bounds p.2).1)
        · unfold weight poly
          positivity
      _ = _ := by ring
  let c : Fin N × Fin N → ℝ := fun p => T N p.1 p.2 ^ 2 * weight (poly p.1) (poly p.2)
  have hc : (∑ p, c p) = eigenEnergy poly (T N) := Fintype.sum_prod_type c
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hn)).2
    rw [← hc]
    calc
      _ = (∑ p, c p) * ((N : ℝ)^2 / 4) := by ring
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun p _ => lower p
  · apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    rw [← hc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => upper p

private theorem midpoint_mem {N : ℕ} (k : Fin N) :
    OMA.S_mo_250904.midpoint N k ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast (show k.val + 1 ≤ N by omega)
  unfold OMA.S_mo_250904.midpoint
  exact ⟨by positivity, (div_le_one₀ hn).2 (by linarith)⟩

private theorem exists_midpoint_near {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin N, |OMA.S_mo_250904.midpoint N k - x| ≤ 1 / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let k : ℕ := min ⌊x * N⌋₊ (N - 1)
  have hk : k < N := lt_of_le_of_lt (min_le_right ..) (by omega)
  have hx₀ : (k : ℝ) ≤ x * N := by
    exact (Nat.cast_le.2 (min_le_left ..)).trans (Nat.floor_le (mul_nonneg hx.1 hn.le))
  have hx₁ : x * N ≤ (k : ℝ) + 1 := by
    rcases le_total ⌊x * N⌋₊ (N-1) with hh | hh
    · exact (Nat.lt_floor_add_one _).le.trans_eq (by rw [show k = ⌊x * N⌋₊ by exact min_eq_left hh])
    · have hh' : k = N - 1 := min_eq_right hh
      rw [hh', Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel]
      exact mul_le_of_le_one_left hn.le hx.2
  refine ⟨⟨k,hk⟩, abs_le.2 ⟨?_,?_⟩⟩
  · change -(1 / (N : ℝ)) ≤ ((k : ℝ) + 1/2) / N - x
    have h : (x * N - 1) / N ≤ ((k : ℝ) + 1/2) / N :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    rw [sub_div, mul_div_cancel_right₀ x hn.ne'] at h
    linarith
  · change ((k : ℝ) + 1/2) / N - x ≤ 1 / (N : ℝ)
    have h : ((k : ℝ) + 1/2) / N ≤ (x * N + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    rw [add_div (x * (N : ℝ)) 1, mul_div_cancel_right₀ x hn.ne'] at h
    linarith

private theorem sample_bound {f : ℝ × ℝ → ℝ} {T : ∀ N, Fin N → Fin N → ℝ}
    {lambda : ∀ N, Fin N → ℝ} (he : expands f T) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {N : ℕ} (hN : 2 ≤ N) (hl : ∀ i, a * printedScale N i ≤ lambda N i)
    (hE : eigenEnergy (lambda N) (T N) ≤ C) (k l : Fin N) :
    |sample N f k l| ≤ Real.sqrt (C / (a^5 * N)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hli (i : Fin N) : a * N ≤ lambda N i := by
    have h := (scaled_gamma_bounds i).1
    apply le_trans _ (hl i)
    apply mul_le_mul_of_nonneg_left _ ha.le
    unfold printedScale
    have hg : 1 ≤ (N : ℝ) * gamma N i := by
      linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
    simpa only [mul_one, pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hg hn.le
  have hpos : 0 ≤ a * (N : ℝ) := by positivity
  have hcoef (p : Fin N × Fin N) :
      |T N p.1 p.2| ≤ Real.sqrt (C / (a^5 * N)) / (N : ℝ)^2 := by
    have hw : (a * (N : ℝ))^5 ≤ weight (lambda N p.1) (lambda N p.2) := by
      calc
        _ = (a * (N : ℝ))^2 * (a * (N : ℝ))^3 := by ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hpos (hli p.2) 2)
          (pow_le_pow_left₀ hpos (by linarith [hli p.1, hli p.2]) 3)
          (pow_nonneg hpos 3) (sq_nonneg _)
    have hsingle : T N p.1 p.2 ^ 2 * weight (lambda N p.1) (lambda N p.2) ≤
        eigenEnergy (lambda N) (T N) := by
      let c : Fin N × Fin N → ℝ :=
        fun q => T N q.1 q.2 ^ 2 * weight (lambda N q.1) (lambda N q.2)
      have hc : (∑ q, c q) = eigenEnergy (lambda N) (T N) := Fintype.sum_prod_type c
      rw [← hc]
      change c p ≤ _
      refine Finset.single_le_sum ?_ (Finset.mem_univ p)
      intro q _
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg
        (hpos.trans (hli q.1)) (hpos.trans (hli q.2))) 3))
    have hb := (mul_le_mul_of_nonneg_left hw (sq_nonneg (T N p.1 p.2))).trans (hsingle.trans hE)
    apply (le_div_iff₀ (sq_pos_of_pos hn)).2
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    apply (le_div_iff₀ (by positivity : 0 < a^5 * (N : ℝ))).2
    rw [mul_pow, sq_abs]
    convert hb using 1
    ring
  have hterm (p : Fin N × Fin N) :
      |T N p.1 p.2 * basis p k l| ≤ Real.sqrt (C / (a^5 * N)) / (N : ℝ)^2 := by
    have hb : |basis p k l| ≤ 1 := by
      simp only [basis, mode, abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (hcoef p)
  rw [reconstruct he N]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∑ p : Fin N × Fin N, |T N p.1 p.2 * basis p k l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N × Fin N, Real.sqrt (C / (a^5 * N)) / (N : ℝ)^2 :=
      Finset.sum_le_sum fun p _ => hterm p
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp [hn.ne']

/-- Multiplying the mesh size by an odd integer preserves each old midpoint. -/
private def refinedIndex {N : ℕ} (k : Fin N) (r : ℕ) : Fin ((2 * r + 1) * N) :=
  ⟨(2 * r + 1) * k.val + r, by
    have h := Nat.mul_le_mul_left (2 * r + 1) (show k.val + 1 ≤ N by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega⟩

private theorem midpoint_refinedIndex {N : ℕ} (k : Fin N) (r : ℕ) :
    OMA.S_mo_250904.midpoint ((2 * r + 1) * N) (refinedIndex k r) =
      OMA.S_mo_250904.midpoint N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hr : 0 < 2 * (r : ℝ) + 1 := by positivity
  unfold OMA.S_mo_250904.midpoint refinedIndex
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hN.ne', hr.ne']
  ring

theorem printed_iff {f : ℝ × ℝ → ℝ} {T : ∀ N, Fin N → Fin N → ℝ}
    {lambda : ∀ N, Fin N → ℝ} (he : expands f T) (hl : PrintedComparable lambda) :
    uniform (fun N => eigenEnergy (lambda N) (T N)) ↔ VanishesOnMidpoints f := by
  constructor
  · rintro ⟨C, hC⟩ N k l
    obtain ⟨a, _, ha, hl⟩ := hl
    by_contra hnz
    have hpos : 0 < a^5 * |sample N f k l|^2 :=
      mul_pos (pow_pos ha _) (sq_pos_of_pos (abs_pos.mpr hnz))
    obtain ⟨r, hr⟩ := exists_nat_gt (max 2 (max C 0 / (a^5 * |sample N f k l|^2)))
    let M := (2 * r + 1) * N
    have hNM : r ≤ M := by
      calc
        r ≤ (2 * r + 1) * 1 := by omega
        _ ≤ M := Nat.mul_le_mul_left _ (Nat.zero_lt_of_lt k.isLt)
    have hrM : (r : ℝ) ≤ M := by exact_mod_cast hNM
    have hM₂ : 2 ≤ M := by
      exact_mod_cast (show (2 : ℝ) ≤ M from (le_max_left _ _).trans (hr.le.trans hrM))
    have hs := sample_bound (N := M) he ha (le_max_right C 0) hM₂
      (fun i => (hl M hM₂ i).1) ((hC M hM₂).trans (le_max_left C 0))
      (refinedIndex k r) (refinedIndex l r)
    have hsample : sample M f (refinedIndex k r) (refinedIndex l r) = sample N f k l := by
      simp only [M, sample, midpoint_refinedIndex]
    rw [hsample] at hs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hMr : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    rw [Real.sq_sqrt (by positivity)] at hsq
    apply (not_lt_of_ge hsq)
    apply (div_lt_iff₀ (mul_pos (pow_pos ha _) hMr)).2
    have hlarge : max C 0 / (a^5 * |sample N f k l|^2) < (M : ℝ) :=
      (le_max_right _ _).trans_lt (hr.trans_le hrM)
    convert (div_lt_iff₀ hpos).1 hlarge using 1 <;> ring
  · intro hv
    refine ⟨0, fun N hN => ?_⟩
    have hz : sample N f = 0 := by
      funext k l
      exact hv N k l
    have hc (i j : Fin N) : T N i j = 0 := by
      let q : Fin N × Fin N := (i,j)
      have hh := dot_reconstruct (fun p => T N p.1 p.2) q
      rw [← reconstruct he N, hz] at hh
      simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hh
      have hmass : 0 < mass i * mass j := by
        have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        exact mul_pos ((by positivity : 0 < (N : ℝ) / 2).trans_le (mass_bounds i).1)
          ((by positivity : 0 < (N : ℝ) / 2).trans_le (mass_bounds j).1)
      exact (mul_eq_zero.mp hh.symm).resolve_right hmass.ne'
    simp [eigenEnergy, hc]


theorem continuousOn_iff {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f unitSquare) :
    VanishesOnMidpoints f ↔ ∀ p ∈ unitSquare, f p = 0 := by
  constructor
  · rintro hv ⟨x, y⟩ hp
    by_contra hnz
    obtain ⟨d, hd, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf (x, y) hp)
      |f (x, y)| (abs_pos.mpr hnz)
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / d))
    have hNr : 0 < (N : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hN)
    have hNpos : 0 < N := by exact_mod_cast hNr
    obtain ⟨k, hk⟩ := exists_midpoint_near hNpos hp.1
    obtain ⟨l, hl⟩ := exists_midpoint_near hNpos hp.2
    have hNd : 1 / (N : ℝ) < d := by
      apply (div_lt_iff₀ hNr).2
      rw [mul_comm]
      exact (div_lt_iff₀ hd).1 ((le_max_right _ _).trans_lt hN)
    have hdist : dist (OMA.S_mo_250904.midpoint N k, OMA.S_mo_250904.midpoint N l) (x, y) < d := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hk.trans_lt hNd) (hl.trans_lt hNd)
    have hgrid : (OMA.S_mo_250904.midpoint N k, OMA.S_mo_250904.midpoint N l) ∈ unitSquare :=
      ⟨midpoint_mem k, midpoint_mem l⟩
    have hsmall := hδ hgrid hdist
    have hz := hv N k l
    unfold sample at hz
    rw [Real.dist_eq, hz, zero_sub, abs_neg] at hsmall
    exact (lt_irrefl _ hsmall)
  · intro hv N k l
    exact hv _ ⟨midpoint_mem k, midpoint_mem l⟩

/-- Sampling alone permits functions that take nonzero values on the square. -/
theorem nonzero_off_midpoints :
    ∃ f : ℝ × ℝ → ℝ, VanishesOnMidpoints f ∧ f (0, 0) = 1 := by
  classical
  let f : ℝ × ℝ → ℝ := fun p =>
    if ∃ (N : ℕ) (k l : Fin N), p = (OMA.S_mo_250904.midpoint N k,
      OMA.S_mo_250904.midpoint N l) then 0 else 1
  refine ⟨f, ?_, ?_⟩
  · intro N k l
    exact if_pos ⟨N, k, l, rfl⟩
  · apply if_neg
    rintro ⟨N, k, l, h⟩
    have hz : 0 = OMA.S_mo_250904.midpoint N k := congrArg Prod.fst h
    have hpos : 0 < OMA.S_mo_250904.midpoint N k := by
      have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
      unfold OMA.S_mo_250904.midpoint
      positivity
    exact hpos.ne' hz.symm

theorem polynomial_iff {f : ℝ × ℝ → ℝ} {T : ∀ N, Fin N → Fin N → ℝ}
    (he : expands f T) :
    uniform (fun N => eigenEnergy (fun i : Fin N => (i.val + 1 : ℝ)^2) (T N)) ↔
      uniform (fun N => stencilEnergy N (sample N f)) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.pi^10 * C, fun N hN => ?_⟩
    exact (stencil_bounds he hN).2.trans (mul_le_mul_of_nonneg_left (hC N hN) (by positivity))
  · rintro ⟨C, hC⟩
    refine ⟨4 * C, fun N hN => ?_⟩
    change eigenEnergy poly (T N) ≤ 4 * C
    linarith only [(stencil_bounds he hN).1, hC N hN]

end OMA.MidpointSine

open OMA.MidpointSine

theorem OMA.solution : type_of% @OMA.S_mo_250904.main := by
  refine ⟨?_, fun _ hf => continuousOn_iff hf, fun _ _ he => polynomial_iff he⟩
  intro f lambda hl
  constructor
  · rintro ⟨T, he, hu⟩
    exact (printed_iff he hl).1 hu
  · intro hv
    have he : expands f (fun _ _ _ => 0) := by
      intro N k l
      simp [hv N k l]
    exact ⟨_, he, (printed_iff he hl).2 hv⟩
