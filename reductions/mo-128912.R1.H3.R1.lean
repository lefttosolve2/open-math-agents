import OMAReductions.R_mo_128912_R1

open MeasureTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_128912

/-- A quadratic prefactor in a geometric bound can be absorbed into a slightly
larger ratio. The constant is given by a convergent series. -/
theorem absorb_quadratic {q : ℝ} (hq : 0 ≤ q) (hlt : q < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧
      ∀ m : ℕ, (m:ℝ)^2*q^m ≤ C*r^m := by
  let r := (1+q)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hqr : q < r := by dsimp [r]; linarith
  have hru : r < 1 := by dsimp [r]; linarith
  let f := fun n : ℕ => (n:ℝ)^2 * (q/r)^n
  have hf : Summable f := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖q/r‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hq hr.le), div_lt_one hr]; exact hqr)
  have hpos (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  refine ⟨∑' i, f i, r, tsum_nonneg hpos, hr, hru, fun m => ?_⟩
  have h := mul_le_mul_of_nonneg_right (hf.le_tsum m (fun j _ => hpos j)) (pow_nonneg hr.le m)
  have heq : f m * r^m = (m:ℝ)^2*q^m := by
    dsimp [f]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  rw [heq] at h
  exact h

/-- A geometric bound at positive multiples of k gives a geometric bound at
every integer threshold. For natural-valued random variables its tail is antitone. -/
theorem interpolate_geometric {T : ℕ → ℝ≥0∞} (hT : Antitone T) (hone : T 0 ≤ 1)
    {k : ℕ} (hk : 0 < k) {A r : ℝ} (_hA : 0 ≤ A) (hr : 0 < r) (hr1 : r < 1)
    (h : ∀ m : ℕ, 0 < m → T (k*m) ≤ ENNReal.ofReal (A*r^m)) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n, T n ≤ ENNReal.ofReal (C*q^n) := by
  let q := r ^ (k:ℝ)⁻¹
  have hq : 0 < q := Real.rpow_pos_of_pos hr _
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hq1 : q < 1 := Real.rpow_lt_one hr.le hr1 (inv_pos.mpr hk')
  have hqk : q^k = r := Real.rpow_inv_natCast_pow hr.le hk.ne'
  let D := max 1 A
  have hD : 0 ≤ D := le_trans zero_le_one (le_max_left _ _)
  have hstep (m : ℕ) : T (k*m) ≤ ENNReal.ofReal (D*r^m) := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simpa [D] using hone.trans (show 1 ≤ ENNReal.ofReal (max 1 A) by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left (1:ℝ) A))
    · exact (h m hm).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _)))
  refine ⟨D/r, q, div_nonneg hD hr.le, hq.le, hq1, fun n => ?_⟩
  let m := n / k
  have hlo : k*m ≤ n := Nat.mul_div_le _ _
  have hhi : n ≤ k*(m+1) := by
    have hd := Nat.mod_add_div n k
    have hm := Nat.mod_lt n hk
    dsimp [m]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hp : r^(m+1) ≤ q^n := by
    rw [← hqk, ← pow_mul]
    exact pow_le_pow_of_le_one hq.le hq1.le hhi
  refine (hT hlo).trans ((hstep m).trans (ENNReal.ofReal_le_ofReal ?_))
  have heq : D*r^m = (D/r)*r^(m+1) := by rw [pow_succ]; field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left hp (div_nonneg hD hr.le)

end OMA.S_mo_128912

/-!
MO-128912, supercritical branch. The first estimate is a Mecke bound in
finite windows plus a Poisson empty-window estimate. The second is the
fixed-location two-point chemical-distance estimate at positive supercritical
intensity, in a form which includes connected finite clusters. At very high
intensity, a confinement bound already proves the moment directly.
-/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H3_R1

def H1 : Prop := (∀ Y : Sample → Plane, Measurable Y → Measurable (fun ω => hops (sites ω) (Y ω))) ∧
  ∀ (lam : ℝ≥0) (m n : ℕ), 0 < m → 0 < n → ∀ Y : Sample → Plane,
  (∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (Y ω)) →
  ∀ b : ℝ≥0∞, (∀ᵐ x ∂(volume : Measure Plane), dist 0 x ≤ 20*(m:ℝ) →
    processLaw lam {ω | n ≤ (hops (insert x (sites ω)) x).toNat} ≤ b) →
  processLaw lam {ω | n ≤ (hops (sites ω) (Y ω)).toNat} ≤
    (lam : ℝ≥0∞) * (((2*(20*m)+2)^2 : ℕ) : ℝ≥0∞) * b +
    4 * (ENNReal.ofReal (Real.exp (-(lam:ℝ)))) ^ (m^2)

def H2 : Prop := ∀ lam : ℝ≥0, 1 ≤ 9*(lam:ℝ) → (lam:ℝ) < 1024 → criticalIntensity < (lam:ℝ≥0∞) →
  ∃ (k : ℕ) (C q : ℝ), 0 < k ∧ 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ (m : ℕ), 0 < m → ∀ᵐ x ∂(volume : Measure Plane), dist 0 x ≤ 20*(m:ℝ) →
      processLaw lam {ω | k*m ≤ (hops (insert x (sites ω)) x).toNat} ≤ ENNReal.ofReal (C*q^m)

def H3 : Prop := criticalIntensity ≤ 1008 ∧ ∀ lam : ℝ≥0, 1024 ≤ (lam:ℝ) → neighborMomentProperty lam

theorem main : H1 → H2 → H3 → OMA.R_mo_128912_R1.H3 := by
  intro hm hchem hdense _rsw lam hl hsup
  by_cases hbig : 1024 ≤ (lam:ℝ)
  · exact hdense.2 lam hbig
  intro choose hc hd hp
  let X := fun ω => (hops (sites ω) (choose (sites ω))).toNat
  have hmH := hm.1 (fun ω => choose (sites ω)) hc
  have hX : Measurable X := (measurable_of_countable ENat.toNat).comp hmH
  have ht0 : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
      processLaw lam {ω | n ≤ (hops (sites ω) (choose (sites ω))).toNat} ≤ ENNReal.ofReal (C*q^n) := by
    have hgeom := hm.2
    obtain ⟨k,C,q,hk,hC,hq,hq1,ht⟩ := hchem lam hl (lt_of_not_ge hbig) hsup
    obtain ⟨A,s,hA,hs,hs1,hpoly⟩ := absorb_quadratic hq hq1
    let u := Real.exp (-(lam:ℝ))
    have hu : 0 < u := Real.exp_pos _
    have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let r := max s u
    have hr : 0 < r := hs.trans_le (le_max_left s u)
    have hr1 : r < 1 := max_lt hs1 hu1
    let T := fun n : ℕ => processLaw lam {ω | n ≤ (hops (sites ω) (choose (sites ω))).toNat}
    have hT : Antitone T := fun _ _ hn => measure_mono fun _ hx => hn.trans hx
    apply interpolate_geometric hT (prob_le_one (μ := processLaw lam)) hk
      (A := (lam:ℝ)*1764*C*A + 4) (by positivity) hr hr1
    intro m hm
    have hbound := hgeom lam m (k*m) hm (Nat.mul_pos hk hm) (fun ω => choose (sites ω)) hd
      (ENNReal.ofReal (C*q^m)) (ht m hm)
    let K : ℕ := (2*(20*m)+2)^2
    have heq : ENNReal.ofReal ((lam:ℝ)*(K:ℝ)*(C*q^m) + 4*u^(m^2)) =
        (lam:ℝ≥0∞) * (K:ℝ≥0∞) * ENNReal.ofReal (C*q^m) +
        4*(ENNReal.ofReal u)^(m^2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
        ENNReal.ofReal_pow hu.le]
      simp
    have hKm : (K:ℝ) ≤ 1764*(m:ℝ)^2 := by
      have H : 2*(20*m)+2 ≤ 42*m := by omega
      have hh := Nat.pow_le_pow_left H 2
      have hh' : (K:ℝ) ≤ (42*(m:ℝ))^2 := by exact_mod_cast hh
      nlinarith
    have hnear : (lam:ℝ)*(K:ℝ)*(C*q^m) ≤ ((lam:ℝ)*1764*C*A)*r^m := by
      calc
        _ ≤ (lam:ℝ)*(1764*(m:ℝ)^2)*(C*q^m) := by gcongr
        _ = ((lam:ℝ)*1764*C) * ((m:ℝ)^2*q^m) := by ring
        _ ≤ ((lam:ℝ)*1764*C) * (A*s^m) := mul_le_mul_of_nonneg_left (hpoly m) (by positivity)
        _ ≤ ((lam:ℝ)*1764*C) * (A*r^m) := by gcongr; exact le_max_left _ _
        _ = _ := by ring
    have hfar : u^(m^2) ≤ r^m :=
      (pow_le_pow_of_le_one hu.le hu1.le (by nlinarith [Nat.one_le_iff_ne_zero.mpr hm.ne'])).trans
        (pow_le_pow_left₀ hu.le (le_max_right s u) m)
    exact hbound.trans (heq ▸ ENNReal.ofReal_le_ofReal (by nlinarith [hnear,hfar] :
      (lam:ℝ)*(K:ℝ)*(C*q^m) + 4*u^(m^2) ≤ ((lam:ℝ)*1764*C*A + 4)*r^m))
  obtain ⟨C,q,hC,hq,hq1,ht⟩ := ht0
  have hi := integrable_nat_pow_of_geometric_tail X hX hC hq hq1 ht 3
  refine ⟨1,by norm_num,?_⟩
  change Integrable (fun ω => (X ω : ℝ)^((2:ℝ)+1)) (cond (processLaw lam) (connectionEvent choose))
  rw [show (2:ℝ)+1 = (3:ℕ) by norm_num]
  simp only [Real.rpow_natCast]
  have hEvent : MeasurableSet (connectionEvent choose) := (hmH (measurableSet_singleton ⊤)).compl
  apply (integrable_cond_iff_of_zero_off hEvent hp ?_).mpr hi
  intro ω hω
  have htop : hops (sites ω) (choose (sites ω)) = ⊤ := Classical.not_not.mp hω
  simp [X,htop]

end OMA.R_mo_128912_R1_H3_R1
