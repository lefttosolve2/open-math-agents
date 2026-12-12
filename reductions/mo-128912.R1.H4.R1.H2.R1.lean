import OMAReductions.R_mo_128912_R1_H4_R1

/-!
The hypotheses concern actual closed-grain paths in the plane. The four
paths run from radius 4 to radius 16n. The two occupied tips alternate with
the two vacant tips. The occupied loop separates the origin in the square
annulus of inner radius 5n/2 and outer radius 5n.

The first two estimates are the probabilistic inputs from the four-arm and
RSW theories. The third compares their product to the rooted detour after
finite-window thinning, outside gluing and Palm recentering.
-/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H4_R1_H2_R1

/-- The four-arm lower bound with exponent strictly smaller than two. -/
def H1 : Prop :=
  let F := fun (S : Set Plane) (R : ℝ) =>
    let O := ⋃ z : S, closedBall (z:Plane) (1/2)
    let e := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)
    let Z := fun x : Plane => Complex.orthonormalBasisOneI.repr.symm (x-0) / (8*R : ℝ)
    let arc := fun t l : ℝ => e '' Icc t (t+l)
    let arm := fun (U : Set Plane) (a b : Plane) (f : Path a b) =>
      range f ⊆ U ∧ dist a 0 = 4 ∧ dist b 0 = 8*R ∧ ∀ i, 4 ≤ dist (f i) 0 ∧ dist (f i) 0 ≤ 8*R
    ∃ (a b c d u v w x : Plane) (A : Path a u) (B : Path b v) (V : Path c w) (W : Path d x),
      arm O a u A ∧ arm O b v B ∧ arm Oᶜ c w V ∧ arm Oᶜ d x W ∧
      Disjoint (range A) (range B) ∧ Disjoint (range V) (range W) ∧
      ∃ t l : ℝ, 0 < l ∧ l < 2*Real.pi ∧ Z w = e t ∧ Z x = e (t+l) ∧
        Z u ∉ arc (t+l) (2*Real.pi-l) ∧ Z v ∉ arc t l
  ∀ lam : ℝ≥0, 0 < lam → (lam:ℝ≥0∞) = criticalIntensity →
    ∃ s a : ℝ, 0 < s ∧ s < 2 ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      a ≤ (n:ℝ)^s * (processLaw lam).real {ω | F (sites ω) (2*n)}

/-- A uniform lower bound for an occupied circuit at criticality. -/
def H2 : Prop :=
  let C := fun (S : Set Plane) (r : ℝ) =>
    let O := ⋃ z : S, closedBall (z:Plane) (1/2)
    let b := fun x : Plane => max |x 0| |x 1|
    ∃ (a : Plane) (f : Path a a), range f ⊆ O ∧ (∀ x ∈ range f, r ≤ b x ∧ b x ≤ 2*r) ∧
      0 ∉ range f ∧ Bornology.IsBounded (connectedComponentIn (range f)ᶜ 0)
  ∀ lam : ℝ≥0, 0 < lam → (lam:ℝ≥0∞) = criticalIntensity →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (processLaw lam).real {ω | C (sites ω) (5*(2*n)/4)}

/-- For every intensity a positive power arbitrarily near one suffices in
the comparison between the physical events and the rooted detour. -/
def H3 : Prop :=
  let F := fun (S : Set Plane) (R : ℝ) =>
    let O := ⋃ z : S, closedBall (z:Plane) (1/2)
    let e := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)
    let Z := fun x : Plane => Complex.orthonormalBasisOneI.repr.symm (x-0) / (8*R : ℝ)
    let arc := fun t l : ℝ => e '' Icc t (t+l)
    let arm := fun (U : Set Plane) (a b : Plane) (f : Path a b) =>
      range f ⊆ U ∧ dist a 0 = 4 ∧ dist b 0 = 8*R ∧ ∀ i, 4 ≤ dist (f i) 0 ∧ dist (f i) 0 ≤ 8*R
    ∃ (a b c d u v w x : Plane) (A : Path a u) (B : Path b v) (V : Path c w) (W : Path d x),
      arm O a u A ∧ arm O b v B ∧ arm Oᶜ c w V ∧ arm Oᶜ d x W ∧
      Disjoint (range A) (range B) ∧ Disjoint (range V) (range W) ∧
      ∃ t l : ℝ, 0 < l ∧ l < 2*Real.pi ∧ Z w = e t ∧ Z x = e (t+l) ∧
        Z u ∉ arc (t+l) (2*Real.pi-l) ∧ Z v ∉ arc t l
  let C := fun (S : Set Plane) (r : ℝ) =>
    let O := ⋃ z : S, closedBall (z:Plane) (1/2)
    let b := fun x : Plane => max |x 0| |x 1|
    ∃ (a : Plane) (f : Path a a), range f ⊆ O ∧ (∀ x ∈ range f, r ≤ b x ∧ b x ≤ 2*r) ∧
      0 ∉ range f ∧ Bornology.IsBounded (connectedComponentIn (range f)ᶜ 0)
  ∀ (lam : ℝ≥0) (p : ℝ), 1 < p → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    ((processLaw lam).real {ω | F (sites ω) (2*n)})^p *
      (processLaw lam).real {ω | C (sites ω) (5*(2*n)/4)} ≤ K *
      (processLaw lam).real {ω | ∃ x, DelaunayNeighbor (sites ω) x ∧ n ≤ (hops (sites ω) x).toNat}

section
private theorem square_tail_from_product (A C T : ℕ → ℝ) (hA0 : ∀ n, 0 ≤ A n)
    {s a c p K : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < p) (hsp : s*p < 2)
    (hK : 0 ≤ K) (hA : ∀ᶠ n : ℕ in atTop, a ≤ (n:ℝ)^s * A n)
    (hC : ∀ᶠ n : ℕ in atTop, c ≤ C n)
    (hprod : ∀ᶠ n : ℕ in atTop, (A n)^p*C n ≤ K*T n) :
    ∀ B : ℝ, ∃ n : ℕ, B < (n:ℝ)^2 * T n := by
  intro B
  by_contra! hB
  have e : 0 < 2-s*p := by linarith
  have hm : Tendsto (fun n : ℕ => (a^p*c) * (n:ℝ)^(2-s*p)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (mul_pos (Real.rpow_pos_of_pos ha p) hc)).2
      ((tendsto_rpow_atTop e).comp tendsto_natCast_atTop_atTop)
  obtain ⟨n,hhi,han,hcn,hnp,hn⟩ := (hm.eventually (eventually_gt_atTop (K*B)) |>.and
    (hA.and (hC.and (hprod.and (eventually_ge_atTop 1))))).exists
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have har := Real.rpow_le_rpow ha.le han hp.le
  rw [Real.mul_rpow (Real.rpow_nonneg hnpos.le _) (hA0 _),← Real.rpow_mul hnpos.le] at har
  have hlower : a^p*c ≤ (n:ℝ)^(s*p)*(K*T n) := by
    calc
      _ ≤ ((n:ℝ)^(s*p)*(A n)^p)*C n := mul_le_mul har hcn hc.le
        (mul_nonneg (Real.rpow_nonneg hnpos.le _) (Real.rpow_nonneg (hA0 n) _))
      _ = (n:ℝ)^(s*p)*((A n)^p*C n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnp (Real.rpow_nonneg hnpos.le _)
  have hpow : (n:ℝ)^(s*p) * (n:ℝ)^(2-s*p) = (n:ℝ)^2 := by
    rw [← Real.rpow_add hnpos,show s*p+(2-s*p) = 2 by ring,Real.rpow_two]
  have hupper := mul_le_mul_of_nonneg_right hlower (Real.rpow_nonneg hnpos.le (2-s*p))
  have heq : ((n:ℝ)^(s*p)*(K*T n))*(n:ℝ)^(2-s*p) = K*((n:ℝ)^2*T n) := by
    rw [← hpow]
    ring
  rw [heq] at hupper
  exact (not_lt_of_ge (hupper.trans (mul_le_mul_of_nonneg_left (hB n) hK))) hhi

end

theorem main : H1 → H2 → H3 → OMA.R_mo_128912_R1_H4_R1.H2 := by
  intro four circuit compare _rsw lam hlam _ hcrit
  obtain ⟨s,a,hs,hs2,ha,harm⟩ := four lam hlam hcrit
  obtain ⟨c,hc,hcir⟩ := circuit lam hlam hcrit
  let p := (2+s)/(2*s)
  have hp : 1 < p := by dsimp [p]; apply (lt_div_iff₀ (by positivity)).2; linarith
  have hsp : s*p < 2 := by dsimp [p]; field_simp; nlinarith
  obtain ⟨K,hK,hm⟩ := compare lam p hp
  have hsquare := square_tail_from_product _ _ _ (fun _ => measureReal_nonneg) ha hc (by linarith : 0 < p)
    hsp hK harm hcir hm
  intro ε hε B
  obtain ⟨n,hn⟩ := hsquare (max B 0)
  have hne : n ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hn
    exact (not_lt_of_ge (le_max_right B 0)) hn
  have hone : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hpow : (n:ℝ)^2 ≤ (n:ℝ)^(2+ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hone (by linarith)
  exact ⟨n,((le_max_left B 0).trans_lt hn).trans_le (mul_le_mul_of_nonneg_right hpow measureReal_nonneg)⟩

end OMA.R_mo_128912_R1_H4_R1_H2_R1
