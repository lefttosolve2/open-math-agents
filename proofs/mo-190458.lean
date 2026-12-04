import OMAStatements.S_mo_190458

-- Problem: Local limit theorem for an infinite dimensional integer lattice
-- Upstream: formal-conjectures statements/mo-190458.lean:0 (declaration OMA.S_mo_190458.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Assembled from the merged reduction reductions/mo-190458.R1.lean (its `main` is inlined at the end),
-- the merged proofs of R1.H1 and R1.H2 (proofs/mo-190458.R1.H1.lean, R1.H2.lean, inlined verbatim),
-- the proof of R1.H4 by zianyanLean (open batch PR 189707, inlined verbatim),
-- and a new proof of R1.H3 (Stirling bounds per coordinate; namespace OMAH3).

namespace OMAH1

open OMA.S_mo_190458 Filter
open scoped Topology

private theorem half_choose (n k : ℕ) : (n+1).choose k ≤ 2^n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => decide
      | succ k => rw [Nat.choose_eq_zero_of_lt (by omega : 0+1 < k.succ.succ)]; exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => simp only [Nat.choose_zero_right]; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    | succ k =>
      rw [Nat.choose_succ_succ, pow_succ]
      simpa only [Nat.mul_two] using Nat.add_le_add (ih k) (ih k.succ)

private theorem fair_bound (n k : ℕ) : binMass (n+1) (1/2) k ≤ 1/2 := by
  by_cases hk : k ≤ n+1
  · have c : ((n+1).choose k : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast half_choose n k
    unfold binMass
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_of_le hk, div_pow]
    simp only [one_pow]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [pow_succ]
    linarith
  · simp [binMass, Nat.choose_eq_zero_of_lt (by omega : n+1 < k)]

private theorem h1 : ∀ n : ℕ, 0 < n → ∀ k, pointMass n (fun _ => 1/2) k = 0 := by
  intro n hn k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a := cylinder (m+1) (fun _ => 1/2) k
  have nonneg (d : ℕ) : 0 ≤ a d := by
    apply Finset.prod_nonneg
    intro j _
    dsimp [binMass]
    positivity
  have bound (d : ℕ) : a d ≤ (1/2 : ℝ)^d := by
    calc
      _ ≤ ∏ _j ∈ Finset.range d, (1/2 : ℝ) := by
        apply Finset.prod_le_prod
        · intro j _
          dsimp [binMass]
          positivity
        · intro j _
          exact fair_bound m _
      _ = _ := by simp
  have lower : 0 ≤ ⨅ d, a d := le_ciInf nonneg
  have below (d : ℕ) : (⨅ j, a j) ≤ (1/2 : ℝ)^d :=
    (ciInf_le ⟨0, by rintro _ ⟨j,rfl⟩; exact nonneg j⟩ d).trans (bound d)
  have lim : Tendsto (fun d : ℕ => (1/2 : ℝ)^d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds lim below) lower

end OMAH1

namespace OMAH2

open OMA.S_mo_190458 Filter
open scoped Topology

private theorem bin_bounds (n k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ binMass n p k ∧ binMass n p k ≤ 1 := by
  have pos (j : ℕ) : 0 ≤ binMass n p j := by
    unfold binMass
    positivity
  refine ⟨pos _, ?_⟩
  by_cases hk : k ≤ n
  · have probSum : ∑ j ∈ Finset.range (n+1), binMass n p j = 1 := by
      unfold binMass
      rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]
    rw [← probSum]
    exact Finset.single_le_sum (fun j _ => pos j) (Finset.mem_range.mpr (by omega))
  · simp [binMass, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem bounds (n j k : ℕ) : 0 ≤ binMass n (prob j) k ∧ binMass n (prob j) k ≤ 1 :=
  bin_bounds n k _ (by unfold prob; positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem lower (n : ℕ) (k : ℕ → ℕ) :
    BddBelow (Set.range (cylinder n prob k)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d,rfl⟩
  exact Finset.prod_nonneg fun j _ => (bounds n j (k j)).1

private theorem cyl_lim (n : ℕ) (k : ℕ → ℕ) :
    Tendsto (cylinder n prob k) atTop (𝓝 (pointMass n prob k)) := by
  apply tendsto_atTop_ciInf _ (lower n k)
  apply antitone_nat_of_succ_le
  intro d
  simp only [cylinder, Finset.prod_range_succ]
  apply mul_le_of_le_one_right
  · exact Finset.prod_nonneg fun j _ => (bounds n j (k j)).1
  · exact (bounds n d (k d)).2

private theorem h2 : ∀ n d (k : ℕ → ℕ), 0 < modalMass n →
    (∀ j, d ≤ j → k j = mode n j) →
    pointMass n prob k / modalMass n = cylinder n prob k d / cylinder n prob (mode n) d := by
  intro n d k hm tail
  have cpos : 0 < cylinder n prob (mode n) d :=
    lt_of_lt_of_le hm (ciInf_le (lower n (mode n)) d)
  apply (div_eq_div_iff hm.ne' cpos.ne').2
  have eventuallyEq : (fun D => cylinder n prob k D * cylinder n prob (mode n) d) =ᶠ[atTop]
      (fun D => cylinder n prob k d * cylinder n prob (mode n) D) := by
    filter_upwards [eventually_ge_atTop d] with D hd
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
    simp only [cylinder, Finset.prod_range_add]
    have eq : (∏ j ∈ Finset.range r, binMass n (prob (d+j)) (k (d+j))) =
        ∏ j ∈ Finset.range r, binMass n (prob (d+j)) (mode n (d+j)) :=
      Finset.prod_congr rfl fun j _ => by rw [tail (d+j) (by omega)]
    rw [eq]
    ring
  exact tendsto_nhds_unique_of_eventuallyEq
    ((cyl_lim n k).mul_const _) ((cyl_lim n (mode n)).const_mul _) eventuallyEq

end OMAH2


open OMA.S_mo_190458 Filter
open scoped Topology BigOperators

namespace OMAH4
noncomputable section

-- A first-order log estimate suffices when applied to adjacent masses.
private theorem log_error {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx' := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  have hupper := Real.log_le_sub_one_of_pos hpos
  have hlower := Real.one_sub_inv_le_log_of_pos hpos
  have heq : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
    field_simp [hpos.ne']; ring
  have hbound : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith)]
  exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩

private theorem bin_pos {n k : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : k ≤ n) : 0 < binMass n p k := by
  unfold binMass
  exact mul_pos (mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hq) _))
    (by exact_mod_cast Nat.choose_pos hk)

private theorem bin_succ {n i : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hi : i < n) :
    binMass n p (i + 1) / binMass n p i =
      (p * ((n : ℝ) - i)) / ((1 - p) * ((i : ℝ) + 1)) := by
  have hch : (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (n.choose i : ℝ) * ((n : ℝ) - i) := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n i)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le] using h
  have hs : n - i = n - (i + 1) + 1 := by omega
  apply (div_eq_div_iff (bin_pos hp hq hi.le).ne'
    (mul_pos (sub_pos.mpr hq) (by positivity)).ne').2
  unfold binMass
  conv_rhs => rw [hs, pow_succ (1 - p)]
  rw [pow_succ p]
  calc
    _ = (p ^ i * (1 - p) ^ (n - (i + 1)) * p * (1 - p)) *
        ((n.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) := by ring
    _ = _ := by rw [hch]; ring

private def adjusted (n : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  Real.log (binMass n p i) + ((i : ℝ) - n * p) ^ 2 / (2 * ((n : ℝ) * p * (1 - p)))

private def stepConstant (B : ℝ) : ℝ := 4 * (B + 1) ^ 2 + 1

private theorem scaled_error {B μ t d : ℝ} (hB : 1 ≤ B) (hμ : 0 < μ)
    (hs : 2 * (B + 1) ≤ Real.sqrt μ) (hd : μ ≤ d)
    (ht : |t| ≤ (B + 1) * Real.sqrt μ) :
    |t / d| ≤ 1 / 2 ∧ (t / d) ^ 2 ≤ (B + 1) ^ 2 / μ := by
  have hspos := Real.sqrt_pos.2 hμ
  have hdpos := hμ.trans_le hd
  have hsq := Real.sq_sqrt hμ.le
  have hB' : 0 ≤ B + 1 := by linarith
  have hz : |t / d| ≤ (B + 1) / Real.sqrt μ := by
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
    calc
      |t| ≤ (B + 1) * Real.sqrt μ := ht
      _ = (B + 1) / Real.sqrt μ * (Real.sqrt μ) ^ 2 := by
        field_simp [hspos.ne']
      _ = (B + 1) / Real.sqrt μ * μ := by rw [hsq]
      _ ≤ (B + 1) / Real.sqrt μ * d :=
        mul_le_mul_of_nonneg_left hd (div_nonneg hB' hspos.le)
  refine ⟨hz.trans ((div_le_iff₀ hspos).2 (by linarith)), ?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg (t / d)) hz 2
  simpa only [sq_abs, div_pow, hsq] using hh

private theorem adjusted_step {n i : ℕ} {p B : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hi : i < n) (hB : 1 ≤ B)
    (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (hw : |(i : ℝ) - (n : ℝ) * p| ≤ B * Real.sqrt ((n : ℝ) * p)) :
    |adjusted n p (i + 1) - adjusted n p i| ≤ stepConstant B / ((n : ℝ) * p) := by
  let μ : ℝ := n * p
  let ν : ℝ := n * (1 - p)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 - p := by linarith
  have hμ : 0 < μ := mul_pos hn hp
  have hν : 0 < ν := mul_pos hn hq
  have hμν : μ ≤ ν := mul_le_mul_of_nonneg_left (by linarith) hn.le
  let u : ℝ := (μ - i) / ν
  let w : ℝ := ((i : ℝ) + 1 - μ) / μ
  have huw := scaled_error hB hμ hs hμν (t := μ - (i : ℝ)) (by
    rw [abs_sub_comm]
    exact hw.trans (by nlinarith [Real.sqrt_nonneg μ]))
  have hww := scaled_error hB hμ hs le_rfl (t := (i : ℝ) + 1 - μ) (by
    rw [show (i : ℝ) + 1 - μ = ((i : ℝ) - μ) + 1 by ring]
    calc
      _ ≤ |(i : ℝ) - μ| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ (B + 1) * Real.sqrt μ := by
        rw [abs_one]
        change |(i : ℝ) - μ| ≤ B * Real.sqrt μ at hw
        change 2 * (B + 1) ≤ Real.sqrt μ at hs
        nlinarith)
  change |u| ≤ 1 / 2 ∧ u ^ 2 ≤ _ at huw
  change |w| ≤ 1 / 2 ∧ w ^ 2 ≤ _ at hww
  have hu0 : 0 < 1 + u := by linarith [(abs_le.mp huw.1).1]
  have hw0 : 0 < 1 + w := by linarith [(abs_le.mp hww.1).1]
  have hratio : binMass n p (i + 1) / binMass n p i = (1 + u) / (1 + w) := by
    rw [bin_succ hp (by linarith) hi]
    dsimp [u, w, μ, ν] at *
    field_simp [hn.ne', hp.ne', hq.ne'] <;> ring
  have hlog : Real.log (binMass n p (i + 1)) - Real.log (binMass n p i) =
      Real.log (1 + u) - Real.log (1 + w) := by
    rw [← Real.log_div (bin_pos hp (by linarith) (by omega : i + 1 ≤ n)).ne'
      (bin_pos hp (by linarith) hi.le).ne', hratio, Real.log_div hu0.ne' hw0.ne']
  let δ : ℝ := (((i : ℝ) + 1 - μ) ^ 2 - ((i : ℝ) - μ) ^ 2) / (2 * (μ * (1 - p)))
  have hδ : u - w + δ = 1 / (2 * ν) - 1 / (2 * μ) := by
    dsimp [u, w, δ, μ, ν]
    field_simp [hn.ne', hp.ne', hq.ne'] <;> ring
  have hcorr : |u - w + δ| ≤ 1 / μ := by
    rw [hδ, abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hμν (by norm_num))))]
    have hhalf : 1 / (2 * μ) ≤ 1 / μ :=
      one_div_le_one_div_of_le hμ (by linarith)
    linarith [show 0 ≤ 1 / (2 * ν) by positivity]
  have heq : adjusted n p (i + 1) - adjusted n p i =
      (Real.log (1 + u) - u) - (Real.log (1 + w) - w) + (u - w + δ) := by
    calc
      _ = (Real.log (binMass n p (i + 1)) - Real.log (binMass n p i)) + δ := by
        simp only [adjusted, Nat.cast_add, Nat.cast_one, δ, μ, sub_div]
        ring
      _ = _ := by rw [hlog]; ring
  rw [heq]
  calc
    _ ≤ |Real.log (1 + u) - u| + |Real.log (1 + w) - w| + |u - w + δ| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (Real.log (1 + u) - u) (-(Real.log (1 + w) - w)))
    _ ≤ 2 * u ^ 2 + 2 * w ^ 2 + 1 / μ :=
      add_le_add (add_le_add (log_error huw.1) (log_error hww.1)) hcorr
    _ ≤ 2 * ((B + 1) ^ 2 / μ) + 2 * ((B + 1) ^ 2 / μ) + 1 / μ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left huw.2 (by norm_num : 0 ≤ (2 : ℝ)))
        (mul_le_mul_of_nonneg_left hww.2 (by norm_num : 0 ≤ (2 : ℝ)))) le_rfl
    _ = _ := by unfold stepConstant; ring

private def coordConstant (B : ℝ) : ℝ := 2 * B * stepConstant B

-- Telescoping the adjacent estimate across a central window.
private theorem adjusted_interval {n a b : ℕ} {p B : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hn : 0 < n) (hB : 1 ≤ B)
    (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (ha : |(a : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p))
    (hb : |(b : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p)) (hab : a ≤ b) :
    |adjusted n p b - adjusted n p a| ≤ coordConstant B / Real.sqrt ((n : ℝ) * p) := by
  let μ : ℝ := n * p
  let s := Real.sqrt μ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hμ : 0 < μ := mul_pos hn' hp
  have hμn : μ ≤ (n : ℝ) / 2 := by
    simpa only [μ, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hp2 hn'.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hμ
  have hs2 : s ^ 2 = μ := Real.sq_sqrt hμ.le
  change 2 * (B + 1) ≤ s at hs
  change |(a : ℝ) - μ| ≤ B * s at ha
  change |(b : ℝ) - μ| ≤ B * s at hb
  have hwidth : B * s ≤ μ / 2 := by
    nlinarith [mul_nonneg hs0.le (show 0 ≤ s / 2 - B by linarith)]
  have hbn : b ≤ n := by
    have hb' := (abs_le.mp hb).2
    have : (b : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hD : 0 ≤ stepConstant B := by unfold stepConstant; positivity
  have htot : ∑ i ∈ Finset.Ico a b, (adjusted n p (i + 1) - adjusted n p i) =
      adjusted n p b - adjusted n p a := by
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  rw [← htot]
  calc
    _ ≤ ∑ i ∈ Finset.Ico a b, |adjusted n p (i + 1) - adjusted n p i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico a b, stepConstant B / μ := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
      have hai' : (a : ℝ) ≤ i := by exact_mod_cast hai
      have hib' : (i : ℝ) ≤ b := by exact_mod_cast hib.le
      have hw : |(i : ℝ) - μ| ≤ B * s :=
        abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩
      exact adjusted_step hp hp2 (hib.trans_le hbn) hB hs hw
    _ = ((b : ℝ) - a) * (stepConstant B / μ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab]
    _ ≤ (2 * B * s) * (stepConstant B / μ) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hD hμ.le)
      linarith [(abs_le.mp hb).2, (abs_le.mp ha).1]
    _ = coordConstant B / s := by
      unfold coordConstant
      rw [← hs2]
      field_simp [hs0.ne']

private theorem adjusted_bound {n a b : ℕ} {p B : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hn : 0 < n) (hB : 1 ≤ B)
    (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (ha : |(a : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p))
    (hb : |(b : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p)) :
    |adjusted n p a - adjusted n p b| ≤ coordConstant B / Real.sqrt ((n : ℝ) * p) := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm]
    exact adjusted_interval hp hp2 hn hB hs ha hb h
  · exact adjusted_interval hp hp2 hn hB hs hb ha h

private theorem prob_eq (j : ℕ) : prob j = 1 / (2 : ℝ) ^ (j + 1) := by
  rw [prob, div_pow, one_pow]

private theorem prob_pos (j : ℕ) : 0 < prob j := by
  rw [prob_eq]
  positivity

private theorem prob_half (j : ℕ) : prob j ≤ 1 / 2 := by
  rw [prob_eq]
  exact one_div_le_one_div_of_le (by norm_num) (by
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ j + 1 by omega)))

private theorem mode_dist (n j : ℕ) : |(mode n j : ℝ) - n * prob j| ≤ 1 := by
  let d : ℕ := 2 ^ (j + 1)
  let m := mode n j
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : m * d ≤ n + 1 := Nat.div_mul_le_self _ _
  have hl : n + 1 < (m + 1) * d := by
    have hre := Nat.mod_add_div (n + 1) d
    have hrem := Nat.mod_lt (n + 1) hd
    change (n + 1) % d + d * m = n + 1 at hre
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m d]
    omega
  have hu' : (m : ℝ) * d ≤ (n : ℝ) + 1 := by exact_mod_cast hu
  have hl' : (n : ℝ) + 1 < ((m : ℝ) + 1) * d := by exact_mod_cast hl
  have he : prob j = 1 / (d : ℝ) := by rw [prob_eq]; norm_cast
  rw [he, mul_one_div]
  change |(m : ℝ) - (n : ℝ) / d| ≤ 1
  apply abs_le.mpr
  constructor
  · have hh : (n : ℝ) / d ≤ (m : ℝ) + 1 := (div_le_iff₀ hd').2 (by linarith)
    linarith
  · have hh : (m : ℝ) ≤ ((n : ℝ) / d) + 1 := by
      have hh : (m : ℝ) ≤ ((n : ℝ) + d) / d := (le_div_iff₀ hd').2 (by linarith)
      rwa [add_div, div_self hd'.ne'] at hh
    linarith

private theorem dim_pow {n : ℕ} (hn : 0 < n) : (2 : ℝ) ^ (dim n) ≤ Real.sqrt n := by
  have h : 2 * dim n ≤ Nat.log 2 n := by unfold dim; omega
  have hd : (2 : ℕ) ^ (2 * dim n) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans
      (Nat.pow_log_le_self 2 hn.ne')
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, Nat.mul_comm (dim n) 2]
  exact_mod_cast hd

private theorem mean_ge {n j : ℕ} (hn : 0 < n) (hj : j < dim n) :
    Real.sqrt n ≤ (n : ℝ) * prob j := by
  rw [prob_eq, mul_one_div]
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (j + 1))).2
  calc
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j + 1 ≤ dim n)).trans
        (dim_pow hn)) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg n)

private theorem geom_bound (d : ℕ) :
    ∑ j ∈ Finset.range d, Real.sqrt 2 ^ (j + 1) ≤ 4 * Real.sqrt 2 ^ d := by
  have hr0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 4 / 3 ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (by norm_num) hr0).1
    rw [hr2]
    norm_num
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ]
      have hm := mul_le_mul_of_nonneg_right hr (pow_nonneg hr0 d)
      rw [pow_succ (Real.sqrt 2) d]
      linarith

private theorem sum_recip_sqrt {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range (dim n), 1 / Real.sqrt ((n : ℝ) * prob j) ≤
      4 / Real.sqrt (Real.sqrt n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  have ht := Real.sqrt_pos.2 hs
  have hr (j : ℕ) : Real.sqrt ((n : ℝ) * prob j) = Real.sqrt n / Real.sqrt 2 ^ (j + 1) := by
    have he : (Real.sqrt 2 ^ (j + 1)) ^ 2 = (2 : ℝ) ^ (j + 1) := by
      rw [← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    rw [prob_eq, mul_one_div, Real.sqrt_div (Nat.cast_nonneg n), ← he, Real.sqrt_sq (by positivity)]
  simp_rw [hr, one_div_div]
  rw [← show (∑ j ∈ Finset.range (dim n), Real.sqrt 2 ^ (j + 1)) / Real.sqrt n =
      (∑ j ∈ Finset.range (dim n), Real.sqrt 2 ^ (j + 1) / Real.sqrt n) by
    simp only [div_eq_mul_inv, Finset.sum_mul]]
  have hh : Real.sqrt 2 ^ dim n ≤ Real.sqrt (Real.sqrt n) := by
    apply (sq_le_sq₀ (by positivity) ht.le).1
    rw [Real.sq_sqrt hs.le, ← pow_mul, Nat.mul_comm (dim n) 2, pow_mul,
      Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    exact dim_pow hn
  calc
    _ ≤ (4 * Real.sqrt 2 ^ dim n) / Real.sqrt n :=
      div_le_div_of_nonneg_right (geom_bound _) hs.le
    _ ≤ (4 * Real.sqrt (Real.sqrt n)) / Real.sqrt n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hs.le
    _ = _ := by
      apply (div_eq_div_iff hs.ne' ht.ne').2
      rw [mul_assoc, Real.mul_self_sqrt hs.le]

private theorem window_le {n k : ℕ} {p B : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hn : 0 < n) (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (hw : |(k : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p)) : k ≤ n := by
  let μ : ℝ := n * p
  let s := Real.sqrt μ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hμ : 0 < μ := mul_pos hn' hp
  have hμn : μ ≤ (n : ℝ) / 2 := by
    simpa only [μ, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hp2 hn'.le
  have hs2 : s ^ 2 = μ := Real.sq_sqrt hμ.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg μ
  change 2 * (B + 1) ≤ s at hs
  change |(k : ℝ) - μ| ≤ B * s at hw
  have hwidth : B * s ≤ μ / 2 := by
    nlinarith [mul_nonneg hs0 (show 0 ≤ s / 2 - B by linarith)]
  have hh : (k : ℝ) ≤ (n : ℝ) := by linarith [(abs_le.mp hw).2]
  exact_mod_cast hh

private theorem log_comparison {n : ℕ} (k : ℕ → ℕ)
    (hk : ∀ j < dim n, k j ≤ n) (hm : ∀ j < dim n, mode n j ≤ n) :
    (cylinder n prob k (dim n) / cylinder n prob (mode n) (dim n)) / gaussRatio n k =
      Real.exp (∑ j ∈ Finset.range (dim n),
        (adjusted n (prob j) (k j) - adjusted n (prob j) (mode n j))) := by
  have hk' : ∀ j ∈ Finset.range (dim n), 0 < binMass n (prob j) (k j) := by
    intro j hj
    exact bin_pos (prob_pos j) ((prob_half j).trans_lt (by norm_num)) (hk j (Finset.mem_range.mp hj))
  have hm' : ∀ j ∈ Finset.range (dim n), 0 < binMass n (prob j) (mode n j) := by
    intro j hj
    exact bin_pos (prob_pos j) ((prob_half j).trans_lt (by norm_num)) (hm j (Finset.mem_range.mp hj))
  have hK : 0 < cylinder n prob k (dim n) := Finset.prod_pos hk'
  have hM : 0 < cylinder n prob (mode n) (dim n) := Finset.prod_pos hm'
  have hG : 0 < gaussRatio n k := Real.exp_pos _
  rw [← Real.exp_log (div_pos (div_pos hK hM) hG)]
  congr 1
  rw [Real.log_div (div_pos hK hM).ne' hG.ne', Real.log_div hK.ne' hM.ne', gaussRatio, Real.log_exp]
  unfold cylinder
  rw [Real.log_prod (fun j hj => (hk' j hj).ne'), Real.log_prod (fun j hj => (hm' j hj).ne'),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold adjusted variance
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end OMAH4

namespace OMAH4
private theorem h4 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ → ℕ, central n A k →
      |(cylinder n prob k (dim n) / cylinder n prob (mode n) (dim n)) /
        gaussRatio n k - 1| ≤ C / Real.sqrt (Real.sqrt n) := by
  intro A hA
  let B := A + 1
  let K := coordConstant B
  let L := 4 * K
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hK : 0 < K := by dsimp [K, coordConstant, stepConstant]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨2 * L, by positivity, ?_⟩
  have hT : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hLarge : ∀ᶠ n : ℕ in atTop, max (2 * (B + 1)) L ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
    hT.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLarge] with n hn hlarge
  intro k hk
  have hn' : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
  have ht : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hnR)
  have hwindows (j : ℕ) (hj : j < dim n) :
      (2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * prob j)) ∧
      (|(k j : ℝ) - (n : ℝ) * prob j| ≤ B * Real.sqrt ((n : ℝ) * prob j)) ∧
      (|(mode n j : ℝ) - (n : ℝ) * prob j| ≤ B * Real.sqrt ((n : ℝ) * prob j)) := by
    let μ : ℝ := n * prob j
    have hμ : 0 < μ := mul_pos hnR (prob_pos j)
    have hs : 2 * (B + 1) ≤ Real.sqrt μ :=
      ((le_max_left _ _).trans hlarge).trans (Real.sqrt_le_sqrt (mean_ge hn' hj))
    have hv : variance n j ≤ μ := by
      show μ * (1 - prob j) ≤ μ
      nlinarith [mul_nonneg hμ.le (prob_pos j).le]
    refine ⟨hs, ?_, ?_⟩
    · calc
        _ ≤ A * Real.sqrt (variance n j) := hk j hj
        _ ≤ A * Real.sqrt μ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hA.le
        _ ≤ B * Real.sqrt μ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.sqrt_nonneg _)
    · refine (mode_dist n j).trans ?_
      have h1 : 1 ≤ Real.sqrt μ := by linarith
      simpa only [one_mul] using mul_le_mul hB h1 (by norm_num) (by linarith : 0 ≤ B)
  rw [log_comparison k
    (fun j hj => window_le (prob_pos j) (prob_half j) hn' (hwindows j hj).1 (hwindows j hj).2.1)
    (fun j hj => window_le (prob_pos j) (prob_half j) hn' (hwindows j hj).1 (hwindows j hj).2.2)]
  let S := ∑ j ∈ Finset.range (dim n), (adjusted n (prob j) (k j) - adjusted n (prob j) (mode n j))
  change |Real.exp S - 1| ≤ _
  have herr : |S| ≤ L / Real.sqrt (Real.sqrt (n : ℝ)) := by
    dsimp only [S]
    calc
      _ ≤ ∑ j ∈ Finset.range (dim n), |adjusted n (prob j) (k j) - adjusted n (prob j) (mode n j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (dim n), K * (1 / Real.sqrt ((n : ℝ) * prob j)) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hs, hc, hm⟩ := hwindows j (Finset.mem_range.mp hj)
        rw [mul_one_div]
        exact adjusted_bound (prob_pos j) (prob_half j) hn' hB hs hc hm
      _ = K * (∑ j ∈ Finset.range (dim n), 1 / Real.sqrt ((n : ℝ) * prob j)) := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        calc
          _ ≤ K * (4 / Real.sqrt (Real.sqrt (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_recip_sqrt hn') hK.le
          _ = _ := by dsimp [L]; ring
  have hsmall : |S| ≤ 1 := herr.trans ((div_le_iff₀ ht).2 (by
    simpa only [one_mul] using (le_max_right (2 * (B + 1)) L).trans hlarge))
  calc
    _ ≤ 2 * |S| := Real.abs_exp_sub_one_le hsmall
    _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left herr (by norm_num : 0 ≤ (2 : ℝ))

end OMAH4

namespace OMAH3
open OMA.S_mo_190458 Filter
open scoped Topology


private theorem binLog_logfact_lower (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * Real.log m - m + Real.log m / 2 ≤ Real.log (m.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h2 : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

private theorem binLog_logfact_upper (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ (m:ℝ) * Real.log m - m + Real.log m / 2 + 1 := by
  have hf := Stirling.log_stirlingSeq_formula m
  have hanti : Stirling.stirlingSeq m ≤ Real.exp 1 / Real.sqrt 2 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (m-1))
    simp only [Function.comp, Nat.succ_eq_add_one] at this
    rw [Nat.sub_add_cancel hm, zero_add, Stirling.stirlingSeq_one] at this
    exact this
  have hpos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m-1, by omega⟩
    exact Stirling.stirlingSeq'_pos j
  have hlog : Real.log (Stirling.stirlingSeq m) ≤ 1 - Real.log 2 / 2 := by
    have := Real.log_le_log hpos hanti
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (by norm_num)] at this
    exact this
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e1 : Real.log (2 * (m:ℝ)) = Real.log 2 + Real.log m :=
    Real.log_mul (by norm_num) hm'.ne'
  have e2 : Real.log ((m:ℝ) / Real.exp 1) = Real.log m - 1 := by
    rw [Real.log_div hm'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [e1, e2] at hf
  linarith

/-- Gibbs upper bound: `x log(y/x) ≤ y - x`. -/
private theorem binLog_gibbs_upper (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (y / x) ≤ y - x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have : x * (y / x - 1) = y - x := by field_simp
  nlinarith

/-- Gibbs lower bound: `x - x^2/y ≤ x log(y/x)`. -/
private theorem binLog_gibbs_lower (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x - x^2 / y ≤ x * Real.log (y / x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have e : Real.log (x / y) = - Real.log (y / x) := by
    rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']; ring
  have : x * (x / y - 1) = x^2 / y - x := by field_simp
  nlinarith

/-- The relative-entropy part `G` lies in `[-4, 0]`. -/
private theorem binLog_G (x y p : ℝ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hkp : |x - (x+y)*p| ≤ 1) (hnp : 1/2 ≤ (x+y)*p) :
    -4 ≤ x * (Real.log (x+y) + Real.log p - Real.log x)
        + y * (Real.log (x+y) + Real.log (1-p) - Real.log y) ∧
    x * (Real.log (x+y) + Real.log p - Real.log x)
        + y * (Real.log (x+y) + Real.log (1-p) - Real.log y) ≤ 0 := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hN : 0 < x + y := by linarith
  have hq : 0 < 1 - p := by linarith
  have hNp : 0 < (x + y) * p := by positivity
  have hNq : 0 < (x + y) * (1 - p) := by positivity
  have eL1 : Real.log ((x + y) * p / x) = Real.log (x + y) + Real.log p - Real.log x := by
    rw [Real.log_div hNp.ne' hx.ne', Real.log_mul hN.ne' hp.ne']
  have eL2 : Real.log ((x + y) * (1 - p) / y)
      = Real.log (x + y) + Real.log (1 - p) - Real.log y := by
    rw [Real.log_div hNq.ne' hy.ne', Real.log_mul hN.ne' hq.ne']
  have G1u := binLog_gibbs_upper x ((x + y) * p) hx hNp
  have G2u := binLog_gibbs_upper y ((x + y) * (1 - p)) hy hNq
  have G1l := binLog_gibbs_lower x ((x + y) * p) hx hNp
  have G2l := binLog_gibbs_lower y ((x + y) * (1 - p)) hy hNq
  rw [eL1] at G1u G1l
  rw [eL2] at G2u G2l
  have hd2 : (x - (x + y) * p)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hkp
  have hpq : p ≤ 1 - p := by linarith
  have hNpq : (x + y) * p ≤ (x + y) * (1 - p) := mul_le_mul_of_nonneg_left hpq hN.le
  have k1 : x - x^2 / ((x + y) * p)
      = -(x - (x + y) * p) - (x - (x + y) * p)^2 / ((x + y) * p) := by
    field_simp; ring
  have k2 : y - y^2 / ((x + y) * (1 - p))
      = (x - (x + y) * p) - (x - (x + y) * p)^2 / ((x + y) * (1 - p)) := by
    field_simp; ring
  have k1b : (x - (x + y) * p)^2 / ((x + y) * p) ≤ 2 := by
    rw [div_le_iff₀ hNp]; linarith
  have k2b : (x - (x + y) * p)^2 / ((x + y) * (1 - p)) ≤ 2 := by
    rw [div_le_iff₀ hNq]; linarith
  rw [k1] at G1l
  rw [k2] at G2l
  constructor
  · linarith
  · linarith

/-- The half-log part: `log((x+y)^2 p / (x y)) ∈ [-2, 11]`. -/
private theorem binLog_R (x y p : ℝ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hkp : |x - (x+y)*p| ≤ 1) (hnp : 1/2 ≤ (x+y)*p) :
    -2 ≤ 2 * Real.log (x+y) + Real.log p - Real.log x - Real.log y ∧
    2 * Real.log (x+y) + Real.log p - Real.log x - Real.log y ≤ 11 := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hN : 0 < x + y := by linarith
  have hd := abs_le.mp hkp
  have hNp_le : (x + y) * p ≤ (x + y) * (1/2) := mul_le_mul_of_nonneg_left hp2 hN.le
  have hx3 : (x + y) * p / 3 ≤ x := by linarith
  have hy4 : (x + y) / 4 ≤ y := by linarith
  have hxu : x ≤ 3 * ((x + y) * p) := by linarith
  have hR1 : (x + y) * p / 3 * ((x + y) / 4) ≤ x * y :=
    mul_le_mul hx3 hy4 (by positivity) hx.le
  have hR2 : x * y ≤ 3 * ((x + y) * p) * (x + y) :=
    mul_le_mul hxu (by linarith) hy.le (by positivity)
  have hxy : 0 < x * y := by positivity
  have hN2p : 0 < (x + y)^2 * p := by positivity
  have R1 : Real.log ((x + y)^2 * p / (x * y)) ≤ 11 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hN2p hxy)
    have : (x + y)^2 * p / (x * y) ≤ 12 := by
      rw [div_le_iff₀ hxy]; linarith
    linarith
  have R2 : Real.log ((x * y) / ((x + y)^2 * p)) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hxy hN2p)
    have : (x * y) / ((x + y)^2 * p) ≤ 3 := by
      rw [div_le_iff₀ hN2p]; linarith
    linarith
  have eR1 : Real.log ((x + y)^2 * p / (x * y))
      = 2 * Real.log (x + y) + Real.log p - Real.log x - Real.log y := by
    rw [Real.log_div hN2p.ne' hxy.ne', Real.log_mul (by positivity) hp.ne', Real.log_pow,
      Real.log_mul hx.ne' hy.ne']
    push_cast; ring
  have eR2 : Real.log ((x * y) / ((x + y)^2 * p))
      = Real.log x + Real.log y - 2 * Real.log (x + y) - Real.log p := by
    rw [Real.log_div hxy.ne' hN2p.ne', Real.log_mul (by positivity) hp.ne', Real.log_pow,
      Real.log_mul hx.ne' hy.ne']
    push_cast; ring
  rw [eR1] at R1
  rw [eR2] at R2
  constructor
  · linarith
  · linarith

private theorem binLog_bound (n k : ℕ) (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 1/2)
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (hkp : |(k:ℝ) - n * p| ≤ 1) (hnp : 1/2 ≤ (n:ℝ) * p) :
    |Real.log (binMass n p k) + 1/2 * Real.log ((n:ℝ) * p)| ≤ 10 := by
  obtain ⟨b, rfl⟩ : ∃ b, n = k + b := ⟨n - k, by omega⟩
  have hb1 : 1 ≤ b := by omega
  -- the choose identity
  have hc : (((k+b).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (b.factorial : ℝ)
      = ((k+b).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k b)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hcpos : (0:ℝ) < (((k+b).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right k b)
  have hkf : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hbf : (0:ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hlogc : Real.log ((((k+b).choose k : ℕ) : ℝ)) + Real.log (k.factorial : ℝ)
      + Real.log (b.factorial : ℝ) = Real.log ((k+b).factorial : ℝ) := by
    rw [← hc, Real.log_mul (by positivity) hbf.ne', Real.log_mul hcpos.ne' hkf.ne']
  -- Stirling bounds
  have S1l := binLog_logfact_lower (k+b) (by omega)
  have S1u := binLog_logfact_upper (k+b) (by omega)
  have S2l := binLog_logfact_lower k hk1
  have S2u := binLog_logfact_upper k hk1
  have S3l := binLog_logfact_lower b hb1
  have S3u := binLog_logfact_upper b hb1
  push_cast at S1l S1u hkp hnp
  have hx1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
  have hy1 : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb1
  have hN : (0:ℝ) < (k:ℝ) + (b:ℝ) := by linarith
  have hq : 0 < 1 - p := by linarith
  -- log of binMass
  have hbm : Real.log (binMass (k+b) p k)
      = (k:ℝ) * Real.log p + (b:ℝ) * Real.log (1 - p)
        + Real.log ((((k+b).choose k : ℕ) : ℝ)) := by
    unfold binMass
    rw [Nat.add_sub_cancel_left, Real.log_mul (by positivity) hcpos.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hlnp : Real.log (((k + b : ℕ) : ℝ) * p) = Real.log ((k:ℝ) + (b:ℝ)) + Real.log p := by
    push_cast
    exact Real.log_mul hN.ne' hp.ne'
  have hG := binLog_G (k:ℝ) (b:ℝ) p hx1 hy1 hp hp2 hkp hnp
  have hR := binLog_R (k:ℝ) (b:ℝ) p hx1 hy1 hp hp2 hkp hnp
  rw [hbm, hlnp, abs_le]
  obtain ⟨hG1, hG2⟩ := hG
  obtain ⟨hR1, hR2⟩ := hR
  constructor
  · linarith
  · linarith



private theorem bin_bounds (n k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ binMass n p k ∧ binMass n p k ≤ 1 := by
  have pos (j : ℕ) : 0 ≤ binMass n p j := by
    unfold binMass
    positivity
  refine ⟨pos _, ?_⟩
  by_cases hk : k ≤ n
  · have probSum : ∑ j ∈ Finset.range (n+1), binMass n p j = 1 := by
      unfold binMass
      rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]
    rw [← probSum]
    exact Finset.single_le_sum (fun j _ => pos j) (Finset.mem_range.mpr (by omega))
  · simp [binMass, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem bounds (n j k : ℕ) : 0 ≤ binMass n (prob j) k ∧ binMass n (prob j) k ≤ 1 :=
  bin_bounds n k _ (by unfold prob; positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem lower (n : ℕ) (k : ℕ → ℕ) :
    BddBelow (Set.range (cylinder n prob k)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d,rfl⟩
  exact Finset.prod_nonneg fun j _ => (bounds n j (k j)).1

private theorem cyl_nonneg (n : ℕ) (k : ℕ → ℕ) (d : ℕ) : 0 ≤ cylinder n prob k d :=
  Finset.prod_nonneg fun j _ => (bounds n j (k j)).1

private theorem cyl_anti (n : ℕ) (k : ℕ → ℕ) : Antitone (cylinder n prob k) := by
  apply antitone_nat_of_succ_le
  intro d
  simp only [cylinder, Finset.prod_range_succ]
  apply mul_le_of_le_one_right
  · exact Finset.prod_nonneg fun j _ => (bounds n j (k j)).1
  · exact (bounds n d (k d)).2

private theorem modal_le (n : ℕ) (d : ℕ) : modalMass n ≤ cylinder n prob (mode n) d :=
  ciInf_le (lower n (mode n)) d

private theorem mode_pos_of_lt (n j : ℕ) (hj : j < Nat.log 2 (n+1)) : 1 ≤ mode n j := by
  unfold mode
  have h1 : 2^(Nat.log 2 (n+1)) ≤ n+1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2^(j+1) ≤ 2^(Nat.log 2 (n+1)) := Nat.pow_le_pow_right (by norm_num) hj
  exact (Nat.one_le_div_iff (by positivity)).2 (le_trans h2 h1)

private theorem mode_eq_zero_of_le (n j : ℕ) (hj : Nat.log 2 (n+1) ≤ j) : mode n j = 0 := by
  unfold mode
  apply Nat.div_eq_of_lt
  have h1 : n+1 < 2^(Nat.log 2 (n+1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2^(Nat.log 2 (n+1) + 1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem prob_pos (j : ℕ) : 0 < prob j := by unfold prob; positivity

private theorem prob_le_half (j : ℕ) : prob j ≤ 1/2 := by
  unfold prob
  rw [pow_succ]
  have : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private theorem exp_le_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    Real.exp (-2*x) ≤ 1 - x := by
  have e1 := Real.add_one_le_exp (2*x)
  have e2 : Real.exp (-2*x) * Real.exp (2*x) = 1 := by rw [← Real.exp_add]; simp
  have e3 := Real.exp_pos (-2*x)
  have e4 : Real.exp (-2*x) * (2*x+1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left e1 e3.le
    linarith
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) (by linarith : (0:ℝ) ≤ 1 - Real.exp (-2*x) * (2*x+1)),
    mul_nonneg e3.le (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - 2*x))]

private theorem geom_sum (J r : ℕ) :
    ∑ i ∈ Finset.range r, prob (J+i) = (1/2:ℝ)^J - (1/2:ℝ)^(J+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    unfold prob
    ring

private theorem bin_zero (n j : ℕ) : binMass n (prob j) 0 = (1 - prob j)^n := by
  simp [binMass]

private theorem tail_lower (n J r : ℕ) :
    Real.exp (-2 * n * ((1/2:ℝ)^J)) ≤ ∏ i ∈ Finset.range r, (1 - prob (J+i))^n := by
  have h1 : Real.exp (-2 * n * ((1/2:ℝ)^J)) ≤
      Real.exp (-2 * n * ∑ i ∈ Finset.range r, prob (J+i)) := by
    apply Real.exp_le_exp.2
    rw [geom_sum]
    have : 0 ≤ (1/2:ℝ)^(J+r) := by positivity
    have : (0:ℝ) ≤ n := by positivity
    nlinarith
  refine h1.trans ?_
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _
    rw [show -2 * (n:ℝ) * prob (J+i) = n * (-2 * prob (J+i)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_le_one_sub _ (prob_pos _).le (prob_le_half _)) n

private theorem tail_split (n r : ℕ) :
    cylinder n prob (mode n) (Nat.log 2 (n+1) + r) =
      cylinder n prob (mode n) (Nat.log 2 (n+1)) *
        ∏ i ∈ Finset.range r, (1 - prob (Nat.log 2 (n+1)+i))^n := by
  unfold cylinder
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mode_eq_zero_of_le n _ (by omega), bin_zero]

private theorem n_half_le (n : ℕ) : (n:ℝ) * (1/2:ℝ)^(Nat.log 2 (n+1)) ≤ 2 := by
  have h1 : n+1 < 2^(Nat.log 2 (n+1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : (n:ℝ) ≤ 2^(Nat.log 2 (n+1) + 1) := by
    exact_mod_cast (by omega : n ≤ 2^(Nat.log 2 (n+1)+1))
  have h3 : (2:ℝ)^(Nat.log 2 (n+1) + 1) * (1/2:ℝ)^(Nat.log 2 (n+1)) = 2 := by
    rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
  calc (n:ℝ) * (1/2:ℝ)^(Nat.log 2 (n+1))
      ≤ 2^(Nat.log 2 (n+1) + 1) * (1/2:ℝ)^(Nat.log 2 (n+1)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 := h3

private theorem modal_ge_aux (n : ℕ) :
    Real.exp (-4) * cylinder n prob (mode n) (Nat.log 2 (n+1)) ≤ modalMass n := by
  have cJ := cyl_nonneg n (mode n) (Nat.log 2 (n+1))
  have e4 : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  unfold modalMass pointMass
  apply le_ciInf
  intro d
  rcases le_total d (Nat.log 2 (n+1)) with h | h
  · calc Real.exp (-4) * cylinder n prob (mode n) (Nat.log 2 (n+1))
        ≤ cylinder n prob (mode n) (Nat.log 2 (n+1)) := mul_le_of_le_one_left cJ e4
      _ ≤ cylinder n prob (mode n) d := cyl_anti n (mode n) h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [tail_split, mul_comm (Real.exp (-4))]
    apply mul_le_mul_of_nonneg_left _ cJ
    refine le_trans ?_ (tail_lower n _ r)
    apply Real.exp_le_exp.2
    have := n_half_le n
    nlinarith

private theorem modal_ge (n : ℕ) (hn : 3 ≤ n) :
    Real.exp (-4) * cylinder n prob (mode n) (Nat.log 2 (n+1)) ≤ modalMass n :=
  modal_ge_aux n

private theorem mode_le (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  have h2 : 2 ≤ 2^(j+1) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (n+1)/2^(j+1) ≤ (n+1)/2 := Nat.div_le_div_left h2 (by norm_num)
  omega

private theorem cyl_pos (n d : ℕ) : 0 < cylinder n prob (mode n) d := by
  unfold cylinder
  apply Finset.prod_pos
  intro j _
  unfold binMass
  have h1 := prob_pos j
  have h2 : 0 < 1 - prob j := by linarith [prob_le_half j]
  have h3 : (0:ℝ) < (n.choose (mode n j) : ℝ) := by exact_mod_cast Nat.choose_pos (mode_le n j)
  positivity

private theorem modal_pos (n : ℕ) : 0 < modalMass n :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (cyl_pos n _)) (modal_ge_aux n)




private theorem mode_dist (n j : ℕ) : |(mode n j : ℝ) - n * prob j| ≤ 1 :=
  OMAH4.mode_dist n j

private theorem probC_pos (j : ℕ) : 0 < prob j := by
  unfold prob; positivity

private theorem prob_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  rw [pow_succ]
  have : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private theorem mode_ge_one (n j : ℕ) (hj : j < Nat.log 2 (n+1)) : 1 ≤ mode n j := by
  unfold mode
  have h1 : 2^(j+1) ≤ 2^(Nat.log 2 (n+1)) := Nat.pow_le_pow_right (by norm_num) hj
  have h2 : 2^(Nat.log 2 (n+1)) ≤ n+1 := Nat.pow_log_le_self 2 (by omega)
  exact (Nat.one_le_div_iff (by positivity)).2 (h1.trans h2)

private theorem modeC_le (n j : ℕ) (hn : 3 ≤ n) : mode n j + 1 ≤ n := by
  unfold mode
  have : (n+1) / 2^(j+1) ≤ (n+1) / 2 := by
    apply Nat.div_le_div_left _ (by norm_num)
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem np_ge (n j : ℕ) (hn : 1 ≤ n) (hj : j < Nat.log 2 (n+1)) :
    1/2 ≤ (n:ℝ) * prob j := by
  have h1 : 2^(j+1) ≤ 2^(Nat.log 2 (n+1)) := Nat.pow_le_pow_right (by norm_num) hj
  have h2 : 2^(Nat.log 2 (n+1)) ≤ n+1 := Nat.pow_log_le_self 2 (by omega)
  have h3 : ((2:ℝ)^(j+1)) ≤ (n:ℝ) + 1 := by exact_mod_cast h1.trans h2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : prob j = 1 / (2:ℝ)^(j+1) := by unfold prob; rw [one_div_pow]
  rw [hp, mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith

private theorem binMass_pos (n k : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1) (hk : k ≤ n) :
    0 < binMass n p k := by
  unfold binMass
  exact mul_pos (mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hq) _))
    (by exact_mod_cast Nat.choose_pos hk)

private theorem sum_log_np (n J : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range J, Real.log ((n:ℝ) * prob j) =
      (J:ℝ) * Real.log n - Real.log 2 * ((J:ℝ) * ((J:ℝ) + 1) / 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have key : ∀ j : ℕ, Real.log ((n:ℝ) * prob j) = Real.log n - ((j:ℝ) + 1) * Real.log 2 := by
    intro j
    unfold prob
    rw [Real.log_mul hn'.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul]
  have hs : ∑ j ∈ Finset.range J, ((j:ℝ) + 1) = (J:ℝ) * ((J:ℝ) + 1) / 2 := by
    induction J with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [hs]; ring

private theorem cyl_log (n : ℕ) (hn : 3 ≤ n) :
    |Real.log (cylinder n prob (mode n) (Nat.log 2 (n+1))) +
      1/2 * ((Nat.log 2 (n+1) : ℝ) * Real.log n
        - Real.log 2 * ((Nat.log 2 (n+1) : ℝ) * ((Nat.log 2 (n+1) : ℝ) + 1) / 2))|
      ≤ 10 * (Nat.log 2 (n+1) : ℝ) := by
  set J := Nat.log 2 (n+1) with hJ
  have hpos : ∀ j ∈ Finset.range J, binMass n (prob j) (mode n j) ≠ 0 := by
    intro j _
    refine (binMass_pos n _ _ (probC_pos j) ?_ ?_).ne'
    · linarith [prob_half j]
    · linarith [modeC_le n j hn]
  have hlog : Real.log (cylinder n prob (mode n) J) =
      ∑ j ∈ Finset.range J, Real.log (binMass n (prob j) (mode n j)) := by
    unfold cylinder
    exact Real.log_prod hpos
  rw [hlog, ← sum_log_np n J (by omega), Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range J, |Real.log (binMass n (prob j) (mode n j)) +
          1/2 * Real.log ((n:ℝ) * prob j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range J, (10:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact binLog_bound n (mode n j) (prob j) (probC_pos j) (prob_half j)
        (mode_ge_one n j hj') (modeC_le n j hn) (mode_dist n j) (np_ge n j (by omega) hj')
    _ = 10 * (J:ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring




private theorem lemD_J_bounds (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 (n+1) : ℝ) * Real.log 2 ≤ Real.log n + Real.log 2 ∧
    Real.log n - Real.log 2 < (Nat.log 2 (n+1) : ℝ) * Real.log 2 := by
  have h1 : 2 ^ (Nat.log 2 (n+1)) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : n + 1 < 2 ^ (Nat.log 2 (n+1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n+1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have h1' : ((2:ℝ))^(Nat.log 2 (n+1)) ≤ (n:ℝ) + 1 := by exact_mod_cast h1
  have h2' : (n:ℝ) + 1 < (2:ℝ)^(Nat.log 2 (n+1) + 1) := by exact_mod_cast h2
  have hlog1 : (Nat.log 2 (n+1) : ℝ) * Real.log 2 ≤ Real.log ((n:ℝ)+1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1'
  have hlog2 : Real.log ((n:ℝ)+1) < ((Nat.log 2 (n+1) : ℝ)+1) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) h2'
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hlog3 : Real.log n ≤ Real.log ((n:ℝ)+1) := Real.log_le_log hnpos (by linarith)
  have hlog4 : Real.log ((n:ℝ)+1) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  constructor <;> nlinarith

private theorem lemD_alg (L J ℓ c : ℝ) (hc0 : 1/2 < c) (hc1 : c < 1) (hℓ : 0 ≤ ℓ) (hJ0 : 0 ≤ J)
    (hJ1 : J * c ≤ ℓ + c) (hJ2 : ℓ - c < J * c)
    (hh : |L + 1/2 * (J * ℓ - c * (J * (J + 1) / 2))| ≤ 10 * J + 4) :
    |L + ℓ^2 / (4 * c)| ≤ 30 * (ℓ + 1) := by
  have hcpos : 0 < c := by linarith
  have iden : L + ℓ^2 / (4 * c)
      = (L + 1/2 * (J * ℓ - c * (J * (J + 1) / 2))) + ((J * c - ℓ)^2 / (4 * c) + J * c / 4) := by
    field_simp
    ring
  rw [iden]
  have hsq : (J * c - ℓ)^2 ≤ c^2 := by nlinarith
  have hq0 : 0 ≤ (J * c - ℓ)^2 / (4 * c) := by positivity
  have hq1 : (J * c - ℓ)^2 / (4 * c) ≤ c / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hJc : 0 ≤ J * c := by positivity
  have e1 : |(J * c - ℓ)^2 / (4 * c) + J * c / 4| ≤ c / 4 + (ℓ + c) / 4 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hJle : J ≤ 2 * ℓ + 2 := by nlinarith
  calc |(L + 1/2 * (J * ℓ - c * (J * (J + 1) / 2))) + ((J * c - ℓ)^2 / (4 * c) + J * c / 4)|
      ≤ |L + 1/2 * (J * ℓ - c * (J * (J + 1) / 2))| + |(J * c - ℓ)^2 / (4 * c) + J * c / 4| :=
        abs_add_le _ _
    _ ≤ (10 * J + 4) + (c / 4 + (ℓ + c) / 4) := add_le_add hh e1
    _ ≤ 30 * (ℓ + 1) := by nlinarith

private theorem asym (L : ℕ → ℝ)
    (h : ∀ n : ℕ, 3 ≤ n →
      |L n + 1/2 * ((Nat.log 2 (n+1) : ℝ) * Real.log n
          - Real.log 2 * ((Nat.log 2 (n+1) : ℝ) * ((Nat.log 2 (n+1) : ℝ) + 1) / 2))|
        ≤ 10 * (Nat.log 2 (n+1) : ℝ) + 4) :
    Tendsto (fun n : ℕ => L n / (Real.log n)^2) atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
  have hc1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hc0 : 1/2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have key : ∀ n : ℕ, 3 ≤ n →
      |L n + (Real.log n)^2 / (4 * Real.log 2)| ≤ 30 * (Real.log n + 1) := by
    intro n hn
    obtain ⟨hJ1, hJ2⟩ := lemD_J_bounds n (by omega)
    have hℓ0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    exact lemD_alg (L n) (Nat.log 2 (n+1) : ℝ) (Real.log n) (Real.log 2) hc0 hc1 hℓ0
      (Nat.cast_nonneg _) hJ1 hJ2 (h n hn)
  have hℓ : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hℓ
  have hg : Tendsto (fun n : ℕ => 30 * (Real.log n)⁻¹ + 30 * ((Real.log n)⁻¹)^2) atTop (𝓝 0) := by
    have := (hinv.const_mul 30).add ((hinv.pow 2).const_mul 30)
    simpa using this
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ 3 ≤ n := by
    have := hℓ.eventually (eventually_ge_atTop 1)
    filter_upwards [this, eventually_ge_atTop 3] with n h1 h2 using ⟨h1, h2⟩
  have hdiff : Tendsto (fun n : ℕ => L n / (Real.log n)^2 - (-(1 / (4 * Real.log 2))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hev] with n hn
    obtain ⟨h1, h3⟩ := hn
    have hk := key n h3
    have hpos : (0:ℝ) < Real.log n := by linarith
    have hc : (0:ℝ) < Real.log 2 := by linarith
    have eq : L n / (Real.log n)^2 - (-(1 / (4 * Real.log 2)))
        = (L n + (Real.log n)^2 / (4 * Real.log 2)) / (Real.log n)^2 := by
      field_simp
      ring
    rw [Real.norm_eq_abs, eq, abs_div, abs_of_pos (by positivity : (0:ℝ) < (Real.log n)^2),
      div_le_iff₀ (by positivity)]
    have e2 : (30 * (Real.log n)⁻¹ + 30 * ((Real.log n)⁻¹)^2) * (Real.log n)^2
        = 30 * (Real.log n + 1) := by
      field_simp
    rw [e2]
    exact hk
  exact tendsto_sub_nhds_zero_iff.mp hdiff


private theorem h3 : (∀ n, 0 < modalMass n) ∧
    Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n)^2) atTop
      (𝓝 (-(1 / (4 * Real.log 2)))) := by
  refine ⟨modal_pos, ?_⟩
  apply asym (fun n => Real.log (modalMass n))
  intro n hn
  have hc := cyl_log n hn
  have hup := modal_le n (Nat.log 2 (n+1))
  have hlow := modal_ge n hn
  have hmpos := modal_pos n
  have hcpos : 0 < cylinder n prob (mode n) (Nat.log 2 (n+1)) := lt_of_lt_of_le hmpos hup
  have h1 : Real.log (modalMass n) ≤ Real.log (cylinder n prob (mode n) (Nat.log 2 (n+1))) :=
    Real.log_le_log hmpos hup
  have h2 : Real.log (cylinder n prob (mode n) (Nat.log 2 (n+1))) - 4 ≤ Real.log (modalMass n) := by
    have := Real.log_le_log (by positivity) hlow
    rwa [Real.log_mul (Real.exp_pos _).ne' hcpos.ne', Real.log_exp, neg_add_eq_sub] at this
  rw [abs_le] at hc ⊢
  constructor <;> linarith [hc.1, hc.2]

end OMAH3


open OMA.S_mo_190458 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_190458.main := by
  refine ⟨OMAH1.h1, OMAH3.h3.1, OMAH3.h3.2, ?_⟩
  intro A hA
  obtain ⟨C, hC, h⟩ := OMAH4.h4 A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with n hn
  intro k hk tail
  rw [OMAH2.h2 n (dim n) k (OMAH3.h3.1 n) tail]
  exact hn k hk
