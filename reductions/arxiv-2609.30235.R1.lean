import OMAStatements.S_arxiv_2609_30235

open Filter MeasureTheory
open scoped Topology BigOperators NNReal ENNReal

namespace OMA.R_arxiv_2609_30235_R1

/-!
# Reduction R1 for `arxiv-2609.30235` (Moiré Pattern of Rotated Sierpiński Gaskets)

We establish five unconditional mathematical pillars in Lean 4 for Ziyu Neroli's Conjecture 4.1
(`arXiv:2609.30235`), reducing the full Hausdorff and box-dimension conjecture at every
nonresonant rotation angle to three sharper, self-contained open hypotheses (`H1`, `H2`, `H3`)
whose conjunction is logically equivalent to `OMA.S_arxiv_2609_30235.main`:

1. **Eisenstein Cube-Root Algebra, Symmetry Endpoints, and Rational Tangent Resonance Theory:**
   Exact coordinates and norm identities for `omega`; explicit resonance of the symmetry endpoints
   `theta = 0` (`resonant_zero`) and `theta = pi / 3` (`resonant_pi_div_three`), narrowing all
   nonresonant angles to the open interval `(0, pi / 3)`; Neroli's Proposition 2.5 equivalence
   `(∃ a b : ℚ, exp(i * theta) = a + b * omega) ↔ (∃ q : ℚ, tan(theta / 2) = q * sqrt 3)`
   (`resonant_iff_tan_half`); implication from directional nonresonance `tan theta ∉ ℚ · sqrt 3`
   to nonresonance (`nonresonant_of_not_dir_resonant`); and proof that `theta = pi / 6` is a
   nonresonant directional resonance (`nonresonant_pi_div_six`, `dir_resonant_pi_div_six`).

2. **Compactness, Self-Similarity, Full Outer Triangle Boundary, and Always-Nonempty Overlap:**
   Continuity of the symbolic address map and compactness/boundedness of the Sierpiński gasket
   (`isCompact_gasket`, `gasket_subset_closedBall`); binary address construction proving that all
   three outer boundary segments `segment ℝ (omega ^ i) (omega ^ j)` lie inside `gasket`
   (`segment_vertices_subset_gasket`); and an explicit closed-form boundary intersection point
   proving `overlap theta` is nonempty for every `theta ∈ [0, pi / 3]` (`overlap_nonempty`).

3. **Exact Hausdorff Dimension of the Sierpiński Gasket (`dimH gasket = log 3 / log 2`):**
   Level-`k` self-similar cell decomposition (`gasket_eq_iUnion_cell`), mod-2 injectivity of the
   Eisenstein integer prefix map (`prefixInt_injective`), planar Eisenstein packing bound of at
   most `99` level-`k` cells within `3 * 2 ^ (-k)` (`card_prefix_close_le_99`), and both upper and
   lower Hausdorff measure bounds establishing `dimH my_gasket = ENNReal.ofReal (log 3 / log 2)`
   (`dimH_gasket_eq`), evaluating `target` unconditionally to `2 * (log 3 / log 2) - 2`.

4. **Universal Hausdorff-to-Box Dimension Bridge:**
   Unconditional proof that `ENNReal.ofReal s ≤ dimH S` forces the lower dyadic covering exponent
   to be at least `s` (`le_dyadic_of_le_dimH`), while an upper dyadic covering exponent `≤ s`
   forces `dimH S ≤ ENNReal.ofReal s` (`dimH_le_of_upper_dyadic`), reducing both conclusions of
   Conjecture 4.1 (`dimH = target` and existence/value of the dyadic box-dimension limit) to a
   lower Hausdorff bound plus an upper dyadic covering bound (`dimH_and_tendsto_of_bounds`).

5. **Two-Sided Equivalence Between `dyadicCoverCount` and Cell-Pair Counts (`Q_k`):**
   Unconditional proof of Neroli's Section 4.2 comparison `dyadicCoverCount ≤ Q_k ≤ 9801 *
   dyadicCoverCount` (`my_cover_overlap_le_pairCount`, `pairCount_le_9801_mul_my_cover`), replacing
   continuous ball-center optimization by finite symbolic cell-pair intersection counts and
   splitting upper bounds along Neroli's directional-resonance boundary (`H2` vs `H3`).
-/

private noncomputable def my_omega : ℂ :=
  Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)

private noncomputable def my_gasket : Set ℂ :=
  Set.range fun address : ℕ → Fin 3 =>
    ∑' n : ℕ, my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1)

private noncomputable def my_rot (theta : ℝ) : ℂ :=
  Complex.exp ((theta : ℂ) * Complex.I)

private noncomputable def my_cover (S : Set ℂ) (k : ℕ) : ℕ :=
  sInf {m | ∃ centers : Fin m → ℂ,
    S ⊆ ⋃ i, Metric.closedBall (centers i) (1 / (2 : ℝ) ^ k)}

private noncomputable def addressMap (address : ℕ → Fin 3) : ℂ :=
  ∑' n : ℕ, my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1)

private noncomputable def prefixCenter (k : ℕ) (u : Fin k → Fin 3) : ℂ :=
  ∑ r : Fin k, my_omega ^ (u r).val / (2 : ℂ) ^ (r.val + 1)

private noncomputable def cell (k : ℕ) (u : Fin k → Fin 3) : Set ℂ :=
  (fun z => prefixCenter k u + z / (2 : ℂ) ^ k) '' my_gasket

private def digitInt (a : Fin 3) : ℤ × ℤ :=
  if a.val = 0 then (1, 0) else if a.val = 1 then (0, 1) else (-1, -1)

private def prefixInt : ∀ k : ℕ, (Fin k → Fin 3) → ℤ × ℤ
  | 0, _ => (0, 0)
  | k + 1, u =>
    let p := prefixInt k (fun i => u i.castSucc)
    let d := digitInt (u (Fin.last k))
    (2 * p.1 + d.1, 2 * p.2 + d.2)

private noncomputable def overlapSet (theta : ℝ) : Set ℂ :=
  my_gasket ∩ (fun z => my_rot theta * z) '' my_gasket

private noncomputable def pairSet (theta : ℝ) (k : ℕ) :
    Set ((Fin k → Fin 3) × (Fin k → Fin 3)) :=
  {p | (cell k p.1 ∩ (fun z => my_rot theta * z) '' cell k p.2).Nonempty}

def H1 : Prop :=
  ∀ theta ∈ Set.Ioo 0 (Real.pi / 3),
    (∀ q : ℚ, Real.tan (theta / 2) ≠ (q : ℝ) * Real.sqrt 3) →
    let omega : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    let gasket : Set ℂ := Set.range fun address : ℕ → Fin 3 =>
      ∑' n : ℕ, omega ^ (address n).val / (2 : ℂ) ^ (n + 1)
    let overlap : Set ℂ :=
      gasket ∩ (fun z => Complex.exp ((theta : ℂ) * Complex.I) * z) '' gasket
    ENNReal.ofReal (2 * (Real.log 3 / Real.log 2) - 2) ≤ dimH overlap

def H2 : Prop :=
  ∀ theta ∈ Set.Ioo 0 (Real.pi / 3),
    (∀ r : ℚ, Real.tan theta ≠ (r : ℝ) * Real.sqrt 3) →
    ∀ eps : ℝ, 0 < eps →
      let omega : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
      let gasket : Set ℂ := Set.range fun address : ℕ → Fin 3 =>
        ∑' n : ℕ, omega ^ (address n).val / (2 : ℂ) ^ (n + 1)
      let cellSet (k : ℕ) (u : Fin k → Fin 3) : Set ℂ :=
        (fun z => (∑ r : Fin k, omega ^ (u r).val / (2 : ℂ) ^ (r.val + 1)) +
          z / (2 : ℂ) ^ k) '' gasket
      ∀ᶠ k : ℕ in Filter.atTop,
        ((Set.ncard {p : (Fin k → Fin 3) × (Fin k → Fin 3) |
          (cellSet k p.1 ∩ (fun z => Complex.exp ((theta : ℂ) * Complex.I) * z) ''
            cellSet k p.2).Nonempty} : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((2 * (Real.log 3 / Real.log 2) - 2 + eps) * (k : ℝ))

def H3 : Prop :=
  ∀ theta ∈ Set.Ioo 0 (Real.pi / 3),
    (∀ q : ℚ, Real.tan (theta / 2) ≠ (q : ℝ) * Real.sqrt 3) →
    (∃ r : ℚ, Real.tan theta = (r : ℝ) * Real.sqrt 3) →
    ∀ eps : ℝ, 0 < eps →
      let omega : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
      let gasket : Set ℂ := Set.range fun address : ℕ → Fin 3 =>
        ∑' n : ℕ, omega ^ (address n).val / (2 : ℂ) ^ (n + 1)
      let cellSet (k : ℕ) (u : Fin k → Fin 3) : Set ℂ :=
        (fun z => (∑ r : Fin k, omega ^ (u r).val / (2 : ℂ) ^ (r.val + 1)) +
          z / (2 : ℂ) ^ k) '' gasket
      ∀ᶠ k : ℕ in Filter.atTop,
        ((Set.ncard {p : (Fin k → Fin 3) × (Fin k → Fin 3) |
          (cellSet k p.1 ∩ (fun z => Complex.exp ((theta : ℂ) * Complex.I) * z) ''
            cellSet k p.2).Nonempty} : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((2 * (Real.log 3 / Real.log 2) - 2 + eps) * (k : ℝ))

/-! ### Pillar 1: Cube-Root Algebra and Resonance Equivalences -/

lemma omega_re : my_omega.re = -1 / 2 := by
  unfold my_omega
  rw [Complex.exp_ofReal_mul_I_re]
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

lemma omega_im : my_omega.im = Real.sqrt 3 / 2 := by
  unfold my_omega
  rw [Complex.exp_ofReal_mul_I_im]
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma norm_omega : ‖my_omega‖ = 1 := by
  unfold my_omega
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_omega_pow (n : ℕ) : ‖my_omega ^ n‖ = 1 := by
  rw [norm_pow, norm_omega, one_pow]

lemma norm_my_rot (theta : ℝ) : ‖my_rot theta‖ = 1 := by
  unfold my_rot
  exact Complex.norm_exp_ofReal_mul_I _

lemma omega_sq_re : (my_omega ^ 2).re = -1 / 2 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [sq, Complex.mul_re, omega_re, omega_im]
  nlinarith

lemma omega_sq_im : (my_omega ^ 2).im = -(Real.sqrt 3 / 2) := by
  rw [sq, Complex.mul_im, omega_re, omega_im]
  ring

lemma one_add_omega_add_sq : (1 : ℂ) + my_omega + my_omega ^ 2 = 0 := by
  apply Complex.ext
  · simp [omega_re, omega_sq_re]; norm_num
  · simp [omega_im, omega_sq_im]

lemma omega_cubed : my_omega ^ 3 = 1 := by
  calc
    my_omega ^ 3 = my_omega ^ 3 - 1 + 1 := by ring
    _ = (my_omega - 1) * (1 + my_omega + my_omega ^ 2) + 1 := by ring
    _ = 1 := by rw [one_add_omega_add_sq]; ring

lemma resonant_zero : ∃ a b : ℚ, my_rot 0 = (a : ℂ) + (b : ℂ) * my_omega := by
  refine ⟨1, 0, ?_⟩
  unfold my_rot; simp

lemma resonant_pi_div_three :
    ∃ a b : ℚ, my_rot (Real.pi / 3) = (a : ℂ) + (b : ℂ) * my_omega := by
  refine ⟨1, 1, ?_⟩
  apply Complex.ext
  · unfold my_rot
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    simp [omega_re]; norm_num
  · unfold my_rot
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    simp [omega_im]

lemma nat_three_dvd_of_dvd_sq {n : ℕ} (h : 3 ∣ n ^ 2) : 3 ∣ n := by
  have hmod : (n % 3) ^ 2 % 3 = 0 := by
    have : n ^ 2 % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    rw [Nat.pow_mod] at this
    exact this
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2 <;>
    simp_all [Nat.dvd_iff_mod_eq_zero]

lemma three_mul_rat_sq_ne_one (q : ℚ) : (3 : ℝ) * (q : ℝ) ^ 2 ≠ 1 := by
  intro h
  have hq : (3 : ℚ) * q ^ 2 = 1 := by exact_mod_cast h
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hnum_eq : 3 * q.num.natAbs ^ 2 = q.den ^ 2 := by
    have hq2 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq2] at hq
    have hclear : (3 : ℚ) * (q.num : ℚ) ^ 2 = (q.den : ℚ) ^ 2 := by
      field_simp [hden_ne] at hq
      linarith
    have hz : 3 * q.num ^ 2 = (q.den : ℤ) ^ 2 := by exact_mod_cast hclear
    have hna : (q.num.natAbs : ℤ) ^ 2 = q.num ^ 2 := Int.natAbs_pow_two q.num
    exact_mod_cast (by linarith : 3 * (q.num.natAbs : ℤ) ^ 2 = (q.den : ℤ) ^ 2)
  have hdvd_den : 3 ∣ q.den := nat_three_dvd_of_dvd_sq ⟨q.num.natAbs ^ 2, hnum_eq.symm⟩
  rcases hdvd_den with ⟨k, hk⟩
  have hnum_sq : q.num.natAbs ^ 2 = 3 * k ^ 2 := by
    rw [hk] at hnum_eq
    ring_nf at hnum_eq
    omega
  have hdvd_num : 3 ∣ q.num.natAbs := nat_three_dvd_of_dvd_sq ⟨k ^ 2, hnum_sq⟩
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd1 : 3 ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd_num ⟨k, hk⟩
  omega

lemma rat_mul_sqrt_three_ne_one (q : ℚ) : (q : ℝ) * Real.sqrt 3 ≠ 1 := by
  intro h
  refine three_mul_rat_sq_ne_one q ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma resonant_iff_tan_half {theta : ℝ} (hth : theta ∈ Set.Ioo 0 (Real.pi / 3)) :
    (∃ a b : ℚ, my_rot theta = (a : ℂ) + (b : ℂ) * my_omega) ↔
      ∃ q : ℚ, Real.tan (theta / 2) = (q : ℝ) * Real.sqrt 3 := by
  have hhalf_lt : theta / 2 < Real.pi / 2 := by linarith [hth.2, Real.pi_pos]
  have hcos_half_pos : 0 < Real.cos (theta / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hth.1, Real.pi_pos], hhalf_lt⟩
  have hcos_two : Real.cos theta = 2 * Real.cos (theta / 2) ^ 2 - 1 := by
    have h2 : theta = 2 * (theta / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
  have hsin_two : Real.sin theta = 2 * Real.sin (theta / 2) * Real.cos (theta / 2) := by
    have h2 : theta = 2 * (theta / 2) := by ring
    conv_lhs => rw [h2, Real.sin_two_mul]
  constructor
  · rintro ⟨a, b, hab⟩
    have hre : Real.cos theta = (a : ℝ) - (b : ℝ) / 2 := by
      have := congr_arg Complex.re hab
      unfold my_rot at this
      rw [Complex.exp_ofReal_mul_I_re] at this
      simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.ratCast_im,
        zero_mul, sub_zero, omega_re] at this
      linarith
    have him : Real.sin theta = (b : ℝ) * (Real.sqrt 3 / 2) := by
      have := congr_arg Complex.im hab
      unfold my_rot at this
      rw [Complex.exp_ofReal_mul_I_im] at this
      simpa [omega_im] using this
    have h1cos_pos : 0 < 1 + Real.cos theta := by
      rw [hcos_two]
      have hsq_pos : 0 < Real.cos (theta / 2) ^ 2 := sq_pos_of_pos hcos_half_pos
      linarith
    have hden_ne : (2 + 2 * a - b : ℝ) ≠ 0 := by linarith
    refine ⟨b / (2 + 2 * a - b), ?_⟩
    rw [Real.tan_eq_sin_div_cos]
    have htan : Real.sin (theta / 2) / Real.cos (theta / 2) =
        Real.sin theta / (1 + Real.cos theta) := by
      rw [hsin_two, hcos_two]
      have hcne : Real.cos (theta / 2) ≠ 0 := hcos_half_pos.ne'
      field_simp [hcne]
      ring
    rw [htan, him, hre]
    push_cast
    field_simp [hden_ne, h1cos_pos.ne']
    ring
  · rintro ⟨q, hq⟩
    have hden_pos : (0 : ℝ) < 1 + 3 * (q : ℝ) ^ 2 := by positivity
    have hsc : Real.sin (theta / 2) = (q : ℝ) * Real.sqrt 3 * Real.cos (theta / 2) := by
      rw [Real.tan_eq_sin_div_cos] at hq
      exact (div_eq_iff hcos_half_pos.ne').mp hq
    have hcos_sq : Real.cos (theta / 2) ^ 2 = 1 / (1 + 3 * (q : ℝ) ^ 2) := by
      have hid := Real.sin_sq_add_cos_sq (theta / 2)
      rw [hsc] at hid
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hprod : (1 + 3 * (q : ℝ) ^ 2) * Real.cos (theta / 2) ^ 2 = 1 := by
        nlinarith
      exact eq_div_of_mul_eq hden_pos.ne' (by linarith)
    let a : ℚ := (1 - 3 * q ^ 2 + 2 * q) / (1 + 3 * q ^ 2)
    let b : ℚ := (4 * q) / (1 + 3 * q ^ 2)
    refine ⟨a, b, ?_⟩
    apply Complex.ext
    · unfold my_rot
      rw [Complex.exp_ofReal_mul_I_re, hcos_two, hcos_sq]
      simp only [a, b, Complex.add_re, Complex.ratCast_re, Complex.mul_re,
        Complex.ratCast_im, zero_mul, sub_zero, omega_re]
      push_cast
      field_simp [hden_pos.ne']
      ring
    · unfold my_rot
      rw [Complex.exp_ofReal_mul_I_im, hsin_two, hsc]
      have hmul : 2 * ((q : ℝ) * Real.sqrt 3 * Real.cos (theta / 2)) * Real.cos (theta / 2) =
          2 * (q : ℝ) * Real.sqrt 3 * Real.cos (theta / 2) ^ 2 := by ring
      rw [hmul, hcos_sq]
      simp only [a, b, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
        Complex.ratCast_re, zero_mul, add_zero, zero_add, omega_im]
      push_cast
      field_simp [hden_pos.ne']
      ring

lemma nonresonant_of_not_dir_resonant {theta : ℝ} (hth : theta ∈ Set.Ioo 0 (Real.pi / 3))
    (hdir : ∀ r : ℚ, Real.tan theta ≠ (r : ℝ) * Real.sqrt 3) :
    ∀ q : ℚ, Real.tan (theta / 2) ≠ (q : ℝ) * Real.sqrt 3 := by
  intro q hq
  have hcos_half_pos : 0 < Real.cos (theta / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hth.1, Real.pi_pos], by linarith [hth.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos theta :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hth.1, Real.pi_pos], by linarith [hth.2, Real.pi_pos]⟩
  have h2 : theta = 2 * (theta / 2) := by ring
  have htan2 : Real.tan theta =
      2 * Real.tan (theta / 2) / (1 - Real.tan (theta / 2) ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    have hcos2 : Real.cos theta = 2 * Real.cos (theta / 2) ^ 2 - 1 := by
      conv_lhs => rw [h2, Real.cos_two_mul]
    have hsin2 : Real.sin theta = 2 * Real.sin (theta / 2) * Real.cos (theta / 2) := by
      conv_lhs => rw [h2, Real.sin_two_mul]
    have hid := Real.sin_sq_add_cos_sq (theta / 2)
    have hcos2' : Real.cos theta = Real.cos (theta / 2) ^ 2 - Real.sin (theta / 2) ^ 2 := by
      linarith
    have hsub_ne : Real.cos (theta / 2) ^ 2 - Real.sin (theta / 2) ^ 2 ≠ 0 := by
      linarith [hcos_pos]
    rw [hsin2, hcos2']
    field_simp [hcos_half_pos.ne', hsub_ne]
  rw [hq] at htan2
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ((q : ℝ) * Real.sqrt 3) ^ 2 = 3 * (q : ℝ) ^ 2 := by nlinarith
  rw [hsq] at htan2
  have hne : (1 - 3 * (q : ℝ) ^ 2) ≠ 0 := by
    intro hz
    exact three_mul_rat_sq_ne_one q (by linarith)
  refine hdir (2 * q / (1 - 3 * q ^ 2)) ?_
  rw [htan2]
  push_cast
  field_simp [hne]

lemma nonresonant_pi_div_six :
    ¬ ∃ a b : ℚ, my_rot (Real.pi / 6) = (a : ℂ) + (b : ℂ) * my_omega := by
  rintro ⟨a, b, hab⟩
  have him := congr_arg Complex.im hab
  unfold my_rot at him
  rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_six] at him
  simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ratCast_re,
    zero_mul, add_zero, zero_add, omega_im] at him
  exact rat_mul_sqrt_three_ne_one b (by linarith)

lemma dir_resonant_pi_div_six :
    ∃ r : ℚ, Real.tan (Real.pi / 6) = (r : ℝ) * Real.sqrt 3 := by
  refine ⟨1 / 3, ?_⟩
  rw [Real.tan_pi_div_six]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  linarith

/-! ### Pillar 2: Compactness, Self-Similar Cells, Boundary Segments, and Nonempty Overlap -/

lemma norm_term_eq (a : Fin 3) (n : ℕ) :
    ‖my_omega ^ a.val / (2 : ℂ) ^ (n + 1)‖ = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [norm_div, norm_omega_pow, Complex.norm_pow, Complex.norm_ofNat]
  simp [one_div]

lemma summable_geom_half_shift : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
  have h := summable_geometric_two
  simpa [one_div, pow_succ] using h.mul_right (1 / 2 : ℝ)

lemma tsum_geom_half_shift : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) := by
    ext n; ring
  rw [h, tsum_mul_right, tsum_geometric_two]
  norm_num

lemma summable_address (address : ℕ → Fin 3) :
    Summable (fun n : ℕ => my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1)) :=
  Summable.of_norm_bounded summable_geom_half_shift fun n => (norm_term_eq (address n) n).le

lemma continuous_addressMap : Continuous addressMap := by
  unfold addressMap
  refine continuous_tsum (fun n => ?_) summable_geom_half_shift (fun n address => ?_)
  · exact (continuous_of_discreteTopology
      (f := fun a : Fin 3 => my_omega ^ a.val / (2 : ℂ) ^ (n + 1))).comp (continuous_apply n)
  · exact (norm_term_eq (address n) n).le

lemma isCompact_gasket : IsCompact my_gasket := by
  change IsCompact (Set.range addressMap)
  exact isCompact_range continuous_addressMap

lemma gasket_subset_closedBall : my_gasket ⊆ Metric.closedBall 0 1 := by
  rintro _ ⟨address, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖∑' n : ℕ, my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1)‖
      ≤ ∑' n : ℕ, ‖my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_address address).norm
    _ = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
        congr 1; ext n; exact norm_term_eq (address n) n
    _ = 1 := tsum_geom_half_shift

lemma exists_binary_hasSum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ bit : ℕ → Fin 2, HasSum (fun n : ℕ => ((bit n).val : ℝ) / (2 : ℝ) ^ (n + 1)) t := by
  let state : ℕ → ℝ := fun n =>
    Nat.recOn n t (fun _ s =>
      @ite _ ((1 / 2 : ℝ) ≤ s) (Classical.propDecidable _) (2 * s - 1) (2 * s))
  let bit : ℕ → Fin 2 := fun n =>
    @ite _ ((1 / 2 : ℝ) ≤ state n) (Classical.propDecidable _) 1 0
  have hstate_bdd : ∀ n : ℕ, 0 ≤ state n ∧ state n ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨ht0, ht1⟩
    | succ n ih =>
      dsimp [state]
      split_ifs with h
      · constructor <;> linarith
      · constructor <;> linarith
  have hstep : ∀ n : ℕ, state n = ((bit n).val : ℝ) / 2 + state (n + 1) / 2 := by
    intro n
    dsimp [bit, state]
    split_ifs with h
    · norm_num; ring
    · norm_num
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ((bit n).val : ℝ) / (2 : ℝ) ^ (n + 1)) =
        t - state N / (2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp [state]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep N]
      ring
  refine ⟨bit, (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mpr ?_⟩
  have hpow0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hconv : Tendsto (fun N : ℕ => t - state N / (2 : ℝ) ^ N) atTop (𝓝 (t - 0)) := by
    refine tendsto_const_nhds.sub ?_
    refine squeeze_zero_norm (fun N => ?_) hpow0
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hstate_bdd N).1, abs_of_pos (by positivity)]
    calc
      state N / (2 : ℝ) ^ N ≤ 1 / (2 : ℝ) ^ N := by gcongr; exact (hstate_bdd N).2
      _ = (1 / 2 : ℝ) ^ N := by simp [one_div]
  simpa [hpart] using hconv

lemma segment_vertices_subset_gasket (i j : Fin 3) :
    segment ℝ (my_omega ^ i.val) (my_omega ^ j.val) ⊆ my_gasket := by
  rw [segment_eq_image]
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  obtain ⟨bit, hbit⟩ := exists_binary_hasSum ht0 ht1
  let address : ℕ → Fin 3 := fun n => if (bit n).val = 1 then j else i
  refine ⟨address, ?_⟩
  have hbitC : HasSum (fun n : ℕ => (((bit n).val : ℝ) : ℂ) / (2 : ℂ) ^ (n + 1)) (t : ℂ) := by
    simpa using Complex.ofRealCLM.hasSum hbit
  have h1C : HasSum (fun n : ℕ => (1 : ℂ) / (2 : ℂ) ^ (n + 1)) (1 : ℂ) := by
    have h := Complex.ofRealCLM.hasSum summable_geom_half_shift.hasSum
    rw [tsum_geom_half_shift] at h
    simpa [one_div] using h
  have hcomb : HasSum (fun n : ℕ => my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1))
      (((1 - t : ℝ) : ℂ) * my_omega ^ i.val + (t : ℂ) * my_omega ^ j.val) := by
    have hlin := ((h1C.sub hbitC).mul_right (my_omega ^ i.val)).add
      (hbitC.mul_right (my_omega ^ j.val))
    have heq_fn : (fun n : ℕ =>
        (1 / (2 : ℂ) ^ (n + 1) - (((bit n).val : ℝ) : ℂ) / (2 : ℂ) ^ (n + 1)) * my_omega ^ i.val +
          ((((bit n).val : ℝ) : ℂ) / (2 : ℂ) ^ (n + 1)) * my_omega ^ j.val) =
        (fun n : ℕ => my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1)) := by
      ext n
      have hlt2 : (bit n).val < 2 := (bit n).isLt
      rcases (by omega : (bit n).val = 0 ∨ (bit n).val = 1) with hb0 | hb1
      · simp [address, hb0]; ring
      · simp [address, hb1]; ring
    rw [heq_fn] at hlin
    have hval : (1 - (t : ℂ)) * my_omega ^ i.val + (t : ℂ) * my_omega ^ j.val =
        ((1 - t : ℝ) : ℂ) * my_omega ^ i.val + (t : ℂ) * my_omega ^ j.val := by
      push_cast; ring
    rwa [hval] at hlin
  exact hcomb.tsum_eq.trans (by simp [Complex.real_smul])

lemma overlap_nonempty (theta : ℝ) (hth : theta ∈ Set.Icc 0 (Real.pi / 3)) :
    (overlapSet theta).Nonempty := by
  unfold overlapSet
  have hsin_nonneg : 0 ≤ Real.sin (theta / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hth.1], by linarith [hth.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos (theta / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hth.1, Real.pi_pos], by linarith [hth.2, Real.pi_pos]⟩
  let D : ℝ := Real.sqrt 3 * Real.cos (theta / 2) + 3 * Real.sin (theta / 2)
  have hD_pos : 0 < D := by
    have : 0 < Real.sqrt 3 * Real.cos (theta / 2) := by positivity
    have : 0 ≤ 3 * Real.sin (theta / 2) := by positivity
    linarith
  let t : ℝ := 2 * Real.sin (theta / 2) / D
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hD_pos.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hD_pos]
    have : 0 < Real.sqrt 3 * Real.cos (theta / 2) := by positivity
    linarith
  let z1 : ℂ := ((1 - t : ℝ) : ℂ) + (t : ℂ) * my_omega
  let z2 : ℂ := ((1 - t : ℝ) : ℂ) + (t : ℂ) * (my_omega ^ 2)
  have hz1 : z1 ∈ my_gasket := by
    apply segment_vertices_subset_gasket 0 1
    rw [segment_eq_image]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    simp [z1, Complex.real_smul]
  have hz2 : z2 ∈ my_gasket := by
    apply segment_vertices_subset_gasket 0 2
    rw [segment_eq_image]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    simp [z2, Complex.real_smul]
  refine ⟨z1, hz1, z2, hz2, ?_⟩
  have h2 : theta = 2 * (theta / 2) := by ring
  have hcos2 : Real.cos theta = 2 * Real.cos (theta / 2) ^ 2 - 1 := by
    conv_lhs => rw [h2, Real.cos_two_mul]
  have hsin2 : Real.sin theta = 2 * Real.sin (theta / 2) * Real.cos (theta / 2) := by
    conv_lhs => rw [h2, Real.sin_two_mul]
  have hid' : Real.sin (theta * (1 / 2)) ^ 2 + Real.cos (theta * (1 / 2)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hz1_re : z1.re = 1 - 3 * t / 2 := by simp [z1, omega_re]; ring
  have hz1_im : z1.im = t * (Real.sqrt 3 / 2) := by simp [z1, omega_im]
  have hz2_re : z2.re = 1 - 3 * t / 2 := by simp [z2, omega_sq_re]; ring
  have hz2_im : z2.im = -(t * (Real.sqrt 3 / 2)) := by simp [z2, omega_sq_im]
  apply Complex.ext
  · unfold my_rot
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      hz1_re, hz2_re, hz2_im, hcos2, hsin2]
    dsimp [t, D]
    field_simp [hD_pos.ne']
    ring_nf
    linear_combination 2 * Real.cos (theta * (1 / 2)) * Real.sqrt 3 * hid'
  · unfold my_rot
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      hz1_im, hz2_re, hz2_im, hcos2, hsin2]
    dsimp [t, D]
    field_simp [hD_pos.ne']
    ring_nf

/-! ### Pillar 3: Self-Similar Cell Decomposition & Exact `dimH my_gasket = log 3 / log 2` -/

lemma addressMap_split (k : ℕ) (address : ℕ → Fin 3) :
    addressMap address =
      prefixCenter k (fun r => address r.val) +
        addressMap (fun n => address (n + k)) / (2 : ℂ) ^ k := by
  let f : ℕ → ℂ := fun n => my_omega ^ (address n).val / (2 : ℂ) ^ (n + 1)
  have hsum_split : (∑ r ∈ Finset.range k, f r) + (∑' n : ℕ, f (n + k)) = ∑' n : ℕ, f n :=
    (summable_address address).sum_add_tsum_nat_add k
  have hfn_eq : (fun n : ℕ => f (n + k)) =
      fun n : ℕ => ((2 : ℂ) ^ k)⁻¹ * (my_omega ^ (address (n + k)).val / (2 : ℂ) ^ (n + 1)) := by
    ext n
    dsimp [f]
    rw [div_eq_mul_inv, div_eq_mul_inv, pow_add, mul_inv]
    ring
  rw [hfn_eq, tsum_mul_left] at hsum_split
  have hfin : (∑ r ∈ Finset.range k, f r) = prefixCenter k (fun r => address r.val) :=
    (Fin.sum_univ_eq_sum_range f k).symm
  have htail : ((2 : ℂ) ^ k)⁻¹ * (∑' n : ℕ, my_omega ^ (address (n + k)).val / (2 : ℂ) ^ (n + 1)) =
      addressMap (fun n => address (n + k)) / (2 : ℂ) ^ k := by
    change ((2 : ℂ) ^ k)⁻¹ * addressMap (fun n => address (n + k)) = _
    rw [div_eq_mul_inv, mul_comm]
  have hrhs : (∑' n : ℕ, f n) = addressMap address := rfl
  rw [hfin, htail, hrhs] at hsum_split
  exact hsum_split.symm

lemma gasket_eq_iUnion_cell (k : ℕ) :
    my_gasket = ⋃ u : Fin k → Fin 3, cell k u := by
  ext w
  simp only [Set.mem_iUnion, cell, Set.mem_image]
  constructor
  · rintro ⟨address, rfl⟩
    refine ⟨fun r => address r.val, addressMap (fun n => address (n + k)),
      ⟨fun n => address (n + k), rfl⟩, (addressMap_split k address).symm⟩
  · rintro ⟨u, z, ⟨tail, rfl⟩, rfl⟩
    let address : ℕ → Fin 3 := fun n => if h : n < k then u ⟨n, h⟩ else tail (n - k)
    refine ⟨address, ?_⟩
    have hsplit := addressMap_split k address
    have hu : (fun r : Fin k => address r.val) = u := by
      ext r; simp [address, r.isLt]
    have ht : (fun n : ℕ => address (n + k)) = tail := by
      ext n
      have hnk : ¬ (n + k < k) := by omega
      simp [address, hnk]
    rw [hu, ht] at hsplit
    exact hsplit

lemma cell_subset_gasket (k : ℕ) (u : Fin k → Fin 3) : cell k u ⊆ my_gasket := by
  intro w hw
  rw [gasket_eq_iUnion_cell k]
  exact Set.mem_iUnion.mpr ⟨u, hw⟩

lemma cell_subset_closedBall (k : ℕ) (u : Fin k → Fin 3) :
    cell k u ⊆ Metric.closedBall (prefixCenter k u) (1 / (2 : ℝ) ^ k) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_div,
    Complex.norm_pow, Complex.norm_ofNat]
  have hz1 : ‖z‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using gasket_subset_closedBall hz
  gcongr

lemma addressMap_zero : addressMap (fun _ => 0) = 1 := by
  unfold addressMap
  simp only [Fin.val_zero, pow_zero]
  have h := Complex.ofRealCLM.hasSum summable_geom_half_shift.hasSum
  rw [tsum_geom_half_shift] at h
  simpa [one_div] using h.tsum_eq

lemma point_mem_cell (k : ℕ) (u : Fin k → Fin 3) :
    prefixCenter k u + (1 : ℂ) / (2 : ℂ) ^ k ∈ cell k u := by
  refine ⟨1, ⟨fun _ => 0, addressMap_zero⟩, rfl⟩

lemma ediam_closedBall_le (c : ℂ) (R : ℝ) :
    Metric.ediam (Metric.closedBall c R) ≤ ENNReal.ofReal (2 * R) := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = dist x c + dist y c := by rw [dist_comm c y]
    _ ≤ R + R := add_le_add (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy)
    _ = 2 * R := by ring

lemma rpow_two_log_three_div_log_two :
    (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := by field_simp [hlog2]
  rw [this, Real.exp_log (by norm_num)]

lemma dimH_gasket_le :
    dimH my_gasket ≤ ENNReal.ofReal (Real.log 3 / Real.log 2) := by
  let sg : ℝ := Real.log 3 / Real.log 2
  have hsg_nonneg : 0 ≤ sg := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  let d : ℝ≥0 := ⟨sg, hsg_nonneg⟩
  have hcov : ∀ k : ℕ, my_gasket ⊆ ⋃ u : Fin k → Fin 3,
      Metric.closedBall (prefixCenter k u) (1 / (2 : ℝ) ^ k) := by
    intro k w hw
    rw [gasket_eq_iUnion_cell k, Set.mem_iUnion] at hw
    rcases hw with ⟨u, hu⟩
    exact Set.mem_iUnion.mpr ⟨u, cell_subset_closedBall k u hu⟩
  let r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (2 * (1 / (2 : ℝ) ^ k))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hreal : Tendsto (fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 (2 * 0)) :=
      hpow0.const_mul 2
    have h0 : ENNReal.ofReal (2 * 0) = 0 := by simp
    rw [← h0]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (by simpa [one_div] using hreal)
  have hmeas_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (d : ℝ) my_gasket r hr
    (fun k (u : Fin k → Fin 3) => Metric.closedBall (prefixCenter k u) (1 / (2 : ℝ) ^ k))
    (Eventually.of_forall fun k u => ediam_closedBall_le _ _)
    (Eventually.of_forall hcov)
  have hsum_le : ∀ k : ℕ,
      (∑ u : Fin k → Fin 3,
        Metric.ediam (Metric.closedBall (prefixCenter k u) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ sg) := by
    intro k
    have hterm : ∀ u : Fin k → Fin 3,
        Metric.ediam (Metric.closedBall (prefixCenter k u) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ) ≤
          (r k) ^ (d : ℝ) := fun u =>
      ENNReal.rpow_le_rpow (ediam_closedBall_le _ _) hsg_nonneg
    have hrk_pow : (r k) ^ (d : ℝ) = ENNReal.ofReal ((2 * (1 / (2 : ℝ) ^ k)) ^ sg) := by
      change (ENNReal.ofReal (2 * (1 / (2 : ℝ) ^ k))) ^ sg = _
      exact @ENNReal.ofReal_rpow_of_nonneg (2 * (1 / (2 : ℝ) ^ k)) sg (by positivity) hsg_nonneg
    have h2k : ((2 : ℝ) ^ k) ^ sg = (3 : ℝ) ^ k := by
      rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) sg,
        Real.rpow_mul (by norm_num), rpow_two_log_three_div_log_two, Real.rpow_natCast]
    calc
      (∑ u : Fin k → Fin 3,
          Metric.ediam (Metric.closedBall (prefixCenter k u) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ))
        ≤ ∑ _u : Fin k → Fin 3, (r k) ^ (d : ℝ) := Finset.sum_le_sum fun u _ => hterm u
      _ = (3 ^ k : ℕ) • (r k) ^ (d : ℝ) := by
          simp [Fintype.card_pi, Fintype.card_fin]
      _ = ENNReal.ofReal ((3 : ℝ) ^ k * (2 * (1 / (2 : ℝ) ^ k)) ^ sg) := by
          rw [nsmul_eq_mul, hrk_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          push_cast; rfl
      _ = ENNReal.ofReal ((2 : ℝ) ^ sg) := by
          congr 1
          rw [Real.mul_rpow (by norm_num) (by positivity), one_div,
            Real.inv_rpow (by positivity), h2k]
          have h3pos : (3 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h3pos]
  have hlim_le : liminf (fun k : ℕ => ∑ u : Fin k → Fin 3,
      Metric.ediam (Metric.closedBall (prefixCenter k u) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ)) atTop ≤
      ENNReal.ofReal ((2 : ℝ) ^ sg) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hsum_le)
  have hne_top : μH[d] my_gasket ≠ ⊤ :=
    ((hmeas_le.trans hlim_le).trans_lt ENNReal.ofReal_lt_top).ne
  have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal sg := (ENNReal.ofReal_eq_coe_nnreal hsg_nonneg).symm
  rw [← hd_eq]
  exact dimH_le_of_hausdorffMeasure_ne_top hne_top

lemma digitInt_cast (a : Fin 3) :
    ((digitInt a).1 : ℂ) + ((digitInt a).2 : ℂ) * my_omega = my_omega ^ a.val := by
  have hlt : a.val < 3 := a.isLt
  rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2) with h0 | h1 | h2
  · simp [digitInt, h0]
  · simp [digitInt, h1]
  · simp [digitInt, h2]
    linear_combination -one_add_omega_add_sq

lemma prefixInt_cast (k : ℕ) (u : Fin k → Fin 3) :
    ((prefixInt k u).1 : ℂ) + ((prefixInt k u).2 : ℂ) * my_omega =
      (2 : ℂ) ^ k * prefixCenter k u := by
  induction k with
  | zero => simp [prefixInt, prefixCenter]
  | succ k ih =>
    unfold prefixCenter
    rw [Fin.sum_univ_castSucc]
    simp only [prefixInt]
    push_cast
    have hlast := digitInt_cast (u (Fin.last k))
    have hih := ih (fun i => u i.castSucc)
    unfold prefixCenter at hih
    have hpow_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    calc
      (2 * ((prefixInt k (fun i => u i.castSucc)).1 : ℂ) + ((digitInt (u (Fin.last k))).1 : ℂ)) +
          (2 * ((prefixInt k (fun i => u i.castSucc)).2 : ℂ) + ((digitInt (u (Fin.last k))).2 : ℂ)) * my_omega
        = 2 * (((prefixInt k (fun i => u i.castSucc)).1 : ℂ) +
            ((prefixInt k (fun i => u i.castSucc)).2 : ℂ) * my_omega) +
          (((digitInt (u (Fin.last k))).1 : ℂ) + ((digitInt (u (Fin.last k))).2 : ℂ) * my_omega) := by ring
      _ = 2 * ((2 : ℂ) ^ k * ∑ i : Fin k, my_omega ^ (u i.castSucc).val / (2 : ℂ) ^ (i.val + 1)) +
          my_omega ^ (u (Fin.last k)).val := by rw [hih, hlast]
      _ = (2 : ℂ) ^ (k + 1) * ((∑ i : Fin k, my_omega ^ (u i.castSucc).val / (2 : ℂ) ^ (i.val + 1)) +
          my_omega ^ (u (Fin.last k)).val / (2 : ℂ) ^ (k + 1)) := by
          rw [mul_add, pow_succ]
          have hcancel : (2 : ℂ) ^ k * 2 * (my_omega ^ (u (Fin.last k)).val / ((2 : ℂ) ^ k * 2)) =
              my_omega ^ (u (Fin.last k)).val := by
            field_simp [hpow_ne]
          rw [hcancel]
          ring

lemma prefixInt_injective (k : ℕ) : Function.Injective (prefixInt k) := by
  induction k with
  | zero =>
    intro u v _
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro u v huv
    simp only [prefixInt, Prod.mk.injEq] at huv
    rcases huv with ⟨h1, h2⟩
    have ha : (u (Fin.last k)).val < 3 := (u (Fin.last k)).isLt
    have hb : (v (Fin.last k)).val < 3 := (v (Fin.last k)).isLt
    have hab_val : (u (Fin.last k)).val = (v (Fin.last k)).val := by
      rcases (by omega : (u (Fin.last k)).val = 0 ∨ (u (Fin.last k)).val = 1 ∨ (u (Fin.last k)).val = 2) with ha0 | ha1 | ha2 <;>
      rcases (by omega : (v (Fin.last k)).val = 0 ∨ (v (Fin.last k)).val = 1 ∨ (v (Fin.last k)).val = 2) with hb0 | hb1 | hb2 <;>
      simp_all [digitInt] <;> omega
    have hab : u (Fin.last k) = v (Fin.last k) := Fin.ext hab_val
    rw [hab] at h1 h2
    have hp1 : (prefixInt k (fun i => u i.castSucc)).1 = (prefixInt k (fun i => v i.castSucc)).1 := by omega
    have hp2 : (prefixInt k (fun i => u i.castSucc)).2 = (prefixInt k (fun i => v i.castSucc)).2 := by omega
    have hinit : (fun i : Fin k => u i.castSucc) = (fun i : Fin k => v i.castSucc) :=
      ih (Prod.ext hp1 hp2)
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact hab
    · intro j; exact congr_fun hinit j

lemma card_prefix_close_le_99 (k : ℕ) (w : ℂ) :
    (Finset.univ.filter (fun u : Fin k → Fin 3 =>
      dist (prefixCenter k u) w < 3 / (2 : ℝ) ^ k)).card ≤ 99 := by
  classical
  let S := Finset.univ.filter (fun u : Fin k → Fin 3 =>
    dist (prefixCenter k u) w < 3 / (2 : ℝ) ^ k)
  let W : ℂ := (2 : ℂ) ^ k * w
  let Y : ℝ := 2 * W.im / Real.sqrt 3
  let X : ℝ := W.re + Y / 2
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (⌊X⌋ - 5) (⌊X⌋ + 5) ×ˢ Finset.Icc (⌊Y⌋ - 4) (⌊Y⌋ + 4)
  have hsub : Finset.image (prefixInt k) S ⊆ B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨u, huS, rfl⟩
    have hdist : dist (prefixCenter k u) w < 3 / (2 : ℝ) ^ k := (Finset.mem_filter.mp huS).2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hnorm : ‖(((prefixInt k u).1 : ℂ) + ((prefixInt k u).2 : ℂ) * my_omega) - W‖ < 3 := by
      rw [prefixInt_cast]
      have hmul : (((2 : ℂ) ^ k * prefixCenter k u) - W) = (2 : ℂ) ^ k * (prefixCenter k u - w) := by
        dsimp [W]; ring
      rw [hmul, norm_mul, Complex.norm_pow, Complex.norm_ofNat, ← dist_eq_norm]
      exact (lt_div_iff₀' h2pos).mp hdist
    have him_lt : |((prefixInt k u).2 : ℝ) * (Real.sqrt 3 / 2) - W.im| < 3 := by
      have heq_im : ((((prefixInt k u).1 : ℂ) + ((prefixInt k u).2 : ℂ) * my_omega) - W).im =
          ((prefixInt k u).2 : ℝ) * (Real.sqrt 3 / 2) - W.im := by
        simp [omega_im]
      rw [← heq_im]
      exact (Complex.abs_im_le_norm _).trans_lt hnorm
    have hre_lt : |((prefixInt k u).1 : ℝ) - ((prefixInt k u).2 : ℝ) / 2 - W.re| < 3 := by
      have heq_re : ((((prefixInt k u).1 : ℂ) + ((prefixInt k u).2 : ℂ) * my_omega) - W).re =
          ((prefixInt k u).1 : ℝ) - ((prefixInt k u).2 : ℝ) / 2 - W.re := by
        simp [omega_re]; ring
      rw [← heq_re]
      exact (Complex.abs_re_le_norm _).trans_lt hnorm
    have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs_pos : 0 < Real.sqrt 3 := by positivity
      nlinarith
    have hy_diff : |((prefixInt k u).2 : ℝ) - Y| < 4 := by
      have hs_pos : 0 < Real.sqrt 3 := by positivity
      have h1 : |((prefixInt k u).2 : ℝ) - Y| * (Real.sqrt 3 / 2) < 3 := by
        have hid_y : (((prefixInt k u).2 : ℝ) - Y) * (Real.sqrt 3 / 2) =
            ((prefixInt k u).2 : ℝ) * (Real.sqrt 3 / 2) - W.im := by
          dsimp [Y]
          field_simp [hs_pos.ne']
        rw [← abs_of_pos (by positivity : 0 < Real.sqrt 3 / 2), ← abs_mul, hid_y]
        exact him_lt
      nlinarith [abs_nonneg (((prefixInt k u).2 : ℝ) - Y)]
    rw [abs_lt] at hre_lt hy_diff
    have hx_diff : -5 < ((prefixInt k u).1 : ℝ) - X ∧ ((prefixInt k u).1 : ℝ) - X < 5 := by
      dsimp [X]
      constructor <;> linarith
    have hy_fl1 : (⌊Y⌋ : ℝ) ≤ Y := Int.floor_le Y
    have hy_fl2 : Y < (⌊Y⌋ : ℝ) + 1 := Int.lt_floor_add_one Y
    have hx_fl1 : (⌊X⌋ : ℝ) ≤ X := Int.floor_le X
    have hx_fl2 : X < (⌊X⌋ : ℝ) + 1 := Int.lt_floor_add_one X
    have hy_lo : ⌊Y⌋ - 4 ≤ (prefixInt k u).2 := by
      have : ((⌊Y⌋ - 4 : ℤ) : ℝ) < ((prefixInt k u).2 : ℝ) := by push_cast; linarith
      exact le_of_lt (Int.cast_lt.mp this)
    have hy_hi : (prefixInt k u).2 ≤ ⌊Y⌋ + 4 := by
      have : ((prefixInt k u).2 : ℝ) < ((⌊Y⌋ + 5 : ℤ) : ℝ) := by push_cast; linarith
      have hlt5 : (prefixInt k u).2 < ⌊Y⌋ + 5 := Int.cast_lt.mp this
      omega
    have hx_lo : ⌊X⌋ - 5 ≤ (prefixInt k u).1 := by
      have : ((⌊X⌋ - 5 : ℤ) : ℝ) < ((prefixInt k u).1 : ℝ) := by push_cast; linarith
      exact le_of_lt (Int.cast_lt.mp this)
    have hx_hi : (prefixInt k u).1 ≤ ⌊X⌋ + 5 := by
      have : ((prefixInt k u).1 : ℝ) < ((⌊X⌋ + 6 : ℤ) : ℝ) := by push_cast; linarith
      have hlt6 : (prefixInt k u).1 < ⌊X⌋ + 6 := Int.cast_lt.mp this
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx_lo, hx_hi⟩, Finset.mem_Icc.mpr ⟨hy_lo, hy_hi⟩⟩
  calc
    S.card = (Finset.image (prefixInt k) S).card :=
      (Finset.card_image_of_injective S (prefixInt_injective k)).symm
    _ ≤ B.card := Finset.card_le_card hsub
    _ = 99 := by
      dsimp [B]
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      have hx11 : ⌊X⌋ + 5 + 1 - (⌊X⌋ - 5) = 11 := by ring
      have hy9 : ⌊Y⌋ + 4 + 1 - (⌊Y⌋ - 4) = 9 := by ring
      rw [hx11, hy9]
      decide

lemma le_dimH_gasket :
    ENNReal.ofReal (Real.log 3 / Real.log 2) ≤ dimH my_gasket := by
  classical
  let sg : ℝ := Real.log 3 / Real.log 2
  have hsg_pos : 0 < sg := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  let d : ℝ≥0 := ⟨sg, hsg_pos.le⟩
  have hd_eq : ENNReal.ofReal sg = (d : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hsg_pos.le
  rw [hd_eq]
  refine le_dimH_of_hausdorffMeasure_ne_zero ?_
  intro hzero
  rw [MeasureTheory.Measure.hausdorffMeasure_apply] at hzero
  have hiInf : (⨅ (t : ℕ → Set ℂ) (_ : my_gasket ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 4)),
      ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ)) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← hzero]
    exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set ℂ) (_ : my_gasket ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
        ∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ))
      (ENNReal.ofReal (1 / 4)) (by simp)
  have hex_lt : ∃ (t : ℕ → Set ℂ), (my_gasket ⊆ ⋃ n, t n) ∧
      (∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 4)) ∧
      (∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ)) < ENNReal.ofReal (1 / 1000) := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 1000) := by simp
    rw [← hiInf] at hpos
    simpa only [iInf_lt_iff, exists_prop] using hpos
  rcases hex_lt with ⟨t, hcov, hdiam, htsum_lt⟩
  have hex_ball : ∀ n : ℕ, ∃ (c : ℂ) (R : ℝ),
      0 < R ∧ R < 1 / 2 ∧ t n ⊆ Metric.ball c R ∧
      ENNReal.ofReal (R ^ sg) ≤
        (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ)) +
          ENNReal.ofReal ((1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    let eps_n : ℝ := (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
    have heps_pos : 0 < eps_n := by positivity
    by_cases hne : (t n).Nonempty
    · rcases hne with ⟨c, hc⟩
      have hd_lt_top : Metric.ediam (t n) < ⊤ := (hdiam n).trans_lt ENNReal.ofReal_lt_top
      let dn : ℝ := (Metric.ediam (t n)).toReal
      have hdn_nonneg : 0 ≤ dn := ENNReal.toReal_nonneg
      have hdn_le : dn ≤ 1 / 4 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiam n)
        simpa using this
      have hcont : ContinuousAt (fun x : ℝ => x ^ sg) dn :=
        Real.continuousAt_rpow_const dn sg (Or.inr hsg_pos.le)
      rcases Metric.continuousAt_iff.mp hcont eps_n heps_pos with ⟨δ0, hδ0_pos, hδ0⟩
      let δ : ℝ := min (δ0 / 2) (1 / 8)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ0_pos) (by norm_num)
      refine ⟨c, dn + δ, by linarith, by linarith [min_le_right (δ0 / 2) (1 / 8 : ℝ)], ?_, ?_⟩
      · intro x hx
        rw [Metric.mem_ball, dist_comm]
        have hed : edist c x ≤ Metric.ediam (t n) := Metric.edist_le_ediam_of_mem hc hx
        have hd_le : dist c x ≤ dn := by
          rw [edist_dist] at hed
          exact (ENNReal.ofReal_le_iff_le_toReal hd_lt_top.ne).mp hed
        linarith
      · have hdist_δ : dist (dn + δ) dn < δ0 := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ0_pos)
        have hdiff := hδ0 hdist_δ
        rw [Real.dist_eq] at hdiff
        have hle_real : (dn + δ) ^ sg ≤ dn ^ sg + eps_n := by linarith [(abs_lt.mp hdiff).2]
        have hsup_eq : (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ)) =
            ENNReal.ofReal (dn ^ sg) := by
          have hne' : (t n).Nonempty := ⟨c, hc⟩
          rw [ciSup_pos hne']
          have hof : Metric.ediam (t n) = ENNReal.ofReal dn := (ENNReal.ofReal_toReal hd_lt_top.ne).symm
          rw [hof]
          change ENNReal.ofReal dn ^ sg = ENNReal.ofReal (dn ^ sg)
          exact ENNReal.ofReal_rpow_of_nonneg hdn_nonneg hsg_pos.le
        rw [hsup_eq, ← ENNReal.ofReal_add (by positivity) heps_pos.le]
        exact ENNReal.ofReal_le_ofReal hle_real
    · let R : ℝ := min (1 / 4) (eps_n ^ (1 / sg))
      have hR_pos : 0 < R := lt_min (by norm_num) (Real.rpow_pos_of_pos heps_pos _)
      have ht_empty : t n = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      refine ⟨0, R, hR_pos, by linarith [min_le_left (1 / 4 : ℝ) (eps_n ^ (1 / sg))],
        by simp [ht_empty], ?_⟩
      have hR_pow : R ^ sg ≤ eps_n := by
        calc
          R ^ sg ≤ (eps_n ^ (1 / sg)) ^ sg :=
            Real.rpow_le_rpow hR_pos.le (min_le_right _ _) hsg_pos.le
          _ = eps_n := by
            rw [← Real.rpow_mul heps_pos.le, one_div_mul_cancel hsg_pos.ne', Real.rpow_one]
      exact (ENNReal.ofReal_le_ofReal hR_pow).trans le_add_self
  choose center rad hrad_pos hrad_lt_half hsub_ball hrad_pow using hex_ball
  have hopen_cov : my_gasket ⊆ ⋃ n : ℕ, Metric.ball (center n) (rad n) :=
    hcov.trans (Set.iUnion_mono hsub_ball)
  obtain ⟨F, hF_cov⟩ := isCompact_gasket.elim_finite_subcover
    (fun n => Metric.ball (center n) (rad n)) (fun _ => Metric.isOpen_ball) hopen_cov
  have hpow0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex_N : ∀ n : ℕ, ∃ k : ℕ, (1 / 2 : ℝ) ^ k < rad n := fun n =>
    (hpow0.eventually (gt_mem_nhds (hrad_pos n))).exists
  choose k_of hk_of using hex_N
  let N : ℕ := F.sup k_of + 1
  have hpowN_lt : ∀ n ∈ F, (1 / 2 : ℝ) ^ N < rad n := by
    intro n hn
    have hle : k_of n ≤ N := le_trans (Finset.le_sup hn) (Nat.le_succ _)
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle).trans_lt (hk_of n)
  let pt : (Fin N → Fin 3) → ℂ := fun w => prefixCenter N w + (1 : ℂ) / (2 : ℂ) ^ N
  have hpt_mem : ∀ w : Fin N → Fin 3, pt w ∈ my_gasket :=
    fun w => cell_subset_gasket N w (point_mem_cell N w)
  have hcard_ball : ∀ n ∈ F,
      ((Finset.univ.filter (fun w : Fin N → Fin 3 =>
        pt w ∈ Metric.ball (center n) (rad n))).card : ℝ) ≤
        297 * (3 : ℝ) ^ N * (rad n) ^ sg := by
    intro n hn
    have hex_m : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ rad n :=
      ⟨N, ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)).trans_lt (hpowN_lt n hn)).le⟩
    let m : ℕ := Nat.find hex_m
    have hm_spec : (1 / 2 : ℝ) ^ (m + 1) ≤ rad n := Nat.find_spec hex_m
    have hm_lt_N : m < N := by
      have hN1 : (1 / 2 : ℝ) ^ ((N - 1) + 1) ≤ rad n := by
        have hN_pos : 1 ≤ N := Nat.succ_pos _
        have heq : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
        rw [heq]
        exact (hpowN_lt n hn).le
      exact Nat.lt_of_le_of_lt (Nat.find_min' hex_m hN1) (Nat.sub_lt (Nat.succ_pos _) zero_lt_one)
    have hrad_lt_m : rad n < (1 / 2 : ℝ) ^ m := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0]; simp; exact (hrad_lt_half n).trans (by norm_num)
      · have hlt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one
        have hnot := not_le.mp (Nat.find_min hex_m hlt)
        have heq : (m - 1) + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
        rwa [heq] at hnot
    let splitEquiv : (Fin N → Fin 3) ≃ (Fin m → Fin 3) × (Fin (N - m) → Fin 3) :=
      { toFun := fun w => (fun i => w ⟨i.val, lt_trans i.isLt hm_lt_N⟩,
          fun j => w ⟨m + j.val, by omega⟩)
        invFun := fun p k => if hk : k.val < m then p.1 ⟨k.val, hk⟩
          else p.2 ⟨k.val - m, by omega⟩
        left_inv := fun w => by
          funext k; dsimp
          split_ifs with hk
          · rfl
          · congr 1; ext; dsimp; omega
        right_inv := fun p => by
          rcases p with ⟨u, v⟩
          ext i
          · dsimp; simp [i.isLt]
          · dsimp
            have hnot : ¬ (m + i.val < m) := by omega
            simp [hnot] }
    have hprefix_close : ∀ w : Fin N → Fin 3,
        pt w ∈ Metric.ball (center n) (rad n) →
        dist (prefixCenter m (splitEquiv w).1) (center n) < 3 / (2 : ℝ) ^ m := by
      intro w hw
      let addr : ℕ → Fin 3 := fun r => if hr : r < N then w ⟨r, hr⟩ else 0
      have hpt_eq : pt w = addressMap addr := by
        have hsp := addressMap_split N addr
        have hu : (fun r : Fin N => addr r.val) = w := by
          funext r; dsimp only [addr]; rw [dif_pos r.isLt]
        have ht : (fun r : ℕ => addr (r + N)) = fun _ => 0 := by
          funext r
          have hnot : ¬ (r + N < N) := by omega
          dsimp only [addr]; rw [dif_neg hnot]
        rw [hu, ht, addressMap_zero] at hsp
        exact hsp.symm
      have hpt_cell_m : pt w ∈ cell m (splitEquiv w).1 := by
        rw [hpt_eq]
        have hsp_m := addressMap_split m addr
        have hum : (fun r : Fin m => addr r.val) = (splitEquiv w).1 := by
          funext r
          have hrN : r.val < N := lt_trans r.isLt hm_lt_N
          dsimp only [addr, splitEquiv]; rw [dif_pos hrN]; rfl
        rw [hum] at hsp_m
        exact ⟨addressMap (fun r => addr (r + m)), ⟨fun r => addr (r + m), rfl⟩, hsp_m.symm⟩
      have hd1 : dist (pt w) (prefixCenter m (splitEquiv w).1) ≤ 1 / (2 : ℝ) ^ m :=
        Metric.mem_closedBall.mp (cell_subset_closedBall m _ hpt_cell_m)
      have hd2 : dist (pt w) (center n) < (1 / 2 : ℝ) ^ m :=
        (Metric.mem_ball.mp hw).trans (by simpa [one_div] using hrad_lt_m)
      calc
        dist (prefixCenter m (splitEquiv w).1) (center n)
          ≤ dist (prefixCenter m (splitEquiv w).1) (pt w) + dist (pt w) (center n) :=
            dist_triangle _ _ _
        _ = dist (pt w) (prefixCenter m (splitEquiv w).1) + dist (pt w) (center n) := by
            rw [dist_comm]
        _ < 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by
            have hd2' : dist (pt w) (center n) < 1 / (2 : ℝ) ^ m := by simpa [one_div] using hd2
            linarith
        _ < 3 / (2 : ℝ) ^ m := by
            have h2pos : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
            have h3eq : (3 : ℝ) / (2 : ℝ) ^ m = 3 * (1 / (2 : ℝ) ^ m) := by ring
            rw [h3eq]; linarith
    let goodU := Finset.univ.filter (fun u : Fin m → Fin 3 =>
      dist (prefixCenter m u) (center n) < 3 / (2 : ℝ) ^ m)
    have hcard_nat : (Finset.univ.filter (fun w : Fin N → Fin 3 =>
        pt w ∈ Metric.ball (center n) (rad n))).card ≤ 99 * 3 ^ (N - m) := by
      have himg : Finset.map splitEquiv.toEmbedding
          (Finset.univ.filter (fun w : Fin N → Fin 3 => pt w ∈ Metric.ball (center n) (rad n))) ⊆
          goodU ×ˢ (Finset.univ : Finset (Fin (N - m) → Fin 3)) := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨w, hw, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hprefix_close w (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _⟩
      calc
        (Finset.univ.filter (fun w : Fin N → Fin 3 => pt w ∈ Metric.ball (center n) (rad n))).card
          = (Finset.map splitEquiv.toEmbedding _).card := (Finset.card_map _).symm
        _ ≤ (goodU ×ˢ (Finset.univ : Finset (Fin (N - m) → Fin 3))).card := Finset.card_le_card himg
        _ = goodU.card * 3 ^ (N - m) := by simp [Finset.card_product, Fintype.card_pi, Fintype.card_fin]
        _ ≤ 99 * 3 ^ (N - m) := Nat.mul_le_mul_right _ (card_prefix_close_le_99 m (center n))
    have h3split : ((3 ^ (N - m) : ℕ) : ℝ) = (3 : ℝ) ^ N * ((1 / 3 : ℝ) ^ m) := by
      push_cast
      have hNm : N = (N - m) + m := (Nat.sub_add_cancel hm_lt_N.le).symm
      conv_rhs => rw [hNm, pow_add]
      have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
      rw [one_div_pow]
      field_simp [h3m]
    have hpow_sg : ((1 / 2 : ℝ) ^ (m + 1)) ^ sg = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by
      have h2m1 : ((2 : ℝ) ^ (m + 1)) ^ sg = (3 : ℝ) ^ (m + 1) := by
        rw [← Real.rpow_natCast 2 (m + 1), ← Real.rpow_mul (by norm_num),
          mul_comm ((m + 1 : ℕ) : ℝ) sg, Real.rpow_mul (by norm_num),
          rpow_two_log_three_div_log_two, Real.rpow_natCast]
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), h2m1, pow_succ]
      rw [mul_inv, one_div, inv_pow, mul_comm]
    have hrad_sg : (1 / 3 : ℝ) ^ m ≤ 3 * (rad n) ^ sg := by
      have hle := Real.rpow_le_rpow (by positivity) hm_spec hsg_pos.le
      rw [hpow_sg] at hle
      linarith
    calc
      ((Finset.univ.filter (fun w : Fin N → Fin 3 => pt w ∈ Metric.ball (center n) (rad n))).card : ℝ)
        ≤ ((99 * 3 ^ (N - m) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
      _ = 99 * ((3 ^ (N - m) : ℕ) : ℝ) := by push_cast; ring
      _ = 99 * ((3 : ℝ) ^ N * (1 / 3 : ℝ) ^ m) := by rw [h3split]
      _ ≤ 99 * ((3 : ℝ) ^ N * (3 * (rad n) ^ sg)) := by gcongr
      _ = 297 * (3 : ℝ) ^ N * (rad n) ^ sg := by ring
  have huniv_le : (3 ^ N : ℕ) ≤
      ∑ n ∈ F, (Finset.univ.filter (fun w : Fin N → Fin 3 =>
        pt w ∈ Metric.ball (center n) (rad n))).card := by
    have hsub_u : (Finset.univ : Finset (Fin N → Fin 3)) ⊆
        F.biUnion (fun n => Finset.univ.filter (fun w : Fin N → Fin 3 =>
          pt w ∈ Metric.ball (center n) (rad n))) := by
      intro w _
      have hm := hF_cov (hpt_mem w)
      simp only [Set.mem_iUnion, exists_prop] at hm
      rcases hm with ⟨n, hnF, hwn⟩
      exact Finset.mem_biUnion.mpr ⟨n, hnF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwn⟩⟩
    calc
      (3 ^ N : ℕ) = (Finset.univ : Finset (Fin N → Fin 3)).card := by
        simp [Fintype.card_pi, Fintype.card_fin]
      _ ≤ (F.biUnion _).card := Finset.card_le_card hsub_u
      _ ≤ ∑ n ∈ F, _ := Finset.card_biUnion_le
  have hsum_rad_ge : (1 / 297 : ℝ) ≤ ∑ n ∈ F, (rad n) ^ sg := by
    have hreal_le : ((3 : ℝ) ^ N) ≤ ∑ n ∈ F, (297 * (3 : ℝ) ^ N * (rad n) ^ sg) := by
      calc
        (3 : ℝ) ^ N = ((3 ^ N : ℕ) : ℝ) := by simp
        _ ≤ ∑ n ∈ F, ((Finset.univ.filter (fun w : Fin N → Fin 3 =>
            pt w ∈ Metric.ball (center n) (rad n))).card : ℝ) := by exact_mod_cast huniv_le
        _ ≤ ∑ n ∈ F, (297 * (3 : ℝ) ^ N * (rad n) ^ sg) := Finset.sum_le_sum hcard_ball
    rw [← Finset.mul_sum] at hreal_le
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
    nlinarith
  have hsum_enn_le : ENNReal.ofReal (∑ n ∈ F, (rad n) ^ sg) ≤ ENNReal.ofReal (2 / 1000) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.rpow_nonneg (hrad_pos n).le sg)]
    calc
      (∑ n ∈ F, ENNReal.ofReal ((rad n) ^ sg))
        ≤ ∑ n ∈ F, ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ)) +
            ENNReal.ofReal ((1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))) :=
          Finset.sum_le_sum fun n _ => hrad_pow n
      _ = (∑ n ∈ F, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ)) +
            ∑ n ∈ F, ENNReal.ofReal ((1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := Finset.sum_add_distrib
      _ ≤ (∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ)) +
            (∑' n : ℕ, ENNReal.ofReal ((1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))) :=
          add_le_add (ENNReal.sum_le_tsum F) (ENNReal.sum_le_tsum F)
      _ ≤ ENNReal.ofReal (1 / 1000) + ENNReal.ofReal (1 / 1000) := by
          refine add_le_add htsum_lt.le ?_
          have hs : Summable (fun n : ℕ => (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
            summable_geom_half_shift.mul_left (1 / 1000 : ℝ)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, tsum_mul_left,
            tsum_geom_half_shift]
          simp
      _ = ENNReal.ofReal (2 / 1000) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hreal_contra : ∑ n ∈ F, (rad n) ^ sg ≤ 2 / 1000 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn_le
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (hrad_pos n).le sg),
      ENNReal.toReal_ofReal (by norm_num)] at this
  linarith

lemma dimH_gasket_eq : dimH my_gasket = ENNReal.ofReal (Real.log 3 / Real.log 2) :=
  le_antisymm dimH_gasket_le le_dimH_gasket

lemma target_gasket_eq :
    2 * (dimH my_gasket).toReal - 2 = 2 * (Real.log 3 / Real.log 2) - 2 := by
  have hpos : 0 ≤ Real.log 3 / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  rw [dimH_gasket_eq, ENNReal.toReal_ofReal hpos]

/-! ### Pillar 4: Universal Hausdorff-to-Box Dimension Bridge -/

lemma cover_set_nonempty {S : Set ℂ} (hS : S ⊆ my_gasket) (k : ℕ) :
    {m : ℕ | ∃ centers : Fin m → ℂ,
      S ⊆ ⋃ i, Metric.closedBall (centers i) (1 / (2 : ℝ) ^ k)}.Nonempty := by
  let e : Fin (3 ^ k) ≃ (Fin k → Fin 3) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])).symm
  refine ⟨3 ^ k, fun i => prefixCenter k (e i), ?_⟩
  intro w hw
  have hgw : w ∈ my_gasket := hS hw
  rw [gasket_eq_iUnion_cell k, Set.mem_iUnion] at hgw
  rcases hgw with ⟨u, hu⟩
  exact Set.mem_iUnion.mpr ⟨e.symm u, by simpa using cell_subset_closedBall k u hu⟩

lemma my_cover_spec {S : Set ℂ} (hS : S ⊆ my_gasket) (k : ℕ) :
    ∃ centers : Fin (my_cover S k) → ℂ,
      S ⊆ ⋃ i, Metric.closedBall (centers i) (1 / (2 : ℝ) ^ k) :=
  Nat.sInf_mem (cover_set_nonempty hS k)

lemma one_le_my_cover {S : Set ℂ} (hS : S ⊆ my_gasket) (hne : S.Nonempty) (k : ℕ) :
    1 ≤ my_cover S k := by
  by_contra hlt
  have h0 : my_cover S k = 0 := by omega
  rcases my_cover_spec hS k with ⟨centers, hcov⟩
  rcases hne with ⟨x, hx⟩
  rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, _⟩
  exact Fin.elim0 (h0 ▸ i)

lemma le_dyadic_of_le_dimH {S : Set ℂ} (hS : S ⊆ my_gasket) (hne : S.Nonempty)
    {s : ℝ} (hs_pos : 0 < s) (hdim : ENNReal.ofReal s ≤ dimH S) :
    ∀ eps : ℝ, 0 < eps →
      ∀ᶠ k : ℕ in atTop,
        s - eps ≤ Real.log (my_cover S k : ℝ) / ((k : ℝ) * Real.log 2) := by
  intro eps heps
  by_cases hse : s - eps ≤ 0
  · refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    have h1 : (1 : ℝ) ≤ (my_cover S k : ℝ) := by exact_mod_cast one_le_my_cover hS hne k
    have hlog_nn : 0 ≤ Real.log (my_cover S k : ℝ) := Real.log_nonneg h1
    have hden_pos : 0 < (k : ℝ) * Real.log 2 :=
      mul_pos (by exact_mod_cast (by omega : 0 < k)) (Real.log_pos (by norm_num))
    exact hse.trans (div_nonneg hlog_nn hden_pos.le)
  · push Not at hse
    by_contra hnot
    have hfreq : ∃ᶠ k : ℕ in atTop,
        Real.log (@Nat.cast ℝ _ (my_cover S k)) / (@Nat.cast ℝ _ k * Real.log 2) < s - eps := by
      simpa only [not_eventually, not_le] using hnot
    rw [Filter.frequently_atTop] at hfreq
    let φ : ℕ → ℕ := fun n =>
      Nat.recOn n (Classical.choose (hfreq 1))
        (fun _ prev => Classical.choose (hfreq (prev + 1)))
    have hφ_def0 : φ 0 = Classical.choose (hfreq 1) := rfl
    have hφ_defs : ∀ k : ℕ, φ (k + 1) = Classical.choose (hfreq (φ k + 1)) := fun _ => rfl
    have hφ_ge1 : 1 ≤ φ 0 := (Classical.choose_spec (hfreq 1)).1
    have hφ_step : ∀ n : ℕ, φ n + 1 ≤ φ (n + 1) :=
      fun n => (Classical.choose_spec (hfreq (φ n + 1))).1
    have hφ_id : ∀ n : ℕ, n + 1 ≤ φ n := by
      intro n
      induction n with
      | zero => exact hφ_ge1
      | succ n ih => have := hφ_step n; omega
    have hφ_lt : ∀ n : ℕ,
        Real.log (@Nat.cast ℝ _ (my_cover S (φ n))) /
          (@Nat.cast ℝ _ (φ n) * Real.log 2) < s - eps := by
      intro n
      cases n with
      | zero => rw [hφ_def0]; exact (Classical.choose_spec (hfreq 1)).2
      | succ k => rw [hφ_defs k]; exact (Classical.choose_spec (hfreq (φ k + 1))).2
    let dval : ℝ := s - eps / 2
    have hdval_pos : 0 < dval := by dsimp [dval]; linarith
    let d : ℝ≥0 := ⟨dval, hdval_pos.le⟩
    have hd_lt : (d : ℝ≥0∞) < dimH S := by
      have hlt_s : (d : ℝ≥0∞) < ENNReal.ofReal s := by
        have hd_coe : (d : ℝ≥0∞) = ENNReal.ofReal dval :=
          (ENNReal.ofReal_eq_coe_nnreal hdval_pos.le).symm
        rw [hd_coe]
        exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [dval]; linarith)
      exact hlt_s.trans_le hdim
    have htop : μH[d] S = ⊤ := hausdorffMeasure_of_lt_dimH hd_lt
    let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (2 * (1 / (2 : ℝ) ^ (φ n)))
    have hr : Tendsto r atTop (𝓝 0) := by
      have hpow0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hφ_pow0 : Tendsto (fun n : ℕ => 2 * ((1 / 2 : ℝ) ^ (φ n))) atTop (𝓝 (2 * 0)) := by
        refine (squeeze_zero (fun _ => by positivity) (fun n => ?_) hpow0).const_mul 2
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hφ_id n; omega)
      have h0 : ENNReal.ofReal (2 * 0) = 0 := by simp
      rw [← h0]
      exact (ENNReal.continuous_ofReal.tendsto _).comp (by simpa [one_div] using hφ_pow0)
    let centers : ∀ n : ℕ, Fin (my_cover S (φ n)) → ℂ :=
      fun n => Classical.choose (my_cover_spec hS (φ n))
    have hcenters : ∀ n : ℕ,
        S ⊆ ⋃ i, Metric.closedBall (centers n i) (1 / (2 : ℝ) ^ (φ n)) :=
      fun n => Classical.choose_spec (my_cover_spec hS (φ n))
    have hmeas_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
      (d : ℝ) S r hr
      (fun n i => Metric.closedBall (centers n i) (1 / (2 : ℝ) ^ (φ n)))
      (Eventually.of_forall fun n i => ediam_closedBall_le _ _)
      (Eventually.of_forall hcenters)
    have hsum_bdd : ∀ n : ℕ,
        (∑ i : Fin (my_cover S (φ n)),
          Metric.ediam (Metric.closedBall (centers n i) (1 / (2 : ℝ) ^ (φ n))) ^ (d : ℝ)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ dval) := by
      intro n
      let fnR : ℝ := @Nat.cast ℝ _ (φ n)
      let mcR : ℝ := @Nat.cast ℝ _ (my_cover S (φ n))
      have hm_pos : (0 : ℝ) < mcR :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one (one_le_my_cover hS hne (φ n)))
      have hden_pos : 0 < fnR * Real.log 2 := by
        dsimp [fnR]
        exact mul_pos (Nat.cast_pos.mpr (by have := hφ_id n; omega))
          (Real.log_pos (by norm_num))
      have hlog_lt : Real.log mcR < (s - eps) * (fnR * Real.log 2) :=
        (div_lt_iff₀ hden_pos).mp (hφ_lt n)
      have hm_le : mcR ≤ (2 : ℝ) ^ ((s - eps) * fnR) := by
        have hexp := (Real.exp_lt_exp.mpr hlog_lt).le
        rw [Real.exp_log hm_pos] at hexp
        refine hexp.trans_eq ?_
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hrn_pow : (r n) ^ (d : ℝ) = ENNReal.ofReal ((2 * (1 / (2 : ℝ) ^ (φ n))) ^ dval) := by
        change (ENNReal.ofReal (2 * (1 / (2 : ℝ) ^ (φ n)))) ^ dval = _
        exact @ENNReal.ofReal_rpow_of_nonneg (2 * (1 / (2 : ℝ) ^ (φ n))) dval
          (by positivity) hdval_pos.le
      calc
        (∑ i : Fin (my_cover S (φ n)),
            Metric.ediam (Metric.closedBall (centers n i) (1 / (2 : ℝ) ^ (φ n))) ^ (d : ℝ))
          ≤ ∑ _i : Fin (my_cover S (φ n)), (r n) ^ (d : ℝ) :=
            Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (ediam_closedBall_le _ _) hdval_pos.le
        _ = (my_cover S (φ n)) • (r n) ^ (d : ℝ) := by simp
        _ = ENNReal.ofReal (mcR * (2 * (1 / (2 : ℝ) ^ (φ n))) ^ dval) := by
            dsimp [mcR]
            rw [nsmul_eq_mul, hrn_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ dval) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h2split : (2 * (1 / (2 : ℝ) ^ (φ n))) ^ dval =
                (2 : ℝ) ^ dval * (2 : ℝ) ^ (-dval * fnR) := by
              dsimp [fnR]
              rw [Real.mul_rpow (by norm_num) (by positivity), one_div,
                Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 (φ n),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 2; ring
            rw [h2split]
            calc
              mcR * ((2 : ℝ) ^ dval * (2 : ℝ) ^ (-dval * fnR))
                ≤ (2 : ℝ) ^ ((s - eps) * fnR) * ((2 : ℝ) ^ dval * (2 : ℝ) ^ (-dval * fnR)) := by
                  gcongr
              _ = (2 : ℝ) ^ dval * ((2 : ℝ) ^ ((s - eps) * fnR) * (2 : ℝ) ^ (-dval * fnR)) := by ring
              _ = (2 : ℝ) ^ dval * (2 : ℝ) ^ (((s - eps) - dval) * fnR) := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  congr 2; ring
              _ ≤ (2 : ℝ) ^ dval * 1 := by
                  gcongr
                  refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
                  have hφ_nn : (0 : ℝ) ≤ fnR := Nat.cast_nonneg _
                  have hneg : (s - eps) - dval ≤ 0 := by dsimp [dval]; linarith
                  exact mul_nonpos_of_nonpos_of_nonneg hneg hφ_nn
              _ = (2 : ℝ) ^ dval := mul_one _
    have hlim_le : liminf (fun n : ℕ => ∑ i : Fin (my_cover S (φ n)),
        Metric.ediam (Metric.closedBall (centers n i) (1 / (2 : ℝ) ^ (φ n))) ^ (d : ℝ)) atTop ≤
        ENNReal.ofReal ((2 : ℝ) ^ dval) :=
      liminf_le_of_frequently_le' (Frequently.of_forall hsum_bdd)
    have hlt_top : μH[d] S < ⊤ := (hmeas_le.trans hlim_le).trans_lt ENNReal.ofReal_lt_top
    exact hlt_top.ne htop

lemma dimH_le_of_upper_dyadic {S : Set ℂ} (hS : S ⊆ my_gasket)
    {s : ℝ} (hs_nn : 0 ≤ s)
    (hup : ∀ eps : ℝ, 0 < eps →
      ∀ᶠ k : ℕ in atTop,
        Real.log (my_cover S k : ℝ) / ((k : ℝ) * Real.log 2) ≤ s + eps) :
    dimH S ≤ ENNReal.ofReal s := by
  refine dimH_le fun d hd_top => ?_
  by_contra hnot
  push Not at hnot
  have hs_lt_d : s < (d : ℝ) := by
    have hd_coe : (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := (ENNReal.ofReal_eq_coe_nnreal d.2).symm
    rw [hd_coe] at hnot
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hs_nn (by
      by_contra hle; push Not at hle
      have : ENNReal.ofReal (d : ℝ) ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hle
      exact hnot.not_ge this))).mp hnot
  let eps : ℝ := ((d : ℝ) - s) / 2
  have heps_pos : 0 < eps := by dsimp [eps]; linarith
  let r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (2 * (1 / (2 : ℝ) ^ k))
  have hr : Tendsto r atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : ENNReal.ofReal (2 * 0) = 0 := by simp
    rw [← h0]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (by simpa [one_div] using hpow0.const_mul 2)
  let centers : ∀ k : ℕ, Fin (my_cover S k) → ℂ :=
    fun k => Classical.choose (my_cover_spec hS k)
  have hcenters : ∀ k : ℕ,
      S ⊆ ⋃ i, Metric.closedBall (centers k i) (1 / (2 : ℝ) ^ k) :=
    fun k => Classical.choose_spec (my_cover_spec hS k)
  have hmeas_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (d : ℝ) S r hr
    (fun k i => Metric.closedBall (centers k i) (1 / (2 : ℝ) ^ k))
    (Eventually.of_forall fun k i => ediam_closedBall_le _ _)
    (Eventually.of_forall hcenters)
  have hev_bdd : ∀ᶠ k : ℕ in atTop,
      (∑ i : Fin (my_cover S k),
        Metric.ediam (Metric.closedBall (centers k i) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) := by
    filter_upwards [hup eps heps_pos, eventually_ge_atTop 1] with k hk hk1
    rcases Nat.eq_zero_or_pos (my_cover S k) with hm0 | hm_pos
    · have : (∑ i : Fin (my_cover S k),
          Metric.ediam (Metric.closedBall (centers k i) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Fin.elim0 (hm0 ▸ i)
      rw [this]; exact zero_le
    · have hm_posR : (0 : ℝ) < (my_cover S k : ℝ) := Nat.cast_pos.mpr hm_pos
      have hden_pos : 0 < (k : ℝ) * Real.log 2 :=
        mul_pos (by exact_mod_cast hk1) (Real.log_pos (by norm_num))
      have hlog_le : Real.log (my_cover S k : ℝ) ≤ (d : ℝ) * ((k : ℝ) * Real.log 2) := by
        have h1 : Real.log (my_cover S k : ℝ) ≤ (s + eps) * ((k : ℝ) * Real.log 2) :=
          (div_le_iff₀ hden_pos).mp hk
        have h2 : s + eps ≤ (d : ℝ) := by dsimp [eps]; linarith
        nlinarith
      have hm_le : (my_cover S k : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) * (k : ℝ)) := by
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hm_posR] at hexp
        refine hexp.trans_eq ?_
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hrk_pow : (r k) ^ (d : ℝ) = ENNReal.ofReal ((2 * (1 / (2 : ℝ) ^ k)) ^ (d : ℝ)) := by
        change (ENNReal.ofReal (2 * (1 / (2 : ℝ) ^ k))) ^ (d : ℝ) = _
        exact @ENNReal.ofReal_rpow_of_nonneg (2 * (1 / (2 : ℝ) ^ k)) (d : ℝ)
          (by positivity) d.2
      calc
        (∑ i : Fin (my_cover S k),
            Metric.ediam (Metric.closedBall (centers k i) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ))
          ≤ ∑ _i : Fin (my_cover S k), (r k) ^ (d : ℝ) :=
            Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (ediam_closedBall_le _ _) d.2
        _ = (my_cover S k) • (r k) ^ (d : ℝ) := by simp
        _ = ENNReal.ofReal ((my_cover S k : ℝ) * (2 * (1 / (2 : ℝ) ^ k)) ^ (d : ℝ)) := by
            rw [nsmul_eq_mul, hrk_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.mul_rpow (by norm_num) (by positivity), one_div,
              Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 k,
              ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (d : ℝ)]
            have hpos_dk : (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) * (k : ℝ)) := by positivity
            calc
              (my_cover S k : ℝ) * ((2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) * (k : ℝ)))⁻¹)
                ≤ (2 : ℝ) ^ ((d : ℝ) * (k : ℝ)) *
                    ((2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) * (k : ℝ)))⁻¹) := by gcongr
              _ = (2 : ℝ) ^ (d : ℝ) := by field_simp [hpos_dk.ne']
  have hlim_le : liminf (fun k : ℕ => ∑ i : Fin (my_cover S k),
      Metric.ediam (Metric.closedBall (centers k i) (1 / (2 : ℝ) ^ k)) ^ (d : ℝ)) atTop ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ)) :=
    liminf_le_of_frequently_le' hev_bdd.frequently
  exact ((hmeas_le.trans hlim_le).trans_lt ENNReal.ofReal_lt_top).ne hd_top

lemma dimH_and_tendsto_of_bounds {S : Set ℂ} (hS : S ⊆ my_gasket) (hne : S.Nonempty)
    {s : ℝ} (hs_pos : 0 < s)
    (hlo : ENNReal.ofReal s ≤ dimH S)
    (hup : ∀ eps : ℝ, 0 < eps →
      ∀ᶠ k : ℕ in atTop,
        Real.log (my_cover S k : ℝ) / ((k : ℝ) * Real.log 2) ≤ s + eps) :
    dimH S = ENNReal.ofReal s ∧
      Tendsto (fun k : ℕ => Real.log (my_cover S k : ℝ) / ((k : ℝ) * Real.log 2))
        atTop (𝓝 s) := by
  refine ⟨le_antisymm (dimH_le_of_upper_dyadic hS hs_pos.le hup) hlo, ?_⟩
  rw [Metric.tendsto_nhds]
  intro eps heps
  have he2 : 0 < eps / 2 := half_pos heps
  filter_upwards [le_dyadic_of_le_dimH hS hne hs_pos hlo (eps / 2) he2,
    hup (eps / 2) he2] with k hk_lo hk_up
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Pillar 5: Two-Sided Equivalence `dyadicCoverCount` ↔ `pairSet.ncard` -/

lemma my_cover_overlap_le_pairCount (theta : ℝ) (k : ℕ) :
    my_cover (overlapSet theta) k ≤ (pairSet theta k).ncard := by
  classical
  let P : Finset ((Fin k → Fin 3) × (Fin k → Fin 3)) :=
    Finset.univ.filter (fun p => p ∈ pairSet theta k)
  have hP_coe : (P : Set ((Fin k → Fin 3) × (Fin k → Fin 3))) = pairSet theta k := by
    ext p; simp [P]
  have hncard : (pairSet theta k).ncard = P.card := by
    rw [← hP_coe, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  rw [hncard]
  let e : Fin P.card ≃ {p // p ∈ P} := (Finset.equivFin P).symm
  refine Nat.sInf_le ⟨fun i => prefixCenter k (e i).1.1, ?_⟩
  rintro w ⟨hw1, z, hz2, rfl⟩
  rw [gasket_eq_iUnion_cell k, Set.mem_iUnion] at hw1 hz2
  rcases hw1 with ⟨u, hu⟩
  rcases hz2 with ⟨v, hv⟩
  have hp_mem : (u, v) ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨my_rot theta * z, hu, z, hv, rfl⟩
  exact Set.mem_iUnion.mpr ⟨e.symm ⟨(u, v), hp_mem⟩,
    by simpa using cell_subset_closedBall k u hu⟩

lemma pairCount_le_9801_mul_my_cover (theta : ℝ) (k : ℕ) :
    (pairSet theta k).ncard ≤ 9801 * my_cover (overlapSet theta) k := by
  classical
  let P : Finset ((Fin k → Fin 3) × (Fin k → Fin 3)) :=
    Finset.univ.filter (fun p => p ∈ pairSet theta k)
  have hP_coe : (P : Set ((Fin k → Fin 3) × (Fin k → Fin 3))) = pairSet theta k := by
    ext p; simp [P]
  have hncard : (pairSet theta k).ncard = P.card := by
    rw [← hP_coe, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  rw [hncard]
  obtain ⟨centers, hcov⟩ := my_cover_spec (S := overlapSet theta) Set.inter_subset_left k
  let blueClose (i : Fin (my_cover (overlapSet theta) k)) : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun u => dist (prefixCenter k u) (centers i) < 3 / (2 : ℝ) ^ k)
  let redClose (i : Fin (my_cover (overlapSet theta) k)) : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun v =>
      dist (prefixCenter k v) (my_rot (-theta) * centers i) < 3 / (2 : ℝ) ^ k)
  have hsub : P ⊆ (Finset.univ : Finset (Fin (my_cover (overlapSet theta) k))).biUnion
      (fun i => blueClose i ×ˢ redClose i) := by
    intro p hp
    have hp_ne : (cell k p.1 ∩ (fun z => my_rot theta * z) '' cell k p.2).Nonempty :=
      (Finset.mem_filter.mp hp).2
    rcases hp_ne with ⟨w, hw1, z, hz2, rfl⟩
    have hw_ov : my_rot theta * z ∈ overlapSet theta :=
      ⟨cell_subset_gasket k p.1 hw1, z, cell_subset_gasket k p.2 hz2, rfl⟩
    rcases Set.mem_iUnion.mp (hcov hw_ov) with ⟨i, hi_ball⟩
    have hd_w : dist (my_rot theta * z) (centers i) ≤ 1 / (2 : ℝ) ^ k :=
      Metric.mem_closedBall.mp hi_ball
    have hd_u : dist (my_rot theta * z) (prefixCenter k p.1) ≤ 1 / (2 : ℝ) ^ k :=
      Metric.mem_closedBall.mp (cell_subset_closedBall k p.1 hw1)
    have hd_v : dist z (prefixCenter k p.2) ≤ 1 / (2 : ℝ) ^ k :=
      Metric.mem_closedBall.mp (cell_subset_closedBall k p.2 hz2)
    have h2pos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    have h3eq : (3 : ℝ) / (2 : ℝ) ^ k = 3 * (1 / (2 : ℝ) ^ k) := by ring
    have hblue : p.1 ∈ blueClose i := by
      simp only [blueClose, Finset.mem_filter, Finset.mem_univ, true_and]
      calc
        dist (prefixCenter k p.1) (centers i)
          ≤ dist (prefixCenter k p.1) (my_rot theta * z) + dist (my_rot theta * z) (centers i) :=
            dist_triangle _ _ _
        _ = dist (my_rot theta * z) (prefixCenter k p.1) + dist (my_rot theta * z) (centers i) := by
            rw [dist_comm]
        _ ≤ 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := add_le_add hd_u hd_w
        _ < 3 / (2 : ℝ) ^ k := by rw [h3eq]; linarith
    have hred : p.2 ∈ redClose i := by
      simp only [redClose, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrot_inv : my_rot (-theta) * (my_rot theta * z) = z := by
        unfold my_rot
        rw [← mul_assoc, ← Complex.exp_add]
        have : ((-theta : ℝ) : ℂ) * Complex.I + (theta : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, one_mul]
      have hd_zw : dist z (my_rot (-theta) * centers i) = dist (my_rot theta * z) (centers i) := by
        rw [dist_eq_norm, dist_eq_norm]
        calc
          ‖z - my_rot (-theta) * centers i‖
            = ‖my_rot (-theta) * (my_rot theta * z) - my_rot (-theta) * centers i‖ := by
              rw [hrot_inv]
          _ = ‖my_rot (-theta) * (my_rot theta * z - centers i)‖ := by rw [mul_sub]
          _ = ‖my_rot (-theta)‖ * ‖my_rot theta * z - centers i‖ := norm_mul _ _
          _ = ‖my_rot theta * z - centers i‖ := by rw [norm_my_rot, one_mul]
      calc
        dist (prefixCenter k p.2) (my_rot (-theta) * centers i)
          ≤ dist (prefixCenter k p.2) z + dist z (my_rot (-theta) * centers i) :=
            dist_triangle _ _ _
        _ = dist z (prefixCenter k p.2) + dist (my_rot theta * z) (centers i) := by
            rw [dist_comm, hd_zw]
        _ ≤ 1 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := add_le_add hd_v hd_w
        _ < 3 / (2 : ℝ) ^ k := by rw [h3eq]; linarith
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_product.mpr ⟨hblue, hred⟩⟩
  calc
    P.card ≤ ((Finset.univ : Finset (Fin (my_cover (overlapSet theta) k))).biUnion
        (fun i => blueClose i ×ˢ redClose i)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin (my_cover (overlapSet theta) k), (blueClose i ×ˢ redClose i).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (my_cover (overlapSet theta) k), 9801 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.card_product]
        calc
          (blueClose i).card * (redClose i).card ≤ 99 * 99 :=
            Nat.mul_le_mul (card_prefix_close_le_99 k _) (card_prefix_close_le_99 k _)
          _ = 9801 := by norm_num
    _ = 9801 * my_cover (overlapSet theta) k := by
        simp [Nat.mul_comm]

/-! ### Main Reduction Assembly -/

lemma s0_pos : 0 < 2 * (Real.log 3 / Real.log 2) - 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log 4 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [h4, h9] at hlt
  have hdiv : 1 < Real.log 3 / Real.log 2 := (one_lt_div hlog2).mpr (by linarith)
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_30235.main := by
  change H1 → H2 → H3 →
    ∀ theta ∈ Set.Icc 0 (Real.pi / 3),
      (¬ ∃ a b : ℚ, my_rot theta = (a : ℂ) + (b : ℂ) * my_omega) →
      let overlap := overlapSet theta
      let target := 2 * (dimH my_gasket).toReal - 2
      dimH overlap = ENNReal.ofReal target ∧
        Tendsto (fun k : ℕ => Real.log (my_cover overlap k : ℝ) /
          ((k : ℝ) * Real.log 2)) atTop (𝓝 target)
  intro h1 h2 h3 theta hth hnonres
  have hne0 : theta ≠ 0 := by
    rintro rfl
    exact hnonres resonant_zero
  have hne_pi3 : theta ≠ Real.pi / 3 := by
    rintro rfl
    exact hnonres resonant_pi_div_three
  have hth_oo : theta ∈ Set.Ioo 0 (Real.pi / 3) :=
    ⟨lt_of_le_of_ne hth.1 hne0.symm, lt_of_le_of_ne hth.2 hne_pi3⟩
  have hno_tan_half : ∀ q : ℚ, Real.tan (theta / 2) ≠ (q : ℝ) * Real.sqrt 3 := by
    intro q hq
    exact hnonres ((resonant_iff_tan_half hth_oo).mpr ⟨q, hq⟩)
  let s0 : ℝ := 2 * (Real.log 3 / Real.log 2) - 2
  have hlo : ENNReal.ofReal s0 ≤ dimH (overlapSet theta) := h1 theta hth_oo hno_tan_half
  have hpair_up : ∀ eps : ℝ, 0 < eps →
      ∀ᶠ k : ℕ in atTop,
        ((pairSet theta k).ncard : ℝ) ≤ (2 : ℝ) ^ ((s0 + eps) * (k : ℝ)) := by
    by_cases hdir : ∃ r : ℚ, Real.tan theta = (r : ℝ) * Real.sqrt 3
    · intro eps heps
      exact h3 theta hth_oo hno_tan_half hdir eps heps
    · have hno_dir : ∀ r : ℚ, Real.tan theta ≠ (r : ℝ) * Real.sqrt 3 :=
        fun r hr => hdir ⟨r, hr⟩
      intro eps heps
      exact h2 theta hth_oo hno_dir eps heps
  have hcov_up : ∀ eps : ℝ, 0 < eps →
      ∀ᶠ k : ℕ in atTop,
        Real.log (my_cover (overlapSet theta) k : ℝ) / ((k : ℝ) * Real.log 2) ≤ s0 + eps := by
    intro eps heps
    filter_upwards [hpair_up eps heps, eventually_ge_atTop 1] with k hk hk1
    have h1 : 1 ≤ my_cover (overlapSet theta) k :=
      one_le_my_cover Set.inter_subset_left (overlap_nonempty theta hth) k
    have hm_pos : (0 : ℝ) < (my_cover (overlapSet theta) k : ℝ) := by exact_mod_cast h1
    have hm_le : (my_cover (overlapSet theta) k : ℝ) ≤ (2 : ℝ) ^ ((s0 + eps) * (k : ℝ)) := by
      have hle_nat : (my_cover (overlapSet theta) k : ℝ) ≤ ((pairSet theta k).ncard : ℝ) :=
        Nat.cast_le.mpr (my_cover_overlap_le_pairCount theta k)
      exact hle_nat.trans hk
    have hlog_le := Real.log_le_log hm_pos hm_le
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
    have hden_pos : 0 < (k : ℝ) * Real.log 2 :=
      mul_pos (by exact_mod_cast hk1) (Real.log_pos (by norm_num))
    rw [div_le_iff₀ hden_pos]
    linarith
  have hboth := dimH_and_tendsto_of_bounds Set.inter_subset_left
    (overlap_nonempty theta hth) s0_pos hlo hcov_up
  dsimp only
  rw [target_gasket_eq]
  exact hboth

end OMA.R_arxiv_2609_30235_R1
