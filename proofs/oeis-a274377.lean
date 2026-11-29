import OMAStatements.S_oeis_a274377

namespace Proof_S_oeis_a274377

open PowerSeries Finset.HasAntidiagonal

abbrev PS := PowerSeries ℚ
noncomputable abbrev D := PowerSeries.derivative ℚ

/-- The coefficient in exponential generating function normalization. -/
noncomputable def jet (f : PS) (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n f

@[simp] lemma jet_zero (f : PS) : jet f 0 = constantCoeff f := by
  simp [jet, coeff_zero_eq_constantCoeff]

lemma jet_d (f : PS) (n : ℕ) : jet (D f) n = jet f (n + 1) := by
  simp only [jet, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

@[simp] lemma jet_add (f g : PS) (n : ℕ) : jet (f + g) n = jet f n + jet g n := by
  simp [jet, mul_add]

@[simp] lemma jet_sub (f g : PS) (n : ℕ) : jet (f - g) n = jet f n - jet g n := by
  simp [jet, mul_sub]

@[simp] lemma jet_smul (c : ℚ) (f : PS) (n : ℕ) : jet (c • f) n = c * jet f n := by
  simp [jet, mul_left_comm]

lemma jet_mul (f g : PS) (n : ℕ) :
    jet (f * g) n = ∑ ij ∈ antidiagonal n,
      (n.choose ij.1 : ℚ) * (jet f ij.1 * jet g ij.2) := by
  rw [jet, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have h : i + j = _ := mem_antidiagonal.mp hij
  subst n
  have hfac : ((i + j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
      ((i + j).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := i + j) (k := i) (by omega)
    rw [show i + j - i = j by omega] at h
    exact_mod_cast h
  simp only [jet]
  rw [← hfac]
  ring

/-- Both coefficients are integers and their difference is a multiple of the modulus. -/
def Related (m : ℕ) (a b : ℚ) : Prop :=
  ∃ z w : ℤ, b = z ∧ a = b + (m : ℚ) * w

lemma same_int (m : ℕ) (z : ℤ) : Related m z z :=
  ⟨z, 0, rfl, by simp⟩

lemma same_nat (m z : ℕ) : Related m z z := by
  simpa using same_int m (z : ℤ)

lemma same_zero (m : ℕ) : Related m 0 0 := by simpa using same_int m 0

lemma rel_add {m : ℕ} {a b c d : ℚ}
    (h : Related m a b) (h' : Related m c d) : Related m (a + c) (b + d) := by
  obtain ⟨z, u, hb, ha⟩ := h
  obtain ⟨w, v, hd, hc⟩ := h'
  refine ⟨z + w, u + v, by rw [hb, hd, Int.cast_add], ?_⟩
  rw [ha, hc, Int.cast_add]
  ring

lemma rel_sub {m : ℕ} {a b c d : ℚ}
    (h : Related m a b) (h' : Related m c d) : Related m (a - c) (b - d) := by
  obtain ⟨z, u, hb, ha⟩ := h
  obtain ⟨w, v, hd, hc⟩ := h'
  refine ⟨z - w, u - v, by rw [hb, hd, Int.cast_sub], ?_⟩
  rw [ha, hc, Int.cast_sub]
  ring

lemma rel_mul {m : ℕ} {a b c d : ℚ}
    (h : Related m a b) (h' : Related m c d) : Related m (a * c) (b * d) := by
  obtain ⟨z, u, hb, ha⟩ := h
  obtain ⟨w, v, hd, hc⟩ := h'
  refine ⟨z * w, z * v + u * w + (m : ℤ) * u * v, by rw [hb, hd, Int.cast_mul], ?_⟩
  rw [ha, hc, hb, hd]
  push_cast
  ring

lemma rel_trans {m : ℕ} {a b c : ℚ}
    (h : Related m a b) (h' : Related m b c) : Related m a c := by
  obtain ⟨_, u, _, ha⟩ := h
  obtain ⟨z, v, hc, hb⟩ := h'
  refine ⟨z, u + v, hc, ?_⟩
  rw [ha, hb, Int.cast_add]
  ring

lemma rel_sum {ι : Type*} {m : ℕ} (s : Finset ι) {f g : ι → ℚ}
    (h : ∀ i ∈ s, Related m (f i) (g i)) :
    Related m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using same_zero m
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact rel_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod_at {m n : ℕ} {f g a b : PS}
    (hf : ∀ k ≤ n, Related m (jet f k) (jet g k))
    (ha : ∀ k ≤ n, Related m (jet a k) (jet b k)) :
    Related m (jet (f * a) n) (jet (g * b) n) := by
  rw [jet_mul, jet_mul]
  apply rel_sum
  rintro ⟨i, j⟩ hij
  have h : i + j = _ := mem_antidiagonal.mp hij
  exact rel_mul (same_nat m (n.choose i)) (rel_mul (hf i (by omega)) (ha j (by omega)))

lemma prod_at_zero {m n : ℕ} {f g a b : PS}
    (f0 : constantCoeff f = 0) (g0 : constantCoeff g = 0)
    (hf : ∀ k ≤ n, Related m (jet f k) (jet g k))
    (ha : ∀ k < n, Related m (jet a k) (jet b k)) :
    Related m (jet (f * a) n) (jet (g * b) n) := by
  rw [jet_mul, jet_mul]
  apply rel_sum
  rintro ⟨i, j⟩ hij
  have h : i + j = _ := mem_antidiagonal.mp hij
  by_cases hi : i = 0
  · subst i
    simpa [f0, g0] using same_zero m
  · exact rel_mul (same_nat m (n.choose i)) (rel_mul (hf i (by omega)) (ha j (by omega)))

lemma subst_const {a f : PS} (a0 : constantCoeff a = 0) :
    constantCoeff (f.subst a) = constantCoeff f := by
  have h0 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  have hs := constantCoeff_subst_eq_zero a0 _ h0
  change constantCoeff ((f - C (constantCoeff f)).subst a) = 0 at hs
  rw [subst_sub (HasSubst.of_constantCoeff_zero' a0), subst_C] at hs
  change constantCoeff (f.subst a - C (constantCoeff f)) = 0 at hs
  simpa only [map_sub, constantCoeff_C, sub_eq_zero] using hs

/-- The chain rule preserves congruence under substitution up to the stated degree. -/
lemma subst_at {m : ℕ} (n : ℕ) {f g a b : PS}
    (a0 : constantCoeff a = 0) (b0 : constantCoeff b = 0)
    (hf : ∀ k ≤ n, Related m (jet f k) (jet g k))
    (ha : ∀ k ≤ n, Related m (jet a k) (jet b k)) :
    Related m (jet (f.subst a) n) (jet (g.subst b) n) := by
  induction n using Nat.strong_induction_on generalizing f g a b with
  | h n ih =>
    cases n with
    | zero => simpa [subst_const a0, subst_const b0] using hf 0 le_rfl
    | succ n =>
        rw [← jet_d (f.subst a), ← jet_d (g.subst b),
          derivative_subst (HasSubst.of_constantCoeff_zero' a0),
          derivative_subst (HasSubst.of_constantCoeff_zero' b0)]
        apply prod_at
        · intro k hk
          apply ih k (by omega) a0 b0
          · intro j hj
            rw [jet_d, jet_d]
            exact hf _ (by omega)
          · exact fun j hj => ha j (by omega)
        · intro k hk
          rw [jet_d, jet_d]
          exact ha _ (by omega)

def Congruent (m : ℕ) (f g : PS) : Prop :=
  ∀ n, Related m (jet f n) (jet g n)

lemma con_mul {m : ℕ} {f g a b : PS} (h : Congruent m f g) (h' : Congruent m a b) :
    Congruent m (f * a) (g * b) :=
  fun _ => prod_at (fun k _ => h k) (fun k _ => h' k)

lemma con_sub {m : ℕ} {f g a b : PS} (h : Congruent m f g) (h' : Congruent m a b) :
    Congruent m (f - a) (g - b) := by
  intro n
  simpa using rel_sub (h n) (h' n)

lemma con_add {m : ℕ} {f g a b : PS} (h : Congruent m f g) (h' : Congruent m a b) :
    Congruent m (f + a) (g + b) := by
  intro n
  simpa using rel_add (h n) (h' n)

lemma con_one (m : ℕ) : Congruent m 1 1 := by
  intro n
  cases n with
  | zero => simpa using same_nat m 1
  | succ n => simpa [jet, coeff_one] using same_zero m

lemma con_zero (m : ℕ) : Congruent m 0 0 := by
  intro n
  simpa [jet] using same_zero m

lemma con_shift {m : ℕ} {f g : PS} (h : Congruent m f g) : Congruent m (D f) (D g) := by
  intro n
  rw [jet_d, jet_d]
  exact h _

lemma con_multiple {m : ℕ} {f : PS} (h : Congruent m f f) :
    Congruent m ((m : ℚ) • f) 0 := by
  intro n
  obtain ⟨z, _, hz, _⟩ := h n
  refine ⟨0, z, by simp [jet], ?_⟩
  rw [jet_smul, hz]
  simp [jet]

lemma con_deriv {m : ℕ} {f g : PS}
    (h0 : Related m (constantCoeff f) (constantCoeff g))
    (h : Congruent m (D f) (D g)) : Congruent m f g := by
  intro n
  cases n with
  | zero => simpa using h0
  | succ n => simpa only [jet_d] using h n

lemma con_subst {m : ℕ} {f g a b : PS}
    (a0 : constantCoeff a = 0) (b0 : constantCoeff b = 0)
    (hf : Congruent m f g) (ha : Congruent m a b) :
    Congruent m (f.subst a) (g.subst b) :=
  fun n => subst_at n a0 b0 (fun k _ => hf k) (fun k _ => ha k)

noncomputable abbrev logSeries := OMA.S_oeis_a274377.logOnePlus

noncomputable def energy : PS := (1 + X) * logSeries

/-- The difference between the identity series and the odd part of the exponent. -/
noncomputable def kernel : PS := X - (1 / 2 : ℚ) • (energy - rescale (-1) energy)

noncomputable def expAt (f : PS) : PS := (PowerSeries.exp ℚ).subst f

lemma d_mul (f g : PS) : D (f * g) = D f * g + f * D g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma d_expAt {f : PS} (h : constantCoeff f = 0) :
    D (expAt f) = D f * expAt f := by
  rw [expAt, derivative_subst (HasSubst.of_constantCoeff_zero' h), derivative_exp, mul_comm]

lemma expAt_const {f : PS} (h : constantCoeff f = 0) : constantCoeff (expAt f) = 1 := by
  simp [expAt, subst_const h]

lemma rescale_comp {f g : PS} (g0 : constantCoeff g = 0) (r : ℚ) :
    rescale r (f.subst g) = f.subst (rescale r g) := by
  simpa only [rescale_eq_subst] using
    (subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' g0) (HasSubst.smul_X' r) f)

lemma x_smul_d (r : ℚ) : D (r • (X : PS)) = C r := by
  simp [Algebra.smul_def]

lemma logSeries_const : constantCoeff logSeries = 0 := by
  simp [logSeries, OMA.S_oeis_a274377.logOnePlus]

lemma energy_const : constantCoeff energy = 0 := by
  simp [energy, logSeries_const]

lemma odd_part {A : PS} (A0 : constantCoeff A = 1)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) A = 0) :
    rescale (-1 : ℚ) (A - 1) = -(A - 1) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale, map_neg]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow]
    have hz : coeff n (A - 1) = 0 := by
      obtain ⟨k, hk⟩ := hn
      by_cases k0 : k = 0
      · subst k
        have : n = 0 := by omega
        subst n
        simp [coeff_zero_eq_constantCoeff, A0]
      · have hn' : n = 2 * k := by omega
        have h0 : n ≠ 0 := by omega
        simp only [map_sub, coeff_one, if_neg h0, sub_zero]
        rw [hn']
        exact h k (by omega)
    simp [hz]
  · simp [hn.neg_one_pow]

/-- Differentiate the functional equation and cancel the common exponential factor. -/
lemma normal_form {A : PS} (h : OMA.S_oeis_a274377.IsEGF A) :
    kernel.subst (A - 1) = A - 1 - X := by
  obtain ⟨A0, heven, hfun⟩ := h
  let Y := A - 1
  have Y0 : constantCoeff Y = 0 := by simp [Y, A0]
  have hY := HasSubst.of_constantCoeff_zero' Y0
  let T := energy.subst Y
  have T0 : constantCoeff T = 0 := by simp [T, subst_const Y0, energy_const]
  have Tneg0 : constantCoeff (rescale (-1 : ℚ) T) = 0 := by
    simpa [← coeff_zero_eq_constantCoeff, coeff_rescale] using T0
  have X20 : constantCoeff ((2 : ℚ) • (X : PS)) = 0 := by simp
  have hEnergy : T = A * logSeries.subst Y := by
    change energy.subst Y = _
    rw [energy, subst_mul hY, subst_add hY, subst_X hY]
    have hOne : (1 : PS).subst Y = 1 := by rw [← coe_substAlgHom hY, map_one]
    rw [hOne, show 1 + Y = A by dsimp [Y]; abel]
  have hself : OMA.S_oeis_a274377.selfPow A = expAt T := by
    change expAt (A * logSeries.subst Y) = expAt T
    rw [hEnergy]
  rw [hself] at hfun
  change expAt T = _ * rescale (-1 : ℚ) ((PowerSeries.exp ℚ).subst T) at hfun
  rw [rescale_comp T0, rescale_eq_subst (2 : ℚ)] at hfun
  change expAt T = expAt ((2 : ℚ) • X) * expAt (rescale (-1) T) at hfun
  have hd := congrArg (fun f : PS => D f) hfun
  change D (expAt T) = D (expAt ((2 : ℚ) • X) * expAt (rescale (-1) T)) at hd
  rw [d_expAt T0, d_mul, d_expAt X20, d_expAt Tneg0, x_smul_d] at hd
  have hd' : D T * expAt T = (C (2 : ℚ) + D (rescale (-1) T)) * expAt T := by
    calc
      D T * expAt T = _ := hd
      _ = (C (2 : ℚ) + D (rescale (-1) T)) *
          (expAt ((2 : ℚ) • X) * expAt (rescale (-1) T)) := by ring
      _ = _ := by rw [← hfun]
  have hne : expAt T ≠ 0 := by
    intro hz
    have hc := expAt_const T0
    rw [hz, map_zero] at hc
    exact zero_ne_one hc
  have hd'' := mul_right_cancel₀ hne hd'
  have hdiff : T - rescale (-1) T = (2 : ℚ) • X := by
    apply PowerSeries.derivative.ext
    · rw [map_sub, x_smul_d, hd'']
      ring
    · simp [T0, Tneg0, X20]
  have hneg : rescale (-1 : ℚ) T = (rescale (-1 : ℚ) energy).subst Y := by
    change rescale (-1 : ℚ) (energy.subst Y) = _
    rw [rescale_comp Y0, odd_part A0 heven]
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' (-1 : ℚ)) hY]
    have harg : ((-1 : ℚ) • (X : PS)).subst Y = -Y := by
      rw [subst_smul hY, subst_X hY, neg_one_smul]
    rw [harg]
  have hk : kernel.subst Y = Y - X := by
    rw [kernel, subst_sub hY, subst_X hY, subst_smul hY, subst_sub hY, ← hneg]
    change Y - (1 / 2 : ℚ) • (T - rescale (-1) T) = Y - X
    rw [hdiff, smul_smul]
    norm_num
  exact hk

lemma coeff_energy_succ (n : ℕ) :
    coeff (n + 1) energy = coeff (n + 1) logSeries + coeff n logSeries := by
  rw [energy, add_mul, one_mul, map_add, ← pow_one (X : PS), coeff_X_pow_mul _ 1 n]

lemma kernel_derivative_const : constantCoeff (D kernel) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
  norm_num [kernel, coeff_smul, coeff_X, coeff_rescale, coeff_energy_succ,
    OMA.S_oeis_a274377.logOnePlus]

lemma kernel_derivative_jet (n : ℕ) :
    jet (D kernel) n = if n ≠ 0 ∧ Even n then ((n - 1).factorial : ℚ) else 0 := by
  by_cases n0 : n = 0
  · subst n
    simp [kernel_derivative_const]
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast n0
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hnot : n + 1 ≠ 1 := by omega
  rw [jet, coeff_derivative]
  simp only [kernel, map_sub, coeff_smul, smul_eq_mul, coeff_X, if_neg hnot, coeff_rescale,
    coeff_energy_succ, OMA.S_oeis_a274377.logOnePlus, coeff_mk, if_neg n0,
    if_neg (show n + 1 ≠ 0 by omega), Nat.cast_add, Nat.cast_one]
  rcases Nat.even_or_odd n with he | ho
  · have hs := he.neg_one_pow (α := ℚ)
    rw [if_pos ⟨n0, he⟩]
    simp only [pow_succ, hs, one_mul]
    have hfac : n.factorial = n * (n - 1).factorial := by
      nth_rewrite 1 [show n = (n - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      congr 1
      omega
    rw [hfac, Nat.cast_mul]
    field_simp
    ring
  · have hs := ho.neg_one_pow (α := ℚ)
    rw [if_neg (fun h => (Nat.not_even_iff_odd.mpr ho) h.2)]
    simp [pow_succ, hs]

noncomputable def mon (r : ℚ) (k : ℕ) : PS := r • (X : PS) ^ k

lemma jet_mon (r : ℚ) (k n : ℕ) :
    jet (mon r k) n = if n = k then r * (n.factorial : ℚ) else 0 := by
  rw [mon, jet_smul]
  simp only [jet, coeff_X_pow]
  split_ifs <;> ring

lemma d_mon (r : ℚ) (k : ℕ) :
    D (mon r k) = mon (r * k) (k - 1) := by
  rw [mon, mon, Derivation.map_smul, derivative_pow, derivative_X, mul_one]
  simp only [Algebra.smul_def, map_mul, map_natCast]
  ring

noncomputable def p₂ : PS := mon (1 / 2) 2

noncomputable def p₅ : PS := p₂ + mon (1 / 4) 4

lemma p₂_const : constantCoeff p₂ = 0 := by simp [p₂, mon]

lemma p₅_const : constantCoeff p₅ = 0 := by simp [p₅, p₂, mon]

lemma mod_factorial (m n : ℕ) (hm : m ∣ (5 : ℕ).factorial) (hn : 6 ≤ n) :
    Related m (((n - 1).factorial : ℕ) : ℚ) 0 := by
  obtain ⟨t, ht⟩ := hm.trans (Nat.factorial_dvd_factorial (show 5 ≤ n - 1 by omega))
  refine ⟨0, t, rfl, ?_⟩
  simp only [zero_add]
  exact_mod_cast ht

lemma kernel_mod₂ : Congruent 2 (D kernel) p₂ := by
  intro n
  rw [kernel_derivative_jet, p₂, jet_mon]
  by_cases h : n ≤ 5
  · interval_cases n <;> norm_num [Nat.even_iff, Nat.factorial]
    all_goals first | exact same_zero 2 | exact same_nat 2 1 | exact ⟨0, 3, by norm_num, by norm_num⟩
  · rw [if_neg (show n ≠ 2 by omega)]
    split_ifs
    · exact mod_factorial 2 n (by decide) (by omega)
    · exact same_zero 2

lemma kernel_mod₅ : Congruent 5 (D kernel) p₅ := by
  intro n
  rw [kernel_derivative_jet, p₅, jet_add, p₂, jet_mon, jet_mon]
  by_cases h : n ≤ 5
  · interval_cases n <;> norm_num [Nat.even_iff, Nat.factorial]
    all_goals first | exact same_zero 5 | exact same_nat 5 1 | exact same_nat 5 6
  · rw [if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 4 by omega), add_zero]
    split_ifs
    · exact mod_factorial 5 n (by decide) (by omega)
    · exact same_zero 5

lemma con_p₂ (m : ℕ) : Congruent m p₂ p₂ := by
  intro n
  rw [p₂, jet_mon]
  by_cases h : n = 2
  · subst n
    norm_num [Nat.factorial]
    exact same_nat m 1
  · simpa [h] using same_zero m

lemma con_p₅ (m : ℕ) : Congruent m p₅ p₅ := by
  apply con_add (con_p₂ m)
  intro n
  rw [jet_mon]
  by_cases h : n = 4
  · subst n
    norm_num [Nat.factorial]
    exact same_nat m 6
  · simpa [h] using same_zero m

lemma con_of_sub {m : ℕ} {f g : PS} (h : Congruent m (f - g) 0) (hg : Congruent m g g) :
    Congruent m f g := by
  simpa using con_add h hg

lemma rel_symm {m : ℕ} {a b : ℚ} (h : Related m a b) : Related m b a := by
  obtain ⟨z, w, hz, hw⟩ := h
  refine ⟨z + (m : ℤ) * w, -w, ?_, ?_⟩
  · push_cast
    rw [hw, hz]
  · push_cast
    rw [hw]
    ring

noncomputable def model₂ : PS := X + mon (1 / 6) 3

lemma model₂_const : constantCoeff model₂ = 0 := by simp [model₂, mon]

lemma model₂_jet (n : ℕ) :
    jet model₂ n = (if n = 1 then 1 else 0) + (if n = 3 then 1 else 0) := by
  rw [model₂, jet_add, jet_mon]
  simp only [jet, coeff_X]
  split_ifs <;> subst_vars <;> norm_num [Nat.factorial] at *

lemma con_model₂ (m : ℕ) : Congruent m model₂ model₂ := by
  intro n
  rw [model₂_jet]
  by_cases h1 : n = 1
  · have h3 : n ≠ 3 := by omega
    simpa [h1, h3] using same_nat m 1
  · by_cases h3 : n = 3
    · simpa [h1, h3] using same_nat m 1
    · simpa [h1, h3] using same_zero m

/-- The cubic solves the differentiated recurrence modulo two. -/
lemma model₂_rec : Congruent 2 (1 + (p₂.subst model₂) * D model₂) (D model₂) := by
  have hs := HasSubst.of_constantCoeff_zero' model₂_const
  have hpoly : D model₂ - (1 + (p₂.subst model₂) * D model₂) =
      mon (-5 / 12) 4 + mon (-7 / 72) 6 + mon (-1 / 144) 8 := by
    rw [show D model₂ = 1 + mon (1 / 2) 2 by
      unfold model₂
      rw [map_add, derivative_X, d_mon]
      norm_num]
    rw [p₂, mon, subst_smul hs, subst_pow hs, subst_X hs]
    unfold model₂ mon
    algebra with ℚ
  have hmod : Congruent 2 (D model₂ - (1 + (p₂.subst model₂) * D model₂)) 0 := by
    intro n
    rw [hpoly, jet_add, jet_add, jet_mon, jet_mon, jet_mon]
    by_cases hn : n = 4 ∨ n = 6 ∨ n = 8
    · rcases hn with rfl | rfl | rfl
      · exact ⟨0, -5, by simp [jet], by norm_num [jet, Nat.factorial]⟩
      · exact ⟨0, -35, by simp [jet], by norm_num [jet, Nat.factorial]⟩
      · exact ⟨0, -140, by simp [jet], by norm_num [jet, Nat.factorial]⟩
    · have h4 : n ≠ 4 := by tauto
      have h6 : n ≠ 6 := by tauto
      have h8 : n ≠ 8 := by tauto
      simpa [h4, h6, h8, jet] using same_zero 2
  have hr := con_add (con_one 2)
    (con_mul (con_subst model₂_const model₂_const (con_p₂ 2) (con_model₂ 2))
      (con_shift (con_model₂ 2)))
  exact fun n => rel_symm (con_of_sub hmod hr n)

noncomputable def expNeg : PS := rescale (-1 : ℚ) (PowerSeries.exp ℚ)

noncomputable def model₅ : PS := (1 / 2 : ℚ) • (PowerSeries.exp ℚ - expNeg)

noncomputable def coshSeries : PS := (1 / 2 : ℚ) • (PowerSeries.exp ℚ + expNeg)

lemma jet_exp (n : ℕ) : jet (PowerSeries.exp ℚ) n = 1 := by
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  simp [jet, coeff_exp, hn]

lemma jet_expNeg (n : ℕ) : jet expNeg n = (-1 : ℚ) ^ n := by
  rw [show expNeg = rescale (-1 : ℚ) (PowerSeries.exp ℚ) from rfl]
  change (n.factorial : ℚ) * coeff n (rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = _
  rw [coeff_rescale, mul_left_comm]
  change (-1 : ℚ) ^ n * jet (PowerSeries.exp ℚ) n = _
  rw [jet_exp, mul_one]

lemma model₅_jet (n : ℕ) : jet model₅ n = if Even n then 0 else 1 := by
  rw [model₅, jet_smul, jet_sub, jet_exp, jet_expNeg, neg_one_pow_eq_ite]
  split_ifs <;> norm_num

lemma model₅_const : constantCoeff model₅ = 0 := by
  simpa using model₅_jet 0

lemma cosh_const : constantCoeff coshSeries = 1 := by
  rw [← jet_zero, coshSeries, jet_smul, jet_add, jet_exp, jet_expNeg]
  norm_num

lemma con_model₅ (m : ℕ) : Congruent m model₅ model₅ := by
  intro n
  rw [model₅_jet]
  split_ifs
  · exact same_zero m
  · exact same_nat m 1

lemma d_expNeg : D expNeg = - expNeg := by
  rw [expNeg, rescale_eq_subst]
  change D (expAt ((-1 : ℚ) • X)) = -expAt ((-1 : ℚ) • X)
  rw [d_expAt (by simp), x_smul_d]
  simp

lemma d_model₅ : D model₅ = coshSeries := by
  rw [model₅, coshSeries, Derivation.map_smul, map_sub, derivative_exp, d_expNeg, sub_neg_eq_add]

lemma cosh_sq : coshSeries ^ 2 = 1 + model₅ ^ 2 := by
  have h : coshSeries ^ 2 - model₅ ^ 2 = PowerSeries.exp ℚ * expNeg := by
    unfold coshSeries model₅
    algebra with ℚ
  rw [show PowerSeries.exp ℚ * expNeg = 1 from exp_mul_exp_neg_eq_one (A := ℚ)] at h
  linear_combination h

noncomputable def halfSq : PS := (1 / 2 : ℚ) • model₅ ^ 2

/-- The differentiated equation for the hyperbolic sine reduces to the fifth
power of the hyperbolic cosine, whose positive-degree jets are multiples of five. -/
lemma model₅_rec : Congruent 5 (1 + (p₅.subst model₅) * D model₅) (D model₅) := by
  have hs := HasSubst.of_constantCoeff_zero' model₅_const
  have hD : Congruent 5 coshSeries coshSeries := d_model₅ ▸ con_shift (con_model₅ 5)
  have hC2 : Congruent 5 (coshSeries ^ 2) (coshSeries ^ 2) := by
    simpa [pow_two] using con_mul hD hD
  have hC4 : Congruent 5 (coshSeries ^ 4) (coshSeries ^ 4) := by
    simpa [← pow_add] using con_mul hC2 hC2
  have hh : p₅.subst model₅ = halfSq + halfSq ^ 2 := by
    rw [p₅, p₂, subst_add hs]
    simp only [mon, subst_smul hs, subst_pow hs, subst_X hs, halfSq]
    algebra with ℚ
  have hhcon : Congruent 5 (p₅.subst model₅) (p₅.subst model₅) :=
    con_subst model₅_const model₅_const (con_p₅ 5) (con_model₅ 5)
  have hfactor : Congruent 5 (1 - p₅.subst model₅) (coshSeries ^ 4) := by
    apply con_of_sub _ hC4
    have h : 1 - p₅.subst model₅ - coshSeries ^ 4 = -(5 : ℚ) • (p₅.subst model₅) := by
      rw [hh, show coshSeries ^ 4 = (coshSeries ^ 2) ^ 2 by ring, cosh_sq]
      unfold halfSq
      algebra with ℚ
    rw [h, neg_smul, ← zero_sub ((5 : ℚ) • p₅.subst model₅)]
    simpa only [Nat.cast_ofNat, sub_zero] using con_sub (con_zero 5) (con_multiple hhcon)
  have hpow : Congruent 5 (coshSeries ^ 5) 1 := by
    apply con_deriv
    · simp only [map_pow, cosh_const, one_pow, map_one]
      exact same_nat 5 1
    · rw [derivative_one]
      have h : D (coshSeries ^ 5) = (5 : ℚ) • (coshSeries ^ 4 * D coshSeries) := by
        rw [derivative_pow]
        norm_num
        algebra with ℚ
      rw [h]
      simpa only [Nat.cast_ofNat] using con_multiple (con_mul hC4 (con_shift hD))
  have hprod : Congruent 5 ((1 - p₅.subst model₅) * coshSeries) 1 := by
    intro n
    refine rel_trans (con_mul hfactor hD n) ?_
    simpa [← pow_succ] using hpow n
  have hsum := con_add hprod (con_mul hhcon hD)
  rw [show (1 - p₅.subst model₅) * coshSeries + (p₅.subst model₅) * coshSeries =
      coshSeries by ring] at hsum
  rw [d_model₅]
  exact fun n => rel_symm (hsum n)

/-- The zero constant coefficient of the substituted kernel makes the recurrence
for each jet depend only on jets of strictly lower degree. -/
lemma transfer {m : ℕ} {Y B P : PS}
    (Y0 : constantCoeff Y = 0) (B0 : constantCoeff B = 0)
    (P0 : constantCoeff P = 0) (hY : kernel.subst Y = Y - X)
    (hP : Congruent m (D kernel) P)
    (hB : Congruent m (1 + (P.subst B) * D B) (D B)) :
    Congruent m Y B := by
  have hrec : D Y = 1 + ((D kernel).subst Y) * D Y := by
    have h := congrArg (fun f : PS => D f) hY
    change D (kernel.subst Y) = D (Y - X) at h
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' Y0), map_sub, derivative_X] at h
    linear_combination -h
  have h0 : constantCoeff ((D kernel).subst Y) = 0 := by
    rw [subst_const Y0, kernel_derivative_const]
  have h0' : constantCoeff (P.subst B) = 0 := by rw [subst_const B0, P0]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [Y0, B0] using same_zero m
    | succ n =>
      rw [← jet_d Y, ← jet_d B, hrec, jet_add]
      apply rel_trans _ (hB n)
      rw [jet_add]
      apply rel_add (con_one m n)
      apply prod_at_zero h0 h0'
      · intro k hk
        exact subst_at k Y0 B0 (fun j _ => hP j) (fun j hj => ih j (by omega))
      · intro k hk
        rw [jet_d, jet_d]
        exact ih _ (by omega)

lemma target_coeff {A : PS} (h : OMA.S_oeis_a274377.IsEGF A)
    (n : ℕ) (hn : 1 < n) : ∃ z : ℤ, jet A (2 * n + 1) = z ∧ z % 10 = 6 := by
  let Y := A - 1
  have Y0 : constantCoeff Y = 0 := by simp [Y, h.1]
  have hY := normal_form h
  have h2 := transfer Y0 model₂_const p₂_const hY kernel_mod₂ model₂_rec (2 * n + 1)
  have h5 := transfer Y0 model₅_const p₅_const hY kernel_mod₅ model₅_rec (2 * n + 1)
  rw [model₂_jet, if_neg (show 2 * n + 1 ≠ 1 by omega),
    if_neg (show 2 * n + 1 ≠ 3 by omega), add_zero] at h2
  rw [model₅_jet, if_neg (Nat.not_even_two_mul_add_one n)] at h5
  obtain ⟨_, u, _, hu⟩ := h2
  obtain ⟨_, v, _, hv⟩ := h5
  have hu' : jet Y (2 * n + 1) = ((2 * u : ℤ) : ℚ) := by simpa using hu
  have hv' : jet Y (2 * n + 1) = ((1 + 5 * v : ℤ) : ℚ) := by simpa using hv
  have heq : 2 * u = 1 + 5 * v := by exact_mod_cast hu'.symm.trans hv'
  have hvodd : v % 2 = 1 := by omega
  have hres : (2 * u) % 10 = 6 := by omega
  have hj : jet Y (2 * n + 1) = jet A (2 * n + 1) := by
    have hone : jet (1 : PS) (2 * n + 1) = 0 := by
      simp [jet, coeff_one]
    change jet (A - 1) (2 * n + 1) = _
    rw [jet_sub, hone, sub_zero]
  exact ⟨2 * u, hj.symm.trans hu', hres⟩

end Proof_S_oeis_a274377

theorem OMA.solution : type_of% @OMA.S_oeis_a274377.main := by
  intro A h n hn
  exact Proof_S_oeis_a274377.target_coeff h n hn
