import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Data.Nat.Periodic

/-! Reduce rational additive twists to ordinary Dirichlet twists. A residue
class modulo q, after division by its gcd with q, becomes a unit class modulo
a smaller modulus. Character orthogonality isolates that class. The finite
Hecke relation accounts for the change of coefficient index, while dilation
of a Dirichlet series contributes an entire multiplier bounded on the strip. -/
-- Credit: @samuelkahessay

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-- Absolute convergence of the untwisted series in the half-plane of comparison. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ s : ℂ, 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Completed ordinary Dirichlet-character twists, including imprimitive characters. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
        LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) * χ n) s

/-- The finite divisor relation for Hecke coefficients. The constants depend
on E and g alone and work simultaneously for every index and every twist. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∀ g : ℕ, 0 < g →
    ∃ c : ℕ → ℤ, ∀ n : ℕ, E.LFunction (g * n) =
      ∑ d ∈ g.divisors, if d ∣ n then c d * E.LFunction (n / d) else 0

/-- Inserting zeros off the multiples of g multiplies the series by g^(-s). -/
lemma hasSum_dilation (f : ℕ → ℂ) {g : ℕ} (hg : 0 < g) {s z : ℂ}
    (hf : LSeriesHasSum f s z) :
    LSeriesHasSum (fun n => if g ∣ n then f (n / g) else 0) s ((g : ℂ) ^ (-s) * z) := by
  let v (n : ℕ) := LSeries.term (fun k => if g ∣ k then f (k / g) else 0) s n
  have outside (n : ℕ) (h : n ∉ Set.range (fun m : ℕ => g * m)) : v n = 0 := by
    have hn : ¬g ∣ n := fun ⟨m, hm⟩ => h ⟨m, hm.symm⟩
    simp [v, LSeries.term, hn]
  change HasSum v _
  apply ((mul_right_injective₀ hg.ne').hasSum_iff outside).mp
  apply (hf.mul_left ((g : ℂ) ^ (-s))).congr_fun
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [v]
  · simp [v, LSeries.term, hg.ne', hn,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg, div_eq_mul_inv]
    ring

lemma summable_twist {a : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable a s)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeriesSummable (fun n => a n * χ n) s := by
  apply Summable.of_norm_bounded ha.norm
  intro n
  simp only [LSeries.norm_term_eq, norm_mul]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Sequences admitting completed continuations form a vector space stable
under dilation. The completion factor P is common to all the sequences. -/
lemma continuation_space (P : ℂ → ℂ) :
    ∃ V : Submodule ℂ (ℕ → ℂ),
      (∀ f, f ∈ V ↔ (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable f s) ∧
        ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
          (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
          ∀ s : ℂ, 3 / 2 < s.re → L s = P s * LSeries f s) ∧
      ∀ g : ℕ, 0 < g → ∀ f ∈ V, (fun n => if g ∣ n then f (n/g) else 0) ∈ V := by
  let good (f : ℕ → ℂ) := (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable f s) ∧
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3 / 2 < s.re → L s = P s * LSeries f s
  let V : Submodule ℂ (ℕ → ℂ) := {
    carrier := {f | good f}
    zero_mem' := ⟨fun _ _ => LSeriesSummable_zero, 0, differentiable_const _,
      ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp⟩
    add_mem' := by
      rintro f h ⟨hf,F,hF,⟨M,hM⟩,eF⟩ ⟨hh,G,hG,⟨N,hN⟩,eG⟩
      refine ⟨fun s hs => (hf s hs).add (hh s hs), F + G, hF.add hG, ⟨M+N,
        fun s hs => (norm_add_le _ _).trans (add_le_add (hM s hs) (hN s hs))⟩, ?_⟩
      intro s hs
      simp only [Pi.add_apply, eF s hs, eG s hs, LSeries_add (hf s hs) (hh s hs), mul_add]
    smul_mem' := by
      rintro c f ⟨hf,F,hF,⟨M,hM⟩,eF⟩
      refine ⟨fun s hs => (hf s hs).smul c, fun s => c * F s, hF.const_mul c, ⟨‖c‖ * M, ?_⟩, ?_⟩
      · intro s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg _)
      · intro s hs
        change c * F s = _
        rw [eF s hs, LSeries_smul]
        ring }
  refine ⟨V, fun _ => Iff.rfl, ?_⟩
  rintro g hg f ⟨hf,F,hF,⟨M,hM⟩,eF⟩
  have hsum (s : ℂ) (hs : 3 / 2 < s.re) :=
    hasSum_dilation f hg (hf s hs).LSeriesHasSum
  have nz : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  refine ⟨fun s hs => (hsum s hs).LSeriesSummable, fun s => (g : ℂ)^(-s) * F s,
    (differentiable_id.neg.const_cpow (.inl nz)).mul hF, ⟨M, ?_⟩, ?_⟩
  · intro s hs
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hg]
    have hb : (g : ℝ) ^ (-s).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hg) (neg_nonpos.mpr hs.1)
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hM s hs)
  · intro s hs
    change (g : ℂ)^(-s) * F s = _
    rw [eF s hs, (hsum s hs).LSeries_eq]
    ring

/-- Twisting a dilated sequence introduces the scalar χ(d). This turns the
untwisted Hecke relation into the same finite reduction for every character. -/
lemma shifted_twist_mem (hecke : H3) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (V : Submodule ℂ (ℕ → ℂ))
    (dilate : ∀ d : ℕ, 0 < d → ∀ f ∈ V, (fun n => if d ∣ n then f (n/d) else 0) ∈ V)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (base : (fun n : ℕ => (E.LFunction n : ℂ) * χ n) ∈ V) {g : ℕ} (hg : 0 < g) :
    (fun n : ℕ => (E.LFunction (g*n) : ℂ) * χ n) ∈ V := by
  obtain ⟨c,hc⟩ := hecke E g hg
  let D (d : ℕ) (n : ℕ) : ℂ := if d ∣ n then (E.LFunction (n/d) : ℂ) * χ (n/d : ℕ) else 0
  have heq : (fun n : ℕ => (E.LFunction (g*n) : ℂ) * χ n) =
      ∑ d ∈ g.divisors, ((c d : ℂ) * χ d) • D d := by
    funext n
    rw [hc n, Int.cast_sum, Finset.sum_mul, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : d ∣ n
    · have hχ : χ (n : ZMod q) = χ (d : ZMod q) * χ (↑(n/d : ℕ) : ZMod q) := by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' h]
      simp only [if_pos h, Int.cast_mul, Pi.smul_apply, smul_eq_mul, D, hχ]
      ring
    · simp [D, h]
  rw [heq]
  exact V.sum_mem fun d hd => V.smul_mem _ (dilate d (Nat.pos_of_mem_divisors hd) _ base)

/-- Fourier inversion for a single unit class, applied to an arbitrary
coefficient sequence. The orthogonality formula also vanishes at nonunits. -/
lemma unit_class_mem (V : Submodule ℂ (ℕ → ℂ)) (a : ℕ → ℂ) {q : ℕ} [NeZero q]
    (u : ZMod q) (hu : IsUnit u)
    (tw : ∀ χ : DirichletCharacter ℂ q, (fun n : ℕ => a n * χ n) ∈ V) :
    (fun n : ℕ => if u = (n : ZMod q) then a n else 0) ∈ V := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h (n : ℕ) : (∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ (n : ZMod q)) =
      if u = (n : ZMod q) then (q.totient : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu _
  have heq : (fun n : ℕ => if u = (n : ZMod q) then a n else 0) =
      ∑ χ : DirichletCharacter ℂ q, ((q.totient : ℂ)⁻¹ * χ u⁻¹) •
        (fun n : ℕ => a n * χ n) := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ((q.totient : ℂ)⁻¹ * a n) * (∑ χ : DirichletCharacter ℂ q, χ u⁻¹ * χ n) := by
        rw [h]
        split_ifs <;> simp [hφ, mul_comm]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [heq]
  exact V.sum_mem fun χ _ => V.smul_mem _ (tw χ)

/-- Divide a general residue class by the gcd of its representative and
modulus. In the smaller modulus its representative is a unit. -/
lemma residue_class_mem (V : Submodule ℂ (ℕ → ℂ)) (a : ℕ → ℂ)
    (dilate : ∀ d : ℕ, 0 < d → ∀ f ∈ V, (fun n => if d ∣ n then f (n/d) else 0) ∈ V)
    (tw : ∀ (g : ℕ), 0 < g → ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k),
      (fun n : ℕ => a (g*n) * χ n) ∈ V) {q : ℕ} (hq : 0 < q) (t : ℕ) :
    (fun n : ℕ => if t ≡ n [MOD q] then a n else 0) ∈ V := by
  let g := t.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right t hq
  have ht : g ∣ t := Nat.gcd_dvd_left t q
  have hd : g ∣ q := Nat.gcd_dvd_right t q
  let k := q / g
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hq hd) hg
  let : NeZero k := ⟨hk.ne'⟩
  let u : ZMod k := (t/g : ℕ)
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_div_gcd hg)
  have smaller := unit_class_mem V (fun n => a (g*n)) u hu (tw g hg k)
  convert dilate g hg _ smaller using 1
  funext n
  by_cases hn : g ∣ n
  · rw [if_pos hn]
    have equivalent : (t ≡ n [MOD q]) ↔ u = (↑(n/g : ℕ) : ZMod k) := by
      rw [ZMod.natCast_eq_natCast_iff]
      change _ ↔ t/g ≡ n/g [MOD q/g]
      simpa only [Nat.mul_div_cancel' ht, Nat.mul_div_cancel' hn, Nat.mul_div_cancel' hd] using
        (Nat.ModEq.mul_left_cancel_iff' (a := t/g) (b := n/g) (m := q/g) hg.ne')
    simp only [← equivalent, Nat.mul_div_cancel' hn]
  · have h : ¬t ≡ n [MOD q] := fun eq => hn ((eq.dvd_iff hd).mp ht)
    simp [h, hn]

/-- A periodic multiplier is the sum of its values times the individual
residue-class indicators. This step works for any complex periodic weight. -/
lemma periodic_mem (V : Submodule ℂ (ℕ → ℂ)) (a w : ℕ → ℂ) {q : ℕ}
    (hq : 0 < q) (hw : Function.Periodic w q)
    (classes : ∀ t : ℕ, (fun n : ℕ => if t ≡ n [MOD q] then a n else 0) ∈ V) :
    (fun n => a n * w n) ∈ V := by
  classical
  let B (t n : ℕ) : ℂ := if t ≡ n [MOD q] then a n else 0
  have heq : (fun n => a n * w n) = ∑ t ∈ Finset.range q, w t • B t := by
    funext n
    rw [Finset.sum_apply, Finset.sum_eq_single (n%q)]
    · simp [B, Nat.ModEq, hw.map_mod_nat, mul_comm]
    · intro t ht hne
      have h : ¬t ≡ n [MOD q] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)] using hne
      simp [B, h]
    · simp [Nat.mod_lt n hq]
  rw [heq]
  exact V.sum_mem fun t _ => V.smul_mem _ (classes t)

lemma periodic_phase (r : ℚ) : Function.Periodic
    (fun n : ℕ => Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) r.den := by
  intro n
  have den : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have prod : (r.den : ℂ) * ((r : ℝ) : ℂ) = r.num := by
    rw [Complex.ofReal_ratCast, Rat.cast_def]
    field_simp
  have split : 2 * Real.pi * Complex.I * ((n+r.den : ℕ) : ℂ) * ((r : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ) + (r.num : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Nat.cast_add, ← prod]
    ring
  simp only [split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro conv twists hecke E hE r _ _
  let a (n : ℕ) : ℂ := E.LFunction n
  let P (s : ℂ) := ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s
  obtain ⟨V,mem,dilate⟩ := continuation_space P
  have shifted (g : ℕ) (hg : 0 < g) (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k) :
      (fun n : ℕ => a (g*n) * χ n) ∈ V := by
    apply shifted_twist_mem hecke E V dilate χ _ hg
    exact (mem _).mpr ⟨fun s hs => summable_twist (conv E s hs) χ, twists E k χ⟩
  have classes := residue_class_mem V a dilate shifted r.den_pos
  have result := periodic_mem V a _ r.den_pos (periodic_phase r) classes
  exact ((mem _).mp result).2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1
