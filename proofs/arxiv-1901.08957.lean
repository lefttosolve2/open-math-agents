import OMAStatements.S_arxiv_1901_08957

/-!
For r₀ = 1 and 0 < α < log 2, the potential is negative at every distance.
By shrinking a cubic lattice, arbitrarily many sites lie within distance one,
where their contributions are uniformly bounded above by a negative constant.
The energy is therefore unbounded below in the periodic class.
-/

open scoped BigOperators
open Finset Set
open OMA.S_arxiv_1901_08957

namespace MorseProof

private noncomputable def cubicBasis (t : ℝ) (ht : 0 < t) : LatticeBasis :=
  LinearEquiv.smulOfNeZero ℝ Point t ht.ne'

private theorem cubicBasis_apply (t : ℝ) (ht : 0 < t) (x : Point) :
    cubicBasis t ht x = t • x := rfl

private theorem coord_le_norm (x : Point) (i : Fin 3) : |x i| ≤ euclideanNorm x := by
  unfold euclideanNorm
  apply (Real.le_sqrt (abs_nonneg _)
    (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)).2
  rw [sq_abs]
  fin_cases i
  · change x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · change x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  · change x 2 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private theorem exp_decay_int {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-t * |(n : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ht)
  constructor <;> simpa [abs_of_nonneg, mul_comm] using h

private theorem cubic_summable {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Summable (fun n : Index =>
      Real.exp (-(α * euclideanNorm (cubicBasis t ht (integerPoint n))))) := by
  let b (n : ℤ) := Real.exp (-(α * t / 3) * |(n : ℝ)|)
  have hb : Summable b := exp_decay_int (by positivity : 0 < α * t / 3)
  have hbb : Summable (fun n : ℤ × ℤ => b n.1 * b n.2) :=
    summable_mul_of_summable_norm hb.norm hb.norm
  have hbbb : Summable (fun n : Index => b n.1 * (b n.2.1 * b n.2.2)) :=
    summable_mul_of_summable_norm hb.norm hbb.norm
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_ hbbb
  intro n
  let x := cubicBasis t ht (integerPoint n)
  have hcoords (i : Fin 3) : |x i| = t * |integerPoint n i| := by
    simp [x, cubicBasis_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  have hl (i : Fin 3) := coord_le_norm x i
  simp_rw [hcoords] at hl
  have hbound : t * (|(n.1 : ℝ)| + |(n.2.1 : ℝ)| + |(n.2.2 : ℝ)|) ≤
      3 * euclideanNorm x := by
    have h₀ := hl 0
    have h₁ := hl 1
    have h₂ := hl 2
    simp [integerPoint] at h₀ h₁ h₂
    linarith
  dsimp only [b]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -(α * euclideanNorm x) ≤ _
  have := mul_le_mul_of_nonneg_left hbound hα.le
  nlinarith

private theorem potential_summable {α t : ℝ} (r₀ : ℝ) (hα : 0 < α) (ht : 0 < t) :
    Summable (fun n : Index =>
      potential α r₀ (euclideanNorm (cubicBasis t ht (integerPoint n)))) := by
  unfold potential
  have h := (cubic_summable (show 0 < 2 * α by positivity) ht).mul_left (Real.exp (α * r₀))
  have h' := (cubic_summable hα ht).mul_left (2 : ℝ)
  exact h.sub h'

private theorem potential_bound {α : ℝ} (hα : 0 < α) (r : ℝ) (hr : 0 ≤ r) :
    potential α 1 r ≤ -(2 - Real.exp α) * Real.exp (-(α * r)) := by
  unfold potential
  rw [mul_one]
  have he : Real.exp (-(2 * α * r)) ≤ Real.exp (-(α * r)) := Real.exp_le_exp.mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_nonneg α)
  linarith

private theorem axis_norm (t : ℝ) (ht : 0 < t) (n : ℕ) :
    euclideanNorm (cubicBasis t ht (integerPoint ((n : ℤ), 0, 0))) = t * n := by
  simp [euclideanNorm, cubicBasis_apply, integerPoint, Pi.smul_apply, smul_eq_mul,
    mul_nonneg ht.le]

private theorem lattice_energy_unbounded {α : ℝ} (hα : 0 < α) (ha : α < Real.log 2)
    (target : ℝ) : ∃ B : LatticeBasis, latticeEnergy α 1 B < target := by
  have hexp : Real.exp α < 2 := by
    simpa [Real.exp_log (show 0 < (2 : ℝ) by norm_num)] using Real.exp_lt_exp.mpr ha
  let c := (2 - Real.exp α) * Real.exp (-α)
  have hc : 0 < c := mul_pos (sub_pos.mpr hexp) (Real.exp_pos _)
  obtain ⟨M, hM⟩ := exists_nat_gt (-target / c)
  let t := 1 / ((M : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨cubicBasis t ht, ?_⟩
  let f (n : Index) := potential α 1 (euclideanNorm (cubicBasis t ht (integerPoint n)))
  have hf : Summable f := potential_summable 1 hα ht
  have hf_nonpos (n : Index) : f n ≤ 0 :=
    (potential_bound hα _ (Real.sqrt_nonneg _)).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _))
  let axis : ℕ ↪ Index :=
    ⟨fun n => ((n : ℤ), 0, 0), fun x y h =>
      Int.ofNat_inj.mp (congrArg Prod.fst h)⟩
  let S := (Finset.range M).map axis
  have hs : (∑' n, f n) ≤ ∑ n ∈ S, f n := by
    have h := hf.neg.sum_le_tsum S (fun n _ => neg_nonneg.mpr (hf_nonpos n))
    rw [Finset.sum_neg_distrib, tsum_neg] at h
    exact neg_le_neg_iff.mp h
  have haxis (n : ℕ) (hn : n ∈ Finset.range M) : f (axis n) ≤ -c := by
    have hpos : 0 ≤ t * (n : ℝ) := by positivity
    have hle : t * (n : ℝ) ≤ 1 := by
      dsimp [t]
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      have h : (n : ℝ) ≤ M := Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hn))
      linarith
    have he : Real.exp (-α) ≤ Real.exp (-(α * (t * n))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    change potential α 1 (euclideanNorm (cubicBasis t ht (integerPoint ((n : ℤ), 0, 0)))) ≤ -c
    rw [axis_norm]
    have h := mul_le_mul_of_nonpos_left he (show -(2 - Real.exp α) ≤ 0 by linarith)
    have hh := potential_bound hα _ hpos
    dsimp [c]
    linarith
  have htotal : (∑ n ∈ S, f n) ≤ -(M : ℝ) * c := by
    dsimp only [S]
    rw [Finset.sum_map]
    calc
      (∑ n ∈ Finset.range M, f (axis n)) ≤ ∑ _n ∈ Finset.range M, -c :=
        Finset.sum_le_sum haxis
      _ = -(M : ℝ) * c := by simp
  have hlimit : -(M : ℝ) * c < target := by
    have := (div_lt_iff₀ hc).mp hM
    linarith
  exact hs.trans_lt (htotal.trans_lt hlimit)

private def asPeriodic (B : LatticeBasis) : Periodic where
  basis := B
  extraSites := 0
  site := fun _ => 0
  distinctCosets := by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega

private theorem asPeriodic_energy (α r₀ : ℝ) (B : LatticeBasis) :
    energy α r₀ (asPeriodic B) = latticeEnergy α r₀ B := by
  simp only [energy, latticeEnergy, asPeriodic, add_zero, sub_zero, Nat.zero_add, Nat.cast_one, div_one]
  change (∑ _i : Fin 1, ∑ _j : Fin 1, ∑' n : Index,
    potential α r₀ (euclideanNorm (B (integerPoint n)))) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]

theorem refute : ¬ (type_of% @OMA.S_arxiv_1901_08957.main) := by
  intro conjecture
  obtain ⟨α₀, α₁, h⟩ := conjecture 1 one_pos
  have hinf : (Set.Ioo (0 : ℝ) (Real.log 2)).Infinite :=
    Set.Ioo_infinite (Real.log_pos one_lt_two)
  obtain ⟨α, hα, heq⟩ := (hinf.sdiff ((Set.finite_singleton α₁).insert α₀)).nonempty
  have hn₀ : α ≠ α₀ := fun hh => heq (by simp [hh])
  have hn₁ : α ≠ α₁ := fun hh => heq (by simp [hh])
  have hnone (C : Periodic) (hC : MinPeriodic α 1 C) : False := by
    obtain ⟨B, hB⟩ := lattice_energy_unbounded hα.1 hα.2 (energy α 1 C)
    exact (not_lt_of_ge (asPeriodic_energy α 1 B ▸ hC (asPeriodic B))) hB
  obtain ⟨hBCC, hHCP, hFCC⟩ := h α hα.1
  rcases lt_or_gt_of_ne hn₀ with hb | hf
  · obtain ⟨C, hC, _⟩ := hBCC hb
    exact hnone C hC
  · rcases lt_or_gt_of_ne hn₁ with hfa | hh
    · obtain ⟨C, hC, _⟩ := hFCC hf hfa
      exact hnone C hC
    · obtain ⟨C, hC, _⟩ := (hHCP hh).2
      exact hnone C hC

end MorseProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_08957.main) := MorseProof.refute
