import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1
import Mathlib

/-!
# Factorial divisibility and residual pairwise coprimality for `Erdos396.erdos_396.R1.H2.R1.H2.R1.H1`
-/

private lemma prime_le_18_dvd_primorial :
    ∀ p ∈ Finset.Icc 1 18, p.Prime → p ∣ 510510 := by
  decide

private lemma coeff_props : ∀ i ∈ Finset.range 18,
    let M := 2431 * Nat.factorial 18
    (i + 1) * (M / (i + 1)) = M ∧ 2 ≤ M / (i + 1) ∧ 510510 ∣ M / (i + 1) := by
  decide

private lemma term_decomp {M u i : ℕ} (hu : 0 < u) (hc : (i + 1) * (M / (i + 1)) = M)
    (hq : 2 ≤ M / (i + 1)) :
    M * u - 1 - i = (i + 1) * (M / (i + 1) * u - 1) := by
  have hpos : 0 < M / (i + 1) * u := Nat.mul_pos (by omega) hu
  have h := congrArg (· * u) hc
  rw [mul_assoc] at h
  have he : (i + 1) * (M / (i + 1) * u - 1) + (i + 1) = M * u := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, h]
  omega

private lemma coprime_fact18 {c u : ℕ} (hc : 2 ≤ c) (hprim : 510510 ∣ c) (hu : 0 < u) :
    Nat.Coprime (Nat.factorial 18) (c * u - 1) := by
  by_contra bad
  obtain ⟨p, hp, hf, hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have hp18 : p ≤ 18 := (Nat.Prime.dvd_factorial hp).mp hf
  have hmem : p ∈ Finset.Icc 1 18 := Finset.mem_Icc.mpr ⟨hp.pos, hp18⟩
  have hp_prim : p ∣ 510510 := prime_le_18_dvd_primorial p hmem hp
  have hcu : p ∣ c * u := dvd_mul_of_dvd_left (hp_prim.trans hprim) _
  have hpos : 0 < c * u := Nat.mul_pos (by omega) hu
  have hs : p ∣ (c * u - 1) + 1 := by rwa [Nat.sub_add_cancel hpos]
  exact hp.not_dvd_one ((Nat.dvd_add_right hq).mp hs)

private lemma pairwise_coprime_residuals {n : ℕ} {q : ℕ → ℕ} (hn : 18 ≤ n)
    (terms : ∀ i ∈ Finset.range 18, n - i = (i + 1) * q i)
    (cop : ∀ i ∈ Finset.range 18, Nat.Coprime (Nat.factorial 18) (q i)) :
    Set.Pairwise (↑(Finset.range 18) : Set ℕ) (Nat.Coprime.onFun q) := by
  suffices h : ∀ a ∈ Finset.range 18, ∀ b ∈ Finset.range 18, a < b → Nat.Coprime (q a) (q b) by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h i hi j hj hlt
    · exact (h j hj i hi hgt).symm
  intro a ha b hb hab
  by_contra bad
  obtain ⟨p, hp, hu, hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have hu' : p ∣ n - a := by rw [terms a ha]; exact dvd_mul_of_dvd_right hu _
  have hv' : p ∣ n - b := by rw [terms b hb]; exact dvd_mul_of_dvd_right hv _
  have hb' := Finset.mem_range.mp hb
  have sub := Nat.dvd_sub hu' hv'
  rw [show n - a - (n - b) = b - a by omega] at sub
  have pf := sub.trans (Nat.dvd_factorial (show 0 < b - a by omega) (show b - a ≤ 18 by omega))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, pf, hu⟩) (cop a ha)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H1 := by
  intro t
  let M := 2431 * Nat.factorial 18
  let n := M * (t + 1) - 1
  let q := fun i : ℕ => M / (i + 1) * (t + 1) - 1
  have cop (i : ℕ) (hi : i ∈ Finset.range 18) : Nat.Coprime (Nat.factorial 18) (q i) :=
    coprime_fact18 (coeff_props i hi).2.1 (coeff_props i hi).2.2 (Nat.succ_pos t)
  have hm : 19 ≤ M := by
    have h18 : 1 ≤ Nat.factorial 18 := Nat.factorial_pos 18
    dsimp [M]
    omega
  have hmt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  refine ⟨?_, cop, pairwise_coprime_residuals (n := n) (by dsimp [n]; omega) ?_ cop⟩
  · refine Dvd.dvd.trans ?_ (Nat.succ_dvd_centralBinom n)
    change Nat.factorial 18 ∣ (M * (t + 1) - 1) + 1
    rw [Nat.sub_add_cancel (by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · intro i hi
    exact term_decomp (Nat.succ_pos t) (coeff_props i hi).1 (coeff_props i hi).2.1
