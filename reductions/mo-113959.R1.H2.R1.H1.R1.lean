import OMAReductions.R_mo_113959_R1_H2_R1

/-!
A start with least prime factor seven has the form `7 + 7^e*u`, where `e > 0`
and `7` does not divide `u`. Shifting by seven, each step with least prime factor
seven replaces a factor of seven by eight. The putative iterates alternate between
two residues modulo fifteen, since `8 = -7` there. If the first step stays coprime
to thirty, the entire block runs for exactly `e` steps and ends at a value coprime
to 210. Otherwise the first step already has least prime factor three or five.
-/

namespace OMA.R_mo_113959_R1_H2_R1_H1_R1

open OMA.S_mo_113959 (f)

private def run (e u j : ℕ) : ℕ := 7 + 7 ^ (e - j) * 8 ^ j * u

@[simp] private theorem run_zero (e u : ℕ) : run e u 0 = 7 + 7 ^ e * u := by
  simp [run]

@[simp] private theorem run_last (e u : ℕ) : run e u e = 7 + 8 ^ e * u := by
  simp [run]

private theorem seven_minFac {x : ℕ} (hx : 1 < x) (hc : x.Coprime 30) (h7 : 7 ∣ x) :
    x.minFac = 7 := by
  have hp := Nat.minFac_prime (ne_of_gt hx)
  have hb := Nat.minFac_le_of_dvd (by decide : 2 ≤ 7) h7
  have small : ∀ p : Fin 8, p.val.Prime → p.val ≠ 7 → p.val ∣ 30 := by decide
  by_contra h
  have hd := small ⟨x.minFac, by omega⟩ hp h
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd x) hd)

private theorem step_seven {x : ℕ} (hc : (7 + 7 * x).Coprime 30) :
    f (7 + 7 * x) = 7 + 8 * x := by
  have hdiv : 7 ∣ 7 + 7 * x := dvd_add (dvd_refl 7) (dvd_mul_right 7 x)
  have hmin := seven_minFac (by omega) hc hdiv
  unfold f
  rw [hmin, show 7 + 7 * x = 7 * (1 + x) by ring, Nat.mul_div_cancel_left _ (by decide)]
  omega

private theorem run_odd (e u j : ℕ) (hu : Even u) : Odd (run e u j) :=
  (by decide : Odd (7 : ℕ)).add_even (hu.mul_left _)

private theorem run_mod (e u j : ℕ) (hj : j ≤ e) :
    (run e u j : ZMod 15) = 7 + (-1 : ZMod 15) ^ j * (7 ^ e * u) := by
  unfold run
  push_cast
  rw [show (8 : ZMod 15) = -1 * 7 by decide, mul_pow]
  calc
    _ = 7 + (-1 : ZMod 15) ^ j * (7 ^ (e - j) * 7 ^ j * u) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj]

private theorem coprime_of_same_residue {a b : ℕ} (ha : Odd a) (hb : b.Coprime 30)
    (hmod : (a : ZMod 15) = b) : a.Coprime 30 := by
  have hrem : a % 15 = b % 15 := (ZMod.natCast_eq_natCast_iff a b 15).mp hmod
  have hb15 := hb.of_dvd_right (by decide : 15 ∣ 30)
  have ha15 : a.Coprime 15 := by
    change a.gcd 15 = 1
    rw [Nat.gcd_comm a 15, Nat.gcd_rec, hrem, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hb15.gcd_eq_one
  exact (Nat.coprime_two_right.mpr ha).mul_right ha15

private theorem run_coprime (e u j : ℕ) (he : 0 < e) (hu : Even u) (hj : j ≤ e)
    (hstart : (run e u 0).Coprime 30) (hfirst : (run e u 1).Coprime 30) :
    (run e u j).Coprime 30 := by
  obtain h | h := Nat.even_or_odd j
  · apply coprime_of_same_residue (run_odd e u j hu) hstart
    rw [run_mod e u j hj, run_mod e u 0 (Nat.zero_le e), h.neg_one_pow]
    simp
  · apply coprime_of_same_residue (run_odd e u j hu) hfirst
    rw [run_mod e u j hj, run_mod e u 1 he, h.neg_one_pow, pow_one]

private theorem run_step {e u j : ℕ} (hj : j < e) (hc : (run e u j).Coprime 30) :
    f (run e u j) = run e u (j + 1) := by
  have hexp : e - j = e - (j + 1) + 1 := by omega
  have heq : run e u j = 7 + 7 * (7 ^ (e - (j + 1)) * 8 ^ j * u) := by
    unfold run
    rw [hexp, pow_succ]
    ring
  rw [heq] at hc ⊢
  rw [step_seven hc]
  unfold run
  rw [pow_succ 8 j]
  ring

/-- When the first two values are coprime to thirty, the orbit follows the
closed formula up to depletion of the seven-adic valuation of the shift. -/
theorem seven_run (e u : ℕ) (he : 0 < e) (hu : Even u) (h7 : ¬ 7 ∣ u)
    (hstart : (run e u 0).Coprime 30) (hfirst : (run e u 1).Coprime 30) :
    (∀ j ≤ e, f^[j] (run e u 0) = run e u j) ∧
      (∀ j < e, (run e u j).minFac = 7) ∧
      (run e u e).Coprime 210 := by
  have hc (j : ℕ) (hj : j ≤ e) := run_coprime e u j he hu hj hstart hfirst
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact run_step (by omega) (hc j (by omega))
  · intro j hj
    apply seven_minFac (by unfold run; omega) (hc j hj.le)
    unfold run
    exact dvd_add (dvd_refl 7) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self 7 (by omega : e - j ≠ 0)) _) _)
  · have out : ¬ 7 ∣ run e u e := by
      rw [run_last]
      intro h
      have hd : 7 ∣ 8 ^ e * u := by
        simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h (dvd_refl 7)
      have hp : Nat.Prime 7 := by decide
      rcases hp.dvd_mul.mp hd with hpow | hu7
      · exact (by decide : ¬ 7 ∣ 8) (hp.dvd_of_dvd_pow hpow)
      · exact h7 hu7
    exact (hc e le_rfl).mul_right (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr out).symm)

private theorem seven_shape {n : ℕ} (hn : 7 < n) (hc : n.Coprime 30) (hd : 7 ∣ n) :
    ∃ e u : ℕ, 0 < e ∧ Even u ∧ ¬ 7 ∣ u ∧ n = run e u 0 := by
  have hshift := Nat.dvd_sub hd (dvd_refl 7)
  obtain ⟨e, u, h7, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.sub_ne_zero_of_lt hn) 7 (by decide)
  have he : 0 < e := by
    by_contra! hz
    have : e = 0 := by omega
    subst e
    exact h7 (by simpa [heq] using hshift)
  have ho : Odd n := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide : 2 ∣ 30))
  have hprod : n = 7 + 7 ^ e * u := by omega
  have hu : Even u := by
    have heven : Even (7 ^ e * u) := by
      obtain ⟨t, ht⟩ := ho
      exact ⟨t - 3, by omega⟩
    exact (Nat.even_mul.mp heven).resolve_left (Nat.not_even_iff_odd.mpr ((by decide : Odd (7 : ℕ)).pow))
  exact ⟨e, u, he, hu, h7, by simpa using hprod⟩

private theorem hits_from {n k : ℕ} (h : ∃ i : ℕ, (f^[i] (f^[k] n)).Prime) :
    ∃ i : ℕ, (f^[i] n).Prime := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + k, by rwa [Function.iterate_add_apply]⟩

/-- The eligible starts through 500 have explicit prime endpoints. -/
private theorem small_starts (n : ℕ) (hn : n ≤ 500) (hc : n.Coprime 30) (hd : 7 ∣ n) :
    ∃ i : ℕ, (f^[i] n).Prime := by
  let candidates : Finset ℕ :=
    {1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71}
  have covered : ∀ x : Fin 72, (7 * x.val).Coprime 30 → x.val ∈ candidates := by
    decide +kernel
  obtain ⟨x, rfl⟩ := hd
  have hx := covered ⟨x, by omega⟩ hc
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · use 0; norm_num
  · use 6; norm_num [f, Function.iterate_succ_apply']
  · use 3; norm_num [f, Function.iterate_succ_apply']
  · use 1; norm_num [f, Function.iterate_succ_apply']
  · use 2; norm_num [f, Function.iterate_succ_apply']
  · use 1; norm_num [f, Function.iterate_succ_apply']
  · use 7; norm_num [f, Function.iterate_succ_apply']
  · use 2; norm_num [f, Function.iterate_succ_apply']
  · use 3; norm_num [f, Function.iterate_succ_apply']
  · use 2; norm_num [f, Function.iterate_succ_apply']
  · use 11; norm_num [f, Function.iterate_succ_apply']
  · use 9; norm_num [f, Function.iterate_succ_apply']
  · use 2; norm_num [f, Function.iterate_succ_apply']
  · use 8; norm_num [f, Function.iterate_succ_apply']
  · use 2; norm_num [f, Function.iterate_succ_apply']
  · use 6; norm_num [f, Function.iterate_succ_apply']
  · use 1; norm_num [f, Function.iterate_succ_apply']
  · use 2; norm_num [f, Function.iterate_succ_apply']
  · use 5; norm_num [f, Function.iterate_succ_apply']

/-- The first step leaves the seven-block because a factor three or five appears. -/
def H1 : Prop := ∀ t : ℕ, 500 < 7 + 7 * t → (7 + 7 * t).Coprime 30 →
  ¬ (7 + 8 * t).Coprime 30 → ∃ j : ℕ, (f^[j] (7 + 8 * t)).Prime

/-- The terminal value after the first full seven-adic block, coprime to 210. -/
def H2 : Prop := ∀ e u : ℕ, 0 < e → Even u → ¬ 7 ∣ u →
  500 < run e u 0 → (run e u 0).Coprime 30 → (run e u 1).Coprime 30 →
  (7 + 8 ^ e * u).Coprime 210 → ∃ j : ℕ, (f^[j] (7 + 8 ^ e * u)).Prime

theorem main : H1 → H2 → OMA.R_mo_113959_R1_H2_R1.H1 := by
  intro short long n _ hc h7 _
  by_cases small : n ≤ 500
  · exact small_starts n small hc h7
  have hn7 : 7 < n := by omega
  obtain ⟨e, u, he, hu, hnot, rfl⟩ := seven_shape hn7 hc h7
  have first := run_step (j := 0) he hc
  by_cases safe : (run e u 1).Coprime 30
  · obtain ⟨orbit, _, out⟩ := seven_run e u he hu hnot hc safe
    apply hits_from (k := e)
    rw [orbit e le_rfl, run_last]
    exact long e u he hu hnot (by omega) hc safe (by simpa using out)
  · let t := 7 ^ (e - 1) * u
    have he' : e = e - 1 + 1 := by omega
    have start : run e u 0 = 7 + 7 * t := by
      rw [run_zero, he', pow_succ]
      dsimp [t]
      ring
    have finish : run e u 1 = 7 + 8 * t := by
      simp only [run, pow_one, t]
      ring
    apply hits_from (k := 1)
    rw [Function.iterate_one, first, finish]
    exact short t (by omega) (start ▸ hc) (finish ▸ safe)

end OMA.R_mo_113959_R1_H2_R1_H1_R1
