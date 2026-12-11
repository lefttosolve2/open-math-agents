import OMAStatements.S_oeis_a375522
import Mathlib.Data.Nat.ModEq

namespace A375522
open OMA.S_oeis_a375522

private lemma pa {n} (p : ℕ) (hc : Nat.count Nat.Prime p = n) (hp : p.Prime) : Nat.nth Nat.Prime n = p :=
  hc ▸ Nat.nth_count hp

private lemma gs {n : ℕ} {d : ℚ} (p k : ℕ) (d' : ℚ) (hd : deficit n = d)
    (hc : Nat.count Nat.Prime p = n := by decide) (hp : p.Prime := by decide)
    (hf : (k : ℚ) ≤ 1 / (p * d) ∧ 1 / (p * d) < k + 1 := by norm_num)
    (he : d - 1 / (p * (k + 1)) = d' := by norm_num) : deficit (n + 1) = d' := by
  rw [deficit, pa p hc hp, hd, greedyStep, (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hf.1)).2 hf, he]

private lemma base : deficit 7 = 1 / (892896284280 : ℚ) :=
  gs 17 39303 _ <| gs 13 88 (2 / 1336335) <| gs 11 4 (1 / 1155) <| gs 7 2 (2 / 105) <|
    gs 5 1 (1 / 15) <| gs 3 0 (1 / 6) <| gs (d := 1) 2 0 (1 / 2) rfl

private theorem step {p D r : ℕ} (hD : 0 < D) (hp : 0 < p) (hr : r = p - D % p) :
    greedyStep p (1 / (D : ℚ)) = (r : ℚ) / ((D * (D + r) : ℕ) : ℚ) := by
  have hm : p * (D / p + 1) = D + r := by have := Nat.mod_add_div D p; have := Nat.mod_lt D hp; rw [Nat.mul_add, Nat.mul_one]; omega
  unfold greedyStep
  rw [show (1 : ℚ) / ((p : ℚ) * (1 / D)) = D / p by simp [div_eq_mul_inv], Rat.natFloor_natCast_div_natCast,
    ← Nat.cast_one (R := ℚ), ← Nat.cast_add, ← Nat.cast_mul, hm]
  push_cast; have : (0 : ℚ) < D := by exact_mod_cast hD
  have : (0 : ℚ) < (D : ℚ) + r := by positivity
  field_simp; ring

private def State (n m a : ℕ) : Prop := ∃ D : ℕ, 0 < D ∧ deficit n = 1 / (D : ℚ) ∧ D ≡ a [MOD m]

private def primes34 : List ℕ :=
  [19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179]

private def sim : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], m, a => some (m, a)
  | p :: ps, m, a =>
    let r := p - a % p; let m' := m / (p * r)
    if 0 < p ∧ m % (p * r) = 0 ∧ a * (a + r) % r = 0 then sim ps m' (a * (a + r) / r % m') else none

private lemma sim_sound : ∀ ps n m a res,
    (∀ i (h : i < ps.length), Nat.count Nat.Prime ps[i] = n + i ∧ ps[i].Prime) →
    sim ps m a = some res → State n m a → State (n + ps.length) res.1 res.2
  | [], _, _, _, _, _, hs, h => by simp [sim] at hs; exact hs ▸ h
  | p :: ps, n, m, a, res, hps, hsim, ⟨D, hD, hd, ha⟩ => by
    simp only [sim] at hsim
    split_ifs at hsim with hcond
    rcases hcond with ⟨hp0, hm, had⟩
    set r := p - a % p; set m' := m / (p * r); set q := a * (a + r) / r
    have hpr : m = p * r * m' := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
    have hr : 0 < r := Nat.sub_pos_of_lt (Nat.mod_lt a hp0)
    have hpm : p ∣ m := ⟨r * m', by rw [hpr, mul_assoc]⟩
    have hrm : r * m' ∣ m := ⟨p, by rw [hpr]; ring⟩
    have hmod : D * (D + r) ≡ r * (q % m') [MOD r * m'] := by
      refine ((ha.mul (ha.add_right r)).of_dvd hrm).trans ?_
      change a * (a + r) % (r * m') = r * (q % m') % (r * m')
      rw [(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero had)).symm,
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    obtain ⟨E, hE⟩ := (hmod.dvd_iff (dvd_mul_right r m')).2 (dvd_mul_right r _)
    have hnext : State (n + 1) m' (q % m') := by
      refine ⟨E, Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hE; exact absurd hE (by positivity), ?_,
        (hE ▸ hmod : r * E ≡ r * (q % m') [MOD r * m']).mul_left_cancel' hr.ne'⟩
      obtain ⟨hc, hp⟩ := hps 0 (by simp)
      rw [deficit, pa p (by simpa using hc) hp, hd, step hD hp0 (by rw [ha.of_dvd hpm]), hE]
      push_cast; field_simp; rfl
    rw [show n + (p :: ps).length = n + 1 + ps.length by simp; omega]
    exact sim_sound ps (n + 1) m' (q % m') res
      (fun i hi => by simpa [show n + 1 + i = n + (i + 1) by omega] using hps (i + 1) (Nat.add_lt_add_right hi 1))
      hsim hnext

private lemma state41 : State 41 22625 18880 :=
  sim_sound primes34 7 1140455979822329858986505820805414182326340025572366237585310344093702411927382607025335184026705180472901632000000000000 892896284280 (22625, 18880)
    (by decide +kernel) (by decide) ⟨_, by decide, base, Nat.ModEq.refl _⟩

end A375522

open A375522 OMA.S_oeis_a375522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375522.main) := by
  intro hall
  have h1 : (((partialSum 42).den : ℚ) - (partialSum 42).num) = 1 := by
    exact_mod_cast hall 42 (by decide) (by decide) (by decide)
  obtain ⟨D, hD, hd, ha⟩ := state41
  have hq : deficit 42 = 1 / ((partialSum 42).den : ℚ) := by
    have hnz : ((partialSum 42).den : ℚ) ≠ 0 := by exact_mod_cast (partialSum 42).den_ne_zero
    rw [show deficit 42 = 1 - partialSum 42 by dsimp [partialSum]; ring]
    conv_lhs => rw [← Rat.num_div_den (partialSum 42)]
    field_simp; exact h1
  rw [deficit, pa 181 (by decide +kernel) (by decide +kernel),
    hd, step hD (by decide) (by rw [ha.of_dvd (by decide)])] at hq
  have hNq : (0 : ℚ) < ((D * (D + 125) : ℕ) : ℚ) := by positivity
  have hEq : (0 : ℚ) < ((partialSum 42).den : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (partialSum 42).den_ne_zero
  have hmulq := (div_eq_div_iff hNq.ne' hEq.ne').1 hq
  rw [one_mul, ← Nat.cast_mul] at hmulq
  have hmul : 125 * (partialSum 42).den = D * (D + 125) := Nat.cast_injective hmulq
  have hmod : D * (D + 125) ≡ 18880 * (18880 + 125) [MOD 125] := (ha.mul (ha.add_right 125)).of_dvd (by decide)
  exact (by decide : ¬ 125 ∣ 18880 * (18880 + 125)) ((hmod.dvd_iff (dvd_refl 125)).1 ⟨_, hmul.symm⟩)
