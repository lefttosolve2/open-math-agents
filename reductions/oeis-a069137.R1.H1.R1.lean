import OMAReductions.R_oeis_a069137_R1

namespace OMA.R_oeis_a069137_R1_H1_R1

open OMA.R_oeis_a069137_R1

/-- A large integer has a suitable prime center in the required cubic range. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B < n → ∃ p : ℕ,
  p.Prime ∧ p % 6 = 5 ∧ 6 * p ^ 3 ≤ n ∧ n ≤ 15 * p ^ 3 ∧
    ¬ p ∣ n - 4 * p ^ 3

/-- The quadratic-residue input, together with the interval estimates for s. -/
def H2 : Prop := ∃ C : ℕ, ∀ p M : ℕ, C < p → p.Prime → p % 6 = 5 →
  ¬ p ∣ M → 2 * p ^ 3 ≤ M → M ≤ 11 * p ^ 3 →
  ∃ s d : ℕ, p ≤ s ∧ s % 6 = M % 6 ∧ d ≤ p ∧ d % 2 = s % 2 ∧
    s ^ 3 + 3 * s * p ^ 2 ≤ 4 * M ∧ 4 * M ≤ s ^ 3 + 24 * p ^ 3 ∧
    3 * s * d ^ 2 ≡ 4 * M - s ^ 3 [MOD p]

lemma cube_root_mod_prime {p : ℕ} (hp : p.Prime) (h5 : p % 6 = 5) (r : ℕ) :
    (r ^ ((2 * (p - 1) + 1) / 3)) ^ 3 ≡ r [MOD p] := by
  let e := (2 * (p - 1) + 1) / 3
  have pe : e * 3 = (p - 1) * 2 + 1 := by dsimp [e]; omega
  have ep : 0 < e := by omega
  change (r ^ e) ^ 3 ≡ r [MOD p]
  by_cases hd : p ∣ r
  · have z := (hd.modEq_zero_nat.pow e).pow 3
    have rootZero : (r ^ e) ^ 3 ≡ 0 [MOD p] := by
      simpa [Nat.zero_pow ep] using z
    exact rootZero.trans hd.zero_modEq_nat
  · have fermat := Nat.ModEq.pow_card_sub_one_eq_one hp
      (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [← pow_mul, pe, pow_succ, pow_mul]
    simpa using ((fermat.pow 2).mul_right r)

lemma coprime_six {p : ℕ} (hp : p.Prime) (h5 : p % 6 = 5) : Nat.Coprime 6 p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have le := Nat.le_of_dvd (by decide : 0 < 6) hd
  have e5 : p = 5 := by omega
  subst p
  norm_num at hd

lemma cube_inj_mod_six_mul {p a b : ℕ} (hp : p.Prime) (h5 : p % 6 = 5)
    (h : a ^ 3 ≡ b ^ 3 [MOD 6 * p]) : a ≡ b [MOD 6 * p] := by
  have cop := coprime_six hp h5
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  have hab := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr h
  constructor
  · exact (cube_mod_six a).symm.trans (hab.1.trans (cube_mod_six b))
  · let e := (2 * (p - 1) + 1) / 3
    have root (r : ℕ) : (r ^ 3) ^ e ≡ r [MOD p] := by
      have base := cube_root_mod_prime hp h5 r
      change (r ^ e) ^ 3 ≡ r [MOD p] at base
      rw [← pow_mul] at base
      rw [← pow_mul, Nat.mul_comm 3 e]
      exact base
    exact (root a).symm.trans ((hab.2.pow e).trans (root b))

lemma lift_cube_window {p R a : ℕ} (hp : p.Prime) (h5 : p % 6 = 5)
    (low : a ^ 3 ≤ R) (high : R ≤ a ^ 3 + 6 * p ^ 3)
    (cong : a ^ 3 ≡ R [MOD 6 * p]) :
    ∀ u : ℕ, u < 6 * p → u ^ 3 ≡ R [MOD 6 * p] →
      ∃ k : ℕ, let b := u + 6 * p * k
        b ^ 3 ≤ R ∧ R ≤ b ^ 3 + 6 * p ^ 3 := by
  intro u hu huR
  have hau : a ≡ u [MOD 6 * p] := cube_inj_mod_six_mul hp h5 (cong.trans huR.symm)
  change a % (6 * p) = u % (6 * p) at hau
  rw [Nat.mod_eq_of_lt hu] at hau
  refine ⟨a / (6 * p), ?_⟩
  change (u + 6 * p * (a / (6 * p))) ^ 3 ≤ R ∧
    R ≤ (u + 6 * p * (a / (6 * p))) ^ 3 + 6 * p ^ 3
  have decomp := Nat.mod_add_div a (6 * p)
  rw [hau] at decomp
  rw [decomp]
  exact ⟨low, high⟩

theorem main : H1 → H2 → OMA.R_oeis_a069137_R1.H1 := by
  rintro ⟨B, prime_center⟩ ⟨C, residue⟩
  refine ⟨max B (15 * C ^ 3), ?_⟩
  intro n hn
  have hnB : B < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnC : 15 * C ^ 3 < n := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨p, hp, h5, hlow, hhigh, hnd⟩ := prime_center n hnB
  have hCp : C < p := by
    by_contra! hle
    have hpows : p ^ 3 ≤ C ^ 3 := Nat.pow_le_pow_left hle 3
    nlinarith
  let M := n - 4 * p ^ 3
  have h4n : 4 * p ^ 3 ≤ n := by nlinarith
  have hMn : 4 * p ^ 3 + M = n := by
    dsimp [M]
    omega
  have hMlow : 2 * p ^ 3 ≤ M := by nlinarith
  have hMhigh : M ≤ 11 * p ^ 3 := by nlinarith
  obtain ⟨s, d, hps, hsm, hdp, hpar, hupper, hlower, hqr⟩ :=
    residue p M hCp hp h5 hnd hMlow hMhigh
  have hds : d ≤ s := hdp.trans hps
  let a := (s - d) / 2
  let v := a + d
  have hs : s = 2 * a + d := by
    dsimp [a]
    omega
  have hsum : v + a = s := by
    rw [hs]
    dsimp [v]
    omega
  have hid : 4 * (v ^ 3 + a ^ 3) = s ^ 3 + 3 * s * d ^ 2 := by
    rw [hs]
    dsimp [v]
    ring
  have hd2 : d ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hdp 2
  have hprod : 3 * s * d ^ 2 ≤ 3 * s * p ^ 2 := by
    exact Nat.mul_le_mul_left (3 * s) hd2
  have hTle : v ^ 3 + a ^ 3 ≤ M := by nlinarith
  have hMT : M ≤ v ^ 3 + a ^ 3 + 6 * p ^ 3 := by nlinarith
  have hsM : s ^ 3 ≤ 4 * M := by nlinarith
  have hc4 : 4 * (v ^ 3 + a ^ 3) ≡ 4 * M [MOD p] := by
    rw [hid]
    have h := hqr.add_left (s ^ 3)
    have heq : s ^ 3 + (4 * M - s ^ 3) = 4 * M := by omega
    rw [heq] at h
    exact h
  have hcop4 : Nat.Coprime p 4 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  have hpcong : v ^ 3 + a ^ 3 ≡ M [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime hcop4 hc4
  have h6 : v ^ 3 + a ^ 3 ≡ M [MOD 6] := by
    calc
      v ^ 3 + a ^ 3 ≡ v + a [MOD 6] := (cube_mod_six v).add (cube_mod_six a)
      _ = s := hsum
      _ ≡ M [MOD 6] := hsm
  have hTM : v ^ 3 + a ^ 3 ≡ M [MOD 6 * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (coprime_six hp h5)).mp ⟨h6, hpcong⟩
  have hv : 4 * p ^ 3 + v ^ 3 ≤ n := by omega
  refine ⟨p, v, hp, h5, hv, ?_⟩
  let R := n - (4 * p ^ 3 + v ^ 3)
  have hR : M = v ^ 3 + R := by
    dsimp [R]
    omega
  have low : a ^ 3 ≤ R := by omega
  have high : R ≤ a ^ 3 + 6 * p ^ 3 := by omega
  have cong : a ^ 3 ≡ R [MOD 6 * p] := by
    apply Nat.ModEq.add_left_cancel' (v ^ 3)
    calc
      v ^ 3 + a ^ 3 ≡ M [MOD 6 * p] := hTM
      _ = v ^ 3 + R := hR
  exact lift_cube_window hp h5 low high cong

end OMA.R_oeis_a069137_R1_H1_R1
