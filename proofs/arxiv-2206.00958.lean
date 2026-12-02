import OMAStatements.S_arxiv_2206_00958
import Mathlib

/-!
Proof of arxiv-2206.00958. The first identity is `Nat.pow_sub_one_gcd_pow_sub_one`. Write
`g = gcd(k, l)`, `k = g a`, `l = g b` with `a, b` coprime and `q = p^g`, and let
`d = gcd(q^a + 1, q^b - 1)`. Since `d ∣ (q^a + 1)(q^a - 1) = q^(2a) - 1`, `d ∣ q^gcd(2a, b) - 1`.
If `b` is odd, `gcd(2a, b) = 1`, so `d ∣ q - 1 ∣ q^a - 1` and `d ∣ 2`; parity of `q` decides
between `1` and `2`. If `b` is even, `a` is odd and `gcd(2a, b) = 2`, so `q² ≡ 1 (mod d)`, whence
`q^a ≡ q` and `d ∣ q + 1`; conversely `q + 1` divides `q^a + 1` (odd `a`) and `q^b - 1`.
-/

open OMA.S_arxiv_2206_00958

namespace OMA.P_arxiv_2206_00958

theorem sq_fact (x : ℕ) (hx : 1 ≤ x) : x ^ 2 - 1 = (x + 1) * (x - 1) := by
  have : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ hx
  zify [hx, this]
  ring

theorem key (q a b : ℕ) (hq : 1 ≤ q) :
    Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ q ^ Nat.gcd (2 * a) b - 1 := by
  rw [← Nat.pow_sub_one_gcd_pow_sub_one]
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
  have h1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq
  have : q ^ (2 * a) - 1 = (q ^ a + 1) * (q ^ a - 1) := by
    rw [mul_comm 2 a, pow_mul, sq_fact _ h1]
  rw [this]
  exact Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _

end OMA.P_arxiv_2206_00958

open OMA.P_arxiv_2206_00958 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := by
  intro p k l hp hk hl
  have hp1 : 2 ≤ p := hp.two_le
  have hg0 : 0 < Nat.gcd k l := Nat.gcd_pos_of_pos_left l hk
  have hka : k = Nat.gcd k l * (k / Nat.gcd k l) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left k l)).symm
  have hlb : l = Nat.gcd k l * (l / Nat.gcd k l) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)).symm
  have hab : Nat.Coprime (k / Nat.gcd k l) (l / Nat.gcd k l) := Nat.coprime_div_gcd_div_gcd hg0
  set g := Nat.gcd k l with hg
  set a := k / g with ha
  set b := l / g with hb
  set q := p ^ g with hq
  have hq2 : 2 ≤ q := le_trans hp1 (Nat.le_self_pow hg0.ne' p)
  have hq1 : 1 ≤ q := by omega
  have hpk : p ^ k = q ^ a := by rw [hq, ← pow_mul, ← hka]
  have hpl : p ^ l = q ^ b := by rw [hq, ← pow_mul, ← hlb]
  have hqa : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq1
  have hqb : 1 ≤ q ^ b := Nat.one_le_pow _ _ hq1
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, mul_zero] at hlb; omega
    · exact h
  -- the odd case: `d ∣ 2`
  have hodd : Odd b → Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ 2 := by
    intro hbo
    have hc : Nat.gcd (2 * a) b = 1 :=
      Nat.Coprime.mul (Nat.coprime_two_left.2 hbo) hab
    have h1 := key q a b hq1
    rw [hc, pow_one] at h1
    have h2 : Nat.gcd (q ^ a + 1) (q ^ b - 1) ∣ q ^ a - 1 :=
      h1.trans (Nat.sub_one_dvd_pow_sub_one q a)
    have h3 := Nat.dvd_sub (Nat.gcd_dvd_left (q ^ a + 1) (q ^ b - 1)) h2
    have e : q ^ a + 1 - (q ^ a - 1) = 2 := by omega
    rwa [e] at h3
  refine ⟨Nat.pow_sub_one_gcd_pow_sub_one p k l, ?_, ?_, ?_⟩
  · intro hbo hp2
    rw [hpk, hpl]
    have hd := hodd hbo
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact h
    · exfalso
      have h2 : 2 ∣ q ^ b - 1 := h ▸ Nat.gcd_dvd_right _ _
      have hqe : Even q := by rw [hq, hp2]; exact (Nat.even_pow.2 ⟨even_two, hg0.ne'⟩)
      have hqbe : Even (q ^ b) := Nat.even_pow.2 ⟨hqe, hb0.ne'⟩
      obtain ⟨r, hr⟩ := hqbe
      omega
  · intro hbo hpo
    rw [hpk, hpl]
    have hd := hodd hbo
    have hqo : Odd q := hpo.pow
    have h2a : 2 ∣ q ^ a + 1 := (Odd.add_one hqo.pow).two_dvd
    have h2b : 2 ∣ q ^ b - 1 := by
      obtain ⟨r, hr⟩ := (hqo.pow : Odd (q ^ b))
      exact ⟨r, by omega⟩
    exact Nat.dvd_antisymm hd (Nat.dvd_gcd h2a h2b)
  · intro hbe
    rw [hpk, hpl]
    obtain ⟨b', hb'⟩ := hbe
    have hao : Odd a := by
      rcases Nat.even_or_odd a with hae | hao
      · exfalso
        have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd hae.two_dvd ⟨b', by omega⟩
        rw [hab] at h2
        omega
      · exact hao
    have hc : Nat.gcd (2 * a) b = 2 := by
      have hbb : b = 2 * b' := by omega
      rw [hbb, Nat.gcd_mul_left]
      have : Nat.Coprime a b' := Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hab
      rw [this, mul_one]
    have h1 := key q a b hq1
    rw [hc] at h1
    set d := Nat.gcd (q ^ a + 1) (q ^ b - 1) with hd
    -- `d ∣ q + 1`
    have hmod : 1 ≡ q ^ 2 [MOD d] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq1)).2 h1
    obtain ⟨m, hm⟩ := hao
    have hqa' : q ^ a = q * (q ^ 2) ^ m := by rw [hm]; ring
    have hm2 : q * 1 ^ m + 1 ≡ q * (q ^ 2) ^ m + 1 [MOD d] :=
      ((hmod.pow m).mul_left q).add_right 1
    rw [one_pow, mul_one, ← hqa'] at hm2
    have hz : q ^ a + 1 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_left _ _)
    have hdq : d ∣ q + 1 := Nat.modEq_zero_iff_dvd.1 (hm2.trans hz)
    -- `q + 1 ∣ d`
    have hq1a : q + 1 ∣ q ^ a + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow q 1 (⟨m, hm⟩ : Odd a)
      rwa [one_pow] at this
    have hq1b : q + 1 ∣ q ^ b - 1 := by
      have e : q ^ b = (q ^ 2) ^ b' := by rw [show b = 2 * b' by omega, pow_mul]
      rw [e]
      have h2 : q ^ 2 - 1 ∣ (q ^ 2) ^ b' - 1 := Nat.sub_one_dvd_pow_sub_one _ _
      rw [sq_fact q hq1] at h2
      exact (Dvd.intro _ rfl).trans h2
    exact Nat.dvd_antisymm hdq (Nat.dvd_gcd hq1a hq1b)
