import OMAReductions.R_oeis_a174056_R1_H1_R1

-- Step oeis-a174056.R1.H1.R1.H1: finite modular certificates
-- Credit: @wqty123

namespace OMA.A174056H1

def sqpow (m x : ℕ) : ℕ → ℕ
  | 0 => x % m
  | e + 1 => (sqpow m x e * sqpow m x e) % m

theorem sqpow_modEq (m x e : ℕ) : sqpow m x e ≡ x ^ (2 ^ e) [MOD m] := by
  induction e with
  | zero => simpa [sqpow] using Nat.mod_modEq x m
  | succ e ih =>
    rw [sqpow, pow_succ, pow_mul]
    exact (Nat.mod_modEq _ m).trans (by simpa [pow_two] using ih.mul ih)

def mBad (e : ℕ) : Bool :=
  decide ¬ sqpow (2 ^ e - 1) 3 e ≡ 9 [MOD 2 ^ e - 1]

def nBad (e : ℕ) : Bool :=
  decide ¬ (sqpow (2 ^ e + 5) 3 e * 243) % (2 ^ e + 5) ≡ 3 [MOD 2 ^ e + 5]

def cert (e : ℕ) : Bool :=
  if e = 3 ∨ e % 6 = 5 then
    if e = 3 then true else if e = 5 then true else (mBad e || nBad e : Bool)
  else true

theorem mBad_spec (e : ℕ) (h : mBad e = true) : ¬ (2 ^ e - 1).Prime := by
  intro hp
  have hb : ¬ sqpow (2 ^ e - 1) 3 e ≡ 9 [MOD 2 ^ e - 1] := of_decide_eq_true h
  apply hb
  let M := 2 ^ e - 1
  haveI : Fact M.Prime := ⟨hp⟩
  have hcard : (3 : ZMod M) ^ M = 3 := ZMod.pow_card _
  have hnat : 3 ^ M ≡ 3 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff (3 ^ M) 3 M).mp
    exact_mod_cast hcard
  have hs := sqpow_modEq M 3 e
  have hexp : 2 ^ e = M + 1 := by
    dsimp [M]
    have : 0 < 2 ^ e := by positivity
    omega
  calc
    sqpow M 3 e ≡ 3 ^ (2 ^ e) [MOD M] := hs
    _ = 3 ^ (M + 1) := by rw [hexp]
    _ = 3 ^ M * 3 := by rw [pow_succ]
    _ ≡ 3 * 3 [MOD M] := (hnat.mul_right 3)
    _ = 9 := rfl

theorem nBad_spec (e : ℕ) (h : nBad e = true) : ¬ (2 ^ e + 5).Prime := by
  intro hp
  have hb : ¬ (sqpow (2 ^ e + 5) 3 e * 243) % (2 ^ e + 5) ≡ 3 [MOD 2 ^ e + 5] := of_decide_eq_true h
  apply hb
  let N := 2 ^ e + 5
  haveI : Fact N.Prime := ⟨hp⟩
  have hcard : (3 : ZMod N) ^ N = 3 := ZMod.pow_card _
  have hnat : 3 ^ N ≡ 3 [MOD N] := by
    apply (ZMod.natCast_eq_natCast_iff (3 ^ N) 3 N).mp
    exact_mod_cast hcard
  have hs := sqpow_modEq N 3 e
  have hmul := (Nat.mod_modEq ((sqpow N 3 e) * 243) N).trans (hs.mul_right 243)
  have hexp : 2 ^ e + 5 = N := rfl
  calc
    (sqpow N 3 e * 243) % N ≡ 3 ^ (2 ^ e) * 243 [MOD N] := hmul
    _ = 3 ^ (2 ^ e) * 3 ^ 5 := rfl
    _ = 3 ^ (2 ^ e + 5) := by rw [← pow_add]
    _ = 3 ^ N := rfl
    _ ≡ 3 [MOD N] := hnat

theorem certAll : (List.range 3322).all cert = true := by
  decide +kernel

theorem rowcert_core (e : ℕ) (he : e ≤ 3321) (hc : e = 3 ∨ e % 6 = 5)
    (h3 : e ≠ 3) (h5 : e ≠ 5) : (mBad e || nBad e : Bool) = true := by
  have mem : e ∈ List.range 3322 := by simp; omega
  have h := List.all_eq_true.mp certAll e mem
  have hc5 : e % 6 = 5 := by
    rcases hc with hcc | hcc
    · omega
    · exact hcc
  simp [cert, hc5, h3, h5] at h
  simpa only [Bool.or_eq_true] using h

end OMA.A174056H1

open OMA.A174056H1

theorem OMA.solution : OMA.R_oeis_a174056_R1_H1_R1.H1 := by
  intro e he hm hc hp
  by_cases h3 : e = 3
  · subst e; decide
  by_cases h5 : e = 5
  · subst e; decide
  have hr := rowcert_core e he hc h3 h5
  simp only [Bool.or_eq_true] at hr
  rcases hr with hmb | hnb
  · exact absurd hm (mBad_spec e hmb)
  · exact absurd hp (nBad_spec e hnb)
