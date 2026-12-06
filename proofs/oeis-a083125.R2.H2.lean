import OMAReductions.R_oeis_a083125_R2
import Mathlib

/-!
# Step H2 of reduction oeis-a083125.R2

Write `k = 2^e c` or `k = 5^e c` with `c` coprime to `10`, so `k · 10^d ∣ 10^E c` for
`E = e + d`. Let `w` be the decimal digits of `k` (least significant first), `n = |w|`, and
`L = φ(c) (2n + E)`. The block `b = w ++ 0^(L - 2n) ++ reverse w` is a palindrome of length `L`
whose last digit is `k mod 10 ≠ 0`, so the number `P` whose digits are `m` copies of `b` is a
palindrome. Its lowest `L - n ≥ E` digits read `k`, so `P ≡ k (mod 10^E)`; since
`10^L ≡ 1 (mod c)`, `P ≡ m · b ≡ 0 ≡ k (mod c)` when `c ∣ m`. Hence `P ≡ k (mod k · 10^d)`, so
`P = k x` with `x ≡ 1 (mod 10^d)`, and `x` is large once `m` is.
-/

namespace OMA.P_oeis_a083125_R2_H2

open OMA.S_oeis_a083125

theorem split (k d : ℕ) (hk : 0 < k) (h10 : ¬ 10 ∣ k) :
    ∃ c E : ℕ, Nat.Coprime 10 c ∧ c ∣ k ∧ k * 10 ^ d ∣ 10 ^ E * c := by
  by_cases h2 : 2 ∣ k
  · have h5 : ¬ 5 ∣ k := fun h5 => h10 (by
      have hc : Nat.Coprime 2 5 := by norm_num
      simpa using hc.mul_dvd_of_dvd_of_dvd h2 h5)
    obtain ⟨e, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' 2 (by norm_num)
    have hc5 : ¬ 5 ∣ c := fun h => h5 (dvd_mul_of_dvd_right h _)
    refine ⟨c, e + d, ?_, dvd_mul_left _ _, ⟨5 ^ e, ?_⟩⟩
    · have h2c : Nat.Coprime 2 c := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hc
      have h5c : Nat.Coprime 5 c := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hc5
      have h := Nat.Coprime.mul h2c h5c
      rwa [show (2 : ℕ) * 5 = 10 by norm_num] at h
    · have e10 : (10 : ℕ) ^ e = 2 ^ e * 5 ^ e := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      rw [pow_add, e10]
      ring
  · obtain ⟨e, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' 5 (by norm_num)
    have hc2 : ¬ 2 ∣ c := fun h => h2 (dvd_mul_of_dvd_right h _)
    refine ⟨c, e + d, ?_, dvd_mul_left _ _, ⟨2 ^ e, ?_⟩⟩
    · have h2c : Nat.Coprime 2 c := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hc2
      have h5c : Nat.Coprime 5 c := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hc
      have h := Nat.Coprime.mul h2c h5c
      rwa [show (2 : ℕ) * 5 = 10 by norm_num] at h
    · have e10 : (10 : ℕ) ^ e = 2 ^ e * 5 ^ e := by
        rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      rw [pow_add, e10]
      ring

/-- `m` copies of the digit block `b`. -/
def rep (b : List ℕ) (m : ℕ) : List ℕ := (List.replicate m b).flatten

theorem rep_succ (b : List ℕ) (m : ℕ) : rep b (m + 1) = rep b m ++ b := by
  simp [rep, List.replicate_succ']

theorem rep_length (b : List ℕ) (m : ℕ) : (rep b m).length = b.length * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep_succ, List.length_append, ih]; ring

theorem rep_reverse (b : List ℕ) (hb : b.reverse = b) (m : ℕ) :
    (rep b m).reverse = rep b m := by
  simp [rep, List.reverse_flatten, List.map_replicate, hb]

theorem rep_ofDigits (b : List ℕ) (m : ℕ) :
    Nat.ofDigits 10 (rep b (m + 1)) =
      Nat.ofDigits 10 (rep b m) + 10 ^ (b.length * m) * Nat.ofDigits 10 b := by
  rw [rep_succ, Nat.ofDigits_append, rep_length]

theorem rep_digits (b : List ℕ) (hlt : ∀ x ∈ b, x < 10) (hne : b ≠ [])
    (hl : b.getLast hne ≠ 0) (m : ℕ) :
    Nat.digits 10 (Nat.ofDigits 10 (rep b m)) = rep b m := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro x hx
    simp only [rep, List.mem_flatten, List.mem_replicate] at hx
    obtain ⟨l, ⟨_, rfl⟩, hx⟩ := hx
    exact hlt x hx
  · intro h
    cases m with
    | zero => exact (h rfl).elim
    | succ m' =>
      have key : ∀ (L : List ℕ) (hL : L ≠ []), L = rep b m' ++ b → L.getLast hL ≠ 0 := by
        intro L hL hLe
        subst hLe
        rw [List.getLast_append_of_ne_nil _ hne]
        exact hl
      exact key _ h (rep_succ b m')

end OMA.P_oeis_a083125_R2_H2

open OMA.P_oeis_a083125_R2_H2 in
theorem OMA.solution : OMA.R_oeis_a083125_R2.H2 := by
  intro k hk h10 d hd B
  obtain ⟨c, E, hc10, hck, hdiv⟩ := split k d hk h10
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hck hk
  have hk10 : k % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
  have hw0 : Nat.digits 10 k = k % 10 :: Nat.digits 10 (k / 10) :=
    Nat.digits_def' (by norm_num) hk
  obtain ⟨n, hn⟩ : ∃ n, n = (Nat.digits 10 k).length := ⟨_, rfl⟩
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.totient c * (2 * n + E) := ⟨_, rfl⟩
  have hL2 : 2 * n + E ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left _ hφ
  obtain ⟨z, hz⟩ : ∃ z, z = L - 2 * n := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : List ℕ,
      b = Nat.digits 10 k ++ List.replicate z 0 ++ (Nat.digits 10 k).reverse := ⟨_, rfl⟩
  have hblen : b.length = L := by
    rw [hb]; simp only [List.length_append, List.length_replicate, List.length_reverse]; omega
  have hbrev : b.reverse = b := by
    rw [hb]; simp [List.reverse_append, List.append_assoc]
  have hblt : ∀ x ∈ b, x < 10 := by
    intro x hx
    rw [hb] at hx
    simp only [List.mem_append, List.mem_replicate, List.mem_reverse] at hx
    rcases hx with (hx | ⟨_, rfl⟩) | hx
    · exact Nat.digits_lt_base (by norm_num) hx
    · norm_num
    · exact Nat.digits_lt_base (by norm_num) hx
  have hbne : b ≠ [] := by rw [hb, hw0]; simp
  have hblast : b.getLast hbne ≠ 0 := by
    have key : ∀ (l : List ℕ) (hl : l ≠ []), l = b → l.getLast hl ≠ 0 := by
      intro l hl hlb
      rw [hb, hw0] at hlb
      subst hlb
      simp [hk10]
    exact key b hbne rfl
  -- the value of one block
  obtain ⟨V, hVdef⟩ : ∃ V, V = Nat.ofDigits 10 b := ⟨_, rfl⟩
  have hV : V = k + 10 ^ (n + z) * Nat.ofDigits 10 (Nat.digits 10 k).reverse := by
    rw [hVdef, hb, Nat.ofDigits_append, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits,
      List.length_append, List.length_replicate, ← hn]
  have hV1 : 1 ≤ V := by rw [hV]; omega
  -- residues modulo c
  have h10L : 10 ^ L ≡ 1 [MOD c] := by
    rw [hL, pow_mul]
    simpa using (Nat.ModEq.pow_totient hc10).pow (2 * n + E)
  have hPc : ∀ m, Nat.ofDigits 10 (rep b m) ≡ m * V [MOD c] := by
    intro m
    induction m with
    | zero => simp [rep, Nat.ModEq]
    | succ m ih =>
      rw [rep_ofDigits, hblen, pow_mul, ← hVdef]
      have h1 : (10 ^ L) ^ m * V ≡ 1 ^ m * V [MOD c] := (h10L.pow m).mul_right V
      rw [one_pow, one_mul] at h1
      have h2 := ih.add h1
      rwa [show (m + 1) * V = m * V + V by ring]
  -- residues modulo 10 ^ E
  have hPk : ∀ m, Nat.ofDigits 10 (rep b (m + 1)) % 10 ^ E = k % 10 ^ E := by
    intro m
    induction m with
    | zero =>
      rw [rep_ofDigits]
      simp only [rep, List.replicate_zero, List.flatten_nil, Nat.ofDigits_nil, mul_zero,
        pow_zero, one_mul, zero_add]
      rw [← hVdef, hV]
      obtain ⟨t, ht⟩ : 10 ^ E ∣ 10 ^ (n + z) := pow_dvd_pow 10 (by omega)
      rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
    | succ m ih =>
      rw [rep_ofDigits, hblen]
      obtain ⟨t, ht⟩ : 10 ^ E ∣ 10 ^ (L * (m + 1)) :=
        pow_dvd_pow 10 (le_trans (by omega : E ≤ L) (Nat.le_mul_of_pos_right L (by omega)))
      rw [ht, mul_assoc, Nat.add_mul_mod_self_left, ih]
  have hPge : ∀ m, m ≤ Nat.ofDigits 10 (rep b m) := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [rep_ofDigits, ← hVdef]
      have : 0 < 10 ^ (b.length * m) * V := Nat.mul_pos (by positivity) (by omega)
      omega
  -- the chosen palindrome
  obtain ⟨M, hM⟩ : ∃ M, M = c * k * (B + 1) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.mul_pos (Nat.mul_pos hc0 hk) (Nat.succ_pos B)
  obtain ⟨P, hP⟩ : ∃ P, P = Nat.ofDigits 10 (rep b M) := ⟨_, rfl⟩
  have hPE : P ≡ k [MOD 10 ^ E] := by
    have := hPk (M - 1)
    rwa [show M - 1 + 1 = M by omega, ← hP] at this
  have hPc' : P ≡ k [MOD c] := by
    have h1 := hPc M
    rw [← hP] at h1
    have h2 : M * V ≡ 0 [MOD c] := by
      rw [hM, mul_assoc, mul_assoc]
      exact (Nat.modEq_zero_iff_dvd).2 (dvd_mul_right _ _)
    have h3 : k ≡ 0 [MOD c] := (Nat.modEq_zero_iff_dvd).2 hck
    exact (h1.trans h2).trans h3.symm
  have hPmod : P ≡ k [MOD 10 ^ E * c] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left E hc10)).1 ⟨hPE, hPc'⟩
  have hPmod' : P ≡ k [MOD k * 10 ^ d] := Nat.ModEq.of_dvd hdiv hPmod
  have hMP : M ≤ P := by rw [hP]; exact hPge M
  have hkM : k * (B + 1) ≤ M := by
    rw [hM, mul_assoc]; exact Nat.le_mul_of_pos_left _ hc0
  have hkP : k ≤ P := by nlinarith
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hkP).1 hPmod'.symm
  refine ⟨1 + 10 ^ d * t, ?_, ?_, ?_⟩
  · have hxk : (1 + 10 ^ d * t) * k = P := by
      have : P = k + k * 10 ^ d * t := by omega
      rw [this]; ring
    by_contra hle
    push Not at hle
    have : (1 + 10 ^ d * t) * k ≤ B * k := Nat.mul_le_mul_right k hle
    nlinarith
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.one_lt_pow hd.ne' (by norm_num))
  · have hxk : (1 + 10 ^ d * t) * k = P := by
      have : P = k + k * 10 ^ d * t := by omega
      rw [this]; ring
    rw [OMA.S_oeis_a083125.IsPalindrome, hxk, hP, rep_digits b hblt hbne hblast M, rep_reverse b hbrev M]
