import OMAReductions.R_oeis_a354532_R2
import Mathlib

/- A certificate for the 47-smooth exponential obstruction.
   For n from 62 through 2047, test divisibility into a fixed power
   of the primorial. For n at least 2048, smoothness would require
   an odd prime p at most 47 with p^(floor(n/60)+1) dividing 2^n+b.
   Already the first 35 powers determine an exponent class modulo
   p^34, or rule it out entirely. The kernel checks the periods,
   the residue witnesses, and the lower bound on every surviving class.
   The unbounded tail with the growing prime-power condition remains open. -/

namespace OMA.R_oeis_a354532_R2_H1_R1
open OMA.S_oeis_a354532

private theorem smoothBound (m e : ℕ) (hm : 0 < m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 47)
    (h : ∀ p : ℕ, p.Prime → p ≤ 47 → ¬ p^(e+1) ∣ m) :
    m ∣ 614889782588491410^e := by
  have tab : ∀ p : Fin 48, p.val.Prime → p.val ∣ 614889782588491410 := by
    decide +kernel
  have hc : (614889782588491410 : ℕ)^e ≠ 0 := pow_ne_zero _ (by decide)
  apply (Nat.factorization_le_iff_dvd hm.ne' hc).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ m
    · have bound := hs p hp hd
      have dv : p ∣ 614889782588491410 := tab ⟨p, Nat.lt_succ_of_le bound⟩ hp
      have lower : e ≤ ((614889782588491410 : ℕ)^e).factorization p :=
        (hp.pow_dvd_iff_le_factorization hc).mp (pow_dvd_pow_of_dvd dv e)
      have upper : m.factorization p ≤ e := by
        apply Nat.le_of_not_lt
        intro he
        exact h p hp bound ((hp.pow_dvd_iff_le_factorization hm.ne').mpr he)
      exact le_trans upper lower
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _


private theorem checkSmallBlock (L k : ℕ)
    (h : (List.range k).all (fun i =>
      [21, 29, 45].all (fun b => decide (614889782588491410^2048 % (2^(L+i)+b) ≠ 0))) = true) :
    ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → L ≤ n → n < L+k → ¬ (2^n+b) ∣ 614889782588491410^2048 := by
  intro n b hb hlo hhi
  have hi : n - L ∈ List.range k := List.mem_range.mpr (by omega)
  have hb' : b ∈ [21, 29, 45] := by simpa using hb
  have hn := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h _ hi) b hb')
  rw [Nat.add_sub_of_le hlo] at hn
  exact fun hd => hn (Nat.mod_eq_zero_of_dvd hd)

private theorem joinSmallBlocks {L M U : ℕ} (x : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → L ≤ n → n < M → ¬ (2^n+b) ∣ 614889782588491410^2048)
    (y : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → M ≤ n → n < U → ¬ (2^n+b) ∣ 614889782588491410^2048) :
    ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → L ≤ n → n < U → ¬ (2^n+b) ∣ 614889782588491410^2048 := by
  intro n b hb hlo hhi
  rcases Nat.lt_or_ge n M with h | h
  · exact x n b hb hlo h
  · exact y n b hb h hhi

private theorem smallBlock0 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 62 ≤ n → n < 128 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 62 66 (by decide +kernel)

private theorem smallBlock1 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 128 ≤ n → n < 256 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 128 128 (by decide +kernel)

private theorem smallBlock2 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 256 ≤ n → n < 384 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 256 128 (by decide +kernel)

private theorem smallBlock3 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 384 ≤ n → n < 512 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 384 128 (by decide +kernel)

private theorem smallBlock4 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 512 ≤ n → n < 640 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 512 128 (by decide +kernel)

private theorem smallBlock5 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 640 ≤ n → n < 768 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 640 128 (by decide +kernel)

private theorem smallBlock6 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 768 ≤ n → n < 896 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 768 128 (by decide +kernel)

private theorem smallBlock7 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 896 ≤ n → n < 1024 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 896 128 (by decide +kernel)

private theorem smallBlock8 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1024 ≤ n → n < 1152 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1024 128 (by decide +kernel)

private theorem smallBlock9 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1152 ≤ n → n < 1280 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1152 128 (by decide +kernel)

private theorem smallBlock10 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1280 ≤ n → n < 1408 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1280 128 (by decide +kernel)

private theorem smallBlock11 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1408 ≤ n → n < 1536 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1408 128 (by decide +kernel)

private theorem smallBlock12 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1536 ≤ n → n < 1664 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1536 128 (by decide +kernel)

private theorem smallBlock13 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1664 ≤ n → n < 1792 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1664 128 (by decide +kernel)

private theorem smallBlock14 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1792 ≤ n → n < 1920 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1792 128 (by decide +kernel)

private theorem smallBlock15 : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 1920 ≤ n → n < 2048 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  checkSmallBlock 1920 128 (by decide +kernel)

private theorem checkedRange : ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) → 62 ≤ n → n < 2048 → ¬ (2^n+b) ∣ 614889782588491410^2048 :=
  (joinSmallBlocks (joinSmallBlocks (joinSmallBlocks (joinSmallBlocks smallBlock0 smallBlock1) (joinSmallBlocks smallBlock2 smallBlock3)) (joinSmallBlocks (joinSmallBlocks smallBlock4 smallBlock5) (joinSmallBlocks smallBlock6 smallBlock7))) (joinSmallBlocks (joinSmallBlocks (joinSmallBlocks smallBlock8 smallBlock9) (joinSmallBlocks smallBlock10 smallBlock11)) (joinSmallBlocks (joinSmallBlocks smallBlock12 smallBlock13) (joinSmallBlocks smallBlock14 smallBlock15))))


private theorem smallBound (n b : ℕ) (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : n < 2048)
    (hs : ∀ p : ℕ, p.Prime → p ∣ 2 ^ n + b → p ≤ 47) :
    (2 ^ n + b) ∣ 614889782588491410 ^ 2048 := by
  have hm : 0 < 2 ^ n + b := Nat.add_pos_left (Nat.pow_pos (by decide)) _
  generalize he : 2048 = e
  apply smoothBound _ _ hm hs
  intro p hp _ hd
  have hle := Nat.le_of_dvd hm hd
  have hlow : 2 ^ (e + 1) ≤ p ^ (e + 1) := Nat.pow_le_pow_left hp.two_le _
  have hu : 2 ^ n ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' : 45 < 2 ^ e :=
    Nat.lt_of_lt_of_le (by decide : 45 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.pow_succ] at hlow
  omega

private theorem largePower (n b : ℕ) (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 2048 ≤ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ 2 ^ n + b → p ≤ 47) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ 47 ∧ p ^ (n / 60 + 1) ∣ 2 ^ n + b := by
  have hm : 0 < 2 ^ n + b := Nat.add_pos_left (Nat.pow_pos (by decide)) _
  by_contra h
  have hd : 2 ^ n + b ∣ 614889782588491410 ^ (n / 60) := by
    apply smoothBound _ _ hm hs
    intro p hp hp47 hd
    have hp3 : 3 ≤ p := by
      by_contra hsmall
      have htwo : p = 2 := by have := hp.two_le; omega
      subst p
      have he : 2 ∣ 2 ^ n + b := dvd_trans (dvd_pow_self 2 (by omega : n / 60 + 1 ≠ 0)) hd
      have ht : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      omega
    exact h ⟨p, hp, hp3, hp47, hd⟩
  have hle := Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < 614889782588491410)) hd
  have hupper : 614889782588491410 ^ (n / 60) ≤ 2 ^ n := by
    calc
      _ ≤ (2 ^ 60) ^ (n / 60) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (60 * (n / 60)) := (Nat.pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  omega


private theorem rootBound (p b n r : ℕ) (hp : p.Prime)
    (hper : 2^((p-1)*p^34) % (p^35) = 1)
    (hsmall : 2^((p-1)*p^33) % (p^35) ≠ 1)
    (hr : (2^r+b) % (p^35) = 0) (hn : p^35 ∣ 2^n+b) :
    r % (p^34) ≤ n := by
  let x : ZMod (p^35) := 2
  have castPow (i : ℕ) : x^i = 1 ↔ 2^i % (p^35) = 1 := by
    have hp35 : 1 < p^35 := one_lt_pow₀ hp.one_lt (by decide)
    have heq := ZMod.natCast_eq_natCast_iff' (2^i) 1 (p^35)
    rw [Nat.mod_eq_of_lt hp35, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at heq
    exact heq
  have hd : orderOf x ∣ (p-1)*p^34 := orderOf_dvd_iff_pow_eq_one.mpr ((castPow _).mpr hper)
  have hf : IsOfFinOrder x := orderOf_pos_iff.mp
    (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.pow_pos hp.pos)))
  have hd' : p^34 ∣ orderOf x := by
    obtain ⟨k, hk⟩ := hd
    have hkp : ¬ p ∣ k := by
      rintro ⟨t, ht⟩
      apply hsmall
      apply (castPow _).mp
      apply orderOf_dvd_iff_pow_eq_one.mp
      refine ⟨t, Nat.eq_of_mul_eq_mul_right hp.pos ?_⟩
      rw [show p^34 = p^33*p from pow_succ p 33, ← mul_assoc, ht, mul_comm p t,
        ← mul_assoc] at hk
      exact hk
    apply ((hp.coprime_iff_not_dvd.mpr hkp).pow_left 34).dvd_of_dvd_mul_right
    rw [← hk]
    exact dvd_mul_left _ _
  have he : x^r = x^n := by
    have he' := (ZMod.natCast_eq_natCast_iff' (2^r+b) (2^n+b) (p^35)).mpr
      (hr.trans (Nat.mod_eq_zero_of_dvd hn).symm)
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_two] at he'
    exact add_right_cancel he'
  exact le_trans ((hf.pow_eq_pow_iff_modEq.mp he).of_dvd hd').le (Nat.mod_le _ _)





private theorem powMod_eq (e m : Nat) : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) e m = 2 ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    dsimp only at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr h), ih, Nat.bit_val, Nat.pow_add, Nat.mul_comm 2 n,
      Nat.pow_mul, ← Nat.mod_mul_mod ((2 ^ n % m) ^ 2), ← Nat.pow_mod, Nat.mod_mul_mod]


private theorem noSmallRoot (p b n : ℕ) (hp : p.Prime)
    (hperiod : 2^(p-1) % p = 1)
    (h : (List.range (p-1)).all (fun i => decide ((2^i+b) % p ≠ 0)) = true)
    (hn : p^35 ∣ 2^n+b) : False := by
  have hp' : 2^(p-1) ≡ 1 [MOD p] := hperiod.trans (Nat.mod_eq_of_lt hp.one_lt).symm
  have he : 2^n ≡ 2^(n%(p-1)) [MOD p] := by
    have hpow := (hp'.pow (n/(p-1))).mul_left (2^(n%(p-1)))
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hpow
    exact hpow
  have hd : p ∣ 2^n+b := dvd_trans (dvd_pow_self p (by decide : 35 ≠ 0)) hn
  have hi : n%(p-1) ∈ List.range (p-1) :=
    List.mem_range.mpr (Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt))
  exact of_decide_eq_true (List.all_eq_true.mp h _ hi)
    (Eq.trans (he.add_right b).symm (Nat.mod_eq_zero_of_dvd hd))

private theorem checkedRoot (p b n r : ℕ) (hp : p.Prime)
    (hn : p^35 ∣ 2^n+b)
    (hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((p-1)*p^34) (p^35) = 1)
    (hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((p-1)*p^33) (p^35) ≠ 1)
    (hr : ((fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) r (p^35)+b) % (p^35) = 0)
    (hl : 1000000000000000 ≤ r % (p^34)) : 1000000000000000 ≤ n := by
  rw [powMod_eq] at hper hsmall hr
  rw [Nat.mod_add_mod] at hr
  exact hl.trans (rootBound p b n r hp hper hsmall hr hn)

private theorem rowBound3 (b n : ℕ) (hp : Nat.Prime 3)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 3^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((3-1)*3^34) (3^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((3-1)*3^33) (3^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact (noSmallRoot 3 21 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 3 29 n 5190796992069172 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 3 45 n hp (by decide +kernel) (by decide +kernel) hn).elim

private theorem rowBound5 (b n : ℕ) (hp : Nat.Prime 5)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 5^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((5-1)*5^34) (5^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((5-1)*5^33) (5^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 5 21 n 1316285976341640406611342 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 5 29 n 1646505024268007382681412 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 5 45 n hp (by decide +kernel) (by decide +kernel) hn).elim

private theorem rowBound7 (b n : ℕ) (hp : Nat.Prime 7)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 7^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((7-1)*7^34) (7^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((7-1)*7^33) (7^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact (noSmallRoot 7 21 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact (noSmallRoot 7 29 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 7 45 n 91164724355732995317161540801 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound11 (b n : ℕ) (hp : Nat.Prime 11)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 11^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((11-1)*11^34) (11^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((11-1)*11^33) (11^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 11 21 n 1728070897277755464044636831016974660 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 11 29 n 1132277668398289933808598972058390252 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 11 45 n 2026302257359290926853735028870279175 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound13 (b n : ℕ) (hp : Nat.Prime 13)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 13^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((13-1)*13^34) (13^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((13-1)*13^33) (13^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 13 21 n 568340513996295408226727611314611118921 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 13 29 n 347936965424125563703993139670417546358 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 13 45 n 443603476398897414013582499862460686611 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound17 (b n : ℕ) (hp : Nat.Prime 17)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 17^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((17-1)*17^34) (17^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((17-1)*17^33) (17^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 17 21 n 1290378432560911388666597647389024438679870 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 17 29 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact (noSmallRoot 17 45 n hp (by decide +kernel) (by decide +kernel) hn).elim

private theorem rowBound19 (b n : ℕ) (hp : Nat.Prime 19)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 19^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((19-1)*19^34) (19^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((19-1)*19^33) (19^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 19 21 n 235588196468327061879929631293095314430685188 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 19 29 n 533415933897808879744507398927358436993828000 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 19 45 n 373000181082459599030621823811413810987986175 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound23 (b n : ℕ) (hp : Nat.Prime 23)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 23^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((23-1)*23^34) (23^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((23-1)*23^33) (23^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 23 21 n 34109102971080512402062626738363789537911608982 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 23 29 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 23 45 n 42995220590814698665323051543749149997805190835 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound29 (b n : ℕ) (hp : Nat.Prime 29)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 29^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((29-1)*29^34) (29^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((29-1)*29^33) (29^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 29 21 n 1054870075703914712168220097954354394662710314378347 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 29 29 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 29 45 n 1046710675482738147975847367337338364015950555814030 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound31 (b n : ℕ) (hp : Nat.Prime 31)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 31^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((31-1)*31^34) (31^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((31-1)*31^33) (31^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact (noSmallRoot 31 21 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 31 29 n 28442336292599615137748294074660184605225263378531 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 31 45 n hp (by decide +kernel) (by decide +kernel) hn).elim

private theorem rowBound37 (b n : ℕ) (hp : Nat.Prime 37)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 37^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((37-1)*37^34) (37^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((37-1)*37^33) (37^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 37 21 n 5153591946162824628905933654359084350637736134023850768 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 37 29 n 2035947962176418320194609526965074024103895069938574659 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 37 45 n 6716919381029722355515425832262219541961599712388901681 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound41 (b n : ℕ) (hp : Nat.Prime 41)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 41^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((41-1)*41^34) (41^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((41-1)*41^33) (41^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 41 21 n 13274705290305174627888579742966583018822590184996078569 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 41 29 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 41 45 n 78472487048241097317325351126931674512425996165552029992 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound43 (b n : ℕ) (hp : Nat.Prime 43)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 43^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((43-1)*43^34) (43^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((43-1)*43^33) (43^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact checkedRoot 43 21 n 44521047057176633000945069509463852843340758237542776387 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact (noSmallRoot 43 29 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 43 45 n 276716958741528555553619693570990933529109199725328459304 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem rowBound47 (b n : ℕ) (hp : Nat.Prime 47)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : 47^35 ∣ 2^n+b) :
    1000000000000000 ≤ n := by
  have hper : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((47-1)*47^34) (47^35) = 1 := by decide +kernel
  have hsmall : (fun (e m : Nat) =>   Nat.binaryRec (motive := fun _ => Nat) (1 % m)     (fun b _ x => (x ^ 2 * 2 ^ (Bool.toNat b)) % m) e) ((47-1)*47^33) (47^35) ≠ 1 := by decide +kernel
  rcases hb with rfl | rfl | rfl
  · exact (noSmallRoot 47 21 n hp (by decide +kernel) (by decide +kernel) hn).elim
  · exact checkedRoot 47 29 n 15214846138436632322735581685186083165701644411226791356157 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)
  · exact checkedRoot 47 45 n 5337537889420630640358436765757491834256135685140082807249 hp hn hper hsmall
      (by decide +kernel) (by decide +kernel)

private theorem tableBound (p b n : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hu : p ≤ 47)
    (hb : b = 21 ∨ b = 29 ∨ b = 45) (hn : p^35 ∣ 2^n+b) : 1000000000000000 ≤ n := by
  have tab : ∀ i : Fin 48, i.val.Prime → 3 ≤ i.val →
      i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨ i.val = 43 ∨ i.val = 47 := by
    decide +kernel
  have h : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 :=
    tab ⟨p, Nat.lt_succ_of_le hu⟩ hp hp3
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowBound3 b n hp hb hn
  · exact rowBound5 b n hp hb hn
  · exact rowBound7 b n hp hb hn
  · exact rowBound11 b n hp hb hn
  · exact rowBound13 b n hp hb hn
  · exact rowBound17 b n hp hb hn
  · exact rowBound19 b n hp hb hn
  · exact rowBound23 b n hp hb hn
  · exact rowBound29 b n hp hb hn
  · exact rowBound31 b n hp hb hn
  · exact rowBound37 b n hp hb hn
  · exact rowBound41 b n hp hb hn
  · exact rowBound43 b n hp hb hn
  · exact rowBound47 b n hp hb hn

/-- The verified interval. -/
def H1 : Prop :=
  ∀ n b : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) →
    62 ≤ n → n < 1000000000000000 → ¬ Smooth 47 (2^n+b)

/-- Only the sparse large-exponent cases may remain. -/
def H2 : Prop :=
  ∀ n b p : ℕ, (b = 21 ∨ b = 29 ∨ b = 45) →
    1000000000000000 ≤ n → p.Prime → 3 ≤ p → p ≤ 47 →
    p^(n/60+1) ∣ 2^n+b → ¬ Smooth 47 (2^n+b)

theorem H1_holds : H1 := by
  intro n b hb hl hu hs
  by_cases h : n < 2048
  · exact checkedRange n b hb hl h (smallBound n b hb h hs)
  have hh : 2048 ≤ n := by omega
  obtain ⟨p, hp, h3, h47, hd⟩ := largePower n b hb hh hs
  have hd35 : p^35 ∣ 2^n+b :=
    dvd_trans (pow_dvd_pow p (by omega : 35 ≤ n / 60 + 1)) hd
  exact (Nat.not_le_of_lt hu) (tableBound p b n hp h3 h47 hb hd35)

theorem main : H1 → H2 → OMA.R_oeis_a354532_R2.H1 := by
  intro h1 h2 n b hb hs
  by_contra hn
  have hl : 62 ≤ n := by omega
  by_cases h : n < 1000000000000000
  · exact h1 n b hb hl h hs
  have hu : 1000000000000000 ≤ n := by omega
  obtain ⟨p, hp, h3, h47, hd⟩ := largePower n b hb (by omega) hs
  exact h2 n b p hb hu hp h3 h47 hd hs


end OMA.R_oeis_a354532_R2_H1_R1
