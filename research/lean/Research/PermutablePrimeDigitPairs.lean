import Research.PermutablePrimeLengths
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Slinko, *Absolute Primes*, Theorem 3, https://arxiv.org/abs/1811.08613.
Six of the twelve ordered near-repdigit patterns admit composite placements
when the number of digits is a multiple of six. -/

namespace PrimePositions

private theorem position_perm (i j a b : ℕ) :
    (List.replicate i a ++ b :: List.replicate j a).Perm (b :: List.replicate (i+j) a) := by
  rw [List.replicate_add]
  exact List.perm_middle

private theorem nines (k : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate k 9) + 1 = 10^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    ring

private theorem replacement (i j b : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate i 9 ++ b :: List.replicate j 9)
      + 9 * 10^i + 1 = 10^(i+j+1) + b * 10^i := by
  rw [← nines (i+j+1), show i+j+1 = i+(j+1) by omega, List.replicate_add,
    List.replicate_succ, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_cons,
    Nat.ofDigits_cons, List.length_replicate]
  ring

private theorem digit_sum_obstruction {k a b : ℕ} (hk : 3 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hlen : 3 ∣ k+1) (hab : a % 3 = b % 3) :
    ¬(Nat.ofDigits (α := ℕ) 10 (b :: List.replicate k a)).Prime := by
  let l := b :: List.replicate k a
  have hsum : l.sum = b+k*a := by simp [l,List.sum_replicate]
  have hmod : b+k*a ≡ a+k*a [MOD 3] := (show b ≡ a [MOD 3] from hab.symm).add_right _
  have hd : 3 ∣ a+k*a := by rw [show a+k*a = (k+1)*a by ring]; exact dvd_mul_of_dvd_left hlen _
  have hdiv : 3 ∣ Nat.ofDigits (α := ℕ) 10 l := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.ofDigits_mod 10 3, show 10%3=1 by decide,
      Nat.ofDigits_one, hsum,hmod,Nat.mod_eq_zero_of_dvd hd]
  have hgt := Nat.sum_le_ofDigits (p:=10) l (by decide)
  rw [hsum] at hgt
  have hm := Nat.le_mul_of_pos_right k ha
  have hsumgt : 3 < b+k*a := by omega
  exact Nat.not_prime_of_dvd_of_lt hdiv (by decide) (lt_of_lt_of_le hsumgt hgt)

private theorem blocked_nine_one {k : ℕ} (hk : 3 ≤ k) (hlen : 2 ∣ k+1)
    (hperm : ∀ l : List ℕ, l.Perm (1 :: List.replicate k 9) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  obtain ⟨s,hs⟩ := hlen
  have spos : 1 ≤ s := by omega
  let t := 10^s
  let u := t-3
  have ht : 10 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 10) spos
  have hu : t = u+3 := by dsimp [u]; omega
  let x := Nat.ofDigits (α := ℕ) 10 (1 :: List.replicate k 9)
  have hx := replacement 0 k 1
  have xp := hperm _ (List.Perm.refl _)
  change x.Prime at xp
  have he : x+9 = t^2 := by
    rw [show 0+k+1=2*s by omega, mul_comm 2 s,pow_mul] at hx
    simpa [x,t] using hx
  have hf : x = u*(u+6) := by
    rw [hu] at he
    nlinarith only [he]
  rw [hf] at xp
  exact Nat.not_prime_mul (by omega) (by omega) xp

private theorem blocked_nine_seven {k : ℕ} (hk : 3 ≤ k) (hlen : 3 ∣ k+1)
    (hperm : ∀ l : List ℕ, l.Perm (7 :: List.replicate k 9) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    False := by
  obtain ⟨s,hs⟩ := hlen
  have spos : 1 ≤ s := by omega
  let t := 10^s
  let u := t-2
  have ht : 10 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 10) spos
  have hu : t = u+2 := by dsimp [u]; omega
  let l := List.replicate s 9 ++ 7 :: List.replicate (k-s) 9
  let x := Nat.ofDigits (α := ℕ) 10 l
  have hi : s+(k-s)=k := by omega
  have hp := position_perm s (k-s) 9 7
  rw [hi] at hp
  have xp : x.Prime := hperm _ hp
  have hx := replacement s (k-s) 7
  rw [hi,hs,mul_comm 3 s,pow_mul] at hx
  change x+9*t+1 = t^3+7*t at hx
  rw [hu] at hx
  have hf : x = (u+3)*(u^2+3*u+1) := by nlinarith only [hx]
  rw [hf] at xp
  exact Nat.not_prime_mul (by omega) (by omega) xp

/-- The only possible ordered pairs (common digit, exceptional digit)
for a permutable near-repdigit of length at least four divisible by six. -/
theorem surviving_digit_pairs {k a b : ℕ} (hk : 3 ≤ k) (hlen : 6 ∣ k+1)
    (ha : a ∈ ([1,3,7,9] : List ℕ)) (hb : b ∈ ([1,3,7,9] : List ℕ)) (hne : a ≠ b)
    (hperm : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    (a,b) ∈ ([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℕ × ℕ)) := by
  have h2 := dvd_trans (by decide : 2 ∣ 6) hlen
  have h3 := dvd_trans (by decide : 3 ∣ 6) hlen
  have pos : ∀ x ∈ ([1,3,7,9] : List ℕ), 0 < x := by decide
  have hmod : a%3 ≠ b%3 := fun e =>
    digit_sum_obstruction hk (pos _ ha) (pos _ hb) h3 e (hperm _ (List.Perm.refl _))
  have h91 : a = 9 → b = 1 → False := by rintro rfl rfl; exact blocked_nine_one hk h2 hperm
  have h97 : a = 9 → b = 7 → False := by rintro rfl rfl; exact blocked_nine_seven hk h3 hperm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> norm_num at *

/-- For a nonrepunit satisfying the decimal digit-shape theorem, the ordered
pair is one of six and the length is divisible by the full 526-digit divisor. -/
theorem near_repdigit_patterns {p : ℕ} (hp : 991 < p)
    (permutable : ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits (α := ℕ) 10 l).Prime)
    (digits : ∀ x ∈ Nat.digits 10 p, x ∈ ([1,3,7,9] : List ℕ))
    (shape : ∃ a : ℕ, (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count a + 1)
    (nonrepunit : ¬ ∃ k : ℕ, p = (10^k-1)/9) :
    ∃ k a b : ℕ, (a,b) ∈ ([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℕ × ℕ)) ∧
      (Nat.digits 10 p).Perm (b :: List.replicate k a) ∧ lengthDivisor ∣ k+1 ∧ 10^525 < k+1 := by
  obtain ⟨k,a,b,ad,bd,hne,hp',hdiv,_⟩ :=
    (near_repdigit_alternative hp permutable digits shape).resolve_left nonrepunit
  have h6 := dvd_trans (show 6 ∣ lengthDivisor by rw [lengthDivisor_value]; decide) hdiv
  have hlo := Nat.le_of_dvd (show 0 < k+1 by omega) h6
  exact ⟨k,a,b,surviving_digit_pairs (by omega) h6 ad bd hne
    (fun l hl => permutable l (hl.trans hp'.symm)),hp',hdiv,
    lt_of_lt_of_le lengthDivisor_ge (Nat.le_of_dvd (by omega) hdiv)⟩

end PrimePositions

#print axioms PrimePositions.surviving_digit_pairs
#print axioms PrimePositions.near_repdigit_patterns
