import OMAReductions.R_oeis_a109925_R1
-- Up to 4200 the only n > 2 with n - 2^r prime for all 2 <= 2^r < n are 4, 7, 15, 21, 45,
-- 75, 105: for every other n the kernel finds an r with n - 2^r not prime, using an exact
-- primality test (one gcd against a factorial, `isP_iff`).

namespace A109925Fin
open OMA.S_oeis_a109925

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)


def bad (n : ℕ) : Bool :=
  (List.range 13).any (fun r => Nat.ble 1 r && (Nat.blt (2^r) n && !(isP (n - 2^r))))

def okAll : Bool :=
  (List.range 4201).all (fun n => Nat.ble n 2 || ([4, 7, 15, 21, 45, 75, 105].contains n || bad n))

set_option maxRecDepth 10000000 in
theorem okAll_true : okAll = true := by decide +kernel

end A109925Fin

open A109925Fin in
theorem OMA.solution : OMA.R_oeis_a109925_R1.H1 := by
  intro n hn hle
  obtain ⟨h2, hall⟩ := hn
  have h := okAll_true
  unfold okAll at h
  rw [List.all_eq_true] at h
  have hn' := h n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true] at hn'
  rcases hn' with hn' | hn' | hn'
  · have := Nat.le_of_ble_eq_true hn'
    omega
  · have hmem : n ∈ [4, 7, 15, 21, 45, 75, 105] := List.contains_iff_mem.mp hn'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hmem
  · exfalso
    unfold bad at hn'
    rw [List.any_eq_true] at hn'
    obtain ⟨r, _, hr⟩ := hn'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hp := hall r (Nat.le_of_ble_eq_true hr1) ((blt_iff _ _).mp hr2)
    have hsub : n - 2^r ≤ n := Nat.sub_le _ _
    have := (isP_iff (n - 2^r) (by omega)).mpr hp
    rw [this] at hr3
    exact Bool.noConfusion hr3
