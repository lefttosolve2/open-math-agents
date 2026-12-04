import OMAReductions.R_oeis_a281312_R1_H1_R1
import Mathlib

/-!
# oeis-a281312.R1.H1.R1.H1: the indices 5 <= t < 1024

If 2^(2^t + 3) - 1 is prime then 2^t + 3 is prime. For every t in the range other than
6, 7, 12, 15, 16, 18, 28, 30, 55, 67, 84, 228, 390, 784 the kernel computes
2^(2^t + 2) mod (2^t + 3) by repeated squaring and finds it different from 1, so 2^t + 3 is
composite by Fermat's little theorem. For t = 6, 7, 12, 15, 16, 18, 28, 30, 55, 228 a known
prime factor q of the Fermat number 2^(2^t) + 1 is checked by computing 2^(2^t) mod q.
-/

namespace A281312

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def mpow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    bif Nat.beq e 0 then 1
    else bif Nat.beq (e % 2) 1 then mpow a p f (e/2) * mpow a p f (e/2) % p * a % p
    else mpow a p f (e/2) * mpow a p f (e/2) % p

theorem mpow_spec (a p : ℕ) (hp : 1 < p) : ∀ (f e : ℕ), e < 2^f → mpow a p f e = a^e % p
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this
    simp [mpow, Nat.mod_eq_of_lt hp]
  | f+1, e, h => by
    unfold mpow
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := (beq_iff _ _).mp h0
      subst this
      simp [Nat.mod_eq_of_lt hp]
    | false =>
      have ih := mpow_spec a p hp f (e/2) (by rw [pow_succ] at h; omega)
      rw [cond_false, ih]
      cases h1 : Nat.beq (e % 2) 1 with
      | true =>
        have hodd : e % 2 = 1 := (beq_iff _ _).mp h1
        have he : e = e/2 + e/2 + 1 := by omega
        rw [cond_true]
        conv_rhs => rw [he, pow_succ, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]
      | false =>
        have hev : e % 2 ≠ 1 := fun hh => by
          rw [(beq_iff _ _).mpr hh] at h1; exact Bool.noConfusion h1
        have he : e = e/2 + e/2 := by omega
        rw [cond_false]
        conv_rhs => rw [he, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]

/-- Fermat test to base 2. -/
def comp (t : ℕ) : Bool := !(Nat.beq (mpow 2 (2 ^ t + 3) (t + 1) (2 ^ t + 2)) 1)

theorem comp_sound (t : ℕ) (ht : 2 ≤ t) (h : comp t = true) : ¬ (2 ^ t + 3).Prime := by
  intro hp
  have h2t : 4 ≤ 2 ^ t := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hlt : 2 ^ t + 2 < 2 ^ (t + 1) := by rw [pow_succ]; omega
  have hsp := mpow_spec 2 (2 ^ t + 3)
    (Nat.lt_of_lt_of_le (by norm_num : 1 < 3) (Nat.le_add_left 3 (2 ^ t))) (t + 1) (2 ^ t + 2) hlt
  have : Fact (2 ^ t + 3).Prime := ⟨hp⟩
  have h2 : (2 : ZMod (2 ^ t + 3)) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod (2 ^ t + 3)) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  have hf := ZMod.pow_card_sub_one_eq_one h2
  have hf' : ((2 ^ (2 ^ t + 2) : ℕ) : ZMod (2 ^ t + 3)) = ((1 : ℕ) : ZMod (2 ^ t + 3)) := by
    have e : 2 ^ t + 3 - 1 = 2 ^ t + 2 := by omega
    rw [e] at hf
    push_cast
    exact hf
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < 2 ^ t + 3)] at hf'
  unfold comp at h
  rw [hsp, hf'] at h
  exact absurd h (by decide)

/-- Entries (t, q, m): q divides the Fermat number 2^(2^t) + 1, and q < 2^m with m <= 2^t. -/
def FT : List (ℕ × ℕ × ℕ) := [(6, 274177, 19), (7, 59649589127497217, 56), (12, 114689, 17), (15, 1214251009, 31), (16, 825753601, 30), (18, 13631489, 24), (28, 1766730974551267606529, 71), (30, 640126220763137, 50), (55, 4179340454199820289, 62), (228, 100075322028463174917803960003016869060541080096470605049856601245089793, 236)]

def fac (t : ℕ) : Bool :=
  FT.any fun e => Nat.beq e.1 t && (decide (1 < e.2.1) && (decide (e.2.1 < 2 ^ e.2.2) &&
    (decide (e.2.2 ≤ 2 ^ t) && Nat.beq ((mpow 2 e.2.1 (t + 1) (2 ^ t) + 1) % e.2.1) 0)))

theorem fac_sound (t : ℕ) (h : fac t = true) : ¬ (2 ^ 2 ^ t + 1).Prime := by
  unfold fac at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨t', q, m⟩, -, h⟩ := h
  simp only [Bool.and_eq_true, beq_iff, decide_eq_true_eq] at h
  obtain ⟨rfl, hq1, hqm, hm, hz⟩ := h
  have hsp := mpow_spec 2 q hq1 (t' + 1) (2 ^ t')
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  rw [hsp] at hz
  have hdvd : q ∣ 2 ^ 2 ^ t' + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hq1]
    exact hz
  have hlt : q < 2 ^ 2 ^ t' + 1 :=
    lt_of_lt_of_le hqm ((Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.le_succ _))
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1 <;> omega

def ok (t : ℕ) : Bool :=
  decide (t < 5) || (decide (t = 67 ∨ t = 84 ∨ t = 390 ∨ t = 784) || (comp t || fac t))

set_option maxRecDepth 10000000 in
theorem run : (List.range 1024).all ok = true := by decide +kernel

end A281312

theorem OMA.solution : OMA.R_oeis_a281312_R1_H1_R1.H1 := by
  intro t h5 h1024 hprime
  obtain ⟨hF, hM⟩ := hprime
  have hrun := A281312.run
  rw [List.all_eq_true] at hrun
  have hok := hrun t (List.mem_range.mpr h1024)
  simp only [A281312.ok, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with h | h | h | h
  · omega
  · exact h
  · have hne : 2 ^ t + 3 ≠ 1 := by
      have : 0 < 2 ^ t := Nat.pos_of_ne_zero (by positivity)
      omega
    exact absurd (Nat.prime_of_pow_sub_one_prime hne hM).2 (A281312.comp_sound t (by omega) h)
  · exact absurd hF (A281312.fac_sound t h)
