import OMAStatements.S_oeis_a060394
import Mathlib

open OMA.S_oeis_a060394

namespace OMA.A060394Proof

theorem exists_res (q : ℕ) (hq : q.Prime) : ∃ r : ℕ, ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + r := by
  by_cases h2 : q = 2
  · subst h2
    refine ⟨1, fun k => ?_⟩
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    have : k ^ 2 + k = k * (k + 1) := by ring
    rw [this]
    exact (Nat.even_mul_succ_self k).add_one
  · have := Fact.mk hq
    have hc : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact h2
    obtain ⟨c, hc'⟩ := FiniteField.exists_nonsquare hc
    have h4 : (4 : ZMod q) ≠ 0 := by
      intro h
      have : ((4 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have h22 : q ∣ 2 * 2 := by simpa using this
      rcases (Nat.Prime.dvd_mul hq).1 h22 with h | h <;>
        exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
    refine ⟨(((1 - c) / 4 : ZMod q)).val, fun k hk => hc' ⟨2 * k + 1, ?_⟩⟩
    have : ((k ^ 2 + k + (((1 - c) / 4 : ZMod q)).val : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hk
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    field_simp at this
    linear_combination (-1 : ZMod q) * this

def Good (p N a : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q < N → q < p → ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + a

theorem step (p N a : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hg : Good p N a) :
    ∃ a', p ∣ a' ∧ Good p (N + 1) a' := by
  by_cases hN : N.Prime ∧ N < p
  · obtain ⟨hNp, hNlt⟩ := hN
    obtain ⟨r, hr⟩ := exists_res N hNp
    have hco : Nat.Coprime (p * (N - 1).factorial) N := by
      apply Nat.Coprime.mul_left
      · exact (Nat.coprime_primes hp hNp).2 (by omega)
      · apply Nat.Coprime.symm
        rw [Nat.Prime.coprime_iff_not_dvd hNp, Nat.Prime.dvd_factorial hNp]
        have := hNp.two_le
        omega
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hco a r
    refine ⟨x, ?_, ?_⟩
    · have hpM : p ∣ p * (N - 1).factorial := dvd_mul_right _ _
      exact ((hx1.dvd_iff (hpM))).2 hpa
    · intro q hq hqN hqp k
      by_cases hqe : q = N
      · subst hqe
        have := (Nat.ModEq.add_left (k ^ 2 + k) hx2).dvd_iff (dvd_refl q)
        rw [this]; exact hr k
      · have hqlt : q < N := by omega
        have hqM : q ∣ p * (N - 1).factorial :=
          Dvd.dvd.mul_left (Nat.dvd_factorial hq.pos (by omega)) _
        have := (Nat.ModEq.add_left (k ^ 2 + k) (Nat.ModEq.of_dvd hqM hx1)).dvd_iff (dvd_refl q)
        rw [this]; exact hg q hq hqlt hqp k
  · refine ⟨a, hpa, fun q hq hqN hqp k => ?_⟩
    have : q < N := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hqN with h | h
      · exact h
      · exact absurd ⟨h ▸ hq, h ▸ hqp⟩ hN
    exact hg q hq this hqp k

theorem key (p : ℕ) (hp : p.Prime) :
    ∃ a : ℕ, 0 < a ∧ p ∣ a ∧ Good p p a := by
  have h : ∀ N, ∃ a, p ∣ a ∧ Good p N a := by
    intro N
    induction N with
    | zero => exact ⟨0, dvd_zero _, fun q _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨a, ha, hg⟩ := ih
      exact step p N a hp ha hg
  obtain ⟨a, ha, hg⟩ := h p
  refine ⟨a + p * (p - 1).factorial, ?_, ?_, ?_⟩
  · exact Nat.add_pos_right _ (Nat.mul_pos hp.pos (Nat.factorial_pos _))
  · exact dvd_add ha (dvd_mul_right _ _)
  · intro q hq hqp _ k
    have hqM : q ∣ p * (p - 1).factorial :=
      Dvd.dvd.mul_left (Nat.dvd_factorial hq.pos (by omega)) _
    have h1 : a + p * (p - 1).factorial ≡ a [MOD q] := by
      have : p * (p - 1).factorial ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).2 hqM
      simpa using Nat.ModEq.add_left a this
    have := (Nat.ModEq.add_left (k ^ 2 + k) h1).dvd_iff (dvd_refl q)
    rw [this]; exact hg q hq hqp hqp k

theorem hasLeast_of (p a : ℕ) (hp : p.Prime) (h0 : 0 < a) (hpa : p ∣ a) (hg : Good p p a) :
    hasLeastPrimeDivisor a p := by
  refine ⟨⟨hp, 0, by simpa [realizesDivisor] using And.intro h0 hpa⟩, ?_⟩
  rintro q ⟨hq, k, _, hk⟩
  by_contra hlt
  exact hg q hq (not_le.1 hlt) (not_le.1 hlt) k hk

theorem main' : ∀ n : ℕ, 1 ≤ n → ∃! k : ℕ, isTerm n k := by
  intro n _
  set p := Nat.nth Nat.Prime (n - 1) with hpdef
  have hp : p.Prime := Nat.prime_nth_prime _
  obtain ⟨a, h0, hpa, hg⟩ := key p hp
  classical
  have hex : ∃ a, hasLeastPrimeDivisor a p := ⟨a, hasLeast_of p a hp h0 hpa hg⟩
  have hm : IsLeast {a : ℕ | hasLeastPrimeDivisor a p} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun b hb => Nat.find_min' hex hb⟩
  set m := Nat.find hex
  have hj : ∃ j, realizesDivisor m p j := by
    obtain ⟨_, j, hj⟩ : p ∈ {q : ℕ | Nat.Prime q ∧ ∃ k : ℕ, realizesDivisor m q k} :=
      (Nat.find_spec hex).1
    exact ⟨j, hj⟩
  have hk : IsLeast {j : ℕ | realizesDivisor m p j} (Nat.find hj) :=
    ⟨Nat.find_spec hj, fun b hb => Nat.find_min' hj hb⟩
  refine ⟨Nat.find hj, ⟨m, hm, hk⟩, ?_⟩
  rintro k ⟨m', hm', hk'⟩
  have : m' = m := hm'.unique hm
  subst this
  exact hk'.unique hk

end OMA.A060394Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a060394.main := OMA.A060394Proof.main'
