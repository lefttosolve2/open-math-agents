import OMAReductions.R_oeis_a397519_R1

/-!
A large positive multiple of 2^K displays a zero in every column below K.
When the greedy rule selects it, every smaller candidate displaying only a
subset of those zeros must already have been used. Thus unbounded divisibility
among the positive terms suffices; the multiples need not be powers of two.
-/
namespace OMA.R_oeis_a397519_R1_H1_R1
open OMA.S_oeis_a397519

/-- Positive terms with arbitrarily many trailing zero bits. -/
def H1 : Prop := ∀ a : ℕ → ℕ, (∀ n, IsLeast {v : ℕ | Eligible a n v} (a n)) →
  ∀ K : ℕ, ∃ t, 0 < a t ∧ 2^K ∣ a t

/-- All smaller values up to 2^K precede a positive multiple of 2^K. -/
def H2 : Prop := ∀ a : ℕ → ℕ, (∀ n, IsLeast {v : ℕ | Eligible a n v} (a n)) →
  ∀ n K : ℕ, 0 < K → 0 < a n → 2^K ∣ a n →
    ∀ v ≤ 2^K, v < a n → ∃ r < n, a r = v

/-- The first positive multiple, whenever it occurs, is the power itself. -/
lemma first_multiple (prefixes : H2) {a : ℕ → ℕ}
    (ha : ∀ n, IsLeast {v : ℕ | Eligible a n v} (a n))
    {n K : ℕ} (hK : 0<K) (hp : 0<a n) (hd : 2^K ∣ a n)
    (first : ∀ r < n, 0 < a r → ¬ 2^K ∣ a r) : a n = 2^K := by
  by_contra ne
  have strict := lt_of_le_of_ne (Nat.le_of_dvd hp hd) (Ne.symm ne)
  obtain ⟨r,hr,e⟩ := prefixes a ha n K hK hp hd _ le_rfl strict
  exact first r hr (e ▸ pow_pos (by decide) _) (e ▸ dvd_rfl)

/-- Recurrent compatibility in the parent also forces unbounded divisibility. -/
lemma necessary (parent : OMA.R_oeis_a397519_R1.H1) : H1 := by
  intro a ha K
  suffices hit : ∃ n, a n = 2^K by
    obtain ⟨n,hn⟩ := hit
    exact ⟨n,hn ▸ pow_pos (by decide) _,hn ▸ dvd_rfl⟩
  by_contra! missing
  have inj : Function.Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact False.elim ((ha j).1.1 i lt eq)
    · exact same
    · exact False.elim ((ha i).1.1 j gt eq.symm)
  have finite := (Set.finite_Iic (2^K : ℕ)).preimage inj.injOn
  obtain ⟨N,hN⟩ := finite.bddAbove
  obtain ⟨n,late,safe⟩ := parent a ha K (N+1)
  have elig : Eligible a n (2^K) := ⟨fun r _ => missing r,safe⟩
  have bound : n ≤ N := hN ((ha n).2 elig)
  omega

lemma onto_of_trailing (grow : H1) (prefixes : H2) {a : ℕ → ℕ}
    (ha : ∀ n, IsLeast {v : ℕ | Eligible a n v} (a n)) : Function.Surjective a := by
  intro v
  obtain ⟨n,hp,hd⟩ := grow a ha (v+1)
  have bound := Nat.le_of_dvd hp hd
  have lt : v < 2^(v+1) := lt_trans (Nat.lt_succ_self v) Nat.lt_two_pow_self
  obtain ⟨r,_,hr⟩ := prefixes a ha n (v+1) (by omega) hp hd v lt.le (lt_of_lt_of_le lt bound)
  exact ⟨r,hr⟩

theorem main : H1 → H2 → OMA.R_oeis_a397519_R1.H1 := by
  intro grow prefixes a ha k N
  let K := k + 1 + ∑ t ∈ Finset.range N, a t
  obtain ⟨n,hn⟩ := onto_of_trailing grow prefixes ha (2^K)
  have big : K < 2^K := Nat.lt_two_pow_self
  have late : N ≤ n := by
    by_contra! early
    have low := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr early)
    rw [hn] at low
    dsimp [K] at big
    dsimp [K] at low
    omega
  refine ⟨n,late,?_⟩
  intro r hr i j hi hj
  apply (ha n).1.2 r hr i j hi
  rw [hn]
  obtain ⟨le,b⟩ := hj
  rw [Nat.log2_two_pow] at le
  have jk : j < K := by dsimp [K]; omega
  exact ⟨by rw [Nat.log2_two_pow]; omega,Nat.testBit_two_pow_of_ne (by omega)⟩

end OMA.R_oeis_a397519_R1_H1_R1
