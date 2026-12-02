import OMAReductions.R_wpc_one_way_functions_R1_H2_R1

import Mathlib

namespace OMA.RsaSqrt

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    bif e == 0 then acc else pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc)

lemma pm_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f → pm m f b e acc ≡ acc * b ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, Nat.ModEq]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp [pm, Nat.ModEq]
    · have hlt : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hrec := ih (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) hlt
      have hstep : pm m (f + 1) b e acc
          = pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) := by
        have hb : (e == 0) = false := by simpa using h0
        show (bif e == 0 then acc else _) = _
        rw [hb]; rfl
      rw [hstep]
      refine hrec.trans ?_
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, pow_zero, mul_one]
        have : ((0 : ℕ) == 1) = false := rfl
        simp only [this, cond_false]
        exact hsq.mul_left _
      · simp only [h, pow_one]
        have : ((1 : ℕ) == 1) = true := rfl
        simp only [this, cond_true]
        calc acc * b % m * (b * b % m) ^ (e / 2)
            ≡ acc * b * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
          _ = acc * ((b * b) ^ (e / 2) * b) := by ring

/-- If `N = p ^ k` with `p` prime, then `p ∣ 2 ^ N - 2`; so the gcd test rules out prime powers. -/
lemma not_prime_pow (N f : ℕ) (hN : 2 ≤ N) (hf : N < 2 ^ f)
    (hc : Nat.gcd (pm N f 2 N 1 + N - 2) N = 1) (p k : ℕ) (hp : p.Prime) (hk : N = p ^ k) :
    False := by
  have := Fact.mk hp
  have hpN : p ∣ N := by
    rcases k with _ | k
    · simp at hk; omega
    · rw [hk, pow_succ]; exact dvd_mul_left _ _
  have hr := pm_spec N f 2 N 1 hf
  rw [one_mul] at hr
  have hr' : (pm N f 2 N 1 : ZMod p) = ((2 ^ N : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (hr.of_dvd hpN)
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).2 hpN
  have h0 : ((pm N f 2 N 1 + N - 2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, hr', hN0]
    push_cast
    rw [hk, ZMod.pow_card_pow]
    ring
  have h1 : p ∣ pm N f 2 N 1 + N - 2 := (ZMod.natCast_eq_zero_iff _ p).1 h0
  have h2 : p ∣ Nat.gcd (pm N f 2 N 1 + N - 2) N := Nat.dvd_gcd h1 hpN
  rw [hc] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

lemma split (N : ℕ) (hN : 2 ≤ N) (hnp : ∀ p k : ℕ, p.Prime → N = p ^ k → False) :
    ∃ a b : ℕ, a * b = N ∧ Nat.Coprime a b ∧ 1 < a ∧ 1 < b := by
  set p := N.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hN0 : N ≠ 0 := by omega
  set k := N.factorization p
  have hd : p ^ k ∣ N := Nat.ordProj_dvd N p
  have hco : Nat.Coprime p (N / p ^ k) := Nat.coprime_ordCompl hp hN0
  refine ⟨p ^ k, N / p ^ k, Nat.mul_div_cancel' hd, Nat.Coprime.pow_left _ hco, ?_, ?_⟩
  · have hk : 0 < k := hp.factorization_pos_of_dvd hN0 (Nat.minFac_dvd N)
    exact Nat.one_lt_pow hk.ne' hp.one_lt
  · by_contra hb
    have hpos : 0 < N / p ^ k := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (pow_pos hp.pos _)
    have h1 : N / p ^ k = 1 := by omega
    exact hnp p k hp (by
      have := Nat.mul_div_cancel' hd
      rw [h1, mul_one] at this
      exact this.symm)

lemma two_mul_dvd (c x N : ℕ) (hc : 1 < c) (hcN : c ∣ N) (hodd : N % 2 = 1)
    (hg : Nat.gcd x N = 1) (h : ((x : ℕ) : ZMod c) = -(x : ZMod c)) : False := by
  have h2 : ((2 * x : ℕ) : ZMod c) = 0 := by
    push_cast
    linear_combination h
  have hd : c ∣ 2 * x := (ZMod.natCast_eq_zero_iff _ c).1 h2
  have hc2 : Nat.Coprime c 2 := by
    refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_).symm
    intro h2c
    have := Nat.mod_eq_zero_of_dvd (h2c.trans hcN)
    omega
  have hcx : c ∣ x := hc2.dvd_of_dvd_mul_left hd
  have : c ∣ Nat.gcd x N := Nat.dvd_gcd hcx hcN
  rw [hg] at this
  have := Nat.le_of_dvd one_pos this
  omega

lemma arith (N a b : ℕ) (hab : a * b = N) (co : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b)
    (hodd : N % 2 = 1) (x : ℕ) (hx : x < N) (hg : Nat.gcd x N = 1) :
    ∃ z : ℕ, z * z % N = x * x % N ∧ z % N ≠ x % N ∧ (z % N + x % N) % N ≠ 0 := by
  have hNpos : 0 < N := by omega
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co x (N - x)
  have haN : a ∣ N := ⟨b, hab.symm⟩
  have hbN : b ∣ N := ⟨a, by rw [← hab, mul_comm]⟩
  have hzN : k % N ≡ k [MOD N] := Nat.mod_modEq k N
  have hza : ((k % N : ℕ) : ZMod a) = x := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (hzN.of_dvd haN)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hk1
  have hNb : (N : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff N b).2 hbN
  have hNa : (N : ZMod a) = 0 := (ZMod.natCast_eq_zero_iff N a).2 haN
  have hzb : ((k % N : ℕ) : ZMod b) = -(x : ZMod b) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (hzN.of_dvd hbN)]
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hk2, Nat.cast_sub hx.le, hNb]
    ring
  refine ⟨k % N, ?_, ?_, ?_⟩
  · have h1 : k % N * (k % N) ≡ x * x [MOD a] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [hza]
    have h2 : k % N * (k % N) ≡ x * x [MOD b] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [hzb]; ring
    have := (Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨h1, h2⟩
    rw [hab] at this
    exact this
  · intro he
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hx] at he
    rw [he] at hzb
    exact two_mul_dvd b x N hb hbN hodd hg hzb
  · intro he
    have hd : a ∣ k % N % N + x % N := by
      have := Nat.dvd_of_mod_eq_zero he
      exact haN.trans this
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hx] at hd
    have h0 := (ZMod.natCast_eq_zero_iff _ a).2 hd
    push_cast at h0
    rw [hza] at h0
    exact two_mul_dvd a x N ha haN hodd hg (by linear_combination h0)

lemma enc (n : ℕ) : ∃ l : List Bool,
    l.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · exact ⟨[], by simp [h]⟩
    · obtain ⟨l, hl⟩ := ih (n / 2) (Nat.div_lt_self h (by norm_num))
      refine ⟨l ++ [n % 2 == 1], ?_⟩
      rw [List.foldl_append, hl]
      simp only [List.foldl_cons, List.foldl_nil]
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · simp [h2]; omega
      · simp [h2]; omega

theorem general (N : ℕ) (hN : 2 ≤ N) (hodd : N % 2 = 1)
    (hnp : ∀ p k : ℕ, p.Prime → N = p ^ k → False) :
    ∀ x : List Bool,
      (let m : List Bool → ℕ := fun l =>
          l.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0;
        (0 < m x ∧ m x < N ∧ Nat.gcd (m x) N = 1) →
      ∃ z : List Bool,
        ((fun w : List Bool =>
            (Nat.digits 2 ((m w * m w) % N)).map (fun d => d == 1)) z =
          (fun w : List Bool =>
            (Nat.digits 2 ((m w * m w) % N)).map (fun d => d == 1)) x ∧
          m z % N ≠ m x % N ∧ (m z % N + m x % N) % N ≠ 0)) := by
  intro x m hx
  obtain ⟨a, b, hab, co, ha, hb⟩ := split N hN hnp
  obtain ⟨z, hz1, hz2, hz3⟩ := arith N a b hab co ha hb hodd (m x) hx.2.1 hx.2.2
  obtain ⟨l, hl⟩ := enc z
  have hml : m l = z := hl
  refine ⟨l, ?_, ?_, ?_⟩
  · show (Nat.digits 2 ((m l * m l) % N)).map (fun d => d == 1) =
      (Nat.digits 2 ((m x * m x) % N)).map (fun d => d == 1)
    rw [hml, hz1]
  · rw [hml]; exact hz2
  · rw [hml]; exact hz3


def N0 : ℕ := 25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357

theorem hc : Nat.gcd (pm N0 2050 2 N0 1 + N0 - 2) N0 = 1 := by decide +kernel

theorem hlt : N0 < 2 ^ 2050 := by decide +kernel

theorem h2 : 2 ≤ N0 := by decide +kernel

theorem hodd : N0 % 2 = 1 := by decide +kernel

end OMA.RsaSqrt

theorem OMA.solution : OMA.R_wpc_one_way_functions_R1_H2_R1.H2 := by
  refine ⟨OMA.RsaSqrt.N0, rfl, ?_⟩
  exact OMA.RsaSqrt.general OMA.RsaSqrt.N0 OMA.RsaSqrt.h2 OMA.RsaSqrt.hodd
    (fun p k hp hk => OMA.RsaSqrt.not_prime_pow OMA.RsaSqrt.N0 2050 OMA.RsaSqrt.h2 OMA.RsaSqrt.hlt
      OMA.RsaSqrt.hc p k hp hk)
