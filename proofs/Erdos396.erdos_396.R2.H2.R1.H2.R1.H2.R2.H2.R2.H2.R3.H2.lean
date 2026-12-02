import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3

/-!
Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.H2: hypothesis H2 of reduction
Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R2.H2.R3.

H2 := forall p c, p.Prime -> (exists j >= 1, p^j <= 2 * (c % p^j)) -> exists r, p <= 2 * ((c / p^r) % p)

Proof idea: if some block of j base-p digits of c is at least p^j / 2, then not all of those
digits can be at most (p-1)/2, because the digits at most (p-1)/2 spell a number at most
(p^j - 1)/2 < p^j / 2. So some digit (c / p^r) % p satisfies 2 * digit >= p.
-/

namespace OMA.L396c

/-- Every base-`p` digit of `n` is `(n / p ^ k) % p` for some `k`. -/
lemma mem_digits_exists_div (p : ℕ) (hp : 2 ≤ p) :
    ∀ n : ℕ, ∀ x ∈ p.digits n, ∃ k : ℕ, x = (n / p ^ k) % p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hx
    · rw [Nat.digits_of_two_le_of_pos hp hn] at hx
      rcases List.mem_cons.mp hx with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · obtain ⟨k, hk⟩ := ih (n / p) (Nat.div_lt_self hn (by omega)) x h
        refine ⟨k + 1, ?_⟩
        rw [hk, Nat.div_div_eq_div_mul, pow_succ']

/-- A list all of whose entries are at most `(p - 1) / 2` spells a base-`p` number below
`p ^ length / 2`. -/
lemma ofDigits_two_mul_succ_le (p : ℕ) (hp : 2 ≤ p) :
    ∀ l : List ℕ, (∀ x ∈ l, 2 * x ≤ p - 1) → 2 * Nat.ofDigits p l + 1 ≤ p ^ l.length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    have ha : 2 * a ≤ p - 1 := h a (by simp)
    have ht : ∀ x ∈ t, 2 * x ≤ p - 1 := fun x hx => h x (by simp [hx])
    have ih' := ih ht
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have h1 : 2 * a + 1 ≤ p := by omega
    have h2 : p * (2 * Nat.ofDigits p t + 1) ≤ p * p ^ t.length :=
      Nat.mul_le_mul_left p ih'
    nlinarith

end OMA.L396c

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R3.H2 := by
  intro p c hp hj
  obtain ⟨j, hj1, hjump⟩ := hj
  by_contra hcon
  have hlt : ∀ r : ℕ, 2 * ((c / p ^ r) % p) < p := by
    intro r
    exact Nat.lt_of_not_le fun hh => hcon ⟨r, hh⟩
  have hdig : ∀ x ∈ (p.digits c).take j, 2 * x ≤ p - 1 := by
    intro x hx
    obtain ⟨k, hk⟩ := OMA.L396c.mem_digits_exists_div p hp.two_le c x (List.mem_of_mem_take hx)
    rw [hk]
    have h := hlt k
    omega
  have hb := OMA.L396c.ofDigits_two_mul_succ_le p hp.two_le ((p.digits c).take j) hdig
  rw [← Nat.self_mod_pow_eq_ofDigits_take j c hp.two_le] at hb
  have hlen : ((p.digits c).take j).length ≤ j := by
    rw [List.length_take]; exact Nat.min_le_left _ _
  have hle : p ^ ((p.digits c).take j).length ≤ p ^ j := Nat.pow_le_pow_right hp.pos hlen
  have hcontra : 2 * (c % p ^ j) + 1 ≤ 2 * (c % p ^ j) :=
    le_trans (le_trans hb hle) hjump
  omega
