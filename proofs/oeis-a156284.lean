import OMAStatements.S_oeis_a156284
import Mathlib

/-!
Suppose p + q = 2 ^ k with p and q terms, say p at most q. The prime p is odd, so p and q differ
(otherwise 2 p = 2 ^ k would make p divide 2), hence 2 ^ (k - 1) < q < 2 ^ k and k is at least 3.
At step k the sieve then removes q, because 2 ^ k - q = p is a prime that survives; this
contradicts the survival of q.
-/

private lemma oeis_a156284_aux (k p q : ℕ) (hp : p.Prime) (hpo : Odd p)
    (hps : OMA.S_oeis_a156284.Survives p) (hqs : OMA.S_oeis_a156284.Survives q)
    (hle : p ≤ q) (h : p + q = 2 ^ k) : False := by
  obtain ⟨a, ha⟩ := hpo
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hne : p ≠ q := by
    intro hpq
    subst hpq
    have hdvd : p ∣ 2 ^ k := ⟨2, by omega⟩
    have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hle2 := Nat.le_of_dvd (by norm_num) hd2
    omega
  have hk : 3 ≤ k := by
    by_contra hk
    have h4 : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4' : (2 : ℕ) ^ 2 = 4 := by norm_num
    omega
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [OMA.S_oeis_a156284.Survives] at hqs
  have hcon := hqs k hk (by omega) (by omega)
  have e : 2 ^ k - q = p := by omega
  rw [e] at hcon
  exact hcon ⟨hp, hps⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hp hq h
  obtain ⟨hpp, hpo, hps⟩ := hp
  obtain ⟨hqp, hqo, hqs⟩ := hq
  rcases le_total p q with hle | hle
  · exact oeis_a156284_aux k p q hpp hpo hps hqs hle h
  · exact oeis_a156284_aux k q p hqp hqo hqs hps hle (by rw [add_comm]; exact h)
