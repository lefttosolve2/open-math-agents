import OMAReductions.R_oeis_a014197_R1_H2_R1

-- Step oeis-a014197.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a014197.R1.H2.R1
-- Credit: @sdphadke
-- Proof of the Carmichael-Klee/Ford Lemma 7.2 step: if 1806^2 | x, 8 ∤ x, and a
-- listed prime p divides x exactly once, then y = (p-1) * x/p is a second
-- preimage of x.totient. See desk note #1003100 for the plan.

/-- If every prime dividing `a` also divides `b`, then `φ(a*b) = a*φ(b)`. -/
lemma totient_mul_of_forall_prime_dvd {a b : ℕ}
    (h : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b) :
    Nat.totient (a * b) = a * Nat.totient b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases ha1 : a = 1
      · subst ha1; simp
      · obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd ha1
        obtain ⟨a', ha'⟩ : ∃ a', a = q * a' := ⟨a / q, (Nat.mul_div_cancel' hqa).symm⟩
        have hq2 : 2 ≤ q := hq.two_le
        have ha'pos : 0 < a' := by
          rw [ha'] at ha0
          exact Nat.pos_of_ne_zero (fun hh => ha0 (by simp [hh]))
        have ha'lt : a' < a := by
          rw [ha']; exact lt_mul_of_one_lt_left ha'pos (by omega : 1 < q)
        have hqa' : ∀ r : ℕ, r.Prime → r ∣ a' → r ∣ b := by
          intro r hr hrd
          apply h r hr
          rw [ha']; exact dvd_mul_of_dvd_right hrd q
        have hqb : q ∣ b := h q hq hqa
        have hqab : q ∣ a' * b := dvd_mul_of_dvd_right hqb a'
        calc Nat.totient (a * b)
            = Nat.totient (q * (a' * b)) := by rw [ha']; ring_nf
          _ = q * Nat.totient (a' * b) := Nat.totient_mul_of_prime_of_dvd hq hqab
          _ = q * (a' * Nat.totient b) := by rw [ih a' ha'lt hqa']
          _ = a * Nat.totient b := by rw [ha']; ring

/-- Core step: from `x = p * m` with `p` prime occurring once, `y = (p-1) * m`
is a distinct number with the same totient, provided every prime divisor of
`p - 1` divides `m`. -/
lemma a014197_step {p m : ℕ} (hpp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (hq : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → q ∣ m) :
    ∃ y : ℕ, 0 < y ∧ y ≠ p * m ∧ y.totient = (p * m).totient := by
  have hp2 : 2 ≤ p := hpp.two_le
  have htot : Nat.totient (p * m) = (p - 1) * Nat.totient m :=
    Nat.totient_mul_of_prime_of_not_dvd hpp hpm
  refine ⟨(p - 1) * m, Nat.mul_pos (by omega) hm, ?_, ?_⟩
  · exact ne_of_lt (mul_lt_mul_of_pos_right (by omega) hm)
  · rw [totient_mul_of_forall_prime_dvd hq, htot]

theorem OMA.solution : OMA.R_oeis_a014197_R1_H2_R1.H1 := by
  intro x p hx h1806 h8 hp hpx hp2x
  have hpp : p.Prime := by
    fin_cases hp <;> norm_num
  obtain ⟨m, rfl⟩ := hpx
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hh => by simp [hh] at hx)
  have hpm : ¬ p ∣ m := by
    intro h
    apply hp2x
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [hk]; ring⟩
  have hndvd : ¬ p ∣ 1806 := by
    have hmem := hp
    fin_cases hmem <;> decide
  have hcop : Nat.Coprime 1806 p :=
    ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hndvd).symm
  have h1806m : 1806 ^ 2 ∣ m :=
    (Nat.Coprime.pow_left 2 hcop).dvd_of_dvd_mul_left h1806
  have h2m : 2 ∣ m := dvd_trans (by norm_num) h1806m
  have h3m : 3 ∣ m := dvd_trans (by norm_num) h1806m
  have h7m : 7 ∣ m := dvd_trans (by norm_num) h1806m
  have h43m : 43 ∣ m := dvd_trans (by norm_num) h1806m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · refine a014197_step hpp hm hpm ?_
      intro q hqprime hdvd
      have hq2 : 2 ≤ q := hqprime.two_le
      have _hqb := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases q <;>
        first | assumption | (exact absurd hdvd (by decide)) | (exact absurd hqprime (by norm_num))
