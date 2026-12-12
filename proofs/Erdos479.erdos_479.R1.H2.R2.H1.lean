import OMAReductions.R_Erdos479_erdos_479_R1_H2_R2

-- Credit: @tibbar213
-- The old proof assumes D divides x+1. It suffices that D divides x^D+1.
-- Primes common to x+1 and D are handled by LTE. All moduli are odd.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos479.erdos_479.R1.H2.R2.H1.lean#L58-L113 (via LTS Wiki)
-- Seed construction adapted from the previous proof and PR 6618.
namespace E479


lemma jointLift (x D : ℕ) (h : Odd D) (hd : D ∣ x^D+1) :
    (x+1)*D ∣ x^D+1 := by
  have hD := h.pos
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (by positivity)).mpr
  intro p hp
  rw [emultiplicity_mul hp]
  by_cases hx : p ∣ x+1
  · by_cases hpd : p ∣ D
    · have ho : Odd p := by
        obtain ⟨d, e⟩ := hpd
        rw [e] at h
        exact (Nat.odd_mul.mp h).1
      have hn : ¬p ∣ x := by
        intro he
        exact hp.not_dvd_one (by simpa using Nat.dvd_sub hx he)
      simpa using (Nat.emultiplicity_pow_add_pow (Nat.prime_iff.mpr hp) ho hx hn h).symm.le
    · rw [emultiplicity_eq_zero.mpr hpd, add_zero]
      exact emultiplicity_le_emultiplicity_of_dvd_right (by simpa using h.nat_add_dvd_pow_add_pow x 1)
  · rw [emultiplicity_eq_zero.mpr hx, zero_add]
    exact emultiplicity_le_emultiplicity_of_dvd_right hd

lemma seeds {L D : ℕ} (hl : L%4 = 2) (ha : L ∣ 2^L+2) (hb : L-1 ∣ 2^L+1)
    (hd : D ∣ 2^(2*L*D)+1) (a : ℕ) :
    ∃ n : ℕ, a < n ∧ n%4 = 2 ∧ n ∣ 2^n+2 ∧ n-1 ∣ 2^n+1 ∧ D ∣ 2^(2*n*D)+1 := by
  induction a with
  | zero => exact ⟨L, by omega, hl, ha, hb, hd⟩
  | succ a ih =>
    obtain ⟨n, hn, h4, ⟨t, ht⟩, ⟨s, hs⟩, hD⟩ := ih
    have h : n < 2^n := Nat.lt_two_pow_self
    have hp : 4 ∣ 2^n := pow_dvd_pow 2 (by omega : 2 ≤ n)
    have ho : Odd t := by
      have e := Nat.mul_mod n t 4
      rw [← ht, h4] at e
      rw [Nat.odd_iff]
      omega
    have os : Odd s := (Nat.odd_mul.mp (show Odd ((n-1)*s) by
      rw [← hs, Nat.odd_iff]; omega)).2
    refine ⟨2^n+2, by omega, by omega, ?_, ?_, ?_⟩
    · have key : 2^(n-1)+1 ∣ 2^(2^n+1)+1 := by
        rw [hs, pow_mul]
        simpa using os.nat_add_dvd_pow_add_pow (2^(n-1)) 1
      have e : 2^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      convert mul_dvd_mul_right key 2 using 1 <;> first | rfl | omega | (rw [pow_succ]; omega)
    · rw [show 2^n+2-1 = 2^n+1 by omega, ht, pow_mul]
      simpa using ho.nat_add_dvd_pow_add_pow (2^n) 1
    · rw [ht, show 2*(n*t)*D = 2*n*D*t by ring, pow_mul]
      exact hD.trans (by simpa using ho.nat_add_dvd_pow_add_pow (2^(2*n*D)) 1)

lemma extended {L D : ℕ} (hl : L%4 = 2) (ha : L ∣ 2^L+2) (hb : L-1 ∣ 2^L+1)
    (ho : Odd D) (hd : D ∣ 2^(2*L*D)+1) :
    {m : ℕ | Odd m ∧ (2 : ℤ)^m ≡ -(2^(5*D)) [ZMOD (m : ℤ)]}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, h4, ⟨t, ht⟩, _, hD⟩ := seeds hl ha hb hd a
  have hp : 4 ∣ 2^n := pow_dvd_pow 2 (by omega : 2 ≤ n)
  have ht' := Nat.mul_mod n t 4
  rw [← ht, h4] at ht'
  obtain ⟨y, hy⟩ : ∃ y : ℕ, 2^n = 2*y+2 := ⟨(2^n-2)/2, by
    have : n < 2^n := Nat.lt_two_pow_self
    omega⟩
  have hq : Odd (t*y) := (Nat.odd_iff.mpr (by omega : t%2 = 1)).mul (Nat.odd_iff.mpr (by omega))
  let x := 2^(2*n)
  have ex : x = 4+2*n*(t*y) := by
    calc
      x = (2^n)^2 := by unfold x; rw [mul_comm, pow_mul]
      _ = 4+2*(2^n+2)*y := by rw [hy]; ring
      _ = _ := by rw [ht]; ring
  have hx : 2*n < x := Nat.lt_two_pow_self
  have big := Nat.le_mul_of_pos_right (x+1) ho.pos
  refine ⟨(x+1)*D, ⟨(even_two.pow_of_ne_zero (by omega : 2*n ≠ 0)).add_one.mul ho, ?_⟩, by omega⟩
  rw [Int.modEq_iff_dvd, dvd_sub_comm, sub_neg_eq_add]
  suffices (x+1)*D ∣ 2^((x+1)*D)+2^(5*D) by exact_mod_cast this
  have he : (x+1)*D = 5*D+2*n*D*(t*y) := by rw [ex]; ring
  rw [pow_mul _ (2*n)] at hD
  have hh := (jointLift x D ho hD).trans (show x^D+1 ∣ (x^D)^(t*y)+1 by
    simpa using hq.nat_add_dvd_pow_add_pow (x^D) 1)
  conv_rhs => rw [he, pow_add, pow_mul _ (2*n*D), pow_mul _ (2*n) D, ← mul_add_one]
  exact hh.mul_left _

end E479

theorem OMA.solution : OMA.R_Erdos479_erdos_479_R1_H2_R2.H1 := by
  intro L D hl ha hb h hd
  have ho := Nat.odd_iff.mpr h
  have he : D ∣ 2^(2*L*D)+1 := by
    rw [pow_mul]
    exact hd.trans (by simpa using ho.nat_add_dvd_pow_add_pow (2^(2*L)) 1)
  exact (E479.extended hl ha hb ho he).mono fun _ h => h.2
