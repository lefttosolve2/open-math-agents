import OMAReductions.R_oeis_a230252_R1_H2_R1

-- Step oeis-a230252.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a230252.R1.H2.R1
-- Credit: @MatEE404
-- H1 := every n with 890 < n <= 1040 is x + y with 2x+1, x^2+x+1, y^2+y+1 prime.
-- Certificate: one x per n; a trial-division primality test proved equal to Nat.Prime, and the
-- kernel checks the 150 witnesses.

namespace OMA.A230252B

def tp (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if n < d*d then true else (n % d != 0) && tp n f (d+1)

def isP (n : ℕ) : Bool := 2 ≤ n && tp n n 2

lemma tp_sound (n : ℕ) : ∀ f d, tp n f d = true → n < (d+f)*(d+f) →
    ∀ m, d ≤ m → m*m ≤ n → n % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro d _ hlt m hm hmm
    simp only [Nat.add_zero] at hlt
    have := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d h hlt m hm hmm
    simp only [tp] at h
    split_ifs at h with h1
    · have := Nat.mul_le_mul hm hm
      omega
    · rw [Bool.and_eq_true] at h
      obtain ⟨h2, h3⟩ := h
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt'
      · simpa using h2
      · exact ih (d+1) h3 (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hlt) m hlt' hmm

lemma tp_complete (n : ℕ) (hp : n.Prime) : ∀ f d, 2 ≤ d → tp n f d = true := by
  intro f
  induction f with
  | zero => intro d _; simp [tp]
  | succ f ih =>
    intro d hd
    simp only [tp]
    split_ifs with h1
    · rfl
    · rw [Bool.and_eq_true]
      refine ⟨?_, ih _ (by omega)⟩
      simp only [bne_iff_ne, ne_eq]
      intro h0
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with e | e
      · omega
      · subst e
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
        omega

lemma isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  unfold isP
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    rw [sq] at hsq
    have hb : n < (2 + n) * (2 + n) := by nlinarith
    exact tp_sound n n 2 ht hb n.minFac hmp.two_le hsq
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    exact ⟨hp.two_le, tp_complete n hp n 2 le_rfl⟩

def W : List ℕ := [1,2,3,69,1,2,3,1,2,1,2,3,6,5,6,105,8,14,15,20,14,1,2,3,21,1,2,3,1,2,1,2,3,6,5,6,33,1,2,3,20,5,6,14,8,21,119,20,21,20,14,15,131,33,90,89,20,21,50,75,1,2,3,90,5,6,111,8,41,1,1,2,3,5,5,6,8,8,54,1,2,3,14,5,1,2,3,153,5,6,21,1,2,3,173,5,6,1,2,3,1,2,1,1,2,3,5,5,6,8,8,1,1,2,3,5,5,1,2,3,21,1,2,3,8,5,1,2,3,33,1,2,1,2,3,6,5,6,69,1,2,3,41,5,6,14,8,69,89,20]

def ok (i : ℕ) : Bool :=
  let n := 891 + i
  let x := W.getD i 0
  0 < x && x < n && isP (2 * x + 1) && isP (x ^ 2 + x + 1) && isP ((n - x) ^ 2 + (n - x) + 1)

theorem chk : ∀ i < 150, ok i = true := by decide +kernel

end OMA.A230252B

theorem OMA.solution : OMA.R_oeis_a230252_R1_H2_R1.H1 := by
  intro n h1 h2
  have h := OMA.A230252B.chk (n - 891) (by omega)
  simp only [OMA.A230252B.ok, Bool.and_eq_true, decide_eq_true_eq, OMA.A230252B.isP_iff, and_assoc] at h
  obtain ⟨hx0, hxn, hp1, hp2, hp3⟩ := h
  have e : 891 + (n - 891) = n := by omega
  rw [e] at hxn hp3
  exact ⟨_, n - OMA.A230252B.W.getD (n - 891) 0, hx0, by omega, by omega, hp1, hp2, hp3⟩
