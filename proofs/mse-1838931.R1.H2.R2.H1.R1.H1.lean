import OMAReductions.R_mse_1838931_R1_H2_R2_H1_R1

-- Credit: @ksepehr

/-!
For every prime between 257 and 99999, one of the 94 factorials with
index between 17 and 110 has a prime residue. No congruence condition,
halfway check or exclusion of short witnesses is needed. All values are
recomputed in Lean. There is no imported numerical table.
-/

namespace FactorialTest

-- Related factorial coprimality bound with a different test for small inputs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/OeisA237413.conjecture.R1.H2.R2.lean#L58-L69 (via LTS Wiki)
/-- One gcd suffices. Below 100000 every composite number has a proper
divisor between 2 and 316. Use the predecessor for smaller inputs. -/
def trial (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ Nat.gcd n (min (n-1) 316).factorial = 1)

lemma trial_iff {n : ℕ} (hn : n < 100000) : trial n = true ↔ n.Prime := by
  rw [trial,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨h,?_⟩
    intro m a b d
    have h1 : Nat.sqrt n < 317 := Nat.sqrt_lt.mpr (by omega)
    have h2 := Nat.sqrt_lt_self h
    have f : m ∣ (min (n-1) 316).factorial := Nat.dvd_factorial (by omega) (by omega)
    have r := Nat.dvd_gcd d f
    rw [e,Nat.dvd_one] at r
    omega
  · exact fun p => ⟨p.two_le,p.coprime_factorial_of_lt (by have := p.two_le; omega)⟩

/-- Search for the first successful index, starting at j. -/
def seek (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | j, k+1 => trial (j.factorial % p) || seek p (j+1) k

lemma seek_sound {p : ℕ} (p0 : 0 < p) (bound : p < 100000) (j k : ℕ)
    (hit : seek p j k = true) :
    ∃ i, j ≤ i ∧ i < j+k ∧ (i.factorial % p).Prime := by
  induction k generalizing j with
  | zero => simp [seek] at hit
  | succ k ih =>
    rw [seek,Bool.or_eq_true] at hit
    rcases hit with yes|more
    · exact ⟨j,le_rfl,by omega,(trial_iff ((Nat.mod_lt _ p0).trans bound)).mp yes⟩
    · obtain ⟨i,lo,hi,r⟩ := ih (j+1) more
      exact ⟨i,by omega,by omega,r⟩

def scan : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k+1 => (!trial p || seek p 17 94) && scan (p+2) k

lemma sound (a k : ℕ) (s : scan a k = true) (p : ℕ) (hp : p.Prime)
    (bound : p < 100000) (i : ℕ) (lt : i < k) (eq : p = a+2*i) :
    ∃ j, 17 ≤ j ∧ j ≤ 110 ∧ (j.factorial % p).Prime := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at s
    cases i with
    | zero =>
      have e : a=p := by omega
      subst a
      have h := s.1
      rw [(trial_iff bound).mpr hp] at h
      obtain ⟨j,lo,hi,r⟩ := seek_sound hp.pos bound 17 94 h
      exact ⟨j,lo,by omega,r⟩
    | succ i => exact ih (a+2) s.2 i (by omega) (by omega)


lemma combine (a k l : ℕ) (left : scan a k = true) (right : scan (a+2*k) l = true) :
    scan a (k+l) = true := by
  induction k generalizing a with
  | zero => simpa using right
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at left
    rw [Nat.succ_add,scan,Bool.and_eq_true]
    refine ⟨left.1,ih (a+2) left.2 ?_⟩
    rwa [show a+2+2*k=a+2*(k+1) by omega]

/- Independently checked blocks limit the memory required for the
finite computation. 257 + 2 * 49872 is 100001. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 22000 in
lemma checked : scan 257 49872 = true := by
  apply combine 257 6234 43638
  · decide +kernel
  apply combine 12725 6234 37404
  · decide +kernel
  apply combine 25193 6234 31170
  · decide +kernel
  apply combine 37661 6234 24936
  · decide +kernel
  apply combine 50129 6234 18702
  · decide +kernel
  apply combine 62597 6234 12468
  · decide +kernel
  apply combine 75065 6234 6234
  · decide +kernel
  · decide +kernel

theorem small_index (p : ℕ) (hp : p.Prime) (lo : 256 < p) (hi : p < 100000) :
    ∃ j, 17 ≤ j ∧ j ≤ 110 ∧ (j.factorial % p).Prime := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  exact sound _ _ checked p hp hi ((p-257)/2) (by omega) (by omega)

end FactorialTest

theorem OMA.solution : OMA.R_mse_1838931_R1_H2_R2_H1_R1.H1 := by
  intro p hp lo hi _ _ _ _ _ _ _
  obtain ⟨j,a,b,c⟩ := FactorialTest.small_index p hp lo hi
  exact ⟨j,a,by omega,c⟩
