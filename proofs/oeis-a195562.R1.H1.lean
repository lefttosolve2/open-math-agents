import OMAReductions.R_oeis_a195562_R1

-- Adapted from the merged root proof proofs/oeis-a195562.lean, keeping only the recurrence
-- (the generating-function part is not needed for this step).

namespace OMA.S_oeis_a195562

abbrev P := ℕ × ℕ

def step (q : ℕ) (p : P) : P := (q * p.1 + p.2, p.1)

def S : ℕ → P × P × P
  | 0 => ((1,0), (1,0), (1,0))
  | n+1 => (step 1 (S n).2.1, step 3 (S n).2.2, step 1 (S n).1)

lemma pair_eq (n : ℕ) : pair n = (S n).1 := by
  let r := Real.sqrt 17
  let x := (1+r)/4
  let y := (3+r)/2
  let z := (3+r)/4
  have h : r^2 = 17 := Real.sq_sqrt (by norm_num)
  have lo : 3 < r := by nlinarith [Real.sqrt_nonneg 17]
  have hi : r < 5 := by nlinarith
  have fx : ⌊x⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by dsimp [x]; linarith)).2
    norm_num [x]; constructor <;> linarith
  have fy : ⌊y⌋₊ = 3 := by
    apply (Nat.floor_eq_iff (by dsimp [y]; linarith)).2
    norm_num [y]; constructor <;> linarith
  have fz : ⌊z⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by dsimp [z]; linarith)).2
    norm_num [z]; constructor <;> linarith
  have xy : (x-1)⁻¹ = y := by
    apply inv_eq_of_mul_eq_one_right; dsimp [x,y]; linear_combination h/8
  have yz : (y-3)⁻¹ = z := by
    apply inv_eq_of_mul_eq_one_right; dsimp [y,z]; linear_combination h/8
  have zx : (z-1)⁻¹ = x := by
    apply inv_eq_of_mul_eq_one_right; dsimp [z,x]; linear_combination h/16
  suffices conv x n = (S n).1 ∧ conv y n = (S n).2.1 ∧ conv z n = (S n).2.2 from this.1
  induction n with
  | zero => simp [conv, S]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    simp [conv, S, step, fx, fy, fz, xy, yz, zx, a, b, c]

def Inv (p : P) := p.1.Coprime p.2 ∧ p.2 ≤ p.1

lemma inv_step (q : ℕ) (p : P) (hq : 1 ≤ q) (hp : Inv p) : Inv (step q p) :=
  ⟨by simpa [step] using hp.1.symm, by dsimp [step]; nlinarith⟩

lemma invS (n : ℕ) : Inv (S n).1 ∧ Inv (S n).2.1 ∧ Inv (S n).2.2 := by
  induction n with
  | zero => simp [S, Inv]
  | succ n ih => exact ⟨inv_step _ _ (by decide) ih.2.1, inv_step _ _ (by decide) ih.2.2,
      inv_step _ _ (by decide) ih.1⟩

def value (u v : ℕ) := if (u+v)%2 = 1 then 2*(u*v) else u*v

lemma red (u v : ℕ) (cop : u.Coprime v) (hle : v ≤ u) : reduced (u,v) = value u v := by
  have hs := Nat.pow_le_pow_left hle 2
  have hp := (cop.pow_left 2).pow_right 2
  have cu := (Nat.coprime_self_sub_right hs).2 hp
  have cv := (Nat.coprime_sub_self_right hs).2 hp.symm
  have hc := (cu.of_dvd_left (dvd_pow_self u (by decide : 2 ≠ 0))).mul_left
    (cv.of_dvd_left (dvd_pow_self v (by decide : 2 ≠ 0)))
  simp only [reduced, Nat.Coprime.gcd_mul_right_cancel 2 hc, value]
  have par (a : ℕ) : a^2%2 = a%2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha]
  have := par u
  have := par v
  rw [Nat.gcd_rec]
  split_ifs with h
  · rw [show (u^2-v^2)%2 = 1 by omega]; simp
  · rw [show (u^2-v^2)%2 = 0 by omega]; simp

abbrev p (n : ℕ) := (S n).1

lemma term (n : ℕ) (hn : 1 ≤ n) : a n = value (p n).1 (p n).2 := by
  rw [a, if_neg (by omega), pair_eq]
  exact red _ _ (invS n).1.1 (invS n).1.2

lemma three (n : ℕ) : p (n+3) = (5*(p n).1+4*(p n).2, 4*(p n).1+3*(p n).2) := by
  simp only [p,S,step]; congr 1 <;> ring

lemma parity (n : ℕ) : ((p (n+3)).1+(p (n+3)).2)%2 = ((p n).1+(p n).2)%2 := by
  rw [three]; dsimp; omega

lemma rec_ok : recurrence := by
  intro n hn
  simp only [term (n+9) (by omega), term n hn, term (n+6) (by omega), term (n+3) (by omega), value]
  simp only [show n+9 = n+6+3 by rfl, show n+6 = n+3+3 by rfl, parity]
  split_ifs <;> simp only [three] <;> ring

end OMA.S_oeis_a195562

theorem OMA.solution : OMA.R_oeis_a195562_R1.H1 := OMA.S_oeis_a195562.rec_ok
