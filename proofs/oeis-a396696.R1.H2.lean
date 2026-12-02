import OMAReductions.R_oeis_a396696_R1
import Mathlib.NumberTheory.Wilson

namespace FactorialEscape

-- Wilson's theorem pairs complementary factorials, up to a sign.
private lemma complementary (q : ℕ) [Fact q.Prime] (s m : ℕ)
    (h : m + s + 1 = q) :
    ((m.factorial : ZMod q) * (s.factorial : ZMod q)) ^ 2 = 1 := by
  induction s generalizing m with
  | zero =>
    have hm : m = q - 1 := by omega
    simp [hm, ZMod.wilsons_lemma]
  | succ s ih =>
    have prior := ih (m+1) (by omega)
    have hz : ((m : ZMod q)+1) + ((s : ZMod q)+1) = 0 := by
      calc
        _ = ((m+1+(s+1) : ℕ) : ZMod q) := by push_cast; ring
        _ = (q : ZMod q) := by rw [show m+1+(s+1)=q by omega]
        _ = 0 := ZMod.natCast_self q
    rw [Nat.factorial_succ] at prior ⊢
    push_cast at prior ⊢
    have neg : (s : ZMod q)+1 = -((m : ZMod q)+1) := by linear_combination hz
    rw [neg]
    linear_combination prior

private lemma escape (k C : ℕ) (hC : 3 ≤ C) (hlo : 2*k.factorial^2 ≤ C) :
    ∃ m : ℕ, k < m ∧ ¬ (C*(m.factorial/k.factorial)^2-1).Prime := by
  -- The integers after s up through L! + L form a composite block.
  let L := k+C+5
  let s := L.factorial + 1
  have hL : k+C+5 = L := rfl
  have hs : L.factorial+1 = s := rfl
  have hLs := Nat.self_le_factorial L
  obtain ⟨a, ha⟩ := Nat.dvd_factorial (by omega : 0 < C) (by omega : C ≤ s)
  let J := k.factorial*a
  have hF : k.factorial*s.factorial = C*J := by dsimp [J]; rw [ha]; ring
  have hFpos := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos s)
  have hJ : 0 < J := by
    rw [hF] at hFpos
    exact Nat.pos_of_mul_pos_left hFpos
  have hJ2 : 1 ≤ J^2 := Nat.pow_pos hJ
  have hB : 3 ≤ C*J^2 := by nlinarith [Nat.mul_le_mul_left C hJ2]
  -- A prime factor of B is coprime to C*J, hence exceeds s.
  let B := C*J^2-1
  have hB1 : B+1=C*J^2 := by dsimp [B]; omega
  let q := B.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : B ≠ 1)
  have hd : q ∣ B := Nat.minFac_dvd _
  have hqs : s < q := by
    by_contra! hsmall
    have hfac := Nat.dvd_factorial hq.pos hsmall
    have hprod : q ∣ C*J := hF ▸ dvd_mul_of_dvd_right hfac k.factorial
    have hnext : q ∣ B+1 := by
      rw [hB1, pow_two, ← mul_assoc]
      exact dvd_mul_of_dvd_left hprod J
    exact hq.not_dvd_one ((Nat.dvd_add_right hd).mp hnext)
  let m := q-(s+1)
  have hqm : m+s+1=q := by dsimp [m]; omega
  have hgap : L ≤ m+1 := by
    by_contra! hsmall
    have hdiv := Nat.dvd_factorial (by omega : 0 < m+2) (by omega : m+2 ≤ L)
    have hsum : q=L.factorial+(m+2) := by omega
    have hp : m+2 ∣ q := by rw [hsum]; exact dvd_add hdiv (dvd_refl _)
    have hl := hq.eq_one_or_self_of_dvd _ hp
    omega
  have hkm : k < m := by omega
  let t := m.factorial/k.factorial
  have ht : t*k.factorial=m.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hkm.le)
  have htpos : 0 < t := Nat.div_pos (Nat.factorial_le hkm.le) (Nat.factorial_pos _)
  have hCtpos : 0 < C*t^2 := Nat.mul_pos (by omega) (Nat.pow_pos htpos)
  let _ : Fact q.Prime := ⟨hq⟩
  -- Reflect the two factorials modulo q to obtain a divisor of the predecessor.
  have hdiv : q ∣ C*t^2-1 := by
    have hz := (ZMod.natCast_eq_zero_iff B q).mpr hd
    have hBz : (C : ZMod q)*(J : ZMod q)^2=1 := by
      have eqn := congrArg (fun v : ℕ => (v : ZMod q)) hB1
      push_cast at eqn
      simpa [hz] using eqn.symm
    have hFz := congrArg (fun v : ℕ => (v : ZMod q)) hF
    have htz := congrArg (fun v : ℕ => (v : ZMod q)) ht
    push_cast at hFz htz
    have hCz : ((k.factorial : ZMod q)*(s.factorial : ZMod q))^2 = C := by
      rw [hFz]
      linear_combination (C : ZMod q)*hBz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega : 1 ≤ C*t^2)]
    push_cast
    calc
      _ = (((t : ZMod q)*k.factorial)*s.factorial)^2-1 := by rw [← hCz]; ring
      _ = 0 := by rw [htz, complementary q s m hqm]; ring
  refine ⟨m,hkm,Nat.not_prime_of_dvd_of_lt hdiv hq.two_le ?_⟩
  have hlow : 2*m.factorial^2 ≤ C*t^2 := by
    calc
      _ = (2*k.factorial^2)*t^2 := by rw [← ht]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hlo
  change q < C*t^2-1
  have hsf : L.factorial ≤ (m+1)*m.factorial :=
    (Nat.factorial_le hgap).trans_eq (Nat.factorial_succ m)
  have hm4 : 4 ≤ m := by omega
  have hfact : m+2 ≤ m.factorial := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hv, Nat.factorial_succ]
    have h6 := Nat.factorial_le (by omega : 3 ≤ v)
    norm_num at h6
    nlinarith only [h6, Nat.mul_le_mul_left v h6]
  have hmul := Nat.mul_le_mul_right m.factorial hfact
  nlinarith only [hs, hsf, hqm, hfact, hmul, hlow, Nat.sub_add_cancel (by omega : 1 ≤ C*t^2), Nat.factorial_pos m]

end FactorialEscape

theorem OMA.solution : OMA.R_oeis_a396696_R1.H2 := by
  intro k p _ hp hlo _ _
  exact FactorialEscape.escape k (p + 1) (by have := hp.two_le; omega) hlo
