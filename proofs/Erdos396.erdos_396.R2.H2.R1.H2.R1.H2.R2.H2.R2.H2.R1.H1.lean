import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

-- Reinterpret the lowest d base-p digits as digits in base q.
namespace OMA.Erdos396DigitCount

def rebase (p q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, n => n % p + q * rebase p q d (n / p)

theorem rebase_spec (p q : Nat) (hp : 0 < p) (hq : 0 < q) (d n : Nat)
    (hn : n < p ^ d) (hd : ∀ r < d, n / p ^ r % p < q) :
    rebase p q d n < q ^ d ∧ rebase q p d (rebase p q d n) = n := by
  induction d generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    simp [rebase, hn0]
  | succ d ih =>
    have hlow : n % p < q := by simpa using hd 0 (Nat.zero_lt_succ d)
    have hquot : n / p < p ^ d :=
      (Nat.div_lt_iff_lt_mul hp).2 (by simpa only [Nat.pow_succ] using hn)
    have htail (r : Nat) (hr : r < d) : n / p / p ^ r % p < q := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact hd (r + 1) (Nat.succ_lt_succ hr)
    obtain ⟨hbound, hinverse⟩ := ih (n / p) hquot htail
    constructor
    · calc
        rebase p q (d + 1) n < q + q * rebase p q d (n / p) :=
          Nat.add_lt_add_right hlow _
        _ = q * (rebase p q d (n / p) + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ q * q ^ d := Nat.mul_le_mul_left q hbound
        _ = q ^ (d + 1) := Nat.pow_succ'.symm
    · simp only [rebase, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow,
        Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlow, Nat.zero_add, hinverse,
        Nat.mod_add_div]

end OMA.Erdos396DigitCount

open OMA.Erdos396DigitCount

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  classical
  intro p d hp
  let q := (p + 1) / 2
  let good := (Finset.range (p ^ d)).filter
    (fun n => ∀ r ∈ Finset.range d, 2 * (n / p ^ r % p) < p)
  have encodes {n : Nat} (hn : n ∈ good) :
      rebase p q d n < q ^ d ∧ rebase q p d (rebase p q d n) = n := by
    obtain ⟨hnr, hd⟩ := Finset.mem_filter.mp hn
    apply rebase_spec p q (by omega) (by dsimp [q]; omega) d n (Finset.mem_range.mp hnr)
    intro r hr
    have h := hd r (Finset.mem_range.mpr hr)
    dsimp [q]
    omega
  change good.card ≤ q ^ d
  calc
    good.card ≤ (Finset.range (q ^ d)).card := by
      apply Finset.card_le_card_of_injOn (rebase p q d)
      · intro n hn
        exact Finset.mem_range.mpr (encodes hn).1
      · intro x hx y hy h
        calc
          x = rebase q p d (rebase p q d x) := (encodes hx).2.symm
          _ = rebase q p d (rebase p q d y) := congrArg (rebase q p d) h
          _ = y := (encodes hy).2
    _ = q ^ d := Finset.card_range _
