import OMAReductions.R_Erdos273_erdos_273_R2

/-! The residue classes for these twelve primes cover a full period of length 360. -/

namespace OMA.R_Erdos273_erdos_273_R2.H1Witness

def primes : Finset ℕ := {5, 7, 11, 13, 17, 19, 37, 41, 61, 73, 181, 241}

def residue : ℕ → ℕ
  | 13 => 1
  | 17 => 1
  | 19 => 8
  | 37 => 11
  | 41 => 13
  | 61 => 11
  | 73 => 23
  | 181 => 59
  | 241 => 77
  | _ => 0

theorem primes_spec : ∀ p ∈ primes, p.Prime ∧ 5 ≤ p := by
  decide +kernel

theorem period : primes.lcm (fun p => (p - 1) / 2) = 360 := by
  decide +kernel

theorem covers : ∀ m : Fin 360,
    ∃ p ∈ primes, m.val % ((p - 1) / 2) = residue p % ((p - 1) / 2) := by
  decide +kernel

end OMA.R_Erdos273_erdos_273_R2.H1Witness

open OMA.R_Erdos273_erdos_273_R2.H1Witness

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R2.H1 := by
  refine ⟨primes, residue, ⟨5, by decide⟩, primes_spec, ?_⟩
  intro m hm
  rw [period] at hm
  exact covers ⟨m, hm⟩
