import OMAStatements.S_mo_433031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433031.main := by
  classical
  intro n p hn hm hp
  let P := ∏ i, p i
  have hpos : 0 < P := Finset.prod_pos fun i _ => (hp i).pos
  have hd (i) : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have hbig : 2 ≤ P := (hp ⟨0, hn⟩).two_le.trans (Nat.le_of_dvd hpos (hd _))
  have hr (i) : (P-1) % p i = p i - 1 := by
    have hlt := Nat.mod_lt (P-1) (hp i).pos
    have he : P-1+1 = P := by omega
    have hz := Nat.mod_eq_zero_of_dvd (hd i)
    have hh := Nat.add_mod (P-1) 1 (p i)
    rw [he, hz, Nat.mod_eq_of_lt (hp i).one_lt] at hh
    by_contra h
    have hsmall : (P-1) % p i + 1 < p i := by omega
    rw [Nat.mod_eq_of_lt hsmall] at hh
    omega
  let Q := fun b : ℕ => 0 < b ∧ Function.Injective (fun i => b % p i)
  have hw : Q (P-1) := by
    refine ⟨by omega, ?_⟩
    intro i j hij
    change (P-1) % p i = (P-1) % p j at hij
    rw [hr, hr] at hij
    apply hm.injective
    have := (hp i).pos
    have := (hp j).pos
    omega
  have hex : ∃ b, Q b := ⟨_, hw⟩
  let a := Nat.find hex
  have ha : Q a := Nat.find_spec hex
  have hmin : ∀ b, Q b → a ≤ b := fun _ h => Nat.find_min' hex h
  refine ⟨a, ⟨ha, fun b hb => hmin b hb⟩, ?_, lt_of_le_of_lt (hmin _ hw) (by change P-1 < P; omega), ?_⟩
  · let f : Fin n → Fin (a+1) := fun i => ⟨a % p i, Nat.lt_succ_of_le (Nat.mod_le _ _)⟩
    have hf : Function.Injective f := fun i j h => ha.2 (congrArg Fin.val h)
    simpa using Fintype.card_le_of_injective f hf
  · intro i j hij
    by_contra! h
    have hh := hm hij
    have eq : a % p i = a % p j := by rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (lt_trans h hh)]
    exact hij.ne (ha.2 eq)