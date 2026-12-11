import OMAStatements.S_oeis_a089743

-- Reduction oeis-a089743.R1 of A089743: Numbers that are the leading digits of a palindromic prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a089743_R1

open List

/-- Single palindromic prime representatives of decimal residue classes ending in 1 or 9. -/
def H1 : Prop :=
  ∀ k r : ℕ, 0 < k → r < 10 ^ k → (r % 10 = 1 ∨ r % 10 = 9) →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ p % 10 ^ k = r

/-- Single palindromic prime representatives of decimal residue classes ending in 3 or 7. -/
def H2 : Prop :=
  ∀ k r : ℕ, 0 < k → r < 10 ^ k → (r % 10 = 3 ∨ r % 10 = 7) →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ p % 10 ^ k = r

private theorem reverse_head (l : List ℕ) : l.reverse.head! = l.getLastD 0 := by
  rw [List.head!_eq_head?_getD, List.head?_reverse]
  cases l with
  | nil => rfl
  | cons a l => rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]; rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089743.main := by
  intro h₁ h₂ m hm hleading
  simp only [Finset.mem_insert, Finset.mem_singleton] at hleading
  apply Set.infinite_of_forall_exists_gt
  intro B
  have hb : 1 < (10 : ℕ) := by decide
  have hmrev : (Nat.digits 10 m).reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')
  have hleading_lt : (Nat.digits 10 m).getLastD 0 < 10 := by
    rcases hleading with h | h | h | h <;> omega
  -- Put a terminal 1 after the zeros so the residue has the full specified length.
  let padding := List.replicate (Nat.digits 10 B).length 0
  let l := ((Nat.digits 10 m).reverse ++ padding) ++ [1]
  let r := Nat.ofDigits 10 l
  have hlong : (Nat.digits 10 B).length < l.length := by
    simp [l, padding] <;> omega
  have hvalid : ∀ d ∈ l, d < 10 := by
    intro d hd
    simp only [l, padding, List.mem_append, List.mem_reverse, List.mem_replicate,
      List.mem_singleton] at hd
    rcases hd with (hd | ⟨_, rfl⟩) | rfl
    · exact Nat.digits_lt_base hb hd
    · decide
    · decide
  have hrDigits : Nat.digits 10 r = l := by
    refine Nat.digits_ofDigits 10 hb l hvalid (fun hl => ?_)
    change (((Nat.digits 10 m).reverse ++ padding) ++ [1]).getLast hl ≠ 0
    rw [List.getLast_append_singleton]
    decide
  have hrMod : r % 10 = (Nat.digits 10 m).getLastD 0 := by
    dsimp only [r, l]
    rw [Nat.ofDigits_mod_eq_head!, List.append_assoc, List.head!_append _ hmrev,
      reverse_head, Nat.mod_eq_of_lt hleading_lt]
  have hrLt : r < 10 ^ l.length := Nat.ofDigits_lt_base_pow_length hb hvalid
  have hk : 0 < l.length := (Nat.zero_le _).trans_lt hlong
  have hex : ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
      p % 10 ^ l.length = r := by
    rcases hleading with h | h | h | h
    · exact h₁ _ _ hk hrLt (Or.inl (hrMod.trans h))
    · exact h₂ _ _ hk hrLt (Or.inl (hrMod.trans h))
    · exact h₂ _ _ hk hrLt (Or.inr (hrMod.trans h))
    · exact h₁ _ _ hk hrLt (Or.inr (hrMod.trans h))
  obtain ⟨p, hp, hpal, hmod⟩ := hex
  have hrp : r ≤ p := hmod ▸ Nat.mod_le p (10 ^ l.length)
  have hlen : l.length ≤ (Nat.digits 10 p).length := by
    simpa only [hrDigits] using Nat.le_length_digits_le 10 r p hrp
  have htake : (Nat.digits 10 p).take l.length = l := by
    apply Nat.ofDigits_inj_of_len_eq hb (by rw [List.length_take, min_eq_left hlen])
      (fun d hd => Nat.digits_lt_base hb (List.mem_of_mem_take hd)) hvalid
    exact (Nat.self_mod_pow_eq_ofDigits_take l.length p hb).symm.trans hmod
  refine ⟨p, ⟨hp, hpal, ?_⟩, ?_⟩
  · refine ⟨padding ++ [1] ++ (Nat.digits 10 p).drop l.length, ?_⟩
    rw [hpal]
    calc
      Nat.digits 10 p = (Nat.digits 10 p).take l.length ++ (Nat.digits 10 p).drop l.length :=
        (List.take_append_drop _ _).symm
      _ = l ++ (Nat.digits 10 p).drop l.length := congrArg (· ++ _) htake
      _ = _ := by simp only [l, List.append_assoc]
  · by_contra! hpB
    exact (not_le_of_gt (hlong.trans_le hlen)) (Nat.le_length_digits_le 10 p B hpB)

end OMA.R_oeis_a089743_R1
