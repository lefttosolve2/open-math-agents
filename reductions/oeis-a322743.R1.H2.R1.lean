import OMAReductions.R_oeis_a322743_R1

/-!
# The first four record levels

For the four values n = 8 to 11 it suffices to bound the number of
prime flips below four explicit witnesses. The bound even permits
prime inputs. Higher levels need only be considered beyond 8295.
-/
namespace OMA.R_oeis_a322743_R1_H2_R1

open OMA.S_oeis_a322743

def H1 : Prop :=
  ∀ x : ℕ, 1 < x → x < 8295 → flipPrimes x ≤
    if x < 1605 then 7 else if x < 1995 then 8 else if x < 4935 then 9 else 10

def H2 : Prop :=
  ∀ n : ℕ, 11 < n → ∀ m : ℕ, 8295 < m →
    IsLeast {x : ℕ | Good n x} m → 5 ∣ m

private def candidate (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ i : Fin (p.sqrt + 1), 2 ≤ i.val → ¬ i.val ∣ p

private instance (p : ℕ) : Decidable (candidate p) := by
  unfold candidate
  infer_instance

private theorem prime_test (p : ℕ) : p.Prime ↔ candidate p := by
  rw [Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ => ⟨fun h i hi => h i.val hi (Nat.le_of_lt_succ i.isLt),
    fun h m hm hb => h ⟨m, Nat.lt_succ_of_le hb⟩ hm⟩

private def score (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => score x i + if candidate (x ^^^ 2^i) then 1 else 0

private theorem score_eq (x i : ℕ) :
    ((Finset.range i).filter fun j => (x ^^^ 2^j).Prime).card = score x i := by
  induction i with
  | zero => simp [score]
  | succ i ih =>
    rw [Finset.range_add_one, Finset.filter_insert, score]
    by_cases h : (x ^^^ 2^i).Prime
    · rw [if_pos h, if_pos ((prime_test _).mp h), Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg h, if_neg (mt (prime_test _).mpr h), ih, Nat.add_zero]

private theorem certify (x n : ℕ) (hx : 1 < x) (hc : ¬ candidate x)
    (hs : score x (x.log2+1) = n) : Good n x := by
  refine ⟨hx, mt (prime_test _).mp hc, ?_⟩
  unfold flipPrimes
  rw [Nat.length_digits _ _ (by decide) (by omega), ← Nat.log2_eq_log_two, score_eq]
  exact hs

set_option maxRecDepth 4096 in
private theorem records :
    Good 8 1605 ∧ Good 9 1995 ∧ Good 10 4935 ∧ Good 11 8295 := by
  refine ⟨certify _ _ ?_ ?_ ?_, certify _ _ ?_ ?_ ?_, certify _ _ ?_ ?_ ?_,
    certify _ _ ?_ ?_ ?_⟩ <;> decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a322743_R1.H2 := by
  intro small large n hn m hm
  by_contra hno
  have early (a : ℕ) (ha : Good n a) (hd : 5 ∣ a) : m < a :=
    lt_of_le_of_ne (hm.2 ha) (fun e => hno (e.symm ▸ hd))
  have good : Good n m := hm.1
  have count (h : m < 8295) :
      n ≤ if m < 1605 then 7 else if m < 1995 then 8 else if m < 4935 then 9 else 10 := by
    rw [← good.2.2]
    exact small _ good.1 h
  obtain ⟨r8,r9,r10,r11⟩ := records
  by_cases hb : 11 < n
  · apply hno
    apply large n hb m _ hm
    by_contra! h
    rcases h.eq_or_lt with he|hl
    · exact hno (he.symm ▸ (by decide : 5 ∣ 8295))
    have := count hl
    split_ifs at this <;> omega
  have cases : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · have hm' := early 1605 r8 (by decide)
    have := count (by omega)
    split_ifs at this <;> omega
  · have hm' := early 1995 r9 (by decide)
    have := count (by omega)
    split_ifs at this <;> omega
  · have hm' := early 4935 r10 (by decide)
    have := count (by omega)
    split_ifs at this <;> omega
  · have := count (early 8295 r11 (by decide))
    split_ifs at this <;> omega

end OMA.R_oeis_a322743_R1_H2_R1
