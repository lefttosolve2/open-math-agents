import OMAStatements.S_oeis_a385590
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace OMA.S_oeis_a385590
open Finset
open Nat (fib)

lemma step (t : ℕ) : start (t + 1) = start t + fib (t + 1) * fib (t + 2) := by
  unfold start
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show (t + 2) % 2 = t % 2 by omega, Nat.fib_add_two (n := t + 1)]
    rw [Nat.fib_add_two (n := t)] at ih ⊢
    nlinarith only [ih]

lemma canonical (a b u v : ℕ) (hb : 0 < b) : ∃ r j, r < b ∧ a*u+b*v = a*r+b*j :=
  ⟨u%b, v+a*(u/b), Nat.mod_lt _ hb, by nlinarith only [congrArg (a * ·) (Nat.mod_add_div u b)]⟩

lemma unique {t r s j k} (hr : r < fib (t+1)) (hs : s < fib (t+1))
    (h : entry t r j = entry t s k) : r = s ∧ j = k := by
  simp only [entry, Nat.add_assoc, Nat.add_left_cancel_iff] at h
  have hm : fib t*r ≡ fib t*s [MOD fib (t+1)] := by
    simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % fib (t+1)) h
  have e : r = s := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs]
    using hm.cancel_left_of_coprime (Nat.fib_coprime_fib_succ t).symm
  subst s
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

def Tail (t v : ℕ) := ∃ u w, v = entry t u w

lemma shift (t r j : ℕ) : entry (t+1) j r = entry t r (width t r+j) := by
  simp only [entry, width, step, Nat.fib_add_two (n := t)]
  ring

lemma next_iff (t v : ℕ) : Tail (t+1) v ↔ ∃ r j, r < fib (t+1) ∧ v = entry t r (width t r+j) := by
  constructor
  · rintro ⟨u, w, rfl⟩
    obtain ⟨r,j,hr,h⟩ := canonical (fib (t+1+1)) (fib (t+1)) w u (Nat.fib_pos.mpr (by omega))
    exact ⟨r,j,hr, by rw [← shift]; unfold entry; omega⟩
  · rintro ⟨r,j,_,rfl⟩
    exact ⟨j,r,(shift ..).symm⟩

lemma anti {i j v} (h : i ≤ j) (hj : Tail j v) : Tail i v := by
  induction h with
  | refl => exact hj
  | step _ ih => obtain ⟨r,k,_,he⟩ := (next_iff ..).1 hj; exact ih ⟨r,_,he⟩

lemma outside (x : Cell) : ¬ Tail (x.block+1) (value x) := by
  intro h
  obtain ⟨r,j,hr,he⟩ := (next_iff ..).1 h
  obtain ⟨e,f⟩ := unique x.row.isLt hr he
  have := x.column.isLt
  rw [← e] at f
  omega

lemma covers (v : ℕ) (hv : 0 < v) : ∃ x : Cell, value x = v := by
  have h0 : Tail 0 v := ⟨0,v-1, by simp [entry,start]; omega⟩
  have stop : ¬ Tail (v+5) v := by
    rintro ⟨u,w,he⟩
    have := Nat.le_fib_self (n := v+5+1) (by omega)
    simp only [entry,start] at he
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (fib (v+5+1))
    omega
  suffices ∀ t, ¬ Tail t v → ∃ x : Cell, value x = v from this _ stop
  intro t
  induction t with
  | zero => exact fun h => (h h0).elim
  | succ t ih =>
    intro hn
    by_cases ha : Tail t v
    · obtain ⟨u,w,rfl⟩ := ha
      obtain ⟨r,j,hr,h⟩ := canonical (fib t) (fib (t+1)) u w (Nat.fib_pos.mpr (by omega))
      have e : entry t u w = entry t r j := by unfold entry; omega
      have hj : j < width t r := by
        by_contra! hg
        exact hn ((next_iff ..).2 ⟨r,j-width t r,hr,by simpa [Nat.add_sub_of_le hg] using e⟩)
      exact ⟨⟨t,⟨r,hr⟩,⟨j,hj⟩⟩,e.symm⟩
    · exact ih ha

lemma inj : Function.Injective value := by
  intro x y he
  have block_le (x y : Cell) (he : value x = value y) : x.block ≤ y.block := by
    by_contra! h
    exact outside y (anti h (he ▸ ⟨x.row,x.column,rfl⟩))
  have e := le_antisymm (block_le x y he) (block_le y x he.symm)
  obtain ⟨t,r,j⟩ := x
  obtain ⟨u,s,k⟩ := y
  change t = u at e
  subst u
  obtain ⟨a,b⟩ := unique r.isLt s.isLt he
  cases Fin.ext a; cases Fin.ext b; rfl
lemma affine_alt (m : ℕ) (hm : 0 < m) (A B : ℤ) :
    (∑ j ∈ range (m + 2), (-1 : ℤ) ^ (j + 1) * ((m + 1).choose j : ℤ) * (A + B * j)) = 0 := by
  have hw : (∑ j ∈ range (m + 2), (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (j : ℤ)) = 0 := by
    rw [sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
    calc _ = ∑ j ∈ range (m + 1), -((m + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ j * (m.choose j : ℤ)) := by
          refine sum_congr rfl fun j _ => ?_
          have h := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m j)
          push_cast at h ⊢; rw [pow_succ]; linear_combination -((-1 : ℤ) ^ j) * h.symm
      _ = 0 := by rw [← mul_sum, Int.alternating_sum_range_choose_of_ne (by omega : m ≠ 0), mul_zero]
  calc _ = ∑ j ∈ range (m + 2), ((-A) * ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)) +
        (-B) * ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) * (j : ℤ))) := sum_congr rfl fun j _ => by rw [pow_succ]; ring
    _ = 0 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw, Int.alternating_sum_range_choose_of_ne (by omega : m + 1 ≠ 0)]; ring

lemma row_identity (t r : ℕ) (hr : r < fib (t + 1)) :
    rowSum t r = if width t r < 3 then (-1 : ℤ) ^ width t r else 0 := by
  match t with
  | 0 | 1 =>
    have : r = 0 := by simpa using hr
    subst r; decide
  | t + 2 =>
    have h : 3 ≤ width (t+2) r :=
      (Nat.fib_mono (show 4 ≤ t+4 by omega)).trans (Nat.le_add_right ..)
    rw [if_neg (by omega)]
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' h
    simpa [rowSum, entry, e] using affine_alt (m+1) (by omega)
      ((start (t+2) : ℤ) + fib (t+2) * (r : ℤ)) (fib (t+3))

end OMA.S_oeis_a385590

open OMA.S_oeis_a385590 in
theorem OMA.solution : type_of% @OMA.S_oeis_a385590.main :=
  ⟨⟨fun x => by have := Nat.fib_pos.mpr (by omega : 0 < x.block + 1); unfold value entry start; positivity,
    fun v hv => let ⟨x, hx⟩ := covers v hv; ⟨x, hx, fun _ hy => inj (hy.trans hx.symm)⟩⟩,
   row_identity⟩
