import OMAStatements.S_oeis_a340138
import Mathlib

open OMA.S_oeis_a340138

namespace OMA.P340138

theorem h1 (n : ℕ) : term (n + 1) ∉ history n :=
  (Nat.sInf_mem ⟨10 * ((history n).sum + 1) + root (term n), fun h => by
    have := List.le_sum_of_mem h; omega, by omega, 0, by omega, by
    simp [term, root]; split <;> omega⟩ : term (n + 1) ∈ _).1

theorem hB {a n : ℕ} (h : a ≤ n) : term a ∈ history n :=
  Nat.le_induction (by cases a <;> simp [term, history]) (fun _ _ => List.mem_cons_of_mem _) n h

theorem hC {m : ℕ} : ∀ {n}, m ∈ history n → ∃ i, term i = m
  | 0, h => ⟨0, (List.mem_singleton.1 h).symm⟩
  | n + 1, h => (List.mem_cons.1 h).elim (⟨n + 1, ·.symm⟩) hC

theorem ti : Function.Injective term :=
  .of_lt_imp_ne fun
    | _, 0, h, _ => nomatch h
    | _, c + 1, h, e => h1 c (e ▸ hB (Nat.le_of_lt_succ h))

theorem D {d m : ℕ} (hi : {n | root (term n) = d}.Infinite) (hm : 0 < m) (hd : hasDigit m d) :
    ∃ n, term n = m :=
  by_contra fun hn => (Set.finite_Iic m).not_infinite <|
    Set.infinite_of_injOn_mapsTo (hs := hi) (ti.comp Nat.succ_injective).injOn
      fun n (h : root (term n) = d) => Nat.sInf_le ⟨fun h => hn (hC h), hm, h ▸ hd⟩

end OMA.P340138

open OMA.P340138 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340138.main := by
  refine ⟨ti, fun m => ?_⟩
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨0, rfl⟩
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber fun n =>
    (⟨root (term n), by unfold root; split <;> omega⟩ : Fin 10)
  obtain ⟨j, a, b⟩ : ∃ j, 10 ^ j ≤ m ∧ m < 10 ^ j * 10 :=
    ⟨_, Nat.pow_log_le_self 10 hm.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 10) m⟩
  have b := Nat.div_lt_of_lt_mul b
  have c := Nat.div_pos a (by positivity)
  have := d.2
  generalize hr : m / 10 ^ j = r at b c
  refine D (d := r) (.of_image term <| Set.infinite_of_injective_forall_mem
    (f := fun k => 90 * k + 9 * ((r + 10 - d) % 10) + r) (fun _ _ h => by simpa using h)
    fun k => ?_) hm ⟨j, a, by omega⟩
  obtain ⟨n, hn⟩ := D ((Set.infinite_coe_iff.1 hd).mono fun _ => Fin.val_eq_of_eq)
    (m := 90 * k + 9 * ((r + 10 - d) % 10) + r) (by omega) ⟨0, by omega, by simp; omega⟩
  exact ⟨n, by simp only [Set.mem_ofPred_eq, hn, root]; split <;> omega, hn⟩
