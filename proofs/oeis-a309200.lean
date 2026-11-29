import OMAStatements.S_oeis_a309200

-- Problem: A309200 is a permutation: m divides C_r when 6m divides r+2, plus a pigeonhole on m+2 rounds
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a309200.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A309200

open OMA.S_oeis_a309200

theorem recurrence (r : ℕ) :
    (r + 2) * catalan (r + 1) = (4 * r + 2) * catalan r := by
  have h := Nat.succ_mul_centralBinom_succ r
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ r)
  calc
    (r + 1) * ((r + 2) * catalan (r + 1)) = 2 * (2 * r + 1) * ((r + 1) * catalan r) := h
    _ = (r + 1) * ((4 * r + 2) * catalan r) := by ring

theorem catalan_pos (r : ℕ) : 0 < catalan r := by
  have h := Nat.centralBinom_pos r
  rw [← succ_mul_catalan_eq_centralBinom] at h
  exact Nat.pos_of_mul_pos_left h

theorem catalan_strict : StrictMono (fun n : ℕ => catalan (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := recurrence (n + 1)
  have hlt : (n + 1 + 2) * catalan (n + 1) < (4 * (n + 1) + 2) * catalan (n + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (catalan_pos _)
  rw [← h] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem mem_used (n x : ℕ) : x ∈ used n ↔ ∃ j < n, a j = x := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    change x ∈ insert (a n) (used n) ↔ _
    rw [Set.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl

theorem choice_mem (n : ℕ) : a n ∈ candidates n (used n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply Nat.sInf_mem
    refine ⟨catalan (n + 1), catalan_pos _, dvd_refl _, ?_⟩
    intro hx
    obtain ⟨j, hj, he⟩ := (mem_used _ _).mp hx
    have hdiv := (ih j hj).2.1
    have hle := Nat.le_of_dvd (catalan_pos _) hdiv
    exact (catalan_strict hj).not_ge (he.symm.le.trans hle)

theorem choices_injective : Function.Injective a := by
  have h {i j : ℕ} (hij : i < j) : a i ≠ a j := by
    intro he
    exact (choice_mem j).2.2 ((mem_used j _).mpr ⟨i, hij, he⟩)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h hij he).elim
  · exact hij
  · exact (h hij he.symm).elim

theorem dvd_catalan {m r : ℕ} (h : 6 * m ∣ r + 2) : m ∣ catalan r := by
  have h₁ : 6 * m ∣ (4 * r + 2) * catalan r := by
    rw [← recurrence]
    exact dvd_mul_of_dvd_left h _
  have h₂ : 6 * m ∣ (4 * r + 2) * catalan r + 6 * catalan r := by
    rw [show (4 * r + 2) * catalan r + 6 * catalan r = (r + 2) * (4 * catalan r) by ring]
    exact dvd_mul_of_dvd_left h _
  have h₃ : 6 * m ∣ 6 * catalan r := (Nat.dvd_add_iff_right h₁).mpr h₂
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6) h₃

theorem positive_in_range {m : ℕ} (hm : 0 < m) : m ∈ Set.range a := by
  by_contra hmiss
  let round (t : ℕ) := 6 * m * t + (6 * m - 3)
  have hr (t : ℕ) : round t + 1 + 2 = 6 * m * (t + 1) := by
    dsimp [round]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hinj : Function.Injective round := by
    intro i j he
    change 6 * m * i + (6 * m - 3) = 6 * m * j + (6 * m - 3) at he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6 * m) (Nat.add_right_cancel he)
  have hle (t : ℕ) : a (round t) ≤ m := by
    apply Nat.sInf_le
    refine ⟨hm, dvd_catalan ⟨t + 1, hr t⟩, ?_⟩
    rintro hx
    obtain ⟨j, _, hj⟩ := (mem_used _ _).mp hx
    exact hmiss ⟨j, hj⟩
  let f (i : Fin (m + 2)) : Fin (m + 1) := ⟨a (round i.val), Nat.lt_succ_of_le (hle _)⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hinj (choices_injective (congrArg Fin.val hij)))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

end A309200

theorem OMA.solution : type_of% @OMA.S_oeis_a309200.main := by
  refine ⟨A309200.choices_injective, Set.ext fun m => ⟨?_, A309200.positive_in_range⟩⟩
  rintro ⟨n, rfl⟩
  exact (A309200.choice_mem n).1
