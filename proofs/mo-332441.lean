import OMAStatements.S_mo_332441

/- References:
Mikhail Tikhomirov, Shifts-induced group of a toroidal cube, 2019, https://mathoverflow.net/questions/332441
Alexa-Lin, binary cube construction note for mo-332441, 2026, https://lefttosolve.com/p/mo-332441
-/

-- Problem: Shifts-induced group of a toroidal cube
-- Upstream: formal-conjectures statements/mo-332441.lean:0 (declaration OMA.S_mo_332441.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_332441

namespace OMA.ToroidalCube

private abbrev Point := Fin 5 → ZMod 2

private def flip (C : Finset (Fin 5)) (i : Fin 5) (y : Point) : Equiv.Perm Point :=
  shift Cᶜ i y

private theorem flip_apply {C : Finset (Fin 5)} {i : Fin 5} (hi : i ∉ C)
    (y x : Point) (j : Fin 5) :
    flip C i y x j =
      if j = i then x j + (if ∀ c ∈ C, x c = y c then 1 else 0) else x j := by
  have h : OnLayer Cᶜ i y x ↔ ∀ c ∈ C, x c = y c := by
    simp only [OnLayer, Finset.mem_compl, not_not]
    exact ⟨fun h c hc => h c hc (fun e => hi (e ▸ hc)), fun h c hc _ => h c hc⟩
  change (if OnLayer Cᶜ i y x then Function.update x i (x i + 1) else x) j = _
  by_cases hc : ∀ c ∈ C, x c = y c
  · rw [if_pos (h.mpr hc)]
    by_cases hj : j = i
    · subst j
      simp [if_pos hc]
    · simp [hj]
  · simp [if_neg (h.not.mpr hc), hc]

private theorem pair_apply {i a b : Fin 5} (hi : i ∉ ({a, b} : Finset (Fin 5)))
    (y x : Point) (j : Fin 5) :
    flip {a, b} i y x j =
      if j = i then x j + (if x a = y a ∧ x b = y b then 1 else 0) else x j := by
  simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using flip_apply hi y x j

private theorem triple_apply {i a b c : Fin 5} (hi : i ∉ ({a, b, c} : Finset (Fin 5)))
    (y x : Point) (j : Fin 5) :
    flip {a, b, c} i y x j =
      if j = i then x j + (if (x a = y a ∧ x b = y b) ∧ x c = y c then 1 else 0)
      else x j := by
  simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, and_assoc]
    using flip_apply hi y x j

private theorem bit_cancel : ∀ z : ZMod 2, z + 1 + 1 = z := by decide

private theorem bit_ne : ∀ r v : ZMod 2, r + 1 = v ↔ r ≠ v := by decide

private theorem bit_cases : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide

private theorem add_twice (p : Prop) [Decidable p] (z : ZMod 2) :
    z + (if p then 1 else 0) + (if p then 1 else 0) = z := by
  by_cases hp : p <;> simp [hp, bit_cancel]

private theorem add_controls (p q : Prop) [Decidable p] [Decidable q] (r v z : ZMod 2) :
    z + (if r = v ∧ q then 1 else 0) +
        (if r + (if p then 1 else 0) = v ∧ q then 1 else 0) =
      z + (if p ∧ q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r = v <;>
    simp [hp, hq, hr, bit_ne, bit_cancel]

private theorem add_split (p : Prop) [Decidable p] (r z : ZMod 2) :
    z + (if p ∧ r = 0 then 1 else 0) + (if p ∧ r = 1 then 1 else 0) =
      z + (if p then 1 else 0) := by
  rcases bit_cases r with (rfl | rfl) <;> by_cases hp : p <;> simp [hp]

private theorem flip_commutator {i s a b c : Fin 5}
    (hi : i ∉ ({s, a, b, c} : Finset (Fin 5)))
    (hs : s ∉ ({a, b, c} : Finset (Fin 5))) (y : Point) :
    flip {a, b, c} i y = flip {a, b} s y * flip {s, c} i y *
      flip {a, b} s y * flip {s, c} i y := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hs
  have hiABC : i ∉ ({a, b, c} : Finset (Fin 5)) := by simpa using hi.2
  have hsAB : s ∉ ({a, b} : Finset (Fin 5)) := by simpa using ⟨hs.1, hs.2.1⟩
  have hiSC : i ∉ ({s, c} : Finset (Fin 5)) := by simpa using ⟨hi.1, hi.2.2.2⟩
  have A := pair_apply hsAB y
  have B := pair_apply hiSC y
  have T := triple_apply hiABC y
  apply Equiv.ext
  intro x
  funext j
  simp only [Equiv.Perm.mul_apply, A, B, T]
  by_cases hji : j = i
  · subst j
    simp only [hi.1, (Ne.symm hi.2.1), (Ne.symm hi.2.2.1), (Ne.symm hi.2.2.2), (Ne.symm hs.1), (Ne.symm hs.2.1),
      (Ne.symm hs.2.2), (Ne.symm hi.1), if_false, if_true]
    exact (add_controls (x a = y a ∧ x b = y b) (x c = y c) (x s) (y s) (x i)).symm
  · by_cases hjs : j = s
    · subst j
      simp only [hji, (Ne.symm hi.2.1), (Ne.symm hi.2.2.1), (Ne.symm hs.1), (Ne.symm hs.2.1), if_false, if_true]
      exact (add_twice (x a = y a ∧ x b = y b) (x s)).symm
    · simp only [hji, hjs, if_false]

private theorem flip_split {i a b c : Fin 5}
    (hi : i ∉ ({a, b, c} : Finset (Fin 5)))
    (hc : c ∉ ({a, b} : Finset (Fin 5))) (y : Point) :
    flip {a, b} i y =
      flip {a, b, c} i (Function.update y c 1) * flip {a, b, c} i (Function.update y c 0) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hc
  have hiAB : i ∉ ({a, b} : Finset (Fin 5)) := by simpa using ⟨hi.1, hi.2.1⟩
  have hiABC : i ∉ ({a, b, c} : Finset (Fin 5)) := by simpa using hi
  apply Equiv.ext
  intro x
  funext j
  simp only [Equiv.Perm.mul_apply, pair_apply hiAB, triple_apply hiABC]
  by_cases hji : j = i
  · subst j
    simp only [(Ne.symm hi.1), (Ne.symm hi.2.1), (Ne.symm hi.2.2), if_false, if_true,
      Function.update_of_ne (Ne.symm hc.1), Function.update_of_ne (Ne.symm hc.2), Function.update_self]
    exact (add_split (x a = y a ∧ x b = y b) (x c) (x i)).symm
  · simp only [hji, if_false]

private theorem flip_mem {C : Finset (Fin 5)} {i : Fin 5} (hi : i ∉ C) (y : Point) :
    flip C i y ∈ G 2 5 (5 - C.card) := by
  apply Subgroup.subset_closure
  exact ⟨Cᶜ, i, Finset.mem_compl.mpr hi, y, by simp [Finset.card_compl], rfl⟩

private theorem spare {C : Finset (Fin 5)} {i : Fin 5} (hi : i ∉ C) (hC : C.card ≤ 3) :
    ∃ s : Fin 5, s ≠ i ∧ s ∉ C := by
  have hcard : (insert i C).card < (Finset.univ : Finset (Fin 5)).card := by
    simp [Finset.card_insert_of_notMem hi]
    omega
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨s, fun h => hs (Finset.mem_insert.mpr (Or.inl h)),
    fun h => hs (Finset.mem_insert.mpr (Or.inr h))⟩

private theorem two_le_three : G 2 5 2 ≤ G 2 5 3 := by
  apply (Subgroup.closure_le _).2
  rintro σ ⟨S, i, hi, y, hS, rfl⟩
  have hC : Sᶜ.card = 3 := by simp [Finset.card_compl, hS]
  have hiC : i ∉ Sᶜ := by simpa using hi
  have hflip : flip Sᶜ i y = shift S i y := by simp [flip]
  rw [← hflip]
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := Finset.card_eq_three.mp hC
  rw [h] at hiC ⊢
  obtain ⟨s, hsi, hs⟩ := spare hiC (h ▸ hC).le
  have hiAll : i ∉ ({s, a, b, c} : Finset (Fin 5)) := by
    simpa [Finset.mem_insert, Ne.symm hsi] using hiC
  have hsAB : s ∉ ({a, b} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs ⊢
    exact ⟨hs.1, hs.2.1⟩
  have hiSC : i ∉ ({s, c} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiAll ⊢
    exact ⟨hiAll.1, hiAll.2.2.2⟩
  have hsc : s ≠ c := fun he => hs (by simp [he])
  have hA : flip {a, b} s y ∈ G 2 5 3 := by
    simpa [Finset.card_pair hab] using flip_mem hsAB y
  have hB : flip {s, c} i y ∈ G 2 5 3 := by
    simpa [Finset.card_pair hsc] using flip_mem hiSC y
  rw [flip_commutator hiAll hs y]
  exact (G 2 5 3).mul_mem ((G 2 5 3).mul_mem ((G 2 5 3).mul_mem hA hB) hA) hB

private theorem three_le_two : G 2 5 3 ≤ G 2 5 2 := by
  apply (Subgroup.closure_le _).2
  rintro σ ⟨S, i, hi, y, hS, rfl⟩
  have hC : Sᶜ.card = 2 := by simp [Finset.card_compl, hS]
  have hiC : i ∉ Sᶜ := by simpa using hi
  have hflip : flip Sᶜ i y = shift S i y := by simp [flip]
  rw [← hflip]
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp hC
  rw [h] at hiC ⊢
  obtain ⟨c, hci, hc⟩ := spare hiC (by rw [Finset.card_pair hab]; decide)
  have hiABC : i ∉ ({a, b, c} : Finset (Fin 5)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiC ⊢
    exact ⟨hiC.1, hiC.2, Ne.symm hci⟩
  have hcard : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact Finset.card_eq_three.mpr ⟨a, b, c, hab, Ne.symm hc.1, Ne.symm hc.2, rfl⟩
  rw [flip_split hiABC hc y]
  apply (G 2 5 2).mul_mem <;> simpa [hcard] using flip_mem hiABC _

theorem groups_equal : G 2 5 2 = G 2 5 3 :=
  le_antisymm two_le_three three_le_two

end OMA.ToroidalCube

theorem OMA.solution : type_of% @OMA.S_mo_332441.main := by
  exact ⟨2, 5, 2, by decide, by decide, by decide, OMA.ToroidalCube.groups_equal⟩
