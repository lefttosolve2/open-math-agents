import OMAStatements.S_oeis_a329411

/-!
# Existence of the lexicographically earliest sequence for OEIS A329411
Source: Eric Angelini, Jean-Marc Falcoz and M. F. Hasler (2019), https://oeis.org/A329411 .
Proof formalization: AndrewG179.
-/

namespace OMA.S_oeis_a329411

private noncomputable def bigPrime (x : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (2*x+3)).choose

private theorem bigPrime_spec (x : ℕ) : 2*x+3 ≤ bigPrime x ∧ (bigPrime x).Prime :=
  (Nat.exists_infinite_primes (2*x+3)).choose_spec

private noncomputable def walk : ℕ → ℕ
  | 0 => 1
  | i+1 => bigPrime (walk i) - walk i

private theorem walk_step (i : ℕ) :
    walk i < walk (i+1) ∧ Nat.Prime (walk i + walk (i+1)) := by
  obtain ⟨h, hp⟩ := bigPrime_spec (walk i)
  change walk i < bigPrime (walk i) - walk i ∧
    Nat.Prime (walk i + (bigPrime (walk i) - walk i))
  exact ⟨by omega, by convert hp using 1 <;> omega⟩

theorem nonempty : ∃ f, Valid f := by
  have hm : StrictMono walk := strictMono_nat_of_lt_succ (fun i => (walk_step i).1)
  have hpos (i : ℕ) : 0 < walk i := by
    have h := hm.monotone (Nat.zero_le i)
    change 1 ≤ walk i at h
    omega
  refine ⟨walk, hpos, hm.injective, ?_⟩
  intro i
  obtain ⟨hab, hpab⟩ := walk_step i
  obtain ⟨hbc, hpbc⟩ := walk_step (i+1)
  have hpac : ¬ Nat.Prime (walk i + walk (i+2)) := by
    intro h
    have h₁ := hpab.eq_two_or_odd
    have h₂ := hpbc.eq_two_or_odd
    have h₃ := h.eq_two_or_odd
    have h₀ := hpos i
    change walk (i + 1) < walk (i + 2) at hbc
    change walk (i + 1) + walk (i + 2) = 2 ∨ (walk (i + 1) + walk (i + 2)) % 2 = 1 at h₂
    omega
  change Nat.Prime (walk (i+1) + walk (i+2)) at hpbc
  simp [hpab, hpac, hpbc]

private abbrev Witness := {a : ℕ → ℕ // Valid a}

private def Agree (f g : ℕ → ℕ) (n : ℕ) : Prop := ∀ i < n, f i = g i

private def Possible (w : Witness) (n x : ℕ) : Prop :=
  ∃ v : Witness, Agree v.val w.val n ∧ v.val n = x

private theorem possible_self (w : Witness) (n : ℕ) : ∃ x, Possible w n x :=
  ⟨w.val n, w, fun _ _ => rfl, rfl⟩

private noncomputable def refineW (w : Witness) (n : ℕ) : Witness := by
  classical
  exact Classical.choose (Nat.find_spec (possible_self w n))

private theorem refine_spec (w : Witness) (n : ℕ) :
    Agree (refineW w n).val w.val n ∧
    ∀ x, Possible w n x → (refineW w n).val n ≤ x := by
  classical
  have h := Classical.choose_spec (Nat.find_spec (possible_self w n))
  change Agree (Classical.choose (Nat.find_spec (possible_self w n))).val w.val n ∧ _
  refine ⟨h.1, ?_⟩
  intro x hx
  change (Classical.choose (Nat.find_spec (possible_self w n))).val n ≤ x
  rw [h.2]
  exact Nat.find_min' (possible_self w n) hx

private theorem earliest (start : Witness) : ∃ f, Valid f ∧ ∀ g, Valid g → ∀ i : ℕ,
    (∀ j < i, f j = g j) → f i ≤ g i := by
  classical
  let s : ℕ → Witness := Nat.rec start (fun n w => refineW w n)
  let f : ℕ → ℕ := fun i => (s (i+1)).val i
  have agreesEarlier (n : ℕ) : ∀ i < n, (s n).val i = f i := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact ((refine_spec (s n) n).1 i h).trans (ih i h)
      · rfl
  have vf : Valid f := by
    refine ⟨fun i => ((s (i+1)).property.1 i), ?_, ?_⟩
    · intro i j e
      let t := i+j+1
      have hi : i < t := by dsimp [t]; omega
      have hj : j < t := by dsimp [t]; omega
      exact (s t).property.2.1 ((agreesEarlier t i hi).trans (e.trans (agreesEarlier t j hj).symm))
    · intro i
      have h := (s (i+3)).property.2.2 i
      rw [agreesEarlier (i+3) i (by omega), agreesEarlier (i+3) (i+1) (by omega),
        agreesEarlier (i+3) (i+2) (by omega)] at h
      exact h
  refine ⟨f, vf, ?_⟩
  intro g vg i hpre
  apply (refine_spec (s i) i).2
  exact ⟨⟨g, vg⟩, fun j hj => (hpre j hj).symm.trans (agreesEarlier i j hj).symm, rfl⟩


end OMA.S_oeis_a329411

open OMA.S_oeis_a329411 hiding main

theorem OMA.solution : type_of% @OMA.S_oeis_a329411.main := by
  obtain ⟨f, hf⟩ := OMA.S_oeis_a329411.nonempty
  exact OMA.S_oeis_a329411.earliest ⟨f, hf⟩
