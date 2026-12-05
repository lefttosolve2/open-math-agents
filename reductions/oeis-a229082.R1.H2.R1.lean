import OMAReductions.R_oeis_a229082_R1

/-!
# Prime-edge paths on the nonmultiples of three

For n divisible by three, enlarging the interval from n − 1 to n adds no
eligible vertex. Inclusion preserves all edge labels and both endpoints.
The explicit lists below settle every allowed n through 45. This leaves only
the two nonzero residue classes above 45 as independent existence questions.
-/

namespace OMA.R_oeis_a229082_R1_H2_R1

/-- Upper endpoints congruent to one modulo three, beyond the verified range. -/
def H1 : Prop := ∀ (n : ℕ) (hn : 45 < n), n % 3 = 1 →
  ∃ B : List (Fin (n + 1)),
    B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩

/-- Upper endpoints congruent to two modulo three, beyond the verified range. -/
def H2 : Prop := ∀ (n : ℕ) (hn : 45 < n), n % 3 = 2 →
  ∃ B : List (Fin (n + 1)),
    B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩

lemma nonzero_residue (one : H1) (two : H2) (n : ℕ) (hn : 45 < n)
    (h : n % 3 ≠ 0) :
  ∃ B : List (Fin (n + 1)),
    B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩ := by
  have residues : n % 3 = 1 ∨ n % 3 = 2 := by omega
  exact residues.elim (one n hn) (two n hn)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Each explicit path is checked for coverage, distinctness, primality and endpoints. -/
lemma finite_paths (n : ℕ) (hn : 2 ≤ n) (bound : n ≤ 45) (hne : n ≠ 4) :
  ∃ B : List (Fin (n + 1)),
    B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩ := by
  by_cases at_2 : n = 2
  · subst n
    exact ⟨[2, 1], by decide +kernel⟩
  by_cases at_3 : n = 3
  · subst n
    exact ⟨[2, 1], by decide +kernel⟩
  by_cases at_5 : n = 5
  · subst n
    exact ⟨[2, 4, 5, 1], by decide +kernel⟩
  by_cases at_6 : n = 6
  · subst n
    exact ⟨[2, 4, 5, 1], by decide +kernel⟩
  by_cases at_7 : n = 7
  · subst n
    exact ⟨[2, 5, 4, 7, 1], by decide +kernel⟩
  by_cases at_8 : n = 8
  · subst n
    exact ⟨[2, 7, 4, 5, 8, 1], by decide +kernel⟩
  by_cases at_9 : n = 9
  · subst n
    exact ⟨[2, 7, 4, 5, 8, 1], by decide +kernel⟩
  by_cases at_10 : n = 10
  · subst n
    exact ⟨[2, 10, 5, 8, 4, 7, 1], by decide +kernel⟩
  by_cases at_11 : n = 11
  · subst n
    exact ⟨[2, 10, 11, 7, 4, 5, 8, 1], by decide +kernel⟩
  by_cases at_12 : n = 12
  · subst n
    exact ⟨[2, 10, 11, 7, 4, 5, 8, 1], by decide +kernel⟩
  by_cases at_13 : n = 13
  · subst n
    exact ⟨[2, 7, 4, 10, 11, 13, 5, 8, 1], by decide +kernel⟩
  by_cases at_14 : n = 14
  · subst n
    exact ⟨[2, 7, 14, 13, 10, 11, 4, 5, 8, 1], by decide +kernel⟩
  by_cases at_15 : n = 15
  · subst n
    exact ⟨[2, 7, 14, 13, 10, 11, 4, 5, 8, 1], by decide +kernel⟩
  by_cases at_16 : n = 16
  · subst n
    exact ⟨[2, 16, 14, 8, 5, 10, 11, 13, 4, 7, 1], by decide +kernel⟩
  by_cases at_17 : n = 17
  · subst n
    exact ⟨[2, 14, 8, 17, 7, 16, 4, 10, 11, 13, 5, 1], by decide +kernel⟩
  by_cases at_18 : n = 18
  · subst n
    exact ⟨[2, 14, 8, 17, 7, 16, 4, 10, 11, 13, 5, 1], by decide +kernel⟩
  by_cases at_19 : n = 19
  · subst n
    exact ⟨[2, 16, 14, 19, 10, 5, 8, 17, 11, 13, 4, 7, 1], by decide +kernel⟩
  by_cases at_20 : n = 20
  · subst n
    exact ⟨[2, 16, 14, 19, 5, 8, 10, 20, 13, 4, 17, 11, 7, 1], by decide +kernel⟩
  by_cases at_21 : n = 21
  · subst n
    exact ⟨[2, 16, 14, 19, 5, 8, 10, 20, 13, 4, 17, 11, 7, 1], by decide +kernel⟩
  by_cases at_22 : n = 22
  · subst n
    exact ⟨[2, 16, 22, 7, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_23 : n = 23
  · subst n
    exact ⟨[2, 16, 22, 7, 19, 23, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_24 : n = 24
  · subst n
    exact ⟨[2, 16, 22, 7, 19, 23, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_25 : n = 25
  · subst n
    exact ⟨[2, 22, 7, 16, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_26 : n = 26
  · subst n
    exact ⟨[2, 26, 7, 16, 22, 25, 23, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_27 : n = 27
  · subst n
    exact ⟨[2, 26, 7, 16, 22, 25, 23, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_28 : n = 28
  · subst n
    exact ⟨[2, 26, 23, 22, 7, 16, 28, 25, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_29 : n = 29
  · subst n
    exact ⟨[2, 26, 23, 22, 25, 19, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1], by decide +kernel⟩
  by_cases at_30 : n = 30
  · subst n
    exact ⟨[2, 26, 23, 22, 25, 19, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1], by decide +kernel⟩
  by_cases at_31 : n = 31
  · subst n
    exact ⟨[2, 31, 14, 19, 23, 22, 26, 7, 29, 25, 28, 16, 17, 11, 10, 13, 20, 4, 5, 8, 1], by decide +kernel⟩
  by_cases at_32 : n = 32
  · subst n
    exact ⟨[2, 26, 23, 19, 25, 14, 28, 22, 31, 32, 16, 17, 7, 29, 8, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_33 : n = 33
  · subst n
    exact ⟨[2, 26, 23, 19, 25, 14, 28, 22, 31, 32, 16, 17, 7, 29, 8, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_34 : n = 34
  · subst n
    exact ⟨[2, 26, 23, 19, 32, 31, 25, 34, 22, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1], by decide +kernel⟩
  by_cases at_35 : n = 35
  · subst n
    exact ⟨[2, 35, 26, 23, 19, 32, 31, 25, 34, 22, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1], by decide +kernel⟩
  by_cases at_36 : n = 36
  · subst n
    exact ⟨[2, 35, 26, 23, 19, 32, 31, 25, 34, 22, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1], by decide +kernel⟩
  by_cases at_37 : n = 37
  · subst n
    exact ⟨[2, 35, 26, 37, 31, 32, 19, 23, 22, 25, 34, 29, 7, 16, 28, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_38 : n = 38
  · subst n
    exact ⟨[2, 35, 26, 37, 31, 32, 19, 23, 22, 14, 34, 38, 25, 16, 28, 7, 29, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_39 : n = 39
  · subst n
    exact ⟨[2, 35, 26, 37, 31, 32, 19, 23, 22, 14, 34, 38, 25, 16, 28, 7, 29, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_40 : n = 40
  · subst n
    exact ⟨[2, 35, 40, 26, 37, 31, 32, 19, 23, 22, 14, 34, 38, 25, 16, 28, 7, 29, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_41 : n = 41
  · subst n
    exact ⟨[2, 35, 40, 26, 37, 31, 32, 41, 22, 7, 16, 28, 29, 38, 34, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_42 : n = 42
  · subst n
    exact ⟨[2, 35, 40, 26, 37, 31, 32, 41, 22, 7, 16, 28, 29, 38, 34, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_43 : n = 43
  · subst n
    exact ⟨[2, 35, 40, 26, 43, 31, 37, 32, 41, 22, 7, 16, 28, 29, 38, 34, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_44 : n = 44
  · subst n
    exact ⟨[2, 35, 40, 26, 43, 34, 22, 41, 25, 23, 29, 38, 37, 7, 16, 44, 28, 19, 32, 31, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  by_cases at_45 : n = 45
  · subst n
    exact ⟨[2, 35, 40, 26, 43, 34, 22, 41, 25, 23, 29, 38, 37, 7, 16, 44, 28, 19, 32, 31, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1], by decide +kernel⟩
  interval_cases n <;> omega

/-- The only vertex outside the image of `Fin.castSucc` is the new upper endpoint. -/
lemma extend_across_multiple (n : ℕ) (hn : 2 ≤ n) (hd : 3 ∣ n + 1)
    (B : List (Fin (n + 1))) (nd : B.Nodup)
    (cover : ∀ x, x ∈ B ↔ ¬ 3 ∣ x.val)
    (chain : B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime))
    (start : B.head? = some ⟨2, by omega⟩) (finish : B.getLast? = some ⟨1, by omega⟩) :
  ∃ C : List (Fin (n + 2)),
    C.Nodup ∧ (∀ x, x ∈ C ↔ ¬ 3 ∣ x.val) ∧
    C.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    C.head? = some ⟨2, by omega⟩ ∧ C.getLast? = some ⟨1, by omega⟩ := by
  let f : Fin (n + 1) → Fin (n + 2) := Fin.castSucc
  have inj : Function.Injective f := by
    intro a b eq
    exact Fin.ext (congrArg Fin.val eq)
  refine ⟨B.map f, List.Nodup.map inj nd, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (cover y).mp hy
    · intro hx
      have lt : x.val < n + 1 := by
        by_contra h
        have bound := x.isLt
        have eq : x.val = n + 1 := by omega
        rw [eq] at hx
        exact hx hd
      let y : Fin (n + 1) := ⟨x.val, lt⟩
      exact List.mem_map.mpr ⟨y, (cover y).mpr hx, Fin.ext rfl⟩
  · simpa only [List.isChain_map] using chain
  · rw [List.head?_map, start] <;> rfl
  · rw [List.getLast?_map, finish] <;> rfl

theorem main : H1 → H2 → OMA.R_oeis_a229082_R1.H2 := by
  intro one two n hn hne
  by_cases small : n ≤ 45
  · exact finite_paths n hn small hne
  by_cases rem : n % 3 = 0
  · cases n with
    | zero => omega
    | succ k =>
      obtain ⟨B, nd, cover, chain, start, finish⟩ :=
        nonzero_residue one two k (by omega) (by omega)
      exact extend_across_multiple k (by omega) (Nat.dvd_of_mod_eq_zero rem)
        B nd cover chain start finish
  · exact nonzero_residue one two n (by omega) rem

end OMA.R_oeis_a229082_R1_H2_R1
