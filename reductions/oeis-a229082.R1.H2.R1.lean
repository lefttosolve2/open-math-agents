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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Each explicit path is checked for coverage, distinctness, primality and endpoints. -/
lemma finite_paths (n : ℕ) (hn : 2 ≤ n) (bound : n ≤ 45) (hne : n ≠ 4) :
  ∃ B : List (Fin (n + 1)),
    B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩ := by
  interval_cases n <;> first
    | contradiction
    | exact ⟨([2, 1] : List (Fin 3)), by decide +kernel⟩
    | exact ⟨([2, 1] : List (Fin 4)), by decide +kernel⟩
    | exact ⟨([2, 4, 5, 1] : List (Fin 6)), by decide +kernel⟩
    | exact ⟨([2, 4, 5, 1] : List (Fin 7)), by decide +kernel⟩
    | exact ⟨([2, 5, 4, 7, 1] : List (Fin 8)), by decide +kernel⟩
    | exact ⟨([2, 7, 4, 5, 8, 1] : List (Fin 9)), by decide +kernel⟩
    | exact ⟨([2, 7, 4, 5, 8, 1] : List (Fin 10)), by decide +kernel⟩
    | exact ⟨([2, 10, 5, 8, 4, 7, 1] : List (Fin 11)), by decide +kernel⟩
    | exact ⟨([2, 10, 11, 7, 4, 5, 8, 1] : List (Fin 12)), by decide +kernel⟩
    | exact ⟨([2, 10, 11, 7, 4, 5, 8, 1] : List (Fin 13)), by decide +kernel⟩
    | exact ⟨([2, 7, 4, 10, 11, 13, 5, 8, 1] : List (Fin 14)), by decide +kernel⟩
    | exact ⟨([2, 7, 14, 13, 10, 11, 4, 5, 8, 1] : List (Fin 15)), by decide +kernel⟩
    | exact ⟨([2, 7, 14, 13, 10, 11, 4, 5, 8, 1] : List (Fin 16)), by decide +kernel⟩
    | exact ⟨([2, 16, 14, 8, 5, 10, 11, 13, 4, 7, 1] : List (Fin 17)), by decide +kernel⟩
    | exact ⟨([2, 14, 8, 17, 7, 16, 4, 10, 11, 13, 5, 1] : List (Fin 18)), by decide +kernel⟩
    | exact ⟨([2, 14, 8, 17, 7, 16, 4, 10, 11, 13, 5, 1] : List (Fin 19)), by decide +kernel⟩
    | exact ⟨([2, 16, 14, 19, 10, 5, 8, 17, 11, 13, 4, 7, 1] : List (Fin 20)), by decide +kernel⟩
    | exact ⟨([2, 16, 14, 19, 5, 8, 10, 20, 13, 4, 17, 11, 7, 1] : List (Fin 21)), by decide +kernel⟩
    | exact ⟨([2, 16, 14, 19, 5, 8, 10, 20, 13, 4, 17, 11, 7, 1] : List (Fin 22)), by decide +kernel⟩
    | exact ⟨([2, 16, 22, 7, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 23)), by decide +kernel⟩
    | exact ⟨([2, 16, 22, 7, 19, 23, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 24)), by decide +kernel⟩
    | exact ⟨([2, 16, 22, 7, 19, 23, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 25)), by decide +kernel⟩
    | exact ⟨([2, 22, 7, 16, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1] : List (Fin 26)), by decide +kernel⟩
    | exact ⟨([2, 26, 7, 16, 22, 25, 23, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 27)), by decide +kernel⟩
    | exact ⟨([2, 26, 7, 16, 22, 25, 23, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 28)), by decide +kernel⟩
    | exact ⟨([2, 26, 23, 22, 7, 16, 28, 25, 19, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 29)), by decide +kernel⟩
    | exact ⟨([2, 26, 23, 22, 25, 19, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1] : List (Fin 30)), by decide +kernel⟩
    | exact ⟨([2, 26, 23, 22, 25, 19, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1] : List (Fin 31)), by decide +kernel⟩
    | exact ⟨([2, 31, 14, 19, 23, 22, 26, 7, 29, 25, 28, 16, 17, 11, 10, 13, 20, 4, 5, 8, 1] : List (Fin 32)), by decide +kernel⟩
    | exact ⟨([2, 26, 23, 19, 25, 14, 28, 22, 31, 32, 16, 17, 7, 29, 8, 11, 10, 13, 20, 4, 5, 1] : List (Fin 33)), by decide +kernel⟩
    | exact ⟨([2, 26, 23, 19, 25, 14, 28, 22, 31, 32, 16, 17, 7, 29, 8, 11, 10, 13, 20, 4, 5, 1] : List (Fin 34)), by decide +kernel⟩
    | exact ⟨([2, 26, 23, 19, 32, 31, 25, 34, 22, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1] : List (Fin 35)), by decide +kernel⟩
    | exact ⟨([2, 35, 26, 23, 19, 32, 31, 25, 34, 22, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1] : List (Fin 36)), by decide +kernel⟩
    | exact ⟨([2, 35, 26, 23, 19, 32, 31, 25, 34, 22, 14, 8, 17, 11, 7, 29, 13, 4, 20, 10, 5, 16, 28, 1] : List (Fin 37)), by decide +kernel⟩
    | exact ⟨([2, 35, 26, 37, 31, 32, 19, 23, 22, 25, 34, 29, 7, 16, 28, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 38)), by decide +kernel⟩
    | exact ⟨([2, 35, 26, 37, 31, 32, 19, 23, 22, 14, 34, 38, 25, 16, 28, 7, 29, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 39)), by decide +kernel⟩
    | exact ⟨([2, 35, 26, 37, 31, 32, 19, 23, 22, 14, 34, 38, 25, 16, 28, 7, 29, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 40)), by decide +kernel⟩
    | exact ⟨([2, 35, 40, 26, 37, 31, 32, 19, 23, 22, 14, 34, 38, 25, 16, 28, 7, 29, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 41)), by decide +kernel⟩
    | exact ⟨([2, 35, 40, 26, 37, 31, 32, 41, 22, 7, 16, 28, 29, 38, 34, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1] : List (Fin 42)), by decide +kernel⟩
    | exact ⟨([2, 35, 40, 26, 37, 31, 32, 41, 22, 7, 16, 28, 29, 38, 34, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1] : List (Fin 43)), by decide +kernel⟩
    | exact ⟨([2, 35, 40, 26, 43, 31, 37, 32, 41, 22, 7, 16, 28, 29, 38, 34, 17, 19, 23, 25, 14, 8, 11, 10, 13, 20, 4, 5, 1] : List (Fin 44)), by decide +kernel⟩
    | exact ⟨([2, 35, 40, 26, 43, 34, 22, 41, 25, 23, 29, 38, 37, 7, 16, 44, 28, 19, 32, 31, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 45)), by decide +kernel⟩
    | exact ⟨([2, 35, 40, 26, 43, 34, 22, 41, 25, 23, 29, 38, 37, 7, 16, 44, 28, 19, 32, 31, 14, 8, 17, 11, 10, 13, 20, 4, 5, 1] : List (Fin 46)), by decide +kernel⟩

lemma nonzero_residue (one : H1) (two : H2) (n : ℕ) (hn : 45 < n)
    (h : n % 3 ≠ 0) :
  ∃ B : List (Fin (n + 1)),
    B.Nodup ∧ (∀ x, x ∈ B ↔ ¬ 3 ∣ x.val) ∧
    B.IsChain (fun x y => (2 * (x.val ^ 2 + y.val) + 1).Prime) ∧
    B.head? = some ⟨2, by omega⟩ ∧ B.getLast? = some ⟨1, by omega⟩ := by
  have cases : n % 3 = 1 ∨ n % 3 = 2 := by omega
  exact cases.elim (one n hn) (two n hn)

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
  · rw [List.head?_map, start]
    rfl
  · rw [List.getLast?_map, finish]
    rfl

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
