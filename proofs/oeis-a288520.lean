import OMAStatements.S_oeis_a288520

namespace A9

open OMA.S_oeis_a288520

def enc : List ℕ → List Bool
  | [] => [true]
  | 0 :: l => false :: true :: false :: enc l
  | 1 :: l => false :: false :: true :: false :: enc l
  | (_ + 2) :: l => true :: false :: enc l

def step : List ℕ → List ℕ
  | [] => []
  | 0 :: l => 1 :: step l
  | 1 :: l => 0 :: 2 :: 2 :: step l
  | (_ + 2) :: l => 0 :: step l

theorem enc0 (l : List ℕ) : enc (0 :: l) = false :: true :: false :: enc l := rfl
theorem enc1 (l : List ℕ) :
    enc (1 :: l) = false :: false :: true :: false :: enc l := rfl
theorem enc2 (b : ℕ) (l : List ℕ) : enc ((b + 2) :: l) = true :: false :: enc l := rfl
theorem enc2' (l : List ℕ) : enc (2 :: l) = true :: false :: enc l := rfl
theorem step0 (l : List ℕ) : step (0 :: l) = 1 :: step l := rfl
theorem step1 (l : List ℕ) : step (1 :: l) = 0 :: 2 :: 2 :: step l := rfl
theorem step2 (b : ℕ) (l : List ℕ) : step ((b + 2) :: l) = 0 :: step l := rfl
theorem step2' (l : List ℕ) : step (2 :: l) = 0 :: step l := rfl

theorem s0 (w : List Bool) :
    scan (false :: true :: false :: w) = false :: false :: true :: false :: scan w := by
  simp [scan]

theorem s1 (w : List Bool) :
    scan (false :: false :: true :: false :: w) =
      false :: true :: false :: true :: false :: true :: false :: scan w := by
  simp [scan]

theorem s2 (w : List Bool) :
    scan (true :: false :: w) = false :: true :: false :: scan w := by
  simp [scan]

theorem st : scan [true] = [true] := by
  simp [scan]

theorem scan_enc : ∀ l : List ℕ, scan (enc l) = enc (step l)
  | [] => st
  | 0 :: l => by
    first
      | rw [enc0, s0, scan_enc l, step0, enc1]
      | simp [enc, step, scan, scan_enc l]
  | 1 :: l => by
    first
      | rw [enc1, s1, scan_enc l, step1, enc0, enc2', enc2']
      | simp [enc, step, scan, scan_enc l]
  | (b + 2) :: l => by
    first
      | rw [enc2, s2, scan_enc l, step2, enc0]
      | simp [enc, step, scan, scan_enc l]

theorem four : ∀ l : List ℕ,
    (enc (step (step (step l)))).length + 2 =
      (enc (step l)).length + 2 * (enc l).length
  | [] => rfl
  | 0 :: l => by
    have h := four l
    simp only [step0, step1, step2', enc0, enc1, enc2', List.length_cons]
    omega
  | 1 :: l => by
    have h := four l
    simp only [step0, step1, step2', enc0, enc1, enc2', List.length_cons]
    omega
  | (b + 2) :: l => by
    have h := four l
    simp only [step0, step1, step2, step2', enc0, enc1, enc2, enc2', List.length_cons]
    omega

def W : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => step (W n)

theorem word_W : ∀ n : ℕ, word (n + 1) = enc (W n)
  | 0 => by
    show scan [false, false] = [false, true, false, true]
    simp [scan]
  | n + 1 => by
    show scan (word (n + 1)) = enc (step (W n))
    rw [word_W n, scan_enc]

theorem lin (n : ℕ) :
    (word (n + 4)).length + 2 = (word (n + 2)).length + 2 * (word (n + 1)).length := by
  have h := four (W n)
  have e1 : word (n + 1) = enc (W n) := word_W n
  have e2 : word (n + 2) = enc (step (W n)) := word_W (n + 1)
  have e4 : word (n + 4) = enc (step (step (step (W n)))) := word_W (n + 3)
  rw [e1, e2, e4]
  exact h

theorem b1 : (word 1).length = 4 :=
  (congrArg List.length (word_W 0)).trans rfl

theorem b2 : (word 2).length = 5 :=
  (congrArg List.length (word_W 1)).trans rfl

theorem b3 : (word 3).length = 8 :=
  (congrArg List.length (word_W 2)).trans rfl

theorem b4 : (word 4).length = 11 :=
  (congrArg List.length (word_W 3)).trans rfl

theorem all : ∀ n : ℕ, (word n).length = a288523 n
  | 0 => by first | rfl | simp [word, a288523]
  | 1 => b1.trans (by first | rfl | simp [a288523])
  | 2 => b2.trans (by first | rfl | simp [a288523])
  | 3 => b3.trans (by first | rfl | simp [a288523])
  | 4 => b4.trans (by first | rfl | simp [a288523])
  | n + 5 => by
    have h4 := all (n + 4)
    have h3 := all (n + 3)
    have h2 := all (n + 2)
    have h1 := all (n + 1)
    have e : a288523 (n + 5) =
        a288523 (n + 4) + a288523 (n + 3) + a288523 (n + 2) - 2 * a288523 (n + 1) := by
      first | rfl | rw [a288523] | simp [a288523]
    have l1 : (word (n + 5)).length + 2 =
        (word (n + 3)).length + 2 * (word (n + 2)).length := lin (n + 1)
    have l0 : (word (n + 4)).length + 2 =
        (word (n + 2)).length + 2 * (word (n + 1)).length := lin n
    omega

end A9

theorem OMA.solution : type_of% @OMA.S_oeis_a288520.main := by
  intro n
  exact A9.all n
