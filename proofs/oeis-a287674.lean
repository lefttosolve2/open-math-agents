import OMAStatements.S_oeis_a287674
import Mathlib

namespace OMA.A287674Proof

open OMA.S_oeis_a287674

/-- One step of the Fibonacci morphism on words. -/
def sg (w : List ℕ) : List ℕ := w.flatMap fibSigma

theorem sg_append (u v : List ℕ) : sg (u ++ v) = sg u ++ sg v := by
  simp [sg, List.flatMap_append]

theorem fib_succ (k : ℕ) : fib (k + 1) = sg (fib k) := by
  unfold fib sg
  rw [Function.iterate_succ_apply']

theorem fib_zero : fib 0 = [0] := rfl

theorem fib_one : fib 1 = [0, 1] := rfl

/-- `fib (j + 2) = fib (j + 1) ++ fib j`. -/
theorem fib_add_two (j : ℕ) : fib (j + 2) = fib (j + 1) ++ fib j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    calc fib (j + 1 + 2) = sg (fib (j + 2)) := fib_succ (j + 2)
      _ = sg (fib (j + 1)) ++ sg (fib j) := by rw [ih, sg_append]
      _ = fib (j + 1 + 1) ++ fib (j + 1) := by rw [← fib_succ, ← fib_succ]

theorem fib_head (j : ℕ) : ∃ t, fib j = 0 :: t := by
  induction j with
  | zero => exact ⟨[], rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨1 :: sg t, ?_⟩
    rw [fib_succ, ht]
    simp [sg, fibSigma]

theorem fib_prefix_succ (j : ℕ) : fib j <+: fib (j + 1) := by
  rcases j with _ | j
  · exact ⟨[1], rfl⟩
  · exact ⟨fib j, (fib_add_two j).symm⟩

theorem fib_length (j : ℕ) : j + 1 ≤ (fib j).length := by
  induction j with
  | zero => simp [fib_zero]
  | succ j ih =>
    rcases j with _ | j
    · simp [fib_one]
    · rw [fib_add_two, List.length_append]
      obtain ⟨t, ht⟩ := fib_head j
      have h1 : 1 ≤ (fib j).length := by rw [ht]; simp
      omega

/-- Four steps of the morphism. -/
def it4 (w : List ℕ) : List ℕ := sg (sg (sg (sg w)))

theorem it4_append (u v : List ℕ) : it4 (u ++ v) = it4 u ++ it4 v := by
  simp [it4, sg_append]

theorem it4_cons (x : ℕ) (v : List ℕ) : it4 (x :: v) = it4 [x] ++ it4 v := by
  rw [← it4_append]
  rfl

theorem it4_zero : it4 [0] = [0, 1, 0, 0, 1, 0, 1, 0] := rfl

theorem it4_succ (y : ℕ) : it4 [y + 1] = [0, 1, 0, 0, 1] := rfl

theorem fib_add_four (j : ℕ) : fib (j + 4) = it4 (fib j) := by
  rw [fib_succ, fib_succ, fib_succ, fib_succ]
  rfl

/-- The block that a letter contributes after conjugation: 0 -> 010 01001, 1 -> 01001. -/
def blk : ℕ → List ℕ
  | 0 => [0, 1, 0, 0, 1, 0, 0, 1]
  | _ => [0, 1, 0, 0, 1]

/-- The image of a block under the deletion: 0 -> 1001, 1 -> 1. -/
def pm : ℕ → List ℕ
  | 0 => [1, 0, 0, 1]
  | _ => [1]

theorem pm_eq (x : ℕ) : pm x = (fibSigma x).flatMap phi := by
  rcases x with _ | y <;> rfl

theorem conj_blocks (v : List ℕ) :
    it4 v ++ [0, 1, 0, 0, 1] = [0, 1, 0, 0, 1] ++ v.flatMap blk := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [it4_cons, List.append_assoc, ih, List.flatMap_cons]
    rcases x with _ | y
    · rw [it4_zero]
      rfl
    · rw [it4_succ]
      rfl

theorem blocks_head (v r : List ℕ) : ∃ r', v.flatMap blk ++ 0 :: 1 :: r = 0 :: 1 :: r' := by
  rcases v with _ | ⟨x, v⟩
  · exact ⟨r, rfl⟩
  · rcases x with _ | y
    · exact ⟨[0, 0, 1, 0, 0, 1] ++ (v.flatMap blk ++ 0 :: 1 :: r), by simp [blk]⟩
    · exact ⟨[0, 0, 1] ++ (v.flatMap blk ++ 0 :: 1 :: r), by simp [blk]⟩

theorem del_A (r : List ℕ) : del (0 :: 1 :: 0 :: 0 :: 1 :: r) = 1 :: del r := by
  simp [del]

theorem del_BA (r : List ℕ) :
    del (0 :: 1 :: 0 :: 0 :: 1 :: 0 :: 0 :: 1 :: 0 :: 1 :: r) = 1 :: 0 :: 0 :: 1 :: del (0 :: 1 :: r) := by
  simp [del]

theorem key (v r : List ℕ) :
    del (v.flatMap blk ++ 0 :: 1 :: r) = v.flatMap pm ++ del (0 :: 1 :: r) := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    obtain ⟨r', hr'⟩ := blocks_head v r
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc]
    rcases x with _ | y
    · have h1 : blk 0 ++ (v.flatMap blk ++ 0 :: 1 :: r) =
          0 :: 1 :: 0 :: 0 :: 1 :: 0 :: 0 :: 1 :: 0 :: 1 :: r' := by
        rw [hr']
        rfl
      rw [h1, del_BA, ← hr', ih]
      rfl
    · have h1 : blk (y + 1) ++ (v.flatMap blk ++ 0 :: 1 :: r) =
          0 :: 1 :: 0 :: 0 :: 1 :: (v.flatMap blk ++ 0 :: 1 :: r) := rfl
      rw [h1, del_A, ih]
      rfl

/-- The deletion applied to a long enough initial segment of the Fibonacci word. -/
theorem del_fib (j : ℕ) :
    ∃ g, del (fib (j + 6)) = 1 :: ((fib (j + 2)).flatMap phi ++ g) := by
  obtain ⟨t, ht⟩ := fib_head j
  have h1 : fib (j + 6) = it4 (fib (j + 1)) ++ it4 (fib j) := by
    rw [show j + 6 = j + 2 + 4 from rfl, fib_add_four, fib_add_two, it4_append]
  have h2 : it4 (fib j) = [0, 1, 0, 0, 1] ++ 0 :: 1 :: (0 :: it4 t) := by
    rw [ht, it4_cons, it4_zero]
    rfl
  have h3 : fib (j + 6) =
      0 :: 1 :: 0 :: 0 :: 1 :: ((fib (j + 1)).flatMap blk ++ 0 :: 1 :: (0 :: it4 t)) := by
    rw [h1, h2, ← List.append_assoc, conj_blocks, List.append_assoc]
    rfl
  have h4 : (fib (j + 1)).flatMap pm = (fib (j + 2)).flatMap phi := by
    rw [fib_succ (j + 1)]
    unfold sg
    rw [List.flatMap_assoc]
    exact List.flatMap_congr (fun x _ => pm_eq x)
  refine ⟨del (0 :: 1 :: (0 :: it4 t)), ?_⟩
  rw [h3, del_A, key, h4]

theorem length_flatMap_phi (w : List ℕ) : w.length ≤ (w.flatMap phi).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 : 1 ≤ (phi x).length := by
      rcases x with _ | y <;> simp [phi]
    omega

end OMA.A287674Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a287674.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, hg⟩ := OMA.A287674Proof.del_fib (m + 1)
  obtain ⟨s1, hs1⟩ := OMA.A287674Proof.fib_prefix_succ (m + 1)
  obtain ⟨s2, hs2⟩ := OMA.A287674Proof.fib_prefix_succ (m + 1 + 1)
  have hlen : m < ((OMA.S_oeis_a287674.fib (m + 1)).flatMap OMA.S_oeis_a287674.phi).length := by
    have h1 := OMA.A287674Proof.fib_length (m + 1)
    have h2 := OMA.A287674Proof.length_flatMap_phi (OMA.S_oeis_a287674.fib (m + 1))
    omega
  have hpre : (OMA.S_oeis_a287674.fib (m + 1 + 2)).flatMap OMA.S_oeis_a287674.phi =
      (OMA.S_oeis_a287674.fib (m + 1)).flatMap OMA.S_oeis_a287674.phi ++
        ((s1 ++ s2).flatMap OMA.S_oeis_a287674.phi) := by
    rw [← List.flatMap_append, ← List.append_assoc, hs1, hs2]
  unfold OMA.S_oeis_a287674.A286749 OMA.S_oeis_a287674.A287674
  rw [show m + 1 + 1 + 5 = m + 1 + 6 from rfl, hg, show m + 1 + 1 - 1 = m + 1 from rfl,
    List.getD_cons_succ, hpre, List.append_assoc, List.getD_append _ _ _ _ hlen,
    show m + 1 - 1 = m from rfl]
