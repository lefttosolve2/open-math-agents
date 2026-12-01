import OMAStatements.S_mo_91238
import Mathlib

-- Write c for the threshold of x and f for `move d c`, so T x = x.map f. Every element above c is
-- a positive multiple of d (a non-multiple r has mark r = max 0 r ≤ c), and f keeps the
-- multiples of d among multiples of d, so the marks of T x equal those of x and T x has the same
-- threshold. Hence T (T x) = (T x).map f, and x ++ T x is related to its image under f, which is
-- strictly increasing and only moves positive integers. For d = 2 and d = 1 the list [1] already
-- separates the two shifts.

namespace OMA.Proof_mo_91238

open OMA.S_mo_91238

theorem mult_one {d : ℕ} (hd : 0 < d) {r : ℚ} (h : Multiple d r) : Multiple 1 r := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(k + 1) * d - 1, ?_⟩
  have : (k + 1) * d - 1 + 1 = (k + 1) * d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero k) hd.ne'))
  rw [this]; push_cast; ring

theorem mult_add {d : ℕ} {r : ℚ} (h : Multiple d r) : Multiple d (r + d) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, by push_cast; ring⟩

theorem mark_le (d : ℕ) (x : List ℚ) (r : ℚ) (hr : r ∈ x) : mark d r ≤ threshold d x := by
  induction x with
  | nil => simp at hr
  | cons a l ih =>
    simp only [threshold, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hr with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem above_mult (d : ℕ) (x : List ℚ) (r : ℚ) (hr : r ∈ x) (h : threshold d x < r) :
    Multiple d r := by
  classical
  by_contra hm
  have := mark_le d x r hr
  simp only [mark, hm, if_false] at this
  linarith [le_max_right (0 : ℚ) r]

theorem mark_move (d : ℕ) (x : List ℚ) (r : ℚ) (hr : r ∈ x) :
    mark d (move d (threshold d x) r) = mark d r := by
  classical
  unfold move
  split_ifs with h
  · have hm := above_mult d x r hr h
    simp only [mark, hm, mult_add hm, if_true]
  · rfl

theorem threshold_shift (d : ℕ) (x : List ℚ) :
    threshold d (upperShift d x) = threshold d x := by
  have : (List.map (mark d ∘ move d (threshold d x)) x) = List.map (mark d) x := by
    apply List.map_congr_left
    intro r hr
    exact mark_move d x r hr
  show (List.map (mark d) (List.map (move d (threshold d x)) x)).foldr max 0 = threshold d x
  rw [List.map_map, this]; rfl

theorem strictMono_move (d : ℕ) (c : ℚ) : StrictMono (move d c) := by
  intro a b hab
  unfold move
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  split_ifs with h1 h2 h2 <;> linarith

theorem related_map {d : ℕ} (hd : 0 < d) (c : ℚ) (L : List ℚ)
    (hL : ∀ r ∈ L, c < r → Multiple d r) : Related L (L.map (move d c)) := by
  unfold Related
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro r hr
  refine ⟨?_, ?_, ?_⟩
  · intro h1
    unfold move
    split_ifs with h
    · exact mult_one hd (mult_add (hL r hr h))
    · exact h1
  · intro h1
    unfold move
    split_ifs with h
    · exact absurd (mult_one hd (hL r hr h)) h1
    · rfl
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro u _
    exact (strictMono_move d c).lt_iff_lt.symm

theorem main_proof : (∀ d : ℕ, 0 < d → Uniform (upperShift d)) ∧
    upperShift 2 ≠ upperShift 1 := by
  refine ⟨fun d hd x => ?_, ?_⟩
  · have e1 : upperShift d (upperShift d x) = (upperShift d x).map (move d (threshold d x)) := by
      show List.map (move d (threshold d (upperShift d x))) (upperShift d x) = _
      rw [threshold_shift]
    rw [e1]
    have e2 : upperShift d x = x.map (move d (threshold d x)) := rfl
    rw [e2, ← List.map_append]
    apply related_map hd
    intro r hr h
    rcases List.mem_append.1 hr with h1 | h1
    · exact above_mult d x r h1 h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
      unfold move at h ⊢
      split_ifs at h ⊢ with h'
      · exact mult_add (above_mult d x a ha h')
      · exact absurd h' (not_lt.2 (le_of_lt h) |> fun _ => by linarith)
  · intro h
    have := congrFun h [1]
    classical
    have m2 : ¬ Multiple 2 (1 : ℚ) := by
      rintro ⟨k, hk⟩
      have : (1 : ℚ) ≥ 2 := by
        rw [hk]; push_cast
        nlinarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
      norm_num at this
    have m1 : Multiple 1 (1 : ℚ) := ⟨0, by norm_num⟩
    simp only [upperShift, threshold, mark, move, List.map_cons, List.map_nil, List.foldr_cons,
      List.foldr_nil, m2, m1, if_true, if_false] at this
    norm_num at this

end OMA.Proof_mo_91238

open OMA.Proof_mo_91238 in
theorem OMA.solution : type_of% @OMA.S_mo_91238.main := main_proof
