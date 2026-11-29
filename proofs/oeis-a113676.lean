import OMAStatements.S_oeis_a113676
import Mathlib

namespace A113
open OMA.S_oeis_a113676

theorem deploy_append : ∀ (xs ys : List Nat) (s : Nat),
    deploy s (xs ++ ys) = deploy s xs ++ deploy (s + xs.length) ys := by
  intro xs
  induction xs with
  | nil => intro ys s; simp [deploy]
  | cons x xs ih =>
    intro ys s
    have e : s + (x :: xs).length = s + 1 + xs.length := by simp; omega
    rw [e]
    simp only [List.cons_append, deploy, ih, List.append_assoc]

theorem deploy_length : ∀ (xs : List Nat) (s : Nat), (deploy s xs).length = xs.sum := by
  intro xs
  induction xs with
  | nil => intro s; simp [deploy]
  | cons x xs ih => intro s; simp [deploy, ih]

theorem mem_deploy_ge : ∀ (xs : List Nat) (s y : Nat), y ∈ deploy s xs → s ≤ y := by
  intro xs
  induction xs with
  | nil => intro s y h; simp [deploy] at h
  | cons x xs ih =>
    intro s y h
    simp only [deploy, List.mem_append, List.mem_replicate] at h
    rcases h with h | h
    · omega
    · have := ih _ _ h
      omega

theorem gl (l : List Nat) (v : Nat) : (l ++ [v]).getLastD 0 = v := by simp

theorem last_deploy (xs : List Nat) (s z : Nat) (hz : 0 < z) :
    (deploy s (xs ++ [z])).getLastD 0 = s + xs.length := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  rw [deploy_append]
  have e : deploy (s + xs.length) [w + 1]
      = List.replicate w (s + xs.length) ++ [s + xs.length] := by
    simp [deploy, List.replicate_succ']
  rw [e, ← List.append_assoc, gl]

theorem len_le_sum : ∀ xs : List Nat, (∀ y ∈ xs, 1 ≤ y) → xs.length ≤ xs.sum := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    have h1 := h x (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- the new part of each prefix -/
def T : Nat → List Nat
  | 0 => [2]
  | k+1 => deploy (1 + (levinePrefix k).length) (T k)

theorem P1 : ∀ k, levinePrefix (k+1) = levinePrefix k ++ T k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (deploy 1) ih).trans (deploy_append _ _ _)

theorem posL : ∀ k, ∀ y ∈ levinePrefix k, 1 ≤ y := by
  intro k
  cases k with
  | zero => intro y hy; simp [levinePrefix] at hy; omega
  | succ k => intro y hy; exact mem_deploy_ge _ _ _ hy

theorem posT (k : Nat) : ∀ y ∈ T k, 1 ≤ y := by
  intro y hy
  exact posL (k+1) y (by rw [P1]; exact List.mem_append.mpr (Or.inr hy))

theorem lenT : ∀ k, 1 ≤ (T k).length := by
  intro k
  induction k with
  | zero => simp [T]
  | succ k ih =>
    have h1 : (T (k+1)).length = (T k).sum := deploy_length _ _
    have h2 := len_le_sum (T k) (posT k)
    omega

theorem lenL : ∀ k, k + 2 ≤ (levinePrefix k).length := by
  intro k
  induction k with
  | zero => simp [levinePrefix]
  | succ k ih =>
    rw [P1, List.length_append]
    have := lenT k
    omega

theorem lastL (k : Nat) : (levinePrefix (k+1)).getLastD 0 = (levinePrefix k).length := by
  have hne : levinePrefix k ≠ [] := by
    intro h
    have := lenL k
    rw [h] at this
    simp at this
  rcases List.eq_nil_or_concat (levinePrefix k) with h | ⟨ys, z, hys⟩
  · exact absurd h hne
  · rw [List.concat_eq_append] at hys
    have hz : 1 ≤ z := posL k z (by rw [hys]; simp)
    show (deploy 1 (levinePrefix k)).getLastD 0 = (levinePrefix k).length
    rw [hys, last_deploy ys 1 z hz, List.length_append, List.length_singleton, Nat.add_comm]

theorem lastT (k : Nat) : (T k).getLastD 0 = (levinePrefix (k+1)).getLastD 0 := by
  rcases List.eq_nil_or_concat (T k) with h | ⟨ys, z, hys⟩
  · have := lenT k
    rw [h] at this
    simp at this
  · rw [List.concat_eq_append] at hys
    rw [P1 k, hys, ← List.append_assoc, gl, gl]

theorem pre (j : Nat) : ∀ d, ∃ t, levinePrefix (j + d) = levinePrefix j ++ t := by
  intro d
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ T (j + d), ?_⟩
    show levinePrefix (j + d + 1) = _
    rw [P1, ht, List.append_assoc]

theorem gol (m i : Nat) (hi : i < (levinePrefix m).length) :
    golomb i = ((levinePrefix m)[i]?).getD 0 := by
  unfold golomb
  rcases le_total i m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨t, ht⟩ := pre i d
    have hl := lenL i
    rw [ht, List.getElem?_append_left (by omega)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨t, ht⟩ := pre m d
    rw [ht, List.getElem?_append_left hi]

theorem segment_succ (s n : Nat) : OMA.S_oeis_a113676.segment s (n+1) = golomb s :: OMA.S_oeis_a113676.segment (s+1) n := by
  unfold OMA.S_oeis_a113676.segment
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  show golomb (s + (j + 1)) = golomb (s + 1 + j)
  rw [show s + (j + 1) = s + 1 + j by omega]

theorem seg (m : Nat) : ∀ (B A t : List Nat), levinePrefix m = A ++ (B ++ t) →
    OMA.S_oeis_a113676.segment A.length B.length = B := by
  intro B
  induction B with
  | nil => intro A t _; simp [OMA.S_oeis_a113676.segment]
  | cons b B ih =>
    intro A t h
    rw [List.length_cons, segment_succ]
    have hb : golomb A.length = b := by
      rw [gol m A.length (by rw [h]; simp), h]
      simp
    have h' : levinePrefix m = (A ++ [b]) ++ (B ++ t) := by rw [h]; simp
    have := ih (A ++ [b]) t h'
    rw [List.length_append, List.length_singleton] at this
    rw [hb, this]

theorem S : ∀ k, state k = ((levinePrefix k).length, T k) := by
  intro k
  induction k with
  | zero =>
    have h := seg 1 [2] [1, 2] [] rfl
    show ((2 : Nat), OMA.S_oeis_a113676.segment 2 1) = _
    exact Prod.ext rfl h
  | succ k ih =>
    have h1 : state (k+1) = ((state k).1 + (state k).2.length,
        OMA.S_oeis_a113676.segment ((state k).1 + (state k).2.length) (state k).2.sum) := rfl
    rw [h1, ih]
    have hlen : (levinePrefix (k+1)).length = (levinePrefix k).length + (T k).length := by
      rw [P1, List.length_append]
    have hT : (T (k+1)).length = (T k).sum := deploy_length _ _
    have h2 := seg (k+2) (T (k+1)) (levinePrefix (k+1)) [] (by rw [P1 (k+1)]; simp)
    rw [hT, hlen] at h2
    exact Prod.ext hlen.symm h2

theorem main' : (∀ k : Nat, (golombRow (k+2)).length + levine (k+3) = levine (k+4)) ∧
    ((golombRow 1).getLastD 0 = levine 1 ∧
      ∀ k : Nat, (golombRow (k+2)).getLastD 0 = levine (k+3)) := by
  have h2 : ∀ k, (state k).2 = T k := fun k => by rw [S k]
  refine ⟨?_, rfl, ?_⟩
  · intro k
    show (state k).2.length + (levinePrefix (k+1)).getLastD 0 = (levinePrefix (k+2)).getLastD 0
    rw [h2, lastL, lastL, P1 k, List.length_append]
    omega
  · intro k
    show (state k).2.getLastD 0 = (levinePrefix (k+1)).getLastD 0
    rw [h2]
    exact lastT k

end A113

theorem OMA.solution : type_of% @OMA.S_oeis_a113676.main := A113.main'
