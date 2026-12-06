import OMAReductions.R_oeis_a322605_R1
import Mathlib
namespace A322605Prefix
open OMA.S_oeis_a322605

private def Desc : List ℕ → Prop
  | b :: a :: t => 0 < a ∧ a < b ∧ ∀ x ∈ t, x ≤ a
  | _ => False

private theorem top_pair (b a : ℕ) (t : List ℕ) (hab : a < b)
    (ht : ∀ x ∈ t, x ≤ a) : reps (b :: a :: t) (a + b) = 1 := by
  have hEq : (((b :: a :: t).toFinset ×ˢ (b :: a :: t).toFinset).filter
      (fun q => q.1 < q.2 ∧ q.1 + q.2 = a+b)) = {(a,b)} := by
    ext ⟨x,y⟩
    simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_cons,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩, hxy, hs⟩
      have hx' : x = b ∨ x ≤ a := hx.imp id (fun h => h.elim le_of_eq (ht x))
      have hy' : y = b ∨ y ≤ a := hy.imp id (fun h => h.elim le_of_eq (ht y))
      rcases hy' with h | h
      · exact ⟨by omega,h⟩
      · rcases hx' with h' | h' <;> omega
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨Or.inr (Or.inl rfl),Or.inl rfl⟩,hab,rfl⟩
  unfold reps
  rw [hEq,Finset.card_singleton]

private theorem descend (l : List ℕ) (h : Desc l) :
    l.headD 0 < next l ∧ Desc (next l :: l) := by
  cases l with
  | nil => exact False.elim h
  | cons b l =>
    cases l with
    | nil => exact False.elim h
    | cons a t =>
      obtain ⟨ha,hab,ht⟩ := h
      have witness : {p : ℕ | (b :: a :: t).headD 0 < p ∧ reps (b :: a :: t) p = 1}.Nonempty :=
        ⟨a+b, show b < a+b by omega, top_pair b a t hab ht⟩
      have hg : b < next (b :: a :: t) := (Nat.sInf_mem witness).1
      refine ⟨hg,ha.trans hab,hg,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hin
      · exact hab.le
      · exact (ht x hin).trans hab.le

private theorem wf (k : ℕ) : Desc (ulamL k) := by
  induction k with
  | zero => simp [ulamL, Desc]
  | succ k ih => exact (descend _ ih).2

private theorem next_of_scan {l : List ℕ} {n : ℕ}
    (h : l.headD 0 < n) (hr : reps l n = 1)
    (hmin : ∀ p : Fin (n - (l.headD 0 + 1)), reps l (l.headD 0 + 1 + p.val) ≠ 1) :
    next l = n := by
  let S : Set ℕ := {p | l.headD 0 < p ∧ reps l p = 1}
  have he : n ∈ S := ⟨h,hr⟩
  have hle : sInf S ≤ n := Nat.sInf_le he
  have ht := Nat.sInf_mem (show S.Nonempty from ⟨n,he⟩)
  change l.headD 0 < sInf S ∧ reps l (sInf S) = 1 at ht
  change sInf S = n
  by_contra hn
  have hlt : sInf S < n := lt_of_le_of_ne hle hn
  let p : Fin (n - (l.headD 0 + 1)) := ⟨sInf S - (l.headD 0 + 1), by omega⟩
  apply hmin p
  have hp : l.headD 0 + 1 + p.val = sInf S := by dsimp [p]; omega
  rw [hp]
  exact ht.2

private theorem old (x k : ℕ) (h : x ∈ ulamL k) : x ∈ ulamL (k + 1) := by
  exact List.mem_cons_of_mem _ h

private theorem keep (x j k : ℕ) (hjk : j ≤ k) (h : x ∈ ulamL j) : x ∈ ulamL k := by
  induction hjk with
  | refl => exact h
  | step hle ih => exact old _ _ ih

private theorem header (k : ℕ) : (ulamL k).headD 0 < (ulamL (k+1)).headD 0 :=
  (descend _ (wf k)).1

private theorem header_le (j k : ℕ) (h : j ≤ k) : (ulamL j).headD 0 ≤ (ulamL k).headD 0 := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (header _).le

private theorem bounded_mem (x k c : ℕ) (hx : x ≤ (ulamL c).headD 0)
    (h : x ∈ ulamL k) : x ∈ ulamL c := by
  induction k with
  | zero => exact keep _ _ _ (Nat.zero_le _) h
  | succ k ih =>
    by_cases hkc : k+1 ≤ c
    · exact keep _ _ _ hkc h
    · change x ∈ next (ulamL k) :: ulamL k at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact False.elim ((hx.trans (header_le c k (by omega))).not_gt (descend _ (wf k)).1)
      · exact ih h'

private theorem seq_0 : ulamL 0 = [2,1] := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_0 : next [2, 1] = 3 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_1 : ulamL 1 = [3, 2, 1] := by
  change next (ulamL 0) :: ulamL 0 = _
  rw [seq_0,step_0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_1 : next [3, 2, 1] = 4 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_2 : ulamL 2 = [4, 3, 2, 1] := by
  change next (ulamL 1) :: ulamL 1 = _
  rw [seq_1,step_1]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_2 : next [4, 3, 2, 1] = 6 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_3 : ulamL 3 = [6, 4, 3, 2, 1] := by
  change next (ulamL 2) :: ulamL 2 = _
  rw [seq_2,step_2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_3 : next [6, 4, 3, 2, 1] = 8 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_4 : ulamL 4 = [8, 6, 4, 3, 2, 1] := by
  change next (ulamL 3) :: ulamL 3 = _
  rw [seq_3,step_3]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_4 : next [8, 6, 4, 3, 2, 1] = 11 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_5 : ulamL 5 = [11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 4) :: ulamL 4 = _
  rw [seq_4,step_4]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_5 : next [11, 8, 6, 4, 3, 2, 1] = 13 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_6 : ulamL 6 = [13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 5) :: ulamL 5 = _
  rw [seq_5,step_5]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_6 : next [13, 11, 8, 6, 4, 3, 2, 1] = 16 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_7 : ulamL 7 = [16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 6) :: ulamL 6 = _
  rw [seq_6,step_6]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_7 : next [16, 13, 11, 8, 6, 4, 3, 2, 1] = 18 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_8 : ulamL 8 = [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 7) :: ulamL 7 = _
  rw [seq_7,step_7]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_8 : next [18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 26 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_9 : ulamL 9 = [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 8) :: ulamL 8 = _
  rw [seq_8,step_8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_9 : next [26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 28 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_10 : ulamL 10 = [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 9) :: ulamL 9 = _
  rw [seq_9,step_9]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_10 : next [28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 36 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_11 : ulamL 11 = [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 10) :: ulamL 10 = _
  rw [seq_10,step_10]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_11 : next [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 38 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_12 : ulamL 12 = [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 11) :: ulamL 11 = _
  rw [seq_11,step_11]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step_12 : next [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 47 := by
  apply next_of_scan
  · decide
  · decide +kernel
  · decide +kernel
private theorem seq_13 : ulamL 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  change next (ulamL 12) :: ulamL 12 = _
  rw [seq_12,step_12]

private def finiteSeq : List ℕ := [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]

private theorem eval_mem (x : ℕ) (hx : x ≤ 44) : IsUlam x ↔ x ∈ finiteSeq := by
  constructor
  · rintro ⟨k,hk⟩
    have hb : x ≤ (ulamL 13).headD 0 := by
      rw [seq_13]
      exact hx.trans (by decide)
    have hp := bounded_mem x k 13 hb hk
    rw [seq_13] at hp
    exact hp
  · intro h
    refine ⟨13,?_⟩
    rw [seq_13]
    exact h

private def Pfin (k : ℕ) : Prop :=
  (∃ u : Fin 45, u.val ∈ finiteSeq ∧ k ≤ 2*u.val ∧ u.val < k) ∧
  ∀ u : Fin 45, u.val ∈ finiteSeq → k ≤ 2*u.val → u.val < k → k-u.val ∈ finiteSeq

private theorem finite_equiv (k : ℕ) (hk : k ≤ 44) : P k ↔ Pfin k := by
  have sub (u : ℕ) : k-u ≤ 44 := (Nat.sub_le _ _).trans hk
  constructor
  · rintro ⟨⟨u,hu,hlo,hhi⟩,hall⟩
    refine ⟨⟨⟨u,by omega⟩,(eval_mem u (by omega)).1 hu,hlo,hhi⟩,?_⟩
    intro u hu hlo hhi
    exact (eval_mem _ (sub _)).1 (hall _ ((eval_mem _ (by omega)).2 hu) hlo hhi)
  · rintro ⟨⟨u,hu,hlo,hhi⟩,hall⟩
    refine ⟨⟨u.val,(eval_mem _ (by omega)).2 hu,hlo,hhi⟩,?_⟩
    intro u hu hlo hhi
    exact (eval_mem _ (sub _)).2
      (hall ⟨u,by omega⟩ ((eval_mem _ (by omega)).1 hu) hlo hhi)

open OMA.R_oeis_a322605_R1 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tableProof : H1 := by
  intro k hk
  rw [finite_equiv k hk]
  unfold Pfin finiteSeq
  interval_cases k <;> decide +kernel

end A322605Prefix

theorem OMA.solution : OMA.R_oeis_a322605_R1.H1 := A322605Prefix.tableProof

