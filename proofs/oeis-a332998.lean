import OMAStatements.S_oeis_a332998
import Mathlib

namespace OMA.P332998

open OMA.S_oeis_a332998

private theorem left_node (n : ℕ) (hn : 0 < n) : node (2*n) = twice (node n) := by
  rw [node]
  simp [show ¬ 2*n<2 by omega, show (2*n)%2=0 by omega, show (2*n)/2=n by omega]

private theorem right_node (n : ℕ) (hn : 0 < n) : node (2*n+1) = shifted (node n) := by
  rw [node]
  simp [show ¬ 2*n+1<2 by omega, show (2*n+1)%2≠0 by omega, show (2*n+1)/2=n by omega]

private def bounded : ℕ → ℕ → Node
  | 0,_ => ⟨0,0,0⟩
  | depth+1,n =>
    if n<2 then (if n=0 then ⟨0,0,0⟩ else ⟨1,0,0⟩)
    else if n%2=0 then twice (bounded depth (n/2)) else shifted (bounded depth (n/2))

private theorem bounded_exact (depth n : ℕ) (hn : n<depth) : bounded depth n = node n := by
  induction depth generalizing n with
  | zero => omega
  | succ depth ih =>
    rw [bounded,node]
    by_cases small : n<2
    · simp only [if_pos small]
    · simp only [if_neg small,ih (n/2) (by omega)]

private theorem small_value (n : ℕ) (hn : n<16) : a n = (bounded 16 n).hits := by
  rw [bounded_exact 16 n hn]
  rfl

private theorem child_bound (j : ℕ) : a j ≤ a (j/2)+1 := by
  by_cases small : j<2
  · rw [small_value j (by omega),small_value (j/2) (by omega)]
    interval_cases j <;> decide
  have hp : 0<j/2 := by omega
  rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with he | ho
  · have hh := left_node (j/2) hp
    rw [← he] at hh
    simp [a,hh,twice]
  · have hh := right_node (j/2) hp
    rw [← ho] at hh
    simp only [a,hh,shifted]
    omega

private def pos (t : ℕ) := 7*2^(t+1)-1

private theorem pos_step (t : ℕ) : pos (t+1)=2*pos t+1 := by
  have hp : 0 < 2^(t+1) := pow_pos (by decide) _
  simp only [pos,pow_succ (2:ℕ) (t+1)]
  omega

private theorem pos_pos (t : ℕ) : 0<pos t := by
  have hp : 0 < 2^(t+1) := pow_pos (by decide) _
  unfold pos
  omega

private theorem at_pos (t : ℕ) : node (pos t)=⟨1,1,t+2⟩ := by
  induction t with
  | zero =>
    rw [← bounded_exact 16 (pos 0) (by decide)]
    decide
  | succ t ih =>
    rw [pos_step,right_node (pos t) (pos_pos t),ih]
    rfl

private theorem before_pos (t j : ℕ) (hj : j<pos t) : a j<t+2 := by
  induction t generalizing j with
  | zero =>
    change j<13 at hj
    rw [small_value j (by omega)]
    exact (show ∀ k : Fin 13, (bounded 16 k.val).hits<2 by decide) ⟨j,hj⟩
  | succ t ih =>
    rw [pos_step] at hj
    by_cases hp : j/2<pos t
    · have h := ih (j/2) hp
      have b := child_bound j
      omega
    · have eq : j=2*pos t := by omega
      subst j
      rw [a,left_node _ (pos_pos t),at_pos]
      simp [twice]

private theorem controls : (List.range 16).map a = [0,0,0,1,0,0,1,1,0,1,0,0,1,2,1,2] := by
  have same : (List.range 16).map a = (List.range 16).map (fun n => (bounded 16 n).hits) := by
    apply List.map_congr_left
    intro n hn
    exact small_value n (List.mem_range.mp hn)
  rw [same]
  decide

theorem result : type_of% @OMA.S_oeis_a332998.main := by
  intro n hn
  obtain ⟨t,rfl⟩ : ∃ t, n=t+2 := ⟨n-2,by omega⟩
  rw [show (t+2)-1=t+1 by omega]
  exact ⟨congrArg Node.hits (at_pos t),fun j hj => ne_of_lt (before_pos t j hj)⟩

end OMA.P332998

theorem OMA.solution : type_of% @OMA.S_oeis_a332998.main := OMA.P332998.result
