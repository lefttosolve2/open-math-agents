import SquaredRectangleNetwork
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup

namespace TriLower.SquareNetwork
private def encode {α : Type*} (p : α → Bool) : List α → ℕ
  | [] => 0
  | a :: l => Nat.bit (p a) (encode p l)

private theorem encode_lt {α : Type*} (p : α → Bool) (l : List α) :
    encode p l < 2^l.length := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    simp only [encode,List.length_cons,pow_succ]
    cases e : p a <;> simp [Nat.bit] <;> omega

private theorem encoded_bit {α : Type*} (p : α → Bool) (l : List α) (i : ℕ)
    (hi : i < l.length) : (encode p l).testBit i = p l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [encode]
    | succ i =>
      simp only [encode,Nat.testBit_bit_succ,List.getElem_cons_succ]
      exact ih i (by simpa using hi)

private theorem encoded_filter {α : Type*} (l : List α) (p : α → Bool) :
    ((l.zipIdx.filter fun e => (encode p l).testBit e.2).map Prod.fst) = l.filter p := by
  have eq : l.zipIdx.filter (fun e => (encode p l).testBit e.2) =
      l.zipIdx.filter (fun e => p e.1) := by
    apply List.filter_congr
    rintro ⟨a,i⟩ hm
    obtain ⟨bound,eq⟩ := List.mem_zipIdx' hm
    exact (encoded_bit p l i bound).trans (congrArg p eq.symm)
  rw [eq]
  calc
    _ = (l.zipIdx.map Prod.fst).filter p := (List.filter_map (p := p) (f := Prod.fst)).symm
    _ = _ := by rw [List.zipIdx_map_fst]

/-- Every subset of the ordered pairs of levels has a bounded enumerator code. -/
theorem encode_graph (v : ℕ) (p : ℕ × ℕ → Bool) :
    ∃ g < 2^(possible v).length, edges v g = (possible v).filter p :=
  ⟨encode p (possible v),encode_lt _ _,encoded_filter _ _⟩

@[simp] theorem mem_possible {v : ℕ} {e : ℕ × ℕ} :
    e ∈ possible v ↔ e.1 < e.2 ∧ e.2 < v := by
  rcases e with ⟨a,b⟩
  simp [possible,List.mem_flatMap,List.mem_map,and_comm]

theorem possible_nodup (v : ℕ) : (possible v).Nodup := by
  induction v with
  | zero => decide
  | succ v ih =>
    simp only [possible,List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    apply List.nodup_append.mpr
    refine ⟨ih,?_,?_⟩
    · exact List.Nodup.map (fun _ _ eq => congrArg Prod.fst eq) List.nodup_range
    · intro x hx y hy eq
      have lt := mem_possible.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      subst x
      omega

end TriLower.SquareNetwork
