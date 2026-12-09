import TriangleUniversalDenominatorGrowth
import RealDissections
import PhysicalLatticeTable

/-! The fixed-order exponential lower bound also holds when the denominator is
required to clear all geometric perfect dissections with arbitrary real side lengths. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable
namespace TriLower.TwoTile

/-- A single integer clears the normalized sides of every real perfect dissection
of a fixed order, as in `TriLower.uniform_real_side_denominator`. -/
def UniversalRealDenominator (n E : ℕ) : Prop :=
  ∀ {L : ℝ} {S : Set Plane} {side : Fin n → ℝ} {T : Fin n → Set Plane},
    IsEquilateralTriangle L S → (∀ i, IsEquilateralTriangle (side i) (T i)) →
    (⋃ i,T i)=S → (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) →
    (∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) →
    ∃ z : Fin n → ℕ, ∀ i, (z i : ℝ)=(E:ℝ)/L*side i

/-- Every admissible board realizes a geometric dissection with the specified row lengths. -/
theorem Board.certified {D t u : ℕ} {rest : List Tile} (b : Board D t u rest) :
    CertifiedTable D (rows D t u rest).get := by
  let L := rows D t u rest
  have apart (i j : Fin L.length) (ne : i ≠ j) :
      (L.get i).d ≠ (L.get j).d ∧ Separated (L.get i) (L.get j) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact b.apart.rel_get_of_lt lt
    · have q := b.apart.rel_get_of_lt gt
      exact ⟨q.1.symm,separated_symm q.2⟩
  refine ⟨fun i => b.nonzero _ (List.get_mem L i),fun i j ne => (apart i j ne).1,
    fun i => b.bounded _ (List.get_mem L i),fun i j ne => (apart i j ne).2,?_⟩
  intro x y hx hy hs
  obtain ⟨q,hq,hi⟩ := b.cover x y hx hy hs
  obtain ⟨i,hi'⟩ := (List.mem_iff_get (l:=L)).mp hq
  exact ⟨i,hi' ▸ hi⟩

/-- Every real universal denominator clears the original row lengths on a board. -/
theorem UniversalRealDenominator.board {n E : ℕ} (h : UniversalRealDenominator n E) :
    UniversalBoardDenominator n E := by
  intro D t u rest len b
  let L := rows D t u rest
  have hn : L.length = n := by simpa [L,rows] using len
  subst n
  have hD : 0 < D := by have g := b.gap (rootTile t) (by simp [rows]); omega
  obtain ⟨outer,shape,cover,dis,perfect⟩ := b.certified.physical hD
  obtain ⟨grid,cert⟩ := h outer shape cover dis perfect
  intro q hq
  obtain ⟨i,rfl⟩ := (List.mem_iff_get (l:=L)).mp hq
  exact ⟨grid i,by simpa [div_mul_eq_mul_div] using (cert i).symm⟩

/-- Every positive denominator shared by all real dissections of order n obeys this bound. -/
theorem universal_real_denominator_growth {n E : ℕ} (hn : 15 ≤ n) (he : 0 < E)
    (h : UniversalRealDenominator n E) : 47*2^((n-15)/4)-8 ≤ E :=
  universal_board_denominator_growth hn he h.board

/-- For each order from fifteen on, a universal denominator exists and its least
positive possible value obeys the stated exponential bound. -/
theorem least_real_denominator_growth {n : ℕ} (hn : 15 ≤ n) :
    ∃ E : ℕ, IsLeast {e : ℕ | 0<e ∧ UniversalRealDenominator n e} E ∧ 47*2^((n-15)/4)-8 ≤ E := by
  classical
  obtain ⟨E,pos,h⟩ := uniform_real_side_denominator n
  have ex : ∃ e : ℕ, 0<e ∧ UniversalRealDenominator n e := ⟨E,pos,h⟩
  have ok := Nat.find_spec ex
  exact ⟨Nat.find ex,⟨ok,fun _ he => Nat.find_min' ex he⟩,universal_real_denominator_growth hn ok.1 ok.2⟩

end TriLower.TwoTile
