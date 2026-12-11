import SquaredRectangleEncoding
import SquaredRectangleCoverage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace TriLower.SquareNetwork

abbrev Edge := ℕ × ℕ

private def adj (E : List Edge) (k : ℕ) := E.filterMap fun (a,b) =>
  if a=k then some b else if b=k then some a else none

private theorem adj_count (E : List Edge) (k : ℕ) :
    (adj E k).length = (E.filter fun e => e.1 == k).length +
      (E.filter fun e => e.2 == k).length - (E.filter fun e => e.1 == k && e.2 == k).length := by
  have go : (adj E k).length + (E.filter fun e => e.1 == k && e.2 == k).length =
      (E.filter fun e => e.1 == k).length + (E.filter fun e => e.2 == k).length := by
    induction E with
    | nil => rfl
    | cons e E ih =>
      rcases e with ⟨a,b⟩
      by_cases ha : a=k <;> by_cases hb : b=k <;> simp_all [adj] <;> omega
  omega

private def flux (k : ℕ) (h : ℕ → ℝ) (e : Edge) : ℝ :=
  (if e.1=k then h e.2-h e.1 else 0) - (if e.2=k then h e.2-h e.1 else 0)

private theorem adj_sum (E : List Edge) (k : ℕ) (h : ℕ → ℝ) :
    ((adj E k).map h).sum - ((adj E k).length : ℝ)*h k =
      (E.map (flux k h)).sum := by
  induction E with
  | nil => simp [adj]
  | cons e E ih =>
    rcases e with ⟨a,b⟩
    by_cases ha : a=k <;> by_cases hb : b=k <;>
      simp_all [adj,flux,add_mul] <;> linarith

private theorem length_filter {E : List Edge} (hn : E.Nodup) (p : Edge → Bool) :
    (E.filter p).length = (E.toFinset.filter fun e => p e).card := by
  rw [←List.toFinset_card_of_nodup (hn.filter p)]
  congr 1
  ext e
  simp

/-- Kirchhoff's law on at most eight distinct pairs of ordered levels forces two
equal edge drops. The internal degree bound includes both incoming and outgoing edges. -/
theorem ordered_graph_repeats {E : Finset Edge} {v : ℕ} {h : ℕ → ℝ}
    (hv : 2 ≤ v ∧ v ≤ 6) (count : 2 ≤ E.card ∧ E.card ≤ 8)
    (bound : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < v)
    (bottom : ∃ e ∈ E, e.1=0) (top : ∃ e ∈ E, e.2+1=v)
    (atLevel : ∀ k, 0<k → k+1<v →
      (∃ e ∈ E, e.1=k) ∧ (∃ e ∈ E, e.2=k) ∧
        3 ≤ (E.filter fun e => e.1=k).card + (E.filter fun e => e.2=k).card)
    (balance : ∀ k, 0<k → k+1<v →
      (∑ e ∈ E.filter (fun e => e.1=k), (h e.2-h e.1)) =
      (∑ e ∈ E.filter (fun e => e.2=k), (h e.2-h e.1))) :
    ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ h e.2-h e.1 = h f.2-h f.1 := by
  classical
  obtain ⟨g,hg,encoded⟩ := encode_graph v (fun e => decide (e∈E))
  let L := edges v g
  have nd : L.Nodup := by
    change (edges v g).Nodup
    rw [encoded]
    exact (possible_nodup v).filter _
  have mem (e : Edge) : e∈L ↔ e∈E := by
    change e ∈ edges v g ↔ _
    rw [encoded,List.mem_filter]
    simp only [decide_eq_true_eq,mem_possible]
    exact ⟨And.right,fun he => ⟨bound _ he,he⟩⟩
  have setEq : L.toFinset = E := by ext e; simpa using mem e
  have len : L.length=E.card := by rw [←setEq,List.toFinset_card_of_nodup nd]
  have size (k) : (neighbors v g k).length =
      (E.filter fun e => e.1=k).card + (E.filter fun e => e.2=k).card := by
    change (adj L k).length=_
    have loop : (L.filter fun e => e.1 == k && e.2 == k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have lt := (bound e ((mem e).mp he)).1
      simp only [Bool.and_eq_true,beq_iff_eq]
      omega
    rw [adj_count,loop,List.length_nil,Nat.sub_zero,length_filter nd,length_filter nd,setEq]
    simp
  obtain ⟨a,ha,ax⟩ := bottom
  obtain ⟨b,hb,bx⟩ := top
  have ok : admissible v g = true := by
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true]
    refine ⟨⟨⟨⟨len ▸ count.1,len ▸ count.2⟩,a,(mem a).mpr ha,by simpa using ax⟩,
      b,(mem b).mpr hb,by simpa using bx⟩,?_⟩
    intro j hj
    have lt := List.mem_range.mp hj
    obtain ⟨⟨e,he,xe⟩,⟨f,hf,xf⟩,degree⟩ := atLevel (j+1) (by omega) (by omega)
    exact ⟨⟨⟨f,(mem f).mpr hf,by simpa using xf⟩,
          ⟨e,(mem e).mpr he,by simpa using xe⟩⟩,(size _) ▸ degree⟩
  have flow : harmonic v g h := by
    intro k hk hi
    have bal := balance k hk hi
    have fsum : ∑ e∈E, flux k h e = 0 := by
      simp only [flux,Finset.sum_sub_distrib,←Finset.sum_filter]
      exact sub_eq_zero.mpr (by simpa only [Finset.sum_sub_distrib] using bal)
    have summed := List.sum_toFinset (flux k h) nd
    rw [setEq,fsum] at summed
    have hh := adj_sum L k h
    change ((adj L k).length : ℝ)*h k = ((adj L k).map h).sum
    linarith
  obtain ⟨e,he,f,hf,ne,eq⟩ := small_network_repeats hv hg ok flow
  exact ⟨e,(mem e).mp he,f,(mem f).mp hf,ne,eq⟩

end TriLower.SquareNetwork
