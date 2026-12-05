import OMAStatements.S_mo_237401
import Mathlib

/-!
For a labeled bipartite graph with distinguished sides, each four-cycle uses two rows
and two columns and consists of all four edges of the resulting rectangle. Mark a
covered rectangle with a variable and exclude graphs containing a minimal degree or
minor obstruction. Expanding the two products leaves a Boolean interval of possible
edge sets, giving an explicit polynomial. Summing its coefficients through a threshold
gives the requested cumulative counts. Use the degree-k count minus the degree-(k-1)
count for a prescribed positive exact maximum degree.

Planarity here uses the finite forbidden-minor characterization of Kuratowski and
Wagner. The graph objects have neither an embedding nor a choice of outer face.
-/

namespace FourCycleDistribution
open Finset
variable {α R : Type*} [DecidableEq α] [CommRing R]

def covered (P : Finset (Finset α)) (G : Finset α) := P.filter (· ⊆ G)
def edges (T : Finset (Finset α)) := T.biUnion id

private theorem expand (P : Finset (Finset α)) (G : Finset α) (z : R) :
    z ^ (covered P G).card =
      ∑ T ∈ P.powerset, if edges T ⊆ G then (z-1)^T.card else 0 := by
  classical
  have hh : (covered P G).powerset = P.powerset.filter (fun T => edges T ⊆ G) := by
    ext T
    simp only [mem_powerset, mem_filter, edges, biUnion_subset_iff_forall_subset, id_eq]
    constructor
    · intro h
      exact ⟨fun p hp => (mem_filter.mp (h hp)).1, fun p hp => (mem_filter.mp (h hp)).2⟩
    · rintro ⟨hp,hg⟩ p h
      exact mem_filter.mpr ⟨hp h,hg p h⟩
  have h := Finset.prod_one_add (R := R) (f := fun _ : Finset α => z-1) (covered P G)
  simp only [show 1+(z-1)=z by ring, prod_const] at h
  rw [h, hh, sum_filter]

private theorem countExtensions [Fintype α] (D : Finset α) (a : R) :
    (∑ G ∈ (univ : Finset α).powerset, if D ⊆ G then a else 0) =
      (2:R)^(Fintype.card α-D.card)*a := by
  classical
  rw [← sum_filter, ← Icc_eq_filter_powerset, sum_const, card_Icc_finset (subset_univ D)]
  simp [nsmul_eq_mul]

/-- Two-variable generating function for the occurrences of two families of edge patterns.
Setting the second variable to zero excludes all occurrences of the second family. -/
theorem distribution [Fintype α] (P B : Finset (Finset α)) (z w : R) :
    (∑ G ∈ (univ : Finset α).powerset, z^(covered P G).card * w^(covered B G).card) =
      ∑ T ∈ P.powerset, ∑ U ∈ B.powerset,
        (2:R)^(Fintype.card α-(edges T ∪ edges U).card) *
          ((z-1)^T.card * (w-1)^U.card) := by
  classical
  simp_rw [expand P _ z, expand B _ w, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [← countExtensions]
  apply sum_congr rfl
  intro G _
  by_cases ht : edges T ⊆ G <;> by_cases hu : edges U ⊆ G <;> simp [ht,hu,union_subset_iff]

open Polynomial
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n

/-- A rectangle is indexed by its two distinct rows and two distinct columns. -/
def rectangles (n : ℕ) : Finset (Finset (Edge n)) :=
  let pairs := (univ : Finset (Fin n)).powersetCard 2
  (pairs ×ˢ pairs).image (fun p => p.1 ×ˢ p.2)

def adjacent {n : ℕ} (G : Finset (Edge n)) : Vertex n → Vertex n → Prop
  | .inl i, .inr j | .inr j, .inl i => (i,j) ∈ G
  | _, _ => False

private theorem adjacent_mono {n : ℕ} {G H : Finset (Edge n)} (h : G ⊆ H)
    {x y : Vertex n} (hxy : adjacent G x y) : adjacent H x y := by
  cases x <;> cases y <;> first | exact h hxy | exact hxy

/-- A branch set is connected exactly when every proper nonempty cut has a crossing edge. -/
def connectedPart {n : ℕ} (G : Finset (Edge n)) (S : Finset (Vertex n)) : Prop :=
  S.Nonempty ∧ ∀ A ⊂ S, A.Nonempty →
    ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ adjacent G x y

def hasMinor {n m : ℕ} (G : Finset (Edge n)) (req : Fin m → Fin m → Prop) : Prop :=
  ∃ S : Fin m → Finset (Vertex n),
    (∀ i, connectedPart G (S i)) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    ∀ i j, req i j → ∃ x ∈ S i, ∃ y ∈ S j, adjacent G x y

private theorem minor_mono {n m : ℕ} {G H : Finset (Edge n)} (h : G ⊆ H)
    {req : Fin m → Fin m → Prop} (hm : hasMinor G req) : hasMinor H req := by
  obtain ⟨S,hS,hd,he⟩ := hm
  refine ⟨S,fun i => ⟨(hS i).1,?_⟩,hd,?_⟩
  · intro A ha hn
    obtain ⟨x,hx,y,hy,ho,hxy⟩ := (hS i).2 A ha hn
    exact ⟨x,hx,y,hy,ho,adjacent_mono h hxy⟩
  · intro i j hr
    obtain ⟨x,hx,y,hy,hxy⟩ := he i j hr
    exact ⟨x,hx,y,hy,adjacent_mono h hxy⟩

def incident {n : ℕ} : Vertex n → Edge n → Bool
  | .inl i, e => decide (e.1 = i)
  | .inr j, e => decide (e.2 = j)

/-- By Wagner's characterization, the last two alternatives are exactly nonplanarity.
The first counts degrees in both distinguished color classes. -/
def bad {n : ℕ} (k : ℕ) (G : Finset (Edge n)) : Prop :=
  (∃ v : Vertex n, k < (G.filter (fun e => incident v e)).card) ∨
  hasMinor G (fun i j : Fin 5 => i ≠ j) ∨
  hasMinor G (fun i j : Fin 6 => i.val < 3 ∧ 3 ≤ j.val)

private theorem bad_mono {n k : ℕ} {G H : Finset (Edge n)} (hs : G ⊆ H)
    (hb : bad k G) : bad k H := by
  rcases hb with ⟨v,hk⟩ | h | h
  · exact Or.inl ⟨v,hk.trans_le (card_le_card (filter_subset_filter _ hs))⟩
  · exact Or.inr (Or.inl (minor_mono hs h))
  · exact Or.inr (Or.inr (minor_mono hs h))

noncomputable def obstructions (n k : ℕ) : Finset (Finset (Edge n)) := by
  classical exact univ.filter (Minimal (bad k))

private theorem avoids {n k : ℕ} (G : Finset (Edge n)) :
    (covered (obstructions n k) G).card = 0 ↔ ¬bad k G := by
  classical
  rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨D,hD⟩
    simp [covered,obstructions] at hD
    exact bad_mono hD.2 hD.1.1
  · intro h
    obtain ⟨D,hD,hm⟩ := exists_minimal_le_of_wellFoundedLT (bad k) G h
    exact ⟨D,by simpa [covered,obstructions] using And.intro hm hD⟩

/-- Coefficient r gives the number of labeled balanced bipartite planar graphs
of maximum degree at most k having exactly r unoriented four-cycles. -/
noncomputable def enumerator (n k : ℕ) : ℤ[X] :=
  ∑ T ∈ (rectangles n).powerset, ∑ U ∈ (obstructions n k).powerset,
    (2:ℤ[X])^(n*n-(edges T ∪ edges U).card) *
      ((X-1)^T.card * (-1)^U.card)

theorem exact_count (n k r : ℕ) :
    (enumerator n k).coeff r = by
      classical exact (((univ : Finset (Edge n)).powerset.filter (fun G =>
        ¬ bad k G ∧ (covered (rectangles n) G).card = r)).card : ℤ) := by
  classical
  have h := distribution (rectangles n) (obstructions n k) (X : ℤ[X]) 0
  have hE : Fintype.card (Edge n) = n*n := by simp [Edge]
  simp only [hE, zero_sub] at h
  rw [enumerator, ← h, finsetSum_coeff, ← sum_boole]
  apply sum_congr rfl
  intro G _
  by_cases hb : bad k G
  · have hn := mt (avoids G).mp (not_not.mpr hb)
    simp [hb,zero_pow hn]
  · have hz := (avoids G).mpr hb
    simp [hb,hz,coeff_X_pow,eq_comm]


theorem count_at_most (n k c : ℕ) :
    (∑ r ∈ range (c+1), (enumerator n k).coeff r) = by
      classical exact (((univ : Finset (Edge n)).powerset.filter (fun G =>
        ¬ bad k G ∧ (covered (rectangles n) G).card ≤ c)).card : ℤ) := by
  classical
  simp_rw [exact_count, ← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro G _
  by_cases hb : bad k G
  · simp [hb]
  · simp [hb]

end FourCycleDistribution

theorem OMA.solution : type_of% @OMA.S_mo_237401.main := by
  constructor
  · decide
  · intro E h he
    subst E
    exact (by decide : ¬ OMA.S_mo_237401.valid Finset.univ) h
