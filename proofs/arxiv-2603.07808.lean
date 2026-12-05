import OMAStatements.S_arxiv_2603_07808

/-!
Full explicit-coordinate and graph root for Dan Guyer, Stefan Steinerberger,
and Yirong Yang, An Efficient Triangulation of RP^5, arXiv:2603.07808v2,
Section 2.2 (preprint; no refereed journal publication verified).
Uses: #131412 — canonical definitions/statement by @ignaciobernardo.
Uses: #171704 — @MattGaiser's opus2 memory-organisation note: one kernel
computation before structural bridges. No proof code or mathematical
ingredient is copied from that development.

All proof code here is newly written. Kernel reduction checks the finite
coordinate, dot-product, degree and matrix-image assertions. Generic
handshaking derives edge counts without computing unordered edge sets.
This proves every clause of the exact root; it makes no assertion about
triangulations, minimality, simpliciality or chromatic numbers.
-/

open scoped BigOperators
namespace OMA.S_arxiv_2603_07808

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma rawFacts :
    (∀ i, P i ⬝ᵥ P i = 50 / 49) ∧
    (∀ i, P (i+24) = -P i) ∧
    (∀ i j, ∃ k, P i k ≠ 0 ∧ P j k ≠ 0) ∧
    (∀ i j, i ≠ j → P i ⬝ᵥ P j ≠ 0) ∧
    (∀ i j, ¬ ((G 0).Adj i j ∧ (G 0).Adj (i+24) j)) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ (0:ℚ) < P i ⬝ᵥ P j)).card = 23) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ (19/49:ℚ) < P i ⬝ᵥ P j)).card = 10) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ (17/49:ℚ) < P i ⬝ᵥ P j)).card = 11) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ (15/49:ℚ) < P i ⬝ᵥ P j)).card = 15) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ (11/49:ℚ) < P i ⬝ᵥ P j)).card = 23) ∧
    (∀ i, ∃ j, Matrix.mulVec b (P i) = P j) ∧
    (∀ i, ∃ j, Matrix.mulVec c (P i) = P j) := by
  decide +kernel

lemma regular_from_filter (t : ℚ) (d : ℕ)
    (h : ∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ t < P i ⬝ᵥ P j)).card = d) :
    (G t).IsRegularOfDegree d := by
  intro i
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  exact h i

lemma edges_from_regular (t : ℚ) (d : ℕ) (h : (G t).IsRegularOfDegree d) :
    2*(G t).edgeFinset.card=48*d := by
  calc
    2*(G t).edgeFinset.card = ∑ i : Fin 48, (G t).degree i :=
      (G t).sum_degrees_eq_twice_card_edges.symm
    _ = ∑ _i : Fin 48, d := Finset.sum_congr rfl (fun i _ => h i)
    _ = 48*d := by simp

theorem full_target :
    (∀ i, P i ⬝ᵥ P i = 50 / 49) ∧
    (∀ i, P (i+24) = -P i) ∧
    (∀ i j, ∃ k, P i k ≠ 0 ∧ P j k ≠ 0) ∧
    (∀ i j, i ≠ j → P i ⬝ᵥ P j ≠ 0) ∧
    ((G 0).IsRegularOfDegree 23 ∧ ∀ i j, ¬ ((G 0).Adj i j ∧ (G 0).Adj (i+24) j)) ∧
    ((G (19/49)).IsRegularOfDegree 10 ∧ (G (19/49)).edgeFinset.card=240) ∧
    ((G (17/49)).IsRegularOfDegree 11 ∧ (G (17/49)).edgeFinset.card=264) ∧
    ((G (15/49)).IsRegularOfDegree 15 ∧ (G (15/49)).edgeFinset.card=360) ∧
    ((G (11/49)).IsRegularOfDegree 23 ∧ (G (11/49)).edgeFinset.card=552) ∧
    (∀ i, ∃ j, Matrix.mulVec b (P i) = P j) ∧
    (∀ i, ∃ j, Matrix.mulVec c (P i) = P j) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := rawFacts
  have r0 := regular_from_filter 0 23 h6
  have r19 := regular_from_filter (19/49) 10 h7
  have r17 := regular_from_filter (17/49) 11 h8
  have r15 := regular_from_filter (15/49) 15 h9
  have r11 := regular_from_filter (11/49) 23 h10
  refine ⟨h1,h2,h3,h4,⟨r0,h5⟩,⟨r19,?_⟩,⟨r17,?_⟩,
    ⟨r15,?_⟩,⟨r11,?_⟩,h11,h12⟩
  · have he := edges_from_regular (19/49) 10 r19
    omega
  · have he := edges_from_regular (17/49) 11 r17
    omega
  · have he := edges_from_regular (15/49) 15 r15
    omega
  · have he := edges_from_regular (11/49) 23 r11
    omega

end OMA.S_arxiv_2603_07808


theorem OMA.solution : type_of% @OMA.S_arxiv_2603_07808.main :=
  OMA.S_arxiv_2603_07808.full_target
