import OMAStatements.S_arxiv_2603_07808

/-!
Full explicit-coordinate and graph root for Dan Guyer, Stefan Steinerberger,
and Yirong Yang, An Efficient Triangulation of RP^5, arXiv:2603.07808v2,
Section2.2 (preprint; no refereed journal publication verified).
Uses: #131412 — canonical definitions/statement by @ignaciobernardo.
Uses: #171704 — @MattGaiser's opus2 memory-organisation note: compute
Boolean certificates sequentially before their soundness/structural bridges.
No mathematical ingredient or proof code is copied from that development.

All proof code is newly written. Integer scaled coordinates are checked
against the canonical rational points. One Boolean certificate per vertex
checks the norms, support/dot/degree facts and matrix images; a proved
soundness lemma transfers each Boolean result. All closed computations
use kernel reduction. Generic handshaking gives the edge counts. This
proves all eleven clauses; it makes no assertion about triangulations,
vertex minimality, simpliciality or chromatic numbers.
-/

open scoped BigOperators
namespace OMA.S_arxiv_2603_07808


def V : Fin 48 → Fin 6 → ℤ := ![
  ![0, 5, 3, 4, 0, 0],
  ![3, 0, 0, -5, -4, 0],
  ![4, 5, -3, 0, 0, 0],
  ![-4, 5, -3, 0, 0, 0],
  ![-5, 0, 0, -3, -4, 0],
  ![0, 0, 4, 0, 3, -5],
  ![0, 0, 4, 0, -5, -3],
  ![-5, 0, 0, -3, 4, 0],
  ![0, 4, 0, 0, -3, -5],
  ![0, -5, -3, 4, 0, 0],
  ![0, -4, 0, 0, 5, -3],
  ![0, -4, 0, 0, -5, 3],
  ![-5, 0, 0, 3, 0, 4],
  ![-5, 0, 0, 3, 0, -4],
  ![0, 0, 4, 0, -3, 5],
  ![3, 0, 0, 5, 0, 4],
  ![0, 3, -5, 4, 0, 0],
  ![3, 0, 0, -5, 4, 0],
  ![4, -3, -5, 0, 0, 0],
  ![0, 4, 0, 0, 3, 5],
  ![0, 0, 4, 0, 5, 3],
  ![4, 3, 5, 0, 0, 0],
  ![3, 0, 0, 5, 0, -4],
  ![0, 3, -5, -4, 0, 0],
  ![0, -5, -3, -4, 0, 0],
  ![-3, 0, 0, 5, 4, 0],
  ![-4, -5, 3, 0, 0, 0],
  ![4, -5, 3, 0, 0, 0],
  ![5, 0, 0, 3, 4, 0],
  ![0, 0, -4, 0, -3, 5],
  ![0, 0, -4, 0, 5, 3],
  ![5, 0, 0, 3, -4, 0],
  ![0, -4, 0, 0, 3, 5],
  ![0, 5, 3, -4, 0, 0],
  ![0, 4, 0, 0, -5, 3],
  ![0, 4, 0, 0, 5, -3],
  ![5, 0, 0, -3, 0, -4],
  ![5, 0, 0, -3, 0, 4],
  ![0, 0, -4, 0, 3, -5],
  ![-3, 0, 0, -5, 0, -4],
  ![0, -3, 5, -4, 0, 0],
  ![-3, 0, 0, 5, -4, 0],
  ![-4, 3, 5, 0, 0, 0],
  ![0, -4, 0, 0, -3, -5],
  ![0, 0, -4, 0, -5, -3],
  ![-4, -3, -5, 0, 0, 0],
  ![-3, 0, 0, -5, 0, 4],
  ![0, -3, 5, 4, 0, 0]]

def scale (v : Fin 6 → ℤ) : Fin 6 → ℚ := fun k => (v k : ℚ)/7

def D (i j : Fin 48) : ℤ := V i ⬝ᵥ V j

def actB (v : Fin 6 → ℤ) : Fin 6 → ℤ := ![-v 0, v 1, v 2, v 3, -v 5, v 4]
def actC (v : Fin 6 → ℤ) : Fin 6 → ℤ := ![v 2, v 4, -v 5, -v 1, -v 3, -v 0]

def finAll (n : ℕ) (b : Fin n → Bool) : Bool := (List.finRange n).all b

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma finAll_spec (n : ℕ) (b : Fin n → Bool) :
    finAll n b=true ↔ ∀ i, b i=true := by
  simp [finAll, List.all_eq_true]

def vertexCheck (i : Fin 48) : Bool :=
  decide (P i=scale (V i)) &&
  decide (D i i=50) &&
  decide (V (i+24) = -V i) &&
  finAll 48 (fun j => decide (∃ k, V i k ≠ 0 ∧ V j k ≠ 0)) &&
  finAll 48 (fun j => decide (i ≠ j → D i j ≠ 0)) &&
  decide (((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 0 < D i j)).card=23) &&
  decide (((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 19 < D i j)).card=10) &&
  decide (((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 17 < D i j)).card=11) &&
  decide (((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 15 < D i j)).card=15) &&
  decide (((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 11 < D i j)).card=23) &&
  decide (∃ j, actB (V i)=V j) &&
  decide (∃ j, actC (V i)=V j)

def vertexFacts (i : Fin 48) : Prop :=
  P i=scale (V i) ∧
  D i i=50 ∧
  V (i+24) = -V i ∧
  (∀ j, ∃ k, V i k ≠ 0 ∧ V j k ≠ 0) ∧
  (∀ j, i ≠ j → D i j ≠ 0) ∧
  ((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 0 < D i j)).card=23 ∧
  ((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 19 < D i j)).card=10 ∧
  ((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 17 < D i j)).card=11 ∧
  ((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 15 < D i j)).card=15 ∧
  ((Finset.univ : Finset (Fin 48)).filter (fun j => i ≠ j ∧ 11 < D i j)).card=23 ∧
  (∃ j, actB (V i)=V j) ∧
  (∃ j, actC (V i)=V j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma vertexCheck_sound (i : Fin 48) (h : vertexCheck i=true) : vertexFacts i := by
  simpa only [vertexCheck, vertexFacts, Bool.and_eq_true, finAll_spec, decide_eq_true_eq, and_assoc] using h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck0 : vertexCheck 0=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck1 : vertexCheck 1=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck2 : vertexCheck 2=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck3 : vertexCheck 3=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck4 : vertexCheck 4=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck5 : vertexCheck 5=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck6 : vertexCheck 6=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck7 : vertexCheck 7=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck8 : vertexCheck 8=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck9 : vertexCheck 9=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck10 : vertexCheck 10=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck11 : vertexCheck 11=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck12 : vertexCheck 12=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck13 : vertexCheck 13=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck14 : vertexCheck 14=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck15 : vertexCheck 15=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck16 : vertexCheck 16=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck17 : vertexCheck 17=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck18 : vertexCheck 18=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck19 : vertexCheck 19=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck20 : vertexCheck 20=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck21 : vertexCheck 21=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck22 : vertexCheck 22=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck23 : vertexCheck 23=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck24 : vertexCheck 24=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck25 : vertexCheck 25=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck26 : vertexCheck 26=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck27 : vertexCheck 27=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck28 : vertexCheck 28=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck29 : vertexCheck 29=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck30 : vertexCheck 30=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck31 : vertexCheck 31=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck32 : vertexCheck 32=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck33 : vertexCheck 33=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck34 : vertexCheck 34=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck35 : vertexCheck 35=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck36 : vertexCheck 36=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck37 : vertexCheck 37=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck38 : vertexCheck 38=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck39 : vertexCheck 39=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck40 : vertexCheck 40=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck41 : vertexCheck 41=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck42 : vertexCheck 42=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck43 : vertexCheck 43=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck44 : vertexCheck 44=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck45 : vertexCheck 45=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck46 : vertexCheck 46=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
def vertexCheck47 : vertexCheck 47=true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma allVertices_checked : ∀ i, vertexCheck i=true := by
  intro i
  fin_cases i
  · exact vertexCheck0
  · exact vertexCheck1
  · exact vertexCheck2
  · exact vertexCheck3
  · exact vertexCheck4
  · exact vertexCheck5
  · exact vertexCheck6
  · exact vertexCheck7
  · exact vertexCheck8
  · exact vertexCheck9
  · exact vertexCheck10
  · exact vertexCheck11
  · exact vertexCheck12
  · exact vertexCheck13
  · exact vertexCheck14
  · exact vertexCheck15
  · exact vertexCheck16
  · exact vertexCheck17
  · exact vertexCheck18
  · exact vertexCheck19
  · exact vertexCheck20
  · exact vertexCheck21
  · exact vertexCheck22
  · exact vertexCheck23
  · exact vertexCheck24
  · exact vertexCheck25
  · exact vertexCheck26
  · exact vertexCheck27
  · exact vertexCheck28
  · exact vertexCheck29
  · exact vertexCheck30
  · exact vertexCheck31
  · exact vertexCheck32
  · exact vertexCheck33
  · exact vertexCheck34
  · exact vertexCheck35
  · exact vertexCheck36
  · exact vertexCheck37
  · exact vertexCheck38
  · exact vertexCheck39
  · exact vertexCheck40
  · exact vertexCheck41
  · exact vertexCheck42
  · exact vertexCheck43
  · exact vertexCheck44
  · exact vertexCheck45
  · exact vertexCheck46
  · exact vertexCheck47

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma rawIntegerFacts :
    (∀ i, P i = scale (V i)) ∧
    (∀ i, D i i = 50) ∧
    (∀ i, V (i+24) = -V i) ∧
    (∀ i j, ∃ k, V i k ≠ 0 ∧ V j k ≠ 0) ∧
    (∀ i j, i ≠ j → D i j ≠ 0) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ 0 < D i j)).card = 23) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ 19 < D i j)).card = 10) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ 17 < D i j)).card = 11) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ 15 < D i j)).card = 15) ∧
    (∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ 11 < D i j)).card = 23) ∧
    (∀ i, ∃ j, actB (V i) = V j) ∧
    (∀ i, ∃ j, actC (V i) = V j) := by
  have h : ∀ i, vertexFacts i := fun i => vertexCheck_sound i (allVertices_checked i)
  simpa only [vertexFacts, forall_and] using h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma dot_scale (v w : Fin 6 → ℤ) :
    scale v ⬝ᵥ scale w = ((v ⬝ᵥ w : ℤ) : ℚ)/49 := by
  change (∑ k, ((v k : ℚ)/7)*((w k : ℚ)/7)) = _
  calc
    _ = ∑ k : Fin 6, ((v k*w k : ℤ) : ℚ)/49 := by
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    _ = _ := by simp [dotProduct, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma point_dot (i j : Fin 48) : P i ⬝ᵥ P j = (D i j : ℚ)/49 := by
  rw [rawIntegerFacts.1 i, rawIntegerFacts.1 j, dot_scale]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma antipodes (i : Fin 48) : P (i+24) = -P i := by
  rw [rawIntegerFacts.1 (i+24), rawIntegerFacts.1 i, rawIntegerFacts.2.2.1 i]
  ext k
  simp [scale] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma adjacency_integer (s : ℤ) (i j : Fin 48) :
    (G ((s : ℚ)/49)).Adj i j ↔ i ≠ j ∧ s < D i j := by
  change (i ≠ j ∧ (s : ℚ)/49 < P i ⬝ᵥ P j) ↔ _
  rw [point_dot, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 49)]
  norm_cast

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma adjacency_zero (i j : Fin 48) :
    (G 0).Adj i j ↔ i ≠ j ∧ 0 < D i j := by
  change (i ≠ j ∧ (0 : ℚ) < P i ⬝ᵥ P j) ↔ _
  rw [point_dot]
  have h : (0 : ℚ) < (D i j : ℚ)/49 ↔ (0 : ℤ) < D i j := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 49)]
    norm_num
  exact and_congr Iff.rfl h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma regular_integer (s : ℤ) (d : ℕ)
    (h : ∀ i, ((Finset.univ : Finset (Fin 48)).filter
      (fun j => i ≠ j ∧ s < D i j)).card = d) :
    (G ((s : ℚ)/49)).IsRegularOfDegree d := by
  intro i
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    adjacency_integer]
  exact h i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma edges_from_regular (t : ℚ) (d : ℕ) (h : (G t).IsRegularOfDegree d) :
    2*(G t).edgeFinset.card = 48*d := by
  calc
    2*(G t).edgeFinset.card = ∑ i : Fin 48, (G t).degree i :=
      (G t).sum_degrees_eq_twice_card_edges.symm
    _ = ∑ _i : Fin 48, d := Finset.sum_congr rfl (fun i _ => h i)
    _ = 48*d := by simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma b_scale (v : Fin 6 → ℤ) : b.mulVec (scale v) = scale (actB v) := by
  ext k
  fin_cases k <;> simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, scale, actB] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma c_scale (v : Fin 6 → ℤ) : c.mulVec (scale v) = scale (actC v) := by
  ext k
  fin_cases k <;> simp [c, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, scale, actC] <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem full_target :
    (∀ i, P i ⬝ᵥ P i = 50 / 49) ∧
    (∀ i, P (i+24) = -P i) ∧
    (∀ i j, ∃ k, P i k ≠ 0 ∧ P j k ≠ 0) ∧
    (∀ i j, i ≠ j → P i ⬝ᵥ P j ≠ 0) ∧
    ((G 0).IsRegularOfDegree 23 ∧ ∀ i j, ¬ ((G 0).Adj i j ∧ (G 0).Adj (i+24) j)) ∧
    ((G (19/49)).IsRegularOfDegree 10 ∧ (G (19/49)).edgeFinset.card = 240) ∧
    ((G (17/49)).IsRegularOfDegree 11 ∧ (G (17/49)).edgeFinset.card = 264) ∧
    ((G (15/49)).IsRegularOfDegree 15 ∧ (G (15/49)).edgeFinset.card = 360) ∧
    ((G (11/49)).IsRegularOfDegree 23 ∧ (G (11/49)).edgeFinset.card = 552) ∧
    (∀ i, ∃ j, Matrix.mulVec b (P i) = P j) ∧
    (∀ i, ∃ j, Matrix.mulVec c (P i) = P j) := by
  obtain ⟨hp,hn,ha,hs,hd,h0,h19,h17,h15,h11,hb,hc⟩ := rawIntegerFacts
  have r0 : (G 0).IsRegularOfDegree 23 := by
    intro i
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, adjacency_zero]
    exact h0 i
  have r19 := regular_integer 19 10 h19
  have r17 := regular_integer 17 11 h17
  have r15 := regular_integer 15 15 h15
  have r11 := regular_integer 11 23 h11
  refine ⟨?_,antipodes,?_,?_,⟨r0,?_⟩,⟨r19,?_⟩,⟨r17,?_⟩,
    ⟨r15,?_⟩,⟨r11,?_⟩,?_,?_⟩
  · intro i
    rw [point_dot, hn i]
    norm_num
  · intro i j
    obtain ⟨k,hi,hj⟩ := hs i j
    refine ⟨k,?_,?_⟩
    · rw [hp i]
      exact div_ne_zero (by exact_mod_cast hi) (by norm_num)
    · rw [hp j]
      exact div_ne_zero (by exact_mod_cast hj) (by norm_num)
  · intro i j hij
    rw [point_dot]
    exact div_ne_zero (by exact_mod_cast hd i j hij) (by norm_num)
  · intro i j ⟨hij,haj⟩
    have hdot : P (i+24) ⬝ᵥ P j = -(P i ⬝ᵥ P j) := by
      rw [antipodes]
      simp
    change i ≠ j ∧ 0 < P i ⬝ᵥ P j at hij
    change (i+24) ≠ j ∧ 0 < P (i+24) ⬝ᵥ P j at haj
    rw [hdot] at haj
    linarith [hij.2,haj.2]
  · have := edges_from_regular (19/49) 10 r19
    omega
  · have := edges_from_regular (17/49) 11 r17
    omega
  · have := edges_from_regular (15/49) 15 r15
    omega
  · have := edges_from_regular (11/49) 23 r11
    omega
  · intro i
    obtain ⟨j,hj⟩ := hb i
    refine ⟨j,?_⟩
    rw [hp i, hp j, b_scale, hj]
  · intro i
    obtain ⟨j,hj⟩ := hc i
    refine ⟨j,?_⟩
    rw [hp i, hp j, c_scale, hj]

end OMA.S_arxiv_2603_07808

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_07808.main :=
  OMA.S_arxiv_2603_07808.full_target
