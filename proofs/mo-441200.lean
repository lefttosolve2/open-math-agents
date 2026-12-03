import OMAStatements.S_mo_441200

namespace D8LieTable
open OMA.S_mo_441200
abbrev MI := Matrix (Fin 6) (Fin 6) ℤ
abbrev MC := Matrix (Fin 6) (Fin 6) ℂ
def edge : ℕ → Fin 6 × Fin 6
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (0,3)
  | 6 => (0,4)
  | 7 => (1,4)
  | 8 => (0,5)
  | 9 => (1,5)
  | 10 => (2,4)
  | 11 => (2,5)
  | 12 => (2,3)
  | 13 => (4,5)
  | 14 => (3,4)
  | 15 => (3,5)
  | _ => (0,0)
def sign : ℕ → ℤ
  | 3 | 7 | 9 | 10 | 11 | 13 | 15 => -1
  | _ => 1
def M (k : ℕ) : MI := fun i j =>
  if 1 ≤ k ∧ k ≤ 15 then
    if (i,j)=edge k then sign k else if (j,i)=edge k then -sign k else 0
  else 0
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
lemma transposes : ∀ i ∈ Finset.Icc 1 15,(M i).transpose= -M i := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
lemma brackets : ∀ t ∈ triples,
    M t.1*M t.2.1-M t.2.1*M t.1=M t.2.2 ∧
    M t.2.1*M t.2.2-M t.2.2*M t.2.1=M t.1 ∧
    M t.2.2*M t.1-M t.1*M t.2.2=M t.2.1 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
lemma zero_brackets : ∀ i ∈ Finset.Icc 1 15,∀ j ∈ Finset.Icc 1 15,
    ¬together i j → M i*M j-M j*M i=0 := by
  unfold together
  decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
lemma coordinate : ∀ i j : Fin 15,M (j.val+1) (edge (i.val+1)).1 (edge (i.val+1)).2=
    if i=j then sign (i.val+1) else 0 := by decide
lemma sign_nonzero : ∀ i : Fin 15,sign (i.val+1) ≠ 0 := by decide
end D8LieTable

namespace D8LieTable
open OMA.S_mo_441200
noncomputable def complexify : MI →+* MC := (Int.castRingHom ℂ).mapMatrix
noncomputable def X (k : ℕ) : MC := complexify (M k)
lemma complexify_transpose (A : MI) : complexify A.transpose=(complexify A).transpose := rfl
lemma skew (i : ℕ) (hi : i ∈ Finset.Icc 1 15) : (X i).transpose= -X i := by
  have hh := congrArg complexify (transposes i hi)
  simpa only [X,complexify_transpose,map_neg] using hh
lemma cast_bracket (i j k : ℕ) (h : M i*M j-M j*M i=M k) : X i*X j-X j*X i=X k := by
  simpa only [X,map_sub,map_mul] using congrArg complexify h
lemma coordinate_complex (i j : Fin 15) :
    X (j.val+1) (edge (i.val+1)).1 (edge (i.val+1)).2=
      if i=j then (sign (i.val+1):ℂ) else 0 := by
  change ((M (j.val+1) (edge (i.val+1)).1 (edge (i.val+1)).2:ℤ):ℂ)=_
  simpa only [Int.coe_castRingHom,apply_ite,Int.cast_zero] using
    congrArg (Int.castRingHom ℂ) (coordinate i j)
set_option maxHeartbeats 1000000 in
lemma independent : LinearIndependent ℂ (fun i : Fin 15 => X (i.val+1)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun A : MC => A (edge (i.val+1)).1 (edge (i.val+1)).2) hc
  change (∑ j : Fin 15,c j*X (j.val+1) (edge (i.val+1)).1 (edge (i.val+1)).2)=0 at he
  have he' : c i*(sign (i.val+1):ℂ)=0 := by simpa [coordinate_complex] using he
  have hs : (sign (i.val+1):ℂ) ≠ 0 := by exact_mod_cast sign_nonzero i
  exact (mul_eq_zero.mp he').resolve_right hs
lemma whole : ∃ x : ℕ → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i ∈ Finset.Icc 1 15,(x i).transpose= -(x i)) ∧
    LinearIndependent ℂ (fun i : Fin 15 => x (i.val+1)) ∧
    (∀ t ∈ triples,x t.1*x t.2.1-x t.2.1*x t.1=x t.2.2 ∧
      x t.2.1*x t.2.2-x t.2.2*x t.2.1=x t.1 ∧
      x t.2.2*x t.1-x t.1*x t.2.2=x t.2.1) ∧
    (∀ i ∈ Finset.Icc 1 15,∀ j ∈ Finset.Icc 1 15,¬together i j → x i*x j-x j*x i=0) := by
  refine ⟨X,skew,independent,?_,?_⟩
  · intro t ht
    obtain ⟨h1,h2,h3⟩ := brackets t ht
    exact ⟨cast_bracket _ _ _ h1,cast_bracket _ _ _ h2,cast_bracket _ _ _ h3⟩
  · intro i hi j hj ht
    simpa only [X,map_sub,map_mul,map_zero] using congrArg complexify (zero_brackets i hi j hj ht)
end D8LieTable

theorem OMA.solution : type_of% @OMA.S_mo_441200.main := D8LieTable.whole
