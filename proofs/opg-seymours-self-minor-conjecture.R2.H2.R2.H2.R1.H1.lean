import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R1
import Mathlib.Order.WellQuasiOrder
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
A ray of rooted graph pieces admits a proper self-minor when its pieces
are well-quasi-ordered under rooted minor models. A shift may fix an
initial segment containing exceptional pieces.
-/

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

-- Credit: @magnusbjorklof

namespace RootedRayMinors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/493316ba28312baa16eecbb141fc121011c74a8c/reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean#L222-L238 (via LTS Wiki)
/-- A nonempty finite interval of a ray induces a connected subgraph, including when
there are other edges between its vertices. -/
theorem connected_interval {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (a b : ℕ) (lt : a < b) :
    (G.induce (r '' Set.Ico a b)).Connected := by
  let S := r '' Set.Ico a b
  let vertex (j : ℕ) (lo : a ≤ j) (hi : j < b) : S := ⟨r j,⟨j,⟨lo,hi⟩,rfl⟩⟩
  have reach (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      (G.induce S).Reachable (vertex a le_rfl lt) (vertex j lo hi) := by
    induction j, lo using Nat.le_induction with
    | base => exact .rfl
    | succ j lower ih =>
      have hi' : j < b := by omega
      have edge : (G.induce S).Adj (vertex j lower hi') (vertex (j+1) (by omega) hi) := ray j
      exact (ih hi').trans edge.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨vertex a le_rfl lt, ?_⟩
  rintro ⟨_,j,⟨lo,hi⟩,rfl⟩
  exact reach j lo hi


theorem shift_labels {α : Type*} [Preorder α] [WellQuasiOrderedLE α] (a : ℕ → α) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, a i ≤ a (f i)) ∧ ∃ k, f k + 1 < f (k+1) := by
  classical
  have pers : ∃ K : ℕ, ∀ i ≥ K, ∀ N, ∃ j ≥ N, a i ≤ a j := by
    by_contra! h
    choose g ge cut bad using h
    obtain ⟨σ,good⟩ := wellQuasiOrdered_le.exists_monotone_subseq (a ∘ g)
    let k := cut (σ 0)
    have hk : k ≤ σ k := σ.strictMono.id_le k
    exact bad (σ 0) (g (σ k)) (hk.trans (ge (σ k))) (good 0 k (Nat.zero_le _))
  obtain ⟨K,tail⟩ := pers
  let next (i N : ℕ) := if h : K ≤ i then (tail i h N).choose else i
  have n_ge (i N : ℕ) (h : K ≤ i) : N ≤ next i N := by
    simpa [next,h] using (tail i h N).choose_spec.1
  have n_good (i N : ℕ) : a i ≤ a (next i N) := by
    by_cases h : K ≤ i
    · simpa [next,h] using (tail i h N).choose_spec.2
    · simp [next,h]
  let f : ℕ → ℕ := Nat.rec 0 (fun i prev => next (i+1) (prev+2))
  have fs (i : ℕ) : f (i+1) = next (i+1) (f i+2) := rfl
  have fixed (i : ℕ) (before : i < K) : f i = i := by
    cases i with
    | zero => rfl
    | succ i => rw [fs]; simp [next,show ¬ K ≤ i+1 by omega]
  refine ⟨f,strictMono_nat_of_lt_succ (fun i => ?_),?_,K,?_⟩
  · rw [fs]
    by_cases h : K ≤ i+1
    · have := n_ge (i+1) (f i+2) h; omega
    · rw [fixed i (by omega)]; simp [next,h]
  · intro i
    cases i with
    | zero => exact le_rfl
    | succ i => exact n_good _ _
  · rw [fs]
    have := n_ge (K+1) (f K+2) (by omega)
    omega

/-- A rooted model of piece i inside piece j. The root must land in the
branch set of the old root. All connectivity is witnessed inside that piece. -/
structure PieceModel {V : Type*} (G : SimpleGraph V) (lev : V → ℕ) (r : ℕ → V) (i j : ℕ) where
  branch : V → Set V
  level : ∀ x, lev x = i → ∀ y ∈ branch x, lev y = j
  conn : ∀ x, lev x = i → (G.induce (branch x)).Connected
  disj : ∀ x y, lev x = i → lev y = i → x ≠ y → Disjoint (branch x) (branch y)
  edge : ∀ x y, lev x = i → lev y = i → G.Adj x y →
    ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v
  root : r j ∈ branch (r i)

theorem glue_along {V : Type*}
    (G : SimpleGraph V) (lev : V → ℕ) (r : ℕ ↪ V) (rootLevel : ∀ i, lev (r i) = i)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (cross : ∀ x y, G.Adj x y → lev x ≠ lev y →
      ∃ i, (x = r i ∧ y = r (i+1)) ∨ (y = r i ∧ x = r (i+1)))
    (f : ℕ → ℕ) (mono : StrictMono f) (skips : ∃ k, f k + 1 < f (k+1))
    (P : ∀ i, PieceModel G lev r i (f i)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  obtain ⟨k,gap⟩ := skips
  let M (x : V) := (P (lev x)).branch x
  have M_eq {x : V} {i : ℕ} (h : lev x = i) : M x = (P i).branch x := by
    subst i; rfl
  let S (i : ℕ) := r '' Set.Ico (f i) (f (i+1))
  let B (x : V) := if x = r (lev x) then M x ∪ S (lev x) else M x
  have step (i : ℕ) : f i < f (i+1) := mono (Nat.lt_succ_self i)
  have anchor (i : ℕ) : r (f i) ∈ M (r i) := by
    rw [M_eq (rootLevel i)]
    exact (P i).root
  have on (i : ℕ) : B (r i) = M (r i) ∪ S i := by simp [B,rootLevel]
  have sub (x : V) : M x ⊆ B x := by
    by_cases h : x = r (lev x)
    · simpa only [B,if_pos h] using (Set.subset_union_left : M x ⊆ M x ∪ S (lev x))
    · simp [B,h]
  have pos {x y : V} (h : y ∈ M x) : lev y = f (lev x) := (P _).level x rfl y h
  have bounds {x y : V} (h : y ∈ B x) : f (lev x) ≤ lev y ∧ lev y < f (lev x+1) := by
    by_cases hroot : x = r (lev x)
    · rw [show B x = M x ∪ S (lev x) by simp only [B,if_pos hroot]] at h
      rcases h with used | ⟨i,hi,rfl⟩
      · rw [pos used]; exact ⟨le_rfl,step _⟩
      · rw [rootLevel]; exact hi
    · rw [show B x = M x by simp only [B,if_neg hroot]] at h
      rw [pos h]; exact ⟨le_rfl,step _⟩
  have selected {x y : V} (hy : y ∈ B x) (line : lev y = f (lev x)) : y ∈ M x := by
    by_cases h : x = r (lev x)
    · rw [show B x = M x ∪ S (lev x) by simp only [B,if_pos h]] at hy
      rcases hy with used | ⟨i,_,rfl⟩
      · exact used
      · rw [rootLevel] at line
        rw [line]
        rw [congrArg M h]; exact anchor (lev x)
    · simpa only [B,if_neg h] using hy
  have interval (i j : ℕ) (lo : f i ≤ j) (hi : j < f (i+1)) : r j ∈ B (r i) := by
    rw [on]; exact Or.inr ⟨j,⟨lo,hi⟩,rfl⟩
  have adjacent (i : ℕ) : ∃ u ∈ B (r i), ∃ v ∈ B (r (i+1)), G.Adj u v := by
    let j := f (i+1)-1
    have e : j+1 = f (i+1) := by dsimp [j]; have := step i; omega
    exact ⟨r j,interval _ _ (by have := step i; omega) (by omega),r (f (i+1)),
      interval _ _ le_rfl (step _),by simpa only [e] using ray j⟩
  refine ⟨B,⟨?_,?_,?_⟩,Or.inr (Or.inl ?_)⟩
  · intro x
    have conn := (P (lev x)).conn x rfl
    by_cases h : x = r (lev x)
    · rw [show B x = M x ∪ S (lev x) by simp only [B,if_pos h]]
      apply SimpleGraph.induce_union_connected conn.preconnected
        (connected_interval G r ray _ _ (step _)).preconnected
      refine ⟨r (f (lev x)),?_,⟨f (lev x),⟨le_rfl,step _⟩,rfl⟩⟩
      change r (f (lev x)) ∈ M x
      rw [congrArg M h]; exact anchor (lev x)
    · rw [show B x = M x from if_neg h]; exact conn
  · intro x y ne
    apply Set.disjoint_left.mpr
    intro w hx hy
    have bx := bounds hx
    have by' := bounds hy
    have same : lev x = lev y := by
      by_contra! diff
      rcases lt_or_gt_of_ne diff with h | h
      · have := mono.monotone (show lev x+1 ≤ lev y by omega); omega
      · have := mono.monotone (show lev y+1 ≤ lev x by omega); omega
    have line : lev w = f (lev x) := by
      by_cases xroot : x = r (lev x)
      · have yother : y ≠ r (lev y) := by intro h; exact ne (xroot.trans (by rw [same,← h]))
        have z := pos (x := y) (by simpa only [B,if_neg yother] using hy)
        exact z.trans (congrArg f same.symm)
      · exact pos (x := x) (by simpa only [B,if_neg xroot] using hx)
    have mx := selected hx line
    have my := selected hy (line.trans (congrArg f same))
    apply Set.disjoint_left.mp ((P (lev x)).disj x y rfl same.symm ne) mx
    rw [M_eq same.symm] at my
    exact my
  · intro x y edge
    by_cases same : lev x = lev y
    · obtain ⟨u,hu,v,hv,e⟩ := (P (lev x)).edge x y rfl same.symm edge
      exact ⟨u,sub x hu,v,sub y (by rw [M_eq same.symm]; exact hv),e⟩
    · obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := cross x y edge same
      · exact adjacent i
      · obtain ⟨u,hu,v,hv,e⟩ := adjacent i
        exact ⟨v,hv,u,hu,e.symm⟩
  · exact ⟨r k,r (f k),interval _ _ le_rfl (step _),r (f k+1),interval _ _ (by omega) gap,
      fun eq => by have := r.injective eq; omega⟩

theorem glue {V α : Type*} [Preorder α] [WellQuasiOrderedLE α]
    (G : SimpleGraph V) (lev : V → ℕ) (r : ℕ ↪ V) (rootLevel : ∀ i, lev (r i) = i)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (cross : ∀ x y, G.Adj x y → lev x ≠ lev y →
      ∃ i, (x = r i ∧ y = r (i+1)) ∨ (y = r i ∧ x = r (i+1)))
    (label : ℕ → α) (models : ∀ i j, label i ≤ label j → Nonempty (PieceModel G lev r i j)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  obtain ⟨f,mono,good,skips⟩ := shift_labels label
  exact glue_along G lev r rootLevel ray cross f mono skips (fun i => (models i _ (good i)).some)

theorem singleton_piece {V : Type*} (G : SimpleGraph V) (lev : V → ℕ) (r : ℕ ↪ V)
    (rootLevel : ∀ i, lev (r i) = i) (i j : ℕ)
    (f : {v : V // lev v = i} ↪ {v : V // lev v = j})
    (fr : f ⟨r i,rootLevel i⟩ = ⟨r j,rootLevel j⟩)
    (maps : ∀ x y, G.Adj x.1 y.1 → G.Adj (f x).1 (f y).1) :
    Nonempty (PieceModel G lev r i j) := by
  classical
  let M (v : V) : Set V := if h : lev v = i then {(f ⟨v,h⟩).1} else ∅
  have atV (x : V) (h : lev x = i) : M x = {(f ⟨x,h⟩).1} := dif_pos h
  refine ⟨⟨M,?_,?_,?_,?_,?_⟩⟩
  · intro x hx y hy
    rw [atV x hx] at hy
    exact (Set.mem_singleton_iff.mp hy) ▸ (f ⟨x,hx⟩).2
  · intro x hx
    rw [atV x hx]
    exact Connected.of_subsingleton
  · intro x y hx hy ne
    rw [atV x hx,atV y hy,Set.disjoint_singleton]
    intro same
    exact ne (congrArg Subtype.val (f.injective (Subtype.ext same)))
  · intro x y hx hy edge
    rw [atV x hx,atV y hy]
    refine ⟨_,rfl,_,rfl,maps _ _ edge⟩
  · rw [atV (r i) (rootLevel i)]
    exact (congrArg Subtype.val fr).symm

/-- Any finite rooted piece fits in a clique piece of at least its size. -/
theorem pack_clique {V : Type*} (G : SimpleGraph V) (lev : V → ℕ) (r : ℕ ↪ V)
    (rootLevel : ∀ i, lev (r i) = i) (i j : ℕ)
    [Fintype {v : V // lev v = i}] [Fintype {v : V // lev v = j}]
    (cap : Fintype.card {v : V // lev v = i} ≤ Fintype.card {v : V // lev v = j})
    (clique : ∀ u v, lev u = j → lev v = j → u ≠ v → G.Adj u v) :
    Nonempty (PieceModel G lev r i j) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
  let ri : {v : V // lev v = i} := ⟨r i,rootLevel i⟩
  let rj : {v : V // lev v = j} := ⟨r j,rootLevel j⟩
  let f := e.trans (Equiv.swap (e ri) rj).toEmbedding
  have fr : f ri = rj := Equiv.swap_apply_left _ _
  apply singleton_piece G lev r rootLevel i j f fr
  intro x y edge
  apply clique _ _ (f x).2 (f y).2
  exact fun same => edge.ne (congrArg Subtype.val (f.injective (Subtype.ext same)))

theorem finite_pieces_cofinal_cliques {V : Type*}
    (G : SimpleGraph V) (lev : V → ℕ) (r : ℕ ↪ V) (rootLevel : ∀ i, lev (r i) = i)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (cross : ∀ x y, G.Adj x y → lev x ≠ lev y →
      ∃ i, (x = r i ∧ y = r (i+1)) ∨ (y = r i ∧ x = r (i+1)))
    [∀ i, Fintype {v : V // lev v = i}]
    (rich : ∀ i N : ℕ, ∃ j ≥ N,
      Fintype.card {v : V // lev v = i} ≤ Fintype.card {v : V // lev v = j} ∧
      ∀ u v, lev u = j → lev v = j → u ≠ v → G.Adj u v) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  choose pick high size dense using rich
  let f : ℕ → ℕ := Nat.rec (pick 0 0) (fun i prev => pick (i+1) (prev+2))
  have fs (i : ℕ) : f (i+1) = pick (i+1) (f i+2) := rfl
  have grow (i : ℕ) : f i+1 < f (i+1) := by
    rw [fs]; have := high (i+1) (f i+2); omega
  apply glue_along G lev r rootLevel ray cross f
    (strictMono_nat_of_lt_succ fun i => by have := grow i; omega) ⟨0,grow 0⟩
  intro i
  cases i with
  | zero => exact (pack_clique G lev r rootLevel 0 _ (size 0 0) (dense 0 0)).some
  | succ i => exact (pack_clique G lev r rootLevel (i+1) _
      (size (i+1) (f i+2)) (dense (i+1) (f i+2))).some


/-- Boundedly many interchangeable vertex types per finite piece suffice;
the number of vertices of any one type may grow without bound. -/
theorem finite_types {V ι : Type*} [Fintype ι]
    (G : SimpleGraph V) (lev : V → ℕ) (r : ℕ ↪ V) (rootLevel : ∀ i, lev (r i) = i)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (cross : ∀ x y, G.Adj x y → lev x ≠ lev y →
      ∃ i, (x = r i ∧ y = r (i+1)) ∨ (y = r i ∧ x = r (i+1)))
    (c : V → ι) (pattern : ℕ → Set (ι × ι))
    (edgeRule : ∀ x y, lev x = lev y → x ≠ y →
      (G.Adj x y ↔ (c x,c y) ∈ pattern (lev x)))
    [∀ i t, Fintype {v : V // lev v = i ∧ c v = t}] :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let C := ι × Set (ι × ι)
  let code (i : ℕ) : C := (c (r i),pattern i)
  let sizes (i : ℕ) (t : ι) := Fintype.card {v : V // lev v = i ∧ c v = t}
  let _ : WellQuasiOrderedLE (Finset C) := Finite.to_wellQuasiOrderedLE
  let label (i : ℕ) : Finset C × (ι → ℕ) := ({code i},sizes i)
  apply glue G lev r rootLevel ray cross label
  intro i j le
  have eqCode : code i = code j := by
    have sub : ({code i} : Finset C) ⊆ {code j} := le.1
    exact Finset.mem_singleton.mp (sub (Finset.mem_singleton_self _))
  have eqRoot : c (r i) = c (r j) := congrArg Prod.fst eqCode
  have eqPat : pattern i = pattern j := congrArg Prod.snd eqCode
  let F (i : ℕ) (t : ι) := {v : V // lev v = i ∧ c v = t}
  let e (t : ι) : F i t ↪ F j t := (Function.Embedding.nonempty_of_card_le (le.2 t)).some
  let fi (x : {v : V // lev v = i}) : {v : V // lev v = j} :=
    let y := e (c x.1) ⟨x.1,x.2,rfl⟩
    ⟨y.1,y.2.1⟩
  have col (x) : c (fi x).1 = c x.1 := (e (c x.1) ⟨x.1,x.2,rfl⟩).2.2
  have inj : Function.Injective fi := by
    intro x y eq
    have same : c x.1 = c y.1 := (col x).symm.trans ((congrArg (fun z => c z.1) eq).trans (col y))
    let xx : F i (c y.1) := ⟨x.1,x.2,same⟩
    let yy : F i (c y.1) := ⟨y.1,y.2,rfl⟩
    have aux (w : {v : V // lev v = i}) (t : ι) (hw : c w.1 = t) :
        (fi w).1 = (e t ⟨w.1,w.2,hw⟩).1 := by subst t; rfl
    have ex : (e _ xx).1 = (e _ yy).1 :=
      (aux x _ same).symm.trans ((congrArg Subtype.val eq).trans (aux y _ rfl))
    exact Subtype.ext (congrArg (fun z : F i (c y.1) => z.1) ((e _).injective (Subtype.ext ex)))
  let ri : {v : V // lev v = i} := ⟨r i,rootLevel i⟩
  let rj : {v : V // lev v = j} := ⟨r j,rootLevel j⟩
  let f := (⟨fi,inj⟩ : _ ↪ _).trans (Equiv.swap (fi ri) rj).toEmbedding
  have fixedColor (x) : c (f x).1 = c x.1 := by
    have eqR : c (fi ri).1 = c rj.1 := (col ri).trans eqRoot
    change c ((Equiv.swap (fi ri) rj) (fi x)).1 = c x.1
    by_cases h : fi x = fi ri
    · rw [h,Equiv.swap_apply_left,← eqR,← h,col]
    by_cases h' : fi x = rj
    · rw [h',Equiv.swap_apply_right,eqR,← h',col]
    rw [Equiv.swap_apply_of_ne_of_ne h h',col]
  apply singleton_piece G lev r rootLevel i j f (Equiv.swap_apply_left _ _)
  intro x y edge
  have ne : (f x).1 ≠ (f y).1 := fun eq => edge.ne (congrArg Subtype.val (f.injective (Subtype.ext eq)))
  have orig := (edgeRule x.1 y.1 (x.2.trans y.2.symm) edge.ne).mp edge
  apply (edgeRule _ _ ((f x).2.trans (f y).2.symm) ne).mpr
  rw [fixedColor,fixedColor,(f x).2,← eqPat]
  simpa only [x.2] using orig

end RootedRayMinors

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R1.H1 := by
  intro V G lev r level ray cross f mono skips localModels
  classical
  choose M root fits conn disj edge using localModels
  exact RootedRayMinors.glue_along G lev r level ray cross f mono skips
    (fun i => ⟨M i,fits i,conn i,disj i,edge i,root i⟩)
