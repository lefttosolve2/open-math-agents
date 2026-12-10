import OMAReductions.R_opg_weak_saturation_of_the_cube_in_the_clique_R1

-- Credit: @para1lel

namespace OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1_H2_R1

open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique
open SimpleGraph
open scoped BigOperators

/-!
A nonconstant cut of the cube has at least three edges. A step that adds
an edge across a cut therefore requires two existing crossing edges.
Consequently every nontrivial cut of a weakly saturated seed has at least
two edges. A proper Boolean coloring would also persist: compare its pullback
on the completing cube with the cube's parity coloring. An incorrect new
edge would cross the cut on which these two colorings differ, forcing an
incorrect old edge as well.

The degree sum settles minimum degree at least four. The remaining two
hypotheses therefore have minimum degree two and three, respectively.
-/

private theorem cubeAdj (x y : CubeVertex) : cube.Adj x y ↔
    ∃ i : Fin 3, x i ≠ y i ∧ ∀ j : Fin 3, x j ≠ y j → j = i := by
  rw [cube, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · obtain ⟨i, hi, hu⟩ := h
      exact ⟨i, hi.symm, fun j hj => hu j hj.symm⟩
  · rintro ⟨i, hi, hu⟩
    exact ⟨fun h => hi (congrFun h i), Or.inl ⟨i, hi, hu⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cubeCutCount :
    ∀ side : CubeVertex → Bool, (∃ x, side x = false) → (∃ y, side y = true) →
      3 ≤ ((Finset.univ : Finset (CubeVertex × CubeVertex)).filter
        fun p : CubeVertex × CubeVertex =>
          (∃ i : Fin 3, p.1 i ≠ p.2 i ∧ ∀ j : Fin 3, p.1 j ≠ p.2 j → j = i) ∧
          side p.1 = false ∧ side p.2 = true).card := by
  decide

private theorem cubeParity : ∀ x y : CubeVertex, cube.Adj x y →
    xor (xor (x 0) (x 1)) (x 2) ≠ xor (xor (y 0) (y 1)) (y 2) := by
  simp only [cubeAdj]
  decide

private theorem retainedCut (side : CubeVertex → Bool) (nonconstant : ∃ x y, side x ≠ side y)
    (a b : CubeVertex) :
    ∃ p q : CubeVertex × CubeVertex, p ≠ q ∧
      (cube.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true ∧ p ≠ (a,b) ∧ p ≠ (b,a)) ∧
      (cube.Adj q.1 q.2 ∧ side q.1 = false ∧ side q.2 = true ∧ q ≠ (a,b) ∧ q ≠ (b,a)) := by
  classical
  let C := (Finset.univ : Finset (CubeVertex × CubeVertex)).filter
    fun p => cube.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true
  obtain ⟨x,y,hn⟩ := nonconstant
  have hboth : (∃ x, side x = false) ∧ (∃ y, side y = true) := by
    cases hx : side x <;> cases hy : side y
    · exact (hn (hx.trans hy.symm)).elim
    · exact ⟨⟨x,hx⟩, y,hy⟩
    · exact ⟨⟨y,hy⟩, x,hx⟩
    · exact (hn (hx.trans hy.symm)).elim
  have hc : 3 ≤ C.card := by
    convert cubeCutCount side hboth.1 hboth.2 using 2
    ext p
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, cubeAdj]
  have notBoth : (a,b) ∈ C → (b,a) ∉ C := by
    intro hl hr
    have l := (Finset.mem_filter.mp hl).2.2.1
    have r := (Finset.mem_filter.mp hr).2.2.2
    exact Bool.false_ne_true (l.symm.trans r)
  let D := (C.erase (a,b)).erase (b,a)
  have hD : 1 < D.card := by
    change 1 < ((C.erase (a,b)).erase (b,a)).card
    by_cases hl : (a,b) ∈ C
    · have hr : (b,a) ∉ C.erase (a,b) := fun h => notBoth hl (Finset.mem_erase.mp h).2
      have hsz := Finset.card_erase_add_one hl
      rw [Finset.erase_eq_of_notMem hr]
      omega
    · rw [Finset.erase_eq_of_notMem hl]
      have hsz : C.card - 1 ≤ (C.erase (b,a)).card := Finset.pred_card_le_card_erase
      omega
  obtain ⟨p,q,hp,hq,hne⟩ := Finset.one_lt_card_iff.mp hD
  have member (u : CubeVertex × CubeVertex) (hu : u ∈ D) :
      cube.Adj u.1 u.2 ∧ side u.1 = false ∧ side u.2 = true ∧ u ≠ (a,b) ∧ u ≠ (b,a) := by
    obtain ⟨hba, hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hab, hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hadj, hf, ht⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨hadj,hf,ht,hab,hba⟩
  exact ⟨p,q,hne,member p hp,member q hq⟩

private theorem oldCubeEdge {n : ℕ} {B A : SimpleGraph (Fin n)} {a b : Fin n}
    (added : ∀ u v, A.Adj u v ↔ B.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (e : CubeVertex ↪ Fin n) (mapped : ∀ x y, cube.Adj x y → A.Adj (e x) (e y))
    {x y : CubeVertex} (ha : e x = a) (hb : e y = b) {p : CubeVertex × CubeVertex}
    (hp : cube.Adj p.1 p.2) (hxy : p ≠ (x,y)) (hyx : p ≠ (y,x)) : B.Adj (e p.1) (e p.2) := by
  rcases (added _ _).mp (mapped _ _ hp) with hold | ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact hold
  · exact (hxy (Prod.ext (e.injective (hu.trans ha.symm)) (e.injective (hv.trans hb.symm)))).elim
  · exact (hyx (Prod.ext (e.injective (hu.trans hb.symm)) (e.injective (hv.trans ha.symm)))).elim

private theorem preserveColor {n : ℕ} {B A : SimpleGraph (Fin n)} (step : IsCubeCompletingStep B A)
    (color : Fin n → Bool) (proper : ∀ u v, B.Adj u v → color u ≠ color v) :
    ∀ u v, A.Adj u v → color u ≠ color v := by
  obtain ⟨a,b,_,_,added,e,mapped,x,y,hxy,ha,hb⟩ := step
  have newProper : color a ≠ color b := by
    intro hsame
    let parity (u : CubeVertex) := xor (xor (u 0) (u 1)) (u 2)
    let side (u : CubeVertex) := xor (color (e u)) (parity u)
    have hx : color (e x) = color (e y) := by rwa [ha,hb]
    have cross : side x ≠ side y := by
      have h := cubeParity x y hxy
      change parity x ≠ parity y at h
      change xor (color (e x)) (parity x) ≠ xor (color (e y)) (parity y)
      rw [hx]
      have cancel : ∀ c u v : Bool, u ≠ v → xor c u ≠ xor c v := by decide
      exact cancel _ _ _ h
    obtain ⟨p,q,_,⟨hp,hp₀,hp₁,hpab,hpba⟩,_⟩ := retainedCut side ⟨x,y,cross⟩ x y
    have hcolor := proper _ _ (oldCubeEdge added e mapped ha hb hp hpab hpba)
    have hpar := cubeParity p.1 p.2 hp
    change parity p.1 ≠ parity p.2 at hpar
    change xor (color (e p.1)) (parity p.1) = false at hp₀
    change xor (color (e p.2)) (parity p.2) = true at hp₁
    have agree : ∀ a b u v : Bool, a ≠ b → u ≠ v → xor a u = false → xor b v = true → False := by
      decide
    exact agree _ _ _ _ hcolor hpar hp₀ hp₁
  intro u v hadj
  rcases (added _ _).mp hadj with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact proper _ _ h
  · exact newProper
  · exact newProper.symm

private theorem preserveTwoCut {n : ℕ} {B A : SimpleGraph (Fin n)}
    (step : IsCubeCompletingStep B A) (side : Fin n → Bool)
    (h : ∃ p q : Fin n × Fin n, p ≠ q ∧
      (A.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true) ∧
      (A.Adj q.1 q.2 ∧ side q.1 = false ∧ side q.2 = true)) :
    ∃ p q : Fin n × Fin n, p ≠ q ∧
      (B.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true) ∧
      (B.Adj q.1 q.2 ∧ side q.1 = false ∧ side q.2 = true) := by
  obtain ⟨a,b,_,_,added,e,mapped,x,y,_,ha,hb⟩ := step
  by_cases same : side a = side b
  · have old (p : Fin n × Fin n) (hp : A.Adj p.1 p.2) (hf : side p.1 = false)
        (ht : side p.2 = true) : B.Adj p.1 p.2 := by
      rcases (added _ _).mp hp with hold | ⟨hu,hv⟩ | ⟨hu,hv⟩
      · exact hold
      · exact (Bool.false_ne_true (hf.symm.trans ((congrArg side hu).trans
          (same.trans ((congrArg side hv).symm.trans ht))))).elim
      · exact (Bool.false_ne_true (hf.symm.trans ((congrArg side hu).trans
          (same.symm.trans ((congrArg side hv).symm.trans ht))))).elim
    obtain ⟨p,q,hne,⟨hp,hpf,hpt⟩,⟨hq,hqf,hqt⟩⟩ := h
    exact ⟨p,q,hne,⟨old p hp hpf hpt,hpf,hpt⟩,old q hq hqf hqt,hqf,hqt⟩
  · have nonconstant : ∃ u v, (side ∘ e) u ≠ (side ∘ e) v :=
      ⟨x,y,by simpa only [Function.comp_apply,ha,hb] using same⟩
    obtain ⟨p,q,hne,⟨hp,hpf,hpt,hpx,hpy⟩,⟨hq,hqf,hqt,hqx,hqy⟩⟩ := retainedCut (side ∘ e) nonconstant x y
    refine ⟨(e p.1,e p.2),(e q.1,e q.2),?_,
      ⟨oldCubeEdge added e mapped ha hb hp hpx hpy,hpf,hpt⟩,
      oldCubeEdge added e mapped ha hb hq hqx hqy,hqf,hqt⟩
    intro hpair
    exact hne (Prod.ext (e.injective (congrArg Prod.fst hpair)) (e.injective (congrArg Prod.snd hpair)))

private theorem forwardStages {α : Type} {m : ℕ} (stage : Fin (m+1) → α) (P : α → Prop)
    (base : P (stage 0)) (step : ∀ i : Fin m, P (stage i.castSucc) → P (stage i.succ)) :
    ∀ i, P (stage i) := by
  intro i
  induction i using Fin.induction with
  | zero => exact base
  | succ i ih => exact step i ih

private theorem backwardStages {α : Type} {m : ℕ} (stage : Fin (m+1) → α) (P : α → Prop)
    (base : P (stage (Fin.last m))) (step : ∀ i : Fin m, P (stage i.succ) → P (stage i.castSucc)) :
    ∀ i, P (stage i) := by
  intro i
  induction i using Fin.reverseInduction with
  | last => exact base
  | cast i ih => exact step i ih

private theorem twoCut {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (sat : IsWeaklyCubeSaturated G) (side : Fin n → Bool)
    (hf : ∃ v, side v = false) (ht : ∃ v, side v = true) :
    ∃ p q : Fin n × Fin n, p ≠ q ∧
      (G.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true) ∧
      (G.Adj q.1 q.2 ∧ side q.1 = false ∧ side q.2 = true) := by
  obtain ⟨m,stage,start,finish,steps⟩ := sat
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := ht
  have hxy : x ≠ y := fun h => Bool.false_ne_true (hx.symm.trans ((congrArg side h).trans hy))
  have hex : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
    classical
    have hc : ({x,y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x,y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card by simp [hc, show 2 < n by omega])
    simpa using ⟨z, by simpa using hz⟩
  obtain ⟨z,hzx,hzy⟩ := hex
  rw [← start]
  apply backwardStages stage (fun J => ∃ p q : Fin n × Fin n, p ≠ q ∧
    (J.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true) ∧
    (J.Adj q.1 q.2 ∧ side q.1 = false ∧ side q.2 = true)) _
    (fun i h => preserveTwoCut (steps i) side h)
  rw [finish]
  cases hz : side z
  · exact ⟨(x,y),(z,y),fun h => hzx (congrArg Prod.fst h).symm,⟨hxy,hx,hy⟩,hzy,hz,hy⟩
  · exact ⟨(x,y),(x,z),fun h => hzy (congrArg Prod.snd h).symm,⟨hxy,hx,hy⟩,hzx.symm,hx,hz⟩

private theorem noColor {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (sat : IsWeaklyCubeSaturated G) : ¬ ∃ color : Fin n → Bool, ∀ u v, G.Adj u v → color u ≠ color v := by
  rintro ⟨color, proper⟩
  obtain ⟨m,stage,start,finish,steps⟩ := sat
  have hall := forwardStages stage (fun J => ∀ u v, J.Adj u v → color u ≠ color v)
    (start.symm ▸ proper) (fun i h => preserveColor (steps i) color h) (Fin.last m)
  rw [finish] at hall
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have hab : a ≠ b := fun h => by have h' := congrArg Fin.val h; change 0 = 1 at h'; omega
  have hac : a ≠ c := fun h => by have h' := congrArg Fin.val h; change 0 = 2 at h'; omega
  have hbc : b ≠ c := fun h => by have h' := congrArg Fin.val h; change 1 = 2 at h'; omega
  have impossible : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact impossible _ _ _ (hall a b hab) (hall a c hac) (hall b c hbc)

/-- The residual weakly saturated seeds with a degree-two vertex. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ G : SimpleGraph (Fin n), IsWeaklyCubeSaturated G →
    (¬ ∃ color : Fin n → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
    (∀ side : Fin n → Bool, (∃ v, side v = false) → (∃ v, side v = true) →
      ∃ p q : Fin n × Fin n, p ≠ q ∧
        (G.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true) ∧
        (G.Adj q.1 q.2 ∧ side q.1 = false ∧ side q.2 = true)) →
    (∃ v, (G.neighborSet v).ncard = 2) → proposedValue n ≤ G.edgeSet.ncard

/-- The residual weakly saturated seeds with minimum degree three. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ G : SimpleGraph (Fin n), IsWeaklyCubeSaturated G →
    (¬ ∃ color : Fin n → Bool, ∀ u v, G.Adj u v → color u ≠ color v) →
    (∀ side : Fin n → Bool, (∃ v, side v = false) → (∃ v, side v = true) →
      ∃ p q : Fin n × Fin n, p ≠ q ∧
        (G.Adj p.1 p.2 ∧ side p.1 = false ∧ side p.2 = true) ∧
        (G.Adj q.1 q.2 ∧ side q.1 = false ∧ side q.2 = true)) →
    (∀ v, 3 ≤ (G.neighborSet v).ncard) → (∃ v, (G.neighborSet v).ncard = 3) →
    proposedValue n ≤ G.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1.H2 := by
  intro degreeTwo degreeThree n hn G sat
  classical
  have h3 : 3 ≤ n := by omega
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have cuts := twoCut h3 sat
  have color := noColor h3 sat
  have deg (v : Fin n) : 2 ≤ (G.neighborSet v).ncard := by
    let side (x : Fin n) : Bool := decide (x ≠ v)
    have low : side v = false := by simp [side]
    have hv' : ∃ x, side x = true := by
      obtain ⟨x,hx⟩ := exists_ne v
      exact ⟨x,by simp [side,hx]⟩
    obtain ⟨p,q,hne,⟨hp,hpf,_⟩,⟨hq,hqf,_⟩⟩ := cuts side ⟨v,low⟩ hv'
    have hpa : p.1 = v := by simpa [side] using hpf
    have hqa : q.1 = v := by simpa [side] using hqf
    rw [Set.ncard_eq_toFinset_card']
    apply Nat.succ_le_of_lt
    exact Finset.one_lt_card_iff.mpr ⟨p.2,q.2,by simpa [hpa] using hp,
      by simpa [hqa] using hq,fun h => hne (Prod.ext (hpa.trans hqa.symm) h)⟩
  by_cases htwo : ∃ v, (G.neighborSet v).ncard = 2
  · exact degreeTwo n hn G sat color cuts htwo
  have hdeg3 (v : Fin n) : 3 ≤ (G.neighborSet v).ncard := by
    have := deg v
    have hne : (G.neighborSet v).ncard ≠ 2 := fun h => htwo ⟨v,h⟩
    omega
  by_cases hthree : ∃ v, (G.neighborSet v).ncard = 3
  · exact degreeThree n hn G sat color cuts hdeg3 hthree
  have hdeg4 (v : Fin n) : 4 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_def, ← Set.ncard_eq_toFinset_card']
    have := hdeg3 v
    have hne : (G.neighborSet v).ncard ≠ 3 := fun h => hthree ⟨v,h⟩
    omega
  have bound : (∑ _v : Fin n, (4 : ℕ)) ≤ ∑ v : Fin n, G.degree v :=
    Finset.sum_le_sum (fun v _ => hdeg4 v)
  rw [G.sum_degrees_eq_twice_card_edges] at bound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at bound
  rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'] at bound
  unfold proposedValue
  split_ifs <;> omega

end OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1_H2_R1
