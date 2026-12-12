import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-
Fix the vertex of degree ten. Its neighbors are independent, and on the remaining
12 vertices their neighborhoods are maximal independent rows of sizes 5 through 8.
Saturation supplies single and pair coverage. If the exterior is complete bipartite
plus isolated vertices, all rows have only two possible types. The whole graph then
factors through the pentagon, which is incompatible with the induced hexagon.

The remaining three steps concern a single row at a time. Seek positive total
weight on cuts whose average doubled cost is below 40 against every admissible
row repeated ten times. Summing the inequalities for the actual rows yields one
cut that works simultaneously. The code orders adjacency matrices with the last
row most significant, so permutations witnessing a larger code can prune cases.
The classes have exterior maximum degree at most four, five, and at least six.

The partition identities adapt the degree-eleven proof in PR #267132. The parent
reduction and the induced hexagon input are due to @bmbernie.
-/

open Finset

private lemma notPentagon (G : SimpleGraph (Fin 23))
    (hex : Fin 6 ↪ Fin 23)
    (cyc : ∀ i j : Fin 6, G.Adj (hex i) (hex j) ↔ i + 1 = j ∨ j + 1 = i)
    (x : Fin 12 → Fin 23) (y : Fin 10 → Fin 23) (u : Fin 23)
    (ix : Function.Injective x) (iy : Function.Injective y) (ux : ∀ j, u ≠ x j)
    (cover : ∀ z, z = u ∨ (∃ i, z = x i) ∨ (∃ j, z = y j))
    (xx : ∀ i, ¬ G.Adj u (x i)) (yy : ∀ i j, ¬ G.Adj (y i) (y j))
    (uy : ∀ j, G.Adj u (y j))
    (P Q : Fin 12 → Bool) (dis : ∀ i, P i → Q i → False)
    (edges : ∀ i j, G.Adj (x i) (x j) ↔ P i ∧ Q j ∨ Q i ∧ P j)
    (ind : ∀ i j k, G.Adj (y i) (x j) → G.Adj (y i) (x k) → ¬ G.Adj (x j) (x k))
    (maximal : ∀ i j, ¬ G.Adj (y i) (x j) → ∃ k, G.Adj (y i) (x k) ∧ G.Adj (x j) (x k)) :
    False := by
  classical
  let L (i : Fin 10) := ∃ j, P j ∧ G.Adj (y i) (x j)
  have rowL (i) (h : L i) (j) : G.Adj (y i) (x j) ↔ ¬ Q j := by
    obtain ⟨k,pk,yk⟩ := h
    constructor
    · exact fun yj qj => ind i k j yk yj ((edges k j).2 (.inl ⟨pk,qj⟩))
    · intro nq
      by_contra hj
      obtain ⟨r,yr,jr⟩ := maximal i j hj
      rcases (edges j r).1 jr with ⟨_,qr⟩ | ⟨qj,_⟩
      · exact ind i k r yk yr ((edges k r).2 (.inl ⟨pk,qr⟩))
      · exact nq qj
  have rowR (i) (h : ¬ L i) (j) : G.Adj (y i) (x j) ↔ ¬ P j := by
    constructor
    · exact fun yj pj => h ⟨j,pj,yj⟩
    · intro np
      by_contra hj
      obtain ⟨r,yr,jr⟩ := maximal i j hj
      rcases (edges j r).1 jr with ⟨pj,_⟩ | ⟨_,pr⟩
      · exact np pj
      · exact h ⟨r,pr,yr⟩
  let a : Fin 12 → Fin 5 := fun j => if P j then 0 else if Q j then 1 else 3
  let b : Fin 10 → Fin 5 := fun i => if L i then 4 else 2
  let R (i j : Fin 5) := i + 1 = j ∨ j + 1 = i
  have xb (i j) : G.Adj (y i) (x j) ↔ R (b i) (a j) := by
    by_cases h : L i
    · rw [rowL i h]
      by_cases p : P j
      · simp only [a,b,h,p,show ¬ Q j from dis j p,ite_true]; decide
      · by_cases q : Q j <;> simp only [a,b,h,p,q,ite_true] <;> decide
    · rw [rowR i h]
      by_cases p : P j
      · simp only [a,b,h,p,ite_true,ite_false]; decide
      · by_cases q : Q j <;> simp only [a,b,h,p,q,ite_true,ite_false] <;> decide
  have xxa (i j) : G.Adj (x i) (x j) ↔ R (a i) (a j) := by
    rw [edges]
    have hp (k) : a k = 0 ↔ P k := by
      by_cases p : P k
      · simp [a,p]
      · by_cases q : Q k <;> simp [a,p,q]
    have hq (k) : a k = 1 ↔ Q k := by
      by_cases p : P k
      · simp [a,p,show ¬ Q k from dis k p]
      · by_cases q : Q k <;> simp [a,p,q]
    have hs (k) : a k = 0 ∨ a k = 1 ∨ a k = 3 := by unfold a; split_ifs <;> simp
    rw [← hp,← hp,← hq,← hq]
    rcases hs i with e|e|e <;> rcases hs j with f|f|f <;> rw [e,f] <;> decide
  let f : Fin 23 → Fin 5 := fun v => if h : ∃ j, v = x j then a h.choose
    else if g : ∃ i, v = y i then b g.choose else 3
  have fx (j) : f (x j) = a j := by
    have ex : ∃ k, x j = x k := ⟨j,rfl⟩
    dsimp only [f]; rw [dif_pos ex,← ix ex.choose_spec]
  have fy (i) : f (y i) = b i := by
    have ex : ¬ ∃ j, y i = x j := by
      rintro ⟨j,h⟩; exact xx j (h ▸ uy i)
    have ey : ∃ k, y i = y k := ⟨i,rfl⟩
    dsimp only [f]; rw [dif_neg ex,dif_pos ey,← iy ey.choose_spec]
  have fu : f u = 3 := by
    have ex : ¬ ∃ j, u = x j := by rintro ⟨j,h⟩; exact ux j h
    have ey : ¬ ∃ i, u = y i := by rintro ⟨i,h⟩; exact (uy i).ne h
    dsimp only [f]; rw [dif_neg ex,dif_neg ey]
  have rs (i j) : R i j ↔ R j i := or_comm
  have ux' (i) : ¬ R 3 (a i) := by unfold a; split_ifs <;> decide
  have uy' (i) : R 3 (b i) := by unfold b; split_ifs <;> decide
  have yy' (i j) : ¬ R (b i) (b j) := by unfold b; split_ifs <;> decide
  have hom (v w) : G.Adj v w ↔ R (f v) (f w) := by
    rcases cover v with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cover w with rfl|⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [fx,fy,fu]
    · exact iff_of_false (by simp) (by decide)
    · exact iff_of_false (xx _) (ux' _)
    · exact iff_of_true (uy _) (uy' _)
    · rw [G.adj_comm,rs]; exact iff_of_false (xx _) (ux' _)
    · exact xxa _ _
    · rw [G.adj_comm,rs]; exact xb _ _
    · rw [G.adj_comm,rs]; exact iff_of_true (uy _) (uy' _)
    · exact xb _ _
    · exact iff_of_false (yy _ _) (yy' _ _)
  have sep : ∀ i j : Fin 6,
      (∀ k : Fin 6, (i + 1 = k ∨ k + 1 = i) ↔ j + 1 = k ∨ k + 1 = j) → i = j := by decide
  have inj : Function.Injective (f ∘ hex) := by
    intro i j h
    change f (hex i) = f (hex j) at h
    apply sep i j; intro k
    rw [← cyc,← cyc,hom,hom,h]
  have bad := Fintype.card_le_of_injective _ inj
  simp at bad

private lemma average {m : ℕ} (w a : Fin m → ℕ) (e : Fin m → Fin 10 → ℕ)
    (h : ∀ i, (∑ j, w j * (a j + 20 * e j i)) < (∑ j, w j) * 40) :
    ∃ j, a j + 2 * (∑ i, e j i) < 40 := by
  by_contra! contra
  have strict := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin 10)) (fun i _ => h i)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_mul,mul_sum] at strict
  apply (not_lt.mpr _ : ¬ _ < _) strict
  refine sum_le_sum ?_
  intro j _
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  calc
    10 * (w j * 40) = w j * (10 * 40) := by ring
    _ ≤ w j * (10 * (a j + 2 * ∑ i, e j i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (contra j))
    _ = _ := by ring

private lemma split_sum {Y : Finset (Fin 23)} {u : Fin 23} (hu : u ∉ Y)
    (x : Fin 12 ≃ ↥((Yᶜ).erase u)) (y : Fin 10 ≃ ↥Y) (f : Fin 23 → ℕ) :
    ∑ z, f z = (∑ i, f (x i)) + f u + ∑ j, f (y j) := by
  have cv {S : Finset (Fin 23)} {m : ℕ} (p : Fin m ≃ ↥S) : (∑ z ∈ S, f z) = ∑ i, f (p i) := by
    rw [sum_subtype S (fun z => Iff.rfl) f]
    exact (Equiv.sum_comp p (fun z => f z.val)).symm
  rw [← sum_compl_add_sum Y,← sum_erase_add (Yᶜ) f (mem_compl.mpr hu),cv x,cv y]

private lemma doubled_even (w : Fin 23 → Fin 23 → ℕ) (sym : ∀ i j, w i j = w j i)
    (zero : ∀ i, w i i = 0) (S : Finset (Fin 23)) : 2 ∣ ∑ i ∈ S, ∑ j ∈ S, w i j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    simp only [sum_insert h,zero,zero_add,sum_add_distrib]
    have e : (∑ i ∈ S, w i a) = ∑ i ∈ S, w a i := sum_congr rfl fun i _ => sym _ _
    rw [e,← add_assoc,← two_mul]
    exact dvd_add (dvd_mul_right _ _) ih

private lemma partition_cost {Y : Finset (Fin 23)} {u : Fin 23} (hu : u ∉ Y)
    (x : Fin 12 ≃ ↥((Yᶜ).erase u)) (y : Fin 10 ≃ ↥Y) (w : Fin 23 → Fin 23 → ℕ)
    (sym : ∀ i j, w i j = w j i) (zero : ∀ i, w i i = 0)
    (xx : ∀ i, w u (x i) = 0) (yy : ∀ i j, w (y i) (y j) = 0) :
    ∑ i, ∑ j, w i j = (∑ i, ∑ j, w (x i) (x j)) +
      2 * ∑ i, ((∑ j, w (y i) (x j)) + w (y i) u) := by
  have x0 (i) : w (x i) u = 0 := (sym _ _).trans (xx i)
  have zy (i) : w u (y i) = w (y i) u := sym _ _
  have xy : (∑ i, ∑ j, w (x i) (y j)) = (∑ i, ∑ j, w (y i) (x j)) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sym _ _
  rw [split_sum hu x y]
  simp only [split_sum hu x y (w _),x0,zy,xx,yy,zero,sum_const_zero,
    add_zero,zero_add,sum_add_distrib,xy]
  ring

private lemma pick_ok (c z : Fin 12 → Bool) :
    let a : ℕ := ∑ j, if z j ∧ c j = true then 1 else 0
    let b : ℕ := ∑ j, if z j ∧ c j = false then 1 else 0
    let p := decide (a ≤ 1 + b)
    (∑ j, if z j ∧ p = c j then 1 else 0) + (if p = false then 1 else 0) = min a (1+b) := by
  intro a b p
  by_cases h : a ≤ 1 + b
  · have hp : p = true := decide_eq_true h
    rw [hp,min_eq_left h]
    simp only [Bool.true_eq]
    rfl
  · have hp : p = false := decide_eq_false h
    rw [hp,min_eq_right (by omega)]
    simp only [ite_true,Bool.false_eq]
    exact Nat.add_comm _ _

private lemma to_coloring (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] {Y : Finset (Fin 23)} {u : Fin 23}
    (hu : u ∉ Y) (x : Fin 12 ≃ ↥((Yᶜ).erase u)) (y : Fin 10 ≃ ↥Y)
    (xx : ∀ i, ¬ G.Adj u (x i)) (yy : ∀ i j, ¬ G.Adj (y i) (y j))
    (uy : ∀ i, G.Adj u (y i)) (c : Fin 12 → Bool)
    (cut : let H := (fun i j => decide (G.Adj (x i) (x j)))
      let Z : Fin 10 → Fin 12 → Bool := fun i j => decide (G.Adj (y i) (x j))
      (∑ i, ∑ j, if H i j ∧ c i = c j then 1 else 0) +
      2 * ∑ i, (let z := Z i; min (∑ j, if z j ∧ c j = true then 1 else 0)
      (1 + ∑ j, if z j ∧ c j = false then 1 else 0)) < (40:ℕ)) :
    ∃ d : Fin 23 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ d i = d j then 1 else 0) ≤ (38:ℕ) := by
  let Z : Fin 10 → Fin 12 → Bool := fun i j => decide (G.Adj (y i) (x j))
  let pick (c z : Fin 12 → Bool) := decide
    ((∑ j, if z j ∧ c j = true then 1 else 0) ≤ 1 + ∑ j, if z j ∧ c j = false then 1 else 0)
  let d (z : Fin 23) := if hy : z ∈ Y then pick c (Z (y.symm ⟨z,hy⟩))
    else if hx : z ∈ (Yᶜ).erase u then c (x.symm ⟨z,hx⟩) else false
  have dx (i) : d (x i) = c i := by
    have h := (x i).property
    have h' := mem_compl.mp (mem_erase.mp h).2
    simp [d,(mem_erase.mp h).1,h']
  have dy (i) : d (y i) = pick c (Z i) := by simp [d,(y i).property]
  have du : d u = false := by simp [d,hu]
  let w (i j : Fin 23) : ℕ := if G.Adj i j ∧ d i = d j then 1 else 0
  have sym (i j) : w i j = w j i := by simp only [w,show G.Adj i j ↔ G.Adj j i from G.adj_comm i j,show d i = d j ↔ d j = d i from eq_comm]
  have zero (i) : w i i = 0 := by simp [w]
  have hw (i) : (∑ j, w (y i) (x j)) + w (y i) u = (let z := Z i; min (∑ j, if z j ∧ c j = true then 1 else 0)
      (1 + ∑ j, if z j ∧ c j = false then 1 else 0)) := by
    refine Eq.trans ?_ (pick_ok c (Z i))
    simp only [w,dx,dy,du,(uy i).symm,true_and]
    simp [Z,pick]
  have cost := partition_cost hu x y w sym zero (by intro i; simp [w,xx])
    (by intro i j; simp [w,yy])
  simp only [hw] at cost
  have hmain : ∑ i, ∑ j, w i j < 40 := by
    rw [cost]
    simpa [w,dx,Z] using cut
  have even := doubled_even w sym zero univ
  exact ⟨d,show ∑ i, ∑ j, w i j ≤ 38 by omega⟩

def H1 : Prop := ∀ H : Fin 12 → Fin 12 → Bool,
  let deg (i : Fin 12) : ℕ := ∑ j, if H i j then 1 else 0
  let code (p : Equiv.Perm (Fin 12)) := ∑ i, ∑ j, if H (p i) (p j) then (2:ℕ)^(12*i.val+j.val) else 0
  let row (z : Fin 12 → Bool) :=
      (5:ℕ) ≤ (∑ j, if z j then 1 else 0) ∧ (∑ j, if z j then 1 else 0) ≤ (8:ℕ) ∧
      (∀ i j, z i → z j → ¬ H i j) ∧ (∀ i, ¬ z i → ∃ j, z j ∧ H i j)
  (∀ i j, H i j → H j i) → (∀ i, ¬ H i i) →
  (∀ i j k, H i j → H i k → ¬ H j k) →
  (∀ p, code p ≤ code (Equiv.refl _)) → 40 ≤ ∑ i, deg i →
  (∀ i, ∃ z, row z ∧ z i) →
  (∀ i j, i ≠ j → ¬ H i j → (∃ k, H i k ∧ H j k) ∨ ∃ z, row z ∧ z i ∧ z j) →
  (¬ ∃ P Q : Fin 12 → Bool, (∀ i, P i → Q i → False) ∧
      (∀ i j, H i j ↔ P i ∧ Q j ∨ Q i ∧ P j)) →
  (∀ i, deg i ≤ 4) →
  ∃ (m : ℕ) (w : Fin m → ℕ) (s : Fin m → Fin 12 → Bool), ∀ z, row z →
      (∑ k, w k * ((∑ i, ∑ j, if H i j ∧ s k i = s k j then 1 else 0) +
        20 * min (∑ j, if z j ∧ s k j = true then 1 else 0)
          (1 + ∑ j, if z j ∧ s k j = false then 1 else 0))) < (∑ k, w k) * 40

def H2 : Prop := ∀ H : Fin 12 → Fin 12 → Bool,
  let deg (i : Fin 12) : ℕ := ∑ j, if H i j then 1 else 0
  let code (p : Equiv.Perm (Fin 12)) := ∑ i, ∑ j, if H (p i) (p j) then (2:ℕ)^(12*i.val+j.val) else 0
  let row (z : Fin 12 → Bool) :=
      (5:ℕ) ≤ (∑ j, if z j then 1 else 0) ∧ (∑ j, if z j then 1 else 0) ≤ (8:ℕ) ∧
      (∀ i j, z i → z j → ¬ H i j) ∧ (∀ i, ¬ z i → ∃ j, z j ∧ H i j)
  (∀ i j, H i j → H j i) → (∀ i, ¬ H i i) →
  (∀ i j k, H i j → H i k → ¬ H j k) →
  (∀ p, code p ≤ code (Equiv.refl _)) → 40 ≤ ∑ i, deg i →
  (∀ i, ∃ z, row z ∧ z i) →
  (∀ i j, i ≠ j → ¬ H i j → (∃ k, H i k ∧ H j k) ∨ ∃ z, row z ∧ z i ∧ z j) →
  (¬ ∃ P Q : Fin 12 → Bool, (∀ i, P i → Q i → False) ∧
      (∀ i j, H i j ↔ P i ∧ Q j ∨ Q i ∧ P j)) →
  (∀ i, deg i ≤ 5) → (∃ i, 5 ≤ deg i) →
  ∃ (m : ℕ) (w : Fin m → ℕ) (s : Fin m → Fin 12 → Bool), ∀ z, row z →
      (∑ k, w k * ((∑ i, ∑ j, if H i j ∧ s k i = s k j then 1 else 0) +
        20 * min (∑ j, if z j ∧ s k j = true then 1 else 0)
          (1 + ∑ j, if z j ∧ s k j = false then 1 else 0))) < (∑ k, w k) * 40

def H3 : Prop := ∀ H : Fin 12 → Fin 12 → Bool,
  let deg (i : Fin 12) : ℕ := ∑ j, if H i j then 1 else 0
  let code (p : Equiv.Perm (Fin 12)) := ∑ i, ∑ j, if H (p i) (p j) then (2:ℕ)^(12*i.val+j.val) else 0
  let row (z : Fin 12 → Bool) :=
      (5:ℕ) ≤ (∑ j, if z j then 1 else 0) ∧ (∑ j, if z j then 1 else 0) ≤ (8:ℕ) ∧
      (∀ i j, z i → z j → ¬ H i j) ∧ (∀ i, ¬ z i → ∃ j, z j ∧ H i j)
  (∀ i j, H i j → H j i) → (∀ i, ¬ H i i) →
  (∀ i j k, H i j → H i k → ¬ H j k) →
  (∀ p, code p ≤ code (Equiv.refl _)) → 40 ≤ ∑ i, deg i →
  (∀ i, ∃ z, row z ∧ z i) →
  (∀ i j, i ≠ j → ¬ H i j → (∃ k, H i k ∧ H j k) ∨ ∃ z, row z ∧ z i ∧ z j) →
  (¬ ∃ P Q : Fin 12 → Bool, (∀ i, P i → Q i → False) ∧
      (∀ i j, H i j ↔ P i ∧ Q j ∨ Q i ∧ P j)) →
  (∃ i, 6 ≤ deg i) →
  ∃ (m : ℕ) (w : Fin m → ℕ) (s : Fin m → Fin 12 → Bool), ∀ z, row z →
      (∑ k, w k * ((∑ i, ∑ j, if H i j ∧ s k i = s k j then 1 else 0) +
        20 * min (∑ j, if z j ∧ s k j = true then 1 else 0)
          (1 + ∑ j, if z j ∧ s k j = false then 1 else 0))) < (∑ k, w k) * 40

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro low mid high G tf sat md _ _ _ ex _ _ _ _ bound hexes
  obtain ⟨u,deg⟩ := ex
  obtain ⟨hex,cyc,_⟩ := hexes
  let Y := G.neighborFinset u
  have nY : Y.card = 10 := (G.card_neighborFinset_eq_degree u).trans deg
  have hu : u ∉ Y := by simp [Y]
  have nX : ((Yᶜ).erase u).card = 12 := by
    rw [card_erase_of_mem (mem_compl.mpr hu),card_compl,nY]; rfl
  let num (x : Fin 12 ≃ ↥((Yᶜ).erase u)) :=
    ∑ i, ∑ j, if decide (G.Adj (x i) (x j)) then (2:ℕ)^(12*i.val+j.val) else 0
  obtain ⟨x,_,maximal⟩ := exists_max_image univ num (univ_nonempty_iff.mpr
    ⟨(equivFinOfCardEq nX).symm⟩)
  let y := (equivFinOfCardEq nY).symm
  have xx (i) : ¬ G.Adj u (x i) := by
    have h := mem_compl.mp (mem_erase.mp (x i).property).2
    simpa [Y] using h
  have uy (i) : G.Adj u (y i) := (G.mem_neighborFinset u _).mp (y i).property
  have tri (i j k : Fin 23) (a : G.Adj i j) (b : G.Adj i k) (c : G.Adj j k) : False :=
    tf _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨a,b,c⟩)
  have yy (i j) : ¬ G.Adj (y i) (y j) := tri _ _ _ (uy i) (uy j)
  let H : Fin 12 → Fin 12 → Bool := fun i j => decide (G.Adj (x i) (x j))
  let Z : Fin 10 → Fin 12 → Bool := fun i j => decide (G.Adj (y i) (x j))
  have cover (z : Fin 23) : z = u ∨ (∃ i, z = (x i).val) ∨ ∃ j, z = (y j).val := by
    by_cases h : z = u
    · exact .inl h
    by_cases h' : z ∈ Y
    · obtain ⟨j,hj⟩ := y.surjective ⟨z,h'⟩
      exact .inr (.inr ⟨j,congrArg Subtype.val hj.symm⟩)
    · obtain ⟨i,hi⟩ := x.surjective ⟨z,mem_erase.mpr ⟨h,mem_compl.mpr h'⟩⟩
      exact .inr (.inl ⟨i,congrArg Subtype.val hi.symm⟩)
  have maximalRow (i j) (h : ¬ G.Adj (y i) (x j)) : ∃ k, G.Adj (y i) (x k) ∧ G.Adj (x j) (x k) := by
    have ne : (y i).val ≠ (x j).val := fun e => xx j (e ▸ uy i)
    obtain ⟨z,hz,kz⟩ := sat _ _ ne h
    rcases cover z with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact (xx j kz.symm).elim
    · exact ⟨k,hz,kz⟩
    · exact (yy i k hz).elim
  let row (z : Fin 12 → Bool) :=
      (5:ℕ) ≤ (∑ j, if z j then 1 else 0) ∧ (∑ j, if z j then 1 else 0) ≤ (8:ℕ) ∧
      (∀ i j, z i → z j → ¬ H i j) ∧ (∀ i, ¬ z i → ∃ j, z j ∧ H i j)
  have ok (i) : row (Z i) := by
    have degree : G.degree (y i) = (∑ j, if G.Adj (y i) j then 1 else 0) := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole, Nat.cast_id]
    rw [split_sum hu x y] at degree
    simp only [yy,(uy i).symm,ite_true,ite_false,sum_const_zero,add_zero] at degree
    have dw : G.degree (y i) = (∑ j, if Z i j then 1 else 0) + 1 := by
      simpa only [Z,decide_eq_true_eq] using degree
    have lo := md (y i)
    have hi := (bound _ _ (uy i)).1
    refine ⟨by omega,by omega,?_,?_⟩
    · intro j k a b c
      exact tri _ _ _ (of_decide_eq_true a) (of_decide_eq_true b) (of_decide_eq_true c)
    · intro j h
      obtain ⟨k,a,b⟩ := maximalRow i j (fun hz => h (decide_eq_true hz))
      exact ⟨k,decide_eq_true a,decide_eq_true b⟩
  let d (i : Fin 12) : ℕ := ∑ j, if H i j then 1 else 0
  by_cases big : 40 ≤ ∑ i, d i
  · have sym (i j) (h : H i j) : H j i := decide_eq_true (of_decide_eq_true h).symm
    have loop (i) : ¬ H i i := by simp [H]
    have htri (i j k) (h : H i j) (a : H i k) (b : H j k) : False :=
      tri _ _ _ (of_decide_eq_true h) (of_decide_eq_true a) (of_decide_eq_true b)
    let code (p : Equiv.Perm (Fin 12)) := ∑ i, ∑ j, if H (p i) (p j) then (2:ℕ)^(12*i.val+j.val) else 0
    have canon (p) : code p ≤ code (Equiv.refl _) := by
      exact maximal (p.trans x) (mem_univ _)
    have cov (j) : ∃ z, row z ∧ z j := by
      obtain ⟨z,uz,xz⟩ := sat u (x j) (mem_erase.mp (x j).property).1.symm (xx j)
      obtain ⟨i,e⟩ := y.surjective ⟨z,(G.mem_neighborFinset u z).mpr uz⟩
      exact ⟨Z i,ok i,decide_eq_true (show G.Adj (y i) (x j) by rw [e]; exact xz.symm)⟩
    have pair (i j) (ne : i ≠ j) (h : ¬ H i j) :
        (∃ k, H i k ∧ H j k) ∨ ∃ z, row z ∧ z i ∧ z j := by
      obtain ⟨z,a,b⟩ := sat (x i) (x j) (fun e => ne (x.injective (Subtype.ext e)))
        (fun hj => h (decide_eq_true hj))
      rcases cover z with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · exact (xx i a.symm).elim
      · exact .inl ⟨k,decide_eq_true a,decide_eq_true b⟩
      · exact .inr ⟨Z k,ok k,decide_eq_true a.symm,decide_eq_true b.symm⟩
    have nb : ¬ ∃ P Q : Fin 12 → Bool, (∀ i, P i → Q i → False) ∧
        (∀ i j, H i j ↔ P i ∧ Q j ∨ Q i ∧ P j) := by
      rintro ⟨P,Q,dis,edges⟩
      exact notPentagon G hex cyc (fun i => x i) (fun i => y i) u
        (fun _ _ e => x.injective (Subtype.ext e)) (fun _ _ e => y.injective (Subtype.ext e))
        (fun j => (mem_erase.mp (x j).property).1.symm) cover xx yy uy P Q dis
        (by simpa only [H,decide_eq_true_eq] using edges)
        (fun _ _ _ a b => tri _ _ _ a b) maximalRow
    have certificates : ∃ (m : ℕ) (w : Fin m → ℕ) (s : Fin m → Fin 12 → Bool), ∀ z, row z →
          (∑ k, w k * ((∑ i, ∑ j, if H i j ∧ s k i = s k j then 1 else 0) +
            20 * min (∑ j, if z j ∧ s k j = true then 1 else 0)
              (1 + ∑ j, if z j ∧ s k j = false then 1 else 0))) < (∑ k, w k) * 40 := by
      by_cases l : ∀ i, d i ≤ 4
      · exact low H sym loop htri canon big cov pair nb l
      by_cases h : ∀ i, d i ≤ 5
      · push Not at l
        obtain ⟨i,hi⟩ := l
        exact mid H sym loop htri canon big cov pair nb h ⟨i,hi⟩
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact high H sym loop htri canon big cov pair nb ⟨i,hi⟩
    obtain ⟨m,w,s,hs⟩ := certificates
    obtain ⟨k,hk⟩ := average w
      (fun k => ∑ i, ∑ j, if H i j ∧ s k i = s k j then 1 else 0)
      (fun k i => min (∑ j, if Z i j ∧ s k j = true then 1 else 0)
        (1 + ∑ j, if Z i j ∧ s k j = false then 1 else 0))
      (fun i => hs (Z i) (ok i))
    exact to_coloring G hu x y xx yy uy (s k) hk
  · apply to_coloring G hu x y xx yy uy (fun _ => false)
    simpa [d,H] using lt_of_not_ge big

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1_H2_R1
