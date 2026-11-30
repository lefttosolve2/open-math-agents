import OMAStatements.S_mo_240116

open Matrix
open scoped BigOperators

namespace HoffmanSingletonAux

open OMA.S_mo_240116

lemma feasible_bdd {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove (feasibleValues G) := by
  classical
  refine ⟨(Fintype.card V : ℝ) ^ 2, ?_⟩
  rintro r ⟨X, hp, ht, _, rfl⟩
  have hd (i : V) : 0 ≤ X i i := by
    have h := (hp.submatrix (fun _ : Unit => i)).dotProduct_mulVec_nonneg (fun _ => 1)
    simpa [Matrix.mulVec, dotProduct] using h
  have hd' (i : V) : X i i ≤ 1 := by
    rw [← ht]
    exact Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  have he (i j : V) : X i j ≤ 1 := by
    let q : Bool → V := fun b => if b then j else i
    let v : Bool → ℝ := fun b => if b then -1 else 1
    have h := (hp.submatrix q).dotProduct_mulVec_nonneg v
    have hs : X j i = X i j := by simpa using hp.isHermitian.apply i j
    simp [q, v, Matrix.mulVec, dotProduct, hs] at h
    linarith [hd' i, hd' j]
  calc
    (∑ i, ∑ j, X i j) ≤ ∑ _i : V, ∑ _j : V, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))
    _ = _ := by simp [pow_two]

abbrev V := Bool × ZMod 5 × ZMod 5

def adjacent : V → V → Bool
  | (false,x,y), (false,u,v) => decide (x = u ∧ (y = v + 1 ∨ v = y + 1))
  | (true,x,y), (true,u,v) => decide (x = u ∧ (y = v + 2 ∨ v = y + 2))
  | (false,x,y), (true,m,b) => decide (y = m * x + b)
  | (true,m,b), (false,x,y) => decide (y = m * x + b)

lemma adj_symm : ∀ i j : V, adjacent i j = adjacent j i := by decide

lemma adj_loop : ∀ i : V, adjacent i i = false := by decide

def graph : SimpleGraph V where
  Adj i j := adjacent i j = true
  symm := ⟨fun {i j} h => (adj_symm i j).symm.trans h⟩
  loopless := ⟨fun i h => by rw [adj_loop i] at h; contradiction⟩

def entry (i j : V) : ℕ := if adjacent i j then 1 else 0

lemma entry_loop (i : V) : entry i i = 0 := by simp [entry, adj_loop]

lemma entry_symm (i j : V) : entry i j = entry j i := by
  unfold entry
  rw [adj_symm i j]

lemma entry_eq_one {i j : V} (h : graph.Adj i j) : entry i j = 1 := by
  simp [entry, show adjacent i j = true from h]

lemma nat_rows : ∀ i : V, ∑ j : V, entry i j = 7 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma nat_common : ∀ i j : V,
    (∑ k : V, entry i k * entry k j) + entry i j = (if i = j then 6 else 0) + 1 := by
  decide

lemma no_triangle : graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨i,j,k,hij,hik,hjk,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  have h := nat_common i j
  rw [if_neg hij.ne, entry_eq_one hij] at h
  have hk := Finset.single_le_sum (f := fun k => entry i k * entry k j)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
  rw [entry_eq_one hik, entry_eq_one hjk.symm] at hk
  omega

def adjacency : Matrix V V ℝ := Matrix.of fun i j => entry i j

def ones : Matrix V V ℝ := Matrix.of fun _ _ => 1

lemma rows (i : V) : ∑ j, adjacency i j = 7 := by
  change (∑ j : V, (entry i j : ℝ)) = 7
  rw [← Nat.cast_sum, nat_rows]
  norm_num

lemma cols (j : V) : ∑ i, adjacency i j = 7 := by
  simpa only [adjacency, Matrix.of_apply, entry_symm _ j] using rows j

lemma adjacency_square :
    adjacency * adjacency = (6 : ℝ) • 1 - adjacency + ones := by
  ext i j
  have h : (∑ k : V, (entry i k : ℝ) * entry k j) + entry i j =
      (if i = j then (6 : ℝ) else 0) + 1 := by
    exact_mod_cast nat_common i j
  simp only [Matrix.mul_apply, adjacency, ones, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij] at h ⊢ <;> linarith

lemma shifted_pos : (adjacency + (3 : ℝ) • 1).PosSemidef := by
  let S := adjacency + (3 : ℝ) • (1 : Matrix V V ℝ)
  let B := S - (1/10 : ℝ) • ones
  have hJ : ones.PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : V => (1 : ℝ)) using 1
    ext i j
    simp [ones, Matrix.vecMulVec_apply]
  have hS : S * S = (5 : ℝ) • S + ones := by
    dsimp [S]
    simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      adjacency_square]
    module
  have hSJ : S * ones = (10 : ℝ) • ones := by
    ext i j
    change ((adjacency + (3 : ℝ) • 1) * ones) i j = _
    rw [add_mul, smul_mul_assoc, one_mul]
    norm_num [Matrix.mul_apply, ones, rows]
  have hJS : ones * S = (10 : ℝ) • ones := by
    ext i j
    change (ones * (adjacency + (3 : ℝ) • 1)) i j = _
    rw [mul_add, mul_smul_comm, mul_one]
    norm_num [Matrix.mul_apply, ones, cols]
  have hJJ : ones * ones = (50 : ℝ) • ones := by
    ext i j
    norm_num [Matrix.mul_apply, ones, Fintype.card_prod, ZMod.card]
  have hB : B * B = (5 : ℝ) • B := by
    dsimp [B]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hS, hSJ, hJS, hJJ, smul_smul]
    module
  have hherm : Bᴴ = B := by
    ext i j
    simp only [B, S, Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, adjacency, ones, Matrix.of_apply, Matrix.one_apply]
    simp only [entry_symm j i, eq_comm (a := j) (b := i)]
  change S.PosSemidef
  have heq : S = (1/5 : ℝ) • (Bᴴ * B) + (1/10 : ℝ) • ones := by
    rw [hherm, hB]
    dsimp [B]
    module
  rw [heq]
  exact ((Matrix.posSemidef_conjTranspose_mul_self B).smul (by norm_num)).add
    (hJ.smul (by norm_num))

end HoffmanSingletonAux

open OMA.S_mo_240116 HoffmanSingletonAux

theorem OMA.solution : type_of% @OMA.S_mo_240116.main := by
  refine ⟨V, inferInstance, graph, ?_, no_triangle, ?_⟩
  · norm_num [V, Fintype.card_prod, ZMod.card]
  · let X : Matrix V V ℝ := (1/150 : ℝ) • (adjacency + (3 : ℝ) • 1)
    have ht : X.trace = 1 := by
      have htr : adjacency.trace = 0 := by
        simp [Matrix.trace, adjacency, entry_loop]
      norm_num [X, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, htr,
        V, Fintype.card_prod, ZMod.card]
    have hx (i j : V) (h : graphᶜ.Adj i j) : X i j = 0 := by
      obtain ⟨hne, hnot⟩ := (SimpleGraph.compl_adj graph i j).mp h
      have hf : adjacent i j = false := Bool.eq_false_iff.mpr hnot
      simp [X, adjacency, entry, hf, hne]
    have hsum : (∑ i, ∑ j, X i j) = 10 / 3 := by
      have hrow (i : V) : (∑ j, X i j) = 1 / 15 := by
        simp [X, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, rows]
        norm_num
      simp_rw [hrow]
      norm_num [V, Fintype.card_prod, ZMod.card]
    have hfeas : (10/3 : ℝ) ∈ feasibleValues graphᶜ :=
      ⟨X, shifted_pos.smul (by norm_num), ht, hx, hsum.symm⟩
    exact (by norm_num : (3 : ℝ) < 10/3).trans_le (le_csSup (feasible_bdd _) hfeas)
