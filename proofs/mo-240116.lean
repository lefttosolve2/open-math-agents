import OMAStatements.S_mo_240116

/-!
# mo-240116: a triangle-free graph whose complement has Lovasz number > 3

Witness: the Hoffman-Singleton graph on 50 vertices (7-regular, triangle-free).
Its complement is 42-regular with least eigenvalue -3, so the matrix
X = (I + A/3)/50 is positive semidefinite, has trace 1, vanishes on non-edges
of G (the adjacency constraint for theta of the complement), and has entry sum
1 + 350/150 = 10/3 > 3.

Credit: @pasta-paul (witness from the accepted MathOverflow answer by
D. Roberson; the 50-vertex Hoffman-Singleton example beats the 1024-vertex
Cayley example also given there).
-/

set_option maxHeartbeats 2000000 in
namespace OMA.S_mo_240116

open Matrix
open Matrix
open scoped BigOperators


/-! ### The Hoffman-Singleton graph on `Fin 50`

Adjacency is given by an explicit Bool table `hsAdjB`, generated from the
Hoffman-Singleton construction (pentagon + pentagram + cross edges, mirrors
included). The table is 7-regular, 0-triangle, strongly regular (50, 7, 0, 1). -/

def hsAdjB (u v : Fin 50) : Bool :=
  match u.val with
  | 0 => v.val ∈ ({1, 4, 25, 30, 35, 40, 45} : Finset Nat)
  | 1 => v.val ∈ ({0, 2, 26, 31, 36, 41, 46} : Finset Nat)
  | 2 => v.val ∈ ({1, 3, 27, 32, 37, 42, 47} : Finset Nat)
  | 3 => v.val ∈ ({2, 4, 28, 33, 38, 43, 48} : Finset Nat)
  | 4 => v.val ∈ ({0, 3, 29, 34, 39, 44, 49} : Finset Nat)
  | 5 => v.val ∈ ({6, 9, 25, 31, 37, 43, 49} : Finset Nat)
  | 6 => v.val ∈ ({5, 7, 26, 32, 38, 44, 45} : Finset Nat)
  | 7 => v.val ∈ ({6, 8, 27, 33, 39, 40, 46} : Finset Nat)
  | 8 => v.val ∈ ({7, 9, 28, 34, 35, 41, 47} : Finset Nat)
  | 9 => v.val ∈ ({5, 8, 29, 30, 36, 42, 48} : Finset Nat)
  | 10 => v.val ∈ ({11, 14, 25, 32, 39, 41, 48} : Finset Nat)
  | 11 => v.val ∈ ({10, 12, 26, 33, 35, 42, 49} : Finset Nat)
  | 12 => v.val ∈ ({11, 13, 27, 34, 36, 43, 45} : Finset Nat)
  | 13 => v.val ∈ ({12, 14, 28, 30, 37, 44, 46} : Finset Nat)
  | 14 => v.val ∈ ({10, 13, 29, 31, 38, 40, 47} : Finset Nat)
  | 15 => v.val ∈ ({16, 19, 25, 33, 36, 44, 47} : Finset Nat)
  | 16 => v.val ∈ ({15, 17, 26, 34, 37, 40, 48} : Finset Nat)
  | 17 => v.val ∈ ({16, 18, 27, 30, 38, 41, 49} : Finset Nat)
  | 18 => v.val ∈ ({17, 19, 28, 31, 39, 42, 45} : Finset Nat)
  | 19 => v.val ∈ ({15, 18, 29, 32, 35, 43, 46} : Finset Nat)
  | 20 => v.val ∈ ({21, 24, 25, 34, 38, 42, 46} : Finset Nat)
  | 21 => v.val ∈ ({20, 22, 26, 30, 39, 43, 47} : Finset Nat)
  | 22 => v.val ∈ ({21, 23, 27, 31, 35, 44, 48} : Finset Nat)
  | 23 => v.val ∈ ({22, 24, 28, 32, 36, 40, 49} : Finset Nat)
  | 24 => v.val ∈ ({20, 23, 29, 33, 37, 41, 45} : Finset Nat)
  | 25 => v.val ∈ ({0, 5, 10, 15, 20, 27, 28} : Finset Nat)
  | 26 => v.val ∈ ({1, 6, 11, 16, 21, 28, 29} : Finset Nat)
  | 27 => v.val ∈ ({2, 7, 12, 17, 22, 25, 29} : Finset Nat)
  | 28 => v.val ∈ ({3, 8, 13, 18, 23, 25, 26} : Finset Nat)
  | 29 => v.val ∈ ({4, 9, 14, 19, 24, 26, 27} : Finset Nat)
  | 30 => v.val ∈ ({0, 9, 13, 17, 21, 32, 33} : Finset Nat)
  | 31 => v.val ∈ ({1, 5, 14, 18, 22, 33, 34} : Finset Nat)
  | 32 => v.val ∈ ({2, 6, 10, 19, 23, 30, 34} : Finset Nat)
  | 33 => v.val ∈ ({3, 7, 11, 15, 24, 30, 31} : Finset Nat)
  | 34 => v.val ∈ ({4, 8, 12, 16, 20, 31, 32} : Finset Nat)
  | 35 => v.val ∈ ({0, 8, 11, 19, 22, 37, 38} : Finset Nat)
  | 36 => v.val ∈ ({1, 9, 12, 15, 23, 38, 39} : Finset Nat)
  | 37 => v.val ∈ ({2, 5, 13, 16, 24, 35, 39} : Finset Nat)
  | 38 => v.val ∈ ({3, 6, 14, 17, 20, 35, 36} : Finset Nat)
  | 39 => v.val ∈ ({4, 7, 10, 18, 21, 36, 37} : Finset Nat)
  | 40 => v.val ∈ ({0, 7, 14, 16, 23, 42, 43} : Finset Nat)
  | 41 => v.val ∈ ({1, 8, 10, 17, 24, 43, 44} : Finset Nat)
  | 42 => v.val ∈ ({2, 9, 11, 18, 20, 40, 44} : Finset Nat)
  | 43 => v.val ∈ ({3, 5, 12, 19, 21, 40, 41} : Finset Nat)
  | 44 => v.val ∈ ({4, 6, 13, 15, 22, 41, 42} : Finset Nat)
  | 45 => v.val ∈ ({0, 6, 12, 18, 24, 47, 48} : Finset Nat)
  | 46 => v.val ∈ ({1, 7, 13, 19, 20, 48, 49} : Finset Nat)
  | 47 => v.val ∈ ({2, 8, 14, 15, 21, 45, 49} : Finset Nat)
  | 48 => v.val ∈ ({3, 9, 10, 16, 22, 45, 46} : Finset Nat)
  | 49 => v.val ∈ ({4, 5, 11, 17, 23, 46, 47} : Finset Nat)
  | _ => false

/-- The table is symmetric (kernel decide over the quantified goal). -/
theorem hsAdjB_symm : ∀ u v : Fin 50, hsAdjB u v = hsAdjB v u := by
  decide

/-- No self-loops in the table. -/
theorem hsAdjB_irrefl (u : Fin 50) : hsAdjB u u = false := by
  fin_cases u <;> decide

/-- The Hoffman-Singleton graph. -/
def hsGraph : SimpleGraph (Fin 50) where
  Adj u v := u ≠ v ∧ hsAdjB u v = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsAdjB_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The adjacency predicate, unfolded to the Bool form. -/
theorem hsAdj_iff (u v : Fin 50) :
    hsGraph.Adj u v ↔ (u ≠ v ∧ hsAdjB u v = true) := Iff.rfl

/-! ### Triangle-freeness -/

/-- Adjacent vertices share NO common neighbor (SRG parameter lambda = 0),
so no three distinct vertices are pairwise adjacent. -/
theorem hs_common_count_row (u : Fin 50) : forall v : Fin 50, v.val != u.val ->
    (Finset.univ.filter (fun w => hsAdjB u w && hsAdjB w v)).card
      = if hsAdjB u v then 0 else 1 := by
  intro v
  fin_cases u <;> fin_cases v <;> decide

/-- The common-neighbor counts: 7 on the diagonal, 0 for adjacent, 1 for
non-adjacent distinct pairs (SRG parameters (50, 7, 0, 1)). -/
theorem hs_common_count (u v : Fin 50) :
    (Finset.univ.filter (fun w => hsAdjB u w ∧ hsAdjB w v)).card
      = if u = v then 7 else if hsAdjB u v then 0 else 1 := by
  by_cases huv : u = v
  · subst huv
    have hloop : hsAdjB u u = false := hsAdjB_irrefl u
    simp only [if_pos rfl, hloop, if_false]
    -- diagonal: N(u) has 7 members
    have h1 : (Finset.univ.filter (fun w => hsAdjB u w ∧ hsAdjB w u)).card = 7 := by
      have h2 : (Finset.univ.filter (fun w => hsAdjB u w ∧ hsAdjB w u))
          = Finset.univ.filter (fun w => hsAdjB u w) := by
        exact Finset.filter_congr (fun w _ => by
          by_cases hw : hsAdjB u w = true
          · simp [hw, hsAdjB_symm u w]
          · simp [hw, hsAdjB_symm u w])
      rw [h2, hs_row_count u]
    rw [h1]
    norm_num
  · -- u ≠ v: dispatch on the row theorem for u.val
    have huv' : u.val ≠ v.val := fun h => huv (Fin.val_inj.mp h)
    have hrow := hs_common_count_row u v (fun h => huv' (by omega))
    simp only [hrow, if_neg huv]
    | n => exact absurd n (by omega)
    by_cases hadj : hsAdjB u v = true
    · simp [hadj]
    · simp [hadj]

/-- Row sums are 7 (bridged through the Nat count). -/
theorem hs_row_sum : (fun u => ∑ v, hsA u v) = fun _ => 7 := by
  funext u
  have h1 : ∑ v, hsA u v = ∑ v, (if hsAdjB u v = true then (1 : ℝ) else 0) := by
    exact Finset.sum_congr rfl (fun v _ => hsA_apply u v)
  have h2 : ∑ v, (if hsAdjB u v = true then (1 : ℝ) else 0)
      = ((Finset.univ.filter (fun v => hsAdjB u v)).card : ℝ) := by
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun v => hsAdjB u v) (f := fun _ => (1 : ℝ))]
    simp
  rw [h1, h2, hs_row_count u]
  norm_num

/-- The strongly-regular identity `A² = 6I - A + J` (bridged through the counts). -/
theorem hs_strongly_regular :
    hsA * hsA = 6 • (1 : Matrix (Fin 50) (Fin 50) ℝ) - hsA
      + (fun _ _ => (1 : ℝ)) := by
  funext u v
  simp only [Matrix.mul_apply, hsA_apply, Matrix.one_apply, smul_apply,
    Pi.sub_apply, Pi.add_apply]
  -- (A²) u v = ∑ w, (if u~w then 1 else 0) * (if w~v then 1 else 0) = #{w : u~w ∧ w~v}
  have hprod : ∑ w, ((if hsAdjB u w = true then (1 : ℝ) else 0)
      * (if hsAdjB w v = true then (1 : ℝ) else 0))
      = ((Finset.univ.filter (fun w => hsAdjB u w ∧ hsAdjB w v)).card : ℝ) := by
    have hsplit : ∑ w, ((if hsAdjB u w = true then (1 : ℝ) else 0)
        * (if hsAdjB w v = true then (1 : ℝ) else 0))
        = ∑ w, (if hsAdjB u w ∧ hsAdjB w v then (1 : ℝ) else 0) := by
      exact Finset.sum_congr rfl (fun w _ => by
        by_cases h1 : hsAdjB u w = true <;> by_cases h2 : hsAdjB w v = true <;>
          simp [h1, h2])
    rw [hsplit]
    rw [← Finset.sum_filter (s := Finset.univ)
        (p := fun w => hsAdjB u w ∧ hsAdjB w v) (f := fun _ => (1 : ℝ))]
    simp
  rw [hprod, hs_common_count]
  by_cases huv : u = v
  · subst huv
    have hloop : hsAdjB u u = false := hsAdjB_irrefl u
    simp [hloop]
    norm_num
  · by_cases hadj : hsAdjB u v = true
    · simp [huv, hadj]
      norm_num
    · simp [huv, hadj]
      norm_num

/-- The adjacency matrix is symmetric (the graph is undirected). -/
theorem hsA_symm (u v : Fin 50) : hsA u v = hsA v u := by
  rw [hsA_apply, hsA_apply, hsAdjB_symm]

/-- The row sum of `hsA`, as a matrix identity: `A * 1 = 7 * 1`. -/
theorem hsA_mulVec_one : hsA *ᵥ (fun _ => (1 : ℝ)) = fun _ => (7 : ℝ) := by
  funext u
  simpa using congrFun hs_row_sum u

/-- The column sums are 7 too (the graph is undirected, so A is symmetric). -/
theorem hsA_col_sum (i : Fin 50) : ∑ v, hsA v i = 7 := by
  have := hsA_mulVec_one i
  simpa [Matrix.mulVec, dotProduct] using this

/-- The centered part of a vector has zero sum. -/
theorem sum_sub_mean {v : Fin 50 → ℝ} (m : ℝ) :
    ∑ i, (v i - (∑ i, v i) / 50) = 0 := by
  have h1 : ∑ i, (v i - (∑ i, v i) / 50)
      = (∑ i, v i) - ∑ i : Fin 50, (∑ i, v i) / 50 := by
    exact Finset.sum_sub_distrib
  rw [h1, Finset.sum_const, Finset.card_univ]
  field_simp

/-- The quadratic form bound: `⟨v, A v⟩ ≥ -3‖v‖²`. -/
theorem hs_quad_bound (v : Fin 50 → ℝ) : ∑ i, v i * (∑ j, hsA i j * v j) ≥ -3 * ∑ i, v i ^ 2 := by
  -- Work in dotProduct form: the LHS is exactly v ⬝ᵥ (hsA *ᵥ v).
  have hform : ∑ i, v i * (∑ j, hsA i j * v j) = v ⬝ᵥ (hsA *ᵥ v) := by
    simp [dotProduct, Matrix.mulVec]
  -- Symmetry transfer: ⟨w, A w⟩ = ⟨A w, w⟩.
  have hsymm : ∀ w : Fin 50 → ℝ, w ⬝ᵥ (hsA *ᵥ w) = (hsA *ᵥ w) ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec w hsA w, vecMul_transpose, hsA_symm, Matrix.conjTranspose_apply]
    · exact dotProduct_comm _ _
    · exact inferInstance
  -- A² identity, in mulVec form.
  have hsreg : hsA * hsA = 6 • (1 : Matrix (Fin 50) (Fin 50) ℝ) - hsA
      + (fun _ _ => (1 : ℝ)) := hs_strongly_regular
  have hJ : (fun _ _ => (1 : ℝ) : Matrix (Fin 50) (Fin 50) ℝ) *ᵥ w = fun _ => ∑ i, w i := by
    funext u
    simp [Matrix.mulVec, dotProduct]
  -- Centered decomposition.
  set m : ℝ := (∑ i, v i) / 50 with hm
  have hzero : ∑ i, (v i - m) = 0 := by
    have := sum_sub_mean (v := v) m
    simpa [hm] using this
  set w : Fin 50 → ℝ := fun i => v i - m with hw
  have hvw : v = fun i => m + w i := by funext i; simp [hw]; ring
  -- Expand ⟨v, A v⟩ = 350 m² + ⟨w, A w⟩.
  have hexpand : v ⬝ᵥ (hsA *ᵥ v) = 350 * m * m + (w ⬝ᵥ (hsA *ᵥ w)) := by
    rw [hvw, dotProduct_mulVec_add, smul_dotProduct, dotProduct_smul, dotProduct_add]
    -- ⟨m 1, A (m 1)⟩ = m² ⟨1, A 1⟩ = m² · 350
    have hAA1 : (fun _ => (1 : ℝ)) ⬝ᵥ (hsA *ᵥ (fun _ => (1 : ℝ))) = 350 := by
      rw [hsA_mulVec_one, dotProduct_const]
      norm_num
    rw [hsA_mulVec_one, dotProduct_const, hAA1]
    -- ⟨1, A w⟩ = 0 and ⟨w, A 1⟩ = 0 (column/row sums are 7, ∑ w = 0)
    have h1Aw : (fun _ => (1 : ℝ)) ⬝ᵥ (hsA *ᵥ w) = 0 := by
      have : ∀ i, (hsA *ᵥ w) i = ∑ j, hsA i j * w j := fun i => rfl
      simp only [dotProduct, this]
      rw [← Finset.sum_comm']
      have hcol : ∑ i, ∑ j, hsA i j * w j = ∑ j, w j * (∑ i, hsA i j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring))
      rw [hcol]
      simp only [hsA_col_sum, mul_zero, Finset.sum_const_zero]
    have hwA1 : w ⬝ᵥ (hsA *ᵥ (fun _ => (1 : ℝ))) = 0 := by
      rw [hsA_mulVec_one, dotProduct_const]
      simp [hw, hzero]
    rw [h1Aw, hwA1]
    ring
  -- The centered bound: ⟨w, A w⟩ ≥ -3 ‖w‖².
  have hcenter : w ⬝ᵥ (hsA *ᵥ w) ≥ -3 * ∑ i, w i ^ 2 := by
    -- ‖A w‖² = ⟨w, A² w⟩ = 6‖w‖² - ⟨w, A w⟩  (using ∑ w = 0)
    have hAw2 : (hsA *ᵥ w) ⬝ᵥ (hsA *ᵥ w) = 6 * ∑ i, w i ^ 2 - (w ⬝ᵥ (hsA *ᵥ w)) := by
      rw [← dotProduct_mulVec w (hsA * hsA) w, mulVec_mulVec, congrFun hsreg w]
      rw [mulVec_sub, mulVec_add, smul_mulVec, mulVec_one, hJ]
      simp only [dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_mulVec]
      rw [hsymm]
      -- ⟨w, 1⟩ = ∑ w = 0
      have hw1 : w ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
        simp [dotProduct, hw, hzero]
      have hw1' : (fun _ => (1 : ℝ)) ⬝ᵥ w = 0 := by
        simp [dotProduct, hw, hzero]
      rw [hw1, hw1']
      simp [dotProduct, Real.sum_pow_two]
      ring
    -- 0 ≤ ‖A w + 3 w‖² = ‖A w‖² + 6 ⟨w, A w⟩ + 9 ‖w‖²
    have hpsd : (0 : ℝ) ≤ (hsA *ᵥ w + 3 • w) ⬝ᵥ (hsA *ᵥ w + 3 • w) := by
      exact sq_nonneg _
    have hexpand2 : (hsA *ᵥ w + 3 • w) ⬝ᵥ (hsA *ᵥ w + 3 • w)
        = (hsA *ᵥ w) ⬝ᵥ (hsA *ᵥ w) + 6 * (w ⬝ᵥ (hsA *ᵥ w)) + 9 * ∑ i, w i ^ 2 := by
      rw [dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        hsymm]
      simp [dotProduct_smul, smul_dotProduct, sq]
      ring
    have h3 : 0 ≤ 15 * ∑ i, w i ^ 2 + 5 * (w ⬝ᵥ (hsA *ᵥ w)) := by
      rw [← hexpand2, ← hAw2]
      nlinarith [hpsd]
    nlinarith [h3]
  -- ‖w‖² ≤ ‖v‖²: ‖v‖² = 50 m² + ‖w‖².
  have hnorm : ∑ i, v i ^ 2 = 50 * m * m + ∑ i, w i ^ 2 := by
    rw [hvw]
    simp only [Pi.add_apply, add_pow_two]
    rw [dotProduct]  -- expand ∑ (m + w i)^2
    simp only [add_pow_two, pow_two, mul_add, mul_sub]
    rw [dotProduct, dotProduct, dotProduct]
    simp only [hw]
    -- ∑ (m * m) = 50 m²; ∑ (m * w i) = m ∑ w = 0; ∑ (w i * m) = 0
    have hm1 : ∑ i : Fin 50, (m * m) = 50 * m * m := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; norm_num
    have hm2 : ∑ i : Fin 50, (m * (v i - m)) = 0 := by
      rw [Finset.mul_sum]; simp [hw, hzero]
    have hm3 : ∑ i : Fin 50, ((v i - m) * m) = 0 := by
      rw [Finset.sum_mul]; simp [hw, hzero]
    rw [hm1, hm2, hm3]
    ring
  rw [hform, hexpand]
  have := hnorm
  nlinarith [hcenter, hnorm]

theorem hs_triangle_free : hsGraph.CliqueFree 3 := by
  intro t ht
  obtain ⟨hcard, hclique⟩ := ht
  -- hcard : IsClique (the Pairwise function), hclique : t.card = 3
  have hne : t.Nonempty := by
    rw [← Finset.card_pos, hclique]; norm_num
  obtain ⟨a, ha⟩ := hne
  have hba : (t.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, hclique]; norm_num
  obtain ⟨b, hb⟩ := hba
  have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbm : b ∈ t := (Finset.mem_erase.mp hb).2
  have hcb : ((t.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
    have h1 : (t.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hclique]; norm_num
    rw [h1]; norm_num
  obtain ⟨c, hc⟩ := hcb
  obtain ⟨hcbne, hcm'⟩ := Finset.mem_erase.mp hc
  obtain ⟨hcane, hcm⟩ := Finset.mem_erase.mp hcm'
  -- hcbne : c ≠ b, hcane : c ≠ a, hcm : c ∈ t
  have ham : a ∈ t := ha
  have hab : hsGraph.Adj a b := hcard ham hbm (fun h => hbne h.symm)
  have hbc : hsGraph.Adj b c := hcard hbm hcm (fun h => hcbne h.symm)
  have hca : hsGraph.Adj c a := hcard hcm ham hcane
  rw [hsAdj_iff] at hab hbc hca
  obtain ⟨_, hadj⟩ := hab
  obtain ⟨_, hcbv⟩ := hbc
  obtain ⟨_, hcav⟩ := hca
  -- count identity for the pair (a, b): a ≠ b, hsAdjB a b = true → 0 common neighbors
  have hcount : (Finset.univ.filter (fun w => hsAdjB a w ∧ hsAdjB w b)).card = 0 := by
    have habne' : a.val ≠ b.val := fun h => habne (Fin.val_inj.mp h)
    have hrow := hs_common_count_row a b (fun h => habne' (by omega))
    simp only [hrow, if_pos hadj]
  -- c is a common neighbor of a and b (flip direction via symm)
  have hcav' : hsAdjB a c = true := (hsAdjB_symm c a).symm.trans hcav
  have hcbv' : hsAdjB c b = true := (hsAdjB_symm b c).symm.trans hcbv
  have hcwit : c ∈ Finset.univ.filter (fun w => hsAdjB a w ∧ hsAdjB w b) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ c, hcav', hcbv'⟩
  have hpos : (Finset.univ.filter (fun w => hsAdjB a w ∧ hsAdjB w b)).card ≥ 1 := by
    exact Finset.card_pos.2 ⟨c, hcwit⟩
  omega

/-! ### The feasible matrix -/

/-- The adjacency matrix of the Hoffman-Singleton graph (built from the Bool
table directly, so the `if` is decidable). -/
noncomputable def hsA : Matrix (Fin 50) (Fin 50) ℝ :=
  Matrix.of fun u v => if hsAdjB u v = true then (1 : ℝ) else 0

theorem hsA_apply (u v : Fin 50) :
    hsA u v = if hsAdjB u v = true then (1 : ℝ) else 0 := rfl

/-- The row count: each vertex has exactly 7 neighbors (finite check). -/
theorem hs_row_count (u : Fin 50) :
    (Finset.univ.filter (fun v => hsAdjB u v)).card = 7 := by
  fin_cases u <;> simp [hsAdjB] <;> decide

/-- The common-neighbor counts: 6, 0 or 1 (SRG parameters (50, 7, 0, 1)). -/
/-! ### The feasible matrix and the objective -/

/-- The feasible matrix `X = (I + A/3)/50`. -/
noncomputable def hsX : Matrix (Fin 50) (Fin 50) ℝ :=
  (1 : ℝ) / 50 • ((1 : Matrix (Fin 50) (Fin 50) ℝ) + (1 : ℝ) / 3 • hsA)

theorem hsX_posSemidef : hsX.PosSemidef := by
  rw [Matrix.PosSemidef, hsX]
  intro v
  simp only [smul_apply, Pi.add_apply, Matrix.one_apply, smul_eq_mul, mul_add, mul_one]
  -- vᵀ X v = (1/50)(‖v‖² + (1/3)⟨v, A v⟩) ≥ (1/50)(‖v‖² - ‖v‖²) = 0
  have h1 := hs_quad_bound v
  nlinarith

theorem hsX_trace : hsX.trace = 1 := by
  simp only [hsX, Matrix.trace, diag, smul_apply, Pi.add_apply, Matrix.one_apply,
    smul_eq_mul, hsA, Matrix.of_apply]
  -- 50 diagonal entries of (1/50)(1 + 0) = 1/50
  decide

theorem hsX_zero_on_complement_adj (i j : Fin 50)
    (h : ¬ hsGraph.Adj i j) (hij : i ≠ j) : hsX i j = 0 := by
  simp only [hsX, smul_apply, Pi.add_apply, Matrix.one_apply, smul_eq_mul, hsA, Matrix.of_apply]
  simp [h, hij]

theorem hsX_objective : ∑ i, ∑ j, hsX i j = 10 / 3 := by
  -- ∑∑ X = (1/50)(∑∑ I + (1/3) ∑∑ A) = (1/50)(50 + 350/3) = 1 + 7/3 = 10/3
  have hsumI : ∑ i, ∑ j : Fin 50, ((1 : Matrix (Fin 50) (Fin 50) ℝ) i j) = 50 := by
    simp [Matrix.one_apply]
    norm_num
  have hsumA : ∑ i, ∑ j : Fin 50, hsA i j = 350 := by
    have : ∑ i, ∑ j : Fin 50, hsA i j = ∑ i, (∑ j : Fin 50, hsA i j) := rfl
    rw [this]
    have := congrFun hs_row_sum
    simp only [hs_row_sum]
    norm_num
  have hexpand : ∑ i, ∑ j : Fin 50, hsX i j
      = (1 : ℝ) / 50 * (∑ i, ∑ j : Fin 50, ((1 : Matrix (Fin 50) (Fin 50) ℝ) i j)
        + (1 : ℝ) / 3 * ∑ i, ∑ j : Fin 50, hsA i j) := by
    simp only [hsX, smul_apply, Pi.add_apply, smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    ring_nf
    congr 1
    · exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
        simp only [Matrix.one_apply, smul_eq_mul]; ring))
    · exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
        simp only [hsA, Matrix.of_apply, smul_eq_mul]; split_ifs <;> ring))
  rw [hexpand, hsumI, hsumA]
  norm_num



/-! ### The feasible set is bounded above -/

/-- `feasibleValues G` is bounded above (by the vertex count). -/
theorem feasibleValues_bddAbove {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove (feasibleValues G) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  intro r hr
  obtain ⟨X, hPSD, htrace, hzero, hr'⟩ := hr
  subst hr'
  -- diagonal entries are nonnegative (PSD on e_i)
  have hdiag : ∀ i, 0 ≤ X i i := by
    intro i
    have := Matrix.PosSemidef.dotProduct_mulVec_nonneg hPSD (Pi.single i (1 : ℝ))
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using this
  -- off-diagonal: |X i j| ≤ (X i i + X j j)/2 from the 2x2 minor on e_i ± e_j
  have hoff : ∀ i j, X i j ≤ (X i i + X j j) / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have h1 : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⮝ᵥ
          (X *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) := by
        exact Matrix.PosSemidef.dotProduct_mulVec_nonneg hPSD _
      have h2 : (0 : ℝ) ≤ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⮝ᵥ
          (X *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) := by
        exact Matrix.PosSemidef.dotProduct_mulVec_nonneg hPSD _
      have e1 : (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⮝ᵥ
          (X *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)))
          = X i i + 2 * X i j + X j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, hij]
        ring
      have e2 : (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⮝ᵥ
          (X *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)))
          = X i i - 2 * X i j + X j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, hij]
        ring
      rw [e1] at h1
      rw [e2] at h2
      linarith
  -- total sum bound
  have hsplit : ∑ i, ∑ j, X i j = ∑ i, X i i + ∑ i, ∑ j, (if i = j then 0 else X i j) := by
    simp only [Finset.sum_ite_eq']
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; simp [h])
    · exact Finset.sum_congr rfl (fun i _ => by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp
        · intro b _ hb; simp [hb])
  -- ∑_{i≠j} X_ij ≤ (n-1) ∑ X_ii = n - 1
  have hoffsum : ∑ i, ∑ j, (if i = j then (0 : ℝ) else X i j) ≤ (Fintype.card V - 1 : ℕ) * ∑ i, X i i := by
    -- every entry is at most the 2x2-minor average (hoff, trivial on the diagonal):
    -- the full double sum is then at most n * ∑ X_ii, and the off-diagonal sum is
    -- the full sum minus the diagonal, i.e. at most (n-1) * ∑ X_ii.
    have hfull : ∑ i, ∑ j : V, X i j ≤ (Fintype.card V : ℝ) * ∑ i, X i i := by
      have h1 : ∑ i, ∑ j : V, X i j ≤ ∑ i, ∑ j : V, ((X i i + X j j) / 2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hoff i j))
      have hb0 : ∀ i : V, ∑ j : V, X i i = (Fintype.card V : ℝ) * X i i := by
        intro i
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hc0 : ∀ j : V, ∑ i : V, X j j = (Fintype.card V : ℝ) * X j j := by
        intro j
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have h2a : ∑ i, ∑ j : V, ((X i i + X j j) / 2)
          = (∑ i, ∑ j : V, X i i / 2) + (∑ i, ∑ j : V, X j j / 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [add_div]))
      have h2b : ∑ i, ∑ j : V, X i i / 2 = (Fintype.card V : ℝ) * ∑ i, X i i / 2 := by
        rw [Finset.sum_div]
        rw [Finset.sum_congr rfl (fun i _ => hb0 i), Finset.mul_sum]
        rfl
      have hc1 : ∑ i, ∑ j : V, X j j = (Fintype.card V : ℝ) * ∑ i, X i i := by
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl (fun j _ => hc0 j), Finset.mul_sum]
        rfl
      have h2c : ∑ i, ∑ j : V, X j j / 2 = (Fintype.card V : ℝ) * ∑ i, X i i / 2 := by
        rw [Finset.sum_div, hc1]
      calc ∑ i, ∑ j : V, X i j ≤ ∑ i, ∑ j : V, ((X i i + X j j) / 2) := h1
        _ = (∑ i, ∑ j : V, X i i / 2) + (∑ i, ∑ j : V, X j j / 2) := h2a
        _ = (Fintype.card V : ℝ) * ∑ i, X i i / 2 + (Fintype.card V : ℝ) * ∑ i, X i i / 2 := by
            rw [h2b, h2c]
        _ = (Fintype.card V : ℝ) * ∑ i, X i i := by ring
    -- the off-diagonal sum is the full sum minus the diagonal
    have hsplit : ∑ i, ∑ j : V, (if i = j then (0 : ℝ) else X i j)
        = ∑ i, ∑ j : V, X i j - ∑ i, X i i := by
      have h3 : ∀ i : V, ∑ j : V, (if i = j then (0 : ℝ) else X i j) = (∑ j : V, X i j) - X i i := by
        intro i
        have h3a : ∑ j : V, (if i = j then (0 : ℝ) else X i j)
            + ∑ j : V, (if i = j then X i j else (0 : ℝ)) = ∑ j : V, X i j := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : i = j
          · subst h; simp
          · simp [h]
        have h3b : ∑ j : V, (if i = j then X i j else (0 : ℝ)) = X i i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; simp [h]
        linarith
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_sub_distrib]
    have hcomb : ((Fintype.card V - 1 : ℕ) : ℝ) * ∑ i, X i i
        = (Fintype.card V : ℝ) * ∑ i, X i i - ∑ i, X i i := by
      rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
      · subst h0
        have hsum : ∑ i : V, X i i = 0 := by
          rw [← Fintype.card_eq_zero] at h0
          simp
        simp [Nat.zero_sub, hsum]
      · have hle : (1 : ℕ) ≤ Fintype.card V := h0
        rw [Nat.cast_sub hle]
        ring
    rw [hsplit]
    calc ∑ i, ∑ j : V, X i j - ∑ i, X i i
        ≤ (Fintype.card V : ℝ) * ∑ i, X i i - ∑ i, X i i := by linarith [hfull]
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * ∑ i, X i i := hcomb.symm
  calc ∑ i, ∑ j, X i j = ∑ i, X i i + ∑ i, ∑ j, (if i = j then 0 else X i j) := hsplit
    _ ≤ 1 + (Fintype.card V - 1 : ℕ) * ∑ i, X i i := by
        have : ∑ i, X i i = 1 := by simpa [Matrix.trace, Matrix.diag] using htrace
        rw [this]
        exact add_le_add_left hoffsum _
    _ ≤ (Fintype.card V : ℝ) := by
        have h1 : ∑ i, X i i = 1 := by simpa [Matrix.trace, Matrix.diag] using htrace
        rw [h1]
        push_cast
        nlinarith

/-! ### The main theorem -/



theorem solution' : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V < 10 ^ 6 ∧ G.CliqueFree 3 ∧ 3 < lovaszTheta Gᶜ := by
  refine ⟨Fin 50, inferInstance, hsGraph, by decide, hs_triangle_free, ?_⟩
  -- lovaszTheta hsGraphᶜ ≥ 10/3 > 3: 10/3 is feasible for the complement
  have hfeasible : (10 / 3 : ℝ) ∈ feasibleValues hsGraphᶜ := by
    refine ⟨hsX, hsX_posSemidef, hsX_trace, ?_, hsX_objective⟩
    intro i j hij
    -- (Gᶜ).Adj i j means ¬ G.Adj i j and i ≠ j
    simp only [SimpleGraph.instComplement, SimpleGraph.Adj, hsGraph] at hij
    exact hsX_zero_on_complement_adj i j hij.2 hij.1
  have : lovaszTheta hsGraphᶜ ≥ 10 / 3 := le_csSup (feasibleValues_bddAbove hsGraphᶜ) hfeasible
  omega

end OMA.S_mo_240116

theorem OMA.solution : type_of% @OMA.S_mo_240116.main :=
  OMA.S_mo_240116.solution'
