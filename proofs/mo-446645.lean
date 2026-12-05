import OMAStatements.S_mo_446645

namespace OMA.S_mo_446645
open TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset
open scoped Matrix

lemma t1 : (bottom 1) ⬝ᵥ (top 1) = 2 := by decide
lemma t2 : (matrix 1) *ᵥ (top 1) = 3 • top 1 := by decide
lemma t3 : (bottom 2) ⬝ᵥ ((matrix 2) *ᵥ ((matrix 2) *ᵥ top 2)) = 764 := by decide
lemma t4 : let M := matrix 2; let u := top 2;
    M *ᵥ (M *ᵥ (M *ᵥ u)) + 40 • u = 9 • (M *ᵥ (M *ᵥ u)) + 28 • (M *ᵥ u) := by decide

lemma factor_card (q : Mask) (t : ℕ) :
    ∑ e ∈ univ.filter (fun e => legal q e), t ^ joins e = factorAt t q := by
  rcases q with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Finset.sum_filter, Fintype.sum_prod_type, legal, joins, factorAt] <;> ring

end OMA.S_mo_446645

namespace OMA.S_mo_446645
open TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset
open scoped Matrix

lemma before_succ {m k : ℕ} (d : Pattern m k) (j : Fin k) : beforeRow d j.succ = some (d j) := by
  simp [beforeRow]
lemma before_zero {m k : ℕ} (d : Pattern m k) : beforeRow d 0 = none := by
  simp [beforeRow]
lemma after_cons_succ {m k : ℕ} (r : Row m) (d : Pattern m k) (j : Fin (k+1)) :
    afterRow (Fin.cons r d : Pattern m (k+1)) j.succ = afterRow d j := by
  unfold afterRow
  by_cases h : j.val < k
  · rw [dif_pos (by simpa using h), dif_pos h]
    congr 1
  · rw [dif_neg (by simpa using h), dif_neg h]
lemma after_cons_zero {m k : ℕ} (r : Row m) (d : Pattern m k) :
    afterRow (Fin.cons r d : Pattern m (k+1)) 0 = some r := by
  simp [afterRow]
lemma after_zero_empty {m : ℕ} (d : Pattern m 0) : afterRow d 0 = none := by
  simp [afterRow]

def R {m k : ℕ} (r : Row m) (d : Pattern m k) : ℕ :=
  ∏ j : Fin (k+1), interface (some ((Fin.cons r d : Pattern m (k+1)) j)) (afterRow d j)

lemma sum_cons {m k : ℕ} (f : Pattern m (k+1) → ℕ) :
    ∑ d, f d = ∑ r : Row m, ∑ d : Pattern m k, f (Fin.cons r d) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Row m)) _ _ (fun _ => rfl)).symm

lemma R_sum {m : ℕ} (k : ℕ) (r : Row m) :
    ∑ d : Pattern m k, R r d = ((matrix m)^k *ᵥ top m) r := by
  induction k generalizing r with
  | zero =>
    simp [R, after_zero_empty, top]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, sum_cons]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro s _
    have := ih s
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [R]
    rw [Fin.prod_univ_succ, after_cons_zero]
    simp only [Fin.cons_zero, Fin.cons_succ, after_cons_succ]
    rfl

lemma U_eq {m k : ℕ} (r : Row m) (d : Pattern m k) :
    ∏ j : Fin (k+2), interface (beforeRow (Fin.cons r d : Pattern m (k+1)) j)
      (afterRow (Fin.cons r d : Pattern m (k+1)) j) = bottom m r * R r d := by
  rw [Fin.prod_univ_succ, before_zero, after_cons_zero]
  simp only [before_succ, after_cons_succ, R]
  rfl

lemma card_eq (m N : ℕ) : Fintype.card (Tiling m N) =
    ∑ d : Pattern m N, ∏ v : Vertex m N, factorAt 1 (boardMask d v) := by
  unfold Tiling
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.card_subtype]
  have : (univ.filter (fun e : Vertex m N → Mask => ∀ v, legal (boardMask d v) (e v) = true)) =
      Fintype.piFinset (fun v => univ.filter (fun e => legal (boardMask d v) e)) := by
    ext e; simp [Fintype.mem_piFinset]
  rw [this, Finset.card_eq_sum_ones]
  trans ∑ x ∈ Fintype.piFinset (fun v => univ.filter (fun e => legal (boardMask d v) e)),
    ∏ v, (1:ℕ) ^ joins (x v)
  · simp
  simp_rw [← factor_card]
  rw [Finset.prod_univ_sum]

lemma part1 (m n : ℕ) : Fintype.card (Tiling m (n+1)) =
      (bottom m) ⬝ᵥ ((matrix m)^n *ᵥ top m) := by
  rw [card_eq, sum_cons]
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro r _
  rw [← R_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← U_eq, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  simp only [interface, boardMask]
  apply Finset.prod_congr rfl
  intro x _
  rcases sectors (beforeRow (Fin.cons r d : Pattern m (n+1)) j) (afterRow (Fin.cons r d : Pattern m (n+1)) j) x with ⟨a,b,c,e⟩
  simp [factorAt, factor]; ring

end OMA.S_mo_446645

namespace OMA.S_mo_446645
open TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset

lemma exists_f : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 0 ∧ f (Real.sqrt 2) ≠ 0 := by
  have hx : Real.sqrt 2 ∉ Submodule.span ℚ {(1:ℝ)} := by
    intro h
    rw [Submodule.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    apply irrational_sqrt_two
    exact ⟨q, by rw [← hq]; simp⟩
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨f, ?_, hf1⟩
  have : f 1 ∈ (Submodule.span ℚ {(1:ℝ)}).map f :=
    Submodule.mem_map_of_mem (Submodule.subset_span rfl)
  rw [hf2] at this
  simpa using this

noncomputable def phi (f : ℝ →ₗ[ℚ] ℚ) (e : Edge) : ℚ :=
  f (atPoint e.line e.first).1 * f (atPoint e.line e.last).2 -
  f (atPoint e.line e.first).2 * f (atPoint e.line e.last).1

lemma phi_add (f : ℝ →ₗ[ℚ] ℚ) (l : Line) (a b c : ℝ) :
    phi f ⟨l,a,b⟩ + phi f ⟨l,b,c⟩ = phi f ⟨l,a,c⟩ := by
  rcases l with ⟨d, c0⟩
  cases d <;> simp [phi, atPoint, map_sub, map_neg] <;> ring

lemma phi_rev (f : ℝ →ₗ[ℚ] ℚ) (e : Edge) : phi f e.reverse = - phi f e := by
  unfold phi Edge.reverse; ring

lemma phi_sub (f : ℝ →ₗ[ℚ] ℚ) {e : Edge} {s : Multiset Edge} (h : Subdivides e s) :
    (s.map (phi f)).sum = phi f e := by
  induction h with
  | keep e => simp
  | split l a b c _ _ ih1 ih2 => rw [Multiset.map_add, Multiset.sum_add, ih1, ih2, phi_add]

lemma hz (f : ℝ →ₗ[ℚ] ℚ) (z : ℤ) (x : ℝ) : f ((z:ℝ) * x) = (z:ℚ) * f x := by
  have : (z:ℝ) * x = (z:ℚ) • x := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this, map_smul, smul_eq_mul]

lemma rect_zero (f : ℝ →ₗ[ℚ] ℚ) (h1 : f 1 = 0) (m n : ℕ) (j : Fin 4) :
    phi f (rectEdge m n j) = 0 := by
  have hn : ∀ k : ℕ, f (k:ℝ) = 0 := by
    intro k
    have := hz f k 1
    simp only [mul_one, h1, mul_zero] at this
    simpa using this
  fin_cases j <;> simp [phi, rectEdge, rectCode, edgeAt, through, param, atPoint, hn]

lemma tile_val (f : ℝ →ₗ[ℚ] ℚ) (h1 : f 1 = 0) (t : Tile) :
    ∑ j, phi f (t.side j) = if t.kind.tilted then 2 * (f (Real.sqrt 2 / 2))^2 else 0 := by
  rcases t with ⟨⟨x, y⟩, k⟩
  cases k <;>
  simp only [Tile.side, Tile.advance, Edge.finish, edgeAt, Kind.code, Kind.scale, Kind.tilted, phi,
    Fin.sum_univ_three, through, param, atPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, if_true, if_false, Bool.false_eq_true,
    map_add, map_sub, map_neg, hz, h1, reduceCtorEq] <;>
  push_cast <;> ring

end OMA.S_mo_446645

namespace OMA.S_mo_446645
open TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset
open scoped Matrix

lemma powvec (M : Matrix (Row 2) (Row 2) ℕ) (u : Row 2 → ℕ) (n k : ℕ) :
    (M^(n+k)) *ᵥ u = M^n *ᵥ (M^k *ᵥ u) := by
  rw [pow_add, Matrix.mulVec_mulVec]

lemma part6 (n : ℕ) : Fintype.card (Tiling 2 (n+4))+40*Fintype.card (Tiling 2 (n+1)) =
      9*Fintype.card (Tiling 2 (n+3))+28*Fintype.card (Tiling 2 (n+2)) := by
  rw [show n+4 = (n+3)+1 from rfl, show n+3 = (n+2)+1 from rfl, show n+2=(n+1)+1 from rfl,
    part1, part1, part1, part1, powvec _ _ n 3, powvec _ _ n 2, powvec _ _ n 1]
  have h := congrArg (fun x => bottom 2 ⬝ᵥ (matrix 2 ^ n *ᵥ x)) t4
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul] at h
  simp only [pow_succ, pow_zero, one_mul, ← Matrix.mulVec_mulVec]
  linarith

lemma part7 : ∀ (I : Type) [Fintype I] (t : I → Tile) (m n : ℕ)
      (pieces : I → Fin 3 → Multiset Edge) (boundary : Fin 4 → Multiset Edge),
      (∀ i j, Subdivides ((t i).side j) (pieces i j)) →
      (∀ j, Subdivides (rectEdge m n j) (boundary j)) →
      (∃ inside : Multiset Edge, (∑ i, ∑ j, pieces i j) =
        (∑ j, boundary j) + inside + inside.map Edge.reverse) →
      ∀ i, (t i).kind.tilted=false := by
  intro I _ t m n pieces boundary hp hb ⟨inside, hin⟩
  obtain ⟨f, h1, h2⟩ := exists_f
  let Φ : Multiset Edge →+ ℚ := (Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom (phi f))
  have hΦ : ∀ s, Φ s = (s.map (phi f)).sum := fun s => rfl
  have key := congrArg Φ hin
  simp only [map_sum, map_add] at key
  simp only [hΦ, phi_sub f (hp _ _), phi_sub f (hb _), rect_zero f h1, Finset.sum_const_zero,
    tile_val f h1, Multiset.map_map] at key
  have hr : (Multiset.map (phi f ∘ Edge.reverse) inside) = inside.map (fun e => - phi f e) := by
    apply Multiset.map_congr rfl; intro e _; simp [phi_rev]
  rw [hr, Multiset.sum_map_neg, zero_add, add_neg_cancel] at key
  have hs : f (Real.sqrt 2 / 2) ≠ 0 := by
    have : Real.sqrt 2 / 2 = ((1/2:ℚ)) • Real.sqrt 2 := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul, smul_eq_mul]
    exact mul_ne_zero (by norm_num) h2
  intro i
  have hnn : ∀ j ∈ (univ : Finset I),
      0 ≤ (if (t j).kind.tilted then 2 * (f (Real.sqrt 2 / 2))^2 else 0) := by
    intro j _; split_ifs <;> positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 key i (mem_univ _)
  by_contra hc
  rw [if_pos (by simpa using hc)] at this
  exact hs (by nlinarith [sq_nonneg (f (Real.sqrt 2 / 2))])

end OMA.S_mo_446645

theorem OMA.solution : type_of% @OMA.S_mo_446645.main := by
  open OMA.S_mo_446645 TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset in
  open scoped Matrix in
  refine ⟨part1, ?_, ?_, ?_, ?_, part6, part7⟩
  · intro m n t d
    simp_rw [← factor_card]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.prod_pow_eq_pow_sum]
  · intro m n
    simp [partitionSum, factorAt, pow_mul]
  · intro n
    rw [part1]
    have : ∀ k, (matrix 1)^k *ᵥ top 1 = 3^k • top 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, t2, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    rw [this, dotProduct_smul, t1, smul_eq_mul, mul_comm]
  · refine ⟨?_, ?_, ?_⟩
    · rw [part1]; simp only [pow_zero, Matrix.one_mulVec]; decide
    · rw [part1]; simp only [pow_one]; decide
    · rw [part1, pow_two, ← Matrix.mulVec_mulVec]; exact t3

