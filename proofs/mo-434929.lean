import OMAStatements.S_mo_434929

/-!
Proof. A matrix `M` is injective on `k`-sparse vectors iff no nonzero vector with at most `2k`
nonzero entries lies in its kernel.
* If `m < L` with `L = min(n, 2k)`, the vectors supported on the first `L` coordinates form a
  space of dimension `L > m`, so some nonzero `z` supported there has `M z = 0`; splitting `z`
  into its first `k` coordinates `x` and the negative `y` of the rest gives `k`-sparse `x ≠ y` with
  `M x = M y`. With `L = 2k` this is the lower bound `m ≥ 2k`, and with `L = n` (when `2k ≥ n`) it
  shows that no `m < n` works.
* For `2k < n` the `2k × n` Vandermonde matrix `M i j = j^i` works: if `M z = 0` with `z`
  supported on a set `S` of at most `2k` indices, the square Vandermonde system on `S` with
  distinct nodes forces `z = 0`.
-/

open OMA.S_mo_434929

lemma pf5_ncard_window {n : ℕ} (s : Set (Fin n)) (a k : ℕ)
    (h : ∀ j ∈ s, a ≤ j.val ∧ j.val < a + k) : s.ncard ≤ k := by
  have := Set.ncard_le_ncard_of_injOn (t := ((Finset.range k : Finset ℕ) : Set ℕ))
    (fun j : Fin n => j.val - a)
    (fun j hj => by
      have := h j hj
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun i hi j hj hij => by
      have h1 := h i hi
      have h2 := h j hj
      simp only at hij
      exact Fin.ext (by omega))
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

lemma pf5_notinj (n k m L : ℕ) (hL : L ≤ n) (hLk : L ≤ 2 * k) (hm : m < L)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ¬ Set.InjOn M.mulVec {x : Fin n → ℝ | (Function.support x).ncard ≤ k} := by
  intro hinj
  let e : (Fin L → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w j => if h : j.val < L then w ⟨j.val, h⟩ else 0
      map_add' := by
        intro w w'; funext j; by_cases h : j.val < L <;> simp [h]
      map_smul' := by
        intro c w; funext j; by_cases h : j.val < L <;> simp [h] }
  let φ := M.mulVecLin ∘ₗ e
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hm)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
  set z := e w with hz
  have hMz : M.mulVec z = 0 := hw
  have hz0 : z ≠ 0 := by
    intro h0
    apply hw0
    funext i
    have := congrFun h0 ⟨i.val, lt_of_lt_of_le i.isLt hL⟩
    simpa [z, e, i.isLt] using this
  have hzsupp : ∀ j : Fin n, L ≤ j.val → z j = 0 := by
    intro j hj
    simp [z, e, show ¬ j.val < L by omega]
  let x : Fin n → ℝ := fun j => if j.val < k then z j else 0
  let y : Fin n → ℝ := fun j => if j.val < k then 0 else -z j
  have hxy : x - y = z := by
    funext j; by_cases h : j.val < k <;> simp [x, y, h]
  have hx : x ∈ {x : Fin n → ℝ | (Function.support x).ncard ≤ k} := by
    apply pf5_ncard_window _ 0 k
    intro j hj
    simp only [Function.mem_support, x] at hj
    by_cases h : j.val < k
    · omega
    · simp [h] at hj
  have hy : y ∈ {x : Fin n → ℝ | (Function.support x).ncard ≤ k} := by
    apply pf5_ncard_window _ k k
    intro j hj
    simp only [Function.mem_support, y] at hj
    by_cases h : j.val < k
    · simp [h] at hj
    · by_cases h2 : L ≤ j.val
      · simp [h, hzsupp j h2] at hj
      · omega
  have heq : M.mulVec x = M.mulVec y := by
    have : M.mulVec (x - y) = 0 := by rw [hxy]; exact hMz
    rw [Matrix.mulVec_sub, sub_eq_zero] at this
    exact this
  have := hinj hx hy heq
  apply hz0
  rw [← hxy, this, sub_self]

lemma pf5_inj (n k : ℕ) :
    Set.InjOn (Matrix.of fun (i : Fin (2 * k)) (j : Fin n) => ((j.val : ℝ) ^ i.val)).mulVec
      {x : Fin n → ℝ | (Function.support x).ncard ≤ k} := by
  classical
  intro x hx y hy hxy
  set M := Matrix.of fun (i : Fin (2 * k)) (j : Fin n) => ((j.val : ℝ) ^ i.val)
  set z := x - y with hz
  have hMz : M.mulVec z = 0 := by rw [hz, Matrix.mulVec_sub, hxy, sub_self]
  set S : Finset (Fin n) := Finset.univ.filter (fun j => z j ≠ 0) with hS
  have hsupp : Function.support z ⊆ Function.support x ∪ Function.support y := by
    intro j hj
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    apply hj
    simp [z, h.1, h.2]
  have hScard : S.card ≤ 2 * k := by
    have h1 : (S : Set (Fin n)) = Function.support z := by
      ext j; simp [S]
    have h2 := Set.ncard_le_ncard hsupp
    have h3 := Set.ncard_union_le (Function.support x) (Function.support y)
    have : (S : Set (Fin n)).ncard ≤ 2 * k := by
      rw [h1]
      have hx' : (Function.support x).ncard ≤ k := hx
      have hy' : (Function.support y).ncard ≤ k := hy
      omega
    rwa [Set.ncard_coe_finset] at this
  -- Vandermonde on S
  set s := S.card
  let enum : Fin s ≃ S := S.equivFin.symm
  let V : Matrix (Fin s) (Fin s) ℝ := (Matrix.vandermonde fun a => ((enum a).1.val : ℝ)).transpose
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    have hab' : (((enum a).1.val : ℕ) : ℝ) = (((enum b).1.val : ℕ) : ℝ) := hab
    have : (enum a).1.val = (enum b).1.val := by exact_mod_cast hab'
    exact enum.injective (Subtype.ext (Fin.ext this))
  have hV : V.mulVec (fun a => z (enum a).1) = 0 := by
    funext i
    have hi : i.val < 2 * k := lt_of_lt_of_le i.isLt hScard
    have := congrFun hMz ⟨i.val, hi⟩
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    rw [← this]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      rw [hj, mul_zero])]
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv enum _ _ (fun a => rfl)
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hV
  have hz0 : z = 0 := by
    funext j
    simp only [Pi.zero_apply]
    by_contra hj
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    have := congrFun hzero (enum.symm ⟨j, hjS⟩)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact hj this
  exact sub_eq_zero.1 hz0

theorem OMA.solution : type_of% @OMA.S_mo_434929.main := by
  intro n k
  simp only
  split_ifs with h
  · refine ⟨⟨h, _, pf5_inj n k⟩, ?_⟩
    rintro m ⟨hmn, M, hM⟩
    by_contra hlt
    push_neg at hlt
    exact pf5_notinj n k m (2 * k) h.le le_rfl hlt M hM
  · ext m
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hmn ⟨M, hM⟩
    exact pf5_notinj n k m n le_rfl (by omega) hmn M hM
