import OMAStatements.S_mo_389412

-- Credit: @faddat

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389412.main) := by
  intro h
  -- the generator: y ↦ (-y1, -y2, -y0)
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 0, 0, -1; -1, 0, 0]
  have hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  have hstep : ∀ a b c : ℝ, M *ᵥ ![a, b, c] = ![-b, -c, -a] := by
    intro a b c
    ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let g : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨M, hM⟩
  let x : Fin 3 → ℝ := ![1, 1, -1]
  have hpow : ∀ n : ℕ, ((g ^ n : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      = M ^ n := by
    intro n; simp [g]
  have hM6 : M ^ 6 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  have hg6 : g ^ 6 = 1 := by
    apply Subtype.ext
    rw [hpow]; simpa using hM6
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.2 ⟨6, by norm_num, hg6⟩
  let G : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ) := Subgroup.zpowers g
  have hGfin : Finite G := by
    have := hfin.finite_zpowers
    exact this.to_subtype
  let S : Set (Fin 3 → ℝ) :=
    {![1, 1, -1], ![-1, 1, -1], ![-1, 1, 1], ![-1, -1, 1], ![1, -1, 1], ![1, -1, -1]}
  have hSstep : ∀ s ∈ S, M *ᵥ s ∈ S := by
    intro s hs
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hstep] <;> simp [S]
  have hSpow : ∀ n : ℕ, (M ^ n) *ᵥ x ∈ S := by
    intro n
    induction n with
    | zero => simp [S, x]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hSstep _ ih
  have horb : OMA.S_mo_389412.orb 3 G x ⊆ S := by
    rintro y ⟨T, hT, rfl⟩
    have hT' : T ∈ Submonoid.powers g := hfin.mem_powers_iff_mem_zpowers.2 hT
    obtain ⟨n, rfl⟩ := hT'
    rw [hpow]
    exact hSpow n
  let v : Fin 3 → ℝ := ![-1, -1, 1]
  let w : Fin 3 → ℝ := ![-1, 1, -1]
  let a : Fin 3 → ℝ := ![-1, 1, 1]
  have hmem : ∀ n : ℕ, (M ^ n) *ᵥ x ∈ OMA.S_mo_389412.orb 3 G x := by
    intro n
    exact ⟨g ^ n, Subgroup.npow_mem_zpowers g n, by rw [hpow]⟩
  have hw : w ∈ OMA.S_mo_389412.orb 3 G x := by
    have := hmem 1
    simpa [x, w, hstep] using this
  have ha : a ∈ OMA.S_mo_389412.orb 3 G x := by
    have := hmem 2
    simpa [x, a, hstep, pow_succ, ← Matrix.mulVec_mulVec] using this
  have hv : v ∈ OMA.S_mo_389412.orb 3 G x := by
    have := hmem 3
    simpa [x, v, hstep, pow_succ, ← Matrix.mulVec_mulVec] using this
  have hvw : v ≠ w := by
    intro e
    have := congrFun e 1
    simp [v, w] at this
    norm_num at this
  have key := h 3 G hGfin x v w hv hw hvw
  -- the edge
  have hedge : IsExposed ℝ (convexHull ℝ (OMA.S_mo_389412.orb 3 G x)) (segment ℝ v w) := by
    intro _
    let Q : Set (Fin 3 → ℝ) :=
      {y | -1 ≤ y 0 ∧ -1 ≤ y 0 + y 1 + y 2 ∧ -1 ≤ y 1 ∧ y 1 ≤ 1}
    have hQconv : Convex ℝ Q := by
      intro p hp q hq s t hs ht hst
      obtain ⟨p1, p2, p3, p4⟩ := hp
      obtain ⟨q1, q2, q3, q4⟩ := hq
      have ht' : t = 1 - s := by linarith
      subst ht'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
        nlinarith
    have hSQ : S ⊆ Q := by
      intro s hs
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Q]
    have hPQ : convexHull ℝ (OMA.S_mo_389412.orb 3 G x) ⊆ Q :=
      convexHull_min (horb.trans hSQ) hQconv
    let l : StrongDual ℝ (Fin 3 → ℝ) :=
      (-2 : ℝ) • ContinuousLinearMap.proj 0 - ContinuousLinearMap.proj 1
        - ContinuousLinearMap.proj 2
    have hl : ∀ y : Fin 3 → ℝ, l y = -2 * y 0 - y 1 - y 2 := by
      intro y; simp [l]
    have hle : ∀ y ∈ convexHull ℝ (OMA.S_mo_389412.orb 3 G x), l y ≤ 2 := by
      intro y hy
      obtain ⟨y1, y2, y3, y4⟩ := hPQ hy
      rw [hl]; linarith
    refine ⟨l, ?_⟩
    ext y
    constructor
    · intro hy
      have hyP : y ∈ convexHull ℝ (OMA.S_mo_389412.orb 3 G x) :=
        segment_subset_convexHull hv hw hy
      refine ⟨hyP, ?_⟩
      intro z hz
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
      have : l (s • v + t • w) = 2 := by
        rw [hl]
        simp [v, w]
        linarith
      rw [this]
      exact hle z hz
    · rintro ⟨hyP, hmax⟩
      have h2 : l v ≤ l y := hmax v (subset_convexHull ℝ _ hv)
      have hlv : l v = 2 := by rw [hl]; simp [v]
      rw [hlv, hl] at h2
      obtain ⟨y1, y2, y3, y4⟩ := hPQ hyP
      have e0 : y 0 = -1 := by linarith
      have e12 : y 2 = - y 1 := by linarith
      refine ⟨(1 - y 1) / 2, (1 + y 1) / 2, by linarith, by linarith, by ring, ?_⟩
      ext i
      fin_cases i
      · simp [v, w, e0]; ring
      · simp [v, w]; ring
      · simp [v, w, e12]; ring
  have hset := key.1 hedge
  have hain : a ∈ {u | u ∈ OMA.S_mo_389412.orb 3 G x ∧
      ∀ y ∈ OMA.S_mo_389412.orb 3 G x, (v + w) ⬝ᵥ y ≤ (v + w) ⬝ᵥ u} := by
    refine ⟨ha, ?_⟩
    intro y hy
    have hyS := horb hy
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hyS
    rcases hyS with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [v, w, a, dotProduct, Fin.sum_univ_three] <;> norm_num
  rw [hset] at hain
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hain
  rcases hain with e | e
  · have := congrFun e 1
    simp [a, v] at this
    norm_num at this
  · have := congrFun e 2
    simp [a, w] at this
    norm_num at this
