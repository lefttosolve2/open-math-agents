import OMAStatements.S_mo_286960

/-!
# Proof of OMA.S_mo_286960.main

Proves existence, strict upper bound `< 2 ^ (n * n)`, minimality, and the lower bound
`r ≠ 1 → n ≤ l.length` for decomposing `scalarMatrix b r` as a product of `Gate n`
(`transvection i j 1` with `i ≠ j`) over `ZMod 2`:
1. `scalarMatrix b r` is invertible since `r ≠ 0`, with inverse `scalarMatrix b r⁻¹`.
2. Over `ZMod 2`, `gateMatrix g` is involutive (`T * T = 1`), and left-multiplication by
   `gateMatrix ⟨(i, j), h⟩` adds row `j` to row `i`. Column-by-column Gaussian elimination reduces
   any invertible matrix over `ZMod 2` to `1`, so reversing the involutive gate list expresses
   `scalarMatrix b r` as `(l.map gateMatrix).prod`.
3. Choosing a minimum-length representing list via `Nat.find` gives minimality and forces all
   prefix products `(l.take k).map gateMatrix |>.prod` (`k ≤ l.length`) to be pairwise distinct,
   yielding `l.length < 2 ^ (n * n)` by pigeonhole.
4. If `r ≠ 1` and `l.length < n`, some row `i₀` never appears as `g.1.1` in `l`, so row `i₀`
   of `scalarMatrix b r` equals `Pi.single i₀ 1`, yielding `b.repr ((r - 1) * x) i₀ = 0` for all
   `x : F` and contradicting `x = (r - 1)⁻¹ * b i₀`.
-/

namespace OMA.P_mo_286960

open Matrix Finset
open OMA.S_mo_286960

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma zmod2_eq_zero_of_ne_one {a : ZMod 2} (ha : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl ha

private lemma gateMatrix_sq {n : ℕ} (g : Gate n) :
    gateMatrix g * gateMatrix g = 1 := by
  unfold gateMatrix transvection
  have hsq : Matrix.single g.1.1 g.1.2 (1 : ZMod 2) * Matrix.single g.1.1 g.1.2 (1 : ZMod 2) = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.single_apply, Matrix.single_apply]
    split_ifs with ha hb
    · exact absurd (hb.1.trans ha.2.symm) g.2
    · simp
    · simp
    · simp
  have h2 : Matrix.single g.1.1 g.1.2 (1 : ZMod 2) + Matrix.single g.1.1 g.1.2 (1 : ZMod 2) = 0 := by
    ext r c
    simp [zmod2_add_self]
  calc
    (1 + Matrix.single g.1.1 g.1.2 (1 : ZMod 2)) * (1 + Matrix.single g.1.1 g.1.2 (1 : ZMod 2))
        = 1 + (Matrix.single g.1.1 g.1.2 (1 : ZMod 2) + Matrix.single g.1.1 g.1.2 (1 : ZMod 2)) +
            Matrix.single g.1.1 g.1.2 (1 : ZMod 2) * Matrix.single g.1.1 g.1.2 (1 : ZMod 2) := by
              noncomm_ring
    _ = 1 := by rw [h2, hsq, add_zero, add_zero]

private lemma gateMatrix_isUnit {n : ℕ} (g : Gate n) : IsUnit (gateMatrix g) :=
  ⟨⟨gateMatrix g, gateMatrix g, gateMatrix_sq g, gateMatrix_sq g⟩, rfl⟩

private lemma prod_gateMatrix_isUnit {n : ℕ} (l : List (Gate n)) :
    IsUnit (l.map gateMatrix).prod := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (gateMatrix_isUnit g).mul ih

private lemma gateMatrix_mul_apply {n : ℕ} (g : Gate n) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (r c : Fin n) :
    (gateMatrix g * M) r c = M r c + if r = g.1.1 then M g.1.2 c else 0 := by
  unfold gateMatrix transvection
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply]
  have hsingle : ∀ k : Fin n, (Matrix.single g.1.1 g.1.2 (1 : ZMod 2)) r k * M k c =
      if r = g.1.1 ∧ k = g.1.2 then M k c else 0 := by
    intro k
    rw [Matrix.single_apply]
    by_cases hr1 : r = g.1.1 <;> by_cases hk1 : k = g.1.2
    · rw [if_pos ⟨hr1.symm, hk1.symm⟩, if_pos ⟨hr1, hk1⟩, one_mul]
    · rw [if_neg (fun h => hk1 h.2.symm), if_neg (fun h => hk1 h.2), zero_mul]
    · rw [if_neg (fun h => hr1 h.1.symm), if_neg (fun h => hr1 h.1), zero_mul]
    · rw [if_neg (fun h => hr1 h.1.symm), if_neg (fun h => hr1 h.1), zero_mul]
  simp_rw [hsingle]
  by_cases hr : r = g.1.1
  · rw [if_pos hr, Finset.sum_eq_single g.1.2]
    · simp [hr]
    · intro k _ hk
      simp [hk]
    · intro hg_mem
      exact absurd (Finset.mem_univ g.1.2) hg_mem
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hr]

private lemma prod_reverse_eq_of_mul_eq_one {n : ℕ} (l : List (Gate n))
    (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : (l.map gateMatrix).prod * M = 1) :
    (l.reverse.map gateMatrix).prod = M := by
  induction l generalizing M with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_mul] at h
    simpa using h.symm
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc] at h
    have hg : (gs.map gateMatrix).prod * M = gateMatrix g := by
      have := congr_arg (gateMatrix g * ·) h
      simpa [← mul_assoc, gateMatrix_sq g] using this
    have hmul : (gs.map gateMatrix).prod * (M * gateMatrix g) = 1 := by
      rw [← mul_assoc, hg, gateMatrix_sq g]
    have hrev := ih (M * gateMatrix g) hmul
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [hrev, mul_assoc, gateMatrix_sq g, mul_one]

private lemma elim_finset {n : ℕ} (j0 : Fin n) (S : Finset (Fin n)) (hjS : j0 ∉ S) :
    ∀ (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      M j0 j0 = 1 →
      (∀ j : Fin n, j.val < j0.val → M j0 j = 0) →
      ∃ l : List (Gate n),
        let M' := (l.map gateMatrix).prod * M
        (∀ j : Fin n, j.val < j0.val → ∀ r : Fin n, M' r j = M r j) ∧
        M' j0 j0 = 1 ∧
        (∀ r ∈ S, M' r j0 = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro M h1 _
    refine ⟨[], ?_, ?_, ?_⟩
    · intro j _ r; simp
    · simpa using h1
    · intro _ h; exact absurd h (Finset.notMem_empty _)
  | insert a S ha ih =>
    intro M h1 h0
    have haj : a ≠ j0 := fun h => hjS (h ▸ Finset.mem_insert_self a S)
    have hjS' : j0 ∉ S := fun h => hjS (Finset.mem_insert_of_mem h)
    rcases ih hjS' M h1 h0 with ⟨l, hl_col, hl_diag, hl_S⟩
    set M1 := (l.map gateMatrix).prod * M
    by_cases ha0 : M1 a j0 = 0
    · refine ⟨l, hl_col, hl_diag, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact ha0
      · exact hl_S r hrS
    · have ha1 : M1 a j0 = 1 := zmod2_eq_one_of_ne_zero ha0
      let g : Gate n := ⟨(a, j0), haj⟩
      refine ⟨g :: l, ?_, ?_, ?_⟩
      · intro j hj r
        simp only [List.map_cons, List.prod_cons, mul_assoc]
        change (gateMatrix g * M1) r j = M r j
        rw [gateMatrix_mul_apply]
        by_cases hr : r = a
        · rw [if_pos hr]
          have hM1j0 : M1 j0 j = 0 := by
            rw [hl_col j hj j0]
            exact h0 j hj
          dsimp [g]
          rw [hM1j0, add_zero, hr]
          exact hl_col j hj a
        · rw [if_neg (by dsimp [g]; exact hr), add_zero]
          exact hl_col j hj r
      · simp only [List.map_cons, List.prod_cons, mul_assoc]
        change (gateMatrix g * M1) j0 j0 = 1
        rw [gateMatrix_mul_apply, if_neg (by dsimp [g]; exact haj.symm), add_zero]
        exact hl_diag
      · intro r hr
        simp only [List.map_cons, List.prod_cons, mul_assoc]
        change (gateMatrix g * M1) r j0 = 0
        rw [gateMatrix_mul_apply]
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · rw [if_pos (by dsimp [g])]
          dsimp [g]
          rw [ha1, hl_diag]
          decide
        · have hra : r ≠ a := fun h => ha (h ▸ hrS)
          rw [if_neg (by dsimp [g]; exact hra), add_zero]
          exact hl_S r hrS

private lemma pivot_exists {n : ℕ} (k : ℕ) (hk : k < n)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsUnit M)
    (hcols : ∀ j : Fin n, j.val < k → ∀ r : Fin n, M r j = if r = j then 1 else 0) :
    ∃ r0 : Fin n, k ≤ r0.val ∧ M r0 ⟨k, hk⟩ = 1 := by
  by_contra hnone
  push Not at hnone
  let j0 : Fin n := ⟨k, hk⟩
  let v : Fin n → ZMod 2 := fun j =>
    if j.val < k then M j j0 else if j = j0 then 1 else 0
  have hv0 : M *ᵥ v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hterm : ∀ j : Fin n, M r j * v j =
        (if j.val < k then (if r = j then M r j0 else 0) else 0) +
        (if j = j0 then M r j0 else 0) := by
      intro j
      dsimp [v]
      by_cases hj : j.val < k
      · have hne : j ≠ j0 := fun h => by
          have := congr_arg Fin.val h
          simp [j0] at this
          omega
        simp only [hj, ↓reduceIte, hne, add_zero]
        rw [hcols j hj r]
        split_ifs with hrj
        · subst hrj; ring
        · ring
      · simp only [hj, ↓reduceIte, zero_add]
        split_ifs with hjj
        · simp [hjj]
        · ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum2 : (∑ j : Fin n, if j = j0 then M r j0 else 0) = M r j0 := by
      simp
    rw [hsum2]
    by_cases hr : r.val < k
    · have hsum1 : (∑ j : Fin n, if j.val < k then if r = j then M r j0 else 0 else 0) =
          M r j0 := by
        rw [Finset.sum_eq_single r]
        · simp [hr]
        · intro j _ hjr
          split_ifs with hj1 hj2
          · exact absurd hj2.symm hjr
          · rfl
          · rfl
        · intro hr_mem
          exact absurd (Finset.mem_univ r) hr_mem
      rw [hsum1]
      exact zmod2_add_self _
    · have hk_le : k ≤ r.val := Nat.le_of_not_lt hr
      have hMr : M r j0 = 0 := zmod2_eq_zero_of_ne_one (hnone r hk_le)
      have hsum1 : (∑ j : Fin n, if j.val < k then if r = j then M r j0 else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj1 hj2
        · subst hj2; exact absurd hj1 hr
        · rfl
        · rfl
      rw [hsum1, hMr, add_zero]
  rcases hM with ⟨u, hu⟩
  rw [← hu] at hv0
  have hv_eq : v = 0 := by
    have := congr_arg (u⁻¹.val *ᵥ ·) hv0
    simpa [Matrix.mulVec_mulVec] using this
  have h1 : v j0 = 1 := by
    have hnk : ¬ j0.val < k := by simp [j0]
    simp [v, hnk]
  have h0 : v j0 = 0 := congr_fun hv_eq j0
  rw [h1] at h0
  exact absurd h0 (by decide)

private lemma step_col {n : ℕ} (k : ℕ) (hk : k < n)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsUnit M)
    (hcols : ∀ j : Fin n, j.val < k → ∀ r : Fin n, M r j = if r = j then 1 else 0) :
    ∃ l : List (Gate n),
      let M' := (l.map gateMatrix).prod * M
      IsUnit M' ∧
      ∀ j : Fin n, j.val < k + 1 → ∀ r : Fin n, M' r j = if r = j then 1 else 0 := by
  let j0 : Fin n := ⟨k, hk⟩
  rcases pivot_exists k hk M hM hcols with ⟨r0, hr0_ge, hr0_eq⟩
  have hprep : ∃ l0 : List (Gate n),
      let M1 := (l0.map gateMatrix).prod * M
      IsUnit M1 ∧
      M1 j0 j0 = 1 ∧
      (∀ j : Fin n, j.val < k → ∀ r : Fin n, M1 r j = if r = j then 1 else 0) := by
    by_cases hjj : M j0 j0 = 1
    · refine ⟨[], ?_⟩
      simp only [List.map_nil, List.prod_nil, one_mul]
      exact ⟨hM, hjj, hcols⟩
    · have hj00 : M j0 j0 = 0 := zmod2_eq_zero_of_ne_one hjj
      have hjr0 : j0 ≠ r0 := fun h => by
        rw [← h, hj00] at hr0_eq
        exact absurd hr0_eq (by decide)
      let g0 : Gate n := ⟨(j0, r0), hjr0⟩
      refine ⟨[g0], ?_, ?_, ?_⟩
      · simpa using (gateMatrix_isUnit g0).mul hM
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [gateMatrix_mul_apply]
        dsimp [g0]
        rw [if_pos rfl, hj00, hr0_eq, zero_add]
      · intro j hj r
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          gateMatrix_mul_apply]
        by_cases hrj : r = j0
        · rw [if_pos (by dsimp [g0]; exact hrj), hrj]
          have hne_j0j : j0 ≠ j := fun h => by
            have := congr_arg Fin.val h
            simp [j0] at this
            omega
          have hne_r0j : r0 ≠ j := fun h => by
            have := congr_arg Fin.val h
            omega
          dsimp [g0]
          rw [hcols j hj j0, hcols j hj r0, if_neg hne_j0j, if_neg hne_r0j, add_zero]
        · rw [if_neg (by dsimp [g0]; exact hrj), add_zero]
          exact hcols j hj r
  rcases hprep with ⟨l0, hM1_unit, hM1_diag, hM1_cols⟩
  set M1 := (l0.map gateMatrix).prod * M
  have hM1_j0_lt : ∀ j : Fin n, j.val < j0.val → M1 j0 j = 0 := by
    intro j hj
    have hj_ne : j0 ≠ j := fun h => by
      have := congr_arg Fin.val h
      omega
    simpa [hj_ne] using hM1_cols j hj j0
  rcases elim_finset j0 (Finset.univ.erase j0) (Finset.notMem_erase j0 _) M1 hM1_diag hM1_j0_lt with
    ⟨l1, hl1_cols, hl1_diag, hl1_erase⟩
  refine ⟨l1 ++ l0, ?_, ?_⟩
  · simp only [List.map_append, List.prod_append, mul_assoc]
    exact (prod_gateMatrix_isUnit l1).mul hM1_unit
  · intro j hj r
    simp only [List.map_append, List.prod_append, mul_assoc]
    change (((l1.map gateMatrix).prod * M1) r j) = if r = j then 1 else 0
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
    · rw [hl1_cols j hjk r]
      exact hM1_cols j hjk r
    · have hj_eq : j = j0 := Fin.ext hjk
      subst hj_eq
      by_cases hrj : r = j0
      · subst hrj
        simpa using hl1_diag
      · simp only [hrj, ↓reduceIte]
        exact hl1_erase r (Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩)

private lemma reduce_all_cols {n : ℕ} :
    ∀ k : ℕ, k ≤ n →
    ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), IsUnit M →
      (∀ j : Fin n, j.val < k → ∀ r : Fin n, M r j = if r = j then 1 else 0) →
      ∃ l : List (Gate n), (l.map gateMatrix).prod * M = 1 := by
  intro k hk
  have hrev : ∀ d : ℕ, ∀ m : ℕ, m + d = n →
      ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), IsUnit M →
      (∀ j : Fin n, j.val < m → ∀ r : Fin n, M r j = if r = j then 1 else 0) →
      ∃ l : List (Gate n), (l.map gateMatrix).prod * M = 1 := by
    intro d
    induction d with
    | zero =>
      intro m hm M _ hcols
      refine ⟨[], ?_⟩
      ext r j
      simp only [List.map_nil, List.prod_nil, one_mul, Matrix.one_apply]
      have hj : j.val < m := by omega
      have := hcols j hj r
      simpa [eq_comm] using this
    | succ d ih =>
      intro m hm M hM hcols
      have hm_lt : m < n := by omega
      rcases step_col m hm_lt M hM hcols with ⟨l1, hM1_unit, hM1_cols⟩
      rcases ih (m + 1) (by omega) ((l1.map gateMatrix).prod * M) hM1_unit hM1_cols with
        ⟨l2, hl2⟩
      refine ⟨l2 ++ l1, ?_⟩
      simpa [List.map_append, List.prod_append, mul_assoc] using hl2
  exact hrev (n - k) k (Nat.add_sub_of_le hk)

private lemma exists_gate_list {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : IsUnit M) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = M := by
  rcases reduce_all_cols 0 (Nat.zero_le n) M hM (fun j hj => by simp at hj) with ⟨l, hl⟩
  exact ⟨l.reverse, prod_reverse_eq_of_mul_eq_one l M hl⟩

private lemma scalarMatrix_isUnit {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 0) :
    IsUnit (scalarMatrix b r) := by
  have hmul : LinearMap.mulLeft (ZMod 2) r ∘ₗ LinearMap.mulLeft (ZMod 2) r⁻¹ = LinearMap.id := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  have hmul' : LinearMap.mulLeft (ZMod 2) r⁻¹ ∘ₗ LinearMap.mulLeft (ZMod 2) r = LinearMap.id := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
    rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  have h1 : scalarMatrix b r * scalarMatrix b r⁻¹ = 1 := by
    unfold scalarMatrix
    change (LinearMap.toMatrix b b) (LinearMap.mulLeft (ZMod 2) r) *
        (LinearMap.toMatrix b b) (LinearMap.mulLeft (ZMod 2) r⁻¹) = 1
    rw [← LinearMap.toMatrix_mul]
    change (LinearMap.toMatrix b b)
        (LinearMap.mulLeft (ZMod 2) r ∘ₗ LinearMap.mulLeft (ZMod 2) r⁻¹) = 1
    rw [hmul, LinearMap.toMatrix_id]
  have h2 : scalarMatrix b r⁻¹ * scalarMatrix b r = 1 := by
    unfold scalarMatrix
    change (LinearMap.toMatrix b b) (LinearMap.mulLeft (ZMod 2) r⁻¹) *
        (LinearMap.toMatrix b b) (LinearMap.mulLeft (ZMod 2) r) = 1
    rw [← LinearMap.toMatrix_mul]
    change (LinearMap.toMatrix b b)
        (LinearMap.mulLeft (ZMod 2) r⁻¹ ∘ₗ LinearMap.mulLeft (ZMod 2) r) = 1
    rw [hmul', LinearMap.toMatrix_id]
  exact ⟨⟨scalarMatrix b r, scalarMatrix b r⁻¹, h1, h2⟩, rfl⟩

private lemma row_fixed_if_not_target {n : ℕ} (i₀ : Fin n) (l : List (Gate n))
    (hi : ∀ g ∈ l, g.1.1 ≠ i₀) :
    ∀ c : Fin n, (l.map gateMatrix).prod i₀ c = if i₀ = c then 1 else 0 := by
  induction l with
  | nil =>
    intro c
    simp [Matrix.one_apply]
  | cons g gs ih =>
    intro c
    have hg : g.1.1 ≠ i₀ := hi g List.mem_cons_self
    have hgs : ∀ g' ∈ gs, g'.1.1 ≠ i₀ := fun g' hg' => hi g' (List.mem_cons_of_mem g hg')
    simp only [List.map_cons, List.prod_cons, gateMatrix_mul_apply]
    have hne : i₀ ≠ g.1.1 := hg.symm
    rw [if_neg hne, add_zero]
    exact ih hgs c

theorem main : ∀ (n : ℕ) (F : Type*) [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F), r ≠ 0 →
    ∃ l : List (Gate n), (l.map gateMatrix).prod = scalarMatrix b r ∧
      l.length < 2 ^ (n * n) ∧
      (∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r → l.length ≤ m.length) ∧
      (r ≠ 1 → n ≤ l.length) := by
  classical
  intro n F _ _ b r hr
  have hex : ∃ k : ℕ, ∃ l : List (Gate n),
      (l.map gateMatrix).prod = scalarMatrix b r ∧ l.length = k := by
    rcases exists_gate_list (scalarMatrix b r) (scalarMatrix_isUnit b r hr) with ⟨l, hl⟩
    exact ⟨l.length, l, hl, rfl⟩
  rcases Nat.find_spec hex with ⟨l, hl_prod, hl_len⟩
  have hl_min : ∀ m : List (Gate n), (m.map gateMatrix).prod = scalarMatrix b r →
      l.length ≤ m.length := by
    intro m hm
    rw [hl_len]
    exact Nat.find_min' hex ⟨m, hm, rfl⟩
  have hlt : l.length < 2 ^ (n * n) := by
    by_contra hge
    have hle : 2 ^ (n * n) ≤ l.length := Nat.le_of_not_lt hge
    let pref : Fin (l.length + 1) → Matrix (Fin n) (Fin n) (ZMod 2) :=
      fun k => ((l.take k.val).map gateMatrix).prod
    have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) <
        Fintype.card (Fin (l.length + 1)) := by
      have hmcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
        change Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
        simp [ZMod.card, pow_mul]
      rw [hmcard, Fintype.card_fin]
      exact Nat.lt_succ_of_le hle
    rcases Fintype.exists_ne_map_eq_of_card_lt pref hcard with ⟨k₁, k₂, hne, heq⟩
    have hlt_cases : k₁.val < k₂.val ∨ k₂.val < k₁.val :=
      lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have exist_lt : ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧
        ((l.take i).map gateMatrix).prod = ((l.take j).map gateMatrix).prod := by
      rcases hlt_cases with h12 | h21
      · exact ⟨k₁.val, k₂.val, h12, Nat.lt_succ_iff.mp k₂.isLt, heq⟩
      · exact ⟨k₂.val, k₁.val, h21, Nat.lt_succ_iff.mp k₁.isLt, heq.symm⟩
    rcases exist_lt with ⟨i, j, hij, hjle, hprod_ij⟩
    let l' := l.take i ++ l.drop j
    have hl'_prod : (l'.map gateMatrix).prod = scalarMatrix b r := by
      have hsplit : l.take j ++ l.drop j = l := List.take_append_drop j l
      have h1 : ((l.take j ++ l.drop j).map gateMatrix).prod = scalarMatrix b r := by
        rw [hsplit, hl_prod]
      simp only [List.map_append, List.prod_append] at h1
      rw [← hprod_ij] at h1
      simpa [l', List.map_append, List.prod_append] using h1
    have hl'_len : l'.length < l.length := by
      simp only [l', List.length_append, List.length_take, List.length_drop]
      omega
    exact absurd (hl_min l' hl'_prod) (Nat.not_le_of_lt hl'_len)
  have hlb : r ≠ 1 → n ≤ l.length := by
    intro hr1
    by_contra hlt_n
    have hl_lt : l.length < n := Nat.lt_of_not_le hlt_n
    let targets : Finset (Fin n) := (l.map fun g : Gate n => g.1.1).toFinset
    have hcard : targets.card < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      calc
        targets.card ≤ (l.map fun g : Gate n => g.1.1).length := List.toFinset_card_le _
        _ = l.length := List.length_map _
        _ < n := hl_lt
    have hne_univ : targets ≠ Finset.univ := fun h => by
      rw [h, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    have hex_row : ∃ i₀ : Fin n, i₀ ∉ targets := by
      by_contra hnone
      push Not at hnone
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hnone)
    rcases hex_row with ⟨i₀, hi₀⟩
    have hi₀_list : ∀ g ∈ l, g.1.1 ≠ i₀ := by
      intro g hg heq
      apply hi₀
      rw [← heq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have hrow : ∀ c : Fin n, scalarMatrix b r i₀ c = if i₀ = c then 1 else 0 := by
      intro c
      rw [← hl_prod]
      exact row_fixed_if_not_target i₀ l hi₀_list c
    have hrepr_eq : ∀ x : F, b.repr (r * x) i₀ = b.repr x i₀ := by
      intro x
      have hmv := congr_fun (LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulLeft (ZMod 2) r) x) i₀
      change (scalarMatrix b r *ᵥ ⇑(b.repr x)) i₀ = b.repr (r * x) i₀ at hmv
      rw [← hmv]
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ j : Fin n, scalarMatrix b r i₀ j * b.repr x j
            = ∑ j : Fin n, (if i₀ = j then (1 : ZMod 2) else 0) * b.repr x j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hrow j]
        _ = b.repr x i₀ := by simp
    have hr1_nz : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    let x : F := (r - 1)⁻¹ * b i₀
    have hrx : r * x - x = b i₀ := by
      calc
        r * x - x = (r - 1) * ((r - 1)⁻¹ * b i₀) := by ring
        _ = ((r - 1) * (r - 1)⁻¹) * b i₀ := by ring
        _ = b i₀ := by rw [mul_inv_cancel₀ hr1_nz, one_mul]
    have hdiff0 : b.repr (r * x - x) i₀ = 0 := by
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, hrepr_eq x, sub_self]
    rw [hrx, b.repr_self] at hdiff0
    simp at hdiff0
  exact ⟨l, hl_prod, hlt, hl_min, hlb⟩

end OMA.P_mo_286960

theorem OMA.solution : type_of% @OMA.S_mo_286960.main :=
  OMA.P_mo_286960.main
