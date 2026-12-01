import OMAStatements.S_mo_477021

private lemma exists_simultaneous_approx (n : ℕ) (x : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ ∀ k : Fin n, ∃ z : ℤ, |(m : ℝ) * x k - (z : ℝ)| < ε := by
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  set M : ℕ := r + 1
  have hM_pos : 0 < M := Nat.succ_pos r
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_inv : (1 : ℝ) / (M : ℝ) < ε := by
    simpa [M] using hr
  let f : Fin (M ^ n + 1) → (Fin n → Fin M) := fun j k =>
    ⟨⌊(M : ℝ) * Int.fract ((((j : ℕ) * (N + 1) : ℕ) : ℝ) * x k)⌋₊,
      (Nat.floor_lt (mul_nonneg hM_real.le (Int.fract_nonneg _))).mpr (by
        have hlt : Int.fract ((((j : ℕ) * (N + 1) : ℕ) : ℝ) * x k) < 1 := Int.fract_lt_one _
        nlinarith)⟩
  have hcard : Fintype.card (Fin n → Fin M) < Fintype.card (Fin (M ^ n + 1)) := by
    simp [Fintype.card_pi]
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval_ne : (a : ℕ) ≠ (b : ℕ) := Fin.val_ne_of_ne hab
  suffices h : ∀ i j : Fin (M ^ n + 1), (i : ℕ) < (j : ℕ) → f i = f j →
      ∃ m : ℕ, N < m ∧ ∀ k : Fin n, ∃ z : ℤ, |(m : ℝ) * x k - (z : ℝ)| < ε by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact h a b hlt hfab
    · exact h b a hgt hfab.symm
  intro i j hij hfij
  refine ⟨((j : ℕ) - (i : ℕ)) * (N + 1), ?_, ?_⟩
  · have h1 : 1 ≤ (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hij
    nlinarith
  · intro k
    set u : ℝ := (((i : ℕ) * (N + 1) : ℕ) : ℝ) * x k
    set v : ℝ := (((j : ℕ) * (N + 1) : ℕ) : ℝ) * x k
    have hdiff : ((((j : ℕ) - (i : ℕ)) * (N + 1) : ℕ) : ℝ) * x k = v - u := by
      have hsub : (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) :=
        Nat.cast_sub hij.le
      simp only [u, v, Nat.cast_mul, hsub]
      ring
    refine ⟨⌊v⌋ - ⌊u⌋, ?_⟩
    have heq : ((((j : ℕ) - (i : ℕ)) * (N + 1) : ℕ) : ℝ) * x k - ((⌊v⌋ - ⌊u⌋ : ℤ) : ℝ) =
        Int.fract v - Int.fract u := by
      rw [hdiff, Int.cast_sub]
      simp only [Int.fract]
      ring
    rw [heq]
    have hfk : ⌊(M : ℝ) * Int.fract u⌋₊ = ⌊(M : ℝ) * Int.fract v⌋₊ :=
      congrArg (fun g => (g k).1) hfij
    set q : ℕ := ⌊(M : ℝ) * Int.fract u⌋₊
    have hu_nonneg : 0 ≤ (M : ℝ) * Int.fract u := mul_nonneg hM_real.le (Int.fract_nonneg u)
    have hv_nonneg : 0 ≤ (M : ℝ) * Int.fract v := mul_nonneg hM_real.le (Int.fract_nonneg v)
    have hu_lo : (q : ℝ) ≤ (M : ℝ) * Int.fract u := Nat.floor_le hu_nonneg
    have hu_hi : (M : ℝ) * Int.fract u < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hv_lo : (q : ℝ) ≤ (M : ℝ) * Int.fract v := by
      rw [show q = ⌊(M : ℝ) * Int.fract v⌋₊ from hfk]
      exact Nat.floor_le hv_nonneg
    have hv_hi : (M : ℝ) * Int.fract v < (q : ℝ) + 1 := by
      rw [show q = ⌊(M : ℝ) * Int.fract v⌋₊ from hfk]
      exact Nat.lt_floor_add_one _
    have habs_mul : |(M : ℝ) * (Int.fract v - Int.fract u)| < 1 := by
      rw [mul_sub, abs_lt]
      constructor <;> linarith
    have habs_div : |Int.fract v - Int.fract u| < 1 / (M : ℝ) := by
      rw [lt_div_iff₀ hM_real]
      rwa [abs_mul, abs_of_pos hM_real, mul_comm] at habs_mul
    exact lt_trans habs_div hM_inv

private lemma dist_int_ge_of_Ioo {x δ : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hδ0 : δ ≤ x) (hδ1 : δ ≤ 1 - x) (q : ℤ) :
    δ ≤ |x - (q : ℝ)| := by
  by_cases hq : q ≤ 0
  · have hq' : (q : ℝ) ≤ 0 := Int.cast_nonpos.mpr hq
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hq1 : (1 : ℤ) ≤ q := by omega
    have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  intro n x hx
  classical
  let g : Fin n → ℝ := fun k => if 0 < x k ∧ x k < 1 then min (x k) (1 - x k) else 1
  let S : Finset ℝ := insert 1 (Finset.univ.image g)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  set δ : ℝ := S.min' hS
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · norm_num
    · rcases Finset.mem_image.mp hy' with ⟨k, -, rfl⟩
      dsimp [g]
      split_ifs with h
      · exact lt_min h.1 (by linarith)
      · norm_num
  have hδ_le_one : δ ≤ 1 := Finset.min'_le S 1 (Finset.mem_insert_self 1 _)
  have hδ_le_g : ∀ k : Fin n, δ ≤ g k := fun k =>
    Finset.min'_le S (g k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ k)))
  refine ⟨δ / 2, by linarith, Set.infinite_of_forall_exists_gt fun N => ?_⟩
  obtain ⟨m, hmN, hm⟩ := exists_simultaneous_approx n x (δ / 2) (by linarith) N
  refine ⟨m + 1, ⟨Nat.succ_pos m, ?_⟩, by omega⟩
  intro k l hl
  rw [Finset.mem_Icc] at hl
  have hL_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hxk := hx k
  rw [Set.mem_Icc] at hxk
  by_cases h0 : x k = 0
  · rw [h0, zero_sub, abs_neg, abs_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) hL_pos)]
    apply div_le_div_of_nonneg_right _ hL_pos.le
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.1
    linarith
  · by_cases h1 : x k = 1
    · rw [h1]
      have hl_le : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show l ≤ m by omega)
      have hdiff_pos : 0 < 1 - (l : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [sub_pos, div_lt_one hL_pos]
        push_cast
        linarith
      rw [abs_of_pos hdiff_pos, div_le_iff₀ hL_pos]
      have hmul : (1 - (l : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) - (l : ℝ) := by
        field_simp [hL_pos.ne']
      rw [hmul]
      push_cast
      linarith
    · have h0' : 0 < x k := lt_of_le_of_ne hxk.1 (Ne.symm h0)
      have h1' : x k < 1 := lt_of_le_of_ne hxk.2 h1
      have hδk : δ ≤ min (x k) (1 - x k) := by
        have := hδ_le_g k
        simpa [g, h0', h1'] using this
      obtain ⟨z, hz⟩ := hm k
      have hdist : δ ≤ |x k - (((l : ℤ) - z : ℤ) : ℝ)| :=
        dist_int_ge_of_Ioo h0' h1' (le_trans hδk (min_le_left _ _))
          (le_trans hδk (min_le_right _ _)) ((l : ℤ) - z)
      have hsum : ((m + 1 : ℕ) : ℝ) * x k - (l : ℝ) =
          (x k - (((l : ℤ) - z : ℤ) : ℝ)) + ((m : ℝ) * x k - (z : ℝ)) := by
        push_cast
        ring
      have htri : δ / 2 ≤ |((m + 1 : ℕ) : ℝ) * x k - (l : ℝ)| := by
        have h1tri : |x k - (((l : ℤ) - z : ℤ) : ℝ)| ≤
            |((m + 1 : ℕ) : ℝ) * x k - (l : ℝ)| + |(m : ℝ) * x k - (z : ℝ)| := by
          have : x k - (((l : ℤ) - z : ℤ) : ℝ) =
              (((m + 1 : ℕ) : ℝ) * x k - (l : ℝ)) - ((m : ℝ) * x k - (z : ℝ)) := by
            linarith [hsum]
          rw [this]
          exact abs_sub _ _
        linarith
      rw [div_le_iff₀ hL_pos]
      have habs_eq : |x k - (l : ℝ) / ((m + 1 : ℕ) : ℝ)| * ((m + 1 : ℕ) : ℝ) =
          |((m + 1 : ℕ) : ℝ) * x k - (l : ℝ)| := by
        calc |x k - (l : ℝ) / ((m + 1 : ℕ) : ℝ)| * ((m + 1 : ℕ) : ℝ)
            = |x k - (l : ℝ) / ((m + 1 : ℕ) : ℝ)| * |((m + 1 : ℕ) : ℝ)| := by
                rw [abs_of_pos hL_pos]
          _ = |(x k - (l : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ)| := (abs_mul _ _).symm
          _ = |((m + 1 : ℕ) : ℝ) * x k - (l : ℝ)| := by
                congr 1
                field_simp [hL_pos.ne']
      rw [habs_eq]
      exact htri
