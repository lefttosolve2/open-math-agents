import OMAStatements.S_mo_198807

namespace OMA.P198807

open Set

lemma open_cyl {V : Set (ℕ → Bool)} (hV : IsOpen V) {w : ℕ → Bool} (hw : w ∈ V) :
    ∃ m, PiNat.cylinder w m ⊆ V := by
  obtain ⟨_, ⟨x, m, rfl⟩, hx, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hw hV
  refine ⟨m, fun z hz => hsub ?_⟩
  rw [PiNat.mem_cylinder_iff] at hx hz ⊢
  intro i hi
  rw [hz i hi, hx i hi]

lemma step {V : Set (ℕ → Bool)} (hV : IsOpen V) (hd : Dense V) (n : ℕ) :
    ∃ (m : ℕ) (u : ℕ → Bool), n < m ∧ ∀ z : ℕ → Bool, (∀ i, n ≤ i → i < m → z i = u i) → z ∈ V := by
  have key : ∀ F : Finset (Fin n → Bool), ∃ (m : ℕ) (u : ℕ → Bool), n < m ∧ ∀ s ∈ F, ∀ z : ℕ → Bool,
      (∀ i (h : i < n), z i = s ⟨i, h⟩) → (∀ i, n ≤ i → i < m → z i = u i) → z ∈ V := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨n + 1, fun _ => false, Nat.lt_succ_self n, by simp⟩
    | insert s F hs ih =>
      obtain ⟨m, u, hm, h⟩ := ih
      let p : ℕ → Bool := fun i => if h : i < n then s ⟨i, h⟩ else u i
      obtain ⟨w, hwc, hwV⟩ := hd.inter_open_nonempty (PiNat.cylinder p m)
        (PiNat.isOpen_cylinder _ _ _) ⟨p, PiNat.self_mem_cylinder _ _⟩
      obtain ⟨m', hm'⟩ := open_cyl hV hwV
      rw [PiNat.mem_cylinder_iff] at hwc
      refine ⟨max m m', w, lt_max_of_lt_left hm, ?_⟩
      intro s' hs' z hz1 hz2
      rcases Finset.mem_insert.mp hs' with rfl | hs'
      · apply hm'
        rw [PiNat.mem_cylinder_iff]
        intro i hi
        by_cases hin : i < n
        · rw [hz1 i hin, hwc i (by omega)]
          simp [p, hin]
        · exact hz2 i (by omega) (lt_max_of_lt_right hi)
      · apply h s' hs' z hz1
        intro i hi1 hi2
        rw [hz2 i hi1 (lt_max_of_lt_left hi2), hwc i hi2]
        simp [p, show ¬ i < n by omega]
  obtain ⟨m, u, hm, h⟩ := key Finset.univ
  exact ⟨m, u, hm, fun z hz => h (fun i : Fin n => z i) (Finset.mem_univ _) z (fun i hi => rfl) hz⟩

lemma exists_seq (V : ℕ → Set (ℕ → Bool)) (hV : ∀ k, IsOpen (V k)) (hd : ∀ k, Dense (V k)) :
    ∃ (n : ℕ → ℕ) (u : ℕ → ℕ → Bool), n 0 = 0 ∧ (∀ k, n k < n (k + 1)) ∧
      ∀ k (z : ℕ → Bool), (∀ i, n k ≤ i → i < n (k + 1) → z i = u k i) → z ∈ V k := by
  have H : ∀ k n, ∃ (m : ℕ) (u : ℕ → Bool), n < m ∧ ∀ z : ℕ → Bool, (∀ i, n ≤ i → i < m → z i = u i) → z ∈ V k :=
    fun k n => step (hV k) (hd k) n
  choose M U hM hU using H
  let n : ℕ → ℕ := fun k => Nat.rec 0 (fun j nj => M j nj) k
  exact ⟨n, fun k => U k (n k), rfl, fun k => hM k (n k), fun k => hU k (n k)⟩

lemma exists_block (n : ℕ → ℕ) (h0 : n 0 = 0) (hn : ∀ k, n k < n (k + 1)) (i : ℕ) :
    ∃ k, n k ≤ i ∧ i < n (k + 1) := by
  have hge : ∀ k, k ≤ n k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := hn k; omega
  have hex : ∃ k, i < n k := ⟨i + 1, by have := hge (i + 1); omega⟩
  have hk := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h
    rw [h, h0] at hk
    omega
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨k, ?_, by rw [hk'] at hk; exact hk⟩
  have := Nat.find_min hex (show k < Nat.find hex by omega)
  omega

lemma block_unique (n : ℕ → ℕ) (hn : ∀ k, n k < n (k + 1)) {i k k' : ℕ}
    (h1 : n k ≤ i ∧ i < n (k + 1)) (h2 : n k' ≤ i ∧ i < n (k' + 1)) : k = k' := by
  have hs : StrictMono n := strictMono_nat_of_lt_succ hn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hs.monotone (show k + 1 ≤ k' by omega)
    omega
  · have := hs.monotone (show k' + 1 ≤ k by omega)
    omega

theorem sol : ∀ G : Set (ℕ → Bool), G ∈ residual (ℕ → Bool) →
    ∃ A₀ A₁ B₀ B₁ : Set ℕ, Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = Set.univ ∧ B₀ ⊆ A₀ ∧ B₁ ⊆ A₁ ∧
      ∀ A : Set ℕ, (A ∩ A₀ = B₀ ∨ A ∩ A₁ = B₁) →
        ∀ x : ℕ → Bool, (∀ n, x n = true ↔ n ∈ A) → x ∈ G := by
  intro G hG
  obtain ⟨S, hSo, hSd, hSc, hSG⟩ := mem_residual_iff.mp hG
  have hTc : (insert (univ : Set (ℕ → Bool)) S).Countable := hSc.insert _
  obtain ⟨f, hf⟩ := hTc.exists_eq_range ⟨univ, mem_insert _ _⟩
  have hfo : ∀ j, IsOpen (f j) := by
    intro j
    have : f j ∈ insert (univ : Set (ℕ → Bool)) S := by rw [hf]; exact mem_range_self j
    rcases this with h | h
    · rw [h]; exact isOpen_univ
    · exact hSo _ h
  have hfd : ∀ j, Dense (f j) := by
    intro j
    have : f j ∈ insert (univ : Set (ℕ → Bool)) S := by rw [hf]; exact mem_range_self j
    rcases this with h | h
    · rw [h]; exact dense_univ
    · exact hSd _ h
  have hfG : ∀ y : ℕ → Bool, (∀ j, y ∈ f j) → y ∈ G := by
    intro y hy
    apply hSG
    intro t ht
    have : t ∈ range f := by rw [← hf]; exact mem_insert_of_mem _ ht
    obtain ⟨j, rfl⟩ := this
    exact hy j
  let V : ℕ → Set (ℕ → Bool) := fun k => ⋂ j ∈ Finset.range (k + 1), f j
  have hVo : ∀ k, IsOpen (V k) := fun k => isOpen_biInter_finset (fun j _ => hfo j)
  have hVd : ∀ k, Dense (V k) := fun k =>
    dense_biInter_of_isOpen (fun j _ => hfo j) (Finset.countable_toSet _) (fun j _ => hfd j)
  have hVf : ∀ k j, j ≤ k → V k ⊆ f j := by
    intro k j hjk y hy
    simp only [V, mem_iInter, Finset.mem_range] at hy
    exact hy j (by omega)
  have hVa : ∀ k j, j ≤ k → V k ⊆ V j := by
    intro k j hjk y hy
    simp only [V, mem_iInter, Finset.mem_range] at hy ⊢
    intro i hi
    exact hy i (by omega)
  obtain ⟨n, u, h0, hn, hu⟩ := exists_seq V hVo hVd
  choose b hb using exists_block n h0 hn
  let x0 : ℕ → Bool := fun i => u (b i) i
  refine ⟨{i | Even (b i)}, {i | ¬ Even (b i)}, {i | Even (b i) ∧ x0 i = true},
    {i | ¬ Even (b i) ∧ x0 i = true}, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro i h1 h2
    exact h2 h1
  · ext i
    simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
    exact (em _)
  · intro i hi; exact hi.1
  · intro i hi; exact hi.1
  · intro A hA y hy
    -- key: y is in V k whenever y agrees with x0 on the block k and x0 matches A there
    have hblock : ∀ k, (∀ i, n k ≤ i → i < n (k + 1) → (y i = true ↔ x0 i = true)) → y ∈ V k := by
      intro k hk
      apply hu k
      intro i hi1 hi2
      have hbi : b i = k := block_unique n hn (hb i) ⟨hi1, hi2⟩
      have := hk i hi1 hi2
      have e : x0 i = u k i := by simp [x0, hbi]
      rw [← e]
      cases h1 : y i <;> cases h2 : x0 i <;> simp_all
    apply hfG
    intro j
    rcases hA with hA | hA
    · apply hVf (2 * j) j (by omega)
      apply hblock
      intro i hi1 hi2
      have hbi : b i = 2 * j := block_unique n hn (hb i) ⟨hi1, hi2⟩
      have hev : Even (b i) := by rw [hbi]; exact even_two_mul j
      have hmem : i ∈ A ↔ i ∈ {i | Even (b i) ∧ x0 i = true} := by
        rw [← hA]
        simp only [mem_inter_iff, mem_setOf_eq]
        tauto
      rw [hy i, hmem]
      simp [hev]
    · apply hVf (2 * j + 1) j (by omega)
      apply hblock
      intro i hi1 hi2
      have hbi : b i = 2 * j + 1 := block_unique n hn (hb i) ⟨hi1, hi2⟩
      have hev : ¬ Even (b i) := by rw [hbi]; simp
      have hmem : i ∈ A ↔ i ∈ {i | ¬ Even (b i) ∧ x0 i = true} := by
        rw [← hA]
        simp only [mem_inter_iff, mem_setOf_eq]
        tauto
      rw [hy i, hmem]
      show (¬ Even (b i) ∧ x0 i = true) ↔ x0 i = true
      tauto

end OMA.P198807

theorem OMA.solution : type_of% @OMA.S_mo_198807.main := OMA.P198807.sol
