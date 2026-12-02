import OMAStatements.S_mo_457497

open Finset

private def flipEquiv {n : ℕ} (c : Fin n → Bool) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun A i := if i ∈ A then !c i else c i
  invFun x := univ.filter (fun i => x i ≠ c i)
  left_inv A := by
    ext i
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    split_ifs with h
    · simp [h]
    · simp [h]
  right_inv x := by
    ext i
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    split_ifs with h
    · cases hx : x i <;> cases hc : c i <;> simp_all
    · cases hx : x i <;> cases hc : c i <;> simp_all

private lemma hammingDist_flipEquiv {n : ℕ} (c : Fin n → Bool) (A : Finset (Fin n)) :
    hammingDist (flipEquiv c A) c = A.card := by
  unfold hammingDist flipEquiv
  simp only [Equiv.coe_fn_mk, ne_eq]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma card_hammingBall (n : ℕ) (c : Fin n → Bool) (r : ℕ) :
    (univ.filter (fun x : Fin n → Bool => hammingDist x c ≤ r)).card =
      ∑ i ∈ range (r + 1), Nat.choose n i := by
  have h1 : (univ.filter (fun x : Fin n → Bool => hammingDist x c ≤ r)).card =
      (univ.filter (fun A : Finset (Fin n) => A.card ≤ r)).card := by
    refine card_bij (fun x _ => (flipEquiv c).symm x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have hfx : flipEquiv c ((flipEquiv c).symm x) = x := (flipEquiv c).apply_symm_apply x
      rw [← hammingDist_flipEquiv c ((flipEquiv c).symm x), hfx]
      exact hx
    · intro x₁ _ x₂ _ h
      exact (flipEquiv c).symm.injective h
    · intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      refine ⟨flipEquiv c A, ?_, (flipEquiv c).symm_apply_apply A⟩
      simp only [mem_filter, mem_univ, true_and, hammingDist_flipEquiv]
      exact hA
  rw [h1]
  have h2 : univ.filter (fun A : Finset (Fin n) => A.card ≤ r) =
      (range (r + 1)).biUnion (fun i => powersetCard i (univ : Finset (Fin n))) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
      subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨A.card, h, rfl⟩, fun ⟨_, hi, hA⟩ => hA ▸ hi⟩
  rw [h2, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_powersetCard, card_fin]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro A hi hj
    simp only [mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

private lemma gv_anticode (n d D : ℕ) (hd : 0 < d) (S : Finset (Fin n → Bool))
    (hS : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ D) :
    ∃ C ⊆ S,
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y ∧ hammingDist x y ≤ D) ∧
      S.card ≤ C.card * ∑ i ∈ range d, Nat.choose n i := by
  let 𝒞 := S.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
  have hne : 𝒞.Nonempty := ⟨∅, by simp [𝒞]⟩
  obtain ⟨C, hCmem, hCmax⟩ := exists_max_image 𝒞 card hne
  simp only [𝒞, mem_filter, mem_powerset] at hCmem
  rcases hCmem with ⟨hCS, hCsep⟩
  refine ⟨C, hCS, fun x hx y hy hxy => ⟨hCsep x hx y hy hxy, hS x (hCS hx) y (hCS hy)⟩, ?_⟩
  have hcov : S ⊆ C.biUnion (fun c => univ.filter (fun x => hammingDist x c ≤ d - 1)) := by
    intro x hxS
    rw [mem_biUnion]
    by_contra hnone
    push Not at hnone
    have hxC : x ∉ C := by
      intro hxC
      have := hnone x hxC
      simp [hammingDist_self] at this
    have hins : insert x C ∈ 𝒞 := by
      simp only [𝒞, mem_filter, mem_powerset, insert_subset_iff, hxS, hCS, and_self, true_and]
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | huC <;> rcases mem_insert.mp hv with rfl | hvC
      · exact (huv rfl).elim
      · have hdist := hnone v hvC
        simp only [mem_filter, mem_univ, true_and, not_le] at hdist
        omega
      · have hdist := hnone u huC
        simp only [mem_filter, mem_univ, true_and, not_le] at hdist
        rw [hammingDist_comm] at hdist
        omega
      · exact hCsep u huC v hvC huv
    have hle := hCmax (insert x C) hins
    rw [card_insert_of_notMem hxC] at hle
    omega
  calc
    S.card ≤ (C.biUnion (fun c => univ.filter (fun x => hammingDist x c ≤ d - 1))).card :=
      card_le_card hcov
    _ ≤ ∑ c ∈ C, (univ.filter (fun x : Fin n → Bool => hammingDist x c ≤ d - 1)).card :=
      card_biUnion_le
    _ = ∑ _ ∈ C, ∑ i ∈ range ((d - 1) + 1), Nat.choose n i :=
      sum_congr rfl fun c _ => card_hammingBall n c (d - 1)
    _ = C.card * ∑ i ∈ range d, Nat.choose n i := by
      rw [Nat.sub_add_cancel hd, sum_const, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  refine ⟨fun n d D hd S hS => gv_anticode n d D hd S hS, fun n d D hd => ?_⟩
  let c0 : Fin n → Bool := fun _ => false
  let S := univ.filter (fun x : Fin n → Bool => hammingDist x c0 ≤ D / 2)
  have hS : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ D := by
    intro x hx y hy
    simp only [S, mem_filter, mem_univ, true_and] at hx hy
    have htri := hammingDist_triangle x c0 y
    rw [hammingDist_comm c0 y] at htri
    omega
  obtain ⟨C, _, hCdist, hCcard⟩ := gv_anticode n d D hd S hS
  refine ⟨C, hCdist, ?_⟩
  rwa [← card_hammingBall n c0 (D / 2)]
