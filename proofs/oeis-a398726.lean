import OMAStatements.S_oeis_a398726

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Finset Function Filter

namespace OMA.S_oeis_a398726_Proof

open OMA.S_oeis_a398726

private lemma mem_periodicPts_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ Function.periodicPts σ := by
  have hfin : ∃ i j : ℕ, i < j ∧ σ^[i] x = σ^[j] x := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun i : ℕ => σ^[i] x) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (h i j hlt)
      · rfl
      · exact absurd hij.symm (h j i hgt)
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rcases hfin with ⟨i, j, hij, heq⟩
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  have h1 : σ^[i] (σ^[j - i] x) = σ^[i] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
    exact heq.symm
  exact (σ.injective.iterate i) h1

private lemma minimalPeriod_pos_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm σ x)

private lemma minimalPeriod_iterate_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (m : ℕ) :
    Function.minimalPeriod σ (σ^[m] x) = Function.minimalPeriod σ x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      Function.minimalPeriod_apply (mem_periodicPts_perm σ (σ^[m] x)), ih]

private noncomputable def orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.range (Function.minimalPeriod σ x)).image (fun i => σ^[i] x)

private lemma iterate_mod_minimalPeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (m : ℕ) :
    σ^[m] x = σ^[m % Function.minimalPeriod σ x] x := by
  have hper : Function.IsPeriodicPt σ (Function.minimalPeriod σ x) x :=
    Function.isPeriodicPt_minimalPeriod σ x
  conv_lhs => rw [← Nat.mod_add_div m (Function.minimalPeriod σ x)]
  rw [Function.iterate_add_apply]
  have hmul : σ^[Function.minimalPeriod σ x * (m / Function.minimalPeriod σ x)] x = x :=
    hper.mul_const (m / Function.minimalPeriod σ x)
  rw [hmul]

private lemma iterate_mem_orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (m : ℕ) :
    σ^[m] x ∈ orb σ x := by
  rw [orb, Finset.mem_image]
  exact ⟨m % Function.minimalPeriod σ x,
    Finset.mem_range.mpr (Nat.mod_lt m (minimalPeriod_pos_perm σ x)),
    (iterate_mod_minimalPeriod σ x m).symm⟩

private lemma iterate_injOn_range {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Set.InjOn (fun i => σ^[i] x) (Finset.range (Function.minimalPeriod σ x) : Set ℕ) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hper : Function.IsPeriodicPt σ (j - i) x := by
      have h1 : σ^[i] (σ^[j - i] x) = σ^[i] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
        exact hij.symm
      exact (σ.injective.iterate i) h1
    have hle := hper.minimalPeriod_le (Nat.sub_pos_of_lt hlt)
    omega
  · have hper : Function.IsPeriodicPt σ (i - j) x := by
      have h1 : σ^[j] (σ^[i - j] x) = σ^[j] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]
        exact hij
      exact (σ.injective.iterate j) h1
    have hle := hper.minimalPeriod_le (Nat.sub_pos_of_lt hgt)
    omega

private lemma card_orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (orb σ x).card = Function.minimalPeriod σ x := by
  rw [orb, Finset.card_image_of_injOn (iterate_injOn_range σ x), Finset.card_range]

private lemma minimalPeriod_le_n {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Function.minimalPeriod σ x ≤ n := by
  calc Function.minimalPeriod σ x = (orb σ x).card := (card_orb σ x).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

private lemma orb_disjoint_of_not_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n)
    (hy : y ∉ orb σ x) : Disjoint (orb σ x) (orb σ y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  rw [orb, Finset.mem_image] at hzx hzy
  rcases hzx with ⟨i, _, rfl⟩
  rcases hzy with ⟨j, _, hj⟩
  have hky : 0 < Function.minimalPeriod σ y := minimalPeriod_pos_perm σ y
  have hjle : j ≤ Function.minimalPeriod σ y * j := Nat.le_mul_of_pos_left j hky
  have hper : Function.IsPeriodicPt σ (Function.minimalPeriod σ y) y :=
    Function.isPeriodicPt_minimalPeriod σ y
  have hy_eq : σ^[Function.minimalPeriod σ y * j - j + i] x = y := by
    rw [Function.iterate_add_apply, ← hj, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hjle]
    exact hper.mul_const j
  rw [← hy_eq] at hy
  exact hy (iterate_mem_orb σ x _)

private lemma mem_orb_of_apply_mem_orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (x z : Fin n)
    (hz : σ z ∈ orb σ x) : z ∈ orb σ x := by
  rw [orb, Finset.mem_image] at hz
  rcases hz with ⟨m, hm, hmeq⟩
  rw [Finset.mem_range] at hm
  set k := Function.minimalPeriod σ x
  have hk : 0 < k := minimalPeriod_pos_perm σ x
  have hper : σ^[k] x = x := Function.isPeriodicPt_minimalPeriod σ x
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : σ z = σ (σ^[k - 1] x) := by
      rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk, hper]
      exact hmeq.symm
    rw [σ.injective h1]
    exact iterate_mem_orb σ x (k - 1)
  · have h1 : σ z = σ (σ^[m - 1] x) := by
      rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
      exact hmeq.symm
    rw [σ.injective h1]
    exact iterate_mem_orb σ x (m - 1)

private noncomputable def fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => Function.minimalPeriod σ x = k)

private lemma orb_subset_fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) {k : ℕ}
    (hx : Function.minimalPeriod σ x = k) : orb σ x ⊆ fiber σ k := by
  intro z hz
  rw [orb, Finset.mem_image] at hz
  rcases hz with ⟨i, _, rfl⟩
  rw [fiber, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [minimalPeriod_iterate_perm, hx]⟩

private lemma le_card_fiber_of_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k ∈ distinctCycleSizes σ) : k ≤ (fiber σ k).card := by
  rw [distinctCycleSizes, Finset.mem_image] at hk
  rcases hk with ⟨x, _, hx⟩
  calc k = Function.minimalPeriod σ x := hx.symm
    _ = (orb σ x).card := (card_orb σ x).symm
    _ ≤ (fiber σ k).card := Finset.card_le_card (orb_subset_fiber σ x hx)

private lemma sum_card_fiber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ k ∈ distinctCycleSizes σ, (fiber σ k).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := distinctCycleSizes σ) (f := fun x => Function.minimalPeriod σ x)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  simpa [fiber] using h.symm

private lemma sum_distinctCycleSizes_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ k ∈ distinctCycleSizes σ, k ≤ n := by
  calc ∑ k ∈ distinctCycleSizes σ, k
      ≤ ∑ k ∈ distinctCycleSizes σ, (fiber σ k).card :=
        Finset.sum_le_sum (fun k hk => le_card_fiber_of_mem σ hk)
    _ = n := sum_card_fiber σ

private lemma a398726_le (n : ℕ) : a398726 n ≤ n * n.factorial := by
  calc a398726 n = ∑ σ : Equiv.Perm (Fin n), ∑ k ∈ distinctCycleSizes σ, k := rfl
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), n := Finset.sum_le_sum (fun σ _ => sum_distinctCycleSizes_le σ)
    _ = Fintype.card (Equiv.Perm (Fin n)) * n := by simp
    _ = n * n.factorial := by rw [Fintype.card_perm, Fintype.card_fin, mul_comm]

private noncomputable def T (n k : ℕ) : Finset (Equiv.Perm (Fin n) × Fin n × Fin n) :=
  Finset.univ.filter (fun p =>
    Function.minimalPeriod p.1 p.2.1 = k ∧
    Function.minimalPeriod p.1 p.2.2 = k ∧
    p.2.2 ∉ orb p.1 p.2.1)

private lemma card_T_le_factorial (n k : ℕ) (hk : 1 ≤ k) : (T n k).card ≤ n.factorial := by
  by_cases h2k : 2 * k ≤ n
  · have hcard : ∀ p ∈ T n k,
        ((Finset.univ : Finset (Fin n)) \ (orb p.1 p.2.1 ∪ orb p.1 p.2.2)).card = n - 2 * k := by
      intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hx, hy, hnot⟩
      have hdisj := orb_disjoint_of_not_mem p.1 p.2.1 p.2.2 hnot
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj, card_orb, card_orb, hx, hy, two_mul]
    let emb (p : {p // p ∈ T n k}) : Fin (n - 2 * k) ↪o Fin n :=
      ((Finset.univ : Finset (Fin n)) \ (orb p.1.1 p.1.2.1 ∪ orb p.1.1 p.1.2.2)).orderEmbOfFin
        (hcard p.1 p.2)
    let f (p : {p // p ∈ T n k}) (i : Fin n) : Fin n :=
      if h1 : i.val < k then p.1.1^[i.val] p.1.2.1
      else if h2 : i.val < 2 * k then p.1.1^[i.val - k] p.1.2.2
      else p.1.1 (emb p ⟨i.val - 2 * k, by omega⟩)
    have hf_range_R : ∀ (p : {p // p ∈ T n k}) (j : Fin (n - 2 * k)),
        p.1.1 (emb p j) ∉ orb p.1.1 p.1.2.1 ∪ orb p.1.1 p.1.2.2 := by
      intro p j hmem
      have hjmem : emb p j ∈ (Finset.univ : Finset (Fin n)) \ (orb p.1.1 p.1.2.1 ∪ orb p.1.1 p.1.2.2) :=
        Finset.orderEmbOfFin_mem _ (hcard p.1 p.2) j
      rw [Finset.mem_sdiff] at hjmem
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · exact hjmem.2 (Finset.mem_union_left _ (mem_orb_of_apply_mem_orb p.1.1 p.1.2.1 _ h1))
      · exact hjmem.2 (Finset.mem_union_right _ (mem_orb_of_apply_mem_orb p.1.1 p.1.2.2 _ h2))
    have hf_inj : ∀ p : {p // p ∈ T n k}, Function.Injective (f p) := by
      intro p i j hij
      have hp := p.2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hx, hy, hnot⟩
      have hdisj := orb_disjoint_of_not_mem p.1.1 p.1.2.1 p.1.2.2 hnot
      dsimp only [f] at hij
      by_cases hi1 : i.val < k <;> by_cases hj1 : j.val < k
      · rw [dif_pos hi1, dif_pos hj1] at hij
        have heq := iterate_injOn_range p.1.1 p.1.2.1
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hx.symm ▸ hi1)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hx.symm ▸ hj1))) hij
        exact Fin.ext heq
      · rw [dif_pos hi1, dif_neg hj1] at hij
        by_cases hj2 : j.val < 2 * k
        · rw [dif_pos hj2] at hij
          have h1 : p.1.1^[i.val] p.1.2.1 ∈ orb p.1.1 p.1.2.1 := iterate_mem_orb _ _ _
          have h2 : p.1.1^[j.val - k] p.1.2.2 ∈ orb p.1.1 p.1.2.2 := iterate_mem_orb _ _ _
          rw [← hij] at h2
          exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
        · rw [dif_neg hj2] at hij
          have h1 : p.1.1^[i.val] p.1.2.1 ∈ orb p.1.1 p.1.2.1 ∪ orb p.1.1 p.1.2.2 :=
            Finset.mem_union_left _ (iterate_mem_orb _ _ _)
          rw [hij] at h1
          exact absurd h1 (hf_range_R p _)
      · rw [dif_neg hi1, dif_pos hj1] at hij
        by_cases hi2 : i.val < 2 * k
        · rw [dif_pos hi2] at hij
          have h1 : p.1.1^[j.val] p.1.2.1 ∈ orb p.1.1 p.1.2.1 := iterate_mem_orb _ _ _
          have h2 : p.1.1^[i.val - k] p.1.2.2 ∈ orb p.1.1 p.1.2.2 := iterate_mem_orb _ _ _
          rw [hij] at h2
          exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
        · rw [dif_neg hi2] at hij
          have h1 : p.1.1^[j.val] p.1.2.1 ∈ orb p.1.1 p.1.2.1 ∪ orb p.1.1 p.1.2.2 :=
            Finset.mem_union_left _ (iterate_mem_orb _ _ _)
          rw [← hij] at h1
          exact absurd h1 (hf_range_R p _)
      · rw [dif_neg hi1, dif_neg hj1] at hij
        by_cases hi2 : i.val < 2 * k <;> by_cases hj2 : j.val < 2 * k
        · rw [dif_pos hi2, dif_pos hj2] at hij
          have heq := iterate_injOn_range p.1.1 p.1.2.2
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hij
          exact Fin.ext (by omega)
        · rw [dif_pos hi2, dif_neg hj2] at hij
          have h1 : p.1.1^[i.val - k] p.1.2.2 ∈ orb p.1.1 p.1.2.1 ∪ orb p.1.1 p.1.2.2 :=
            Finset.mem_union_right _ (iterate_mem_orb _ _ _)
          rw [hij] at h1
          exact absurd h1 (hf_range_R p _)
        · rw [dif_neg hi2, dif_pos hj2] at hij
          have h1 : p.1.1^[j.val - k] p.1.2.2 ∈ orb p.1.1 p.1.2.1 ∪ orb p.1.1 p.1.2.2 :=
            Finset.mem_union_right _ (iterate_mem_orb _ _ _)
          rw [← hij] at h1
          exact absurd h1 (hf_range_R p _)
        · rw [dif_neg hi2, dif_neg hj2] at hij
          have heq := (emb p).injective (p.1.1.injective hij)
          have hval := congrArg Fin.val heq
          dsimp at hval
          exact Fin.ext (by omega)
    let Φ (p : {p // p ∈ T n k}) : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (f p) (Finite.injective_iff_bijective.mp (hf_inj p))
    have hΦ_inj : Function.Injective Φ := by
      intro p₁ p₂ hΦ
      have hf_eq : ∀ i : Fin n, f p₁ i = f p₂ i := fun i => congrFun (congrArg DFunLike.coe hΦ) i
      have hp₁ := p₁.2
      have hp₂ := p₂.2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases hp₁ with ⟨hx₁, hy₁, _⟩
      rcases hp₂ with ⟨hx₂, hy₂, _⟩
      have hiter_x : ∀ m (hm : m < k), p₁.1.1^[m] p₁.1.2.1 = p₂.1.1^[m] p₂.1.2.1 := by
        intro m hm
        have h := hf_eq ⟨m, by omega⟩
        simp only [f, hm, ↓reduceDIte] at h
        exact h
      have hiter_y : ∀ m (hm : m < k), p₁.1.1^[m] p₁.1.2.2 = p₂.1.1^[m] p₂.1.2.2 := by
        intro m hm
        have h := hf_eq ⟨k + m, by omega⟩
        have hnot : ¬ (k + m < k) := by omega
        have hlt : k + m < 2 * k := by omega
        simp only [f, hnot, hlt, ↓reduceDIte, Nat.add_sub_cancel_left] at h
        exact h
      have hx_eq : p₁.1.2.1 = p₂.1.2.1 := by
        simpa using hiter_x 0 (by omega)
      have hy_eq : p₁.1.2.2 = p₂.1.2.2 := by
        simpa using hiter_y 0 (by omega)
      have horb_x : orb p₁.1.1 p₁.1.2.1 = orb p₂.1.1 p₂.1.2.1 := by
        simp only [orb, hx₁, hx₂]
        ext z
        simp only [Finset.mem_image, Finset.mem_range]
        constructor <;> rintro ⟨m, hm, rfl⟩
        · exact ⟨m, hm, (hiter_x m hm).symm⟩
        · exact ⟨m, hm, hiter_x m hm⟩
      have horb_y : orb p₁.1.1 p₁.1.2.2 = orb p₂.1.1 p₂.1.2.2 := by
        simp only [orb, hy₁, hy₂]
        ext z
        simp only [Finset.mem_image, Finset.mem_range]
        constructor <;> rintro ⟨m, hm, rfl⟩
        · exact ⟨m, hm, (hiter_y m hm).symm⟩
        · exact ⟨m, hm, hiter_y m hm⟩
      have hR_eq :
          (Finset.univ : Finset (Fin n)) \ (orb p₁.1.1 p₁.1.2.1 ∪ orb p₁.1.1 p₁.1.2.2) =
          (Finset.univ : Finset (Fin n)) \ (orb p₂.1.1 p₂.1.2.1 ∪ orb p₂.1.1 p₂.1.2.2) := by
        rw [horb_x, horb_y]
      have hemb_eq : emb p₁ = emb p₂ := by
        dsimp only [emb]
        congr 1
      have hσ_eq : p₁.1.1 = p₂.1.1 := Equiv.ext fun z => by
        by_cases hzx : z ∈ orb p₁.1.1 p₁.1.2.1
        · rw [orb, hx₁, Finset.mem_image] at hzx
          rcases hzx with ⟨m, hm, rfl⟩
          rw [Finset.mem_range] at hm
          have h1 : p₁.1.1 (p₁.1.1^[m] p₁.1.2.1) = p₁.1.1^[(m + 1) % k] p₁.1.2.1 := by
            rw [← Function.iterate_succ_apply' p₁.1.1, iterate_mod_minimalPeriod, hx₁]
          have h2 : p₂.1.1 (p₂.1.1^[m] p₂.1.2.1) = p₂.1.1^[(m + 1) % k] p₂.1.2.1 := by
            rw [← Function.iterate_succ_apply' p₂.1.1, iterate_mod_minimalPeriod, hx₂]
          rw [h1, hiter_x m hm, h2]
          exact hiter_x ((m + 1) % k) (Nat.mod_lt _ (by omega))
        · by_cases hzy : z ∈ orb p₁.1.1 p₁.1.2.2
          · rw [orb, hy₁, Finset.mem_image] at hzy
            rcases hzy with ⟨m, hm, rfl⟩
            rw [Finset.mem_range] at hm
            have h1 : p₁.1.1 (p₁.1.1^[m] p₁.1.2.2) = p₁.1.1^[(m + 1) % k] p₁.1.2.2 := by
              rw [← Function.iterate_succ_apply' p₁.1.1, iterate_mod_minimalPeriod, hy₁]
            have h2 : p₂.1.1 (p₂.1.1^[m] p₂.1.2.2) = p₂.1.1^[(m + 1) % k] p₂.1.2.2 := by
              rw [← Function.iterate_succ_apply' p₂.1.1, iterate_mod_minimalPeriod, hy₂]
            rw [h1, hiter_y m hm, h2]
            exact hiter_y ((m + 1) % k) (Nat.mod_lt _ (by omega))
          · have hzR : z ∈ Set.range (emb p₁) := by
              dsimp only [emb]
              rw [Finset.range_orderEmbOfFin]
              simp [hzx, hzy]
            rcases hzR with ⟨j, hj⟩
            have h := hf_eq ⟨2 * k + j.val, by omega⟩
            have hnot1 : ¬ (2 * k + j.val < k) := by omega
            have hnot2 : ¬ (2 * k + j.val < 2 * k) := by omega
            simp only [f, hnot1, hnot2, ↓reduceDIte] at h
            have hidx : (⟨2 * k + j.val - 2 * k, by omega⟩ : Fin (n - 2 * k)) = j :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at h
            have hj1 : emb p₁ j = z := hj
            have hj2 : emb p₂ j = z := by rw [← hemb_eq]; exact hj
            rw [hj1, hj2] at h
            exact h
      exact Subtype.ext (Prod.ext hσ_eq (Prod.ext hx_eq hy_eq))
    calc (T n k).card = Fintype.card {p // p ∈ T n k} := (Fintype.card_coe (T n k)).symm
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_le_of_injective Φ hΦ_inj
      _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  · have hemp : T n k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hx, hy, hnot⟩
      have hdisj := orb_disjoint_of_not_mem p.1 p.2.1 p.2.2 hnot
      have hle : (orb p.1 p.2.1 ∪ orb p.1 p.2.2).card ≤ n := by
        simpa using Finset.card_le_univ (orb p.1 p.2.1 ∪ orb p.1 p.2.2)
      rw [Finset.card_union_of_disjoint hdisj, card_orb, card_orb, hx, hy, ← two_mul] at hle
      exact h2k hle
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private lemma mul_sum_defect_le_card_T (n k : ℕ) :
    k * ∑ σ : Equiv.Perm (Fin n), ((fiber σ k).card - k) ≤ (T n k).card := by
  have hcard_T : (T n k).card =
      ∑ σ : Equiv.Perm (Fin n), ∑ x ∈ fiber σ k, ((fiber σ k) \ orb σ x).card := by
    rw [T, Finset.card_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Fin n,
        (∑ y : Fin n, if Function.minimalPeriod σ x = k ∧ Function.minimalPeriod σ y = k ∧
            y ∉ orb σ x then 1 else 0) =
        if x ∈ fiber σ k then ((fiber σ k) \ orb σ x).card else 0 := by
      intro x
      by_cases hx : Function.minimalPeriod σ x = k
      · have hxm : x ∈ fiber σ k := by simp [fiber, hx]
        rw [if_pos hxm, ← Finset.card_filter]
        congr 1
        ext y
        simp [fiber, hx]
      · have hxm : x ∉ fiber σ k := by simp [fiber, hx]
        rw [if_neg hxm]
        simp [hx]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hcard_T, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hinner : ∀ x ∈ fiber σ k, ((fiber σ k) \ orb σ x).card = (fiber σ k).card - k := by
    intro x hx
    have hper : Function.minimalPeriod σ x = k := by simpa [fiber] using hx
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (orb_subset_fiber σ x hper), card_orb, hper]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  by_cases hne : (fiber σ k).Nonempty
  · rcases hne with ⟨x, hx⟩
    have hper : Function.minimalPeriod σ x = k := by simpa [fiber] using hx
    have hkle : k ≤ (fiber σ k).card := by
      calc k = (orb σ x).card := by rw [card_orb, hper]
        _ ≤ (fiber σ k).card := Finset.card_le_card (orb_subset_fiber σ x hper)
    exact Nat.mul_le_mul_right _ hkle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma defect_eq_sum (n : ℕ) :
    n * n.factorial - a398726 n =
      ∑ k ∈ Finset.Icc 1 n, ∑ σ : Equiv.Perm (Fin n), ((fiber σ k).card - k) := by
  have h1 : n * n.factorial = ∑ _σ : Equiv.Perm (Fin n), n := by
    simp [Fintype.card_perm, mul_comm]
  rw [h1, a398726, ← Finset.sum_tsub_distrib _ (fun σ _ => sum_distinctCycleSizes_le σ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsub : distinctCycleSizes σ ⊆ Finset.Icc 1 n := by
    intro k hk
    rw [distinctCycleSizes, Finset.mem_image] at hk
    rcases hk with ⟨x, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨minimalPeriod_pos_perm σ x, minimalPeriod_le_n σ x⟩
  calc n - ∑ k ∈ distinctCycleSizes σ, k
      = (∑ k ∈ distinctCycleSizes σ, (fiber σ k).card) - ∑ k ∈ distinctCycleSizes σ, k := by
          rw [sum_card_fiber σ]
    _ = ∑ k ∈ distinctCycleSizes σ, ((fiber σ k).card - k) :=
          (Finset.sum_tsub_distrib _ (fun k hk => le_card_fiber_of_mem σ hk)).symm
    _ = ∑ k ∈ Finset.Icc 1 n, ((fiber σ k).card - k) := by
          refine Finset.sum_subset hsub ?_
          intro k _ hk
          have hemp : fiber σ k = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [fiber, Finset.mem_filter] at hx
            exact hk (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx.2⟩)
          simp [hemp]

private lemma harmonic_le_three_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 3 * Real.sqrt n := by
  set m := Nat.sqrt n
  have hm_pos : 1 ≤ m := Nat.le_sqrt.mpr (by simpa using hn)
  have hm_le_sq : m * m ≤ n := Nat.sqrt_le n
  have hn_lt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    have hsq : m ^ 2 ≤ n := by simpa [sq] using hm_le_sq
    exact_mod_cast hsq
  have hdiv_le : (n : ℝ) / (m : ℝ) ≤ 2 * Real.sqrt n := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [div_le_iff₀ hmR]
    have hsq : ((n : ℝ)) ^ 2 ≤ (2 * Real.sqrt n * (m : ℝ)) ^ 2 := by
      have h4 : n ≤ 4 * (m * m) := by nlinarith
      have h4R : (n : ℝ) ≤ 4 * ((m : ℝ) * (m : ℝ)) := by exact_mod_cast h4
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc ((n : ℝ)) ^ 2 = (n : ℝ) * (n : ℝ) := sq _
        _ ≤ (n : ℝ) * (4 * ((m : ℝ) * (m : ℝ))) := mul_le_mul_of_nonneg_left h4R hnn
        _ = 4 * (Real.sqrt n ^ 2) * (m : ℝ) ^ 2 := by rw [Real.sq_sqrt hnn]; ring
        _ = (2 * Real.sqrt n * (m : ℝ)) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => k ≤ m)]
  have hpart1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ m), (1 / (k : ℝ)) ≤ Real.sqrt n := by
    calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ m), (1 / (k : ℝ))
        ≤ ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => k ≤ m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1.1
          exact div_le_one_of_le₀ hk1 (by positivity)
      _ = (((Finset.Icc 1 n).filter (fun k => k ≤ m)).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 m).card : ℝ) := by
          gcongr
          intro k hk
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
      _ = (m : ℝ) := by simp
      _ ≤ Real.sqrt n := hm_le_sqrt
  have hpart2 :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ≤ m), (1 / (k : ℝ)) ≤ 2 * Real.sqrt n := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ≤ m), (1 / (k : ℝ))
        ≤ ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ≤ m), (1 / (m : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_filter] at hk
          have hmk : (m : ℝ) ≤ k := by exact_mod_cast le_of_not_ge hk.2
          exact one_div_le_one_div_of_le hmR hmk
      _ = (((Finset.Icc 1 n).filter (fun k => ¬ k ≤ m)).card : ℝ) * (1 / (m : ℝ)) := by simp
      _ ≤ ((Finset.Icc 1 n).card : ℝ) * (1 / (m : ℝ)) := by
          gcongr
          exact Finset.filter_subset _ _
      _ = (n : ℝ) / (m : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 2 * Real.sqrt n := hdiv_le
  linarith

private lemma lower_bound_real (n : ℕ) (hn : 1 ≤ n) :
    1 - 3 / Real.sqrt n ≤ (a398726 n : ℝ) / ((n : ℝ) * (n.factorial : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdefect :
      ((n * n.factorial - a398726 n : ℕ) : ℝ) ≤ (n.factorial : ℝ) * (3 * Real.sqrt n) := by
    rw [defect_eq_sum n]
    push_cast
    calc ∑ k ∈ Finset.Icc 1 n, (∑ σ : Equiv.Perm (Fin n), (((fiber σ k).card - k : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 n, ((n.factorial : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
          rw [le_div_iff₀ hkR, mul_comm]
          have hnat : k * ∑ σ : Equiv.Perm (Fin n), ((fiber σ k).card - k) ≤ n.factorial :=
            (mul_sum_defect_le_card_T n k).trans (card_T_le_factorial n k hk_pos)
          exact_mod_cast hnat
      _ = (n.factorial : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (n.factorial : ℝ) * (3 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (harmonic_le_three_sqrt n hn) hfac_pos.le
  have hsub : ((n * n.factorial - a398726 n : ℕ) : ℝ) =
      (n : ℝ) * (n.factorial : ℝ) - (a398726 n : ℝ) := by
    rw [Nat.cast_sub (a398726_le n)]
    push_cast
    rfl
  rw [hsub] at hdefect
  have hdiv : ((n : ℝ) * (n.factorial : ℝ) - (a398726 n : ℝ)) / ((n : ℝ) * (n.factorial : ℝ)) ≤
      3 / Real.sqrt n := by
    rw [div_le_iff₀ (mul_pos hn_pos hfac_pos)]
    calc (n : ℝ) * (n.factorial : ℝ) - (a398726 n : ℝ)
        ≤ (n.factorial : ℝ) * (3 * Real.sqrt n) := hdefect
      _ = 3 / Real.sqrt n * ((n : ℝ) * (n.factorial : ℝ)) := by
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [hsqrt_pos.ne']
          nlinarith [hsq]
  have hsplit : ((n : ℝ) * (n.factorial : ℝ) - (a398726 n : ℝ)) / ((n : ℝ) * (n.factorial : ℝ)) =
      1 - (a398726 n : ℝ) / ((n : ℝ) * (n.factorial : ℝ)) := by
    rw [sub_div, div_self (mul_pos hn_pos hfac_pos).ne']
  linarith

private lemma upper_bound_real (n : ℕ) (hn : 1 ≤ n) :
    (a398726 n : ℝ) / ((n : ℝ) * (n.factorial : ℝ)) ≤ 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) * (n.factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  rw [div_le_one hpos]
  exact_mod_cast a398726_le n

end OMA.S_oeis_a398726_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a398726.main := by
  have hlow : Filter.Tendsto (fun n : ℕ => 1 - 3 / Real.sqrt n) Filter.atTop (nhds 1) := by
    have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun n : ℕ => 3 / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, OMA.S_oeis_a398726_Proof.lower_bound_real⟩
  · exact Filter.eventually_atTop.mpr ⟨1, OMA.S_oeis_a398726_Proof.upper_bound_real⟩
