import OMAStatements.S_mo_129604

/-!
# Proof of mo-129604: A non-submetrizable Hausdorff continuous bijective image of the Michael line

Given a Bernstein set `B ⊆ ℝ`, we pick two distinct points `a ∈ [-2, -1] \ B` and
`b ∈ [-4, -3] \ B` (which exist because closed intervals of positive length are uncountable
and closed in `ℝ`). We equip `ℝ` with a strictly coarser topology `nonUrysohnTopology a b`
in which:
- every point outside `{a, b}` keeps its usual Euclidean neighborhoods (disjoint from `{a, b}`),
- basic neighborhoods of `a` are `{a} ∪ ⋃_{n ≥ N} (3n, 3n + 1)`, and
- basic neighborhoods of `b` are `{b} ∪ ⋃_{n ≥ N} (3n + 1, 3n + 2)`.

This topology is coarser than `michaelTopology B` (so the identity map is a continuous
bijection), is Hausdorff (`T2Space`, explicitly verified in `t2_nonUrysohnTopology`), and is
not Urysohn (the closures of any two open neighborhoods of `a` and `b` meet at `3N + 1` for
sufficiently large `N`). Since every metrizable space is Urysohn (`T25Space`), no coarser
topology can be metrizable.
-/

namespace OMA.P_mo_129604

open Set TopologicalSpace OMA.S_mo_129604

private def NonUrysohn : Type := ℝ

private def ofReal : ℝ → NonUrysohn := id
private def toReal : NonUrysohn → ℝ := id

private lemma bijective_ofReal : Function.Bijective ofReal := Function.bijective_id

private lemma disjoint_image_ofReal {A B : Set ℝ} (h : Disjoint A B) :
    Disjoint (ofReal '' A) (ofReal '' B) := by
  rw [disjoint_left]
  rintro _ ⟨z, hzA, rfl⟩ ⟨w, hwB, hzw⟩
  have hEq : z = w := hzw.symm
  subst hEq
  exact Set.disjoint_left.mp h hzA hwB

private lemma isOpen_union_top {α : Type*} (τ : TopologicalSpace α) {s t : Set α}
    (hs : τ.IsOpen s) (ht : τ.IsOpen t) : τ.IsOpen (s ∪ t) := by
  have heq : s ∪ t = ⋃₀ ({s, t} : Set (Set α)) := by ext x; simp
  rw [heq]
  exact τ.isOpen_sUnion {s, t} (by rintro u (rfl | rfl); exact hs; exact ht)

private def V (a : ℝ) (N : ℕ) : Set ℝ :=
  {a} ∪ ⋃ (n : ℕ) (_ : N ≤ n), Ioo (3 * (n : ℝ)) (3 * (n : ℝ) + 1)

private def W (b : ℝ) (N : ℕ) : Set ℝ :=
  {b} ∪ ⋃ (n : ℕ) (_ : N ≤ n), Ioo (3 * (n : ℝ) + 1) (3 * (n : ℝ) + 2)

private lemma mem_V_self (a : ℝ) (N : ℕ) : a ∈ V a N := Or.inl rfl

private lemma mem_W_self (b : ℝ) (N : ℕ) : b ∈ W b N := Or.inl rfl

private lemma V_anti (a : ℝ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : V a N₂ ⊆ V a N₁ := by
  intro x hx
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · right
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨n, hn, hxn⟩
    exact ⟨n, h.trans hn, hxn⟩

private lemma W_anti (b : ℝ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : W b N₂ ⊆ W b N₁ := by
  intro x hx
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · right
    simp only [mem_iUnion] at hx ⊢
    rcases hx with ⟨n, hn, hxn⟩
    exact ⟨n, h.trans hn, hxn⟩

private lemma isOpen_V_sdiff (a b : ℝ) (ha : a < 0) (hb : b < 0) (N : ℕ) :
    IsOpen (V a N \ ({a, b} : Set ℝ)) := by
  have heq : V a N \ ({a, b} : Set ℝ) =
      ⋃ (n : ℕ) (_ : N ≤ n), Ioo (3 * (n : ℝ)) (3 * (n : ℝ) + 1) := by
    ext x
    simp only [V, mem_sdiff, mem_union, mem_singleton_iff, mem_insert_iff, mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨rfl | ⟨n, hn, h1, h2⟩, hne⟩
      · exact False.elim (hne (Or.inl rfl))
      · exact ⟨n, hn, h1, h2⟩
    · rintro ⟨n, hn, h1, h2⟩
      refine ⟨Or.inr ⟨n, hn, h1, h2⟩, ?_⟩
      rintro (rfl | rfl) <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [heq]
  exact isOpen_biUnion fun _ _ => isOpen_Ioo

private lemma isOpen_W_sdiff (a b : ℝ) (ha : a < 0) (hb : b < 0) (N : ℕ) :
    IsOpen (W b N \ ({a, b} : Set ℝ)) := by
  have heq : W b N \ ({a, b} : Set ℝ) =
      ⋃ (n : ℕ) (_ : N ≤ n), Ioo (3 * (n : ℝ) + 1) (3 * (n : ℝ) + 2) := by
    ext x
    simp only [W, mem_sdiff, mem_union, mem_singleton_iff, mem_insert_iff, mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨rfl | ⟨n, hn, h1, h2⟩, hne⟩
      · exact False.elim (hne (Or.inr rfl))
      · exact ⟨n, hn, h1, h2⟩
    · rintro ⟨n, hn, h1, h2⟩
      refine ⟨Or.inr ⟨n, hn, h1, h2⟩, ?_⟩
      rintro (rfl | rfl) <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [heq]
  exact isOpen_biUnion fun _ _ => isOpen_Ioo

private abbrev nonUrysohnTopology (a b : ℝ) : TopologicalSpace NonUrysohn where
  IsOpen s :=
    IsOpen ((toReal '' s) \ ({a, b} : Set ℝ)) ∧
    (a ∈ toReal '' s → ∃ N : ℕ, V a N ⊆ toReal '' s) ∧
    (b ∈ toReal '' s → ∃ N : ℕ, W b N ⊆ toReal '' s)
  isOpen_univ := by
    have himg : toReal '' (univ : Set NonUrysohn) = univ :=
      image_univ_of_surjective Function.surjective_id
    rw [himg]
    refine ⟨?_, fun _ => ⟨0, subset_univ _⟩, fun _ => ⟨0, subset_univ _⟩⟩
    exact isOpen_univ.sdiff (isClosed_singleton.union isClosed_singleton)
  isOpen_inter s t hs ht := by
    have himg : toReal '' (s ∩ t) = (toReal '' s) ∩ (toReal '' t) :=
      image_inter Function.injective_id
    rw [himg]
    refine ⟨?_, ?_, ?_⟩
    · have hsd : ((toReal '' s) ∩ (toReal '' t)) \ ({a, b} : Set ℝ) =
          ((toReal '' s) \ ({a, b} : Set ℝ)) ∩ ((toReal '' t) \ ({a, b} : Set ℝ)) := by
        ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
      rw [hsd]
      exact hs.1.inter ht.1
    · intro ha
      obtain ⟨N₁, hN₁⟩ := hs.2.1 ha.1
      obtain ⟨N₂, hN₂⟩ := ht.2.1 ha.2
      exact ⟨max N₁ N₂, subset_inter ((V_anti a (le_max_left _ _)).trans hN₁)
        ((V_anti a (le_max_right _ _)).trans hN₂)⟩
    · intro hb
      obtain ⟨N₁, hN₁⟩ := hs.2.2 hb.1
      obtain ⟨N₂, hN₂⟩ := ht.2.2 hb.2
      exact ⟨max N₁ N₂, subset_inter ((W_anti b (le_max_left _ _)).trans hN₁)
        ((W_anti b (le_max_right _ _)).trans hN₂)⟩
  isOpen_sUnion S hS := by
    have himg : toReal '' (⋃₀ S) = ⋃ s ∈ S, toReal '' s := by
      ext x
      simp only [mem_image, mem_sUnion, mem_iUnion]
      constructor
      · rintro ⟨y, ⟨s, hs, hys⟩, rfl⟩
        exact ⟨s, hs, y, hys, rfl⟩
      · rintro ⟨s, hs, y, hys, rfl⟩
        exact ⟨y, ⟨s, hs, hys⟩, rfl⟩
    rw [himg]
    refine ⟨?_, ?_, ?_⟩
    · have hsd : (⋃ s ∈ S, toReal '' s) \ ({a, b} : Set ℝ) =
          ⋃ s ∈ S, ((toReal '' s) \ ({a, b} : Set ℝ)) := by
        ext x
        simp only [mem_sdiff, mem_iUnion]
        constructor
        · rintro ⟨⟨s, hs, hxs⟩, hne⟩; exact ⟨s, hs, hxs, hne⟩
        · rintro ⟨s, hs, hxs, hne⟩; exact ⟨⟨s, hs, hxs⟩, hne⟩
      rw [hsd]
      exact isOpen_biUnion fun s hs => (hS s hs).1
    · intro ha
      simp only [mem_iUnion] at ha
      obtain ⟨s, hs, has⟩ := ha
      obtain ⟨N, hN⟩ := (hS s hs).2.1 has
      exact ⟨N, hN.trans (subset_biUnion_of_mem hs)⟩
    · intro hb
      simp only [mem_iUnion] at hb
      obtain ⟨s, hs, hbs⟩ := hb
      obtain ⟨N, hN⟩ := (hS s hs).2.2 hbs
      exact ⟨N, hN.trans (subset_biUnion_of_mem hs)⟩

private lemma isOpen_V_nonUrysohn (a b : ℝ) (ha : a < 0) (hb : b < 0) (hab : a ≠ b) (N : ℕ) :
    (nonUrysohnTopology a b).IsOpen (ofReal '' V a N) := by
  have himg : toReal '' (ofReal '' V a N) = V a N := by
    change id '' (id '' V a N) = V a N; simp
  change IsOpen ((toReal '' (ofReal '' V a N)) \ ({a, b} : Set ℝ)) ∧
    (a ∈ toReal '' (ofReal '' V a N) → ∃ M : ℕ, V a M ⊆ toReal '' (ofReal '' V a N)) ∧
    (b ∈ toReal '' (ofReal '' V a N) → ∃ M : ℕ, W b M ⊆ toReal '' (ofReal '' V a N))
  rw [himg]
  refine ⟨isOpen_V_sdiff a b ha hb N, fun _ => ⟨N, Subset.rfl⟩, fun hbV => ?_⟩
  exfalso
  rcases hbV with rfl | hbV
  · exact hab rfl
  · simp only [mem_iUnion, mem_Ioo] at hbV
    rcases hbV with ⟨n, _, h1, _⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma isOpen_W_nonUrysohn (a b : ℝ) (ha : a < 0) (hb : b < 0) (hab : a ≠ b) (N : ℕ) :
    (nonUrysohnTopology a b).IsOpen (ofReal '' W b N) := by
  have himg : toReal '' (ofReal '' W b N) = W b N := by
    change id '' (id '' W b N) = W b N; simp
  change IsOpen ((toReal '' (ofReal '' W b N)) \ ({a, b} : Set ℝ)) ∧
    (a ∈ toReal '' (ofReal '' W b N) → ∃ M : ℕ, V a M ⊆ toReal '' (ofReal '' W b N)) ∧
    (b ∈ toReal '' (ofReal '' W b N) → ∃ M : ℕ, W b M ⊆ toReal '' (ofReal '' W b N))
  rw [himg]
  refine ⟨isOpen_W_sdiff a b ha hb N, fun haW => ?_, fun _ => ⟨N, Subset.rfl⟩⟩
  exfalso
  rcases haW with rfl | haW
  · exact hab rfl
  · simp only [mem_iUnion, mem_Ioo] at haW
    rcases haW with ⟨n, _, h1, _⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma isOpen_euclid_sdiff_nonUrysohn (a b : ℝ) {U : Set ℝ} (hU : IsOpen U) :
    (nonUrysohnTopology a b).IsOpen (ofReal '' (U \ ({a, b} : Set ℝ))) := by
  have himg : toReal '' (ofReal '' (U \ ({a, b} : Set ℝ))) = U \ ({a, b} : Set ℝ) := by
    change id '' (id '' (U \ ({a, b} : Set ℝ))) = U \ ({a, b} : Set ℝ); simp
  change IsOpen ((toReal '' (ofReal '' (U \ ({a, b} : Set ℝ)))) \ ({a, b} : Set ℝ)) ∧
    (a ∈ toReal '' (ofReal '' (U \ ({a, b} : Set ℝ))) → ∃ M : ℕ, V a M ⊆ _) ∧
    (b ∈ toReal '' (ofReal '' (U \ ({a, b} : Set ℝ))) → ∃ M : ℕ, W b M ⊆ _)
  rw [himg]
  refine ⟨?_, fun h => False.elim (h.2 (Or.inl rfl)), fun h => False.elim (h.2 (Or.inr rfl))⟩
  rw [sdiff_sdiff, union_self]
  exact hU.sdiff (isClosed_singleton.union isClosed_singleton)

private lemma disjoint_V_W (a b : ℝ) (ha : a < 0) (hb : b < 0) (hab : a ≠ b) :
    Disjoint (V a 0) (W b 0) := by
  rw [disjoint_left]
  intro x hxV hxW
  rcases hxV with rfl | hxV
  · rcases hxW with hba | hxW
    · exact hab hba
    · simp only [mem_iUnion, mem_Ioo] at hxW
      rcases hxW with ⟨n, _, h1, _⟩
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · simp only [mem_iUnion, mem_Ioo] at hxV
    rcases hxV with ⟨n, _, hn1, hn2⟩
    rcases hxW with rfl | hxW
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp only [mem_iUnion, mem_Ioo] at hxW
      rcases hxW with ⟨m, _, hm1, hm2⟩
      have hlt1 : (m : ℝ) < (n : ℝ) := by linarith
      have hmn : m < n := Nat.cast_lt.mp hlt1
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith

/-- Explicit verification that `nonUrysohnTopology a b` is Hausdorff (`T2Space`). -/
private lemma t2_nonUrysohnTopology (a b : ℝ) (ha : a < 0) (hb : b < 0) (hab : a ≠ b) :
    @T2Space NonUrysohn (nonUrysohnTopology a b) := by
  let _ : TopologicalSpace NonUrysohn := nonUrysohnTopology a b
  constructor
  intro x y hxy
  have hxy' : toReal x ≠ toReal y := hxy
  by_cases hx : toReal x = a ∨ toReal x = b
  · by_cases hy : toReal y = a ∨ toReal y = b
    · rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact False.elim (hxy' (hxa.trans hya.symm))
      · refine ⟨ofReal '' V a 0, ofReal '' W b 0,
          isOpen_V_nonUrysohn a b ha hb hab 0, isOpen_W_nonUrysohn a b ha hb hab 0,
          ⟨a, mem_V_self a 0, hxa.symm⟩, ⟨b, mem_W_self b 0, hyb.symm⟩, ?_⟩
        exact disjoint_image_ofReal (disjoint_V_W a b ha hb hab)
      · refine ⟨ofReal '' W b 0, ofReal '' V a 0,
          isOpen_W_nonUrysohn a b ha hb hab 0, isOpen_V_nonUrysohn a b ha hb hab 0,
          ⟨b, mem_W_self b 0, hxb.symm⟩, ⟨a, mem_V_self a 0, hya.symm⟩, ?_⟩
        exact disjoint_image_ofReal (disjoint_V_W a b ha hb hab).symm
      · exact False.elim (hxy' (hxb.trans hyb.symm))
    · obtain ⟨N, hN⟩ := exists_nat_gt (toReal y + 1)
      let U₂ := ofReal '' (Ioo (toReal y - 1) (toReal y + 1) \ ({a, b} : Set ℝ))
      have hU₂ : (nonUrysohnTopology a b).IsOpen U₂ :=
        isOpen_euclid_sdiff_nonUrysohn a b isOpen_Ioo
      have hyU₂ : y ∈ U₂ := ⟨toReal y, ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
      rcases hx with hxa | hxb
      · refine ⟨ofReal '' V a N, U₂, isOpen_V_nonUrysohn a b ha hb hab N, hU₂,
          ⟨a, mem_V_self a N, hxa.symm⟩, hyU₂, ?_⟩
        rw [disjoint_left]
        rintro _ ⟨z, hzV, rfl⟩ ⟨w, ⟨⟨_, hw2⟩, hwab⟩, hzw⟩
        have hEq : z = w := hzw.symm
        subst hEq
        rcases hzV with rfl | hzV
        · exact hwab (Or.inl rfl)
        · simp only [mem_iUnion, mem_Ioo] at hzV
          rcases hzV with ⟨n, hn, h1, _⟩
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
      · refine ⟨ofReal '' W b N, U₂, isOpen_W_nonUrysohn a b ha hb hab N, hU₂,
          ⟨b, mem_W_self b N, hxb.symm⟩, hyU₂, ?_⟩
        rw [disjoint_left]
        rintro _ ⟨z, hzW, rfl⟩ ⟨w, ⟨⟨_, hw2⟩, hwab⟩, hzw⟩
        have hEq : z = w := hzw.symm
        subst hEq
        rcases hzW with rfl | hzW
        · exact hwab (Or.inr rfl)
        · simp only [mem_iUnion, mem_Ioo] at hzW
          rcases hzW with ⟨n, hn, h1, _⟩
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
  · by_cases hy : toReal y = a ∨ toReal y = b
    · obtain ⟨N, hN⟩ := exists_nat_gt (toReal x + 1)
      let U₁ := ofReal '' (Ioo (toReal x - 1) (toReal x + 1) \ ({a, b} : Set ℝ))
      have hU₁ : (nonUrysohnTopology a b).IsOpen U₁ :=
        isOpen_euclid_sdiff_nonUrysohn a b isOpen_Ioo
      have hxU₁ : x ∈ U₁ := ⟨toReal x, ⟨⟨by linarith, by linarith⟩, hx⟩, rfl⟩
      rcases hy with hya | hyb
      · refine ⟨U₁, ofReal '' V a N, hU₁, isOpen_V_nonUrysohn a b ha hb hab N,
          hxU₁, ⟨a, mem_V_self a N, hya.symm⟩, ?_⟩
        rw [disjoint_left]
        rintro _ ⟨w, ⟨⟨_, hw2⟩, hwab⟩, rfl⟩ ⟨z, hzV, hzw⟩
        have hEq : z = w := hzw
        subst hEq
        rcases hzV with rfl | hzV
        · exact hwab (Or.inl rfl)
        · simp only [mem_iUnion, mem_Ioo] at hzV
          rcases hzV with ⟨n, hn, h1, _⟩
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
      · refine ⟨U₁, ofReal '' W b N, hU₁, isOpen_W_nonUrysohn a b ha hb hab N,
          hxU₁, ⟨b, mem_W_self b N, hyb.symm⟩, ?_⟩
        rw [disjoint_left]
        rintro _ ⟨w, ⟨⟨_, hw2⟩, hwab⟩, rfl⟩ ⟨z, hzW, hzw⟩
        have hEq : z = w := hzw
        subst hEq
        rcases hzW with rfl | hzW
        · exact hwab (Or.inr rfl)
        · simp only [mem_iUnion, mem_Ioo] at hzW
          rcases hzW with ⟨n, hn, h1, _⟩
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
    · obtain ⟨U, V', hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy'
      refine ⟨ofReal '' (U \ ({a, b} : Set ℝ)), ofReal '' (V' \ ({a, b} : Set ℝ)),
        isOpen_euclid_sdiff_nonUrysohn a b hUo, isOpen_euclid_sdiff_nonUrysohn a b hVo,
        ⟨toReal x, ⟨hxU, hx⟩, rfl⟩, ⟨toReal y, ⟨hyV, hy⟩, rfl⟩, ?_⟩
      exact disjoint_image_ofReal (hUV.mono sdiff_subset sdiff_subset)

private lemma continuous_ofReal (B : Set ℝ) (a b : ℝ) (hab : a ≠ b) (haB : a ∉ B) (hbB : b ∉ B) :
    @Continuous ℝ NonUrysohn (michaelTopology B) (nonUrysohnTopology a b) ofReal := by
  rw [@continuous_def ℝ NonUrysohn (michaelTopology B) (nonUrysohnTopology a b)]
  intro s hs
  have hpre : ofReal ⁻¹' s = toReal '' s := by
    ext x
    change id x ∈ s ↔ x ∈ id '' s
    simp
  rw [hpre]
  set t : Set ℝ := toReal '' s
  have hopen_euclid : (michaelTopology B).IsOpen (t \ ({a, b} : Set ℝ)) :=
    (inf_le_left : michaelTopology B ≤ (inferInstance : TopologicalSpace ℝ)) _ hs.1
  have hopen_a : (michaelTopology B).IsOpen ({a} : Set ℝ) :=
    (inf_le_right : michaelTopology B ≤ generateFrom {u | ∃ x ∉ B, u = {x}}) _
      (GenerateOpen.basic {a} ⟨a, haB, rfl⟩)
  have hopen_b : (michaelTopology B).IsOpen ({b} : Set ℝ) :=
    (inf_le_right : michaelTopology B ≤ generateFrom {u | ∃ x ∉ B, u = {x}}) _
      (GenerateOpen.basic {b} ⟨b, hbB, rfl⟩)
  have hstep1 : (michaelTopology B).IsOpen (t \ ({b} : Set ℝ)) := by
    by_cases hat : a ∈ t
    · have heq : t \ ({b} : Set ℝ) = (t \ ({a, b} : Set ℝ)) ∪ {a} := by
        ext x
        simp only [mem_sdiff, mem_singleton_iff, mem_union, mem_insert_iff]
        constructor
        · rintro ⟨hxt, hxb⟩
          by_cases hxa : x = a
          · exact Or.inr hxa
          · exact Or.inl ⟨hxt, by rintro (h | h); exact hxa h; exact hxb h⟩
        · rintro (⟨hxt, hne⟩ | rfl)
          · exact ⟨hxt, fun hxb => hne (Or.inr hxb)⟩
          · exact ⟨hat, hab⟩
      rw [heq]
      exact isOpen_union_top (michaelTopology B) hopen_euclid hopen_a
    · have heq : t \ ({b} : Set ℝ) = t \ ({a, b} : Set ℝ) := by
        ext x
        simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
        constructor
        · rintro ⟨hxt, hxb⟩
          refine ⟨hxt, ?_⟩
          rintro (rfl | h)
          · exact hat hxt
          · exact hxb h
        · rintro ⟨hxt, hne⟩
          exact ⟨hxt, fun hxb => hne (Or.inr hxb)⟩
      rw [heq]
      exact hopen_euclid
  by_cases hbt : b ∈ t
  · have heq : t = (t \ ({b} : Set ℝ)) ∪ {b} := by
      ext x
      simp only [mem_union, mem_sdiff, mem_singleton_iff]
      constructor
      · intro hxt
        by_cases hxb : x = b
        · exact Or.inr hxb
        · exact Or.inl ⟨hxt, hxb⟩
      · rintro (⟨hxt, _⟩ | rfl)
        · exact hxt
        · exact hbt
    rw [heq]
    exact isOpen_union_top (michaelTopology B) hstep1 hopen_b
  · have heq : t = t \ ({b} : Set ℝ) := by
      ext x
      simp only [mem_sdiff, mem_singleton_iff]
      constructor
      · intro hxt
        exact ⟨hxt, fun hxb => hbt (hxb ▸ hxt)⟩
      · exact And.left
    rw [heq]
    exact hstep1

private lemma not_metrizable_coarser (a b : ℝ) (ha : a < 0) (hb : b < 0) (hab : a ≠ b)
    (m : TopologicalSpace NonUrysohn) (hmle : nonUrysohnTopology a b ≤ m) :
    ¬ @MetrizableSpace NonUrysohn m := by
  intro hm
  let _ : TopologicalSpace NonUrysohn := m
  have _ : MetrizableSpace NonUrysohn := hm
  let _ : MetricSpace NonUrysohn := TopologicalSpace.metrizableSpaceMetric NonUrysohn
  have hab' : ofReal a ≠ ofReal b := hab
  obtain ⟨U₁, haU₁, hU₁, U₂, hbU₂, hU₂, hdisj⟩ := exists_open_nhds_disjoint_closure hab'
  have hU₁t : (nonUrysohnTopology a b).IsOpen U₁ := hmle U₁ hU₁
  have hU₂t : (nonUrysohnTopology a b).IsOpen U₂ := hmle U₂ hU₂
  obtain ⟨N₁, hN₁⟩ := hU₁t.2.1 ⟨ofReal a, haU₁, rfl⟩
  obtain ⟨N₂, hN₂⟩ := hU₂t.2.2 ⟨ofReal b, hbU₂, rfl⟩
  set N : ℕ := max N₁ N₂
  set p : ℝ := 3 * (N : ℝ) + 1
  have hp_pos : (0 : ℝ) < p := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp_ne : p ≠ a ∧ p ≠ b := ⟨by linarith, by linarith⟩
  have hp_cl1 : ofReal p ∈ closure U₁ := by
    rw [mem_closure_iff]
    intro O hO hpO
    have hOt : (nonUrysohnTopology a b).IsOpen O := hmle O hO
    have hpO_sdiff : p ∈ (toReal '' O) \ ({a, b} : Set ℝ) :=
      ⟨⟨ofReal p, hpO, rfl⟩, by rintro (h1 | h2); exact hp_ne.1 h1; exact hp_ne.2 h2⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hOt.1 p hpO_sdiff
    set ε : ℝ := min (δ / 2) (1 / 2)
    have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    set z : ℝ := p - ε
    have hz_ball : z ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : z - p = -ε := by ring
      rw [this, abs_neg, abs_of_pos hεpos]
      exact hε_lt_δ
    have hzO : ofReal z ∈ O := by
      have hz_img : z ∈ toReal '' O := (hball hz_ball).1
      rcases hz_img with ⟨w, hwO, hwz⟩
      have hEq : ofReal z = w := hwz.symm
      rwa [hEq]
    have hzU₁ : ofReal z ∈ U₁ := by
      have hzV : z ∈ V a N₁ := by
        right
        simp only [mem_iUnion, mem_Ioo]
        exact ⟨N, le_max_left _ _, by dsimp [z, p]; linarith, by dsimp [z, p]; linarith⟩
      have hz_img : z ∈ toReal '' U₁ := hN₁ hzV
      rcases hz_img with ⟨w, hwU₁, hwz⟩
      have hEq : ofReal z = w := hwz.symm
      rwa [hEq]
    exact ⟨ofReal z, hzO, hzU₁⟩
  have hp_cl2 : ofReal p ∈ closure U₂ := by
    rw [mem_closure_iff]
    intro O hO hpO
    have hOt : (nonUrysohnTopology a b).IsOpen O := hmle O hO
    have hpO_sdiff : p ∈ (toReal '' O) \ ({a, b} : Set ℝ) :=
      ⟨⟨ofReal p, hpO, rfl⟩, by rintro (h1 | h2); exact hp_ne.1 h1; exact hp_ne.2 h2⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hOt.1 p hpO_sdiff
    set ε : ℝ := min (δ / 2) (1 / 2)
    have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    set z : ℝ := p + ε
    have hz_ball : z ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : z - p = ε := by ring
      rw [this, abs_of_pos hεpos]
      exact hε_lt_δ
    have hzO : ofReal z ∈ O := by
      have hz_img : z ∈ toReal '' O := (hball hz_ball).1
      rcases hz_img with ⟨w, hwO, hwz⟩
      have hEq : ofReal z = w := hwz.symm
      rwa [hEq]
    have hzU₂ : ofReal z ∈ U₂ := by
      have hzW : z ∈ W b N₂ := by
        right
        simp only [mem_iUnion, mem_Ioo]
        exact ⟨N, le_max_right _ _, by dsimp [z, p]; linarith, by dsimp [z, p]; linarith⟩
      have hz_img : z ∈ toReal '' U₂ := hN₂ hzW
      rcases hz_img with ⟨w, hwU₂, hwz⟩
      have hEq : ofReal z = w := hwz.symm
      rwa [hEq]
    exact ⟨ofReal z, hzO, hzU₂⟩
  exact Set.disjoint_left.mp hdisj hp_cl1 hp_cl2

private lemma exists_two_neg_not_mem (B : Set ℝ) (hB : IsBernstein B) :
    ∃ a b : ℝ, a < 0 ∧ b < 0 ∧ a ≠ b ∧ a ∉ B ∧ b ∉ B := by
  have h1 : ¬ (Icc (-2 : ℝ) (-1)).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real (by norm_num)]
    exact not_le.mpr Cardinal.aleph0_lt_continuum
  have h2 : ¬ (Icc (-4 : ℝ) (-3)).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Icc_real (by norm_num)]
    exact not_le.mpr Cardinal.aleph0_lt_continuum
  obtain ⟨a, haI, haB⟩ := (hB _ isClosed_Icc h1).2
  obtain ⟨b, hbI, hbB⟩ := (hB _ isClosed_Icc h2).2
  exact ⟨a, b, by linarith [haI.2], by linarith [hbI.2], by linarith [haI.1, hbI.2], haB, hbB⟩

end OMA.P_mo_129604

open OMA.P_mo_129604 OMA.S_mo_129604 in
theorem OMA.solution : type_of% @OMA.S_mo_129604.main := by
  intro B hB
  obtain ⟨a, b, ha, hb, hab, haB, hbB⟩ := exists_two_neg_not_mem B hB
  have _ : @T2Space NonUrysohn (nonUrysohnTopology a b) := t2_nonUrysohnTopology a b ha hb hab
  exact ⟨NonUrysohn, nonUrysohnTopology a b, ofReal,
    continuous_ofReal B a b hab haB hbB, bijective_ofReal, not_metrizable_coarser a b ha hb hab⟩
