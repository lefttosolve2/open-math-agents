import OMAStatements.S_oeis_a205163

/-!
# Proof of A205163

We prove all three formulas for A205163:
1. Recurrence: `a(n) = 18 * a(n - 1) - 45 * a(n - 2)` for `n ≥ 3`.
2. Generating function: `∑_{n ≥ 1} a(n) x^n = x * (13 - 75 * x) / ((1 - 3 * x) * (1 - 15 * x))`.
3. Closed form: `a(n) = 3^(n - 1) * (2 * 5^n + 3)` for `n ≥ 1`.

The proof counts `(n + 1) × 2` arrays over `Fin 4` with valid `2 × 2` subblocks whose entries lie in
a subset `S ⊆ Fin 4` (`|S|^2 * (|S|^2 - 1)^n` by row-by-row induction), applies inclusion-exclusion
to count arrays whose image is exactly `S`, and quotients by permutations of `{0, ..., m - 1}` to
relate exact-image arrays to row-major-ordered arrays.
-/

namespace OMA.S_oeis_a205163

private def BlockOK_all {n : ℕ} (x : Fin (n + 1) → Fin 2 → Fin 4) : Prop :=
  ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)

private def img {n : ℕ} (x : Fin (n + 1) → Fin 2 → Fin 4) : Finset (Fin 4) :=
  Finset.univ.image (fun p : Fin (n + 1) × Fin 2 => x p.1 p.2)

private lemma mem_img {n : ℕ} {x : Fin (n + 1) → Fin 2 → Fin 4} {c : Fin 4} :
    c ∈ img x ↔ ∃ i j, x i j = c := by
  simp [img, Prod.exists]

private noncomputable def Arr (n : ℕ) (S : Finset (Fin 4)) :
    Finset (Fin (n + 1) → Fin 2 → Fin 4) := by
  classical
  exact Finset.univ.filter (fun x => BlockOK_all x ∧ ∀ i j, x i j ∈ S)

private noncomputable def Exact (n : ℕ) (S : Finset (Fin 4)) :
    Finset (Fin (n + 1) → Fin 2 → Fin 4) := by
  classical
  exact Finset.univ.filter (fun x => BlockOK_all x ∧ img x = S)

private def initRow {n : ℕ} (x : Fin (n + 2) → Fin 2 → Fin 4) :
    Fin (n + 1) → Fin 2 → Fin 4 :=
  fun i => x i.castSucc

private lemma card_Arr (n : ℕ) (S : Finset (Fin 4)) :
    (Arr n S).card = S.card ^ 2 * (S.card ^ 2 - 1) ^ n := by
  classical
  induction n with
  | zero =>
    have hbij : (Arr 0 S).card = (S ×ˢ S).card := by
      refine Finset.card_bij (fun x _ => (x 0 0, x 0 1)) ?_ ?_ ?_
      · intro x hx
        simp only [Arr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_product.mpr ⟨hx.2 0 0, hx.2 0 1⟩
      · intro x _ y _ hxy
        funext i j
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        fin_cases j
        · exact congrArg Prod.fst hxy
        · exact congrArg Prod.snd hxy
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h0, h1⟩
        refine ⟨fun _ j => if j = 0 then p.1 else p.2, ?_, by simp⟩
        simp only [Arr, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i => Fin.elim0 i, fun _ j => ?_⟩
        fin_cases j <;> simpa
    rw [hbij, Finset.card_product, sq, pow_zero, mul_one]
  | succ n ih =>
    have hmap : ∀ y ∈ Arr (n + 1) S, initRow y ∈ Arr n S := by
      intro y hy
      simp only [Arr, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨fun i => hy.1 i.castSucc, fun i j => hy.2 i.castSucc j⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ x ∈ Arr n S,
        ((Arr (n + 1) S).filter (fun y => initRow y = x)).card = S.card ^ 2 - 1 := by
      intro x hx
      simp only [Arr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let forb : Fin 4 × Fin 4 := (x (Fin.last n) 1, x (Fin.last n) 0)
      have hforb : forb ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hx.2 _ 1, hx.2 _ 0⟩
      have hbij : ((Arr (n + 1) S).filter (fun y => initRow y = x)).card =
          ((S ×ˢ S).erase forb).card := by
        refine Finset.card_bij (fun y _ => (y (Fin.last (n + 1)) 0, y (Fin.last (n + 1)) 1))
          ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Arr, Finset.mem_univ, true_and] at hy
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr ⟨hy.1.2 _ 0, hy.1.2 _ 1⟩⟩
          have hblk := hy.1.1 (Fin.last n)
          have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
          rw [hsucc] at hblk
          have hlast : y (Fin.last n).castSucc = x (Fin.last n) := congrFun hy.2 (Fin.last n)
          rw [hlast] at hblk
          intro heq
          rcases hblk with h0 | h1
          · exact h0 (congrArg Prod.snd heq).symm
          · exact h1 (congrArg Prod.fst heq).symm
        · intro y₁ hy₁ y₂ hy₂ hlast
          simp only [Finset.mem_filter] at hy₁ hy₂
          funext i j
          refine Fin.lastCases ?_ ?_ i
          · fin_cases j
            · exact congrArg Prod.fst hlast
            · exact congrArg Prod.snd hlast
          · intro k
            have h1 : y₁ k.castSucc j = x k j := congrFun (congrFun hy₁.2 k) j
            have h2 : y₂ k.castSucc j = x k j := congrFun (congrFun hy₂.2 k) j
            exact h1.trans h2.symm
        · intro p hp
          rcases Finset.mem_erase.mp hp with ⟨hne, hmem⟩
          rcases Finset.mem_product.mp hmem with ⟨hp0, hp1⟩
          let y : Fin (n + 2) → Fin 2 → Fin 4 :=
            Fin.snoc x (fun j => if j = 0 then p.1 else p.2)
          refine ⟨y, ?_, ?_⟩
          · simp only [Finset.mem_filter, Arr, Finset.mem_univ, true_and]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro i
              refine Fin.lastCases ?_ ?_ i
              · have h1 : y (Fin.last n).castSucc = x (Fin.last n) := by
                  simp [y]
                have h2 : y (Fin.last n).succ = fun j => if j = 0 then p.1 else p.2 := by
                  have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
                  rw [hsucc]
                  simp [y]
                rw [h1, h2]
                simp only [BlockOK, Fin.isValue, ite_true, ite_false, Fin.one_eq_zero_iff,
                  Nat.reduceEqDiff]
                by_contra h
                push Not at h
                exact hne (Prod.ext h.2.symm h.1.symm)
              · intro k
                have hk1 : y k.castSucc.castSucc = x k.castSucc := by
                  simp [y]
                have hk2 : y k.castSucc.succ = x k.succ := by
                  have hcs : k.castSucc.succ = k.succ.castSucc := rfl
                  simp only [y, hcs, Fin.snoc_castSucc]
                rw [hk1, hk2]
                exact hx.1 k
            · intro i j
              refine Fin.lastCases ?_ ?_ i
              · simp only [y, Fin.snoc_last]
                fin_cases j <;> simpa
              · intro k
                simp only [y, Fin.snoc_castSucc]
                exact hx.2 k j
            · funext k j
              simp [initRow, y]
          · simp [y]
      rw [hbij, Finset.card_erase_of_mem hforb, Finset.card_product, sq]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih]
    ring

private lemma card_Arr_eq_sum_Exact (n : ℕ) (S : Finset (Fin 4)) :
    (Arr n S).card = ∑ T ∈ S.powerset, (Exact n T).card := by
  classical
  have hunion : Arr n S = S.powerset.biUnion (fun T => Exact n T) := by
    ext x
    simp only [Arr, Exact, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hblk, hmem⟩
      refine ⟨img x, ?_, hblk, rfl⟩
      intro c hc
      rcases mem_img.mp hc with ⟨i, j, rfl⟩
      exact hmem i j
    · rintro ⟨T, hTS, hblk, rfl⟩
      refine ⟨hblk, fun i j => hTS (mem_img.mpr ⟨i, j, rfl⟩)⟩
  rw [hunion, Finset.card_biUnion]
  intro T₁ _ T₂ _ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  simp only [Exact, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

private lemma card_Exact_le_one {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin 4)} (hS : S.card ≤ 1) :
    (Exact n S).card = 0 := by
  have hsub : Exact n S ⊆ Arr n S := by
    intro x hx
    simp only [Exact, Arr, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, fun i j => hx.2 ▸ mem_img.mpr ⟨i, j, rfl⟩⟩
  have hle : (Exact n S).card ≤ (Arr n S).card := Finset.card_le_card hsub
  rw [card_Arr] at hle
  have h0 : S.card ^ 2 * (S.card ^ 2 - 1) ^ n = 0 := by
    interval_cases h : S.card <;> simp [Nat.zero_pow (by omega : 0 < n)]
  omega

private lemma card_Exact_two {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin 4)} (hS : S.card = 2) :
    (Exact n S).card = 4 * 3 ^ n := by
  have hsum := card_Arr_eq_sum_Exact n S
  rw [card_Arr, hS] at hsum
  have hsingle : ∑ T ∈ S.powerset, (Exact n T).card = (Exact n S).card := by
    refine Finset.sum_eq_single S ?_ ?_
    · intro T hT hne
      have hlt : T.card < S.card :=
        Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hT, hne⟩)
      exact card_Exact_le_one hn (by omega)
    · intro h
      exact absurd (Finset.mem_powerset.mpr subset_rfl) h
  rw [hsingle] at hsum
  simpa using hsum.symm

private lemma card_Exact_three {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin 4)} (hS : S.card = 3) :
    (Exact n S).card + 12 * 3 ^ n = 9 * 8 ^ n := by
  classical
  have hsum := card_Arr_eq_sum_Exact n S
  rw [card_Arr, hS] at hsum
  have hsplit : ∑ T ∈ S.powerset, (Exact n T).card =
      (Exact n S).card + ∑ T ∈ S.powersetCard 2, (Exact n T).card := by
    rw [← Finset.sum_subset (s₁ := insert S (S.powersetCard 2)) (s₂ := S.powerset)]
    · rw [Finset.sum_insert]
      intro hmem
      have := (Finset.mem_powersetCard.mp hmem).2
      omega
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT2
      · exact Finset.mem_powerset.mpr subset_rfl
      · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT2).1
    · intro T hT hnot
      have hsub := Finset.mem_powerset.mp hT
      have hne : T ≠ S := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
      have hne2 : T.card ≠ 2 := fun h =>
        hnot (Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr ⟨hsub, h⟩))
      have hlt : T.card < S.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      exact card_Exact_le_one hn (by omega)
  have h2 : ∑ T ∈ S.powersetCard 2, (Exact n T).card = 12 * 3 ^ n := by
    have hconst : ∀ T ∈ S.powersetCard 2, (Exact n T).card = 4 * 3 ^ n :=
      fun T hT => card_Exact_two hn (Finset.mem_powersetCard.mp hT).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hS]
    norm_num
    ring
  rw [hsplit, h2] at hsum
  norm_num at hsum
  linarith

private lemma card_Exact_four {n : ℕ} (hn : 1 ≤ n) :
    (Exact n Finset.univ).card +
      4 * (Exact n (Finset.univ.filter (fun c : Fin 4 => c.val < 3))).card +
      24 * 3 ^ n = 16 * 15 ^ n := by
  classical
  let S : Finset (Fin 4) := Finset.univ
  have hS : S.card = 4 := by decide
  have hsum := card_Arr_eq_sum_Exact n S
  rw [card_Arr, hS] at hsum
  let I3 : Finset (Fin 4) := Finset.univ.filter (fun c : Fin 4 => c.val < 3)
  have hI3 : I3.card = 3 := by decide
  have he3 : ∀ T ∈ S.powersetCard 3, (Exact n T).card = (Exact n I3).card := by
    intro T hT
    have h1 := card_Exact_three hn (Finset.mem_powersetCard.mp hT).2
    have h2 := card_Exact_three hn hI3
    omega
  have he2 : ∀ T ∈ S.powersetCard 2, (Exact n T).card = 4 * 3 ^ n :=
    fun T hT => card_Exact_two hn (Finset.mem_powersetCard.mp hT).2
  let U : Finset (Finset (Fin 4)) := insert S (S.powersetCard 3 ∪ S.powersetCard 2)
  have hUsub : U ⊆ S.powerset := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact Finset.mem_powerset.mpr subset_rfl
    · rcases Finset.mem_union.mp hT' with h3 | h2
      · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h3).1
      · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h2).1
  have hsplit : ∑ T ∈ S.powerset, (Exact n T).card = ∑ T ∈ U, (Exact n T).card := by
    refine (Finset.sum_subset hUsub ?_).symm
    intro T hT hnot
    have hsub := Finset.mem_powerset.mp hT
    have hne : T ≠ S := fun h => hnot (h ▸ Finset.mem_insert_self S _)
    have hne3 : T.card ≠ 3 := fun h =>
      hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_powersetCard.mpr ⟨hsub, h⟩)))
    have hne2 : T.card ≠ 2 := fun h =>
      hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_powersetCard.mpr ⟨hsub, h⟩)))
    have hlt : T.card < S.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    exact card_Exact_le_one hn (by omega)
  have hdisj : Disjoint (S.powersetCard 3) (S.powersetCard 2) := by
    refine Finset.disjoint_left.mpr fun T h3 h2 => ?_
    have := (Finset.mem_powersetCard.mp h3).2
    have := (Finset.mem_powersetCard.mp h2).2
    omega
  have hnotmem : S ∉ S.powersetCard 3 ∪ S.powersetCard 2 := by
    intro h
    rcases Finset.mem_union.mp h with h3 | h2
    · have := (Finset.mem_powersetCard.mp h3).2; omega
    · have := (Finset.mem_powersetCard.mp h2).2; omega
  rw [hsplit] at hsum
  simp only [U] at hsum
  rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj,
      Finset.sum_congr rfl he3, Finset.sum_congr rfl he2,
      Finset.sum_const, Finset.sum_const, Finset.card_powersetCard, Finset.card_powersetCard,
      hS] at hsum
  have hc43 : Nat.choose 4 3 = 4 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  rw [hc43, hc42] at hsum
  dsimp only [S, I3] at hsum
  norm_num at hsum
  linarith

private def IFin (m : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter (fun c : Fin 4 => c.val < m)

private lemma card_IFin {m : ℕ} (hm : m ≤ 4) : (IFin m).card = m := by
  interval_cases m <;> decide

private def PermM (m : ℕ) : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => ∀ c : Fin 4, m ≤ c.val → σ c = c)

private lemma permM_maps_IFin {m : ℕ} {σ : Equiv.Perm (Fin 4)}
    (hσ : σ ∈ PermM m) {c : Fin 4} : σ c ∈ IFin m ↔ c ∈ IFin m := by
  simp only [PermM, IFin, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rw [hσ c hc] at h
    omega
  · intro hc
    by_contra h
    push Not at h
    have hfix := hσ (σ c) h
    have heq := σ.injective hfix
    omega

private lemma permM_image_IFin {m : ℕ} {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ PermM m) :
    (IFin m).image σ = IFin m := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨d, hd, rfl⟩
    exact (permM_maps_IFin hσ).mpr hd
  · rw [Finset.card_image_of_injective _ σ.injective]

private def applyPerm {n : ℕ} (σ : Equiv.Perm (Fin 4)) (x : Fin (n + 1) → Fin 2 → Fin 4) :
    Fin (n + 1) → Fin 2 → Fin 4 :=
  fun i j => σ (x i j)

private lemma img_applyPerm {n : ℕ} (σ : Equiv.Perm (Fin 4)) (x : Fin (n + 1) → Fin 2 → Fin 4) :
    img (applyPerm σ x) = (img x).image σ := by
  ext c
  simp only [mem_img, Finset.mem_image, applyPerm]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨x i j, ⟨i, j, rfl⟩, rfl⟩
  · rintro ⟨d, ⟨i, j, rfl⟩, rfl⟩
    exact ⟨i, j, rfl⟩

private lemma blockOK_all_applyPerm {n : ℕ} (σ : Equiv.Perm (Fin 4))
    {x : Fin (n + 1) → Fin 2 → Fin 4} (h : BlockOK_all x) :
    BlockOK_all (applyPerm σ x) := by
  intro i
  rcases h i with h0 | h1
  · exact Or.inl (fun heq => h0 (σ.injective heq))
  · exact Or.inr (fun heq => h1 (σ.injective heq))

private noncomputable def GoodM (n m : ℕ) : Finset (Fin (n + 1) → Fin 2 → Fin 4) := by
  classical
  exact Finset.univ.filter (fun x => Good x ∧ img x = IFin m)

private lemma rowMajorNew_img_eq_IFin {n : ℕ} {x : Fin (n + 1) → Fin 2 → Fin 4}
    (hx : RowMajorNew x) : img x = IFin (img x).card := by
  have hdown : ∀ c ∈ img x, ∀ d : Fin 4, d < c → d ∈ img x := by
    intro c hc d hd
    rcases mem_img.mp hc with ⟨i, j, rfl⟩
    rcases hx i j d.val hd with ⟨i', j', _, hval⟩
    exact mem_img.mpr ⟨i', j', Fin.ext hval⟩
  have hsub : img x ⊆ IFin (img x).card := by
    intro c hc
    simp only [IFin, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : (Finset.univ.filter (fun d : Fin 4 => d ≤ c)).card ≤ (img x).card := by
      refine Finset.card_le_card fun d hd => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases lt_or_eq_of_le hd with hlt | rfl
      · exact hdown c hc d hlt
      · exact hc
    have hcard : (Finset.univ.filter (fun d : Fin 4 => d ≤ c)).card = c.val + 1 := by
      fin_cases c <;> decide
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  have hle4 : (img x).card ≤ 4 := by
    simpa using Finset.card_le_univ (img x)
  rw [card_IFin hle4]

private lemma pos_lt_iff {n : ℕ} (i' i : Fin (n + 1)) (j' j : Fin 2) :
    2 * i'.val + j'.val < 2 * i.val + j.val ↔
      (i' : ℕ) < i ∨ (i' = i ∧ (j' : ℕ) < j) := by
  constructor
  · intro h
    by_cases hi : (i' : ℕ) < i
    · exact Or.inl hi
    · right
      have hi' : i' = i := Fin.ext (by omega)
      exact ⟨hi', by omega⟩
  · rintro (hi | ⟨rfl, hj⟩) <;> omega

private lemma pos_inj {n : ℕ} {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin 2}
    (h : 2 * i₁.val + j₁.val = 2 * i₂.val + j₂.val) : i₁ = i₂ ∧ j₁ = j₂ := by
  constructor <;> exact Fin.ext (by omega)

private lemma rowMajorNew_perm_eq_one {n m : ℕ} {τ : Equiv.Perm (Fin 4)}
    (hτ : τ ∈ PermM m) {x₁ x₂ : Fin (n + 1) → Fin 2 → Fin 4}
    (hx₁ : Good x₁ ∧ img x₁ = IFin m) (hx₂ : Good x₂ ∧ img x₂ = IFin m)
    (heq : x₂ = applyPerm τ x₁) : τ = 1 := by
  classical
  ext c
  simp only [Equiv.Perm.one_apply]
  by_cases hcm : m ≤ c.val
  · simp only [PermM, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact congrArg Fin.val (hτ c hcm)
  · push Not at hcm
    suffices h : ∀ k : ℕ, ∀ c : Fin 4, c.val = k → c.val < m → τ c = c from
      congrArg Fin.val (h c.val c rfl hcm)
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro c hck hcm'
      have hτc_lt : (τ c).val < m := by
        have hcI : c ∈ IFin m := by simp [IFin, hcm']
        have := (permM_maps_IFin hτ).mpr hcI
        simpa [IFin] using this
      have hnotlt : ¬ (τ c).val < c.val := by
        intro hlt
        have hfix := ih (τ c).val (by omega) (τ c) rfl hτc_lt
        exact absurd (τ.injective hfix) (fun h => by omega)
      by_contra hne
      have hgt : c.val < (τ c).val := by
        have : (τ c).val ≠ c.val := fun h => hne (Fin.ext h)
        omega
      have hex : ∃ p : ℕ, ∃ i j, 2 * i.val + j.val = p ∧ x₁ i j = c := by
        have hcI : c ∈ img x₁ := by rw [hx₁.2]; simp [IFin, hcm']
        rcases mem_img.mp hcI with ⟨i, j, hij⟩
        exact ⟨2 * i.val + j.val, i, j, rfl, hij⟩
      rcases Nat.find_spec hex with ⟨i, j, hpij, hx₁ij⟩
      have hx₂ij : x₂ i j = τ c := by rw [heq]; simp [applyPerm, hx₁ij]
      have hlt2 : c.val < (x₂ i j).val := by rw [hx₂ij]; exact hgt
      rcases hx₂.1.2 i j c.val hlt2 with ⟨i', j', hord, hx₂i'j'⟩
      have hp' : 2 * i'.val + j'.val < Nat.find hex := by
        rw [← hpij]
        exact (pos_lt_iff i' i j' j).mpr hord
      have hτd : τ (x₁ i' j') = c := by
        have : x₂ i' j' = c := Fin.ext hx₂i'j'
        rw [heq] at this
        exact this
      set d := x₁ i' j'
      have hd_ne_c : d ≠ c := by
        intro hdc
        exact Nat.find_min hex hp' ⟨i', j', rfl, hdc⟩
      have hd_not_lt : ¬ d.val < c.val := by
        intro hlt
        have hd_lt_m : d.val < m := by omega
        have hfix := ih d.val (by omega) d rfl hd_lt_m
        rw [hfix] at hτd
        exact hd_ne_c hτd
      have hc_lt_d : c.val < d.val := by
        have : d.val ≠ c.val := fun h => hd_ne_c (Fin.ext h)
        omega
      rcases hx₁.1.2 i' j' c.val hc_lt_d with ⟨i'', j'', hord', hx₁i''j''⟩
      have hp'' : 2 * i''.val + j''.val < Nat.find hex := by
        have := (pos_lt_iff i'' i' j'' j').mpr hord'
        omega
      exact Nat.find_min hex hp'' ⟨i'', j'', rfl, Fin.ext hx₁i''j''⟩

private lemma card_Exact_eq_mul_GoodM {n m : ℕ} (hm : m ≤ 4) :
    (Exact n (IFin m)).card = (PermM m).card * (GoodM n m).card := by
  classical
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun p _ => applyPerm p.1 p.2) ?_ ?_ ?_).symm
  · rintro ⟨σ, x⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hσ, hx⟩
    simp only [GoodM, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Exact, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨blockOK_all_applyPerm σ hx.1.1, ?_⟩
    rw [img_applyPerm, hx.2, permM_image_IFin hσ]
  · rintro ⟨σ₁, x₁⟩ hp₁ ⟨σ₂, x₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hσ₁, hx₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hσ₂, hx₂⟩
    simp only [GoodM, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    let τ : Equiv.Perm (Fin 4) := σ₂⁻¹ * σ₁
    have hτ : τ ∈ PermM m := by
      simp only [PermM, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂ ⊢
      intro c hc
      change σ₂⁻¹ (σ₁ c) = c
      rw [hσ₁ c hc]
      exact (σ₂.symm_apply_eq).mpr (hσ₂ c hc).symm
    have hx2eq : x₂ = applyPerm τ x₁ := by
      funext i j
      have hij : σ₁ (x₁ i j) = σ₂ (x₂ i j) := congrFun (congrFun heq i) j
      change x₂ i j = σ₂⁻¹ (σ₁ (x₁ i j))
      exact ((σ₂.symm_apply_eq).mpr hij).symm
    have hτ1 : τ = 1 := rowMajorNew_perm_eq_one hτ hx₁ hx₂ hx2eq
    have hσeq : σ₁ = σ₂ := by
      have : σ₂⁻¹ * σ₁ = 1 := hτ1
      exact (inv_mul_eq_one.mp this).symm
    have hxeq : x₁ = x₂ := by
      rw [hx2eq, hτ1]
      funext i j
      rfl
    exact Prod.ext hσeq hxeq
  · intro y hy
    simp only [Exact, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hex : ∀ c ∈ IFin m, ∃ p : ℕ, ∃ i j, 2 * i.val + j.val = p ∧ y i j = c := by
      intro c hc
      rw [← hy.2] at hc
      rcases mem_img.mp hc with ⟨i, j, hij⟩
      exact ⟨2 * i.val + j.val, i, j, rfl, hij⟩
    let firstPos : Fin 4 → ℕ := fun c =>
      if hc : c ∈ IFin m then Nat.find (hex c hc) else 0
    have hfirst_inj : ∀ c₁ ∈ IFin m, ∀ c₂ ∈ IFin m, firstPos c₁ = firstPos c₂ → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ hfp
      simp only [firstPos, dif_pos hc₁, dif_pos hc₂] at hfp
      rcases Nat.find_spec (hex c₁ hc₁) with ⟨i₁, j₁, hp₁, hy₁⟩
      rcases Nat.find_spec (hex c₂ hc₂) with ⟨i₂, j₂, hp₂, hy₂⟩
      have ⟨hi, hj⟩ := pos_inj (hp₁.trans (hfp.trans hp₂.symm))
      subst hi; subst hj
      exact hy₁.symm.trans hy₂
    have hrank_lt : ∀ c ∈ IFin m,
        ((IFin m).filter (fun d => firstPos d < firstPos c)).card < m := by
      intro c hc
      have hss : (IFin m).filter (fun d => firstPos d < firstPos c) ⊂ IFin m := by
        refine ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hc' : c ∈ (IFin m).filter (fun d => firstPos d < firstPos c) := by
          rw [heq]; exact hc
        exact lt_irrefl _ (Finset.mem_filter.mp hc').2
      have hlt := Finset.card_lt_card hss
      rwa [card_IFin hm] at hlt
    let τFun : Fin 4 → Fin 4 := fun c =>
      if hc : c ∈ IFin m then
        ⟨((IFin m).filter (fun d => firstPos d < firstPos c)).card,
          Nat.lt_of_lt_of_le (hrank_lt c hc) hm⟩
      else c
    have hτ_mono : ∀ c₁ ∈ IFin m, ∀ c₂ ∈ IFin m,
        firstPos c₁ < firstPos c₂ → (τFun c₁).val < (τFun c₂).val := by
      intro c₁ hc₁ c₂ hc₂ hlt
      simp only [τFun, dif_pos hc₁, dif_pos hc₂]
      refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        exact ⟨hd.1, lt_trans hd.2 hlt⟩
      · intro heq
        have hc1_in : c₁ ∈ (IFin m).filter (fun d => firstPos d < firstPos c₂) :=
          Finset.mem_filter.mpr ⟨hc₁, hlt⟩
        rw [← heq] at hc1_in
        exact lt_irrefl _ (Finset.mem_filter.mp hc1_in).2
    have hτ_inj : Function.Injective τFun := by
      intro c₁ c₂ heq
      by_cases hc₁ : c₁ ∈ IFin m <;> by_cases hc₂ : c₂ ∈ IFin m
      · by_contra hne
        have hfpne : firstPos c₁ ≠ firstPos c₂ := fun h => hne (hfirst_inj c₁ hc₁ c₂ hc₂ h)
        rcases lt_or_gt_of_ne hfpne with hlt | hgt
        · have := hτ_mono c₁ hc₁ c₂ hc₂ hlt; rw [heq] at this; exact lt_irrefl _ this
        · have := hτ_mono c₂ hc₂ c₁ hc₁ hgt; rw [heq] at this; exact lt_irrefl _ this
      · have h1 : (τFun c₁).val < m := by
          simp only [τFun, dif_pos hc₁]
          exact hrank_lt c₁ hc₁
        have h2 : m ≤ (τFun c₂).val := by
          simp only [τFun, dif_neg hc₂]
          simp only [IFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc₂
          exact hc₂
        rw [heq] at h1
        omega
      · have h1 : m ≤ (τFun c₁).val := by
          simp only [τFun, dif_neg hc₁]
          simp only [IFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc₁
          exact hc₁
        have h2 : (τFun c₂).val < m := by
          simp only [τFun, dif_pos hc₂]
          exact hrank_lt c₂ hc₂
        rw [heq] at h1
        omega
      · simp only [τFun, dif_neg hc₁, dif_neg hc₂] at heq
        exact heq
    let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
    have hτ_mem : τ ∈ PermM m := by
      simp only [PermM, Finset.mem_filter, Finset.mem_univ, true_and]
      intro c hc
      have hnot : c ∉ IFin m := by simp [IFin, not_lt.mpr hc]
      change τFun c = c
      simp [τFun, dif_neg hnot]
    let σ : Equiv.Perm (Fin 4) := τ⁻¹
    have hσ_mem : σ ∈ PermM m := by
      simp only [PermM, Finset.mem_filter, Finset.mem_univ, true_and] at hτ_mem ⊢
      intro c hc
      exact (τ.symm_apply_eq).mpr (hτ_mem c hc).symm
    let x := applyPerm τ y
    refine ⟨(σ, x), Finset.mem_product.mpr ⟨hσ_mem, ?_⟩, ?_⟩
    · simp only [GoodM, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨blockOK_all_applyPerm τ hy.1, ?_⟩, ?_⟩
      · intro i j v hv
        have hyij : y i j ∈ IFin m := hy.2 ▸ mem_img.mpr ⟨i, j, rfl⟩
        have hltm : (τ (y i j)).val < m := by
          have := (permM_maps_IFin hτ_mem).mpr hyij
          simpa [IFin] using this
        have hv_lt_m : v < m := lt_trans hv hltm
        let v' : Fin 4 := ⟨v, Nat.lt_of_lt_of_le hv_lt_m hm⟩
        have hv'_mem : v' ∈ IFin m := by simp [IFin, v', hv_lt_m]
        let d : Fin 4 := τ⁻¹ v'
        have hd_mem : d ∈ IFin m := (permM_maps_IFin hσ_mem).mpr hv'_mem
        have hτd : τ d = v' := τ.apply_symm_apply v'
        have hfp_lt : firstPos d < firstPos (y i j) := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · have hd_eq := hfirst_inj (y i j) hyij d hd_mem heq
            change v < (τ (y i j)).val at hv
            rw [hd_eq, hτd] at hv
            exact lt_irrefl _ hv
          · have := hτ_mono (y i j) hyij d hd_mem hlt
            change (τ (y i j)).val < (τ d).val at this
            rw [hτd] at this
            exact absurd (lt_trans hv this) (lt_irrefl _)
        have hfp_le : firstPos (y i j) ≤ 2 * i.val + j.val := by
          simp only [firstPos, dif_pos hyij]
          exact Nat.find_min' (hex (y i j) hyij) ⟨i, j, rfl, rfl⟩
        have hspec := Nat.find_spec (hex d hd_mem)
        rcases hspec with ⟨i', j', hp', hy'⟩
        have hfp_lt' : Nat.find (hex d hd_mem) < firstPos (y i j) := by
          simpa only [firstPos, dif_pos hd_mem] using hfp_lt
        have hp_lt : 2 * i'.val + j'.val < 2 * i.val + j.val := by omega
        refine ⟨i', j', (pos_lt_iff i' i j' j).mp hp_lt, ?_⟩
        simp only [x, applyPerm, hy', hτd, v']
      · rw [img_applyPerm, hy.2, permM_image_IFin hτ_mem]
    · funext i j
      simp [applyPerm, x, σ]

private lemma a_eq_sum_GoodM (n : ℕ) (hn : 1 ≤ n) :
    a n = (GoodM n 2).card + (GoodM n 3).card + (GoodM n 4).card := by
  classical
  have ha : a n = (Finset.univ.filter (fun x : Fin (n + 1) → Fin 2 → Fin 4 => Good x)).card := by
    rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [ha]
  let S := Finset.univ.filter (fun x : Fin (n + 1) → Fin 2 → Fin 4 => Good x)
  change S.card = (GoodM n 2).card + (GoodM n 3).card + (GoodM n 4).card
  have hdisj23 : Disjoint (GoodM n 2) (GoodM n 3) := by
    refine Finset.disjoint_left.mpr fun x h2 h3 => ?_
    simp only [GoodM, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
    have hcard : (IFin 2).card = (IFin 3).card := by rw [← h2.2, h3.2]
    rw [card_IFin (by omega), card_IFin (by omega)] at hcard
    omega
  have hdisj234 : Disjoint (GoodM n 2 ∪ GoodM n 3) (GoodM n 4) := by
    refine Finset.disjoint_left.mpr fun x h23 h4 => ?_
    simp only [Finset.mem_union, GoodM, Finset.mem_filter, Finset.mem_univ, true_and] at h23 h4
    rcases h23 with h2 | h3
    · have hcard : (IFin 2).card = (IFin 4).card := by rw [← h2.2, h4.2]
      rw [card_IFin (by omega), card_IFin (by omega)] at hcard
      omega
    · have hcard : (IFin 3).card = (IFin 4).card := by rw [← h3.2, h4.2]
      rw [card_IFin (by omega), card_IFin (by omega)] at hcard
      omega
  have hunion : S = (GoodM n 2 ∪ GoodM n 3) ∪ GoodM n 4 := by
    ext x
    simp only [S, Finset.mem_union, GoodM, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have himg := rowMajorNew_img_eq_IFin hx.2
      have hle4 : (img x).card ≤ 4 := by simpa using Finset.card_le_univ (img x)
      have hgt1 : ¬ (img x).card ≤ 1 := by
        intro hle1
        have hmem : x ∈ Exact n (img x) := by
          simp only [Exact, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hx.1, trivial⟩
        have hpos : 0 < (Exact n (img x)).card := Finset.card_pos.mpr ⟨x, hmem⟩
        have hzero := card_Exact_le_one hn hle1
        omega
      interval_cases h : (img x).card
      · exact Or.inl (Or.inl ⟨hx, himg⟩)
      · exact Or.inl (Or.inr ⟨hx, himg⟩)
      · exact Or.inr ⟨hx, himg⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  rw [hunion, Finset.card_union_of_disjoint hdisj234, Finset.card_union_of_disjoint hdisj23]

private lemma a_closed (n : ℕ) (hn : 1 ≤ n) :
    a n = 3 ^ (n - 1) * (2 * 5 ^ n + 3) := by
  have hp2 : (PermM 2).card = 2 := by decide
  have hp3 : (PermM 3).card = 6 := by decide
  have hp4 : (PermM 4).card = 24 := by decide
  have he2 : (Exact n (IFin 2)).card = 2 * (GoodM n 2).card := by
    rw [card_Exact_eq_mul_GoodM (by omega), hp2]
  have he3 : (Exact n (IFin 3)).card = 6 * (GoodM n 3).card := by
    rw [card_Exact_eq_mul_GoodM (by omega), hp3]
  have he4 : (Exact n (IFin 4)).card = 24 * (GoodM n 4).card := by
    rw [card_Exact_eq_mul_GoodM (by omega), hp4]
  have hI4 : IFin 4 = Finset.univ := by decide
  have hE2 : (Exact n (IFin 2)).card = 4 * 3 ^ n :=
    card_Exact_two hn (card_IFin (by omega))
  have hE4 : (Exact n (IFin 4)).card + 4 * (Exact n (IFin 3)).card + 24 * 3 ^ n = 16 * 15 ^ n := by
    rw [hI4]
    exact card_Exact_four hn
  have ha := a_eq_sum_GoodM n hn
  have h24 : 24 * a n = 16 * 15 ^ n + 24 * 3 ^ n := by
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h15 : 15 ^ (1 + k) = 15 * (3 ^ k * 5 ^ k) := by
    rw [pow_add, pow_one, show (15 : ℕ) = 3 * 5 by norm_num, mul_pow]
  have h3 : 3 ^ (1 + k) = 3 * 3 ^ k := by rw [pow_add, pow_one]
  have h5 : 5 ^ (1 + k) = 5 * 5 ^ k := by rw [pow_add, pow_one]
  have hsub : 1 + k - 1 = k := by omega
  rw [hsub]
  have hrhs : 24 * (3 ^ k * (2 * 5 ^ (1 + k) + 3)) = 16 * 15 ^ (1 + k) + 24 * 3 ^ (1 + k) := by
    rw [h15, h3, h5]
    ring
  omega

private lemma a_recurrence (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) = 18 * (a (n - 1) : ℤ) - 45 * (a (n - 2) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 := a_closed (3 + k) (by omega)
  have h1 := a_closed (3 + k - 1) (by omega)
  have h2 := a_closed (3 + k - 2) (by omega)
  rw [h0, h1, h2]
  have hs0 : 3 + k - 1 = k + 2 := by omega
  have hs1 : 3 + k - 1 - 1 = k + 1 := by omega
  have hs2 : 3 + k - 2 = k + 1 := by omega
  have hs3 : 3 + k - 2 - 1 = k := by omega
  have hs4 : 3 + k = k + 3 := by omega
  rw [hs1, hs3, hs0, hs2, hs4]
  push_cast
  ring

private lemma a_gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  let F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  let D : PowerSeries ℚ := (1 - 3 * PowerSeries.X) * (1 - 15 * PowerSeries.X)
  change F = (PowerSeries.X * (13 - 75 * PowerSeries.X)) * D⁻¹
  have hmul : F * D = PowerSeries.X * (13 - 75 * PowerSeries.X) := by
    have hD_eq : D = 1 - PowerSeries.C 18 * PowerSeries.X +
        PowerSeries.C 45 * PowerSeries.X ^ 2 := by
      simp only [D, map_ofNat]
      ring
    have hrhs_eq : (PowerSeries.X : PowerSeries ℚ) * (13 - 75 * PowerSeries.X) =
        PowerSeries.C 13 * PowerSeries.X - PowerSeries.C 75 * PowerSeries.X ^ 2 := by
      simp only [map_ofNat]
      ring
    rw [hD_eq, hrhs_eq]
    ext n
    have hcoeff_lhs : PowerSeries.coeff n (F * (1 - PowerSeries.C 18 * PowerSeries.X +
          PowerSeries.C 45 * PowerSeries.X ^ 2)) =
        PowerSeries.coeff n F - 18 * PowerSeries.coeff n (PowerSeries.X * F) +
        45 * PowerSeries.coeff n (PowerSeries.X * (PowerSeries.X * F)) := by
      have : F * (1 - PowerSeries.C 18 * PowerSeries.X + PowerSeries.C 45 * PowerSeries.X ^ 2) =
          F - PowerSeries.C 18 * (PowerSeries.X * F) +
          PowerSeries.C 45 * (PowerSeries.X * (PowerSeries.X * F)) := by ring
      rw [this]
      simp [map_add, map_sub, PowerSeries.coeff_C_mul]
    have hcoeff_rhs : PowerSeries.coeff n
        (PowerSeries.C (13 : ℚ) * PowerSeries.X - PowerSeries.C (75 : ℚ) * PowerSeries.X ^ 2) =
        (13 : ℚ) * PowerSeries.coeff n PowerSeries.X -
        (75 : ℚ) * PowerSeries.coeff n (PowerSeries.X ^ 2) := by
      rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    rw [hcoeff_lhs, hcoeff_rhs]
    rcases n with _ | _ | _ | k
    · simp [F]
    · have ha1 : a 1 = 13 := by rw [a_closed 1 (by omega)]; norm_num
      simp [F, ha1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    · have ha1 : a 1 = 13 := by rw [a_closed 1 (by omega)]; norm_num
      have ha2 : a 2 = 159 := by rw [a_closed 2 (by omega)]; norm_num
      simp [F, ha1, ha2, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      norm_num
    · have hrec := a_recurrence (k + 3) (by omega)
      have hrecQ : (a (k + 3) : ℚ) = 18 * (a (k + 2) : ℚ) - 45 * (a (k + 1) : ℚ) := by
        exact_mod_cast hrec
      simp [F, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      linarith
  have hinv : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by simp [D])
  calc F = F * (D * D⁻¹) := by rw [hinv, mul_one]
    _ = (F * D) * D⁻¹ := by rw [← mul_assoc]
    _ = (PowerSeries.X * (13 - 75 * PowerSeries.X)) * D⁻¹ := by rw [hmul]

end OMA.S_oeis_a205163

theorem OMA.solution : type_of% @OMA.S_oeis_a205163.main := by
  refine ⟨OMA.S_oeis_a205163.a_recurrence, OMA.S_oeis_a205163.a_gf, fun n hn => ?_⟩
  exact_mod_cast OMA.S_oeis_a205163.a_closed n hn
