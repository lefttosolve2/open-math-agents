import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1

/-! Proof of Erdos86.erdos_86.R1.H2.R1.H2.R1.H2 via König's theorem in Q_m
and C4-free two-layer gluing in Q_{m+1}. -/

open Finset SimpleGraph
open scoped Classical

private def cubeEven (m : ℕ) (x : Fin m → Bool) : Prop :=
  (Finset.univ.filter fun i : Fin m => x i = true).card % 2 = 0

private lemma hypercube_adj_parity {m : ℕ} {u v : Fin m → Bool}
    (hadj : (hypercube m).Adj u v) : cubeEven m u ↔ ¬ cubeEven m v := by
  rw [hypercube_adj] at hadj
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hadj
  have hk_ne : u k ≠ v k := by
    have hmem : k ∈ Finset.univ.filter (fun i => u i ≠ v i) := by
      rw [hk]
      exact Finset.mem_singleton_self k
    exact (Finset.mem_filter.mp hmem).2
  have hother : ∀ i : Fin m, i ≠ k → u i = v i := by
    intro i hik
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j => u j ≠ v j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hk, Finset.mem_singleton] at hmem
    exact hik hmem
  let Su := Finset.univ.filter fun i : Fin m => u i = true
  let Sv := Finset.univ.filter fun i : Fin m => v i = true
  have herase : Su.erase k = Sv.erase k := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Su, Sv]
    constructor
    · rintro ⟨hik, hi⟩
      exact ⟨hik, (hother i hik).symm.trans hi⟩
    · rintro ⟨hik, hi⟩
      exact ⟨hik, (hother i hik).trans hi⟩
  have hcard : Su.card + 1 = Sv.card ∨ Sv.card + 1 = Su.card := by
    cases huk : u k <;> cases hvk : v k
    · exact False.elim (hk_ne (huk.trans hvk.symm))
    · left
      have hkN : k ∉ Su := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Su, huk]
        exact Bool.false_ne_true
      have hkS : k ∈ Sv := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩
      have h1 := Finset.card_erase_add_one hkS
      rw [← herase, Finset.erase_eq_of_notMem hkN] at h1
      omega
    · right
      have hkS : k ∈ Su := Finset.mem_filter.mpr ⟨Finset.mem_univ k, huk⟩
      have hkN : k ∉ Sv := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sv, hvk]
        exact Bool.false_ne_true
      have h1 := Finset.card_erase_add_one hkS
      rw [herase, Finset.erase_eq_of_notMem hkN] at h1
      omega
    · exact False.elim (hk_ne (huk.trans hvk.symm))
  dsimp only [Su, Sv] at hcard
  dsimp only [cubeEven]
  rcases hcard with h | h <;> omega

private lemma konig_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (p₁ p₂ : Finset V) (hdisj : Disjoint p₁ p₂)
    (hbip : ∀ u v, H.Adj u v → (u ∈ p₁ ∧ v ∈ p₂) ∨ (u ∈ p₂ ∧ v ∈ p₁)) :
    ∃ (C : Finset V) (M : Finset (V × V)),
      (∀ u v, H.Adj u v → u ∈ C ∨ v ∈ C) ∧
      (∀ e ∈ M, H.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Set V) ({f.1, f.2} : Set V)) ∧
      M.card = C.card := by
  let N : Finset V → Finset V := fun S => p₂.filter fun y => ∃ x ∈ S, H.Adj x y
  let defic : Finset V → ℤ := fun S => (S.card : ℤ) - (N S).card
  have hpow : p₁.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset p₁)⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := p₁.powerset.exists_max_image defic hpow
  have hS₀_sub : S₀ ⊆ p₁ := Finset.mem_powerset.mp hS₀_mem
  let A₁ := p₁ \ S₀
  let B₁ := p₂ \ N S₀
  let A₂ := N S₀
  let C := A₁ ∪ A₂
  have hA₁_sub : A₁ ⊆ p₁ := Finset.sdiff_subset
  have hA₂_sub : A₂ ⊆ p₂ := Finset.filter_subset _ p₂
  have hB₁_sub : B₁ ⊆ p₂ := Finset.sdiff_subset
  have hcov : ∀ u v, H.Adj u v → u ∈ C ∨ v ∈ C := by
    intro u v hadj
    rcases hbip u v hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · by_cases huS : u ∈ S₀
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, u, huS, hadj⟩))
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huS⟩))
    · by_cases hvS : v ∈ S₀
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hvS, hadj.symm⟩))
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩))
  let t₁ : A₁ → Finset V := fun x => B₁.filter (H.Adj x.1)
  have hhall₁ : ∀ s : Finset A₁, s.card ≤ (s.biUnion t₁).card := by
    intro s
    let X := s.image Subtype.val
    have hX_sub : X ⊆ A₁ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hXS_disj : Disjoint X S₀ :=
      Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hX_sub hx)).2
    have hNX_sub : N (X ∪ S₀) ⊆ N S₀ ∪ s.biUnion t₁ := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyp₂, x, hxXS, hadj⟩
      rcases Finset.mem_union.mp hxXS with hxX | hxS
      · by_cases hyN : y ∈ N S₀
        · exact Finset.mem_union_left _ hyN
        · rcases Finset.mem_image.mp hxX with ⟨a, ha, rfl⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyp₂, hyN⟩, hadj⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyp₂, x, hxS, hadj⟩)
    have hNX_card : (N (X ∪ S₀)).card ≤ (N S₀).card + (s.biUnion t₁).card :=
      (Finset.card_le_card hNX_sub).trans (Finset.card_union_le _ _)
    have hmax := hS₀_max (X ∪ S₀) (Finset.mem_powerset.mpr (Finset.union_subset (hX_sub.trans hA₁_sub) hS₀_sub))
    dsimp only [defic] at hmax
    have hUX_card : (X ∪ S₀).card = X.card + S₀.card := Finset.card_union_of_disjoint hXS_disj
    omega
  obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t₁).mp hhall₁
  let t₂ : A₂ → Finset V := fun y => S₀.filter (H.Adj y.1)
  have hhall₂ : ∀ s : Finset A₂, s.card ≤ (s.biUnion t₂).card := by
    intro s
    let Y := s.image Subtype.val
    let Z := s.biUnion t₂
    let S' := S₀ \ Z
    have hY_sub : Y ⊆ A₂ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      exact a.2
    have hY_card : Y.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hZ_sub : Z ⊆ S₀ := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨a, _, haz⟩
      exact (Finset.mem_filter.mp haz).1
    have hNS'_sub : N S' ⊆ N S₀ \ Y := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwp₂, x, hxS', hadj⟩
      have hxS₀ : x ∈ S₀ := (Finset.mem_sdiff.mp hxS').1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwp₂, x, hxS₀, hadj⟩, ?_⟩
      intro hwY
      rcases Finset.mem_image.mp hwY with ⟨a, ha, rfl⟩
      have hxZ : x ∈ Z := Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hxS₀, hadj.symm⟩⟩
      exact (Finset.mem_sdiff.mp hxS').2 hxZ
    have hNS'_add : (N S₀ \ Y).card + Y.card = (N S₀).card :=
      Finset.card_sdiff_add_card_eq_card hY_sub
    have hNS'_le : (N S').card ≤ (N S₀ \ Y).card := Finset.card_le_card hNS'_sub
    have hS'_add : S'.card + Z.card = S₀.card :=
      Finset.card_sdiff_add_card_eq_card hZ_sub
    dsimp only [Z] at hS'_add
    rw [hY_card] at hNS'_add
    have hmax := hS₀_max S' (Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hS₀_sub))
    dsimp only [defic] at hmax
    omega
  obtain ⟨f₂, hf₂_inj, hf₂_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t₂).mp hhall₂
  let M₁ : Finset (V × V) := A₁.attach.image fun x => (x.1, f₁ x)
  let M₂ : Finset (V × V) := A₂.attach.image fun y => (y.1, f₂ y)
  let M := M₁ ∪ M₂
  have hM₁_inj : Function.Injective (fun x : A₁ => (x.1, f₁ x)) := by
    intro x y h
    exact Subtype.ext (congrArg Prod.fst h)
  have hM₂_inj : Function.Injective (fun y : A₂ => (y.1, f₂ y)) := by
    intro x y h
    exact Subtype.ext (congrArg Prod.fst h)
  have hdisj₁₂ : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨y, _, hy⟩
    have hx : x.1 ∈ p₁ := hA₁_sub x.2
    have hy' : y.1 ∈ p₂ := hA₂_sub y.2
    have hxy : y.1 = x.1 := congrArg Prod.fst hy
    rw [← hxy] at hx
    exact (Finset.disjoint_left.mp hdisj hx) hy'
  refine ⟨C, M, hcov, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he₁ | he₂
    · rcases Finset.mem_image.mp he₁ with ⟨x, _, rfl⟩
      exact (Finset.mem_filter.mp (hf₁_mem x)).2
    · rcases Finset.mem_image.mp he₂ with ⟨y, _, rfl⟩
      exact (Finset.mem_filter.mp (hf₂_mem y)).2
  · intro e he f hf hne
    have hpart : ∀ {u : V}, u ∈ A₁ ∪ B₁ → u ∈ A₂ ∪ S₀ → False := by
      intro u hu₁ hu₂
      rcases Finset.mem_union.mp hu₁ with huA₁ | huB₁ <;>
        rcases Finset.mem_union.mp hu₂ with huA₂ | huS₀
      · exact (Finset.disjoint_left.mp hdisj (hA₁_sub huA₁)) (hA₂_sub huA₂)
      · exact (Finset.mem_sdiff.mp huA₁).2 huS₀
      · exact (Finset.mem_sdiff.mp huB₁).2 huA₂
      · exact (Finset.disjoint_left.mp hdisj (hS₀_sub huS₀)) (hB₁_sub huB₁)
    rw [Set.disjoint_left]
    intro v hve hvf
    rcases Finset.mem_union.mp he with he₁ | he₂ <;>
      rcases Finset.mem_union.mp hf with hf₁ | hf₂
    · rcases Finset.mem_image.mp he₁ with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hf₁ with ⟨y, _, rfl⟩
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      have hx₂ : f₁ x ∈ B₁ := (Finset.mem_filter.mp (hf₁_mem x)).1
      have hy₂ : f₁ y ∈ B₁ := (Finset.mem_filter.mp (hf₁_mem y)).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hve hvf
      rcases hve with rfl | rfl <;> rcases hvf with h1 | h1
      · exact hxy (Subtype.ext h1)
      · exact (Finset.disjoint_left.mp hdisj (hA₁_sub x.2)) (hB₁_sub (h1 ▸ hy₂))
      · exact (Finset.disjoint_left.mp hdisj (hA₁_sub y.2)) (hB₁_sub (h1.symm ▸ hx₂))
      · exact hxy (hf₁_inj h1)
    · rcases Finset.mem_image.mp he₁ with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨y, _, rfl⟩
      have hv₁ : v ∈ A₁ ∪ B₁ := by
        rcases hve with rfl | rfl
        · exact Finset.mem_union_left _ x.2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp (hf₁_mem x)).1
      have hv₂ : v ∈ A₂ ∪ S₀ := by
        rcases hvf with rfl | rfl
        · exact Finset.mem_union_left _ y.2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp (hf₂_mem y)).1
      exact hpart hv₁ hv₂
    · rcases Finset.mem_image.mp he₂ with ⟨y, _, rfl⟩
      rcases Finset.mem_image.mp hf₁ with ⟨x, _, rfl⟩
      have hv₁ : v ∈ A₁ ∪ B₁ := by
        rcases hvf with rfl | rfl
        · exact Finset.mem_union_left _ x.2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp (hf₁_mem x)).1
      have hv₂ : v ∈ A₂ ∪ S₀ := by
        rcases hve with rfl | rfl
        · exact Finset.mem_union_left _ y.2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp (hf₂_mem y)).1
      exact hpart hv₁ hv₂
    · rcases Finset.mem_image.mp he₂ with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨y, _, rfl⟩
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      have hx₂ : f₂ x ∈ S₀ := (Finset.mem_filter.mp (hf₂_mem x)).1
      have hy₂ : f₂ y ∈ S₀ := (Finset.mem_filter.mp (hf₂_mem y)).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hve hvf
      rcases hve with rfl | rfl <;> rcases hvf with h1 | h1
      · exact hxy (Subtype.ext h1)
      · exact (Finset.disjoint_left.mp hdisj (hS₀_sub (h1 ▸ hy₂))) (hA₂_sub x.2)
      · exact (Finset.disjoint_left.mp hdisj (hS₀_sub (h1.symm ▸ hx₂))) (hA₂_sub y.2)
      · exact hxy (hf₂_inj h1)
  · have hC_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr
      fun x hx₁ hx₂ => (Finset.disjoint_left.mp hdisj (hA₁_sub hx₁)) (hA₂_sub hx₂)
    rw [Finset.card_union_of_disjoint hdisj₁₂, Finset.card_union_of_disjoint hC_disj,
      Finset.card_image_of_injective _ hM₁_inj, Finset.card_image_of_injective _ hM₂_inj,
      Finset.card_attach, Finset.card_attach]

private def layerCons {m : ℕ} (b : Bool) (x : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cons (α := fun _ => Bool) b x

private lemma layerCons_zero {m : ℕ} (b : Bool) (x : Fin m → Bool) :
    layerCons b x 0 = b := by
  simp [layerCons]

private lemma tail_layerCons {m : ℕ} (b : Bool) (x : Fin m → Bool) :
    Fin.tail (layerCons b x) = x := by
  ext i
  simp [layerCons, Fin.tail]

private lemma layerCons_injective {m : ℕ} (b : Bool) :
    Function.Injective (layerCons (m := m) b) := by
  intro u v h
  rw [← tail_layerCons b u, ← tail_layerCons b v, h]

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with
  | _ x₁ x₂ =>
    induction b using Sym2.ind with
    | _ y₁ y₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hf h1, hf h2⟩
      · exact Or.inr ⟨hf h1, hf h2⟩

private lemma card_ne_fin_succ {m : ℕ} {u v : Fin (m + 1) → Bool} (h0 : u 0 = v 0) :
    (Finset.univ.filter fun i : Fin (m + 1) => u i ≠ v i).card =
      (Finset.univ.filter fun j : Fin m => Fin.tail u j ≠ Fin.tail v j).card := by
  have himg : (Finset.univ.filter fun i : Fin (m + 1) => u i ≠ v i) =
      (Finset.univ.filter fun j : Fin m => Fin.tail u j ≠ Fin.tail v j).image Fin.succ := by
    ext i
    cases i using Fin.cases with
    | zero => simp [h0]
    | succ j =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.tail]
      exact ⟨fun hj => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩,
        fun ⟨a, ha, hae⟩ => by
          rw [← Fin.succ_inj.mp hae]
          exact (Finset.mem_filter.mp ha).2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.succ_injective m)]

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1.H2 := by
  intro m B L R hL hR hL4 hR4 hbound
  let V := Fin m → Bool
  let H : SimpleGraph V := L ⊓ R
  let p₁ : Finset V := Finset.univ.filter (cubeEven m)
  let p₂ : Finset V := Finset.univ.filter fun x => ¬ cubeEven m x
  have hdisj : Disjoint p₁ p₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
    (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
  have hbip : ∀ u v, H.Adj u v → (u ∈ p₁ ∧ v ∈ p₂) ∨ (u ∈ p₂ ∧ v ∈ p₁) := by
    intro u v hadj
    have hflip := hypercube_adj_parity (hL hadj.1)
    by_cases hu : cubeEven m u
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun hv => (hflip.mp hu) hv⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by_contra fun hv => hu (hflip.mpr hv)⟩⟩
  obtain ⟨C, M, hcov, hMadj, hMdisj, hMC⟩ := konig_bipartite H p₁ p₂ hdisj hbip
  let G : SimpleGraph (Fin (m + 1) → Bool) :=
    { Adj := fun u v =>
        (u 0 = false ∧ v 0 = false ∧ L.Adj (Fin.tail u) (Fin.tail v)) ∨
        (u 0 = true ∧ v 0 = true ∧ R.Adj (Fin.tail u) (Fin.tail v)) ∨
        (u 0 ≠ v 0 ∧ Fin.tail u = Fin.tail v ∧ Fin.tail u ∉ C)
      symm.symm u v h := by
        rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h2, h1, h3.symm⟩
        · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h2 ▸ h3⟩)
      loopless.irrefl u h := by
        rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩
        · exact L.loopless.irrefl _ h3
        · exact R.loopless.irrefl _ h3
        · exact h1 rfl }
  have hG_cube : G ≤ hypercube (m + 1) := by
    intro u v hadj
    rw [hypercube_adj]
    rcases hadj with ⟨hu0, hv0, hLuv⟩ | ⟨hu0, hv0, hRuv⟩ | ⟨h0, htail, _⟩
    · rw [card_ne_fin_succ (hu0.trans hv0.symm)]
      exact (hypercube_adj).mp (hL hLuv)
    · rw [card_ne_fin_succ (hu0.trans hv0.symm)]
      exact (hypercube_adj).mp (hR hRuv)
    · have hsing : (Finset.univ.filter fun i : Fin (m + 1) => u i ≠ v i) = {0} := by
        ext i
        cases i using Fin.cases with
        | zero => simp [h0]
        | succ j => simp [show u j.succ = v j.succ from congrFun htail j]
      rw [hsing, Finset.card_singleton]
  have hG4 : ¬ cycleGraph 4 ⊑ G := by
    rintro ⟨φ⟩
    have h01 : G.Adj (φ 0) (φ 1) := φ.toHom.map_rel (by decide)
    have h12 : G.Adj (φ 1) (φ 2) := φ.toHom.map_rel (by decide)
    have h23 : G.Adj (φ 2) (φ 3) := φ.toHom.map_rel (by decide)
    have h30 : G.Adj (φ 3) (φ 0) := φ.toHom.map_rel (by decide)
    have eq_of_flip2 : ∀ {a b c : Fin 4}, a ≠ c →
        φ a 0 = φ c 0 → φ a 0 ≠ φ b 0 → φ b 0 ≠ φ c 0 →
        G.Adj (φ a) (φ b) → G.Adj (φ b) (φ c) → False := by
      intro a b c hac h0ac hab hbc hadj1 hadj2
      rcases hadj1 with ⟨ha0, hb0, _⟩ | ⟨ha0, hb0, _⟩ | ⟨_, ht1, _⟩
      · exact hab (ha0.trans hb0.symm)
      · exact hab (ha0.trans hb0.symm)
      · rcases hadj2 with ⟨hb0, hc0, _⟩ | ⟨hb0, hc0, _⟩ | ⟨_, ht2, _⟩
        · exact hbc (hb0.trans hc0.symm)
        · exact hbc (hb0.trans hc0.symm)
        · have heq : φ a = φ c := by
            ext i
            cases i using Fin.cases with
            | zero => exact h0ac
            | succ j => exact congrFun (ht1.trans ht2) j
          exact hac (φ.injective heq)
    have opp_contra : ∀ {a b c d : Fin 4},
        φ a 0 = φ b 0 → φ c 0 = φ d 0 → φ a 0 ≠ φ c 0 →
        G.Adj (φ a) (φ b) → G.Adj (φ b) (φ c) → G.Adj (φ c) (φ d) → G.Adj (φ d) (φ a) → False := by
      intro a b c d hab hcd hac h1 h2 h3 h4
      have hbc : φ b 0 ≠ φ c 0 := by rw [← hab]; exact hac
      have hda : φ d 0 ≠ φ a 0 := by rw [← hcd]; exact hac.symm
      rcases h2 with ⟨hb0, hc0, _⟩ | ⟨hb0, hc0, _⟩ | ⟨_, htbc, hnc1⟩
      · exact hbc (hb0.trans hc0.symm)
      · exact hbc (hb0.trans hc0.symm)
      · rcases h4 with ⟨hd0, ha0, _⟩ | ⟨hd0, ha0, _⟩ | ⟨_, htda, hnc2⟩
        · exact hda (hd0.trans ha0.symm)
        · exact hda (hd0.trans ha0.symm)
        · have hadjH : H.Adj (Fin.tail (φ a)) (Fin.tail (φ b)) := by
            cases ha0 : φ a 0 <;> cases hc0 : φ c 0
            · exact False.elim (hac (ha0.trans hc0.symm))
            · have hb0 : φ b 0 = false := hab.symm.trans ha0
              have hd0 : φ d 0 = true := hcd.symm.trans hc0
              have hLa : L.Adj (Fin.tail (φ a)) (Fin.tail (φ b)) := by
                rcases h1 with ⟨_, _, hl⟩ | ⟨haT, _, _⟩ | ⟨hneq, _, _⟩
                · exact hl
                · exact False.elim (Bool.false_ne_true (ha0.symm.trans haT))
                · exact False.elim (hneq hab)
              have hRa : R.Adj (Fin.tail (φ a)) (Fin.tail (φ b)) := by
                rcases h3 with ⟨hcF, _, _⟩ | ⟨_, _, hr⟩ | ⟨hneq, _, _⟩
                · exact False.elim (Bool.false_ne_true.symm (hc0.symm.trans hcF))
                · rw [← htbc, htda] at hr; exact hr.symm
                · exact False.elim (hneq hcd)
              exact ⟨hLa, hRa⟩
            · have hb0 : φ b 0 = true := hab.symm.trans ha0
              have hd0 : φ d 0 = false := hcd.symm.trans hc0
              have hRa : R.Adj (Fin.tail (φ a)) (Fin.tail (φ b)) := by
                rcases h1 with ⟨haF, _, _⟩ | ⟨_, _, hr⟩ | ⟨hneq, _, _⟩
                · exact False.elim (Bool.false_ne_true.symm (ha0.symm.trans haF))
                · exact hr
                · exact False.elim (hneq hab)
              have hLa : L.Adj (Fin.tail (φ a)) (Fin.tail (φ b)) := by
                rcases h3 with ⟨_, _, hl⟩ | ⟨hcT, _, _⟩ | ⟨hneq, _, _⟩
                · rw [← htbc, htda] at hl; exact hl.symm
                · exact False.elim (Bool.false_ne_true (hc0.symm.trans hcT))
                · exact False.elim (hneq hcd)
              exact ⟨hLa, hRa⟩
            · exact False.elim (hac (ha0.trans hc0.symm))
          rcases hcov _ _ hadjH with haC | hbC
          · exact hnc2 (htda.symm ▸ haC)
          · exact hnc1 (htbc ▸ hbC)
    cases hb0 : φ 0 0 <;> cases hb1 : φ 1 0 <;> cases hb2 : φ 2 0 <;> cases hb3 : φ 3 0
    · apply hL4
      refine ⟨⟨⟨fun i => Fin.tail (φ i), ?_⟩, ?_⟩⟩
      · intro i j hadj
        have hi0 : φ i 0 = false := by fin_cases i <;> assumption
        have hj0 : φ j 0 = false := by fin_cases j <;> assumption
        rcases φ.toHom.map_rel hadj with ⟨_, _, h⟩ | ⟨hiT, _, _⟩ | ⟨hne, _, _⟩
        · exact h
        · exact False.elim (Bool.false_ne_true (hi0.symm.trans hiT))
        · exact False.elim (hne (hi0.trans hj0.symm))
      · intro i j hij
        have hi0 : φ i 0 = false := by fin_cases i <;> assumption
        have hj0 : φ j 0 = false := by fin_cases j <;> assumption
        exact φ.injective (by
          ext idx
          cases idx using Fin.cases with
          | zero => exact hi0.trans hj0.symm
          | succ k => exact congrFun hij k)
    · exact eq_of_flip2 (by decide) (hb2.trans hb0.symm) (by rw [hb2, hb3]; decide) (by rw [hb3, hb0]; decide) h23 h30
    · exact eq_of_flip2 (by decide) (hb1.trans hb3.symm) (by rw [hb1, hb2]; decide) (by rw [hb2, hb3]; decide) h12 h23
    · exact opp_contra (hb0.trans hb1.symm) (hb2.trans hb3.symm) (by rw [hb0, hb2]; decide) h01 h12 h23 h30
    · exact eq_of_flip2 (by decide) (hb0.trans hb2.symm) (by rw [hb0, hb1]; decide) (by rw [hb1, hb2]; decide) h01 h12
    · exact eq_of_flip2 (by decide) (hb3.trans hb1.symm) (by rw [hb3, hb0]; decide) (by rw [hb0, hb1]; decide) h30 h01
    · exact opp_contra (hb1.trans hb2.symm) (hb3.trans hb0.symm) (by rw [hb1, hb3]; decide) h12 h23 h30 h01
    · exact eq_of_flip2 (by decide) (hb3.trans hb1.symm) (by rw [hb3, hb0]; decide) (by rw [hb0, hb1]; decide) h30 h01
    · exact eq_of_flip2 (by decide) (hb3.trans hb1.symm) (by rw [hb3, hb0]; decide) (by rw [hb0, hb1]; decide) h30 h01
    · exact opp_contra (hb1.trans hb2.symm) (hb3.trans hb0.symm) (by rw [hb1, hb3]; decide) h12 h23 h30 h01
    · exact eq_of_flip2 (by decide) (hb3.trans hb1.symm) (by rw [hb3, hb0]; decide) (by rw [hb0, hb1]; decide) h30 h01
    · exact eq_of_flip2 (by decide) (hb0.trans hb2.symm) (by rw [hb0, hb1]; decide) (by rw [hb1, hb2]; decide) h01 h12
    · exact opp_contra (hb0.trans hb1.symm) (hb2.trans hb3.symm) (by rw [hb0, hb2]; decide) h01 h12 h23 h30
    · exact eq_of_flip2 (by decide) (hb1.trans hb3.symm) (by rw [hb1, hb2]; decide) (by rw [hb2, hb3]; decide) h12 h23
    · exact eq_of_flip2 (by decide) (hb2.trans hb0.symm) (by rw [hb2, hb3]; decide) (by rw [hb3, hb0]; decide) h23 h30
    · apply hR4
      refine ⟨⟨⟨fun i => Fin.tail (φ i), ?_⟩, ?_⟩⟩
      · intro i j hadj
        have hi0 : φ i 0 = true := by fin_cases i <;> assumption
        have hj0 : φ j 0 = true := by fin_cases j <;> assumption
        rcases φ.toHom.map_rel hadj with ⟨hiF, _, _⟩ | ⟨_, _, h⟩ | ⟨hne, _, _⟩
        · exact False.elim (Bool.false_ne_true.symm (hi0.symm.trans hiF))
        · exact h
        · exact False.elim (hne (hi0.trans hj0.symm))
      · intro i j hij
        have hi0 : φ i 0 = true := by fin_cases i <;> assumption
        have hj0 : φ j 0 = true := by fin_cases j <;> assumption
        exact φ.injective (by
          ext idx
          cases idx using Fin.cases with
          | zero => exact hi0.trans hj0.symm
          | succ k => exact congrFun hij k)
  have hGB : G.edgeFinset.card ≤ B := by
    have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext e
      exact SimpleGraph.mem_edgeFinset.symm
    exact hnc ▸ hbound G hG_cube hG4
  let E_L := L.edgeFinset.image (Sym2.map (layerCons false))
  let E_R := R.edgeFinset.image (Sym2.map (layerCons true))
  let E_V := (Finset.univ \ C).image fun x : V => s(layerCons false x, layerCons true x)
  have hEL_sub : E_L ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he₀ ⊢
      exact Or.inl ⟨layerCons_zero false x, layerCons_zero false y,
        by simpa [tail_layerCons] using he₀⟩
  have hER_sub : E_R ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he₀ ⊢
      exact Or.inr (Or.inl ⟨layerCons_zero true x, layerCons_zero true y,
        by simpa [tail_layerCons] using he₀⟩)
  have hEV_sub : E_V ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
    · rw [layerCons_zero, layerCons_zero]; exact Bool.false_ne_true
    · rw [tail_layerCons, tail_layerCons]
    · rw [tail_layerCons]; exact (Finset.mem_sdiff.mp hx).2
  have hV_inj : Function.Injective fun x : V => s(layerCons false x, layerCons true x) := by
    intro x y h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · simpa [tail_layerCons] using congrArg Fin.tail h1
    · have hz := congrFun h1 0
      rw [layerCons_zero, layerCons_zero] at hz
      exact False.elim (Bool.false_ne_true hz)
  have hLR_disj : Disjoint E_L E_R := by
    rw [Finset.disjoint_left]
    intro e heL heR
    rcases Finset.mem_image.mp heL with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp heR with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          · have hz := congrFun h1 0
            rw [layerCons_zero, layerCons_zero] at hz
            exact absurd hz (by decide)
  have hLV_disj : Disjoint E_L E_V := by
    rw [Finset.disjoint_left]
    intro e heL heV
    rcases Finset.mem_image.mp heL with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp heV with ⟨x, _, heq⟩
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        · have hz := congrFun h2 0
          rw [layerCons_zero, layerCons_zero] at hz
          exact absurd hz (by decide)
  have hRV_disj : Disjoint E_R E_V := by
    rw [Finset.disjoint_left]
    intro e heR heV
    rcases Finset.mem_image.mp heR with ⟨e₂, _, rfl⟩
    rcases Finset.mem_image.mp heV with ⟨x, _, heq⟩
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · have hz := congrFun h1 0
          rw [layerCons_zero, layerCons_zero] at hz
          exact absurd hz (by decide)
  have hsum_le : E_L.card + E_R.card + E_V.card ≤ G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hLR_disj,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hLV_disj, hRV_disj⟩)]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hEL_sub hER_sub) hEV_sub)
  have hEL_card : E_L.card = L.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ (sym2_map_injective (layerCons_injective false)),
      ← Set.ncard_coe_finset]
    congr 1
    ext e
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
  have hER_card : E_R.card = R.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ (sym2_map_injective (layerCons_injective true)),
      ← Set.ncard_coe_finset]
    congr 1
    ext e
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
  have hV_card_univ : (Finset.univ : Finset V).card = 2 ^ m := by
    simp [V]
  have hEV_add : E_V.card + C.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hV_inj,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C), hV_card_univ]
  have hnat : L.edgeSet.ncard + R.edgeSet.ncard + 2 ^ m ≤ B + M.card := by
    omega
  refine ⟨M, hMadj, hMdisj, ?_⟩
  exact_mod_cast hnat
