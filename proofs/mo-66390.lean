import OMAStatements.S_mo_66390
import Mathlib

/-!
# Proof of MathOverflow 66390

Given `n > 0` and representations `S = ⋃ i, ⋂ j, X i j = ⋂ i, ⋃ j, Y i j` with
`X i j, Y i j ∈ Δ⁰_n` in Baire space `ℕ → ℕ`, we construct a single family `Z : ℕ → ℕ → Set (ℕ → ℕ)`
of `Δ⁰_n` sets satisfying both `S = ⋃ i, ⋂ j, Z i j` and `S = ⋂ i, ⋃ j, Z i j`.

The proof establishes for Baire space:
1. Closure of `IsSigma k` under `∅`, `univ`, binary intersection, and countable union;
2. Monotonicity `IsSigma k s → IsSigma (k + 1) s` (using clopen cylinder bases of `ℕ → ℕ` for `k = 0`)
   and `IsSigma k sᶜ → IsSigma (k + 1) s`;
3. The `Σ⁰_{k+1}` reduction property (hence `Π⁰_{k+1}` separation by `Δ⁰_{k+1}` sets);
4. Interlacing `Z m 0 := W m`, `Z m (2r + 1) := W m ∩ X m r`, `Z m (2r + 2) := W m ∪ Y m r`
   where `W m ∈ Δ⁰_n` separates `⋂ r, X m r` from `⋃ r, Y m r`.
-/

namespace OMA.P_mo_66390

open Set OMA.S_mo_66390

private lemma isSigma_closure {α : Type*} [TopologicalSpace α] :
    ∀ k : ℕ,
      IsSigma k (∅ : Set α) ∧
      IsSigma k (Set.univ : Set α) ∧
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∩ t)) ∧
      (∀ A : ℕ → Set α, (∀ i, IsSigma k (A i)) → IsSigma k (⋃ i, A i))
  | 0 => by
    refine ⟨isOpen_empty, isOpen_univ, ?_, ?_⟩
    · intro s t hs ht
      exact hs.inter ht
    · intro A hA
      exact isOpen_iUnion hA
  | k + 1 => by
    have ih := isSigma_closure (α := α) k
    have h_empty : IsSigma (k + 1) (∅ : Set α) := by
      refine ⟨fun _ => ∅, fun _ => ?_, (Set.iUnion_const (∅ : Set α)).symm⟩
      simpa using ih.2.1
    have h_univ : IsSigma (k + 1) (Set.univ : Set α) := by
      refine ⟨fun _ => Set.univ, fun _ => ?_, (Set.iUnion_const (Set.univ : Set α)).symm⟩
      simpa using ih.1
    have h_iUnion : ∀ A : ℕ → Set α, (∀ i, IsSigma (k + 1) (A i)) → IsSigma (k + 1) (⋃ i, A i) := by
      intro A hA
      choose C hC_sig hC_eq using hA
      rcases exists_surjective_nat (ℕ × ℕ) with ⟨e, he⟩
      refine ⟨fun m => C (e m).1 (e m).2, fun m => hC_sig (e m).1 (e m).2, ?_⟩
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        rw [hC_eq i, mem_iUnion] at hx
        rcases hx with ⟨j, hxj⟩
        rcases he (i, j) with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rw [hm]
        exact hxj
      · rintro ⟨m, hxm⟩
        refine ⟨(e m).1, ?_⟩
        rw [hC_eq (e m).1, mem_iUnion]
        exact ⟨(e m).2, hxm⟩
    have h_inter : ∀ s t : Set α, IsSigma (k + 1) s → IsSigma (k + 1) t → IsSigma (k + 1) (s ∩ t) := by
      intro s t hs ht
      rcases hs with ⟨A, hA, rfl⟩
      rcases ht with ⟨B, hB, rfl⟩
      rcases exists_surjective_nat (ℕ × ℕ) with ⟨e, he⟩
      refine ⟨fun m => A (e m).1 ∩ B (e m).2, fun m => ?_, ?_⟩
      · rw [compl_inter]
        let F : ℕ → Set α := fun r => if r = 0 then (A (e m).1)ᶜ else (B (e m).2)ᶜ
        have hF : (A (e m).1)ᶜ ∪ (B (e m).2)ᶜ = ⋃ r, F r := by
          ext x
          simp only [mem_union, mem_iUnion]
          constructor
          · rintro (hx | hx)
            · exact ⟨0, by simpa [F] using hx⟩
            · exact ⟨1, by simpa [F] using hx⟩
          · rintro ⟨r, hxr⟩
            by_cases hr : r = 0
            · left; simpa [F, hr] using hxr
            · right; simpa [F, hr] using hxr
        rw [hF]
        refine ih.2.2.2 F fun r => ?_
        by_cases hr : r = 0
        · simpa [F, hr] using hA (e m).1
        · simpa [F, hr] using hB (e m).2
      · ext x
        simp only [mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨⟨i, hxi⟩, ⟨j, hxj⟩⟩
          rcases he (i, j) with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [hm]
          exact ⟨hxi, hxj⟩
        · rintro ⟨m, hxm1, hxm2⟩
          exact ⟨⟨(e m).1, hxm1⟩, ⟨(e m).2, hxm2⟩⟩
    exact ⟨h_empty, h_univ, h_inter, h_iUnion⟩

private lemma isSigma_inter {α : Type*} [TopologicalSpace α] {k : ℕ} {s t : Set α}
    (hs : IsSigma k s) (ht : IsSigma k t) : IsSigma k (s ∩ t) :=
  (isSigma_closure (α := α) k).2.2.1 s t hs ht

private lemma isSigma_iUnion {α : Type*} [TopologicalSpace α] {k : ℕ} {A : ℕ → Set α}
    (hA : ∀ i, IsSigma k (A i)) : IsSigma k (⋃ i, A i) :=
  (isSigma_closure (α := α) k).2.2.2 A hA

private lemma isSigma_union {α : Type*} [TopologicalSpace α] {k : ℕ} {s t : Set α}
    (hs : IsSigma k s) (ht : IsSigma k t) : IsSigma k (s ∪ t) := by
  let F : ℕ → Set α := fun r => if r = 0 then s else t
  have h_eq : s ∪ t = ⋃ r, F r := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, by simpa [F] using hx⟩
      · exact ⟨1, by simpa [F] using hx⟩
    · rintro ⟨r, hxr⟩
      by_cases hr : r = 0
      · left; simpa [F, hr] using hxr
      · right; simpa [F, hr] using hxr
  rw [h_eq]
  refine isSigma_iUnion fun r => ?_
  by_cases hr : r = 0
  · simpa [F, hr] using hs
  · simpa [F, hr] using ht

private lemma isSigma_le_iInter {α : Type*} [TopologicalSpace α] {k : ℕ} {A : ℕ → Set α}
    (hA : ∀ i, IsSigma k (A i)) : ∀ m : ℕ, IsSigma k (⋂ j ≤ m, A j)
  | 0 => by
    have h_eq : (⋂ j ≤ (0 : ℕ), A j) = A 0 := by
      ext x
      simp only [mem_iInter]
      exact ⟨fun h => h 0 le_rfl, fun h j hj => (Nat.le_zero.1 hj) ▸ h⟩
    rw [h_eq]
    exact hA 0
  | m + 1 => by
    have h_eq : (⋂ j ≤ m + 1, A j) = (⋂ j ≤ m, A j) ∩ A (m + 1) := by
      ext x
      simp only [mem_inter_iff, mem_iInter]
      constructor
      · intro h
        exact ⟨fun j hj => h j (Nat.le_succ_of_le hj), h (m + 1) le_rfl⟩
      · rintro ⟨hm, hm1⟩ j hj
        rcases Nat.le_succ_iff_eq_or_le.1 hj with rfl | hj'
        · exact hm1
        · exact hm j hj'
    rw [h_eq]
    exact isSigma_inter (isSigma_le_iInter hA m) (hA (m + 1))

private lemma isSigma_lt_iInter {α : Type*} [TopologicalSpace α] {k : ℕ} {A : ℕ → Set α}
    (hA : ∀ i, IsSigma k (A i)) : ∀ m : ℕ, IsSigma k (⋂ j < m, A j)
  | 0 => by
    have h_eq : (⋂ j < (0 : ℕ), A j) = Set.univ := by
      ext x
      simp
    rw [h_eq]
    exact (isSigma_closure (α := α) k).2.1
  | m + 1 => by
    have h_eq : (⋂ j < m + 1, A j) = (⋂ j ≤ m, A j) := by
      ext x
      simp only [mem_iInter, Nat.lt_succ_iff]
    rw [h_eq]
    exact isSigma_le_iInter hA m

private def cyl (l : List ℕ) : Set (ℕ → ℕ) :=
  {x | ∀ i : Fin l.length, x i = l[i]}

private lemma cyl_isOpen (l : List ℕ) : IsOpen (cyl l) := by
  have h_eq : cyl l = ⋂ i : Fin l.length, (fun x : ℕ → ℕ => x i) ⁻¹' ({l[i]} : Set ℕ) := by
    ext x
    simp [cyl]
  rw [h_eq]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_discrete ({l[i]} : Set ℕ)).preimage (continuous_apply (i : ℕ))

private lemma cyl_isClosed (l : List ℕ) : IsClosed (cyl l) := by
  have h_eq : cyl l = ⋂ i : Fin l.length, (fun x : ℕ → ℕ => x i) ⁻¹' ({l[i]} : Set ℕ) := by
    ext x
    simp [cyl]
  rw [h_eq]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_discrete ({l[i]} : Set ℕ)).preimage (continuous_apply (i : ℕ))

private lemma open_subset_cyl {U : Set (ℕ → ℕ)} (hU : IsOpen U) {x : ℕ → ℕ} (hx : x ∈ U) :
    ∃ l : List ℕ, x ∈ cyl l ∧ cyl l ⊆ U := by
  rcases isOpen_pi_iff.1 hU x hx with ⟨I, u, hu, hsub⟩
  let N : ℕ := (I.sup id) + 1
  let l : List ℕ := List.ofFn (fun i : Fin N => x i)
  have hlen : l.length = N := List.length_ofFn
  refine ⟨l, ?_, ?_⟩
  · intro i
    have hget : l[i] = x i := by
      dsimp [l]
      rw [List.getElem_ofFn]
    rw [hget]
  · intro y hy
    apply hsub
    intro i hi
    have hi_le : i ≤ I.sup id := Finset.le_sup (f := id) hi
    have hi_lt : i < l.length := by
      rw [hlen]
      exact Nat.lt_succ_of_le hi_le
    have hyi : y i = l[(⟨i, hi_lt⟩ : Fin l.length)] := hy ⟨i, hi_lt⟩
    have hget : l[(⟨i, hi_lt⟩ : Fin l.length)] = x i := by
      dsimp [l]
      rw [List.getElem_ofFn]
    rw [hyi, hget]
    exact (hu i hi).2

private lemma open_eq_iUnion_clopen (U : Set (ℕ → ℕ)) (hU : IsOpen U) :
    ∃ C : ℕ → Set (ℕ → ℕ), (∀ i, IsOpen (C i) ∧ IsOpen (C i)ᶜ) ∧ U = ⋃ i, C i := by
  by_cases hne : U.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    rcases open_subset_cyl hU hx₀ with ⟨l₀, _, hl₀⟩
    let S : Set (List ℕ) := {l : List ℕ | cyl l ⊆ U}
    have hS_ne : S.Nonempty := ⟨l₀, hl₀⟩
    have hS_cnt : S.Countable := Set.to_countable S
    rcases hS_cnt.exists_surjective hS_ne with ⟨f, hf⟩
    refine ⟨fun i => cyl (f i).1, fun i => ⟨cyl_isOpen _, (cyl_isClosed _).isOpen_compl⟩, ?_⟩
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      rcases open_subset_cyl hU hx with ⟨l, hxl, hlU⟩
      rcases hf ⟨l, hlU⟩ with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [hi]
      exact hxl
    · rintro ⟨i, hxi⟩
      exact (f i).2 hxi
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => ∅, fun _ => ⟨isOpen_empty, by simp [isOpen_univ]⟩, ?_⟩
    simp [hne]

private lemma isSigma_of_isSigma_compl {α : Type*} [TopologicalSpace α] {k : ℕ} {s : Set α}
    (hs : IsSigma k sᶜ) : IsSigma (k + 1) s :=
  ⟨fun _ => s, fun _ => hs, (Set.iUnion_const s).symm⟩

private lemma isSigma_succ : ∀ {k : ℕ} {s : Set (ℕ → ℕ)}, IsSigma k s → IsSigma (k + 1) s
  | 0, s, hs => by
    rcases open_eq_iUnion_clopen s hs with ⟨C, hC, rfl⟩
    exact ⟨C, fun i => (hC i).2, rfl⟩
  | k + 1, s, hs => by
    rcases hs with ⟨A, hA, rfl⟩
    exact ⟨A, fun i => isSigma_succ (hA i), rfl⟩

private lemma isSigma_reduction :
    ∀ k : ℕ, ∀ s t : Set (ℕ → ℕ), IsSigma k s → IsSigma k t →
      ∃ s' t' : Set (ℕ → ℕ),
        IsSigma k s' ∧ IsSigma k t' ∧ s' ⊆ s ∧ t' ⊆ t ∧ Disjoint s' t' ∧ s' ∪ t' = s ∪ t := by
  intro k s t hs ht
  have hdecomp : ∃ C D : ℕ → Set (ℕ → ℕ),
      (∀ i, IsSigma k (C i)) ∧
      (∀ i, IsSigma k (D i)) ∧
      (∀ m, IsSigma k (⋂ j ≤ m, (D j)ᶜ)) ∧
      (∀ m, IsSigma k (⋂ j < m, (C j)ᶜ)) ∧
      s = ⋃ i, C i ∧ t = ⋃ i, D i := by
    cases k with
    | zero =>
      rcases open_eq_iUnion_clopen s hs with ⟨C, hC, rfl⟩
      rcases open_eq_iUnion_clopen t ht with ⟨D, hD, rfl⟩
      refine ⟨C, D, fun i => (hC i).1, fun i => (hD i).1, ?_, ?_, rfl, rfl⟩
      · exact fun m => isSigma_le_iInter (k := 0) (fun j => (hD j).2) m
      · exact fun m => isSigma_lt_iInter (k := 0) (fun j => (hC j).2) m
    | succ k' =>
      rcases hs with ⟨C, hC, rfl⟩
      rcases ht with ⟨D, hD, rfl⟩
      refine ⟨C, D, fun i => isSigma_of_isSigma_compl (hC i),
        fun i => isSigma_of_isSigma_compl (hD i), ?_, ?_, rfl, rfl⟩
      · exact fun m => isSigma_succ (isSigma_le_iInter hD m)
      · exact fun m => isSigma_succ (isSigma_lt_iInter hC m)
  rcases hdecomp with ⟨C, D, hC_sig, hD_sig, hDc_sig, hCc_sig, hs_eq, ht_eq⟩
  let s' : Set (ℕ → ℕ) := ⋃ i, C i ∩ ⋂ j ≤ i, (D j)ᶜ
  let t' : Set (ℕ → ℕ) := ⋃ i, D i ∩ ⋂ j < i, (C j)ᶜ
  refine ⟨s', t', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isSigma_iUnion fun i => isSigma_inter (hC_sig i) (hDc_sig i)
  · exact isSigma_iUnion fun i => isSigma_inter (hD_sig i) (hCc_sig i)
  · rw [hs_eq]
    intro x hx
    rw [mem_iUnion] at hx ⊢
    rcases hx with ⟨i, hiC, _⟩
    exact ⟨i, hiC⟩
  · rw [ht_eq]
    intro x hx
    rw [mem_iUnion] at hx ⊢
    rcases hx with ⟨i, hiD, _⟩
    exact ⟨i, hiD⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    rw [mem_iUnion] at hx1 hx2
    rcases hx1 with ⟨i, hiC, hiD⟩
    rcases hx2 with ⟨j, hjD, hjC⟩
    simp only [mem_iInter] at hiD hjC
    by_cases hij : i < j
    · exact (hjC i hij) hiC
    · exact (hiD j (by omega)) hjD
  · apply Subset.antisymm
    · rw [hs_eq, ht_eq]
      rintro x (hx | hx) <;> rw [mem_iUnion] at hx
      · rcases hx with ⟨i, hiC, _⟩
        left
        exact mem_iUnion.2 ⟨i, hiC⟩
      · rcases hx with ⟨i, hiD, _⟩
        right
        exact mem_iUnion.2 ⟨i, hiD⟩
    · intro x hx
      have hex : ∃ r : ℕ, x ∈ C r ∨ x ∈ D r := by
        rcases hx with hxs | hxt
        · rw [hs_eq, mem_iUnion] at hxs
          rcases hxs with ⟨r, hr⟩
          exact ⟨r, Or.inl hr⟩
        · rw [ht_eq, mem_iUnion] at hxt
          rcases hxt with ⟨r, hr⟩
          exact ⟨r, Or.inr hr⟩
      classical
      let r₀ : ℕ := Nat.find hex
      have hr₀_spec : x ∈ C r₀ ∨ x ∈ D r₀ := Nat.find_spec hex
      have hr₀_min : ∀ j < r₀, x ∉ C j ∧ x ∉ D j := by
        intro j hj
        have hnot := Nat.find_min hex hj
        exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
      by_cases hD : x ∈ D r₀
      · right
        refine mem_iUnion.2 ⟨r₀, hD, ?_⟩
        simp only [mem_iInter]
        intro j hj
        exact (hr₀_min j hj).1
      · have hC : x ∈ C r₀ := hr₀_spec.resolve_right hD
        left
        refine mem_iUnion.2 ⟨r₀, hC, ?_⟩
        simp only [mem_iInter]
        intro j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact (hr₀_min j hlt).2
        · exact hD

private lemma isDelta_sep {n : ℕ} (_hn : 0 < n) {A B : Set (ℕ → ℕ)}
    (hAB : A ⊆ B) (hA : IsSigma (n - 1) Aᶜ) (hB : IsSigma (n - 1) B) :
    ∃ W : Set (ℕ → ℕ), IsDelta n W ∧ A ⊆ W ∧ W ⊆ B := by
  rcases isSigma_reduction (n - 1) B Aᶜ hB hA with
    ⟨W, W', hW_sig, hW'_sig, hWB, hW'A, hdisj, hunion⟩
  have hBA_univ : B ∪ Aᶜ = Set.univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ A
    · exact Or.inl (hAB hx)
    · exact Or.inr hx
  rw [hBA_univ] at hunion
  have hWc_eq : Wᶜ = W' := by
    ext x
    constructor
    · intro hxW
      have hx : x ∈ W ∪ W' := hunion.symm ▸ mem_univ x
      exact hx.resolve_left hxW
    · intro hxW' hxW
      exact (Set.disjoint_left.1 hdisj hxW) hxW'
  refine ⟨W, ⟨hW_sig, ?_⟩, ?_, hWB⟩
  · rw [hWc_eq]
    exact hW'_sig
  · intro x hxA
    by_contra hxW
    have hxW' : x ∈ W' := hWc_eq ▸ hxW
    exact (hW'A hxW') hxA

private lemma isDelta_inter {n : ℕ} {s t : Set (ℕ → ℕ)}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∩ t) := by
  refine ⟨isSigma_inter hs.1 ht.1, ?_⟩
  rw [compl_inter]
  exact isSigma_union hs.2 ht.2

private lemma isDelta_union {n : ℕ} {s t : Set (ℕ → ℕ)}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∪ t) := by
  refine ⟨isSigma_union hs.1 ht.1, ?_⟩
  rw [compl_union]
  exact isSigma_inter hs.2 ht.2

private lemma main_proof :
    ∀ (n : ℕ), 0 < n →
    ∀ (S : Set (ℕ → ℕ)) (X Y : ℕ → ℕ → Set (ℕ → ℕ)),
      (∀ i j, IsDelta n (X i j)) →
      (∀ i j, IsDelta n (Y i j)) →
      S = (⋃ i, ⋂ j, X i j) →
      S = (⋂ i, ⋃ j, Y i j) →
      ∃ Z : ℕ → ℕ → Set (ℕ → ℕ),
        (∀ i j, IsDelta n (Z i j)) ∧
        S = (⋃ i, ⋂ j, Z i j) ∧ S = (⋂ i, ⋃ j, Z i j) := by
  intro n hn S X Y hX hY hSX hSY
  have hsep : ∀ m : ℕ, ∃ W : Set (ℕ → ℕ),
      IsDelta n W ∧ (⋂ j, X m j) ⊆ W ∧ W ⊆ (⋃ j, Y m j) := by
    intro m
    have hsub : (⋂ j, X m j) ⊆ (⋃ j, Y m j) := by
      intro x hx
      have hxS : x ∈ S := by
        rw [hSX]
        exact mem_iUnion.2 ⟨m, hx⟩
      rw [hSY, mem_iInter] at hxS
      exact hxS m
    have hAc : IsSigma (n - 1) (⋂ j, X m j)ᶜ := by
      rw [compl_iInter]
      exact isSigma_iUnion fun j => (hX m j).2
    have hB : IsSigma (n - 1) (⋃ j, Y m j) :=
      isSigma_iUnion fun j => (hY m j).1
    exact isDelta_sep hn hsub hAc hB
  choose W hW_delta hXW hWY using hsep
  let Z : ℕ → ℕ → Set (ℕ → ℕ) := fun m r =>
    if r = 0 then W m
    else if (r - 1) % 2 = 0 then W m ∩ X m ((r - 1) / 2)
    else W m ∪ Y m ((r - 1) / 2)
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro m r
    by_cases hr0 : r = 0
    · simp only [Z, hr0, ↓reduceIte]
      exact hW_delta m
    · by_cases hpar : (r - 1) % 2 = 0
      · simp only [Z, hr0, hpar, ↓reduceIte]
        exact isDelta_inter (hW_delta m) (hX m ((r - 1) / 2))
      · simp only [Z, hr0, hpar, ↓reduceIte]
        exact isDelta_union (hW_delta m) (hY m ((r - 1) / 2))
  · rw [hSX]
    congr 1
    ext m x
    simp only [mem_iInter]
    constructor
    · intro hx r
      have hxW : x ∈ W m := hXW m (mem_iInter.2 hx)
      by_cases hr0 : r = 0
      · simp only [Z, hr0, ↓reduceIte]
        exact hxW
      · by_cases hpar : (r - 1) % 2 = 0
        · simp only [Z, hr0, hpar, ↓reduceIte, mem_inter_iff]
          exact ⟨hxW, hx ((r - 1) / 2)⟩
        · simp only [Z, hr0, hpar, ↓reduceIte, mem_union]
          exact Or.inl hxW
    · intro hx j
      have h1 := hx (2 * j + 1)
      have hnz : 2 * j + 1 ≠ 0 := by omega
      have hmod : (2 * j + 1 - 1) % 2 = 0 := by omega
      have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
      simp only [Z, hnz, hmod, hdiv, ↓reduceIte, mem_inter_iff] at h1
      exact h1.2
  · rw [hSY]
    congr 1
    ext m x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hxj⟩
      refine ⟨2 * j + 2, ?_⟩
      have hnz : 2 * j + 2 ≠ 0 := by omega
      have hmod : (2 * j + 2 - 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j + 2 - 1) / 2 = j := by omega
      simp only [Z, hnz, hmod, hdiv, ↓reduceIte, mem_union]
      exact Or.inr hxj
    · rintro ⟨r, hxr⟩
      by_cases hr0 : r = 0
      · simp only [Z, hr0, ↓reduceIte] at hxr
        exact mem_iUnion.1 (hWY m hxr)
      · by_cases hpar : (r - 1) % 2 = 0
        · simp only [Z, hr0, hpar, ↓reduceIte, mem_inter_iff] at hxr
          exact mem_iUnion.1 (hWY m hxr.1)
        · simp only [Z, hr0, hpar, ↓reduceIte, mem_union] at hxr
          rcases hxr with hxW | hxY
          · exact mem_iUnion.1 (hWY m hxW)
          · exact ⟨(r - 1) / 2, hxY⟩

end OMA.P_mo_66390

/-- Affirmative proof of `OMA.S_mo_66390.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_66390.main := OMA.P_mo_66390.main_proof
