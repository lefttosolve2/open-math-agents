import OMAStatements.S_mo_207694
import Mathlib

namespace OMA.S_mo_207694

private lemma diagram_symm {A B : Type*} [LT A] [LT B] {n : ℕ}
    {a : Fin n → A} {b : Fin n → B} (h : Diagram a b) : Diagram b a :=
  fun i j => (h i j).symm

private lemma diagram_refl {A : Type*} [LT A] {n : ℕ} (a : Fin n → A) : Diagram a a :=
  fun _ _ => Iff.rfl

private lemma diagram_snoc {A B : Type*} [LinearOrder A] [LinearOrder B] {n : ℕ}
    {a : Fin n → A} {b : Fin n → B} {x : A} {y : B}
    (hab : Diagram a b)
    (h1 : ∀ i, a i < x ↔ b i < y)
    (h2 : ∀ i, x < a i ↔ y < b i) :
    Diagram (Fin.snoc a x) (Fin.snoc b y) := by
  intro i j
  refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
  · simp [Fin.snoc_last]
  · intro j
    simp [Fin.snoc_last, Fin.snoc_castSucc, h2 j]
  · intro i
    simp [Fin.snoc_last, Fin.snoc_castSucc, h1 i]
  · intro i j
    simp [Fin.snoc_castSucc, hab j i]

private lemma part1 {A B : Type*} [LinearOrder A] [LinearOrder B]
    [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) (hab : Diagram a b) (x : A) :
    ∃ y, Diagram (Fin.snoc a x) (Fin.snoc b y) := by
  by_cases hex : ∃ i : Fin n, a i = x
  · obtain ⟨i0, hi0⟩ := hex
    refine ⟨b i0, diagram_snoc hab ?_ ?_⟩
    · intro i
      rw [← hi0]
      exact hab i i0
    · intro i
      rw [← hi0]
      exact hab i0 i
  · push Not at hex
    let L : Finset (Fin n) := Finset.univ.filter (fun i => a i < x)
    let R : Finset (Fin n) := Finset.univ.filter (fun i => x < a i)
    have hLR : ∀ i : Fin n, i ∈ L ∨ i ∈ R := by
      intro i
      rcases lt_trichotomy (a i) x with h | h | h
      · exact Or.inl (by simp [L, h])
      · exact (hex i h).elim
      · exact Or.inr (by simp [R, h])
    have hlt_LR : ∀ i ∈ L, ∀ j ∈ R, b i < b j := by
      intro i hi j hj
      have hi' : a i < x := (Finset.mem_filter.mp hi).2
      have hj' : x < a j := (Finset.mem_filter.mp hj).2
      exact (hab i j).mp (lt_trans hi' hj')
    by_cases hL : L.Nonempty
    · obtain ⟨i0, hi0L, hi0max⟩ := Finset.exists_max_image L b hL
      by_cases hR : R.Nonempty
      · obtain ⟨j0, hj0R, hj0min⟩ := Finset.exists_min_image R b hR
        obtain ⟨y, hly, hyr⟩ := exists_between (hlt_LR i0 hi0L j0 hj0R)
        refine ⟨y, diagram_snoc hab ?_ ?_⟩
        · intro i
          rcases hLR i with hi | hi
          · have h1 : a i < x := (Finset.mem_filter.mp hi).2
            have h2 : b i < y := lt_of_le_of_lt (hi0max i hi) hly
            exact iff_of_true h1 h2
          · have h1 : ¬ a i < x := not_lt.mpr (le_of_lt (Finset.mem_filter.mp hi).2)
            have h2 : ¬ b i < y := not_lt.mpr (le_of_lt (lt_of_lt_of_le hyr (hj0min i hi)))
            exact iff_of_false h1 h2
        · intro i
          rcases hLR i with hi | hi
          · have h1 : ¬ x < a i := not_lt.mpr (le_of_lt (Finset.mem_filter.mp hi).2)
            have h2 : ¬ y < b i := not_lt.mpr (le_of_lt (lt_of_le_of_lt (hi0max i hi) hly))
            exact iff_of_false h1 h2
          · have h1 : x < a i := (Finset.mem_filter.mp hi).2
            have h2 : y < b i := lt_of_lt_of_le hyr (hj0min i hi)
            exact iff_of_true h1 h2
      · obtain ⟨y, hly⟩ := exists_gt (b i0)
        have hallL : ∀ i : Fin n, i ∈ L := fun i =>
          (hLR i).resolve_right (fun hi => hR ⟨i, hi⟩)
        refine ⟨y, diagram_snoc hab ?_ ?_⟩
        · intro i
          have hi := hallL i
          exact iff_of_true (Finset.mem_filter.mp hi).2 (lt_of_le_of_lt (hi0max i hi) hly)
        · intro i
          have hi := hallL i
          exact iff_of_false (not_lt.mpr (le_of_lt (Finset.mem_filter.mp hi).2))
            (not_lt.mpr (le_of_lt (lt_of_le_of_lt (hi0max i hi) hly)))
    · by_cases hR : R.Nonempty
      · obtain ⟨j0, hj0R, hj0min⟩ := Finset.exists_min_image R b hR
        obtain ⟨y, hyr⟩ := exists_lt (b j0)
        have hallR : ∀ i : Fin n, i ∈ R := fun i =>
          (hLR i).resolve_left (fun hi => hL ⟨i, hi⟩)
        refine ⟨y, diagram_snoc hab ?_ ?_⟩
        · intro i
          have hi := hallR i
          exact iff_of_false (not_lt.mpr (le_of_lt (Finset.mem_filter.mp hi).2))
            (not_lt.mpr (le_of_lt (lt_of_lt_of_le hyr (hj0min i hi))))
        · intro i
          have hi := hallR i
          exact iff_of_true (Finset.mem_filter.mp hi).2 (lt_of_lt_of_le hyr (hj0min i hi))
      · obtain ⟨y⟩ := ‹Nonempty B›
        refine ⟨y, diagram_snoc hab ?_ ?_⟩
        · intro i
          rcases hLR i with hi | hi
          · exact (hL ⟨i, hi⟩).elim
          · exact (hR ⟨i, hi⟩).elim
        · intro i
          rcases hLR i with hi | hi
          · exact (hL ⟨i, hi⟩).elim
          · exact (hR ⟨i, hi⟩).elim

private lemma part2 {A B : Type*} [LinearOrder A] [LinearOrder B]
    [DenselyOrdered A] [DenselyOrdered B] [NoMinOrder A] [NoMaxOrder A]
    [NoMinOrder B] [NoMaxOrder B] [Nonempty A] [Nonempty B]
    {n : ℕ} (f : Form n) :
    ∀ (a : Fin n → A) (b : Fin n → B), Diagram a b → (Holds f a ↔ Holds f b) := by
  induction f with
  | lt i j =>
    intro a b hab
    exact hab i j
  | neg f ih =>
    intro a b hab
    exact not_congr (ih a b hab)
  | allOf f ih =>
    intro a b hab
    exact forall_congr' (fun k => ih k a b hab)
  | ex f ih =>
    intro a b hab
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hxy⟩ := part1 a b hab x
      exact ⟨y, (ih (Fin.snoc a x) (Fin.snoc b y) hxy).mp hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, hyx⟩ := part1 b a (diagram_symm hab) y
      exact ⟨x, (ih (Fin.snoc a x) (Fin.snoc b y) (diagram_symm hyx)).mpr hy⟩

private lemma part3 {A : Type*} [LinearOrder A] [DenselyOrdered A]
    [NoMinOrder A] [NoMaxOrder A] [Nonempty A]
    {n : ℕ} (f : Form (n + 1)) (a : Fin n → A) :
    ∃ c : Finset (Set A), (∀ s ∈ c, Piece s) ∧ {x | Holds f (Fin.snoc a x)} = ⋃ s ∈ c, s := by
  classical
  let S : Set A := {x | Holds f (Fin.snoc a x)}
  let P : Finset A := Finset.univ.image a
  let OptP : Finset (Option A) := insert none (P.image some)
  let mkInt : Option A × Option A → Set A :=
    fun lr => {x | (∀ u ∈ lr.1, u < x) ∧ (∀ v ∈ lr.2, x < v)}
  let AllPieces : Finset (Set A) :=
    P.image (fun p => ({p} : Set A)) ∪ (OptP ×ˢ OptP).image mkInt
  let c : Finset (Set A) := AllPieces.filter (fun s => s ⊆ S)
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    have hsA : s ∈ AllPieces := (Finset.mem_filter.mp hs).1
    rcases Finset.mem_union.mp hsA with hs1 | hs2
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs1
      exact Or.inl ⟨p, rfl⟩
    · obtain ⟨⟨l, r⟩, _, rfl⟩ := Finset.mem_image.mp hs2
      exact Or.inr ⟨l, r, rfl⟩
  · apply Set.Subset.antisymm
    · intro x hx
      by_cases hxP : x ∈ P
      · refine Set.mem_iUnion₂.mpr ⟨({x} : Set A), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxP, rfl⟩), ?_⟩
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact hx
      · let Plt : Finset A := P.filter (fun p => p < x)
        let Pgt : Finset A := P.filter (fun p => x < p)
        let l : Option A := if h : Plt.Nonempty then some (Plt.max' h) else none
        let r : Option A := if h : Pgt.Nonempty then some (Pgt.min' h) else none
        have hlOpt : l ∈ OptP := by
          dsimp only [l, OptP]
          split_ifs with h
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨Plt.max' h, (Finset.mem_filter.mp (Finset.max'_mem Plt h)).1, rfl⟩)
          · exact Finset.mem_insert_self _ _
        have hrOpt : r ∈ OptP := by
          dsimp only [r, OptP]
          split_ifs with h
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨Pgt.min' h, (Finset.mem_filter.mp (Finset.min'_mem Pgt h)).1, rfl⟩)
          · exact Finset.mem_insert_self _ _
        have hxI : x ∈ mkInt (l, r) := by
          refine ⟨?_, ?_⟩
          · intro u hu
            dsimp only [l] at hu
            split_ifs at hu with h
            · rw [← Option.mem_some_iff.mp hu]
              exact (Finset.mem_filter.mp (Finset.max'_mem Plt h)).2
            · simp at hu
          · intro v hv
            dsimp only [r] at hv
            split_ifs at hv with h
            · rw [← Option.mem_some_iff.mp hv]
              exact (Finset.mem_filter.mp (Finset.min'_mem Pgt h)).2
            · simp at hv
        have hIsub : mkInt (l, r) ⊆ S := by
          intro y hy
          have hdiag : Diagram (Fin.snoc a x) (Fin.snoc a y) := by
            refine diagram_snoc (diagram_refl a) ?_ ?_
            · intro i
              have haiP : a i ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
              have hne : a i ≠ x := fun h => hxP (h ▸ haiP)
              rcases lt_trichotomy (a i) x with hlt | heq | hgt
              · have hmem : a i ∈ Plt := Finset.mem_filter.mpr ⟨haiP, hlt⟩
                have hneL : Plt.Nonempty := ⟨a i, hmem⟩
                have hle : a i ≤ Plt.max' hneL := Finset.le_max' Plt (a i) hmem
                have hm_lt_y : Plt.max' hneL < y := hy.1 (Plt.max' hneL) (by simp [l, hneL])
                exact iff_of_true hlt (lt_of_le_of_lt hle hm_lt_y)
              · exact (hne heq).elim
              · have hmem : a i ∈ Pgt := Finset.mem_filter.mpr ⟨haiP, hgt⟩
                have hneR : Pgt.Nonempty := ⟨a i, hmem⟩
                have hle : Pgt.min' hneR ≤ a i := Finset.min'_le Pgt (a i) hmem
                have hy_lt_m : y < Pgt.min' hneR := hy.2 (Pgt.min' hneR) (by simp [r, hneR])
                exact iff_of_false (not_lt.mpr (le_of_lt hgt))
                  (not_lt.mpr (le_of_lt (lt_of_lt_of_le hy_lt_m hle)))
            · intro i
              have haiP : a i ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
              have hne : a i ≠ x := fun h => hxP (h ▸ haiP)
              rcases lt_trichotomy (a i) x with hlt | heq | hgt
              · have hmem : a i ∈ Plt := Finset.mem_filter.mpr ⟨haiP, hlt⟩
                have hneL : Plt.Nonempty := ⟨a i, hmem⟩
                have hle : a i ≤ Plt.max' hneL := Finset.le_max' Plt (a i) hmem
                have hm_lt_y : Plt.max' hneL < y := hy.1 (Plt.max' hneL) (by simp [l, hneL])
                exact iff_of_false (not_lt.mpr (le_of_lt hlt))
                  (not_lt.mpr (le_of_lt (lt_of_le_of_lt hle hm_lt_y)))
              · exact (hne heq).elim
              · have hmem : a i ∈ Pgt := Finset.mem_filter.mpr ⟨haiP, hgt⟩
                have hneR : Pgt.Nonempty := ⟨a i, hmem⟩
                have hle : Pgt.min' hneR ≤ a i := Finset.min'_le Pgt (a i) hmem
                have hy_lt_m : y < Pgt.min' hneR := hy.2 (Pgt.min' hneR) (by simp [r, hneR])
                exact iff_of_true hgt (lt_of_lt_of_le hy_lt_m hle)
          exact (part2 f (Fin.snoc a x) (Fin.snoc a y) hdiag).mp hx
        refine Set.mem_iUnion₂.mpr ⟨mkInt (l, r), ?_, hxI⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(l, r), Finset.mem_product.mpr ⟨hlOpt, hrOpt⟩, rfl⟩), hIsub⟩
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hs).2 hxs

end OMA.S_mo_207694

theorem OMA.solution : type_of% @OMA.S_mo_207694.main :=
  ⟨fun a b hab x => OMA.S_mo_207694.part1 a b hab x,
   fun f a b hab => OMA.S_mo_207694.part2 f a b hab,
   fun f a => OMA.S_mo_207694.part3 f a⟩
