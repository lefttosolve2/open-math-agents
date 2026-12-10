import OMAReductions.R_Erdos107_erdos_107_R1_H1_R4

/-! A supporting-edge sampling certificate for convex polygons. -/

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

-- The boundary lemma is from @zarnab222-dev's reduction Erdos107.erdos_107.R1.H1.R1.
private theorem boundary_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E →ₗ[ℝ] ℝ) (S : Set E) (u v : E) (hne : u ≠ v) (tie : F u = F v)
    (above : ∀ t ∈ S, t ≠ u → t ≠ v → F u < F t) :
    u ∉ convexHull ℝ (S \ {u}) := by
  let T := {t : E | F u < F t ∨ t = v}
  have cv : Convex ℝ T := by
    intro p hp q hq α β hα hβ hsum
    change F u < F p ∨ p = v at hp
    change F u < F q ∨ q = v at hq
    change F u < F (α • p + β • q) ∨ α • p + β • q = v
    rcases eq_or_lt_of_le hα with he | hα'
    · have ht : β=1 := by linarith
      simpa [← he, ht] using hq
    rcases eq_or_lt_of_le hβ with he | hβ'
    · have ht : α=1 := by linarith
      simpa [← he, ht] using hp
    have iden : α*F u + β*F u = F u := by rw [← add_mul,hsum,one_mul]
    simp only [map_add,map_smul,smul_eq_mul]
    rcases hp with hp | rfl <;> rcases hq with hq | rfl
    · exact Or.inl (by linarith [mul_lt_mul_of_pos_left hp hα', mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hp hα'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inr (by rw [← add_smul,hsum,one_smul])
  have sub : S \ {u} ⊆ T := by
    intro t ht
    by_cases h : t=v
    · exact Or.inr h
    · exact Or.inl (above t ht.1 ht.2 h)
  intro h
  exact (convexHull_min sub cv h).elim (lt_irrefl _) hne



private theorem sample_polygon (X S : Finset ℝ²) (hSX : S ⊆ X) (n : ℕ)
    (edges : Finset (ℝ² × ℝ²))
    (hs : ∀ e ∈ edges, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧
      ∀ w ∈ S, w ≠ e.1 → w ≠ e.2 →
        0 < (e.2 0 - e.1 0) * (w 1 - e.1 1) - (e.2 1 - e.1 1) * (w 0 - e.1 0))
    (hcount : n ≤ edges.card) : HasConvexNGon n X := by
  classical
  have inj : Set.InjOn Prod.fst (edges : Set (ℝ² × ℝ²)) := by
    rintro ⟨u,v⟩ he ⟨u',w⟩ he' (rfl : u = u')
    by_contra hn
    have hvw : v ≠ w := by intro h; cases h; exact hn rfl
    obtain ⟨_, hv, huv, h1⟩ := hs _ he
    obtain ⟨_, hw, huw, h2⟩ := hs _ he'
    have h := h1 w hw (Ne.symm huw) hvw.symm
    have h' := h2 v hv (Ne.symm huv) hvw
    dsimp at h h'
    nlinarith
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq
    (s := edges.image Prod.fst) (n := n) (by simpa only [card_image_of_injOn inj] using hcount)
  have hTS : T ⊆ S := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := mem_image.mp (hT hu)
    exact (hs e he).1
  refine ⟨T, hcard, fun _ h => hSX (hTS h), ?_⟩
  intro u hu
  obtain ⟨⟨a,b⟩, he, rfl⟩ := mem_image.mp (hT hu)
  obtain ⟨_, _, hab, hleft⟩ := hs _ he
  let x : ℝ² →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  let y : ℝ² →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  let F := (b 0 - a 0) • y - (b 1 - a 1) • x
  have val (w : ℝ²) : F w - F a =
      (b 0 - a 0) * (w 1 - a 1) - (b 1 - a 1) * (w 0 - a 0) := by
    change (b 0-a 0)*w 1-(b 1-a 1)*w 0-((b 0-a 0)*a 1-(b 1-a 1)*a 0) = _
    ring
  apply boundary_extreme F T a b hab
  · linarith [val b, mul_comm (b 0-a 0) (b 1-a 1)]
  · intro w hw hwa hwb
    have hp := hleft w (hTS hw) hwa hwb
    dsimp at hp
    linarith [val w]

/-- Count samples of size k+2 containing a given pair with all other points on its left. -/
private theorem sample_count {P : Type*} [DecidableEq P]
    (X L : Finset P) (u v : P) (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v)
    (hLX : L ⊆ X) (huL : u ∉ L) (hvL : v ∉ L) (k : ℕ) :
    ((X.powersetCard (k+2)).filter (fun S =>
      u ∈ S ∧ v ∈ S ∧ ∀ w ∈ S, w ≠ u → w ≠ v → w ∈ L)).card = L.card.choose k := by
  classical
  let U := insert u (insert v L)
  have hUX : U ⊆ X := insert_subset hu (insert_subset hv hLX)
  have hpair : ({u,v} : Finset P) ⊆ U := by simp [U]
  have hcard : ({u,v} : Finset P).card = 2 := by simp [huv]
  have hUcard : U.card = L.card+2 := by
    simp [U, card_insert_of_notMem, huv, huL, hvL, Nat.add_assoc]
  have heq : ((X.powersetCard (k+2)).filter (fun S =>
      u ∈ S ∧ v ∈ S ∧ ∀ w ∈ S, w ≠ u → w ≠ v → w ∈ L)) =
      (U.powersetCard (k+2)).filter (({u,v} : Finset P) ⊆ ·) := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hc⟩, huS, hvS, h⟩
      refine ⟨⟨?_, hc⟩, by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro huS hvS⟩
      intro w hw
      by_cases hwu : w=u
      · simp [U,hwu]
      by_cases hwv : w=v
      · simp [U,hwv]
      simp [U,h w hw hwu hwv]
    · rintro ⟨⟨hSU, hc⟩, hp⟩
      obtain ⟨huS,hvS⟩ : u ∈ S ∧ v ∈ S := by simpa only [insert_subset_iff, singleton_subset_iff] using hp
      refine ⟨⟨hSU.trans hUX,hc⟩, huS,hvS, ?_⟩
      intro w hw hwu hwv
      simpa [U,hwu,hwv] using hSU hw
  rw [heq, card_filter_powersetCard_subset _ _ _ hpair (by rw [hcard]; omega),
    hUcard,hcard]
  simp

/-- If the average number of strictly supporting directed edges exceeds n-1, some sample
contains n distinct extreme points. The left-count formula uses only the original set. -/
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R4.H1 := by
  classical
  intro X n k
  dsimp only
  let E := (X ×ˢ X).filter fun e => e.1 ≠ e.2
  let D (e : ℝ² × ℝ²) (w : ℝ²) :=
    (e.2 0-e.1 0)*(w 1-e.1 1) - (e.2 1-e.1 1)*(w 0-e.1 0)
  let L (e : ℝ² × ℝ²) := X.filter fun w => 0 < D e w
  change (n-1) * X.card.choose (k+2) < (∑ e ∈ E, (L e).card.choose k) → _
  intro hscore
  let samples := X.powersetCard (k+2)
  let R (e : ℝ² × ℝ²) (S : Finset ℝ²) := e.1 ∈ S ∧ e.2 ∈ S ∧
    ∀ w ∈ S, w ≠ e.1 → w ≠ e.2 → w ∈ L e
  have count (e) (he : e ∈ E) :
      (samples.bipartiteAbove R e).card = (L e).card.choose k := by
    obtain ⟨heX, hne⟩ := mem_filter.mp he
    obtain ⟨hu, hv⟩ := mem_product.mp heX
    apply sample_count X (L e) e.1 e.2 hu hv hne (filter_subset ..) _ _ k
    · simp [L,D]
    · simp [L,D,mul_comm]
  have total := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := samples) R
  rw [sum_congr rfl count] at total
  obtain ⟨S,hS,hm⟩ : ∃ S ∈ samples, n ≤ (E.bipartiteBelow R S).card := by
    by_contra! hn
    have hle := sum_le_sum (g := fun _ : Finset ℝ² => n-1)
      (fun S (hs : S ∈ samples) => show (E.bipartiteBelow R S).card ≤ n-1 by
        have := hn S hs; omega)
    rw [sum_const, smul_eq_mul, mul_comm, show samples.card = _ from card_powersetCard ..] at hle
    omega
  apply sample_polygon X S (mem_powersetCard.mp hS).1 n (E.bipartiteBelow R S) _ hm
  intro e he
  obtain ⟨heE,hR⟩ := mem_filter.mp he
  obtain ⟨ha,hb,hh⟩ := hR
  exact ⟨ha,hb,(mem_filter.mp heE).2,fun w hw hwa hwb =>
    (mem_filter.mp (hh w hw hwa hwb)).2⟩
