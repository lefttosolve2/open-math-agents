import OMAReductions.R_arxiv_2202_10388_R2

-- Reduction arxiv-2202.10388.R2.H3.R1 of step arxiv-2202.10388.R2.H3
-- Credit: @para1lel

namespace OMA.R_arxiv_2202_10388_R2_H3_R1

/-!
A reduction of the excess-edge Ramsey conjecture to two-connected blocks in a
narrow excess window. We work on finite vertex sets inside the original graphs
so that the embeddings glue without any relabelling.

At an articulation, bad choices of the root have small blocking sets. A greedy
independence argument makes a large set of bad choices avoid all its blockers.
At an apex, the smaller Ramsey bound is applied inside a large neighborhood.
These two operations need only ordinary graphs and independent-set bounds.

Source: Bradač, Gishboliner and Sudakov, arXiv:2202.10388, Conjecture 1.
The degree-volume formulation and Ramsey transfer adapt @mrcoven94, PR #270431.
-/

open Finset SimpleGraph
open scoped Classical

variable {V W : Type} {H : SimpleGraph V} {J : SimpleGraph W}
  {S A B : Finset V} {U : Finset W} {x : V} {n k : ℕ}

/-- Every directed graph of outdegree at most d on more than (2d+1)q
vertices contains an independent set of more than q vertices. -/
private lemma avoid (F : W → Finset W) (d : ℕ) {q : ℕ}
    (hd : ∀ u ∈ U, #(F u) ≤ d) (hn : ∀ u ∈ U, u ∉ F u)
    (hu : (2*d+1)*q < #U) :
    ∃ I ⊆ U, q < #I ∧ ∀ u ∈ I, ∀ v ∈ I, v ∉ F u := by
  induction q generalizing U with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (by simpa using hu : 0 < #U)
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simpa using hn x hx⟩
  | succ q ih =>
    let B (v : W) := U.filter (fun u => v ∈ F u)
    have he : ∑ v ∈ U, #(B v) ≤ ∑ _v ∈ U, d := by
      calc
        _ = ∑ v ∈ U, ∑ u ∈ U, if v ∈ F u then 1 else 0 := by simp [B]
        _ ≤ _ := by
          rw [sum_comm]
          refine sum_le_sum fun u hu' => ?_
          rw [sum_boole, Nat.cast_id]
          exact (card_le_card (show U.filter (· ∈ F u) ⊆ F u from
            fun _ h => (mem_filter.mp h).2)).trans (hd u hu')
    obtain ⟨x,hx,hx'⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) he
    let T := insert x (F x ∪ B x)
    have hsize : #T ≤ 2*d+1 := by
      have := hd x hx
      have h₁ := card_insert_le x (F x ∪ B x)
      have h₂ := card_union_le (F x) (B x)
      unfold T
      omega
    have hu' : (2*d+1)*q < #(U \ T) := by
      rw [Nat.mul_succ] at hu
      have := card_le_card_sdiff_add_card (s := U) (t := T)
      omega
    obtain ⟨I,hi,hq,he'⟩ := ih (U := U \ T) (fun u h => hd u (mem_sdiff.mp h).1)
      (fun u h => hn u (mem_sdiff.mp h).1) hu'
    have hf (u) (h : u ∈ I) : u ≠ x ∧ u ∉ F x ∧ u ∉ B x := by
      simpa only [T,mem_insert,mem_union,not_or] using (mem_sdiff.mp (hi h)).2
    refine ⟨insert x I,insert_subset hx (hi.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem (fun h => (hf x h).1 rfl)]
      omega
    · intro u hu₁ v hv₁
      rcases mem_insert.mp hu₁ with rfl|hu <;> rcases mem_insert.mp hv₁ with rfl|hv
      · exact hn _ hx
      · exact (hf v hv).2.1
      · exact fun h => (hf u hu).2.2 (mem_filter.mpr ⟨(mem_sdiff.mp (hi hu)).1,h⟩)
      · exact he' _ hu _ hv

private lemma largeLink (J : SimpleGraph W) (d : ℕ) (hu : (2*d+1)*n < #U)
    (hs : (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n)) : ∃ v ∈ U, d < #(U.filter (J.Adj v)) := by
  by_contra! hn
  obtain ⟨I,hi,hc,he⟩ := avoid (fun v => U.filter (J.Adj v)) d hn (by simp) hu
  exact (not_le_of_gt hc) (hs I hi fun x hx y hy h => he _ hx _ hy (mem_filter.mpr ⟨hi hy,h⟩))

/-- Glue the two drawings with one common vertex. Classifying possible roots
as robust or blocked costs a constant factor, independent of n. -/
private lemma glue (hA : ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ A, f a ∈ U) ∧ Set.InjOn f ↑A ∧
        ∀ a ∈ A, ∀ b ∈ A, H.Adj a b → J.Adj (f a) (f b))
    (hB : ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ B, f a ∈ U) ∧ Set.InjOn f ↑B ∧
        ∀ a ∈ B, ∀ b ∈ B, H.Adj a b → J.Adj (f a) (f b))
    (hx : x ∈ A) (hy : x ∈ B) (hS : A ∪ B = S)
    (hi : ∀ v ∈ A, v ∈ B → v = x)
    (he : ∀ a ∈ A, ∀ b ∈ B, H.Adj a b → a = x ∨ b = x) :
    ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ S, f a ∈ U) ∧ Set.InjOn f ↑S ∧
        ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → J.Adj (f a) (f b) := by
  obtain ⟨C,hC⟩ := hA
  obtain ⟨D,hD⟩ := hB
  refine ⟨(2*#B+1)*C + D + 1,?_⟩
  intro W J U n hn hu hs
  let good (w : W) := ∀ T : Finset W, #T ≤ #B → w ∉ T → ∃ f : V → W,
    f x = w ∧ (∀ a ∈ A, f a ∈ U) ∧ Set.InjOn f ↑A ∧
    (∀ a ∈ A, ∀ b ∈ A, H.Adj a b → J.Adj (f a) (f b)) ∧ ∀ a ∈ A, f a ∉ T
  let R := U.filter good
  have hr : R ⊆ U := filter_subset ..
  have hr' : D * n^k ≤ #R := by
    by_contra! hsmall
    have hh : (2*#B+1)*(C*n^k) < #(U \ R) := by
      rw [add_mul,add_mul,mul_assoc] at hu
      have := card_le_card_sdiff_add_card (s := U) (t := R)
      omega
    have block : ∀ w : W, ∃ T : Finset W, #T ≤ #B ∧ w ∉ T ∧ (w ∈ U \ R →
        ∀ f : V → W, f x = w → (∀ a ∈ A, f a ∈ U) → Set.InjOn f ↑A →
        (∀ a ∈ A, ∀ b ∈ A, H.Adj a b → J.Adj (f a) (f b)) → ∃ a ∈ A, f a ∈ T) := by
      intro w
      by_cases hw : w ∈ U \ R
      · have hh : ¬ good w := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩)
        unfold good at hh
        push Not at hh
        obtain ⟨T,hT,hwT,h⟩ := hh
        exact ⟨T,hT,hwT,fun _ => h⟩
      · exact ⟨∅,by simp,by simp,fun h => (hw h).elim⟩
    choose F hF hF' forbid using block
    obtain ⟨I,hI,hc,havoid⟩ := avoid F #B (fun w _ => hF w) (fun w _ => hF' w) hh
    have sub : I ⊆ U := hI.trans sdiff_subset
    obtain ⟨f,hf,hfi,hfe⟩ := hC W J I n hn hc.le (fun Z hz => hs Z (hz.trans sub))
    obtain ⟨a,ha,ha'⟩ := forbid (f x) (hI (hf x hx)) f rfl (fun u h => sub (hf u h)) hfi hfe
    exact havoid _ (hf x hx) _ (hf a ha) ha'
  obtain ⟨g,hg,hgi,hge⟩ := hD W J R n hn hr' (fun Z hz => hs Z (hz.trans hr))
  have hgx : good (g x) := (mem_filter.mp (hg x hy)).2
  obtain ⟨f,hfx,hf,hfi,hfe,hfg⟩ := hgx ((B.image g).erase (g x))
    (card_erase_le.trans card_image_le) (notMem_erase _ _)
  let p := fun v => if v ∈ A then f v else g v
  have pa {a} (ha : a ∈ A) : p a = f a := if_pos ha
  have pb {b} (hb : b ∈ B) : p b = g b := by
    by_cases ha : b ∈ A
    · rw [pa ha, hi b ha hb, hfx]
    · exact if_neg ha
  have pc {a b} (ha : a ∈ A) (hb : b ∈ B) (h : p a = p b) : a = b := by
    rw [pa ha, pb hb] at h
    have hx' : f a = g x := by
      by_contra hn'
      exact hfg a ha (mem_erase.mpr ⟨hn',mem_image.mpr ⟨b,hb,h.symm⟩⟩)
    exact (hfi ha hx (hx'.trans hfx.symm)).trans (hgi hy hb (hx'.symm.trans h))
  have pe {a b} (ha : a ∈ A) (hb : b ∈ B) (e : H.Adj a b) : J.Adj (p a) (p b) := by
    rcases he a ha b hb e with rfl|rfl
    · rw [pb hy,pb hb]
      exact hge _ hy _ hb e
    · rw [pa ha,pa hx]
      exact hfe _ ha _ hx e
  rw [← hS]
  refine ⟨p,?_,?_,?_⟩
  · intro a h
    rcases mem_union.mp h with ha|hb
    · rw [pa ha]; exact hf _ ha
    · rw [pb hb]; exact hr (hg _ hb)
  · intro a ha b hb h
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · rw [pa ha,pa hb] at h; exact hfi ha hb h
    · exact pc ha hb h
    · exact (pc hb ha h.symm).symm
    · rw [pb ha,pb hb] at h; exact hgi ha hb h
  · intro a ha b hb e
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · rw [pa ha,pa hb]; exact hfe _ ha _ hb e
    · exact pe ha hb e
    · exact (pe hb ha e.symm).symm
    · rw [pb ha,pb hb]; exact hge _ ha _ hb e

/-- One vertex is always drawable in a nonempty host. -/
private lemma tiny (H : SimpleGraph V) (S : Finset V) (k : ℕ) (ht : #S ≤ 1) :
    ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ S, f a ∈ U) ∧ Set.InjOn f ↑S ∧
        ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → J.Adj (f a) (f b) := by
  refine ⟨1,?_⟩
  intro W J U n hn hu _
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hu)
  have eq : ∀ a ∈ S, ∀ b ∈ S, a = b := card_le_one.mp ht
  exact ⟨fun _ => w,fun _ _ => hw,fun a ha b hb _ => eq _ ha _ hb,
    fun a ha b hb e => (e.ne (eq _ ha _ hb)).elim⟩

private lemma apex (_hx : x ∈ S) (h : ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ (S.erase x), f a ∈ U) ∧ Set.InjOn f ↑(S.erase x) ∧
        ∀ a ∈ (S.erase x), ∀ b ∈ (S.erase x), H.Adj a b → J.Adj (f a) (f b)) :
    ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^(k+1) ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ S, f a ∈ U) ∧ Set.InjOn f ↑S ∧
        ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → J.Adj (f a) (f b) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨2*C+2,?_⟩
  intro W J U n hn hu hs
  have hu' : (2*(C*n^k)+1)*n < #U := by
    rw [pow_succ] at hu
    have ha : 1 ≤ n^k := Nat.one_le_pow k n hn
    linarith only [hu, Nat.mul_le_mul_right n ha,hn]
  obtain ⟨v,hv,hd⟩ := largeLink J (C*n^k) hu' hs
  let T := U.filter (J.Adj v)
  have ht : T ⊆ U := filter_subset ..
  obtain ⟨f,hf,hi,he⟩ := hC W J T n hn hd.le (fun I hI => hs I (hI.trans ht))
  have ha {a} (h : a ∈ S) (hn' : a ≠ x) : J.Adj v (f a) :=
    (mem_filter.mp (hf _ (mem_erase.mpr ⟨hn',h⟩))).2
  refine ⟨fun a => if a = x then v else f a,?_,?_,?_⟩
  · intro a h
    dsimp only
    split
    · exact hv
    · exact ht (hf _ (mem_erase.mpr ⟨by assumption,h⟩))
  · intro a h₁ b h₂
    dsimp only
    split <;> split
    · intro; exact Eq.trans (by assumption : a = x) (Eq.symm (by assumption : b = x))
    · exact fun e => ((ha h₂ (by assumption)).ne e).elim
    · exact fun e => ((ha h₁ (by assumption)).ne e.symm).elim
    · exact hi (mem_erase.mpr ⟨by assumption,h₁⟩) (mem_erase.mpr ⟨by assumption,h₂⟩)
  · intro a h₁ b h₂ e
    dsimp only
    split <;> split
    · exact (e.ne (Eq.trans (by assumption : a = x) (Eq.symm (by assumption : b = x)))).elim
    · exact ha h₂ (by assumption)
    · exact (ha h₁ (by assumption)).symm
    · exact he _ (mem_erase.mpr ⟨by assumption,h₁⟩) _ (mem_erase.mpr ⟨by assumption,h₂⟩) e

/-- Deleting a vertex changes the degree sum by twice its degree. -/
private lemma eraseVol (H : SimpleGraph V) (hx : x ∈ S) :
    (∑ a ∈ S, #(S.filter (H.Adj a))) = (∑ a ∈ (S.erase x), #((S.erase x).filter (H.Adj a))) + 2 * #(S.filter (H.Adj x)) := by
  have hs (a : V) : #(S.filter (H.Adj a)) = #((S.erase x).filter (H.Adj a)) +
      (if H.Adj x a then 1 else 0) := by
    rw [filter_erase]
    split
    · rename_i h
      have h' : x ∈ S.filter (H.Adj a) := mem_filter.mpr ⟨hx,h.symm⟩
      rw [card_erase_of_mem h']
      have := card_pos.mpr (show (S.filter (H.Adj a)).Nonempty from ⟨x,h'⟩)
      omega
    · rename_i h
      rw [erase_eq_of_notMem (fun h' => h (mem_filter.mp h').2.symm),add_zero]
  calc
    _ = ∑ a ∈ S, (#((S.erase x).filter (H.Adj a)) + if H.Adj x a then 1 else 0) :=
      sum_congr rfl (fun a _ => hs a)
    _ = _ := by
      rw [sum_add_distrib, sum_boole, Nat.cast_id,
        ← add_sum_erase S (fun a => #((S.erase x).filter (H.Adj a))) hx]
      have he : (S.erase x).filter (H.Adj x) = S.filter (H.Adj x) := by
        rw [filter_erase,erase_eq_of_notMem]; simp
      rw [he, add_comm #(S.filter (H.Adj x)), add_assoc, two_mul]

/-- In a connected graph, adding back one neighboring vertex pays for the
extra 2 in the volume budget. Iterate outwards from any nonempty subset. -/
private lemma restrictVol (hj : (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b)) (hv : (∑ a ∈ S, #(S.filter (H.Adj a))) + 4 ≤ 2 * (#S + (k+1).choose 2))
    (ha : A ⊆ S) (hne : A.Nonempty) :
    (∑ a ∈ A, #(A.filter (H.Adj a))) + 4 ≤ 2 * (#A + (k+1).choose 2) := by
  suffices ∀ i : ℕ, ∀ B ⊆ S, B.Nonempty → #S ≤ #B + i →
      (∑ a ∈ B, #(B.filter (H.Adj a))) + 4 ≤ 2 * (#B + (k+1).choose 2) from this #S A ha hne (by omega)
  intro i
  induction i with
  | zero =>
    intro B hb _ hc
    rwa [eq_of_subset_of_card_le hb (by omega)]
  | succ i ih =>
    intro B hb hne hc
    by_cases h : #S ≤ #B
    · rwa [eq_of_subset_of_card_le hb h]
    obtain ⟨x,hx⟩ := hne
    have he : ∃ y ∈ S, y ∉ B ∧ ∃ z ∈ B, H.Adj y z := by
      by_contra! hn
      obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (lt_of_not_ge h)
      exact hz' (hj (· ∈ B) (fun a _ b hbs e hab =>
        of_not_not fun he => hn b hbs he a hab e.symm) x (hb hx) hx z hz)
    obtain ⟨y,hy,hn,z,hz,ey⟩ := he
    have hi := ih (insert y B) (insert_subset hy hb) (insert_nonempty ..)
      (by rw [card_insert_of_notMem hn]; omega)
    have h₁ := eraseVol H (mem_insert_self y B)
    rw [erase_insert hn] at h₁
    rw [card_insert_of_notMem hn] at hi
    have h₂ : 0 < #((insert y B).filter (H.Adj y)) :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_insert_of_mem hz,ey⟩⟩
    omega

/-- A side of a one-vertex separation is connected: collapse the opposite
side to the common vertex when propagating the predicate. -/
private lemma sideJoined (hj : (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b)) (ha : A ⊆ S) (_hx : x ∈ A)
    (hc : ∀ a ∈ A, a ≠ x → ∀ b ∈ S, H.Adj a b → b ∈ A) :
    (∀ P : V → Prop, (∀ a ∈ A, ∀ b ∈ A, H.Adj a b → P a → P b) →
      ∀ a ∈ A, P a → ∀ b ∈ A, P b) := by
  intro P hp a ha' pa b hb'
  let f := fun v => if v ∈ A then v else x
  have he : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → P (f u) → P (f v) := by
    intro u hu v hv e h
    by_cases h₁ : u ∈ A <;> by_cases h₂ : v ∈ A <;> simp only [f,h₁,h₂,↓reduceIte] at h ⊢
    · exact hp _ h₁ _ h₂ e h
    · rwa [show u = x from of_not_not fun h' => h₂ (hc _ h₁ h' _ hv e)] at h
    · rwa [show v = x from of_not_not fun h' => h₁ (hc _ h₂ h' _ hu e.symm)]
    · exact h
  simpa [f,hb'] using hj (P ∘ f) he a (ha ha') (by simpa [f,ha'] using pa) b (ha hb')

private lemma edgeFrom (hj : (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b)) (hs : 2 ≤ #S) (hx : x ∈ S) :
    ∃ y ∈ S, H.Adj x y := by
  by_contra! hn
  have hh : S = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx,
    hj (· = x) (by
      intro a _ b hb e he
      subst a
      exact (hn _ hb e).elim) x hx rfl⟩
  simp [hh] at hs

private lemma twoNeighbors (hj : (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b)) (hs : 3 ≤ #S)
    (hc : ∀ x ∈ S, (∀ P : V → Prop, (∀ a ∈ (S.erase x), ∀ b ∈ (S.erase x), H.Adj a b → P a → P b) →
      ∀ a ∈ (S.erase x), P a → ∀ b ∈ (S.erase x), P b)) :
    ∀ a ∈ S, 2 ≤ #(S.filter (H.Adj a)) := by
  intro a ha
  obtain ⟨b,hb,e⟩ := edgeFrom hj (by omega) ha
  obtain ⟨c,hc',e'⟩ := edgeFrom (hc b hb) (by rw [card_erase_of_mem hb]; omega)
    (mem_erase.mpr ⟨e.ne,ha⟩)
  have hsub : {c,b} ⊆ S.filter (H.Adj a) := insert_subset
    (mem_filter.mpr ⟨(mem_erase.mp hc').2,e'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,e⟩))
  simpa [(mem_erase.mp hc').1] using card_le_card hsub

/-- Subcubic blocks, including the low exponents needed for induction. -/
def H1 : Prop :=
  ∀ (V : Type) (H : SimpleGraph V) (S : Finset V) (k : ℕ), 2 ≤ k → 3 ≤ #S →
    (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b) →
    (∀ x ∈ S, (∀ P : V → Prop, (∀ a ∈ (S.erase x), ∀ b ∈ (S.erase x), H.Adj a b → P a → P b) →
      ∀ a ∈ (S.erase x), P a → ∀ b ∈ (S.erase x), P b)) →
    (∀ a ∈ S, 2 ≤ #(S.filter (H.Adj a)) ∧ #(S.filter (H.Adj a)) ≤ k) →
    (∑ a ∈ S, #(S.filter (H.Adj a))) + 4 ≤ 2 * (#S + (k+1).choose 2) →
    (∀ a ∈ S, 2 * (#S + k.choose 2) + 2 * #(S.filter (H.Adj a)) <
      (∑ a ∈ S, #(S.filter (H.Adj a))) + 6) →
    (∀ a ∈ S, #(S.filter (H.Adj a)) ≤ 3) →
    ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ S, f a ∈ U) ∧ Set.InjOn f ↑S ∧
        ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → J.Adj (f a) (f b)

/-- Subdivided blocks with a vertex of degree at least four. -/
def H2 : Prop :=
  ∀ (V : Type) (H : SimpleGraph V) (S : Finset V) (k : ℕ), 4 ≤ k → 3 ≤ #S →
    (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b) →
    (∀ x ∈ S, (∀ P : V → Prop, (∀ a ∈ (S.erase x), ∀ b ∈ (S.erase x), H.Adj a b → P a → P b) →
      ∀ a ∈ (S.erase x), P a → ∀ b ∈ (S.erase x), P b)) →
    (∀ a ∈ S, 2 ≤ #(S.filter (H.Adj a)) ∧ #(S.filter (H.Adj a)) ≤ k) →
    (∑ a ∈ S, #(S.filter (H.Adj a))) + 4 ≤ 2 * (#S + (k+1).choose 2) →
    (∀ a ∈ S, 2 * (#S + k.choose 2) + 2 * #(S.filter (H.Adj a)) <
      (∑ a ∈ S, #(S.filter (H.Adj a))) + 6) →
    (∃ a ∈ S, 4 ≤ #(S.filter (H.Adj a))) → (∃ b ∈ S, #(S.filter (H.Adj b)) = 2) →
    ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ S, f a ∈ U) ∧ Set.InjOn f ↑S ∧
        ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → J.Adj (f a) (f b)

/-- Minimum degree at least three. For fixed k only finitely many graphs remain. -/
def H3 : Prop :=
  ∀ (V : Type) (H : SimpleGraph V) (S : Finset V) (k : ℕ), 4 ≤ k → 3 ≤ #S →
    (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b) →
    (∀ x ∈ S, (∀ P : V → Prop, (∀ a ∈ (S.erase x), ∀ b ∈ (S.erase x), H.Adj a b → P a → P b) →
      ∀ a ∈ (S.erase x), P a → ∀ b ∈ (S.erase x), P b)) →
    (∀ a ∈ S, 2 ≤ #(S.filter (H.Adj a)) ∧ #(S.filter (H.Adj a)) ≤ k) →
    (∑ a ∈ S, #(S.filter (H.Adj a))) + 4 ≤ 2 * (#S + (k+1).choose 2) →
    (∀ a ∈ S, 2 * (#S + k.choose 2) + 2 * #(S.filter (H.Adj a)) <
      (∑ a ∈ S, #(S.filter (H.Adj a))) + 6) →
    (∃ a ∈ S, 4 ≤ #(S.filter (H.Adj a))) → (∀ b ∈ S, 3 ≤ #(S.filter (H.Adj b))) →
    #S + 4 ≤ k * (k+1) →
    ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ S, f a ∈ U) ∧ Set.InjOn f ↑S ∧
        ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → J.Adj (f a) (f b)

/-- Induction on the vertex set, allowing the exponent to decrease at an apex. -/
lemma draw (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (hj : (∀ P : V → Prop, (∀ a ∈ S, ∀ b ∈ S, H.Adj a b → P a → P b) →
      ∀ a ∈ S, P a → ∀ b ∈ S, P b)) (hk : 1 ≤ k)
    (hv : (∑ a ∈ S, #(S.filter (H.Adj a))) + 4 ≤ 2 * (#S + (k+1).choose 2)) :
    ∃ C : ℕ, ∀ (W : Type) (J : SimpleGraph W) (U : Finset W) (n : ℕ),
      0 < n → C * n^k ≤ #U →
      (∀ I ⊆ U, (∀ a ∈ I, ∀ b ∈ I, ¬ J.Adj a b) → #I ≤ n) →
      ∃ f : V → W, (∀ a ∈ S, f a ∈ U) ∧ Set.InjOn f ↑S ∧
        ∀ a ∈ S, ∀ b ∈ S, H.Adj a b → J.Adj (f a) (f b) := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases hs : #S ≤ 1
    · exact tiny H S k hs
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #S by omega)
    by_cases hcut : ∃ x ∈ S, ¬ (∀ P : V → Prop, (∀ a ∈ (S.erase x), ∀ b ∈ (S.erase x), H.Adj a b → P a → P b) →
      ∀ a ∈ (S.erase x), P a → ∀ b ∈ (S.erase x), P b)
    · obtain ⟨x,hx,h⟩ := hcut
      push Not at h
      obtain ⟨P,hp,a,ha,hpa,b,hb,hpb⟩ := h
      let A := S.filter (fun v => v = x ∨ P v)
      let B := S.filter (fun v => v = x ∨ ¬ P v)
      have hax : x ∈ A := mem_filter.mpr ⟨hx,Or.inl rfl⟩
      have hbx : x ∈ B := mem_filter.mpr ⟨hx,Or.inl rfl⟩
      have haS : A ⊆ S := filter_subset ..
      have hbS : B ⊆ S := filter_subset ..
      have ht : A ⊂ S := ⟨haS,fun hh => ((mem_filter.mp (hh (mem_erase.mp hb).2)).2.elim
        (mem_erase.mp hb).1 hpb)⟩
      have ht' : B ⊂ S := ⟨hbS,fun hh => ((mem_filter.mp (hh (mem_erase.mp ha).2)).2.elim
        (mem_erase.mp ha).1 (fun h => h hpa))⟩
      have ca : ∀ u ∈ A, u ≠ x → ∀ v ∈ S, H.Adj u v → v ∈ A := by
        intro u hu hux v hv e
        refine mem_filter.mpr ⟨hv,or_iff_not_imp_left.mpr fun hvx => ?_⟩
        exact hp _ (mem_erase.mpr ⟨hux,haS hu⟩) _ (mem_erase.mpr ⟨hvx,hv⟩) e
          ((mem_filter.mp hu).2.resolve_left hux)
      have cb : ∀ u ∈ B, u ≠ x → ∀ v ∈ S, H.Adj u v → v ∈ B := by
        intro u hu hux v hv e
        refine mem_filter.mpr ⟨hv,or_iff_not_imp_left.mpr fun hvx h' => ?_⟩
        exact ((mem_filter.mp hu).2.resolve_left hux)
          (hp _ (mem_erase.mpr ⟨hvx,hv⟩) _ (mem_erase.mpr ⟨hux,hbS hu⟩) e.symm h')
      have meet : ∀ v ∈ A, v ∈ B → v = x := by
        intro v hv hv'
        exact of_not_not fun he => ((mem_filter.mp hv').2.resolve_left he)
          ((mem_filter.mp hv).2.resolve_left he)
      have both : A ∪ B = S := by
        ext v
        simp only [A,B,mem_union,mem_filter]
        tauto
      apply glue (ih A ht (sideJoined hj haS hax ca) hk (restrictVol hj hv haS ⟨x,hax⟩))
        (ih B ht' (sideJoined hj hbS hbx cb) hk (restrictVol hj hv hbS ⟨x,hbx⟩))
        hax hbx both meet
      intro u hu v hv' e
      exact or_iff_not_imp_left.mpr fun hux => meet _ (ca _ hu hux _ (hbS hv') e) hv'
    push Not at hcut
    by_cases ht : #S ≤ 2
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact apex hy (tiny H (S.erase y) r (by rw [card_erase_of_mem hy]; omega))
    have hs' : 3 ≤ #S := by omega
    have hd := twoNeighbors hj hs' hcut
    have hk' : 2 ≤ k := by
      by_contra! hh
      have h : 2 * #S ≤ (∑ a ∈ S, #(S.filter (H.Adj a))) := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum hd
      rw [show (k+1).choose 2 = 1 by rw [show k = 1 by omega]; decide] at hv
      omega
    by_cases hap : ∃ a ∈ S, (∑ a ∈ S, #(S.filter (H.Adj a))) + 6 ≤
        2 * (#S + k.choose 2) + 2 * #(S.filter (H.Adj a))
    · obtain ⟨a,ha,he⟩ := hap
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      apply apex ha
      apply ih (S.erase a) (erase_ssubset ha) (hcut _ ha) (by omega)
      rw [card_erase_of_mem ha, ← Nat.succ_eq_add_one r]
      rw [eraseVol H ha] at he
      omega
    push Not at hap
    have hd' : ∀ a ∈ S, 2 ≤ #(S.filter (H.Adj a)) ∧ #(S.filter (H.Adj a)) ≤ k := by
      intro a ha
      refine ⟨hd _ ha,?_⟩
      have he := hap a ha
      have eq : (k+1).choose 2 = k + k.choose 2 := by
        rw [Nat.choose_succ_succ k 1,Nat.choose_one_right]
      omega
    by_cases hc : ∀ a ∈ S, #(S.filter (H.Adj a)) ≤ 3
    · exact h₁ V H S k hk' hs' hj hcut hd' hv hap hc
    push Not at hc
    obtain ⟨a,ha,ha'⟩ := hc
    have h4 : 4 ≤ k := lt_of_lt_of_le ha' (hd' a ha).2
    by_cases hh : ∃ b ∈ S, #(S.filter (H.Adj b)) = 2
    · exact h₂ V H S k h4 hs' hj hcut hd' hv hap ⟨a,ha,ha'⟩ hh
    push Not at hh
    have h₃' : ∀ b ∈ S, 3 ≤ #(S.filter (H.Adj b)) := by
      intro b hb
      have := hd b hb
      have := hh b hb
      omega
    apply h₃ V H S k h4 hs' hj hcut hd' hv hap ⟨a,ha,ha'⟩ h₃'
    have h : 3 * #S ≤ (∑ a ∈ S, #(S.filter (H.Adj a))) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum h₃'
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k+1) k] at hv
    omega

open OMA.S_arxiv_2202_10388 Filter Asymptotics

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2202_10388_R2.H3 := by
  intro h₁ h₂ h₃ k hk m H hH he
  have hj : ∀ P : Fin m → Prop, (∀ a ∈ univ, ∀ b ∈ univ, H.Adj a b → P a → P b) →
      ∀ a ∈ univ, P a → ∀ b ∈ univ, P b := by
    intro P hc x hx' hx y hy'
    clear hx' hy'
    obtain ⟨p⟩ := hH.preconnected x y
    induction p with
    | nil => exact hx
    | cons e _ ih => exact ih (hc _ (mem_univ _) _ (mem_univ _) e hx)
  have hvol : (∑ a, #((univ : Finset (Fin m)).filter (H.Adj a))) = 2 * H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← H.edgeFinset_card,
      ← H.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro x _
    rw [← H.card_neighborFinset_eq_degree x]
    congr 1
    ext y
    simp
  obtain ⟨C,hC⟩ := draw h₁ h₂ h₃ hj (k := k) (by omega) (by
    rw [hvol,card_univ,Fintype.card_fin]
    omega)
  apply IsBigO.of_bound (C : ℝ)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hh : ramsey H n ≤ C * n^k := by
    apply Nat.sInf_le
    intro G
    by_cases hi : ∀ I ⊆ (univ : Finset (Fin (C*n^k))),
        (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → #I ≤ n
    · obtain ⟨f,_,hf,ha⟩ := hC _ G univ n hn (by simp) hi
      exact Or.inl ⟨f,fun a b e => hf (mem_univ a) (mem_univ b) e,
        fun a b => ha a (mem_univ _) b (mem_univ _)⟩
    · push Not at hi
      obtain ⟨A,_,ha,hcard⟩ := hi
      obtain ⟨B,hb,he'⟩ := exists_subset_card_eq hcard.le
      exact Or.inr ⟨B,fun a ax b bx e => (G.compl_adj a b).mpr
        ⟨e,ha a (hb ax) b (hb bx)⟩,he'⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_pow]
  exact_mod_cast hh

end OMA.R_arxiv_2202_10388_R2_H3_R1

