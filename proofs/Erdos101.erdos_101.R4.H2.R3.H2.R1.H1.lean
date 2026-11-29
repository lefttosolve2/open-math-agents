import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1
import Mathlib

/-!
# Three cuts for ordered quadruples

Rank the vertices by label, keeping ties together. Each adjacent pair occurs in at
most one tuple, so few tuples repeat a rank block. Pigeonhole the remaining
ordered block patterns and cut strictly between their ranges.
-/

open Finset
open scoped Classical

/-- For each label, at most one rank block contains it. Within a block there are at most
  |V|/k vertices strictly below any of its labels, even when one label occurs many times. -/
private lemma quantile_blocks {α : Type} (X : Finset α) (f : α → ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ g : α → ℕ, (∀ p ∈ X, g p < k) ∧ (∀ p q, f p ≤ f q → g p ≤ g q) ∧
      ∀ p ∈ X, (X.filter fun q => f q < f p ∧ g q = g p).card ≤ X.card / k := by
  classical
  let lower (p : α) := X.filter fun q => f q < f p
  let r (p : α) := (lower p).card
  have mono {p q : α} (hpq : f p ≤ f q) : r p ≤ r q := by
    apply card_le_card
    intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hx,hy.trans_le hpq⟩
  let m := X.card / k + 1
  have hm : 0 < m := Nat.succ_pos _
  let g (p : α) := r p / m
  have hmono (p q : α) (hpq : f p ≤ f q) : g p ≤ g q := Nat.div_le_div_right (mono hpq)
  refine ⟨g, ?_, hmono, ?_⟩
  · intro p hp
    exact (Nat.div_lt_iff_lt_mul hm).mpr ((card_le_card (filter_subset _ _)).trans_lt
      (Nat.lt_mul_div_succ X.card hk))
  · intro p hp
    let bin := X.filter fun q => g q = g p
    obtain ⟨a,ha,hmin⟩ := bin.exists_min_image f ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
    have hap : f a ≤ f p := hmin _ (mem_filter.mpr ⟨hp,rfl⟩)
    have hlo : lower a ⊆ lower p := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le hap⟩
    let B := X.filter fun q => f q < f p ∧ g q = g p
    have hB : B ⊆ lower p \ lower a := by
      intro x hx
      obtain ⟨hxX,hxp,hxg⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxX,hxp⟩, ?_⟩
      exact fun hxa => (mem_filter.mp hxa).2.not_ge (hmin x (mem_filter.mpr ⟨hxX,hxg⟩))
    have hcard := card_le_card hB
    rw [card_sdiff_of_subset hlo] at hcard
    change B.card ≤ r p - r a at hcard
    have hdiv : r a / m = r p / m := (mem_filter.mp ha).2
    have h1 := Nat.mod_add_div (r a) m
    have h2 := Nat.mod_add_div (r p) m
    rw [hdiv] at h1
    have hmod := Nat.mod_lt (r p) hm
    change B.card ≤ _
    have hm' : m = X.card / k + 1 := rfl
    omega

private lemma adjacent_bound {α β : Type} (X : Finset α) (A : Finset β) (u v : β → α)
    (f : α → ℝ) (g : α → ℕ) {b : ℕ}
    (hbin : ∀ p ∈ X, (X.filter fun q => f q < f p ∧ g q = g p).card ≤ b)
    (hends : ∀ a ∈ A, u a ∈ X ∧ v a ∈ X ∧ f (u a) < f (v a))
    (hinj : Set.InjOn (fun a => (u a,v a)) (A : Set β)) :
    (A.filter (fun a => g (u a) = g (v a))).card ≤ X.card * b := by
  classical
  let pairs := X.biUnion fun p => (X.filter fun q => f q < f p ∧ g q = g p).image (fun q => (q,p))
  apply le_trans (b := pairs.card)
  · apply card_le_card_of_injOn (fun a => (u a,v a))
    · intro a ha
      obtain ⟨haA,he⟩ := mem_filter.mp ha
      obtain ⟨hu,hv,hlt⟩ := hends a haA
      exact mem_biUnion.mpr ⟨v a,hv,mem_image.mpr ⟨u a,mem_filter.mpr ⟨hu,hlt,he⟩,rfl⟩⟩
    · exact fun a ha b hb he => hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
  · exact card_biUnion_le_card_mul _ _ _ fun p hp => card_image_le.trans (hbin p hp)

private lemma gap_between {α : Type} (u : α → ℝ) (s t : Finset α)
    (hs : s.Nonempty) (ht : t.Nonempty) (hgap : ∀ p ∈ s, ∀ q ∈ t, u p < u q) :
    ∃ x : ℝ, (∀ p ∈ s, u p < x) ∧ (∀ q ∈ t, x < u q) := by
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image u hs
  obtain ⟨q, hq, hmin⟩ := t.exists_min_image u ht
  obtain ⟨x, hpx, hxq⟩ := exists_between (hgap p hp q hq)
  exact ⟨x, fun p' hp' => (hmax p' hp').trans_lt hpx, fun q' hq' => hxq.trans_le (hmin q' hq')⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1.H1 := by
  classical
  intro c hc
  obtain ⟨k,hk⟩ := exists_nat_ge (6 / c)
  have hkR : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hfrac : 3 / (k : ℝ) ≤ c / 2 := by
    apply (div_le_div_iff₀ hkR (by norm_num)).mpr
    have := (div_le_iff₀ hc).mp hk
    linarith
  refine ⟨(c/2) / (k : ℝ)^4, by positivity, 1, ?_⟩
  intro α x V Q hn hQ hmem hi₀ hi₁ hi₂
  obtain ⟨g,hg,hm,hbin⟩ := quantile_blocks V x hkN
  let u₀ (q : α × α × α × α) := q.1
  let u₁ (q : α × α × α × α) := q.2.1
  let u₂ (q : α × α × α × α) := q.2.2.1
  let u₃ (q : α × α × α × α) := q.2.2.2
  let het (u v : (α × α × α × α) → α) := Q.filter (fun q => g (u q) = g (v q))
  let good := Q.filter fun q => g (u₀ q) < g (u₁ q) ∧ g (u₁ q) < g (u₂ q) ∧ g (u₂ q) < g (u₃ q)
  have hcover : Q ⊆ good ∪ (het u₀ u₁ ∪ (het u₁ u₂ ∪ het u₂ u₃)) := by
    intro q hq
    obtain ⟨_,_,_,_,hx₀,hx₁,hx₂⟩ := hmem q hq
    have h₀ := (hm _ _ hx₀.le).lt_or_eq
    have h₁ := (hm _ _ hx₁.le).lt_or_eq
    have h₂ := (hm _ _ hx₂.le).lt_or_eq
    simp only [mem_union,good,het,mem_filter,hq,true_and,u₀,u₁,u₂,u₃]
    tauto
  let b := V.card * (V.card/k)
  have h₀ : (het u₀ u₁).card ≤ b := adjacent_bound V Q u₀ u₁ x g hbin
    (fun q hq => ⟨(hmem q hq).1,(hmem q hq).2.1,(hmem q hq).2.2.2.2.1⟩) hi₀
  have h₁ : (het u₁ u₂).card ≤ b := adjacent_bound V Q u₁ u₂ x g hbin
    (fun q hq => ⟨(hmem q hq).2.1,(hmem q hq).2.2.1,(hmem q hq).2.2.2.2.2.1⟩) hi₁
  have h₂ : (het u₂ u₃).card ≤ b := adjacent_bound V Q u₂ u₃ x g hbin
    (fun q hq => ⟨(hmem q hq).2.2.1,(hmem q hq).2.2.2.1,(hmem q hq).2.2.2.2.2.2⟩) hi₂
  have hbad : Q.card ≤ good.card + 3*b := by
    have hle := (card_le_card hcover).trans (card_union_le _ _)
    have hle' := card_union_le (het u₀ u₁) (het u₁ u₂ ∪ het u₂ u₃)
    have hle'' := card_union_le (het u₁ u₂) (het u₂ u₃)
    omega
  have hb : b * k ≤ V.card^2 := by
    dsimp [b]
    rw [Nat.mul_assoc,sq]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hbR : (b : ℝ) ≤ (V.card : ℝ)^2 / k := (le_div_iff₀ hkR).mpr (by exact_mod_cast hb)
  have hsmall : 3*(b : ℝ) ≤ (c/2)*(V.card : ℝ)^2 := calc
    _ ≤ 3 * ((V.card : ℝ)^2 / k) := by linarith
    _ = (3/(k : ℝ))*(V.card : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
  have hgood : (c/2) * (V.card : ℝ)^2 ≤ good.card := by
    have hbadR : (Q.card : ℝ) ≤ good.card + 3*(b : ℝ) := by exact_mod_cast hbad
    linarith
  let pat (q : α × α × α × α) := ((g (u₀ q),g (u₁ q)),(g (u₂ q),g (u₃ q)))
  let bins := (range k ×ˢ range k) ×ˢ (range k ×ˢ range k)
  let fiber (p : (ℕ × ℕ) × (ℕ × ℕ)) := good.filter fun q => pat q = p
  have hbins : bins.Nonempty := by
    refine ⟨((0,0),(0,0)),?_⟩
    simpa [bins] using hkN
  obtain ⟨P,hP,hmax⟩ := bins.exists_max_image (fun p => (fiber p).card) hbins
  have hcount : good.card ≤ k^4 * (fiber P).card := calc
    _ = ∑ p ∈ bins, (fiber p).card := by
      apply card_eq_sum_card_fiberwise
      intro q hq
      obtain ⟨ha,hb,hc,hd,_⟩ := hmem q (mem_filter.mp hq).1
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hg _ ha),mem_range.mpr (hg _ hb)⟩,
        mem_product.mpr ⟨mem_range.mpr (hg _ hc),mem_range.mpr (hg _ hd)⟩⟩
    _ ≤ ∑ p ∈ bins, (fiber P).card := sum_le_sum hmax
    _ = _ := by
      rw [sum_const,smul_eq_mul]
      congr 1
      simp only [bins,card_product,card_range]
      ring
  have hsize : ((c/2)/(k : ℝ)^4)*(V.card : ℝ)^2 ≤ (fiber P).card := by
    have hcountR : (good.card : ℝ) ≤ (k : ℝ)^4 * (fiber P).card := by exact_mod_cast hcount
    calc
      _ = ((c/2)*(V.card : ℝ)^2) / (k : ℝ)^4 := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hnR : (0 : ℝ) < V.card := by exact_mod_cast hn
  have hpos : 0 < ((c/2)/(k : ℝ)^4)*(V.card : ℝ)^2 := by positivity
  obtain ⟨q0,hq0⟩ := card_pos.mp (show 0 < (fiber P).card by exact_mod_cast hpos.trans_le hsize)
  obtain ⟨hqg,heq⟩ := mem_filter.mp hq0
  obtain ⟨hqQ,h₀,h₁,h₂⟩ := mem_filter.mp hqg
  obtain ⟨hp₀,hp₁,hp₂,hp₃,_⟩ := hmem q0 hqQ
  let block (v : α) := V.filter fun p => g p = g v
  have hself {v : α} (hv : v ∈ V) : v ∈ block v := mem_filter.mpr ⟨hv,rfl⟩
  have hcut {v w : α} (hv : v ∈ V) (hw : w ∈ V) (hl : g v < g w) :=
    gap_between x (block v) (block w) ⟨v,hself hv⟩ ⟨w,hself hw⟩ (fun p hp q hq =>
      lt_of_not_ge fun h => hl.not_ge
        ((mem_filter.mp hq).2 ▸ (mem_filter.mp hp).2 ▸ hm q p h))
  obtain ⟨s,hs₀,hs₁⟩ := hcut hp₀ hp₁ h₀
  obtain ⟨t,ht₁,ht₂⟩ := hcut hp₁ hp₂ h₁
  obtain ⟨u,hu₂,hu₃⟩ := hcut hp₂ hp₃ h₂
  refine ⟨s,t,u,(hs₁ _ (hself hp₁)).trans (ht₁ _ (hself hp₁)),
    (ht₂ _ (hself hp₂)).trans (hu₂ _ (hself hp₂)),hsize.trans ?_⟩
  exact_mod_cast (show (fiber P).card ≤ _ from card_le_card (by
    intro q hq
    obtain ⟨hgq,hpat⟩ := mem_filter.mp hq
    have hQq := (mem_filter.mp hgq).1
    obtain ⟨ha,hb,hc,hd,_⟩ := hmem q hQq
    have hpat' : pat q = pat q0 := hpat.trans heq.symm
    have hparts := Prod.mk.inj hpat'
    obtain ⟨h0,h1⟩ := Prod.mk.inj hparts.1
    obtain ⟨h2,h3⟩ := Prod.mk.inj hparts.2
    exact mem_filter.mpr ⟨hQq,hs₀ _ (mem_filter.mpr ⟨ha,h0⟩),hs₁ _ (mem_filter.mpr ⟨hb,h1⟩),
      ht₁ _ (mem_filter.mpr ⟨hb,h1⟩),ht₂ _ (mem_filter.mpr ⟨hc,h2⟩),
      hu₂ _ (mem_filter.mpr ⟨hc,h2⟩),hu₃ _ (mem_filter.mpr ⟨hd,h3⟩)⟩))
