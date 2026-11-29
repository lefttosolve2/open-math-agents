import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1
import Mathlib

/-!
# A quartic lower bound for three cuts in ordered quadruples

Following the partition approach proposed in reduction #65507, group vertices
by their label ranks. For any right endpoint, its block has few
vertices with smaller labels, even when its own label is repeated many times.
Charge the three kinds of repeated-block transitions to the adjacent pair
projections. A surviving quadruple is determined for cut selection by its first
three blocks. Its fourth endpoint can be anywhere after the third block.
-/

open Finset
open scoped Classical

namespace OMA.ThreeCuts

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

private lemma increasing_triples {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hde : d < e) (hef : e < f)
    (h : ({a,b,c} : Finset ℕ) = {d,e,f}) :
    a = d ∧ b = e ∧ c = f := by
  have ha : a ∈ ({d,e,f} : Finset ℕ) := h ▸ (by simp : a ∈ ({a,b,c} : Finset ℕ))
  have hb : b ∈ ({d,e,f} : Finset ℕ) := h ▸ (by simp : b ∈ ({a,b,c} : Finset ℕ))
  have hd : d ∈ ({a,b,c} : Finset ℕ) := h.symm ▸ (by simp : d ∈ ({d,e,f} : Finset ℕ))
  have he : e ∈ ({a,b,c} : Finset ℕ) := h.symm ▸ (by simp : e ∈ ({d,e,f} : Finset ℕ))
  have hc : c ∈ ({d,e,f} : Finset ℕ) := h ▸ (by simp : c ∈ ({a,b,c} : Finset ℕ))
  have hf : f ∈ ({a,b,c} : Finset ℕ) := h.symm ▸ (by simp : f ∈ ({d,e,f} : Finset ℕ))
  simp only [mem_insert,mem_singleton] at ha hb hc hd he hf
  omega

/-- Three common cuts retain at least `(3 c^4 / 128) |V|^2` quadruples when
the input has cardinality at least `c |V|^2`. Labels may repeat arbitrarily.
Only the three adjacent pair projections have to be injective. -/
theorem three_cuts :
  ∀ c : ℝ, 0 < c →
    ∀ (α : Type) (x : α → ℝ) (V : Finset α) (Q : Finset (α × α × α × α)),
      1 ≤ V.card → c * (V.card : ℝ) ^ 2 ≤ Q.card →
      (∀ q ∈ Q, q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ V ∧
        x q.1 < x q.2.1 ∧ x q.2.1 < x q.2.2.1 ∧ x q.2.2.1 < x q.2.2.2) →
      Set.InjOn (fun q : α × α × α × α => (q.1, q.2.1)) (Q : Set _) →
      Set.InjOn (fun q : α × α × α × α => (q.2.1, q.2.2.1)) (Q : Set _) →
      Set.InjOn (fun q : α × α × α × α => (q.2.2.1, q.2.2.2)) (Q : Set _) →
      ∃ s t u : ℝ, s < t ∧ t < u ∧
        (3*c^4 / 128) * (V.card : ℝ)^2 ≤ (Q.filter (fun q =>
          x q.1 < s ∧ s < x q.2.1 ∧ x q.2.1 < t ∧ t < x q.2.2.1 ∧
          x q.2.2.1 < u ∧ u < x q.2.2.2)).card := by
  classical
  intro c hc
  let k : ℕ := ⌈4 / c⌉₊
  have hk : 4 / c ≤ (k : ℝ) := Nat.le_ceil _
  have hkR : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  have hkN : 0 < k := by exact_mod_cast hkR
  have hfrac : 3 / (k : ℝ) ≤ 3*c / 4 := by
    apply (div_le_div_iff₀ hkR (by norm_num)).mpr
    have := (div_le_iff₀ hc).mp hk
    linarith
  have hbinsize : ((k - 1 : ℕ) : ℝ) ≤ 4/c := by
    have hlt : (k : ℝ) < 4/c + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_sub hkN]
    simp only [Nat.cast_one]
    linarith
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
  have hsmall : 3*(b : ℝ) ≤ (3*c/4)*(V.card : ℝ)^2 := calc
    _ ≤ 3 * ((V.card : ℝ)^2 / k) := by linarith
    _ = (3/(k : ℝ))*(V.card : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
  have hgood : (c/4) * (V.card : ℝ)^2 ≤ good.card := by
    have hbadR : (Q.card : ℝ) ≤ good.card + 3*(b : ℝ) := by exact_mod_cast hbad
    linarith
  -- The fourth bin lies after the third, so the first three form a subset of range (k−1).
  let pat (q : α × α × α × α) : Finset ℕ := {g (u₀ q),g (u₁ q),g (u₂ q)}
  let bins := (range (k-1)).powersetCard 3
  let fiber (p : Finset ℕ) := good.filter fun q => pat q = p
  have in_bins (q : α × α × α × α) (hq : q ∈ good) : pat q ∈ bins := by
    obtain ⟨hqQ,hab,hbc,hcd⟩ := mem_filter.mp hq
    have hlt := hg (u₃ q) (hmem q hqQ).2.2.2.1
    apply mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro i hi
      simp only [pat,mem_insert,mem_singleton] at hi
      apply mem_range.mpr
      omega
    · simp [pat,hab.ne,hbc.ne,(hab.trans hbc).ne]
  have hnR : (0 : ℝ) < V.card := by exact_mod_cast hn
  have hgpos : 0 < (c/4) * (V.card : ℝ)^2 := by positivity
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < good.card by exact_mod_cast hgpos.trans_le hgood)
  obtain ⟨P,hP,hmax⟩ := bins.exists_max_image (fun p => (fiber p).card) ⟨pat q,in_bins q hq⟩
  have hcount : good.card ≤ (k-1).choose 3 * (fiber P).card := calc
    _ = ∑ p ∈ bins, (fiber p).card := card_eq_sum_card_fiberwise in_bins
    _ ≤ ∑ p ∈ bins, (fiber P).card := sum_le_sum hmax
    _ = _ := by simp [bins]
  -- There are at most (k−1)³/6 signatures, and k−1 < 4/c.
  have hpatterns : (((k-1).choose 3 : ℕ) : ℝ) ≤ (4/c)^3/6 := calc
    _ ≤ ((k-1 : ℕ) : ℝ)^3/6 := by
      simpa [Nat.factorial] using (Nat.choose_le_pow_div 3 (k-1) :
        (((k-1).choose 3 : ℕ) : ℝ) ≤ ((k-1 : ℕ) : ℝ)^3 / (Nat.factorial 3 : ℕ))
    _ ≤ _ := by gcongr
  have hcountR : (good.card : ℝ) ≤ ((k-1).choose 3 : ℝ) * (fiber P).card := by
    exact_mod_cast hcount
  have hmass := hgood.trans (hcountR.trans
    (mul_le_mul_of_nonneg_right hpatterns (Nat.cast_nonneg (fiber P).card)))
  have hsize : (3*c^4/128)*(V.card : ℝ)^2 ≤ (fiber P).card := calc
    _ = (3*c^3/32)*((c/4)*(V.card : ℝ)^2) := by ring
    _ ≤ (3*c^3/32)*((4/c)^3/6*(fiber P).card) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by field_simp; ring
  have hpos : 0 < (3*c^4/128)*(V.card : ℝ)^2 := by positivity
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
  let later := V.filter fun z => g (u₂ q0) < g z
  have hlater : later.Nonempty := ⟨u₃ q0,mem_filter.mpr ⟨hp₃,h₂⟩⟩
  obtain ⟨u,hu₂,hu₃⟩ := gap_between x (block (u₂ q0)) later ⟨u₂ q0,hself hp₂⟩ hlater
    (fun p hp q hq => lt_of_not_ge fun hx =>
      (mem_filter.mp hq).2.not_ge ((mem_filter.mp hp).2 ▸ hm q p hx))
  refine ⟨s,t,u,(hs₁ _ (hself hp₁)).trans (ht₁ _ (hself hp₁)),
    (ht₂ _ (hself hp₂)).trans (hu₂ _ (hself hp₂)),
    hsize.trans ?_⟩
  exact_mod_cast (show (fiber P).card ≤ _ from card_le_card (by
    intro q hq
    obtain ⟨hgq,hpat⟩ := mem_filter.mp hq
    have hQq := (mem_filter.mp hgq).1
    obtain ⟨ha,hb,hc,hd,_⟩ := hmem q hQq
    have hpat' : pat q = pat q0 := hpat.trans heq.symm
    obtain ⟨hab,hbc,hcd⟩ := (mem_filter.mp hgq).2
    obtain ⟨h0,h1,h2⟩ := increasing_triples hab hbc h₀ h₁ hpat'
    have h3 : g (u₂ q0) < g (u₃ q) := h2 ▸ hcd
    exact mem_filter.mpr ⟨hQq,hs₀ _ (mem_filter.mpr ⟨ha,h0⟩),hs₁ _ (mem_filter.mpr ⟨hb,h1⟩),
      ht₁ _ (mem_filter.mpr ⟨hb,h1⟩),ht₂ _ (mem_filter.mpr ⟨hc,h2⟩),
      hu₂ _ (mem_filter.mpr ⟨hc,h2⟩),hu₃ _ (mem_filter.mpr ⟨hd,h3⟩)⟩))

end OMA.ThreeCuts

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1.H1 := by
  intro c hc
  exact ⟨3*c^4/128, by positivity, 1, OMA.ThreeCuts.three_cuts c hc⟩
