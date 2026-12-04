import OMAReductions.R_oeis_a385409_R1

open Finset MvPolynomial

namespace CubeCertificate

open OMA.S_oeis_a385409 (solCount)

private def domain := Icc 1 636

private def target (k : ℕ) := (domain.powersetCard 4).filter
  (fun s => ∑ i ∈ s, i^3 = k^2)

private theorem four_sorted {a b c d : ℕ} (h : a < b ∧ b < c ∧ c < d) :
    ([a,b,c,d] : List ℕ).SortedLT := by
  rw [List.sortedLT_iff_pairwise]
  simp [List.pairwise_cons, h.1, h.2.1, h.2.2, h.1.trans h.2.1,
    h.2.1.trans h.2.2, h.1.trans (h.2.1.trans h.2.2)]

private theorem cube_bound {a k : ℕ} (hk : k ≤ 16044) (ha : a^3 ≤ k^2) :
    a ≤ 636 := by
  by_contra! hb
  have h1 : 637^3 ≤ a^3 := Nat.pow_le_pow_left hb _
  have h2 : k^2 ≤ 16044^2 := Nat.pow_le_pow_left hk _
  omega

private theorem le_of_cube_le_square {a k : ℕ} (ha : a^3 ≤ k^2) :
    a ≤ k := by
  by_contra! h
  have h1 : k^2 < a^2 := Nat.pow_lt_pow_left h (by decide)
  have h2 : a^2 ≤ a^3 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

private theorem four_data {a b c d : ℕ} (h : a < b ∧ b < c ∧ c < d) :
    ([a,b,c,d] : List ℕ).toFinset.card = 4 ∧
      (∑ i ∈ ([a,b,c,d] : List ℕ).toFinset, i^3) = a^3+b^3+c^3+d^3 := by
  have hab := h.1.ne
  have hac := (h.1.trans h.2.1).ne
  have had := (h.1.trans (h.2.1.trans h.2.2)).ne
  have hbc := h.2.1.ne
  have hbd := (h.2.1.trans h.2.2).ne
  have hcd := h.2.2.ne
  simp [hab, hac, had, hbc, hbd, hcd, List.toFinset_cons, add_assoc, add_comm]

private theorem solCount_eq_target (k : ℕ) (hk : k ≤ 16044) :
    solCount k = (target k).card := by
  unfold solCount
  apply card_bij (fun p _ => [p.1,p.2.1,p.2.2.1,p.2.2.2].toFinset)
  · rintro ⟨a,b,c,d⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨ha, hb, hc, hd⟩, hab, hbc, hcd, heq⟩ := hp
    have hdata := four_data ⟨hab,hbc,hcd⟩
    apply mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hdata.1⟩, hdata.2.trans heq⟩
    intro i hi
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi
    have hd' : d ≤ 636 := cube_bound hk (by omega)
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [domain, mem_Icc] <;> omega
  · rintro ⟨a,b,c,d⟩ hp ⟨w,x,y,z⟩ hq heq
    simp only [mem_filter, mem_product, mem_Icc] at hp hq
    have h₁ := four_sorted ⟨hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
    have h₂ := four_sorted ⟨hq.2.1,hq.2.2.1,hq.2.2.2.1⟩
    have hperm := List.perm_of_nodup_nodup_toFinset_eq h₁.nodup h₂.nodup heq
    have he := hperm.eq_of_sortedLE h₁.sortedLE h₂.sortedLE
    simpa using he
  · intro s hs
    obtain ⟨⟨hsub, hcard⟩, hsum⟩ := mem_powersetCard.mp (mem_filter.mp hs).1,
      (mem_filter.mp hs).2
    have hlen : s.sort.length = 4 := by simpa using hcard
    obtain ⟨a,b,c,d, hlist⟩ := List.length_eq_four.mp hlen
    have hs' : ([a,b,c,d] : List ℕ).toFinset = s := hlist ▸ s.sort_toFinset _
    have hsort : ([a,b,c,d] : List ℕ).SortedLT := by
      have hle : s.sort.SortedLE := (List.sortedLE_iff_pairwise).mpr (s.pairwise_sort _)
      exact hlist ▸ hle.sortedLT_of_nodup (s.sort_nodup _)
    have horder : a < b ∧ b < c ∧ c < d := by
      rw [List.sortedLT_iff_pairwise] at hsort
      simp [List.pairwise_cons] at hsort
      omega
    have heq := (four_data horder).2
    rw [hs'] at heq
    have hsum' := heq.symm.trans hsum
    have hin (i : ℕ) (hi : i ∈ ([a,b,c,d] : List ℕ)) (hle : i^3 ≤ k^2) :
        i ∈ Icc 1 k := by
      have hi' : i ∈ s := hs' ▸ List.mem_toFinset.mpr hi
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hsub hi')).1, le_of_cube_le_square hle⟩
    exact ⟨(a,b,c,d), mem_filter.mpr
      ⟨mem_product.mpr ⟨hin a (by simp) (by omega),
        mem_product.mpr ⟨hin b (by simp) (by omega),
          mem_product.mpr ⟨hin c (by simp) (by omega), hin d (by simp) (by omega)⟩⟩⟩,
        horder.1,horder.2.1,horder.2.2,hsum'⟩, hs'⟩

private def e (i : ℕ) := (i*i*i + 1)/9

private theorem cube_scaled (i : Fin 637) :
    (i.val : ℤ)^3 = 9*(e i.val : ℤ) +
      (if i.val%3 = 0 then 0 else if i.val%3 = 1 then 1 else -1) := by
  revert i
  decide +kernel

private def clip (S : Finset ℕ) (r : ℕ) := S.filter (fun x => x%3 = r)

private theorem clip_disjoint (S T : Finset ℕ) {r t : ℕ} (hne : r ≠ t) :
    Disjoint (clip S r) (clip T t) := by
  rw [disjoint_left]
  intro a ha hb
  exact hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

private theorem clip_cover (S : Finset ℕ) :
    clip S 0 ∪ clip S 1 ∪ clip S 2 = S := by
  ext i
  simp only [clip, mem_union, mem_filter]
  constructor
  · aesop
  · intro hi
    have hm : i%3 = 0 ∨ i%3 = 1 ∨ i%3 = 2 := by omega
    rcases hm with h | h | h <;> simp [hi,h]

private theorem sum_union_three {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {A B C : Finset α} (h₁ : Disjoint A B) (h₂ : Disjoint A C) (h₃ : Disjoint B C)
    (f : α → β) :
    ∑ i ∈ A∪B∪C, f i = (∑ i ∈ A, f i) + (∑ i ∈ B, f i) + ∑ i ∈ C, f i := by
  rw [sum_union (disjoint_union_left.mpr ⟨h₂,h₃⟩), sum_union h₁]

private theorem card_clip (S : Finset ℕ) :
    S.card = (clip S 0).card + (clip S 1).card + (clip S 2).card := by
  rw [← card_union_of_disjoint (clip_disjoint S S (by decide : 0 ≠ 1)),
    ← card_union_of_disjoint (disjoint_union_left.mpr
      ⟨clip_disjoint S S (by decide : 0 ≠ 2), clip_disjoint S S (by decide : 1 ≠ 2)⟩),
    clip_cover]

private theorem sum_clip (S : Finset ℕ) (hS : S ⊆ domain) :
    (∑ i ∈ S, (i : ℤ)^3) = 9*(∑ i ∈ S, (e i : ℤ)) +
      (clip S 1).card - (clip S 2).card := by
  have hcomponent (r : ℕ) :
      ∑ i ∈ clip S r, (i : ℤ)^3 = 9*(∑ i ∈ clip S r, (e i : ℤ)) +
        (clip S r).card * (if r=0 then 0 else if r=1 then 1 else -1) := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_filter.mp hi
    have hlt : i < 637 := Nat.lt_succ_of_le (mem_Icc.mp (hS hi'.1)).2
    simpa only [hi'.2] using cube_scaled ⟨i,hlt⟩
  have hsplit (f : ℕ → ℤ) :=
    sum_union_three (clip_disjoint S S (by decide : 0 ≠ 1))
      (clip_disjoint S S (by decide : 0 ≠ 2))
      (clip_disjoint S S (by decide : 1 ≠ 2)) f
  simp only [clip_cover] at hsplit
  rw [hsplit (fun i => (i : ℤ)^3), hsplit (fun i => (e i : ℤ)), hcomponent 0, hcomponent 1,
    hcomponent 2]
  simp
  ring

private def choices (a b c : ℕ) : Finset (Finset ℕ × Finset ℕ × Finset ℕ) :=
  (clip domain 0).powersetCard a ×ˢ
    (clip domain 1).powersetCard b ×ˢ (clip domain 2).powersetCard c

private def weight (p : Finset ℕ × Finset ℕ × Finset ℕ) :=
  (∑ i ∈ p.1, e i) + (∑ i ∈ p.2.1, e i) + ∑ i ∈ p.2.2, e i

private def count (a b c d : ℕ) :=
  ((choices a b c).filter (fun p => weight p = d)).card

private theorem clip_of_union (p : Finset ℕ × Finset ℕ × Finset ℕ)
    (ha : p.1 ⊆ clip domain 0) (hb : p.2.1 ⊆ clip domain 1)
    (hc : p.2.2 ⊆ clip domain 2) :
    clip (p.1 ∪ p.2.1 ∪ p.2.2) 0 = p.1 ∧
    clip (p.1 ∪ p.2.1 ∪ p.2.2) 1 = p.2.1 ∧
    clip (p.1 ∪ p.2.1 ∪ p.2.2) 2 = p.2.2 := by
  have h0 : ∀ x ∈ p.1, x%3=0 := fun x hx => (mem_filter.mp (ha hx)).2
  have h1 : ∀ x ∈ p.2.1, x%3=1 := fun x hx => (mem_filter.mp (hb hx)).2
  have h2 : ∀ x ∈ p.2.2, x%3=2 := fun x hx => (mem_filter.mp (hc hx)).2
  refine ⟨?_,?_,?_⟩ <;> ext x <;>
    simp only [clip, mem_filter, mem_union] <;>
    specialize h0 x <;> specialize h1 x <;> specialize h2 x <;> grind

private theorem clip_weight (S : Finset ℕ) :
    weight (clip S 0,clip S 1,clip S 2) = ∑ i ∈ S, e i := by
  unfold weight
  rw [← sum_union_three (clip_disjoint S S (by decide : 0 ≠ 1))
    (clip_disjoint S S (by decide : 0 ≠ 2))
    (clip_disjoint S S (by decide : 1 ≠ 2)), clip_cover]

private def pattern (S : Finset ℕ) (a b c : ℕ) :=
  (clip S 0).card = a ∧ (clip S 1).card = b ∧ (clip S 2).card = c

private instance (S : Finset ℕ) (a b c : ℕ) : Decidable (pattern S a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem weight_of_pattern (k : ℕ) {s : Finset ℕ} {a b c d : ℕ}
    (hsub : s ⊆ domain) (hp : pattern s a b c)
    (ht : (k^2 : ℕ) = 9*d+b-c) (hn : c ≤ 9*d+b) :
    (∑ i ∈ s, i^3) = k^2 ↔ (∑ i ∈ s, e i) = d := by
  have hh := sum_clip s hsub
  rw [hp.2.1, hp.2.2] at hh
  have hh' : (k:ℤ)^2 = 9*(d:ℤ)+b-c := by
    rw [← Nat.cast_pow, ht, Nat.cast_sub hn]
    push_cast
    rfl
  constructor
  · intro hs
    have hsi : (∑ i ∈ s, (i:ℤ)^3) = (k:ℤ)^2 := by exact_mod_cast hs
    have hr : ∑ i ∈ s, (e i:ℤ) = d := by omega
    exact_mod_cast hr
  · intro hs
    have hsi : ∑ i ∈ s, (e i:ℤ) = d := by exact_mod_cast hs
    have hr : (∑ i ∈ s, (i:ℤ)^3) = (k:ℤ)^2 := by omega
    exact_mod_cast hr

private theorem count_pattern {k a b c d : ℕ} (hsz : a+b+c=4)
    (hk : (k^2 : ℕ) = 9*d+b-c) (hn : c ≤ 9*d+b) :
    ((target k).filter (fun s => pattern s a b c)).card = count a b c d := by
  unfold count
  apply card_bij (fun s _ => (clip s 0,clip s 1,clip s 2))
  · intro s hs
    have hp : pattern s a b c := (mem_filter.mp hs).2
    obtain ⟨⟨hsub, _⟩, hsum⟩ := mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hs).1).1,
      (mem_filter.mp (mem_filter.mp hs).1).2
    have hclip (r : ℕ) : clip s r ⊆ clip domain r := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hsub h1,h2⟩
    apply mem_filter.mpr ⟨?_, ?_⟩
    · exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hclip 0,hp.1⟩,
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨hclip 1,hp.2.1⟩,
          mem_powersetCard.mpr ⟨hclip 2,hp.2.2⟩⟩⟩
    · rw [clip_weight]
      exact (weight_of_pattern k hsub hp hk hn).mp hsum
  · intro s _ t _ he
    rw [← clip_cover s, ← clip_cover t]
    have h0 := congrArg Prod.fst he
    have h1 := congrArg (fun p => p.2.1) he
    have h2 := congrArg (fun p => p.2.2) he
    exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) h0 h1) h2
  · intro p hp
    obtain ⟨hmem, hw⟩ := mem_filter.mp hp
    obtain ⟨ha,hrest⟩ := mem_product.mp hmem
    obtain ⟨hb,hc⟩ := mem_product.mp hrest
    obtain ⟨ha,ha'⟩ := mem_powersetCard.mp ha
    obtain ⟨hb,hb'⟩ := mem_powersetCard.mp hb
    obtain ⟨hc,hc'⟩ := mem_powersetCard.mp hc
    let s := p.1 ∪ p.2.1 ∪ p.2.2
    obtain ⟨h₀,h₁,h₂⟩ := clip_of_union p ha hb hc
    have he : (clip s 0,clip s 1,clip s 2) = p := by simp only [s,h₀,h₁,h₂,Prod.mk.eta]
    have hsub : s ⊆ domain := by
      apply union_subset (union_subset _ _) _
      · exact ha.trans (filter_subset _ _)
      · exact hb.trans (filter_subset _ _)
      · exact hc.trans (filter_subset _ _)
    have hsize : pattern s a b c := by
      change (clip s 0).card = a ∧ (clip s 1).card = b ∧ (clip s 2).card = c
      rw [show clip s 0 = p.1 from h₀, show clip s 1 = p.2.1 from h₁,
        show clip s 2 = p.2.2 from h₂]
      exact ⟨ha',hb',hc'⟩
    have hcard : s.card = 4 := by rw [card_clip s,hsize.1,hsize.2.1,hsize.2.2,hsz]
    have hsum : ∑ i ∈ s, i^3 = k^2 := by
      apply (weight_of_pattern k hsub hsize hk hn).mpr
      rw [← clip_weight,he]
      exact hw
    exact ⟨s,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,hcard⟩,hsum⟩,hsize⟩,he⟩

private theorem target_eq_pattern {k r : ℕ} (hr : k^2 % 9 = r) (hr' : r ≤ 1)
    {s : Finset ℕ} (hs : s ∈ target k) :
    (clip s 0).card + (clip s 1).card + (clip s 2).card = 4 ∧
    (clip s 1).card = (clip s 2).card + r := by
  obtain ⟨⟨hsub,hcard⟩,hsum⟩ := mem_powersetCard.mp (mem_filter.mp hs).1,
    (mem_filter.mp hs).2
  have he : (clip s 0).card + (clip s 1).card + (clip s 2).card = 4 :=
    (card_clip s).symm.trans hcard
  have h := sum_clip s hsub
  have hsumz : (∑ i ∈ s, (i:ℤ)^3) = (k:ℤ)^2 := by exact_mod_cast hsum
  have hdiv : 9*(k^2/9)+r = k^2 := by have := Nat.mod_add_div (k^2) 9; omega
  have hdivz : 9*((k^2/9 : ℕ):ℤ)+r = (k:ℤ)^2 := by exact_mod_cast hdiv
  refine ⟨he,?_⟩
  omega

private theorem pattern_disjoint (k a b c x y z : ℕ) (hne : (a,b,c) ≠ (x,y,z)) :
    Disjoint ((target k).filter (fun s => pattern s a b c))
      ((target k).filter (fun s => pattern s x y z)) := by
  rw [disjoint_left]
  intro s hs ht
  have h := (mem_filter.mp hs).2
  have h' := (mem_filter.mp ht).2
  exact hne (by rw [← h.1, ← h.2.1, ← h.2.2, h'.1, h'.2.1, h'.2.2])

set_option maxRecDepth 2048 in
private theorem solCount_eq_zero (k : ℕ) (hk : k ≤ 16044) (hr : k^2%9=0) :
    solCount k = count 4 0 0 (k^2/9) + count 2 1 1 (k^2/9) + count 0 2 2 (k^2/9) := by
  rw [solCount_eq_target k hk, ← count_pattern (k := k) (by decide : 4+0+0=4)
    (by have := Nat.mod_add_div (k^2) 9; omega) (by omega),
    ← count_pattern (k := k) (by decide : 2+1+1=4)
    (by have := Nat.mod_add_div (k^2) 9; omega) (by omega),
    ← count_pattern (k := k) (by decide : 0+2+2=4)
    (by have := Nat.mod_add_div (k^2) 9; omega) (by omega)]
  let A := (target k).filter (fun s => pattern s 4 0 0)
  let B := (target k).filter (fun s => pattern s 2 1 1)
  let C := (target k).filter (fun s => pattern s 0 2 2)
  change (target k).card = A.card+B.card+C.card
  rw [← card_union_of_disjoint (pattern_disjoint k 4 0 0 2 1 1 (by decide)),
    ← card_union_of_disjoint (disjoint_union_left.mpr
      ⟨pattern_disjoint k 4 0 0 0 2 2 (by decide), pattern_disjoint k 2 1 1 0 2 2 (by decide)⟩)]
  congr 1
  ext s
  simp only [mem_union,mem_filter]
  constructor
  · intro hs
    obtain ⟨h₁,h₂⟩ := target_eq_pattern hr (by omega) hs
    have hp : pattern s 4 0 0 ∨ pattern s 2 1 1 ∨ pattern s 0 2 2 := by
      unfold pattern
      omega
    rcases hp with hp | hp | hp <;> tauto
  · tauto

set_option maxRecDepth 2048 in
private theorem solCount_eq_one (k : ℕ) (hk : k ≤ 16044) (hr : k^2%9=1) :
    solCount k = count 3 1 0 (k^2/9) + count 1 2 1 (k^2/9) := by
  rw [solCount_eq_target k hk, ← count_pattern (k := k) (by decide : 3+1+0=4)
    (by have := Nat.mod_add_div (k^2) 9; omega) (by omega),
    ← count_pattern (k := k) (by decide : 1+2+1=4)
    (by have := Nat.mod_add_div (k^2) 9; omega) (by omega)]
  let A := (target k).filter (fun s => pattern s 3 1 0)
  let B := (target k).filter (fun s => pattern s 1 2 1)
  change (target k).card = A.card+B.card
  rw [← card_union_of_disjoint (pattern_disjoint k 3 1 0 1 2 1 (by decide))]
  congr 1
  ext s
  simp only [mem_union,mem_filter]
  constructor
  · intro hs
    obtain ⟨h₁,h₂⟩ := target_eq_pattern hr (by omega) hs
    have hp : pattern s 3 1 0 ∨ pattern s 1 2 1 := by
      unfold pattern
      omega
    tauto
  · tauto

private def bits := 31
private def base := (2:ℕ)^bits

private def pack (q : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, a, len =>
    if len ≤ 1 then 1
    else
      let m := len / 2
      let b := a + m
      pack q j t a m + (pack q j t b (len-m) <<< (bits*j*(q b-q a)))

private theorem pack_spec {q : ℕ → ℕ} (hq : Monotone q) (j t a l : ℕ)
    (hl : 0 < l) (hu : l ≤ 2^t) :
    pack q j t a l = ∑ i ∈ range l, base^(j*(q (a+i)-q a)) := by
  induction t generalizing a l with
  | zero =>
    have : l = 1 := by simpa using Nat.le_antisymm hu hl
    simp [this, pack]
  | succ t ih =>
    rw [pack]
    split
    · rename_i h
      have : l = 1 := by omega
      simp [this]
    · rename_i h
      let m := l/2
      let b := a+m
      have h' : l ≤ 2^t*2 := by simpa [pow_succ] using hu
      have hm : 0 < m := by dsimp [m]; omega
      have hm' : m ≤ 2^t := by dsimp [m]; omega
      have hr : 0 < l-m := by dsimp [m]; omega
      have hr' : l-m ≤ 2^t := by dsimp [m]; omega
      have hs : m+(l-m)=l := by dsimp [m]; omega
      change pack q j t a m + (pack q j t b (l-m) <<< (bits*j*(q b-q a))) = _
      rw [ih a m hm hm', ih b (l-m) hr hr', Nat.shiftLeft_eq]
      conv_rhs => rw [← hs]
      rw [sum_range_add]
      congr 1
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc bits j, pow_mul (2:ℕ) bits]
      change base ^ _ * base ^ _ = _
      rw [← pow_add]
      congr 1
      have ha : q a ≤ q b := hq (by dsimp [b]; omega)
      have hb : q b ≤ q (b+i) := hq (by omega)
      have he : q (b+i)-q b + (q b-q a) = q (a+(m+i))-q a := by
        rw [← Nat.add_assoc]
        change q (b+i)-q b + (q b-q a) = q (b+i)-q a
        omega
      rw [← mul_add, he]

private def packedPower (q : ℕ → ℕ) (j n : ℕ) :=
  pack q j 9 0 n <<< (bits*j*q 0)

private theorem packedPower_spec {q : ℕ → ℕ} (hq : Monotone q) (j n : ℕ)
    (hn : 0<n) (hn' : n≤512) :
    packedPower q j n = ∑ i ∈ range n, base^(j*q i) := by
  rw [packedPower, pack_spec hq _ _ _ _ hn hn', Nat.shiftLeft_eq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc bits j, pow_mul (2:ℕ) bits]
  change base ^ _ * base ^ _ = _
  rw [← pow_add]
  congr 1
  have hi := hq (Nat.zero_le i)
  rw [← mul_add]
  congr 1
  simpa only [zero_add] using Nat.sub_add_cancel hi

private theorem newton_formulas (σ R : Type*) [Fintype σ] [CommRing R] :
    (2 * esymm σ R 2 = psum σ R 1 ^ 2 - psum σ R 2) ∧
    (6 * esymm σ R 3 = psum σ R 1 ^ 3 - 3 * psum σ R 1 * psum σ R 2 +
      2 * psum σ R 3) ∧
    (24 * esymm σ R 4 = psum σ R 1 ^ 4 - 6 * psum σ R 1 ^ 2 * psum σ R 2 +
      3 * psum σ R 2 ^ 2 + 8 * psum σ R 1 * psum σ R 3 - 6 * psum σ R 4) := by
  classical
  have hs : esymm σ R 1 = psum σ R 1 := by simp [esymm_one, psum]
  have f2 : (antidiagonal 2).filter (fun p => p.1 < 2) =
      {(0,2),(1,1)} := by decide
  have f3 : (antidiagonal 3).filter (fun p => p.1 < 3) =
      {(0,3),(1,2),(2,1)} := by decide
  have f4 : (antidiagonal 4).filter (fun p => p.1 < 4) =
      {(0,4),(1,3),(2,2),(3,1)} := by decide
  have h2 := mul_esymm_eq_sum σ R 2
  have h3 := mul_esymm_eq_sum σ R 3
  have h4 := mul_esymm_eq_sum σ R 4
  rw [f2] at h2
  rw [f3] at h3
  rw [f4] at h4
  norm_num [hs, esymm_zero, sum_insert, sum_singleton] at h2 h3 h4
  have hP : (∑ i : σ, (X i : MvPolynomial σ R)) = psum σ R 1 := by simp [psum]
  rw [hP] at h2 h3 h4
  constructor
  · linear_combination h2
  constructor
  · linear_combination 2*h3 + psum σ R 1*h2
  · linear_combination 6*h4 + psum σ R 1*(2*h3 + psum σ R 1*h2) -
      3*psum σ R 2*h2

private def E (A : Finset ℕ) (q : ℕ → ℕ) (B j : ℕ) :=
  ∑ X ∈ A.powersetCard j, B^(∑ i ∈ X, q i)

private def P (A : Finset ℕ) (q : ℕ → ℕ) (B j : ℕ) :=
  ∑ i ∈ A, B^(j*q i)

private theorem specialize_newton (A : Finset ℕ) (q : ℕ → ℕ) (B : ℕ) (R : Type*) [CommRing R] :
    (2 * (E A q B 2 : R) = (P A q B 1 : R)^2 - (P A q B 2 : R)) ∧
    (6 * (E A q B 3 : R) = (P A q B 1 : R)^3 - 3 * (P A q B 1 : R) * (P A q B 2 : R) +
      2 * (P A q B 3 : R)) ∧
    (24 * (E A q B 4 : R) = (P A q B 1 : R)^4 - 6 * (P A q B 1 : R)^2 * (P A q B 2 : R) +
      3 * (P A q B 2 : R)^2 + 8 * (P A q B 1 : R) * (P A q B 3 : R) - 6 * (P A q B 4 : R)) := by
  classical
  let f (i : A) : R := ((B^q i.val : ℕ) : R)
  let emb : A ↪ ℕ := Function.Embedding.subtype _
  have hA : (univ : Finset A).map emb = A := by
    ext i
    simp [emb]
  have hE (j : ℕ) : eval f (esymm A R j) = (E A q B j : R) := by
    simp only [esymm, map_sum, map_prod, eval_X, E, Nat.cast_sum, Nat.cast_pow]
    conv_rhs => rw [← hA, powersetCard_map, sum_map]
    apply sum_congr rfl
    intro s _
    change (∏ x ∈ s, f x) = (B:R) ^ ∑ i ∈ s.map emb, q i
    rw [sum_map, ← prod_pow_eq_pow_sum]
    simp [f,emb]
  have hP (j : ℕ) : eval f (psum A R j) = (P A q B j : R) := by
    simp only [psum, map_sum, map_pow, eval_X, P, Nat.cast_sum, Nat.cast_pow]
    conv_rhs => rw [← hA, sum_map]
    apply sum_congr rfl
    intro i _
    simp [f,emb,pow_mul,mul_comm j]
  have h := newton_formulas A R
  refine ⟨?_,?_,?_⟩
  · simpa only [map_mul,map_ofNat,map_pow,map_sub,hE,hP] using congrArg (eval f) h.1
  · simpa only [map_mul,map_ofNat,map_pow,map_sub,map_add,hE,hP] using congrArg (eval f) h.2.1
  · simpa only [map_mul,map_ofNat,map_pow,map_sub,map_add,hE,hP] using congrArg (eval f) h.2.2

private theorem sum_power_digit {α : Type*} (A : Finset α) (f : α → ℕ)
    (B d : ℕ) (hB : 1 < B) (hA : A.card < B) :
    (∑ x ∈ A, B ^ f x) / B^d % B = (A.filter (f · = d)).card := by
  classical
  let lo := A.filter (f · < d)
  let md := A.filter (f · = d)
  let hi := A.filter (d < f ·)
  let l := ∑ x ∈ lo, B ^ f x
  let h := ∑ x ∈ hi, B ^ (f x - (d+1))
  have hlo : l < B ^ d := by
    rcases d with _ | d
    · simp [l, lo]
    · have hle : l ≤ A.card * B ^ d := calc
        l ≤ ∑ _x ∈ lo, B ^ d := sum_le_sum fun _ hx =>
          Nat.pow_le_pow_right hB.le (by have := (mem_filter.mp hx).2; omega)
        _ ≤ A.card * B ^ d := by
          rw [sum_const, nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_filter_le _ _)
      exact hle.trans_lt (by
        rw [pow_succ, mul_comm (B^d) B]
        exact Nat.mul_lt_mul_of_pos_right hA (pow_pos (by omega) _))
  have hparts : ∑ x ∈ A, B ^ f x = l + md.card * B^d + B^(d+1) * h := by
    calc
      _ = (∑ x ∈ lo, B ^ f x) + ∑ x ∈ A.filter (fun x => ¬ f x < d), B ^ f x := by
        exact (sum_filter_add_sum_filter_not A (f · < d) _).symm
      _ = l + ((∑ x ∈ md, B ^ f x) + ∑ x ∈ hi, B ^ f x) := by
        congr 1
        calc
          _ = (∑ x ∈ (A.filter (fun x => ¬ f x < d)).filter (f · = d), B^f x) +
              ∑ x ∈ (A.filter (fun x => ¬ f x < d)).filter (fun x => f x ≠ d), B^f x :=
            (sum_filter_add_sum_filter_not _ (f · = d) _).symm
          _ = _ := by
            congr 1
            · apply sum_congr _ fun _ _ => rfl
              ext x
              simp only [mem_filter, md]
              constructor
              · rintro ⟨⟨ha, _⟩, heq⟩
                exact ⟨ha, heq⟩
              · rintro ⟨ha, heq⟩
                exact ⟨⟨ha, heq ▸ Nat.lt_irrefl d⟩, heq⟩
            · apply sum_congr _ fun _ _ => rfl
              ext x
              simp only [mem_filter, hi, ne_eq]
              constructor
              · rintro ⟨⟨ha, hle⟩, hne⟩
                exact ⟨ha, lt_of_le_of_ne (Nat.le_of_not_gt hle) (Ne.symm hne)⟩
              · rintro ⟨ha, hlt⟩
                exact ⟨⟨ha, Nat.not_lt_of_ge hlt.le⟩, hlt.ne'⟩
      _ = _ := by
        have hmd : ∑ x ∈ md, B ^ f x = md.card * B ^ d := by
          trans ∑ _x ∈ md, B ^ d
          · exact sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]
          · simp
        have hhi : ∑ x ∈ hi, B ^ f x = B^(d+1) * h := by
          dsimp only [h]
          rw [mul_sum]
          exact sum_congr rfl fun x hx => by
            rw [← pow_add]
            congr 1
            have := (mem_filter.mp hx).2
            omega
        rw [hmd, hhi, add_assoc]
  rw [hparts, pow_succ, mul_assoc, mul_comm (B^d) (B*h), add_assoc,
    ← Nat.add_mul, Nat.add_mul_div_right _ _ (by positivity : 0 < B^d), Nat.div_eq_of_lt hlo,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le _ _) hA)]

private theorem mulCut_spec (s a b : ℕ) :
    (let h := (s+1)/2
     let mask := (1 <<< h)-1
     let a0 := a &&& mask
     let b0 := b &&& mask
     let cross := ((a >>> h)*b0 + (b >>> h)*a0) &&& mask
     (a0*b0 + (cross <<< h)) &&& ((1 <<< s)-1)) =
    (a*b) % 2^s := by
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  let h := (s+1)/2
  let H := 2^h
  let m := 2^s
  let a0 := a % H
  let b0 := b % H
  let a1 := a / H
  let b1 := b / H
  let cross := a1*b0+b1*a0
  have hdvd : m ∣ H*H := by
    dsimp [m, H]
    rw [← pow_add]
    exact pow_dvd_pow _ (by dsimp [h]; omega)
  change a0*b0 + cross % H * H ≡ a*b [MOD m]
  have hcross : (cross % H) * H ≡ cross * H [MOD m] :=
    ((Nat.mod_modEq cross H).mul_right' H).of_dvd hdvd
  have hhigh : a1*b1*(H*H) ≡ 0 [MOD m] :=
    (hdvd.trans (dvd_mul_left (H*H) (a1*b1))).modEq_zero_nat
  have ha : a0 + H*a1 = a := Nat.mod_add_div a H
  have hb : b0 + H*b1 = b := Nat.mod_add_div b H
  have hab : a*b = a0*b0 + cross * H + a1*b1*(H*H) := calc
    a*b = (a0 + H*a1)*(b0 + H*b1) := by rw [ha, hb]
    _ = _ := by dsimp only [cross]; ring
  rw [hab]
  simpa only [add_zero] using (hcross.add_left (a0*b0)).add hhigh.symm

private def pow2 (n : Nat) : Nat := 1 <<< n

private def q (compressed : Bool) (a i : Nat) :=
  e (a+3*i) / (if compressed then 3 else 1)

private def terms (j : Nat) := if j == 1 then 212 else if j == 2 then 168 else if j == 3 then 147 else 133

private def size (compressed : Bool) := bits*(16044*16044/(if compressed then 27 else 9)+1)
private def radix (compressed : Bool) := pow2 (size compressed)
private def cut (compressed : Bool) (n : Nat) := n &&& (radix compressed - 1)
private def p (compressed : Bool) (j a : Nat) :=
  cut compressed (packedPower (q compressed a) j (terms j))

private def mulCut (compressed : Bool) (a b : Nat) :=
  let h := (size compressed+1)/2
  let mask := pow2 h - 1
  let a0 := a &&& mask
  let b0 := b &&& mask
  let cross := ((a >>> h)*b0 + (b >>> h)*a0) &&& mask
  cut compressed (a0*b0 + (cross <<< h))
private def twiceE2 (a : Nat) := cut false (mulCut false (p false 1 a) (p false 1 a) + radix false - p false 2 a)
private def middle := mulCut false (twiceE2 3) (mulCut false (p false 1 1) (p false 1 2))
private def twoPairs := mulCut false (twiceE2 1) (twiceE2 2)
private def tripleZero :=
  let a := p false 1 3
  let a2 := p false 2 3
  let a3 := p false 3 3
  let aSq := mulCut false a a
  let sixE3 := cut false (mulCut false aSq a + 2*a3 + 3*(radix false) - 3*(mulCut false a a2))
  mulCut false sixE3 (p false 1 1)
private def oneZero := mulCut false (mulCut false (p false 1 3) (twiceE2 1)) (p false 1 2)
private def allZero :=
  let a := p true 1 3
  let a2 := p true 2 3
  let a3 := p true 3 3
  let a4 := p true 4 3
  let aSq := mulCut true a a
  let pos := mulCut true aSq aSq + 3*mulCut true a2 a2 + 8*mulCut true a a3
  let neg := 6*mulCut true aSq a2 + 6*a4
  cut true (pos + 12*(radix true) - neg)

private def digit (compressed : Bool) (n d : Nat) :=
  if bits*d*2 < size compressed then
    (n &&& (pow2 (bits*(d+1))-1)) >>> (bits*d)
  else
    (n >>> (bits*d)) % pow2 bits

private theorem div_digit (a b n : ℕ) (ha : 0<a) (hb : 0<b) :
    n % (b*a) / a = (n/a)%b := by
  have he : n%(b*a) + (b*(n/(b*a)))*a = n := by
    rw [mul_right_comm]
    exact Nat.mod_add_div _ _
  have hi : n%(b*a)/a < b := by
    apply Nat.div_lt_of_lt_mul
    simpa only [mul_comm b a] using Nat.mod_lt n (Nat.mul_pos hb ha)
  conv_rhs => rw [← he]
  rw [Nat.add_mul_div_right _ _ ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private theorem pow2_eq (n : ℕ) : pow2 n = 2^n := by
  simp [pow2, Nat.shiftLeft_eq]

private theorem base_pos : 0 < base := by decide

private theorem digit_spec (m : Bool) (n d : ℕ) :
    digit m n d = (n / base^d)%base := by
  have h (i : ℕ) : 2^(bits*i) = base^i := pow_mul _ _ _
  unfold digit
  simp only [pow2_eq, Nat.shiftRight_eq_div_pow]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, h, h, pow_succ, mul_comm (base^d) base]
    exact div_digit _ _ _ (Nat.pow_pos base_pos) base_pos
  · rw [h]; rfl

private def cap (m : Bool) := 16044*16044/(if m then 27 else 9)

private theorem radix_spec (m : Bool) : radix m = base^(cap m+1) := by
  rw [radix,pow2_eq,size,pow_mul]
  rfl

private theorem digit_cast_eq {m : Bool} {x y d : ℕ} (hd : d ≤ cap m)
    (h : (x : ZMod (radix m)) = (y : ZMod (radix m))) :
    digit m x d = digit m y d := by
  have hmod := (ZMod.natCast_eq_natCast_iff x y (radix m)).mp h
  have hdvd : base^(d+1) ∣ radix m := by rw [radix_spec]; exact pow_dvd_pow _ (by omega)
  have hsmall : x % base^(d+1) = y % base^(d+1) := hmod.of_dvd hdvd
  rw [pow_succ, mul_comm (base^d) base] at hsmall
  rw [digit_spec,digit_spec, ← div_digit _ _ x (Nat.pow_pos base_pos) base_pos,
    ← div_digit _ _ y (Nat.pow_pos base_pos) base_pos, hsmall]

private theorem cut_spec (m : Bool) (n : ℕ) : cut m n = n % radix m := by
  simp only [cut,radix,pow2_eq,Nat.and_two_pow_sub_one_eq_mod]

private theorem mulCut_eq (m : Bool) (a b : ℕ) : mulCut m a b = (a*b) % radix m := by
  rw [show radix m = 2^(size m) from pow2_eq _]
  exact mulCut_spec (size m) a b

private theorem radix_pos (m : Bool) : 0 < radix m := by
  rw [radix_spec]
  exact Nat.pow_pos base_pos

private theorem cut_lt (m : Bool) (n : ℕ) : cut m n < radix m :=
  cut_spec m n ▸ Nat.mod_lt n (radix_pos m)

private theorem mulCut_lt (m : Bool) (x y : ℕ) : mulCut m x y < radix m :=
  mulCut_eq m x y ▸ Nat.mod_lt _ (radix_pos m)

private theorem cast_cut (m : Bool) (n : ℕ) : (cut m n : ZMod (radix m)) = n := by
  rw [cut_spec, ZMod.natCast_mod]

private theorem cast_mulCut (m : Bool) (a b : ℕ) :
    (mulCut m a b : ZMod (radix m)) = (a : ZMod (radix m))*b := by
  rw [mulCut_eq,ZMod.natCast_mod,Nat.cast_mul]

private def weightQ (m : Bool) (x : ℕ) := e x / (if m then 3 else 1)

private theorem monotone_e : Monotone e := by
  intro a b h
  unfold e
  exact Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul h h) h) _)

private theorem monotone_q (m : Bool) (a : ℕ) : Monotone (q m a) := by
  intro i j hj
  unfold q
  exact Nat.div_le_div_right (monotone_e (by omega))

private def indices (a : ℕ) : ℕ ↪ ℕ :=
  ⟨fun i => a+3*i, by intro i j h; dsimp at h; omega⟩

private theorem class_eq (a : ℕ) (ha : a=1 ∨ a=2 ∨ a=3) :
    clip domain (a%3) = (range 212).map (indices a) := by
  rcases ha with rfl | rfl | rfl <;> decide +kernel

private theorem p_cast (m : Bool) (j a : ℕ) (ha : a=1 ∨ a=2 ∨ a=3)
    (h : terms j < 212 → cap m < j*q m a (terms j)) :
    (p m j a : ZMod (radix m)) = (P (clip domain (a%3)) (weightQ m) base j : ℕ) := by
  have ht : 0 < terms j ∧ terms j ≤ 212 := by
    unfold terms
    split
    · decide
    · split
      · decide
      · split <;> decide
  have hspec := packedPower_spec (monotone_q m a) j (terms j) ht.1 (by omega)
  rw [p,cast_cut,hspec,P,class_eq a ha,sum_map]
  have hsplit : 212 = terms j + (212-terms j) := by omega
  conv_rhs => rw [hsplit,sum_range_add]
  push_cast
  change (∑ i ∈ range (terms j), (base : ZMod (radix m))^(j*q m a i)) =
    (∑ i ∈ range (terms j), (base : ZMod (radix m))^(j*q m a i)) +
      ∑ i ∈ range (212-terms j), (base : ZMod (radix m))^(j*q m a (terms j+i))
  suffices hz : (∑ i ∈ range (212-terms j),
      (base : ZMod (radix m))^(j*q m a (terms j+i))) = 0 by rw [hz,add_zero]
  apply sum_eq_zero
  intro i hi
  have ht' : terms j < 212 := by have := mem_range.mp hi; omega
  have hle : cap m+1 ≤ j*q m a (terms j+i) :=
    (h ht').trans_le (Nat.mul_le_mul_left _ (monotone_q m a (by omega)))
  have hdvd : radix m ∣ base^(j*q m a (terms j+i)) := by
    rw [radix_spec]
    exact pow_dvd_pow _ hle
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact hdvd

private theorem p_cast_small (m : Bool) (j a : ℕ)
    (ha : a=1 ∨ a=2 ∨ a=3) (hj : j=1 ∨ j=2 ∨ j=3 ∨ j=4)
    (h4 : j=4 → a≠1) :
    (p m j a : ZMod (radix m)) = (P (clip domain (a%3)) (weightQ m) base j : ℕ) := by
  apply p_cast m j a ha
  cases m <;> rcases ha with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    first | exact False.elim (h4 rfl rfl) | decide

private def E' (m : Bool) (a j : ℕ) := E (clip domain (a%3)) (weightQ m) base j

private theorem enewton (m : Bool) (a : ℕ) (ha : a=1 ∨ a=2 ∨ a=3) :
    let R := ZMod (radix m)
    let x : R := p m 1 a
    let y : R := p m 2 a
    let z : R := p m 3 a
    let t : R := p m 4 a
    (2 * (E' m a 2 : R) = x^2-y) ∧
    (6 * (E' m a 3 : R) = x^3-3*x*y+2*z) ∧
    (a≠1 → 24 * (E' m a 4 : R) = x^4-6*x^2*y+3*y^2+8*x*z-6*t) := by
  dsimp [E']
  rw [p_cast_small m 1 a ha (by decide) (by omega), p_cast_small m 2 a ha (by decide) (by omega),
    p_cast_small m 3 a ha (by decide) (by omega)]
  have h := specialize_newton (clip domain (a%3)) (weightQ m) base (ZMod (radix m))
  refine ⟨h.1,h.2.1,?_⟩
  intro h4
  rw [p_cast_small m 4 a ha (by decide) (fun _ => h4)]
  exact h.2.2

private theorem cast_sub_radix (m : Bool) (a b c : ℕ) (h : b ≤ a+c*radix m) :
    (cut m (a+c*radix m-b) : ZMod (radix m)) = (a : ZMod (radix m)) - b := by
  rw [cast_cut, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

private theorem p_lt (m : Bool) (j a : ℕ) : p m j a < radix m :=
  cut_lt _ _

private theorem cast_twiceE2 (a : ℕ) (ha : a=1 ∨ a=2 ∨ a=3) :
    (twiceE2 a : ZMod (radix false)) = 2 * (E' false a 2 : ℕ) := by
  unfold twiceE2
  have h := cast_sub_radix false (mulCut false (p false 1 a) (p false 1 a)) (p false 2 a) 1
    (by rw [one_mul]; exact (p_lt false 2 a).le.trans (Nat.le_add_left ..))
  rw [one_mul] at h
  rw [h,cast_mulCut,← pow_two]
  exact (enewton false a ha).1.symm

private theorem e1 (m : Bool) (a : ℕ) : E' m a 1 = P (clip domain (a%3)) (weightQ m) base 1 := by
  simp [E', E, P, powersetCard_one, sum_map]

private theorem e0 (m : Bool) (a : ℕ) : E' m a 0 = 1 := by
  simp [E', E]

private theorem cast_p1 (m : Bool) (a : ℕ) (ha : a=1 ∨ a=2 ∨ a=3) :
    (p m 1 a : ZMod (radix m)) = (E' m a 1 : ℕ) := by
  rw [e1, p_cast_small m 1 a ha (by decide) (by omega)]

private theorem cast_middle :
    (middle : ZMod (radix false)) = (2 * (E' false 3 2 * E' false 1 1 * E' false 2 1) : ℕ) := by
  rw [middle, cast_mulCut, cast_mulCut, cast_twiceE2 3 (by decide),
    cast_p1 false 1 (by decide), cast_p1 false 2 (by decide)]
  push_cast
  ring

private theorem cast_twoPairs :
    (twoPairs : ZMod (radix false)) = (4 * (E' false 1 2 * E' false 2 2) : ℕ) := by
  rw [twoPairs, cast_mulCut, cast_twiceE2 1 (by decide), cast_twiceE2 2 (by decide)]
  push_cast
  ring

private theorem cast_oneZero :
    (oneZero : ZMod (radix false)) = (2 * (E' false 3 1 * E' false 1 2 * E' false 2 1) : ℕ) := by
  rw [oneZero, cast_mulCut, cast_mulCut, cast_twiceE2 1 (by decide),
    cast_p1 false 3 (by decide), cast_p1 false 2 (by decide)]
  push_cast
  ring

private theorem cast_tripleZero :
    (tripleZero : ZMod (radix false)) = (6 * (E' false 3 3 * E' false 1 1) : ℕ) := by
  unfold tripleZero
  dsimp only
  rw [cast_mulCut, cast_sub_radix false _ _ 3
    (by have h := (mulCut_lt false (p false 1 3) (p false 2 3)).le; omega),
    cast_p1 false 1 (by decide)]
  push_cast
  simp only [cast_mulCut]
  have h := (enewton false 3 (by decide)).2.1
  linear_combination - (E' false 1 1 : ℕ) * h

private theorem cast_allZero :
    (allZero : ZMod (radix true)) = (24 * E' true 3 4 : ℕ) := by
  unfold allZero
  dsimp only
  rw [cast_sub_radix true _ _ 12 (by
    have h := (mulCut_lt true (mulCut true (p true 1 3) (p true 1 3)) (p true 2 3)).le
    have h' := (p_lt true 4 3).le
    omega)]
  push_cast
  simp only [cast_mulCut]
  have h := (enewton true 3 (by decide)).2.2 (by decide)
  rw [h]
  ring

private theorem product_E (a b c : ℕ) :
    E' false 3 a * E' false 1 b * E' false 2 c =
      ∑ x ∈ choices a b c, base ^ weight x := by
  classical
  unfold E' E choices
  simp only [weightQ, Bool.false_eq_true, if_false, Nat.div_one, show 3%3=0 by decide,
    show 1%3=1 by decide, show 2%3=2 by decide]
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul, sum_product, weight, pow_add]
  apply sum_congr rfl
  intro X _
  simp only [Finset.mul_sum]

private theorem digit_count (a b c d t v : ℕ) (hd : d ≤ cap false)
    (hsize : (choices a b c).card * t < base)
    (hcast : (v : ZMod (radix false)) =
      (t*(E' false 3 a * E' false 1 b * E' false 2 c) : ℕ)) :
    digit false v d = t * count a b c d := by
  classical
  rw [digit_cast_eq hd hcast, digit_spec, product_E, count]
  have hs : t * (∑ x ∈ choices a b c, base ^ weight x) =
      ∑ x ∈ range t ×ˢ choices a b c, base ^ weight x.2 := by
    simp [sum_product]
  rw [hs, sum_power_digit _ _ _ _ (by decide) (by simpa [Nat.mul_comm] using hsize)]
  rw [show ((range t ×ˢ choices a b c).filter (fun x => weight x.2 = d)) =
      range t ×ˢ ((choices a b c).filter (fun x => weight x = d)) by ext; simp [and_assoc]]
  simp

private theorem choices_card (a b c : ℕ) :
    (choices a b c).card = Nat.choose 212 a * (Nat.choose 212 b * Nat.choose 212 c) := by
  have h0 := class_eq 3 (by decide)
  have h1 := class_eq 1 (by decide)
  have h2 := class_eq 2 (by decide)
  change clip domain 0 = _ at h0
  change clip domain 1 = _ at h1
  change clip domain 2 = _ at h2
  simp [choices,h0,h1,h2,card_powersetCard]

set_option maxRecDepth 4096 in
private theorem digit_middle {d : ℕ} (hd : d ≤ cap false) :
    digit false middle d = 2*count 2 1 1 d :=
  digit_count 2 1 1 d 2 middle hd (by rw [choices_card]; decide) cast_middle

set_option maxRecDepth 4096 in
private theorem digit_twoPairs {d : ℕ} (hd : d ≤ cap false) :
    digit false twoPairs d = 4*count 0 2 2 d := by
  have h (a b c : ℕ) (ha : a = 1) :
      ((4*(b*c) : ℕ) : ZMod (radix false)) = (4*(a*b*c) : ℕ) := by rw [ha, one_mul]
  exact digit_count 0 2 2 d 4 twoPairs hd (by rw [choices_card]; decide)
    (cast_twoPairs.trans (h _ _ _ (e0 false 3)))

set_option maxRecDepth 4096 in
private theorem digit_tripleZero {d : ℕ} (hd : d ≤ cap false) :
    digit false tripleZero d = 6*count 3 1 0 d := by
  have h (a b c : ℕ) (hc : c = 1) :
      ((6*(a*b) : ℕ) : ZMod (radix false)) = (6*(a*b*c) : ℕ) := by rw [hc, mul_one]
  exact digit_count 3 1 0 d 6 tripleZero hd (by rw [choices_card]; decide)
    (cast_tripleZero.trans (h _ _ _ (e0 false 2)))

set_option maxRecDepth 4096 in
private theorem digit_oneZero {d : ℕ} (hd : d ≤ cap false) :
    digit false oneZero d = 2*count 1 2 1 d :=
  digit_count 1 2 1 d 2 oneZero hd (by rw [choices_card]; decide) cast_oneZero

private theorem weightQ_three (i : ℕ) (hi : i%3=0) : e i = 3 * weightQ true i := by
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  have he : e (3*j) = 3*(j*j*j) := by
    unfold e
    rw [show 3*j*(3*j)*(3*j)+1 = 9*(3*(j*j*j))+1 by ring,
      Nat.mul_add_div (by decide : 0<9)]
    rfl
  simp [weightQ, he]

set_option maxRecDepth 4096 in
private theorem digit_allZero (D : Finset ℕ) (hD : domain = D) {d : ℕ} (hd : d ≤ cap true) :
    digit true allZero d = 24*count 4 0 0 (3*d) := by
  classical
  rw [digit_cast_eq hd cast_allZero, digit_spec]
  let A := (clip D 0).powersetCard 4
  let f (s : Finset ℕ) := ∑ i ∈ s, weightQ true i
  have hE : E' true 3 4 = ∑ X ∈ A, base ^ f X := by simp only [E', E, A, f, ← hD]
  rw [hE]
  rw [show 24 * (∑ X ∈ A, base ^ f X) =
      ∑ x ∈ range 24 ×ˢ A, base ^ f x.2 by simp [sum_product]]
  have hcard : (range 24 ×ˢ A).card < base := by
    have h : clip D 0 = (range 212).map (indices 3) := hD ▸ (class_eq 3 (by decide))
    simp only [A,h,card_product,card_range,card_powersetCard,card_map]
    decide
  rw [sum_power_digit _ _ _ _ (by decide) hcard]
  rw [show ((range 24 ×ˢ A).filter (fun x => f x.2 = d)) =
      range 24 ×ˢ A.filter (fun x => f x = d) by ext; simp [and_assoc]]
  simp only [card_product,card_range]
  apply congrArg (24 * ·)
  unfold count choices
  rw [hD]
  apply card_bij (fun s _ => (s,∅,∅))
  · intro s hs
    obtain ⟨hs, hf⟩ := (mem_filter (s := A) (p := fun x => f x = d)).mp hs
    refine mem_filter.mpr ⟨by simpa [A] using hs, ?_⟩
    have hsum : ∑ i ∈ s, e i = 3*f s := by
      change ∑ i ∈ s, e i = 3 * ∑ i ∈ s, weightQ true i
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      exact weightQ_three i (mem_filter.mp ((mem_powersetCard.mp hs).1 hi)).2
    simp [weight,hsum,hf]
  · intro s _ t _ he
    exact congrArg Prod.fst he
  · intro p hp
    obtain ⟨hp, hw⟩ := mem_filter.mp hp
    obtain ⟨h₁,hrest⟩ := mem_product.mp hp
    obtain ⟨h₂,h₃⟩ := mem_product.mp hrest
    have hm : p.1 ∈ A ∧ p.2.1 = ∅ ∧ p.2.2 = ∅ := ⟨h₁, by simpa using h₂, by simpa using h₃⟩
    have hsum : ∑ i ∈ p.1, e i = 3*f p.1 := by
      change ∑ i ∈ p.1, e i = 3 * ∑ i ∈ p.1, weightQ true i
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      exact weightQ_three i (mem_filter.mp ((mem_powersetCard.mp hm.1).1 hi)).2
    simp [weight,hm.2.1,hm.2.2,hsum] at hw
    exact ⟨p.1,mem_filter.mpr ⟨hm.1,hw⟩, Prod.ext rfl (Prod.ext hm.2.1.symm hm.2.2.symm)⟩


private def zeroBatch : List (Nat × Nat × Nat) := [
  (196, 2, 0),
  (169, 1, 2),
  (2601, 3, 1),
  (1764, 3, 2),
  (8464, 4, 2),
  (8281, 5, 2),
  (10816, 5, 3),
  (11025, 8, 1),
  (38416, 8, 3),
  (12544, 9, 3),
  (33124, 8, 5),
  (67081, 10, 4),
  (123201, 4, 6),
  (63504, 7, 5),
  (213444, 12, 5),
  (270400, 14, 5),
  (142884, 10, 6),
  (194481, 8, 8),
  (246016, 15, 7),
  (207025, 16, 7),
  (207936, 14, 8),
  (200704, 16, 9),
  (283024, 18, 8),
  (692224, 20, 8),
  (992016, 15, 12),
  (313600, 18, 12),
  (529984, 25, 8),
  (1002001, 25, 9),
  (1537600, 22, 13),
  (705600, 30, 5),
  (1401856, 24, 14),
  (571536, 16, 11),
  (1411344, 16, 12),
  (1863225, 27, 12),
  (1147041, 19, 12),
  (2328676, 34, 9),
  (2143296, 18, 21),
  (3013696, 36, 9),
  (2350089, 34, 11),
  (3651921, 28, 17),
  (1132096, 36, 13),
  (3956121, 21, 17),
  (3705625, 38, 14),
  (2433600, 37, 15),
  (1587600, 20, 15),
  (5143824, 27, 18),
  (1192464, 31, 20),
  (2119936, 36, 21),
  (6036849, 29, 17),
  (7225344, 40, 18),
  (8555625, 21, 17),
  (4648336, 52, 9),
  (4293184, 44, 19),
  (2458624, 49, 15),
  (10061584, 42, 23),
  (8934121, 44, 23),
  (3312400, 41, 28),
  (9572836, 48, 22),
  (7338681, 38, 18),
  (4326400, 56, 16),
  (5531904, 48, 19),
  (6290064, 43, 25),
  (6350400, 34, 21),
  (6492304, 51, 26),
  (15093225, 45, 30),
  (5934096, 48, 28),
  (12355225, 47, 33),
  (13446889, 51, 30),
  (7683984, 44, 15),
  (11861136, 43, 34),
  (7958041, 59, 25),
  (17405584, 62, 23),
  (14017536, 44, 23),
  (10010896, 62, 25),
  (4064256, 33, 30),
  (7884864, 36, 24),
  (11336689, 61, 33),
  (16941456, 65, 24),
  (9144576, 43, 23),
  (28601104, 64, 34),
  (12054784, 67, 32),
  (22657600, 65, 35)
]
private def oneBatch : List (Nat × Nat × Nat) := [
  (11, 1, 0),
  (25175, 9, 1),
  (164295, 12, 5),
  (621995, 17, 10),
  (721367, 22, 9),
  (334855, 26, 6),
  (1127136, 27, 10),
  (1781335, 35, 11),
  (1172167, 35, 16),
  (3144711, 44, 18),
  (5101575, 45, 21),
  (11226967, 55, 13),
  (10931840, 59, 15),
  (18432711, 71, 17),
  (5888711, 69, 21),
  (19161047, 76, 15),
  (17895720, 68, 24),
  (21821355, 73, 23)
]
private def allBatch : List (Nat × Nat) := [
  (867, 0),
  (588, 0),
  (3675, 0),
  (41067, 5),
  (21168, 4),
  (71148, 1),
  (47628, 4),
  (64827, 5),
  (69312, 2),
  (330672, 2),
  (235200, 1),
  (190512, 12),
  (470448, 12),
  (621075, 2),
  (382347, 11),
  (714432, 5),
  (783363, 2),
  (1217307, 3),
  (1318707, 12),
  (811200, 1),
  (529200, 19),
  (1714608, 10),
  (397488, 5),
  (2012283, 12),
  (2408448, 1),
  (2851875, 22),
  (2446227, 15),
  (1843968, 6),
  (2096688, 7),
  (2116800, 21),
  (5031075, 3),
  (1978032, 3),
  (2561328, 23),
  (3953712, 6),
  (4672512, 19),
  (1354752, 26),
  (2628288, 33),
  (5647152, 6),
  (3048192, 31)
]

set_option maxHeartbeats 0 in
private theorem numerical :
    (zeroBatch.all (fun (d,m,_) => digit false middle d == 2*m) = true) ∧
    (zeroBatch.all (fun (d,_,p) => digit false twoPairs d == 4*p) = true) ∧
    (oneBatch.all (fun (d,o,_) => digit false oneZero d == 2*o) = true) ∧
    (oneBatch.all (fun (d,_,t) => digit false tripleZero d == 6*t) = true) ∧
    (allBatch.all (fun (d,a) => digit true allZero d == 24*a) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def witnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1, 10, 0, 1, 0, 0, 0),
  (2, 42, 0, 0, 2, 0, 0),
  (3, 39, 2, 0, 1, 0, 0),
  (4, 153, 1, 0, 3, 0, 0),
  (5, 126, 2, 0, 3, 0, 0),
  (6, 276, 2, 0, 4, 0, 0),
  (7, 273, 2, 0, 5, 0, 0),
  (8, 312, 3, 0, 5, 0, 0),
  (9, 315, 1, 0, 8, 0, 0),
  (10, 476, 0, 9, 0, 1, 0),
  (11, 588, 3, 0, 8, 0, 0),
  (12, 336, 3, 0, 9, 0, 0),
  (13, 546, 5, 0, 8, 0, 0),
  (14, 777, 4, 0, 10, 0, 0),
  (15, 1053, 6, 0, 4, 0, 5),
  (16, 756, 5, 0, 7, 0, 4),
  (17, 1216, 0, 12, 0, 5, 0),
  (18, 1386, 5, 0, 12, 0, 1),
  (19, 1560, 5, 0, 14, 0, 0),
  (20, 1134, 6, 0, 10, 0, 4),
  (21, 1323, 8, 0, 8, 0, 5),
  (22, 1488, 7, 0, 15, 0, 0),
  (23, 1365, 7, 0, 16, 0, 0),
  (24, 1368, 8, 0, 14, 0, 2),
  (25, 1344, 9, 0, 16, 0, 0),
  (26, 1596, 8, 0, 18, 0, 0),
  (27, 2366, 0, 17, 0, 10, 0),
  (28, 2496, 8, 0, 20, 0, 0),
  (29, 2988, 12, 0, 15, 0, 2),
  (30, 1680, 12, 0, 18, 0, 0),
  (31, 2548, 0, 22, 0, 9, 0),
  (32, 1736, 0, 26, 0, 6, 0),
  (33, 2184, 8, 0, 25, 0, 0),
  (34, 3003, 9, 0, 25, 0, 0),
  (35, 3720, 13, 0, 22, 0, 0),
  (36, 2520, 5, 0, 30, 0, 1),
  (37, 3185, 0, 27, 0, 10, 0),
  (38, 3552, 14, 0, 24, 0, 0),
  (39, 2268, 11, 0, 16, 0, 12),
  (40, 3564, 12, 0, 16, 0, 12),
  (41, 4095, 12, 0, 27, 0, 2),
  (42, 3213, 12, 0, 19, 0, 11),
  (43, 4578, 9, 0, 34, 0, 0),
  (44, 4392, 21, 0, 18, 0, 5),
  (45, 5208, 9, 0, 36, 0, 0),
  (46, 4004, 0, 35, 0, 11, 0),
  (47, 4599, 11, 0, 34, 0, 2),
  (48, 5733, 17, 0, 28, 0, 3),
  (49, 3192, 13, 0, 36, 0, 0),
  (50, 5967, 17, 0, 21, 0, 12),
  (51, 3248, 0, 35, 0, 16, 0),
  (52, 5775, 14, 0, 38, 0, 0),
  (53, 4680, 15, 0, 37, 0, 1),
  (54, 3780, 15, 0, 20, 0, 19),
  (55, 6804, 18, 0, 27, 0, 10),
  (56, 3276, 20, 0, 31, 0, 5),
  (57, 4368, 21, 0, 36, 0, 0),
  (58, 7371, 17, 0, 29, 0, 12),
  (59, 8064, 18, 0, 40, 0, 1),
  (60, 8775, 17, 0, 21, 0, 22),
  (61, 6468, 9, 0, 52, 0, 0),
  (62, 5320, 0, 44, 0, 18, 0),
  (63, 6216, 19, 0, 44, 0, 0),
  (64, 4704, 15, 0, 49, 0, 0),
  (65, 9516, 23, 0, 42, 0, 0),
  (66, 6776, 0, 45, 0, 21, 0),
  (67, 8967, 23, 0, 44, 0, 0),
  (68, 10052, 0, 55, 0, 13, 0),
  (69, 5460, 28, 0, 41, 0, 0),
  (70, 9282, 22, 0, 48, 0, 0),
  (71, 8127, 18, 0, 38, 0, 15),
  (72, 6240, 16, 0, 56, 0, 0),
  (73, 7056, 19, 0, 48, 0, 6),
  (74, 9919, 0, 59, 0, 15, 0),
  (75, 7524, 25, 0, 43, 0, 7),
  (76, 7560, 21, 0, 34, 0, 21),
  (77, 7644, 26, 0, 51, 0, 0),
  (78, 11655, 30, 0, 45, 0, 3),
  (79, 7308, 28, 0, 48, 0, 3),
  (80, 10545, 33, 0, 47, 0, 0),
  (81, 11001, 30, 0, 51, 0, 0),
  (82, 8316, 15, 0, 44, 0, 23),
  (83, 10332, 34, 0, 43, 0, 6),
  (84, 8463, 25, 0, 59, 0, 0),
  (85, 12516, 23, 0, 62, 0, 0),
  (86, 11232, 23, 0, 44, 0, 19),
  (87, 9492, 25, 0, 62, 0, 0),
  (88, 12880, 0, 71, 0, 17, 0),
  (89, 6048, 30, 0, 33, 0, 26),
  (90, 7280, 0, 69, 0, 21, 0),
  (91, 13132, 0, 76, 0, 15, 0),
  (92, 12691, 0, 68, 0, 24, 0),
  (93, 8424, 24, 0, 36, 0, 33),
  (94, 10101, 33, 0, 61, 0, 0),
  (95, 12348, 24, 0, 65, 0, 6),
  (96, 14014, 0, 73, 0, 23, 0),
  (97, 9072, 23, 0, 43, 0, 31),
  (98, 16044, 34, 0, 64, 0, 0),
  (99, 10416, 32, 0, 67, 0, 0),
  (100, 14280, 35, 0, 65, 0, 0),
]

private def rowOK (r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n,k,a,b,c,t,f) := r
  let d := k^2/9
  (0 < k && k ≤ 16044 && a+b+c+t+f == n) &&
  (if k^2%9 == 0 then
    (b == 0 && t == 0 && zeroBatch.contains (d,c,a)) &&
      (if k^2%27 == 0 then allBatch.contains (k^2/27,f) else f == 0)
   else k^2%9 == 1 && a == 0 && c == 0 && f == 0 && oneBatch.contains (d,b,t))

private theorem rowsOK : witnesses.all rowOK = true := by decide +kernel

private theorem coverage : (List.range 100).all
    (fun n => witnesses.any (fun r => r.1 == n+1)) = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem allZero_missing (D : Finset ℕ) (hD : domain = D)
    (k : ℕ) (h9 : k^2%9 = 0) (h27 : k^2%27 ≠ 0) :
    count 4 0 0 (k^2/9) = 0 := by
  unfold count choices
  rw [hD]
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hw⟩ := mem_filter.mp hp
  obtain ⟨h₁,hrest⟩ := mem_product.mp hp
  obtain ⟨h₂,h₃⟩ := mem_product.mp hrest
  have hm : p.1 ∈ (clip D 0).powersetCard 4 ∧ p.2.1 = ∅ ∧ p.2.2 = ∅ :=
    ⟨h₁, by simpa using h₂, by simpa using h₃⟩
  have hsum : ∑ i ∈ p.1, e i = 3*(∑ i ∈ p.1, weightQ true i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    exact weightQ_three i (mem_filter.mp ((mem_powersetCard.mp hm.1).1 hi)).2
  simp [weight,hm.2.1,hm.2.2,hsum] at hw
  omega

set_option maxRecDepth 4096 in
private theorem verified_row (n k a b c t f : ℕ) (h : rowOK (n,k,a,b,c,t,f) = true) :
    0 < k ∧ solCount k = n := by
  simp only [rowOK, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hkmax⟩,hn⟩, h⟩ := h
  have hcap : k^2/9 ≤ cap false := Nat.div_le_div_right (Nat.pow_le_pow_left hkmax 2)
  have hcap' : k^2/27 ≤ cap true := Nat.div_le_div_right (Nat.pow_le_pow_left hkmax 2)
  split at h
  · rename_i h9
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨hb,ht⟩,hmem⟩, hlast⟩ := h
    have hmem' := List.contains_iff_mem.mp hmem
    have hc := beq_iff_eq.mp (List.all_eq_true.mp numerical.1 _ hmem')
    have ha := beq_iff_eq.mp (List.all_eq_true.mp numerical.2.1 _ hmem')
    change digit false middle (k^2/9) = 2*c at hc
    change digit false twoPairs (k^2/9) = 4*a at ha
    rw [digit_middle hcap] at hc
    rw [digit_twoPairs hcap] at ha
    have hf : count 4 0 0 (k^2/9) = f := by
      split at hlast
      · rename_i h27
        have he := beq_iff_eq.mp
          (List.all_eq_true.mp numerical.2.2.2.2 _ (List.contains_iff_mem.mp hlast))
        change digit true allZero (k^2/27) = 24*f at he
        rw [digit_allZero domain rfl hcap'] at he
        have hd : 3*(k^2/27) = k^2/9 := by omega
        rw [hd] at he
        omega
      · rename_i h27
        rw [allZero_missing domain rfl k h9 h27, beq_iff_eq.mp hlast]
    refine ⟨hk,?_⟩
    rw [solCount_eq_zero k hkmax h9, hf]
    omega
  · simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hr,ha⟩,hc⟩,hf⟩, hmem⟩ := h
    have hm := List.contains_iff_mem.mp hmem
    have hb := beq_iff_eq.mp (List.all_eq_true.mp numerical.2.2.1 _ hm)
    have ht := beq_iff_eq.mp (List.all_eq_true.mp numerical.2.2.2.1 _ hm)
    change digit false oneZero (k^2/9) = 2*b at hb
    change digit false tripleZero (k^2/9) = 6*t at ht
    rw [digit_oneZero hcap] at hb
    rw [digit_tripleZero hcap] at ht
    refine ⟨hk,?_⟩
    rw [solCount_eq_one k hkmax hr]
    omega

private theorem checked_witnesses (n : ℕ) (hn : n ≤ 100) (hp : 1 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ solCount k = n := by
  have hm : n-1 ∈ List.range 100 := List.mem_range.mpr (by omega)
  obtain ⟨⟨j,k,a,b,c,t,f⟩, hmem, hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage _ hm)
  have he : j = n := (beq_iff_eq.mp hj).trans (by omega)
  subst j
  exact ⟨k,verified_row n k a b c t f (List.all_eq_true.mp rowsOK _ hmem)⟩

end CubeCertificate

theorem OMA.solution : OMA.R_oeis_a385409_R1.H1 := CubeCertificate.checked_witnesses
