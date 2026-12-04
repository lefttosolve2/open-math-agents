import OMAStatements.S_oeis_a284516

namespace OMA.S_oeis_a284516
open Finset

def GoodStream (f : ℕ → ℕ) : Prop :=
  (∀ i, f i < 10) ∧ (∀ i, ∃ j, f j = f i ∧ Nat.dist i j = f i + 1) ∧
  ∀ i j, i ≠ j → f i = f j → f i + 1 ≤ Nat.dist i j

def keeps (f : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∃ j ∈ s, f j = f i ∧ Nat.dist i j = f i + 1

def starts (s : Finset ℕ) : Finset ℕ := s.filter fun i => i = 0 ∨ i - 1 ∉ s

lemma starts_fill {s : Finset ℕ} {x : ℕ} (hx : x ∉ s) (hp : 0 < x) (hl : x-1 ∈ s) (hr : x+1 ∈ s) :
    starts (insert x s) = (starts s).erase (x+1) := by
  ext y
  simp only [starts, mem_filter, mem_insert, mem_erase]
  by_cases h₁ : y = x
  · subst y; simp [hx, hp.ne', hl]
  by_cases h₂ : y = x+1
  · subst y; simp [hr]
  by_cases h₃ : y-1 = x
  · omega
  simp [h₁, h₂, h₃]

lemma starts_subset (s : Finset ℕ) (x : ℕ) : starts (insert x s) ⊆ insert x (starts s) := by
  intro y
  simp only [starts, mem_filter, mem_insert]
  tauto

lemma starts_rise {s : Finset ℕ} {x : ℕ} (h : (starts s).card < (starts (insert x s)).card) :
    x ∉ s ∧ (x = 0 ∨ x-1 ∉ s) ∧ x+1 ∉ s := by
  have hx : x ∉ s := by
    intro hx
    simp [insert_eq_of_mem hx] at h
  have hs : starts (insert x s) = insert x (starts s) := by
    apply eq_of_subset_of_card_le (starts_subset s x)
    exact (card_insert_le _ _).trans (by omega)
  have hl : x = 0 ∨ x-1 ∉ s := by
    have hh : x ∈ starts (insert x s) := by rw [hs]; simp
    simp only [starts, mem_filter, mem_insert] at hh
    tauto
  refine ⟨hx, hl, ?_⟩
  intro hr
  have hm : x+1 ∈ starts s := by simp [starts, hr, hx]
  have hh : x+1 ∈ starts (insert x s) := by rw [hs]; exact mem_insert_of_mem hm
  simp [starts, hr] at hh

lemma interval_start {s : Finset ℕ} {n : ℕ} (hn : n ∈ s) :
    ∃ x ∈ starts s, x ≤ n ∧ ∀ y, x ≤ y → y ≤ n → y ∈ s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ∈ starts s
    · exact ⟨n, h, le_rfl, fun y h₁ h₂ => by rwa [show y = n by omega]⟩
    have hn' : n ≠ 0 ∧ n-1 ∈ s := by simpa [starts, hn, not_or] using h
    obtain ⟨x, hx, hxn, hxy⟩ := ih (n-1) (by omega) hn'.2
    exact ⟨x, hx, by omega, fun y hl hr => by
      rcases eq_or_lt_of_le hr with rfl | hr
      · exact hn
      · exact hxy y hl (by omega)⟩

def colors (f : ℕ → ℕ) (s a b : Finset ℕ) : Prop :=
  (∀ i ∈ a, 0 < i ∧ i-1 ∈ s ∪ a ∪ b ∧ i+1 ∈ s ∪ a ∪ b) ∧
  (∀ i ∈ a, i+1 ∉ a) ∧ (∀ i ∈ b, i+1 ∉ b) ∧ Disjoint a b ∧
  (∀ i ∈ a, f i ≠ 0 ∧ ∃ j ∈ b, f j = f i ∧ Nat.dist i j = f i + 1) ∧
  (∀ i ∈ b, f i ≠ 0 ∧ ∃ j ∈ a, f j = f i ∧ Nat.dist i j = f i + 1) ∧
  Disjoint s (a ∪ b)

lemma alternates {a b : Finset ℕ} (ha : ∀ i ∈ a, i+1 ∉ a) (hb : ∀ i ∈ b, i+1 ∉ b)
    (x k : ℕ) (h : ∀ i ≤ k, x+i ∈ a ∪ b) :
    (x+k ∈ a ↔ x ∈ a) ↔ k % 2 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := ih fun i hi => h i (by omega)
    have hx := h k (by omega)
    have hy := h (k+1) (by omega)
    simp only [mem_union, ← Nat.add_assoc] at hx hy
    have ht : x+k+1 ∈ a ↔ x+k ∉ a := by
      constructor
      · intro h₁ h₂; exact ha _ h₂ h₁
      · intro h₁
        rcases hy with hy | hy
        · exact hy
        · exact False.elim (hb _ (hx.resolve_left h₁) hy)
    rw [show x+(k+1) = x+k+1 by omega, ht]
    have hm : (k+1) % 2 = 0 ↔ ¬ k % 2 = 0 := by omega
    rw [hm, ← hh]
    tauto

lemma no_even_block {f : ℕ → ℕ} (hf : GoodStream f) (x : ℕ)
    (h : ∀ i < 15, f (x+i) = 2 ∨ f (x+i) = 4 ∨ f (x+i) = 6 ∨ f (x+i) = 8) : False := by
  let C : ℕ → ℕ := fun i => if f (x+i) = 2 then i/3 else 5 + (f (x+i)/2-2)*3 + i/5
  obtain ⟨i, hi, j, hj, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range 15) (t := range 14) (f := C) (by simp) (by
      intro i hi
      simp only [coe_range, Set.mem_Iio] at hi ⊢
      have hh := h i hi
      dsimp [C]
      rcases hh with hh | hh | hh | hh <;> rw [hh] <;> simp <;> omega)
  simp only [mem_range] at hi hj
  have hh := h i hi
  have hh' := h j hj
  have hsep (he : f (x+i) = f (x+j)) : f (x+i)+1 ≤ Nat.dist i j := by
    have hs := hf.2.2 (x+i) (x+j) (by omega) he
    unfold Nat.dist at *; omega
  unfold Nat.dist at hsep
  dsimp only [C] at heq
  rcases hh with h₁ | h₁ | h₁ | h₁
  all_goals rcases hh' with h₂ | h₂ | h₂ | h₂
  all_goals norm_num [h₁,h₂] at heq hsep <;> omega

lemma no_color_block {f : ℕ → ℕ} {s a b : Finset ℕ} (hf : GoodStream f) (hc : colors f s a b)
    (x : ℕ) (h : ∀ j, x ≤ j → j < x+35 → j ∈ a ∪ b) : False := by
  rcases hc with ⟨_, ha, hb, hd, hpa, hpb, _⟩
  apply no_even_block hf (x+10)
  intro i hi
  let t := x+10+i
  have ht := mem_union.mp (h t (by dsimp [t]; omega) (by dsimp [t]; omega))
  have hh : f t ≠ 0 ∧ ∃ j, ¬ (t ∈ a ↔ j ∈ a) ∧ Nat.dist t j = f t + 1 := by
    rcases ht with ht | ht
    · obtain ⟨hn, j, hj, _, hr⟩ := hpa t ht
      exact ⟨hn, j, fun H => (disjoint_left.mp hd (H.mp ht) hj), hr⟩
    · obtain ⟨hn, j, hj, _, hr⟩ := hpb t ht
      exact ⟨hn, j, fun H => (disjoint_left.mp hd (H.mpr hj) ht), hr⟩
  obtain ⟨hn, j, hj, he⟩ := hh
  have hlt := hf.1 t
  have hw : (Nat.dist t j) % 2 ≠ 0 := by
    intro hw
    unfold Nat.dist at hw he
    have hx' : x ≤ min t j := by dsimp [t] at *; omega
    have hy' : max t j < x+35 := by dsimp [t] at *; omega
    have hh := (alternates ha hb (min t j) (max t j - min t j) (fun l hl => h _ (by omega) (by omega))).mpr (by omega)
    have hz : min t j + (max t j - min t j) = max t j := by omega
    rw [hz] at hh
    rcases le_total t j with h | h
    · rw [min_eq_left h, max_eq_right h] at hh
      exact hj hh.symm
    · rw [min_eq_right h, max_eq_left h] at hh
      exact hj hh
  change f t = 2 ∨ f t = 4 ∨ f t = 6 ∨ f t = 8
  omega

lemma colored_bound {f : ℕ → ℕ} {s a b : Finset ℕ} (hf : GoodStream f) (hc : colors f s a b)
    (R : ℕ) (hR : ∀ i ∈ s, i < R) :
    (s ∪ a ∪ b).card ≤ R + (starts (s ∪ a ∪ b)).card * 35 := by
  classical
  let u := s ∪ a ∪ b
  refine (card_le_card (t := range R ∪ ((starts u).product (range 35)).image (fun p => max R p.1 + p.2)) ?_).trans ?_
  · intro n hn
    by_cases h : n < R
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨v, hv, hvn, hh⟩ := interval_start hn
    have hv' : max R v ≤ n := max_le (by omega) hvn
    have hx : n - max R v < 35 := by
      by_contra! hz
      apply no_color_block hf hc (max R v)
      intro j hj hk
      have hm := hh j (by omega) (by omega)
      have hj' : j ∉ s := fun H => by have := hR j H; omega
      change j ∈ s ∪ a ∪ b at hm
      simp only [mem_union] at hm ⊢
      tauto
    exact mem_union_right _ (mem_image.mpr ⟨(v,n-max R v), mem_product.mpr ⟨hv, mem_range.mpr hx⟩, by dsimp; omega⟩)
  · refine (card_union_le _ _).trans ?_
    rw [card_range]
    apply Nat.add_le_add_left
    refine card_image_le.trans ?_
    change ((starts u) ×ˢ range 35).card ≤ (starts u).card * 35
    rw [card_product, card_range]

lemma color_add {f : ℕ → ℕ} {s a b : Finset ℕ} {x y : ℕ}
    (hc : colors f s a b) (hx : x ∉ s ∪ a ∪ b) (hp : 0 < x)
    (hl : x-1 ∈ s ∪ a ∪ b) (hr : x+1 ∈ s ∪ a ∪ b)
    (hy : y ∉ insert x (s ∪ a ∪ b)) (hy₀ : y = 0 ∨ y-1 ∉ insert x (s ∪ a ∪ b))
    (hy₁ : y+1 ∉ insert x (s ∪ a ∪ b)) (hn : f x ≠ 0) (he : f y = f x)
    (hd : Nat.dist x y = f x + 1) : colors f s (insert x a) (insert y b) := by
  rcases hc with ⟨hs, ha, hb, hdis, hpa, hpb, hss⟩
  have eqs : s ∪ insert x a ∪ insert y b = insert y (insert x (s ∪ a ∪ b)) := by
    ext i; simp only [mem_union, mem_insert]; tauto
  refine ⟨?_, ?_, ?_, disjoint_left.mpr ?_, ?_, ?_, disjoint_left.mpr ?_⟩
  · intro i hi
    rw [eqs]
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨hp, mem_insert_of_mem (mem_insert_of_mem hl), mem_insert_of_mem (mem_insert_of_mem hr)⟩
    · obtain ⟨h₀, h₁, h₂⟩ := hs i hi
      exact ⟨h₀, mem_insert_of_mem (mem_insert_of_mem h₁), mem_insert_of_mem (mem_insert_of_mem h₂)⟩
  · intro i hi hi'
    rcases mem_insert.mp hi with rfl | hi
    · rcases mem_insert.mp hi' with h | h
      · omega
      · exact hx (by simpa only [Nat.add_sub_cancel] using (hs _ h).2.1)
    · rcases mem_insert.mp hi' with h | h
      · exact hx (h ▸ (hs i hi).2.2)
      · exact ha i hi h
  · intro i hi hi'
    rcases mem_insert.mp hi with rfl | hi
    · rcases mem_insert.mp hi' with h | h
      · omega
      · exact hy₁ (by simp [h])
    · rcases mem_insert.mp hi' with h | h
      · rcases hy₀ with h' | h'
        · omega
        · apply h'
          have : y-1 = i := by omega
          simp [this, hi]
      · exact hb i hi h
  · intro i hi hj
    simp only [mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact hy (by simp)
    · exact hx (by simp [hj])
    · exact hy (by simp [hi])
    · exact disjoint_left.mp hdis hi hj
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨hn, y, mem_insert_self _ _, he, hd⟩
    · obtain ⟨hn', j, hj, hh, hdd⟩ := hpa i hi
      exact ⟨hn', j, mem_insert_of_mem hj, hh, hdd⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨he.symm ▸ hn, x, mem_insert_self _ _, he.symm, by rwa [Nat.dist_comm, he]⟩
    · obtain ⟨hn', j, hj, hh, hdd⟩ := hpb i hi
      exact ⟨hn', j, mem_insert_of_mem hj, hh, hdd⟩
  · intro i hi H
    simp only [mem_union, mem_insert] at H
    rcases H with (rfl | H) | (rfl | H)
    · exact hx (by simp [hi])
    · exact disjoint_left.mp hss hi (mem_union_left _ H)
    · exact hy (by simp [hi])
    · exact disjoint_left.mp hss hi (mem_union_right _ H)

set_option maxHeartbeats 2000000 in
lemma eventual_zero {f : ℕ → ℕ} (hf : GoodStream f) (N : ℕ) :
    ∃ g, GoodStream g ∧ (∀ i ≤ N, g i = f i) ∧ ∃ R, ∀ i ≥ R, g i = 0 := by
  classical
  let P (s : Finset ℕ) := range (N+1) ⊆ s ∧ keeps f s
  have hP : ∃ s, P s := by
    choose p he hd using hf.2.1
    refine ⟨range (N+1) ∪ (range (N+1)).image p, subset_union_left, ?_⟩
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact ⟨p i, mem_union_right _ (mem_image_of_mem p hi), he i, hd i⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact ⟨j, mem_union_left _ hj, (he j).symm, by rw [Nat.dist_comm, he, hd]⟩
  have exmin : ∃ k, ∃ s, P s ∧ (starts s).card = k := by
    obtain ⟨s, hs⟩ := hP
    exact ⟨_, s, hs, rfl⟩
  obtain ⟨s, hs, hsc⟩ := Nat.find_spec exmin
  let Q (a b : Finset ℕ) := colors f s a b ∧ P (s ∪ a ∪ b) ∧ (starts (s ∪ a ∪ b)).card = Nat.find exmin
  let R := s.sup id + 1
  have hR : ∀ i ∈ s, i < R := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let M := R + Nat.find exmin * 35
  let t := (range (M+1)).filter (fun k => ∃ a b, Q a b ∧ (s ∪ a ∪ b).card = k)
  have ht : t.Nonempty := by
    refine ⟨s.card, mem_filter.mpr ⟨?_, ∅, ∅, ?_, by simp⟩⟩
    · have h : colors f s ∅ ∅ := by simp [colors]
      have hb : s.card ≤ M := by simpa only [union_empty, hsc] using colored_bound hf h R hR
      exact mem_range.mpr (Nat.lt_succ_of_le hb)
    · exact ⟨by simp [colors], by simpa using hs, by simpa using hsc⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image t id ht
  obtain ⟨a,b,⟨hc, hp, hcard⟩, hk'⟩ := (mem_filter.mp hk).2
  let u := s ∪ a ∪ b
  change (starts u).card = Nat.find exmin at hcard
  let g i := if i ∈ u then f i else 0
  refine ⟨g, ⟨fun i => by dsimp [g]; split <;> simp [hf.1 i], ?_, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ u
    · obtain ⟨y, hy, he, hd⟩ := hp.2 x hx
      change y ∈ u at hy
      exact ⟨y, by simpa [g, hx, hy], by simpa [g, hx]⟩
    · have hx0 : g x = 0 := by simp [g, hx]
      have hxp : 0 < x := by
        by_contra! hh
        exact hx (hp.1 (mem_range.mpr (by omega)))
      by_cases hL : g (x-1) = 0
      · exact ⟨x-1, by rw [hL,hx0], by rw [hx0]; unfold Nat.dist; omega⟩
      by_cases hR' : g (x+1) = 0
      · exact ⟨x+1, by rw [hR',hx0], by rw [hx0]; unfold Nat.dist; omega⟩
      exfalso
      have hl : x-1 ∈ u := by by_contra H; exact hL (by simp [g,H])
      have hr : x+1 ∈ u := by by_contra H; exact hR' (by simp [g,H])
      obtain ⟨y, he, hd⟩ := hf.2.1 x
      have hn : f x ≠ 0 := by
        intro H
        rw [H] at he hd
        unfold Nat.dist at hd
        have hy : y = x-1 ∨ y = x+1 := by omega
        rcases hy with rfl | rfl
        · exact hL (by simpa [g,hl])
        · exact hR' (by simpa [g,hr])
      let v := insert y (insert x u)
      have hsub : u ⊆ v := (subset_insert _ _).trans (subset_insert _ _)
      have hv : P v := by
        refine ⟨hp.1.trans hsub, ?_⟩
        intro i hi
        simp only [v, mem_insert] at hi
        rcases hi with rfl | rfl | hi
        · exact ⟨x, by simp [v], he.symm, by rwa [Nat.dist_comm, he]⟩
        · exact ⟨y, by simp [v], he, hd⟩
        · obtain ⟨j,hj,hj',hj''⟩ := hp.2 i hi
          exact ⟨j,hsub hj,hj',hj''⟩
      have hm : Nat.find exmin ≤ (starts v).card := Nat.find_min' exmin ⟨v,hv,rfl⟩
      have hdrop : (starts (insert x u)).card + 1 = Nat.find exmin := by
        have hmem : x+1 ∈ starts u := by simp [starts,hr,hx]
        rw [starts_fill hx hxp hl hr, card_erase_of_mem hmem, ← hcard]
        have := card_pos.mpr ⟨x+1, hmem⟩
        omega
      have hinc : (starts (insert x u)).card < (starts v).card := by omega
      have hvcard : (starts v).card = Nat.find exmin := by
        have hle := (card_le_card (starts_subset (insert x u) y)).trans (card_insert_le _ _)
        change (starts v).card ≤ (starts (insert x u)).card + 1 at hle
        omega
      obtain ⟨hy,hy₀,hy₁⟩ := starts_rise hinc
      have hc' := color_add hc hx hxp hl hr hy hy₀ hy₁ hn he hd
      have hv' : s ∪ insert x a ∪ insert y b = v := by
        ext i; simp only [v,u,mem_insert,mem_union]; tauto
      have hQ : Q (insert x a) (insert y b) := ⟨hc', by rwa [hv'], by rwa [hv']⟩
      have hb := colored_bound hf hc' R hR
      rw [hv', hvcard] at hb
      have hm' : v.card ∈ t := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb), _, _, hQ, congrArg Finset.card hv'⟩
      have hh : v.card ≤ k := hmax _ hm'
      have hlt : u.card < v.card := card_lt_card ⟨hsub, fun H => hx (H (mem_insert_of_mem (mem_insert_self _ _)))⟩
      change u.card = k at hk'
      omega
  · intro i j hn he
    by_cases hi : i ∈ u
    · by_cases hj : j ∈ u
      · simp [g, hi, hj] at he ⊢
        exact hf.2.2 i j hn he
      · have hh : g i = 0 := by simpa only [g, if_neg hj] using he
        rw [hh]; unfold Nat.dist; omega
    · rw [show g i = 0 from if_neg hi]
      unfold Nat.dist; omega
  · intro i hi
    have hh : i ∈ u := hp.1 (mem_range.mpr (by omega : i < N+1))
    exact if_pos hh
  · refine ⟨u.sup id + 1, fun i hi => ?_⟩
    have hnot : i ∉ u := fun hm => by have := Finset.le_sup (f := id) hm; change i ≤ u.sup id at this; omega
    exact if_neg hnot

def cofinalPos (f : ℕ → ℕ) : Prop := ∀ N, ∃ i > N, 0 < f i

def word (n : ℕ) := (Nat.digits 10 n).reverse
def pref (a : ℕ → ℕ) (n : ℕ) := (List.range n).flatMap (fun j => word (a j))
def pos (a : ℕ → ℕ) (n : ℕ) := (pref a n).length

@[simp] lemma pref_zero (a : ℕ → ℕ) : pref a 0 = [] := rfl
lemma pref_succ (a : ℕ → ℕ) (n : ℕ) : pref a (n+1) = pref a n ++ word (a n) := by
  simp [pref, List.range_succ]
lemma pos_succ (a : ℕ → ℕ) (n : ℕ) : pos a (n+1) = pos a n + (word (a n)).length := by simp [pos, pref_succ]
lemma pref_agree {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) : pref a n = pref b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pref_succ, pref_succ, ih (fun j hj => h j (by omega)), h n (by omega)]
lemma word_ne {n : ℕ} (hn : 0 < n) : word n ≠ [] := by
  intro h
  have hh : Nat.digits 10 n = [] := by simpa [word] using h
  have hh' := Nat.ofDigits_digits 10 n
  rw [hh] at hh'
  simp at hh'
  omega
lemma pos_strict {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) : StrictMono (pos a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [pos_succ]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (word_ne (ha n)))
lemma pos_ge {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (n : ℕ) : n ≤ pos a n := by
  induction n with
  | zero => omega
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (pos_strict ha (Nat.lt_succ_self n)))
lemma pref_prefix (a : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : (pref a m).IsPrefix (pref a n) := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [pref_succ]; exact ih.trans (List.prefix_append _ _)
lemma get_pref {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {i n : ℕ} (h : i < pos a n) :
    digitAt a i = (pref a n).getD i 0 := by
  have hh : i < pos a (i+1) := by have := pos_ge ha (i+1); omega
  change (pref a (i+1)).getD i 0 = _
  have hcast {l l' : List ℕ} (hi : i < l.length) : (l++l').getD i 0 = l.getD i 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
  rcases le_total (i+1) n with hn | hn
  · obtain ⟨l, hl⟩ := pref_prefix a hn
    rw [← hl]
    exact (hcast hh).symm
  · obtain ⟨l, hl⟩ := pref_prefix a hn
    rw [← hl]
    exact hcast h
lemma at_term {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (n i : ℕ) (hi : i < (word (a n)).length) :
    digitAt a (pos a n + i) = (word (a n)).getD i 0 := by
  rw [get_pref ha (n := n+1) (by rw [pos_succ]; omega), pref_succ]
  rw [List.getD_append_right _ _ _ _ (show (pref a n).length ≤ pos a n+i by exact Nat.le_add_right _ _)]
  simp [pos]

lemma word_head {n : ℕ} (hn : 0 < n) : 0 < (word n).getD 0 0 := by
  unfold word
  have hd : Nat.digits 10 n ≠ [] := by
    intro h
    apply word_ne hn
    simp [word, h]
  rw [List.getD_eq_getElem _ _ (by simp [List.length_pos_iff, hd]), List.getElem_reverse]
  simpa only [List.getLast_eq_getElem, Nat.sub_zero] using Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hn.ne')

lemma at_pos {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (n : ℕ) : 0 < digitAt a (pos a n) := by
  simpa using (at_term ha n 0 (List.length_pos_iff.mpr (word_ne (ha n)))) ▸ word_head (ha n)

lemma valid_stream {a : ℕ → ℕ} (h : Valid a) : GoodStream (digitAt a) := by
  rcases h with ⟨_, _, hp, hs⟩
  refine ⟨?_, fun i => ?_, fun i j he hd => (hs i).2 j he.symm hd.symm⟩
  · intro i
    have hi : i < pos a (i+1) := by have := pos_ge hp (i+1); omega
    rw [get_pref hp hi, List.getD_eq_getElem _ _ hi]
    have hm := List.getElem_mem (l := pref a (i+1)) (n := i) hi
    simp only [pref, List.mem_flatMap, word, List.mem_reverse] at hm
    obtain ⟨n, _, hn⟩ := hm
    exact Nat.digits_lt_base (by decide) hn
  · obtain ⟨j, _, hj, hd⟩ := (hs i).1
    exact ⟨j, hj, hd⟩
lemma valid_of_stream {a : ℕ → ℕ} (h₁ : a 0 = 1) (h₂ : Function.Injective a)
    (h₃ : ∀ n, 0 < a n) (h₄ : GoodStream (digitAt a)) : Valid a := by
  refine ⟨h₁, h₂, h₃, fun i => ⟨?_, fun j hj hd => h₄.2.2 i j hj.symm hd.symm⟩⟩
  obtain ⟨j, h, hd⟩ := h₄.2.1 i
  exact ⟨j, fun H => by subst j; simp at hd, h, hd⟩

lemma good_pos_cofinal {a : ℕ → ℕ} (ha : Valid a) : cofinalPos (digitAt a) :=
  fun N => ⟨pos a (N+1), by have := pos_ge ha.2.2.1 (N+1); omega, at_pos ha.2.2.1 _⟩

def slice (f : ℕ → ℕ) (p k : ℕ) := (List.range k).map (fun i => f (p+i))
def value (f : ℕ → ℕ) (p k : ℕ) := Nat.ofDigits 10 (slice f p k).reverse

lemma word_value {f : ℕ → ℕ} (hf : ∀ i, f i < 10) {p k : ℕ} (hp : 0 < f p) (hk : 0 < k) :
    word (value f p k) = slice f p k := by
  unfold word value
  rw [Nat.digits_ofDigits, List.reverse_reverse]
  · decide
  · intro d hd
    simp only [slice, List.mem_reverse, List.mem_map] at hd
    obtain ⟨j, _, rfl⟩ := hd
    exact hf _
  · intro hn
    rw [List.getLast_reverse]
    cases k with
    | zero => omega
    | succ k => simpa [slice, List.range_succ_eq_map] using hp.ne'

@[simp] lemma slice_length (f : ℕ → ℕ) (p k : ℕ) : (slice f p k).length = k := by simp [slice]
lemma slice_get (f : ℕ → ℕ) (p k i : ℕ) (hi : i < k) : (slice f p k).getD i 0 = f (p+i) := by
  rw [List.getD_eq_getElem _ _ (by simpa)]
  simp [slice]
lemma slice_cat (f : ℕ → ℕ) (p k l : ℕ) : slice f p k ++ slice f (p+k) l = slice f p (k+l) := by
  simp [slice, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]
lemma slice_eq {f g : ℕ → ℕ} {p q k : ℕ} (h : ∀ i < k, f (p+i) = g (q+i)) : slice f p k = slice g q k := by
  unfold slice
  apply List.map_congr_left
  simpa using h
lemma term_matches {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (n : ℕ) :
    slice (digitAt a) (pos a n) (word (a n)).length = word (a n) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂, slice_get _ _ _ _ h₂, at_term ha n i h₂]
lemma pref_matches {a : ℕ → ℕ} {f : ℕ → ℕ} (ha : ∀ n, 0 < a n) (n : ℕ)
    (hf : ∀ i < pos a n, f i = digitAt a i) : pref a n = slice f 0 (pos a n) := by
  apply List.ext_getElem
  · simp [pos]
  · intro i h₁ h₂
    have h := hf i h₁
    rw [get_pref ha h₁, List.getD_eq_getElem _ _ h₁] at h
    rw [← List.getD_eq_getElem _ 0 h₂, slice_get f 0 (pos a n) i h₁, Nat.zero_add, h]

set_option maxHeartbeats 1000000 in
lemma extend {f : ℕ → ℕ} (hf : GoodStream f) (hc : cofinalPos f) (a : ℕ → ℕ) (n : ℕ)
    (hn : 0 < n) (h₁ : a 0 = 1) (h₂ : Set.InjOn a (Set.Iio n)) (h₃ : ∀ i < n, 0 < a i)
    (h₄ : pref a n = slice f 0 (pos a n)) (h₅ : 0 < f (pos a n)) :
    ∃ b, Valid b ∧ ∀ i < n, b i = a i := by
  classical
  let M := (range n).sup (fun i => (word (a i)).length)
  choose next hnext hp using hc
  let cut : ℕ → ℕ := Nat.rec (pos a n) (fun _ p => next (p+p+M))
  let k (i : ℕ) := cut (i+1) - cut i
  have hk (i) : cut i + M < k i := by
    have h := hnext (cut i+cut i+M)
    change _ < cut (i+1) at h
    dsimp [k]; omega
  have hkpos (i) : 0 < k i := by have := hk i; omega
  have hcut (i) : cut i + k i = cut (i+1) := by have := hk i; dsimp [k] at *; omega
  have hcpos (i) : 0 < f (cut i) := by
    cases i with
    | zero => exact h₅
    | succ i => exact hp _
  have hkmono : StrictMono k := by
    apply strictMono_nat_of_lt_succ
    intro i
    have := hk (i+1)
    have := hcut i
    omega
  let b i := if i < n then a i else value f (cut (i-n)) (k (i-n))
  have hb (i) (hi : n ≤ i) : word (b i) = slice f (cut (i-n)) (k (i-n)) := by
    rw [show b i = _ by exact if_neg (not_lt.mpr hi), word_value hf.1 (hcpos _) (hkpos _)]
  have hbp : ∀ i, 0 < b i := by
    intro i
    by_cases h : i < n
    · simpa [b, h] using h₃ i h
    · by_contra! h'
      have h'' := hb i (by omega)
      have hz : b i = 0 := by omega
      have H := congrArg List.length h''
      simp [hz, word, Nat.digits_zero] at H
      exact (hkpos _).ne' H.symm
  have hinj : Function.Injective b := by
    intro i j he
    by_cases hi : i < n <;> by_cases hj : j < n
    · exact h₂ hi hj (by simpa [b,hi,hj] using he)
    · have hle : (word (a i)).length ≤ M := le_sup (f := fun i => (word (a i)).length) (mem_range.mpr hi)
      have he' := congrArg (fun u => (word u).length) he
      change (word (b i)).length = (word (b j)).length at he'
      rw [show b i = a i by exact if_pos hi, hb j (by omega), slice_length] at he'
      have := hk (j-n)
      omega
    · have hle : (word (a j)).length ≤ M := le_sup (f := fun i => (word (a i)).length) (mem_range.mpr hj)
      have he' := congrArg (fun u => (word u).length) he
      change (word (b i)).length = (word (b j)).length at he'
      rw [show b j = a j by exact if_pos hj, hb i (by omega), slice_length] at he'
      have := hk (i-n)
      omega
    · have he' := congrArg (fun u => (word u).length) he
      change (word (b i)).length = (word (b j)).length at he'
      rw [hb i (by omega), hb j (by omega), slice_length, slice_length] at he'
      have := hkmono.injective he'
      omega
  have hpref (i) : pref b (n+i) = slice f 0 (cut i) := by
    induction i with
    | zero =>
      change pref b n = slice f 0 (pos a n)
      rw [pref_agree (a := b) (b := a) (fun i hi => if_pos hi)]
      exact h₄
    | succ i ih =>
      rw [show n+i.succ = (n+i)+1 by omega, pref_succ, ih, hb _ (by omega)]
      simp only [Nat.add_sub_cancel_left]
      simpa [hcut i] using slice_cat f 0 (cut i) (k i)
  have hdig : digitAt b = f := by
    funext i
    have hp : pos b (n+(i+1)) = cut (i+1) := by simp [pos, hpref]
    have hi : i < pos b (n+(i+1)) := by have := pos_ge hbp (n+(i+1)); omega
    rw [get_pref hbp hi, hpref, slice_get _ _ _ _ (by omega), Nat.zero_add]
  refine ⟨b, valid_of_stream (by simpa [b,hn]) hinj hbp (hdig ▸ hf), fun i hi => if_pos hi⟩

lemma append_term {a f : ℕ → ℕ} (ha : Valid a) (hf : GoodStream f) (hcf : cofinalPos f)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hnew : ∀ i < n, a i ≠ m)
    (hpast : ∀ i < pos a n, f i = digitAt a i)
    (hword : slice f (pos a n) (word m).length = word m)
    (hnext : 0 < f (pos a n + (word m).length)) :
    ∃ b, Valid b ∧ b n = m ∧ ∀ i < n, b i = a i := by
  let c := Function.update a n m
  have hc (i) (hi : i < n) : c i = a i := Function.update_of_ne (by omega) _ _
  have hcn : c n = m := Function.update_self _ _ _
  have hpre : pref c (n+1) = slice f 0 (pos a n + (word m).length) := by
    rw [pref_succ, pref_agree hc, pref_matches ha.2.2.1 n hpast, hcn]
    simpa only [Nat.zero_add, hword] using slice_cat f 0 (pos a n) (word m).length
  have hpos : pos c (n+1) = pos a n + (word m).length := by simp [pos, hpre]
  obtain ⟨b, hb, he⟩ := extend hf hcf c (n+1) (by omega) ((hc 0 hn).trans ha.1) (by
    intro i hi j hj he
    change i < n+1 at hi
    change j < n+1 at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ha.2.1 (by simpa [hc i hi, hc j hj] using he)
    · exact False.elim (hnew i hi (by simpa [hc i hi, hcn] using he))
    · exact False.elim (hnew j hj (by simpa [hc j hj, hcn] using he.symm))
    · rfl) (by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [hc i hi]; exact ha.2.2.1 i
      · rwa [hcn]) (by rwa [hpos]) (by rwa [hpos])
  exact ⟨b, hb, (he n (by omega)).trans hcn, fun i hi => (he i (by omega)).trans (hc i hi)⟩

def splice (f g : ℕ → ℕ) (p q i : ℕ) : ℕ := if i < p then f i else g (q+i-p)
def contextMatch (f g : ℕ → ℕ) (p q : ℕ) : Prop := ∀ k < 20, f (p-20+k) = g (q-20+k)

lemma splice_l (f g : ℕ → ℕ) (p q i : ℕ) (hi : i < p) : splice f g p q i = f i := if_pos hi
lemma splice_r (f g : ℕ → ℕ) (p q i : ℕ) : splice f g p q (p+i) = g (q+i) := by
  rw [splice, if_neg (by omega), show q+(p+i)-p=q+i by omega]

lemma good_splice {f g : ℕ → ℕ} {p q : ℕ} (hf : GoodStream f) (hg : GoodStream g)
    (hp : 20 ≤ p) (hq : 20 ≤ q) (he : contextMatch f g p q) : GoodStream (splice f g p q) := by
  let w := splice f g p q
  change GoodStream w
  have hf' : ∀ i < p, w i = f i := fun i hi => if_pos hi
  have hg' : ∀ i ≥ p-20, w i = g (q+i-p) := by
    intro i hi
    by_cases h : i < p
    · rw [hf' i h]
      simpa only [show p-20+(i-(p-20)) = i by omega, show q-20+(i-(p-20)) = q+i-p by omega] using he (i-(p-20)) (by omega)
    · exact if_neg h
  have hs : ∀ i, w i < 10 := by intro i; dsimp [w, splice]; split <;> first | apply hf.1 | apply hg.1
  refine ⟨hs, ?_, ?_⟩
  · intro i
    by_cases h : i+10 < p
    · obtain ⟨j, hj, hd⟩ := hf.2.1 i
      have hb := hf.1 i
      unfold Nat.dist at hd
      refine ⟨j, ?_, ?_⟩ <;> rw [hf' i (by omega)]
      · rwa [hf' j (by omega)]
      · exact hd
    · have hi : p-20 ≤ i := by omega
      obtain ⟨j, hj, hd⟩ := hg.2.1 (q+i-p)
      have hb := hg.1 (q+i-p)
      unfold Nat.dist at hd
      have hj' : p-20 ≤ p+j-q := by omega
      have hj'' : q+(p+j-q)-p = j := by omega
      refine ⟨p+j-q, ?_, ?_⟩
      · rwa [hg' i hi, hg' _ hj', hj'']
      · rw [hg' i hi]; unfold Nat.dist; omega
  · intro i j hne heq
    by_contra! hd
    have hb := hs i
    unfold Nat.dist at hd
    by_cases h : i+10 < p
    · have hi := hf' i (by omega)
      have hj := hf' j (by omega)
      have hh := hf.2.2 i j hne (by rw [← hi, ← hj, heq])
      rw [← hi] at hh
      exact (not_le_of_gt hd) hh
    · have hi := hg' i (by omega)
      have hj := hg' j (by omega)
      have hh := hg.2.2 (q+i-p) (q+j-p) (by omega) (by rw [← hi, ← hj, heq])
      rw [← hi] at hh
      unfold Nat.dist at hh
      omega

lemma cof_splice {f g : ℕ → ℕ} {p q : ℕ} (hg : cofinalPos g) : cofinalPos (splice f g p q) := by
  intro N
  obtain ⟨i, hi, hp⟩ := hg (N+q)
  exact ⟨p+i-q, by omega, by simpa [splice, show ¬ (p+i-q < p) by omega, show q+(p+i-q)-p=i by omega]⟩

def pad (f : ℕ → ℕ) (i : ℕ) := if i < 20 then 0 else f (i-20)
lemma pad_right (f : ℕ → ℕ) (i : ℕ) : pad f (20+i) = f i := by simp [pad]

lemma good_pad {f : ℕ → ℕ} (hf : GoodStream f) : GoodStream (pad f) := by
  refine ⟨fun i => by unfold pad; split <;> first | decide | apply hf.1, ?_, ?_⟩
  · intro i
    by_cases hi : i < 20
    · let j := if i = 0 then 1 else i-1
      have hj : j < 20 := by dsimp [j]; split <;> omega
      refine ⟨j, by simp [pad, hi, hj], ?_⟩
      rw [pad, if_pos hi]; unfold Nat.dist
      dsimp [j]; split <;> omega
    · obtain ⟨j, hj, hd⟩ := hf.2.1 (i-20)
      refine ⟨j+20, ?_, ?_⟩
      · simpa [pad, hi] using hj
      · simp [pad, hi]; unfold Nat.dist at *; omega
  · intro i j hj hd
    by_cases hi : pad f i = 0
    · rw [hi]; unfold Nat.dist; omega
    · have hi' : ¬ i < 20 := fun h => hi (if_pos h)
      have hj' : ¬ j < 20 := fun h => hi (hd.trans (if_pos h))
      simp [pad, hi', hj'] at hd ⊢
      have hh := hf.2.2 (i-20) (j-20) (by omega) hd
      unfold Nat.dist at *; omega

lemma cof_pad {f : ℕ → ℕ} (hf : cofinalPos f) : cofinalPos (pad f) := by
  intro N
  obtain ⟨i, hi, hp⟩ := hf N
  exact ⟨i+20, by omega, by simpa [pad]⟩

def seedCore (r : ℕ) := ([1,2,1,3,2,0,0,3,0,0] : List ℕ).getD r 0
def seed (i : ℕ) := seedCore (i%10)

lemma seed_forward (i j : ℕ) (hj : i < j) (he : seed i = seed j) : seed i + 1 ≤ j-i := by
  have hB : ∀ r : Fin 10, seedCore r < 4 := by decide
  have hC : ∀ (r : Fin 10) (d : Fin 4), 0 < d.val → seedCore r = seed (r.val+d.val) → seedCore r + 1 ≤ d.val := by decide
  have hi := Nat.mod_lt i (by decide : 0 < 10)
  have hb := hB ⟨i%10,hi⟩
  change seed i < 4 at hb
  by_cases h : j-i < 4
  · have hc := hC ⟨i%10,hi⟩ ⟨j-i,h⟩ (by dsimp; omega)
    change (seed i = seed (i%10+(j-i))) → seed i + 1 ≤ j-i at hc
    have hr : (i%10+(j-i))%10 = j%10 := by omega
    apply hc
    simpa [seed, hr] using he
  · omega

lemma good_seed : GoodStream seed := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h : ∀ r : Fin 10, seedCore r < 10 := by decide
    exact h ⟨i%10,Nat.mod_lt _ (by decide)⟩
  · intro i
    have h : ∀ r : Fin 10, ∃ s : Fin 10, seedCore s = seedCore r ∧ Nat.dist r.val s.val = seedCore r + 1 := by decide
    obtain ⟨s, he, hd⟩ := h ⟨i%10,Nat.mod_lt _ (by decide)⟩
    change Nat.dist (i%10) s.val = seed i+1 at hd
    have hs := s.isLt
    have hh : (i-i%10+s.val)%10=s.val := by omega
    refine ⟨i-i%10+s.val, ?_, ?_⟩
    · simpa [seed, hh] using he
    · unfold Nat.dist at *; omega
  · intro i j hn he
    rcases lt_or_gt_of_ne hn with h | h
    · have := seed_forward i j h he
      unfold Nat.dist; omega
    · have := seed_forward j i h he.symm
      unfold Nat.dist; omega

lemma cof_seed : cofinalPos seed := by
  intro N
  exact ⟨10*(N+1), by omega, by simp [seed, seedCore]⟩

lemma valid_exists : ∃ b, Valid b := by
  obtain ⟨b, hb, _⟩ := extend good_seed cof_seed (fun _ => 1) 1 (by decide) rfl (by
    intro i hi j hj _
    change i < 1 at hi
    change j < 1 at hj
    omega) (by simp) (by decide) (by decide)
  exact ⟨b, hb⟩

lemma agree_digit {a b : ℕ → ℕ} {i : ℕ} (h : ∀ j ≤ i, a j = b j) : digitAt a i = digitAt b i := by
  unfold digitAt
  congr 1
  apply List.flatMap_congr
  intro j hj
  rw [h j (by simpa using hj)]

lemma valid_closed {a : ℕ → ℕ} (h : ∀ n, ∃ b, Valid b ∧ ∀ i < n, a i = b i) : Valid a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb, he⟩ := h 1
    exact (he 0 (by omega)).trans hb.1
  · intro i j heq
    obtain ⟨b, hb, he⟩ := h (i+j+1)
    exact hb.2.1 (by simpa [← he i (by omega), ← he j (by omega)] using heq)
  · intro i
    obtain ⟨b, hb, he⟩ := h (i+1)
    rw [he i (by omega)]
    exact hb.2.2.1 i
  · intro i
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hb, he⟩ := h (i+11)
      have hi : digitAt a i = digitAt b i := agree_digit (fun j hj => he j (by omega))
      obtain ⟨j, hj, hj', hd⟩ := (hb.2.2.2 i).1
      have hlt := (valid_stream hb).1 i
      have hdist : j < i+11 := by unfold Nat.dist at hd; omega
      have hje : digitAt a j = digitAt b j := agree_digit (fun k hk => he k (by omega))
      exact ⟨j,hj, hje.trans (hj'.trans hi.symm), hd.trans (congrArg (·+1) hi.symm)⟩
    · intro j hn heq
      obtain ⟨b, hb, he⟩ := h (i+j+1)
      have hi : digitAt a i = digitAt b i := agree_digit (fun k hk => he k (by omega))
      have hj : digitAt a j = digitAt b j := agree_digit (fun k hk => he k (by omega))
      rw [hi]
      exact (hb.2.2.2 i).2 j hn (hj.symm.trans (heq.trans hi))

def Greedy (a : ℕ → ℕ) : Prop := ∀ n b, Valid b → (∀ i < n, b i = a i) → a n ≤ b n

set_option maxHeartbeats 1000000 in
lemma least_exists : ∃ a, Valid a ∧ Greedy a := by
  classical
  obtain ⟨base, hb⟩ := valid_exists
  have hs (n : ℕ) (b : {b // Valid b}) : ∃ c : {b // Valid b}, (∀ j < n, c.1 j = b.1 j) ∧
      ∀ d : {b // Valid b}, (∀ j < n, d.1 j = b.1 j) → c.1 n ≤ d.1 n := by
    let P k := ∃ d : {b // Valid b}, (∀ j < n, d.1 j = b.1 j) ∧ d.1 n = k
    have he : ∃ k, P k := ⟨b.1 n,b,fun _ _ => rfl,rfl⟩
    obtain ⟨c, hc, hm⟩ := Nat.find_spec he
    exact ⟨c,hc,fun d hd => hm.symm ▸ Nat.find_min' he ⟨d,hd,rfl⟩⟩
  let b : ℕ → {b // Valid b} := Nat.rec ⟨base,hb⟩ (fun n c => (hs n c).choose)
  have hn (n j) (hj : j < n) : (b (n+1)).1 j = (b n).1 j := (hs n (b n)).choose_spec.1 j hj
  let a n := (b (n+1)).1 n
  have he (n j) (hj : j < n) : a j = (b n).1 j := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (ih hj).trans (hn n j hj).symm
      · rfl
  refine ⟨a, valid_closed (fun n => ⟨(b n).1,(b n).2,he n⟩), ?_⟩
  intro n c hc hec
  exact (hs n (b n)).choose_spec.2 ⟨c,hc⟩ (fun i hi => (hec i hi).trans (he n i hi))

lemma greedy_lex {a b : ℕ → ℕ} (hg : Greedy a) (hb : Valid b) :
    a = b ∨ @Pi.Lex ℕ (fun _ => ℕ) Nat.lt (fun {_} => Nat.lt) a b := by
  classical
  by_cases h : a = b
  · exact Or.inl h
  · have hex : ∃ n, a n ≠ b n := by by_contra! hn; exact h (funext hn)
    let n := Nat.find hex
    have hp : ∀ j < n, a j = b j := fun j hj => not_ne_iff.mp (Nat.find_min hex hj)
    exact Or.inr ⟨n, hp, lt_of_le_of_ne (hg n b hb (fun j hj => (hp j hj).symm)) (Nat.find_spec hex)⟩

lemma must_take {a : ℕ → ℕ} (ha : Valid a) (hg : Greedy a) (m : ℕ)
    (h : m ∉ Set.range a → ∀ N, ∃ n > N, ∃ b, Valid b ∧ b n = m ∧ ∀ i < n, b i = a i) : m ∈ Set.range a := by
  by_contra hn
  obtain ⟨N, hN⟩ := ((Set.finite_le_nat m).preimage ha.2.1.injOn).bddAbove
  obtain ⟨n,hn',b,hb,he,he'⟩ := h hn N
  have hle := hg n b hb he'
  rw [he] at hle
  exact (not_le_of_gt hn') (hN hle)

lemma recurrent {f : ℕ → ℕ} (hf : ∀ i, f i < 10) (p : ℕ → ℕ) :
    ∃ r : Fin 20 → Fin 10, ∀ N : ℕ, ∃ n > N, ∀ k (hk : k < 20), f (p n-20+k) = (r ⟨k,hk⟩).val := by
  let c (n : ℕ) (k : Fin 20) : Fin 10 := ⟨f (p n-20+k),hf _⟩
  obtain ⟨r,hr⟩ := Finite.exists_infinite_fiber c
  have hinf : (c ⁻¹' {r}).Infinite := Set.infinite_coe_iff.mp hr
  refine ⟨r, fun N => ?_⟩
  obtain ⟨n, hn, hN⟩ := hinf.exists_gt N
  change c n = r at hn
  exact ⟨n,hN,fun k hk => congrArg (fun z : Fin 20 → Fin 10 => (z ⟨k,hk⟩).val) hn⟩

set_option maxHeartbeats 3000000 in
lemma greedy_all {a : ℕ → ℕ} (ha : Valid a) (hg : Greedy a) (m : ℕ) (hm : Admissible m) : m ∈ Set.range a := by
  obtain ⟨b, hb, j, rfl⟩ := hm
  let A := digitAt a
  let B := pad (digitAt b)
  let q := 20 + pos b j
  have hA : GoodStream A := valid_stream ha
  have hB : GoodStream B := good_pad (valid_stream hb)
  have hcB : cofinalPos B := cof_pad (good_pos_cofinal hb)
  obtain ⟨r, hr⟩ := recurrent hA.1 (pos a)
  obtain ⟨n₀, hn₀, hr₀⟩ := hr 20
  let P := pos a n₀
  have hp₀ : 20 ≤ P := by have := pos_ge ha.2.2.1 n₀; dsimp [P]; omega
  obtain ⟨g, hG, heG, R, hz⟩ := eventual_zero hA P
  apply must_take ha hg
  intro hmissing N
  let M := (range (N+1)).sup (fun n => (word (a n)).length)
  let T := R+P+40+M
  let H := splice g B T 20
  let J := T + pos b j
  let K := J-P
  have hK : M+20 ≤ K := by dsimp [K,J,T]; omega
  have hpast (i) (hi : i ≤ P) : H i = A i := by
    rw [show H i = g i from splice_l _ _ _ _ _ (by dsimp [T]; omega), heG i hi]
  have hH : GoodStream H := by
    apply good_splice hG hB (by dsimp [T]; omega) (by decide)
    intro k hk
    change g (T-20+k) = pad (digitAt b) (20-20+k)
    rw [hz _ (by dsimp [T]; omega)]
    simp [pad,hk]
  have hHJ : 0 < H J := by
    change 0 < splice g B T 20 (T+pos b j)
    rw [splice_r]
    change 0 < pad (digitAt b) (20+pos b j)
    rw [pad_right]
    exact at_pos hb.2.2.1 j
  have hEnd : contextMatch H B J q := by
    intro k hk
    by_cases hx : J-20+k < T
    · rw [show H (J-20+k) = g (J-20+k) from splice_l _ _ _ _ _ hx, hz _ (by dsimp [J,T]; omega)]
      change 0 = pad (digitAt b) (q-20+k)
      rw [pad, if_pos (by dsimp [q,J] at *; omega)]
    · change splice g B T 20 (J-20+k) = _
      rw [splice, if_neg hx, show 20+(J-20+k)-T=q-20+k by dsimp [J,T,q]; omega]
  let w := value H P K
  have hw : word w = slice H P K := word_value hH.1 (by rw [hpast P le_rfl]; exact at_pos ha.2.2.1 n₀) (by omega)
  have hlen : (word w).length = K := by rw [hw, slice_length]
  have hwpos : 0 < w := by
    by_contra! h
    have h' : w = 0 := by omega
    have hk' : K = 0 := by simpa [h', word, Nat.digits_zero] using hlen.symm
    omega
  have hwin : w ∈ Set.range a := by
    apply must_take ha hg
    intro hnot L
    obtain ⟨n, hn, hrn⟩ := hr (L+20)
    let p := pos a n
    have h20 : 20 ≤ p := by have := pos_ge ha.2.2.1 n; dsimp [p]; omega
    let D := splice A H p P
    have hD : GoodStream D := by
      apply good_splice hA hH h20 hp₀
      intro k hk
      rw [hpast _ (by omega)]
      exact (hrn k hk).trans (hr₀ k hk).symm
    refine ⟨n, by omega, append_term ha hD (cof_splice (cof_splice hcB)) (by omega) hwpos
      (fun i _ hi => hnot ⟨i,hi⟩) (fun i hi => splice_l _ _ _ _ _ hi) ?_ ?_⟩
    · rw [hlen, hw]
      exact slice_eq (fun i _ => splice_r _ _ _ _ _)
    · rw [hlen]
      change 0 < splice A H p P (p+K)
      rw [splice_r, show P+K=J by dsimp [K,J,T]; omega]
      exact hHJ
  obtain ⟨n, hn⟩ := hwin
  have hlen' : (word (a n)).length = K := by rw [hn,hlen]
  have hn' : N < n := by
    by_contra! hle
    have hbound : (word (a n)).length ≤ M := le_sup (f := fun i => (word (a i)).length) (mem_range.mpr (by omega : n < N+1))
    omega
  have hpos : pos a (n+1) = pos a n+K := by rw [pos_succ,hlen']
  have hctx : contextMatch A B (pos a (n+1)) q := by
    intro k hk
    have hh := at_term ha.2.2.1 n (K-20+k) (by rw [hlen']; omega)
    rw [hn,hw,slice_get _ _ _ _ (by omega)] at hh
    rw [hpos, show pos a n+K-20+k = pos a n+(K-20+k) by omega]
    exact hh.trans (by simpa only [show P+(K-20+k)=J-20+k by dsimp [K,J,T]; omega] using hEnd k hk)
  let F := splice A B (pos a (n+1)) q
  have hF : GoodStream F := good_splice hA hB (by rw [hpos]; omega) (by dsimp [q]; omega) hctx
  refine ⟨n+1, by omega, append_term ha hF (cof_splice hcB) (by omega) (hb.2.2.1 j)
    (fun i _ hi => hmissing ⟨i,hi⟩) (fun i hi => splice_l _ _ _ _ _ hi) ?_ ?_⟩
  · refine (slice_eq ?_).trans (term_matches hb.2.2.1 j)
    intro i _
    change splice A B (pos a (n+1)) q (pos a (n+1)+i) = _
    rw [splice_r]
    change pad (digitAt b) ((20+pos b j)+i) = _
    rw [Nat.add_assoc, pad_right]
  · change 0 < splice A B (pos a (n+1)) q (pos a (n+1)+(word (b j)).length)
    rw [splice_r]
    change 0 < pad (digitAt b) ((20+pos b j)+(word (b j)).length)
    rw [Nat.add_assoc,pad_right,← pos_succ]
    exact at_pos hb.2.2.1 (j+1)

end OMA.S_oeis_a284516

open OMA.S_oeis_a284516

theorem OMA.solution : type_of% @OMA.S_oeis_a284516.main := by
  obtain ⟨a, ha, hg⟩ := least_exists
  exact ⟨a, ha, fun _ hb => greedy_lex hg hb, greedy_all ha hg⟩
