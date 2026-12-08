import OMAStatements.S_oeis_a397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

alias Wa := Finset.mem_filter
alias Wb := Finset.mem_singleton
alias Wc := Prod.mk.injEq
alias Wd := Finset.mem_insert
alias We := Finset.mem_powersetCard
alias Wf := Finset.mem_image
alias Wg := Finset.mem_inter
alias Wh := Finset.sum_add_distrib
alias Wi := Finset.sum_congr
alias Wj := Finset.disjoint_left
alias Wk := Finset.mem_range

abbrev Pt := ℕ × ℕ
abbrev Fc := Finset Pt

lemma Zf {i j : ℕ} {v : Pt} :
    v ∈ up i j ↔ v = (i, j) ∨ v = (i + 1, j) ∨ v = (i, j + 1) := by
  simp [up]

lemma Za {i j : ℕ} {v : Pt} :
    v ∈ down i j ↔ v = (i + 1, j) ∨ v = (i, j + 1) ∨ v = (i + 1, j + 1) := by
  simp [down]

lemma Zr {i j a b : ℕ} (h : up i j = up a b) : i = a ∧ j = b := by
  have h1 : (i, j) ∈ up a b := by rw [← h]; exact Zf.2 (Or.inl rfl)
  have h2 : (a, b) ∈ up i j := by rw [h]; exact Zf.2 (Or.inl rfl)
  simp only [Zf, Wc] at h1 h2
  omega

lemma Zn {i j a b : ℕ} (h : down i j = down a b) : i = a ∧ j = b := by
  have h1 : (i + 1, j + 1) ∈ down a b := by rw [← h]; exact Za.2 (Or.inr (Or.inr rfl))
  have h2 : (a + 1, b + 1) ∈ down i j := by rw [h]; exact Za.2 (Or.inr (Or.inr rfl))
  simp only [Za, Wc] at h1 h2
  omega

lemma Zg {i j a b : ℕ} : up i j = up a b ↔ i = a ∧ j = b :=
  ⟨Zr, fun h ↦ by rw [h.1, h.2]⟩

lemma Zc {i j a b : ℕ} : down i j = down a b ↔ i = a ∧ j = b :=
  ⟨Zn, fun h ↦ by rw [h.1, h.2]⟩

lemma ZB (i j a b : ℕ) : up i j ≠ down a b := by
  intro h
  have h1 : (i, j) ∈ down a b := by rw [← h]; exact Zf.2 (Or.inl rfl)
  have h2 : (a + 1, b) ∈ up i j := by rw [h]; exact Za.2 (Or.inl rfl)
  have h3 : (a, b + 1) ∈ up i j := by rw [h]; exact Za.2 (Or.inr (Or.inl rfl))
  simp only [Zf, Za, Wc] at h1 h2 h3
  omega

lemma ZS {i j a b : ℕ} (hne : up i j ≠ up a b) : (up i j ∩ up a b).card < 2 := by
  by_contra hc
  obtain ⟨⟨x1, x2⟩, hx, ⟨y1, y2⟩, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < (up i j ∩ up a b).card)
  simp only [Wg, Zf, ne_eq, Wc] at hx hy hxy
  exact hne (Zg.2 (by omega))

lemma Zu {i j a b : ℕ} (hne : down i j ≠ down a b) : (down i j ∩ down a b).card < 2 := by
  by_contra hc
  obtain ⟨⟨x1, x2⟩, hx, ⟨y1, y2⟩, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < (down i j ∩ down a b).card)
  simp only [Wg, Za, ne_eq, Wc] at hx hy hxy
  exact hne (Zc.2 (by omega))

lemma ZK {a b i j : ℕ} : (up a b ∩ down i j).card < 2 ↔
    ¬((a = i ∧ b = j) ∨ (a = i + 1 ∧ b = j) ∨ (a = i ∧ b = j + 1)) := by
  constructor
  · intro hc hcase
    have key : 1 < (up a b ∩ down i j).card := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine one_lt_card.2 ⟨(a + 1, b), ?_, (a, b + 1), ?_, ?_⟩ <;>
          simp only [Wg, Zf, Za, ne_eq, Wc, and_true, true_and, true_or, or_true] <;> omega
      · refine one_lt_card.2 ⟨(a, b), ?_, (a, b + 1), ?_, ?_⟩ <;>
          simp only [Wg, Zf, Za, ne_eq, Wc, and_true, true_and, true_or, or_true] <;> omega
      · refine one_lt_card.2 ⟨(a, b), ?_, (a + 1, b), ?_, ?_⟩ <;>
          simp only [Wg, Zf, Za, ne_eq, Wc, and_true, true_and, true_or, or_true] <;> omega
    omega
  · intro hn
    by_contra hc
    obtain ⟨⟨x1, x2⟩, hx, ⟨y1, y2⟩, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < (up a b ∩ down i j).card)
    simp only [Wg, Zf, Za, ne_eq, Wc] at hx hy hxy
    omega

lemma Zt {n i j : ℕ} (h : i + j < n) : (up i j).image (rot n) = up j (n - 1 - i - j) := by
  ext ⟨x, y⟩
  simp only [up, rot, image_insert, image_singleton, Wd, Wb, Wc]
  constructor <;> intro h' <;> omega

lemma Zj {n i j : ℕ} (h : i + j + 1 < n) :
    (down i j).image (rot n) = down j (n - 2 - i - j) := by
  ext ⟨x, y⟩
  simp only [down, rot, image_insert, image_singleton, Wd, Wb, Wc]
  constructor <;> intro h' <;> omega

lemma ZT {n : ℕ} {v : Pt} (h : v.1 + v.2 ≤ n) : rot n (rot n (rot n v)) = v := by
  obtain ⟨x, y⟩ := v
  simp only [rot, Wc] at h ⊢
  omega

lemma Zd {n : ℕ} {t : Fc} :
    t ∈ cells n ↔ (∃ i j, i + j < n ∧ up i j = t) ∨ (∃ i j, i + j + 1 < n ∧ down i j = t) := by
  simp only [cells, mem_union, Wf, Wa, mem_product, Wk, Prod.exists]
  constructor
  · exact Or.imp (fun ⟨i, j, ⟨_, h⟩, e⟩ ↦ ⟨i, j, h, e⟩) fun ⟨i, j, ⟨_, h⟩, e⟩ ↦ ⟨i, j, h, e⟩
  · exact Or.imp (fun ⟨i, j, h, e⟩ ↦ ⟨i, j, ⟨⟨(by omega), (by omega)⟩, h⟩, e⟩) fun ⟨i, j, h, e⟩ ↦ ⟨i, j, ⟨⟨(by omega), (by omega)⟩, h⟩, e⟩

lemma Zl {n : ℕ} {t : Fc} (ht : t ∈ cells n) {v : Pt} (hv : v ∈ t) :
    v.1 + v.2 ≤ n := by
  rcases Zd.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · rcases Zf.1 hv with rfl | rfl | rfl <;> dsimp only <;> omega
  · rcases Za.1 hv with rfl | rfl | rfl <;> dsimp only <;> omega

lemma Zo {n : ℕ} {t : Fc} (ht : t ∈ cells n) : t.image (rot n) ∈ cells n := by
  rcases Zd.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
  · rw [Zt h]; exact Zd.2 (Or.inl ⟨j, n - 1 - i - j, by omega, rfl⟩)
  · rw [Zj h]; exact Zd.2 (Or.inr ⟨j, n - 2 - i - j, by omega, rfl⟩)

lemma Ze {n : ℕ} {t : Fc} (ht : t ∈ cells n) :
    ((t.image (rot n)).image (rot n)).image (rot n) = t := by
  rw [image_image, image_image]
  conv_rhs => rw [← image_id (s := t)]
  apply image_congr
  intro v hv
  simp only [Function.comp, id]
  exact ZT (Zl ht (mem_coe.1 hv))

lemma ZX {n : ℕ} {s t : Fc} (hs : s ∈ cells n) (ht : t ∈ cells n)
    (h : s.image (rot n) = t.image (rot n)) : s = t := by
  rw [← Ze hs, ← Ze ht, h]

lemma ZI {n : ℕ} {s t : Fc} (hs : s ∈ cells n) (ht : t ∈ cells n) :
    Set.InjOn (rot n) ((s : Set (Pt)) ∪ (t : Set (Pt))) := by
  intro v hv w hw hvw
  have b : ∀ v ∈ (s : Set (Pt)) ∪ t, v.1 + v.2 ≤ n := fun v hv ↦
    hv.elim (fun h ↦ Zl hs (mem_coe.1 h)) fun h ↦ Zl ht (mem_coe.1 h)
  rw [← ZT (b v hv), ← ZT (b w hw), hvw]

lemma Zh {n : ℕ} {X : Finset (Fc)} :
    X ∈ triples n ↔ X ⊆ cells n ∧ X.card = 3 ∧ NoCommonSide X := by
  simp only [triples, Wa, We, and_assoc]

lemma ZC {n : ℕ} {X : Finset (Fc)} (hX : X ∈ triples n) :
    rotSet n X ∈ triples n := by
  rw [Zh] at hX ⊢
  obtain ⟨hsub, hcard, hncs⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Wf.1 ht
    exact Zo (hsub hs)
  · rw [rotSet, card_image_of_injOn]
    · exact hcard
    · intro s hs t ht hst
      exact ZX (hsub hs) (hsub ht) hst
  · intro s' hs' t' ht' hne
    obtain ⟨s, hs, rfl⟩ := Wf.1 hs'
    obtain ⟨t, ht, rfl⟩ := Wf.1 ht'
    have hst : s ≠ t := fun h ↦ hne (by rw [h])
    rw [← image_inter_of_injOn s t (ZI (hsub hs) (hsub ht))]
    exact lt_of_le_of_lt card_image_le (hncs s hs t ht hst)

lemma ZQ {n : ℕ} {X : Finset (Fc)} (hX : X ⊆ cells n) :
    rotSet n (rotSet n (rotSet n X)) = X := by
  simp only [rotSet, image_image]
  conv_rhs => rw [← image_id (s := X)]
  apply image_congr
  intro t ht
  simp only [Function.comp, id]
  exact Ze (hX (mem_coe.1 ht))

/-! Orbits of a map of order dividing 3 -/

lemma Zv {α : Type*} [DecidableEq α] (f : α → α) (x : α) (h3 : f (f (f x)) = x)
    (hx : f x ≠ x) : ({x, f x, f (f x)} : Finset α).card = 3 := by
  have h1 : f (f x) ≠ x := by
    intro h; apply hx
    have := congrArg f h
    rw [h3] at this; exact this.symm
  have h2 : f (f x) ≠ f x := by
    intro h; apply hx
    have := congrArg f h
    rw [h3, h] at this; exact this.symm
  rw [card_eq_three]
  exact ⟨x, f x, f (f x), Ne.symm hx, Ne.symm h1, Ne.symm h2, rfl⟩

lemma Zw {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hS : ∀ x ∈ S, f x ∈ S) (h3 : ∀ x ∈ S, f (f (f x)) = x) :
    S.card = (S.filter (fun x ↦ f x = x)).card +
        3 * ((S.image (fun x ↦ ({x, f x, f (f x)} : Finset α))).filter
          (fun Y ↦ Y.card = 3)).card ∧
    (S.image (fun x ↦ ({x, f x, f (f x)} : Finset α))).card =
      (S.filter (fun x ↦ f x = x)).card +
        ((S.image (fun x ↦ ({x, f x, f (f x)} : Finset α))).filter (fun Y ↦ Y.card = 3)).card := by
  set o : α → Finset α := fun x ↦ {x, f x, f (f x)} with ho
  have mem_o : ∀ x ∈ S, ∀ z ∈ o x, z ∈ S := by
    intro x hx z hz
    simp only [ho, Wd, Wb] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hS _ hx
    · exact hS _ (hS _ hx)
  have o_eq : ∀ x ∈ S, ∀ z ∈ o x, o z = o x := by
    intro x hx z hz
    simp only [ho, Wd, Wb] at hz
    have h4 : f (f (f (f x))) = f x := by rw [h3 x hx]
    rcases hz with rfl | rfl | rfl
    · rfl
    · simp only [ho, h3 _ hx]
      ext w; simp only [Wd, Wb]; tauto
    · simp only [ho, h3 x hx, h4]
      ext w; simp only [Wd, Wb]; tauto
  have self_o : ∀ z, z ∈ o z := by intro z; simp [ho]
  have fix_o : ∀ x, f x = x → o x = {x} := by intro x hx; simp [ho, hx]
  have fib : ∀ x ∈ S, S.filter (fun z ↦ o z = o x) = o x := by
    intro x hx
    ext z
    simp only [Wa]
    constructor
    · rintro ⟨-, hz⟩; rw [← hz]; exact self_o z
    · intro hz; exact ⟨mem_o x hx z hz, o_eq x hx z hz⟩
  have h1 : S.card = ∑ Y ∈ S.image o, (S.filter (fun z ↦ o z = Y)).card :=
    card_eq_sum_card_image o S
  have h2 : (S.filter (fun x ↦ f x = x)).card =
      ∑ Y ∈ S.image o, ((S.filter (fun x ↦ f x = x)).filter (fun z ↦ o z = Y)).card :=
    card_eq_sum_card_fiberwise (fun x hx ↦ mem_image_of_mem o (Wa.1 hx).1)
  have h3' : ((S.image o).filter (fun Y ↦ Y.card = 3)).card =
      ∑ Y ∈ S.image o, if Y.card = 3 then 1 else 0 := card_filter _ _
  have hI : (S.image o).card = ∑ Y ∈ S.image o, 1 := by simp
  have key : ∀ Y ∈ S.image o, (S.filter (fun z ↦ o z = Y)).card =
      ((S.filter (fun x ↦ f x = x)).filter (fun z ↦ o z = Y)).card +
        3 * (if Y.card = 3 then 1 else 0) ∧
      1 = ((S.filter (fun x ↦ f x = x)).filter (fun z ↦ o z = Y)).card +
        (if Y.card = 3 then 1 else 0) := by
    intro Y hY
    obtain ⟨x, hx, rfl⟩ := Wf.1 hY
    rw [fib x hx]
    by_cases hfx : f x = x
    · have e : (S.filter (fun x ↦ f x = x)).filter (fun z ↦ o z = o x) = {x} := by
        ext z
        simp only [Wa, Wb]
        constructor
        · rintro ⟨⟨-, hfz⟩, hoz⟩
          rw [fix_o z hfz, fix_o x hfx] at hoz
          exact singleton_injective hoz
        · rintro rfl; exact ⟨⟨hx, hfx⟩, rfl⟩
      rw [e, fix_o x hfx]; simp
    · have h3x : (o x).card = 3 := Zv f x (h3 x hx) hfx
      have e : (S.filter (fun x ↦ f x = x)).filter (fun z ↦ o z = o x) = ∅ := by
        ext z
        simp only [Wa, notMem_empty, iff_false]
        rintro ⟨⟨-, hfz⟩, hoz⟩
        rw [← hoz, fix_o z hfz] at h3x
        simp at h3x
      rw [e, h3x]; simp
  constructor
  · rw [h1, h2, h3', mul_sum, ← Wh]
    exact Wi rfl (fun Y hY ↦ (key Y hY).1)
  · rw [hI, h2, h3', ← Wh]
    exact Wi rfl (fun Y hY ↦ (key Y hY).2)

end OMA.P397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

/-! Fixed cells and fixed triples -/

lemma Zx (n : ℕ) :
    ((cells n).filter (fun t ↦ t.image (rot n) = t)).card = if n % 3 = 0 then 0 else 1 := by
  have key : ∀ t, t ∈ (cells n).filter (fun t ↦ t.image (rot n) = t) ↔
      (n % 3 = 1 ∧ t = up (n / 3) (n / 3)) ∨ (n % 3 = 2 ∧ t = down (n / 3) (n / 3)) := by
    intro t
    rw [Wa, Zd]
    constructor
    · rintro ⟨⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩, hf⟩
      · rw [Zt h] at hf
        obtain ⟨h1, h2⟩ := Zr hf
        left
        refine ⟨by omega, ?_⟩
        rw [Zg]; omega
      · rw [Zj h] at hf
        obtain ⟨h1, h2⟩ := Zn hf
        right
        refine ⟨by omega, ?_⟩
        rw [Zc]; omega
    · rintro (⟨h3, rfl⟩ | ⟨h3, rfl⟩)
      · refine ⟨Or.inl ⟨n / 3, n / 3, by omega, rfl⟩, ?_⟩
        rw [Zt (by omega), Zg]; omega
      · refine ⟨Or.inr ⟨n / 3, n / 3, by omega, rfl⟩, ?_⟩
        rw [Zj (by omega), Zc]; omega
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · rw [if_pos h, card_eq_zero]
    ext t
    rw [key]
    simp only [notMem_empty, iff_false]
    rintro (⟨h', _⟩ | ⟨h', _⟩) <;> omega
  · rw [if_neg (by omega), card_eq_one]
    refine ⟨up (n / 3) (n / 3), ?_⟩
    ext t
    rw [key, Wb]
    constructor
    · rintro (⟨_, h'⟩ | ⟨h', _⟩)
      · exact h'
      · omega
    · intro h'; exact Or.inl ⟨h, h'⟩
  · rw [if_neg (by omega), card_eq_one]
    refine ⟨down (n / 3) (n / 3), ?_⟩
    ext t
    rw [key, Wb]
    constructor
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · omega
      · exact h'
    · intro h'; exact Or.inr ⟨h, h'⟩

lemma ZL (n : ℕ) : (triples n).filter (fun X ↦ rotSet n X = X) =
    ((cells n).image (fun t ↦ ({t, t.image (rot n), (t.image (rot n)).image (rot n)} :
      Finset (Fc)))).filter (fun Y ↦ Y.card = 3) := by
  ext X
  simp only [Wa, Wf]
  constructor
  · rintro ⟨hX, hfix⟩
    obtain ⟨hsub, hcard, hncs⟩ := Zh.1 hX
    have hex : ∃ t ∈ X, t.image (rot n) ≠ t := by
      by_contra hno
      push_neg at hno
      have hs : X ⊆ (cells n).filter (fun t ↦ t.image (rot n) = t) :=
        fun t ht ↦ Wa.2 ⟨hsub ht, hno t ht⟩
      have h1 := card_le_card hs
      rw [Zx] at h1
      split_ifs at h1 <;> omega
    obtain ⟨t, ht, hgt⟩ := hex
    have hg : ∀ s ∈ X, s.image (rot n) ∈ X := by
      intro s hs; rw [← hfix]; exact mem_image_of_mem _ hs
    have hsubo : ({t, t.image (rot n), (t.image (rot n)).image (rot n)} :
        Finset (Fc)) ⊆ X := by
      intro s hs
      simp only [Wd, Wb] at hs
      rcases hs with rfl | rfl | rfl
      · exact ht
      · exact hg _ ht
      · exact hg _ (hg _ ht)
    have hc3 := Zv (fun s : Fc ↦ s.image (rot n)) t
      (Ze (hsub ht)) hgt
    have heq := eq_of_subset_of_card_le hsubo (by rw [hcard]; exact hc3.ge)
    refine ⟨⟨t, hsub ht, heq⟩, hcard⟩
  · rintro ⟨⟨t, ht, rfl⟩, hc⟩
    refine ⟨Zh.2 ⟨?_, hc, ?_⟩, ?_⟩
    · intro s hs
      simp only [Wd, Wb] at hs
      rcases hs with rfl | rfl | rfl
      · exact ht
      · exact Zo ht
      · exact Zo (Zo ht)
    · intro s hs s' hs' hne
      rcases Zd.1 ht with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
      · have hup : ∀ s ∈ ({up i j, (up i j).image (rot n), ((up i j).image (rot n)).image (rot n)} :
            Finset (Fc)), ∃ a b, s = up a b := by
          intro s hs
          simp only [Wd, Wb] at hs
          rw [Zt h, Zt (by omega)] at hs
          rcases hs with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
        obtain ⟨a, b, rfl⟩ := hup s hs
        obtain ⟨c, d, rfl⟩ := hup s' hs'
        exact ZS hne
      · have hdn : ∀ s ∈ ({down i j, (down i j).image (rot n),
            ((down i j).image (rot n)).image (rot n)} : Finset (Fc)),
            ∃ a b, s = down a b := by
          intro s hs
          simp only [Wd, Wb] at hs
          rw [Zj h, Zj (by omega)] at hs
          rcases hs with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
        obtain ⟨a, b, rfl⟩ := hdn s hs
        obtain ⟨c, d, rfl⟩ := hdn s' hs'
        exact Zu hne
    · simp only [rotSet, image_insert, image_singleton, Ze ht]
      ext s; simp only [Wd, Wb]; tauto

/-! Up and down triangles -/

def Rg (n c : ℕ) : Fc := (range n ×ˢ range n).filter (fun p ↦ p.1 + p.2 + c < n)

def U (n : ℕ) : Finset (Fc) := (Rg n 0).image (fun p ↦ up p.1 p.2)

def D (n : ℕ) : Finset (Fc) := (Rg n 1).image (fun p ↦ down p.1 p.2)

lemma ZA (n : ℕ) : cells n = U n ∪ D n := by
  simp only [cells, U, D, Rg, add_zero]

lemma ZY {n a b : ℕ} : up a b ∈ U n ↔ a + b < n := by
  simp only [U, Rg, Wf, Wa, mem_product, Wk, Prod.exists, Zg]
  constructor
  · rintro ⟨i, j, ⟨-, h⟩, rfl, rfl⟩; omega
  · intro h; exact ⟨a, b, ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩

lemma ZZ {n a b : ℕ} : down a b ∈ D n ↔ a + b + 1 < n := by
  simp only [D, Rg, Wf, Wa, mem_product, Wk, Prod.exists, Zc]
  constructor
  · rintro ⟨i, j, ⟨-, h⟩, rfl, rfl⟩; omega
  · intro h; exact ⟨a, b, ⟨⟨by omega, by omega⟩, by omega⟩, rfl, rfl⟩

lemma Zs {n : ℕ} {t : Fc} (ht : t ∈ U n) : ∃ a b, a + b < n ∧ t = up a b := by
  simp only [U, Rg, Wf, Wa, mem_product, Wk, Prod.exists] at ht
  obtain ⟨a, b, ⟨-, h⟩, rfl⟩ := ht
  exact ⟨a, b, by omega, rfl⟩

lemma Zp {n : ℕ} {t : Fc} (ht : t ∈ D n) :
    ∃ a b, a + b + 1 < n ∧ t = down a b := by
  simp only [D, Rg, Wf, Wa, mem_product, Wk, Prod.exists] at ht
  obtain ⟨a, b, ⟨-, h⟩, rfl⟩ := ht
  exact ⟨a, b, h, rfl⟩

lemma ZG (n : ℕ) : Disjoint (U n) (D n) := by
  rw [Wj]
  intro t htU htD
  obtain ⟨a, b, -, rfl⟩ := Zs htU
  obtain ⟨i, j, -, h⟩ := Zp htD
  exact ZB a b i j h

lemma ZM (n : ℕ) : (U n).card = (Rg n 0).card :=
  card_image_of_injOn (fun p _ q _ h ↦ Prod.ext (Zr h).1 (Zr h).2)

lemma ZU (n : ℕ) : (D n).card = (Rg n 1).card :=
  card_image_of_injOn (fun p _ q _ h ↦ Prod.ext (Zn h).1 (Zn h).2)

/-! Counting lattice points in triangles -/

lemma ZH : ∀ m : ℕ, 2 * ∑ a ∈ range m, (m - a) = m * (m + 1)
  | 0 => by simp
  | m + 1 => by
    have e : ∑ a ∈ range (m + 1), (m + 1 - a) = ∑ a ∈ range m, (m - a) + (m + 1) := by
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [e, mul_add, ZH m]; ring

lemma Ya (m : ℕ) :
    2 * ((range m ×ˢ range m).filter (fun p ↦ p.1 + p.2 < m)).card = m * (m + 1) := by
  rw [card_filter, sum_product]
  dsimp only
  have h : ∀ a ∈ range m, (∑ b ∈ range m, if a + b < m then 1 else 0) = m - a := by
    intro a _
    rw [← card_filter]
    have : (range m).filter (fun b ↦ a + b < m) = range (m - a) := by
      ext b; simp only [Wa, Wk]; omega
    rw [this, card_range]
  rw [Wi rfl h, ZH]

lemma ZR (n α β γ : ℕ) :
    2 * ((range n ×ˢ range n).filter
      (fun p ↦ α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n)).card =
      (n - α - β - γ) * (n - α - β - γ + 1) := by
  have e : (range n ×ˢ range n).filter (fun p ↦ α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n) =
      ((range (n - α - β - γ) ×ˢ range (n - α - β - γ)).filter
        (fun p ↦ p.1 + p.2 < n - α - β - γ)).image (fun p ↦ (p.1 + α, p.2 + β)) := by
    ext ⟨a, b⟩
    simp only [Wa, mem_product, Wk, Wf, Prod.exists, Wc]
    constructor
    · rintro ⟨⟨-, -⟩, h1, h2, h3⟩
      exact ⟨a - α, b - β, ⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
    · rintro ⟨x, y, ⟨⟨-, -⟩, h⟩, rfl, rfl⟩
      omega
  rw [e, card_image_of_injective _ (by
    intro p q h
    simp only [Wc] at h
    exact Prod.ext (by omega) (by omega))]
  exact Ya _

lemma ZD (n α β γ : ℕ) (P : Pt → Prop) [DecidablePred P]
    (hP : ∀ p : Pt, p.1 < n → p.2 < n → (P p ↔ α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n)) :
    2 * ((range n ×ˢ range n).filter P).card = (n - α - β - γ) * (n - α - β - γ + 1) := by
  rw [filter_congr (q := fun p ↦ α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n) (fun p hp ↦ by
    simp only [mem_product, Wk] at hp; exact hP p hp.1 hp.2)]
  exact ZR n α β γ

/-! Splitting triples by the number of downward triangles -/

lemma Zy {β : Type*} [DecidableEq β] (U D : Finset β) (hUD : Disjoint U D)
    (R : β → β → Prop) [DecidableRel R] (hRs : ∀ s t, R s t → R t s)
    (hU : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → R s t) (G : Finset β → Prop) [DecidablePred G]
    (hG : ∀ X, G X ↔ ∀ s ∈ X, ∀ t ∈ X, s ≠ t → R s t) :
    (((U ∪ D).powersetCard 3).filter (fun X ↦ G X ∧ (X ∩ D).card = 1)).card =
      ∑ d ∈ D, ((U.filter (fun u ↦ R d u)).card.choose 2) := by
  have heq : ((U ∪ D).powersetCard 3).filter (fun X ↦ G X ∧ (X ∩ D).card = 1) =
      D.biUnion (fun d ↦ ((U.filter (fun u ↦ R d u)).powersetCard 2).image (insert d)) := by
    ext X
    simp only [Wa, We, mem_biUnion, Wf, hG]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hgood, h1⟩
      obtain ⟨d, hd⟩ := card_eq_one.1 h1
      have hdXD : d ∈ X ∩ D := by rw [hd]; exact mem_singleton_self d
      have hdX : d ∈ X := (Wg.1 hdXD).1
      have hdD : d ∈ D := (Wg.1 hdXD).2
      refine ⟨d, hdD, X.erase d, ⟨?_, ?_⟩, insert_erase hdX⟩
      · intro s hs
        obtain ⟨hsd, hsX⟩ := mem_erase.1 hs
        rw [Wa]
        refine ⟨?_, hgood d hdX s hsX (Ne.symm hsd)⟩
        rcases mem_union.1 (hsub hsX) with h | h
        · exact h
        · exfalso
          have : s ∈ X ∩ D := Wg.2 ⟨hsX, h⟩
          rw [hd, Wb] at this
          exact hsd this
      · rw [card_erase_of_mem hdX, hcard]
    · rintro ⟨d, hdD, A, ⟨hAsub, hAcard⟩, rfl⟩
      have hdA : d ∉ A := fun h ↦ Wj.1 hUD (Wa.1 (hAsub h)).1 hdD
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro s hs
        rcases Wd.1 hs with rfl | h
        · exact mem_union_right _ hdD
        · exact mem_union_left _ (Wa.1 (hAsub h)).1
      · rw [card_insert_of_notMem hdA, hAcard]
      · intro s hs t ht hst
        rcases Wd.1 hs with rfl | hs'
        · rcases Wd.1 ht with rfl | ht'
          · exact absurd rfl hst
          · exact (Wa.1 (hAsub ht')).2
        · rcases Wd.1 ht with rfl | ht'
          · exact hRs _ _ (Wa.1 (hAsub hs')).2
          · exact hU s (Wa.1 (hAsub hs')).1 t (Wa.1 (hAsub ht')).1 hst
      · rw [card_eq_one]
        refine ⟨d, ?_⟩
        ext s
        simp only [Wg, Wd, Wb]
        constructor
        · rintro ⟨rfl | h, hsD⟩
          · rfl
          · exact absurd hsD (Wj.1 hUD (Wa.1 (hAsub h)).1)
        · rintro rfl; exact ⟨Or.inl rfl, hdD⟩
  rw [heq, card_biUnion]
  · apply Wi rfl
    intro d hd
    have hdU : d ∉ U := fun h ↦ Wj.1 hUD h hd
    rw [card_image_of_injOn, card_powersetCard]
    intro A hA B hB hAB
    have hdA : d ∉ A := fun h ↦ hdU (Wa.1 ((We.1 hA).1 h)).1
    have hdB : d ∉ B := fun h ↦ hdU (Wa.1 ((We.1 hB).1 h)).1
    have hAB' : insert d A = insert d B := hAB
    rw [← erase_insert hdA, ← erase_insert hdB, hAB']
  · intro d hd d' hd' hdd'
    show Disjoint _ _
    rw [Wj]
    intro X hX hX'
    obtain ⟨A, hA, rfl⟩ := Wf.1 hX
    obtain ⟨B, hB, hAB⟩ := Wf.1 hX'
    have : d ∈ insert d' B := by rw [hAB]; exact mem_insert_self d A
    rcases Wd.1 this with h | h
    · exact hdd' h
    · exact Wj.1 hUD (Wa.1 ((We.1 hB).1 h)).1 hd

lemma ZJ {β : Type*} [DecidableEq β] (U D : Finset β) (hUD : Disjoint U D)
    (R : β → β → Prop) [DecidableRel R] (hRs : ∀ s t, R s t → R t s)
    (hU : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → R s t) (hD : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → R s t)
    (G : Finset β → Prop) [DecidablePred G]
    (hG : ∀ X, G X ↔ ∀ s ∈ X, ∀ t ∈ X, s ≠ t → R s t) :
    (((U ∪ D).powersetCard 3).filter G).card =
      U.card.choose 3 + ∑ d ∈ D, ((U.filter (fun u ↦ R d u)).card.choose 2) +
        ∑ u ∈ U, ((D.filter (fun d ↦ R u d)).card.choose 2) + D.card.choose 3 := by
  have hsplit : ∀ X : Finset β, X ⊆ U ∪ D → (X ∩ U).card + (X ∩ D).card = X.card := by
    intro X hX
    rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hUD),
      ← inter_union_distrib_left, inter_eq_left.2 hX]
  rw [card_eq_sum_card_fiberwise (f := fun X ↦ (X ∩ D).card) (t := range 4)]
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, filter_filter]
    congr 1
    congr 1
    congr 1
    · rw [← card_powersetCard]
      congr 1
      ext X
      simp only [Wa, We, card_eq_zero, hG]
      constructor
      · rintro ⟨⟨hsub, hc⟩, -, h0⟩
        refine ⟨fun s hs ↦ ?_, hc⟩
        rcases mem_union.1 (hsub hs) with h | h
        · exact h
        · exfalso
          have : s ∈ X ∩ D := Wg.2 ⟨hs, h⟩
          rw [h0] at this
          exact notMem_empty s this
      · rintro ⟨hsub, hc⟩
        refine ⟨⟨hsub.trans subset_union_left, hc⟩,
          fun s hs t ht hst ↦ hU s (hsub hs) t (hsub ht) hst, ?_⟩
        ext s
        simp only [Wg, notMem_empty, iff_false, not_and]
        intro hs hsD
        exact Wj.1 hUD (hsub hs) hsD
    · exact Zy U D hUD R hRs hU G hG
    · rw [← Zy D U hUD.symm R hRs hD G hG, union_comm D U]
      congr 1
      apply filter_congr
      intro X hX
      have h := hsplit X (We.1 hX).1
      rw [(We.1 hX).2] at h
      constructor
      · rintro ⟨hg, h2⟩; exact ⟨hg, by omega⟩
      · rintro ⟨hg, h1⟩; exact ⟨hg, by omega⟩
    · rw [← card_powersetCard]
      congr 1
      ext X
      simp only [Wa, We, hG]
      constructor
      · rintro ⟨⟨hsub, hc⟩, -, h3⟩
        have e : X ∩ D = X := eq_of_subset_of_card_le inter_subset_left (by rw [h3, hc])
        refine ⟨?_, hc⟩
        rw [← e]
        exact inter_subset_right
      · rintro ⟨hsub, hc⟩
        refine ⟨⟨hsub.trans subset_union_right, hc⟩,
          fun s hs t ht hst ↦ hD s (hsub hs) t (hsub ht) hst, ?_⟩
        rw [inter_eq_left.2 hsub, hc]
  · intro X hX
    have hc : X.card = 3 := by
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, Wa, We] at hX
      exact hX.1.2
    simp only [coe_range, Set.mem_Iio, mem_coe, Wk]
    have := card_le_card (inter_subset_left : X ∩ D ⊆ X)
    omega

end OMA.P397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

lemma Zz (n : ℕ) : (triples n).card =
    (U n).card.choose 3 + ∑ d ∈ D n, (((U n).filter (fun u ↦ (d ∩ u).card < 2)).card.choose 2) +
      ∑ u ∈ U n, (((D n).filter (fun d ↦ (u ∩ d).card < 2)).card.choose 2) +
        (D n).card.choose 3 := by
  rw [triples, ZA]
  apply ZJ (U n) (D n) (ZG n) (fun s t ↦ (s ∩ t).card < 2)
  · intro s t h; rwa [inter_comm]
  · intro s hs t ht hst
    obtain ⟨a, b, -, rfl⟩ := Zs hs
    obtain ⟨c, d, -, rfl⟩ := Zs ht
    exact ZS hst
  · intro s hs t ht hst
    obtain ⟨a, b, -, rfl⟩ := Zp hs
    obtain ⟨c, d, -, rfl⟩ := Zp ht
    exact Zu hst
  · intro X; exact Iff.rfl

lemma Yb {n : ℕ} {d : Fc} (hd : d ∈ D n) :
    ((U n).filter (fun u ↦ (d ∩ u).card < 2)).card + 3 = (U n).card := by
  obtain ⟨i, j, h, rfl⟩ := Zp hd
  rw [← card_filter_add_card_filter_not (s := U n) (fun u ↦ (down i j ∩ u).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ u ∈ U n, (if ¬ (down i j ∩ u).card < 2 then 1 else 0) =
      (if u = up i j then 1 else 0) + (if u = up (i + 1) j then 1 else 0) +
        (if u = up i (j + 1) then 1 else 0) := by
    intro u hu
    obtain ⟨a, b, hab, rfl⟩ := Zs hu
    rw [inter_comm]
    simp only [ZK, Zg, not_not]
    split_ifs <;> omega
  rw [Wi rfl e, Wh, Wh]
  simp only [sum_ite_eq', ZY]
  split_ifs <;> omega

lemma Yc {n a b : ℕ} (hab : a + b < n) :
    ((D n).filter (fun d ↦ (up a b ∩ d).card < 2)).card +
      ((if a + b + 1 < n then 1 else 0) + (if 1 ≤ a then 1 else 0) + (if 1 ≤ b then 1 else 0)) =
      (D n).card := by
  rw [← card_filter_add_card_filter_not (s := D n) (fun d ↦ (up a b ∩ d).card < 2)]
  congr 1
  rw [card_filter]
  have e : ∀ d ∈ D n, (if ¬ (up a b ∩ d).card < 2 then 1 else 0) =
      (if d = down a b then 1 else 0) +
        (if d = down (a - 1) b then (if 1 ≤ a then 1 else 0) else 0) +
        (if d = down a (b - 1) then (if 1 ≤ b then 1 else 0) else 0) := by
    intro d hd
    obtain ⟨i, j, hij, rfl⟩ := Zp hd
    simp only [ZK, Zc, not_not]
    split_ifs <;> omega
  rw [Wi rfl e, Wh, Wh]
  simp only [sum_ite_eq', ZZ]
  split_ifs <;> omega

lemma Zi : ∀ m : ℕ, 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast
    linear_combination Zi m

lemma Zm : ∀ m : ℕ, 6 * (m.choose 3 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.choose_succ_succ]; push_cast
    linear_combination 3 * Zi m + Zm m

def E1 (n : ℕ) (p : Pt) : ℤ := if p.1 + p.2 + 1 < n then 1 else 0
def E2 (p : Pt) : ℤ := if 1 ≤ p.1 then 1 else 0
def E3 (p : Pt) : ℤ := if 1 ≤ p.2 then 1 else 0

lemma Zk (n α β γ : ℕ) (c : Pt → Prop) [DecidablePred c]
    (hc : ∀ p : Pt, p.1 < n → p.2 < n →
      (p.1 + p.2 + 0 < n ∧ c p ↔ α ≤ p.1 ∧ β ≤ p.2 ∧ p.1 + p.2 + γ < n)) :
    2 * (∑ p ∈ Rg n 0, if c p then (1 : ℤ) else 0) =
      ((n - α - β - γ : ℕ) : ℤ) * (((n - α - β - γ : ℕ) : ℤ) + 1) := by
  rw [sum_boole, Rg, filter_filter]
  exact_mod_cast ZD n α β γ _ hc

lemma tr1 (m k : ℕ) (h : k = m) : ((k : ℕ) : ℤ) * ((k : ℤ) + 1) = (m : ℤ) * ((m : ℤ) + 1) := by
  subst h; rfl

lemma tr2 (m : ℕ) (k : ℕ) (h : k = m - 1) :
    ((k : ℕ) : ℤ) * ((k : ℤ) + 1) = ((m : ℤ) - 1) * (m : ℤ) := by
  subst h
  rcases m with _ | m
  · simp
  · rw [show m + 1 - 1 = m by omega]; push_cast; ring

lemma ZN (m : ℕ) : 2 * ((U (m + 1)).card : ℤ) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  rw [ZM]
  have := ZD (m + 1) 0 0 0 (fun p ↦ p.1 + p.2 + 0 < m + 1) (fun p _ _ ↦ by simp)
  rw [show m + 1 - 0 - 0 - 0 = m + 1 by omega] at this
  rw [Rg]
  have h2 := congrArg (Nat.cast : ℕ → ℤ) this
  push_cast at h2
  linear_combination h2

lemma ZO (m : ℕ) : 2 * ((D (m + 1)).card : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  rw [ZU]
  have := ZD (m + 1) 0 0 1 (fun p ↦ p.1 + p.2 + 1 < m + 1) (fun p _ _ ↦ by simp)
  rw [show m + 1 - 0 - 0 - 1 = m by omega] at this
  rw [Rg]; exact_mod_cast this

lemma ZP (m : ℕ) :
    6 * ((triples (m + 1)).card : ℚ) = ((m : ℚ) + 1) ^ 6 - 12 * ((m : ℚ) + 1) ^ 4 +
      9 * ((m : ℚ) + 1) ^ 3 + 38 * ((m : ℚ) + 1) ^ 2 - 54 * ((m : ℚ) + 1) + 18 := by
  have hU := ZN m
  have hD := ZO m
  have hS1 : 2 * (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p) = (m : ℤ) * ((m : ℤ) + 1) := by
    unfold E1
    rw [Zk (m + 1) 0 0 1 (fun p ↦ p.1 + p.2 + 1 < m + 1) (by intros; constructor <;> intro <;> omega)]
    exact tr1 m _ (by omega)
  have hS2 : 2 * (∑ p ∈ Rg (m + 1) 0, E2 p) = (m : ℤ) * ((m : ℤ) + 1) := by
    unfold E2
    rw [Zk (m + 1) 1 0 0 (fun p ↦ 1 ≤ p.1) (by intros; constructor <;> intro <;> omega)]
    exact tr1 m _ (by omega)
  have hS3 : 2 * (∑ p ∈ Rg (m + 1) 0, E3 p) = (m : ℤ) * ((m : ℤ) + 1) := by
    unfold E3
    rw [Zk (m + 1) 0 1 0 (fun p ↦ 1 ≤ p.2) (by intros; constructor <;> intro <;> omega)]
    exact tr1 m _ (by omega)
  have hS12 : 2 * (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E2 p) = ((m : ℤ) - 1) * (m : ℤ) := by
    rw [Wi rfl (g := fun p ↦ if p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.1 then (1 : ℤ) else 0)
      (fun p _ ↦ by simp only [E1, E2]; split_ifs <;> simp_all)]
    rw [Zk (m + 1) 1 0 1 (fun p ↦ p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.1) (by intros; constructor <;> intro <;> omega)]
    exact tr2 m _ (by omega)
  have hS13 : 2 * (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E3 p) = ((m : ℤ) - 1) * (m : ℤ) := by
    rw [Wi rfl (g := fun p ↦ if p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.2 then (1 : ℤ) else 0)
      (fun p _ ↦ by simp only [E1, E3]; split_ifs <;> simp_all)]
    rw [Zk (m + 1) 0 1 1 (fun p ↦ p.1 + p.2 + 1 < m + 1 ∧ 1 ≤ p.2) (by intros; constructor <;> intro <;> omega)]
    exact tr2 m _ (by omega)
  have hS23 : 2 * (∑ p ∈ Rg (m + 1) 0, E2 p * E3 p) = ((m : ℤ) - 1) * (m : ℤ) := by
    rw [Wi rfl (g := fun p ↦ if 1 ≤ p.1 ∧ 1 ≤ p.2 then (1 : ℤ) else 0)
      (fun p _ ↦ by simp only [E2, E3]; split_ifs <;> simp_all)]
    rw [Zk (m + 1) 1 1 0 (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) (by intros; constructor <;> intro <;> omega)]
    exact tr2 m _ (by omega)
  -- class 1
  have hC1 : 2 * (∑ d ∈ D (m + 1),
      ((((U (m + 1)).filter (fun u ↦ (d ∩ u).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ((D (m + 1)).card : ℤ) * (((U (m + 1)).card : ℤ) - 3) * (((U (m + 1)).card : ℤ) - 4) := by
    have hpt1 : ∀ d ∈ D (m + 1),
        2 * ((((U (m + 1)).filter (fun u ↦ (d ∩ u).card < 2)).card.choose 2 : ℕ) : ℤ) =
        (((U (m + 1)).card : ℤ) - 3) * (((U (m + 1)).card : ℤ) - 4) := by
      intro d hd
      have h1 := Yb hd
      rw [Zi]
      have e : ((((U (m + 1)).filter (fun u ↦ (d ∩ u).card < 2)).card : ℕ) : ℤ) =
          ((U (m + 1)).card : ℤ) - 3 := by
        rw [← h1]; push_cast; ring
      rw [e]; ring
    rw [mul_sum, Wi rfl hpt1, sum_const, nsmul_eq_mul]
    ring
  -- class 2
  have hsw : (∑ u ∈ U (m + 1),
      ((((D (m + 1)).filter (fun d ↦ (u ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ∑ p ∈ Rg (m + 1) 0,
        ((((D (m + 1)).filter (fun d ↦ (up p.1 p.2 ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ) := by
    unfold U
    rw [sum_image (fun p _ q _ h ↦ Prod.ext (Zr h).1 (Zr h).2)]
  have hpt : ∀ p ∈ Rg (m + 1) 0,
      2 * ((((D (m + 1)).filter (fun d ↦ (up p.1 p.2 ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ) =
      ((D (m + 1)).card : ℤ) ^ 2 - ((D (m + 1)).card : ℤ) -
        (2 * ((D (m + 1)).card : ℤ) - 2) * (E1 (m + 1) p + E2 p + E3 p) +
        2 * (E1 (m + 1) p * E2 p + E1 (m + 1) p * E3 p + E2 p * E3 p) := by
    intro p hp
    have hp' : p.1 + p.2 < m + 1 := by simp only [Rg, Wa] at hp; omega
    have h2 := Yc hp'
    rw [Zi]
    have hm : ((((D (m + 1)).filter (fun d ↦ (up p.1 p.2 ∩ d).card < 2)).card : ℕ) : ℤ) =
        ((D (m + 1)).card : ℤ) - (E1 (m + 1) p + E2 p + E3 p) := by
      rw [← h2]; simp only [E1, E2, E3]; push_cast; split_ifs <;> ring
    rw [hm]; simp only [E1, E2, E3]; split_ifs <;> ring
  have hC2 : 2 * (∑ p ∈ Rg (m + 1) 0,
      ((((D (m + 1)).filter (fun d ↦ (up p.1 p.2 ∩ d).card < 2)).card.choose 2 : ℕ) : ℤ)) =
      ((Rg (m + 1) 0).card : ℤ) * (((D (m + 1)).card : ℤ) ^ 2 - ((D (m + 1)).card : ℤ)) -
        (2 * ((D (m + 1)).card : ℤ) - 2) * ((∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p) +
          (∑ p ∈ Rg (m + 1) 0, E2 p) + (∑ p ∈ Rg (m + 1) 0, E3 p)) +
        2 * ((∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E2 p) +
          (∑ p ∈ Rg (m + 1) 0, E1 (m + 1) p * E3 p) + (∑ p ∈ Rg (m + 1) 0, E2 p * E3 p)) := by
    rw [mul_sum, Wi rfl hpt]
    simp only [Wh, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have hT := congrArg (fun x : ℕ ↦ (x : ℤ)) (Zz (m + 1))
  simp only [Nat.cast_add, Nat.cast_sum] at hT
  have h6U := Zm (U (m + 1)).card
  have h6D := Zm (D (m + 1)).card
  have hR : ((Rg (m + 1) 0).card : ℤ) = ((U (m + 1)).card : ℤ) := by rw [ZM]
  rw [hsw] at hT
  rw [hR] at hC2
  -- move to ℚ
  have z : ∀ {x y : ℤ}, x = y → (x : ℚ) = y := fun h ↦ by rw [h]
  have qT := z hT
  have qC1 := z hC1
  have qC2 := z hC2
  have qU := z hU
  have qD := z hD
  have q6U := z h6U
  have q6D := z h6D
  have qS1 := z hS1
  have qS2 := z hS2
  have qS3 := z hS3
  have qS12 := z hS12
  have qS13 := z hS13
  have qS23 := z hS23
  push_cast at qT qC1 qC2 qU qD q6U q6D qS1 qS2 qS3 qS12 qS13 qS23
  have eU : ((U (m + 1)).card : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by linarith
  have eD : ((D (m + 1)).card : ℚ) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by linarith
  rw [eU] at qC1 qC2 q6U
  rw [eD] at qC1 qC2 q6D
  linear_combination 6 * qT + q6U + q6D + 3 * qC1 + 3 * qC2 - 3 * (2 * ((m : ℚ) * ((m : ℚ) + 1) / 2) - 2) * (qS1 + qS2 + qS3) / 2 + 3 * (qS12 + qS13 + qS23)

end OMA.P397730

namespace OMA.P397730

open OMA.S_oeis_a397730 Finset

/-- The closed form of 18 a(n) for n ≥ 1. -/
def cf (n : ℕ) : ℤ := (n : ℤ) ^ 6 - 12 * (n : ℤ) ^ 4 + 9 * (n : ℤ) ^ 3 + 42 * (n : ℤ) ^ 2 -
  54 * (n : ℤ) + 18 - (if n % 3 = 0 then 0 else 4)

lemma Zb (m : ℕ) : 18 * (a (m + 1) : ℤ) = cf (m + 1) := by
  obtain ⟨hT1, hT2⟩ := Zw (triples (m + 1)) (rotSet (m + 1))
    (fun X hX ↦ ZC hX) (fun X hX ↦ ZQ (Zh.1 hX).1)
  obtain ⟨hC1, -⟩ := Zw (cells (m + 1)) (fun t ↦ t.image (rot (m + 1)))
    (fun t ht ↦ Zo ht) (fun t ht ↦ Ze ht)

  have ha : a (m + 1) = ((triples (m + 1)).image
      (fun x ↦ ({x, rotSet (m + 1) x, rotSet (m + 1) (rotSet (m + 1) x)} :
        Finset (Finset (Fc))))).card := rfl
  have hF := congrArg card (ZL (m + 1))
  have hfc := Zx (m + 1)
  have hcells : (cells (m + 1)).card = (U (m + 1)).card + (D (m + 1)).card := by
    rw [ZA, card_union_of_disjoint (ZG (m + 1))]
  have hU := ZN m
  have hD := ZO m
  have hN := ZP m
  rw [← ha] at hT2
  have z : ∀ {x y : ℤ}, x = y → (x : ℚ) = y := fun h ↦ by rw [h]
  have y : ∀ {x y : ℕ}, x = y → (x : ℚ) = y := fun h ↦ by rw [h]
  have qT1 := y hT1
  have qT2 := y hT2
  have qC1 := y hC1
  have qF := y hF
  have qfc := y hfc
  have qcells := y hcells
  have qU := z hU
  have qD := z hD
  push_cast at qT1 qT2 qC1 qF qfc qcells qU qD
  have goalq : (18 * (a (m + 1) : ℚ)) = ((cf (m + 1) : ℤ) : ℚ) := by
    unfold cf
    push_cast
    split_ifs at qfc ⊢ with hm <;>
    linear_combination 18 * qT2 - 6 * qT1 + hN + 12 * qF - 4 * qC1 + 4 * qcells - 4 * qfc + 2 * qU + 2 * qD
  exact_mod_cast goalq

lemma psi (m k r : ℕ) (h : m % 3 = r) :
    (if (m + k) % 3 = 0 then (0 : ℤ) else 4) = if (r + k) % 3 = 0 then 0 else 4 := by
  rw [show (m + k) % 3 = (r + k) % 3 by omega]

lemma ZV (m : ℕ) : cf (m + 10) - 6 * cf (m + 9) + 15 * cf (m + 8) - 21 * cf (m + 7) +
    21 * cf (m + 6) - 21 * cf (m + 5) + 21 * cf (m + 4) - 15 * cf (m + 3) + 6 * cf (m + 2) -
    cf (m + 1) = 0 := by
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  simp only [cf]
  rcases h with h | h | h <;> simp only [psi m _ _ h] <;> norm_num <;> ring

lemma ZW : a 0 = 0 := by
  simp [a, triples, cells]

lemma Zq (m v : ℕ) (h : cf (m + 1) = 18 * (v : ℤ)) : a (m + 1) = v := by
  have := Zb m
  rw [h] at this
  omega

open PowerSeries in
lemma ZE (b : ℕ → ℤ) (c : ℤ) (j n : ℕ) :
    coeff n (PowerSeries.mk b * (C c * X ^ j)) = if j ≤ n then b (n - j) * c else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  split_ifs
  · rw [coeff_mul_C, coeff_mk]
  · rfl

open PowerSeries in
lemma Yd : PowerSeries.mk (fun n ↦ (a (n + 1) : ℤ)) * (C (1 : ℤ) * X ^ 0 +
    C (-6 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 + C (-21 : ℤ) * X ^ 3 + C (21 : ℤ) * X ^ 4 +
    C (-21 : ℤ) * X ^ 5 + C (21 : ℤ) * X ^ 6 + C (-15 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 +
    C (-1 : ℤ) * X ^ 9) = C (0 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 + C (7 : ℤ) * X ^ 2 +
    C (52 : ℤ) * X ^ 3 + C (42 : ℤ) * X ^ 4 + C (28 : ℤ) * X ^ 5 + C (-10 : ℤ) * X ^ 6 +
    C (-1 : ℤ) * X ^ 7 + C (1 : ℤ) * X ^ 8 := by
  have v1 : a 1 = 0 := Zq 0 0 (by norm_num [cf])
  have v2 : a 2 = 1 := Zq 1 1 (by norm_num [cf])
  have v3 : a 3 = 13 := Zq 2 13 (by norm_num [cf])
  have v4 : a 4 = 115 := Zq 3 115 (by norm_num [cf])
  have v5 : a 5 = 558 := Zq 4 558 (by norm_num [cf])
  have v6 : a 6 = 1903 := Zq 5 1903 (by norm_num [cf])
  have v7 : a 7 = 5201 := Zq 6 5201 (by norm_num [cf])
  have v8 : a 8 = 12215 := Zq 7 12215 (by norm_num [cf])
  have v9 : a 9 = 25678 := Zq 8 25678 (by norm_num [cf])
  ext n
  simp only [mul_add, map_add, ZE, coeff_C_mul_X_pow]
  rcases lt_or_ge n 9 with h | h
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 := Zb k
    have h1 := Zb (k + 1)
    have h2 := Zb (k + 2)
    have h3 := Zb (k + 3)
    have h4 := Zb (k + 4)
    have h5 := Zb (k + 5)
    have h6 := Zb (k + 6)
    have h7 := Zb (k + 7)
    have h8 := Zb (k + 8)
    have h9 := Zb (k + 9)
    have hr := ZV k
    simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [Nat.reduceLeDiff, if_true, Nat.reduceSubDiff, Nat.add_assoc, Nat.reduceAdd,
      Nat.reduceEqDiff, if_false, Nat.sub_zero, zero_le]
    apply mul_left_cancel₀ (show (18 : ℤ) ≠ 0 by norm_num)
    linear_combination h9 - 6 * h8 + 15 * h7 - 21 * h6 + 21 * h5 - 21 * h4 + 21 * h3 -
      15 * h2 + 6 * h1 - h0 + hr

open PowerSeries in
lemma ZF : PowerSeries.mk (fun n ↦ (a n : ℤ)) * ((1 + X + X ^ 2) * (1 - X) ^ 7) =
      X ^ 2 * (1 + 7 * X + 52 * X ^ 2 + 42 * X ^ 3 + 28 * X ^ 4 - 10 * X ^ 5 - X ^ 6 + X ^ 7) := by
  have e1 : PowerSeries.mk (fun n ↦ (a n : ℤ)) =
      X ^ 1 * PowerSeries.mk (fun n ↦ (a (n + 1) : ℤ)) := by
    ext n
    rw [coeff_X_pow_mul', coeff_mk]
    split_ifs with h
    · rw [coeff_mk, Nat.sub_add_cancel h]
    · have : n = 0 := by omega
      subst this
      simp [ZW]
  have e2 : ((1 + X + X ^ 2) * (1 - X) ^ 7 : PowerSeries ℤ) = C (1 : ℤ) * X ^ 0 +
      C (-6 : ℤ) * X ^ 1 + C (15 : ℤ) * X ^ 2 + C (-21 : ℤ) * X ^ 3 + C (21 : ℤ) * X ^ 4 +
      C (-21 : ℤ) * X ^ 5 + C (21 : ℤ) * X ^ 6 + C (-15 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 +
      C (-1 : ℤ) * X ^ 9 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [e1, e2, mul_assoc, Yd]
  simp only [map_ofNat, map_one, map_neg, map_zero]
  ring

end OMA.P397730

theorem OMA.solution : type_of% @OMA.S_oeis_a397730.main := OMA.P397730.ZF
