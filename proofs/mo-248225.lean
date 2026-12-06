import OMAStatements.S_mo_248225

open Set
open OMA.S_mo_248225

namespace OMA.Mo248225

def Below (A : Set Point) (x y : ℝ) : Prop :=
  (∃ p ∈ A, p.1 = x) ∧ ∀ p ∈ A, p.1 = x → p.2 < y

def Above (A : Set Point) (x y : ℝ) : Prop :=
  (∃ p ∈ A, p.1 = x) ∧ ∀ p ∈ A, p.1 = x → y < p.2

def Gap (A B : Set Point) (x : ℝ) : Prop :=
  ∃ y, Below A x y ∧ Above B x y

def evalLine (l : ℝ × ℝ) (x : ℝ) : ℝ := l.1 * x + l.2

def InterSide (A B : Set Point) (x : ℝ) (d : Bool) : Prop :=
  ∀ p ∈ A ∩ B, if d then x < p.1 else p.1 < x

lemma exists_interSide {A B : Set Point} {x : ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hgap : Gap A B x) : ∃ d, InterSide A B x d := by
  obtain ⟨y, ha, hb⟩ := hgap
  let f := LinearMap.fst ℝ ℝ ℝ
  have hconv : Convex ℝ (f '' (A ∩ B)) := (hA.inter hB).linear_image f
  have hn : x ∉ f '' (A ∩ B) := by
    rintro ⟨p, hp, hpx⟩
    have h₁ := ha.2 p hp.1 hpx
    have h₂ := hb.2 p hp.2 hpx
    linarith
  by_cases h : ∃ p ∈ A ∩ B, p.1 ≤ x
  · obtain ⟨p, hp, hpx⟩ := h
    refine ⟨false, ?_⟩
    intro q hq
    change q.1 < x
    by_contra! hxq
    apply hn
    exact hconv.ordConnected.out (show p.1 ∈ f '' (A ∩ B) from ⟨p, hp, rfl⟩)
      (show q.1 ∈ f '' (A ∩ B) from ⟨q, hq, rfl⟩) ⟨hpx, hxq⟩
  · refine ⟨true, ?_⟩
    intro p hp
    exact lt_of_not_ge (fun hpx => h ⟨p, hp, hpx⟩)

lemma separate_strip {A B : Set Point} {a b : ℝ}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hcA : IsCompact A) (hcB : IsCompact B)
    (hab : a ≤ b) (hgap : Gap A B a)
    (hdisj : ∀ p ∈ A ∩ B, p.1 ∉ Icc a b) :
    ∃ l : ℝ × ℝ, ∀ x ∈ Icc a b,
      (∀ p ∈ A, p.1 = x → p.2 < evalLine l x) ∧
      (∀ p ∈ B, p.1 = x → evalLine l x < p.2) := by
  let f := LinearMap.fst ℝ ℝ ℝ
  let S : Set Point := f ⁻¹' Icc a b
  have hcS : IsClosed S := isClosed_Icc.preimage continuous_fst
  have hvS : Convex ℝ S := convex_Icc a b |>.linear_preimage f
  have hd : Disjoint (A ∩ S) (B ∩ S) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    exact hdisj p ⟨hp.1, hq.1⟩ hp.2
  obtain ⟨g, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed (hA.inter hvS) (hcA.inter_right hcS)
      (hB.inter hvS) (hcB.inter_right hcS).isClosed hd
  let s := g (1, 0)
  let t := g (0, 1)
  have hg (p : Point) : g p = s * p.1 + t * p.2 := by
    have hp : p = p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point) := by
      ext <;> simp
    calc
      g p = g (p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point)) := congrArg g hp
      _ = s * p.1 + t * p.2 := by
        rw [map_add, map_smul, map_smul]
        change p.1 * s + p.2 * t = s * p.1 + t * p.2
        ring
  obtain ⟨y, hlow, hhigh⟩ := hgap
  obtain ⟨p, hp, hpx⟩ := hlow.1
  obtain ⟨q, hq, hqx⟩ := hhigh.1
  have hpq : p.2 < q.2 := (hlow.2 p hp hpx).trans (hhigh.2 q hq hqx)
  have hgp := hu p ⟨hp, show p.1 ∈ Icc a b by rw [hpx]; exact ⟨le_rfl, hab⟩⟩
  have hgq := hv q ⟨hq, show q.1 ∈ Icc a b by rw [hqx]; exact ⟨le_rfl, hab⟩⟩
  have hpos : 0 < t := by
    rw [hg, hpx] at hgp
    rw [hg, hqx] at hgq
    by_contra! h
    have hh := mul_le_mul_of_nonpos_left hpq.le h
    linarith
  refine ⟨(-s / t, u / t), fun x hx => ⟨?_, ?_⟩⟩
  · intro r hr hrx
    have hh := hu r ⟨hr, show r.1 ∈ Icc a b from hrx.symm ▸ hx⟩
    rw [hg, hrx] at hh
    change r.2 < -s / t * x + u / t
    rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hpos]
    linarith
  · intro r hr hrx
    have hh := hv r ⟨hr, show r.1 ∈ Icc a b from hrx.symm ▸ hx⟩
    rw [hg, hrx] at hh
    change -s / t * x + u / t < r.2
    rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hpos]
    linarith

/-- One line works for all prescribed abscissae on the same side of the overlap. -/
lemma separator_of_side (X : Finset ℝ) (A B : Set Point) (d : Bool)
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hcA : IsCompact A) (hcB : IsCompact B) :
    ∃ l : ℝ × ℝ, ∀ x ∈ X, Gap A B x → InterSide A B x d →
      (∀ p ∈ A, p.1 = x → p.2 < evalLine l x) ∧
      (∀ p ∈ B, p.1 = x → evalLine l x < p.2) := by
  classical
  let Y := X.filter fun x => Gap A B x ∧ InterSide A B x d
  by_cases hy : Y.Nonempty
  · let a := Y.min' hy
    let b := Y.max' hy
    have ha : a ∈ Y := Finset.min'_mem Y hy
    have hb : b ∈ Y := Finset.max'_mem Y hy
    have hgap : Gap A B a := (Finset.mem_filter.mp ha).2.1
    have hab : a ≤ b := Finset.min'_le Y b hb
    have hdisj (p : Point) (hp : p ∈ A ∩ B) : p.1 ∉ Icc a b := by
      intro h
      cases d
      · have hh := (Finset.mem_filter.mp ha).2.2 p hp
        exact (not_lt_of_ge h.1) hh
      · have hh := (Finset.mem_filter.mp hb).2.2 p hp
        exact (not_lt_of_ge h.2) hh
    obtain ⟨l, hl⟩ := separate_strip hA hB hcA hcB hab hgap hdisj
    refine ⟨l, fun x hx hxgap hxside => ?_⟩
    have hxY : x ∈ Y := Finset.mem_filter.mpr ⟨hx, hxgap, hxside⟩
    exact hl x ⟨Finset.min'_le Y x hxY, Finset.le_max' Y x hxY⟩
  · refine ⟨(0, 0), fun x hx hxgap hxside => ?_⟩
    exact (hy ⟨x, Finset.mem_filter.mpr ⟨hx, hxgap, hxside⟩⟩).elim

/-- A vertical fiber avoiding a point is empty or lies strictly on one side of it. -/
lemma fiber_side {A : Set Point} {x y : ℝ} (hA : Convex ℝ A) (h : (x, y) ∉ A) :
    (¬ ∃ p ∈ A, p.1 = x) ∨ Below A x y ∨ Above A x y := by
  let Y : Set ℝ := {v | (x, v) ∈ A}
  have hY : Convex ℝ Y := by
    intro u hu v hv a b ha hb hab
    have hh := hA (show (x, u) ∈ A from hu) (show (x, v) ∈ A from hv) ha hb hab
    change (a * x + b * x, a * u + b * v) ∈ A at hh
    have hx : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
    change (x, a * u + b * v) ∈ A
    rwa [hx] at hh
  by_cases he : ∃ p ∈ A, p.1 = x
  · right
    by_cases hb : ∀ p ∈ A, p.1 = x → p.2 < y
    · exact Or.inl ⟨he, hb⟩
    · push Not at hb
      obtain ⟨q, hq, hqx, hqy⟩ := hb
      right
      refine ⟨he, fun p hp hpx => ?_⟩
      by_contra! hpy
      apply h
      exact hY.ordConnected.out (show p.2 ∈ Y by simpa [Y, ← hpx] using hp)
        (show q.2 ∈ Y by simpa [Y, ← hqx] using hq) ⟨hpy, hqy⟩
  · exact Or.inl he

/-- A bounded family of lines contains a point in every required vertical gap. -/
lemma line_pool (F : Finset (Set Point)) (X : Finset ℝ)
    (hv : ∀ P ∈ F, Convex ℝ P) (hc : ∀ P ∈ F, IsCompact P) :
    ∃ L : Finset (ℝ × ℝ), L.card ≤ (F.card * F.card) * 2 ∧
      ∀ x ∈ X, ∀ y : ℝ, (∀ A ∈ F, (x, y) ∉ A) →
        (∃ A ∈ F, Below A x y) → (∃ B ∈ F, Above B x y) →
        ∃ l ∈ L, (∀ A ∈ F, (x, evalLine l x) ∉ A) ∧
          (∀ A ∈ F, Below A x y → ∀ p ∈ A, p.1 = x → p.2 < evalLine l x) ∧
          (∀ A ∈ F, Above A x y → ∀ p ∈ A, p.1 = x → evalLine l x < p.2) := by
  classical
  let T := (F.product F).product (Finset.univ : Finset Bool)
  have hs (t : (Set Point × Set Point) × Bool) :
      ∃ l : ℝ × ℝ, t ∈ T → ∀ x ∈ X, Gap t.1.1 t.1.2 x →
        InterSide t.1.1 t.1.2 x t.2 →
        (∀ p ∈ t.1.1, p.1 = x → p.2 < evalLine l x) ∧
        (∀ p ∈ t.1.2, p.1 = x → evalLine l x < p.2) := by
    by_cases ht : t ∈ T
    · have hAB := Finset.mem_product.mp (Finset.mem_product.mp ht).1
      obtain ⟨l, hl⟩ := separator_of_side X t.1.1 t.1.2 t.2
        (hv _ hAB.1) (hv _ hAB.2) (hc _ hAB.1) (hc _ hAB.2)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨(0, 0), fun hh => (ht hh).elim⟩
  choose line hline using hs
  let L := T.image line
  refine ⟨L, Finset.card_image_le.trans (by simp [T]), ?_⟩
  intro x hx y hy hbelow habove
  let D := F.filter fun A => Below A x y
  let U := F.filter fun A => Above A x y
  have hD : D.Nonempty := by
    obtain ⟨A, hA, hh⟩ := hbelow
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hh⟩⟩
  have hU : U.Nonempty := by
    obtain ⟨B, hB, hh⟩ := habove
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, hh⟩⟩
  have hp (A : D) (B : U) :
      ∃ l ∈ L, (∀ p ∈ (A : Set Point), p.1 = x → p.2 < evalLine l x) ∧
        (∀ p ∈ (B : Set Point), p.1 = x → evalLine l x < p.2) := by
    have hA := Finset.mem_filter.mp A.property
    have hB := Finset.mem_filter.mp B.property
    have hg : Gap (A : Set Point) (B : Set Point) x := ⟨y, hA.2, hB.2⟩
    obtain ⟨d, hd⟩ := exists_interSide (hv _ hA.1) (hv _ hB.1) hg
    let t : (Set Point × Set Point) × Bool := ((A, B), d)
    have ht : t ∈ T := Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hA.1, hB.1⟩, Finset.mem_univ _⟩
    exact ⟨line t, Finset.mem_image_of_mem line ht, hline t ht x hx hg hd⟩
  choose sep hsepL hsep using hp
  have : Nonempty D := ⟨⟨hD.choose, hD.choose_spec⟩⟩
  have : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  have hm (A : D) : ∃ B : U, ∀ B' : U, evalLine (sep A B) x ≤ evalLine (sep A B') x := by
    obtain ⟨B, _, hB⟩ := Finset.exists_min_image Finset.univ
      (fun B : U => evalLine (sep A B) x) Finset.univ_nonempty
    exact ⟨B, fun B' => hB B' (Finset.mem_univ _)⟩
  choose bot hbot using hm
  obtain ⟨A₀, _, hA₀⟩ := Finset.exists_max_image Finset.univ
    (fun A : D => evalLine (sep A (bot A)) x) Finset.univ_nonempty
  let l := sep A₀ (bot A₀)
  have hlow' (A : Set Point) (hA : A ∈ F) (hlow : Below A x y)
      (p : Point) (hp : p ∈ A) (hpx : p.1 = x) : p.2 < evalLine l x := by
    let A' : D := ⟨A, Finset.mem_filter.mpr ⟨hA, hlow⟩⟩
    exact ((hsep A' (bot A')).1 p hp hpx).trans_le (hA₀ A' (Finset.mem_univ _))
  have hhigh' (A : Set Point) (hA : A ∈ F) (hhigh : Above A x y)
      (p : Point) (hp : p ∈ A) (hpx : p.1 = x) : evalLine l x < p.2 := by
    let B' : U := ⟨A, Finset.mem_filter.mpr ⟨hA, hhigh⟩⟩
    exact (hbot A₀ B').trans_lt ((hsep A₀ B').2 p hp hpx)
  refine ⟨l, hsepL A₀ (bot A₀), ?_, hlow', hhigh'⟩
  intro A hA hmem
  rcases fiber_side (hv A hA) (hy A hA) with hempty | hlow | hhigh
  · exact hempty ⟨(x, evalLine l x), hmem, rfl⟩
  · exact (lt_irrefl _) (hlow' A hA hlow _ hmem rfl)
  · exact (lt_irrefl _) (hhigh' A hA hhigh _ hmem rfl)

def horizontal (y : ℝ) : Set Point := Icc 0 1 ×ˢ {y}

def MeetsVertical (x : ℝ) (P : Set Point) : Prop := ∃ p ∈ P, p.1 = x

def MeetsGraph (l : ℝ × ℝ) (P : Set Point) : Prop := ∃ p ∈ P, p.2 = evalLine l p.1

lemma vertical_card {F : Finset (Set Point)} {k : ℕ} (h : LineBound F k) (x : ℝ) :
    (by classical exact (F.filter (MeetsVertical x)).card : ℕ) ≤ k := by
  classical
  have he : F.filter (MeetsVertical x) =
      F.filter (fun P => ∃ p ∈ P, 1 * p.1 + 0 * p.2 = x) := by
    ext P
    simp only [Finset.mem_filter, MeetsVertical, one_mul, zero_mul, add_zero]
  rw [he]
  exact h 1 0 x (Or.inl one_ne_zero)

lemma graph_card {F : Finset (Set Point)} {k : ℕ} (h : LineBound F k) (l : ℝ × ℝ) :
    (by classical exact (F.filter (MeetsGraph l)).card : ℕ) ≤ k := by
  classical
  have hh : (F.filter (MeetsGraph l)) =
      F.filter (fun P => ∃ p ∈ P, (-l.1) * p.1 + 1 * p.2 = l.2) := by
    ext P
    simp only [Finset.mem_filter, MeetsGraph, evalLine, and_congr_right_iff]
    intro _
    constructor <;> rintro ⟨p, hp, he⟩ <;> exact ⟨p, hp, by linarith⟩
  rw [hh]
  exact h (-l.1) 1 l.2 (Or.inr one_ne_zero)

lemma selection_round {F S : Finset (Set Point)} {k : ℕ} (X : Finset ℝ)
    (hS : S ⊆ F) (hpoly : ∀ P ∈ F, IsPolygon P) (hcover : Covers F) (hk : LineBound F k) :
    ∃ T ⊆ F, Disjoint T S ∧ T.card ≤ ((S.card + 2) * (S.card + 2) * 2 + 2) * k ∧
      ∀ x ∈ X, (∃ y, (x, y) ∈ square ∧ ∀ P ∈ S, (x, y) ∉ P) →
        ∃ P ∈ T, MeetsVertical x P := by
  classical
  let A := insert (horizontal 0) (insert (horizontal 1) S)
  have hAcard : A.card ≤ S.card + 2 := by
    have h₀ := Finset.card_insert_le (horizontal 0) (insert (horizontal 1) S)
    have h₁ := Finset.card_insert_le (horizontal 1) S
    dsimp [A]
    omega
  have hp (P : Set Point) (hP : P ∈ A) : Convex ℝ P ∧ IsCompact P := by
    have hh (y : ℝ) : Convex ℝ (horizontal y) ∧ IsCompact (horizontal y) :=
      ⟨(convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_singleton y),
        isCompact_Icc.prod isCompact_singleton⟩
    simp only [A, Finset.mem_insert] at hP
    rcases hP with rfl | rfl | hP
    · exact hh 0
    · exact hh 1
    · obtain ⟨_, V, rfl⟩ := hpoly P (hS hP)
      exact ⟨convex_convexHull _ _, V.finite_toSet.isCompact_convexHull ℝ⟩
  obtain ⟨L, hLcard, hL⟩ := line_pool A X
    (fun P hP => (hp P hP).1) (fun P hP => (hp P hP).2)
  let G := insert ((0, 0) : ℝ × ℝ) (insert (0, 1) L)
  have hGcard : G.card ≤ (S.card + 2) * (S.card + 2) * 2 + 2 := by
    have h₀ := Finset.card_insert_le ((0, 0) : ℝ × ℝ) (insert (0, 1) L)
    have h₁ := Finset.card_insert_le ((0, 1) : ℝ × ℝ) L
    have h₂ := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hAcard hAcard)
    dsimp [G]
    omega
  let T := G.biUnion fun l => (F.filter (MeetsGraph l)) \ S
  have hT {P : Set Point} : P ∈ T ↔ P ∈ F ∧ P ∉ S ∧ ∃ l ∈ G, MeetsGraph l P := by
    simp only [T, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨l, hl, ⟨hP, hmeet⟩, hn⟩
      exact ⟨hP, hn, l, hl, hmeet⟩
    · rintro ⟨hP, hn, l, hl, hmeet⟩
      exact ⟨l, hl, ⟨hP, hmeet⟩, hn⟩
  refine ⟨T, fun P hP => (hT.mp hP).1, Finset.disjoint_left.mpr
    (fun _ hP hPS => (hT.mp hP).2.1 hPS), ?_, ?_⟩
  · calc
      T.card ≤ ∑ l ∈ G, ((F.filter (MeetsGraph l)) \ S).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ G, k := Finset.sum_le_sum fun l _ =>
        (Finset.card_le_card Finset.sdiff_subset).trans (graph_card hk l)
      _ = G.card * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hGcard
  · intro x hx ⟨y, hxy, hy⟩
    have hxy' : x ∈ Icc 0 1 ∧ y ∈ Icc 0 1 := hxy
    have hit (l : ℝ × ℝ) (hl : l ∈ G) (hq : (x, evalLine l x) ∈ square)
        (hn : ∀ P ∈ S, (x, evalLine l x) ∉ P) : ∃ P ∈ T, MeetsVertical x P := by
      obtain ⟨P, hPF, hP⟩ := hcover _ hq
      exact ⟨P, hT.mpr ⟨hPF, fun hPS => hn P hPS hP, l, hl, (x, evalLine l x), hP, rfl⟩,
        (x, evalLine l x), hP, rfl⟩
    rcases eq_or_lt_of_le hxy'.2.1 with h | h
    · have he : evalLine (0, 0) x = y := by simp [evalLine, ← h]
      exact hit (0, 0) (Finset.mem_insert_self _ _) (by rwa [he]) (by rwa [he])
    rcases eq_or_lt_of_le hxy'.2.2 with h' | h'
    · have he : evalLine (0, 1) x = y := by simp [evalLine, h']
      exact hit (0, 1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (by rwa [he]) (by rwa [he])
    have hn : ∀ P ∈ A, (x, y) ∉ P := by
      intro P hP
      simp only [A, Finset.mem_insert] at hP
      rcases hP with rfl | rfl | hP
      · simp [horizontal, ne_of_gt h]
      · simp [horizontal, ne_of_lt h']
      · exact hy P hP
    have hlow : Below (horizontal 0) x y := by
      refine ⟨⟨(x, 0), ⟨hxy'.1, rfl⟩, rfl⟩, ?_⟩
      intro p hp _
      have he : p.2 = 0 := hp.2
      rwa [he]
    have hhigh : Above (horizontal 1) x y := by
      refine ⟨⟨(x, 1), ⟨hxy'.1, rfl⟩, rfl⟩, ?_⟩
      intro p hp _
      have he : p.2 = 1 := hp.2
      rwa [he]
    have ha0 : horizontal 0 ∈ A := Finset.mem_insert_self _ _
    have ha1 : horizontal 1 ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨l, hl, havoid, hbelow, habove⟩ :=
      hL x hx y hn ⟨_, ha0, hlow⟩ ⟨_, ha1, hhigh⟩
    have h0 := hbelow _ ha0 hlow (x, 0) ⟨hxy'.1, rfl⟩ rfl
    have h1 := habove _ ha1 hhigh (x, 1) ⟨hxy'.1, rfl⟩ rfl
    exact hit l (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl))
      ⟨hxy'.1, h0.le, h1.le⟩
      (fun P hP => havoid P (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hP)))

def bound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => let m := bound k n; m + ((m + 2) * (m + 2) * 2 + 2) * k

lemma select_induct {F : Finset (Set Point)} {k : ℕ} (w : Set Point → Point)
    (hw : ∀ P ∈ F, w P ∈ square ∧ w P ∈ P ∧ ∀ Q ∈ F, Q ≠ P → w P ∉ Q)
    (hpoly : ∀ P ∈ F, IsPolygon P) (hcover : Covers F) (hk : LineBound F k) :
    ∀ n, ∃ S ⊆ F, S.card ≤ bound k n ∧
      ∀ P ∈ F, P ∉ S →
        n ≤ (by classical exact (S.filter (MeetsVertical (w P).1)).card : ℕ) := by
  classical
  intro n
  induction n with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp [bound], fun _ _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨S, hS, hcard, hn⟩ := ih
    let X := (F \ S).image fun P => (w P).1
    obtain ⟨T, hT, hd, hTC, hmeet⟩ := selection_round X hS hpoly hcover hk
    refine ⟨S ∪ T, Finset.union_subset hS hT, ?_, ?_⟩
    · have hsadd : S.card + 2 ≤ bound k n + 2 := Nat.add_le_add_right hcard _
      have hmul := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hsadd hsadd)
      have hmul' := Nat.mul_le_mul_right k (Nat.add_le_add_right hmul 2)
      rw [bound, Finset.card_union_of_disjoint hd.symm]
      exact Nat.add_le_add hcard (hTC.trans hmul')
    · intro P hPF hP
      have hpS : P ∉ S := fun h => hP (Finset.mem_union_left _ h)
      let x := (w P).1
      have hx : x ∈ X := Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hPF, hpS⟩)
      have hxy : ∃ y, (x, y) ∈ square ∧ ∀ Q ∈ S, (x, y) ∉ Q := by
        refine ⟨(w P).2, (hw P hPF).1, fun Q hQ => ?_⟩
        exact (hw P hPF).2.2 Q (hS hQ) (fun h => hpS (h ▸ hQ))
      obtain ⟨Q, hQT, hQx⟩ := hmeet x hx hxy
      have hpos : 1 ≤ (T.filter (MeetsVertical x)).card :=
        Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQT, hQx⟩⟩
      have hdisj : Disjoint (S.filter (MeetsVertical x)) (T.filter (MeetsVertical x)) :=
        hd.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
      exact Nat.add_le_add (hn P hPF hpS) hpos

end OMA.Mo248225

open OMA.Mo248225

theorem OMA.solution : type_of% @OMA.S_mo_248225.main := by
  classical
  intro k
  refine ⟨bound k k, ?_⟩
  intro F hpoly hcover hirr hk
  have hw (P : Set Point) :
      ∃ p : Point, P ∈ F → p ∈ square ∧ p ∈ P ∧ ∀ Q ∈ F, Q ≠ P → p ∉ Q := by
    by_cases hP : P ∈ F
    · obtain ⟨p, hp⟩ := hirr P hP
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, 0), fun hh => (hP hh).elim⟩
  choose w hw using hw
  obtain ⟨S, hS, hcard, hfinal⟩ := select_induct w hw hpoly hcover hk k
  suffices F ⊆ S from (Finset.card_le_card this).trans hcard
  intro P hP
  by_contra hpS
  let x := (w P).1
  have hbig : insert P (S.filter (MeetsVertical x)) ⊆ F.filter (MeetsVertical x) := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with he | hQ
    · subst Q
      exact Finset.mem_filter.mpr ⟨hP, w P, (hw P hP).2.1, rfl⟩
    · obtain ⟨hQS, hQx⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨hS hQS, hQx⟩
  have hle := (Finset.card_le_card hbig).trans (vertical_card hk x)
  rw [Finset.card_insert_of_notMem (fun hh => hpS (Finset.mem_filter.mp hh).1)] at hle
  have hh := hfinal P hP hpS
  change k ≤ (S.filter (MeetsVertical x)).card at hh
  omega
