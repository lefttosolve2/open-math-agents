import OMAStatements.S_oeis_a285766

/-!
Proof of the closed form for A285766. For a one-bend set W (an L along two sides of the interior)
the banks number bcount n, which is 4 n - 5 for n at least 3 (computed for the corner L and carried
to the other three by the reflections of the board). A terrain is injective with values at most
(n+1)^2, all banks other than the spill cell lie strictly above the spill level, so the level is at
most (n+1)^2 + 1 - bcount n. Numbering the non-banks first, then the spill cell (0, 1), then the
other banks attains this bound. The recurrence and the generating function follow from the closed
form together with the values 0, 0, 6 at n = 0, 1, 2.
-/

namespace OMA.P285766

open OMA.S_oeis_a285766 Finset

theorem mem_board (n : ℕ) (a b : ℤ) :
    (a, b) ∈ board n ↔ 0 ≤ a ∧ a ≤ n ∧ 0 ≤ b ∧ b ≤ n := by
  simp only [board, square, Finset.mem_product, Finset.mem_Icc]
  tauto

theorem mem_inside (n : ℕ) (a b : ℤ) :
    (a, b) ∈ inside n ↔ 1 ≤ a ∧ a ≤ (n:ℤ) - 1 ∧ 1 ≤ b ∧ b ≤ (n:ℤ) - 1 := by
  simp only [inside, square, Finset.mem_product, Finset.mem_Icc]
  tauto

theorem mem_banks (n : ℕ) (W : Finset Cell) (p : Cell) :
    p ∈ banks n W ↔ p ∈ board n ∧ p ∉ W ∧ ∃ w ∈ W, Rook w p := by
  unfold banks
  simp only [Finset.mem_filter, Finset.mem_sdiff, and_assoc]

/-- The one-bend set with its column at `x` and its row at `y`. -/
noncomputable def Wxy (n : ℕ) (x y : ℤ) : Finset Cell :=
  Icc 1 ((n:ℤ)-1) ×ˢ {y} ∪ {x} ×ˢ Icc 1 ((n:ℤ)-1)

theorem mem_Wxy (n : ℕ) (x y a b : ℤ) :
    (a, b) ∈ Wxy n x y ↔
      (1 ≤ a ∧ a ≤ (n:ℤ) - 1 ∧ b = y) ∨ (a = x ∧ 1 ≤ b ∧ b ≤ (n:ℤ) - 1) := by
  simp only [Wxy, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
  tauto

/-- The banks of the corner set `Wxy n 1 1`. -/
noncomputable def B0 (n : ℕ) : Finset Cell :=
  Icc 1 ((n:ℤ)-1) ×ˢ {0} ∪ {0} ×ˢ Icc 1 ((n:ℤ)-1) ∪ Icc 2 ((n:ℤ)-1) ×ˢ {2} ∪
    {2} ×ˢ Icc 3 ((n:ℤ)-1) ∪ {((n:ℤ), 1), (1, (n:ℤ))}

theorem mem_B0 (n : ℕ) (a b : ℤ) :
    (a, b) ∈ B0 n ↔ (1 ≤ a ∧ a ≤ (n:ℤ) - 1 ∧ b = 0) ∨ (a = 0 ∧ 1 ≤ b ∧ b ≤ (n:ℤ) - 1) ∨
      (2 ≤ a ∧ a ≤ (n:ℤ) - 1 ∧ b = 2) ∨ (a = 2 ∧ 3 ≤ b ∧ b ≤ (n:ℤ) - 1) ∨
      (a = n ∧ b = 1) ∨ (a = 1 ∧ b = n) := by
  simp only [B0, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
    Finset.mem_insert, Prod.mk.injEq]
  tauto

theorem banks_corner (n : ℕ) (hn : 2 ≤ n) : banks n (Wxy n 1 1) = B0 n := by
  ext ⟨a, b⟩
  rw [mem_banks, mem_board, mem_B0, mem_Wxy]
  constructor
  · rintro ⟨hb, hnot, ⟨c, d⟩, hw, hr⟩
    rw [mem_Wxy] at hw
    simp only [Rook] at hr
    omega
  · intro h
    rcases h with h | h | h | h | h | h
    · refine ⟨?_, ?_, (a, 1), ?_, ?_⟩
      · omega
      · intro hc
        rcases hc with hc | hc <;> omega
      · rw [mem_Wxy]; omega
      · dsimp only [Rook]; omega
    · refine ⟨?_, ?_, (1, b), ?_, ?_⟩
      · omega
      · intro hc
        rcases hc with hc | hc <;> omega
      · rw [mem_Wxy]; omega
      · dsimp only [Rook]; omega
    · refine ⟨?_, ?_, (a, 1), ?_, ?_⟩
      · omega
      · intro hc
        rcases hc with hc | hc <;> omega
      · rw [mem_Wxy]; omega
      · dsimp only [Rook]; omega
    · refine ⟨?_, ?_, (1, b), ?_, ?_⟩
      · omega
      · intro hc
        rcases hc with hc | hc <;> omega
      · rw [mem_Wxy]; omega
      · dsimp only [Rook]; omega
    · refine ⟨?_, ?_, ((n:ℤ) - 1, 1), ?_, ?_⟩
      · omega
      · intro hc
        rcases hc with hc | hc <;> omega
      · rw [mem_Wxy]; omega
      · dsimp only [Rook]; omega
    · refine ⟨?_, ?_, (1, (n:ℤ) - 1), ?_, ?_⟩
      · omega
      · intro hc
        rcases hc with hc | hc <;> omega
      · rw [mem_Wxy]; omega
      · dsimp only [Rook]; omega

/-- The number of banks of a one-bend set. -/
def bcount (n : ℕ) : ℕ := (n - 1) + (n - 1) + (n - 2) + (n - 3) + 2

theorem card_B0 (n : ℕ) (hn : 2 ≤ n) : (B0 n).card = bcount n := by
  unfold B0 bcount
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Int.card_Icc, Finset.card_singleton, mul_one, one_mul]
    rw [Finset.card_pair (by simp; omega)]
    omega
  all_goals
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Finset.mem_insert, Prod.mk.injEq] at h1 h2
    omega

theorem mem_image_inv {σ : Cell → Cell} (hσ : ∀ p, σ (σ p) = p) (S : Finset Cell) (p : Cell) :
    p ∈ S.image σ ↔ σ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    rw [hσ]
    exact hq
  · intro h
    exact Finset.mem_image.mpr ⟨σ p, h, hσ p⟩

theorem banks_image {n : ℕ} {σ : Cell → Cell} (hσ : ∀ p, σ (σ p) = p)
    (hb : ∀ p, σ p ∈ board n ↔ p ∈ board n) (hr : ∀ p q, Rook (σ p) (σ q) ↔ Rook p q)
    (W : Finset Cell) : banks n (W.image σ) = (banks n W).image σ := by
  ext p
  rw [mem_image_inv hσ, mem_banks, mem_banks, mem_image_inv hσ, hb]
  constructor
  · rintro ⟨h1, h2, w, hw, hwp⟩
    refine ⟨h1, h2, σ w, (mem_image_inv hσ _ _).mp hw, ?_⟩
    rw [hr]
    exact hwp
  · rintro ⟨h1, h2, w, hw, hwp⟩
    refine ⟨h1, h2, σ w, (mem_image_inv hσ _ _).mpr (by rw [hσ]; exact hw), ?_⟩
    rw [← hr, hσ]
    exact hwp

theorem card_banks_image {n : ℕ} {σ : Cell → Cell} (hσ : ∀ p, σ (σ p) = p)
    (hb : ∀ p, σ p ∈ board n ↔ p ∈ board n) (hr : ∀ p q, Rook (σ p) (σ q) ↔ Rook p q)
    (W : Finset Cell) : (banks n (W.image σ)).card = (banks n W).card := by
  rw [banks_image hσ hb hr]
  exact Finset.card_image_of_injective _ (Function.LeftInverse.injective hσ)

def s1 (n : ℕ) (p : Cell) : Cell := ((n:ℤ) - p.1, p.2)

def s2 (n : ℕ) (p : Cell) : Cell := (p.1, (n:ℤ) - p.2)

theorem s1_s1 (n : ℕ) (p : Cell) : s1 n (s1 n p) = p := by
  obtain ⟨a, b⟩ := p
  simp [s1]

theorem s2_s2 (n : ℕ) (p : Cell) : s2 n (s2 n p) = p := by
  obtain ⟨a, b⟩ := p
  simp [s2]

theorem s1_board (n : ℕ) (p : Cell) : s1 n p ∈ board n ↔ p ∈ board n := by
  obtain ⟨a, b⟩ := p
  simp only [s1]
  rw [mem_board, mem_board]
  omega

theorem s2_board (n : ℕ) (p : Cell) : s2 n p ∈ board n ↔ p ∈ board n := by
  obtain ⟨a, b⟩ := p
  simp only [s2]
  rw [mem_board, mem_board]
  omega

theorem s1_rook (n : ℕ) (p q : Cell) : Rook (s1 n p) (s1 n q) ↔ Rook p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [s1, Rook]
  omega

theorem s2_rook (n : ℕ) (p q : Cell) : Rook (s2 n p) (s2 n q) ↔ Rook p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [s2, Rook]
  omega

theorem Wxy_s1 (n : ℕ) (x y : ℤ) : (Wxy n x y).image (s1 n) = Wxy n ((n:ℤ) - x) y := by
  ext ⟨a, b⟩
  rw [mem_image_inv (s1_s1 n)]
  simp only [s1]
  rw [mem_Wxy, mem_Wxy]
  omega

theorem Wxy_s2 (n : ℕ) (x y : ℤ) : (Wxy n x y).image (s2 n) = Wxy n x ((n:ℤ) - y) := by
  ext ⟨a, b⟩
  rw [mem_image_inv (s2_s2 n)]
  simp only [s2]
  rw [mem_Wxy, mem_Wxy]
  omega

theorem onebend_card (n : ℕ) (hn : 2 ≤ n) (W : Finset Cell) (hW : OneBend n W) :
    (banks n W).card = bcount n := by
  obtain ⟨x, x', y, y', hx1, hx2, hy1, hy2, rfl⟩ := hW
  rw [hx1, hx2, hy1, hy2]
  have hx : x = 1 ∨ x = (n:ℤ) - 1 := by omega
  have hy : y = 1 ∨ y = (n:ℤ) - 1 := by omega
  have hWe : Icc 1 ((n:ℤ)-1) ×ˢ {y} ∪ {x} ×ˢ Icc 1 ((n:ℤ)-1) = Wxy n x y := rfl
  rw [hWe]
  have base : (banks n (Wxy n 1 1)).card = bcount n := by
    rw [banks_corner n hn, card_B0 n hn]
  have c1 : ∀ x y, (banks n (Wxy n ((n:ℤ) - x) y)).card = (banks n (Wxy n x y)).card := by
    intro x y
    rw [← Wxy_s1]
    exact card_banks_image (s1_s1 n) (s1_board n) (s1_rook n) _
  have c2 : ∀ x y, (banks n (Wxy n x ((n:ℤ) - y))).card = (banks n (Wxy n x y)).card := by
    intro x y
    rw [← Wxy_s2]
    exact card_banks_image (s2_s2 n) (s2_board n) (s2_rook n) _
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact base
  · rw [c2, base]
  · rw [c1, base]
  · rw [c1, c2, base]

theorem exists_inj (X : Finset Cell) : ∃ g : Cell → ℕ, Set.InjOn g X ∧ ∀ p ∈ X, g p < X.card := by
  classical
  let e := Fintype.equivFin X
  refine ⟨fun p => if hp : p ∈ X then (e ⟨p, hp⟩ : ℕ) else 0, ?_, ?_⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_coe] at hp hq
    simp only [hp, hq, dif_pos] at hpq
    have := e.injective (Fin.ext hpq)
    exact congrArg Subtype.val this
  · intro p hp
    simp only [hp, dif_pos]
    have := (e ⟨p, hp⟩).isLt
    simpa [Fintype.card_coe] using this

theorem spill_le (n : ℕ) (hn : 2 ≤ n) (v : ℕ) (hv : v ∈ spillLevels n) :
    v ≤ (n+1)^2 + 1 - bcount n := by
  rcases hv with rfl | ⟨h, W, hT, hW, hL⟩
  · exact Nat.zero_le _
  obtain ⟨-, -, -, -, hbank, s, hs, hsv, -⟩ := hL
  have hcard := onebend_card n hn W hW
  have hsb : s ∈ board n := ((mem_banks n W s).mp hs).1
  have hvN : v ≤ (n+1)^2 := hsv ▸ (hT.range s hsb).2
  have hmaps : Set.MapsTo h ((banks n W).erase s : Set Cell) (Icc (v+1) ((n+1)^2) : Set ℕ) := by
    intro p hp
    have hp' : p ∈ (banks n W).erase s := hp
    rw [Finset.mem_erase] at hp'
    have hpb : p ∈ board n := ((mem_banks n W p).mp hp'.2).1
    have h1 := hbank p hp'.2
    have h2 : h p ≠ v := fun he => hp'.1 (hT.inj hpb hsb (he.trans hsv.symm))
    have h3 := (hT.range p hpb).2
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  have hinj : Set.InjOn h ((banks n W).erase s : Set Cell) := by
    apply hT.inj.mono
    intro p hp
    have hp' : p ∈ (banks n W).erase s := hp
    rw [Finset.mem_erase] at hp'
    exact ((mem_banks n W p).mp hp'.2).1
  have := Finset.card_le_card_of_injOn h hmaps hinj
  rw [Finset.card_erase_of_mem hs, Nat.card_Icc, hcard] at this
  omega

theorem linked_corner (n : ℕ) (hn : 2 ≤ n) : Linked Rook (Wxy n 1 1) := by
  intro f hf
  have row : ∀ k : ℕ, (k:ℤ) + 1 ≤ (n:ℤ) - 1 → f ((k:ℤ) + 1, 1) = f (1, 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : (k:ℤ) + 1 ≤ (n:ℤ) - 1 := by push_cast at hk; omega
      rw [← ih hk']
      symm
      apply hf
      · clear ih hf
        rw [mem_Wxy]; omega
      · clear ih hf
        rw [mem_Wxy]; omega
      · clear ih hf
        dsimp only [Rook]; omega
  have col : ∀ k : ℕ, (k:ℤ) + 1 ≤ (n:ℤ) - 1 → f (1, (k:ℤ) + 1) = f (1, 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : (k:ℤ) + 1 ≤ (n:ℤ) - 1 := by push_cast at hk; omega
      rw [← ih hk']
      symm
      apply hf
      · clear ih hf
        rw [mem_Wxy]; omega
      · clear ih hf
        rw [mem_Wxy]; omega
      · clear ih hf
        dsimp only [Rook]; omega
  have key : ∀ p ∈ Wxy n 1 1, f p = f (1, 1) := by
    intro p hp
    obtain ⟨a, b⟩ := p
    rw [mem_Wxy] at hp
    rcases hp with ⟨ha1, ha2, rfl⟩ | ⟨rfl, hb1, hb2⟩
    · have := row (a - 1).toNat (by omega)
      rwa [show ((a - 1).toNat : ℤ) + 1 = a by omega] at this
    · have := col (b - 1).toNat (by omega)
      rwa [show ((b - 1).toNat : ℤ) + 1 = b by omega] at this
  intro p hp q hq
  rw [key p hp, key q hq]

theorem card_board (n : ℕ) : (board n).card = (n+1)^2 := by
  simp only [board, square, Finset.card_product, Int.card_Icc]
  rw [show ((n:ℤ) + 1 - 0).toNat = n + 1 by omega]
  ring

theorem bcount_le (n : ℕ) (hn : 2 ≤ n) : bcount n + 1 ≤ (n+1)^2 + 1 := by
  unfold bcount
  have : 4 * n ≤ (n+1)^2 := by
    have e : (n+1)^2 = n * n + 2 * n + 1 := by ring
    rw [e]
    nlinarith [Nat.zero_le n]
  omega

theorem spill_eq (n : ℕ) (hn : 2 ≤ n) : highestSpill n = (n+1)^2 + 1 - bcount n := by
  classical
  apply IsGreatest.csSup_eq
  refine ⟨?_, fun v hv => spill_le n hn v hv⟩
  set B := banks n (Wxy n 1 1) with hBdef
  set s : Cell := (0, 1) with hsdef
  have hsB : s ∈ B := by
    rw [hBdef, banks_corner n hn, hsdef, mem_B0]
    omega
  have hBsub : B ⊆ board n := fun p hp => ((mem_banks _ _ p).mp hp).1
  have hBcard : B.card = bcount n := by rw [hBdef, banks_corner n hn, card_B0 n hn]
  set X := board n \ B with hXdef
  set Y := B.erase s with hYdef
  have hX : X.card = (n+1)^2 - bcount n := by
    rw [hXdef, Finset.card_sdiff_of_subset hBsub, card_board, hBcard]
  have hY : Y.card = bcount n - 1 := by rw [hYdef, Finset.card_erase_of_mem hsB, hBcard]
  have hb1 : 1 ≤ bcount n := by unfold bcount; omega
  have hb2 := bcount_le n (by omega)
  obtain ⟨g1, hg1i, hg1b⟩ := exists_inj X
  obtain ⟨g2, hg2i, hg2b⟩ := exists_inj Y
  set H := (n+1)^2 + 1 - bcount n with hH
  let h : Cell → ℕ := fun p => if p ∈ X then g1 p + 1 else if p = s then H else H + 1 + g2 p
  have hX_iff : ∀ p, p ∈ X ↔ p ∈ board n ∧ p ∉ B := fun p => Finset.mem_sdiff
  have cases3 : ∀ p ∈ board n, p ∈ X ∨ p = s ∨ (p ∈ Y ∧ p ∉ X ∧ p ≠ s) := by
    intro p hp
    by_cases h1 : p ∈ X
    · exact Or.inl h1
    · by_cases h2 : p = s
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨?_, h1, h2⟩)
        rw [hYdef, Finset.mem_erase]
        refine ⟨h2, ?_⟩
        by_contra hpB
        exact h1 ((hX_iff p).mpr ⟨hp, hpB⟩)
  have hsX : s ∉ X := fun hx => ((hX_iff s).mp hx).2 hsB
  have hvX : ∀ p, p ∈ X → h p = g1 p + 1 := fun p hp => by simp only [h, if_pos hp]
  have hvs : h s = H := by
    show (if s ∈ X then g1 s + 1 else if s = s then H else H + 1 + g2 s) = H
    rw [if_neg hsX, if_pos rfl]
  have hvY : ∀ p, p ∉ X → p ≠ s → h p = H + 1 + g2 p := fun p h1 h2 => by
    simp only [h, if_neg h1, if_neg h2]
  refine Or.inr ⟨h, Wxy n 1 1, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rcases cases3 p hp with h1 | h1 | ⟨h1, h2, h3⟩
    · rw [hvX p h1]
      have := hg1b p h1
      omega
    · rw [h1, hvs]
      omega
    · rw [hvY p h2 h3]
      have := hg2b p h1
      omega
  · intro p hp q hq hpq
    simp only [Finset.mem_coe] at hp hq
    rcases cases3 p hp with h1 | h1 | ⟨h1, h2, h3⟩ <;>
      rcases cases3 q hq with k1 | k1 | ⟨k1, k2, k3⟩
    · rw [hvX p h1, hvX q k1] at hpq
      exact hg1i h1 k1 (by omega)
    · rw [hvX p h1, k1, hvs] at hpq
      have := hg1b p h1
      omega
    · rw [hvX p h1, hvY q k2 k3] at hpq
      have := hg1b p h1
      omega
    · rw [h1, hvs, hvX q k1] at hpq
      have := hg1b q k1
      omega
    · rw [h1, k1]
    · rw [h1, hvs, hvY q k2 k3] at hpq
      omega
    · rw [hvY p h2 h3, hvX q k1] at hpq
      have := hg1b q k1
      omega
    · rw [hvY p h2 h3, k1, hvs] at hpq
      omega
    · rw [hvY p h2 h3, hvY q k2 k3] at hpq
      exact hg2i h1 k1 (by omega)
  · refine ⟨1, (n:ℤ) - 1, 1, (n:ℤ) - 1, by omega, by omega, by omega, by omega, ?_⟩
    rw [min_eq_left (by omega), max_eq_right (by omega)]
    rfl
  · have hWsub : Wxy n 1 1 ⊆ inside n := by
      intro p hp
      obtain ⟨a, b⟩ := p
      rw [mem_Wxy] at hp
      rw [mem_inside]
      omega
    have hWX : ∀ w ∈ Wxy n 1 1, w ∈ X := by
      intro w hw
      obtain ⟨a, b⟩ := w
      rw [hX_iff]
      have hwi := hWsub hw
      rw [mem_inside] at hwi
      refine ⟨by rw [mem_board]; omega, ?_⟩
      intro hwB
      exact ((mem_banks _ _ _).mp hwB).2.1 hw
    refine ⟨⟨(1, 1), by rw [mem_Wxy]; omega⟩, hWsub, linked_corner n hn, ?_, ?_, ?_⟩
    · intro w hw
      rw [hvX w (hWX w hw)]
      have := hg1b w (hWX w hw)
      omega
    · intro p hp
      have hpX : p ∉ X := fun hx => ((hX_iff p).mp hx).2 hp
      by_cases hps : p = s
      · rw [hps, hvs]
      · rw [hvY p hpX hps]
        omega
    · refine ⟨s, hsB, hvs, s, ?_, Relation.ReflTransGen.refl⟩
      rw [Finset.mem_sdiff, hsdef, mem_board, mem_inside]
      omega

theorem spill_small (n : ℕ) (hn : n ≤ 1) : highestSpill n = 0 := by
  have hS : spillLevels n = {0} := by
    ext v
    simp only [spillLevels, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, W, -, -, ⟨⟨p, hp⟩, hsub, -⟩⟩)
      · exact h
      · exfalso
        have := hsub hp
        obtain ⟨a, b⟩ := p
        rw [mem_inside] at this
        omega
    · intro h
      exact Or.inl h
  rw [highestSpill, hS, csSup_singleton]

theorem closed (n : ℕ) (hn : 3 ≤ n) : (highestSpill n : ℤ) = (n:ℤ)^2 - 2*n + 7 := by
  rw [spill_eq n (by omega)]
  have hb2 := bcount_le n (by omega)
  rw [Nat.cast_sub (by omega)]
  have hb' : (bcount n : ℤ) = 4 * n - 5 := by unfold bcount; omega
  push_cast
  rw [hb']
  ring

end OMA.P285766

open OMA.S_oeis_a285766 OMA.P285766 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a285766.main := by
  refine ⟨fun n hn => closed n hn, ?_, ?_⟩
  · intro n hn
    rw [closed n (by omega), closed (n-1) (by omega), closed (n-2) (by omega),
      closed (n-3) (by omega)]
    have e1 : ((n - 1 : ℕ) : ℤ) = (n:ℤ) - 1 := by omega
    have e2 : ((n - 2 : ℕ) : ℤ) = (n:ℤ) - 2 := by omega
    have e3 : ((n - 3 : ℕ) : ℤ) = (n:ℤ) - 3 := by omega
    rw [e1, e2, e3]
    ring
  · have v0 : highestSpill 0 = 0 := spill_small 0 (by norm_num)
    have v1 : highestSpill 1 = 0 := spill_small 1 (by norm_num)
    have v2 : highestSpill 2 = 6 := by
      rw [spill_eq 2 (by norm_num)]
      decide
    have eL : OMA.S_oeis_a285766.series highestSpill * (1 - X)^3 =
        OMA.S_oeis_a285766.series highestSpill -
          (OMA.S_oeis_a285766.series highestSpill * X^1) * C (3:ℤ) +
          (OMA.S_oeis_a285766.series highestSpill * X^2) * C (3:ℤ) -
          OMA.S_oeis_a285766.series highestSpill * X^3 := by
      simp only [map_ofNat]
      ring
    have eR : (X : PowerSeries ℤ)^2 * (6 - 8*X + 3*X^2 + X^3) =
        X^2 * C (6:ℤ) - X^3 * C (8:ℤ) + X^4 * C (3:ℤ) + X^5 := by
      simp only [map_ofNat]
      ring
    rw [eL, eR]
    ext m
    simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow,
      OMA.S_oeis_a285766.series, coeff_mk]
    rcases (show m ≤ 5 ∨ 6 ≤ m by omega) with hm | hm
    · interval_cases m <;> simp [v0, v1, v2, closed 3 (by norm_num), closed 4 (by norm_num),
        closed 5 (by norm_num)] <;> norm_num
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      rw [closed m (by omega), closed (m-1) (by omega), closed (m-2) (by omega),
        closed (m-3) (by omega)]
      have e1 : ((m - 1 : ℕ) : ℤ) = (m:ℤ) - 1 := by omega
      have e2 : ((m - 2 : ℕ) : ℤ) = (m:ℤ) - 2 := by omega
      have e3 : ((m - 3 : ℕ) : ℤ) = (m:ℤ) - 3 := by omega
      rw [e1, e2, e3, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
